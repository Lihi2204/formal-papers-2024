# Base-extension Semantics for Modal Logic (`arXiv:2401.13597v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Timo Eckhardt and David J. Pym, *Base-extension Semantics for Modal Logic* (`arXiv:2401.13597v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer strictly to the compiled TeX source `modalPTS.tex` of Timo Eckhardt and David J. Pym, *Base-extension Semantics for Modal Logic* (`arXiv:2401.13597v2`).

### 1. Definition 11 (lines 448–466): Modal-Relation Conditions `(c)` and `(d)`

Under the `llncs` theorem counter in `modalPTS.tex`, the modal-relation definition is Definition 11 (two clauses in its literal text require refinement to support the paper's subsequent constructions and theorems):

1. **Clause `(d)` (line 460) omits the consistency restriction on $\mathscr{B}$.**
   - *Source text*: *"for all $\mathscr{C}$, if $\mathfrak{R}\mathscr{B}\mathscr{C}$, then for all $\mathscr{D}\subseteq\mathscr{B}$, $\mathfrak{R}\mathscr{D}\mathscr{C}$."*
   - *Discrepancy*: Combined with clause `(a)` (every inconsistent base relates to at least one inconsistent base) and clause `(b)` (consistent bases never relate to inconsistent bases), applying unguarded `(d)` along $\emptyset \subseteq \mathscr{B}$ for an inconsistent base $\mathscr{B} = \text{all base rules}$ forces $\mathfrak{R}\emptyset\mathscr{C}$ for an inconsistent $\mathscr{C}$, contradicting `(b)` since $\emptyset$ is consistent whenever the atom language is nonempty. Thus no relation satisfies the unguarded literal predicate `IsLiteralModalRelationD`.
   - *Counterexample in Lean*: `Papers.arxiv_2401_13597.not_isLiteralModalRelationD` and `Papers.arxiv_2401_13597.not_isLiteralModalRelationD_nat` in [`ModalRelationErrata.lean`](Papers/arxiv_2401_13597/ModalRelationErrata.lean).
   - *Repair*: Restrict downward closure `(d)` to consistent bases $\mathscr{B}$ (`∀ B C, IsConsistent B → ℜ B C → ∀ D, D ⊆ B → ℜ D C`), matching the paper's own construction clause `(3)` at lines 982 and 1189. Formalized in `Papers.arxiv_2401_13597.IsModalRelation` ([`ModalBES.lean`](Papers/arxiv_2401_13597/ModalBES.lean)).

2. **Clause `(c)` (line 458) states one-step strict extension rather than maximal completion.**
   - *Source text*: *"for all $\mathscr{C}$, if $\mathscr{B}$ is consistent and $\mathfrak{R}\mathscr{B}\mathscr{C}$, then either $\mathscr{B}$ is maximally-consistent or there is a $\mathscr{D}\supset \mathscr{B}$ s.t. $\mathfrak{R}\mathscr{D}\mathscr{C}$."*
   - *Discrepancy*: Over a countably infinite atom set (`At = ℕ`), repeating strict extension step-by-step need not reach a maximally-consistent base (adding finite sets of rules never closes an infinite codimension gap). In [`ModalRelationErrata.lean`](Papers/arxiv_2401_13597/ModalRelationErrata.lean), `infiniteCodimRel` on `Base ℕ` relates two consistent bases `B, C` whenever `B ⊆ M` for some maximally-consistent `M` with `(M \ B).Infinite` (and links all inconsistent bases); this relation satisfies `(a)`, `(b)`, literal one-step `(c)`, repaired `(d)`, and transitivity (`K4`), yet refutes:
     - Lemma 8 (lines 726–742): `exists_belowMaxCon_counterexample_infiniteCodimRel`
     - Lemma 11 (lines 838–862): `not_doubleNegation_infiniteCodimRel`
     - Theorem 2 (three-way equivalence, lines 752–760) and Theorem 3 (completeness, lines 910–911): `not_oneStepModalBESValid_dne_box_bot`, `exists_modalTheorem_not_valid_isOneStep`
     - Appendix Lemma 17 (lines 1255–1264): `not_modalMaxCon_infiniteCodimRel`
   - *Repair*: Replace one-step strict extension in `(c)` by completion to a maximally-consistent superset (`∀ B C, IsConsistent B → ℜ B C → ∃ D, B ⊆ D ∧ IsMaxConsistent D ∧ ℜ D C`), matching the explanatory prose *"there has to be a way of completing $\mathscr{B}$"* at line 569 and Figure 2. All downstream results (Lemmas 8, 11, and 17, and Theorems 2–4) hold under this repaired `IsModalRelation`.

### 2. Lemma 14 (lines 1085–1129): Converse Duality for `K`, `K4`, and `KT`

- *Source text*: For all $\gamma$, $\gamma$-modal relations $\mathfrak{R}$, and bases $\mathscr{B}$:
  1. $\Vdash^\gamma_{\mathscr{B},\mathfrak{R}}\lozenge\phi$ iff $\Vdash^\gamma_{\mathscr{B},\mathfrak{R}}(\square(\phi\to\bot)\to\bot)$,
  2. $\Vdash^\gamma_{\mathscr{B},\mathfrak{R}}\square\phi$ iff $\Vdash^\gamma_{\mathscr{B},\mathfrak{R}}(\lozenge(\phi\to\bot)\to\bot)$.
- *Discrepancy*: While both left-to-right implications hold unconditionally for every $\gamma$ (`DiaValidAt.dia_imp_neg_box_neg` and `DiaValidAt.box_imp_neg_dia_neg`), both **right-to-left** implications fail in general for $\gamma \in \{K, K4, KT\}$. In the proof's equivalence chain (lines 1100–1126), the transition `(3) → (2)` identifies *"if $\Vdash^\gamma_{\mathscr{D},\mathfrak{R}} \phi\to\bot$, then $\Vdash^\gamma_{\mathscr{D},\mathfrak{R}} \bot$"* with $\Vdash^\gamma_{\mathscr{D},\mathfrak{R}} (\phi\to\bot)\to\bot$; at a non-maximal consistent target base $\mathscr{D}$, it is possible that $\Vdash^\gamma_{\mathscr{D},\mathfrak{R}} \phi\to\bot$ fails (so `(3)` holds vacuously) while some consistent extension $\mathscr{F}\supseteq\mathscr{D}$ validates $\phi\to\bot$ (so `(2)` fails).
- *Counterexamples in Lean*: `dualityK4CounterRel1_refutes_dia_iff_neg_box_neg`, `dualityK4CounterRel2_refutes_box_iff_neg_dia_neg`, `dualityKTCounterRel1_refutes_dia_iff_neg_box_neg`, `dualityKTCounterRel2_refutes_box_iff_neg_dia_neg`, `not_forall_diaValidAt_duality_converse_systemK`, and concrete `At = ℕ` witnesses in `duality_converse_counterexamples_nat` ([`ModalDuality.lean`](Papers/arxiv_2401_13597/ModalDuality.lean)).
- *Repair*: Both equivalences hold unconditionally when targets are right-upward closed on consistent bases (`IsRightUpwardModalRel`), and in particular unconditionally for `S4` (`IsGammaModalRelation.diaValidAt_dia_iff_neg_box_neg_of_systemS4`, `IsGammaModalRelation.diaValidAt_box_iff_neg_dia_neg_of_systemS4`) and `S5`.

### 3. Section 7 (line 1166): `S5` Completeness vs. Unsoundness

- *Source text*: Lemma 15 (lines 1170–1173) states *"It is not the case that if $\gamma$ is euclidean, then (5) $\lozenge \phi\Vdash^\gamma \square\lozenge\phi$."* Immediately beforehand, line 1166 remarks: *"However, with our specific current approach we will not be able to get to $S5$, as it is incomplete for any euclidean modal logic."*
- *Discrepancy*: Lemma 15 itself is true as stated and formalized for `K5` (`exists_modalTheorem_not_modalBESValid_systemK5` and `exists_modalTheorem_not_modalBESValid_systemK5_nat` in [`EuclideanIncompleteness.lean`](Papers/arxiv_2401_13597/EuclideanIncompleteness.lean)). However, the prose claim at line 1166 that the semantics *"is incomplete for any euclidean modal logic"* (preventing it from capturing `S5`) does not hold for `S5` itself: combining reflexivity (`T`), Euclideanism (`5`), and downward closure `(d)` along $\emptyset \subseteq \mathscr{B}$ forces every `S5`-modal relation to relate all consistent bases (`IsGammaModalRelation.eq_totalConsistent_on_consistent_of_systemS5`), so it coincides semantically everywhere with `totalConsistentModalRel`. Consequently, axiom `(5)` and every `S5` Hilbert theorem are globally valid in `S5` base-extension semantics (`modalBESValid_axiomFive_systemS5`, `modalTheorem_systemS5_modalBESValid`). Rather than failing completeness, `S5` base-extension semantics fails **soundness** with respect to `S5` Kripke validity and `S5` provability.
- *Counterexample in Lean*: Over any nontrivial atom type, `◇p` is valid in `S5` base-extension semantics (`modalBESValid_systemS5_diamond_var`, `diaBESValid_systemS5_dia_var`) because every consistent base accesses `maxBase {p}`, whereas `◇p` has a counterexample formalized in a single-world universal `S5` Kripke model (`not_kripkeValid_systemS5_diamond_var`, `not_modalTheorem_systemS5_diamond_var`, `exists_modalBESValid_not_kripkeValid_systemS5` in [`EuclideanIncompleteness.lean`](Papers/arxiv_2401_13597/EuclideanIncompleteness.lean)).

## Source & Attribution

- **Title**: *Base-extension Semantics for Modal Logic*
- **Author(s)**: Timo Eckhardt, David J. Pym
- **Copyright**: Copyright © 2024 Timo Eckhardt, David J. Pym (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13597 (`arXiv:2401.13597v2`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `modalPTS.tex` (`arXiv:2401.13597v2`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, counterexamples, and Appendix results from `modalPTS.tex` (`arXiv:2401.13597v2`) inside `namespace Papers.arxiv_2401_13597`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms or `sorry`s.

Where the literal TeX text requires refinement for soundness—specifically clauses `(c)` and `(d)` of Definition 11, the converse implications in Lemma 14 for `K`/`K4`/`KT`, and the prose distinction between completeness and soundness for `S5` in Section 7—the formalization proves both compiling counterexamples to the unguarded literal statements and sharp amended theorems; see `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2401_13597.lean`](Papers/arxiv_2401_13597/) | — | Umbrella module re-exporting all 11 paper modules |
| [`ClassicalRules.lean`](Papers/arxiv_2401_13597/ClassicalRules.lean) | Sec. 2 (Def. 1) | `BaseRule`, `Base`, closure `baseClosure`, compactness, chain continuity, bridge to `BaseExtension.AtomicDerives` |
| [`ClassicalBES.lean`](Papers/arxiv_2401_13597/ClassicalBES.lean) | Sec. 2 (Defs. 2–4, Lemmas 1–4) | `ClassicalValidAt`, `ClassicalEntailsAt`, `IsMaxConsistent`, `maxBase`, `IsUniqueMaxSuperset`, counterexamples on `⊥` and `∨` |
| [`KripkeSyntax.lean`](Papers/arxiv_2401_13597/KripkeSyntax.lean) | Secs. 3–4 (Defs. 5–6, 8, 10) | `KripkeFormula`, `KripkeFrame`, `KripkeModel`, `propToModal`, variable support `OccursIn`, translations with `UnimodalFormula` |
| [`ProofSystems.lean`](Papers/arxiv_2401_13597/ProofSystems.lean) | Secs. 3, 5 (Table 1, Defs. 7–9, 13, Lemma 9) | Frame conditions `K`/`T`/`4`/`5`, `IsGammaFrame`, `ModalTheorem`, `ClassicalHilbert`, `MinimalND`/`ClassicalND`, and `classicalHilbert_iff_classicalND` |
| [`KripkeHilbert.lean`](Papers/arxiv_2401_13597/KripkeHilbert.lean) | Sec. 3 (Theorem 1) | Universe-polymorphic Kripke soundness, Lindenbaum/canonical-model completeness (`modalTheorem_iff_kripkeValid`), finite filtration countermodels for `K`, `KT`, `K4`, `S4` |
| [`ModalBES.lean`](Papers/arxiv_2401_13597/ModalBES.lean) | Sec. 4 & App. (Defs. 11–12, Figs. 1–3, Lemmas 5–8, 16–17) | Repaired `IsModalRelation`, `IsGammaModalRelation`, `ModalValidAt`, `ModalBESValid`, `ModalBESEntails`, maximally-consistent base theory |
| [`ModalCompleteness.lean`](Papers/arxiv_2401_13597/ModalCompleteness.lean) | Sec. 5 & App. (Lemmas 10–13, 18–19, Theorems 2–3) | Minimal logic rules, Prawitz double-negation reduction, admissibility of `K`, `T`, `4`, completeness `ModalTheorem.modalBESValid`, and direct Appendix Hilbert proof |
| [`ModalSoundness.lean`](Papers/arxiv_2401_13597/ModalSoundness.lean) | Sec. 5 (Theorem 2, Theorem 4) | Fresh-atom world separation `soundnessModel'`, `worldBase`, `SoundnessRel`, Truth Lemma `modalValidAt_soundnessRel_iff`, `ModalBESValid.kripkeValidUniv`, and three-way `List.TFAE` equivalence `modal_tfae_of_mem_supported` |
| [`ModalDuality.lean`](Papers/arxiv_2401_13597/ModalDuality.lean) | Sec. 6 (Def. 14, Lemma 14) | Primitive-diamond `DiaModalFormula`/`DiaValidAt`, forward duality, full equivalence for `S4`/`S5` via `IsRightUpwardModalRel`, and `K`/`K4`/`KT` converse counterexamples |
| [`EuclideanIncompleteness.lean`](Papers/arxiv_2401_13597/EuclideanIncompleteness.lean) | Sec. 7 (Lemma 15) | Euclidean counterrelations `euclideanCounterRel`, `K5` axiom `5` refutation and incompleteness (`exists_modalTheorem_not_modalBESValid_systemK5`), plus `S5` collapse to `totalConsistentModalRel` (`modalTheorem_systemS5_modalBESValid` vs. `exists_modalBESValid_not_kripkeValid_systemS5`) |
| [`ModalRelationErrata.lean`](Papers/arxiv_2401_13597/ModalRelationErrata.lean) | Sec. 4 & App. (Def. 11 notes) | Literal `IsLiteralModalRelationD` impossibility (`not_isLiteralModalRelationD_nat`) and transitive `K4` one-step relation `infiniteCodimRel` on `ℕ` refuting literal one-step `(c)` |

## Verification

Built and checked cleanly under Lean `v4.36.0` (`Papers.arxiv_2401_13597`) with zero `sorry`s and standard Lean axioms only.
