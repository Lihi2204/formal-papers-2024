# On the Boolean Closure of Deterministic Top-Down Tree Automata (`arXiv:2401.06596`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization of Christof Löding and Wolfgang Thomas, *On the Boolean Closure of Deterministic Top-Down Tree Automata* (`arXiv:2401.06596v1`, DOI: `10.1142/S0129054123480015`), proving all 9 numbered results (Theorems 1–3, Propositions 1–3, Lemma 1, Remarks 1–2) and supporting remarks under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the Boolean Closure of Deterministic Top-Down Tree Automata*
- **Author(s)**: Christof Löding, Wolfgang Thomas
- **Copyright**: Copyright © 2024 Christof Löding, Wolfgang Thomas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06596 (`arXiv:2401.06596v1`); DOI: https://doi.org/10.1142/S0129054123480015
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Results

All declarations live in `namespace Papers.arxiv_2401_06596` and are exported via `Papers/arxiv_2401_06596.lean`. In addition to the paper's core tree-automata results, the formalization proves Rabin's Tree Theorem (Theorem 2) completely from scratch via parity-game positional determinacy, a computable Zielonka solver, Safra determinization of Büchi automata, LAR word complementation, Rabin's complementation theorem for parity tree automata, and computable Moore-tree regular model extraction.

| Source Item | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Path-closure `(*)` (§1) | `IsDTDARecognizable.eq_treesOfPaths_pathsOfLang` | `RankedTree.lean` |
| **Theorem 1** (§2, Virágh 1980) | `isDTDARecognizable_iff_exists_regular_paths`, `isDTDARecognizable_iff_exists_regular_lang` | `RankedTree.lean` |
| **Remark 1** (§3) | `DTDA.toSetDTDA`, `DTDA.toSetDTDA_language`, `IsDTDARecognizable.isSetDTDARecognizable` | `SetAcceptance.lean` |
| **Remark 2** (§3) | `exists_dtda_singleton_accept_singleton`, `exists_setDTDA_singleton_accept_singleton`, `isDTDARecognizable_singleton` | `SetAcceptance.lean` |
| **Proposition 1** (§3) | `IsSetDTDARecognizable.compl`, `IsSetDTDARecognizable.union`, `IsSetDTDARecognizable.inter`, `IsSetDTDARecognizable.boolClosure`, `isSetDTDARecognizable_of_finite`, `isSetDTDARecognizable_of_cofinite` | `SetAcceptance.lean` |
| Strict inclusion witness `T₀ = {f(a,b), f(b,a)}` (§1/§3) | `not_isDTDARecognizable_simpleTwoTreeLang`, `isSetDTDARecognizable_simpleTwoTreeLang` | `SetAcceptance.lean` |
| **Proposition 2** (§3) | `isSetDTDARecognizable_iff_boolClosure` | `SetAcceptance.lean` |
| **Proposition 3** (§3) | `not_boolClosure_exampleLangT1`, `not_boolClosure_exampleLangT2`, `not_boolClosure_exampleLangT1_and_T2`, `isRegularTreeLang_exampleLangT1`, `isRegularTreeLang_exampleLangT2` | `Counterexamples.lean` |
| Frontier-check comparison remark (§3) | `FrontierCheckDTDA`, `IsSetDTDARecognizable.isFrontierCheckDTDARecognizable`, `isFrontierCheckDTDARecognizable_exampleLangT1`, `isFrontierCheckDTDARecognizable_exampleLangT2` | `Counterexamples.lean` |
| **Lemma 1** (§4) | `mem_kBoolClosure_dtda_iff_exists_regular_separating_paths` | `SetAcceptance.lean` |
| Prefix MSO formula (§4) | `MSOFormula.prefixFormulaList`, `MSOFormula.prefixFormulaList_realize` | `TreeMSO.lean` |
| **Theorem 2** (§4, Rabin 1969) | `decideMSOSat`, `decideMSOSat_eq_true_iff`, `instDecidableMSOSat`, `exists_regular_model_of_satisfiable`, `constructRegularModel`, `constructRegularModel_spec` | `TreeMSO.lean` |
| MSO encodings `φ_path`, `φ_tr`, `φ_T`, `φ_{¬T}` (§4) | `phiPath_realize_iff`, `phiTree_realize_iff`, `phiDBUTA_realize_iff`, `phiNotDBUTA_realize_iff`, `phiKBoolBody_satisfiable_iff`, `phiKBoolSentence_realize_iff` | `TreeMSOEncoding.lean`, `KBoolDecidable.lean` |
| **Theorem 3** (§4) | `decideKBool`, `decideKBool_eq_true_iff`, `decideKBoolDefault`, `decideKBoolDefault_eq_true_iff`, `instDecidableMemKBoolClosure`, `decideKBool_nonvacuity_witnesses` | `KBoolDecidable.lean` |

## Module Architecture

1. `RankedTree.lean` — Finite ranked trees `RankedTree rank`, tree domains and outer frontiers, labeled path alphabet `PathSym α r = α ⊕ Fin r`, bottom-up (`DBUTA`) and top-down (`DTDA`) tree automata, Mathlib `DFA` path correspondence, and Theorem 1 (Virágh 1980).
2. `SetAcceptance.lean` — Top-down tree automata with set acceptance (`SetDTDA`), `BoolClosure`, `KBoolClosure`, Remarks 1–2, Propositions 1–2, strict inclusion witness `{f(a,b), f(b,a)}`, and Lemma 1.
3. `Counterexamples.lean` — Counterexample regular tree languages `T₁` (multiplicity) and `T₂` (leaf ordering), Proposition 3, and strict inclusion in `FrontierCheckDTDA`.
4. `ParityGames.lean` — Total parity games on arbitrary vertex types and positional determinacy (`TotalParityGame.positional_determinacy`).
5. `FiniteParityGames.lean` — Finite parity games, computable structural Zielonka winning-region solver (`FinParityGame.solveEveWin`), and computable winning-strategy extractor (`FinParityGame.solveEveStrategy`).
6. `SafraTrees.lean` — Nondeterministic Büchi automata (`NBA`), deterministic Muller automata (`DMA`), Safra tree data structures, and computable `Fintype` / `Fin` encodings.
7. `SafraStep.lean` — Five-phase Safra transition step and deterministic Muller automaton construction (`nbaToDMA`).
8. `SafraDeterminization.lean` — Proof of Safra's determinization theorem (`nbaToDMA_accepts_iff`).
9. `WordDeterminization.lean` — Nondeterministic and deterministic parity word automata (`NPW`, `DPW`), `npwToNBA`, computable latest-appearance-record (LAR) conversion `dmaToDPW`, and computable complementation (`npwComplementToDPW`).
10. `ParityTreeAutomata.lean` — Nondeterministic parity tree automata (`NPTA`) over infinite `Γ`-branching trees, closure under union/projection/comap/intersection, and Rabin's complementation theorem (`NPTA.complement`, `NPTA.complement_accepts_iff`).
11. `ParityTreeEmptiness.lean` — Finite emptiness parity game for `NPTA`, computable emptiness decision (`NPTA.decideNonempty`), finite Moore-tree generators (`MooreTree`, `MooreTree.toDFA`, `MooreTree.isRegular_pred`), existential regular model theorem (`NPTA.exists_mooreModel_of_nonempty`), and computable model extraction (`NPTA.extractMooreModel`).
12. `TreeMSO.lean` — MSO logic over `(Γ*, (S_γ)_{γ ∈ Γ})`, prefix formula (§4), computable `msoToNPTA` translation, and Theorem 2 (Rabin's Tree Theorem).
13. `TreeMSOEncoding.lean` — MSO formulas `phiPath` (`φ_path`) and `phiTree` (`φ_tr`), including root uniqueness and second-order well-foundedness (excluding infinite trees from `φ_tr`).
14. `KBoolDecidable.lean` — MSO encodings `phiDBUTA` (`φ_T`), `phiNotDBUTA` (`φ_{¬T}`), `phiKBoolBody`/`phiKBoolSentence`, Theorem 3 (`decideKBool`, `instDecidableMemKBoolClosure`), and concrete positive/negative non-vacuity witnesses.
