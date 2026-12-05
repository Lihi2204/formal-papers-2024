# Attributed Tree Transducers for Partial Functions (`arXiv:2406.06141`)

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Sebastian Maneth and Martin Vu, *Attributed Tree Transducers for Partial Functions* (`arXiv:2406.06141`). All definitions, auxiliary cited results (including Propositions 1–3, closure of regular look-arounds under composition, and regular range restriction), observations, lemmas, main theorems, and corollary are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Attributed Tree Transducers for Partial Functions*
- **Author(s)**: Sebastian Maneth, Martin Vu
- **Copyright**: Copyright © 2024 Sebastian Maneth, Martin Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06141 (`arXiv:2406.06141`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2406_06141` and are exported through `Papers/arxiv_2406_06141.lean`:

- `Papers/arxiv_2406_06141/RankedTree.lean` — Ranked alphabets (`RankedAlphabet`), ranked trees (`RankedTree`), leaf-annotated trees (`LeafTree`), node addresses, subtree lookup/substitution, and binary relation primitives (`IsFunctionalRel`, `relDom`, `relRange`, `IsUniformizer`, `relComp`).
- `Papers/arxiv_2406_06141/TreeAutomata.lean` — Deterministic bottom-up and nondeterministic top-down finite tree automata (`BottomUpTreeAutomaton`, `NondetTopDownTreeAutomaton`, `IsRegularTreeLang`), bottom-up and top-down relabelings (`BottomUpRelabeling`, `TopDownRelabeling`), regular look-arounds (`LookAround`), closure of look-arounds under composition (`LookAround.comp`, `LookAround.translation_comp`), regular preimages, and regular range restriction for top-down relabelings (`TopDownRelabeling.restrictRange`).
- `Papers/arxiv_2406_06141/ATT.lean` — Possibly circular, nondeterministic attributed tree transducers (`ATT`), single-step and compositional step-counted derivations (`ATT.Step`, `ATT.DerivesN`), realization of top-down relabelings as inherited-free ATTs (`TopDownRelabeling.toATT`), transducers with regular look-ahead (`ATTR`) and regular look-around (`ATTU`), and Example 1 (`example1ATT`, `example1ATT_translation`, `example1ATT_f_e_e`).
- `Papers/arxiv_2406_06141/RootAndDomain.lean` — Proposition 1 (`ATT.toDetRoot`, `ATT.hasDeterministicRoot_toDetRoot`, `ATT.translation_toDetRoot`), Proposition 2 (`ATT.domainAutomaton`, `ATT.isRegularTreeLang_dom`, `ATTU.domainAutomaton`, `ATTU.isRegularTreeLang_dom`), and regular range restriction for `ATT` and `ATTU` (`ATT.restrictRange`, `ATTU.restrictRange`).
- `Papers/arxiv_2406_06141/TopDownUniformizer.lean` — Proposition 3 (`ATT.topDownUniformizer`, `ATT.exists_topDown_uniformizer`) and its specialization producing a regular look-around uniformizer for any nondeterministic top-down relabeling (`TopDownRelabeling.uniformizerLookAround`, `TopDownRelabeling.exists_uniformizer_lookAround`).
- `Papers/arxiv_2406_06141/UniformTranslation.lean` — Explicit finite translations (`ATT.Translation`), productive and non-productive cycles, uniformity, automatic cycle-freeness of uniform translations (`ATT.Translation.isCycleFree_of_isUniform`), Observations 1 and 2, Lemmas 1–3, and Theorem 1 (`ATT.exists_dattu_uniformizer`).
- `Papers/arxiv_2406_06141/MainResults.lean` — Theorem 2 (`ATTU.uniformizer`, `ATTU.exists_dattu_uniformizer`), $n$-step compositions of $att^U$s (`ATTUChain`), domain regularity and uniformization for arbitrary $n$-compositions (`ATTUChain.isRegularTreeLang_dom`, `ATTUChain.exists_dattu_chain_uniformizer`), Theorem 3 (`ATTUChain.exists_equiv_dattu_chain_of_isFunctional`) with its counterexample when functionality is omitted (`final_result_counterexample_nonfunctional`), Theorem 4 (`compATTUClass_inter_functional_eq_compDATTUClass`), Corollary 1 (`ATT.exists_equiv_dattu_of_isFunctional`, `ATTU.exists_equiv_dattu_of_isFunctional`), and concrete witnesses (`witness_circular_nondet_uniformizer`, `witness_two_step_functional_chain`).

## Formalized Results (1:1 Mapping)

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Example 1 (L310–334) | `example1ATT`, `example1ATT_isDeterministic`, `example1ATT_translation`, `example1ATT_f_e_e` | `ATT.lean` |
| Proposition 1 (L499–503) | `ATT.toDetRoot`, `ATT.hasDeterministicRoot_toDetRoot`, `ATT.translation_toDetRoot` | `RootAndDomain.lean` |
| Proposition 2 (L510–512) | `ATT.isRegularTreeLang_dom`, `ATTU.isRegularTreeLang_dom` | `RootAndDomain.lean` |
| Observation 1 (L546–548) | `ATT.exists_cycleFree_translation` | `UniformTranslation.lean` |
| Observation 2 (L576–578) | `ATT.exists_cycleFree_uniform_translation` | `UniformTranslation.lean` |
| Lemma 1 (L650–652) | `ATT.uniformTranslation_subset`, `ATT.dom_uniformTranslation` | `UniformTranslation.lean` |
| Lemma 2 (L773–775) | `ATT.uniformTranslation_eq_simulatingComp` | `UniformTranslation.lean` |
| Proposition 3 (L842–845) | `ATT.topDownUniformizer`, `ATT.isUniformizer_topDownUniformizer`, `ATT.exists_topDown_uniformizer` | `TopDownUniformizer.lean` |
| Top-down relabeling uniformizer (L865–867) | `TopDownRelabeling.uniformizerLookAround`, `TopDownRelabeling.isUniformizer_uniformizerLookAround`, `TopDownRelabeling.exists_uniformizer_lookAround` | `TopDownUniformizer.lean` |
| Lemma 3 (L939–941) | `ATT.uniformizerDetRoot`, `ATT.isDeterministic_uniformizerDetRoot`, `ATT.isUniformizer_uniformizerDetRoot` | `UniformTranslation.lean` |
| Theorem 1 (L965–967) | `ATT.exists_dattu_uniformizer` | `UniformTranslation.lean` |
| Look-around closure under composition (L985–990) | `LookAround.comp`, `LookAround.translation_comp` | `TreeAutomata.lean` |
| Theorem 2 (L995–997) | `ATTU.uniformizer`, `ATTU.isDeterministic_uniformizer`, `ATTU.isUniformizer_uniformizer`, `ATTU.exists_dattu_uniformizer` | `MainResults.lean` |
| Theorem 3 (L1015–1018; see Formalization Notes) | `ATTUChain.exists_dattu_chain_uniformizer`, `ATTUChain.exists_equiv_dattu_chain_of_isFunctional`, `final_result_counterexample_nonfunctional` | `MainResults.lean` |
| Theorem 4 (L1081–1083) | `compATTUClass_inter_functional_eq_compDATTUClass` | `MainResults.lean` |
| Corollary 1 (L1088–1090) | `ATT.exists_equiv_dattu_of_isFunctional`, `ATTU.exists_equiv_dattu_of_isFunctional` | `MainResults.lean` |

## Formalization Notes

- **Functionality hypothesis in Theorem 3 (Section 6, `main.tex:1015-1018`, `arXiv:2406.06141`)**: The literal statement of Theorem 3 in `main.tex:1015-1018` reads *"Let $C$ be a composition of $n$ $atts^U$. Then $datts^U$ $D_1,\dots, D_n$ can be constructed such that $C$ and the composition of $D_1,\dots, D_n$ are equivalent,"* omitting the requirement that the composition $C$ realize a partial function. Throughout the rest of `arXiv:2406.06141`—including the abstract (`main.tex:64`), introduction (`main.tex:178`), Section 4 (`main.tex:516`), the opening sentence of the proof of Theorem 3 (`main.tex:1049`), Theorem 4 (`main.tex:1081-1083`), and the Conclusion (`main.tex:1104-1108`)—functionality of $C$ is explicitly assumed. Because every composition of deterministic $att^U$s realizes a partial function (`ATTUChain.isFunctionalRel_of_isDeterministic`), the unconditioned literal statement does not hold already for $n = 1$: `Papers.arxiv_2406_06141.final_result_counterexample_nonfunctional` gives an explicit nonempty 1-step `ATTUChain` (`nonfuncCounterexampleChain`) with no equivalent deterministic `ATTUChain`. In the formalization, we prove:
  1. the unconditioned uniformization result `Papers.arxiv_2406_06141.ATTUChain.exists_dattu_chain_uniformizer` for every $n$-step composition of $att^U$s,
  2. the sharpened Theorem 3 `Papers.arxiv_2406_06141.ATTUChain.exists_equiv_dattu_chain_of_isFunctional` assuming `IsFunctionalRel C.translation` (with non-vacuity witness `Papers.arxiv_2406_06141.witness_two_step_functional_chain` for $n = 2$), and
  3. Theorem 4 (`compATTUClass_inter_functional_eq_compDATTUClass`) and Corollary 1 (`ATT.exists_equiv_dattu_of_isFunctional`, `ATTU.exists_equiv_dattu_of_isFunctional`).
- **Cited external results proved directly**: All five background results cited in the paper—Proposition 1 (deterministic root-marker rules), Proposition 2 (domain regularity of $att$/$att^U$), Proposition 3 (Engelfriet 1978 uniformization of top-down tree transducers and top-down relabelings), closure of regular look-arounds under composition (Engelfriet 1977 / Baker 1978), and regular range restriction for top-down relabelings and $att$/$att^U$s—are proved directly in Lean under standard Lean axioms without introducing any extra axioms.
