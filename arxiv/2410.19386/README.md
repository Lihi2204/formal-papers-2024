# A Uniform Framework for Problems on Context-Free Grammars (`arXiv:2410.19386`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Javier Esparza, Peter Rossmanith, and Stefan Schwoon,
*"A Uniform Framework for Problems on Context-Free Grammars"* (`arXiv:2410.19386`).

Every compiled definition, lemma, algorithm, complexity bound, and application in Sections 2–5 of
`main.tex` is formalized and proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *A Uniform Framework for Problems on Context-Free Grammars*
- **Author(s)**: Javier Esparza, Peter Rossmanith, Stefan Schwoon
- **Copyright**: Copyright © 2024 Javier Esparza, Peter Rossmanith, Stefan Schwoon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19386 (`arXiv:2410.19386v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2410_19386.lean`: root export module re-exporting all submodules under
  `namespace Papers.arxiv_2410_19386`.
- `Papers/arxiv_2410_19386/Defs.lean`: core definitions (`prestar`, `nfaReaches`, `IsSaturated`,
  `PrestarStep`, `prestarNFA`, `IsExtendedCNF`, `ParseTree`/`ParseForest`, `IsUnambiguous`,
  `IsProductive`, `IsReachable`, `IsUseful`, `IsNullable`, `terminalStarLang`) and API lemmas.
- `Papers/arxiv_2410_19386/Saturation.lean`: Section 3 correctness (`prestarNFA_accepts_subset`,
  `prestar_subset_prestarNFA_accepts`, `prestarNFA_accepts_eq`, `isRegular_prestar`), saturation
  termination (`satChain_length_le`, `exists_satChain_saturated`), and Figure 1 verification
  (`exampleNFA_prestarStep_iff`, `exampleNFA_nonvacuity`).
- `Papers/arxiv_2410_19386/ExtendedCNF.lean`: Section 4 linear-size transformation to extended
  Chomsky normal form (`toExtendedCNF`, `isExtendedCNF_toExtendedCNF`,
  `toExtendedCNF_rules_card_le`, `toExtendedCNF_language_eq`) and the `|Σ| ≤ 3 |P|` symbol bound
  (`card_symbol_le_three_mul_rules`).
- `Papers/arxiv_2410_19386/WorklistAbstract.lean`: Section 4 order-independent nondeterministic
  worklist algorithm (`WorklistStep`, `worklistStep_wf`, `AbstractWorklistInv`,
  `worklist_terminal_iff_prestarStep`).
- `Papers/arxiv_2410_19386/WorklistState.lean`: Section 4 concrete data structures (`TransReason`,
  `RuleIndex`, `buildRuleIndex`, `ruleIndex_size_bounds`, `WorkState`, `pushTrans`,
  `validBinQuads`, `validBinQuads_card_le`, `ValidReason`, `ConcreteInv`, `CoreInv`,
  `FullWorkInv`).
- `Papers/arxiv_2410_19386/WorklistInit.lean`: Section 4 initialization phase (`initPairsForTerm`,
  `initWorkState`, `initWorkState_inv`, lines 1–3 of Figure 2).
- `Papers/arxiv_2410_19386/WorklistAlgorithm.lean`: Section 4 concrete worklist loop
  (`processTrans`, `runLoop`, `runPrestarWorklist`), full specification (`runPrestarWorklist_spec`),
  `O(p s²)` space bounds (`runPrestarWorklist_space_bounds`), `validBinQuads`-parameterized and
  `O(p s³)` time bounds (`runPrestarWorklist_totalOps_le_via_binQuads`,
  `runPrestarWorklist_time_cubic`), and acyclic parsing extraction
  (`reconstructDerivation_of_mem`).
- `Papers/arxiv_2410_19386/Applications.lean`: Section 5 applications — membership (`wordNFA`,
  `mem_language_iff_mem_prestar_word`), quadratic `O(p (n + 1)²)` time for unambiguous grammars
  (`unambiguous_binary_decomposition`, `unambiguous_validBinQuads_card_le`,
  `unambiguous_wordNFA_time_quadratic`), parsing (`parse_word_from_worklist`), useless/productive/
  reachable variables (`terminalStarNFA`, `reachableNFA`, `isProductive_iff_mem_prestar`,
  `isReachable_iff_mem_prestar`, `isUseful_iff_productive_and_reachable`, `trimUseless`,
  `trimUseless_language_eq`), emptiness and regular containment
  (`language_eq_zero_iff_not_mem_prestar`, `language_subset_iff_not_mem_prestar_compl`), and
  nullable variables (`epsNFA`, `isNullable_iff_mem_prestar_one`).
- `Papers/arxiv_2410_19386/Finiteness.lean`: Section 5 finiteness decision procedure — complete
  self-contained proof of Hopcroft–Ullman Theorem 6.6 and the 4-state `pre*` reduction
  (`finitenessLang`, `finitenessNFA`, `finitenessNFA_accepts`,
  `language_infinite_iff_exists_useful_prestar_finiteness`,
  `language_infinite_iff_exists_prestar_finiteness_of_useful`,
  `mem_prestar_finiteness_iff_prestarStep`) plus concrete intended-domain joint non-vacuity
  witnesses (`witnessUnambigGrammar`, `witnessUnambigGrammar_joint_nonvacuity`).

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2410_19386` |
| :--- | :--- |
| §2 `pre*(L)` definition (`main.tex:225-226`) | `prestar`, `mem_prestar_iff`, `le_prestar`, `prestar_prestar` |
| §3 Saturation rule & `A_{pre*}` (`main.tex:254-266`) | `IsSaturated`, `PrestarStep`, `prestarNFA`, `isSaturated_prestarNFA`, `prestarStep_minimal` |
| §3 Saturation termination (`main.tex:262-265`) | `SingleSatAddition`, `SatChain`, `satChain_length_le`, `exists_satChain_saturated` |
| Figure 1 (`f:example`, `main.tex:267-310`) | `exampleGrammar`, `exampleNFA`, `exampleSaturatedStep`, `exampleNFA_prestarStep_iff`, `exampleNFA_nonvacuity` |
| Lemma 1 (`l:pre1`, `main.tex:320-348`) | `prestarStep_and_path_exists_derives`, `prestarNFA_accepts_subset` |
| Lemma 2 (`l:pre2`, `main.tex:350-372`) | `prestar_subset_prestarNFA_accepts`, `prestarNFA_accepts_eq`, `isRegular_prestar` |
| §4 Extended CNF & linear blowup (`main.tex:377-387`) | `IsExtendedCNF`, `toExtendedCNF`, `isExtendedCNF_toExtendedCNF`, `toExtendedCNF_rules_card_le`, `toExtendedCNF_language_eq` |
| §4 Symbol bound `\|Σ\| ≤ 3 \|P\|` (`main.tex:472`) | `AllSymbolsOccur`, `card_symbol_le_three_mul_rules` |
| §4 Figure 2 (`algorithm_prestar`, `main.tex:388-463`) | `WorklistStep`, `worklistStep_wf`, `AbstractWorklistInv`, `worklist_terminal_iff_prestarStep` |
| §4 Rule indices `B_chain`, `B_front`, `C_back` (`main.tex:486-494`) | `RuleIndex`, `buildRuleIndex`, `ruleIndex_size_bounds` |
| §4 Concrete worklist, `O(p s²)` space & `O(p s³)` time (`main.tex:464-512`) | `runPrestarWorklist`, `runPrestarWorklist_spec`, `runPrestarWorklist_space_bounds`, `runPrestarWorklist_totalOps_le_via_binQuads`, `runPrestarWorklist_time_cubic` |
| §5 Membership (`main.tex:521-528`) | `wordNFA`, `wordNFA_accepts`, `mem_language_iff_mem_prestar_word`, `mem_language_iff_prestarStep_word` |
| §5 Unambiguous grammars `O(p (n + 1)²)` (`main.tex:529-546`) | `IsUnambiguous`, `unambiguous_binary_decomposition`, `unambiguous_validBinQuads_card_le`, `unambiguous_wordNFA_time_quadratic` |
| §5 Parsing via transition annotations (`main.tex:548-558`) | `TransReason`, `ValidReason`, `reconstructDerivation_of_mem`, `parse_word_from_worklist` |
| §5 Useless, productive & reachable variables (`main.tex:559-581`) | `terminalStarNFA`, `isProductive_iff_mem_prestar`, `reachableNFA`, `isReachable_iff_mem_prestar`, `isUseful_iff_productive_and_reachable`, `trimUseless`, `trimUseless_language_eq` |
| §5 Emptiness & regular containment (`main.tex:582-592`) | `language_eq_zero_iff_not_mem_prestar`, `language_subset_iff_not_mem_prestar_compl` |
| §5 Finiteness & Hopcroft–Ullman Thm 6.6 (`main.tex:593-605`) | `finitenessLang`, `finitenessNFA`, `finitenessNFA_card_states`, `finitenessNFA_accepts`, `language_infinite_iff_exists_useful_prestar_finiteness`, `language_infinite_iff_exists_prestar_finiteness_of_useful`, `mem_prestar_finiteness_iff_prestarStep` |
| §5 Nullable variables (`main.tex:606-614`) | `epsNFA`, `epsNFA_accepts`, `isNullable_iff_mem_prestar_one`, `isNullable_iff_prestarStep` |

## Upstream Library Reuse

- **`Mathlib`**: `ContextFreeGrammar`, `ContextFreeRule`, `ContextFreeGrammar.Produces`,
  `ContextFreeGrammar.Derives`, `ContextFreeGrammar.language`, `Symbol`, `NFA`, `NFA.evalFrom`,
  `NFA.accepts`, `NFA.toDFA`, `Language`, `Language.IsRegular`, `Language.map`, `Finset`, `Fintype`.
- **`CslibFrontier`**: `CslibFrontier.Foundations.Computability.ContextFreeGrammar`
  (`ContextFreeGrammar.Derives.append`, `ContextFreeGrammar.Derives.append_split`,
  `ContextFreeGrammar.derives_map_terminal_iff`, `ContextFreeGrammar.produces_nonterminal_iff`,
  `ContextFreeGrammar.derives_nonterminal_iff`).
