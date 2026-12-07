# On State Complexity for Subword-Closed Languages (`arXiv:2407.10355`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jérôme Guyot's preprint *On state complexity for subword-closed languages*
(compiled LaTeX title in `main.tex`: *On the State Complexity of Square Root and Substitution for
Subword-Closed Languages*), proving all compiled definitions, lemmas, propositions, theorems,
corollaries, and appendix constructions in `namespace Papers.arxiv_2407_10355` strictly under
standard Lean axioms.

## Source & Attribution

- **Title**: *On state complexity for subword-closed languages*
- **Author(s)**: Jérôme Guyot
- **Copyright**: Copyright © 2024 Jérôme Guyot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10355 (`arXiv:2407.10355v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit open conjectures (formalized purely as `Prop` definitions, not axioms):**
  - `Papers.arxiv_2407_10355.sqrtDownClosureConjecture` (Section 2.2, `main.tex:539-544`)
  - `Papers.arxiv_2407_10355.singularSubstConjecture` (Section 3, `main.tex:944-946`)

## Upstream Reuse

The formalization builds directly on canonical `Mathlib` and `Cslib` carriers rather than
duplicating standard automata or well-quasi-order infrastructure:

- **Mathlib**: `Language`, `Language.leftQuotient`, `Language.IsRegular`, `RegularExpression`,
  `List.Sublist`, and Higman's lemma (`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`).
- **Cslib**: `Cslib.Computability.Languages.RegularLanguage` (`IsRegular.{zero,one,top,add,mul,kstar,compl,char,iSup,iff_dfa,iff_nfa,iff_epsilon_nfa,iff_regex}`),
  `Cslib.Computability.Languages.MyhillNerode` (`Language.nerodeEquiv`, `Language.nerodeQuotient`,
  `Language.minimalDA`), `Cslib.Computability.Automata.DA.Basic`,
  `Cslib.Computability.Automata.NA.Basic`, and `Cslib.Computability.Automata.EpsilonNA.Basic`.

## Module Structure & Theorem Inventory

Library modules under `Papers/arxiv_2407_10355/` (`namespace Papers.arxiv_2407_10355`):

| Module | Paper Section | Key Declarations (`Papers.arxiv_2407_10355.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | §1 (`main.tex:209-373`), App. A (`1139-1151`) | `downClosure`, `upClosure`, `IsDownwardClosed`, `IsUpwardClosed`, `shuffle`, `upClosure_eq_shuffle_top`, `wellQuasiOrdered_sublist`, `isRegular_of_isUpwardClosed`, `isRegular_of_isDownwardClosed`, `quotientSet`, `quotientComplexity`, `stateComplexity_eq_quotientComplexity`, `quotientComplexity_eq_card_nerodeQuotient`, `stateComplexity_eq_minimal_da_card`, `quotientComplexity_downClosure_singleton`, `leftQuotient_anti_of_isDownwardClosed`, `zero_mem_quotientSet_iff_of_isDownwardClosed`, `IsDividingSet`, `dividingSet_card_le_quotientComplexity` |
| `RootUpward.lean` | §2.1 (`main.tex:375-431`), App. A (`1153-1218`) | `wordPow`, `rootLang`, `sqrtLang`, `starRootLang`, `isUpwardClosed_rootLang`, `isUpwardClosed_starRootLang`, `two_pow_le_quotientComplexity_rootLang_upClosure`, `two_pow_le_quotientComplexity_starRootLang_upClosure`, `quotientComplexity_rootLang_one_upClosure`, `prop_2_n_quotients_counterexample_k_eq_one`, `leftQuotient_rootLang_upClosure_ne_of_inter_ne`, `quotient_diff_alph_sqrt_counterexample`, `isDividingSet_sqrt_step`, `better_dividing_set_counterexample`, `sqrtDividingSet_spec`, `sqrtDividingRec_closed_form`, `pell_lower_bound_quotientComplexity_sqrt_upClosure` |
| `CutShuffle.lean` | App. A (`main.tex:1220-1261`) | `cutShuffle`, `upClosure_cutShuffle_eq_sqrt_upClosure`, `cutShuffle_eq_minimal_sqrt_upClosure`, `shuffleList`, `card_cutShuffle_distinctWord` |
| `RootDownward.lean` | §2.2 (`main.tex:433-491`) | `isDownwardClosed_rootLang`, `isDownwardClosed_sqrtLang`, `isDownwardClosed_starRootLang`, `IsConjugate`, `conjugateOf`, `cubeWord`, `example_conjugate_babar`, `mem_sqrt_downClosure_cubeWord_iff`, `cyclicArc`, `quotientComplexity_sqrt_downClosure_cubeWord` |
| `RootDownwardMax.lean` | §2.2 (`main.tex:493-551`) | `quotientComplexity_sqrt_downClosure_map`, `sqrt_downClosure_filter_of_count_le_one`, `exists_append_two_lt_quotientComplexity_sqrt`, `alphaOn`, `alpha`, `alphaOn_eq_alpha`, `alpha_mono`, `alpha_lt_add_two`, `quotientComplexity_sqrt_lt_alpha_of_two_unique`, `quotientComplexity_sqrt_lt_alphaOn_of_two_unique`, `wordU`, `length_wordU`, `sqrtDownClosureConjecture` |
| `Substitution.lean` | §3 (`main.tex:552-685`) | `substWord`, `subst`, `singleSubst`, `wordSubst`, `isDownwardClosed_subst`, `isRegular_subst_of_isDownwardClosed`, `downClosure_subst`, `avoidLang`, `boundedCountLang`, `quotientComplexity_boundedCountLang`, `quotientComplexity_exp_lower_bound_subst`, `example_exp_subst_easy`, `singleSubst_downClosure_singleton`, `quotientComplexity_singleSubst_downClosure_singleton`, `epsPart`, `leftQuotient_mul_char`, `leftQuotient_mul_char_of_isDownwardClosed`, `singleSubst_zero_eq_one_of_isDownwardClosed` |
| `SRE.lean` | §3 (`main.tex:687-846`) | `Atom`, `AtomProduct`, `SRE`, `IsDirected`, `isDownwardClosed_iff_exists_sre`, `isDownwardClosed_and_directed_nonempty_iff_exists_atomProduct`, `sre_empty_sum_one_counterexample`, `directed_not_product_counterexample`, `IsSuffixProduct`, `leftQuotient_atomProduct_eq_suffix`, `quotientSet_letterProduct_eq`, `quotients_of_products_counterexample`, `two_quotients_for_ideals`, `leftQuotient_singleSubst_nil`, `leftQuotient_singleSubst_char`, `leftQuotient_singleSubst_atomProduct_char` |
| `SubstitutionBounds.lean` | §3 (`main.tex:851-998`) | `isDownwardClosed_singleSubst`, `singleSubst_add_one_eq`, `exists_psi_pair_of_disjoint`, `remark_plus_counterexample`, `psi_pair_ne_zero_of_ne_zero`, `quotientComplexity_singleSubst_le_of_disjoint`, `upperbound_replace_diff_empty_counterexample`, `quotientComplexity_subst_le_of_pairwiseDisjoint`, `singularSubstConjecture`, `exists_psi_pair_of_atomProduct`, `quotientComplexity_singleSubst_atomProduct_le` |
| `SubstitutionComm.lean` | §3.1 (`main.tex:1001-1113`) | `alphabetPlusEps`, `alphabetCharLang`, `HasNoStarContaining`, `quotientSet_singleSubst_comm`, `quotientSet_letterCons_eq`, `lemme_R_rho_counterexample`, `example_not_pointwise_comm`, `quotientComplexity_singleSubst_downClosure_alphabet_le` |
| `AppendicesBC.lean` | App. B & C (`main.tex:1263-1308`) | `substENFA`, `language_substENFA`, `isRegular_singleSubst`, `isRegular_subst`, `quotientComplexity_mul_le_of_isUpwardClosed`, `quotientComplexity_pow_le_of_isUpwardClosed`, `atLeastCountLang`, `exists_upwardClosed_pow_tight`, `witness_upwardClosed_pow`, `witness_singleSubst_disjoint`, `witness_singleSubst_atomProduct_and_comm`, `witness_rootDownwardMax` |

## Formalization Notes

During formalization of `arXiv:2407.10355` (`main.tex`), six
boundary/statement refinements were identified. For each item below, the formalization includes
both a compiling counterexample theorem showing why the literal wording fails as stated and the
repaired theorem carrying all downstream arguments through unchanged under standard Lean axioms.

1. **Boundary `k = 1` in Proposition `prop-2-n-quotients` (`main.tex:412-415`)**:
   The statement allows any $k \in \mathbb{N}_{>0}$ (or $k = *$), claiming
   $\kappa(\sqrt[k]{\uparrow(V_n)}) \ge 2^n$. At $k = 1$, $\sqrt[1]{\uparrow(V_n)} = \uparrow(V_n)$
   has quotient complexity $n + 1 < 2^n$ for $n \ge 2$ (witnessed by
   `Papers.arxiv_2407_10355.prop_2_n_quotients_counterexample_k_eq_one` at $n = 2, k = 1$, and
   general formula `Papers.arxiv_2407_10355.quotientComplexity_rootLang_one_upClosure`). The bound
   holds for all $k \ge 2$ (`Papers.arxiv_2407_10355.two_pow_le_quotientComplexity_rootLang_upClosure`)
   and for the star-root $\sqrt[*]{\uparrow(V_n)}$
   (`Papers.arxiv_2407_10355.two_pow_le_quotientComplexity_starRootLang_upClosure`).

2. **Empty-sum convention and nonemptiness in SRE/ideal characterization (`main.tex:696, 715`)**:
   Defining the empty SRE sum as $\{\varepsilon\}$ excludes the empty downward-closed language
   $\emptyset$, and calling a language an ideal solely when it is directed includes $\emptyset$ and
   non-downward-closed singletons such as $\{[a]\}$ (witnessed by
   `Papers.arxiv_2407_10355.sre_empty_sum_one_counterexample` and
   `Papers.arxiv_2407_10355.directed_not_product_counterexample`). Defining the empty SRE sum as
   $\emptyset$ and characterizing products as nonempty directed downward-closed languages yields the
   exact equivalences `Papers.arxiv_2407_10355.isDownwardClosed_iff_exists_sre` and
   `Papers.arxiv_2407_10355.isDownwardClosed_and_directed_nonempty_iff_exists_atomProduct`.

3. **Reverse inclusion in Lemma `quotients of products` (`main.tex:730-734`)**:
   The lemma states $\mathcal{R}(I) = \{I' \mid I' \text{ suffix product of } I\} \cup \{\emptyset\}$
   for an arbitrary product of atoms $I$. When $I$ contains a star-atom, e.g.
   $I = \{0\}^*(1 + \varepsilon)$, the suffix product $1 + \varepsilon$ is not a quotient of $I$
   (and $\emptyset \notin \mathcal{R}(\Sigma^*)$), as witnessed by
   `Papers.arxiv_2407_10355.quotients_of_products_counterexample`. What holds in general is the
   forward inclusion (`Papers.arxiv_2407_10355.leftQuotient_atomProduct_eq_suffix`), while exact
   equality holds for letter-atom products (`Papers.arxiv_2407_10355.quotientSet_letterProduct_eq`),
   which suffices for Corollary `two_quotients_for_ideals`
   (`Papers.arxiv_2407_10355.two_quotients_for_ideals`) and all subsequent results.

4. **Empty-$K$ edge case in Theorem `upperbound_replace_diff` (`main.tex:883-887`), Corollary (`main.tex:923-929`), and Theorem `thm_productstate` (`main.tex:975-980`)**:
   When $L = \Sigma^*$ and $K = \emptyset$ on a 1-letter alphabet $\Sigma = \{a\}$, $\kappa(L) = 1$,
   $\kappa(K) = 1$, and $\Sigma(L) \cap \Sigma(K) = \emptyset$, yet
   $L^{a \leftarrow \emptyset} = \{\varepsilon\}$ has $\kappa(L^{a \leftarrow \emptyset}) = 2 > 1 \cdot 1$
   (witnessed by `Papers.arxiv_2407_10355.upperbound_replace_diff_empty_counterexample`). Adding
   the hypothesis $K \neq \emptyset$ (or $L \neq \Sigma^*$) repairs all three bounds unconditionally
   (`Papers.arxiv_2407_10355.quotientComplexity_singleSubst_le_of_disjoint`,
   `Papers.arxiv_2407_10355.quotientComplexity_subst_le_of_pairwiseDisjoint`, and
   `Papers.arxiv_2407_10355.quotientComplexity_singleSubst_atomProduct_le`).

5. **Star-atom case in Lemma `lemme_R_rho` (`main.tex:1006-1013`)**:
   Writing $I = \alpha_0 I'$ with $\alpha_0$ an arbitrary atom not containing $a^*$, the lemma
   claims $\mathcal{R}(I) = \{I\} \cup \mathcal{R}(I')$ and
   $\mathcal{R}(\rho(I)) = \{\rho(I)\} \cup \mathcal{R}(\rho(I'))$. For a star-atom
   $\alpha_0 = \{1\}^*$ with $I' = (2 + \varepsilon)$ and $a = 0$, $I' \in \mathcal{R}(I') \setminus \mathcal{R}(I)$
   and $\rho(I') \in \mathcal{R}(\rho(I')) \setminus \mathcal{R}(\rho(I))$
   (`Papers.arxiv_2407_10355.lemme_R_rho_counterexample`). The lemma holds as stated when
   $\alpha_0$ is a letter-atom (`Papers.arxiv_2407_10355.quotientSet_letterCons_eq`), and
   downstream Proposition `prop_commmmmute` (`main.tex:1040-1075`) is nonetheless proved in full
   generality—including star-atoms $B^*$ with $a \notin B$—via direct induction in
   `Papers.arxiv_2407_10355.quotientSet_singleSubst_comm`.

6. **Appendix A dividing-set propositions `quotient_diff_alph_sqrt` (`main.tex:1153-1157`) and `better_dividing_set_sqrt_down` (`main.tex:1169-1175`)**:
   The first proposition omits the condition $\Sigma(u) \cap \Sigma(V_n) \neq \Sigma(v) \cap \Sigma(V_n)$
   (if a letter outside $\Sigma(V_n)$ distinguishes $\Sigma(u)$ and $\Sigma(v)$, their quotients
   coincide, witnessed by `Papers.arxiv_2407_10355.quotient_diff_alph_sqrt_counterexample`). In
   the second proposition, the naive union $\mathcal{F}_{n+1} = \mathcal{F}_n \cup \mathcal{F}_n a_{n+1} \cup \dots$
   collides when $a_{n+1}$ is appended to arbitrary words without tracking prefixes (witnessed by
   `Papers.arxiv_2407_10355.better_dividing_set_counterexample`). Restricting to the alphabet
   intersection (`Papers.arxiv_2407_10355.leftQuotient_rootLang_upClosure_ne_of_inter_ne`) and
   constructing the three disjoint blocks over $V_n$ via the prefix-controlled step
   (`Papers.arxiv_2407_10355.isDividingSet_sqrt_step`, `Papers.arxiv_2407_10355.sqrtDividingSet_spec`)
   recovers the exact Pell recurrence and the paper's lower bound
   `(1/√2 - 1/4)(√2 + 1)^n` (`Papers.arxiv_2407_10355.pell_lower_bound_quotientComplexity_sqrt_upClosure`).

Additional proof-detail notes (statements true as stated, no counterexample needed):

- In Section 1 Remark (`main.tex:359-362`), $\emptyset \in \mathcal{R}(L) \iff L \neq \Sigma^*$ is
  stated in the context of downward-closed languages and formalized as
  `Papers.arxiv_2407_10355.zero_mem_quotientSet_iff_of_isDownwardClosed` (for comparison,
  `Papers.arxiv_2407_10355.not_zero_mem_quotientSet_upClosure_singleton` shows $\emptyset \notin \mathcal{R}(\uparrow(w))$
  even for nonempty $w$).
- In Section 2.2 (`main.tex:521`), the proof of $\alpha(n) < \alpha(n + 2)$ picks a word $u$ with
  $\sqrt{\downarrow(w)}/u = \{\varepsilon\}$; choosing $u$ of maximal length in $\sqrt{\downarrow(w)}$
  guarantees $u$ also cannot be extended in $\sqrt{\downarrow(w c c)}$
  (`Papers.arxiv_2407_10355.exists_append_two_lt_quotientComplexity_sqrt`,
  `Papers.arxiv_2407_10355.alpha_lt_add_two`).
- In Section 2.2 (`main.tex:537`), the conjectured maximizing word family
  $U_n = V_{\lceil n/3 \rceil} V_{\lceil n/3 \rceil} V_{n - 2\lceil n/3 \rceil}$ has nonnegative third
  index precisely for $n \ge 2$ (`Papers.arxiv_2407_10355.wordU`,
  `Papers.arxiv_2407_10355.sqrtDownClosureConjecture`).
- In Section 3 Corollary (`main.tex:923-929`), `Papers.arxiv_2407_10355.quotientComplexity_subst_le_of_pairwiseDisjoint`
  takes the product strictly over `a ∈ Σ(L)` (`(Set.toFinite (langAlphabet L)).toFinset`)
  so target-only letters do not introduce spurious factors into the upper bound.
