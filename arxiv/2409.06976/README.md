# 5' -> 3' Watson-Crick Automata accepting Necklaces (`arXiv:2409.06976v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Benedek Nagy, *"5' -> 3' Watson-Crick Automata accepting
Necklaces"* (`arXiv:2409.06976v1`, DOI: `https://doi.org/10.4204/EPTCS.407.12`).

All 19 numbered statements (2 Lemmas, 7 Propositions, 10 Theorems) and both Examples from the
compiled source `main.tex` are formalized without `sorry` under standard Lean axioms. For Example 2
(`main.tex:577`), the literal formula omits one conjugate family and is not closed under cyclic
shift; we prove both the refutation of the literal formula and all claimed properties for the
repaired necklace language strongly accepted by the sensing **F1** automaton of `main.tex:572-576`
(see `## Formalization Notes`).

## Source & Attribution

- **Title**: *5' -> 3' Watson-Crick Automata accepting Necklaces*
- **Author(s)**: Benedek Nagy
- **Copyright**: Copyright © 2024 Benedek Nagy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06976v1 (`arXiv:2409.06976v1`); DOI: https://doi.org/10.4204/EPTCS.407.12
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2409_06976` and are re-exported by
`Papers/arxiv_2409_06976.lean`.

- `Papers/arxiv_2409_06976/Defs.lean`: Necklaces (`List.IsRotated`), necklace languages, cyclic
  closure and interior, linear grammars (`ContextFreeGrammar` from `Mathlib`), sensing
  $5' \to 3'$ Watson-Crick finite automata (`SensingWKAutomaton`), the 9 restriction modes
  (`*`, `S`, `1`, `F`, `N`, `FS`, `F1`, `NS`, `N1`), ordinary/weak/strong acceptance classes
  ($\mathcal{L}_x$, $\mathcal{W}_x$, $\mathcal{S}_x$), and necklace patterns (`IsPattern`,
  `PatternFitsConjugate`, `PatternFitsAt`).
- `Papers/arxiv_2409_06976/LinearEquivalence.lean`: Full proof of the preliminary equivalence
  $\mathcal{L}_{LIN} = \mathcal{L}_* = \mathcal{L}_S = \mathcal{L}_1$ (reusing
  `CslibFrontier.Foundations.Computability.ContextFreeGrammar`).
- `Papers/arxiv_2409_06976/CyclicClosure.lean`: Proof that the cyclic closure of every linear
  language is context-free, a linear pumping lemma, and Propositions 1–3.
- `Papers/arxiv_2409_06976/WeakHierarchy.lean`: Shared power-block characterization, Proposition 4,
  and Theorems 1–4 of the weak acceptance hierarchy.
- `Papers/arxiv_2409_06976/WeakHierarchyTop.lean`: Theorems 5 and 6 completing the weak acceptance
  hierarchy (Figure 4).
- `Papers/arxiv_2409_06976/StrongHierarchy.lean`: Propositions 5–7, Lemmas 1–2, Theorems 7–10, and
  the remaining weak inclusions of the strong acceptance hierarchy (Figure 5).
- `Papers/arxiv_2409_06976/StrongExamples.lean`: Example 1, Example 2 (disproof of the literal
  `main.tex:577` formula, repaired sensing **F1** automaton and language, context-freeness,
  non-linearity, and non-regularity via `Mathlib.Computability.DFA.pumping_lemma`), and concrete
  non-vacuity witnesses on `Fin 2` and `Fin 3`.

## Statement Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2409_06976` | Notes |
| :--- | :--- | :--- |
| Preliminaries: $\mathcal{L}_{LIN} = \mathcal{L}_* = \mathcal{L}_S = \mathcal{L}_1$ (`main.tex:225-233, 270, 580`) | `linearLanguages_eq_wkLanguages_star`, `wkLanguages_star_eq_simple`, `wkLanguages_simple_eq_oneLimited` | Proved unconditionally for arbitrary `T : Type u` |
| Proposition 1 (`main.tex:243-250`) | `proposition1_weak_eq_cyclicClosure`, `proposition1_weakStar_eq_cyclicClosure_linear` | Holds for all restriction modes and arbitrary `T` |
| Proposition 2 (`main.tex:255-259`) | `proposition2_weakStar_subset_contextFree`, `proposition2_weakStar_ssubset_contextFree`, `proposition2_weakStar_incomparable_linear` | Weak inclusion for all `T`; properness and incomparability for `[Nontrivial T]` |
| Proposition 3 (`main.tex:271-273`) | `proposition3_weak_top_eq` | $\mathrm{cycl}(\mathcal{L}_{LIN}) = \mathcal{W}_* = \mathcal{W}_S = \mathcal{W}_1$ |
| Proposition 4 (`main.tex:282-290`) | `prop4Automaton`, `proposition4_weak_N1_example` | Exact sensing **N1** automaton and two-block language |
| Theorem 1 (`main.tex:295-328`) | `theorem1_weak_N1_ssubset_F1`, `theorem1_weak_N1_ssubset_NS` | $\mathcal{W}_{N1} \subsetneq \mathcal{W}_{F1}$ and $\mathcal{W}_{N1} \subsetneq \mathcal{W}_{NS}$ for `[Nontrivial T]` |
| Theorem 2 (`main.tex:331-355`) | `theorem2_weak_NS_ssubset_N`, `theorem2_weak_NS_ssubset_FS` | $\mathcal{W}_{NS} \subsetneq \mathcal{W}_{N}$ and $\mathcal{W}_{NS} \subsetneq \mathcal{W}_{FS}$ for `[Nontrivial T]` |
| Theorem 3 (`main.tex:358-369`) | `evenUnaryAutomaton_spec`, `theorem3_weak_F1_ssubset_FS` | $\mathcal{W}_{F1} \subsetneq \mathcal{W}_{FS}$ for `[Nonempty T]` |
| Theorem 4 (`main.tex:373-385`) | `theorem4_weak_N_ssubset_F` | $\mathcal{W}_{N} \subsetneq \mathcal{W}_{F}$ for `[Nontrivial T]` |
| Theorem 5 (`main.tex:388-413`) | `theorem5_weak_FS_ssubset_F` | $\mathcal{W}_{FS} \subsetneq \mathcal{W}_{F}$ for `[Nontrivial T]` |
| Theorem 6 (`main.tex:417-431`) | `thm6Automaton_weakLanguage`, `theorem6_weak_F_ssubset_star` | $\mathcal{W}_{F} \subsetneq \mathcal{W}_{*}$ for `[Nontrivial T]` |
| Proposition 5 (`main.tex:445-451`) | `proposition5_strong_linear_exists`, `proposition5_strongLanguage_isGreatest` | Maximal necklace language characterization of strong acceptance |
| Example 1 (`main.tex:456-460`) | `example1_pattern_and_fit` | Pattern `aacba` and cut-point fitting `(aa, cba)` on `abcabcaaacb` |
| Proposition 6 (`main.tex:465-475`) | `proposition6_initPatterns_fit`, `proposition6_locally_testable` | Both automaton-explicit and nonempty finite-pattern forms |
| Theorem 7 (`main.tex:486-508`) | `n1StrongAutomaton_spec`, `theorem7_strong_N1_iff` | $\mathcal{S}_{N1} = \{T_1^* \cup T_2^* \mid T_1, T_2 \text{ finite}\}$ |
| Theorem 8 (`main.tex:512-520`) | `theorem8_strong_N1_ssubset_NS` | $\mathcal{S}_{N1} \subsetneq \mathcal{S}_{NS}$ for `[Nonempty T]` |
| Lemma 1 (`main.tex:522-528`) | `lemma1_strong_NS_unary_repeat`, `lemma1_strong_NS_kstar_le`, `lemma1_strong_NS_infinite` | Closure under unary repetition $(a^n)^* \le L$ and infinitude for $n > 0$ |
| Lemma 2 (`main.tex:532-537`) | `lemma2_strong_F1_exists_singleton` | Existence of a one-letter word in any nonempty-word language in $\mathcal{S}_{F1}$ |
| Theorem 9 (`main.tex:539-548`) | `thm9WitnessAutomaton_spec`, `theorem9_strong_N1_ssubset_F1` | $\mathcal{S}_{N1} \subsetneq \mathcal{S}_{F1}$ (both binary witness and `[Nonempty T]`) |
| Theorem 10 (`main.tex:550-561`) | `thm10WitnessAutomaton_spec`, `theorem10_strong_F1_ssubset_FS`, `theorem10_strong_NS_ssubset_FS` | $\mathcal{S}_{F1} \subsetneq \mathcal{S}_{FS}$ and $\mathcal{S}_{NS} \subsetneq \mathcal{S}_{FS}$ |
| Example 2 (`main.tex:565-578`) | `example2LiteralLang_not_isNecklaceLanguage`, `example2LiteralLang_ne_strongLanguage`, `example2Automaton_spec`, `example2RepairedLang_isContextFree`, `example2RepairedLang_not_isLinearLanguage`, `example2RepairedLang_not_isRegular` | Literal `main.tex:577` formula refuted; repaired sensing **F1** language proved context-free, non-linear, and non-regular |
| Proposition 7 (`main.tex:582-585`) & Figure 5 (`main.tex:615-622`) | `proposition7_strong_top`, `strongWKLanguages_statelessSimple_subset_stateless`, `strongWKLanguages_allFinalSimple_subset_allFinal`, `strongWKLanguages_stateless_subset_allFinal` | $\mathcal{S}_* = \mathcal{S}_S = \mathcal{S}_1 \supseteq \mathcal{S}_F$ and the three remaining weak inclusions |

## Formalization Notes

- **Example 2 formula omission (`main.tex:577`, `arXiv:2409.06976v1`)**: In Example 2, the text at
  `main.tex:577` writes the strongly accepted language of the sensing **F1** automaton described in
  `main.tex:572-576` as
  $$L_{\mathrm{lit}} = a^* \cup b^* \cup \{a^n b^n\} \cup \{a^{n+1} b^n\} \cup \{b^k a^n b^m \mid n \in \{k + m, k + m + 1\}\}.$$
  This expression omits the conjugates of the form $a^k b^n a^m$ with $k, m \ge 1$ and
  $k + m \in \{n, n + 1\}$. For example, for distinct letters $a \ne b$, the word $a^2 b$ lies in
  $L_{\mathrm{lit}}$ (from $\{a^{n+1} b^n\}$ at $n = 1$) and is a conjugate of $aba$, yet
  $aba \notin L_{\mathrm{lit}}$. Consequently, $L_{\mathrm{lit}}$ is not closed under cyclic shift
  and cannot be strongly accepted by any sensing $5' \to 3'$ WK automaton.
  - **Refutation and non-vacuity witness** (under standard Lean axioms):
    `Papers.arxiv_2409_06976.example2LiteralLang_not_isNecklaceLanguage`,
    `Papers.arxiv_2409_06976.example2LiteralLang_ne_strongLanguage`, and
    `Papers.arxiv_2409_06976.example2LiteralLang_disproof_witness`.
  - **Repair**: The sensing **F1** automaton constructed from the verbal specification in
    `main.tex:572-576` (`Papers.arxiv_2409_06976.example2Automaton`) strongly accepts the full
    necklace language
    $$L_{\mathrm{Ex2}} = a^* \cup b^* \cup \mathrm{cycl}(\{a^n b^m \mid n \in \{m, m + 1\}\}) = a^* \cup b^* \cup \{a^k b^n a^m \mid k + m \in \{n, n + 1\}\} \cup \{b^k a^n b^m \mid n \in \{k + m, k + m + 1\}\}$$
    (`Papers.arxiv_2409_06976.example2RepairedLang`). We prove that `example2Automaton` satisfies
    **F1** and has strong language `example2RepairedLang` (`example2Automaton_spec`), and that
    `example2RepairedLang` is context-free (`example2RepairedLang_isContextFree`), not linear
    (`example2RepairedLang_not_isLinearLanguage`), and not regular
    (`example2RepairedLang_not_isRegular`).
