# Deterministic Suffix-reading Automata (`arXiv:2410.22761`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Deterministic Suffix-reading Automata* by R Keerthan, B Srivathsan, R Venkatesh, and Sagar Verma (`arXiv:2410.22761v1`).

## Source & Attribution

- **Title**: *Deterministic Suffix-reading Automata*
- **Author(s)**: R Keerthan, B Srivathsan, R Venkatesh, Sagar Verma
- **Copyright**: Copyright © 2024 R Keerthan, B Srivathsan, R Venkatesh, Sagar Verma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22761v1 (`arXiv:2410.22761v1`, submitted 2024-10-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all 12 definitions, 6 lemmas, 1 proposition, 4 theorems, and the Section 6 canonicality counterexamples (Figures 11–13) from `arXiv:2410.22761v1` (`main.tex`) inside `namespace Papers.arxiv_2410_22761`. All proofs are complete (`0` `sorry`) and rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization builds on Mathlib's `DFA` and `Language.IsRegular`, together with Cslib's polynomial-time multi-tape Turing machine complexity library (`Cslib.Complexity.NP`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.VertexCover`, `Cslib.Complexity.VertexCover_npHard`, `Turing.MultiTapeTM.ComputableInPolyTime`). Three edge cases in intermediate statements of the source preprint were identified during formalization; each is documented in [Formalization Notes](#formalization-notes) with both a compiling counterexample and a sharp repaired theorem, and all four main theorems hold unconditionally as stated.

## Module Layout

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2410_22761.lean` | Root export module importing all 11 submodules |
| `Papers/arxiv_2410_22761/Defs.lean` | Complete DFAs, trim DFAs, DGAs, DSAs (Defs. 1–3, 12), runs, well-formedness, size measures |
| `Papers/arxiv_2410_22761/TrackingDFA.lean` | Tracking DFA (Def. 4), Lemma 1 (counterexample + repair), Lemma 2, Theorem 1 |
| `Papers/arxiv_2410_22761/SuffixTracking.lean` | Simple words, induced DSAs, suffix-compatibility, suffix-tracking sets (Defs. 5–9), Lemmas 3–4, Theorem 2 |
| `Papers/arxiv_2410_22761/Derivation.lean` | Useless transitions (Def. 10), Lemmas 5–6, derivation (Def. 11), Theorem 3, Proposition 1 |
| `Papers/arxiv_2410_22761/Minimality.lean` | Minimal DFA projection and Figure 11 (non-uniqueness of minimal DSAs) |
| `Papers/arxiv_2410_22761/CanonicalLowerBound.lean` | Figure 12 minimal DFA `M*` and lower bound `≥ 68` on all DSAs derived from `M*` |
| `Papers/arxiv_2410_22761/CanonicalCounterexample.lean` | Figure 13 DFA `M**` and derived DSA of size `63 < 68` |
| `Papers/arxiv_2410_22761/ComplexityDefs.lean` | `EncDFA`, `DSAMinInstance`, `DSAMinimization`, and `EncDSA` bitstring encodings |
| `Papers/arxiv_2410_22761/ComplexityNP.lean` | Polynomial-time verifier `dsaMinCheck` and `NP` membership of `DSAMinimization` |
| `Papers/arxiv_2410_22761/ComplexityGadget.lean` | Normalized graph gadget `mgDFA`, minimality, VC/DSA size bounds, and threshold counterexample |
| `Papers/arxiv_2410_22761/ComplexityHardness.lean` | Polynomial-time Karp reduction from `VertexCover`, `NP`-completeness (Theorem 4), and YES/NO witnesses |

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2 size measures (`main.tex:375-533`) | `Papers.arxiv_2410_22761.completeDFASize`, `Papers.arxiv_2410_22761.TrimDFA`, `Papers.arxiv_2410_22761.DGA`, `Papers.arxiv_2410_22761.minCompleteDFASize`, `Papers.arxiv_2410_22761.minTrimDFASize`, `Papers.arxiv_2410_22761.minTrimDGASize`, `Papers.arxiv_2410_22761.minDSASize` |
| Definition 1 (`def:suff-reading-aut`, `main.tex:587-606`) | `Papers.arxiv_2410_22761.DSA`, `Papers.arxiv_2410_22761.DSA.out`, `Papers.arxiv_2410_22761.DSA.outSize`, `Papers.arxiv_2410_22761.DSA.size` |
| Definition 2 (`def:DSA-moves`, `main.tex:663-678`) | `Papers.arxiv_2410_22761.DSA.IsMove`, `Papers.arxiv_2410_22761.DSA.NoMovePrefix` |
| Definition 3 (`main.tex:686-699`) | `Papers.arxiv_2410_22761.DSA.RunFrom`, `Papers.arxiv_2410_22761.DSA.exists_unique_runFrom`, `Papers.arxiv_2410_22761.DSA.accepts` |
| Definition 4 (`def:tracking-dfa`, `main.tex:716-739`) | `Papers.arxiv_2410_22761.DSA.TrackingState`, `Papers.arxiv_2410_22761.DSA.trackingDFA`, `Papers.arxiv_2410_22761.DSA.card_trackingState_le` |
| Lemma 1 (`lem:tracking-dfa-language-equivalent`, `main.tex:794-798`) | `Papers.arxiv_2410_22761.DSA.trackingDFA_accepts` (repaired under `IsWellFormed`), `Papers.arxiv_2410_22761.trackingDFA_not_language_equiv_of_not_wellFormed` (counterexample), `Papers.arxiv_2410_22761.isRegular_iff_exists_dsa` |
| Lemma 2 (`lem:dsa-small`, `main.tex:808-814`) | `Papers.arxiv_2410_22761.suffixPatternLang`, `Papers.arxiv_2410_22761.dsa_small_exists_dsa`, `Papers.arxiv_2410_22761.dsa_small_trim_dfa_size_ge`, `Papers.arxiv_2410_22761.dsa_small_complete_dfa_size_ge` |
| Theorem 1 (`thm:comparing-dsa-with-dfa-dga`, `main.tex:826-840`) | `Papers.arxiv_2410_22761.comparing_dsa_with_complete_dfa`, `Papers.arxiv_2410_22761.comparing_dsa_with_complete_dfa_rat`, `Papers.arxiv_2410_22761.exists_lang_dsa_strictly_smallest`, `Papers.arxiv_2410_22761.exists_lang_dsa_strictly_largest` |
| Definition 5 (`def:simple-words`, `main.tex:1067-1083`) | `Papers.arxiv_2410_22761.IsSimpleWord`, `Papers.arxiv_2410_22761.simpleWords`, `Papers.arxiv_2410_22761.simpleWordsFrom`, `Papers.arxiv_2410_22761.outSimpleWords` |
| Definition 6 (`def:induced-dsa`, `main.tex:1097-1104`) | `Papers.arxiv_2410_22761.inducedDSA` |
| Definition 7 (`def:suffix-compatibility`, `main.tex:1110-1120`) | `Papers.arxiv_2410_22761.IsSuffixCompatibleTransition`, `Papers.arxiv_2410_22761.AllTransitionsSuffixCompatible` |
| Lemma 3 (`lem:sfx-compatibility-dfa-paths-to-words`, `main.tex:1162-1176`) | `Papers.arxiv_2410_22761.sfx_compatibility_dfa_paths_to_words_longest_suffix` (bullet 2, unconditional), `Papers.arxiv_2410_22761.sfx_compatibility_dfa_paths_to_words` (repaired under `IsWellFormedSet`), `Papers.arxiv_2410_22761.sfx_compatibility_dfa_paths_to_words_prefix_counterexample` (counterexample to bullet 1) |
| Lemma 4 (`lem:sfx-compatibility-words-to-paths`, `main.tex:1179-1194`) | `Papers.arxiv_2410_22761.sfx_compatibility_words_to_paths` |
| Definition 8 (`def:well-formed-set`, `main.tex:1210-1216`) | `Papers.arxiv_2410_22761.IsWellFormedSet` |
| Definition 9 (`def:suffix-tracking-set`, `main.tex:1289-1296`) | `Papers.arxiv_2410_22761.IsSuffixTrackingSet` |
| Theorem 2 (`thm:suffix-tracking-is-correct`, `main.tex:1300-1304`) | `Papers.arxiv_2410_22761.suffix_tracking_is_correct` |
| Definition 10 (`def:useless-transitions`, `main.tex:1396-1412`) | `Papers.arxiv_2410_22761.DSA.IsBiggerSuffixTransition`, `Papers.arxiv_2410_22761.DSA.IsUselessBiggerSuffixTransition`, `Papers.arxiv_2410_22761.DSA.IsUselessSelfLoop`, `Papers.arxiv_2410_22761.DSA.IsUselessTransition`, `Papers.arxiv_2410_22761.DSA.HasNoUselessTransitions` |
| Lemma 5 (`lem:bigger-suffix-transitions-useless`, `main.tex:1425-1430`) | `Papers.arxiv_2410_22761.DSA.bigger_suffix_transitions_useless` |
| Lemma 6 (`lem:removable-self-loop-useless`, `main.tex:1473-1479`) | `Papers.arxiv_2410_22761.DSA.removable_self_loop_useless` |
| Definition 11 (`def:derived-dsa`, `main.tex:1537-1541`) | `Papers.arxiv_2410_22761.DSA.UselessReduction`, `Papers.arxiv_2410_22761.IsDerivedDSA` |
| Theorem 3 (`main.tex:1547-1550`) | `Papers.arxiv_2410_22761.derived_dsa_language_equivalent` |
| Section 6, Figure 11 (`fig:no-canonical`, `main.tex:1578-1603`) | `Papers.arxiv_2410_22761.fig11Lang`, `Papers.arxiv_2410_22761.fig11DSA₁`, `Papers.arxiv_2410_22761.fig11DSA₂`, `Papers.arxiv_2410_22761.minimal_dsa_not_unique` |
| Definition 12 (`def:well-formed-dsa`, `main.tex:1606-1610`) | `Papers.arxiv_2410_22761.DSA.IsWellFormed`, `Papers.arxiv_2410_22761.DSA.toWellFormed` |
| Proposition 1 (`prop:dsa-derivable-from-tracking-dfa`, `main.tex:1624-1628`) | `Papers.arxiv_2410_22761.trackingDFA_isSuffixTrackingSet`, `Papers.arxiv_2410_22761.dsa_derivable_from_tracking_dfa` |
| Section 6, Figures 12–13 (`fig:dfa-m-star-dsa`, `fig:m-star-star`, `main.tex:1639-1744`) | `Papers.arxiv_2410_22761.mStar`, `Papers.arxiv_2410_22761.mStar_isMinimal`, `Papers.arxiv_2410_22761.mStar_derived_size_ge`, `Papers.arxiv_2410_22761.mStarStar`, `Papers.arxiv_2410_22761.mStarStarDSA`, `Papers.arxiv_2410_22761.canonical_dfa_need_not_derive_minimal_dsa` |
| Theorem 4 (`thm:np-complete`, `main.tex:1791-1796`) | `Papers.arxiv_2410_22761.DSAMinimization`, `Papers.arxiv_2410_22761.DSAMinimization_mem_NP`, `Papers.arxiv_2410_22761.polyTimeReducible_VertexCover_DSAMinimization`, `Papers.arxiv_2410_22761.DSAMinimization_npHard`, `Papers.arxiv_2410_22761.DSAMinimization_npComplete` |

## Formalization Notes

Three intermediate claims in `arXiv:2410.22761v1` require mild side conditions or a slight threshold adjustment to hold as stated; each has a compiling counterexample and a sharp repair under standard Lean axioms, and all headline theorems (Theorems 1–4 and Proposition 1) hold unconditionally.

1. **Lemma 1 (`lem:tracking-dfa-language-equivalent`, `main.tex:794-798`, `arXiv:2410.22761v1`)**:
   The statement asserts $\mathcal{L}(\mathcal{A}) = \mathcal{L}(M_{\mathcal{A}})$ for every DSA $\mathcal{A}$. When $\mathcal{A}$ is not well-formed—specifically, when some outgoing label $\alpha \in \mathrm{Out}(q)$ is a suffix of a proper prefix of another outgoing label $\beta \in \mathrm{Out}(q)$—the tracking DFA's state-transition rule can enter a longer proper prefix of $\beta$ whose suffix is $\alpha$, missing the move on $\alpha$ in $\mathcal{A}$.
   - **Counterexample**: `Papers.arxiv_2410_22761.trackingDFA_not_language_equiv_of_not_wellFormed` constructs the 2-state DSA `nonWellFormedCounterexampleDSA` over $\{0, 1\}$ with transitions $(0, [1], 1)$ and $(0, [0, 1, 0], 0)$ and shows that $[0, 1] \in \mathcal{L}(\mathcal{A})$ while $[0, 1] \notin \mathcal{L}(M_{\mathcal{A}})$.
   - **Repair**: `Papers.arxiv_2410_22761.DSA.trackingDFA_accepts` proves $\mathcal{L}(M_{\mathcal{A}}) = \mathcal{L}(\mathcal{A})$ for every well-formed DSA (`A.IsWellFormed`). For arbitrary DSAs, `DSA.toWellFormed` removes shadowed labels without changing the accepted language (`DSA.accepts_toWellFormed`) or increasing the size (`DSA.size_toWellFormed_le`), so `isRegular_iff_exists_dsa` and Theorem 1 (`comparing_dsa_with_complete_dfa`) hold unconditionally for all DSAs.

2. **Lemma 3 (`lem:sfx-compatibility-dfa-paths-to-words`, `main.tex:1162-1176`, `arXiv:2410.22761v1`)**:
   Assuming only that every transition of $M$ is suffix-compatible with respect to $S$, the second bullet of Lemma 3 holds unconditionally (`Papers.arxiv_2410_22761.sfx_compatibility_dfa_paths_to_words_longest_suffix`), whereas the first bullet—that no proper prefix of $w$ has a suffix in $\mathrm{Out}(p, S)$—requires $S$ to be well-formed (`IsWellFormedSet M S`). Without well-formedness, a simple word to a state in $S$ can occur as a suffix of a simple word to a state outside $S$.
   - **Counterexample**: `Papers.arxiv_2410_22761.sfx_compatibility_dfa_paths_to_words_prefix_counterexample` uses the 5-state DFA `fig9DFA` from Figure 9 (`main.tex:1229-1286`) with $S = \{0, 2, 4\}$, $p = 0$, and $w = [0, 1, 0]$: all transitions are suffix-compatible with respect to $S$, the intermediate states lie outside $S$, yet the proper prefix $[0, 1]$ ends with the label $[1] \in \mathrm{Out}(0, S)$.
   - **Repair**: `Papers.arxiv_2410_22761.sfx_compatibility_dfa_paths_to_words` proves both bullets under `AllTransitionsSuffixCompatible M S` and `IsWellFormedSet M S`. Theorem 2 (`suffix_tracking_is_correct`) already assumes `IsSuffixTrackingSet M S` (which includes `IsWellFormedSet M S`), so it holds as stated.

3. **Section 7 reduction threshold (`main.tex:1817`, `main.tex:1947`, `main.tex:1982`, proof of `thm:np-complete`, `arXiv:2410.22761v1`)**:
   In the `NP`-hardness reduction from `VertexCover`, the paper sets $k = (k' + 2) \cdot 2\Delta + (2\Delta - 1)$ and argues (`main.tex:1982`) that any DSA equivalent to $M_G$ must pay at least $2\Delta$ in transitions from $q^{\mathrm{acc}}$ in addition to $q^{\mathrm{init}}$ and the $p$ selected vertex states. However, $q^{\mathrm{acc}}$ accepts only $\varepsilon$ and every outgoing transition of $q^{\mathrm{acc}}$ in $M_G$ leads to $q^{\mathrm{sink}}$, so a DSA equivalent to $M_G$ can omit all outgoing transitions from $q^{\mathrm{acc}}$ and save $2\Delta$.
   - **Counterexample**: `Papers.arxiv_2410_22761.paper_reduction_threshold_counterexample` shows that for the triangle $K_3$ (`normK3`, which has no vertex cover of size $\le 1$) and $k' = 1$, the DFA `mgDFA normK3 Δ` admits an equivalent DSA of size at most $(k' + 2) \cdot 2\Delta + (2\Delta - 1)$ by choosing a 2-vertex cover and dropping the outgoing transitions from $q^{\mathrm{acc}}$.
   - **Repair**: Using the sharp threshold $(p + 1) \cdot 2\Delta + (2\Delta - 1)$ on the normalized graph `normGraphOf G` (which attaches an apex vertex adjacent to all original vertices and two pendant leaves so every graph is separable and non-isolated, shifting minimum vertex cover size from $k'$ to $k' + 1$), `mgDFA_exists_dsa_of_vc` and `mgDFA_exists_vc_of_dsa` establish the exact equivalence, giving the unconditional `NP`-completeness proof `Papers.arxiv_2410_22761.DSAMinimization_npComplete` (Theorem 4).
