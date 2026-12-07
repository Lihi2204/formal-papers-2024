# Formalization of `arXiv:2405.09635v2` (*On the number of $P$-free set systems for tree posets $P$*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the number of $P$-free set systems for tree posets $P$*
- **Author(s)**: József Balogh, Ramon I. Garcia, Michael C. Wigal
- **Copyright**: Copyright © 2025 József Balogh, Ramon I. Garcia, Michael C. Wigal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09635 (`arXiv:2405.09635v2`, compiled LaTeX source `PFree_Revision.tex`); DOI: https://doi.org/10.1007/s11083-025-09697-x; Order (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, propositions, claims, lemmas, remarks, corollaries, theorems, and figure-based constructions in `PFree_Revision.tex` (`arXiv:2405.09635v2`). All declarations live inside `namespace Papers.arxiv_2405_09635`. Every cited auxiliary result invoked in the proof — Galvin's binomial-tail binary-entropy inequality (Proposition 2.1), Bukh's graded tree extension (Lemma 2.4), Bukh's leaf-interval removal (Lemma 2.7), and Bukh's extremal theorem (Theorem 1.2) — is proved directly under standard Lean axioms.

Open conjectures discussed in Section 1 (Conjecture 1.1 and Conjecture 1.3) are expressed as per-poset predicates `KatonaTarjanConjectureFor` and `PosetSupersatCountingConjectureFor` (`Papers/arxiv_2405_09635/Defs.lean`), and are proved unconditionally for all finite tree posets (`katonaTarjanConjectureFor_of_isTreePoset`, `posetSupersatCountingConjectureFor_of_isTreePoset`) as well as for finite nonempty posets satisfying the hypotheses of Corollary 1.5 (including the butterfly poset `Order.BowtieFour` / `ButterflyPoset` embedded in `Order.PosetX`).

*Note on LaTeX environment numbering*: `PFree_Revision.tex` shares a single `[thm]` counter across all Section 2 environments (Proposition 2.1 through Lemma 2.15), as indexed in the correspondence table below.

## Formalization Notes

Two minor boundary conditions in `arXiv:2405.09635v2` (`PFree_Revision.tex`) are sharpened in the formalization (with all downstream results including Theorem 1.4 and Corollary 1.5 proved unconditionally):

1. **Initial-vertex degree in Claim 2.2 (`PFree_Revision.tex:173–175`)**:
   - *Source statement*: Claim 2.2 states that for every tree poset $P$ of size $m$ and element $x \in P$, there is a total ordering $x = x_1 \prec \dots \prec x_m$ such that for each $i \in [m]$, the induced Hasse subgraph $\mathrm{Ha}(P)[x_1, \dots, x_i]$ is a tree in which $x_i$ has degree $1$.
   - *Clarification and counterexample*: At $i = 1$, $\mathrm{Ha}(P)[x_1]$ is a $1$-vertex graph on $\{x_1\}$, so $x_1$ has degree $0$ rather than $1$. Definition 2.3 (line 180) already uses the intended range $i > 1$ ("For each $i > 1$, there is exactly one edge $x_i x_j$..."). On the non-degenerate $3$-element tree poset `Fin 3`, `Papers.arxiv_2405_09635.tree_peeling_root_degree_zero` proves that every bijection $e : \mathrm{Fin}\,3 \simeq \mathrm{Fin}\,3$ gives degree $0$ at the initial vertex $e(0)$, and `Papers.arxiv_2405_09635.not_exists_literal_tree_peeling_order` refutes the literal $i \in [m]$ quantifier.
   - *Repair*: `IsTreePeelingOrder` restricts the degree-$1$ condition to $i > 1$ (`0 < i.1`), established for all finite tree posets by `Papers.arxiv_2405_09635.exists_tree_peeling_order` (`Papers/arxiv_2405_09635/Blowup.lean`).

2. **Nonemptiness of $C_j \setminus I_j$ in Lemma 2.8 (`PFree_Revision.tex:243–250`) and Lemma 2.10 (`PFree_Revision.tex:323`)**:
   - *Source statement*: Lemma 2.8 states conditions (i)–(iii) for maximal chains $C_1, \dots, C_\ell$ of a graded tree poset $P$ of height $k$, with (ii) requiring $I_j := C_j \setminus \bigcup_{i = 1}^{j - 1} C_i$ to be nonempty and extremal, and (iii) requiring $C_j \setminus I_j \subseteq C_i$ for some $1 \le i < j$. Lines 270–271 define a *graded chain cover* via (i)–(iii), and the proof of Lemma 2.10 (line 323) invokes Lemma 2.8 to write $s = |C_\ell \setminus I| > 0$.
   - *Clarification and counterexample*: Conditions (i)–(iii) verbatim allow $I_j = C_j$ (so $C_j \setminus I_j = \emptyset$), since $\emptyset \subseteq C_i$ holds vacuously; when $s = 0$, the proof of Lemma 2.10 (lines 325–378) has no bottom marker $F_s \in C_\ell \setminus I$. In the constructive proof of Lemma 2.8 (lines 257–267), $|I_j| \le k - 1$ comes from Lemma 2.7 and $I_j$ attaches to a vertex $u \in C_j \setminus I_j$, so $C_j \setminus I_j \neq \emptyset$ holds for the constructed cover. On the canonical $4$-element graded height-$2$ tree poset `Order.NPoset` (`Fig2PathPoset`), `Papers.arxiv_2405_09635.fig2DisjointCover_counterexample` (`Papers/arxiv_2405_09635/MarkedChains.lean`) proves that `fig2DisjointCover` ($C_0 = \{x_2, x_1\}$, $C_1 = \{x_3, x_4\}$) satisfies conditions (i)–(iii) verbatim yet `fig2DisjointCover 1 \ chainIncrement fig2DisjointCover 1 = ∅` ($s = 0$).
   - *Repair*: `IsGradedChainCover` (`Papers/arxiv_2405_09635/Defs.lean`) includes `(C j \ chainIncrement C j).Nonempty` in condition (iii), proved for the cover constructed in `Papers.arxiv_2405_09635.exists_graded_chain_cover` (`Papers/arxiv_2405_09635/TreeDecomposition.lean`) and used in `Papers.arxiv_2405_09635.exists_embedding_of_markedChains` (`Papers/arxiv_2405_09635/MarkedChains.lean`).

## Module Map

- [Papers/arxiv_2405_09635.lean](Papers/arxiv_2405_09635/): root module re-exporting all 12 submodules.
- [Defs.lean](Papers/arxiv_2405_09635/Defs.lean): tree posets, poset height, graded posets, consecutive layers, $e(P)$, $P$-free family counts, Section 1 conjecture predicates, binary entropy and Proposition 2.1, graded chain covers, and $(k, a)$-marked chains.
- [Blowup.lean](Papers/arxiv_2405_09635/Blowup.lean): Claim 2.2 tree peeling orders (plus the $i = 1$ counterexamples), Definition 2.3 centered $t$-blowup $P(x, t)$ and lexicographic order, Figure 2 sanity check on `Order.NPoset` (`Fig2PathPoset`), and Lemma 2.6 graded tree preservation.
- [ContainerAlgorithm.lean](Papers/arxiv_2405_09635/ContainerAlgorithm.lean): Lemma 2.13 deterministic container algorithm and Remark 2.14 certificate counting bound.
- [TreeHasse.lean](Papers/arxiv_2405_09635/TreeHasse.lean): Hasse-tree path uniqueness, upward Hasse walks, tree-poset intervals, connected induced subposets, and rank function on finite graded posets.
- [GradedTreeExtension.lean](Papers/arxiv_2405_09635/GradedTreeExtension.lean): Lemma 2.4 and Remark 2.5 graded tree extensions and exact layer parameter $e(P) = k - 1$ for finite tree posets.
- [LeafIntervalRemoval.lean](Papers/arxiv_2405_09635/LeafIntervalRemoval.lean): Lemma 2.7 leaf-interval removal preserving gradedness, height, and the tree property.
- [TreeDecomposition.lean](Papers/arxiv_2405_09635/TreeDecomposition.lean): Lemma 2.8 graded chain cover construction and prefix/duality properties.
- [BoolMaxChains.lean](Papers/arxiv_2405_09635/BoolMaxChains.lean): maximal chains in $2^{[n]}$, permutation bijection, LYM upper-invariant fiber counting, and Lemma 2.9 lower bound on $(k, a)$-marked chains.
- [BottleneckChains.lean](Papers/arxiv_2405_09635/BottleneckChains.lean): top-$s$ marker prefixes, bottleneck witnesses, and double-counting upper bound on bad $(k, a)$-marked chains.
- [MarkedChains.lean](Papers/arxiv_2405_09635/MarkedChains.lean): Lemma 2.10 inductive marked-chain embedding theorem, joint-hypothesis non-vacuity witness (`exists_embedding_of_markedChains_witness`), and the `fig2DisjointCover_counterexample` counterexample.
- [Supersaturation.lean](Papers/arxiv_2405_09635/Supersaturation.lean): tail-trimming reduction, Corollary 2.11, Corollary 2.12, Theorem 1.2, and Conjecture 1.1 for finite tree posets.
- [MainTheorem.lean](Papers/arxiv_2405_09635/MainTheorem.lean): Lemma 2.15 two-phase container lemma, Theorem 1.4, Corollary 1.5, and Figure 1 application to the butterfly poset (`Order.BowtieFour` / `ButterflyPoset`) and the $X$ poset (`Order.PosetX`).

## Source Correspondence

| Compiled source item (`PFree_Revision.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1 core poset notions (`75–90`) | `IsTreePoset`, `posetHeight`, `posetHeight_eq_chainHeight`, `IsGradedPoset`, `consecutiveLayers`, `consecutiveLayers_eq_middleLayers`, `posetLayerIndex`, `posetFreeFamilies`, `posetFreeCount` | `Defs.lean` |
| Conjecture 1.1 (`84–88`) | `KatonaTarjanConjectureFor`, `katonaTarjanConjectureFor_iff_exists_mul_one_add` | `Defs.lean` |
| Section 1 identity $e(P) = k - 1$ (`90`) | `posetLayerIndex_eq_posetHeight_sub_one_of_isTreePoset` | `GradedTreeExtension.lean` |
| Theorem 1.2 (`92–95`) | `bukh_posetEx_treePoset`, `katonaTarjanConjectureFor_of_isTreePoset`, `katonaTarjanConjectureFor_isTreePoset_mul_one_add`, `satisfiesBukhConjecture_of_isTreePoset`, `katonaTarjanConjectureFor_posetX_mul_one_add`, `satisfiesBukhConjecture_posetX` | `Supersaturation.lean`, `MainTheorem.lean` |
| Conjecture 1.3 (`99–102`) | `PosetSupersatCountingConjectureFor` | `Defs.lean` |
| Theorem 1.4 (`106–109, 552–559`) | `posetFreeCount_treePoset_bounds`, `posetFreeCount_treePoset_asymptotic`, `posetSupersatCountingConjectureFor_of_isTreePoset` | `MainTheorem.lean` |
| Corollary 1.5 (`113–120`) | `posetSupersatCountingConjectureFor_of_isWeakSubposet_treePoset` | `MainTheorem.lean` |
| Figure 1 (`122–147`) | `ButterflyPoset` (`Order.BowtieFour`), `isWeakSubposet_bowtieFour_posetX`, `isWeakSubposet_butterflyPoset_posetX`, `isTreePoset_posetX`, `isGradedPoset_posetX`, `not_isChain_posetX`, `posetHeight_posetX`, `posetLayerIndex_bowtieFour`, `posetLayerIndex_butterflyPoset`, `posetSupersatCountingConjectureFor_bowtieFour`, `posetSupersatCountingConjectureFor_butterflyPoset`, `posetSupersatCountingConjectureFor_posetX` | `MainTheorem.lean` |
| Proposition 2.1 (`163–169`) | `binEntropyLog2`, `sum_choose_le_two_rpow_binEntropy` | `Defs.lean` |
| Claim 2.2 (`173–175`) | `IsTreePeelingOrder`, `exists_tree_peeling_order`, `tree_peeling_root_degree_zero`, `not_exists_literal_tree_peeling_order`, `not_exists_literal_tree_peeling_order_of_nontrivial` | `Blowup.lean` |
| Definition 2.3 & Figure 2 (`177–209`) | `TreeBlowup`, `IndexedTreeBlowup`, `treeBlowupIndexedOrderIso`, `indexedTreeBlowupOrderIso`, `treeBlowupLexLt`, `Fig2PathPoset` (`Order.NPoset`), `isTreePoset_nPoset`, `isTreePoset_fig2PathPoset`, `isTreePeelingOrder_fig2PathEquiv`, `natCard_treeBlowup_nPoset`, `natCard_treeBlowup_fig2PathPoset`, `covBy_treeBlowup_nPoset_iff`, `isWeakSubposet_treeBlowup`, `natCard_treeBlowup_le` | `Blowup.lean` |
| Lemma 2.4 & Remark 2.5 (`218–224`) | `bukh_graded_tree_extension`, `exists_graded_tree_extension` | `GradedTreeExtension.lean` |
| Lemma 2.6 (`226–232`) | `isTreePoset_treeBlowup`, `posetHeight_treeBlowup`, `isGradedPoset_treeBlowup` | `Blowup.lean` |
| Lemma 2.7 (`237–239`) | `exists_leaf_interval_removal`, `exists_isUpwardLeafBranch_witness` | `LeafIntervalRemoval.lean`, `MainTheorem.lean` |
| Lemma 2.8 (`243–271`) | `IsGradedChainCover`, `exists_graded_chain_cover`, `exists_chain_cover_literal_conditions`, `exists_isGradedChainCover_witness` | `Defs.lean`, `TreeDecomposition.lean`, `MainTheorem.lean` |
| $(k, a)$-marked chains & Lemma 2.9 (`274–300`) | `IsMarkedChain`, `markedChainsIn`, `card_markedChainsIn_ge` | `Defs.lean`, `BoolMaxChains.lean` |
| Lemma 2.10 (`307–379`) | `IsBottleneckSet`, `exists_isBottleneckSet_witness`, `card_badMarkedChains_le`, `exists_embedding_of_markedChains`, `exists_embedding_of_markedChains_witness`, `fig2DisjointCover_counterexample` | `BottleneckChains.lean`, `MarkedChains.lean` |
| Corollary 2.11 (`391–415`) | `exists_treeBlowup_linear_of_card_gt` | `Supersaturation.lean` |
| Corollary 2.12 (`419–443`) | `exists_treeBlowup_log_of_card_gt` | `Supersaturation.lean` |
| Lemma 2.13 (`463–499`) | `exists_tree_containers` | `ContainerAlgorithm.lean` |
| Remark 2.14 (`502–507`) | `card_tree_containers_le`, `card_tree_containers_le_div` | `ContainerAlgorithm.lean` |
| Lemma 2.15 (`512–541`) | `exists_two_phase_containers` | `MainTheorem.lean` |

## Upstream Canonical Carriers

Statements and proofs reuse `SimpleGraph.hasse` (`Mathlib.Combinatorics.SimpleGraph.Hasse`), `SimpleGraph.IsTree` (`Mathlib.Combinatorics.SimpleGraph.Acyclic`), `Set.chainHeight` (`Mathlib.Order.Height`), `Order.chainHeight` (`PaperLib.Order.Lattice.SubdirectProduct`), `Finset.middleLayers` (`PaperLib.Combinatorics.SetFamily.Sperner`), `Finset.SatisfiesBukhConjecture` (`PaperLib.Combinatorics.SetFamily.MonotoneLevels`), `Order.IsWeakSubposet`, `Set.IsPosetFree`, `Finset.posetEx`, and `Finset.HasPosetAsymptoticDensity` (`PaperLib.Combinatorics.SetFamily.ForbiddenSubposet`), `Real.qaryEntropyBase` and `TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase` (`PaperLib.InformationTheory.Coding.CoveringRate`), `Equiv.exists_isLinearExtension_natCard` (`PaperLib.Order.Extension.LinearExtension`), `Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose` (`PaperLib.Combinatorics.Enumerative.CentralBinomial`), `Order.NPoset` (`PaperLib.Order.SeriesParallel.Basic`), `Order.BowtieFour` (`PaperLib.Order.TransferLattice.Decomposition`), and `Order.PosetX` (`PaperLib.Combinatorics.OrderPolytope.ChainPolytope`).
