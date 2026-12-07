# Deterministic Even-Cycle Detection in Broadcast CONGEST

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Deterministic Even-Cycle Detection in Broadcast CONGEST*
- **Author(s)**: Pierre Fraigniaud, Maël Luce, Frédéric Magniez, Ioan Todinca
- **Copyright**: Copyright © 2024 Pierre Fraigniaud, Maël Luce, Frédéric Magniez, Ioan Todinca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11195 (`arXiv:2412.11195v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all results of Fraigniaud, Luce, Magniez, and Todinca (`arXiv:2412.11195`) in Lean 4 under `namespace Papers.arxiv_2412_11195`, establishing that for every integer $k \ge 2$, $C_{2k}$-freeness can be decided deterministically in $O(n^{1 - 1/k})$ rounds in the Broadcast CONGEST model with $O(\log n)$-bit messages.

All graph-theoretic statements use Mathlib's `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.cycleGraph`, `SimpleGraph.Copy`, `SimpleGraph.Free`, and `SimpleGraph.IsBipartiteWith`. All distributed algorithms are formalized directly on `Cslib.Distributed.LocalGraph.BroadcastProtocol` (from `CslibFrontier.Computability.Distributed.LocalGraph.Basic`) with explicit `BitVec b` messages of width $b \le (2c + 2)(\lfloor \log_2 n \rfloor + 1)$ for polynomial node identifier ranges `Fin (n ^ c)`.

## Module Structure & Result Mapping

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2412_11195`) | Module |
| --- | --- | --- |
| Theorem 1 (`theo:c2k`, lines 96–98) | `deterministic_even_cycle_detection_broadcast_congest` | `MainTheorem.lean` |
| Theorem 2 (`lem:density`, lines 104–108) | `exists_even_cycle_of_sum_reachable_degree_gt` | `Density.lean` |
| Lemma 1 (`lem:densitu-for-4cycles`, lines 139–141) | `exists_cycle4_of_sum_neighbor_degree_gt` | `BipartitePeeling.lean` |
| Algorithm 1 (`alg:C4`, lines 155–185) | `c4DetectionProtocol`, `c4Rounds_le`, `c4DetectionProtocol_decides` | `C4Detection.lean` |
| Lemma 2 (`lem:complexity-light-cycles`, lines 205–207) | `lightCycleProtocol`, `lightCycleRounds_le`, `lightCycleProtocol_correct` | `LightAndFiltered.lean` |
| Definition 1 (`def:q-rep`, lines 229–236) | `IsQRepresentative`, `isQRepresentative_iff` | `Representative.lean` |
| Fact 1 (`lem:rep_transi`, lines 240–242) | `IsQRepresentative.trans` | `Representative.lean` |
| Lemma 3 (Monien, `lem:erdos`, lines 246–254) | `exists_qRepresentative_card_le`, `isQRepresentative_powersetCard_eq` | `Representative.lean` |
| Fact 2 (`fact:not-many-paths`, lines 265–267) | `singleSourceCycle_forward_card_le` | `LightAndFiltered.lean` |
| Fact 3 (`fact:cycle-through-one-vertex`, lines 271–273) | `singleSourceCycleProtocol`, `singleSourceRounds_lt`, `singleSourceCycleProtocol_correct` | `LightAndFiltered.lean` |
| Algorithm 2 (`alg_C2k`, lines 286–333) | `evenCycleProtocol`, `evenCycleRounds_le`, `evenCycleProtocol_decides` | `MainTheorem.lean` |
| Lemma 4 (Burr, `lem:de-Burr`, lines 391–393) | `exists_bipartite_subgraph_card_edgeFinset_ge` | `BipartitePeeling.lean` |
| Fact 4 (`fact:size_edges`, lines 408–410) | `exists_dense_bipartite_subgraph` | `BipartitePeeling.lean` |
| Fact 5 (`fact:OUT_to_IN`, lines 541–543) | `literalOut_subset_literalIn` (literal), `mem_inEdges_along_path` (repaired) | `SourceNotes.lean`, `Density.lean` |
| Lemma 5 (`lem:path_to_z`, lines 550–552) | `exists_path_of_mem_inEdges` (repaired; see Formalization Notes) | `Density.lean` |
| Fact 6 (`fact:deg_F`, lines 572–574) | `peelBipartite_deg_in_ge` | `BipartitePeeling.lean` |
| Fact 7 (`fact:deg_ker`, lines 580–582) | `peelBipartite_core_deg_ge` | `BipartitePeeling.lean` |
| Fact 8 (`fact:OUT_size`, lines 588–590) | `peelBipartite_out_card_lt` | `BipartitePeeling.lean` |
| Fact 9 (`fact:size_IN`, lines 596–598) | `peelBipartite_in_sdiff_out_card_le`, `peelBipartite_in_card_le` | `BipartitePeeling.lean` |
| Lemma 6 (`lem:cycle`, lines 613–615) | `exists_even_cycle_of_nonempty_core` | `Density.lean` |
| Lemma 7 (`lem:ker`, lines 689–691) | `exists_nonempty_core` (repaired; see Formalization Notes) | `Density.lean` |

Concrete non-vacuity witnesses for Algorithm 2 are included in `MainTheorem.lean` (`evenCycleProtocol_rejects_cycleGraph_four`, `evenCycleProtocol_accepts_cycleGraph_five`, and `evenCycleProtocol_rejects_cycleGraph_six`).

## Formalization Notes

Both main theorems of `arXiv:2412.11195` (Theorem 1 / `theo:c2k` and Theorem 2 / `lem:density`) hold verbatim as stated and are proved unconditionally in `MainTheorem.lean` and `Density.lean`. During the formalization of Section 4's intermediate virtual-broadcast argument, two localized discrepancies in `main.tex` were identified, witnessed with explicit counterexamples under all standing hypotheses in `SourceNotes.lean`, and sharply repaired in `Density.lean`:

1. **Path-consistency in Eq. (3) (`eq:IN_recur`, `main.tex:458`) and Lemma 5 (`lem:path_to_z`, `main.tex:550-552`)**:
   - In `main.tex:458`, the literal recurrence defines $\mathsf{in}_i(u)$ as the union of $\mathsf{out}_{i-1}(w)$ over neighbors $w \in N(u)$ admitting *some* length-$(i-1)$ simple path from $X$ avoiding $u$, without checking that the specific edge $e = \{x, y\} \in \mathsf{out}_{i-1}(w)$ arrived at $w$ along a simple path starting at $x$ and avoiding $u$.
   - Under this literal recurrence, Lemma 5 (`lem:path_to_z`, `main.tex:550-552`) does not hold at $k = 3, \ell = 2$: an edge $e = \{x_0, y_0\}$ can propagate $x_0 \to w_0 \to x_0$ into $\mathsf{in}_2(x_0)$ whenever $w_0$ also has a distinct neighbor $x_1 \in X$, even though no length-$2$ simple path begins and ends at $x_0$. This is witnessed under all standing hypotheses of Section 4 (connected 229-vertex graph `ceGraph` with dense $R_2(v)$ and bipartite subgraph `ceH` with $|E(H)| > (2k)^2 n$) by `Papers.arxiv_2412_11195.counterexample_literal_lemma5` in `SourceNotes.lean`.
   - **Sharp repair**: In `Density.lean`, `inEdges` is defined path-consistently (`e = {x, y} ∈ inEdges i u` iff there exists a simple path of length $i$ from $x$ to $u$ whose vertices $p_j$ for $j < i$ all satisfy $e \in \mathsf{out}_j(p_j)$). This preserves Facts 6–9 verbatim, makes Fact 5 (`mem_inEdges_along_path`) and Lemma 5 (`exists_path_of_mem_inEdges`) hold unconditionally, and completes the proofs of Lemma 6, Lemma 7, and Theorem 2.

2. **Upper index in Lemma 7 (`lem:ker`, `main.tex:689-691`)**:
   - The statement of Lemma 7 (`main.tex:690`) writes $i \in \{1, \dots, \ell - 1\}$, whereas the paper's own proof of Lemma 7 (`main.tex:696-700`, considering $\mathsf{out}_\ell(v)$) and Lemma 6 (`main.tex:614`, quantifying over $i \in \{1, \dots, \ell\}$) use the range $\{1, \dots, \ell\}$.
   - For $k = 2, \ell = 1$ (permitted by $1 \le \ell \le k - 1$), the set $\{1, \dots, \ell - 1\}$ is empty, so the literal statement fails on $K_{26}$ ($625 > 624 = 6 \cdot 4^1 \cdot 26$). This is witnessed under all standing hypotheses by `Papers.arxiv_2412_11195.counterexample_literal_lemma7_index` in `SourceNotes.lean`.
   - **Sharp repair**: In `Density.lean`, `exists_nonempty_core` quantifies over `i ∈ Finset.Icc 1 ℓ`, matching Lemma 6 and the paper's proof, and yields Theorem 2 for all $k \ge 2$ and $1 \le \ell \le k - 1$.

3. **Wording clarification in Fact 3 (`fact:cycle-through-one-vertex`, `main.tex:271-273`)**:
   - Line 272 writes "$2k$-path in $G$ containing $v$" where the label (`fact:cycle-through-one-vertex`), the surrounding Section 2.4.2 construction (`main.tex:259-263`), and its application in Section 3.2 (`main.tex:369`) refer to a "$2k$-cycle in $G$ containing $v$". `singleSourceCycleProtocol_correct` formalizes $2k$-cycle detection through $v$ (`HasCycleThrough G k v`).
