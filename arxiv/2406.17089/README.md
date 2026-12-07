# Spectral Conditions of Pancyclicity for `t`-Tough Graphs (`arXiv:2406.17089`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir I. Benediktovich, *"Spectral conditions of pancyclicity for `t`-tough graphs"* (`arXiv:2406.17089v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Spectral conditions of pancyclicity for t-tough graphs*
- **Author(s)**: Vladimir I. Benediktovich
- **Copyright**: Copyright © 2024 Vladimir I. Benediktovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17089v1 (`arXiv:2406.17089v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Main Results

This package formalizes all core definitions, all three main theorems (Theorems 2.1, 2.2, and 2.3), and the foundational propositions and spectral lemmas (Propositions 2.1–2.6, Lemmas 2.2–2.4, the `3`-tough `(n - 2)`-closure lemma, and Bondy's 1971 pancyclicity theorem) from `arXiv:2406.17089v1` inside `namespace Papers.arxiv_2406_17089`.

To prove Theorems 2.1–2.3 unconditionally under standard Lean axioms without introducing external axioms, the proof of Theorem 2.1 establishes Hamiltonicity directly via Bondy–Chvátal closure (`t = 1`), our self-contained proof of Hoàng–Robin `(n - 1)`-closure (`t = 2`, Propositions 2.4–2.5), and our self-contained `3`-tough `(n - 2)`-closure theorem (`t = 3`), and then upgrades Hamiltonicity to strict pancyclicity via our self-contained proof of Bondy's 1971 pancyclicity theorem (`n^2 < 4 |E(G)|`). Consequently, the cited background propositions from Hoàng (1995) (Propositions 2.7–2.10) and the general `t ≥ 2` case of Lemma 2.1 (Hoàng–Robin 2024) are bypassed rather than assumed as axioms; the definitions of Hoàng's predicate `P(t)` (`SatisfiesHoangCond`) and exceptional graph `S_{4k}` (`exceptionalGraphS`) are nevertheless formalized in `Defs.lean`. Moreover, for `t ∈ {1, 2, 3}` on a nonempty graph, `t`-toughness automatically implies connectedness (`SimpleGraph.IsTough.connected`), and the edge lower bound implies `n^2 < 4 |E(G)|` (ruling out bipartite graphs), so the signatures of Theorems 2.1–2.3 and Proposition 2.6 omit a redundant `G.Connected` hypothesis and prove strict `IsPancyclic G` first before concluding `IsPancyclic G ∨ G.IsBipartite`.

### Module Summary

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2406_17089.lean](Papers/arxiv_2406_17089/) | Package entrypoint re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2406_17089/Defs.lean) | Definitions 2.1–2.3 (`IsTough`, `toughness`, `kClosure`), `IsPancyclic`, `SatisfiesHoangCond`, `exceptionalGraphS`, Propositions 2.1–2.3, Lemma 2.3 |
| [Closure.lean](Papers/arxiv_2406_17089/Closure.lean) | Propositions 2.4–2.5 (`2`-tough `(n - 1)`-closure stability) and `3`-tough `(n - 2)`-closure stability |
| [Pancyclicity.lean](Papers/arxiv_2406_17089/Pancyclicity.lean) | Bondy's pancyclicity theorem (`n^2 < 4 |E(G)|` on a Hamiltonian graph implies pancyclicity) |
| [EdgeTheorem.lean](Papers/arxiv_2406_17089/EdgeTheorem.lean) | Theorem 2.1 (edge-count pancyclicity conditions for `t ∈ {1, 2, 3}`) |
| [SpectralTheorems.lean](Papers/arxiv_2406_17089/SpectralTheorems.lean) | Spectral re-exports (`adjSpectralRadius`, `signlessLapMatrix`, `signlessLapSpectralRadius`), Lemma 2.2 (Hong 1988), Proposition 2.6, Theorem 2.2, Lemma 2.4 (signless Laplacian bound and equality), Theorem 2.3 (repaired + literal vacuity proof), and non-complete joint witnesses on `K_n - e` |

### Declaration Mapping

| Source Item (`paper.tex`) | Lean Declaration (`Papers.arxiv_2406_17089.*`) | Notes |
| :--- | :--- | :--- |
| Def. 2.1 | `IsTough` | Re-exports `SimpleGraph.IsTough` |
| Def. 2.2 | `toughness` | Re-exports `SimpleGraph.toughness` |
| Prop. 2.1 | `proposition_2_1` | Reuses `SimpleGraph.toughness_mono` |
| Prop. 2.2 | `proposition_2_2` | `τ(G) ≤ κ(G) / 2` for `G ≠ ⊤` |
| Prop. 2.3 | `proposition_2_3`, `two_mul_le_minDegree_of_isTough_nat` | `2t ≤ δ(G)` for `G ≠ ⊤` |
| Prop. 2.4 | `proposition_2_4` | `2`-tough single-edge `(n - 1)`-closure stability |
| Def. 2.3 | `IsKClosed`, `kClosureStep`, `kClosure` | Unique smallest `k`-closed supergraph |
| Prop. 2.5 | `proposition_2_5` | `2`-tough `(n - 1)`-closure stability |
| Lemma 2.1 (`t = 2`) | `isHamiltonian_sup_edge_iff_of_isTough_three`, `isHamiltonian_kClosure_sub_two_iff_of_isTough_three` | `3`-tough `(n - 2)`-closure used in Theorem 2.1 Case 3 |
| Prop. 2.6 | `proposition_2_6` | Spectral radius Hamiltonicity condition (Cai–Yu–Xu–Yu 2022) |
| Predicate `P(t)`, `S_n` | `SatisfiesHoangCond`, `exceptionalGraphS` | Degree-sequence predicate and Figure 1 family |
| Theorem 2.1 | `theorem_2_1`, `theorem_2_1_one`, `theorem_2_1_two`, `theorem_2_1_three`, `isPancyclic_of_isTough_of_card_edgeFinset` | Strengthened to strict pancyclicity; connectedness follows from `t ≥ 1` |
| Lemma 2.2 | `lemma_2_2_le`, `lemma_2_2_eq_iff`, `lemma_2_2_lt_of_ne` | Hong's bound `ρ(G) ≤ √(2m - n + 1)` and equality iff `K_n` or `K_{1, n-1}` |
| Lemma 2.3 | `lemma_2_3`, `toughness_completeBipartiteGraph_one_one`, `not_isTough_one_star` | `τ(K_{m,n}) = m / n` for `m ≤ n, 2 ≤ n` (see Formalization Notes) |
| Theorem 2.2 | `theorem_2_2`, `isPancyclic_of_isTough_of_adjSpectralRadius` | Adjacency spectral radius condition |
| Lemma 2.4 | `lemma_2_4_le`, `lemma_2_4_eq_iff` | `q(G) ≤ 2m / (n - 1) + n - 2` and equality iff `K_n` or `K_{1, n-1}` |
| Theorem 2.3 | `theorem_2_3`, `isPancyclic_of_isTough_of_signlessLapSpectralRadius`, `theorem_2_3_literal_vacuous` | Sharp repaired `n^2` numerator + literal `2 n^2` vacuity proof (see Formalization Notes) |
| Joint witnesses | `exists_noncomplete_witness_all_main_theorems` | Non-complete `t`-tough witnesses `K_n - e` for `(1, 8), (2, 16), (3, 28)` |

## Formalization Notes

1. **Numerator coefficient in Theorem 2.3 (`paper.tex`, `arXiv:2406.17089v1`)**:
   In the source text, the signless Laplacian hypothesis of Theorem 2.3 is printed as
   `q(G) ≥ (2 n^2 + 10 t^2 - 4 t n + 2 t - n) / (n - 1) + n - 2`,
   and the proof deduces `m > C(n - 2t, 2) + 3 t^2` by comparing against Lemma 2.4 (`q(G) ≤ 2m / (n - 1) + n - 2`). Expanding `2 * (C(n - 2t, 2) + 3 t^2)` yields `n^2 + 10 t^2 - 4 t n + 2 t - n` (with leading term `n^2`, not `2 n^2`). With the printed `2 n^2`, the right-hand side exceeds `q(K_n) = 2(n - 1) ≥ q(G)` by `((n - 2t)^2 + 6 t^2 + 2 t) / (n - 1) > 0` for every finite simple graph of order `n ≥ 2` and every `t ≥ 1`, leaving the literal hypothesis unsatisfied by any graph.
   - `Papers.arxiv_2406_17089.theorem_2_3_literal_vacuous` proves under standard Lean axioms that every finite simple graph of order `n ≥ 2` strictly fails the literal `2 n^2` inequality for all `t ≥ 1`.
   - `Papers.arxiv_2406_17089.theorem_2_3` and `Papers.arxiv_2406_17089.isPancyclic_of_isTough_of_signlessLapSpectralRadius` prove the intended sharp bound with numerator `n^2 + 10 t^2 - 4 t n + 2 t - n`, witnessed non-vacuously on the non-complete `t`-tough graphs `K_n - e` in `Papers.arxiv_2406_17089.exists_noncomplete_witness_all_main_theorems`.

2. **Non-complete boundary case in Lemma 2.3 (`paper.tex`, `arXiv:2406.17089v1`)**:
   Lemma 2.3 states that `τ(K_{m,n}) = m / n` whenever `m ≤ n`. For `m = n = 1` (and `m = 0, n = 1`), the graph `K_{1,1} ≅ K_2` (respectively `K_{0,1} ≅ K_1`) is complete, so by Definition 2.2 its toughness is `+∞` (`⊤`) rather than `m / n`.
   - `Papers.arxiv_2406_17089.toughness_completeBipartiteGraph_one_one` formally records `(completeBipartiteGraph (Fin 1) (Fin 1)).toughness = ⊤`.
   - `Papers.arxiv_2406_17089.lemma_2_3` states and proves `τ(K_{m,n}) = m / n` for all non-complete complete bipartite graphs (`m ≤ n` and `2 ≤ n`), which covers all star graphs `K_{1, n - 1}` for `n ≥ 3` used in the spectral theorems.

## Upstream Dependencies Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsHamiltonian`, `SimpleGraph.IsBipartite`, `SimpleGraph.cycleGraph`, `SimpleGraph.completeBipartiteGraph`, `ClosureOperator`.
- **TauCeti**: `TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`.
- **PaperLib**:
  - `PaperLib.Combinatorics.SimpleGraph.Toughness.Basic` (`SimpleGraph.IsTough`, `SimpleGraph.toughness`, `SimpleGraph.toughness_mono`, `SimpleGraph.IsTough.ceil_two_mul_le_vertexConnectivity`, `SimpleGraph.IsTough.connected`, `SimpleGraph.Walk.IsCycle.adj_getVert_mod`)
  - `PaperLib.Combinatorics.SimpleGraph.Toughness.ChvatalErdos` (`SimpleGraph.isHamiltonian_of_indepNum_le_vertexConnectivity`)
  - `PaperLib.Combinatorics.SimpleGraph.Hamiltonian` (`SimpleGraph.bondyChvatalClosure`, `SimpleGraph.isHamiltonian_bondyChvatalClosure_iff`, `SimpleGraph.isHamiltonian_sup_edge_iff`)
  - `PaperLib.Combinatorics.SpectralGraph.SpectralRadius` (`SimpleGraph.adjSpectralRadius`, `SimpleGraph.Connected.exists_pos_unit_eigenvector_adjSpectralRadius`, `SimpleGraph.Connected.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul`, `SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec`)
  - `PaperLib.Combinatorics.SpectralGraph.SpectralOperations` (`SimpleGraph.adjSpectralRadius_le_hongShuFang`)
  - `PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian` (`SimpleGraph.signlessLapMatrix`, `SimpleGraph.signlessLapSpectralRadius`, `SimpleGraph.dasBound`, `SimpleGraph.degree_add_avg_le_dasBound`, `SimpleGraph.signlessLapSpectralRadius_le_two_mul_card_edgeFinset_div_card_sub_one_add`, `SimpleGraph.le_signlessLapSpectralRadius_of_dotProduct_mulVec`)
  - `PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron` (`SimpleGraph.Connected.exists_pos_unit_eigenvector_signlessLapSpectralRadius`, `SimpleGraph.Connected.eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul`)
