# New results for the detection of bicliques (`arXiv:2412.11234`)

Lean 4 (`v4.36.0`) formalization of George Manoussakis, *"New results for the detection of bicliques"* (`arXiv:2412.11234`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *New results for the detection of bicliques*
- **Author(s)**: George Manoussakis
- **Copyright**: Copyright © 2024 George Manoussakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11234 (`arXiv:2412.11234`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions and sound results of Section 4 of `main.tex` (`arXiv:2412.11234`), built directly on Mathlib's `SimpleGraph`, `SimpleGraph.bipartiteDoubleCover`, `SimpleGraph.IsBipartite`, `SimpleGraph.IsCompleteBetween`, `SimpleGraph.IsIndepSet`, `SimpleGraph.dist`, and `SimpleGraph.induce`:

- **Section 4.2 — Enumeration of non-induced maximal bicliques**: Formalized in full under standard Lean axioms, including Definition 1 (`doubleCover := SimpleGraph.bipartiteDoubleCover`), exact preservation of maximum degree (`Δ(G_1) = Δ(G)`), the two-to-one correspondence between maximal induced bicliques of `G_1` and maximal non-induced bicliques of `G`, the minimum-rank deduplication bijection (`dedupFilter_bijective`), and the `O(α Δ^2)` total-time bound (`enumeration_total_time_le`).
- **Section 4.3 — Sound results**: Formalized in full under standard Lean axioms, including Definitions 2 and 3 (`G_i` and `G_{i,k}` with sharp order bounds `|V(G_i)| ≤ Δ^2 + 1` and `|V(G_{i,k})| ≤ 2Δ`), Lemma 2, Algorithm 1, Theorem 1 (`\label{corre}`, correctness of Algorithm 1 on any finite graph with at least one edge), bipartite-graph sufficiency theorems showing that Lemma 1, Lemma 3, and Corollary 1 hold for bipartite graphs, and the sharp corrected complexity bound `O(n c^{2Δ} Δ^{d+1})` for Algorithm 1 (`algo1_complexity_two_delta`).
- **Section 4.3 — Refuted key claims and omitted dependents**: Four compiled claims of Section 4.3 (Lemma 1, Lemma 3, Corollary 1, and Theorem 2) do not hold as stated on general graphs and are formally disproved under standard Lean axioms on concrete connected graphs satisfying all standing hypotheses (`standing_hypotheses_nonvacuity`). Two downstream counting claims whose proofs depend on refuted Corollary 1 and Theorem 2 (Theorem 3 and Corollary 2) are therefore not formalized.

## Refuted Key Results

Each disproof below is proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2412_11234`, retaining all standing and local hypotheses of `arXiv:2412.11234` (whose joint satisfiability on connected finite simple graphs with edges is witnessed by `Papers.arxiv_2412_11234.standing_hypotheses_nonvacuity`):

- **Lemma 1 (`\label{vert}`, `main.tex:122-125`, `arXiv:2412.11234`)** — Refuted by `Papers.arxiv_2412_11234.not_lemma_vert` (and for non-induced bicliques by `Papers.arxiv_2412_11234.not_lemma_vert_nonInduced`) on the connected `5`-cycle `C_5` (`c5Graph`), where `G_0 = C_5` has maximum biclique `{1, 2, 3}` omitting `v_0 = 0`. Strongly refuted by `Papers.arxiv_2412_11234.not_exists_maximumBiclique_mem_first` on the connected `7`-vertex graph `H_7` (`h7Graph`), where `G_0 = H_7` has maximum biclique size `5` while every biclique containing `v_0 = 0` has size at most `4`, so no maximum biclique of `G_0` contains `v_0`. See `## Formalization Notes`.
- **Lemma 3 (`\label{atm1}`, `main.tex:144-147`, `arXiv:2412.11234`)** — Refuted by `Papers.arxiv_2412_11234.not_lemma_atm1` on `C_5` (`c5Graph`) under the identity ordering: the maximum biclique `{1, 2, 3}` has lowest-ranked vertex `1`, yet is still an induced subgraph of `G_0` (`0 ≠ 1`). See `## Formalization Notes`.
- **Corollary 1 (`\label{main}`, `main.tex:156-159`, `arXiv:2412.11234`)** — Refuted by `Papers.arxiv_2412_11234.not_corollary_main` on `C_5` (`c5Graph`) under the identity ordering: the maximum biclique `{1, 2, 3}` is an induced subgraph of both `G_0` and `G_1`, rather than a unique `G_i`. (The Corollary-1-based counting sum in the proof of Theorem 3 at `main.tex:233` is additionally refuted on `C_5` by `Papers.arxiv_2412_11234.not_sum_countMaxBicliques_Gi_eq`.) See `## Formalization Notes`.
- **Theorem 2 (`\label{algcom}`, `main.tex:207-210`, `arXiv:2412.11234`)** — Refuted by `Papers.arxiv_2412_11234.not_theorem_algcom` (and even allowing an optimal per-graph vertex ordering by `Papers.arxiv_2412_11234.not_theorem_algcom_exists_ordering`) for every exponential base `c > 1` via the connected complete bipartite family `K_{Δ,Δ}` (`kBip Δ`): under every vertex ordering `σ`, the first iteration constructs `Δ` subgraphs `G_{0,x}` each of exact order `2Δ` (`kBip_subVertsPair_zero_eq_univ`), so invoking a subroutine of cost `c^m` incurs time at least `Δ c^{2Δ} ∉ O(n c^Δ Δ^{O(1)})`. See `## Formalization Notes`.

**Downstream results not formalized (depend on refuted Corollary 1 and Theorem 2):** Theorem 3 (`\label{countt}`, `main.tex:224-227`; its Corollary-1-based `G_i` counting sum at `main.tex:233` is also refuted by `Papers.arxiv_2412_11234.not_sum_countMaxBicliques_Gi_eq`) and Corollary 2 (`\label{countcor}`, `main.tex:242-245`).

## Formalization Notes

1. **Biclique convention (`main.tex:84-103, 108-204`)**: Throughout the paper, bicliques are complete bipartite subgraphs `K_{a,b}` with both bipartition classes nonempty (`a, b ≥ 1`); this is required both for the two-to-one correspondence and minimum-rank filter in Section 4.2 (`main.tex:89, 100`) and for the distance-`2` containment argument in Lemma 2 (`main.tex:140`) and neighbor selection in Theorem 1 (`main.tex:200`). In Section 4.2, a minor notation slip in `main.tex:100` swaps `x` and `x'` in the definition of `f : V ∪ V' → V`; we formalize the intended canonical projection `Sum.elim id id`. In Section 4.3, Theorem 1 tacitly assumes `G` contains at least one edge (so that a maximum biclique exists), which we state explicitly as `∃ u v, G.Adj u v`.
2. **Non-bipartite counterexamples to Lemma 1, Lemma 3, and Corollary 1 (`main.tex:122-159`, `arXiv:2412.11234`)**: The proof of Lemma 1 (`main.tex:128`) notes that `N_i(v_i) ⊆ N(v_i)` and `N_i^2(v_i) ∩ N(v_i) = ∅`. When `G` is bipartite, `N_i(v_i)` and `{v_i} ∪ N_i^2(v_i)` are independent sets on opposite sides of the bipartition, so `v_i` can always be added to any biclique in `G_i` missing it. We prove these positive bipartite versions in `lemma_vert_of_isBipartite`, `lemma_atm1_of_isBipartite`, and `corollary_main_of_isBipartite`. On general graphs, however, edges can occur inside `N_i(v_i)` or `N_i^2(v_i)` (as in odd cycles). On `C_5` (`c5Graph`, connected and triangle-free, so induced and non-induced bicliques coincide), `G_0 = C_5` contains the maximum biclique `{1, 2, 3}` omitting `v_0 = 0`, refuting Lemma 1 (`not_lemma_vert`, `not_lemma_vert_nonInduced`), Lemma 3 (`not_lemma_atm1`), and Corollary 1 (`not_corollary_main`). On `H_7` (`h7Graph`), every biclique containing `v_0` has size at most `4` while `{1, 3, 4, 5, 6}` has size `5`, showing that no maximum biclique of `G_0` contains `v_0` (`not_exists_maximumBiclique_mem_first`). Notably, Theorem 1 remains true on all finite graphs with at least one edge because its proof only requires the existence half of Corollary 1 (Lemma 2).
3. **Exponent factor in Theorem 2 (`main.tex:207-220`, `arXiv:2412.11234`)**: Each subgraph `G_{i,k}` has vertex set `{v_i} ∪ N_i(v_i) ∪ (N_i(x) ∩ N_i^2(v_i))`, whose cardinality satisfies the sharp bound `|V(G_{i,k})| ≤ 1 + Δ + (Δ - 1) = 2Δ` (`card_subVertsPair_le`), attained with equality on `K_{Δ,Δ}` under every vertex ordering (`kBip_subVertsPair_zero_eq_univ`). Substituting `|V(G_{i,k})| = O(Δ)` into `c^{|V(G_{i,k})|}` in `main.tex:217` drops the constant factor `2` in the exponent, whereas for any `c > 1`, `c^{2Δ}` grows exponentially faster than `c^Δ Δ^{O(1)}` (`not_theorem_algcom`, `not_theorem_algcom_exists_ordering`). The sharp running-time bound for Algorithm 1 is `O(n c^{2Δ} Δ^{d+1})`, proved in `algo1_complexity_two_delta`.
4. **Omitted counting claims: Theorem 3 (`main.tex:224-239`) and Corollary 2 (`main.tex:242-252`)**: The first part of the proof of Theorem 3 (`main.tex:233`) relies directly on refuted Corollary 1 to sum maximum-biclique counts over `G_i` (which strictly overcounts on `C_5`, proved in `not_sum_countMaxBicliques_Gi_eq`). The second part (`main.tex:236`) repeats the `G_{i,k}` complexity step of refuted Theorem 2 (yielding `c^{2Δ}` rather than `c^Δ`) and ends mid-argument right after noting that summing over `G_{i,k}` overcounts each maximum biclique. Corollary 2 (`main.tex:242-252`) relies directly on Theorem 3 (and its proof at `main.tex:249` writes size `k - 1` inside `G_{i,k}`, even though `v_i` remains a vertex of `G_{i,k}`). Both claims are therefore omitted as downstream of refuted Corollary 1 and Theorem 2.

## Module Structure

- `Papers/arxiv_2412_11234.lean`: Public re-export umbrella module.
- `Papers/arxiv_2412_11234/Defs.lean`: Core biclique definitions, suffix neighborhoods, `G_i`, `G_{i,k}`, and sharp order bounds.
- `Papers/arxiv_2412_11234/Enumeration.lean`: Section 4.2 bipartite double cover, two-to-one correspondence, deduplication bijection, and `O(α Δ^2)` total-time bound.
- `Papers/arxiv_2412_11234/Algorithm.lean`: Section 4.3 Lemma 2, bipartite sufficiency, Algorithm 1, Theorem 1 (correctness), and sharp `O(n c^{2Δ} Δ^{d+1})` complexity bound.
- `Papers/arxiv_2412_11234/Counterexamples.lean`: Disproofs of Lemma 1, Lemma 3, Corollary 1, Theorem 2, and the Theorem 3 `G_i`-sum formula, plus standing-hypothesis non-vacuity witnesses.

## Statement Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2412_11234` | Status |
| :--- | :--- | :--- |
| Definition 1 (`\label{fdef}`, L84–87) | `doubleCover`, `doubleCover_isBipartite`, `doubleCover_card_verts`, `doubleCover_maxDegree` | Formalized |
| §4.2 two-to-one correspondence (L89, L97) | `doubleCover_fiber_eq`, `card_maximalBicliques_doubleCover_eq_two_mul` | Formalized |
| §4.2 deduplication filter & `O(α Δ^2)` bound (L100–102) | `doubleCoverProj_injOn_of_isInducedBiclique`, `dedupFilter_bijective`, `enumeration_total_time_le` | Formalized |
| Definition 2 (`\label{graph}`, L112–115) | `subVerts`, `inducedGi`, `card_subVerts_le` | Formalized |
| Definition 3 (L117–119) | `subVertsPair`, `inducedGik`, `card_subVertsPair_le` | Formalized |
| Lemma 1 (`\label{vert}`, L122–125) | `not_lemma_vert`, `not_lemma_vert_nonInduced`, `not_exists_maximumBiclique_mem_first` (+ bipartite `lemma_vert_of_isBipartite`) | Refuted on general graphs |
| Lemma 2 (`\label{atl1}`, L131–134) | `biclique_subset_subVerts_min`, `lemma_atl1` | Formalized |
| Lemma 3 (`\label{atm1}`, L144–147) | `not_lemma_atm1`, `not_subset_subVerts_of_gt` (+ bipartite `lemma_atm1_of_isBipartite`) | Refuted on general graphs |
| Corollary 1 (`\label{main}`, L156–159) | `not_corollary_main` (+ bipartite `corollary_main_of_isBipartite`) | Refuted on general graphs |
| Algorithm 1 (`\label{algo}`, L162–187) & Theorem 1 (`\label{corre}`, L193–196) | `algo1`, `IsValidMaxBicliqueOracle`, `isValidMaxBicliqueOracle_bruteForce`, `theorem_corre`, `algo1_nonempty` | Formalized |
| Theorem 2 (`\label{algcom}`, L207–210) | `not_theorem_algcom`, `not_theorem_algcom_exists_ordering` (+ sharp bound `algo1_complexity_two_delta`) | Refuted for `c > 1` |
| Theorem 3 (`\label{countt}`, L224–227) | `not_sum_countMaxBicliques_Gi_eq` (L233 sum); main claim depends on refuted Corollary 1 & Theorem 2 | Downstream of refuted Corollary 1 & Theorem 2 |
| Corollary 2 (`\label{countcor}`, L242–245) | Depends on refuted Corollary 1 & Theorem 2 (`## Refuted Key Results`) | Downstream of refuted Corollary 1 & Theorem 2 |
