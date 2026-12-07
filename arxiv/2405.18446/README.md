# `arxiv-2405.18446` — Two lower bounds for maximum matching

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`)
formalization of:

> Fedor Kuyanov, *Two lower bounds for maximum matching*, `arXiv:2405.18446`
> (`main.tex`).

## Source & Attribution

- **Title**: Two lower bounds for maximum matching
- **Author**: Fedor Kuyanov (HSE University, Moscow, Russian Federation)
- **Copyright**: Copyright © 2024 Fedor Kuyanov (retained by the author under the CC BY 4.0 license)
- **Source**: `https://arxiv.org/abs/2405.18446` (`arXiv:2405.18446v1`, `arXiv math.CO`, dated
  2024-05-25, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  `https://creativecommons.org/licenses/by/4.0/` (legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: The original work and this derived formalization are provided as-is
  without warranties of any kind (see Section 5 of
  `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2405_18446.lean`,
  `Papers/arxiv_2405_18446/*.lean`), and `README.md` are an AI-generated Lean 4
  formalization adapted from the source preprint by translating and formalizing its mathematical
  definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original
  author or copyright holder is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, theorems, sharpness
constructions, and remarks in `main.tex` (`lines 1–137`). Every
result is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external theorem axioms or unproven conjectures.

All declarations live in `namespace Papers.arxiv_2405_18446`, built directly over Mathlib's
`SimpleGraph`, canonical matching sizes and covered vertex sets (`SimpleGraph.IsMatchingSet`,
`SimpleGraph.edgeMatchingVerts`, `SimpleGraph.maxMatchingSize`), and Vizing's theorem
(`SimpleGraph.colorable_lineGraph_maxDegree_add_one`). The cleared-denominator integer forms
`estimate1_mul` and `estimate2_mul` hold for all finite simple graphs (including empty, edgeless,
and `Δ ≤ 1` graphs), while the real-division statements `estimate1` and `estimate2` carry explicit
domain guards (`[Nonempty V]` and `0 < G.maxDegree`) to avoid division by zero.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2405_18446.lean`](Papers/arxiv_2405_18446/) | Pure re-export umbrella for `Basic` and `Bounds`. |
| [`Basic.lean`](Papers/arxiv_2405_18446/Basic.lean) | Internal and external matching degrees (`matchingInDegree`, `matchingOutDegree`), symmetric edge sums (`sym2PairSum`, `matchingEdgeContribution`), all four parts of Lemma 1 (`degree_lemma_one`–`degree_lemma_four`, `degree_lemma`), internal/external edge partition (`inEdges`, `outEdges`), and the edge-counting identity (`two_mul_inEdges_card_eq`, `outEdges_card_eq`, `edge_lemma_nat`, `edge_lemma`). |
| [`Bounds.lean`](Papers/arxiv_2405_18446/Bounds.lean) | Theorem 1 (`estimate1_mul`, `estimate1`, `estimate1_ge_trivial`), Theorem 2 (`estimate2_mul`, `estimate2`, `estimate2_of_edgeFinset_nonempty`, `estimate2_ge_trivial`), the sharpness family of `r` disjoint triangles (`disjointTriangles`, `estimate2_eq_disjointTriangles`, `estimate2_constant_sharp`), joint non-vacuity witness (`disjointTriangles_two_witness`), and the Vizing comparison (`card_edgeFinset_le_maxDegree_add_one_mul_maxMatchingSize`, `estimate1_mul_of_vizing`, `estimate2_mul_of_vizing`). |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1, Vizing remark (`line 39`) | `card_edgeFinset_le_maxDegree_add_one_mul_maxMatchingSize`, `estimate1_mul_of_vizing`, `estimate2_mul_of_vizing` | Derives `\|E(G)\| ≤ (Δ(G) + 1) * ν(G)` from `SimpleGraph.colorable_lineGraph_maxDegree_add_one` and recovers both bounds for `\|V\| ≥ 1` and `Δ(G) ≥ 2`. |
| Section 1, trivial bounds & sharpness (`line 48`) | `estimate1_ge_trivial`, `estimate2_ge_trivial`, `disjointTriangles`, `card_edgeFinset_disjointTriangles`, `disjointTriangles_maxDegree`, `maxMatchingSize_disjointTriangles`, `estimate2_eq_disjointTriangles`, `estimate2_constant_sharp` | Shows `m / (2n) ≤ m / n` and `m / (2d) ≤ (2 / 3) * m / d`, constructs `r` disjoint triangles with `3r` vertices/edges, `Δ = 2`, `ν = r`, exact equality for `r ≥ 1`, and sharpness of `2 / 3`. |
| Section 1, `d_in(u)`, `d_out(u)` (`line 50`) | `matchingInDegree`, `matchingOutDegree`, `matchingInDegree_add_matchingOutDegree_eq_degree`, `matchingOutDegree_eq_zero_iff` | Internal and external neighbor counts relative to `edgeMatchingVerts M`. |
| Section 1, Lemma 1 (`\label{degree-lemma}`, `lines 52–67`) | `degree_lemma_one`, `degree_lemma_two`, `degree_lemma_three`, `degree_lemma_four`, `degree_lemma` | Establishes `d_in(u) + d_out(u) ≤ Δ(G)`, `d_in(u) ≤ 2k`, `d_out(u) ≤ n - 2k`, and the dichotomy `d_out(u) = d_out(v) = 1 ∨ d_out(u) = 0 ∨ d_out(v) = 0` for each matching edge `s(u, v) ∈ M`. |
| Section 1, Lemma 2 (`\label{edge-lemma}`, `lines 69–80`) | `inEdges`, `outEdges`, `card_edgeFinset_eq_inEdges_add_outEdges`, `two_mul_inEdges_card_eq`, `outEdges_card_eq`, `edge_lemma_nat`, `edge_lemma` | Establishes `2 m_in = ∑ (d_in(u) + d_in(v))`, `m_out = ∑ (d_out(u) + d_out(v))`, and `\|E(G)\| = ∑ s(u, v) ∈ M, ((d_in(u) + d_in(v)) / 2 + d_out(u) + d_out(v))`. |
| Section 1, Theorem 1 (`\label{estimate1}`, `lines 84–99`) | `estimate1_mul`, `estimate1` | Proves `\|E(G)\| ≤ ν(G) * \|V\|` for all finite graphs and `\|E(G)\| / \|V\| ≤ ν(G)` when `Nonempty V`. |
| Section 1, Theorem 2 (`\label{estimate2}`, `lines 101–122`) | `estimate2_mul`, `estimate2`, `estimate2_of_edgeFinset_nonempty` | Proves `2 * \|E(G)\| ≤ 3 * ν(G) * Δ(G)` for all finite graphs and `(2 / 3) * \|E(G)\| / Δ(G) ≤ ν(G)` when `0 < Δ(G)`. |
