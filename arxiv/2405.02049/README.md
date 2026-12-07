# Hypertree Shrinking Avoiding Low Degree Vertices (`arXiv:2405.02049`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of:

> Karolína Hylasová and Tomáš Kaiser, *Hypertree shrinking avoiding low degree vertices*
> (`hypertrees.tex`)

## Formalization Notes

Formalization notes (`Papers/arxiv_2405_02049/Errata.lean` for compiling disproofs, and `Papers/arxiv_2405_02049/{Tools,Shrinking}.lean` for amended theorems; all paper declarations reside in `namespace Papers.arxiv_2405_02049`).

### Note 1 — Missing `2 ≤ H.order` (`|V(H)| ≥ 2`) in Theorem 2 (1)

1. **Source location**: `hypertrees.tex`, Section 1, lines `146–154` (Theorem 2, display `(1)`), and proof in Section 4, lines `349–350`.
2. **Explanation / Counterexample**: By the paper's own definition (Section 1, lines `94–98`), a single isolated vertex with zero hyperedges (`H = ({0}, ∅)`, `V(H) = {0}`, `E(H) = ∅`) is a valid sparse hypertree (`|E(H[{0}])| = 0 = 1 - 1`), has rank `0 ≤ 3` (vacuously hyperedges of size at most `k`), and satisfies the paper's simplicity condition (no size-`1` loops, no repeated hyperedges). However, its unique shrinking tree is the `1`-vertex edgeless tree `T` on `{0}`, in which `d_T(0) = 0 < 1 = max {1, ⌊0 / k⌋}`, falsifying inequality `(1)`. (The proof at line `349` asserts *"At the same time, d_T(v) ≥ 1 since T is a tree"*, which holds only for trees on at least `2` vertices.) Notice that Lemma 1 (`d_T(v) ≥ d_H(v) / 100`) and the bound without `max {1, ...}` still hold unconditionally for all orders including `|V(H)| = 1`.
3. **Lean 4 counterexample and formalization**: [`Hypergraph.erratum_hylasovaKaiser_order_one`](Papers/arxiv_2405_02049/Errata.lean) on `trivialOn {0} : Hypergraph (Fin 1)` proves `H.IsSparseHypertree`, `H.IsBounded 3`, `H.maxRank ≤ 3`, `H.order = 1`, and `¬ ∃ T : Graph (Fin 1) (Sym2 (Fin 1)), T.IsTree ∧ H.ShrinksTo T ∧ ∀ v ∈ V(H), max (1 : ℤ) ⌊(H.degree v : ℝ) / 3⌋ ≤ (T.degree v : ℤ)`.
4. **Sharp amended Lean theorems**: `Hypergraph.hylasovaKaiser_shrinking`, `Hypergraph.hylasovaKaiser_shrinking_forall`, `Hypergraph.hylasovaKaiser_shrinking_maxRank`, and `Hypergraph.hylasovaKaiser_shrinking_nat` (`Shrinking.lean`) add `(hord : 2 ≤ H.order)`; `Hypergraph.hylasovaKaiser_shrinking_all_orders` and `Hypergraph.klimosovaThomasse_shrinking` preserve the unconditional bounds for all orders.

---

### Note 2 — Missing non-empty hyperedge hypothesis (`∅ ∉ E(H)`) in Lemma 3 and Lemma 5

1. **Source location**: `hypertrees.tex`, Section 2, lines `171–175` (simplicity definition), Section 3, lines `211–225` (Lemma 3), and Section 4, lines `292–299` (Lemma 5).
2. **Explanation / Counterexample**: Section 2 defines a hypergraph to be simple if it has no size-`1` loops and no repeated hyperedges, which permits the empty set `∅` as a hyperedge (`∅ ∈ E(H)`). An empty hyperedge cannot receive any head vertex `head e ∈ e`, so any hypergraph with `∅ ∈ E(H)` has zero orientations (`IsEmpty H.Orientation`), even while `H = ({0}, {∅})` has finite vertex set, no size-`1` loops, `H.maxRank = 0 ≤ 3`, and satisfies Hall's bound `f(F) ≤ e^*(F)` for `f = 0` and for `⌊d_H(v) / 3⌋ = 0`.
3. **Lean 4 counterexample and formalization**: [`Hypergraph.erratum_hall_orientation_empty_edge`](Papers/arxiv_2405_02049/Errata.lean) (for Lemma 3) and [`Hypergraph.erratum_degree_div_orientation_empty_edge`](Papers/arxiv_2405_02049/Errata.lean) (for Lemma 5), both witnessed by `H = ({0}, {∅})` on `Fin 1`.
4. **Sharp amended Lean theorems**: `Hypergraph.hall_orientation_iff_indegree`, `Hypergraph.hall_orientation_le_indegree_int`, `Hypergraph.hall_orientation_le_indegree_finset_int`, `Hypergraph.hall_orientation_le_indegree_nat`, `Hypergraph.degree_div_orientation_forall`, and `Hypergraph.degree_div_orientation_maxRank` (`Tools.lean`) add `(hne : H.HasNonemptyEdges)`.

---

### Note 3 — Missing nonempty vertex set (`V(G).Nonempty`) in Theorem 4 (4)

1. **Source location**: `hypertrees.tex`, Section 3, lines `270–281` (Theorem 4, display `(4)`).
2. **Explanation / Counterexample**: For the empty graph `⊥` (`V(G) = ∅`, order `n = 0`), deleting zero colors (`r = 0`) leaves `0 ≤ 0 + 1` components and any integer-signed condition `0 ≤ r ≤ 0 - 2 = -2` holds vacuously, yet `⊥` has no spanning tree (`Graph.IsTree` requires a nonempty connected graph).
3. **Lean 4 counterexample and formalization**: [`Graph.erratum_suzuki_empty_graph`](Papers/arxiv_2405_02049/Errata.lean) proves both the `ℕ`-truncated (`r ≤ V(G).ncard - 2`) and `ℤ`-signed (`(r : ℤ) ≤ (V(G).ncard : ℤ) - 2`) deletion bounds hold on `(⊥ : Graph α β)`, yet `¬ ∃ T : Graph α β, T.IsRainbowSpanningTree ⊥ c`.
4. **Sharp amended Lean theorems**: `Graph.suzuki_rainbowSpanningTree_iff_finset`, `Graph.suzuki_rainbowSpanningTree_iff_int_finset`, `Graph.suzuki_rainbowSpanningTree_iff_set`, and `Graph.suzuki_zero_colors_iff_connected` (`Tools.lean`) add `(hV : V(G).Nonempty)`.

---

### Note 4 — Missing existence of a spanning hypertree (`∃ H₀, H₀.IsSpanningHypertree H`) in the hypertree matroid basis characterization

1. **Source location**: `hypertrees.tex`, Section 1, lines `104–109` (citing `[Lor]` and `[FKKr, Theorem 2.3]`: *"spanning hypertrees of a hypergraph H are the bases of a matroid associated with H, just like spanning trees are the bases of the cycle matroids of graphs"*).
2. **Explanation / Counterexample**: Just as spanning trees of a graph `G` are the bases of the cycle matroid `G.cycleMatroid` only when `G` is connected (i.e., admits at least one spanning tree), spanning hypertrees of a finite hypergraph `H` can be the bases of `H.hypertreeMatroid hV` (or any matroid on `E(H)`) only when `H` admits at least one spanning hypertree (`∃ H₀, H₀.IsSpanningHypertree H`). Indeed, every matroid admits at least one base; on `H₁ = trivialOn Set.univ : Hypergraph (Fin 2)` (edgeless on `2` vertices) or on the nonempty-edge simple hypergraph `H₂ = ({0, 1, 2}, {{0, 1}}) : Hypergraph (Fin 3)`, `H₁.hypertreeMatroid` has base `∅` and `H₂.hypertreeMatroid` has base `{{0, 1}}`, yet neither `H₁` nor `H₂` admits any spanning hypertree (`size + 1 < order`), and no matroid on `E(H₁)` or `E(H₂)` can have bases equal to its spanning hypertrees. Note that the forward inclusion `IsSpanningHypertree.isBase_hypertreeMatroid` still holds unconditionally without `hex`.
3. **Lean 4 counterexample and formalization**: [`Hypergraph.erratum_hypertreeMatroid_no_spanning_hypertree`](Papers/arxiv_2405_02049/Errata.lean) proves on both `H₁ = trivialOn Set.univ : Hypergraph (Fin 2)` and `H₂ = ({0, 1, 2}, {{0, 1}}) : Hypergraph (Fin 3)` (no size-`1` loops, nonempty edges in `H₂`) that `H.hypertreeMatroid` has a base not forming a spanning hypertree and `¬ ∃ M : Matroid (Set _), M.E = E(H) ∧ ∀ B, M.IsBase B ↔ B ⊆ E(H) ∧ (H.spanningSub B).IsSpanningHypertree H`.
4. **Sharp amended Lean theorems**: `Hypergraph.isBase_hypertreeMatroid_iff_isSpanningHypertree` (`Tools.lean`) adds `(hex : ∃ H₀ : Hypergraph V, H₀.IsSpanningHypertree H)`, while `Hypergraph.IsSpanningHypertree.isBase_hypertreeMatroid` (`Tools.lean`) preserves the unconditional forward inclusion.

## Source & Attribution

- **Title**: *Hypertree shrinking avoiding low degree vertices*
- **Author(s)**: Karolína Hylasová, Tomáš Kaiser
- **Copyright**: Copyright © 2025 Karolína Hylasová, Tomáš Kaiser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.02049v2 (`arXiv:2405.02049v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Layout

The formalization sits strictly on top of reusable `Mathlib`, `TauCeti`, and `PaperLib.Combinatorics` layers (`Graph.RainbowSpanningTree`, `Hypergraph.{Defs,Orientation,TreeLike,Shrinking}`, and `Matroid.DilworthTruncation`):

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2405_02049.lean`](Papers/arxiv_2405_02049/) | Top-level public umbrella module exporting all paper sub-modules (`Papers.arxiv_2405_02049`). |
| [`Tools.lean`](Papers/arxiv_2405_02049/Tools.lean) | Sections 1–3 & Lemma 5: graph specialization (`SimpleGraph.toHypergraph`), hypertree matroid `Hypergraph.hypertreeMatroid`, Lovász shrinking & `2`-coloring, hyperarc handshaking, Hall orientation (Lemma 3), Suzuki's criterion (Theorem 4), degree-division orientation (Lemma 5). |
| [`Shrinking.lean`](Papers/arxiv_2405_02049/Shrinking.lean) | Section 4 & Lemma 1: connected color-class replacement invariance, orientation star graph `o.starGraph` (`G(\vec H)`), rainbow spanning tree extraction, Main Theorem 2 (`(1)`) in `H.IsBounded k` / `H.maxRank ≤ k` / `∀` / `ℕ` / all-order variants, and Klimošová–Thomassé (Lemma 1). |
| [`Witness.lean`](Papers/arxiv_2405_02049/Witness.lean) | Joint intended-domain non-vacuity witnesses (`Fin 5` mixed rank-`3` hypertree, `Fin 7` `3`-uniform hub-degree-`6` witness with `T.degree 0 = 2 > 1`, `Fin 4` Hall orientation + handshaking, `K₃` hypertree matroid bases & empty-edge loop, `K₃` non-rainbow Suzuki witness). |
| [`Errata.lean`](Papers/arxiv_2405_02049/Errata.lean) & `## Formalization Notes` | 4-point protocol formal counterexamples & documentation for the 4 omitted hypotheses (`2 ≤ H.order` in Theorem 2, `H.HasNonemptyEdges` in Lemma 3 / Lemma 5, `V(G).Nonempty` in Theorem 4, and `∃ H₀, H₀.IsSpanningHypertree H` in `isBase_hypertreeMatroid_iff_isSpanningHypertree`). |

## Source Correspondence

| Source (`hypertrees.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Sec 1 (`94–102`): graphs as hypertrees | `SimpleGraph.paper_toHypergraph_isSparseHypertree_iff_isTree`, `..._iff_finite_and_isTree` | `Tools` |
| Sec 1 (`104–109`): Lorea / FKKr matroid | `Hypergraph.hypertreeMatroid`, `IsSpanningHypertree.isBase_hypertreeMatroid`, `isBase_hypertreeMatroid_iff_isSpanningHypertree` | `Tools` |
| Sec 1 (`110–120`): Lovász shrinking & `2`-coloring | `Hypergraph.paper_isSparseHypertree_iff_exists_shrinksTo`, `paper_isSparseHypertree_exists_two_coloring` | `Tools` |
| Sec 1, Lemma 1 (`128–135`): Klimošová–Thomassé | `Hypergraph.klimosovaThomasse_shrinking`, `..._forall`, `..._maxRank` | `Shrinking` |
| Sec 1, Theorem 2 / `(1)` (`146–154`) | `Hypergraph.hylasovaKaiser_shrinking`, `..._forall`, `..._maxRank`, `..._nat`, `..._all_orders` | `Shrinking` |
| Sec 2 (`187–189`): hyperarc contribution | `Hypergraph.Orientation.paper_hyperarc_contribution_and_handshaking` | `Tools` |
| Sec 3, Lemma 3 (`211–225`): Hall orientation | `Hypergraph.hall_orientation_iff_indegree`, `..._le_indegree_int`, `..._finset_int`, `..._nat` | `Tools` |
| Sec 3, Theorem 4 (`270–285`): Suzuki's criterion | `Graph.suzuki_rainbowSpanningTree_iff_finset`, `..._int_finset`, `..._set`, `suzuki_zero_colors_iff_connected` | `Tools` |
| Sec 4, Lemma 5 (`292–299`): degree div | `Hypergraph.degree_div_orientation_forall`, `degree_div_orientation_maxRank` | `Tools` |
| Sec 4 (`315–356`): `G(\vec H)` & replacement proof | `Orientation.paper_starGraph_is_star`, `connected_induce_starGraph_restrict`, `Graph.exists_isRainbowSpanningTree_iff_of_connected_color_classes`, `Orientation.paper_starGraph_exists_rainbowSpanningTree`, `paper_shrinking_tree_ge_indegree`, `Real.paper_div_two_le_intFloor_of_one_le` | `Shrinking` |
