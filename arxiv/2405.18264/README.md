# Formalization of arXiv:2405.18264v2 — *Bollobás–Erdős–Tuza conjecture for graphs with no induced $K_{s,t}$*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All statements and proofs match the source preprint (`arXiv:2405.18264v2`) without mathematical divergences.

## Source & Attribution

- **Title**: *Bollobás–Erdős–Tuza conjecture for graphs with no induced $K_{s,t}$*
- **Author(s)**: Xinbu Cheng and Zixiang Xu
- **Copyright**: Copyright © 2024 Xinbu Cheng, Zixiang Xu (retained under CC BY 4.0)
- **Source**: [arXiv:2405.18264v2](https://arxiv.org/abs/2405.18264v2) (`arXiv:2405.18264v2`, `math.CO`, 2024-05-28; LaTeX source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint (translating and formalizing the mathematical definitions, statements, and proofs). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root umbrella**: [`Papers/arxiv-2405.18264.lean`](Papers/arxiv_2405_18264/) (`Papers.arxiv_2405_18264`)
- **Reusable graph-theoretic dependency**: [`PaperLib/Combinatorics/SimpleGraph/IndepHitting.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/IndepHitting.lean)
- **Coverage & Axiom Status**: Formalizes every compiled theorem, claim, conjecture, and remark result in `main.tex` (`arXiv:2405.18264v2`), excluding the two uncompiled `\begin{comment}...\end{comment}` blocks in the TeX source. All proved theorems compile with `0` errors, `0` warnings, `0` `sorry`s, and strictly under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). The open Bollobás–Erdős–Tuza and induced even-cycle conjectures are defined purely as `Prop` predicates (`SimpleGraph.BollobasErdosTuzaConjecture`, `SimpleGraph.InducedEvenCycleBETConjecture`), never as axioms.

## Mathematical Overview

1. **Maximum Independent Sets, Hitting Numbers, Hajnal's Theorem & Open Conjectures (`PaperLib.Combinatorics.SimpleGraph.IndepHitting`)**:
   - Defines `SimpleGraph.maxIndepFinsets`, `SimpleGraph.maxIndepCount`, `SimpleGraph.IsMaxIndepHittingSet` (`∀ I, G.IsMaximumIndepSet I → ∃ v ∈ T, v ∈ I`), and `SimpleGraph.hittingNum`, together with isomorphism invariance, closed-neighborhood hitting sets (`isMaxIndepHittingSet_insert_neighborFinset`), and minimum-degree bounds.
   - Proves Hajnal's (1965) intersection theorem (`two_mul_indepNum_le_card_sup_add_card_inf`, `hittingNum_eq_one_of_card_lt_two_mul_indepNum`), showing $h(G) = 1$ whenever $\alpha(G) > n / 2$ (with equality sharpness witnessed by $C_4$).
   - Proves the quantitative union-bound hitting inequality $h(G) \le \lfloor n \log M(G) / \alpha(G) \rfloor + 1$ (`hittingNum_le_floor_card_mul_log_maxIndepCount_div_indepNum_add_one`), defines `SimpleGraph.HasSublinearHittingProperty`, `SimpleGraph.BollobasErdosTuzaConjecture`, and `SimpleGraph.InducedEvenCycleBETConjecture`, and establishes their Landau sequence equivalences (`=O` / `=o`).
2. **Induced-$K_{s,t}$-Free Bollobás–Erdős–Tuza Theorem (`InducedBipartite.lean`)**:
   - Defines common neighborhoods `SimpleGraph.commonNeighborFinset` and the $s$-tuple union $K = \bigcup_{P \in \binom{I_j}{s}} K^P$ (`SimpleGraph.sTupleCommonUnion`), proving $|I' \cap K| \le (t - 1) \binom{|I_j|}{s}$ for any independent set $I'$ in an induced-$K_{s,t}$-free graph.
   - Proves Claim 2.1 (`isMaxIndepHittingSet_union_commonUnion_sdiff`: $H \cup N(H) \cup S_j$ hits all maximum independent sets of $G$) and the full Section 2 probabilistic/averaging proof of Theorem 1.1 (`hasSublinearHittingProperty_isInducedSubgraphFree_completeBipartiteGraph`, `hittingNum_lt_of_isInducedSubgraphFree_completeBipartiteGraph`, and `isLittleO_hittingNum_of_isInducedSubgraphFree_completeBipartiteGraph`).
   - Specializes Theorem 1.1 to induced-$C_4$-free graphs via `cycleGraphFourIsoCompleteBipartite : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2)` and provides the non-vacuity witness family `triangleDisjointUnion m` ($m$ disjoint triangles, $\alpha = n / 3 \le n / 2$).
3. **Linear Clique Number in Dense Induced-$C_4$-Free Graphs (`FourCycleClique.lean`)**:
   - Proves that the common neighborhood of a missing edge is a clique (`isClique_commonNeighbors_of_not_adj`), and that a maximal missing-edge matching of size $s$ in $N(x)$ yields at least $s + \binom{s}{2}$ missing edges and $|N(x)| + 1 \le \omega(G) + 2s$.
   - Completes the dependent-random-choice proof of Theorem 3.1 (`mul_card_le_cliqueNum_of_cycleGraph_four` with explicit constant $\alpha^2 / 128$, existential `exists_pos_cliqueNum_ge_of_isInducedSubgraphFree_cycleGraph_four`, and `DecidableRel`-free `Nat.card` form), verified on the non-complete chordal witness $K_4 \sqcup K_4$.
4. **Subexponential Maximum Independent Sets, Induced-Matching-Free Graphs & Brandt's Theorem (`SparseMaxIndep.lean`)**:
   - Proves Theorem 3.3 (`hittingNum_lt_of_maxIndepCount_le_two_rpow`, `isLittleO_hittingNum_of_isLittleO_logb_maxIndepCount`) for graphs with $2^{o(n)}$ maximum independent sets.
   - Proves Farber–Hujter–Tuza's bound $\mathrm{mis}(G) \le n^{2t - 2}$ (`misCount_le_card_pow_of_no_isInducedMatching`) via the vertex-edge maximal-independent-set recurrence and deduces $h(G) = O(\log n)$ for $M_t$-free graphs (`hittingNum_le_log_of_no_isInducedMatching`, `isBigO_hittingNum_log_of_no_isInducedMatching`, and `2K_2`-free specialization).
   - Proves Brandt's neighborhood-containment theorem (`exists_subset_neighborSet_of_isInducedSubgraphFree_cycleGraph_six`) for maximal triangle-free induced-$C_6$-free graphs, yielding $\mathrm{mis}(G) \le n$, $h(G) = O(\log n)$, and non-vacuity/sharpness witnesses $C_5$ and $K_{m,m}$.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Conjecture 1 (lines 134–136) | `IndepHitting.lean`, `SparseMaxIndep.lean` | `BollobasErdosTuzaConjecture`, `bollobasErdosTuzaConjecture_iff_isLittleO`, `BollobasErdosTuzaConjecture.isLittleO_hittingNum` |
| Sec. 1, Hajnal's observation (line 137) | `IndepHitting.lean` | `two_mul_indepNum_le_card_sup_add_card_inf`, `hittingNum_eq_one_of_card_lt_two_mul_indepNum` |
| Sec. 1, Induced-$C_4$-free result (line 139) | `InducedBipartite.lean` | `cycleGraphFourIsoCompleteBipartite`, `hasSublinearHittingProperty_isInducedSubgraphFree_cycleGraph_four`, `isLittleO_hittingNum_of_isInducedSubgraphFree_cycleGraph_four` |
| Sec. 1 & 2, Theorem 1.1 (lines 141–199) | `InducedBipartite.lean` | `hasSublinearHittingProperty_isInducedSubgraphFree_completeBipartiteGraph`, `hittingNum_lt_of_isInducedSubgraphFree_completeBipartiteGraph`, `isLittleO_hittingNum_of_isInducedSubgraphFree_completeBipartiteGraph`, `triangleDisjointUnion_witness` |
| Sec. 2, Claim 2.1 (lines 164–169) | `InducedBipartite.lean` | `isMaxIndepHittingSet_union_commonUnion_sdiff` |
| Sec. 3.1, Theorem 3.1 (lines 223–239) | `FourCycleClique.lean` | `IsInducedSubgraphFree.mul_card_le_cliqueNum_of_cycleGraph_four`, `exists_pos_cliqueNum_ge_of_isInducedSubgraphFree_cycleGraph_four`, `exists_pos_cliqueNum_ge_of_natCard_edgeSet_cycleGraph_four`, `twoCliqueEight_isInducedSubgraphFree_dense_ne_top` |
| Sec. 3.2, Theorem 3.3 (lines 243–246) | `SparseMaxIndep.lean` | `hittingNum_lt_of_maxIndepCount_le_two_rpow`, `isLittleO_hittingNum_of_isLittleO_logb_maxIndepCount`, `isLittleO_hittingNum_of_isLittleO_log_maxIndepCount` |
| Sec. 3.2, $M_t$-free bound (lines 248–249) | `SparseMaxIndep.lean` | `misCount_le_card_pow_of_no_isInducedMatching`, `hittingNum_le_log_of_no_isInducedMatching`, `isBigO_hittingNum_log_of_no_isInducedMatching`, `hasSublinearHittingProperty_of_no_isInducedMatching` |
| Sec. 3.2, Conjecture 2 (lines 251–253) | `IndepHitting.lean`, `SparseMaxIndep.lean` | `InducedEvenCycleBETConjecture`, `inducedEvenCycleBETConjecture_iff_isLittleO`, `hasSublinearHittingProperty_cycleGraph_six_of_not_isMaximalTriangleFree` |
| Sec. 3.2, Brandt's theorem (line 254) | `SparseMaxIndep.lean` | `IsMaximalTriangleFree.exists_subset_neighborSet_of_isInducedSubgraphFree_cycleGraph_six`, `IsMaximalTriangleFree.misCount_le_card_of_isInducedSubgraphFree_cycleGraph_six`, `IsMaximalTriangleFree.hittingNum_le_log_of_isInducedSubgraphFree_cycleGraph_six`, `cycleGraph_five_brandt_sharpness_witness` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| [`PaperLib/Combinatorics/SimpleGraph/IndepHitting.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/IndepHitting.lean) | 998 |
| [`Papers/arxiv-2405.18264/InducedBipartite.lean`](Papers/arxiv_2405_18264/InducedBipartite.lean) | 1,498 |
| [`Papers/arxiv-2405.18264/FourCycleClique.lean`](Papers/arxiv_2405_18264/FourCycleClique.lean) | 717 |
| [`Papers/arxiv-2405.18264/SparseMaxIndep.lean`](Papers/arxiv_2405_18264/SparseMaxIndep.lean) | 1,492 |
| [`Papers/arxiv-2405.18264.lean`](Papers/arxiv_2405_18264/) | 97 |
| **Total (`Papers/arxiv-2405.18264*` + `IndepHitting`)** | **4,802** |
