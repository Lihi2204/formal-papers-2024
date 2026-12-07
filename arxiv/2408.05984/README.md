# On a Family of Universal Cycles for Multi-Dimensional Permutations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Sergey Kitaev and Dun Qiu, *"On a family of universal cycles for multi-dimensional permutations"* (`arXiv:2408.05984`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The two minor statement discrepancies below were identified in the compiled LaTeX source (`main.tex`, `arXiv:2408.05984`) during formalization and verified with compiling Lean counterexamples.

### 1. Occurrence-Count Threshold for Greedy Termination (`Section 2`, `main.tex:687, 695, 697`)

- **Source location**: `main.tex` (`arXiv:2408.05984`), Section 2, line 687 and the proof of Lemma 2.3 (lines 695 and 697).
- **Note**: With $J_k := |\{j \le k : \sigma'_j = \sigma'_k\}|$ counting occurrences of $\sigma'_k$ over $0 \le j \le k$ (starting with $\sigma'_0 = I_{d;n-1}$ at $k = 0$), line 687 states that *"the greedy algorithm terminates at $k$ if and only if $J_k = n^{d-1}$"*, and the proof of Lemma 2.3 writes *"If $\sigma_k = I_{d;n}$, then $\sigma'_{k-1} = \sigma'_k = I_{d;n-1}$ and $J_{k-1} = n^{d-1} - 1$. Thus, $J_k = n^{d-1}$, and the greedy algorithm terminates at $k$"* (and bounds $J_k \le n^{d-1}$ on line 697 to rule out termination). Because $J_k - 1$ extensions of $\sigma'_k$ have been used prior to step $k$ and there are $n^{d-1}$ extensions in total, when $J_k = n^{d-1}$ the $n^{d-1}$-th (largest) extension has not yet been used; the algorithm takes one further step and terminates when $J_k = n^{d-1} + 1$ (with $J_{k-1} = n^{d-1}$ when $\sigma_k = I_{d;n}$).
- **Counterexample (`Papers/arxiv_2408_05984/GreedyAlgo.lean`)**: `Papers.arxiv_2408_05984.errata_termination_occCountJ_fin2_fin2` proves on the genuine instance $d = 2, n = 2$ (where $n^{d-1} = 2$) that at $k = 1$ one has $J_1 = 2 = n^{d-1}$ while the greedy algorithm does not terminate (`¬ greedyTerminatesAt 2 2 (by decide) 1`), whereas termination occurs at $k = 2$ with $J_2 = 3 = n^{d-1} + 1$ and $\sigma_2 = I_{2;2}$.
- **Formalized statement**: `Papers.arxiv_2408_05984.greedy_terminatesAt_iff_occCountJ` (`greedyTerminatesAt d n hn k ↔ occCountJ d n hn k = n ^ (d - 1) + 1`) and `Papers.arxiv_2408_05984.greedy_terminatesAt_iff_sigma_eq_identity`.

### 2. Switching Edge Orientation in $P(4)$ (`Section 1.6`, `main.tex:603`)

- **Source location**: `main.tex` (`arXiv:2408.05984`), Section 1.6, line 603.
- **Note**: In the $S_4$ cycle-switching illustration (lines 594–603), with $a = 2134$, $b = 2143$, $a' = 4213$ (preceding $a$), and $b' = 3214$ (preceding $b$), the prose states *"we find the edges $a' \rightarrow b$ and $a \rightarrow b'$."* In $P(4)$, $a = 2134$ has suffix $134$ (reduced form $123$) whereas $b' = 3214$ has prefix $321$ (reduced form $321$), so $a \rightarrow b'$ is not an edge of $P(4)$; the second switching edge is $b' \rightarrow a$ ($3214 \rightarrow 2134$, matching suffix $214 \sim 213$ with prefix $213 \sim 213$).
- **Counterexample (`Papers/arxiv_2408_05984/OverlapDigraph.lean`)**: `Papers.arxiv_2408_05984.permOverlapDigraph_four_switch_edges` proves on $P(4) = \text{permOverlapDigraph } 4$ that `(permOverlapDigraph 4).Adj a' b ∧ (permOverlapDigraph 4).Adj b' a ∧ ¬ (permOverlapDigraph 4).Adj a b'`.

## Source & Attribution

- **Title**: *On a family of universal cycles for multi-dimensional permutations*
- **Author(s)**: Sergey Kitaev, Dun Qiu
- **Copyright**: Copyright © 2024 Sergey Kitaev, Dun Qiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05984 (`arXiv:2408.05984v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2408_05984/` live inside `namespace Papers.arxiv_2408_05984` and hold unconditionally under standard Lean axioms:

- **Graph-theoretic preliminaries & de Bruijn sequences (Section 1.1–1.2)**: Eulerian characterization of finite balanced connected digraphs (`eulerian_digraph_iff_balanced_and_connected`), line digraphs and the Euler-to-Hamilton correspondence (`Digraph.IsEulerianTrail.hasDirectedHamiltonCycle_lineDigraph`), the line digraph isomorphism $B(k + 1, \alpha) \cong L(B(k, \alpha))$ (`Digraph.deBruijnDigraphSuccIsoLineDigraph`), existence of de Bruijn sequences over arbitrary nonempty finite alphabets (`List.exists_isDeBruijnSequence`), and Martin's greedy algorithm (`martinGreedyCycle`, `martin_greedy_example_fin3_len2`).
- **Universal cycles for multi-dimensional matrices (Section 1.3)**: Existence of universal cycles for $d$-dimensional $n_1 \times n_2 \times \cdots \times n_d$ matrices over finite alphabets by viewing them as words of length $n_d$ over $(d - 1)$-dimensional slices (`exists_multiDimMatrix_universalCycle`, `exists_multiDimMatrix_universalCycle_fin`).
- **Multi-dimensional permutations, u-words, u-cycles, and the greedy construction (Sections 1.4–1.5, Section 2)**:
  - Canonical carrier `MultiDimPerm d n` (`Fin (d - 1) → Equiv.Perm (Fin n)`), row-wise reduced form `WordMatrix.red`, universal words (`IsMultiDimPermUniversalWord`, Definition 2.1), universal cycles (`IsMultiDimPermUniversalCycle`, Definition 2.2), and lexicographic column order (`colLexLt`).
  - The $i$-th right extension $C_B(\Pi)B$ (`WordMatrix.extend`, `MultiDimPerm.extend`) and its order-isomorphism, injectivity, prefix-fiber, and extremal properties.
  - The greedy algorithm generating $U'_{d;n}$ (`greedyStepOpt`, `greedyMat`, `greedyTerminatesAt`), the occurrence-count invariant (`greedy_occCountJ_invariant`), termination characterization (`greedy_terminatesAt_iff_sigma_eq_identity`, Lemma 2.3), and existence/uniqueness of the termination step (`exists_unique_greedyTerminatesAt`).
  - Coverage of all $d$-dimensional $n$-permutations (`greedyWordRaw_covers_all`, Lemma 2.4), the universal word theorem for $U'_{d;n}$ (`greedyWord_isMultiDimPermUniversalWord`, Theorem 2.5), the universal cycle theorem for $U_{d;n}$ (`greedyCycle_isMultiDimPermUniversalCycle`, Theorem 2.6), and the $d = 2$ specialization (`gksz_perm_uword_and_ucycle`).
  - Row complementation (`WordMatrix.rowComplement`), producing a family of $2^{d-1}$ distinct universal cycles (`IsMultiDimPermUniversalCycle.rowComplement`, `card_greedyCycleFamily`, Remark 2.7), together with the $U_{3;3}$ and $U_3 = 142342$ examples (`exampleUCycle33_rowComplement_snd`, `exampleUCycle142342_isUniversalCycle`, `exampleUCycle142342_rowComplement`) and counterexamples for row reversal and row cyclic shift (`exampleUCycle33_rowReverse_not_ucycle`, `exampleUCycle33_rowCyclicShift_not_ucycle`).
- **Overlap digraph $P_d(n)$ and concluding remarks (Section 1.6, Section 3)**: Definition of $P_d(n)$ (`overlapDigraph`), proof that every vertex has in-degree and out-degree $n^{d-1}$ (`outDegree_overlapDigraph`, `inDegree_overlapDigraph`), Hamiltonian cycle and switching edges in $P(3)$ and $P(4)$, key/head group cycle and non-cycle examples in $P_3(3)$ (`figure_123_132_is_cycle`, `figure_123_231_not_cycle`), and the alternating greedy obstruction (`alternating_greedy_fin3_len2_stuck`).

## Module Map

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2408_05984.MultiDimPerm` | Sections 1.1, 1.4, 2 | Eulerian digraphs, `MultiDimPerm`, `WordMatrix.red`, Defs 2.1–2.2, `colLexLt`, $U'_{3,2}$ & $U_{3,2}$ |
| `Papers.arxiv_2408_05984.MultiDimMatrixCycle` | Sections 1.2, 1.3 | Theorem 1.2 (`exists_multiDimMatrix_universalCycle`), Martin's greedy algorithm |
| `Papers.arxiv_2408_05984.Extension` | Section 2 | Lexicographic tuple enumeration `lexTupleEquiv`, right extension $C_B(\Pi)B$ |
| `Papers.arxiv_2408_05984.GreedyAlgo` | Section 2 | Greedy algorithm for $U'_{d;n}$, invariants, Lemma 2.3 (`greedy_terminatesAt_iff_sigma_eq_identity`) |
| `Papers.arxiv_2408_05984.GreedyUniversalWord` | Section 2 | Lemma 2.4 (`greedyWordRaw_covers_all`), Theorem 2.5 (`greedyWord_isMultiDimPermUniversalWord`) |
| `Papers.arxiv_2408_05984.GreedyUniversalCycle` | Sections 1.5, 2 | Theorem 2.6 (`greedyCycle_isMultiDimPermUniversalCycle`), $d = 2$ specialization |
| `Papers.arxiv_2408_05984.CycleFamily` | Sections 1.6, 2 | Remark 2.7 (`card_greedyCycleFamily`), $U_{3;3}$ & $142342$ examples, reversal/shift counterexamples |
| `Papers.arxiv_2408_05984.OverlapDigraph` | Sections 1.6, 3 | Overlap digraph $P_d(n)$, $n^{d-1}$ semidegrees, $P(3)$, $P(4)$, $P_3(3)$ figures, alternating greedy |
| `PaperLib.Combinatorics.Digraph.LineDigraph` | Section 1.1 | Line digraph $L(D)$ and Eulerian-to-Hamiltonian correspondence |
| `PaperLib.Combinatorics.Words.DeBruijnCycle` | Sections 1.1–1.2 | Universal cycles, de Bruijn sequences, $B(k + 1, \alpha) \cong L(B(k, \alpha))$, existence theorem |
