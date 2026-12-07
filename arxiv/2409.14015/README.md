# Lean 4 Formalization of `arXiv:2409.14015v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Yasong Liu and Huazhong Lü, *The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity of the balanced shuffle-cube*, `arXiv:2409.14015v1` (2024), <https://arxiv.org/abs/2409.14015>.

All numbered definitions, lemmas, and main theorems of `arXiv:2409.14015v1` (Definition 1, Definition 2, Lemmas 1–5, Theorem 6, Lemmas 7–9, and Theorem 10, where lemmas and theorems share a single sequential counter) hold as stated on the canonical bitstring and `SimpleGraph` carriers (`simplifiedShuffleCube` and `balancedShuffleCube`) under standard Lean axioms. During formalization, three minor items in the compiled LaTeX source (`Vertex-pancyclicity_of_simplified_and_balanced_shuffle-cube.tex`) were noted and accompanied by machine-checked witnesses in `Papers/arxiv_2409_14015/Errata.lean`:

### 1. Section 2 Remark After Definition 1 (Line 128): Bipartiteness of $SSQ_2$

- **Source location**: `Vertex-pancyclicity_of_simplified_and_balanced_shuffle-cube.tex`, Section 2, line 128 (`arXiv:2409.14015v1`), immediately following Definition 1: *"By the definition above, it is clear that $SSQ_{n}$ is $n$-regular and non-bipartite."*
- **Observation**: Definition 1 defines $SSQ_n$ for all $n \equiv 2 \pmod{4}$ with base case $SSQ_2 \cong Q_2$. While $SSQ_n$ is indeed $n$-regular for all $n \equiv 2 \pmod{4}$ (`isRegularOfDegree_simplifiedShuffleCube`) and non-bipartite for all $n \ge 6$ (`not_isBipartite_simplifiedShuffleCube_of_six_le`), the base dimension $n = 2$ yields the $2$-dimensional hypercube $Q_2$ ($4$-cycle), which is bipartite. (All Hamiltonian-connectedness and pancyclicity results for $SSQ_n$ in the paper — Lemma 2, Lemma 4, Lemma 5, and Theorem 6 — already carry the explicit hypothesis $n \ge 6$, so none of the numbered theorems or lemmas are affected.)
- **Machine-checked counterexample and sharp characterization (`Papers/arxiv_2409_14015/Errata.lean`, `Papers/arxiv_2409_14015/Defs.lean`)**:
  - `Papers.arxiv_2409_14015.isBipartite_simplifiedShuffleCube_two`: proves `(simplifiedShuffleCube 2 (by decide)).IsBipartite`.
  - `Papers.arxiv_2409_14015.not_isBipartite_simplifiedShuffleCube_of_six_le`: proves `¬ (simplifiedShuffleCube n hn).IsBipartite` for every $n \ge 6$ with $n \equiv 2 \pmod{4}$.
  - `Papers.arxiv_2409_14015.isBipartite_simplifiedShuffleCube_iff`: proves the exact equivalence `(simplifiedShuffleCube n hn).IsBipartite ↔ n = 2` for all $n \equiv 2 \pmod{4}$.

### 2. Section 4, Table 2 (Continued, Lines 685–720): Typographical Slips in Three $BSQ_6$ Cycle Listings

- **Source location**: `Vertex-pancyclicity_of_simplified_and_balanced_shuffle-cube.tex`, Section 4, Table 2 (continued), lines 685–693 ($C_{48}$), lines 703–711 ($C_{52}$), and lines 712–720 ($C_{54}$) in `arXiv:2409.14015v1`, supporting the proof of Lemma 9 (*"The balanced shuffle-cube $BSQ_6$ is vertex-bipancyclic"*).
- **Observation**: Lemma 9 itself is completely true as stated (`balancedShuffleCube_six_isVertexBipancyclic`), and 28 of the 31 explicit even-length cycles in Table 2 are valid simple cycles in $BSQ_6$ as printed. In the three entries $C_{48}$, $C_{52}$, and $C_{54}$, single-entry transcription slips occur in the printed 6-bit vertex sequences (which match the surrounding rows of Table 2 once corrected):
  1. **$C_{48}$ (line 685)**: The 5th vertex is printed as `010011` (decimal `19`), repeating the 4th vertex `010011` (`19`) before `100001` (`33`), whereas every adjacent row ($C_{18}$ through $C_{64}$) has `010001` (`17`) at step 5. In $BSQ_6$, `010011` is adjacent neither to itself nor to `100001`, whereas `010011 ~ 010001 ~ 100001` holds.
  2. **$C_{52}$ (line 711)**: The 46th and 47th vertices after `001100` (`12`) are printed as `100000, 100010` (`32, 34`), duplicating `100010, 100000` at steps 48–49 instead of traversing subcube `1100**` via `110000, 110010` (`48, 50`) as in the surrounding rows. In $BSQ_6$, `001100` (`12`) is not adjacent to `100000` (`32`), whereas `001100 ~ 110000 ~ 110010 ~ 100010 ~ 100000` holds.
  3. **$C_{54}$ (line 712)**: The 5th vertex between `010011` (`19`) and `100001` (`33`) is printed as `011101` (`29`, which also appears later at step 13), instead of `010001` (`17`). In $BSQ_6$, `011101` is adjacent neither to `010011` nor to `100001`, whereas `010011 ~ 010001 ~ 100001` holds.
- **Machine-checked counterexamples and repaired cycles (`Papers/arxiv_2409_14015/Errata.lean`, `Papers/arxiv_2409_14015/BSQSix.lean`)**:
  - `Papers.arxiv_2409_14015.table2_C48_source_not_adj`, `table2_C52_source_not_adj`, `table2_C54_source_not_adj`, and `table2_source_cycleLists_invalid`: verify on `balancedShuffleCube 6` that the three raw printed sequences fail adjacency and simple-cycle validity while the one-step repaired sequences pass.
  - `Papers.arxiv_2409_14015.table2_repaired_cycles_exist`, `balancedShuffleCube_six_exists_cycle_at_zero`, and `balancedShuffleCube_six_isVertexBipancyclic`: construct the repaired simple cycles of lengths $48$, $52$, and $54$ through $000000$ and establish full vertex-bipancyclicity of $BSQ_6$.

### 3. Section 4 Proofs of Lemma 8 (Lines 531–534) and Theorem 10 (Cases 4–5, Lines 817–819): Subcube-Count Prose Slips (`16` vs. `32`)

- **Source location**: `Vertex-pancyclicity_of_simplified_and_balanced_shuffle-cube.tex`, Section 4, proof of Lemma 8, lines 531–534 (*"we can find 31 Hamiltonian cycles $C_i$ ... where $1 \le i \le 31$ (except $BSQ_{4k-2}^{0000}$)"*, *"32 Hamiltonian cycles $C_i$ ... where $0 \le i \le 31$"*, and $\hat{C} = (\cup_{i=0}^{31}(C_i - e_i)) \cup (C - \cup_{i=0}^{31} e_i)$), and proof of Theorem 10, Cases 4–5, lines 817–819 (*"thirty $BSQ_{n-4}$s (except $BSQ_{n-4}^{0000}$ and $BSQ_{n-4}^{0100}$)"* and *"31 Hamiltonian cycles $C^{i_1 i_2 i_3 i_4}$ ... (except $BSQ_{n-4}^{0000}$)"*) in `arXiv:2409.14015v1`.
- **Observation**: By Definition 2, for $n = 4k + 2 \ge 6$, $BSQ_n$ is partitioned into $2^4 = 16$ disjoint $(n - 4)$-dimensional subcubes $BSQ_{n-4}^{i_1 i_2 i_3 i_4}$ ($i_1, i_2, i_3, i_4 \in \{0, 1\}$) — leaving $15$ subcubes outside $BSQ_{n-4}^{0000}$ and $14$ outside $\{BSQ_{n-4}^{0000}, BSQ_{n-4}^{0100}\}$ (matching the paper's own Case 4/5 length threshold $15 \times 2^{4k-2}$). In the proof prose, the authors inadvertently substituted the length $32$ of the cross-subcube cycle $C$ (which consists of $16$ intra-subcube edges and $16$ inter-subcube bridge edges) for the number $16$ of subcubes, writing $32$, $31$, and $30$ in place of $16$, $15$, and $14$. Both Lemma 8 and Theorem 10 hold verbatim as stated once indexed over the $16$ subcubes.
- **Machine-checked witness and repaired proof (`Papers/arxiv_2409_14015/Errata.lean`, `Papers/arxiv_2409_14015/BalancedShuffleCube.lean`)**:
  - `Papers.arxiv_2409_14015.bsqSubcube_count_and_stitch_length`: proves on `balancedShuffleCube` that `Fintype.card (Fin 4 → Bool) = 16` (`≠ 32`), the non-base prefix counts are `15` and `14`, and stitching `16` subcube Hamiltonian paths of length $2^{n-4} - 1$ with `16` cross-subcube bridge edges gives exact Hamiltonian length $2^n$, whereas `32` copies would give $2 \cdot 2^n \neq 2^n$.
  - `Papers.arxiv_2409_14015.balancedShuffleCube_exists_isHamiltonianCycle_of_mem_edgeSet` and `balancedShuffleCube_isVertexBipancyclic`: prove Lemma 8 and Theorem 10 in full generality via $16$-subcube cycle stitching.

## Source & Attribution

- **Title**: *The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity of the balanced shuffle-cube*
- **Author(s)**: Yasong Liu, Huazhong Lü
- **Copyright**: Copyright © 2024 Yasong Liu, Huazhong Lü (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.14015 (`arXiv:2409.14015v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2409.14015v1` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or sorrys.

All definitions, intermediate lemmas, and main theorems of the paper (in which lemmas and theorems share a single sequential counter: Definition 1, Definition 2, Lemmas 1–5, Theorem 6, Lemmas 7–9, and Theorem 10) are formalized on Mathlib's `SimpleGraph` carrier, the reusable vertex-bipancyclicity and box-product definitions (`SimpleGraph.IsVertexBipancyclic`, `SimpleGraph.boxProd_exists_isHamiltonian_walk`, `SimpleGraph.boxProd_cycle_of_paths`, `SimpleGraph.hypercubeGraph`) in `PaperLib.Combinatorics.ExtremalGraphTheory.VertexBipancyclicity`, and the paper-local `IsVertexPancyclic` and `IsHamiltonianConnected` predicates in `Papers.arxiv_2409_14015`:

1. **Definitions and Structural Properties (Section 2)**:
   - Recursive definitions of the $n$-dimensional simplified shuffle-cube $SSQ_n$ (`simplifiedShuffleCube`) on constrained $n$-bit strings `SSQVertex n` ($|V(SSQ_n)| = 2^{(3n+2)/4}$, `card_ssqVertex`) and the $n$-dimensional balanced shuffle-cube $BSQ_n$ (`balancedShuffleCube`) on `Fin n → Bool` ($|V(BSQ_n)| = 2^n$) for $n \equiv 2 \pmod{4}$ (Definition 1 and Definition 2).
   - Induced $(n - 4)$-dimensional subcube decompositions (`ssqSubcubeIso`, `bsqSubcubeIso`), Cartesian box-product decompositions (`simplifiedShuffleCubeAddFourIso`, `balancedShuffleCubeAddFourIso`), base-dimension hypercube isomorphisms $SSQ_2 \simeq_g Q_2$ and $BSQ_2 \simeq_g Q_2$ (`simplifiedShuffleCubeTwoIso`, `balancedShuffleCubeTwoIso`), and non-recursive blockwise adjacency characterizations (`simplifiedShuffleCube_adj_iff_existsUnique_block`, `balancedShuffleCube_adj_iff_existsUnique_block`).
   - $n$-regularity of $SSQ_n$ and $BSQ_n$ (`isRegularOfDegree_simplifiedShuffleCube`, `isRegularOfDegree_balancedShuffleCube`), bipartiteness of $BSQ_n$ (`isBipartite_balancedShuffleCube`), and exact bipartiteness characterization of $SSQ_n$ (`not_isBipartite_simplifiedShuffleCube_of_six_le`, `isBipartite_simplifiedShuffleCube_iff`).
   - Vertex-transitivity of $SSQ_n$ for $n \ge 2$ (Lemma 1, `simplifiedShuffleCube_isVertexTransitive`).
   - Hamiltonian connectedness of $SSQ_n$ for $n \ge 6$ (Lemma 2, `simplifiedShuffleCube_isHamiltonianConnected`).
   - Vertex-transitivity of $BSQ_n$ for $n \ge 2$ (Lemma 3, `balancedShuffleCube_isVertexTransitive`).

2. **Vertex-Pancyclicity of $SSQ_n$ (Section 3)**:
   - Lemma 4 (`simplifiedShuffleCube_exists_sixteen_cycle_of_adj`): every edge of $SSQ_n$ ($n \ge 6$) lies on a simple cycle of length $16$ intersecting each of the $8$ subcubes $SSQ_{n-4}^{i_1 i_2 i_3 i_4}$ in exactly one edge.
   - Lemma 5 (`simplifiedShuffleCube_six_isVertexPancyclic`): $SSQ_6$ is vertex-pancyclic (backed by the Table 1 cycle witnesses of lengths $3, \dots, 32$ in `SSQSix.lean`).
   - Theorem 6 (`simplifiedShuffleCube_isVertexPancyclic`): $SSQ_n$ is vertex-pancyclic for all $n \ge 6$ with $n \equiv 2 \pmod{4}$.

3. **Vertex-Bipancyclicity of $BSQ_n$ (Section 4)**:
   - Lemma 7 (`balancedShuffleCube_exists_thirtyTwo_cycle_of_adj`): every edge of $BSQ_n$ ($n \ge 6$) lies on a simple cycle of length $32$ intersecting each of the $16$ subcubes $BSQ_{n-4}^{i_1 i_2 i_3 i_4}$ in exactly one edge.
   - Lemma 8 (`balancedShuffleCube_exists_isHamiltonianCycle_of_mem_edgeSet`, `balancedShuffleCube_exists_isHamiltonianCycle_of_adj`): every edge of $BSQ_n$ ($n \ge 2$, $n \equiv 2 \pmod{4}$) lies on a Hamiltonian cycle of $BSQ_n$.
   - Lemma 9 (`balancedShuffleCube_six_isVertexBipancyclic`): $BSQ_6$ is vertex-bipancyclic (backed by the Table 2 even-length cycle witnesses of lengths $4, 6, \dots, 64$ in `BSQSix.lean`, with three typographical slips repaired and documented in `## Formalization Notes`).
   - Theorem 10 (`balancedShuffleCube_isVertexBipancyclic`): $BSQ_n$ is vertex-bipancyclic for all $n \ge 2$ with $n \equiv 2 \pmod{4}$.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2409_14015.lean` | Top-level paper umbrella re-exporting all modules for `arXiv:2409.14015v1`. |
| `Papers/arxiv_2409_14015/Defs.lean` | Section 2 bitstring operations, base graphs, $SSQ_n$ & $BSQ_n$ definitions, subcube and box-product isomorphisms, $n$-regularity, and bipartiteness. |
| `Papers/arxiv_2409_14015/BaseGraphs.lean` | Base-graph automorphisms and cycle extensions, Lemma 1 ($SSQ_n$ vertex-transitivity), Lemma 3 ($BSQ_n$ vertex-transitivity), and $BSQ_2$ base cases. |
| `Papers/arxiv_2409_14015/SSQSix.lean` | `Fin 32` realization of $SSQ_6$, Table 1 cycle witnesses ($3 \le \ell \le 32$), and base Hamiltonian-path witnesses from $000000$. |
| `Papers/arxiv_2409_14015/SimplifiedShuffleCube.lean` | Section 2 Lemma 2 ($SSQ_n$ Hamiltonian connectedness) and Section 3 Lemma 4 ($16$-cycle lemma), Lemma 5 ($SSQ_6$ vertex-pancyclicity), and Theorem 6 ($SSQ_n$ vertex-pancyclicity for $n \ge 6$). |
| `Papers/arxiv_2409_14015/BSQSix.lean` | `Fin 64` realization of $BSQ_6$ and Table 2 even-length cycle witnesses ($4 \le \ell \le 64$). |
| `Papers/arxiv_2409_14015/BalancedShuffleCube.lean` | Section 4 Lemma 7 ($32$-cycle lemma), Lemma 8 (edge-Hamiltonicity of $BSQ_n$), Lemma 9 ($BSQ_6$ vertex-bipancyclicity), and Theorem 10 ($BSQ_n$ vertex-bipancyclicity for $n \ge 2$). |
| `Papers/arxiv_2409_14015/Errata.lean` | Machine-checked witnesses for the $SSQ_2$ bipartiteness qualification, the three Table 2 cycle-listing repairs in $BSQ_6$, and the Section 4 subcube-count arithmetic (see `## Formalization Notes`). |
