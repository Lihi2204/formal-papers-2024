# The First Zagreb Index Conditions for Some Hamiltonian Properties of Graphs (`arXiv:2409.02593v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all
lemmas, theorems, equality characterizations, and extremal graph families in Rao Li, *"The First
Zagreb Index Conditions for Some Hamiltonian Properties of Graphs"*, `arXiv:2409.02593v1` (Aug. 31,
2024).

## Formalization Notes

The notes below record statement discrepancies in the compiled LaTeX source of Rao Li,
*"The First Zagreb Index Conditions for Some Hamiltonian Properties of Graphs"*,
`arXiv:2409.02593v1` (Aug. 31, 2024, https://arxiv.org/abs/2409.02593), together with concrete
counterexamples satisfying all standing assumptions of the paper and the amended statements
formalized in Lean 4 under standard Lean axioms. For source provenance and Creative Commons
Attribution 4.0 International (`CC BY 4.0`) license details, see
`Papers/arxiv_2409_02593/README.md`.

### 1. Section 1, Theorem 3 (`main.tex`, line 62) — Denominator in $|Q|$

- **Compiled statement (`arXiv:2409.02593v1`)**: In Section 1, Theorem 3
  (`main.tex`, lines 58–62), the equality condition for the upper
  bound
  $$M_1(G) \le (n - \beta)\,\Delta^2 + \frac{(e\,(\delta + n - \beta))^2}{4\,\delta\,(n - \beta)\,\beta}$$
  states in its second branch that $I = P \cup Q$ where
  $P = \{x \in I : d(x) = n - \beta\}$ and $Q = \{y \in I : d(y) = \delta\}$, with
  $|P| = \frac{\delta \beta}{\delta + n - \beta}$ and
  $|Q| = \frac{(n - \beta)\beta}{\delta + n - \delta}$ ("which is is an integer").
  In Section 3, Proof of Theorem 3 (`main.tex`, lines 222 and 231),
  by contrast, $|Q|$ is derived from $|Q| = \beta - |P|$ and used in the sufficiency computation
  with denominator $\delta + n - \beta$:
  $$|Q| = \frac{(n - \beta)\beta}{\delta + n - \beta}.$$
- **Counterexample under standing assumptions**: Consider the $5$-vertex path graph $P_5$
  (`SimpleGraph.pathGraph 5`), a finite simple graph with $n = 5$, $e = 4$, $\delta = 1 \ge 1$,
  $\Delta = 2$, and $\beta = 3$. Its first Zagreb index is
  $M_1(P_5) = 1^2 + 2^2 + 2^2 + 2^2 + 1^2 = 14$, matching the upper bound of Theorem 3:
  $$(5 - 3)\cdot 2^2 + \frac{(4\cdot(1 + 5 - 3))^2}{4\cdot 1\cdot(5 - 3)\cdot 3} = 8 + 6 = 14.$$
  Moreover, $P_5 \not\cong K_{3, 2}$ because $P_5$ has $4$ edges whereas $K_{3, 2}$ has $6$ edges.
  Under the expression printed on line 62, however,
  $$\frac{(n - \beta)\beta}{\delta + n - \delta} = \frac{(5 - 3)\cdot 3}{1 + 5 - 1} = \frac{6}{5} \notin \mathbb{Z},$$
  so no subset $I \subseteq V(P_5)$ can satisfy $|Q| = \frac{(n - \beta)\beta}{\delta + n - \delta}$.
  With the denominator $\delta + n - \beta$ from lines 222 and 231, the maximum independent set
  $I = \{0, 2, 4\}$ yields $P = \{2\}$ ($|P| = 1 = \frac{1 \cdot 3}{1 + 5 - 3}$) and
  $Q = \{0, 4\}$ ($|Q| = 2 = \frac{2 \cdot 3}{1 + 5 - 3}$).
- **Lean 4 declarations**: See
  `Papers.arxiv_2409_02593.theorem3_line62_denominator_counterexample` (counterexample to the
  line-62 denominator on `SimpleGraph.pathGraph 5`),
  `Papers.arxiv_2409_02593.firstZagrebIndex_eq_bound_pathGraph_five` ($P_5$ witness for the
  repaired second branch), and `Papers.arxiv_2409_02593.firstZagrebIndex_eq_bound_iff` (repaired
  equivalence) in `Papers/arxiv_2409_02593/ZagrebBound.lean`.

### 2. Section 2, Lemma 4 (`main.tex`, lines 84–85) — Part-Size Bound $n \ge 2$ in the Moon–Moser Criterion

- **Compiled statement (`arXiv:2409.02593v1`)**: Section 2, Lemma 4
  (`main.tex`, lines 84–85), citing J. Moon and L. Moser
  (*"On Hamiltonian bipartite graphs"*, *Israel J. Math.* 1 (1963), 163–165), states that if $G$ is
  a balanced bipartite graph of order $2n$ with bipartition $(A, B)$ satisfying
  $d(x) + d(y) \ge n + 1$ for all $x \in A$ and $y \in B$ with $xy \notin E$, then $G$ is
  Hamiltonian, omitting the part-size hypothesis $n \ge 2$ from Moon and Moser (1963).
- **Counterexample under standing assumptions**: At $n = 1$, the complete graph
  $K_2 \cong K_{1, 1}$ (`⊤ : SimpleGraph (Fin 2)`) is a finite simple balanced bipartite graph of
  order $2n = 2$ with bipartition $A = \{0\}$ and $B = \{1\}$ ($|A| = |B| = 1$). Since $0$ and $1$
  are adjacent, the condition $d(x) + d(y) \ge 2$ for non-adjacent cross-part pairs $x \in A$,
  $y \in B$ holds vacuously, yet $K_2$ has only $2$ vertices and therefore admits no Hamiltonian
  cycle.
- **Lean 4 declarations and downstream impact**: See
  `Papers.arxiv_2409_02593.moon_moser_counterexample_n_eq_one` ($K_{1, 1}$ counterexample at
  $n = 1$) and `Papers.arxiv_2409_02593.moon_moser_isHamiltonian` (amended theorem assuming
  `2 ≤ n`) in `Papers/arxiv_2409_02593/HamiltonianLemmas.lean`. In Section 3
  (`main.tex`, lines 124, 135, 174, and 186), Lemma 4 is invoked
  only on balanced bipartitions of part size $k + 1 \ge 3$ in the proof of Theorem 1 ($k \ge 2$)
  and part size $k + 2 \ge 5$ in the proof of Theorem 2 (where $2k + 4 = |V(G)| \ge 9$ implies
  $k \ge 3$), so Theorems 1 and 2 are unaffected.

## Source & Attribution

- **Title**: *The First Zagreb Index Conditions for Some Hamiltonian Properties of Graphs*
- **Author(s)**: Rao Li
- **Copyright**: Copyright © 2024 Rao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02593 (`arXiv:2409.02593v1` / `arXiv:2409.02593v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every compiled statement and proof in `main.tex` (`arXiv:2409.02593v1`)
is formalized inside `namespace Papers.arxiv_2409_02593` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms, megatheorems, or conditional conjecture
hypotheses. Graphs and invariants are modeled on canonical upstream types:

- Finite simple graphs `G : SimpleGraph V` (`Mathlib.Combinatorics.SimpleGraph.Basic`) with minimum
  degree `G.minDegree`, maximum degree `G.maxDegree`, edge set `G.edgeFinset`, independence number
  `G.indepNum`, bipartitions `G.IsBipartiteWith`, and complete bipartite graphs
  `completeBipartiteGraph`.
- Hamiltonian cycles `G.IsHamiltonian` (`Mathlib.Combinatorics.SimpleGraph.Hamiltonian`) and
  Hamiltonian paths `G.HasHamiltonianPath`
  (`PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal`).
- Vertex connectivity `G.IsVertexConnected k`
  (`TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`).
- First Zagreb index `G.firstZagrebIndex` ($M_1(G) = \sum_{u \in V} d_G(u)^2$,
  `PaperLib.Combinatorics.TopologicalIndex.Degree`).
- Jackson's asymmetric long-cycle theorem for $2$-connected bipartite graphs (B. Jackson, *J.
  Combin. Theory Ser. B* 38 (1985), 118–131, Theorem 1), proved under standard Lean axioms in
  `PaperLib.Combinatorics.ExtremalGraphTheory.DisjointBridgeWalks`,
  `PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteVine`, and
  `PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteLongCycle`.

## Module Map

- `Papers/arxiv_2409_02593.lean`: public umbrella module re-exporting all modules of the
  formalization.
- `Papers/arxiv_2409_02593/PolyaSzego.lean`: Lemma 3 (Pólya–Szegő / Diaz–Metcalf complementary
  Cauchy–Schwarz inequality and complete equality conditions, plus `Finset` degree-sum
  specializations).
- `Papers/arxiv_2409_02593/HamiltonianLemmas.lean`: Lemma 1 (Chvátal–Erdős Hamiltonian cycle
  theorem), Lemma 2 (Chvátal–Erdős Hamiltonian path theorem), Lemma 4 (Moon–Moser balanced
  bipartite Hamiltonicity criterion for part size $n \ge 2$ and $K_{1, 1}$ counterexample at
  $n = 1$), complete bipartite graph isomorphism invariants, and cycle-to-path traceability
  reductions.
- `Papers/arxiv_2409_02593/ZagrebBound.lean`: independent-set degree-sum and bipartite-rigidity
  lemmas, Theorem 3 (global independence-number upper bound on $M_1(G)$ and amended equality
  characterization), the $P_5$ counterexample to the printed $|Q|$ denominator on line 62, and
  $K_{3, 2}$ and $P_5$ equality witnesses.
- `Papers/arxiv_2409_02593/HamiltonianZagreb.lean`: Theorem 1 (first Zagreb index sufficient
  conditions for Hamiltonicity of $k$-connected graphs with $k \ge 2$) and $K_{2, 3}$ and
  $K_5 - e$ benchmark witnesses at $k = 2$.
- `Papers/arxiv_2409_02593/TraceableZagreb.lean`: Lemma 5 (`jackson_bipartite_cycle`) and Theorem 2
  (first Zagreb index sufficient conditions for traceability of $k$-connected graphs with $k \ge 1$
  and $n \ge 9$).
- `Papers/arxiv_2409_02593/TraceableExamples.lean`: bipartite non-traceability obstructions and
  $K_{4, 6}$ and $K_{10} - e$ benchmark witnesses at $k = 4$, $n = 10$ for Theorem 2.

## Correspondence with `arXiv:2409.02593v1`

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2409_02593` | Module |
|:--- |:--- |:--- |
| Theorem 1 (lines 49–52, 95–138) | `isHamiltonian_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge`, `isHamiltonian_or_iso_completeBipartiteGraph_of_ne_card`, `isHamiltonian_or_iso_completeBipartiteGraph_of_mul_firstZagrebIndex_ge` | `HamiltonianZagreb.lean` |
| Theorem 2 (lines 54–56, 143–191) | `hasHamiltonianPath_or_iso_completeBipartiteGraph_of_firstZagrebIndex_ge`, `hasHamiltonianPath_or_iso_completeBipartiteGraph_of_lt_card`, `hasHamiltonianPath_or_iso_completeBipartiteGraph_of_mul_firstZagrebIndex_ge` | `TraceableZagreb.lean` |
| Theorem 3 (lines 58–62, 193–238) | `firstZagrebIndex_le_bound`, `firstZagrebIndex_eq_bound_iff` | `ZagrebBound.lean` |
| Lemma 1 (line 68) | `chvatal_erdos_isHamiltonian` | `HamiltonianLemmas.lean` |
| Lemma 2 (line 70) | `chvatal_erdos_hasHamiltonianPath` | `HamiltonianLemmas.lean` |
| Lemma 3 (lines 74–80) | `polya_szego_ineq`, `polya_szego_eq_iff_of_lt`, `polya_szego_const_of_eq`, `polya_szego_eq_of_eq` | `PolyaSzego.lean` |
| Lemma 4 (lines 84–85) | `moon_moser_isHamiltonian`, `moon_moser_counterexample_n_eq_one` | `HamiltonianLemmas.lean` |
| Lemma 5 (lines 89–91) | `jackson_bipartite_cycle` | `TraceableZagreb.lean` |

## Statement Notes

Two minor statement discrepancies in `arXiv:2409.02593v1` (the printed denominator $\delta + n - \delta$
vs. $\delta + n - \beta$ for $|Q|$ in Theorem 3, line 62, and the implicit bound $n \ge 2$ on the
part size in Lemma 4, lines 84–85) are documented alongside compiling counterexamples in
`## Formalization Notes`.
