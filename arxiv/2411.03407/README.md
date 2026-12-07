# Chorded Cycle Facets of the Clique Partitioning Polytope

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jannik Irmai, Lucas Fabian Naumann, and Bjoern Andres, *"Chorded cycle facets of the clique partitioning polytope"* (`arXiv:2411.03407v3`).

## Formalization Notes

The following notes record three minor edge-case or proof-step discrepancies observed while formalizing Jannik Irmai, Lucas Fabian Naumann, and Bjoern Andres, *"Chorded cycle facets of the clique partitioning polytope"* (`arXiv:2411.03407v3`, the source archive). None of these items affects the paper's main characterization theorem (`thm:main-theorem`, `qChordedCycle_inducesFacet_iff`), which holds verbatim as stated.

---

### 1. Zero Lifting Theorem (`thm:zero-lifting`): boundary case $n = 2$

- **Source location**: `sections/preliminaries.tex`, Theorem 1 (`thm:zero-lifting`), lines 37–40 (`arXiv:2411.03407v3`).
- **Source statement**: For any $n \in \mathbb{N}$, $a \in \mathbb{Z}^{E_n}$, $\alpha \in \mathbb{Z}$, if $a^\top x \le \alpha$ induces a facet of $\mathrm{CP}_n$, then for every $m \ge n$, the zero-lifted inequality $\bar{a}^\top \bar{x} \le \alpha$ induces a facet of $\mathrm{CP}_m$.
- **Note**: For $n = 2$, the complete graph $K_2$ has a single edge $e = \{0, 1\}$, so $\mathrm{CP}_2 = [0, 1] \subseteq \mathbb{R}^{E_2}$ is a $1$-dimensional polytope whose two facets are the $0$-dimensional faces $\{x_e = 0\}$ (induced by $-x_e \le 0$) and $\{x_e = 1\}$ (induced by $x_e \le 1$). Lifting $-x_e \le 0$ to $\mathrm{CP}_3$ yields a facet (a box inequality), whereas lifting $x_e \le 1$ to $\mathrm{CP}_3$ does **not** induce a facet: on $\mathrm{CP}_3$ every vertex with $x_{\{0,1\}} = 1$ satisfies $x_{\{0,2\}} = x_{\{1,2\}}$ by the triangle inequalities, so the induced face has affine dimension $1 < \dim \mathrm{CP}_3 - 1 = 2$. (Indeed, the classical zero-lifting theorem requires $n \ge 3$, or when $n = 2$ excludes the upper-bound inequality $x_{\{0,1\}} \le 1$.)
- **Lean witness & repair**:
  - `Papers.arxiv_2411_03407.inducesFacet_one_two` proves that $x_{\{0,1\}} \le 1$ induces a facet of $\mathrm{CP}_2$.
  - `Papers.arxiv_2411_03407.not_inducesFacet_liftEdgeVec_one_two_three` proves that its zero-lifting to $\mathrm{CP}_3$ does not induce a facet of $\mathrm{CP}_3$.
  - `Papers.arxiv_2411_03407.zeroLifting` (and `zeroLifting_int`) formalizes the theorem under the exact hypothesis `3 ≤ n` (all $k$-cycles in the paper have $k \ge 4$), and `zeroLifting_two` characterizes the exact `n = 2` boundary case ($a_e < 0$ lifts to a facet for all $m \ge 2$).

---

### 2. Cycle-edge count identity (Eq. (12)): indiscrete partition case

- **Source location**: `sections/appendix.tex`, Appendix A.2 (Proof of Lemma 3 / `lem:part`), Eq. (12) (`eq:cycle_edges`), lines 37–40 (`arXiv:2411.03407v3`).
- **Source statement**: For any partition $\Pi$ of $\mathbb{Z}_k$ and its induced cycle partition $\Pi^{\mathrm{cyc}}$,
  $$\sum_{i \in \mathbb{Z}_k} x^\Pi_{\{i, i+1\}} = k - |\Pi^{\mathrm{cyc}}|.$$
- **Note**: When $\Pi = \{\mathbb{Z}_k\}$ is the indiscrete partition (so $\Pi^{\mathrm{cyc}} = \{\mathbb{Z}_k\}$ has $|\Pi^{\mathrm{cyc}}| = 1$), every cycle edge $\{i, i+1\}$ lies inside the single part, giving $\sum_{i \in \mathbb{Z}_k} x^\Pi_{\{i, i+1\}} = k$, whereas $k - |\Pi^{\mathrm{cyc}}| = k - 1$. The identity holds for every partition with $|\Pi^{\mathrm{cyc}}| \ge 2$ (equivalently, whenever at least one cycle edge is cut).
- **Lean witness & repair**:
  - `Papers.arxiv_2411_03407.cycleEdges_indiscrete_counterexample` proves that for every $k \ge 3$ and $\Pi = \top$, $\sum_{i \in \mathbb{Z}_k} x^\top_{\{i, i+1\}} = k \ne k - 1 = k - |\Pi^{\mathrm{cyc}}|$.
  - `Papers.arxiv_2411_03407.sum_partitionVec_cycleEdge_eq_sub_card_parts` establishes the exact identity for all non-indiscrete partitions $\Pi \ne \top$ (equivalently $2 \le |\Pi^{\mathrm{cyc}}|$). In `CycleEquality.lean`, Lemma 3 (`lem:part`, `qChordedCycle_eq_iff`) handles the indiscrete partition directly ($\sum (x_{\{i,i+1\}} - x_{\{i,i+q\}}) = k - k = 0 < k - \lceil k/q \rceil$ since $k \ge 2q \ge 4$) and applies the identity to all non-indiscrete partitions, so Lemma 3 (`lem:part`) itself holds unconditionally as stated.

---

### 3. Long-chord construction for $b_{\{i, i + s q + q\}}$ ($m \ge 4$): unnumbered 4-term $\psi$-display

- **Source location**: `sections/chorded-cycles.tex`, Section 4 (Proof of Theorem 2 / `thm:main-theorem`, sufficiency, case $m \ge 4$), unnumbered `alignat*` display at lines 329–337 (`arXiv:2411.03407v3`).
- **Source statement**: To deduce $b_{\{i, i + sq + q\}} = 0$ for $1 \le s \le m - 3$, the proof takes the four size tuples from Eq. (8) (`eq:construction-long-chords`) with $j = 2$ and swaps components $s + 2$ and $s + 3$, claiming
  $$b_{\{i, i+sq+q\}} = b^\top \psi(i-q+1, (\overline{q}, q^s, \overline{q}, 1, q^{m-s-2})) - b^\top \psi(\dots, \overline{q}, 2, \dots) - b^\top \psi(\dots, \overline{q-1}, 2, \dots) + b^\top \psi(\dots, \overline{q-1}, 3, \dots).$$
- **Note**: Two issues occur in this display:
  1. When $q = 2$, the fourth tuple $(\overline{1}, 2^s, \overline{1}, 3, 2^{m-s-2})$ contains an entry $3 > q$, so the underlying cycle partition is not $kq$-feasible (it violates Condition `(a2)` of Lemma 3 / `lem:part` and does not attain equality in the $q$-chorded $k$-cycle inequality).
  2. Even when $q \ge 3$ (so all four tuples are $kq$-feasible), swapping components $s + 2$ and $s + 3$ puts the second merged block immediately after the $s$ middle blocks of size $q$ in all four terms, so shrinking the first block from $q$ to $q - 1$ shifts the starting vertex of the second merged block left by $1$. Consequently, the four rectangles do not cancel to the single edge $\{i, i + sq + q\}$; in fact, edges such as $\{i - q + 1, i + (s + 1)q\}$ survive with coefficient $1$ instead of $0$.
- **Lean witnesses & repair**:
  - `Papers.arxiv_2411_03407.long_chord_sq_add_q_tuple_not_kq_feasible_q2` witnesses that for $q = 2, m = 4, k = 9, s = 1$, the fourth tuple `[1, 2, 1, 3, 2]` has entry $3 > 2$ and evaluates strictly below the right-hand side ($3 < 4$).
  - `Papers.arxiv_2411_03407.long_chord_sq_add_q_formula_counterexample` witnesses that for $q = 4, m = 4, k = 17, s = 1, i = 0$ (where all four tuples are $kq$-feasible), the 4-term $\psi$-combination evaluated on the coordinate vector $b = e_{\{14, 8\}}$ equals $1$, whereas $b_{\{0, 8\}} = 0$.
  - `Papers.arxiv_2411_03407.b_sq_add_q_and_one_eq_zero` proves the desired conclusion $b_{\{i, i+(s+1)q\}} = b_{\{i, i+sq+1\}} = 0$ for all $q \ge 2$, $m \ge 4$, $1 \le s \le m - 3$, and $i \in \mathbb{Z}_k$ by a direct $kq$-feasible $\psi$-system (`psi_sum_range_eq_zero`) together with the already-established vanishing of $b_{\{i, i+sq+j\}}$ for $2 \le j \le q - 1$ (`b_sq_add_j_eq_zero`). Thus Theorem 2 (`thm:main-theorem`, `qChordedCycle_inducesFacet_iff`) holds unconditionally for all $q \ge 2$ and $m \ge 4$.

## Source & Attribution

- **Title**: *Chorded cycle facets of the clique partitioning polytope*
- **Author(s)**: Jannik Irmai, Lucas Fabian Naumann, Bjoern Andres
- **Copyright**: Copyright © 2025 Jannik Irmai, Lucas Fabian Naumann, Bjoern Andres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03407 (`arXiv:2411.03407v3`); arXiv cs.DM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2411.03407v3` (matching the source archive).
- **Canonical carriers**: Built directly on `SimpleGraph.completeGraph`, `Finpartition (Finset.univ : Finset (Fin n))`, `ZMod k`, `Sym2`, `convexHull ℝ`, `PaperLib.Analysis.PolyhedralBanach.Polytope` (`Convex.IsPolytope`, `Convex.IsFace`, `Convex.IsFacet`), `PaperLib.Geometry.Convex.Polytope.NormalCone`, and `PaperLib.Optimization.IntegerProgramming.ChvatalGomory` (`elemCGClosure`).
- **Minor source discrepancies**: Three minor edge-case or proof-step discrepancies in `arXiv:2411.03407v3` are documented with compiling Lean witnesses in `## Formalization Notes`; the paper's main characterization theorem (Theorem 2, `thm:main-theorem`) holds unmodified as stated.

## Modules and Paper Correspondence

All declarations live in `namespace Papers.arxiv_2411_03407` and are re-exported by [`Papers/arxiv_2411_03407.lean`](Papers/arxiv_2411_03407/).

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Polytope.lean`](Papers/arxiv_2411_03407/Polytope.lean) | Section 3 (Preliminaries) | `CompleteGraph`, `CompleteEdge`, `partitionVec`, `cliquePartitionPolytope`, `isBinaryVec_triangleInequalities_iff`, `isPolytope_cliquePartitionPolytope`, `extremePoints_cliquePartitionPolytope`, `affineDim_cliquePartitionPolytope`, `affineDim_cliquePartitionPolytope_eq_choose`, `ValidInequality`, `InducedFace`, `InducesFacet`, `inducesFacet_of_unique_partition_normal`, `not_inducesFacet_of_partition_equation` |
| [`ZeroLifting.lean`](Papers/arxiv_2411_03407/ZeroLifting.lean) | Section 3 (`thm:zero-lifting`) | `liftEdgeVec`, `zeroLifting`, `zeroLifting_int`, `inducesFacet_of_liftEdgeVec`, `zeroLifting_two`, `inducesFacet_one_two`, `not_inducesFacet_liftEdgeVec_one_two_three` |
| [`CycleInequality.lean`](Papers/arxiv_2411_03407/CycleInequality.lean) | Section 4 & Appendix A.1 (`lem:valid`) | `zmodFin`, `chordEdge`, `cycleEdge`, `qChordedCycleVec`, `qChordedCycleRHS`, `qChordedCycle_mem_elemCGClosure`, `qChordedCycle_valid` |
| [`CyclePartition.lean`](Papers/arxiv_2411_03407/CyclePartition.lean) | Section 4 & Appendix A.2 | `cyclePartitionGraph`, `inducedCyclePartition`, `cycleEdges_indiscrete_counterexample`, `sum_partitionVec_cycleEdge_eq_sub_card_parts` |
| [`CycleEquality.lean`](Papers/arxiv_2411_03407/CycleEquality.lean) | Section 4 & Appendix A.2 (`lem:part`) | `CycleEqCondA`, `CycleEqCondB`, `qChordedCycle_eq_iff`, `qChordedCycle_witness_seven_three` |
| [`CyclicPartitions.lean`](Papers/arxiv_2411_03407/CyclicPartitions.lean) | Section 4 (Proof of `thm:main-theorem`, setup) | `cyclicPartition`, `mergedCyclicPartition`, `qChordedCycle_dotProduct_cyclicPartition`, `qChordedCycle_dotProduct_mergedCyclicPartition`, `qChordedCycle_dotProduct_oneLong`, `dotProduct_mergedCyclicPartition_sub` |
| [`ChordedCycleNecessity.lean`](Papers/arxiv_2411_03407/ChordedCycleNecessity.lean) | Section 4 (`thm:main-theorem`, necessity) | `mod_eq_one_of_inducesFacet`, `three_mul_add_one_cond_of_inducesFacet` |
| [`ChordedCycleShortCoeffs.lean`](Papers/arxiv_2411_03407/ChordedCycleShortCoeffs.lean) | Section 4 (`thm:main-theorem`, sufficiency: short chords, cycle edges, $q$-chords, off-residue long chords) | `psi_sum_range_eq_zero`, `b_short_chord_eq_zero`, `b_cycleEdge_eq_and_qChord_eq_neg`, `b_sq_add_j_eq_zero` |
| [`ChordedCycleLongCoeffs.lean`](Papers/arxiv_2411_03407/ChordedCycleLongCoeffs.lean) | Section 4 (`thm:main-theorem`, sufficiency: remaining long chords across $m = 3$ and $m \ge 4$) | `b_long_chord_m3_q3_eq_zero`, `b_long_chord_m3_even_eq_zero`, `b_sq_add_q_and_one_eq_zero`, `b_long_chord_m_ge_four_eq_zero`, `b_long_chord_eq_zero`, `long_chord_sq_add_q_tuple_not_kq_feasible_q2`, `long_chord_sq_add_q_formula_counterexample` |
| [`ChordedCycleFacet.lean`](Papers/arxiv_2411_03407/ChordedCycleFacet.lean) | Section 4 (`thm:main-theorem` & Remark 1) | `qChordedCycle_unique_normal_of_cond`, `qChordedCycle_inducesFacet_of_cond`, `qChordedCycle_inducesFacet_iff`, `qChordedCycle_lifted_inducesFacet_iff`, `qChordedCycle_paired_valid`, `qChordedCycle_paired_lower_inducesFacet_iff`, `qChordedCycle_paired_facet_asymmetry`, `qChordedCycle_facet_witnesses` |

## Verification

Build and check under standard Lean axioms from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2411_03407
lake exe axioms --module Papers.arxiv_2411_03407
```
