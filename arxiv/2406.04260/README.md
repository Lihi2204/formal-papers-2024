# Embedding Induced Trees in Sparse Expanding Graphs (`arXiv:2406.04260`)

This directory contains a Lean 4 formalization of António Girão and Eoin Hurley, *"Embedding
induced trees in sparse expanding graphs"* (`arXiv:2406.04260`), proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It proves the full deterministic
and countable-expander machinery of the paper — including the Pre-Emptive Greedy Algorithm main
theorems (`thm: main_simplev2`, `thm:main_simp`), the countable regular expander theorem
(`thm:countable`), and qualitative linear-order induced tree universality in $G(n, d/n)$ and
linear induced (size) Ramsey theorems — while formally refuting an inaccurate sparse-subgraph
density observation in Sections 3–4 (`Induced.tex:1316, 1340`) and the literal explicit edge-bound
constant formulas in Theorems `thm: 2coloursizeramsey`, `thm: sizeramsey`, and
`thm: sizeramseyqcolours` (see `## Formalization Notes`).

## Refuted Key Results

- **Observation (ii) / Claim (ii) in Proofs of Theorem 1.4 and Theorem 1.6 (Induced.tex:1316)**
  (restated at `Induced.tex:1340`, `arXiv:2406.04260`): Asserts that for $G \sim G(n, d/n)$ with
  $d > 2^{20\Delta}$ ($\Delta \ge 1$), w.h.p. every subset $S \subset V(G)$ with
  $\frac{n}{200 d \log d} \le |S| \le \frac{n}{100 d \log d}$ satisfies
  $e(G[S]) \le (1 + 1/5)|S|$. Disproved under standard Lean axioms by
  `Papers.arxiv_2406_04260.exists_dense_subset_in_window_of_many_high_degree`,
  `Papers.arxiv_2406_04260.not_mem_observationIIEvent_of_many_high_degree`,
  `Papers.arxiv_2406_04260.binomialRandom_real_observationIIEvent_le_half`, and
  `Papers.arxiv_2406_04260.disproof_observation_ii_binomialRandom` (standing-hypothesis
  non-vacuity witness:
  `Papers.arxiv_2406_04260.exists_nontrivial_observation_ii_standing_witness`; see `## Formalization Notes`
  §1.1). Downstream results not formalized (depend on refuted Observation (ii)): the specific
  $\frac{Cn}{d\log^2 d}$ tree-order formula in Theorem 1.4 (`thm: random_trees`,
  `Induced.tex:281, 1307`), and the specific explicit constant formulas
  $C_\Delta = 10^{25}\Delta^3\log(\Delta)$ in Theorem 1.5 (`thm: 2coloursizeramsey`,
  `Induced.tex:386`),
  $C(\Delta, \varepsilon) = (10^{42}\Delta^3\log(\Delta)\log(1/\varepsilon)^3)/\varepsilon^2$ in
  Theorem 1.6 (`thm: sizeramsey`, `Induced.tex:407, 1330`), and
  $C\Delta^3\log(\Delta)q^2\log(q)^3 n$ in Section 4 Theorem `thm: sizeramseyqcolours`
  (`Induced.tex:1352`).
- **Theorem 1.5 (Induced.tex:386), Theorem 1.6 (Induced.tex:407), and Theorem `thm: sizeramseyqcolours`
  (Induced.tex:1352)** (literal explicit Ramsey edge-bound formulas, `arXiv:2406.04260`): The
  literal formulas for $C_\Delta$, $C(\Delta, \varepsilon)$, and the multicolour bound vanish at
  boundary parameters $\Delta = 1$, $q = 1$, or $\varepsilon = 1$. Disproved under standard Lean
  axioms by `Papers.arxiv_2406_04260.disproof_thm_2coloursizeramsey_literal_formula`,
  `Papers.arxiv_2406_04260.disproof_thm_sizeramsey_literal_formula`,
  `Papers.arxiv_2406_04260.disproof_thm_sizeramsey_literal_formula_of_two_le_maxDeg`,
  `Papers.arxiv_2406_04260.disproof_thm_sizeramseyqcolours_literal_formula`, and
  `Papers.arxiv_2406_04260.disproof_thm_sizeramseyqcolours_literal_formula_of_two_le_maxDeg`
  (see `## Formalization Notes` §1.2). Sound qualitative linear-in-$n$ versions of all four applications
  (proved from `exists_induced_tree_of_minDegree_maxDegree_avgDegree` via the valid $O(N/d^6)$
  first-moment density threshold) are formalized in `RandomAndRamsey.lean`.

## Module Map

All declarations live in `namespace Papers.arxiv_2406_04260` and are re-exported by
`Papers/arxiv_2406_04260.lean`.

| Module | Contents |
|---|---|
| `Defs.lean` | Escape-ways (`IsEscapeWay`), closure `closureK`, available neighbourhoods (`availNeighbors`, `availNeighborsIn`), agreement (`AgreesWith`), $d$-critical bootstrap percolation (`criticalSet`), `HasBoundedSubgraphAvgDeg`, `edgeCheegerConstant`, `IsDeltaAryPseudoforest`, `IsComponentWiseInduced`, `ContainsInducedIn`, `IsInducedEdgeRamsey`, `inducedSizeRamseyNumber`, `inducedRamseyNumber`. |
| `Orientation.lean` | Tree orientation characterization (`connected_isTree_iff_exists_inDeg_le_one_orientation_with_zero`), pseudoforest orientation characterization (`isPseudoforest_iff_exists_inDeg_le_one_orientation`), counterexample and adjusted formulation of Proposition `prop:ISM_equiv` (`exists_counterexample_prop_ISM_equiv_literal`, `prop_ISM_equiv_repaired`), and Proposition `prop:critical_bounds_available` (`prop_critical_bounds_available`). |
| `CriticalDensity.lean` | Lemma `prop:density_of_critical` in both the finite case ($d \ge 2$, `exists_dense_subgraph_of_card_criticalSet_ge_two_mul`, `exists_dense_subgraph_of_ncard_criticalSet_ge_two_mul`) and the unbounded case (`exists_dense_subgraph_of_infinite_criticalSet_strict`, `exists_dense_subgraph_of_infinite_criticalSet`), plus the $d = 1$ sharpness counterexample (`exists_counterexample_density_of_critical_d_one`). |
| `RandomEscapeWay.lean` | Probabilistic escape-way construction via $3$-degeneracy, McDiarmid's bounded-differences inequality, and the symmetric Lovász Local Lemma: `prob_resolveClashes_adj_ge`, `abs_outDegree_resolveClashes_sub_le`, `measureReal_outDegree_resolveClashes_lt_le`, `exists_escapeWay_agreesWith_sharp`, `lem_ISM`, `cor_ISM`, plus $\Delta = 1$ sharpness counterexamples (`exists_counterexample_lem_ISM_delta_one`, `exists_counterexample_cor_ISM_delta_one`). |
| `MainEmbedding.lean` | Pre-Emptive Greedy Algorithm (`exists_induced_tree_of_minDegree_maxDegree_avgDegree`), Theorem `thm: main_simplev2` (`thm_main_simplev2`), and Theorem `thm:main_simp` (`thm_main_simp`). |
| `CountableExpanders.lean` | Edge Cheeger duality (`inducedAverageDegree_add_edgeBoundaryCard_div`, `inducedAverageDegree_lt_of_edgeCheegerConstant_gt`), Theorem `thm:countable` (`thm_countable`, including spanning $\Delta$-ary pseudoforest, component-wise inducedness via $K_{2,6}$-pruning, and one-vertex-per-component deletion to an induced forest), and infinite $d$-regular tree witness (`exists_nontrivial_countable_witness`). |
| `RandomDisproofs.lean` | Formal disproofs of Section 3–4 Observation (ii) and literal explicit constant formulas in Theorems `thm: 2coloursizeramsey`, `thm: sizeramsey`, and `thm: sizeramseyqcolours`, together with standing-hypothesis non-vacuity witness. |
| `RandomAndRamsey.lean` | Valid $O(N/d^6)$ first-moment sparsity and degree-pruning in $G(N, d/N)$ (`binomialRandom_real_exists_good_subgraph_tendsto`, `exists_sparse_expander_graph_from_gnp`), qualitative linear density-universality (`thm_sizeramsey_qualitative`), qualitative 2-colour linear induced (size) Ramsey bounds (`thm_2coloursizeramsey_qualitative`), qualitative multicolour induced partition-universality (`thm_sizeramseyqcolours_qualitative`), and linear induced tree universality in $G(n, d/n)$ (`thm_random_trees_linear`). |
| `MainWitness.lean` | Genuine sparse-expander non-vacuity witness (`exists_nontrivial_main_simplev2_witness`) with $\Delta = 10^{11} \ge 1$, $n = 5 \ge 2$, and $T = P_5$ satisfying all hypotheses of `thm_main_simplev2` and `thm_main_simp` simultaneously. |

## Scope

- Every theorem and disproof in this formalization is proved without `sorry` under **standard Lean
  axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or
  unproved conjecture hypotheses.
- All repairable local discrepancies (`prop:ISM_equiv`, $d = 1$ in `prop:density_of_critical`,
  $\Delta = 1$ in `lem: ISM` and `cor:ISM`) are documented with counterexamples and adjusted formulations
  in `## Formalization Notes`.
- The quantitative dependencies strictly relying on the refuted Observation (ii)
  (`Induced.tex:1316, 1340`) are omitted rather than wrapped conditionally; their sound
  qualitative linear counterparts are proved unconditionally in `RandomAndRamsey.lean`.

## Formalization Notes

Source: António Girão and Eoin Hurley, *"Embedding induced trees in sparse expanding graphs"*,
`arXiv:2406.04260` (`Induced.tex`, dated 2024-06-06).

Every counterexample and disproof below is formally proved in Lean 4 under standard Lean axioms
inside `namespace Papers.arxiv_2406_04260`.

---

### 1. Refuted Key Claims Affecting Downstream Quantitative Bounds

### 1.1. Sparse-subgraph density observation (ii) in $G(n, d/n)$ (`Induced.tex:1316` and `Induced.tex:1340`, `arXiv:2406.04260`)

- **Compiled claim**: In the proofs of Theorem `thm: random_trees` (`Induced.tex:1313–1318`) and
  Theorem `thm: sizeramsey` (`Induced.tex:1337–1342`), the paper asserts that for
  $G \sim G(n, d/n)$ with $d > 2^{20\Delta}$ ($\Delta \ge 1$), the following holds with high
  probability:
  > (ii) For every $S \subset V(G)$ with $\frac{n}{200 d \log(d)} \le |S| \le \frac{n}{100 d \log(d)}$,
  > $e(G[S]) \le (1 + 1/5)|S|$.
- **Reason it fails**: For any $d \ge 2^{20}$ and sufficiently large $n$, *every* $n$-vertex graph
  $G$ having at least $n/2$ vertices of degree at least $d/2$ contains a subset $S \subset V(G)$
  with $\frac{n}{200 d \log d} \le |S| \le \frac{n}{100 d \log d}$ and
  $e(G[S]) \ge \frac{3}{2}|S| > \frac{6}{5}|S|$. Selecting a random subset $S_0 \subset V(G)$
  with vertex probability $\alpha = \frac{1}{600 d \log d}$ yields $|S_0| \approx \alpha n$ and
  expected number of vertices $T = \{v \notin S_0 : |N_G(v) \cap S_0| \ge 2\}$ exceeding
  $7 \alpha n$; choosing $T' \subseteq T$ of size $3|S_0|$ gives $S = S_0 \cup T'$ of size
  $4|S_0| \in [\frac{n}{200 d \log d}, \frac{n}{100 d \log d}]$ spanning at least
  $2|T'| = 6|S_0| = \frac{3}{2}|S|$ edges. Since $G(n, d/n)$ has at least $n/2$ vertices of degree
  at least $d/2$ with probability tending to $1$ (in fact bounded below by $1/2$ for all large
  $n$), the probability of Observation (ii) does not converge to $1$.
- **Formal disproofs & non-vacuity witness**:
  - `Papers.arxiv_2406_04260.exists_dense_subset_in_window_of_many_high_degree`
    (`Papers/arxiv_2406_04260/RandomDisproofs.lean`)
  - `Papers.arxiv_2406_04260.not_mem_observationIIEvent_of_many_high_degree`
    (`Papers/arxiv_2406_04260/RandomDisproofs.lean`)
  - `Papers.arxiv_2406_04260.binomialRandom_real_observationIIEvent_le_half`
    (`Papers/arxiv_2406_04260/RandomDisproofs.lean`)
  - `Papers.arxiv_2406_04260.disproof_observation_ii_binomialRandom`
    (`Papers/arxiv_2406_04260/RandomDisproofs.lean`)
  - Standing-hypothesis non-vacuity witness:
    `Papers.arxiv_2406_04260.exists_nontrivial_observation_ii_standing_witness`
    (`Papers/arxiv_2406_04260/RandomDisproofs.lean`)
- **Impact on downstream results**: The true first-moment sparsity threshold for
  $e(G[S]) \le \frac{6}{5}|S|$ in $G(n, d/n)$ is $|S| \le c n / d^6$ (formalized in
  `Papers.arxiv_2406_04260.binomialRandom_real_exists_good_subgraph_tendsto`). Using this
  valid threshold with `Papers.arxiv_2406_04260.exists_induced_tree_of_minDegree_maxDegree_avgDegree`,
  we prove the qualitative linear-order induced tree universality in $G(n, d/n)$
  (`Papers.arxiv_2406_04260.thm_random_trees_linear`) and the qualitative linear induced
  (size) Ramsey and density-universality theorems
  (`Papers.arxiv_2406_04260.thm_sizeramsey_qualitative`,
  `Papers.arxiv_2406_04260.thm_2coloursizeramsey_qualitative`,
  `Papers.arxiv_2406_04260.thm_sizeramseyqcolours_qualitative`). The sharper explicit
  quantitative dependencies ($\frac{C n}{d \log^2 d}$ in Theorem `thm: random_trees`,
  $10^{25}\Delta^3 \log \Delta$ in Theorem `thm: 2coloursizeramsey`,
  $(10^{42}\Delta^3 \log(\Delta) \log(1/\varepsilon)^3)/\varepsilon^2$ in Theorem `thm: sizeramsey`,
  and $C\Delta^3\log(\Delta) q^2 \log(q)^3 n$ in Theorem `thm: sizeramseyqcolours`) depend
  strictly on the refuted Observation (ii) and are not formalized.

### 1.2. Explicit edge-bound constant formulas at boundary parameters (`Induced.tex:386, 407, 1330, 1352`, `arXiv:2406.04260`)

- **Compiled claims**:
  - Theorem `thm: 2coloursizeramsey` (`Induced.tex:386`): quantifies over all $\Delta \in \mathbb{N}$
    and states one can take $C_\Delta = 10^{25} \Delta^3 \log(\Delta)$ with
    $\hat{r}_{\mathrm{ind}}(T) < C_\Delta n$. At $\Delta = 1$ (e.g., $T = K_2$ on $n = 2$
    vertices), $\log(1) = 0$ gives $C_1 = 0$, contradicting $\hat{r}_{\mathrm{ind}}(K_2) \ge 1$.
  - Theorem `thm: sizeramsey` (`Induced.tex:407, 1330`): quantifies over all $\Delta, n \in \mathbb{N}$
    and $\varepsilon > 0$ with $C(\Delta, \varepsilon) = (10^{42}\Delta^3\log(\Delta)\log(1/\varepsilon)^3)/\varepsilon^2$
    and requires $e(G) < C(\Delta, \varepsilon) n$. At $\Delta = 1$ (with any $\varepsilon > 0$) or
    at $\varepsilon = 1$ (with $\Delta \ge 2$), $C(\Delta, \varepsilon) = 0$, so no graph has
    strictly fewer than $0$ edges.
  - Theorem `thm: sizeramseyqcolours` (`Induced.tex:1352`): quantifies over all $q, \Delta, n \ge 1$
    with edge bound $C \Delta^3 \log(\Delta) q^2 \log(q)^3 n$. Whenever $\Delta = 1$ or $q = 1$,
    the bound vanishes, forcing $e(G) = 0$, which cannot contain the $2$-vertex tree $K_2$
    ($\Delta(K_2) = 1$).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2406_04260.disproof_thm_2coloursizeramsey_literal_formula`
  - `Papers.arxiv_2406_04260.disproof_thm_sizeramsey_literal_formula`
  - `Papers.arxiv_2406_04260.disproof_thm_sizeramsey_literal_formula_of_two_le_maxDeg`
  - `Papers.arxiv_2406_04260.disproof_thm_sizeramseyqcolours_literal_formula`
  - `Papers.arxiv_2406_04260.disproof_thm_sizeramseyqcolours_literal_formula_of_two_le_maxDeg`
  (all in `Papers/arxiv_2406_04260/RandomDisproofs.lean`).

---

### 2. Repairable Local Discrepancies (Repaired and Proved in Full)

### 2.1. Item (2) of Proposition `prop:ISM_equiv` (`Induced.tex:690`, `arXiv:2406.04260`)

- **Compiled statement**: Lists "$D'$ agrees with $D$" as equivalent to "$D \cup D'$ is an
  escape-way in $G$" and "$\forall x, N^+_{D'}(x) \subset A_{K(D)}(x)$".
- **Counterexample**: On the 4-vertex path $P_4$ ($0-1-2-3$), take $D = \{0 \to 1\}$ and
  $D' = \{3 \to 2\}$. Both are escape-ways and $D'$ agrees with $D$ (since
  $V_{\mathrm{in}}(D) \cap V_{\mathrm{in}}(D') = \emptyset$ and no arc is reversed), yet
  $D \cup D'$ is not an escape-way because $1, 2 \in V_{\mathrm{in}}(D \cup D')$ are adjacent in
  $P_4$ with no arc between them in $D \cup D'$.
- **Formalization**: Replace "$D'$ agrees with $D$" by "$D'$ agrees with $K(D)$" (matching how
  the proposition is invoked in the proof of Theorem `thm: main_simplev2` at `Induced.tex:1266`).
- **Lean theorems**:
  - Counterexample: `Papers.arxiv_2406_04260.exists_counterexample_prop_ISM_equiv_literal`
  - Repaired 3-way equivalence: `Papers.arxiv_2406_04260.prop_ISM_equiv_repaired`
  (`Papers/arxiv_2406_04260/Orientation.lean`).

### 2.2. Threshold $d = 1$ in Lemma `prop:density_of_critical` Part 1 (`Induced.tex:765`, `arXiv:2406.04260`)

- **Compiled statement**: Does not state $d \ge 2$ explicitly in Part 1, which claims a subgraph
  of average degree at least $2 + \frac{d - 2}{2d + 2}$.
- **Counterexample**: For $d = 1$, on $G = K_2$ (`Fin 2`) with $X = \{0\}$, $G[X]$ is connected
  and $|C_1(X)| = 2 = 2|X|$, yet every subgraph of $K_2$ has average degree at most
  $1 < 2 + \frac{1 - 2}{4} = \frac{7}{4}$.
- **Formalization**: Add $2 \le d$.
- **Lean theorems**:
  - Counterexample: `Papers.arxiv_2406_04260.exists_counterexample_density_of_critical_d_one`
  - Amended theorem: `Papers.arxiv_2406_04260.exists_dense_subgraph_of_card_criticalSet_ge_two_mul`
  (`Papers/arxiv_2406_04260/CriticalDensity.lean`).

### 2.3. Boundary value $\Delta = 1$ in Lemma `lem: ISM` and Corollary `cor:ISM` (`Induced.tex:836, 879`, `arXiv:2406.04260`)

- **Compiled statement**: States $\deg^+_D(v) \ge |A_H^G(v)| / 10^7 - 5 \log \Delta$ (and
  $\deg_G(v)/10^7 - 5 \log \Delta$ in Corollary `cor:ISM`) without excluding $\Delta = 1$.
- **Counterexample**: On $F = G = K_2$ (`Fin 2`, $\Delta = 1$) with $H = \bot$, both vertices have
  $|A_\bot^{K_2}(v)| = 1$ and $1/10^7 - 5 \log 1 = 10^{-7} > 0$, requiring both vertices to have
  out-degree at least $1$, impossible in any oriented subgraph of $K_2$.
- **Formalization**: Add $\Delta \ne 1$ (and note inside the proof of Claim `claim:expected_deg` at
  `Induced.tex:924`, an arc $vu \in E(G')$ depends on at most $C(C + 1) = 12$ other arcs rather
  than $C(C - 1) = 6$, which is cleanly accommodated by sampling with $p = 1/16$ instead of $1/9$,
  leaving the stated lemma and corollary intact for all $\Delta \ne 1$).
- **Lean theorems**:
  - Counterexamples: `Papers.arxiv_2406_04260.exists_counterexample_lem_ISM_delta_one`,
    `Papers.arxiv_2406_04260.exists_counterexample_cor_ISM_delta_one`
  - Amended theorems: `Papers.arxiv_2406_04260.lem_ISM`,
    `Papers.arxiv_2406_04260.cor_ISM`,
    `Papers.arxiv_2406_04260.exists_escapeWay_agreesWith_sharp`
  (`Papers/arxiv_2406_04260/RandomEscapeWay.lean`).

## Source & Attribution

- **Title**: *Embedding induced trees in sparse expanding graphs*
- **Author(s)**: António Girão, Eoin Hurley
- **Copyright**: Copyright © 2024 António Girão, Eoin Hurley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04260 (`arXiv:2406.04260`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
