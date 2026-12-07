# Binary Weights Spanning Trees and the $k$-Red Spanning Tree Problem in Linear Time

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dorit S. Hochbaum, *Binary weights spanning trees and the $k$-red spanning tree problem in linear time* (`arXiv:2401.07341`).

All definitions, combinatorics, counterexamples, sharp repairs, and `O(n + m)` deterministic Word-RAM algorithms (binary-weight MST, binary-weight MaxST, $k$-red spanning tree decision, and $k$-red spanning tree construction) are proved in full with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Binary weights spanning trees and the $k$-red spanning tree problem in linear time*
- **Author(s)**: Dorit S. Hochbaum
- **Copyright**: Copyright © 2024 Dorit S. Hochbaum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07341 (`arXiv:2401.07341v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2401_07341.lean](Papers/arxiv_2401_07341/) | Umbrella module re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2401_07341/Defs.lean) | Red/blue subgraphs, `binaryWeight`, `IsMaxST`, `IsKRedSpanningTree`, component counts, `Condition1`, `Condition2`, `RepairedCondition2` |
| [Exchange.lean](Papers/arxiv_2401_07341/Exchange.lean) | Exchange operation, Claim 2.1 (`claim_2_1`, `claim_2_1_partition`), binary-weight MST/MaxST characterizations |
| [ComponentCriteria.lean](Papers/arxiv_2401_07341/ComponentCriteria.lean) | Section 3 sufficiency & construction, Condition 1 necessity, $C_4$ counterexample to literal Lemma 3.1 necessity, sharp repair & 5-step construction, `k4Witness_joint_nonvacuity` |
| [LinearTimePrim.lean](Papers/arxiv_2401_07341/LinearTimePrim.lean) | `SymCSRAt`, `PartitionAt`, `edgeArrayGraph`, `fillRange`, `copyRange`, `initDiscretePart`, `buildPartitionProg` |
| [LinearTimeCSR.lean](Papers/arxiv_2401_07341/LinearTimeCSR.lean) | `O(n + L)` undirected edge-list to CSR builder (`buildCsrProg`) |
| [LinearTimeBFS.lean](Papers/arxiv_2401_07341/LinearTimeBFS.lean) | Node-shrinking BFS program (`shrunkBfsProg`), realization, cost, and history admissibility |
| [LinearTimeBFSInv.lean](Papers/arxiv_2401_07341/LinearTimeBFSInv.lean) | Disjointness layout (`BfsDisj`), loop invariant (`BfsInv`), initialization, and branch 1 |
| [LinearTimeBFSSpec.lean](Papers/arxiv_2401_07341/LinearTimeBFSSpec.lean) | Remaining BFS branches, termination, and full `shrunkBfsProg_spec` |
| [LinearTimeAlg.lean](Papers/arxiv_2401_07341/LinearTimeAlg.lean) | `BinaryGraphCSR`, `binaryMST_wordRAM_linear_time`, `binaryMaxST_wordRAM_linear_time`, `kRedDecide_wordRAM_linear_time` |
| [LinearTimeKRed.lean](Papers/arxiv_2401_07341/LinearTimeKRed.lean) | `forestToPartProg`, `kRedFinishProg`, `kRedConstructProg`, `kRedConstruct_wordRAM_linear_time`, `k4WitnessCSR_joint_nonvacuity`, Section 4 Subset-Sum reduction (`subsetSum_iff_exists_exactWeightSpanningTree`) |

## Formalization Notes

### Necessity Direction of Lemma 3.1 (`main.tex:108-112`, `arXiv:2401.07341`)

In Section 3 (`main.tex:107-112`), let $V_1, \dots, V_p$ be the connected components of the red subgraph $G_r = (V, E_r)$, let $q = \sum_{i=1}^p (|V_i| - 1) = n - p$, and let $m_i(b)$ be the number of edges in a maximal blue spanning forest inside the induced subgraph $G_i = (V_i, E_b \cap \binom{V_i}{2})$. Lemma 3.1 states that a $k$-red spanning tree exists if and only if:

- **Condition 1** (`main.tex:107`): $q \ge k$; and
- **Condition 2** (`main.tex:108`): $\sum_{i=1}^p m_i(b) \ge q - k$.

Formalizing the proof reveals a subtle gap in the necessity direction (`→`) of Condition 2 when blue edges form cycles *across* distinct red components:

1. **What holds as stated**: Condition 1 is always necessary (`Papers.arxiv_2401_07341.condition1_of_existsKRedSpanningTree`), and the conjunction `Condition1 ∧ Condition2` is sufficient via Hochbaum's component-gluing construction (`Papers.arxiv_2401_07341.existsKRedSpanningTree_of_condition1_and_condition2`).
2. **Counterexample to literal necessity of Condition 2**: Take $G = C_4$ on `Fin 4` with red edges $E_r = \{\{0, 1\}, \{2, 3\}\}$ and blue edges $E_b = \{\{1, 2\}, \{3, 0\}\}$, and $k = 1$. The red components are $V_1 = \{0, 1\}$ and $V_2 = \{2, 3\}$ ($p = 2$, $q = 2$), and neither $V_1$ nor $V_2$ contains any internal blue edge, so $\sum_{i=1}^2 m_i(b) = 0 < 1 = q - k$ (Condition 2 fails). Yet the path $0 - 1 - 2 - 3 - 0$ minus $\{2, 3\}$ is a spanning tree with $1$ red edge and $2$ blue edges. This counterexample and disproof of the literal biconditional are formalized under standard Lean axioms in `Papers.arxiv_2401_07341.cycle4_counterexample` and `Papers.arxiv_2401_07341.not_lemma_3_1_literal`.
3. **Sharp repair and linear-time Word-RAM algorithms**: Replacing the internal-only blue forest sum $\sum_{i=1}^p m_i(b)$ by the global blue spanning forest size $q_b = n - p_b$ (equivalently $q_b \ge n - 1 - k$, or $q_b - (p - 1) \ge q - k \ge 0$, or $p_b - 1 \le k \le n - p_r$) restores an exact necessary and sufficient condition (`Papers.arxiv_2401_07341.existsKRedSpanningTree_iff_repaired`, `existsKRedSpanningTree_iff_repaired_double`, `existsKRedSpanningTree_iff_componentCounts`), explained quantitatively by $\sum_{i=1}^p m_i(b) + (p - 1) \le q_b$ (`totalInternalBlueForestSize_add_pred_le_blueForestSize`). Moreover, both existence and construction still run in linear time $O(n + m)$ using the same node-shrinking BFS primitive:
   - **Decision (`kRedDecide_wordRAM_linear_time`)**: compute $q_r$ and $q_b$ via two BFS passes on $G_r$ and $G_b$ and check $k \le q_r \land n - 1 \le q_b + k$.
   - **Construction (`repaired_kRed_construction`, `kRedConstruct_wordRAM_linear_time`)**: compute a maximal blue forest $F_b$ and its component partition $P_b$; find $r_0 = p_b - 1$ red edges $R_0$ spanning $P_b$; extend $R_0$ inside $G_r$ by $r_1 = q_r - r_0$ red edges $R_1$; take $R = R_0 \cup R_1[0..k - r_0)$ of size $k$; and complete $R$ to a spanning tree using $n - 1 - k$ blue edges via node-shrinking BFS over $P_R$.

## Upstream Reuse

The formalization directly reuses the following canonical declarations from `Mathlib` and `CslibFrontier` / `Cslib`:

- **Graph theory**: `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.IsAcyclic`, `SimpleGraph.IsTree`, `SimpleGraph.isTree_iff_connected_and_card`, `SimpleGraph.ConnectedComponent` (`Mathlib`); `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum`, `SimpleGraph.IsMST` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`).
- **Word-RAM model & realization**: `Cslib.WordRAM.{Program, Runs, step, State, Fits, InputFits}`, `Cslib.DataStructure.Memory.{Prog, State, WellFormed, read, write, allocDirty}`, `Cslib.Algorithms.WordRAM.DFS.{CSRAt, csrOffset}`, `Cslib.WordRAM.Realization.{Realizes, memoryCost, iterate, stripRand, exists_standard_basis_init_program_state_from_words}`, and `realize` tactic (`CslibFrontier.Computability.WordRAM.*`, `CslibFrontier.Tactic.Realize`).

## Fidelity Mapping

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Section 1 binary-weight & $k$-red defs (`main.tex:73-82`) | `redGraph`, `blueGraph`, `binaryWeight`, `IsMaxST`, `IsKRedSpanningTree`, `ExistsKRedSpanningTree` | Finite undirected simple graph `G : SimpleGraph V` (`[Finite V]`), red edge set `E_r : Set (Sym2 V)`, target `k : ℕ`; matches `G = (V, E_r ∪ E_b)` | Defines `0`/`1` binary edge weights, maximum spanning trees, and spanning trees with exactly `k` red edges | `SimpleGraph`, `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum` | Canonical Mathlib/CslibFrontier carriers; totalized `ncard` guarded on finite sets; inhabited on `k4WitnessGraph` | `FAITHFUL` |
| Section 2 exchange operation (`main.tex:88`) | `exchangeTree`, `isTree_exchangeTree`, `isSpanningTree_exchangeTree`, `redEdgeCount_exchangeTree_balance` | Spanning tree `T` of `G` (`[Finite V]`), non-tree edge `s(u, v) ∈ G.edgeSet \ T.edgeSet`, edge `e'` on the unique `u`–`v` path in `T` | `(T ⊔ edge u v).deleteEdges {e'}` is a spanning tree of `G` and changes the red edge count by at most `1` | `SimpleGraph.deleteEdges`, `SimpleGraph.IsSpanningTree`, `redEdgeCount` | Matches exact path-exchange definition; no smuggled binders; non-vacuous on `k4WitnessGraph` | `FAITHFUL` |
| Claim 2.1 (`main.tex:90-92`) | `claim_2_1`, `claim_2_1_partition`, `exists_kRedSpanningTree_between` | Finite graph `G` (`[Finite V]`), `T_min` MST and `T_max` MaxST for `binaryWeight E_r` (implying `G.Connected`; `claim_2_1_partition` also takes `E_r ∪ E_b = G.edgeSet`, `Disjoint E_r E_b`) | `ExistsKRedSpanningTree G E_r k ↔ k ≤ redEdgeCount T_min E_r ∧ Nat.card V - 1 - k ≤ blueEdgeCount T_max E_r` (and `< n` exchanges) | `SimpleGraph.IsMST`, `IsMaxST`, `redEdgeCount`, `blueEdgeCount` | Exact 1:1 statement on canonical carriers; `Nat` subtraction guarded (`k ≤ n - 1` implied by `k ≤ redEdgeCount T_min E_r ≤ n - 1`); witnessed by `k4Witness_joint_nonvacuity` | `FAITHFUL` |
| Binary-weight MST & MaxST in linear time (`main.tex:74,81,120,133-135`) | `isMST_binaryWeight_iff_redEdgeCount_eq`, `isMaxST_binaryWeight_iff_blueEdgeCount_eq`, `binaryMST_wordRAM_linear_time`, `binaryMaxST_wordRAM_linear_time` | Connected valid `BinaryGraphCSR` `g` with `Fits w g.wordBound`; deterministic `rand`-free width-blind `Program .standard r` | Halts in `≤ C * (g.n + g.m + 1)` Word-RAM steps outputting `n - 1` edges forming a binary-weight MST / MaxST of `g.toSimpleGraph hv` | `BinaryGraphCSR`, `SimpleGraph.IsMST`, `IsMaxST`, `Cslib.WordRAM.{Program, Runs, step}` | Genuine standard-basis Word-RAM execution; exact linear step bound; jointly witnessed by `k4WitnessCSR_joint_nonvacuity` | `FAITHFUL` |
| Section 3 Condition 1 (`main.tex:107`) | `Condition1`, `condition1_iff_le_redForestSize`, `condition1_of_existsKRedSpanningTree` | Connected finite graph `G`, red edge set `E_r`, `k : ℕ` | `ExistsKRedSpanningTree G E_r k → Condition1 G E_r k` (`∑_{i=1}^p \lvert V_i \rvert ≥ k + p`, equivalently `q ≥ k`) | `redComponentCount`, `redForestSize`, `SimpleGraph.ConnectedComponent` | Exact match to `main.tex:107`; witnessed by `k4Witness_joint_nonvacuity` | `FAITHFUL` |
| Lemma 3.1 (`main.tex:108-112`) & Section 3 construction (`main.tex:120-122`) | `existsKRedSpanningTree_of_condition1_and_condition2`, `cycle4_counterexample`, `not_lemma_3_1_literal`, `RepairedCondition2`, `existsKRedSpanningTree_iff_repaired`, `repaired_kRed_construction` | Connected finite graph `G`, red edge set `E_r`, `k : ℕ` | Sufficiency (`←`) and Hochbaum's construction proved as stated; literal necessity (`→`) disproved on $C_4$; sharp repair `Condition1 ∧ RepairedCondition2` (`q_b ≥ n - 1 - k`) proved necessary, sufficient, and constructively realizable | `Condition1`, `Condition2`, `RepairedCondition2`, `internalBlueGraph`, `contractedGraph` | Disproof under all standing hypotheses and standard Lean axioms; sharp repair proved and witnessed by `k4Witness_joint_nonvacuity` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 3 linear-time $k$-red decision & construction + node-shrinking BFS (`main.tex:118-135`) | `SymCSRAt`, `PartitionAt`, `shrunkBfsProg_spec`, `kRedDecide_wordRAM_linear_time`, `kRedConstruct_wordRAM_linear_time` | Connected valid `BinaryGraphCSR` `g`, `k : ℕ`, `Fits w (g.wordBoundK k)` | Deterministic `rand`-free width-blind Word-RAM programs halting in `≤ C * (g.n + g.m + 1)` steps deciding `ExistsKRedSpanningTree` and (when `1`) writing a $k$-red spanning tree to `(outBase, outBase + g.n)` | `BinaryGraphCSR`, `SymCSRAt`, `PartitionAt`, `edgeArrayGraph`, `Cslib.WordRAM.*` | Implements node-shrinking BFS without merging adjacency lists (`main.tex:133-135`); repairs Condition 2 via 5-step algorithm; witnessed by `k4WitnessCSR_joint_nonvacuity` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 4 Subset-Sum reduction remark (`main.tex:137`) | `subsetSumGraph`, `subsetSumWeight`, `connected_subsetSumGraph`, `subsetSum_iff_exists_exactWeightSpanningTree` | Arbitrary finite weight sequence `a : Fin r → ℕ` and target `M : ℕ` | `(∃ S : Finset (Fin r), ∑ i ∈ S, a i = M) ↔ ∃ T, (subsetSumGraph r).IsSpanningTree T ∧ edgeWeightSum T (subsetSumWeight a) = M` | `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum` | Clean connected `(2r + 1)`-vertex bouquet reduction formally backing Section 4's NP-hardness remark; open conjectures noted as remarks only | `FAITHFUL` |
