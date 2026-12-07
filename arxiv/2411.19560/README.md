# Updating Katz Centrality by Counting Walks (`arXiv:2411.19560v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Updating Katz Centrality by Counting Walks* by Francesca Arrigo, Daniele Bertaccini, and Alessandro Filippo, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following four statement discrepancies were identified in the compiled LaTeX source `revised-main1-arXiv.tex` (*Updating Katz Centrality by Counting Walks* by Francesca Arrigo, Daniele Bertaccini, and Alessandro Filippo, `arXiv:2411.19560v2`, DOI `10.1137/24m1713995`). Each item below is backed by a compiling counterexample on the paper's 5-vertex connected simple wheel graph (`toyGraph` from Figure 1) and a verified repair.

### 1. Proposition 2.2 (Section 2, `revised-main1-arXiv.tex`)

- **Compiled statement**: For a nonempty edge subset $\mathcal{E} \subset E$ and walk length $r > 0$, Proposition 2.2 writes
  $$\mathbf{c}_r^{\mathcal{E}} = \sum_{e \in \mathcal{E}} \mathbf{c}_r^{\{e\}} = \sum_{e \in \mathcal{E}} \left(\sum_{k=0}^{r-1} (A_{\mathcal{E}})^k (\mathbf{e}_{u_e}\mathbf{e}_{v_e}^T + \mathbf{e}_{v_e}\mathbf{e}_{u_e}^T) A^{r-k-1}\right)\mathbf{1}.$$
- **Note**: The rightmost expression using powers $(A_{\mathcal{E}})^k$ is exact for all $r$ because $(A_{\mathcal{E}})^k$ keeps the prefix walk disjoint from every edge in $\mathcal{E}$ before step $k+1$. However, the middle equality $\mathbf{c}_r^{\mathcal{E}} = \sum_{e \in \mathcal{E}} \mathbf{c}_r^{\{e\}}$ fails for $r \ge 2$ and $|\mathcal{E}| \ge 2$: each term $\mathbf{c}_r^{\{e\}}$ evolves prefixes via $(A_{\{e\}})^k$ rather than $(A_{\mathcal{E}})^k$, so walks visiting multiple edges of $\mathcal{E}$ are counted multiple times.
- **Counterexample (`toyGraph`, connected)**: In [`WalkCounting.lean`](Papers/arxiv_2411_19560/WalkCounting.lean), `cVecEdges_toyGraph_pair_ne_sum` proves that for $\mathcal{E} = \{\{0, 1\}, \{1, 2\}\}$ and $r = 2$ at vertex $i = 0$ (indices $0\text{--}4$ corresponding to $1\text{--}5$ in Figure 1), $(\mathbf{c}_2^{\mathcal{E}})_0 = 3$ whereas $\sum_{e \in \mathcal{E}} (\mathbf{c}_2^{\{e\}})_0 = 3 + 1 = 4$ (the walk $0 \to 1 \to 2$ is counted by both edges).
- **Amended statements**: [`WalkCounting.lean`](Papers/arxiv_2411_19560/WalkCounting.lean) proves the exact $(A_{\mathcal{E}})^k$ identity (`cVecEdges_eq_sum_edgeMatrix`), the universal upper bound $\mathbf{c}_r^{\mathcal{E}} \le \sum_{e \in \mathcal{E}} \mathbf{c}_r^{\{e\}}$ (`cVecEdges_le_sum_singleton`), and equality in the $r = 1$ case (`cVecEdges_one_eq_sum_singleton`).

### 2. Entrywise Decomposition After Proposition 3.1 (Section 3.1, `revised-main1-arXiv.tex`)

- **Compiled statement**: Immediately after Proposition 3.1, the entrywise form of equation `(7)` is written as
  $$(\mathbf{c}_r^{\{w\}})_i = (\mathbf{e}_w^T A^r \mathbf{1})\,\delta_{iw} + \sum_{k=\ell_i}^{r} (\mathbf{e}_w^T A^{r-k}\mathbf{1}) (\mathbf{q}_k)_i, \qquad \ell_i = \mathrm{dist}(i, w).$$
- **Note**: At $i = w$, the distance is $\ell_w = \mathrm{dist}(w, w) = 0$ and $(\mathbf{q}_0)_w = 1$, so the $k = 0$ summand inside $\sum_{k=\ell_i}^r$ is already $\mathbf{e}_w^T A^r \mathbf{1}$. Retaining $(\mathbf{e}_w^T A^r \mathbf{1})\,\delta_{iw}$ outside the sum starting at $\ell_i$ therefore counts the $k = 0$ contribution twice whenever $i = w$ (whereas the vector form `(7)` in Proposition 3.1 correctly starts $\sum_{k=0}^r$ without the outside term).
- **Counterexample (`toyGraph`, connected)**: In [`WalkCountingErrata.lean`](Papers/arxiv_2411_19560/WalkCountingErrata.lean), `cVecNodes_singleton_delta_ne_toyGraph` proves that for $w = 0$, $r = 1$, and $i = 0$, $(\mathbf{c}_1^{\{0\}})_0 = 3$, whereas adding $(\mathbf{e}_0^T A \mathbf{1})$ to $\sum_{k=\mathrm{dist}(0,0)}^1 (\mathbf{e}_0^T A^{1-k}\mathbf{1}) (\mathbf{q}_k)_0$ yields $6 \neq 3$.
- **Amended statements**: `cVecNodes_singleton_apply_dist` ([`WalkCounting.lean`](Papers/arxiv_2411_19560/WalkCounting.lean)) sums over $k \in [\mathrm{dist}(i, w), r]$ without the extra diagonal term, and `cVecNodes_singleton_apply_dist_with_delta` ([`WalkCountingErrata.lean`](Papers/arxiv_2411_19560/WalkCountingErrata.lean)) retains the explicit Kronecker delta term while starting the sum at $\max(\mathrm{dist}(i, w), 1)$.

### 3. Ordered Internal-Edge Sum for $A^{\mathrm{in}}$ (Section 3.2, `revised-main1-arXiv.tex`)

- **Compiled statement**: Section 3.2 states
  $$\sum_{v, w \in \mathcal{N}} A_{vw} (\mathbf{e}_v \mathbf{e}_w^T + \mathbf{e}_w \mathbf{e}_v^T) = A^{\mathrm{in}}$$
  (matching the ordered index pair sum in the preceding derivation).
- **Note**: Because $A$ is symmetric ($A_{vw} = A_{wv}$) and $\mathbf{e}_v \mathbf{e}_w^T + \mathbf{e}_w \mathbf{e}_v^T$ is already symmetric in $v$ and $w$, every undirected edge $\{v, w\} \in \mathcal{E}^{\mathrm{in}}$ contributes twice to the ordered pair sum over $(v, w) \in \mathcal{N} \times \mathcal{N}$. Thus the ordered double sum equals $2 A^{\mathrm{in}}$ rather than $A^{\mathrm{in}}$ whenever $\mathcal{E}^{\mathrm{in}} \neq \emptyset$. (By contrast, the companion formula for $A^{\mathrm{out}}$ sums over $w \in \mathcal{N}$ and $j \in V \setminus \mathcal{N}$, which are disjoint sets, so $A^{\mathrm{out}}$ and equation `(8)` are exact.)
- **Counterexample (`toyGraph`, connected)**: In [`WalkCountingErrata.lean`](Papers/arxiv_2411_19560/WalkCountingErrata.lean), `sum_adjMatrix_smul_edgeMatrix_ne_inGraph_toyGraph` proves that for $\mathcal{N} = \{0, 1\}$, the $(0, 1)$ entry of $\sum_{v, w \in \mathcal{N}} A_{vw}(\mathbf{e}_v \mathbf{e}_w^T + \mathbf{e}_w \mathbf{e}_v^T)$ equals $2$, whereas $A^{\mathrm{in}}_{0,1} = 1$.
- **Amended statements**: [`WalkCountingErrata.lean`](Papers/arxiv_2411_19560/WalkCountingErrata.lean) proves both `sum_adjMatrix_smul_edgeMatrix_eq_two_mul_inGraph` (the ordered double sum equals $2 A^{\mathrm{in}}$) and `inGraph_adjMatrix_eq_sum_edgeMatrix` ($A^{\mathrm{in}}$ equals the sum of $\mathbf{e}_u\mathbf{e}_v^T + \mathbf{e}_v\mathbf{e}_u^T$ over unordered edges $e = \{u, v\} \in E(G^{\mathrm{in}})$); see also `adjMatrix_inGraph_eq_sum_vecMulVec` in [`WalkCounting.lean`](Papers/arxiv_2411_19560/WalkCounting.lean).

### 4. Remark 3.1 (Section 3.2, `revised-main1-arXiv.tex`)

- **Compiled statement**: Remark 3.1 states that when no two nodes in $\mathcal{N}$ are adjacent ($\mathcal{E}^{\mathrm{in}} = \emptyset$), $A^{\mathrm{out}} = A - A_{\mathcal{N}}$ and equation `(8)` reduces to `(4)`, written as $\mathbf{c}_r^{\mathcal{N}} = \sum_{w \in \mathcal{N}} \mathbf{c}_r^{\{w\}}$.
- **Note**: Under $\mathcal{E}^{\mathrm{in}} = \emptyset$, the matrix identity $A^{\mathrm{out}} = A - A_{\mathcal{N}}$ and the corresponding outer-$(A_{\mathcal{N}})^k$ expansion over $w \in \mathcal{N}$ hold, as does $\mathbf{c}_1^{\mathcal{N}} = \sum_{w \in \mathcal{N}} \mathbf{c}_1^{\{w\}}$ at $r = 1$. However, $\mathbf{c}_r^{\mathcal{N}} = \sum_{w \in \mathcal{N}} \mathbf{c}_r^{\{w\}}$ fails in general for $r \ge 2$ even when $\mathcal{E}^{\mathrm{in}} = \emptyset$, because a walk of length $r \ge 2$ can visit two non-adjacent nodes in $\mathcal{N}$ via an intermediate vertex outside $\mathcal{N}$.
- **Counterexample (`toyGraph`, connected)**: In [`WalkCounting.lean`](Papers/arxiv_2411_19560/WalkCounting.lean), `cVecNodes_toyGraph_indep_pair_ne_sum` proves that for the independent vertex pair $\mathcal{N} = \{0, 2\}$ (where $G^{\mathrm{in}} = \bot$), at length $r = 2$ and origin $i = 0$, $(\mathbf{c}_2^{\{0, 2\}})_0 = 10$, whereas $(\mathbf{c}_2^{\{0\}})_0 + (\mathbf{c}_2^{\{2\}})_0 = 10 + 3 = 13$.
- **Amended statements**: [`WalkCounting.lean`](Papers/arxiv_2411_19560/WalkCounting.lean) proves `outGraph_adjMatrix_of_inGraph_eq_bot`, `cVecNodes_eq_sum_of_inGraph_eq_bot` (retaining outer powers $(A_{\mathcal{N}})^k$), and `cVecNodes_one_eq_sum_singleton_of_inGraph_eq_bot` ($r = 1$).

## Source & Attribution

- **Title**: *Updating Katz Centrality by Counting Walks*
- **Author(s)**: Francesca Arrigo, Daniele Bertaccini, Alessandro Filippo
- **Copyright**: Copyright © 2025 Francesca Arrigo, Daniele Bertaccini, Alessandro Filippo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19560 (`arXiv:2411.19560v2`); DOI: https://doi.org/10.1137/24m1713995; SIAM Journal on Matrix Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Source provenance note*: The staged LaTeX source (`revised-main1-arXiv.tex`) corresponds to `arXiv:2411.19560v2` (journal DOI `10.1137/24m1713995`).

## Scope

- **Mathematical scope**: Covers all formalizable theoretical definitions, lemmas, propositions, corollaries, theorems, remarks, and algorithms in Sections 1–7 of `revised-main1-arXiv.tex`:
  - Walk counting under edge and node deletions, first-passage walks (FPWs), and $\mathcal{F}$-avoiding FPWs (Sections 1.1–3, Figures 1–2).
  - Resolvent foundations, walk-loss series for Katz centrality and targeted Katz centrality, distance-shifted expansions, exact rank-2 updates, and ratio lower/upper bounds (Sections 1.2 & 4).
  - Total network communicability loss upper bounds for node and edge removal, and quadratic minimization analysis of the edge-loss bound (Section 5).
  - Exact pseudocode loop simulations, loop invariants, remainder series, monotonicity, convergence, CSR SpMV arithmetic cost bounds, average eccentricity, condition-number stopping-criterion bounds, and intersection similarity metric properties (Sections 6–7).
- **Exclusions**: Empirical MATLAB/CONTEST/SuiteSparse benchmark runs in Section 7 (Tables 1–4 and Figures 3–7, whose external graph datasets and plot binaries are absent from the LaTeX source) are out of scope. Following Section 1.1, theorems involving geodesic distances or network-wide bounds state explicit `G.Connected` hypotheses where needed (with Remark 1.1 noting block-diagonal reduction on disconnected components).
- **Statement discrepancies**: Four formula discrepancies in Sections 2–3 are documented in `## Formalization Notes`, accompanied by finite connected counterexamples on the paper's 5-vertex wheel graph (`toyGraph`) and repaired Lean statements.

## Module Structure

| Module | Sections | Summary of Formalized Content |
|:--- |:--- |:--- |
| [Papers/arxiv-2411.19560.lean](Papers/arxiv_2411_19560/) | All | Top-level umbrella re-exporting all submodules |
| [WalkCounting.lean](Papers/arxiv_2411_19560/WalkCounting.lean) | 1.1–3 | `deleteNodes`, `inGraph`, `outGraph`, `IsFirstPassageWalk`, `IsAvoidingFPW`, `cVecEdges`, `cVecNodes`, `fpwVec`, `avoidingFpwVec`, recurrences, Figures 1–2 (`toyGraph`) |
| [WalkCountingErrata.lean](Papers/arxiv_2411_19560/WalkCountingErrata.lean) | 3.1–3.2 | Exact repaired Kronecker-delta and `inGraph` edge-sum identities and `toyGraph` counterexamples |
| [KatzUpdate.lean](Papers/arxiv_2411_19560/KatzUpdate.lean) | 1.2, 4 | `katzVec`, `katzTargetVec`, resolvent convergence, Theorem 4.1, distance shifts, Corollaries 4.1–4.4, Propositions 4.1–4.2 |
| [TotalCommunicability.lean](Papers/arxiv_2411_19560/TotalCommunicability.lean) | 5 | `totalCommunicability`, Theorems 5.1–5.2, `edgeLossBoundFn` box minimization (Remark 5.1), `toyGraph` witness |
| [Algorithms.lean](Papers/arxiv_2411_19560/Algorithms.lean) | 6–7 | `algNodeRun`, `algEdgeRun`, convergence, CSR `nnz`/SpMV flop bounds (Proposition 6.1), `avgEccentricity`, conditioning bound (Proposition 7.1), `intersectionSimilarity` (`isim_p`) |

## Section-to-Declaration Mapping

- **Section 1.1–1.2 (Background & Problem Setting)**: `IsFirstPassageWalk`, `isFirstPassageWalk_closed_iff_length_eq_zero`, `adjMatrix_pow_apply_eq_card_walks` (Lemma 1.1), `isLeast_dist_adjMatrix_pow_pos`, `katzVec`, `one_sub_smul_adjMatrix_mulVec_katzVec`, `adjMatrix_deleteEdges_singleton`, `adjMatrix_deleteNodes_singleton`, `cVecEdges_eq_sub_pow_ones`, `cVecNodes_eq_sub_pow_ones` (Lemma 1.2), `cVecEdges_mulVec_eq_sub_pow` / `cVecNodes_mulVec_eq_sub_pow` (Remark 1.2), `adjSpectralRadius_deleteEdges_le` / `adjSpectralRadius_deleteNodes_le` (Remark 1.3).
- **Section 2 (Walks Through Edges)**: `cVecEdges_singleton`, `cVecEdges_singleton_apply_dist` (Proposition 2.1), `cVecEdges_eq_sum_edgeMatrix`, `cVecEdges_le_sum_singleton`, `cVecEdges_one_eq_sum_singleton`, `cVecEdges_toyGraph_pair_ne_sum` (Proposition 2.2), `cVecEdges_eq_sum_sub_sum` (Remark 2.1).
- **Section 3 (Walks Through Nodes & $\mathcal{F}$-Avoiding FPWs)**: `cVecNodes_singleton_eq`, `fpwVec_apply_of_ne`, `fpwVec_apply_self`, `cVecNodes_singleton_eq_sum_fpwVec`, `cVecNodes_singleton_apply_dist`, `cVecNodes_singleton_apply_dist_with_delta` (Proposition 3.1), `toyGraph` & `cVecNodes_toyGraph_pair_ne_sum` (Figure 1), `toyGraph_deleteNodes_edgeFinset` / `toyGraph_inGraph_edgeFinset` / `toyGraph_outGraph_edgeFinset` (Figure 2), `sum_adjMatrix_smul_edgeMatrix_eq_two_mul_inGraph`, `inGraph_adjMatrix_eq_sum_edgeMatrix`, `cVecNodes_eq_inGraph_add_sum_outGraph`, `outGraph_adjMatrix_of_inGraph_eq_bot`, `cVecNodes_eq_sum_of_inGraph_eq_bot`, `cVecNodes_one_eq_sum_singleton_of_inGraph_eq_bot`, `cVecNodes_toyGraph_indep_pair_ne_sum` (Remark 3.1), `IsAvoidingFPW` (Definition 3.1), `avoidingFpwVec`, `cVecNodes_apply_eq_sum_avoidingFpwVec` (Proposition 3.2), `avoidingFpwVec_empty` (Remark 3.2), `avoidingFpwVec_succ` (Proposition 3.3), `fpwVec_succ` (Corollary 3.1).
- **Section 4 (Updating Katz Centrality)**: `katzVec_sub_deleteEdges_eq_tsum`, `katzVec_sub_deleteNodes_eq_tsum`, `katzTargetVec_sub_deleteEdges_eq_tsum`, `katzTargetVec_sub_deleteNodes_eq_tsum` (Theorem 4.1), distance-shifted series `katzVec_sub_deleteEdges_apply_eq_tsum_dist`, `katzVec_sub_deleteNodes_apply_eq_tsum_dist`; `katzVec_sub_deleteEdges_eq_resolvent`, `katzVec_sub_deleteEdges_eq_sum_tsum` (Corollary 4.1), `katzVec_sub_deleteEdges_singleton_eq_resolvent`, `katzVec_sub_deleteEdges_singleton_apply_dist` (Corollary 4.2), `katzVec_deleteEdges_singleton_div_le`, `katzVec_deleteEdges_singleton_div_eq_of_degree_eq_one` (Proposition 4.1); `katzVec_sub_deleteNodes_apply_dist` (Corollary 4.3), `katzVec_sub_deleteNodes_singleton_apply_dist` (Corollary 4.4), `katzVec_deleteNodes_singleton_div_le` (Proposition 4.2).
- **Section 5 (Total Network Communicability)**: `totalCommunicability`, `sum_katzVec_sub_deleteNodes_singleton`, `totalCommunicability_sub_deleteNodes_singleton_le` (Theorem 5.1), `sum_katzVec_sub_deleteEdges_singleton`, `totalCommunicability_sub_deleteEdges_singleton_le` (Theorem 5.2), `edgeLossBoundFn`, `isMinOn_edgeLossBoundFn_diag_of_le`, `eq_diag_of_isMinOn_edgeLossBoundFn_of_lt`, `isMinOn_edgeLossBoundFn_corner_of_ge`, `totalCommunicability_sub_deleteEdges_le_of_minMax` (Remark 5.1).
- **Section 6 (Walk-Induced Update Algorithms)**: `katzApproxNode`, `algNodeLoop`, `algNodeRun`, `algNodeRun_eq_katzApproxNode`, `katzApproxNode_sub_katzVec_deleteNodes`, `katzApproxNode_antitone`, `tendsto_katzApproxNode`, `norm_katzApproxNode_sub_prev_div_norm` (Algorithm 1); `katzApproxEdge`, `algEdgeLoop`, `algEdgeRun`, `algEdgeRun_eq_katzApproxEdge`, `norm_algEdgeStep_le_split`, `katzApproxEdge_sub_katzVec_deleteEdges`, `katzApproxEdge_antitone`, `tendsto_katzApproxEdge` (Algorithm 2); `adjMatrix_nnz_eq_two_mul_card_edges`, `csrSpmvFlops`, `algNodeFlops_le_mul_card_edges`, `algEdgeFlops_le_mul_card_edges`, `card_mul_algNodeFlops_le`, `card_mul_algEdgeFlops_le` (Proposition 6.1).
- **Section 7 (Metrics & Stopping Criterion)**: `avgEccentricity`, `connected_diam_eq_sup_dist`, `connected_avgEccentricity_le_diam`, `stopping_criterion_l2CondNumber_bound`, `stopping_criterion_l2CondNumber_of_monotone`, `stopping_criterion_l2CondNumber_of_antitone`, `katzApproxNode_stopping_criterion_bound`, `katzApproxEdge_stopping_criterion_bound` (Proposition 7.1), `rankingPrefix`, `intersectionSimilarity` (`nonneg`, `le_one`, `self`, `symm`, `triangle`, `eq_zero_iff`, `eq_one_iff`).
