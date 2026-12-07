# Positive Codegree Andrásfai–Erdős–Sós Theorem for the Generalized Triangle

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Xizhi Liu, Sijie Ren, and Jian Wang, *"Positive codegree Andrásfai–Erdős–Sós theorem for the generalized triangle"* (`arXiv:2411.07090v2`).

## Source & Attribution

- **Title**: *Positive codegree Andrásfai–Erdős–Sós theorem for the generalized triangle*
- **Author(s)**: Xizhi Liu, Sijie Ren, Jian Wang
- **Copyright**: Copyright © 2024 Xizhi Liu, Sijie Ren, Jian Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07090 (`arXiv:2411.07090v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `ExtremalGraphTheory.UniformHypergraph.F5MinDegreeThresholdHypothesis` (`PaperLib.Combinatorics.ExtremalGraphTheory.TriangleDegreeThreshold`) — formalizes Theorem 1.1 from the unrefereed preprint X. Liu, S. Ren, and J. Wang, `arXiv:2410.20832` (2024), passed as an explicit `Prop` hypothesis to `Papers.arxiv_2411_07090.aes_f5_minDegree` and `Papers.arxiv_2411_07090.aes_f5_minDegree_real`.

## Mathematical Scope

This formalization covers all definitions, preliminaries, main theorems, remarks, and corollaries of `arXiv:2411.07090v2` (with Theorem 1.1 restated conditionally on `F5MinDegreeThresholdHypothesis` for the unrefereed preprint `arXiv:2410.20832` and Theorem 3.2 refuted as printed and proved under the sharp corrected vertex threshold; see [Formalization Notes](#formalization-notes)), built on `TauCeti.UniformHypergraph` and reusable positive-codegree leaf modules in `PaperLib.Combinatorics.Hypergraph.PositiveCodegree.{Basic,Families,CliqueExpansion}` and `PaperLib.Combinatorics.ExtremalGraphTheory.TriangleDegreeThreshold`. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Main Results, Remarks, and Corollaries)**:
  - **Theorem 1.2**: For every $r \ge 3$ and every finite $r$-uniform hypergraph $\mathcal{H}$ on $n \ge \frac{(r-1)(2r+1)}{2}$ vertices, if $\mathcal{H}$ is $T_r$-free and $\delta_{r-1}^+(\mathcal{H}) > \frac{2n}{2r+1}$, then $\mathcal{H}$ is $r$-partite (`Papers.arxiv_2411_07090.isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt` and `isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt_real`). Proved unconditionally in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  - **First Remark (Small-$n$ optimality)**: For $r \ge 3$ and $r + 1 \le n < \frac{(r-1)(2r+1)}{2}$, explicit $T_r$-free non-$r$-partite constructions ($K_{2r-2}^{(r)} \sqcup \overline{K_{n-(2r-2)}}$ for $n \ge 2r - 2$ and $K_n^{(r)}$ for $n < 2r - 2$) satisfy $\delta_{r-1}^+(\mathcal{H}) > \frac{2n}{2r+1}$ (`remark_small_n_clique_plus_isolated` and `remark_small_n_sharpness`).
  - **Second Remark ($5$-Wheel blowup optimality)**: For $r \ge 3$ and $m \ge 1$, the balanced blowup $W_5^r[2m, \ldots, 2m, m, \ldots, m]$ on $n = (2r + 1)m$ vertices is $T_r$-free, non-$r$-partite, and achieves $\delta_{r-1}^+(\mathcal{H}) = 2m = \frac{2n}{2r+1}$ (`remark_wheelFiveBlowup_sharpness`).
  - **Third Remark (Hou et al. question)**: For $r = 3$, every $3$-graph whose $2$-shadow $\partial\mathcal{H}$ is $K_4$-free is $F_5$-free, and hence is $3$-partite whenever $n \ge 7$ and $\delta_2^+(\mathcal{H}) > \frac{2n}{7}$, without requiring saturation (`not_embeds_generalizedTriangle_of_cliqueFree_shadowGraph`, `isTripartite3_of_cliqueFree_shadowGraph_of_minPosCodegree_gt`, `isTripartite3_of_cliqueFree_shadowGraph_of_minPosCodegree_gt_real`).
  - **Corollary 1.3**: For $r \ge 3$ and $n \ge \frac{(r-1)(2r+1)}{2}$, the positive codegree Turán number satisfies $\mathrm{co}^+\mathrm{ex}(n, T_r) = \lfloor n / r \rfloor$ (`singlePosCodegreeTuranNumber_genTriangle` and `posCodegreeTuranNumber_genTriangle`).
  - **Theorem 1.1 (cited unrefereed preprint)**: The $3$-uniform minimum-degree Andrásfai–Erdős–Sós statement for $F_5$ ($n \ge 5000$, $\delta(\mathcal{H}) > 4n^2/45$, Liu–Ren–Wang `arXiv:2410.20832`) is restated under standard Lean axioms conditioned explicitly on the named hypothesis `ExtremalGraphTheory.UniformHypergraph.F5MinDegreeThresholdHypothesis` (`aes_f5_minDegree` and `aes_f5_minDegree_real`), paired with the large-order joint non-vacuity witness `aes_f5_minDegree_joint_nonvacuity` and sharpness constructions in `TriangleDegreeThreshold`. All other results in this formalization are unconditional and do not depend on Theorem 1.1.
- **Section 2 (Preliminaries and $\Sigma_r$-Freeness)**:
  - Vertex neighborhoods $N_{\mathcal{H}}(v)$, the shadow-codegree union identity $\bigcup_{v \in e \in \partial\mathcal{H}} N_{\mathcal{H}}(e) = N_{\mathcal{H}}(v)$ (Eq. (1) in Section 2, immediately preceding Proposition 2.1), independent vertex sets, **Proposition 2.1**, and **Lemma 2.2** (including Eq. (2)).
- **Section 3 (Clique Expansions and Erratum Resolution)**:
  - Iterated shadows $\partial_i\mathcal{H}$, $i$-set links $L_{\mathcal{H}}(S)$, minimum positive $i$-degrees $\delta_i^+(\mathcal{H})$, and clique expansions $H_{\ell+1}^r$.
  - **Fact 3.1** and its sharp greedy shadow-clique converse (`embeds_cliqueExpansion_of_shadowClique`, `embeds_cliqueExpansion_self_of_shadowClique`), together with tightness of the converse codegree threshold on $K_M^{(r)}$ (`not_embeds_cliqueExpansion_complete_pred`).
  - **Printed Theorem 3.2**: Refuted as printed by an explicit family of counterexamples `expansionCounterexample r` ($K_M^{(r)} \sqcup \overline{K_{n - M}}$, proved in `disproof_printed_thm_3_2` and `disproof_printed_thm_3_2_r3`), and proved under the sharp corrected vertex threshold $n \ge \frac{(2r+1)(1 + (r-2)\binom{r+1}{2})}{2}$ (`repaired_thm_3_2`, `repaired_thm_3_2_real`). See [Formalization Notes](#formalization-notes).

## Module & Statement Correspondence

| Source Reference | Description | Lean Declaration(s) |
| --- | --- | --- |
| Defs (Sec. 1) | Shadow $\partial\mathcal{H}$, $N_{\mathcal{H}}(e)$, $\delta_{r-1}^+(\mathcal{H})$, $\mathrm{co}^+\mathrm{ex}$ | `TauCeti.UniformHypergraph.coNeighborhood`, `Papers.arxiv_2411_07090.{minPosCodegree, posCodegreeTuranNumber, singlePosCodegreeTuranNumber}` |
| Def. $T_r$ (Sec. 1) | $r$-uniform generalized triangle $T_r$ | `TauCeti.UniformHypergraph.genTriangle` |
| Theorem 1.1 | Minimum-degree AES theorem for $F_5$ ($n \ge 5000$, conditional on `F5MinDegreeThresholdHypothesis`) | `Papers.arxiv_2411_07090.aes_f5_minDegree`, `aes_f5_minDegree_real` |
| Theorem 1.2 | Positive codegree AES theorem for $T_r$ ($r \ge 3$) | `Papers.arxiv_2411_07090.isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt`, `..._real` |
| Remark 1 (Sec. 1) | Small-$n$ tightness ($r + 1 \le n < \frac{(r-1)(2r+1)}{2}$) | `Papers.arxiv_2411_07090.smallOrderCounterexample`, `remark_small_n_clique_plus_isolated`, `remark_small_n_sharpness` |
| Remark 2 & Fig. 1 | $5$-wheel $W_5^r$ blowup tightness ($\delta_{r-1}^+ = \frac{2n}{2r+1}$) | `TauCeti.UniformHypergraph.{wheelFiveHypergraph, wheelFiveHypergraphBlowup}`, `Papers.arxiv_2411_07090.remark_wheelFiveBlowup_sharpness` |
| Remark 3 (Sec. 1) | $K_4 \not\subseteq \partial\mathcal{H}$ ($r=3$) without saturation | `Papers.arxiv_2411_07090.not_embeds_generalizedTriangle_of_cliqueFree_shadowGraph`, `isTripartite3_of_cliqueFree_shadowGraph_of_minPosCodegree_gt`, `..._real` |
| Corollary 1.3 | $\mathrm{co}^+\mathrm{ex}(n, T_r) = \lfloor n / r \rfloor$ | `Papers.arxiv_2411_07090.singlePosCodegreeTuranNumber_genTriangle`, `posCodegreeTuranNumber_genTriangle` |
| Eq. (1) (Sec. 2) | $\bigcup_{v \in e \in \partial\mathcal{H}} N_{\mathcal{H}}(e) = N_{\mathcal{H}}(v)$ | `Papers.arxiv_2411_07090.vertexNeighborhood`, `biUnion_coNeighborhood_eq_vertexNeighborhood` |
| Proposition 2.1 | $T_r$-free and $\delta_{r-1}^+(\mathcal{H}) \ge r \implies \Sigma_r$-free | `Papers.arxiv_2411_07090.isFree_sigmaFamily_of_not_embeds_genTriangle` |
| Lemma 2.2 | $N_{\mathcal{H}}(e \setminus \{u_i\})$ disjoint from $N_{\mathcal{H}}(u_i)$ & independent | `Papers.arxiv_2411_07090.disjoint_coNeighborhood_erase_vertexNeighborhood`, `pairwiseDisjoint_coNeighborhood_erase`, `isIndepSet_coNeighborhood_erase` |
| Defs (Sec. 3) | Iterated shadow $\partial_i\mathcal{H}$, $L_{\mathcal{H}}(S)$, $\delta_i^+(\mathcal{H})$, $H_{\ell+1}^r$ | `TauCeti.UniformHypergraph.{iterShadow, link, minPosDegree, shadowGraph, cliqueExpansion}` |
| Fact 3.1 | Shadow-clique criterion & sharp converse for $H_{\ell+1}^r$ | `Papers.arxiv_2411_07090.fact_3_1_expansion_codegree`, `embeds_cliqueExpansion_of_shadowClique`, `not_embeds_cliqueExpansion_complete_pred` |
| Theorem 3.2 | Counterexample & sharp repair for $H_{r+1}^r$ | `Papers.arxiv_2411_07090.disproof_printed_thm_3_2`, `repaired_thm_3_2`, `repaired_thm_3_2_real` |
| Non-vacuity checks | Joint satisfiability on balanced $K_{m,\ldots,m}^{(3)}$ and $K_{m,\ldots,m}^{(r)}$ | `Papers.arxiv_2411_07090.aes_f5_minDegree_joint_nonvacuity`, `theorem_1_2_joint_nonvacuity`, `repaired_thm_3_2_joint_nonvacuity` |

## Formalization Notes

### 1. Vertex-Count Threshold in Printed Theorem 3.2

- **Compiled Source Location**: `CodegreeAES-F5.tex`, Section 3, Theorem 3.2 (lines 463–465) and Fact 3.1 (lines 456–459), in `arXiv:2411.07090v2` (2024-11-11).

### Statement Discrepancy

Printed Theorem 3.2 states:
> For $n \ge (2r+1)(r-2)\binom{\ell}{2}/2$, every $n$-vertex $H_{r+1}^r$-free $r$-graph $\mathcal{H}$ with $\delta_{r-1}^+(\mathcal{H}) > \frac{2n}{2r+1}$ is $r$-partite.

1. **Unbound parameter and insufficient vertex threshold in Theorem 3.2**:
   The parameter $\ell$ in $(2r+1)(r-2)\binom{\ell}{2}/2$ is not bound in the theorem statement (the intended specialization for $H_{r+1}^r$ is $\ell = r$). Even when $\ell = r$ — and indeed even if $\ell$ is replaced by $r + 1$ — the printed lower bound on $n$ is strictly too small for every $r \ge 3$.
   Specifically, let
   $$M(r) = r + (r-2)\binom{r+1}{2} = |V(H_{r+1}^r)| - 1, \qquad n(r) = \left\lfloor \frac{(2r+1)\left(1 + (r-2)\binom{r+1}{2}\right) - 1}{2} \right\rfloor,$$
   and consider the $n(r)$-vertex $r$-uniform hypergraph $\mathcal{H}(r) = K_{M(r)}^{(r)} \sqcup \overline{K_{n(r) - M(r)}}$ consisting of a complete $r$-graph on $M(r)$ vertices together with $n(r) - M(r)$ isolated vertices. For every $r \ge 3$:
   - $2n(r) \ge (2r+1)(r-2)\binom{r+1}{2} \ge (2r+1)(r-2)\binom{r}{2}$, so $\mathcal{H}(r)$ satisfies the printed vertex threshold under both $\ell = r$ and $\ell = r + 1$;
   - $\mathcal{H}(r)$ is $H_{r+1}^r$-free, because every hyperedge of $\mathcal{H}(r)$ is contained in a vertex set of size $M(r) < (r+1) + (r-2)\binom{r+1}{2} = |V(H_{r+1}^r)|$;
   - $\delta_{r-1}^+(\mathcal{H}(r)) = M(r) - (r - 1) = 1 + (r-2)\binom{r+1}{2} > \frac{2n(r)}{2r+1}$ by definition of $n(r)$;
   - $\mathcal{H}(r)$ is not $r$-partite, since it contains $K_{M(r)}^{(r)}$ and $M(r) = r + (r-2)\binom{r+1}{2} > r$.

   In particular, for $r = 3$, the printed vertex threshold gives $n \ge \frac{7 \cdot 1 \cdot \binom{3}{2}}{2} = 10.5$ (and $21$ with $\binom{4}{2}$), whereas $\mathcal{H}(3) = K_9^{(3)} \sqcup \overline{K_{15}}$ on $n = 24$ vertices is $H_4^3$-free with $\delta_2^+(\mathcal{H}(3)) = 7 > \frac{48}{7}$ and is not $3$-partite.

2. **Converse threshold in Fact 3.1**:
   In Fact 3.1, the stated forward implication ($K_{\ell+1} \not\subseteq \partial_{r-2}\mathcal{H} \implies \mathcal{H}$ is $H_{\ell+1}^r$-free) holds without any minimum positive codegree assumption (`Papers.arxiv_2411_07090.fact_3_1_expansion_codegree`). However, the converse direction used to deduce Theorem 3.2 from Theorem 1.2 — expanding an $(r+1)$-clique in $\partial_{r-2}\mathcal{H}$ into a copy of $H_{r+1}^r$ in $\mathcal{H}$ — requires avoiding the other $(r+1) - 2 = r - 1$ core vertices as well as the $(r-2)\left(\binom{r+1}{2} - 1\right)$ subdivision vertices already chosen when embedding the final edge, which requires
   $$\delta_{r-1}^+(\mathcal{H}) > (r - 1) + (r - 2)\left(\binom{r+1}{2} - 1\right) = 1 + (r - 2)\binom{r+1}{2}$$
   rather than $(r - 2)\binom{r}{2}$. For general $\ell \ge r \ge 3$, the sharp greedy threshold $(\ell - 1) + (r - 2)\left(\binom{\ell+1}{2} - 1\right)$ is attained by $K_M^{(r)}$ with $M = (\ell + 1) + (r - 2)\binom{\ell+1}{2} - 1$.

### Formalized Counterexamples and Sharp Repair

All counterexamples, tightness bounds, and the sharp repaired theorem below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Universal Counterexample (`r ≥ 3`)**: `Papers.arxiv_2411_07090.expansionCounterexample`, `Papers.arxiv_2411_07090.disproof_printed_thm_3_2`, and the explicit `r = 3, n = 24` witness `Papers.arxiv_2411_07090.disproof_printed_thm_3_2_r3` in [ExpansionsAndErrata.lean](Papers/arxiv_2411_07090/ExpansionsAndErrata.lean).
- **Tightness of the Greedy Shadow-Clique Expansion Threshold**: `Papers.arxiv_2411_07090.not_embeds_cliqueExpansion_complete_pred` in [ExpansionsAndErrata.lean](Papers/arxiv_2411_07090/ExpansionsAndErrata.lean).
- **Sharp Repaired Statement**: Replacing the vertex threshold by
  $$n \ge \frac{(2r+1)\left(1 + (r-2)\binom{r+1}{2}\right)}{2}$$
  makes $\delta_{r-1}^+(\mathcal{H}) > \frac{2n}{2r+1}$ imply $\delta_{r-1}^+(\mathcal{H}) > 1 + (r-2)\binom{r+1}{2}$, which suffices to embed $H_{r+1}^r$ whenever $T_r \subseteq \mathcal{H}$ and yields the sharp Andrásfai–Erdős–Sós theorem for $H_{r+1}^r$ (`Papers.arxiv_2411_07090.repaired_thm_3_2`, `Papers.arxiv_2411_07090.repaired_thm_3_2_real`, and `Papers.arxiv_2411_07090.repaired_thm_3_2_joint_nonvacuity`).
