# Unified bounds for the independence number of graph powers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three statement clarifications and discrepancies identified during the Lean 4 formalization of Aida Abiad and Jiang Zhou, *"Unified bounds for the independence number of graph powers"* (`arXiv:2411.09450v1`, initial release submitted 2024-11-14; compiled source `main.tex`, where theorems, lemmas, and corollaries share a single sequential counter). The two counterexample-backed discrepancies are verified with compiling Lean counterexamples on canonical finite simple graphs and accompanied by sharp amended theorems in `namespace Papers.arxiv_2411_09450`.

---

### 1. Section 4.2, Corollary 12: $k$-Partially Walk-Regular Trace Bound at $k = 1$

#### Compiled Source Location & Statement
- **Source**: `main.tex` (`arXiv:2411.09450v1`), Section 4.2, definitions at lines 468–471 and Corollary 12 at lines 473–487.
- **Compiled claim**: For any integer $k \ge 0$, any $k$-partially walk-regular graph $G$ with adjacency matrix $A$, and any $k$-minor polynomial $f_k(x) \in \mathbb{R}_k[x]$ (minimizing $\mathrm{tr}\, f(A)$ over $f \in \mathbb{R}_k[x]$ with $f(\lambda_1) = 1$ and $f(\lambda_i) \ge 0$ for $2 \le i \le n$),
  $$\alpha_k(G) \le \mathrm{tr}\, f_k(A).$$
  In the proof (line 481), it is stated that *"Let $\lambda_1 \ge \cdots \ge \lambda_n$ be the adjacency eigenvalues of $G$, then $A$ has constant row sum $\lambda_1$"*.

#### Note
For any simple undirected graph $G$, $(A^0)_{uu} = 1$ and $(A^1)_{uu} = 0$ for every vertex $u \in V(G)$. Consequently, **every** simple graph is $1$-partially walk-regular (as well as $0$-partially walk-regular), without needing to be regular.

When $k = 1$ and $G$ is not regular, $A$ does not have constant row sum $\lambda_1$, and the trace inequality can fail:
- Let $G = K_{1,4}$ be the $5$-vertex star graph (`starFive : SimpleGraph (Fin 5)`). It is connected and $1$-partially walk-regular, with adjacency eigenvalues $2, 0, 0, 0, -2$.
- Any polynomial $g(x) = c_0 + c_1 x \in \mathbb{R}_1[x]$ satisfying $g(2) = 1$ and $g(-2) \ge 0$ has $c_0 + 2 c_1 = 1$ and $c_0 - 2 c_1 \ge 0$, so $c_0 \ge \frac{1}{2}$ and $\mathrm{tr}\, g(A) = 5 c_0 \ge \frac{5}{2}$, with unique minimizer $f_1(x) = \frac{1}{4} x + \frac{1}{2}$.
- Thus $f_1$ is the unique $1$-minor polynomial of $K_{1,4}$ and $\mathrm{tr}\, f_1(A) = \frac{5}{2}$, whereas the $4$ leaves form an independent set, so
  $$\alpha_1(K_{1,4}) = 4 > \frac{5}{2} = \mathrm{tr}\, f_1(A).$$

#### Lean Counterexample & Sharp Amended Theorems
In [`Consequences.lean`](Papers/arxiv_2411_09450/Consequences.lean):
- **Counterexample at $k = 1$**: `Papers.arxiv_2411_09450.not_kMinorPoly_bound_at_one_starFive` proves that `starFive` ($K_{1,4}$) is connected and $1$-partially walk-regular, `f = (1 / 4) * X + 1 / 2` satisfies `IsKMinorPoly starFive 1 f` with `(Polynomial.aeval (starFive.adjMatrix ℝ) f).trace = 5 / 2`, and `starFive.distIndepNum 1 = 4`.
- **Amended Corollary 12 for $k \ge 2$**: `Papers.arxiv_2411_09450.distIndepNum_le_trace_kMinorPoly_of_two_le` proves $\alpha_k(G) \le \mathrm{tr}\, f_k(A)$ whenever `2 ≤ k` and `IsPartiallyWalkRegular G k` (since $(A^2)_{uu} = \deg_G(u)$ then forces $G$ to be regular, so $A$ has constant row sum $d = \lambda_1$).
- **Amended Corollary 12 at $k = 0$**: `Papers.arxiv_2411_09450.distIndepNum_le_trace_kMinorPoly_zero` proves $\alpha_0(G) \le \mathrm{tr}\, f_0(A)$ for every nonempty finite graph (since $f_0 = 1$ gives $\mathrm{tr}\, f_0(A) = |V| \ge \alpha_0(G)$).
- **Amended Corollary 12 for regular graphs ($k \le 2$)**: `Papers.arxiv_2411_09450.distIndepNum_le_trace_kMinorPoly_of_isRegular` proves $\alpha_k(G) \le \mathrm{tr}\, f_k(A)$ for every $d$-regular graph when `k ≤ 2` (since every $d$-regular graph is $2$-partially walk-regular).
- **Sharpness of the $k \le 2$ threshold under regularity alone**: `Papers.arxiv_2411_09450.not_kMinorPoly_bound_of_isRegular_at_three` constructs a $3$-regular graph on `Fin 12` (`counterRegGraph`, which is not $3$-partially walk-regular) with $\alpha_3(G) \ge 2$ while every $3$-minor polynomial satisfies $\mathrm{tr}\, f_3(A) \le \frac{29}{15} < 2$.

---

### 2. Section 4.2, Theorem 13: Implicit $k \ge 1$ Hypothesis in the Laplacian Power Bound

#### Compiled Source Location & Statement
- **Source**: `main.tex` (`arXiv:2411.09450v1`), Section 4.2, Theorem 13.
- **Compiled claim**: Let $G$ be an $n$-vertex graph with largest Laplacian eigenvalue $\mu > 0$. For any $k$-independent set $S$ of $G$,
  $$|S| \le \frac{n(\mu^k - d_k(S))}{\mu^k},$$
  where $d_k(S) = |S|^{-1}\sum_{u \in S} (L^k)_{uu}$.

#### Note
The proof uses $(\mu^k I - L^k) e = \mu^k e$, which relies on $L^k e = 0$ and therefore requires $k \ge 1$. At $k = 0$, $L^0 = I$ satisfies $L^0 e = e \neq 0$, giving $\mu^0 I - L^0 = 0$ and $d_0(S) = 1 = \mu^0$, so the right-hand side evaluates to $\frac{n(1 - 1)}{1} = 0$, which fails for every nonempty $0$-independent set $S$.

#### Lean Formalization
In [`Consequences.lean`](Papers/arxiv_2411_09450/Consequences.lean), `Papers.arxiv_2411_09450.card_le_laplacian_pow_bound` makes this assumption explicit via the hypothesis `hk : 1 ≤ k`.

---

### 3. Section 5, Theorem 17: Missing Diameter Hypothesis in Fiol's (1997) $k$-Alternating Polynomial Bound

#### Compiled Source Location & Statement
- **Source**: `main.tex` (`arXiv:2411.09450v1`), Section 5, Theorem 17 (lines 614–618), quoting Fiol (1997).
- **Compiled claim**: *"If $G$ is a regular graph with adjacency eigenvalues $\lambda_1 \ge \cdots \ge \lambda_n$, then
  $$\alpha_k(G) \le \frac{2n}{P_k(\lambda_1)},$$
  where $P_k$ is the $k$-alternating polynomial of $G$."*

#### Note
In Fiol (1997), Theorem 3.2 includes the diameter condition $k < \mathrm{diam}(G)$ (equivalently, $\exists u \neq v,\, k < \mathrm{edist}_G(u, v)$, i.e., $\alpha_k(G) \ge 2$; this also ensures $G$ has at least $k + 1$ distinct eigenvalues, so for connected regular graphs $G$ has at least $k + 1$ distinct non-principal eigenvalues and the linear program defining $P_k$ is bounded).

When $\mathrm{diam}(G) \le k$, we have $\alpha_k(G) = 1$, whereas $\frac{2n}{P_k(\lambda_1)}$ can be strictly less than $1$:
- Let $G = (C_6 \sqcup C_3)^c$ (`cycleSixSumCycleThreeᶜ : SimpleGraph (Fin 9)`), the complement of the disjoint union of a $6$-cycle and a $3$-cycle.
- $G$ is a connected $6$-regular graph on $n = 9$ vertices of diameter $2$, so $\alpha_2(G) = 1$.
- Its adjacency spectrum is $\{6, 1, 0^{(4)}, (-2)^{(2)}, -3\}$, which has $4 \ge 2 + 1$ distinct non-principal eigenvalues $\{1, 0, -2, -3\}$.
- The unique $2$-alternating polynomial of $G$ is $P_2(x) = \frac{2}{3}x^2 + \frac{4}{3}x - 1$ (satisfying $P_2(1) = 1$, $P_2(0) = -1$, $|P_2(-2)| = 1$, $P_2(-3) = 1$), with $P_2(\lambda_1) = P_2(6) = 31 > 0$.
- Thus
  $$\frac{2n}{P_2(\lambda_1)} = \frac{18}{31} < 1 = \alpha_2(G).$$
(Additionally, when $G$ has fewer than $k + 1$ distinct non-principal eigenvalues, such as $K_n$ for $k \ge 1$, the defining program for $P_k$ is unbounded above and no finite $k$-alternating polynomial exists.)

#### Lean Counterexample & Sharp Amended Theorems
In [`ConcludingRemarks.lean`](Papers/arxiv_2411_09450/ConcludingRemarks.lean):
- **Counterexample without $k < \mathrm{diam}(G)$**: `Papers.arxiv_2411_09450.cycleSixSumCycleThree_compl_witness` and `Papers.arxiv_2411_09450.not_fiol_alternatingPoly_without_diam` verify that `cycleSixSumCycleThreeᶜ : SimpleGraph (Fin 9)` is connected and $6$-regular of diameter $2$ with $2$-alternating polynomial $P_2(x) = \frac{2}{3}x^2 + \frac{4}{3}x - 1$, `P_2.eval 6 = 31`, `cycleSixSumCycleThreeᶜ.distIndepNum 2 = 1`, and `18 / 31 < 1`.
- **Existence of $P_k$**: `Papers.arxiv_2411_09450.exists_isKAlternatingPoly` proves existence of a $k$-alternating polynomial `P_k` with `1 ≤ P_k.eval (d : ℝ)` whenever a regular graph `G` has at least `k + 1` distinct non-principal eigenvalues.
- **Amended Theorem 17**: `Papers.arxiv_2411_09450.fiol_alternatingPoly_bound` adds the explicit diameter hypothesis `hdiam : ∃ u v : V, u ≠ v ∧ (k : ℕ∞) < G.edist u v` and proves both the sharp bound `(G.distIndepNum k : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (P_k.eval (d : ℝ) + 1)` and `(G.distIndepNum k : ℝ) ≤ 2 * (Fintype.card V : ℝ) / P_k.eval (d : ℝ)`.

## Source & Attribution

- **Title**: *Unified bounds for the independence number of graph powers*
- **Author(s)**: Aida Abiad, Jiang Zhou
- **Copyright**: Copyright © 2024 Aida Abiad, Jiang Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09450 (`arXiv:2411.09450`, initial release `v1`, submitted 2024-11-14); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Aida Abiad and Jiang Zhou, *"Unified bounds for the independence number of graph powers"* (`arXiv:2411.09450`), placed under `namespace Papers.arxiv_2411_09450` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, lemmas, theorems, corollaries, and remarks across Sections 2–5 of `main.tex` are formalized on canonical finite simple graph (`SimpleGraph`), distance-power (`SimpleGraph.graphPower`), matrix/group-inverse, eigenvalue, Shannon capacity, and Lovász/Schrijver theta (`lovaszTheta`, `schrijverTheta`) carriers. Three statement clarifications and discrepancies in `arXiv:2411.09450v1`—Corollary 12 in Section 4.2 (at $k = 1$ without regularity), Theorem 13 in Section 4.2 (the implicit $k \ge 1$ hypothesis in the Laplacian power bound), and Theorem 17 in Section 5 (Fiol's 1997 $k$-alternating polynomial theorem, missing the diameter hypothesis $k < \mathrm{diam}(G)$)—are documented in `## Formalization Notes`, accompanied by compiling Lean counterexamples and sharp amended theorems where applicable.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2411_09450.*`) |
|:--- |:--- |:--- |
| Package umbrella | [`Papers/arxiv_2411_09450.lean`](Papers/arxiv_2411_09450/) | Re-exports `Preliminaries`, `UnifiedFramework`, `Consequences`, `ConcludingRemarks` |
| **Section 2**: Group inverse eigenvectors (Lemma 1) | [`Preliminaries.lean`](Papers/arxiv_2411_09450/Preliminaries.lean) | `drazinInverse_mulVec_of_mulVec_eq_smul` |
| **Section 2**: $\mathcal{M}(G)$ & independence bounds (Lemma 2) | [`Preliminaries.lean`](Papers/arxiv_2411_09450/Preliminaries.lean) | `matrixVectorPairSet`, `sum_sq_card_le_of_mem_matrixVectorPairSet`, `indepNum_le_of_mem_matrixVectorPairSet` |
| **Section 2**: $\mathcal{A}_{\mathbb{F}}(G)$ & Haemers's rank bound (Lemma 3) | [`Preliminaries.lean`](Papers/arxiv_2411_09450/Preliminaries.lean) | `adjSupportMatrixSet`, `indepNum_le_shannonCapacity_and_le_rank_of_mem_adjSupportMatrixSet` |
| **Section 2**: Lovász $\vartheta(G)$ & Schrijver sandwich (Lemma 4) | [`Preliminaries.lean`](Papers/arxiv_2411_09450/Preliminaries.lean) | `lovaszThetaOrtho`, `lovaszThetaOrtho_eq_lovaszTheta`, `indepNum_le_schrijverTheta_and_le_lovaszTheta`, `completeGraph_fin_two_witnesses` |
| **Section 3**: $k$-distance colorings | [`UnifiedFramework.lean`](Papers/arxiv_2411_09450/UnifiedFramework.lean) | `IsDistColoring`, `isDistColoring_iff_nonempty_coloring` |
| **Section 3**: $\mathcal{M}_k(G)$ & unified bounds (Theorem 5) | [`UnifiedFramework.lean`](Papers/arxiv_2411_09450/UnifiedFramework.lean) | `distMatrixVectorPairSet`, `distMatrixVectorPairSet_eq_matrixVectorPairSet_graphPower`, `sum_sq_card_le_of_mem_distMatrixVectorPairSet`, `distIndepNum_le_of_mem_distMatrixVectorPairSet`, `sum_sq_card_coloring_le_of_mem_distMatrixVectorPairSet` |
| **Section 3**: $\mathcal{S}(G)$ & eigenvector bound (Theorem 6) | [`UnifiedFramework.lean`](Papers/arxiv_2411_09450/UnifiedFramework.lean) | `symmAdjSupportMatrixSet`, `aeval_eq_zero_of_mem_symmAdjSupportMatrixSet`, `aeval_mulVec_eq_eval_smul`, `distIndepNum_le_of_mem_symmAdjSupportMatrixSet` |
| **Section 3**: Theta bounds (Theorem 7) | [`UnifiedFramework.lean`](Papers/arxiv_2411_09450/UnifiedFramework.lean) | `dotProduct_ones_div_trace_le_lovaszTheta_compl_graphPower`, `dotProduct_ones_div_trace_le_schrijverTheta_compl_graphPower` |
| **Section 3**: Constant row-sum polynomial bounds (Theorem 8) | [`UnifiedFramework.lean`](Papers/arxiv_2411_09450/UnifiedFramework.lean) | `distIndepNum_le_of_rowSum_aeval`, `card_mul_eval_div_trace_le_lovaszTheta_compl_graphPower`, `distIndepNum_le_and_card_mul_div_trace_le_of_rowSum` |
| **Section 3**: Walk counts $w_k(G), c_k(G)$ & Corollary 9 | [`UnifiedFramework.lean`](Papers/arxiv_2411_09450/UnifiedFramework.lean) | `walkCount`, `closedWalkCount`, `walkCount_eq_dotProduct_ones_adjMatrix_pow`, `closedWalkCount_eq_trace_adjMatrix_pow`, `walkCount_div_closedWalkCount_le_schrijverTheta`, `pathGraph_four_witnesses` |
| **Section 4.1**: Principal eigenvector bound (Corollary 10) & SDP equivalence | [`Consequences.lean`](Papers/arxiv_2411_09450/Consequences.lean) | `distIndepNum_le_of_connected_spectralRadius`, `sdpRatioSet`, `sdpPrimalSet`, `sInf_sdpRatioSet_eq_inv_sSup_sdpPrimalSet` |
| **Section 4.2**: Ratio-type eigenvalue bound (Corollary 11) | [`Consequences.lean`](Papers/arxiv_2411_09450/Consequences.lean) | `eigenvalues₀_zero_eq_degree_of_isRegularOfDegree`, `aeval_posSemidef_of_forall_eigenvalues_nonneg`, `distIndepNum_le_ratio_type_bound` |
| **Section 4.2**: $k$-partially walk-regular graphs & Corollary 12 (repaired + counterexamples) | [`Consequences.lean`](Papers/arxiv_2411_09450/Consequences.lean) | `IsPartiallyWalkRegular`, `kMinorPolySet`, `IsKMinorPoly`, `exists_isKMinorPoly`, `distIndepNum_le_trace_kMinorPoly_of_isPartiallyWalkRegular_of_isRegular`, `distIndepNum_le_trace_kMinorPoly_of_isRegular`, `distIndepNum_le_trace_kMinorPoly_of_two_le`, `distIndepNum_le_trace_kMinorPoly_zero`, `not_kMinorPoly_bound_at_one_starFive`, `not_kMinorPoly_bound_of_isRegular_at_three` |
| **Section 4.2**: Laplacian power & independent-set bounds (Theorem 13, Corollary 14) | [`Consequences.lean`](Papers/arxiv_2411_09450/Consequences.lean) | `avgLaplacianPowDiag`, `card_le_laplacian_pow_bound`, `card_le_laplacian_bound_of_isIndepSet` |
| **Section 4.3**: Distance-$k$ coloring bound for regular graphs (Theorem 15) | [`Consequences.lean`](Papers/arxiv_2411_09450/Consequences.lean) | `sum_sq_card_coloring_le_trace_of_isRegular` |
| **Section 4.4**: Minimum rank-type bound on $\alpha_k(G)$ and $\Theta(G^k)$ (Theorem 16) | [`Consequences.lean`](Papers/arxiv_2411_09450/Consequences.lean) | `distIndepNum_le_shannonCapacity_graphPower_and_le_rank_aeval` |
| **Section 5**: Distance-$k$ chromatic number $\chi_k(G)$ & index $\chi_k'(G)$ | [`ConcludingRemarks.lean`](Papers/arxiv_2411_09450/ConcludingRemarks.lean) | `distChromaticNum`, `card_le_distIndepNum_mul_distChromaticNum`, `card_div_distIndepNum_le_distChromaticNum`, `distChromaticIndex`, `distChromaticIndex_eq_distChromaticNum_lineGraph`, `distChromaticIndex_eq_chromaticNum_lineGraph_pow` |
| **Section 5**: Zhou's (2024) min-max formula for $\vartheta(G^k)$ & $\Theta(G^k)$ bounds | [`ConcludingRemarks.lean`](Papers/arxiv_2411_09450/ConcludingRemarks.lean) | `lovaszTheta_graphPower_le_of_mem_distMatrixVectorPairSet`, `exists_mem_distMatrixVectorPairSet_eq_lovaszTheta_graphPower`, `lovaszTheta_graphPower_eq_sInf_distMatrixVectorPairSet`, `shannonCapacity_and_lovaszTheta_graphPower_le_of_mem_distMatrixVectorPairSet` |
| **Section 5**: Fiol's (1997) $k$-alternating polynomial theorem (Theorem 17, repaired + counterexample) | [`ConcludingRemarks.lean`](Papers/arxiv_2411_09450/ConcludingRemarks.lean) | `IsKAlternatingPoly`, `exists_isKAlternatingPoly`, `fiol_alternatingPoly_bound`, `cycleSixSumCycleThree`, `cycleSixSumCycleThree_compl_witness`, `not_fiol_alternatingPoly_without_diam` |

## Building & Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_2411_09450
```
