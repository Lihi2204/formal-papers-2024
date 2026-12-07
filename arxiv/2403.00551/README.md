# Inferences for Random Graphs Evolved by Clustering Attachment (`arXiv:2403.00551v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Natalia Markovich, Maksim Ryzhov, and Marijus Vaičiulis, *"Inferences for Random Graphs Evolved by Clustering Attachment"* (`arXiv:2403.00551v1`, submitted March 1, 2024).

## Formalization Notes

The notes below record three minor algebraic and boundary discrepancies found while formalizing the compiled source of Markovich, Ryzhov, and Vaičiulis, *"Inferences for Random Graphs Evolved by Clustering Attachment"* (`arXiv:2403.00551v1`), together with compiling Lean counterexamples on graphs satisfying all standing assumptions of the paper and the repaired formal statements.

### 1. Omitted Factor $\frac{1}{3}$ on the New-Node Term in Appendix A.6

- **Source location**: `appendix.tex`, Appendix A.6 (*Proof of Corollary 3.2*), lines 332 and 337 (`arXiv:2403.00551v1`).
- **Note**: From Eq. (21) ($\Delta_t = \frac{1}{3} \sum_{i \in V_t} \Delta_{i,t}$), the total triangle count at step $t + 1$ satisfies
  $$\Delta_{t+1} = \frac{1}{3} \sum_{i \in V_{t+1}} \Delta_{i,t+1} = \frac{1}{3} \sum_{i \in V_t} \Delta_{i,t+1} + \frac{1}{3} \Delta_{\|V_0\|+t+1, t+1}.$$
  Line 332 omits the factor $\frac{1}{3}$ in front of the newly appended vertex term, writing
  $$E(\Delta_{t+1} \mid \mathcal{F}_t) = \frac{1}{3} \sum_{i \in V_t} E(\Delta_{i,t+1} \mid \mathcal{F}_t) + E(\Delta_{\|V_0\|+t+1, t+1} \mid \mathcal{F}_t),$$
  and carries the unscaled term into line 337. (Because $\frac{2}{3} E(\Delta_{\|V_0\|+t+1, t+1} \mid \mathcal{F}_t) \ge 0$, the lower bound $\ge \Delta_t$ and Corollary 3.2 itself remain valid.)
- **Lean counterexample**: `Papers.arxiv_2403_00551.appendixA6_omitted_third_counterexample` in `Papers/arxiv_2403_00551/Submartingale.lean`. Starting from $G_0 = K_3$ (`⊤ : SimpleGraph (Fin 3)`, which satisfies $\|V_0\| = 3 \ge 2$ and $\|\tilde{V}_0\| = 3 \ge 2$ for any $\alpha \in \mathbb{R}$ and $\epsilon \ge 0$) at step $t = 0$, every sampled pair of distinct vertices is adjacent and forms one new triangle, so $E(\Delta_1 \mid \mathcal{F}_0) = 2$ almost surely, whereas the expression omitting $\frac{1}{3}$ on $E(\Delta_{3,1} \mid \mathcal{F}_0)$ evaluates to $\frac{5}{3} + 1 = \frac{8}{3}$ almost surely.
- **Amended formalization**: `Papers.arxiv_2403_00551.condExp_totalTriangleProcess_succ` establishes the exact identity
  $$E(\Delta_{t+1} \mid \mathcal{F}_t) = \frac{1}{3} \sum_{i \in V_t} E(\Delta_{i,t+1} \mid \mathcal{F}_t) + \frac{1}{3} E(\Delta_{\|V_0\|+t+1, t+1} \mid \mathcal{F}_t) \quad \text{a.e.},$$
  and `Papers.arxiv_2403_00551.cor3_2_totalTriangle_submartingale` proves Corollary 3.2 from this identity.

### 2. Non-Strict Lower Bound $0 \le \overline{C}_t - \overline{C}_{t+1}$ in Appendix A.3 Case (a)

- **Source location**: `appendix.tex`, Appendix A.3 (*Proof of Proposition 1*), Case (a), Eqs. (9)–(11), lines 102–122 (`arXiv:2403.00551v1`).
- **Note**: In Case (a), the two existing nodes $j_1, j_2 \in V_t$ connected to the newly appended node are non-adjacent, so $c_{\|V_0\|+t+1, t+1} = 0$ and
  $$\overline{C}_t - \overline{C}_{t+1} = \frac{1}{\|V_0\| + t + 1}\left(\overline{C}_t + \sum_{\nu \in \{j_1, j_2\} : k_{\nu,t} \ge 2} \frac{2 c_{\nu,t}}{k_{\nu,t} + 1}\right).$$
  The displayed inequalities in Eqs. (9), (10), and (11) state a strict lower bound $0 < \overline{C}_t - \overline{C}_{t+1}$, which becomes equality $0 = \overline{C}_t - \overline{C}_{t+1}$ whenever $\overline{C}_t = 0$ (which implies $c_{j_1,t} = c_{j_2,t} = 0$).
- **Lean counterexample**: `Papers.arxiv_2403_00551.appendixA3_strictPos_counterexample` in `Papers/arxiv_2403_00551/ClusteringBounds.lean`. On the initial $4$-cycle $G_0 = C_4$ (`example1Graph` from Example 1 of the paper, which satisfies $\|V_0\| = 4 \ge 2$ and all standing assumptions for $\epsilon > 0$) and the non-adjacent pair $\{0, 2\}$ ($k_{0,0} = k_{2,0} = 2 \ge 2$), we have $\overline{C}_0 = 0$ and $\overline{C}_1 = 0$, giving $\overline{C}_0 - \overline{C}_1 = 0$.
- **Amended formalization**: `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode_pair_not_adj_deg_le_one`, `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode_pair_not_adj_deg_ge_two_le_one`, and `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode_pair_not_adj_deg_ge_two` establish the sharp non-strict lower bound $0 \le \overline{C}_t - \overline{C}_{t+1}$ in all three Case (a) sub-regimes, and `Papers.arxiv_2403_00551.prop1_clusteringIncrementBounds` proves Proposition 1 intact.

### 3. Off-by-One Index Range in Remark 1(3) Harmonic and Logarithmic Bounds

- **Source location**: `subsec3.2ANOR.tex`, Section 3.2, Remark 1, item 3, lines 98–126 (`arXiv:2403.00551v1`).
- **Note**: Assuming $0 \le t < t'$, Remark 1(3) writes
  $$|\overline{C}_{t'} - \overline{C}_t| \le \sum_{s=t}^{t'-1} \frac{3}{\|V_0\| + s + 1} \le 3 (H(t') - H(t)), \qquad H(t) = \sum_{s=1}^{t-1} \frac{1}{s},$$
  and subsequently applies $\ln(t - 1) \le H(t) \le 1 + \ln(t - 1)$ ($t \ge 2$) to state
  $$|\overline{C}_{t'} - \overline{C}_t| \le 3 \ln\left(\frac{\mathrm{e}(t' - 1)}{t - 1}\right).$$
  Because $\|V_0\| + s + 1 \ge s + 1$ (since $\|V_0\| \ge 1$), the telescoping upper sum is
  $$\sum_{s=t}^{t'-1} \frac{3}{s + 1} = 3 (H(t' + 1) - H(t + 1))$$
  rather than $3 (H(t') - H(t))$. At $(t, t') = (0, 1)$, $H(1) - H(0) = 0$ whereas $|\overline{C}_1 - \overline{C}_0|$ can be strictly positive; furthermore, at $t = 1$, the denominator $t - 1 = 0$ in $\frac{\mathrm{e}(t' - 1)}{t - 1}$ vanishes (requiring $t \ge 1$ for $3(H(t') - H(t))$ and $t \ge 2$ for the logarithmic bound).
- **Lean counterexample**: `Papers.arxiv_2403_00551.remark1_part3_counterexample` in `Papers/arxiv_2403_00551/ClusteringBounds.lean`. Starting from $G_0 = K_3$ (`⊤ : SimpleGraph (Fin 3)`, which satisfies $\|V_0\| = 3 \ge 2$ and $\|\tilde{V}_0\| = 3 \ge 2$ for every $\alpha \ge 0$ and $\epsilon \ge 0$) and connecting each newly appended node to $\{0, 1\}$, we obtain $\overline{C}_0 = 1$, $\overline{C}_1 = \frac{5}{6}$, and $\overline{C}_2 = \frac{4}{5}$, so $|\overline{C}_1 - \overline{C}_0| = \frac{1}{6} > 0 = 3(H(1) - H(0))$ at $(t, t') = (0, 1)$, while at $(t, t') = (1, 2)$ the denominator $t - 1$ vanishes and $|\overline{C}_2 - \overline{C}_1| = \frac{1}{30} > 0$.
- **Amended formalization**: `Papers.arxiv_2403_00551.remark1_shiftedHarmonicBound` proves $|\overline{C}_{t'} - \overline{C}_t| \le 3 (H(t' + 1) - H(t + 1))$ for all $0 \le t \le t'$, `Papers.arxiv_2403_00551.remark1_harmonicBound` proves $|\overline{C}_{t'} - \overline{C}_t| \le 3 (H(t') - H(t))$ for $1 \le t < t'$, and `Papers.arxiv_2403_00551.remark1_logBound` proves $|\overline{C}_{t'} - \overline{C}_t| \le 3 \ln\left(\frac{\mathrm{e}(t' - 1)}{t - 1}\right)$ for $2 \le t < t'$.

## Source & Attribution

- **Title**: *Inferences for Random Graphs Evolved by Clustering Attachment*
- **Author(s)**: Natalia Markovich, Maksim Ryzhov, Marijus Vaičiulis
- **Copyright**: Copyright © 2024 Natalia Markovich, Maksim Ryzhov, Marijus Vaičiulis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00551 (`arXiv:2403.00551v1`, submitted 2024-03-01); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Theoretical Content**:
  - **Section 1 (Evolution Rules & Basic Properties)**: Node attachment rules (i)–(ii), attachment weights and normalized probabilities for $\alpha > 0$ and $\alpha = 0$ (with the $0^0 = 0$ convention and right-hand limit $\alpha \downarrow 0$), active vertex set $\tilde{V}_t = \{v : c_{v,t} > 0\}$, linear vertex/edge growth ($\|V_t\| = \|V_0\| + t$, $\|E_t\| = \|E_0\| + m_0 t$, $\|E_t\| / \|V_t\| \to m_0$), and uniform node/edge deletion rules (iii)–(iv).
  - **Section 2 (Mean Clustering Coefficient & Extreme Value Index)**: Average local clustering coefficient $\overline{C}_t$, tail quantile function $U(t)$, extended regular variation, uniqueness of the extreme value index $\gamma$, evaluations for Fréchet ($\gamma = \alpha^{-1} > 0$), exponential ($\gamma = 0$), and uniform ($\gamma = -1 < 0$) distributions, and proof that no positive-rate Poisson distribution satisfies extended regular variation.
  - **Section 3.1 & Appendices A.1–A.2 (Weighted Sampling Without Replacement)**: Two-stage ordered and unordered WSwR distributions, Proposition 1 (unordered pair probabilities for $m_0 = 2$), and Corollary 1 (normalization over complete edge set $\mathcal{E}_t$ for $\epsilon > 0$ and active edge set $\tilde{E}_t$ for $\epsilon = 0$).
  - **Section 3.2 & Appendix A.3 (Clustering Increment Bounds & Examples)**: Single-step increment decomposition, all six Appendix A.3 case bounds (with the sharp non-strict $0 \le \overline{C}_t - \overline{C}_{t+1}$ lower bound in Case (a)), Proposition 1 ($-3 / (\|V_0\| + t + 1) \le \overline{C}_t - \overline{C}_{t+1} \le (7/3) / (\|V_0\| + t + 1)$), Remark 1(1)–(4) (general $m_0 \ge 1$ bounds, shifted/unshifted harmonic bounds, logarithmic multi-step bounds, and $\overline{C}_t - \overline{C}_{t+1} \to 0$), Remark 2 (non-monotonicity witness), and Examples 1 and 2 ($C_4$ and chordal $C_4$).
  - **Section 3.3 & Appendices A.4–A.6 (Submartingale Theorems)**: Ionescu–Tulcea trajectory probability measure on growing finite graphs, natural filtration $\mathcal{F}_t = \sigma\{G_0, \dots, G_t\}$, almost-sure domain preservation, conditional expectation formulas for node degrees, node triangle counts, and total triangle counts (repaired with the factor $\frac{1}{3}$ on the new-node term), Propositions 2 and 3 (submartingality of node degrees $k_{i,t}$ and node triangle counts $\Delta_{i,t}$ for every fixed node $i$), Corollary 3.2 (submartingality of total triangle counts $\Delta_t$), and a joint intended-domain witness on $K_3$ and $K_{12}$.
  - **Sections 4.3–4.4 (Semi-Parametric EVI Estimators & Benchmarks)**: Finite-sample Hill, Moment, UH, and Mixed Moment EVI estimators with positive scale invariance and Cauchy–Schwarz bounds, degree-positivity filtering monotonicity, benchmark initial graphs $G'_0 = K_3$ and $G''_0 = K_{12}$, and 20-sample empirical averages.
- **Empirical / Numerical Sections**: Monte Carlo simulation plots/tables (Section 4) and real-world network studies on Flight, MLPTGB, and F2F datasets (Section 5) are empirical studies whose underlying mathematical definitions and sample statistics are formalized in `ExtremeValueAndDeletion.lean`.

## Module Overview

| Module | Paper Sections | Key Declarations (`Papers.arxiv_2403_00551`) |
|:--- |:--- |:--- |
| `GraphEvolution.lean` | Sec. 1, Sec. 2.1, App. A.3 | `nodeTriangleCount`, `totalTriangleCountReal`, `activeClusteringVertices`, `activeCompleteGraph`, `appendNode`, `caDeterministicSeq`, `card_edgeFinset_caDeterministicSeq`, `tendsto_edge_div_vertex_caDeterministicSeq` |
| `WeightedSampling.lean` | Sec. 1, Sec. 3.1, App. A.1–A.2 | `caNodeWeight`, `tendsto_caNodeWeight_zero`, `caProb`, `wswrOrderedPMF`, `wswrPairPMF`, `prop1_caWswrPairPMF_apply`, `cor01_completeEdgeSet_dist`, `cor01_activeEdgeSet_dist`, `caStepPMF` |
| `ClusteringBounds.lean` | Sec. 3.2, App. A.3 | `prop1_clusteringIncrementBounds`, `remark1_generalM0Bounds`, `remark1_shiftedHarmonicBound`, `remark1_harmonicBound`, `remark1_logBound`, `remark1_tendsto_zero`, `remark2_not_monotone`, `example1Seq`, `example2Seq`, `appendixA3_strictPos_counterexample`, `remark1_part3_counterexample` |
| `Submartingale.lean` | Sec. 3.3, App. A.4–A.6 | `caTrajMeasure`, `caFiltration`, `caFiltration_eq_natural`, `condExp_nodeDegreeProcess_succ`, `condExp_nodeTriangleProcess_succ`, `condExp_totalTriangleProcess_succ`, `prop2_nodeDegree_submartingale`, `prop3_nodeTriangle_submartingale`, `cor3_2_totalTriangle_submartingale`, `appendixA6_omitted_third_counterexample`, `caSubmartingale_intendedDomain_witness` |
| `ExtremeValueAndDeletion.lean` | Sec. 1 (iii)–(iv), Sec. 2.2, Sec. 4.3–4.4 | `tailQuantileU`, `HasExtendedRegularVariation`, `eq_of_hasExtendedRegularVariation`, `not_hasExtendedRegularVariation_poissonMeasure`, `hillEstimatorSample`, `momentEstimatorSample`, `uhEstimatorSample`, `mixedMomentEstimatorSample`, `deleteNode`, `uniformNodeDeletePMF`, `deleteSingleEdge`, `uniformEdgeDeletePMF`, `benchmarkTriangleG0`, `benchmarkIcosahedronCompleteG0` |
| `Papers/arxiv_2403_00551.lean` | Umbrella export | Publicly re-exports all five modules above |
