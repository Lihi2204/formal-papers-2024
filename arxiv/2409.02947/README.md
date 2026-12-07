# Metric dimensions of bicyclic graphs with potential applications in Supply Chain Logistics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Muwen Wang, Ghulam Haidar, Faisal Yousafzai, Murad Ul Islam Khan, Waseem Sikandar, and Asad Ul Islam Khan, *Metric dimensions of bicyclic graphs with potential applications in Supply Chain Logistics* (`arXiv:2409.02947v1`).

## Source & Attribution

- **Title**: *Metric dimensions of bicyclic graphs with potential applications in Supply Chain Logistics*
- **Author(s)**: Muwen Wang, Ghulam Haidar, Faisal Yousafzai, Murad Ul Islam Khan, Waseem Sikandar, Asad Ul Islam Khan
- **Copyright**: Copyright © 2024 Muwen Wang, Ghulam Haidar, Faisal Yousafzai, Murad Ul Islam Khan, Waseem Sikandar, Asad Ul Islam Khan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02947 (`arXiv:2409.02947v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, theorems, corollaries, and the Section 3 application are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized theorems.

Standing parameter hypotheses from the paper's definition of Type-III base bicyclic graphs $\mathcal{C}_{p, q, r} \simeq \Theta_{p+1, q-1, r+1}$ and $\Theta$-graphs are made explicit:
- `2 ≤ q` (so the middle path $P_2$ has at least two vertices, `paper.tex:773`).
- In Theorem 3 (the boundary theorem, $r = 0$ or $p = 0$), `1 ≤ p` (resp. `1 ≤ r`) avoids `p = r = 0` (`paper.tex:773`), and the `q = 2` edge case reduces to the cycle $C_{p+2}$ with metric dimension `2`.
- In Theorem 5 ($p = q$ or $r = q$), the bicyclic admissibility condition `r = 0 → 3 ≤ q` (resp. `p = 0 → 3 ≤ q`) excludes the unicyclic 4-cycle $\mathcal{C}_{2, 2, 0} \simeq C_4$ (`paper.tex:227-238`).
- In Theorem 7 ($p = r$), `1 ≤ p` excludes $p = r = 0$; in Corollary 1 ($\Theta_{p, p+2, p}$), `2 ≤ p` enforces positive internal path parameters matching the reduction to $\mathcal{C}_{p-1, p+3, p-1}$ (`paper.tex:207, 1652`).
- In Section 1.2, `sedlarthm_literal_disproof` and `metricDim_thetaGraph_464_eq_three` formalize the paper's own counterexample $\Theta_{4, 6, 4} \simeq \Theta_{4, 4, 6}$ refuting the literal ordered-tuple (unsorted) reading (without enforcing $p \le q \le r$) of Knor–Sedlar–Škrekovski's theorem (Theorem 2, `paper.tex:334-441`).

## Module Map (`namespace Papers.arxiv_2409_02947`)

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2409_02947` | Top-level re-export of all five paper modules |
| `Papers.arxiv_2409_02947.Defs` | `bicyclicTypeIII p q r` on `Fin (p + q + r)`, `bicyclicTypeIIIIsoThetaGraph`, `thetaGraphPerm`, `bicyclicTypeIIIComm`, `bicyclicTypeIIIIsoCycleGraphOfTwoZero`, `bicyclicTypeIII_isBicyclic`, `two_le_metricDim_bicyclicTypeIII`, and closed-form `thetaDist` |
| `Papers.arxiv_2409_02947.MotivationAndBounds` | Preliminaries (`prelim_basic_a`–`d`), dimension-`3` lower bounds (`three_le_metricDim_thetaGraph_kkk`, `three_le_metricDim_thetaGraph_kk_k2`, `three_le_metricDim_thetaGraph_k_k2_k`), and Section 1.2 $\Theta_{4, 6, 4}$ counterexample (`sedlarthm_literal_disproof`, `metricDim_thetaGraph_464_eq_three`) |
| `Papers.arxiv_2409_02947.ResolvingFamilies` | Distance-pair injectivity bridges and general 2-element resolving-set families (`isMetricGenerator_bicyclicTypeIII_familyA`, `familyB1`, `familyB2`, `familyE`) |
| `Papers.arxiv_2409_02947.ZeroAndFirstCases` | Theorem 3 (boundary theorem, $r = 0$, $p = 0$), Theorem 4 ($r < p < q$, $p < r < q$), and Theorem 5 ($p = q$, $r = q$) with `familyD1` |
| `Papers.arxiv_2409_02947.RemainingCasesAndLogistics` | Theorem 6 ($p > q, p > r$ and $r > q, r > p$), Theorem 7 ($p = r$) with `familyD2`, Corollary 1 ($\Theta_{p, p+2, p}$), and Section 3 supply chain logistics model (`logisticsGraph` = $\mathcal{C}_{5, 3, 4}$, metric basis `{v₁, v₄}`) |

## Result Correspondence

| Source item (`paper.tex`) | Main Lean declaration(s) |
|:--- |:--- |
| Theorem 1 (a)–(d) (`216–224`) | `prelim_basic_a`, `prelim_basic_b`, `prelim_basic_c`, `prelim_basic_d` |
| Definition 1 (`227–229`) & `C_{p,q,r} ≃ Θ_{p+1,q-1,r+1}` (`457–581`) | `SimpleGraph.IsBicyclic`, `bicyclicTypeIII`, `bicyclicTypeIIIIsoThetaGraph`, `bicyclicTypeIII_isBicyclic` |
| Theorem 2 & $\Theta_{4,6,4}$ counterexample (`334–441`) | `sedlarthm_literal_disproof`, `thetaGraph_464_iso_446`, `isMetricGenerator_thetaGraph_464_witness`, `not_isMetricGenerator_thetaGraph_464_erase_{u1,u2,v2}`, `metricDim_thetaGraph_464_eq_three` |
| Symmetry $\mathcal{C}_{p,q,r} \simeq \mathcal{C}_{r,q,p}$ (`586`) | `bicyclicTypeIIIComm`, `bicyclicTypeIII_metricDim_comm` |
| Theorem 3 ($r = 0$ / $p = 0$, `776–855`) | `bicyclicTypeIII_metricDim_of_right_zero`, `bicyclicTypeIII_metricDim_of_left_zero` |
| Theorem 4 ($r < p < q$ / $p < r < q$, `860–1077`) | `bicyclicTypeIII_metricDim_of_lt_lt`, `bicyclicTypeIII_metricDim_of_lt_lt_symm` |
| Theorem 5 ($p = q$ / $r = q$, `1079–1254`) | `bicyclicTypeIII_metricDim_of_eq_left`, `bicyclicTypeIII_metricDim_of_eq_right`, `isMetricGenerator_bicyclicTypeIII_familyD1` |
| Theorem 6 ($p > q, p > r$ / $r > q, r > p$, `1256–1418`) | `bicyclicTypeIII_metricDim_of_max_left`, `bicyclicTypeIII_metricDim_of_max_right` |
| Theorem 7 ($p = r$, `1420–1646`) | `bicyclicTypeIII_metricDim_of_outer_eq`, `isMetricGenerator_bicyclicTypeIII_familyD2` |
| Corollary 1 ($\beta(\Theta_{p,p+2,p}) = 3$, `1648–1653`) | `metricDim_thetaGraph_k_k2_k_eq_three` |
| Section 3 Logistics Network $\mathcal{C}_{5,3,4}$ (`1656–1884`) | `logisticsGraph`, `logisticsGraph_isBicyclic`, `isMetricGenerator_logisticsGraph_basis`, `logisticsGraph_metricDim` |

## Upstream Dependencies

- `Mathlib.Combinatorics.SimpleGraph.{Basic,Bipartite,CycleGraph,Hasse,Maps,Sum}`
- `TauCeti.Combinatorics.SimpleGraph.CycleGraph`
- `PaperLib.Combinatorics.SimpleGraph.{ExtremalMetricDimension,MetricDimension,PendantPruning,TreeMetricDimension}`
- `PaperLib.Combinatorics.TotalMutualVisibility.ThetaGraph`
- `PaperLib.Combinatorics.StructuralDecomposition.Modular`
