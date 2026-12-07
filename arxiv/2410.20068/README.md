# Understanding the Effect of GCN Convolutions in Regression Tasks (`arXiv:2410.20068v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, risk bounds, weighted walk analysis, and
topology-dependent variance decay theorems from Juntong Chen, Johannes Schmidt-Hieber, Claire
Donnat, and Olga Klopp, *"Understanding the Effect of GCN Convolutions in Regression Tasks"*
(`arXiv:2410.20068v2`).

## Formalization Notes

### 1. Degree Normalization in the $P = T$ Smoothness Assumption (Equation 7 vs. Appendix A.1)

- **Source location**: `camera-ready.tex`, Section 4,
  Assumption 1, Equation (7) (`\label{eq.fiw2}`, line 171), versus Appendix A.1 (`camera-ready.tex`,
  line 449).
- **Note**: Equation (7) prints the neighbor smoothness condition for the
  symmetrically normalized GCN operator $T = \tilde{D}^{-1/2}\tilde{A}\tilde{D}^{-1/2}$ with
  positive square-root degree multipliers:
  $$\left|\sqrt{d_i + 1}\, f_i^* - \sqrt{d_j + 1}\, f_j^*\right| \le \Delta \quad \text{for all } j \in \mathcal{N}(i).$$
  In Appendix A.1 (`camera-ready.tex`, line 449), the proof of Theorem 1 for $P = T^L$ applies the
  GraphSAGE supremum bias bound (Equation 6) to the rescaled signal
  $\tilde{D}^{-1/2}\mathbf{f}^*$, which instead requires inverse square-root normalization:
  $$\left|\frac{f_i^*}{\sqrt{d_i + 1}} - \frac{f_j^*}{\sqrt{d_j + 1}}\right| \le \Delta \quad \text{for all } j \in \mathcal{N}(i).$$
- **Counterexample under the printed condition**: On any non-regular graph, setting
  $f_i^* := (d_i + 1)^{-1/2}$ gives $\sqrt{d_i + 1}\, f_i^* = 1$ for every vertex $i$, so the
  printed Equation (7) holds for every $\Delta > 0$ (even as $\Delta \to 0^+$), while
  $T\mathbf{f}^* \ne \mathbf{f}^*$. Taking $W = 1$, $L = 1$, and $\Delta = 1/30$ on the $3$-vertex
  path graph $0 - 1 - 2$ ($d_0 = d_2 = 1$, $d_1 = 2$) yields
  $\|(T - I_3)\mathbf{f}^*\|_2^2 \ge 1/72 > 7/2700 = \mathrm{Bias}_T^2(1, 1)$, so the $P = T$
  inequality in Theorem 1 does not hold under the printed Equation (7).
- **Formalization**:
  - `Papers.arxiv_2410_20068.IsGCNSmoothLiteral` (`Papers/arxiv_2410_20068/Defs.lean`)
    formalizes the printed Equation (7).
  - `Papers.arxiv_2410_20068.counterexample_thm_main_gcn_literal` and
    `Papers.arxiv_2410_20068.counterexample_thm_main_gcn_literal_closed`
    (`Papers/arxiv_2410_20068/MainTheorems.lean`) prove that Theorem 1 Part 2 fails under
    `IsGCNSmoothLiteral` on `SimpleGraph.pathGraph 3` with `path3Signal`, $L = 1$, $W = 1$, and
    $\Delta = 1/30$.
  - `Papers.arxiv_2410_20068.IsGCNSmooth` (`Papers/arxiv_2410_20068/Defs.lean`) and
    `Papers.arxiv_2410_20068.thm_main_gcn` (`Papers/arxiv_2410_20068/MainTheorems.lean`)
    formalize the inverse-square-root condition used in Appendix A.1 and prove the $P = T^L$ bound
    of Theorem 1 under it, while `isGCNSmooth_of_isGCNSmoothLiteral_regular`
    (`Papers/arxiv_2410_20068/Defs.lean`) records that on $d$-regular graphs the two conditions
    coincide up to a factor of $d + 1$.

## Source & Attribution

- **Title**: *Understanding the Effect of GCN Convolutions in Regression Tasks*
- **Author(s)**: Juntong Chen, Johannes Schmidt-Hieber, Claire Donnat, Olga Klopp
- **Copyright**: Copyright © 2025 Juntong Chen, Johannes Schmidt-Hieber, Claire Donnat, Olga Klopp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20068 (`arXiv:2410.20068v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

- **Axioms**: Every theorem in this formalization is proved unconditionally under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalized mathematical content**: All definitions, assumptions, intermediate derivations, and
  numbered propositions and theorems from Sections 1–4 and Appendices A–D of `arXiv:2410.20068v2`
  are formalized:
  - Graph matrices ($A$, $\tilde{A} = A + I_n$, $D$, $\tilde{D} = D + I_n$), GraphSAGE operator
    $S = \tilde{D}^{-1}\tilde{A}$, GCN operator $T = \tilde{D}^{-1/2}\tilde{A}\tilde{D}^{-1/2}$,
    similarity relation $T^L = \tilde{D}^{1/2} S^L \tilde{D}^{-1/2}$, $k$-hop neighborhoods
    $\mathcal{N}^k(i)$, deep linear GCN class $\mathcal{F}_{\mathrm{GCN}}(L)$, closed-form
    least-squares weight $\widehat{W}$, estimator $\mathbf{\hat{f}}_L = \widehat{W} P^L \mathbf{Y}$,
    and graph roughness functionals.
  - Fixed-design regression noise model, exact bias-variance decomposition, and mean squared error
    bounds for deep linear GCNs (Theorem 1) and the $L$-hop uniform local average estimator
    $\mathbf{\overline{f}}_L$ (Theorem 2).
  - Augmented-graph walk representations for $S^L$ and $T^L$, node variance formulas, the
    Cauchy-Schwarz variance comparison $\mathbb{E}[(S^L \bm{\varepsilon})_i^2] \ge
    |\mathcal{N}^L(i)|^{-1}$ (with equality at $L = 1$), and topology-dependent variance bounds
    for locally rooted trees (Propositions 1 and 1'), paths with bounded-degree intermediate nodes
    (Propositions 2 and 2'), and attached cycles (Propositions 3 and 3').
- **Statement discrepancy note**: In Equation (7), the paper prints positive
  square-root weights $\sqrt{d_i + 1}$ in the $P = T$ smoothness condition, whereas the Appendix A.1
  proof uses inverse square-root weights $(d_i + 1)^{-1/2}$. See `## Formalization Notes` for the
  counterexample `counterexample_thm_main_gcn_literal` under the printed condition and the proved
  theorem `thm_main_gcn` under the degree-normalized condition `IsGCNSmooth`.
- **Non-theorem empirical sections**: Sections 5–6 and Appendix E present synthetic simulations and
  real-dataset experiments without mathematical theorems and are not formalized.

## Module Map

- [Papers/arxiv_2410_20068.lean](Papers/arxiv_2410_20068/): root import file re-exporting all modules.
- [Defs.lean](Papers/arxiv_2410_20068/Defs.lean): graph operators ($S$, $T$), neighborhoods $\mathcal{N}^k(i)$
  (`SimpleGraph.closedBallFinset`), norms, linear GCN architectures, least-squares estimator
  $\mathbf{\hat{f}}_L$, roughness measures, noise model, and topology predicates.
- [MainTheorems.lean](Papers/arxiv_2410_20068/MainTheorems.lean): noise-moment identities, Theorem 1 (`thm_main_graphSage`,
  `thm_main_gcn`), Equation (7) counterexamples (`counterexample_thm_main_gcn_literal`,
  `counterexample_thm_main_gcn_literal_closed`), Theorem 2 (`thm_main2`), and canonical noise space
  (`canonicalNoiseMeasure`, `canonicalNoiseVec`).
- [WalkAnalysis.lean](Papers/arxiv_2410_20068/WalkAnalysis.lean): augmented-graph walk expansions, Markov weight
  conservation, local-average variance comparison (`var_localAvg_le_graphSage_node_var`), and
  bounded-degree path lower bounds (Propositions 2 and 2').
- [TreeBounds.lean](Papers/arxiv_2410_20068/TreeBounds.lean): locally rooted tree variance upper bounds (Propositions 1 and
  1').
- [CycleBounds.lean](Papers/arxiv_2410_20068/CycleBounds.lean): induced-cycle graph decomposition equivalence
  (`hasAttachedCycle_iff_exists_cycle_decomposition`) and attached-cycle variance lower bounds
  (Propositions 3 and 3').
- [Witnesses.lean](Papers/arxiv_2410_20068/Witnesses.lean): concrete finite graph, signal, and noise witnesses jointly
  instantiating Theorems 1–2 and Propositions 1–3 and 1'–3'.
- `## Formalization Notes`: formalization note and counterexample for Equation (7).

## Source Correspondence

| Source Label / Location | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| `\label{eq:model}` (`camera-ready.tex:48-50`) | `IsCenteredUnitUncorrelatedNoise`, `responseVec` | `Defs.lean` |
| `\label{update-rule-function}` (`camera-ready.tex:106-108`) | `gcnLayerReLU`, `gcnReLU` | `Defs.lean` |
| `\label{def-T}` (`camera-ready.tex:110-112`) | `gcnOp` | `Defs.lean` |
| `\label{def-S}` (`camera-ready.tex:120-122`) | `graphSageOp` | `Defs.lean` |
| `\label{gcn-id}` (`camera-ready.tex:127-129`) | `deepLinearGCNMulti`, `deepLinearGCNMulti_eq` | `Defs.lean` |
| `\label{gcn-id-onepara}` (`camera-ready.tex:134-136`) | `linearGCN`, `linearGCNClass` | `Defs.lean` |
| `\label{estimation-procedure}` (`camera-ready.tex:145-148`) | `lsOptimalWeight`, `lsOptimalWeight_eq_quadForm`, `lsGCNEstimator`, `isMinOn_lsGCNEstimator`, `eq_lsGCNEstimator_of_isMinOn` | `Defs.lean` |
| `\label{decom-equa}`, `\label{P-inq}` (`camera-ready.tex:153-159, 379-381`) | `mse_linear_decomp`, `mse_linear_le` | `MainTheorems.lean` |
| Assumption 1 (`\label{smoothness-ass}`, `camera-ready.tex:163-173`) | `IsGraphSageSmooth`, `IsGCNSmooth`, `IsGCNSmoothLiteral` | `Defs.lean` |
| Theorem 1 (`\label{thm.main}`, `camera-ready.tex:175-187`) | `biasS`, `biasT`, `thm_main_graphSage`, `thm_main_gcn`, `counterexample_thm_main_gcn_literal` | `MainTheorems.lean` |
| `\label{eq.loc_mean}` (`camera-ready.tex:192-199`) | `localAvgCoord`, `localAvgEstimator` | `MainTheorems.lean` |
| Theorem 2 (`\label{thm.main2}`, `camera-ready.tex:201-207`) | `var_localAvgCoord`, `thm_main2` | `MainTheorems.lean` |
| Section 4.1 (`\label{various-exa}`, `camera-ready.tex:214-244`) | `walkWeightS`, `walkWeightT`, `graphSageOp_pow_mulVec_eq_sum_walks`, `gcnOp_pow_mulVec_eq_sum_walks`, `expected_graphSageOp_pow_noise_sq_eq_sum_walks`, `expected_gcnOp_pow_noise_sq_eq_sum_walks`, `sum_walkWeightS_eq_one`, `sum_walkWeightS_closedBallFinset_eq_one` | `WalkAnalysis.lean` |
| `\label{lower-bound-var}` (`camera-ready.tex:246-249`) | `var_localAvg_le_graphSage_node_var`, `graphSage_node_var_one_eq_var_localAvg` | `WalkAnalysis.lean` |
| Proposition 1 (`\label{tree-structure}`, `camera-ready.tex:256-260, 529-571`) | `IsLocallyRootedTree` (`Defs.lean`), `prop_tree_structure` | `TreeBounds.lean` |
| Proposition 2 (`\label{tree-structure-slow}`, `camera-ready.tex:265-270, 572-583`) | `walkWeightS_ge_of_intermediate_deg_le_three`, `prop_tree_structure_slow`, `prop_tree_structure_slow_of_walk` | `WalkAnalysis.lean` |
| Proposition 3 (`\label{circle-lem}`, `camera-ready.tex:274-279, 585-592`) | `HasAttachedCycle` (`Defs.lean`), `hasAttachedCycle_iff_exists_cycle_decomposition`, `prop_circle_lem`, `prop_circle_lem_of_decomposition` | `CycleBounds.lean` |
| `\label{exp-sig-design}` (`camera-ready.tex:296-297`) | `cosineSignal`, `edgeRoughnessL2Sq`, `edgeRoughnessL2`, `edgeRoughnessLInf` | `Defs.lean` |
| Appendix B (`\label{weights}`, `camera-ready.tex:497-527`) | `graphSageOp_pow_eq_sum_augWalkFinset`, `graphSageOp_pow_eq_sum_indicator`, `gcnOp_pow_eq_sum_augWalkFinset` | `WalkAnalysis.lean` |
| Proposition 1' (`customthm{1'}`, `camera-ready.tex:601-618`) | `prop_tree_structure_gcn` | `TreeBounds.lean` |
| Proposition 2' (`customthm{2'}`, `camera-ready.tex:621-636`) | `prop_tree_structure_slow_gcn`, `prop_tree_structure_slow_gcn_of_walk` | `WalkAnalysis.lean` |
| Proposition 3' (`customthm{3'}`, `camera-ready.tex:639-653`) | `prop_circle_lem_gcn`, `prop_circle_lem_gcn_of_decomposition` | `CycleBounds.lean` |
| Joint non-vacuity witnesses | `thm_main_*_witness`, `prop_tree_structure_*_witness`, `prop_circle_lem_*_witness` | `Witnesses.lean` |
