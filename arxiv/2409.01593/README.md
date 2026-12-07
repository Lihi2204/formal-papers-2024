# Convergence of the Heterogeneous Deffuant-Weisbuch Model (`arXiv:2409.01593`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ge Chen, Wei Su, Wenjun Mei, and Francesco Bullo, *"Convergence of the Heterogeneous Deffuant-Weisbuch Model: A Complete Proof and Some Extensions"*, `arXiv:2409.01593` (`main.tex`).

## Source & Attribution

- **Title**: *Convergence of the Heterogeneous Deffuant-Weisbuch Model: A Complete Proof and Some Extensions*
- **Author(s)**: Ge Chen, Wei Su, Wenjun Mei, Francesco Bullo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.01593 (`arXiv:2409.01593v1`, dated 2024-09-03); arXiv math.OC
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, remark example, and theorem in the compiled source `main.tex` (`arXiv:2409.01593`) is formalized in `namespace Papers.arxiv_2409_01593` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

Scope notes:
- Theorem 1 (`main_result`, `main_result_ae`) is proved for all `n ≥ 2` agents and any opinion dimension `d : ℕ` (generalizing the paper's `n ≥ 3`, `d ≥ 1` setting); Theorem 2 (`result2`, `result2_iSup`) assumes `d ≥ 1` (`[NeZero d]`) and three distinct agents `i, j, k` satisfying the parameter order conditions.
- Section IV (`Simulations`, Figures 1–2) presents numerical experiments and Section V (`Conclusions`) contains concluding discussion; neither section states formal mathematical claims.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2409_01593/Defs.lean) | Model definitions (`m1`–`m2`), `AgentPair`, `OpinionState`, `dwStep`, `dwControlTraj`, `dwTraj`, `commEdges`, `clusterDiam`, `IsEpsCluster`, `switchCount`, `convTime`, `dwMeasure` |
| [`AuxiliaryLemmas.lean`](Papers/arxiv_2409_01593/AuxiliaryLemmas.lean) | Lemma `app1` (`convex_step_dist_le`), Dobrushin contraction, Lemma `app2` (`primitive_stochastic_pow_oscillation_le`), Eq. `(\ref{vc_7})` (`diag_pos_matProd_entry_ge`) |
| [`ClusterConsensus.lean`](Papers/arxiv_2409_01593/ClusterConsensus.lean) | Lemma `vc` (parts i–ii, Appendix B): `dwStep_diam_le_of_isolated`, `control_diam_antitone_of_isolated`, `control_asymptotic_consensus` |
| [`ClusterMerge.lean`](Papers/arxiv_2409_01593/ClusterMerge.lean) | Eq. `(\ref{dia0_0})` (`epsThreshold`), uniform merge bound `mergeTimeBound`, Steps 1–4 of Appendix C, greedy trajectory definitions |
| [`ClusterMergeFinal.lean`](Papers/arxiv_2409_01593/ClusterMergeFinal.lean) | Steps 5–6 (`step5_to_rMin_cluster`, `greedy_step_contraction`, `greedy_to_eps_cluster`) and Lemma `merge` (`merge_eps_clusters`) |
| [`SlowConvergence.lean`](Papers/arxiv_2409_01593/SlowConvergence.lean) | Remark 1 (`remark1_not_equilibrium`, `remark1_limit_ae`), Section III.C construction (`slowInitState`, `slowControl_before_kth`, `slowControl_at_kth`), `slow_convergence_of_ae_tendsto` |
| [`TopologySwitching.lean`](Papers/arxiv_2409_01593/TopologySwitching.lean) | Prefix-suffix independence, Lemma `robust` (`robust_at_state`, `robust`), and Lemma `robust2` (`robust2`) |
| [`MainConvergence.lean`](Papers/arxiv_2409_01593/MainConvergence.lean) | Theorem `Main_result` (`main_result_ae`, `main_result`) and Theorem `result2` (`result2`, `result2_iSup`) |

## Source Correspondence

| Paper item (`main.tex`) | Lean 4 declaration(s) |
| :--- | :--- |
| Model `(\ref{m1})`–`(\ref{m2})`, $\Omega = \mathcal{A}^{\infty}$ | `dwStep`, `dwTraj`, `commEdges`, `switchCount`, `convTime`, `dwMeasure`, `dwMeasure_pi_cylinder` |
| Theorem `Main_result` | `main_result`, `main_result_ae`, `main_result_of_ae_switchCount_lt_top` |
| Remark 1 | `remark1InitState`, `remark1LimitState`, `remark1_not_equilibrium`, `remark1_limit_as_of_inf_pair`, `remark1_limit_ae` |
| Theorem `result2` | `result2`, `result2_iSup`, `slow_convergence_of_ae_tendsto`, `slow_convergence_iSup_of_ae_tendsto` |
| Lemma `vc` (`\label{vc}`, Appendix B) | `dwStep_diam_le_of_isolated`, `control_diam_antitone_of_isolated`, `control_asymptotic_consensus` |
| Lemma `merge` (`\label{merge}`, Appendix C) | `epsThreshold_pos`, `merge_eps_clusters` |
| Lemma `robust` (`\label{robust}`, Appendix D) | `robust_at_state`, `robust` |
| Lemma `robust2` (`\label{robust2}`, Appendix E) | `robust2` |
| Lemma `app1` (`\label{app1}`, Appendix A) | `convex_step_dist_le` |
| Lemma `app2` (`\label{app2}`, Appendix A) | `primitive_stochastic_pow_oscillation_le` |

## Formalization Notes

Source checked: Ge Chen, Wei Su, Wenjun Mei, Francesco Bullo, *"Convergence of the Heterogeneous Deffuant-Weisbuch Model: A Complete Proof and Some Extensions"*, `arXiv:2409.01593` (`main.tex`, dated 2024-09-03).
