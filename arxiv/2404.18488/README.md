# Emergent Dynamics of the Inertial Kuramoto Model with Frustration on a Locally Coupled Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, assumption, lemma, and theorem of `arXiv:2404.18488v1` inside `namespace Papers.arxiv_2404_18488`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Tingting Zhu and Xiongtao Zhang, *"Emergent dynamics of the inertial Kuramoto model with frustration on a locally coupled graph"*, `arXiv:2404.18488v1` (*Nonlinearity*, DOI: `https://doi.org/10.1088/1361-6544/adfff4`).

None.

## Source & Attribution

- **Title**: *Emergent dynamics of the inertial Kuramoto model with frustration on a locally coupled graph*
- **Author(s)**: Tingting Zhu, Xiongtao Zhang
- **Copyright**: Copyright © 2024–2025 Tingting Zhu, Xiongtao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18488 (`arXiv:2404.18488v1`); DOI: https://doi.org/10.1088/1361-6544/adfff4; *Nonlinearity* (published 2025-09-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, standing parameter regimes, intermediate lemmas, and main results of `arXiv:2404.18488v1` (Sections 1–4 and Appendix) under standard Lean axioms, with no external megatheorems or conditional conjecture hypotheses:

- **Inertial frustrated Kuramoto system and network topology (Section 1)**: weighted symmetric connected interaction graphs $G = (V, E, \Psi)$ with extremal positive edge weights $\psi_l, \psi_u$; second-order phase-frequency ODE $m \ddot{\theta}_i + \dot{\theta}_i = \Omega_i + \frac{K}{N} \sum_{j=1}^N \psi_{ij} \sin(\theta_j - \theta_i + \alpha)$ and its acceleration, jerk, and snap balances; standing parameter regimes $(\mathcal{H}1)$–$(\mathcal{H}3)$ and parameter non-emptiness for large $K$ and small $\alpha, m$.
- **Sorted geometric convex combinations and initial estimates (Section 2)**: asymptotic complete frequency synchronization (Definition 2.1); sorted geometric convex combinations $Y = \bar{z} - \underline{z}$ with diameter equivalence $\eta D_z \le Y \le D_z$ for $\eta = 1 - 2/c$ (Lemma 2.1); Lipschitz-continuous state functionals $Q(t), F(t), A(t), B(t)$ and hypocoercive energies $\mathcal{E}_1(t), \mathcal{E}_2(t)$; initial energy estimate $\mathcal{E}_1(0) < \beta$ from $(\mathcal{H}1)$ (Lemma 2.2).
- **Analytic time-line partitioning and graph subadditivity (Sections 3–4 and Appendix)**: global Cauchy existence, uniqueness, and real-analyticity of trajectories via `TauCeti.Analysis.ODE.GlobalSolution` and `PaperLib.Analysis.ODE.AnalyticSystem`; countable half-open partitions $[t_0, \infty) = \bigcup_l [s_l, s_{l+1})$ on which phases, frequencies, accelerations, and jerks maintain nondecreasing orderings; dissipative graph-walk subadditivity for ordered phase sines (Lemma 3.1 and Appendix) and frequency differences (Lemma 4.1).
- **Quarter-circle phase entrance (Section 3)**: interval differential inequalities for $Q(t)$ (Lemma 3.2), $A(t)$ (Lemma 3.3), and $F(t)$ (Lemma 3.4); global bootstrap confinement $D_\theta(t) < \gamma < \pi$ and almost-everywhere Grönwall inequality for $\mathcal{E}_1(t)$ (Lemma 3.5); finite-time entrance $D_\theta(t) < D^\infty < \pi/2$ and uniform bound on $F(t)$ for $t \ge t_*$ (Lemma 3.6).
- **Exponential frequency synchronization (Section 4 and Theorem 1.1)**: post-entrance dissipative second-order inequality for $F(t)$ (Lemma 4.2) and first-order inequality for $B(t)$ (Lemma 4.3); homogeneous exponential dissipation of $\mathcal{E}_2(t)$ and explicit exponential decay $D_\omega(t) \le \frac{\mathcal{E}_2(t_*)}{\eta} e^{-\Lambda(t - t_*)}$ (Lemma 4.4); main exponential synchronization result (Theorem 1.1), asymptotic complete frequency synchronization, and concrete joint satisfiability on a locally coupled three-oscillator path network.

## Module Map

| File | Paper Section(s) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_18488/Defs.lean` | Sections 1–2 | `IsSymmetricConnectedGraph`, `oscDiameter`, `IsInertialKuramotoSol`, `IsAsymptoticFreqSync`, `convexCombDiam`, `convexCombDiam_bounds`, `phaseEnergy`, `freqEnergy`, `InitialConfigBound`, `ConvexCombParamBound`, `CouplingInertiaBound`, `initial_diameter_energy_lt_beta`, `exists_consistent_parameters` |
| `Papers/arxiv_2404_18488/GraphSubadditivity.lean` | Sections 3–4, Appendix | `sum_sin_sub_perm_le_neg_sin_oscDiameter`, `sin_oscDiameter_le_sum_sin_sub_perm`, `phase_sine_subadditivity`, `sum_sub_perm_le_neg_oscDiameter`, `oscDiameter_le_sum_sub_perm`, `freq_diff_subadditivity` |
| `Papers/arxiv_2404_18488/OrderPartition.lean` | Sections 1–4 | `exists_global_inertialKuramotoSol`, `eq_on_Ici_of_isInertialKuramotoSol`, `exists_analyticOnNhd_extensions_of_isInertialKuramotoSol`, `orderSplitSeq`, `orderInterval`, `iUnion_orderInterval`, `exists_monotone_perms_on_orderInterval`, `le_mul_exp_of_right_deriv_neg_mul_Ici` |
| `Papers/arxiv_2404_18488/PhaseEntrance.lean` | Section 3 | `phaseConvDiam_second_order_odi`, `accelConvDiam_first_order_odi`, `freqConvDiam_first_order_odi`, `oscDiameter_theta_lt_gamma`, `phaseEnergy_ae_deriv_le`, `phaseEntranceTime`, `phaseEntrance_bounds_of_ge_phaseEntranceTime`, `exists_pos_time_phase_and_freq_bounds` |
| `Papers/arxiv_2404_18488/FrequencySync.lean` | Sections 1, 4 | `freqConvDiam_second_order_odi`, `jerkConvDiam_first_order_odi`, `freqEnergy_ae_deriv_le`, `oscDiameter_omega_le_exp_of_ge_phaseEntranceTime`, `freqEnergy_ae_deriv_and_oscDiameter_omega_le_exp`, `exponential_freq_synchronization`, `isAsymptoticFreqSync_of_assumptions`, `exists_pathThreeMatrix_exponential_sync_solution` |
| `Papers/arxiv_2404_18488.lean` | Umbrella | Re-exports all five modules of `Papers.arxiv_2404_18488` |
