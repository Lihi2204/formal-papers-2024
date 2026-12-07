# Exponential Synchronization of the Kuramoto Model with Inertia and Frustration Under Locally Coupled Network

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`) of Tingting Zhu and Xiongtao Zhang, *Exponential synchronization of the Kuramoto model with inertia and frustration under locally coupled network* (`arXiv:2404.18487v1`).

## Source & Attribution

- **Title**: Exponential synchronization of the Kuramoto model with inertia and frustration under locally coupled network
- **Authors**: Tingting Zhu and Xiongtao Zhang
- **Copyright**: Copyright © 2024 Tingting Zhu and Xiongtao Zhang (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2404.18487 (`arXiv:2404.18487v1`, posted 2024-04-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2404_18487.lean` and `Papers/arxiv_2404_18487/*.lean`), together with `README.md`, constitute an AI-generated formalization adapted from the source preprint by translating its mathematical definitions, assumptions, lemmas, remarks, and theorems into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, remarks, preparatory lemmas, energy dissipation estimates, and the main exponential synchronization theorem of `arXiv:2404.18487v1` (Sections 1–4; Section 5 is a prose summary):

- Every declaration is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero conditional conjecture hypotheses.
- Symmetric weighted communication networks $\mathcal{G} = (\mathcal{V}, E, A)$ on $N$ oscillators (`Fin N`) are represented directly via `Matrix (Fin N) (Fin N) ℝ` equipped with `WeightedGraph.IsSymmWeight A` and the loop-free combinatorial support graph `WeightedGraph.loopFreeSupportGraph A hA`.
- Second-order Kuramoto trajectories $(\theta, \omega) : \mathbb{R} \to (\mathrm{Fin}\,N \to \mathbb{R}) \times (\mathrm{Fin}\,N \to \mathbb{R})$ on $[0, \infty)$ are modeled via right-hand/within-interval derivatives `HasDerivWithinAt` on `Set.Ici 0` (proven equivalent to continuity on $[0, \infty)$ together with two-sided differentiability on $(0, \infty)$), accompanied by global classical existence via Lipschitz ODE flow theory and an explicit locally coupled (non-complete) $3$-oscillator path-graph witness $P_3$.

## Module Overview & Section Correspondence

| Source section & statements (`arXiv:2404.18487v1`) | Lean module | Key declarations (`Papers.arxiv_2404_18487`) |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1.1)–(1.2)), Section 2.1 (Definitions 2.1–2.2), Section 2.2 (Eq. (2.1)), Section 2.3 (Eq. (2.2), Assumption $(\mathcal{A})$ Eqs. (2.3)–(2.8)), Section 4 (Eqs. (4.1), (4.3)) | `Papers/arxiv_2404_18487/Defs.lean` | `edgeFinset`, `complEdgeCard`, `graphDiam`, `graphLambda`, `reachable_loopFreeSupportGraph_iff`, `maxWeight`, `minWeight`, `pairDiam`, `natFreqSpread`, `IsInertialKuramotoSol`, `isInertialKuramotoSol_iff_continuousOn_and_Ioi`, `IsInertialKuramotoInit`, `IsCompleteFreqSync`, `IsFreqDynamicsSol`, `phaseEnergy`, `freqEnergy`, `phaseBoundConst`, `phaseEntryTime`, `PhaseBoundAssumption`, `KuramotoSyncAssumption` |
| Section 2.2 (Lemma 2.1), Section 3.1 (Lemma 3.1), Section 4 (Eqs. (4.1)–(4.2)), Section 4.1 (Lemma 4.1) | `Papers/arxiv_2404_18487/Preliminaries.lean` | `sum_edge_sq_le_sum_sq`, `sum_sq_le_of_connected`, `graphLambda_mul_sum_sq_le_and_le`, `triple_sum_antisymm_eq`, `sin_div_antitoneOn_Ioc_pi`, `sin_mul_ge_of_abs_le`, `isFreqDynamicsSol_of_isInertialKuramotoSol`, `freq_dynamics_expanded_eq`, `phaseEnergy_ge`, `pairDiam_le_sqrt_eight_phaseEnergy`, `freqEnergy_ge`, `pairDiam_le_sqrt_eight_freqEnergy` |
| Section 1 (Eqs. (1.1)–(1.2) global existence), Section 2.3 (Remark 2.1(1) scaling $m = \alpha = K^{-2}$, $K \gg 1$), locally coupled $P_3$ network | `Papers/arxiv_2404_18487/WellPosedness.lean` | `kuramotoVectorField`, `exists_lipschitzWith_kuramotoVectorField`, `exists_global_inertialKuramotoSol`, `not_phaseBoundAssumption_of_edgeFinset_empty`, `exists_kuramotoSyncAssumption_of_scaling`, `pathMatrix3`, `isSymmWeight_pathMatrix3`, `connected_pathMatrix3`, `not_adj_pathMatrix3_zero_two` |
| Section 3.2 (Lemmas 3.2–3.4), Section 3.3 (Lemma 3.5) | `Papers/arxiv_2404_18487/PhaseBound.lean` | `phase_natFreq_coupling_le`, `phase_sin_frustration_le`, `phase_cos_coupling_le`, `freq_natFreq_coupling_le`, `freq_sin_frustration_le`, `freq_cos_coupling_le`, `hasDerivWithinAt_phaseEnergy`, `phaseEnergy_derivWithin_le`, `phaseEnergy_deriv_le_of_pos`, `pairDiam_le_of_phaseEntryTime`, `exists_time_pairDiam_le` |
| Section 4.1 (Lemmas 4.2–4.3), Section 4.2 (Lemma 4.4 dissipation along `IsFreqDynamicsSol`) | `Papers/arxiv_2404_18487/FreqSync.lean` | `freq_sin_coupling_le`, `freq_cos_coupling_le_of_pairDiam_le`, `accel_sin_coupling_le`, `accel_cos_coupling_le`, `hasDerivWithinAt_freqEnergy`, `freqEnergy_derivWithin_le_of_pairDiam_le`, `freqEnergy_exp_decay_of_pairDiam_le` |
| Section 2.3 (Theorem 2.1, Remark 2.1(2)), Section 4.2 (Lemma 4.4), joint non-vacuity on $P_3$ | `Papers/arxiv_2404_18487/Synchronization.lean` | `kuramotoAccel`, `freqEnergy_exp_decay`, `exponential_freq_sync`, `isCompleteFreqSync_of_assumption`, `exists_global_sol_and_exponential_freq_sync`, `not_phaseBoundAssumption_of_pi_div_sqrt_two_le_pairDiam`, `not_kuramotoSyncAssumption_of_pi_div_sqrt_two_le_pairDiam`, `pathMatrix3_sync_nonvacuous` |
| Paper umbrella re-export | `Papers/arxiv_2404_18487.lean` | Re-exports `Defs`, `Preliminaries`, `WellPosedness`, `PhaseBound`, `FreqSync`, and `Synchronization` |

## Formalization Notes

- **Solution regularity on $[0, \infty)$**: Eq. (1.1) is formalized via right-hand/within-interval derivatives (`HasDerivWithinAt` on `Set.Ici 0`), which `isInertialKuramotoSol_iff_continuousOn_and_Ioi` shows is equivalent to continuity on $[0, \infty)$ combined with two-sided differentiability on $(0, \infty)$.
- **Finite-time contraction threshold (Lemma 3.5)**: `pairDiam_le_of_phaseEntryTime` defines `phaseEntryTime` with `max 0 ...` and establishes $D(\theta(t)) \le D^\infty$ for all $t \ge \mathrm{phaseEntryTime}$ directly from Lemma 3.4, covering both $\mathcal{E}_1(\theta_0, \omega_0) \le \frac{1}{8}(D^\infty)^2$ and $\mathcal{E}_1(\theta_0, \omega_0) > \frac{1}{8}(D^\infty)^2$ uniformly without needing a separate case restriction on $D_0 \ge \pi / 2$.
