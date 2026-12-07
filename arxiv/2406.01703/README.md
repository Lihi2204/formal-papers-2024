# Asymptotic Synchronization of Kuramoto Oscillators with Time Delay and Non-Universal Interaction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Conor Carty, Young-Pil Choi, Chiara Cicolani, and Cristina Pignotti, *"Asymptotic synchronization of Kuramoto oscillators with time delay and non-universal interaction"* (`arXiv:2406.01703v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The main synchronization theorems of Conor Carty, Young-Pil Choi, Chiara Cicolani, and Cristina Pignotti, *"Asymptotic synchronization of Kuramoto oscillators with time delay and non-universal interaction"* (`arXiv:2406.01703v1`, `Kura_CCCP_24_06_03.tex`), hold unconditionally under the hypotheses stated in the paper (`phaseDiam_lt_of_lemma23`, `diam_phase_small`, `theorem_main2`, `theorem_main1`, `mainTheoremA_stronglyConnected`, `mainTheoremA_allToAll`). During formalization of the intermediate lemmas, two boundary-interval discrepancies on initial history derivatives were identified and resolved with explicit counterexamples and sharp amended statements.

---

### 1. Initial-Interval `[0, τ)` Differential Inequality in Lemma 2.3

- **Source location**: `Kura_CCCP_24_06_03.tex`, Section 2, Eq. (2.2) and the following unnumbered phase-difference display bounds (lines 260–271), Lemma 2.3 (lines 380–408), and Remark 2.2 (lines 409–417) of `arXiv:2406.01703v1`.
- **Note**:
  Eq. (1.2) (lines 192–195) assumes only $\theta_i^0 \in \mathcal{C}^1_b(-\tau, 0) \cap \mathcal{C}[-\tau, 0]$, without bounding $|\dot{\theta}_i^0(s)|$ by $R_\omega := \max_i |\Omega_i| + \kappa$ on $(-\tau, 0)$. On $[0, \infty)$, the ODE gives $|\dot{\theta}_i(t)| \le R_\omega$ for $t > 0$, so the delayed phase-lag bound $|\theta_j(t - \tau_{ij}) - \theta_j(t)| \le R_\omega \tau$ holds automatically whenever $t \ge \tau_{ij}$ (in particular for all $t \ge \tau$). For $t \in (0, \tau_{ij})$, however, $\theta_j(t - \tau_{ij}) = \theta_j^0(t - \tau_{ij})$ evaluates the prescribed initial history on $(-\tau, 0)$, where $|\dot{\theta}_j^0|$ can exceed $R_\omega$, allowing $|\theta_j(t - \tau_{ij}) - \theta_j(t)| > R_\omega \tau$ and violating the almost-everywhere differential inequality
  $$\dot{q}_\theta(t) \le D(\Omega) + 2\kappa \sin(R_\omega \tau) - \frac{2\kappa \cos(R_\omega \tau)}{(N - 1)c}\, q_\theta(t)$$
  on a positive-measure subset of $[0, \tau)$. Note that the first conclusion of Lemma 2.3 ($d_\theta(t) < \xi$ for all $t \in [0, \infty)$) still holds unconditionally because on $[0, \tau]$ the trajectory displacement from $t = 0$ is at most $2 R_\omega \tau < \zeta - D_\theta(0)$.
- **Lean counterexample**: `Papers.arxiv_2406_01703.exists_counterexample_mainStrong_Ici_zero` in `Papers/arxiv-2406.01703/InitialVelCounterexample.lean` constructs a 2-oscillator system on the complete digraph on `Fin 2` satisfying all standing and local hypotheses of Lemma 2.3 (`Digraph.IsStronglyConnected`, `IsKuramotoDelayMatrix`, `0 < κ`, `IsKuramotoInitialData`, `IsKuramotoSolution`, and all parameter inequalities) on which the differential inequality fails strictly at every $t \in (0, \tau / 2)$.
- **Amended statements**:
  - `Papers.arxiv_2406_01703.phaseDiam_lt_of_lemma23` (`Papers/arxiv-2406.01703/PhaseBound.lean`): proves $d_\theta(t) < \xi$ for all $t \ge 0$ unconditionally under the exact hypotheses of Lemma 2.3.
  - `Papers.arxiv_2406_01703.mainStrong_ae_Ici_tau` and `rmk_main_strong_Ici_tau` (`Papers/arxiv-2406.01703/PhaseBound.lean`): prove the almost-everywhere differential inequality and Grönwall bound unconditionally on $[\tau, \infty)$ (which suffices for Lemma 2.4 `diam_phase_small` with $t_* > \max(1, 2\tau)$ and for all results in Sections 3 and 4).
  - `Papers.arxiv_2406_01703.mainStrong_ae_Ici_zero` and `rmk_main_strong_Ici_zero` (`Papers/arxiv-2406.01703/PhaseBound.lean`): prove the differential inequality and Grönwall bound on the full half-line $[0, \infty)$ under the additional initial-velocity bound $|\dot{\theta}_k^0(s)| \le R_\omega$ on $(-\tau, 0)$.

---

### 2. Transition-Time Threshold `t_* > 2τ` and Block Horizon `2(γ + 1)τ` in Lemma 3.2

- **Source location**: `Kura_CCCP_24_06_03.tex`, Section 3, standing assumption $t_* > \tau$ (line 610), Definition 3.2 (lines 715–724), and Lemma 3.2 (lines 748–860) of `arXiv:2406.01703v1`.
- **Note**:
  1. Line 610 assumes only $t_* > \tau$, and the first step of the proof of Lemma 3.2 (line 756) differentiates $\omega_L$ on $[t_* - \tau_L, t_*]$ using $|\dot{\omega}_L(t)| \le 2\kappa R_\omega$. However, the differentiated second-order velocity system in Section 3 (line 600) evaluates $\omega_k(t - \tau_{Lk})$; when $t_* \in (\tau, 2\tau]$ and $t \in [t_* - \tau_L, \tau]$, the delayed argument $t - \tau_{Lk}$ falls in $(-\tau, 0]$, where $\omega_k(t - \tau_{Lk}) = \dot{\theta}_k^0(t - \tau_{Lk})$ is governed by the initial history rather than the forward bound $|\omega_k| \le R_\omega$. Consequently, a sharp localized pulse in $\theta^0$ near $0^-$ can make $\omega_L$ spike briefly on $[t_* - \tau_L, \tau]$ over a window much narrower than $\sigma := \min\{\tau_0, (M_0 - m_0) / (4\kappa R_\omega)\}$, so the claimed contraction on $[t_* + (2\gamma - 1)\tau, t_* + 2\gamma\tau]$ fails.
  2. Independently, in the inductive path propagation (lines 758 and 834–845), $i_1 \ne L$ is chosen first with $\chi_{i_1 L} = 1$ and $\tau_{i_1 L} = \tau_L$, establishing contraction of $\omega_{i_1}$ on $[\beta_L + \tau_L, \cdot] \supset [t_* + \tau, \cdot]$, and the subsequent induction runs over $2 \le n \le \gamma$ to time $[t_* + (2n - 1)\tau, \cdot]$. Because $n = 2$ already represents distance $1$ from $i_1$, $n = \gamma$ reaches only vertices at directed distance at most $\gamma - 1$ from $i_1$; vertices at distance $\gamma$ from $i_1$ (for instance $L$ itself on a directed cycle, where $\gamma = N - 1$ and $d(L, i_1) = N - 1 = \gamma$) require one additional hop to $[t_* + (2\gamma + 1)\tau, t_* + 2(\gamma + 1)\tau]$.
- **Lean counterexample**: `Papers.arxiv_2406_01703.exists_counterexample_lemma32_of_lt_two_tau` in `Papers/arxiv-2406.01703/Lemma32Counterexample.lean` constructs an explicit 2-oscillator Kuramoto solution on the complete digraph on `Fin 2` ($\gamma = 1$, $\tau = 1$, $t_* = 3/2 > \tau$) satisfying all hypotheses of Lemma 2.3, `IsKuramotoDelayMatrix`, `IsKuramotoInitialData`, `IsKuramotoSolution`, $t_* > \tau$, and $\forall t \ge t_*,\, d_\theta(t) \le d_\infty$, for which $\omega_1(5/2) > M_0 - (\Gamma / 2)(M_0 - m_0)$ on $[t_* + (2\gamma - 1)\tau, t_* + 2\gamma\tau] = [5/2, 7/2]$.
- **Amended statements**:
  - `Papers.arxiv_2406_01703.repaired_lemma32` (`Papers/arxiv-2406.01703/StronglyConnectedSync.lean`): under $t_* > 2\tau$ (supplied unconditionally by Lemma 2.4 `diam_phase_small`, with no extra hypothesis on $\dot{\theta}^0$), proves the two-sided velocity contraction on $[t_* + (2\gamma + 1)\tau, t_* + 2(\gamma + 1)\tau]$ across all $\gamma + 1$ hops (and without requiring the $0 < m_0$ translation shift).
  - `Papers.arxiv_2406_01703.theorem_main2` (`Papers/arxiv-2406.01703/StronglyConnectedSync.lean`): proves Theorem 3.1 unconditionally under the paper's exact hypotheses by iterating `repaired_lemma32` on blocks of length $2(\gamma + 1)\tau$.

## Source & Attribution

- **Title**: *Asymptotic synchronization of Kuramoto oscillators with time delay and non-universal interaction*
- **Author(s)**: Conor Carty, Young-Pil Choi, Chiara Cicolani, Cristina Pignotti
- **Copyright**: Copyright © 2024 Conor Carty, Young-Pil Choi, Chiara Cicolani, Cristina Pignotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.01703 (`arXiv:2406.01703v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations reside inside `namespace Papers.arxiv_2406_01703` and rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems or open-conjecture hypotheses.

Every formalizable definition, remark, intermediate lemma, and theorem across Sections 1–4 (together with the directed-cycle graph family of Section 5.2) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Digraph (Fin N)`, `Digraph.IsStronglyConnected`, `Digraph.dist`, `Digraph.diam`, `Digraph.outDegree`, `TauCeti.ArrowWalk`, and `ODE.IsGlobalRetardedSol`):

1. **Global classical well-posedness and phase confinement (Sections 1–2)**:
   - History-Lipschitz global existence and uniqueness (`existsUnique_kuramotoSolution`) for time-delayed Kuramoto oscillators on arbitrary finite digraphs with continuous initial histories on `[-\tau, 0]`, and instantaneous oscillator velocities `kuramotoVel` (`\omega_i(0) := \lim_{t \to 0^-} \dot{\theta}_i(t)`).
   - Ha–Li–Zhang convex-combination ensembles (`upperEnsemble`, `lowerEnsemble`, `qFunc`), monotone neighbor-sine bounds (`min_index_upper`, `min_index_lower`), and the two-sided phase-diameter equivalence `(1 - 2/\eta)\, d_\theta \le q_\theta \le d_\theta` (`mul_vecDiam_le_qFunc`, `qFunc_le_vecDiam`).
   - Unconditional global phase-diameter bound `d_\theta(t) < \xi` for all `t \ge 0` (`phaseDiam_lt_of_lemma23`), Rademacher almost-everywhere differential inequalities and exponential Grönwall bounds (`mainStrong_ae_Ici_tau`, `mainStrong_ae_Ici_zero`, `rmk_main_strong_Ici_tau`, `rmk_main_strong_Ici_zero`), and eventual quarter-circle confinement `d_\theta(t) \le d_\infty` for `t \ge t_* > \max(1, 2\tau)` (`diam_phase_small`).
2. **Asymptotic complete frequency synchronization on strongly connected digraphs (Section 3)**:
   - Second-order differentiated velocity dynamics (`kuramotoVelDeriv`, `hasDerivAt_kuramotoVel_of_maxDelay_lt`), cosine lower bound `\xi_* > 0` (`xiStar_pos`, `xiStar_le_cos_delayed_sub`), and backward delay-window velocity trapping (`vel_mem_Icc_of_lemma31`, `vel_mem_Icc_of_remark32`).
   - Multi-hop path contraction along shortest directed paths up to digraph depth `\gamma = G.\mathrm{diam}` (`repaired_lemma32`) and asymptotic complete frequency synchronization `\lim_{t \to \infty} d_\omega(t) = 0` (`theorem_main2`, `mainTheoremA_stronglyConnected`).
3. **Exponential complete frequency synchronization on all-to-all digraphs (Section 4)**:
   - Shifted window velocity diameters `D_\omega^*(n)` (`dωStar`), uniform trapping and Grönwall comparison estimates (`lemma41_vel_trapping`–`lemma45_dω_le_mul_dωStar`), and global exponential velocity-diameter decay `d_\omega(t) \le \mathcal{C} e^{-\tilde{\gamma} t}` for all `t \ge 0` (`theorem_main1`, `mainTheoremA_allToAll`).
4. **Intended-domain non-vacuity and boundary counterexamples**:
   - Concrete 3-oscillator witnesses with distinct natural frequencies, positive edge delays, and distinct initial phases jointly satisfying all hypotheses on both `directedCycleDigraph 3` (`exists_lemma23_witness_directedCycle`) and the all-to-all digraph on `Fin 3` (`exists_lemma23_witness_allToAll`).
   - Explicit 2-oscillator counterexamples documenting two initial-interval / transition-time boundary subtleties in Lemmas 2.3 and 3.2 (see `## Formalization Notes`).

Section 5 otherwise reports numerical JiTCDDE Python simulations and plots illustrating parameter regimes outside the analytical bounds and is outside the scope of theorem formalization.

## Section-to-Module Mapping

| Source Section (`arXiv:2406.01703v1`) | Lean Module | Principal Contents |
|:--- |:--- |:--- |
| Sections 1, 2, 4, 5.2 | `Papers/arxiv-2406.01703/DigraphDepth.lean` | `influenceNeighbors`, `adjIndicator`, `IsRoot`, `IsGeneralRoot`, `dist_le_pred`, `diam_le_pred`, `diam_pos`, `exists_adj_dist_eq_add_one`, `IsAllToAll`, `directedCycleDigraph` (atop `Digraph.IsStronglyConnected`, `Digraph.dist`, `Digraph.diam`, `Digraph.outDegree`) |
| Section 2 (Algorithm `𝒜`, Remark 2.1, Lemma 2.2) | `Papers/arxiv-2406.01703/EnsembleAlg.lean` | `ensemble`, `vecDiam`, `upperCoeff`, `lowerCoeff`, `upperEnsemble`, `lowerEnsemble`, `permQ`, `qFunc`, `mul_vecDiam_le_qFunc`, `qFunc_le_vecDiam` |
| Section 2 (Lemma 2.1) | `Papers/arxiv-2406.01703/MonotoneInteraction.lean` | `lowerNeighborSin`, `upperNeighborSin`, `barK`, `underK`, `min_index_upper`, `min_index_lower` |
| Sections 1–2 (Eqs. (1.1)–(1.2), Def. 1.1, Eq. (2.1)) | `Papers/arxiv-2406.01703/System.lean` | `IsNonnegDelayMatrix`, `IsKuramotoDelayMatrix`, `maxDelay`, `kuramotoRHS`, `IsKuramotoInitialData`, `IsKuramotoSolution`, `existsUnique_kuramotoSolution`, `kuramotoVel`, `phaseDiam`, `velDiam`, `natFreqDiam`, `initPhaseDiam`, `initVelDiam`, `IsCompleteFreqSync`, `velBound` |
| Section 2 (Steps II–III of Lemma 2.3) | `Papers/arxiv-2406.01703/PhaseBoundVel.lean` | `kuramotoC`, `maxNatFreq`, `minNatFreq`, `upperEnsemble_vel_le`, `lowerEnsemble_last_vel_ge`, `pointwise_permQ_vel_le` |
| Section 2 (Lemma 2.3, Remark 2.2, Lemma 2.4) | `Papers/arxiv-2406.01703/PhaseBound.lean` | `phaseDiam_lt_of_lemma23`, `mainStrong_ae_Ici_tau`, `mainStrong_ae_Ici_zero`, `rmk_main_strong_Ici_tau`, `rmk_main_strong_Ici_zero`, `diam_phase_small` |
| Section 2 (Lemma 2.3 boundary analysis) | `Papers/arxiv-2406.01703/InitialVelCounterexample.lean` | `exists_counterexample_mainStrong_Ici_zero` |
| Sections 3–4 (second-order velocity ODE, Remark 3.1, trapping) | `Papers/arxiv-2406.01703/VelTrapping.lean` | `kuramotoVelDeriv`, `hasDerivAt_kuramotoVel_of_maxDelay_lt`, `abs_kuramotoVelDeriv_le`, `xiStar`, `exp_gronwall_upper`, `tauOut`, `tauMin`, `windowMaxVel`, `windowMinVel`, `vel_trapping_on_Icc` |
| Section 3 (Defs. 3.1–3.2, Lemma 3.1, Rem. 3.2, Lemma 3.2, Thm. 3.1) | `Papers/arxiv-2406.01703/StronglyConnectedSync.lean` | `blockMaxVel`, `blockMinVel`, `vel_mem_Icc_of_lemma31`, `vel_mem_Icc_of_remark32`, `velContractSigma`, `velContractGamma`, `repaired_lemma32`, `theorem_main2` |
| Section 3 (Lemma 3.2 boundary analysis) | `Papers/arxiv-2406.01703/Lemma32Counterexample.lean` | `exists_counterexample_lemma32_of_lt_two_tau` |
| Section 4 (Lemmas 4.1–4.5, Remark 4.1, Thm. 4.1) | `Papers/arxiv-2406.01703/AllToAllSync.lean` | `dθStar`, `dωStar`, `allToAllMaxVel`, `allToAllMinVel`, `lemma41_vel_trapping`, `lemma42_vel_sub_le_dωStar`, `dωStar_succ_le`, `lemma43_vel_sub_exp`, `lemma43_vel_sub_two_tau`, `lemma44_dωStar_succ`, `lemma45_dω_le_mul_dωStar`, `theorem_main1` |
| Section 1 (Main Theorem A) & witnesses | `Papers/arxiv-2406.01703/MainTheorems.lean` | `mainTheoremA_stronglyConnected`, `mainTheoremA_allToAll`, `exists_lemma23_witness_directedCycle`, `exists_lemma23_witness_allToAll` |
| Root export | `Papers/arxiv-2406.01703.lean` | Re-exports all modules of `Papers.arxiv_2406_01703` |
