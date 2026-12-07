# Application of Stochastic Control Algorithms for the Improvement of the Electron Injection Efficiency of BESSY II

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, algorithms, physical derivations, and stochastic control models from Alexander Schuett's Master's thesis preprint *Application of Stochastic Control Algorithms for the Improvement of the Electron Injection Efficiency of BESSY II* (`arXiv:2405.08824v1`).

## Formalization Notes

All citations refer to the compiled text of `main.tex` (`arXiv:2405.08824v1`, up to `\end{document}` at line 2378). Every discrepancy below is documented alongside a compiling Lean counterexample theorem and the amended formulation proved under standard Lean axioms.

1. **Section 2.2, Algorithm 1 (`\label{alg:backward_induction}`, `main.tex` line 512 — terminal value initialization)**
   - **Note**: Line 512 writes the initialization as $V_N = g$, omitting the horizon discount factor $\beta^N$ present in Definition `\label{def:policy_reward}` (line 298), Theorem `\label{thm:reward_iteration}` (line 323), Theorem `\label{thm:verification}` (line 380), and the Structure Theorem (lines 459, 497). Whenever $\beta \in (0, 1)$ and $g \not\equiv 0$, $V_N(x) = \beta^N g(x) \neq g(x)$.
   - **Counterexample**: [`backwardInduction_terminal_vs_g_counterexample`](Papers/arxiv_2405_08824/BellmanOptimality.lean) (`N = 1`, `E = ℝ`, `β = 1/2`, `g ≡ 1`).
   - **Formalization**: `backwardInductionVal` initializes `backwardInductionVal (Fin.last M.N) x = ((M.β ^ M.N * M.g x : ℝ) : EReal)` (`backwardInductionVal_last`, `backwardInductionVal_eq_valueFunction`).

2. **Section 2.3.2 (`main.tex` lines 597–603 — Temporal Difference batch vs. incremental update)**
   - **Note**: Line 597 defines $W_M^\pi(n, x)$ in terms of $W_M^\pi(n + 1, \cdot)$ (and writes dummy index $k$ instead of $n$ from line 591), and line 602 asserts $W_{M+1}^\pi(n, x) = W_M^\pi(n, x) + \frac{1}{M+1}(\beta^n r(x, f(x)) + W_M^\pi(n + 1, X_{n+1}^{m+1}) - W_M^\pi(n, x))$. When $n + 1 < N$ and $W_{M+1}^\pi(n + 1, \cdot) \neq W_M^\pi(n + 1, \cdot)$ on the first $M$ sample trajectories, the right-hand side differs from the $(M + 1)$-sample average defining $W_{M+1}^\pi(n, x)$.
   - **Counterexample**: [`td_literal_update_counterexample`](Papers/arxiv_2405_08824/ActorCritic.lean) on a 2-step MDP over `Fin 2`.
   - **Formalization**: `tdBatchEstimate_succ_eq_tdIncrementalStep` establishes the incremental identity for a fixed continuation estimator `WNext : E → ℝ`, and `tdBatchEstimate_succ_diff_identity` states the exact difference identity when the continuation shifts from `WNext` to `WNext'`.

3. **Section 2.4.2, Algorithm 3 (`\label{alg:td3}`, `main.tex` line 779 — delayed-update modulus condition)**
   - **Note**: Line 779 writes `\If{$t\;\mathrm{mod}\;d$}` without `= 0`, whereas line 748 specifies that actor and target updates execute after a fixed number $d \in \mathbb{N}$ of critic updates (`d ∣ t`, i.e., `t mod d = 0`). Under nonzero truthiness (`t % d ≠ 0`), updates are skipped on multiples of $d$ and suppressed completely when $d = 1$. (Additionally, lines 746, 752, and 776 write `s_t` or omit the argument `(s_{i+1})` when evaluating target policy $\pi^{\theta^{\pi'}}$.)
   - **Counterexample**: [`td3_delay_mod_one_counterexample`](Papers/arxiv_2405_08824/ActorCritic.lean) (`∀ t : ℕ, 1 ∣ t ∧ ¬ (t % 1 ≠ 0)`).
   - **Formalization**: `td3Step` and `td3Run` guard actor and target updates with `d ∣ (step + 1)` (`td3Step_active_of_dvd`, `td3Step_delayed_of_not_dvd`).

4. **Section 2.4.3, Definition 8 (`\label{defn_cnn}`, `main.tex` line 860 — CNN flattening codomain)**
   - **Note**: Line 860 writes $\Phi^{(n)} \colon \mathbb{R}^{d_n, d_n'} \to \mathbb{R}^{d_{n-1} \cdot d_{n-1}'}$ for the vectorization layer, using the preceding layer dimensions $(d_{n-1}, d_{n-1}')$ rather than $(d_n, d_n')$; whenever prior layers reduce spatial size, $\mathbb{R}^{d_n \cdot d_n'}$ and $\mathbb{R}^{d_{n-1} \cdot d_{n-1}'}$ have different dimensions.
   - **Counterexample**: [`cnn_flatten_codomain_dim_mismatch`](Papers/arxiv_2405_08824/NeuralNetworks.lean) (`IsEmpty (Fin 3 × Fin 3 ≃ Fin (5 * 5))` for Example `\label{ex:convNN}`).
   - **Formalization**: `cnnFlatten2D` and `cnnFlatten3D` map into `EuclideanSpace ℝ (Fin (d * d'))` and `EuclideanSpace ℝ (Fin (c * (d * d')))`.

5. **Section 3.2.1, Eq. `(3.6)` (`\label{physik_6}`, `main.tex` lines 1322–1328 — Ampère magnetic flux density)**
   - **Note**: Lines 1322–1326 assert equivalence between $I = \frac{1}{\mu_0} B_{\varphi_0} 2\pi r$ and $B_{\varphi_0} = \mu_0 \frac{I}{2\pi r} l$, with an extraneous undefined factor $l$ on the right-hand side; the two equations are inconsistent whenever $I \neq 0$ and $l \neq 1$.
   - **Counterexample**: [`wire_ampere_flux_literal_counterexample`](Papers/arxiv_2405_08824/KickerPhysics.lean) (`μ₀ = 1`, `r = 1`, `I = 2π`, `Bφ = 1`, `l = 2`).
   - **Formalization**: `wire_ampere_flux_iff` proves the exact equivalence `I = (1 / μ₀) * Bφ * (2π r) ↔ Bφ = μ₀ * I / (2π r)`, while `wire_ampere_flux_length` multiplies both sides consistently by `l`.

6. **Section 4.2, Model 1 (`\label{rem:mdp_explanation}`, `main.tex` lines 1700–1788 — distribution-history MDP)**
   - **Discrepancy (a) — Covariance noise symmetry and positivity (`L1708, L1711`)**: $\Sigma_{t+1} = \mathcal{T}^\Sigma(\tilde a_t(1-k_t), \mu_t, \Sigma_t) + \varepsilon_t^\Sigma$ with unconstrained entrywise Gaussian noise $\varepsilon_t^\Sigma$ in $\mathbb{R}^{2,2}$ can yield non-symmetric or non-positive-definite matrices outside the domain of the 2D normal density (`L1671`, `L1782`).
   - **Discrepancy (b) — History slot count and shifted indexing (`L1700, L1713, L1731`)**: Line 1700 restricts $m \in \{0, \dots, 999\}$ ($1000$ entries) and line 1713 defines $s_{t+1}$ starting at $(\mu_1, \Sigma_1, k_1)$ (omitting round $0$ and yielding $999$ entries for $t < 999$), conflicting with $s_{1000}$ and line 1731's $1001$-times truncated density.
   - **Discrepancy (c) — Truncation count (`L1782` vs. `L1731, L1749, L1758`)**: Line 1782 writes $\mathcal{T}^g(s_t) \coloneqq f^t(\dots)$ ($t$ truncations), whereas lines 1731, 1749, and 1758 apply $t + 1$ half-space truncations starting with $f^1$ in round $0$.
   - **Counterexamples**: [`distCovNoise_not_symm_posDef_counterexample`](Papers/arxiv_2405_08824/InjectionModels.lean), [`distStateSlotCount_counterexample`](Papers/arxiv_2405_08824/InjectionModels.lean), and [`distTruncatedCount_zero_counterexample`](Papers/arxiv_2405_08824/InjectionModels.lean).
   - **Formalization**: `DistHistoryState := Fin 1001 → Option DistRoundEntry` records all visited rounds without dropping round `0`, and `distTruncatedDensity` applies `truncNormalIter (t.val + 1)` guarded by `{S | S.PosDef}.indicator`.

7. **Section 4.2.1, Model 2 (`\label{subsec:sing_elec}`, `main.tex` lines 1800, 1809, 1822 — round counter overflow)**
   - **Note**: Line 1800 restricts the round coordinate to $\{0, \dots, 1000\}$, line 1822 sets $r_0 = 1$, and line 1809 updates $r_{t+1} = r_t + 1$ for $t \in \{0, \dots, 999\}$, producing $r_{1000} = 1001 \notin \{0, \dots, 1000\}$.
   - **Counterexample**: [`singleElectron_round_overflow_counterexample`](Papers/arxiv_2405_08824/InjectionModels.lean) (`Nat.succ^[1000] 1 ∉ Set.Icc 0 1000`).
   - **Formalization**: `singleElectronStep` clamps the round counter via `⟨min (r.val + 1) H, _⟩` within `Fin (H + 1)`.

8. **Sections 4.2.2–4.2.3 vs. Section 5.1.1 (`main.tex` lines 1880–1887, 1948–1952, 2044 — initial covariance vs. standard deviations)**
   - **Note**: Sections 4.2.2 and 4.2.3 set the initial electron covariance matrix to $\Sigma = \mathrm{diag}(0.00112, 6.29 \cdot 10^{-5})$ while explicitly referencing Section 5.1.1 (`L1887`), where Section 5.1.1 (`L2044`) gives $\sigma_x = 0.00112\,\mathrm{m}$ and $\sigma_{p_x} = 6.29 \cdot 10^{-5}\,\mathrm{rad}$ as standard deviations rather than variances ($\sigma_x^2, \sigma_{p_x}^2$).
   - **Counterexample**: [`bessyInitialCov_ne_sq_std_counterexample`](Papers/arxiv_2405_08824/InjectionModels.lean) (`bessyInitialCov ≠ bessyInitialCovFromStd`).
   - **Formalized representation**: `thousandInitialMeasure` preserves Chapter 4's literal `bessyInitialCov`, while `bessyInitialCovFromStd` provides the variance-consistent diagonal covariance `Matrix.diagonal ![initialBeamStdX ^ 2, initialBeamStdPx ^ 2]`.

9. **Section 4.2.3, Model 4 (`\label{subsec:1000_elec_1step}`, `main.tex` lines 1907, 1922, 1934, 1944 — initial hidden state arity and schedule indexing)**
   - **Note**: Line 1907 defines $E_Y \coloneqq (\mathbb{R}^2 \times \{0,1\})^{1000}$, whereas line 1944 writes $s_0 = (((x_l, p_{x,l}), 0)_{l=1}^{1000}, 0) \in E_Y$ with an extraneous trailing latch component; additionally, line 1922 specifies $a_t = 0$ for $t \in \{0, \dots, 1000\} \setminus \{r\}$ (1001 rounds rather than the 1000 rollout steps `0..999` yielding $\tilde s_{1000}$), and line 1934 writes $\mu_{t+1}$ inside the time-$t$ observable definition.
   - **Counterexample**: [`oneStep_initial_state_dimension_mismatch`](Papers/arxiv_2405_08824/InjectionModels.lean) (`(c, false) ≠ (c, true) ∧ (c, false).1 = (c, true).1`).
   - **Formalization**: `oneStepThousandElectronPOMDP` projects initial states onto `OneStepHidState = ElectronCloud` via `Prod.fst` and executes 1000 rollout steps via `Fin 1000` indexing in `oneStepActionSchedule`.

## Source & Attribution

- **Title**: *Application of Stochastic Control Algorithms for the Improvement of the Electron Injection Efficiency of BESSY II*
- **Author(s)**: Alexander Schuett
- **Copyright**: Copyright © 2024 Alexander Schuett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08824 (`arXiv:2405.08824v1`); arXiv physics.acc-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Every compiled mathematical definition, theorem, lemma, algorithm recursion, analytical derivation, and worked example in Chapters 2–5 of `main.tex` (`arXiv:2405.08824v1`), covering finite-horizon MDPs, Bellman optimality, temporal-difference and actor-critic foundations, universal approximation and convolutional layers, partially observable MDPs, Gaussian-process and TPE Bayesian hyperparameter search, BESSY II kicker physics, iterated half-space truncated 2D normal distributions, all four BESSY II stochastic control models, and the fast simulation interpolation, quartic-exponential survival, early-stopping value invariance, action-adaptation, and reward-shaping results.
- **Non-theorem empirical content**: Empirical training runs, TD3 benchmark heatmaps, and particle-tracking (`thscsi`) / FEM simulation timings plotted in Sections 3.3.2–3.3.3 and 5.2 (`main.tex` lines 1608–1632 and 2141–2314) are numerical experimental outputs rather than mathematical claims; the mathematical objects underlying those experiments (the ReLU convolutional histogram encoder, noise standard deviations, 4-corner inverse-distance grid interpolation, quartic-exponential survival model, early-stopping MDP reduction, quartic deadzone map, and shaped running reward) are all formalized.

## Module Map

Root export module: [`Papers/arxiv_2405_08824.lean`](Papers/arxiv_2405_08824/) (`Papers.arxiv_2405_08824`).

| Module | Sections (`main.tex`) | Mathematical Contents |
|:--- |:--- |:--- |
| [`MarkovDecisionProcess.lean`](Papers/arxiv_2405_08824/MarkovDecisionProcess.lean) | Ch. 2 §§2.1–2.2 (`L228–353`) | `FiniteHorizonMDP`, trajectory space, decision rules and policies, `condPathKernel` & `pathMeasure` existence/uniqueness, upper-reward integrability `(A_N)`, `policyValue`, `valueFunction`, `reward_iteration`, and real-valued `reward_iteration_real`. |
| [`BellmanOptimality.lean`](Papers/arxiv_2405_08824/BellmanOptimality.lean) | Ch. 2 §2.2 (`L355–544`) | `bellmanActionValue`, `bellmanOp`, `IsBellmanSolution`, Verification Theorem (`verification_le`, `verification_eq_and_optimal`), Structure Assumption `(SA_N)`, finite-action bounded-above instantiation, concrete continuous-state `dampedQuadraticMDP` witness, Structure Theorem & backward induction, `policyQ`, `optimalQ`, and `Q`-Bellman optimality (`optimalQ_bellman`). |
| [`ActorCritic.lean`](Papers/arxiv_2405_08824/ActorCritic.lean) | Ch. 2 §§2.3–2.4.2 (`L551–797`) | Monte Carlo estimator (`monteCarloEstimate`, unbiasedness, variance decay, convergence in probability), TD one-step expectation & incremental update (plus continuation-shift identity), Policy Improvement Theorem (`policy_improvement`), fixed-point optimality of policy iteration, DDPG/TD3 losses, target smoothing (`td3SmoothedTargetAction`), `ddpgStep`/`ddpgRun` and delayed `td3Step`/`td3Run` loops, DPG chain rule (`dpg_chain_rule`), Polyak target contraction, and Thrun–Schwartz overestimation bias. |
| [`NeuralNetworks.lean`](Papers/arxiv_2405_08824/NeuralNetworks.lean) | Ch. 2 §2.4.3 (`L798–930`) & §§4.2.2, 5.2.2–5.2.3 | Multi-layer feedforward networks (`feedforwardMLPSpec`, `evalFeedforwardMLP`), `Real.relu`, `general_approximation_dense`/`_uniform` & ReLU specializations, odd-window border-cropped 2D/3D CNN layers (`cnnActivation2D`, `cnnMaxPool2D`, `cnnConv2D`, `cnnFlatten2D`), general valid strided 2D/3D CNN layers (`cnnValidConv2D`/`3D`, `cnnValidMaxPool2D`/`3D`), exact 4-conv 2-maxpool `cnn_used` encoder (`evalHistogramReLUCNN`), and worked `5 × 5` Example (`cnnMaxPool2D_exampleConvMatrix`, `cnnConv2D_exampleConvMatrix`). |
| [`KickerPhysics.lean`](Papers/arxiv_2405_08824/KickerPhysics.lean) | Ch. 2 §2.5 (`L932–963`), Ch. 3 (`L1205–1553`), & Ch. 4 §4.2 (`L1668–1811`) | `PartiallyObservableMDP` & `ObsPolicy`, `obsPathMeasure` disintegration, `obsProj`/`hidProj` initial laws; `lorentzForce`, `thinLensKick`, circular Ampere flux equivalence (`wire_ampere_flux_iff`, `wire_ampere_flux_literal_counterexample`), eddy-current perfect-conductor limit (`eddy_perfect_conductor_tendsto`), mirror line-current boundary cancellation (`mirror_wire_normalField_cancel`), optimal kicker strength (`optimalKickerStrength` & `[-1, 1]` realizability); iterated half-space truncated 2D normal distributions (`truncNormal1`, `truncNormalIter`, integrability, `[0, 1]` mass, and strict sub-normalization `integral_truncNormal1_lt_one`); shared kicker latch & septum predicates. |
| [`HyperparameterSearch.lean`](Papers/arxiv_2405_08824/HyperparameterSearch.lean) | Ch. 2 §2.6 (`L970–1176`) | Stochastic hyperparameter minimization, `smboRun`/`smboHistory`/`smboBestLoss`, `expectedImprovementIntegral` & bridge to `ProbabilityTheory.expectedImprovement`, `featureDesignMatrix`, Bayesian Gaussian process posterior & predictive Gaussian law (`gpPosterior_bayes_density`, `hasLaw_gpPredictive`), `polyFeatureMap`, `IsMeanCovGaussianProcess` characterization, TPE Expected Improvement closed forms & `g(x) / l(x)` ranking equivalence (`tpe_expectedImprovement_le_iff_ratio_ge`), and joint non-vacuity witness. |
| [`FastSimulation.lean`](Papers/arxiv_2405_08824/FastSimulation.lean) | Ch. 5 §5.1 (`L2000–2139`) | BESSY II noise & initial-beam standard deviations (`simulationNoiseStd_pos`), 4-corner inverse-normalized-distance Euclidean grid interpolation (`cornerWeights`, continuity, distance-reversal monotonicity, `gridInterpolateStep`), quartic-exponential survival model (`kickerSurvivalCountApprox`, `kickerSurvivalProbApprox`, `multiElectronExpectedSurvival`), passive post-kick sets & early-stopping MDP value equivalence (`IsPostKickPassiveSet`, `policyValue_eq_of_mem_passiveSet`, `policyValue_kick_shortcut`, `earlyStopped`, `policyValueReal_earlyStopped`, `exists_phaseSpacePostKickMDP`), `quarticActionMap`, `deadzoneAction`, and `shapedRunningReward`. |
| [`InjectionModels.lean`](Papers/arxiv_2405_08824/InjectionModels.lean) | Ch. 4 §4.2 (`L1694–1968`) & Ch. 5 §§5.1.2.2, 5.2.2–5.2.3 | All four BESSY II control models (`distributionInjectionMDP`, `singleElectronMDP`, `thousandElectronPOMDP`, `thousandElectronReLUCNNPOMDP`, `oneStepThousandElectronPOMDP`, `oneStepThousandElectronReLUCNNPOMDP`), `(A_N)` integrability proofs, `bessyInitialCovFromStd`, Bernoulli fractional-round unbiasedness (`bernoulliRoundPMF_expectation`), concrete `IsPostKickPassiveSet` / early-stopping equivalences, and compiling counterexamples for Model 1–4 statement discrepancies. |

Supporting reusable library module added under `PaperLib/`:

- `PaperLib.Analysis.Approximation.ShallowNetwork.UniversalApproximation` (`PaperLib/Analysis/Approximation/ShallowNetwork/UniversalApproximation.lean`): Leshno–Lin–Pinkus–Schocken Tauber–Wiener equivalence for continuous non-polynomial activations (`Real.isTauberWiener_iff_not_polynomial_of_continuous`), vector-valued single-hidden-layer MLP universal approximation (`ShallowNetwork.dense_mlp_realize_of_continuous_not_polynomial`), `Real.not_polynomial_relu`, positive multi-output ReLU witness, and polynomial non-density sharpness, proved under standard Lean axioms.
