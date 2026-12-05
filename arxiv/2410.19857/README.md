# Co-evolutionary Control of a Class of Coupled Mixed-Feedback Systems (`arXiv:2410.19857v2`)

This directory contains a Lean 4 formalization of *Co-evolutionary control of a class of coupled
mixed-feedback systems* (`arXiv:2410.19857v2`, updated 2025-02-04) by Luis Guillermo
Venegas-Pineda, Hildeberto Jardón-Kojakhmetov, and Ming Cao. All definitions, lemmas, propositions,
theorems, and counterexamples are formalized inside `namespace Papers.arxiv_2410_19857` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Co-evolutionary control of a class of coupled mixed-feedback systems*
- **Author(s)**: Luis Guillermo Venegas-Pineda, Hildeberto Jardón-Kojakhmetov, Ming Cao
- **Copyright**: Copyright © 2024–2025 Luis Guillermo Venegas-Pineda, Hildeberto Jardón-Kojakhmetov, Ming Cao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19857 (`arXiv:2410.19857v2`); arXiv eess.SY (submitted 2024-10-22, updated 2025-02-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

In `arXiv:2410.19857v2`, the authors revised the manuscript structure so that Section 2 introduces
both direct integral controllers (`Proposition \ref{prop:u_ideal}` and `Proposition
\ref{prop:u_hebbian}`) and Section 3 embeds them into the co-evolutionary network `\eqref{eq:oneC}`
via `\eqref{eq:ideal_implementation}`–`\eqref{eq:ai}` and `\eqref{eq:hebbian_implementation}`
(resolving the earlier `v1` Proposition 3.1 deadzone and Equation `(12)` $x_c^2$-factor issues).
All analytical definitions, propositions, and applications of `arXiv:2410.19857v2` are formalized
below under standard Lean axioms, with the following technical notes:

1. **Isolated node Hopf bifurcation threshold (`Remark \ref{rem:hopf}`, `main.tex:110-112`,
   `arXiv:2410.19857v2`)**:
   `Remark \ref{rem:hopf}` states that the isolated node `\eqref{eq:mixed}` undergoes a supercritical
   Hopf bifurcation at $\alpha^* = 1 / S'(0)$ and converges to a limit cycle for $\alpha >
   \alpha^*$. Exact Fréchet linearization at $(0, 0)$ (`hasFDerivAt_isolatedNodeRHS_zero`) yields
   Jacobian trace $\alpha S'(0) - 1 - \varepsilon$ and determinant $\varepsilon(2 - \alpha
   S'(0))$, so for $0 < \varepsilon < 1$ the true zero-trace Hopf crossing occurs at $\alpha = (1
   + \varepsilon) / S'(0)$ (`isolatedNode_hopf_threshold`), while the origin remains linearly
   asymptotically stable for all $\alpha < (1 + \varepsilon) / S'(0)$
   (`isolatedNode_origin_stable_below_hopf`) and globally Lyapunov-stable at $\alpha = 1 /
   \tanh'(0) = 1$ (`isolatedNode_tanh_lyapunov_at_crit_fast`). In
   `Papers/arxiv_2410_19857/Errata.lean`,
   `Papers.arxiv_2410_19857.rem_hopf_alpha_star_global_exp_stable` ($\varepsilon = 1/2$, $\alpha =
   9/8 > 1$) and `Papers.arxiv_2410_19857.rem_hopf_alpha_star_forall_eps_global_exp_stable` (for
   every $\varepsilon \in (0, 1)$ and $\alpha = 1 + \varepsilon / 4 > 1$) prove under standard Lean
   axioms that every trajectory decays exponentially to $(0, 0)$ and construct explicit nontrivial
   global trajectories from $(1, 0)$ via `exists_isStaticNetworkSolution` converging exponentially to
   $(0, 0)$ rather than to a limit cycle. No downstream theorems or propositions in `arXiv:2410.19857v2`
   depend on `Remark \ref{rem:hopf}` (`Downstream results not formalized: None.`).
2. **Printed product typography in `\eqref{eq:controlfull}` and `\eqref{eq:Fi}` (`main.tex:283,
   290`, `arXiv:2410.19857v2`)**:
   In the simplified displays of `\eqref{eq:controlfull}` (`main.tex:283`) and `\eqref{eq:Fi}`
   (`main.tex:290`), a `+` sign is omitted between $\beta_r A_{ij}^r \tilde{x}_j$ and $(\beta_r
   A_{ij}^r - \beta_p A_{ij}^p) x_j$. The formalization uses the algebraically exact expansion from
   `main.tex:280-281` (`forcingTerm`), proved to cancel the reference and plant sigmoid inputs
   (`staticFastInput_ref_sub_plant_eq_forcingTerm`), while
   `Papers.arxiv_2410_19857.eq_controlfull_missing_plus_counterexample` witnesses with strictly
   positive parameters ($\alpha_r = 2, \alpha_p = 1, \beta_r = 2, \beta_p = 1, A_r = A_p = 1$) that
   the literal printed product evaluates to $5 \neq 6$ and fails to cancel the sigmoid input.
3. **Sign reversal in printed `\eqref{eq:ai2}` (`main.tex:737`, `arXiv:2410.19857v2`)**:
   Differentiating $u_i = a_i x_c$ via the product rule under `\eqref{eq:u_hebbian}` yields
   $\dot{a}_i = (\tau(-\lambda a_i x_c + k \tilde{x}_i) - a_i \dot{x}_c) / x_c$
   (`coevHebbian_direct_subst_identity`), the exact negative of the printed expression $(a_i
   \dot{x}_c - \tau(-\lambda a_i x_c + k \tilde{x}_i)) / x_c$ in `\eqref{eq:ai2}` (verified by
   `coevHebbian_eq_ai2_sign_mismatch` and `Papers.arxiv_2410_19857.eq_ai2_sign_counterexample`).
4. **Co-evolutionary deadzone boundary (`main.tex:692-717`) and ultimate-bound conventions
   (`main.tex:306, 473, 497`)**:
   - In Section 3 (`main.tex:717`), exact cancellation $a_i^* x_c = F_i$ holds in the active regime
     $|x_c| \ge \delta$ (`coevIdeal_active_limsup_le`, `coevIdeal_active_limsup_isBigO`), while
     `coevIdeal_piecewise_bound` captures the general piecewise dynamics across all $x_c \in
     \mathbb{R}$. Inside $|x_c| < \delta$, `coevIdeal_deadzone_nonzero_residual`,
     `coevIdeal_deadzone_closedLoop_counterexample`, and
     `coevIdeal_zero_deadzone_closedLoop_counterexample` verify persistent nonzero tracking error at
     deadzone equilibria (satisfying all standing hypotheses $0 < \alpha_r, 0 < \alpha_p, 1 <
     \alpha_c, 0 < \beta_r, 0 < \beta_p, 0 < \varepsilon < 1$, nonzero $A_p, A_r$) independent of
     $\tau_c > 0$.
   - For oscillating references $(X, Y)$, `Proposition \ref{prop:u_ideal}` (`main.tex:306`) and
     `Proposition \ref{prop:u_hebbian}` (`main.tex:473`) are formalized in standard ultimate-bound
     (`Filter.limsup`) form (`prop_u_ideal_norm_limsup_isBigO`,
     `prop_u_hebbian_norm_limsup_isBigO`), alongside conditional limit specializations
     (`prop_u_ideal_tendsto_isBigO`, `prop_u_hebbian_tendsto_isBigO`) whenever $\lim_{t \to \infty}
     \|e_X(t)\|$ exists. On `main.tex:497`, the text prints `\eqref{Eq:ClosedLoop_Ideal}` in the
     boundedness remark for `\eqref{eq:u_hebbian}` where `\eqref{Eq:ClosedLoop_General}` is
     intended; `HebbianController.lean` derives state boundedness directly from
     `IsHebbianClosedLoopSolution`.
   - Figures 2–9 are empirical numerical ODE simulation plots; all analytical formulas, network
     constructions, time-varying modulations, parameter-mismatch bounds, and 5-node benchmark
     witnesses are formalized in Lean.

## Mathematical Scope & Overview

The paper studies a $2n$-dimensional fast-slow mixed-feedback network with locally odd sigmoid
activation $S$ (instantiated by `Real.tanh`), together with two integral controllers (an ideal
nonlinearity-canceling law $\dot{u}_i = k_i (F_i - u_i)$ and a local leaky Hebbian law $\dot{u}_i =
\tau(-\lambda u_i + k \tilde{x}_i)$) and their co-evolutionary edge-weight implementations on a
single-node mixed-feedback controller $(x_c, y_c)$ with couplings $a_i x_c$:

- **Section 2 (`Papers/arxiv_2410_19857/Defs.lean`)**: Static mixed-feedback network ODE
  `\eqref{Eq:StaticNetwork}`, locally odd sigmoid axioms (`IsLocallyOddSigmoid`, instantiated by
  `Real.tanh`), equilibrium at $(0, 0)$, isolated node `\eqref{eq:mixed}` linearization and exact
  Hopf threshold analysis (`isolatedNode_hopf_threshold`), rhythmic profiles and synchronization
  regimes, Fréchet fast/full/modal Jacobians, and constructive adjacency matrix synthesis $A = Q
  \mathrm{diag}(\mu) Q^{-1}$ with reality certification for complex-conjugate eigenpairs.
- **Sections 2 & 3 (`Papers/arxiv_2410_19857/ErrorDynamics.lean`)**: Closed-loop reference/plant
  ODEs `\eqref{Eq:ClosedLoop_General}`, tracking error coordinates `\eqref{eq:error}`, forcing
  expression $F_i$ `\eqref{eq:Fi}`, linear error exponential decay `\eqref{eq:error0}`, integral
  ideal `\eqref{Eq:ClosedLoop_Ideal}` and Hebbian `\eqref{eq:u_hebbian}` controllers, Lyapunov and
  Grönwall comparison bounds, uniform oscillator state/derivative bounds, co-evolutionary system
  `\eqref{eq:oneC}` with sliding-mode target coupling `\eqref{eq:ai}` and Hebbian rule
  `\eqref{eq:hebbian_implementation}`, `\eqref{eq:ai2}` product-rule identity, and Picard–Lindelöf
  global ODE existence on all of $\mathbb{R}$ (`TauCeti.Analysis.ODE.GlobalSolution`).
- **Section 2.3 (`Papers/arxiv_2410_19857/HebbianController.lean`)**: Rigorous three-step proof of
  `Proposition \ref{prop:u_hebbian}` via MVT inward-drift trapping (`eventually_le_of_inward_deriv`,
  `eventually_abs_le_of_inward_deriv`), proving componentwise and vector-norm `Filter.limsup` and
  `Asymptotics.IsBigO` $O(1 / k)$ tracking bounds directly from `IsHebbianClosedLoopSolution` and
  instantiating on `IsLocallyOddSigmoid`, `Real.tanh`, and a non-degenerate $N = 2$ witness.
- **Section 2.2 & Section 3 (`Papers/arxiv_2410_19857/MainResult.lean`)**: Rigorous two-stage
  singular-perturbation proof of `Proposition \ref{prop:u_ideal}` proving `Filter.limsup` and
  `Asymptotics.IsBigO` $O(1 / k)$ tracking bounds directly from `IsIdealClosedLoopSolution`,
  active-regime (`|x_c| \ge \delta`) $O(1 / \tau_c)$ tracking and global piecewise deadzone bounds
  for `\eqref{eq:oneC}`–`\eqref{eq:ai}`, and $N = 2$ non-vacuity witnesses.
- **Verification & Counterexamples (`Papers/arxiv_2410_19857/Errata.lean`)**: Compiling
  standard-Lean-axioms theorems for `Remark \ref{rem:hopf}` (both $\varepsilon = 1/2$ and
  $\forall \varepsilon \in (0, 1)$), the `\eqref{eq:controlfull}`/`\eqref{eq:Fi}` missing `+`
  typo, `\eqref{eq:oneC}`–`\eqref{eq:ai}` deadzone equilibria, and the `\eqref{eq:ai2}` sign
  reversal.
- **Sections 2, 2.1–2.3, 3.1–3.3 (`Papers/arxiv_2410_19857/Applications.lean`)**: Cumulative square
  error $CE^2 = O(1 / k^2)$ and normalized mean error $\frac{1}{n} \|e_X\| = O(1 / k)$ across all
  controllers, same-topology and distinct-topology forcing decompositions, constructive $1$-hub
  and $2$-hub star-basis inversions, single-node and $n$-to-$m$ node assignment synchronization,
  entrywise sinusoidal time-varying adjacency modulation $A_{ij}(t) = \bar{A}_{ij}(1 +
  \frac{1}{5}\sin(\omega_{ij} t))$, reference-parameter mismatch bounds (`main.tex:312`, Fig.
  2(d)), and $N = 5$ joint intended-domain witnesses (including gain-indexed `IsBigO` families via
  Picard–Lindelöf global existence).

## Section-to-Module Mapping

| Paper Section | Topic | Lean Module |
| :--- | :--- | :--- |
| §2 (Eqs. `(1)`, `(2)`, `Remark \ref{rem:hopf}`, inverse design) | Static network, locally odd sigmoids, isolated node Hopf analysis, rhythmic profiles, Jacobians, $A = Q D Q^{-1}$ synthesis | `Papers/arxiv_2410_19857/Defs.lean` |
| §§2–3 (Eqs. `(3)`–`(20)`) & global existence | Closed-loop & error dynamics, forcing $F_i$, Lyapunov/Grönwall & uniform oscillator bounds, co-evolutionary laws, Picard–Lindelöf global existence | `Papers/arxiv_2410_19857/ErrorDynamics.lean` |
| §2.3 (Eqs. `(10)`–`(11)`, `Proposition \ref{prop:u_hebbian}`) | Reference/plant input bounds, MVT inward-drift trapping, `limsup` & `IsBigO` $O(1 / k)$ Hebbian tracking, `Real.tanh` & $N = 2$ witnesses | `Papers/arxiv_2410_19857/HebbianController.lean` |
| §2.2 & §3 (Eqs. `(6)`–`(9)`, `(16)`–`(18)`, `Proposition \ref{prop:u_ideal}`) | Ideal integral tracking (`limsup`, `IsBigO`, `Tendsto`), active-regime & piecewise co-evolutionary tracking, deadzone residual, witnesses | `Papers/arxiv_2410_19857/MainResult.lean` |
| §§2–3 (Verification & counterexamples) | `Remark \ref{rem:hopf}` ($\varepsilon = 1/2$ and $\forall \varepsilon \in (0, 1)$), `\eqref{eq:controlfull}`/`\eqref{eq:Fi}` typo, deadzone equilibria, `\eqref{eq:ai2}` sign | `Papers/arxiv_2410_19857/Errata.lean` |
| §§2, 2.1–2.3, 3.1–3.3 | $CE^2$ & $\frac{1}{n}\|e_X\|$, topology decompositions, $1$-hub & $2$-hub star synthesis, synchronization & $n$-to-$m$ assignments, time-varying $A(t)$, mismatch sensitivity, $N = 5$ non-vacuity | `Papers/arxiv_2410_19857/Applications.lean` |
| All sections | Root umbrella re-exporting all 6 modules | `Papers/arxiv_2410_19857.lean` |

## Mathematical Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Eq. `(1)` `\label{Eq:StaticNetwork}` & locally odd sigmoid (`main.tex:94-100`) | `staticFastInput`, `staticFastRHS`, `staticSlowRHS`, `IsStaticNetworkSolution`, `IsLocallyOddSigmoid`, `isLocallyOddSigmoid_tanh`, `IsLocallyOddSigmoid.strictMono`, `IsLocallyOddSigmoid.lipschitz_bound`, `isStaticNetworkSolution_zero_of_odd`, `tanh_odd`, `deriv_tanh_zero`, `deriv_tanh_bounds`, `abs_tanh_lt_one`, `abs_tanh_sub_tanh_le` | $N$-node trajectories $x, y : \mathbb{R} \to \mathrm{Fin}\,N \to \mathbb{R}$, parameters $\alpha, \beta, \varepsilon$, adjacency matrix $A \in \mathbb{R}^{N \times N}$, locally odd sigmoid `(a)-(d)` instantiated by `Real.tanh`. | Exact fast-slow ODEs, equilibrium at $(0, 0)$, strict monotonicity and $S'(0)$-Lipschitz bound for any locally odd sigmoid, and full verification for `Real.tanh`. | `Matrix (Fin N) (Fin N) ℝ`, `HasDerivAt`, `Real.tanh` (`TauCeti.Analysis.SpecialFunctions.Hyperbolic`) | Canonical `Matrix`, `HasDerivAt`, and `Real.tanh` carriers; all `(a)-(d)` properties proved. | `FAITHFUL` |
| Eq. `(2)` `\label{eq:mixed}` & `Remark \ref{rem:hopf}` (`main.tex:103-112`) | `isolatedNodeRHS`, `isolatedNodeJacobian`, `isolatedNodeJacobianMap`, `hasFDerivAt_isolatedNodeRHS_zero`, `isolatedNode_hopf_threshold`, `isolatedNode_origin_stable_below_hopf`, `isolatedNode_tanh_lyapunov_at_crit_fast`, `rem_hopf_alpha_star_global_exp_stable`, `rem_hopf_alpha_star_forall_eps_global_exp_stable` | $0 < \varepsilon < 1$, $S$ differentiable with $S'(0) > 0$ (and $S = \tanh$ for Lyapunov stability and global decay). | True Hopf crossing occurs at $(1 + \varepsilon)/S'(0)$; for every $\varepsilon \in (0, 1)$ at $\alpha = 1 + \varepsilon/4 > 1/\tanh'(0)$, every trajectory decays exponentially to $(0, 0)$ (with explicit nontrivial trajectory from $(1, 0)$), refuting limit-cycle claim of `Remark \ref{rem:hopf}`. | `HasFDerivAt`, `TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul`, `ODE.globalSolution` | Standard Lean axioms only; no downstream claim depends on `rem:hopf`. | `SOURCE_NOTE_WITH_COUNTEREXAMPLE` |
| §2 Inverse design & spectral setup (`main.tex:118-135`) | `IsRhythmicTrajectory`, `relAmplitude`, `relPhase`, `IsProportionalSync`, `IsShiftingSync`, `IsCompleteSync`, `fastJacobian`, `hasFDerivAt_staticFastRHS_zero`, `hasFDerivAt_staticNetworkRHS_zero`, `modeBlockJacobian`, `hopfCritAlpha`, `hopfCritBeta`, `rhythmicProfileVector`, `rhythmicProfileVector_im_ne_zero_of_phase`, `synthesizedAdjacency`, `synthesizedAdjacency_mulVec_col`, `conjMatrix_synthesizedAdjacency_eq`, `synthesizedAdjacency_im_eq_zero_of_conjPair` | Invertible $Q = [w_x, \overline{w_x}, B]$, $\theta_k \notin \{0, \pi\} \pmod{2\pi}$, conjugate leading pair $(\mu_0, \overline{\mu_0})$ and real non-leading eigenvalues. | Fréchet linearizations, modal reduction, $\mathrm{Im}(w_{x,k}) \neq 0$, eigenvector realization $A Q_{\bullet,k} = \mu_k Q_{\bullet,k}$, and reality $\overline{A} = A$ of $A = Q D Q^{-1}$. | `Matrix.diagonal`, `Matrix.mulVec`, `Complex.exp`, `starRingEnd ℂ`, `HasFDerivAt` | Verified on both $1$-hub real and $2$-hub complex-conjugate star topologies. | `FAITHFUL` |
| Eqs. `(3)`, `(5)`–`(8)` `\label{Eq:ClosedLoop_General}`, `\label{eq:Fi}` (`main.tex:144-292`) | `closedLoopPlantInput`, `closedLoopPlantFastRHS`, `IsClosedLoopControlSolution`, `errorCoord`, `errorFastRHS`, `errorSlowRHS`, `IsErrorControlSolution`, `isErrorControlSolution_of_isClosedLoopControlSolution`, `forcingTerm`, `staticFastInput_ref_sub_plant_eq_forcingTerm`, `sigmoidArgDiff_eq_forcingTerm_sub`, `errorFastRHS_eq_linear_of_idealControl`, `errorLyapunov`, `linearError_exponential_decay`, `eq_controlfull_missing_plus_counterexample` | Separate reference $(\alpha_r, \beta_r, A_r)$ and plant $(\alpha_p, \beta_p, A_p)$ parameters, control input $u_i$, error $(e_X, e_Y) = (X - x, Y - y)$. | Exact derivation of error ODE `(5)` from `(3)`, exact cancellation `u_i = F_i` to linear system `(6)` with exponential decay, and repair/witness for omitted `+` in printed `\eqref{eq:controlfull}`/`\eqref{eq:Fi}`. | `HasDerivAt`, `Matrix (Fin N) (Fin N) ℝ`, `TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul` | Printed typo repaired per `main.tex:280-281` with compiling counterexample. | `FAITHFUL (printed product typo witnessed)` |
| Eq. `(9)` & `Proposition \ref{prop:u_ideal}` (`main.tex:295-310`) | `adaptiveCouplingRHS`, `IsIdealClosedLoopSolution`, `forcedError_lyapunov_bound`, `oscillator_uniform_bound`, `adaptiveCoupling_error_bound`, `idealTrackingConst`, `prop_u_ideal_trajectory_bound`, `prop_u_ideal_eventually_le_add`, `prop_u_ideal_limsup_le`, `prop_u_ideal_limsup_isBigO`, `prop_u_ideal_norm_limsup_isBigO`, `prop_u_ideal_tendsto_isBigO`, `prop_u_ideal_locallyOddSigmoid_limsup_isBigO`, `prop_u_ideal_tanh_limsup_isBigO`, `prop_u_ideal_closedLoop_nonvacuous`, `exists_isIdealClosedLoopSolution`, `prop_u_ideal_family_nonvacuous` | $L$-Lipschitz bounded sigmoid $S$, $\varepsilon > 0$, uniform initial bound $R_0$, gains $K_k(i) \ge k$, solutions of `\eqref{Eq:ClosedLoop_Ideal}` (global existence proved via Picard–Lindelöf). | Automatic uniform state/forcing-derivative bounds, quantitative two-stage bound, $\limsup_{t \to \infty} \|e_X(k, t)\| = O(1 / k)$, conditional `Tendsto` $O(1 / k)$ theorem, and $N = 2, 5$ non-vacuity witnesses. | `Asymptotics.IsBigO`, `Filter.limsup`, `ODE.globalSolution`, `TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul` | Zero invented boundedness hypotheses; genuine ODE family existence verified. | `FAITHFUL` |
| Eqs. `(10)`–`(11)` & `Proposition \ref{prop:u_hebbian}` (`main.tex:453-560`) | `hebbianControllerRHS`, `IsHebbianErrorSolution`, `IsHebbianClosedLoopSolution`, `isHebbianErrorSolution_of_closedLoop`, `zetaRef`, `zetaPlant`, `zetaBound`, `eventually_le_of_inward_deriv`, `eventually_abs_le_of_inward_deriv`, `prop_u_hebbian_error_eventually_le`, `prop_u_hebbian_error_limsup_le`, `prop_u_hebbian_closedLoop_eventually_le`, `prop_u_hebbian_closedLoop_limsup_le`, `prop_u_hebbian_limsup_isBigO`, `prop_u_hebbian_norm_limsup_isBigO`, `prop_u_hebbian_tendsto_isBigO`, `prop_u_hebbian_locallyOddSigmoid_limsup_isBigO`, `prop_u_hebbian_tanh_limsup_isBigO`, `prop_u_hebbian_closedLoop_nonvacuous`, `exists_isHebbianClosedLoopSolution`, `prop_u_hebbian_family_nonvacuous` | Strictly monotone bounded sigmoid $S$, $\varepsilon > 0, \lambda > 0$, large $k$ and $\tau \ge C k / \lambda^2$, solutions of `\eqref{Eq:ClosedLoop_General}` + `\eqref{eq:u_hebbian}`. | Three-step inward-drift proof deriving quasi-steady-state, slow-error contraction, and fast-error trapping to $\limsup_{t \to \infty} \|e_X(k, t)\| = O(1 / k)$, plus $N = 2, 5$ non-vacuity witnesses. | `StrictMono`, `Asymptotics.IsBigO`, `Filter.limsup`, `ODE.globalSolution` | Boundedness derived automatically from closed-loop ODEs; `main.tex:497` citation resolved. | `FAITHFUL` |
| §3 Eqs. `(16)`–`(20)` `\label{eq:oneC}`–`\label{eq:ai2}` (`main.tex:692-742`) | `coevControllerFastRHS`, `coevControllerSlowRHS`, `coevPlantInput`, `coevPlantFastRHS`, `IsCoevClosedLoopSolution`, `coevTargetCoupling`, `coevIdealLaw`, `coevHebbianLaw`, `coevIdeal_xc_eq_one_reduces_to_ideal`, `coevHebbian_direct_subst_identity`, `coevHebbian_eq_ai2_sign_mismatch`, `eq_ai2_sign_counterexample`, `coevIdeal_piecewise_bound`, `coevIdeal_active_limsup_le`, `coevIdeal_active_limsup_isBigO`, `coevIdeal_deadzone_nonzero_residual`, `coevIdeal_active_nonvacuous`, `coevIdeal_deadzone_closedLoop_counterexample`, `coevIdeal_zero_deadzone_closedLoop_counterexample` | Single isolated controller $(x_c, y_c)$ with adaptive edge weights $a_i$; $\delta > 0, \varepsilon > 0, \tau_c > 0$; active regime $\|x_c\| \ge \delta$ vs. deadzone $\|x_c\| < \delta$. | Exact reduction to `(9)` at $x_c = 1$; active-regime $O(1 / \tau_c)$ tracking and global piecewise bound; deadzone equilibrium witnesses inside $\|x_c\| < \delta$; product-rule identity and sign-reversal counterexample for `\eqref{eq:ai2}`. | `HasDerivAt`, `Asymptotics.IsBigO`, `Filter.limsup`, `Real.tanh`, `Real.artanh` | Deadzone boundary and printed `\eqref{eq:ai2}` sign reversal cleanly proved. | `FAITHFUL (printed sign typo & deadzone witnessed)` |
| §§2, 2.1–2.3, 3.1–3.3 Applications & benchmark (`main.tex:252-265, 312, 748-1440`) | `cumulativeSquareError`, `meanErrorNorm`, `cumulativeSquareError_ideal_limsup_isBigO`, `cumulativeSquareError_hebbian_limsup_isBigO`, `cumulativeSquareError_coevIdeal_active_limsup_isBigO`, `meanErrorNorm_ideal_limsup_isBigO`, `meanErrorNorm_hebbian_limsup_isBigO`, `forcingTerm_sameTopology`, `forcingTerm_diffTopology_decomp`, `starBasisMatrix`, `twoHubStarBasisMatrix`, `singleNodeRefMatrix`, `isStaticNetworkSolution_replicate_singleNode`, `pairwise_plant_sync_bound`, `assignedErrorCoord`, `isStaticNetworkSolution_pullback_singleNodeRefMatrix`, `isStaticNetworkSolution_finOne_pullback`, `timeVaryingAdjacency`, `timeVaryingAdjacency_bounds`, `hasDerivAt_timeVaryingAdjacency_and_bound`, `timeVarying_sigmoidArgDiff_eq_forcingTerm_sub`, `abs_forcingTerm_refMismatch_le`, `abs_coevTargetCoupling_refMismatch_le`, `prop_u_ideal_mismatch_bound`, `prop_u_ideal_mismatch_limsup_le`, `benchmarkProfile5`, `benchmarkSpectrum5`, `intended_domain_5node_nonvacuity` | Same/different topologies; $1$-hub & $2$-hub star bases; $m$-node/single-node synchronization assignments $\sigma : \mathrm{Fin}\,N \to \mathrm{Fin}\,M$; entrywise modulation $A_{ij}(t) = \bar{A}_{ij}(1 + \frac{1}{5}\sin(\omega_{ij} t))$; $\zeta$-mismatch perturbations; $N = 5$ benchmark parameters. | Trajectory-level $CE^2 = O(1 / k^2)$ and $\frac{1}{n}\|e_X\| = O(1 / k)$, closed-form $Q^{-1}$ and real star-topology synthesis, $n$-to-$m$ synchronization pullback, uniform entrywise modulation & mismatch tracking bounds, and joint 5-node `IsCoevClosedLoopSolution` witness. | `Matrix (Fin N) (Fin N) ℝ`, `Matrix (Fin N) (Fin N) ℂ`, `Asymptotics.IsBigO`, `Real.sin`, `Real.cos`, `Real.tanh`, `Real.artanh` | Formalized 1-to-1 against `arXiv:2410.19857v2` formulas and $N = 5$ benchmark. | `FAITHFUL` |
