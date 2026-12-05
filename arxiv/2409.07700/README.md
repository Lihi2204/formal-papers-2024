# Disturbance-Robust Backup Control Barrier Functions: Safety Under Uncertain Dynamics (`arXiv:2409.07700v1`)

Lean 4 formalization of *Disturbance-Robust Backup Control Barrier Functions: Safety Under
Uncertain Dynamics* (`arXiv:2409.07700v1`, IEEE Control Systems Letters, DOI
`10.1109/LCSYS.2024.3514998`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Reference: David E. J. van Wijk, Samuel Coogan, Tamas G. Molnar, Manoranjan Majji, and Kerianne L.
Hobbs, *Disturbance-Robust Backup Control Barrier Functions: Safety Under Uncertain Dynamics*,
`arXiv:2409.07700v1` (compiled source: `main.tex` and included
sections).

All counterexamples below are formalized on canonical Euclidean spaces (`EuclideanSpace ℝ (Fin 1)`
and `EuclideanSpace ℝ (Fin 2)`) under all standing assumptions of the paper in
`Papers/arxiv_2409_07700/ErrataCounterexamples.lean`.

---

### 1. Non-Autonomous Flow Semigroup & Fixed-Disturbance $\mathcal{C}_{\mathrm{D}}$ (`sections/04_DisturbanceRobustness.tex`, `\label{lemma: cd_inv}` lines 86–108, `\label{thm: controlInv_cd}` lines 111–116)

- **Compiled statement**: Section IV (`sections/04_DisturbanceRobustness.tex`, line 7) allows
  unknown time-varying piecewise-continuous disturbances $\boldsymbol{d}_x(t)$ with
  $\lVert \boldsymbol{d}_x(t) \rVert \le \xi$. Equations (`\label{eq: x_ddot}`, lines 18–20) and
  (`\label{eq: Cd}`, lines 22–30) define $\boldsymbol{\phi}^d_{\rm b}(\tau, \boldsymbol{x})$ as
  the solution to $\dot{\boldsymbol{\phi}}^d_{\rm b}(\tau, \boldsymbol{x}) =
  f_{\rm cl}(\boldsymbol{\phi}^d_{\rm b}(\tau, \boldsymbol{x})) + \boldsymbol{d}_x$ and set
  $$
  \mathcal{C}_{\rm D} \triangleq \bigl\{ \boldsymbol{x} \in \mathcal{X} \;\big|\;
  h(\boldsymbol{\phi}^d_{\rm b}(\tau, \boldsymbol{x})) \ge 0,\; \forall \tau \in [0, T],\;
  h_{\rm b}(\boldsymbol{\phi}^d_{\rm b}(T, \boldsymbol{x})) \ge 0 \bigr\}.
  $$
  Lemma (`\label{lemma: cd_inv}`, lines 86–108) invokes the autonomous flow semigroup identity
  $\boldsymbol{\phi}^d_{\rm b}(\tau + \vartheta, \boldsymbol{x}) =
  \boldsymbol{\phi}^d_{\rm b}(\tau, \boldsymbol{\phi}^d_{\rm b}(\vartheta, \boldsymbol{x}))$ to
  conclude that $\boldsymbol{x} \in \mathcal{C}_{\rm D} \implies
  \boldsymbol{\phi}^d_{\rm b}(\vartheta, \boldsymbol{x}) \in \mathcal{C}_{\rm D}$ for all
  $\vartheta \ge 0$, and Theorem (`\label{thm: controlInv_cd}`, lines 111–116) deduces that for
  any $\boldsymbol{x} \in \mathcal{C}_{\rm I}$, $\boldsymbol{\phi}^d(\vartheta, \boldsymbol{x})
  \in \mathcal{C}_{\rm D} \subseteq \mathcal{C}_{\rm S}$ for all $\vartheta \ge 0$.
- **Note**: For a time-varying disturbance $\boldsymbol{d}_x(t)$, the perturbed system
  $\dot{\boldsymbol{x}} = f_{\rm cl}(\boldsymbol{x}) + \boldsymbol{d}_x(t)$ is non-autonomous, so
  the flow $\boldsymbol{\phi}^d_{\rm b}(\tau, \boldsymbol{x})$ integrated from $t = 0$ does not
  satisfy $\boldsymbol{\phi}^d_{\rm b}(\tau + \vartheta, \boldsymbol{x}) =
  \boldsymbol{\phi}^d_{\rm b}(\tau, \boldsymbol{\phi}^d_{\rm b}(\vartheta, \boldsymbol{x}))$.
  Moreover, $\mathcal{C}_{\rm D}$ defined for a single fixed disturbance trajectory is not
  invariant across other admissible disturbances bounded by $\xi$.
- **Counterexamples**:
  - `Papers.arxiv_2409_07700.counterexample_nonautonomous_semigroup_failure`: on
    `EuclideanSpace ℝ (Fin 1)` with $f(x) = -x$, $g(x) = [[1]]$, $u_{\rm b}(x) = 0$, $\xi = 1$,
    $T = 1$, and $\mathcal{C}_{\rm B} = \mathcal{C}_{\rm S} = [-1, 1]$ (satisfying Assumption
    `\label{assump: robust_inv}`), the piecewise-continuous disturbance $d(t) = -1$ ($t < 1$) and
    $d(t) = 1$ ($t \ge 1$) has $x_0 = 1 \in \mathcal{C}_{\rm D}$ while
    $\gamma_d(1 + 1) = 1 - 2e^{-1} \ne 1 = \phi^d_{\rm b}(1, \phi^d_{\rm b}(1, 1))$.
  - `Papers.arxiv_2409_07700.counterexample_fixed_disturbance_cd_not_robust`: on
    $\mathcal{C}_{\rm S} = [-1, 4]$ and $\mathcal{C}_{\rm B} = [-1, 1]$, $x_0 = 4$ belongs to
    $\mathcal{C}_{\rm D}$ for $d_{\rm fix}(t) = -1$, but exits $\mathcal{C}_{\rm B}$ at $t = 1$
    under the admissible disturbance $d_{\rm adv}(t) = 1$.
- **Formalization**: Define $\mathcal{C}_{\rm D}$ uniformly over all admissible piecewise-continuous
  disturbances $\lVert \boldsymbol{d}_x(t) \rVert \le \xi$ (`robustDisturbedBackupSet`), for
  which time-translation and concatenation of disturbances yield full robust forward invariance
  (`isRobustBackupInvariant_robustDisturbedBackupSet` and
  `robustDisturbedBackupSet_invariant_from_tightenedBackupSet`), or restrict to autonomous
  (constant) disturbances where the flow semigroup identity holds
  (`disturbedBackupSetOf_forwardInvariant_of_semigroup`).

---

### 2. Boundary Regularity and Neighborhood Hypotheses in Theorem 3 (`sections/04_DisturbanceRobustness.tex`, `\label{thm: mainResult}` lines 133–158)

- **Compiled statement**: Theorem (`\label{thm: mainResult}`, lines 133–158) states that if a
  controller $\boldsymbol{u}$ satisfies for all $\tau \in [0, T]$
  with class-$\mathcal{K}_\infty$ functions $\alpha, \alpha_{\rm b}: \mathbb{R}_{\ge 0} \to
  \mathbb{R}_{\ge 0}$ (as defined in Section III, line 26), then $\boldsymbol{x}_0 \in
  \mathcal{C}_{\rm I} \implies \boldsymbol{\phi}^d(t, \boldsymbol{x}_0) \in \mathcal{C}_{\rm I}
  \subseteq \mathcal{C}_{\rm D} \subseteq \mathcal{C}_{\rm S}$ for all $t > 0$, citing a direct
  application of Theorem to $\mathcal{C}_{\rm I}$.
- **Note**: Theorem requires a single scalar barrier with non-vanishing
  boundary gradient ($\nabla h \ne 0$ on $\partial \mathcal{C}_{\rm S}$), whereas
  $\mathcal{C}_{\rm I}$ is defined by a continuum of constraints indexed by $\tau \in [0, T]$ and
  may have degenerate boundary gradients ($\nabla (h \circ \boldsymbol{\phi}^n_{\rm b}(\tau, \cdot))
  = 0$), and class-$\mathcal{K}_\infty$ functions on $\mathbb{R}_{\ge 0}$ are not evaluated on
  negative barrier values outside $\mathcal{C}_{\rm I}$.
- **Counterexample**: `Papers.arxiv_2409_07700.counterexample_theorem3_degenerate_gradient`: on
  `EuclideanSpace ℝ (Fin 1)` with $f(x) = 1$, $g(x) = 0$, $k(x) = 0$, $\xi = 0$, $T = 0$,
  $\epsilon_\tau = 0$, $\epsilon_{\rm b} = 0$, $\alpha(r) = \alpha_{\rm b}(r) = r$, and
  $h(x) = h_{\rm b}(x) = -x_1^2$, we have $\mathcal{C}_{\rm I} = \{0\}$ and
  $\nabla h(0) = 0$, so holds trivially on $\mathcal{C}_{\rm I}$,
  yet the unique solution $\gamma(t) = t$ from $x_0 = 0$ leaves $\mathcal{C}_{\rm I}$ for all
  $t > 0$.
- **Formalization**: Extend $\alpha, \alpha_{\rm b}$ to extended class-$\mathcal{K}_\infty$ functions on
  all of $\mathbb{R}$ (`IsExtendedClassKInf`) and require on an
  open neighborhood $X$ of $\mathcal{C}_{\rm I}$ (`mainResult_tightenedBackupSet_forwardInvariant`).

---

### 3. Unshifted Double-Integrator Backup Set Under Matched Disturbances (`sections/05_NumericalExamples.tex`, line 19)

- **Compiled statement**: In Section V-A (`sections/05_NumericalExamples.tex`, line 19), for the
  disturbed double integrator $\dot{x}_1 = x_2 + d_1$, $\dot{x}_2 = u + d_2$ with
  $\lVert \boldsymbol{d}_x \rVert \le \xi$ and $\xi = 0.08$, the paper states: *"The backup
  control law $\boldsymbol{u}_{\rm b}(\boldsymbol{x}) = -1$ brings the system to the backup set
  $\mathcal{C}_{\rm B} \triangleq \{\boldsymbol{x} \in \mathbb{R}^2 : -x_1 \ge 0, -x_2 \ge 0\}$
  as long as $\xi < 1$."*
- **Note**: Because the disturbance $d_1$ enters the position equation $\dot{x}_1 = x_2 + d_1$
  directly, the unshifted set $\mathcal{C}_{\rm B} = \{x_1 \le 0, x_2 \le 0\}$ is not forward
  invariant under $u_{\rm b} = -1$ for any $\xi \in (0, 1)$: on the boundary $x_1 = 0$ with
  $x_2 > -\xi$, choosing $\boldsymbol{d}_x = [\xi, 0]^\top$ gives $\dot{x}_1 = x_2 + \xi > 0$.
- **Counterexamples**:
  - `Papers.arxiv_2409_07700.counterexample_double_integrator_unshifted_backup_set` and
    `Papers.arxiv_2409_07700.counterexample_double_integrator_unshifted_at_paper_xi`: starting at
    $\boldsymbol{x}_0 = [0, 0]^\top \in \mathcal{C}_{\rm B}$ with constant disturbance
    $\boldsymbol{d}_x = [\xi, 0]^\top$ ($\lVert \boldsymbol{d}_x \rVert = \xi \in (0, 1)$,
    including $\xi = 0.08$), the exact trajectory $\gamma(t) = [\xi t - \tfrac{1}{2}t^2, -t]^\top$
    has $x_1(\xi) = \tfrac{1}{2}\xi^2 > 0$, exiting $\mathcal{C}_{\rm B}$ (and $\mathcal{C}_{\rm S}$).
- **Formalization**: Shift the velocity threshold of the backup set by the disturbance bound $\xi$ to
  $\mathcal{C}_{\rm B}^{\mathrm{rob}} = \{\boldsymbol{x} \in \mathbb{R}^2: -x_1 \ge 0,\;
  -x_2 \ge \xi\}$, which is robustly forward invariant for all $\xi \in [0, 1)$
  (`shiftedDoubleIntegratorBackupSet_isRobustBackupInvariant` and
  `isRobustBackupInvariant_diRobustBackupBarrier`).

## Source & Attribution

- **Title**: *Disturbance-Robust Backup Control Barrier Functions: Safety Under Uncertain Dynamics*
- **Author(s)**: David E. J. van Wijk, Samuel Coogan, Tamas G. Molnar, Manoranjan Majji, Kerianne L. Hobbs
- **Copyright**: Copyright © 2024 David E. J. van Wijk, Samuel Coogan, Tamas G. Molnar, Manoranjan Majji, Kerianne L. Hobbs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07700 (`arXiv:2409.07700v1`); DOI: https://doi.org/10.1109/LCSYS.2024.3514998; arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Scope**: Formalizes all mathematical definitions, constructions, lemmas, theorems, remarks, and
  analytical case-study proofs in Sections III–V of `arXiv:2409.07700v1` (`sections/03_Preliminaries.tex`,
  `sections/04_DisturbanceRobustness.tex`, and `sections/05_NumericalExamples.tex`). Numerical ODE
  integration trajectories and simulation plots (`Fig. 1`–`Fig. 3`) are not formalized; instead,
  the analytical models, polytopic input sets, closed-loop cancellations, barrier inequalities,
  flow deviation bounds, and concrete simulation parameter sets for both examples are formally
  verified.
- **Axioms**: Every declaration in `Papers.arxiv_2409_07700` is proved unconditionally under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
  custom axioms.
- **Statement notes**: Three minor statement discrepancies in `arXiv:2409.07700v1` are documented
  with explicit Lean counterexamples and adjusted formulations in
  `## Formalization Notes` and
  [`Papers/arxiv_2409_07700/ErrataCounterexamples.lean`](Papers/arxiv_2409_07700/ErrataCounterexamples.lean).

## Module Map

| Module | Source Section | Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2409_07700.lean`](Papers/arxiv_2409_07700/) | Umbrella | Re-exports all six modules below |
| [`Papers/arxiv_2409_07700/Defs.lean`](Papers/arxiv_2409_07700/Defs.lean) | Sections III–IV | Control-affine dynamics, superlevel sets, Lie derivatives, extended class-$\mathcal{K}_\infty$ functions, piecewise-continuous disturbances, $\mathcal{C}_{\mathrm{BI}}$, $\mathcal{C}_{\mathrm{D}}$, $\mathcal{C}_{\mathrm{I}}$, sensitivity map $\Phi^n_{\mathrm{b}}$, Grönwall and contraction deviation bounds, `(CBF-QP)` and `(DR-bCBF-QP)` |
| [`Papers/arxiv_2409_07700/Preliminaries.lean`](Papers/arxiv_2409_07700/Preliminaries.lean) | Section III | Theorem 1 CBF invariance, pointwise `(CBF-QP)` unique minimizer existence, inclusions $\mathcal{C}_{\mathrm{B}} \subseteq \mathcal{C}_{\mathrm{BI}} \subseteq \mathcal{C}_{\mathrm{S}}$, sensitivity variational ODE, and nominal discretization safety |
| [`Papers/arxiv_2409_07700/DisturbanceRobustness.lean`](Papers/arxiv_2409_07700/DisturbanceRobustness.lean) | Section IV | Lemma 1, Lemma 2, Remark 1, Lemma 3, Theorem 2, Theorem 3, disturbed discretization safety, and `(DR-bCBF-QP)` existence, uniqueness, and backup fallback |
| [`Papers/arxiv_2409_07700/ErrataCounterexamples.lean`](Papers/arxiv_2409_07700/ErrataCounterexamples.lean) | Sections IV–V | Explicit Euclidean counterexamples and adjusted formulations for the three statement notes in `## Formalization Notes` |
| [`Papers/arxiv_2409_07700/DoubleIntegrator.lean`](Papers/arxiv_2409_07700/DoubleIntegrator.lean) | Section V-A | Double integrator dynamics, polytopic input set $[-1, 1]$, global Lipschitz constant $L_{\mathrm{cl}} = 1$, closed-form backup flow and STM, shifted robust backup set invariance, and non-vacuous $\mathcal{C}_{\mathrm{I}}$ safety witness |
| [`Papers/arxiv_2409_07700/SpacecraftRotation.lean`](Papers/arxiv_2409_07700/SpacecraftRotation.lean) | Section V-B | Rigid body spacecraft Euler dynamics, polytopic torque set $[-1, 1]^3$, feedback-linearizing backup law, Rayleigh-quotient gain bound $k_b > \lambda_{\max}\xi / \sqrt{2\gamma\lambda_{\min}}$ for robust invariance of $\mathcal{C}_{\mathrm{B}}$, contraction bound, and simulation parameter verification |

## Source-to-Lean Correspondence

| Compiled TeX Item (the source archive) | Primary Lean Declaration(s) |
|:--- |:--- |
| `sections/03_Preliminaries.tex` `\label{eq:affine-dynamics}`, `\label{eq: cbf_condition}` | `affineField`, `closedLoopField`, `superlevelSet`, `lieDeriv`, `IsCBF` |
| `sections/03_Preliminaries.tex` Theorem 1 | `superlevelSet_invariance_of_cbf` |
| `sections/03_Preliminaries.tex` `\label{eq:cbf-qp}` | `cbfQPFeasibleSet`, `IsCBFQPMinimizer`, `existsUnique_isCBFQPMinimizer` |
| `sections/03_Preliminaries.tex` `\label{sec: baCBF}`, `\label{eq: nom_bcs1}` | `nominalBackupSet`, `nominalBackupSet_subset_superlevelSet`, `superlevelSet_subset_nominalBackupSet`, `sensitivityMap`, `sensitivityMap_zero`, `hasDerivAt_sensitivityMap`, `hasDerivAt_barrier_along_nominalFlow`, `nominal_discretization_safety` |
| `sections/04_DisturbanceRobustness.tex` `\label{eq: disturbed_dyn}`, `\label{eq: Ci}` | `IsPiecewiseContinuousVec`, `IsPiecewiseODESolOn`, `IsRobustBackupInvariant`, `disturbedBackupSetOf`, `robustDisturbedBackupSet`, `tightenedBackupSet` |
| `sections/04_DisturbanceRobustness.tex` Lemma 1 | `tightenedBackupSet_inter_subset_disturbedBackupSetOf`, `tightenedBackupSet_subset_disturbedBackupSetOf`, `tightenedBackupSet_subset_robustDisturbedBackupSet` |
| `sections/04_DisturbanceRobustness.tex` Lemma 2 | `gronwallDeviationBound`, `norm_sub_le_gronwallDeviationBound` |
| `sections/04_DisturbanceRobustness.tex` Remark 1 | `contractionDeviationBound`, `norm_sub_le_contractionDeviationBound_of_normTangentPos_le`, `norm_sub_le_contractionDeviationBound` |
| `sections/04_DisturbanceRobustness.tex` Lemma 3 | `disturbedBackupSetOf_forwardInvariant_of_semigroup`, `isRobustBackupInvariant_robustDisturbedBackupSet` |
| `sections/04_DisturbanceRobustness.tex` Theorem 2 | `exists_safe_backup_trajectory_of_mem_tightenedBackupSet`, `robustDisturbedBackupSet_invariant_from_tightenedBackupSet` |
| `sections/04_DisturbanceRobustness.tex` Theorem 3 | `robustnessTerm`, `robustnessTerm_bounds_disturbance`, `drbCBF_constraints_imply_disturbed_cbf`, `drbCBF_constraints_zero_disturbance`, `mainResult_tightenedBackupSet_forwardInvariant` |
| `sections/04_DisturbanceRobustness.tex` `\label{eq:dr-bacbf-qp}`, Remark 2 | `disturbed_discretization_safety`, `drbCBFQPFeasibleSet`, `IsDRbCBFQPMinimizer`, `existsUnique_isDRbCBFQPMinimizer`, `drbCBFQP_infeasible_fallback` |
| `sections/05_NumericalExamples.tex` Section V-A (Double Integrator) | `diDrift`, `diControlMat`, `diInputSet`, `isPolytope_diInputSet`, `lipschitzWith_diClosedLoopField`, `diNominalFlow_eq_nonautFlow`, `sensitivityMap_diNominalFlow`, `isRobustBackupInvariant_diRobustBackupBarrier`, `diSimInitState_mem_tightenedBackupSet`, `diSimInitState_trajectory_safe` |
| `sections/05_NumericalExamples.tex` Section V-B | `cross3`, `scInputSet`, `isPolytope_scInputSet`, `sc_closedLoopField_eq`, `superlevelSet_scBackupBarrier_subset_scSafeBarrier`, `fderiv_scBackupBarrier_nonneg_of_eq_zero`, `isRobustBackupInvariant_scBackupBarrier`, `sc_isStronglyContractingAutonomousOn`, `sc_closedLoop_contraction_deviation_bound`, `scSim_robust_safety` |
