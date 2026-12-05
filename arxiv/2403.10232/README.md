# Over-fitting Control in Deep Nonlinear Matrix Completion via Gradual Nonsmooth Regularization (`arXiv:2403.10232v3`)

This directory contains a Lean 4 formalization of `arXiv:2403.10232v3` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with all declarations placed in namespace
`Papers.arxiv_2403_10232`.

## Formalization Notes

This section records statement discrepancies and formalization repairs encountered while
formalizing `arXiv:2403.10232v3` (*"Over-fitting Control in Deep Nonlinear Matrix Completion via
Gradual Nonsmooth Regularization"*, by Sajad Faramarzi, Farzan Haddadi, Sajjad Amini, Masoud
Ahookhosh, and Symeon Chatzinotas).

### 1. Section II-B, Lemma 3 (Equation (10)): Missing Absolute-Value Bars in the $\ell_\infty$-Ball Proximal Formula

- **Source location (`arXiv:2403.10232v3`)**: Section II-B, Lemma 3, Equations (9)–(10).
- **Source statement**: For the $\ell_\infty$-ball indicator function (Equation (9))
  $$r_\theta(\boldsymbol{\theta}) = \begin{cases} 0, & \|\boldsymbol{\theta}\|_\infty \le M, \\ +\infty, & \|\boldsymbol{\theta}\|_\infty > M, \end{cases}$$
  Equation (10) states the componentwise formula:
  $$u_i = \begin{cases} \theta_i, & \theta_i \le M, \\ M \, \mathrm{sign}(\theta_i), & \theta_i > M. \end{cases}$$
- **Note**: The branch conditions in Equation (10) omit the absolute value around $\theta_i$ (the
  condition should test $|\theta_i| \le M$ vs. $|\theta_i| > M$, equivalently coordinatewise
  clamping onto $[-M, M]$; note that Section IV-C, Equation (47) includes the absolute-value bars
  for the projected gradient update). As printed in Equation (10), every coordinate $\theta_i < -M$
  satisfies $\theta_i \le M$, so the formula leaves $\theta_i < -M$ unchanged outside $[-M, M]$,
  where $r_\theta(\mathbf{u}) = \top$. By contrast, for any $M \ge 0$ and $\mu_\theta > 0$, the
  true proximal operator of the $\ell_\infty$ box indicator is coordinatewise orthogonal projection
  onto $[-M, M]$, namely
  $$u_i = \begin{cases} \theta_i, & |\theta_i| \le M, \\ M \, \mathrm{sign}(\theta_i), & |\theta_i| > M, \end{cases} \quad \text{equivalently } u_i = \max\{-M, \min\{M, \theta_i\}\}.$$
- **Counterexample in Lean 4**:
  - `Papers.arxiv_2403_10232.linfBallProxLiteral`
    (`Papers/arxiv_2403_10232/ProximalOperators.lean`): formalizes the literal un-barred formula
    `if θ i ≤ M then θ i else M * Real.sign (θ i)`.
  - `Papers.arxiv_2403_10232.not_isProxOperatorPoint_linfBallProxLiteral`
    (`Papers/arxiv_2403_10232/ProximalOperators.lean`): proves on `EuclideanSpace ℝ (Fin 1)` with
    $\mu = 1 > 0$, $M = 1 \ge 0$, and $\boldsymbol{\theta} = (-2)$ that
    `linfBallProxLiteral 1 θ 0 = -2`, `1 < linfNorm (linfBallProxLiteral 1 θ)`,
    `linfBallIndicator 1 (linfBallProxLiteral 1 θ) = ⊤`, and
    `¬ IsProxOperatorPoint 1 (linfBallIndicator 1) θ (linfBallProxLiteral 1 θ)`.
- **Amended statement in Lean 4**:
  - `Optimization.projLinfBall` (`PaperLib.Optimization.FirstOrder.SemismoothProjection`),
    `Papers.arxiv_2403_10232.projLinfBall_apply_of_abs_le`,
    `Papers.arxiv_2403_10232.projLinfBall_apply_of_abs_gt`, and
    `Papers.arxiv_2403_10232.isProxOperatorPoint_linfBallIndicator_iff`
    (`Papers/arxiv_2403_10232/ProximalOperators.lean`), together with
    `Papers.arxiv_2403_10232.paramsLinfProx` and
    `Papers.arxiv_2403_10232.isProxOperatorPoint_rTheta_iff`
    (`Papers/arxiv_2403_10232/ProximalUpdates.lean`), prove that coordinatewise clamping
    $\max\{-M, \min\{M, \theta_i\}\}$ is the unique proximal point of $r_\theta$ for all $\mu > 0$
    and $M \ge 0$.

### 2. Section II-E, Definition 5 (Equation (16)): Missing Derivative on the Desingularizing Function in the KL Inequality

- **Source location (`arXiv:2403.10232v3`)**: Section II-E, Definition 5, Equation (16).
- **Source statement**: Definition 5 states that $f(\mathbf{x})$ satisfies the
  Kurdyka–Łojasiewicz (KL) property at $\bar{\mathbf{x}} \in \mathrm{dom}(\partial f)$ if there
  exist $\eta > 0$, a neighborhood $\mathcal{B}_\rho(\bar{\mathbf{x}})$, and a concave function
  $g(a) = c a^{1 - \theta}$ with $c > 0$ and $\theta \in [0, 1)$ such that Equation (16) holds:
  $$g\bigl(|f(\mathbf{x}) - f(\bar{\mathbf{x}})|\bigr)\,\mathrm{dist}(\mathbf{0}, \partial f(\mathbf{x})) \ge 1$$
  for all $\mathbf{x} \in \mathcal{B}_\rho(\bar{\mathbf{x}}) \cap \mathrm{dom}(\partial f)$ with
  $f(\bar{\mathbf{x}}) < f(\mathbf{x}) < f(\bar{\mathbf{x}}) + \eta$.
- **Note**: The printed inequality applies $g$ itself rather than its derivative
  $g'(a) = c(1 - \theta)a^{-\theta}$ to $|f(\mathbf{x}) - f(\bar{\mathbf{x}})|$. Because
  $1 - \theta > 0$, $g(a) = c a^{1 - \theta} \to 0$ as $a \to 0^+$, so even elementary smooth KL
  functions with bounded subgradients near $\bar{\mathbf{x}}$ fail the undifferentiated inequality.
- **Counterexamples in Lean 4**:
  - `Papers.arxiv_2403_10232.HasPowerKLAtLiteral`,
    `Papers.arxiv_2403_10232.not_hasPowerKLAtLiteral_coe_id`, and
    `Papers.arxiv_2403_10232.not_hasPowerKLAtLiteral_coe_sq`
    (`Papers/arxiv_2403_10232/SmoothnessKL.lean`): formalize the literal undifferentiated formula
    and prove that both $x \mapsto (x : \mathrm{EReal})$ and $x \mapsto (x^2 : \mathrm{EReal})$ on
    $\mathbb{R}$ fail `HasPowerKLAtLiteral` at $0$.
- **Amended statement in Lean 4**:
  - `Papers.arxiv_2403_10232.HasPowerKLAt`,
    `Papers.arxiv_2403_10232.HasPowerKLAt.hasLocalSubdiffKLAt`,
    `Papers.arxiv_2403_10232.isSubdiffKLFun_of_forall_hasPowerKLAt`,
    `Papers.arxiv_2403_10232.hasPowerKLAt_coe_id_zero`, and
    `Papers.arxiv_2403_10232.hasPowerKLAt_coe_sq_zero`
    (`Papers/arxiv_2403_10232/SmoothnessKL.lean`): replace $g$ with
    $g'(a) = c(1-\theta)a^{-\theta}$, bridge `HasPowerKLAt` to
    `VariationalAnalysis.HasLocalSubdiffKLAt` and `VariationalAnalysis.IsSubdiffKLFun`, and verify
    the amended condition at $0$ for both $x \mapsto x$ ($\theta = 0$) and $x \mapsto x^2$
    ($\theta = 1/2$).

### 3. Section IV-D, Proposition 4: Semialgebraic vs. Arbitrary $C^2$ Activations for the Kurdyka–Łojasiewicz Property

- **Source location (`arXiv:2403.10232v3`)**: Section IV-D, Proposition 4 (for the objective $Q$ in
  Equation (36)).
- **Source statement**: Proposition 4 states that the total penalty objective
  $$Q\left(\mathbf{h}_{1:n}^{(1:l)}, \mathbf{V}^{(1:l+1)}, \boldsymbol{\theta}\right) = g\left(\mathbf{h}_{1:n}^{(1:l)}, \mathbf{V}^{(1:l+1)}, \boldsymbol{\theta}\right) + \sum_{q,i} r_h\left(\mathbf{h}_q^{(i)}\right) + \sum_{j} r_v\left(\mathbf{V}^{(j)}\right) + r_\theta(\boldsymbol{\theta})$$
  defined in Equation (36) is a Kurdyka–Łojasiewicz (KL) function.
- **Note**: In Section IV-D (Proposition 1), the network activation functions $g^{(i)}$ are only
  assumed to be twice continuously differentiable ($C^2$). However, an arbitrary $C^2$ (or even
  $C^\infty$) activation function need not satisfy the KL inequality: for instance, flat
  oscillatory $C^\infty$ functions can have a sequence of critical local minima accumulating at $0$
  where $Q$ fails the local subdifferential KL inequality. Standard proofs require the objective
  (and hence the activations) to be semialgebraic or definable in an o-minimal structure expanding
  $(\mathbb{R}, +, \cdot)$.
- **Counterexample in Lean 4**:
  - `Papers.arxiv_2403_10232.flatOscillatoryAct` (`x ↦ expNegInvGlue x * (2 + Real.sin (x⁻¹ ^ 2))`),
    `Papers.arxiv_2403_10232.contDiff_flatOscillatoryAct`, and
    `Papers.arxiv_2403_10232.exists_contDiff_activation_not_isSubdiffKLFun_totalObjectiveEReal`
    (`Papers/arxiv_2403_10232/SemialgebraicKLObjective.lean`): construct a $C^\infty$ (hence $C^2$)
    activation function on a single-layer network (`l = 0`, `n = 1`, `d = ![1, 1]`, `X = 0`,
    `lam = 1`, `β = 1`, `μ_v = 1`, `M = 1`) for which `0` is a critical point of `Q` yet `Q` fails
    `VariationalAnalysis.HasLocalSubdiffKLAt Q 0`, `HasPowerKLAt Q 0`, and
    `VariationalAnalysis.IsSubdiffKLFun Q`.
- **Amended statement in Lean 4**:
  - `Papers.arxiv_2403_10232.proposition_4_isSubdiffKLFun_totalObjectiveEReal` and
    `Papers.arxiv_2403_10232.proposition_4_isSubdiffKLFun_of_isSemialgebraicEReal_comp`
    (`Papers/arxiv_2403_10232/SemialgebraicKLObjective.lean`): prove that whenever every activation
    `act j` is univariate semialgebraic (`TauCeti.IsUnarySemialgebraic`), or whenever `Q` pulls
    back to an `IsSemialgebraicEReal` functional along a continuous linear equivalence from
    $\mathbb{R}^N$, `totalObjectiveEReal` satisfies `VariationalAnalysis.IsSubdiffKLFun`, with
    smooth witness `rationalSigmoid x = x / √(1 + x^2)`.

### 4. Minor Typographical and Formulation Clarifications in `arXiv:2403.10232v3`

- **Global vs. compact-box $L$-smoothness (Section IV-D, Proposition 1 & Theorem 2)**: Theorem 2
  refers to $g$ having Lipschitz gradient globally, whereas Proposition 1 and Theorem 1 operate on
  the bounded parameter box $\mathcal{C} = \{\boldsymbol{\theta} \mid \|\boldsymbol{\theta}\|_\infty \le M\}$
  and compact sublevel sets. Indeed,
  `Papers.arxiv_2403_10232.not_isLSmooth_smoothCoupling_id_twoLayer`
  (`Papers/arxiv_2403_10232/ProximalUpdates.lean`) proves that for a two-layer identity-activation
  network, `smoothCoupling` exhibits quartic growth $t^4 + c t^2$ along rays and is not globally
  $L$-smooth on $\boldsymbol{\theta}$. Accordingly, Proposition 1
  (`proposition_1_theta_isLSmoothOn`, `exists_uniform_theta_isLSmoothOn` in `ProximalUpdates.lean`)
  establishes $L$-smoothness on bounded parameter boxes, and Theorem 2 / Theorem 3 in
  `GlobalConvergence.lean` assume uniform local smoothness bounds $0 < L_{\min} \le L_{\theta, k} \le L_{\max}$
  and $\delta_k \le \delta_{\max} < 1$ (without requiring $\delta_{\max} L_{\max} < L_{\min}$, using
  step-weighted auxiliary Lyapunov coordinates in `GlobalConvergence.lean`).
- **Definition 2 & Lemma 2 (Equations (6)–(8)) vs. Equations (54) and (56)**: Definition 2 writes
  the singular value shrinkage operator as
  $\mathbf{D}_\tau(\mathbf{X}) = \mathbf{U}\mathbf{\Sigma}_\tau\mathbf{V}^T$ with
  $\mathbf{\Sigma}_\tau = \mathrm{diag}(\max\{\sigma_i - \tau, 0\})$, and Lemma 2 gives the
  unit-step proximal operator $\mathrm{Prox}_{\beta \|\cdot\|_*}(\mathbf{X}) = \mathbf{D}_\beta(\mathbf{X})$,
  whereas Equations (54) and (56) apply the $\mu_{v^{(j)}}$-scaled proximal operator
  $\mathrm{Prox}_{\mu_{v^{(j)}}, \beta_j \|\cdot\|_*}(\mathbf{W}^{(j)}_{k-1})$ with threshold
  $\beta_j \mu_{v^{(j)}}$. Both the threshold-$\tau$ operator `Matrix.singularValueThreshold` and
  the $\mu$-scaled proximal theorem `isProxOperatorPoint_nuclearNorm_iff` are formalized in
  `ProximalOperators.lean`.
- **Proposition 2 (Section IV-D, Equation (59) vs. proof)**: Proposition 2 states
  $\nu_{\theta, k} = (1 - \delta_{k+1})(\gamma - 1)L_{\theta, k}/2$ (printed with uppercase index
  $L_{\theta, K}$), while the descent-invariant proof establishes the bound with `/ 4`; both the
  `/ 4` bound (`proposition_2_summable_weighted`) and the `/ 2` corollary
  (`proposition_2_summable_weighted_half`) are proved in `LyapunovDescent.lean`.

## Source & Attribution

- **Title**: *Over-fitting Control in Deep Nonlinear Matrix Completion via Gradual Nonsmooth
  Regularization*
- **Author(s)**: Sajad Faramarzi, Farzan Haddadi, Sajjad Amini, Masoud Ahookhosh, and Symeon
  Chatzinotas
- **Copyright**: Copyright © 2026 Sajad Faramarzi, Farzan Haddadi, Sajjad Amini, Masoud Ahookhosh,
  and Symeon Chatzinotas (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2403.10232](https://arxiv.org/abs/2403.10232)
  (`arXiv:2403.10232v3`; `cs.IT`, `cs.LG`, `math.IT`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0;
  see
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2403_10232.lean` and
  `Papers/arxiv_2403_10232/*.lean`) and companion documentation files (`README.md`) are
  an AI-generated mathematical formalization adapted from the source preprint `arXiv:2403.10232v3`.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, and theorems from Sections I–V of `arXiv:2403.10232v3` are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including
formal counterexamples and amended statements for three source discrepancies in the preprint
(detailed in `## Formalization Notes`):

1. **Section I (Matrix Completion Formulations)**:
   - Exact low-rank matrix completion (Equation (1)), convex nuclear-norm relaxation
     (Equation (2)), and bilinear matrix factorization completion (Equation (3)).
2. **Section II (Notations and Preliminaries, Definitions 1–5 & Lemmas 1–7)**:
   - Proximal operator (Definition 1, Equation (4)) and Moreau–Yosida resolvent characterization;
     closed-form proximal maps for the weighted $\ell_1$ norm via soft-thresholding (Lemma 1,
     Equation (5)), the nuclear norm via singular value shrinkage (Definition 2 & Lemma 2,
     Equations (6)–(8)), and the $\ell_\infty$-ball indicator via coordinatewise clamping
     `Optimization.projLinfBall` (Lemma 3, Equations (9)–(10), together with the formal refutation
     `not_isProxOperatorPoint_linfBallProxLiteral` of the un-barred Equation (10) formula; see
     `## Formalization Notes`).
   - $L$-smoothness (Definition 3, Equation (11)), local $L$-smoothness of $C^2$ functions on
     convex compact sets (Lemma 4, Equation (12)), the Descent Lemma (Lemma 5, Equation (13)), the
     three-point squared-norm identity (Lemma 6, Equation (14)), Young's weighted inequality
     (Lemma 7, Equation (15)), limiting-subdifferential critical points and Fermat's rule
     (Definition 4), and power-type Kurdyka–Łojasiewicz (KL) bridges (Definition 5, Equations
     (16)–(17), including `not_hasPowerKLAtLiteral_coe_id` / `not_hasPowerKLAtLiteral_coe_sq`
     refuting the undifferentiated literal formula `HasPowerKLAtLiteral` and the repaired derivative
     predicate `HasPowerKLAt`; see `## Formalization Notes`).
3. **Section III (Prior Art: FCNN Architecture & Regularized Matrix Completion Losses)**:
   - Multi-layer FCNN parameter spaces, layerwise forward propagation, hidden-layer representations,
     and matrix reconstruction (Equations (18)–(20)).
   - Observation mask $\mathbf{N}$, unmasked and masked columnwise MSE, Frobenius-regularized
     losses $\ell(\boldsymbol{\theta})$ and $\mathcal{L}(\boldsymbol{\theta})$, column-to-matrix
     loss identity, and missing-entry matrix completion (Equations (21)–(26)).
4. **Section IV (Proposed DNN-NSR Model, Algorithm 1 & Convergence Analysis)**:
   - Section IV-A–B: $\ell_0$/rank objective (Equation (27)), hidden-layer outputs (Equations
     (28)–(29)), $\ell_1$/nuclear-norm surrogate objective $\mathcal{P}$ (Equation (30)),
     slack-constrained reformulation (Equation (31)), quadratic penalty problem (Equation (32)),
     smooth penalty coupling $g$, nonsmooth regularizers $r_h, r_v, r_\theta$, total penalty
     objective $Q$ for Problem $\mathcal{P}_\mu$ (Equations (33)–(36)), sublevel-set compactness,
     and quadratic-penalty convergence as $\mu_h, \mu_v \to 0^+$.
   - Section IV-C–D: Alternating proximal subproblems and quadratic proximal majorizer (Equations
     (37)–(43)), Nesterov extrapolation and projected gradient update (Equations (44)–(47)),
     closed-form block updates for $\mathbf{h}_q^{(i)}$ and $\mathbf{V}^{(j)}$ (Equations
     (48)–(56)), missing-entry recovery (Equation (57)), Algorithm 1 adaptive step-size/extrapolation
     rules and stopping thresholds $\mathrm{C1}_k$ and $\mathrm{C2}_k$, and **Proposition 1**
     (Equation (58), together with `not_isLSmooth_smoothCoupling_id_twoLayer` showing why
     compact-box restriction is necessary).
   - **Proposition 2** (Equations (59)–(60) and proof): blockwise descent inequalities, one-step
     Lyapunov invariant, finite-horizon telescoping, monotonicity $Q(\xi_K) \le Q(\xi_0)$, and
     summability of squared step differences.
   - **Proposition 3**: `exists_dnnnsrRun`, initial sublevel invariance, and boundedness of
     iterates.
   - **Theorem 1(a)–(d)**: step-$k$ subgradient error bound, cluster-point existence, continuity of
     regularizers and $Q$ along convergent subsequences, and stationarity
     ($0 \in \partial Q(\bar{\xi})$).
   - **Proposition 4, Theorem 2 & Theorem 3**: formal refutation of Proposition 4 for arbitrary
     $C^\infty$/$C^2$ activations via `flatOscillatoryAct`
     (`exists_contDiff_activation_not_isSubdiffKLFun_totalObjectiveEReal`), repaired semialgebraic KL
     proof (`proposition_4_isSubdiffKLFun_totalObjectiveEReal`) and smooth semialgebraic witness
     `rationalSigmoid`, quadratic Lyapunov KL transfer (`isSubdiffKLFun_add_quad_diff`), finite-length
     convergence $\sum_k \|\xi_{k+1} - \xi_k\| < \infty$ and $\xi_k \to \bar{\xi}$ under uniform
     smoothness and extrapolation bounds ($0 < L_{\min} \le L_{\theta, k} \le L_{\max}$ and
     $\delta_k \le \delta_{\max} < 1$, without requiring $\delta_{\max} L_{\max} < L_{\min}$), and
     a joint intended-domain non-vacuity witness
     (`exists_nondegenerate_dnnnsrRun_global_convergence`).
5. **Section V (Synthetic Matrix Model & Evaluation Metrics)**:
   - Smooth synthetic activation $g(x) = 1.71 \tanh(\frac{2}{3}x)$ and synthetic matrix generator,
     PSNR and its monotonicity, relative unobserved MSE, SSIM with $\mathrm{SSIM} \le 1$, and NMAE.
     Empirical simulation tables and plots in Section V report experimental runs rather than
     mathematical theorems; their underlying analytic definitions and inequalities are formalized in
     `NetworkArchitecture.lean`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_10232/ProximalOperators.lean` | Section I matrix completion problems (Equations (1)–(3)), Section II-B Definition 1 (Equation (4)), Lemma 1 (Equation (5)), Definition 2 & Lemma 2 (Equations (6)–(8)), Lemma 3 clamping proximal map (Equations (9)–(10)), and counterexample to un-barred Equation (10). |
| `Papers/arxiv_2403_10232/SmoothnessKL.lean` | Section II-C–E $L$-smoothness (Definition 3, Equation (11)), Lemma 4 (Equation (12)), Lemma 5 Descent Lemma (Equation (13)), Lemma 6 three-point identity (Equation (14)), Lemma 7 Young's inequality (Equation (15)), Definition 4 critical points, and Definition 5 power-KL counterexamples (`HasPowerKLAtLiteral`) and derivative bridges (`HasPowerKLAt`, Equations (16)–(17)). |
| `Papers/arxiv_2403_10232/NetworkArchitecture.lean` | Sections III & V multi-layer FCNN architecture (Equations (18)–(20)), observation mask, Frobenius-regularized losses and recovery (Equations (21)–(26)), synthetic activation/matrix, and PSNR/SSIM/NMAE metrics. |
| `Papers/arxiv_2403_10232/PenaltyObjective.lean` | Section IV-A–C nonsmooth objectives (Equations (27)–(31)), slack variables, smooth coupling $g$, regularizers $r_h, r_v, r_\theta$, total penalty objective $Q$ (Equations (32)–(36)), and Nesterov extrapolation (Equation (44)). |
| `Papers/arxiv_2403_10232/PenaltyProperties.lean` | Section IV-B & IV-D continuity, properness, lower semicontinuity, compactness of sublevel sets, minimizer existence, and quadratic-penalty convergence as $\mu_h, \mu_v \to 0^+$. |
| `Papers/arxiv_2403_10232/ProximalUpdates.lean` | Section IV-C–D parameter box projection, block proximal updates (Equations (37)–(57)), Algorithm 1 schedule and `DNNNSRRun`, Proposition 1 (Equation (58)), and global non-$L$-smoothness counterexample. |
| `Papers/arxiv_2403_10232/SemialgebraicKLObjective.lean` | Section IV-D Proposition 4: flat oscillatory $C^\infty$ counterexample (`flatOscillatoryAct`), semialgebraic KL theorem (`proposition_4_isSubdiffKLFun_totalObjectiveEReal`), and `rationalSigmoid` witness. |
| `Papers/arxiv_2403_10232/LyapunovDescent.lean` | Section IV-D block descent, one-epoch Lyapunov inequality, Proposition 2 (Equations (59)–(60)), `exists_dnnnsrRun`, and Proposition 3 boundedness. |
| `Papers/arxiv_2403_10232/StepSubgradientBound.lean` | Section IV-D uniform `hiddenOutput` Lipschitz bound on parameter boxes and step-$k$ limiting subgradient error bound. |
| `Papers/arxiv_2403_10232/SubsequenceConvergence.lean` | Section IV-D Theorem 1(a)–(d) subsequence convergence, regularizer/objective continuity, and stationarity. |
| `Papers/arxiv_2403_10232/GlobalConvergence.lean` | Section IV-D quadratic Lyapunov KL transfer, Theorem 2, Theorem 3 global convergence, and joint non-vacuity witness (`exists_nondegenerate_dnnnsrRun_global_convergence`). |
| `Papers/arxiv_2403_10232.lean` | Top-level paper umbrella module re-exporting all 11 modules above. |
