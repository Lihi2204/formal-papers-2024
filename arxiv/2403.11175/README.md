# `arXiv:2403.11175v1`: Prior-Dependent Analysis of Posterior Sampling RL with Function Approximation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
of Yingru Li and Zhi-Quan Luo, *"Prior-dependent analysis of posterior sampling reinforcement
learning with function approximation"* (`arXiv:2403.11175v1`).

## Source & Attribution

- **Title**: *Prior-dependent analysis of posterior sampling reinforcement learning with function approximation*
- **Author(s)**: Yingru Li, Zhi-Quan Luo
- **Copyright**: Copyright © 2024 Yingru Li, Zhi-Quan Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11175 (`arXiv:2403.11175v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2403_11175.lowerBoundConjecture` formalizes the open lower-bound conjecture from `appendix/lower-bound-conjecture.tex` purely as a `Prop` definition without any kernel axiom.

## Scope and Verification Summary

- **Main results proved**:
  - **Prior-dependent Bayesian regret bound**:
    `Papers.arxiv_2403_11175.thm_inhomo_bayesian_regret` proves
    $$\mathfrak{B}\Re(\mathrm{prior}, \mathrm{PSRL}, L) \le
    \sqrt{2 d H^3 L \sum_{h=0}^{H-1} \log \det(\mathbf{I} + L \boldsymbol{\Gamma}_{1, h})}$$
    under `IsLinearMixturePSRL`, `AsmpFeature`, `AsmpMutualIndependence`, and square-integrable
    `θStar`.
  - **Prior-free specialization**:
    `Papers.arxiv_2403_11175.fact_bounded`, `Papers.arxiv_2403_11175.rem_prior_free_logDet`,
    and `Papers.arxiv_2403_11175.rem_prior_free` establish the bounded-norm covariance Loewner
    bounds and $\sqrt{2}\,d\sqrt{H^4 L \log(1 + L B^2)}$ bound under `AsmpBoundedNorm`.
  - **Value-targeted analysis & variance reduction**: General prior/noise posterior variance
    reduction (`posteriorVarianceReduction` for  and
    `posteriorVarianceReduction_inv` for ), linear decoupling
    (`linear_decoupling`, `cor_linear_decoupling_centered`/`_diff`,
    `condExp_linear_decoupling_centered`/`_diff`), dynamic programming value iteration and
    simulation/error decompositions (`dpviPolicy`, `isOptimalPolicy_dpviPolicy`,
    `estimation_error_decomposition`, `martingale_diff_condExp`, `simulation_lemma`), multi-episode
    value-augmented posterior equivalence (`condDistrib_θStar_aug_eq`,
    `condIndep_obsHist_θStar_augHist`), PSRL posterior variance reduction
    (`psrl_posterior_variance_reduction`, `_clipped`, `_inv`), trajectory/PSRL law of total
    variance (`sum_true_value_variance_traj*`, `cor_sum_true_value_variance`), virtual-vs-true
    variance difference (`var_virtual_sub_var_true_le`), Choice-1 cumulative variance
    (`prop_sum_virtual_value_variance_horizon`), cumulative elliptical potential
    (`potential_lemma`, `prop_cumulative_potential`), and regret decompositions
    (`prop_regret_decompose_0`, `prop_regret_decompose_abs`, `prop_regret_decompose_val`).
  - **Joint non-vacuity**: `Papers.arxiv_2403_11175.psrl_hypotheses_jointly_inhabited`
    (`Papers/arxiv_2403_11175/JointWitness.lean`) constructs an explicit non-degenerate joint
    process (`L = 2`, `H = 2`, `d = 2`, `B = 2`) with strictly non-zero stagewise prior covariances
    satisfying `IsLinearMixturePSRL`, `AsmpFeature`, `AsmpMutualIndependence`, `AsmpBoundedNorm`,
    and $L^2$-integrability simultaneously.
  - **Open lower-bound conjecture**:
    `Papers.arxiv_2403_11175.IsLinearMixtureInteraction`,
    `Papers.arxiv_2403_11175.isLinearMixtureInteraction_of_isLinearMixturePSRL`, and
    `Papers.arxiv_2403_11175.lowerBoundConjecture` formalize the conjectured
    $\Omega(d H \sqrt{T \log T})$ lower bound purely as a `Prop` definition with no axioms.
  - **Counterexample and sharp repairs**: See `## Formalization Notes` below. In particular,
    `Papers.arxiv_2403_11175.one_episode_upper_bound_counterexample` refutes the literal
    $\sqrt{d}$ bound in  when $\sigma_{\min} = H/\sqrt{d}$;
    `Papers.arxiv_2403_11175.one_episode_upper_bound_repaired` proves the sharp
    $\sqrt{(4/3)\,d}$ bound; `Papers.arxiv_2403_11175.one_episode_upper_bound_abs` proves the
    uncentered $\sqrt{2d}$ bound; `Papers.arxiv_2403_11175.one_episode_upper_bound_horizon`
    verifies the literal $\sqrt{d}$ bound for Choice 1 ($\sigma_{\min} = H$); and step $(\star)$
    at `sections/regret_decompose.tex:173` (along with its invocation in the unnumbered Case 2
    appendix sketch) is bypassed completely by Choice 1 ($\sigma_{\min} = H$).

## Formalization Notes

This section records mathematical statement discrepancies identified while formalizing Yingru Li
and Zhi-Quan Luo, *"Prior-dependent analysis of posterior sampling reinforcement learning with
function approximation"* (`arXiv:2403.11175v1`). All discrepancies documented below are either
repaired with formal proofs under standard Lean axioms or bypassed by the paper's Choice 1
horizon-scale parameterization ($\sigma_{\min} = H$) used in the main regret bounds.

### 1. Clipped Conditional One-Episode Decoupling Inequality (, `sections/regret_decompose.tex:157-161`)

- **Compiled source claim**: In `sections/regret_decompose.tex:157-161` (`arXiv:2403.11175v1`),
  for any constant $\sigma_{\min} \ge H / \sqrt{d}$ and any $\mathcal{H}_{\ell, h}$-measurable
  random variable $\bar{\sigma}_{\ell, h} \ge \sigma_{\min}$ almost surely, the paper claims
  $$\mathbb{E}_\ell\!\left[\left|\langle \hat{\theta}_{\ell, h} - \mathbb{E}_\ell[\hat{\theta}_{\ell, h}], X_{\ell, h}\rangle\right|\right]
  \le \sqrt{d}\,\mathbb{E}_\ell\!\left[\bar{\sigma}_{\ell, h}^2 \cdot \left(1 \wedge \left(\frac{X_{\ell, h}}{\bar{\sigma}_{\ell, h}}\right)^{\!\top} \boldsymbol{\Gamma}_{\ell, h} \left(\frac{X_{\ell, h}}{\bar{\sigma}_{\ell, h}}\right)\right)\right]^{1/2}.$$
  *(Minor notation note at line 157: the preceding prose writes
  $(\hat{\theta}_{\ell, h} - \theta^*_h)^\top X_{\ell, h}$ when citing the $[0, H]$ value range,
  whereas  bounds the centered inner product
  $\hat{\theta}_{\ell, h} - \mathbb{E}_\ell[\hat{\theta}_{\ell, h}]$; its absolute value is
  also bounded a.s. by $H$ because $\hat{V}_{\ell, h} \in [0, H]$.)*
- **Discrepancy**: The literal constant $\sqrt{d}$ is false in general when $\sigma_{\min} =
  H / \sqrt{d}$ (even for $L = 1$ and $\sigma_{0, 0}^2 = 0$, so $\bar{\sigma}_{0, 0} = \sigma_{\min}$
  is deterministic). Writing $W = \bar{\sigma}^2 (1 \wedge Q/\bar{\sigma}^2)$ on the partition into
  the unclipped event $E^c = \{Q \le \bar{\sigma}^2\}$ (probability $1 - p$) and the clipped event
  $E = \{Q > \bar{\sigma}^2\}$ (probability $p$), one has $\mathbb{E}_\ell[\Delta] \le
  \min(H, p H + \sqrt{d \mathbb{E}_\ell[W \mathbf{1}_{E^c}]})$ while $\mathbb{E}_\ell[W] \ge
  p \sigma_{\min}^2 + \mathbb{E}_\ell[W \mathbf{1}_{E^c}]$. Maximizing
  $\min(H, p H + \sqrt{d B})^2 / (d (p (H^2 / d) + B))$ over $p \in [0, 1]$ and $B \ge 0$ gives
  a sharp ratio of $4/3 > 1$ (attained at $p = 1/2$, $B = H^2 / (4 d)$ when
  $\sigma_{\min} = H / \sqrt{d}$).
- **Formal refutation**: `Papers.arxiv_2403_11175.one_episode_upper_bound_counterexample` in
  `Papers/arxiv_2403_11175/ErrataCounterexample.lean` constructs an explicit finite PSRL instance
  ($L = 1$, $H = 25$, $d = 64$, $|\mathcal{S}| = 2$, $|\mathcal{A}| = 64$, $\sigma_{\min} = 25/8 =
  H/\sqrt{d}$, $\sigma_{0,0}^2 = 0$, and non-uniform prior $w_0 = 1/8$, $w_k = 1/72$ for $k \neq 0$)
  satisfying all standing hypotheses (`IsLinearMixturePSRL`, `AsmpFeature`,
  `AsmpMutualIndependence`, and `MemLp (θStar j) 2 P`) under standard Lean axioms, for which the
  conditional LHS equals $70/3$ almost surely while the literal squared $\sqrt{d}$ bound evaluates
  to $37433/72 < 39200/72 = (70/3)^2$.
- **Sharp repair & Choice 1 validity**:
  - `Papers.arxiv_2403_11175.sharp_clipped_decoupling_scalar` and
    `Papers.arxiv_2403_11175.one_episode_upper_bound_repaired`
    (`Papers/arxiv_2403_11175/ErrataAnalysis.lean`) prove the sharp repaired inequality with
    constant $\sqrt{(4/3)\,d}$ for all $\sigma_{\min} \ge H/\sqrt{d}$ (and $\sigma_{\min} \ge H$
    when $d = 0$).
  - `Papers.arxiv_2403_11175.one_episode_upper_bound_abs`
    (`Papers/arxiv_2403_11175/ErrataAnalysis.lean`) verifies the uncentered companion bound
     (`sections/regret_decompose.tex:163-164`) with
    literal factor $\sqrt{2 d}$ for all $\sigma_{\min} \ge H/\sqrt{d}$.
  - `Papers.arxiv_2403_11175.one_episode_upper_bound_horizon`
    (`Papers/arxiv_2403_11175/RegretDecomposition.lean`) verifies that at Choice 1
    ($\sigma_{\min} = H$), $X_{\ell, h}^\top \boldsymbol{\Gamma}_{\ell, h} X_{\ell, h} \le H^2
    \le \bar{\sigma}_{\ell, h}^2$ almost surely, so no clipping occurs and the literal factor
    $\sqrt{d}$ holds.

### 2. Factoring Step $(\star)$ (`sections/regret_decompose.tex:173`) and Choice 2 Variance Sketch (`sections/sketch.tex:58`, `appendix/addtional_prop_proof.tex:7-53`)

- **Compiled source step**: In `sections/regret_decompose.tex:173` (`arXiv:2403.11175v1`), the
  derivation of  writes
  $$\mathbb{E}\!\left[\bar{\sigma}_{\ell, h}^2 \cdot \left(1 \wedge \left\|\frac{X_{\ell, h}}{\bar{\sigma}_{\ell, h}}\right\|^2_{\boldsymbol{\Gamma}_{\ell, h}}\right)\right]^{1/2}
  \stackrel{(\star)}{\le}
  \mathbb{E}[\bar{\sigma}_{\ell, h}^2]^{1/2} \cdot \mathbb{E}\!\left[1 \wedge \left\|\frac{X_{\ell, h}}{\bar{\sigma}_{\ell, h}}\right\|^2_{\boldsymbol{\Gamma}_{\ell, h}}\right]^{1/2}.$$
- **Discrepancy**: For non-constant random $\bar{\sigma}_{\ell, h}$, the inequality
  $\mathbb{E}[A B]^{1/2} \le \mathbb{E}[A]^{1/2} \mathbb{E}[B]^{1/2}$ reverses Cauchy–Schwarz
  (Cauchy–Schwarz bounds $\mathbb{E}[(AB)^{1/2}] \le \mathbb{E}[A]^{1/2}\mathbb{E}[B]^{1/2}$, not
  $\mathbb{E}[AB]^{1/2}$). When $1 \wedge \|X_{\ell, h}/\bar{\sigma}_{\ell, h}\|^2_{\boldsymbol{\Gamma}_{\ell, h}}$
  is positively correlated with large $\bar{\sigma}_{\ell, h}^2$ (for example, $\bar{\sigma}^2 = H^2$
  with probability $1/d$ where the clipped potential equals $1$, and $\bar{\sigma}^2 = H^2/d$
  otherwise where it equals $0$), the LHS can exceed the RHS by a factor of $\Theta(\sqrt{d})$.
- **Impact and resolution**:
  - For Choice 1 ($\sigma_{\min} = H$), specified explicitly at `sections/regret_decompose.tex:176`,
    `sections/sketch.tex:32,49-53,92-94`, and `sections/statement.tex:35-54`, one has
    $\bar{\sigma}_{\ell, h}^2 = H^2$ almost surely (`stageVar_clipped_horizon_ae_eq`), so
    $\mathbb{E}[\bar{\sigma}_{\ell, h}^2 \cdot p_{\ell, h}] =
    \mathbb{E}[\bar{\sigma}_{\ell, h}^2] \mathbb{E}[p_{\ell, h}]$ holds as an equality. All of
    `prop_regret_decompose_abs`, `prop_regret_decompose_val`, `prop_sum_virtual_value_variance_horizon`,
    `thm_inhomo_bayesian_regret`, `rem_prior_free_logDet`, and `rem_prior_free` are proved under
    standard Lean axioms with no dependence on $(\star)$.
  - In `sections/sketch.tex:44-58` and `appendix/addtional_prop_proof.tex:7-53`, Proposition
     itself states only Case 1 ($\sigma_{\min} = H$); the
    adjacent unnumbered Case 2 ($\sigma_{\min} = H/\sqrt{d}$) variance sketch invokes
    `\cref{prop:regret-decompose}` at `appendix/addtional_prop_proof.tex:35-39` with non-constant
    $\bar{\sigma}_{\ell, h}$ (and writes $\hat{V}_{\ell, h}$ for $\hat{V}_{\ell, h+1}$ at
    `sections/sketch.tex:61` as well as an unspecified dimension cutoff $d \gtrsim H$). Because
    neither main result (`thm:inhomo-bayesian-regret-0`, `rem:prior-free-0`) uses Choice 2, the
    formalization proves every sound variance component (`lem:sum-true-value-variance`,
    `cor:sum-true-value-variance`, `lem:diff-virtual-true`, and Choice 1 of
    ) in `Papers/arxiv_2403_11175/VarianceAnalysis.lean`
    without relying on step $(\star)$.

### 3. Informal General Regret Decomposition (, `sections/analysis_perspective.tex:248-255`)

- **Compiled source claim**: `sections/analysis_perspective.tex:248-255` (`arXiv:2403.11175v1`)
  informally writes that for any episode and stage $h$,
  $\mathbb{E}[\sum_{\ell=1}^L |\Delta_{\ell, h}(s_{\ell, h})|]$ is bounded by
  $\sqrt{d\,\mathbb{E}[\sum_{\ell=1}^L \sum_{h=0}^{H-1} \|X_{\ell, h}\|^2_{\boldsymbol{\Gamma}_{\ell, h}}]}$,
  stating that no additional assumptions beyond linear mixture MDPs are needed.
- **Discrepancy & formalization**: Converting the sum of $L H$ per-step decoupling bounds into a
  single square root via Cauchy–Schwarz introduces a factor of $\sqrt{2 L H}$ inside the
  radical (alongside the factor $2$ from uncentered decoupling `cor:linear-decoupling`), and
  finite $L^2$ moments of $X_{\ell, h}$ are ensured by `AsmpFeature` (or boundedness of
  value-correlated features). `Papers.arxiv_2403_11175.prop_regret_decompose_0` in
  `Papers/arxiv_2403_11175/RegretDecomposition.lean` formalizes the exact bound
  $\sqrt{2 d L H\,\mathbb{E}[\sum_{\ell, j} X_{\ell, j}^\top \boldsymbol{\Gamma}_{\ell, j} X_{\ell, j}]}$
  under `AsmpFeature`.

### 4. Extra Factor $d$ in Prose of Prior-Free Bound (, `sections/statement.tex:48-54`)

- **Compiled source claim**: In `sections/statement.tex:50` (`arXiv:2403.11175v1`), the prose
  before the displayed regret bound writes
  $\log \det(\mathbf{I} + d L \boldsymbol{\Gamma}_{1, h}) \le d \log(1 + d L B^2)$, whereas the
  displayed bound at line 52 (matching `thm:inhomo-bayesian-regret-0` at line 40) uses
  $\log \det(\mathbf{I} + L \boldsymbol{\Gamma}_{1, h}) \le d \log(1 + L B^2)$, yielding
  $\sqrt{2}\,d\sqrt{H^4 L \log(1 + L B^2)}$.
- **Resolution**: Both inequalities are mathematically valid under `AsmpBoundedNorm`; the
  formalization proves both the prose log-determinant bound (`rem_prior_free_logDet`) and the
  displayed prior-free regret bound (`rem_prior_free`) in
  `Papers/arxiv_2403_11175/MainRegretBound.lean`.

## Module Map

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2403_11175.lean` | Root umbrella re-exporting all 15 modules under `Papers.arxiv_2403_11175`. |
| `Papers/arxiv_2403_11175/MDP.lean` | Measurable finite-horizon MDPs, value iteration (`algorithm:dpvi`), Ionescu–Tulcea trajectories, error decomposition (`lem:decomposition`), martingale difference (`lem:martingale-diff`), simulation lemma (`lem:simulation`), value-correlated features (`def:value-cor-feat`), linear mixture kernels, `AsmpFeature`. |
| `Papers/arxiv_2403_11175/PosteriorVariance.lean` | Entrywise conditional matrix expectation (`condExpMatrix`) and general posterior variance reduction (`lem:vr-posterior`, `rem:posterior-vr`). |
| `Papers/arxiv_2403_11175/AnalysisTools.lean` | Matrix elliptical potential (`lem:potential`), conditional log-determinant Jensen bound, and unconditional/conditional linear decoupling (`lem:linear-decoupling`, `cor:linear-decoupling`, `lem:linear-decoupling-0`). |
| `Papers/arxiv_2403_11175/CondIndep.lean` | Conditional independence semigraphoid calculus and invariance of conditional covariances and regular conditional distributions. |
| `Papers/arxiv_2403_11175/PSRLProcess.lean` | Multi-episode PSRL process (`IsLinearMixturePSRL`), histories (`obsHist`, `algHist`, `augHist`, `stageHist`), `postCov`, `stageVar`, `clippedStageStdSq`, and `bayesianRegret`. |
| `Papers/arxiv_2403_11175/PSRLCondIndep.lean` | `AsmpMutualIndependence`, `priorCov`, `postCov_zero_ae_eq_priorCov`, multi-episode conditional independence, and augmented posterior equivalence (`lem:aug-posterior-equiv`). |
| `Papers/arxiv_2403_11175/PSRLValueDecomp.lean` | Parametric value measurability, pessimism vanishing, and history-conditioned linear error decompositions (`lem:simulation-history`, `lem:linear-decomposition`, `lem:linear-decomposition-0`). |
| `Papers/arxiv_2403_11175/PSRLPosteriorVar.lean` | Centered deviation corollary (`cor:linear-decompose`), response moments, and PSRL posterior variance reduction (`thm:vd`, `rem:sigmabar`). |
| `Papers/arxiv_2403_11175/VarianceAnalysis.lean` | Trajectory and PSRL cumulative true-value variance (`lem:sum-true-value-variance`, `cor:sum-true-value-variance`), variance difference (`lem:diff-virtual-true`), and Choice-1 clipped cumulative variance (`prop:sum-virtual-value-variance`). |
| `Papers/arxiv_2403_11175/CumulativePotential.lean` | Conditional and unconditional cumulative potential (`prop:cumulative-potential`), `AsmpBoundedNorm`, `fact_bounded` (`fact:bounded`), and prior-free log-det bound. |
| `Papers/arxiv_2403_11175/RegretDecomposition.lean` | Horizon-scale ($\sigma_{\min} = H$) one-episode decoupling, `prop_regret_decompose_0` (`prop:regret-decompose-0`), and `prop_regret_decompose_abs` / `_val` (`prop:regret-decompose`). |
| `Papers/arxiv_2403_11175/MainRegretBound.lean` | Main regret theorems (`thm_inhomo_bayesian_regret`, `rem_prior_free_logDet`, `rem_prior_free`), general adapted interaction `IsLinearMixtureInteraction`, and `lowerBoundConjecture`. |
| `Papers/arxiv_2403_11175/JointWitness.lean` | Non-degenerate joint witness `psrl_hypotheses_jointly_inhabited` (`L = 2, H = 2, d = 2, B = 2`). |
| `Papers/arxiv_2403_11175/ErrataAnalysis.lean` | Sharp $\sqrt{(4/3)\,d}$ clipped decoupling repair (`one_episode_upper_bound_repaired`) and uncentered $\sqrt{2d}$ bound (`one_episode_upper_bound_abs`). |
| `Papers/arxiv_2403_11175/ErrataCounterexample.lean` | Explicit finite counterexample `one_episode_upper_bound_counterexample` refuting literal  for $\sigma_{\min} = H/\sqrt{d}$. |
