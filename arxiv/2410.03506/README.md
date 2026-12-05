# Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource Allocation

Lean 4 formalization of **"Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource Allocation"** (`arXiv:2410.03506v1`) by Mustafa S. Abbas, Zahra Mobini, Hien Quoc Ngo, and Michail Matthaiou.

## Source & Attribution

- **Title**: *Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource Allocation*
- **Author(s)**: Mustafa S. Abbas, Zahra Mobini, Hien Quoc Ngo, Michail Matthaiou
- **Copyright**: Copyright © 2024 Mustafa S. Abbas, Zahra Mobini, Hien Quoc Ngo, Michail Matthaiou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03506 (`arXiv:2410.03506v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Equation (27) equivalence assertion** (`\label{eq:apgopt}`, indexed as Proposition 27 (Globecom.tex:590), `arXiv:2410.03506v1`; stated as an inline equivalence claim in `Globecom.tex`, lines 588–592, rather than a numbered `proposition` environment): Refuted by `Papers.arxiv_2410_03506.eq27_finite_X_refutation`, with counterexample system non-vacuity `Papers.arxiv_2410_03506.eq27_refutation_system_nonvacuity` and unique feasible power allocation `Papers.arxiv_2410_03506.eq27_refutation_feasible_power_unique` (`Eq27AndBenchmark.lean`). The paper states (`Globecom.tex`, lines 588–592) that the reformulated mixed-integer QoS-constrained problem (16) (`IsFeasibleTheta`) can be expressed equivalently as minimizing the quadratically penalized objective $g(\boldsymbol{\vartheta})$ (Equation (26)) over the continuous convex set $\widehat{\mathcal{C}}$:
  $$\min_{\boldsymbol{\vartheta} \in \widehat{\mathcal{C}}} g(\boldsymbol{\vartheta}).$$
  For every finite choice of positive penalty parameters $X, \mu_1, \mu_2, \mu_3 > 0$, this equivalence fails: on the non-degenerate $1$-AP, $1$-unicast-user, $1$-multicast-group ($1$-user) system constructed in `Papers.arxiv_2410_03506.eq27_refutation_system_nonvacuity` (which satisfies all standing assumptions $U + M \le \tau < T$, $1 \le K_{\max} \le U + M$, positive fading and estimation variances, strictly positive QoS thresholds, and joint feasibility in `InConvexFeasibleSet`, `IsFeasibleTheta`, and `IsFeasibleOrig`), the feasible power allocation is uniquely pinned at $(\theta_{0,0}, \bar{\theta}_{0,0}) = (3/10, 4/10)$ (`Papers.arxiv_2410_03506.eq27_refutation_feasible_power_unique`). Because the squared hinge QoS penalties $(\max(0, \mathrm{SE}_{\mathrm{QoS}} - \mathrm{SE}))^2$ have zero derivative at the active QoS boundary while the weighted sum SE objective has non-zero first-order slope, perturbing $\bar{\theta}_{0,0}$ downward yields an infeasible point $\boldsymbol{\vartheta} \in \widehat{\mathcal{C}}$ with strictly lower $g(\boldsymbol{\vartheta})$ than both $-\mathrm{weightedSumSETheta}$ and $g(\boldsymbol{\vartheta}_{\mathrm{feas}})$ for every feasible point of Problem (16) (`Papers.arxiv_2410_03506.eq27_finite_X_refutation`).

Downstream dependent theorems (relying on refuted Eq. (27)): None—Subsections III-A.1–III-A.2 and Algorithm 1 compute gradients, Euclidean projections, Lipschitz smoothness, and APG iterates directly for the continuous penalized objective $g(\boldsymbol{\vartheta})$ over $\widehat{\mathcal{C}}$ (Equation (26)), and Section IV models large-scale fading (Equation (51)), without asserting any theorem equating stationary points or minimizers of (27) with solutions of (16) or (12), so every compiled result in Subsections III-A.1–III-A.2, Algorithm 1, and Section IV is formalized directly. The finite-penalty equivalence claim in Problem (27) itself (equating (27) with Problems (16) and (12) for finite $X, \mu_1, \mu_2, \mu_3 > 0$) is refuted directly by `Papers.arxiv_2410_03506.eq27_finite_X_refutation`.

## Formalization Notes

The notes below record mathematical clarifications and source-expression discrepancies identified during the Lean 4 formalization of `arXiv:2410.03506v1`, together with their formal witnesses and exact statements in `namespace Papers.arxiv_2410_03506`.

---

### 1. Shared-Pilot Multicast Coherent Beamforming Gain in Equation (11) and Equation (15)

- **Location in `arXiv:2410.03506v1`**: Section II-B, Proposition 1 (`\label{Theorem3}`, `Globecom.tex`, line 409), Equation (11) (`\label{eq:sinrmk}`, `Globecom.tex`, line 350), and Section III-A, Equation (15) (`\label{eq:sinrmkth}`, `Globecom.tex`, line 453).
- **Notes**: In Section II-A (`Globecom.tex`, line 311 and Equation (3), line 341), all users $t \in \mathcal{K}_m$ in multicast group $m$ share the same pilot $\boldsymbol{\varphi}_m$, and AP $n$ precodes the multicast signal using the aggregate group channel estimate
  $$\mathbf{\hat{t}}_{n,m} = \sum_{t \in \mathcal{K}_m} \mathbf{\hat{t}}_{n,m,t} = \frac{\sqrt{\tau p_{\mathrm{ul}}} \sum_{t \in \mathcal{K}_m} \lambda_{n,m,t}}{\tau p_{\mathrm{ul}} \sum_{t \in \mathcal{K}_m} \lambda_{n,m,t} + 1} \mathbf{\check{y}}_{n,p,m}.$$
  Because $\mathbf{\check{y}}_{n,p,m} = \sqrt{\tau p_{\mathrm{ul}}} \sum_{t \in \mathcal{K}_m} \mathbf{t}_{n,m,t} + \mathbf{W}_{n,p}\boldsymbol{\varphi}_m$ contains $\mathbf{t}_{n,m,k}$, every summand $\mathbf{\hat{t}}_{n,m,t}$ ($t \in \mathcal{K}_m$) is correlated with $\mathbf{t}_{n,m,k}$:
  $$\mathbb{E}\big[\mathbf{t}_{n,m,k}^T \mathbf{\hat{t}}_{n,m,t}^*\big] = L \frac{\tau p_{\mathrm{ul}} \lambda_{n,m,k} \lambda_{n,m,t}}{\tau p_{\mathrm{ul}} \sum_{s \in \mathcal{K}_m} \lambda_{n,m,s} + 1}.$$
  Summing over all $t \in \mathcal{K}_m$ yields the coherent mean signal gain
  $$\mathbb{E}\big[\mathbf{t}_{n,m,k}^T \mathbf{\hat{t}}_{n,m}^*\big] = L \frac{\tau p_{\mathrm{ul}} \lambda_{n,m,k} \sum_{t \in \mathcal{K}_m} \lambda_{n,m,t}}{\tau p_{\mathrm{ul}} \sum_{s \in \mathcal{K}_m} \lambda_{n,m,s} + 1} = L \sqrt{\xi_{n,m,k} \zeta_{n,m}},$$
  whereas the numerator of Equation (11) retains only the $t = k$ term $L \xi_{n,m,k} = \mathbb{E}[\mathbf{t}_{n,m,k}^T \mathbf{\hat{t}}_{n,m,k}^*]$ (yielding $\bar{\theta}_{n,m} \xi_{n,m,k} / \sqrt{\zeta_{n,m}}$ in Equation (15) instead of $\bar{\theta}_{n,m} \sqrt{\xi_{n,m,k}}$). The two expressions coincide when $|\mathcal{K}_m| = 1$, and differ strictly when $|\mathcal{K}_m| \ge 2$ with positive large-scale fading coefficients.
- **Formalization & Witnesses (`SystemDefs.lean`, `StochasticEstimation.lean`, `DownlinkSignals.lean`, `DownlinkPowerUatF.lean`, `DownlinkUatF.lean`)**:
  - Both the paper's expression `Papers.arxiv_2410_03506.multicastSINR` (Equation (11)) and the full shared-pilot expression `Papers.arxiv_2410_03506.multicastSINRCoherent` are defined in `SystemDefs.lean` (with stochastic outcome-level received signal, desired gain, and effective noise definitions in `DownlinkPowerUatF.lean`).
  - `Papers.arxiv_2410_03506.multicastChannelEst_moments_cfMIMOProbMeasure` and `Papers.arxiv_2410_03506.integral_vecTransposeMul_multicast_groupEst` (`StochasticEstimation.lean`) derive $\mathbb{E}[\mathbf{t}_{n,m,k}^T \mathbf{\hat{t}}_{n,m}^*] = L \sqrt{\xi_{n,m,k} \zeta_{n,m}}$ directly from the Gaussian product probability space `CFMIMOOutcome`.
  - `Papers.arxiv_2410_03506.multicastCoherentMeanGain_eq_sum`, `Papers.arxiv_2410_03506.multicastEstVar_prod_eq_sq`, `Papers.arxiv_2410_03506.multicastSINR_eq_uatf_quotient`, and `Papers.arxiv_2410_03506.multicastSINRCoherent_eq_uatf_quotient` (`DownlinkSignals.lean`) formalize both UatF SINR quotients and the cross-correlation sum identity.
  - `Papers.arxiv_2410_03506.multicastSINRCoherent_eq_multicastSINR_of_subsingleton` (`DownlinkSignals.lean`) and `Papers.arxiv_2410_03506.multicastSINR_eq_stochasticUatF_of_subsingleton` (`DownlinkUatF.lean`) prove equality when `Subsingleton (K m)`, while `Papers.arxiv_2410_03506.multicastSINRCoherent_gt_multicastSINR_counterexample` (`DownlinkSignals.lean`) and `Papers.arxiv_2410_03506.stochastic_multicast_uatf_gt_multicastSINR_witness` (`DownlinkUatF.lean`) construct admissible two-user witnesses (`K m = Fin 2`, `τ = 2`, `T = 4`, `p_ul = 1/2`, `η = η_mc = 1/4`, Eq. (7) power `≤ 1`) where `multicastSINR < multicastSINRCoherent` (`multicastSINRCoherent = 4 * multicastSINR`).

---

### 2. Constraint Quantifiers, Coupling Condition ($L \ge 1$), and Equation (27) Finite-Penalty Inequivalence

- **Location in `arXiv:2410.03506v1`**: Section III and Subsection III-A, Equations (12f) (`Globecom.tex:441`), (16b) (`Globecom.tex:493`), (16f) (`Globecom.tex:497`), (19) (`Globecom.tex:514-519`), (21) (`Globecom.tex:543`), and (27) (`\label{eq:apgopt}`, `Globecom.tex:590`).
- **Notes**:
  1. Equations (12f), (16f), and (21) print `∀ m` after the per-AP capacity inequality $\sum_{u} a_{n,u} + \sum_{m} \bar{a}_{n,m} \le K_{\max}$, whereas the surrounding text (`Globecom.tex`, line 446, "served by each AP") specifies quantification over APs $n \in \mathcal{N}$; Equation (16b) writes `∀ u, m` omitting `k`. In `ProblemDefs.lean`, `IsFeasibleOrig.c5_capacity`, `IsFeasibleTheta.c5_capacity`, `InConvexFeasibleSet.z_capacity`, and `IsFeasibleTheta.c1_multicast` quantify over `∀ n : N` and `∀ m : M, ∀ k : K m`.
  2. Equation (19) writes $\theta_{n,u}^2 \le a_{n,u}$ and $\bar{\theta}_{n,m}^2 \le \bar{a}_{n,m}$ without explicitly citing $L \ge 1$; this inequality follows from the per-AP power budget $L(\sum_u \theta_{n,u}^2 + \sum_m \bar{\theta}_{n,m}^2) \le 1$ whenever $L \ge 1$ (matching the discrete antenna count $L \in \mathbb{N}_{\ge 1}$).
  3. Equation (27) (`\label{eq:apgopt}`, `Globecom.tex:590`) fails for every finite choice of positive penalty parameters $X, \mu_1, \mu_2, \mu_3 > 0$; see `## Refuted Key Results` above.
- **Formalization & Witnesses (`PenaltyAnalysis.lean`, `Eq27AndBenchmark.lean`)**:
  - `Papers.arxiv_2410_03506.zero_unicast_iff_sq_le_assoc`, `Papers.arxiv_2410_03506.zero_multicast_iff_sq_le_assoc`, and `Papers.arxiv_2410_03506.apgObjective_eq_neg_weightedSumSETheta_iff_isFeasibleTheta_of_one_le_L` (`PenaltyAnalysis.lean`) prove exact equivalence under `1 ≤ L`, while `Papers.arxiv_2410_03506.apgObjective_eq_neg_weightedSumSETheta_iff_isFeasibleTheta` holds for arbitrary $L$ with the quadratic coupling conditions explicit.
  - `Papers.arxiv_2410_03506.eq27_refutation_system_nonvacuity`, `Papers.arxiv_2410_03506.eq27_refutation_feasible_power_unique`, and `Papers.arxiv_2410_03506.eq27_finite_X_refutation` (`Eq27AndBenchmark.lean`) formalize the Case-2 refutation of Equation (27).

---

### 3. Omitted Cross-Interference Derivative Terms and Typographical Omissions in Equations (28), (33), (34), (35), and (38)

- **Location in `arXiv:2410.03506v1`**: Subsection III-A.1, Equations (28)–(38) and unnumbered display (`Globecom.tex`, lines 601–695).
- **Notes**:
  1. In Equation (15) (`\label{eq:sinrmkth}`, line 453), the denominator $V_{i,k}(\boldsymbol{\theta})$ of $\mathrm{SINR}_{i,k}(\boldsymbol{\theta})$ depends on the unicast variables $\theta_{n,u}$ via $p_{\mathrm{dl}} L \sum_{u \in \mathcal{U}} \sum_{n \in \mathcal{N}} \theta_{n,u}^2 \lambda_{n,i,k}$. Symmetrically, in Equation (14) (`\label{eq:sinruth}`, line 450), $V_i(\boldsymbol{\theta})$ depends on $\bar{\theta}_{n,m}$ via $p_{\mathrm{dl}} L \sum_{m \in \mathcal{M}} \sum_{n \in \mathcal{N}} \bar{\theta}_{n,m}^2 \beta_{n,i}$. Consequently, $\frac{\partial g(\boldsymbol{\vartheta})}{\partial \theta_{n,u}}$ includes the cross-interference derivatives of $\mathrm{SE}_{i,k}(\boldsymbol{\theta})$ and $\bar{C}_{1,m}(\boldsymbol{\theta})$ with respect to $\theta_{n,u}$ (omitted in Equation (28), line 602), and $\frac{\partial g(\boldsymbol{\vartheta})}{\partial \bar{\theta}_{n,m}}$ includes the cross-interference derivatives of $\mathrm{SE}_i(\boldsymbol{\theta})$ and $C_{1,u}(\boldsymbol{\theta})$ with respect to $\bar{\theta}_{n,m}$ (omitted in Equation (34), line 649).
  2. Equation (33) (`Globecom.tex`, lines 643–644) and printed Equation (38) (`Globecom.tex`, lines 692–694) omit `\max` before `(0, \theta_{n,u}^2 - z_{n,u}^2)` and `(0, \bar{\theta}_{n,m}^2 - \bar{z}_{n,m}^2)`.
  3. Equations (34) and (35) (`Globecom.tex`, lines 649 and 652), line 682, and the unnumbered display for $\frac{\partial \bar{C}_m(\boldsymbol{\vartheta})}{\partial \bar{\theta}_{n,m}}$ immediately preceding printed Equation (38) (`Globecom.tex`, lines 685–687; missing an equation number due to `\nonumber` inside `\begin{equation}\begin{split}`) write inner sum $\sum_{k \in \mathcal{K}_m}$ instead of $\sum_{k \in \mathcal{K}_i}$ (and lines 686–687 print `m \in \mathcal{M}` and $\mathrm{SE}_i(\boldsymbol{\theta})$ instead of `i \in \mathcal{M}` and $\mathrm{SE}_{i,k}(\boldsymbol{\theta})$).
- **Formalization & Witnesses (`OptDefs.lean`, `GradientParts.lean`, `Gradients.lean`, `Smoothness.lean`)**:
  - `Papers.arxiv_2410_03506.hasDerivAt_combinedPenaltyUnicast_z`, `Papers.arxiv_2410_03506.hasDerivAt_combinedPenaltyMulticast_theta`, and `Papers.arxiv_2410_03506.hasDerivAt_combinedPenaltyMulticast_z` (`GradientParts.lean`) prove the exact derivatives of $C_u$ and $\bar{C}_m$ with `\max` and consistent indexing $i \in \mathcal{M}, k \in \mathcal{K}_i$ restored.
  - `Papers.arxiv_2410_03506.hasDerivAt_multicastSETheta_by_theta` and `Papers.arxiv_2410_03506.hasDerivAt_unicastSETheta_by_theta_mc` (`GradientParts.lean`) prove the cross-interference derivatives `partialMulticastSEByTheta` and `partialUnicastSEByThetaMc`.
  - `Papers.arxiv_2410_03506.hasDerivAt_apgObjective_theta`, `Papers.arxiv_2410_03506.hasDerivAt_apgObjective_theta_mc`, `Papers.arxiv_2410_03506.hasDerivAt_apgObjective_z`, `Papers.arxiv_2410_03506.hasDerivAt_apgObjective_z_mc`, `Papers.arxiv_2410_03506.hasFDerivAt_apgObjEuclidean`, and `Papers.arxiv_2410_03506.hasGradientAt_apgObjEuclidean_of_feasible` (`Gradients.lean`) establish exact coordinatewise and multivariable Fréchet/gradient differentiability with `gradApgObjective`.
  - `Papers.arxiv_2410_03506.partialMulticastSEByTheta_ne_zero_witness` and `Papers.arxiv_2410_03506.partialUnicastSEByThetaMc_ne_zero_witness` (`Gradients.lean`) witness strict inequality between `partialApgObjectiveTheta`/`partialApgObjectiveThetaMc` and `partialApgObjectiveThetaPaper`/`partialApgObjectiveThetaMcPaper`.
  - `Papers.arxiv_2410_03506.gradApgObjective_lipschitzOn` and `Papers.arxiv_2410_03506.apgObjEuclidean_descent_lemma` (`Smoothness.lean`) establish Lipschitz smoothness of the complete gradient `gradApgObjective` and the quadratic descent inequality on `feasibleSetC`.

---

### 4. Radial-Then-Box Formula vs. Exact Euclidean Projection in Equation (42) for $K_{\max} > 1$

- **Location in `arXiv:2410.03506v1`**: Subsection III-A.2, printed Equations (39)–(40) (`\label{eq:proj}`, `Globecom.tex`, lines 702–705) and Equation (42) (`Globecom.tex`, lines 721–726).
- **Notes**: Equation (39) defines $\mathcal{P}_{\widehat{\mathcal{C}}}(\mathbf{r})$ as the minimum-distance Euclidean projection $\min_{\boldsymbol{\vartheta} \in \widehat{\mathcal{C}}} \|\boldsymbol{\vartheta} - \mathbf{r}\|^2$. For the $\mathbf{z}_n$ block, the feasible set is $[0, 1]^{U+M} \cap B(0, \sqrt{K_{\max}})$ (Equations (20)–(21)). Equation (42) defines the closed-form operator
  $$\mathbf{z}_n = \left[\frac{\sqrt{K_{\max}}}{\max\left(\sqrt{K_{\max}}, \|[\mathbf{r}_{2,n}]_0^+\|\right)} [\mathbf{r}_{2,n}]_0^+\right]_{1-},$$
  which first scales $[\mathbf{r}_{2,n}]_0^+$ onto the ball of radius $\sqrt{K_{\max}}$ and then clips each coordinate to $[0, 1]$. This operator always maps into $\widehat{\mathcal{C}}$, is idempotent on $\widehat{\mathcal{C}}$, and agrees with `GameTheory.hilbertProjection` whenever the radial scaling lands in $[0, 1]^{U+M}$ (in particular whenever $K_{\max} \le 1$). However, when $K_{\max} > 1$ and radial scaling leaves at least one coordinate strictly above $1$ while shrinking another coordinate below $1$, subsequent clipping reduces the norm strictly below $\sqrt{K_{\max}}$ and yields a feasible point that does not minimize $\|\mathbf{z}_n - \mathbf{r}_{2,n}\|^2$.
- **Formalization & Witnesses (`OptDefs.lean`, `ProjectionAPG.lean`)**:
  - `Papers.arxiv_2410_03506.projZAP_bounds`, `Papers.arxiv_2410_03506.projZAP_capacity`, and `Papers.arxiv_2410_03506.projZAP_idempotent` (`ProjectionAPG.lean`) prove feasibility and idempotence on $[0, 1]^\iota \cap B(0, \sqrt{K_{\max}})$.
  - `Papers.arxiv_2410_03506.projZAP_is_euclidean_projection_of_radial_le_one`, `Papers.arxiv_2410_03506.projZAP_is_euclidean_projection_of_le_one`, `Papers.arxiv_2410_03506.projAPGPoint_eq_hilbertProjection_of_radial_le_one`, and `Papers.arxiv_2410_03506.projAPGPoint_eq_hilbertProjection_of_le_one` (`ProjectionAPG.lean`) establish exact Euclidean projection optimality and equality with `GameTheory.hilbertProjection` under the radial condition and unconditionally for $0 < K_{\max} \le 1$.
  - `Papers.arxiv_2410_03506.projZAP_suboptimal_counterexample` and `Papers.arxiv_2410_03506.projAPGPoint_ne_hilbertProjection_counterexample` (`ProjectionAPG.lean`) prove suboptimality and `projAPGPoint 1 2 r ≠ GameTheory.hilbertProjection (feasibleSetC 1 2) _ _ _ r` for $K_{\max} = 2$ and $\mathbf{r}_{2,n} = (4, 1)$.

---

### 5. Iteration Index Shift in Equation (47) and Algorithm 1 Notation Notes

- **Location in `arXiv:2410.03506v1`**: Subsection III-A.2, Equations (43)–(50) and Algorithm 1 (`\label{algo}`, `Globecom.tex`, lines 730–809).
- **Notes**:
  1. Equation (46) (`Globecom.tex`, line 752) defines the non-monotone APG relaxation threshold via the exponential average $\sum_{o=1}^{\kappa} \zeta^{\kappa - o} g(\boldsymbol{\vartheta}^{(o)}) / \sum_{o=1}^{\kappa} \zeta^{\kappa - o}$ (printing $c^{(o)}$ on the left-hand side instead of $c^{(\kappa)}$, with $\zeta \in [0, 1)$ at lines 755 and 793). With $c^{(1)} = g(\boldsymbol{\vartheta}^{(1)})$, $b^{(1)} = 1$, and $b^{(o+1)} = \zeta b^{(o)} + 1$ (Equation (48), line 767), matching Equation (46) at step $o + 1$ requires $g(\boldsymbol{\vartheta}^{(o+1)})$ in the recursive numerator:
     $$c^{(o+1)} = \frac{\zeta b^{(o)} c^{(o)} + g(\boldsymbol{\vartheta}^{(o+1)})}{b^{(o+1)}},$$
     whereas Equation (47) (`\label{eq:cn+1}`, `Globecom.tex`, line 760) prints $g(\boldsymbol{\vartheta}^{(o)})$, repeating $g(\boldsymbol{\vartheta}^{(1)})$ at $o = 1$.
  2. Algorithm 1 Step 5 (`Globecom.tex`, line 797) prints step size $\alpha_{\boldsymbol{\vartheta}}$ instead of the extrapolated step size $\alpha_{\overline{\boldsymbol{\vartheta}}}$ in Equation (45) (line 744).
- **Formalization & Witnesses (`OptDefs.lean`, `ProjectionAPG.lean`, `TrajectoryAPG.lean`)**:
  - `Papers.arxiv_2410_03506.apgRelaxAvgClosed_succ` (`ProjectionAPG.lean`) proves that `apgRelaxAvgClosed` (Equation (46)) satisfies the exact recurrence `apgRelaxAvgExactNext` with `g_seq (κ + 1)`, and `Papers.arxiv_2410_03506.apgRelaxAvgPaperNext_ne_apgRelaxAvgClosed_witness` (`ProjectionAPG.lean`) witnesses divergence of `apgRelaxAvgPaperNext` when $g(\boldsymbol{\vartheta}^{(2)}) \neq g(\boldsymbol{\vartheta}^{(1)})$.
  - `Papers.arxiv_2410_03506.apgTrajectory_mem_feasibleSetC`, `Papers.arxiv_2410_03506.apgTrajectory_qCurr_eq_nesterovWeight`, `Papers.arxiv_2410_03506.apgTrajectory_c_eq_apgRelaxAvgClosed`, and `Papers.arxiv_2410_03506.apgTrajectory_objective_le` (`TrajectoryAPG.lean`) verify the coupled Algorithm 1 state invariant and threshold recurrence using `apgRelaxAvgExactNext` and distinct step sizes `α_bar` and `α_v`.

---

### 6. Empirical Simulation Plots in Section IV (`EPA.pdf` and `75multicast2.pdf`)

- **Location in `arXiv:2410.03506v1`**: Section IV, Figures 1 and 2 (`\label{fig1}`, `Globecom.tex`, lines 830–856).
- **Notes**: The analytical Section IV path-loss and spatially correlated log-normal shadowing formulas (`Globecom.tex`, lines 815–827, Equation (51)) are formalized in `SystemDefs.lean` and `ChannelEstimation.lean` (`largeScaleFadingCoeff_pos`, `pathLossDB_strictAntiOn`, `largeScaleFadingCoeff_strictAnti_dist`, `largeScaleFadingCoeff_strictMono_shadowing`, `shadowingCovariance_self_zero`, `shadowingCovariance_nonneg`, `shadowingCovariance_comm`, `shadowingCovariance_le_sixteen`). The empirical Monte-Carlo simulation plots `EPA.pdf` (Fig. 1: CDF of SSE comparing Algorithm 1 against EPA-RAS and OPA-RAS for $U = 16, M = 3, K_m = 4, N = 100$) and `75multicast2.pdf` (Fig. 2: average SSE vs. AP count $N \in [150, 400]$ for 15, 45, and 75 multicast users) are empirical numerical evaluations rather than mathematical theorems.

## Mathematical Scope

The modular Lean 4 development formalizes the system model, optimization reformulations, continuous penalties, gradient/smoothness calculus, projection operators, and Algorithm 1 dynamics of `arXiv:2410.03506v1`, together with the Case-2 refutation of Equation (27):

1. **System Model, Uplink Training, and Downlink UatF Analysis (Section II & Section IV)**:
   - Uplink training received pilot matrix $\mathbf{Y}_{n,p}$ (Eq. (1)), orthogonal pilot projection identities (Eq. (2)), and explicit orthonormal pilot book existence when $|U| + |M| \le \tau$.
   - MMSE channel estimates $\mathbf{\hat{c}}_{n,u}$, $\mathbf{\hat{t}}_{n,m,k}$, aggregate group estimate $\mathbf{\hat{t}}_{n,m}$ (Eq. (3)), estimator variances $\gamma_{n,u}, \xi_{n,m,k}, \zeta_{n,m}$, scalar and Bayesian $L^2$ MMSE optimality on `CFMIMOOutcome`, proper complex Gaussian linear-combination laws, and second-/fourth-moment inner-product variance identities.
   - Binary AP-user associations (Eqs. (4)–(5)), MR-precoded signal $\boldsymbol{x}_n$ (Eq. (6)), per-AP average transmit power identity and normalized power bound (Eq. (7)), received signals $r_u, r_{m,k}$ (Eqs. (8)–(9)), deterministic UatF SINR/SE derivations (Prop. 1, Eqs. (10)–(11)), outcome-level downlink signals/gains/effective noises, and shared-pilot coherent-gain analysis.
   - Path-loss and correlated log-normal shadowing properties (Section IV, Eq. (51)).
2. **Optimization Formulation, Penalty Analysis, and Eq. (27) Refutation (Section III & Subsection III-A)**:
   - Mixed-integer weighted sum SE problem (Eqs. (12a)–(12f)), reparameterization $\boldsymbol{\eta} \leftrightarrow \boldsymbol{\theta}$ (Eqs. (13)–(16)), bidirectional equivalence `problem12_equiv_problem16`, and convexity, closedness, boundedness, and compactness of $\widehat{\mathcal{C}}$ in `APGPoint N U M`.
   - Continuous binary characterization (Eqs. (17)–(19)), quadratic substitution $a_{n,u} = z_{n,u}^2, \bar{a}_{n,m} = \bar{z}_{n,m}^2$ (Eqs. (20)–(21)), exact zero-penalty characterizations for $C_{1,u}, \bar{C}_{1,m}, C_{2,u}, \bar{C}_{2,m}, C_{3,u}, \bar{C}_{3,m}$ (Eqs. (22)–(25)), continuity of `apgObjEuclidean`, and joint intended-domain non-vacuity (`benchmarkSystem_joint_nonvacuity`).
   - Case-2 refutation of finite-penalty equivalence in Equation (27) (`eq27_finite_X_refutation`).
3. **Closed-Form Gradients, Smoothness, Projections, and APG Trajectory (Subsections III-A.1, III-A.2 & Algorithm 1)**:
   - Coordinatewise `HasDerivAt` and multivariable `HasFDerivAt`/`HasGradientAt` identities for $g(\boldsymbol{\vartheta})$ (Eqs. (28)–(38)), cross-interference counterexample witnesses, uniform gradient norm bound, `gradApgObjective_lipschitzOn`, and quadratic descent (`apgObjEuclidean_descent_lemma`, `Globecom.tex`, line 728).
   - Closed-form projections (Eqs. (39)–(42)), `GameTheory.hilbertProjection` bridges and $K_{\max} > 1$ counterexample, `TauCeti.nesterovWeight` bridge (Eq. (44)), relaxation update guarantees (Eqs. (46)–(48)), and coupled `apgTrajectory` feasibility and descent bounds (Eqs. (43)–(50) and Algorithm 1).

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Contents |
|:--- |:--- |:--- |
| Section II & Section IV (Defs) | `Papers/arxiv_2410_03506/SystemDefs.lean` | Definitions for Eqs. (1)–(11), Prop. 1, Eq. (51), and `CFMIMOOutcome` probability space |
| Section II-A & Section IV | `Papers/arxiv_2410_03506/ChannelEstimation.lean` | Pilot projections, orthonormal pilot book existence, deterministic MMSE identities, and Section IV fading/shadowing properties |
| Section II-A (Stochastic) | `Papers/arxiv_2410_03506/StochasticModel.lean` | `standardComplexGaussian1` moments, `IsProbabilityMeasure`, measurability, marginal `HasLaw`, and joint `iIndepFun` |
| Section II-A (Bayesian MMSE) | `Papers/arxiv_2410_03506/StochasticEstimation.lean` | Bayesian $L^2$ MMSE optimality, conditional expectations, error variances, and shared-pilot group cross-correlation |
| Section II-B (Gaussian Engine) | `Papers/arxiv_2410_03506/StochasticGaussianMoments.lean` | Proper complex Gaussian linear-combination laws and second-/fourth-moment inner-product variance engine |
| Section II-B (UatF Moments) | `Papers/arxiv_2410_03506/StochasticUatFMoments.lean` | Disjoint-primitive and cross-AP independence, orthogonal-sum variance decomposition, and symbol/noise moments |
| Section II-B & Prop. 1 | `Papers/arxiv_2410_03506/DownlinkSignals.lean` | Downlink received-signal decompositions, power bounds, deterministic UatF SINR/SE derivations, and Eq. (11) coherent-gain discrepancy |
| Section II-B & Prop. 1 (Power/Unicast) | `Papers/arxiv_2410_03506/DownlinkPowerUatF.lean` | Outcome-level downlink signals, stochastic Eq. (7) per-AP transmit power, and Eq. (10) unicast UatF derivation on `CFMIMOOutcome` |
| Section II-B & Prop. 1 (Multicast) | `Papers/arxiv_2410_03506/DownlinkUatF.lean` | Outcome-level multicast UatF derivation (Eq. (11)) and `cfMIMOStandardMeasure` coherent-gain witness |
| Section III & Subsec. III-A (Defs) | `Papers/arxiv_2410_03506/ProblemDefs.lean` | Definitions for Problems (12) and (16), penalties (17)–(26), `InConvexFeasibleSet`, and Euclidean `APGPoint` / `feasibleSetC` |
| Section III & Subsec. III-A | `Papers/arxiv_2410_03506/ProblemFormulation.lean` | Bidirectional equivalence `problem12_equiv_problem16` and convexity, closedness, boundedness, and compactness of `feasibleSetC` |
| Subsection III-A (Penalties) | `Papers/arxiv_2410_03506/PenaltyAnalysis.lean` | Continuous binary & coupling penalty characterizations (Eqs. (17)–(26)) and continuity of `apgObjEuclidean` |
| Subsection III-A (Eq. (27) & Bench) | `Papers/arxiv_2410_03506/Eq27AndBenchmark.lean` | Joint non-vacuity on a 2-AP benchmark system and Case-2 finite-$X$ refutation of Eq. (27) |
| Subsecs. III-A.1–III-A.2 & Alg. 1 (Defs) | `Papers/arxiv_2410_03506/OptDefs.lean` | Partial derivative, projection, Nesterov momentum, relaxation average, and coupled `APGState` / `apgStep` / `apgTrajectory` definitions |
| Subsection III-A.1 (Partials) | `Papers/arxiv_2410_03506/GradientParts.lean` | Coordinatewise `HasDerivAt` formulas for signal, interference, SE, penalty, and cross-interference terms |
| Subsection III-A.1 (Gradients) | `Papers/arxiv_2410_03506/Gradients.lean` | Complete partial derivatives of $g$, cross-interference counterexamples, and `HasFDerivAt` / `HasGradientAt` on `APGPoint` |
| Subsection III-A.2 (Smoothness) | `Papers/arxiv_2410_03506/Smoothness.lean` | Uniform gradient norm bound, `gradApgObjective_lipschitzOn`, and quadratic descent lemma on `feasibleSetC` |
| Subsection III-A.2 (Projections) | `Papers/arxiv_2410_03506/ProjectionAPG.lean` | Closed-form projections, `GameTheory.hilbertProjection` & `BoxProjection.extendedEuclideanBoxProj` bridges, $K_{\max} > 1$ counterexample, `TauCeti.nesterovWeight` bridge, and Eq. (47) witness |
| Subsection III-A.2 & Alg. 1 (Traj) | `Papers/arxiv_2410_03506/TrajectoryAPG.lean` | Coupled `apgTrajectory` feasibility invariant, momentum/weight/threshold bridges, and per-step objective descent bounds |
| Package Umbrella | `Papers/arxiv_2410_03506.lean` | Top-level re-export of all 19 modular leaves |

Discrepancies, clarifications, empirical plot scope, and the Case-2 refutation of Equation (27) for `arXiv:2410.03506v1` are recorded in `## Refuted Key Results` and `## Formalization Notes`.
