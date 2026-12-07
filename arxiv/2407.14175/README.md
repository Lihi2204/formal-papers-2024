# On Policy Evaluation Algorithms in Distributional Reinforcement Learning (`arXiv:2407.14175v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Policy Evaluation Algorithms in Distributional Reinforcement Learning* by Julian Gerstenberg, Ralph Neininger, and Denis Spiegel (`arXiv:2407.14175v1`, `main.tex`).

## Source & Attribution

- **Title**: *On Policy Evaluation Algorithms in Distributional Reinforcement Learning*
- **Author(s)**: Julian Gerstenberg, Ralph Neininger, Denis Spiegel
- **Copyright**: Copyright © 2024 Julian Gerstenberg, Ralph Neininger, Denis Spiegel (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2407.14175> (`arXiv:2407.14175v1`, `arXiv stat.ML (2024)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: AI-generated Lean 4 mathematical formalization and companion documentation (`README.md`) adapted from the source preprint; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All declarations live strictly inside `namespace Papers.arxiv_2407_14175` with zero `sorry`s. Every compiled definition, construction, lemma, proposition, theorem, corollary, and analytical example in `main.tex` (`arXiv:2407.14175v1`, Sections 1–5 and Appendices A–E) is formalized. Four statement-level clarifications (with concrete counterexamples under the standing hypotheses and sharp repairs) and two proof-level adaptations are documented in `## Formalization Notes` below.
- **Empirical evaluations**: The QDP empirical runtime-vs-error plot (Figure 1, `curve.png`), heuristic hyperparameter schedules (Sections 4.2 and 4.3), and empirical simulation benchmark figures (Figures 3 and 4 in Section 4.4) are non-theorem numerical benchmark reports and are not formalized as theorems; the analytical closed-form return distributions (`returnDist_gaussianCyclicMDP`, `returnDist_cauchyCyclicMDP`) and metric-space memberships (`wOT_one_eq_top_and_lBeta_two_lt_top_cauchyCyclicMDP`) for both three-state cyclic MDPs are formalized in full.

## Formalization Notes

### Statement-Level Repairs and Counterexamples

1. **Quantile-integral $w_\beta$ ($\beta \in (0, 1)$) vs. Kantorovich $w_\beta$ (Section 3, `main.tex:324`; Section 3.1, `main.tex:361–363`, `arXiv:2407.14175v1`)**:
   - *Source text*: Section 3 (`main.tex:324`) defines
     $$w_\beta(\mu, \nu) = \int_0^1 \lvert F_\mu^{-1}(u) - F_\nu^{-1}(u) \rvert^\beta\,\mathrm{d}u \qquad (\beta \in (0, 1)),$$
     while Section 3.1 (`main.tex:361–363`) lists $w_\beta$ for all $\beta \in (0, \infty]$ as regular and convex metrics satisfying Theorem 5 (so that the Distributional Bellman Operator $\mathcal{T}$ is a $\gamma^c$-contraction with $c = \min\{1, \beta\} = \beta$).
   - *Counterexample*: For every $\beta \in (0, 1)$, the quantile-integral functional `wQuant β` violates convolution regularity (`IsRegularMetric`) on two-point distributions (`Papers.arxiv_2407_14175.not_isRegularMetric_wQuant` in [`MetricSpaces.lean`](Papers/arxiv_2407_14175/MetricSpaces.lean)) and fails to make $\mathcal{T}$ a $\gamma^\beta$-contraction on a concrete single-state, single-action MDP with $\gamma = 1/2$ (`Papers.arxiv_2407_14175.exists_mdp_not_contraction_wQuant` in [`MetricSpaces.lean`](Papers/arxiv_2407_14175/MetricSpaces.lean)), because quantile-comonotonic couplings are not subadditive under convolution for concave costs $t \mapsto t^\beta$ ($\beta < 1$).
   - *Repair*: Using the Kantorovich optimal-transport formulation $w_\beta(\mu, \nu) = \inf_{\pi \in \Pi(\mu, \nu)} \int_{\mathbb{R}^2} \lvert x - y \rvert^\beta\,\mathrm{d}\pi(x, y)$ for $\beta \in (0, 1)$ (`Papers.arxiv_2407_14175.wOT` in [`MetricsContraction.lean`](Papers/arxiv_2407_14175/MetricsContraction.lean), which coincides with `wQuant β` for $\beta \ge 1$) restores $\beta$-homogeneity (`Papers.arxiv_2407_14175.isCHomogeneous_wOT`), regularity (`Papers.arxiv_2407_14175.isRegularMetric_wOT`), $1$-convexity (`Papers.arxiv_2407_14175.isConvexMetric_wOT`), $\gamma^\beta$-contraction of $\mathcal{T}$ (`Papers.arxiv_2407_14175.DistributionalMDP.stateSupDist_dbo_le`), and all quantization projection bounds in Sections 3–5.

2. **Finite-$p$ convexity vs. $\infty$-convexity for $w_\infty$ (Appendix A.2, Definition 26, `main.tex:921–929`; Section 3.1, `main.tex:363`, `arXiv:2407.14175v1`)**:
   - *Source text*: Appendix A.2 (Definition 26, `main.tex:921–929`) defines a `convex` analysis metric via finite $p$-convexity for some $p \in [1, \infty)$ (`IsPConvex p`, `IsConvexMetric`), while Section 3.1 (`main.tex:363`) includes $w_\infty$ among the convex metrics covered by Theorem 5 with $c = 1$.
   - *Counterexample*: For every finite $p > 0$, `wInfty` fails $p$-convexity (`Papers.arxiv_2407_14175.not_isPConvex_wInfty` and `Papers.arxiv_2407_14175.not_isConvexMetric_wInfty` in [`MetricSpaces.lean`](Papers/arxiv_2407_14175/MetricSpaces.lean)): taking $\mu_1 = \mu_2 = \delta_0$, $\nu_1 = \delta_0$, $\nu_2 = \delta_1$, and $\alpha = (1/2, 1/2)$ yields $w_\infty(\delta_0, \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1)^p = 1 > \frac{1}{2} = \frac{1}{2} w_\infty(\delta_0, \delta_0)^p + \frac{1}{2} w_\infty(\delta_0, \delta_1)^p$.
   - *Repair*: Under the $p = \infty$ quasi-convexity condition
     $$d\!\left(\sum_{i=1}^m \alpha_i \mu_i,\, \sum_{i=1}^m \alpha_i \nu_i\right) \le \sup_{i : \alpha_i > 0} d(\mu_i, \nu_i)$$
     (`Papers.arxiv_2407_14175.IsInfConvex` in [`MetricsContraction.lean`](Papers/arxiv_2407_14175/MetricsContraction.lean)), which holds for both `wInfty` (`Papers.arxiv_2407_14175.isInfConvex_wInfty`) and every finite-$p$ convex metric (`Papers.arxiv_2407_14175.IsConvexMetric.isInfConvex`), Theorem 5 (`Papers.arxiv_2407_14175.DistributionalMDP.stateSupDist_dbo_le`) applies uniformly to all finite-$p$ convex metrics and $w_\infty$.

3. **Factor of $2$ in the slow exponential regime $\theta \in (0, \gamma^c)$ (Section 4.1, `main.tex:667`, `arXiv:2407.14175v1`)**:
   - *Source text*: Following Theorem 15, Section 4.1 (`main.tex:667`) states that choosing $M, W$ as in Theorem 15(b) with $\theta \in (0, \gamma^c)$ yields $\mathrm{time}(n^*(\varepsilon)) = \mathrm{O}((1/\varepsilon)^{h \log(\theta)/\log(\gamma^c)})$ as $\varepsilon \to 0^+$.
   - *Counterexample*: Because $\mathrm{time}(n) = \sum_{k=1}^n M(k-1) M(k) = \Theta((1/\theta)^{2 h n})$ carries a factor of $2$ in the exponent (established at `main.tex:662`) while $n^*(\varepsilon) \le \log(1/\varepsilon)/\log(1/\gamma^c) + \mathrm{O}(1)$ for $\theta < \gamma^c$, the sharp exponent of $1/\varepsilon$ is $2 h \log(\theta)/\log(\gamma^c)$. `Papers.arxiv_2407_14175.exists_mdp_not_ppaTime_isBigO_half_exp` in [`PlainAlgorithm.lean`](Papers/arxiv_2407_14175/PlainAlgorithm.lean) exhibits an explicit one-state, one-action MDP ($\gamma = 1/2$, reward $\delta_0$, $\beta = 1$, $\alpha = 2$, $h = 2$, $\theta = 1/32 < \gamma^1$, $z = 1$, $M(0) = 1$, $M(k) = 1024^k + 1$, $W(k) = 32^k$) satisfying all standing assumptions where $\mathrm{time}(n^*(\varepsilon)) \neq \mathrm{O}((1/\varepsilon)^{h \log(\theta)/\log(\gamma^1)})$.
   - *Repair*: `Papers.arxiv_2407_14175.DistributionalMDP.ppaTime_ppaMinIter_isBigO_exp_lt` in [`PlainAlgorithm.lean`](Papers/arxiv_2407_14175/PlainAlgorithm.lean) proves the sharp complexity bound $\mathrm{time}(n^*(\varepsilon)) = \mathrm{O}((1/\varepsilon)^{2 h \log(\theta)/\log(\gamma^c)})$ for all $\theta \in (0, \gamma^c)$.

4. **Parameter condition $1 \le 1/\beta < \alpha$ in the $\ell_\beta$ tail bound (Appendix B, Lemma 29(b), `main.tex:1006`, `arXiv:2407.14175v1`)**:
   - *Source text*: Lemma 29(b) (`main.tex:1006`) states the polynomial upper bound for $\mathrm{tail}_{\ell_\beta}(\mu, z, w)$ under $1 \le 1/\beta < \alpha$ (which forces $\beta \le 1$), while Theorem 30(b) (`main.tex:1033`) applies it for $\beta \ge 1$ and $\beta > 1/\alpha$ (so $1/\beta \le 1 < \alpha$, with $1/\beta < 1$ whenever $\beta > 1$).
   - *Repair*: The bound $\mathrm{tail}_{\ell_\beta}(\mu, z, w) \le \mathbb{E}[\lvert X - z \rvert^\alpha]^\beta / ((\alpha\beta - 1) w^{\alpha\beta - 1})$ holds for all $\beta > 0$ and $\alpha > 1/\beta$ without requiring $1 \le 1/\beta$. `Papers.arxiv_2407_14175.tailL_le_of_poly` and `Papers.arxiv_2407_14175.DistributionalMDP.projError_ppaIter_lBeta_le_poly` in [`PlainAlgorithmTail.lean`](Papers/arxiv_2407_14175/PlainAlgorithmTail.lean) formalize both results under the sharp condition $1/\beta < \alpha$ ($\beta > 0$, respectively $\beta \ge 1$).

### Proof-Level Formalization Notes (Statements Unchanged)

- **Appendix A.1 (`main.tex:899, 911`, proof of Proposition 25)**: Line 899 writes the left-tail term of $\ell_\beta(\mu, \delta_0)^\beta$ for $x > 0$ as $\mathbb{P}[X < x]^\beta$ rather than $F_\mu(-x)^\beta = \mathbb{P}[X \le -x]^\beta$ (`Papers.arxiv_2407_14175.lBeta_diracProb_zero_rpow` in [`MetricSpaces.lean`](Papers/arxiv_2407_14175/MetricSpaces.lean)), and line 911 applies Hölder's inequality to $\int_0^\infty x^{(1/\beta - \varepsilon - 1)\beta/(\beta - 1)}\,\mathrm{d}x$, which diverges near $0$; splitting the layer-cake integral at $x = 1$ over $(0, 1] \cup (1, \infty)$ completes `Papers.arxiv_2407_14175.hasFiniteMoment_of_inMetricSpace_lBeta` with the paper's stated proposition intact.
- **Appendix D (`main.tex:1107–1113`, proof of Theorem 32)**: Lines 1107–1111 pair $x_{\max}(n, s) - x_{\min}(n, s)$ at a common transition $(a, \bar{s})$, whereas the maximum and minimum in the adaptive range endpoints $x_{\min}$ and $x_{\max}$ (Lemma 17) can occur at distinct transitions $(a, \bar{s}) \neq (a', \bar{s}')$. Controlling cross-transition differences directly by the global spread $W(n) = \max_s (x_{\max}(n, s) - x_{\min}(n, s))$ and $C_\alpha = 2 \max_{sa\bar{s}} \mathbb{E}[\lvert R_{sa\bar{s}}\rvert^\alpha]^{1/\alpha}$ yields both the bound of line 1118 (`Papers.arxiv_2407_14175.DistributionalMDP.adpDelta_le`) and Theorem 32 (`Papers.arxiv_2407_14175.DistributionalMDP.adpDelta_isBigO` in [`AdaptiveAlgorithms.lean`](Papers/arxiv_2407_14175/AdaptiveAlgorithms.lean)).

## Module Map

Root umbrella module: [`Papers/arxiv-2407.14175.lean`](Papers/arxiv_2407_14175/).

| Module | Sections / Appendices | Scope |
| :--- | :--- | :--- |
| [`MdpBellman.lean`](Papers/arxiv_2407_14175/MdpBellman.lean) | Sec. 1.1, Sec. 2 (Remark 4, Definition 1) | `DistributionalMDP`, moment hierarchy `(A1)`/`(A1.P\alpha)`/`(A1.E\lambda)`/`(A1.B)`/`(A2.Fin)`, DBO and mixture/CDF/Dirac/RV forms |
| [`MdpTrajectory.lean`](Papers/arxiv_2407_14175/MdpTrajectory.lean) | Sec. 2 | Ionescu–Tulcea trajectory measure, Markov–Bellman product decomposition, a.s. summability of $G^*$, `returnDist` |
| [`ReturnConvergence.lean`](Papers/arxiv_2407_14175/ReturnConvergence.lean) | Sec. 2 (Remark 4, Theorem 2) | Return moment/support transfers, fixed-point equation, weak convergence, uniqueness (Theorem 2) |
| [`MetricsContraction.lean`](Papers/arxiv_2407_14175/MetricsContraction.lean) | Sec. 3, Sec. 3.1 (Theorem 5), App. A.2 (Definition 26) | `AnalysisMetric`, `wOT`, `wInfty`, `wQuant`, `lBeta`, `ksEDist`, homogeneity/regularity/$p$- & $\infty$-convexity, contraction |
| [`MetricSpaces.lean`](Papers/arxiv_2407_14175/MetricSpaces.lean) | Sec. 3, App. A.1 (Proposition 25), Sec. 3.1, App. A.2 | Birnbaum–Orlicz characterization & strict-inclusion witnesses; `wQuant` and `wInfty` counterexamples |
| [`AccumulatedError.lean`](Papers/arxiv_2407_14175/AccumulatedError.lean) | Sec. 1.2, Sec. 3.1 (Proposition 7, Lemma 8), Sec. 3.2 | DDP iteration, `projError`, `accProjError`, polylogarithm bounds, fixed non-expansive projections, QDP bounds & `w_1` counterexample |
| [`QuantizationProjection.lean`](Papers/arxiv_2407_14175/QuantizationProjection.lean) | Sec. 4 (Theorem 10, Lemma 11), App. B (Lemma 27) | `GridParam`, `quantProj`, categorical DBO formula, `projMap`, tail functionals `tailW`/`tailL`, basic projection bounds |
| [`PlainAlgorithmTail.lean`](Papers/arxiv_2407_14175/PlainAlgorithmTail.lean) | Sec. 4.1 (Definition 13), App. B (Lemma 28, Lemma 29, Theorem 30) | Linear grid `xiLin`, `ppaIter`, one-step tail propagation, polynomial/exponential/bounded tail & PE bounds |
| [`PlainAlgorithm.lean`](Papers/arxiv_2407_14175/PlainAlgorithm.lean) | Sec. 4.1 (Theorem 14, Theorem 15, line 667) | Asymptotic PE bounds, `ppaTime`, `ppaMinIter`, poly/exp complexity trade-offs, slow-regime repair & counterexample |
| [`AdaptiveAlgorithms.lean`](Papers/arxiv_2407_14175/AdaptiveAlgorithms.lean) | Sec. 4.2–4.4, App. C–D (Lemma 17, Theorem 32, Lemma 33) | Convolution quantile bounds, `adpIter`, `adpDelta_isBigO`, `adpExponent`, `qspIter`, Gaussian & Cauchy cyclic MDPs |
| [`DensityBounds.lean`](Papers/arxiv_2407_14175/DensityBounds.lean) | Sec. 5, Sec. 5.1 (Lemma 20, Corollary 21) | Finite-difference density `approxPdf`, Lipschitz CDFs, KS vs. $w_\beta$ and uniform density approximation bounds |
| [`DensityApproximation.lean`](Papers/arxiv_2407_14175/DensityApproximation.lean) | Sec. 5.2 (Theorem 23, Corollary 24), App. E | Hitting time $\tau_{\mathcal{G}}$, punctured return, conditional PDF `returnPdf`, MGF boundedness/Hölder regularity |
| [`DensityExamples.lean`](Papers/arxiv_2407_14175/DensityExamples.lean) | Sec. 5.2 Examples 1–2 (`geomHittingMDP`, `bernoulliCoinMDP`) | Geometric hitting-time density example, coin-toss uniform vs. singular example, Section 5 joint non-vacuity witness |

## Selected Declaration Correspondence

- **MDP & Bellman Operator (`MdpBellman.lean`, `MdpTrajectory.lean`, `ReturnConvergence.lean`)**:
  - `DistributionalMDP`, `HasLogMoment`, `HasPolyMoment`, `HasExpMoment`, `HasBoundedRewards`, `HasFiniteSupportRewards`, `dbo`, `dbo_apply_measure`, `cdf_dbo_eq_integral`, `dbo_eq_sum_dirac`, `dbo_eq_law_of_indep`.
  - `mdpPathMeasure`, `fullMdpMeasure`, `mdpPathMeasure_decompose`, `ae_summable_returnRV`, `returnRV`, `returnDist`, `cond_fullMdpMeasure_returnRV`.
  - `returnDist_ae_mem_Icc_of_hasBoundedRewards`, `exists_compact_support_returnDist_of_hasFiniteSupportRewards`, `hasPolyMoment_returnDist_of_hasPolyMoment`, `hasExpMoment_returnDist_of_hasExpMoment`, `dbo_returnDist`, `tendsto_iterate_dbo_returnDist`, `eq_returnDist_of_dbo_eq` (Theorem 2).
- **Metrics, Contraction & Birnbaum–Orlicz Spaces (`MetricsContraction.lean`, `MetricSpaces.lean`)**:
  - `AnalysisMetric`, `stateSupDist`, `inMetricSpace`, `wOT`, `wInfty`, `wQuant`, `lBeta`, `ksEDist`, `IsCHomogeneous`, `IsRegularMetric`, `IsPConvex`, `IsConvexMetric`, `IsInfConvex`.
  - `stateSupDist_dbo_le`, `stateSupDist_dbo_iterate_returnDist_le`, `stateSupDist_returnDist_le_div` (Theorem 5), `inMetricSpace_lBeta_one_iff`, `inMetricSpace_lBeta_of_hasFiniteMoment`, `hasFiniteMoment_of_inMetricSpace_lBeta`, `exists_inMetricSpace_lBeta_not_hasFiniteMoment`, `exists_forall_hasFiniteMoment_not_inMetricSpace_lBeta` (Proposition 25).
- **DDP Framework & Quantization Algorithms (`AccumulatedError.lean`, `QuantizationProjection.lean`, `PlainAlgorithmTail.lean`, `PlainAlgorithm.lean`, `AdaptiveAlgorithms.lean`)**:
  - `ddpStep`, `ddpIter`, `projError`, `accProjError`, `stateSupDist_le_accProjError_add` (Proposition 7), `accProjError_le_of_le_{const,rpow,pow_lt,pow_eq,pow_gt}` (Lemma 8), `qdpProj`, `qdp_wOT_one_error_bound`, `not_nonexpansive_qdpProj_two`.
  - `GridParam`, `quantProj`, `quantProj_dbo_eq` (Theorem 10), `quantProj_eq_map_projMap`, `cdf_quantProj_apply`, `quantile_quantProj_apply` (Lemma 27), `wOT_quantProj_le`, `lBeta_quantProj_le` (Lemma 11).
  - `xiLin`, `ppaIter`, `tailW_dbo_ppaIter_le`, `tailL_dbo_ppaIter_le` (Lemma 28), `tail{W,L}_le_of_{poly,exp}`, `tail{W,L}_eq_zero_of_ae_abs_sub_le` (Lemma 29), `projError_ppaIter_{wOT,lBeta}_le_{poly,exp,bounded}` (Theorem 30).
  - `projError_ppaIter_{wOT,lBeta}_isBigO_{poly,exp,bounded}` (Theorem 14), `ppaTime_ppaMinIter_isBigO_{poly,exp}` (Theorem 15), `ppaTime_ppaMinIter_isBigO_exp_lt`, `exists_mdp_not_ppaTime_isBigO_half_exp`.
  - `intervalGrid`, `adpXmin`, `adpXmax`, `dbo_Icc_adpXmin_adpXmax_ge` (Lemma 17), `adpGrid`, `adpIter`, `adpDelta_le`, `adpDelta_isBigO` (Theorem 32), `quantile_bounds_of_hasFiniteMoment` (Lemma 33), `adpExponent_eq_min`, `qspSpline`, `qspGrid`, `qspIter`, `returnDist_gaussianCyclicMDP`, `returnDist_cauchyCyclicMDP`, `wOT_one_eq_top_and_lBeta_two_lt_top_cauchyCyclicMDP`.
- **Density Approximation & Hitting-Time Regularity (`DensityBounds.lean`, `DensityApproximation.lean`, `DensityExamples.lean`)**:
  - `approxPdf`, `integral_approxPdf_eq_one`, `ksEDist_le_of_holder_cdf`, `abs_approxPdf_sub_le_of_holder_pdf` (Lemma 20), `stateSupDist_ksEDist_le_of_bounded_pdf`, `abs_approxPdf_sub_returnPdf_le_of_bounded_pdf` (Corollary 21).
  - `hittingTime`, `hittingTransition`, `puncturedReturnRV`, `returnPdf`, `returnDist_eq_withDensity_returnPdf`, `hasPDF_returnDist` (Theorem 23), `hittingTimeMgf`, `returnPdf_le_of_bounded`, `abs_returnPdf_sub_le_of_holder` (Corollary 24).
  - `geomHittingMDP`, `geomHittingMDP_hittingTimeMgf_lt_top_iff`, `geomHittingMDP_returnPdf_bounded_of_lt`, `geomHittingMDP_returnPdf_holder_of_lt`, `bernoulliCoinMDP`, `bernoulliCoinMDP_fair_returnDist_eq_uniform`, `bernoulliCoinMDP_holderWith_cdf`, `bernoulliCoinMDP_not_hasPDF`, `geomHittingMDP_tent_joint_witness`.
