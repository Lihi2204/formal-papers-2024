# Formalization of arXiv:2405.09742v2

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Random Scaling and Momentum for Non-smooth Non-convex Optimization*
- **Author(s)**: Qinzi Zhang, Ashok Cutkosky
- **Copyright**: Copyright © 2026 Qinzi Zhang, Ashok Cutkosky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09742 (`arXiv:2405.09742v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, and corollaries compiled in `arXiv:2405.09742v2` strictly inside `namespace Papers.arxiv_2405_09742` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Mathematical coverage**: Sections 2–5 (`preliminary.tex`, `pre_nonsmooth.tex`, `pre_o2nc.tex`, `o2nc.tex`, `sgdm.tex`, `lower.tex`) and Appendices A–D (`appendix/pre_proof.tex`, `appendix/design_proof.tex`, `appendix/o2nc_proof.tex`, `appendix/sgdm_proof.tex`), including an explicit proof of the minimax lower bound (`lower_bound_cor`, `lower_bound_cor_from`) via the Arjevani–Carmon–Duchi–Foster–Srebro / Cutkosky–Mehta–Orabona smooth Lipschitz zero-chain construction under standard Lean axioms.
- **Empirical section outside theorem scope**: Section 6 (`experiments.tex`, `figure.tex`, Table 1, and CIFAR-10 / ResNet-18 training curves) presents empirical benchmark measurements rather than mathematical theorems and is not formalized.
- **Statement discrepancies**: Six minor statement discrepancies in the preprint statements (documented with verified counterexamples in `Papers/arxiv-2405.09742/Errata.lean` and summarized under `## Formalization Notes` below) are resolved cleanly in the main formalization: the FTC sign in `preliminary.tex:13`, the missing outer expectation `𝔼_s` in `o2nc.tex:150` / `appendix/design_proof.tex:14`, the Bregman inner-product sign in `appendix/sgdm_proof.tex:10`, the factor-of-2 mismatch between explicit and implicit composite OGD updates in `sgdm.tex:36`, the reversed minimax quantifier order in `lower.tex:17`, and the missing small-`ε` regime in `lower.tex:17`.

## Module Map

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | `as:optimization`, `def:stationary-point`, Goldstein criterion, `alg:o2nc-original`, `alg:O2NC-exp-avg`, OMD/SGDM updates | `stationarityNorm`, `IsCStationary`, `IsGoldsteinStationary`, `IsLipschitzObjective`, `HasBoundedSuboptimality`, `HasStochasticGradOracle`, `continuous_stationarityNorm`, `measurable_stationarityNorm`, `integral_gradient_line_eq_sub`, `expO2NCIterate`, `expO2NCAvg`, `expO2NCOutputDist`, `ogdImplicitUpdate`, `ogdExplicitUpdate`, `sgdmExpIterate`, `sgdmRandomTrace`, `sgdmRandomIterate` |
| `CriterionReduction.lean` | `lem:criterion-reduction`, `lem:goldstein-reduction` | `norm_gradient_le_stationarityNorm_add_quarter_of_hasLipschitzGrad`, `norm_gradient_le_of_isCStationary_of_hasLipschitzGrad`, `norm_gradient_le_of_isCStationary_of_hasLipschitzHessian`, `exists_isGoldsteinStationary_of_isCStationary`, `IsGoldsteinStationary.isApproxGoldsteinStationary`, `exists_isApproxGoldsteinStationary_of_isCStationary`, `criterionReduction_witness` |
| `ExpScalingVariance.lean` | `lem:exp-scaling`, `prop:variance-regularizer`, `prop:tech-lam-t:N`, `lem:variance-regularizer` | `integral_expMeasure_sub_eq_div`, `expO2NCVarianceCoeff`, `sum_expO2NCVarianceCoeff_le`, `expO2NCOutputDist_variance_le_pointwise`, `expO2NCOutputDist_variance_le`, `sum_expO2NCOutputDist_variance_le` |
| `ExponentiatedO2NCLemmas.lean` | `appendix/o2nc_proof.tex` supporting lemmas (`eq:exp-1`, `eq:exp-2a`, `eq:exp-2b`, `eq:exp-4a`) | `sum_weighted_sub_add_tail`, `sum_comparator_inner_le`, `sum_regularizer_combine`, `integral_inner_noise_comparator_le`, `measurable_expO2NC_joint`, `grad_sq_joint_integrable` |
| `ExponentiatedO2NC.lean` | `thm:o2nc`, `thm:o2nc-formal` | `expO2NC_stationarityNorm_le`, `expO2NC_stationarityNorm_le_main`, `expO2NC_witness` |
| `OMDAndSGDM.lean` | `lem:OMD-one-step`, `thm:OGD-brief`, `thm:OGD-formal`, `eq:ogd-explicit`, `eq:sgdm-1` | `omd_one_step_le`, `isMinOn_ogdImplicitObjective_iff`, `ogdImplicit_regret_le`, `ogdExplicit_regret_le`, `sgdmExpIterate_eq_expO2NCIterate`, `sgdmRandomTrace_eq_expO2NCIterate`, `omd_ogd_witness` |
| `SGDMConvergence.lean` | `thm:sgdm`, `eq:sgdm-1`, `sgdm.tex:60-94` | `sgdm_stationarityNorm_le`, `sgdmRandomTrace_stationarityNorm_le`, `sgdm_iteration_complexity`, `sgdm_smooth_gradient_norm_le`, `sgdm_secondOrderSmooth_gradient_norm_le`, `sgdm_convergence_witness` |
| `LowerBoundHermite.lean` | `cor:lower-bound` quintic Hermite transition & zero-chain base | `stepQuintic`, `psiChain`, `phiChain`, `zeroChainBase`, `zeroChainBaseGrad` |
| `LowerBoundSpline.lean` | `cor:lower-bound` gradient/Hessian bounds & radial truncation | `norm_gradient_zeroChainBase_le`, `norm_gradient_zeroChainBase_ge`, `zeroChainTruncated`, `hardObjective`, `untruncatedHardObjective` |
| `LowerBoundCore.lean` | `cor:lower-bound` smooth-ball map, Huber penalty, rotated objective | `revEquiv`, `ballMap`, `ballMapDeriv`, `huberPenalty`, `penalizedCore`, `smoothHardObjective`, `norm_gradient_smoothHardObjective_ge` |
| `LowerBoundOracle.lean` | `cor:lower-bound` Bernoulli stochastic oracle & decoupled truncation | `bernoulliBoolMeasure`, `revBasisVec`, `yHatCoord`, `activeChainIdx`, `truncChainIdx`, `safeGrad`, `penalizedGradEst`, `penalizedGradEstTrunc`, `hasStochasticGradOracle_penalizedGradEst` |
| `LowerBound.lean` | `cor:lower-bound`, `SO(d)` stabilizer invariance, coupling | `integral_inner_stabilizer_inv_sq_le`, `truncCount`, `lowerBoundConst`, `lower_bound_cor_const`, `lower_bound_cor`, `lower_bound_cor_from`, `lower_bound_witness` |
| `Errata.lean` | Verified counterexamples for statement discrepancies | `erratum_preliminary_ftc_sign`, `erratum_o2nc_variance_missing_expectation`, `erratum_sgdm_bregman_sign`, `erratum_ogd_explicit_ne_implicit`, `erratum_lower_bound_quantifier_order`, `erratum_lower_bound_quantifier_order_witness`, `erratum_lower_bound_large_eps` |

## Upstream Carriers Reused

- `PaperLib.Optimization.FirstOrder.Smoothness`: `TauCeti.HasLipschitzGrad`, `TauCeti.hasLipschitzGrad_half_norm_sq`
- `PaperLib.Optimization.SecondOrder.SecondOrderStationarity`: `TauCeti.HasLipschitzHessian`, `TauCeti.hessianOperator`
- `PaperLib.Optimization.NonsmoothOptimization.GoldsteinSmoothing`: `NonsmoothOptimization.IsApproxGoldsteinStationary`
- `PaperLib.Optimization.FirstOrder.BregmanProximal`: `bregmanDivergence`, `Optimization.bregmanProxObj`
- `PaperLib.Optimization.FirstOrder.ZeroChainExt`: `Optimization.radialCompression`, `Optimization.radialCompressionFDeriv`, `Optimization.RandFirstOrderAlg`, `Optimization.algQueryZero`
- `PaperLib.Probability.StochasticApproximation.RandomizedStopping`: `ProbabilityTheory.expMeasure`, `ProbabilityTheory.uniformFinMeasure`
- `PaperLib.MeasureTheory.Group.SpecialOrthogonal`: `Matrix.SpecialOrthogonalGroup.haarProbMeasure`, `toLinearIsometryEquiv`, `actSphere`, `stabilizerEmb`
- `TauCeti.Analysis.Convex.Strong`: `Optimization.strongConvexOn_half_norm_sq`

## Formalization Notes

All references below are to the compiled LaTeX source of *Random Scaling and Momentum for Non-smooth Non-convex Optimization* (`arXiv:2405.09742v2`). Explicit Lean 4 counterexamples for the six repairable statement discrepancies below are formalized and verified under standard Lean axioms in `Papers/arxiv-2405.09742/Errata.lean`.

1. **Fundamental theorem of calculus sign in Assumption 2.1 (`preliminary.tex:13`, `arXiv:2405.09742v2`)**
   - **Source statement**: Defines "well-behaved" as $F(x) - F(y) = \int_0^1 \langle \nabla F(x + t(y - x)),\, y - x \rangle\,dt$.
   - **Counterexample & resolution**: The right-hand integral evaluates to $F(y) - F(x)$, differing by a sign. On `EuclideanSpace ℝ (Fin 1)` with $F(x) = 1 - \cos(x_0)$ (differentiable, $1$-Lipschitz, and `HasBoundedSuboptimality F 0 0`), $x = 0$, and $y = \pi e_0$, `Papers.arxiv_2405_09742.erratum_preliminary_ftc_sign` verifies $F(x) - F(y) = -2 \ne 2 = \int_0^1 \langle \nabla F(x + t(y - x)),\, y - x \rangle\,dt$. `Papers.arxiv_2405_09742.integral_gradient_line_eq_sub` (`Defs.lean`) establishes the true identity $\int_0^1 \langle \nabla F(x + t(y - x)),\, y - x \rangle\,dt = F(y) - F(x)$ unconditionally for any differentiable $G$-Lipschitz objective.

2. **Omitted outer trajectory expectation in Lemma 3.2 (`o2nc.tex:150`, `arXiv:2405.09742v2`) and Proposition B.1 (`appendix/design_proof.tex:14`, `arXiv:2405.09742v2`)**
   - **Source statement**: States $\mathbb{E}_s \sum_{n=1}^N \mathbb{E}_{y_n} \|y_n - \overline{x}_n\|^2 \le \sum_{n=1}^N \frac{12}{(1 - \beta)^2} \|\Delta_n\|^2$ (and similarly $\sum_{t=1}^n \lambda_{n,t} \|\Delta_t\|^2$ in `appendix/design_proof.tex:14`) without an expectation $\mathbb{E}_s$ on the right-hand side, whereas `appendix/o2nc_proof.tex:135` places $\mathbb{E}$ on both sides.
   - **Counterexample & resolution**: Because $\Delta_n$ may depend adaptively on prior exponential scalings $s_1, \dots, s_{n-1}$, the right-hand side is random in $s$ and need not bound the expectation on the left-hand side. On `EuclideanSpace ℝ (Fin 2)` with $N = 2$, $\beta = 1/2$, $F(x) = \sqrt{1 + x_0^2} - 1$ ($1$-Lipschitz, `HasBoundedSuboptimality F 0 0`, exact oracle $\sigma = 0$), and the adaptive policy `Papers.arxiv_2405_09742.erratumO2NCStep`, `Papers.arxiv_2405_09742.erratum_o2nc_variance_missing_expectation` verifies that at $s = 0$ the right-hand side equals $48$ while the expected variance sum on the left-hand side equals $1600/9 > 48$. `ExpScalingVariance.lean` proves both the deterministic per-trajectory inequality (`Papers.arxiv_2405_09742.expO2NCOutputDist_variance_le_pointwise`) and the full expectation inequalities with $\mathbb{E}_s$ on both sides (`Papers.arxiv_2405_09742.expO2NCOutputDist_variance_le`, `Papers.arxiv_2405_09742.sum_expO2NCOutputDist_variance_le`).

3. **Bregman divergence sign in Appendix D (`appendix/sgdm_proof.tex:10`, `arXiv:2405.09742v2`)**
   - **Source statement**: Writes $D_\psi(x, y) = \psi(x) - \psi(y) - \langle \nabla \psi(y),\, y - x \rangle$ (with the corresponding reversed difference in the first factor of the three-point identity at `appendix/sgdm_proof.tex:14`).
   - **Counterexample & resolution**: For $\psi(x) = \|x\|^2 / 2$ on `EuclideanSpace ℝ (Fin 1)` at $x = 0$ and $y = e_0$, `Papers.arxiv_2405_09742.erratum_sgdm_bregman_sign` proves $\psi(x) - \psi(y) - \langle \nabla\psi(y), y - x \rangle = -3/2 < 0$, whereas the standard convex Bregman divergence uses $x - y$ and evaluates to $\|x - y\|^2 / 2 = 1/2 \ge 0$. `OMDAndSGDM.lean` uses the canonical `bregmanDivergence ψ x y = ψ x - ψ y - fderiv ℝ ψ y (x - y)` from `PaperLib.Optimization.FirstOrder.BregmanProximal`.

4. **Explicit vs. implicit composite OGD update mismatch (`sgdm.tex:36`, equation (2) vs. Theorem 4.1, `sgdm.tex:26`, `arXiv:2405.09742v2`)**
   - **Source statement**: `sgdm.tex:34-38` asserts that the explicit formula (2) with denominator $1 + \eta_t \mu_{t+1} + \eta_t(\frac{1}{\eta_{t+1}} - \frac{1}{\eta_t})$ solves the implicit argmin in Theorem 4.1 (`sgdm.tex:26`).
   - **Counterexample & resolution**: Because the norm regularizer $\phi_t(\Delta) = (\frac{1}{\eta_{t+1}} - \frac{1}{\eta_t})\|\Delta\|^2$ lacks the factor $1/2$, its gradient is $2(\frac{1}{\eta_{t+1}} - \frac{1}{\eta_t})\Delta$, giving denominator $1 + \eta_t \mu_{t+1} + 2\eta_t(\frac{1}{\eta_{t+1}} - \frac{1}{\eta_t})$ in the exact argmin (`Papers.arxiv_2405_09742.isMinOn_ogdImplicitObjective_iff`). At $\eta_t = 1$, $\eta_{t+1} = 1/2$, $\mu_{t+1} = 0$, $\Delta_t = e_0$, and $\tilde{g}_t = 0$, `Papers.arxiv_2405_09742.erratum_ogd_explicit_ne_implicit` shows `ogdExplicitUpdate` gives $\frac{1}{2} e_0 \ne \frac{1}{3} e_0 = \mathrm{ogdImplicitUpdate}$ and is not a minimizer of `ogdImplicitObjective`. `OMDAndSGDM.lean` formalizes both the implicit OGD theorem (`Papers.arxiv_2405_09742.isMinOn_ogdImplicitObjective_iff`, `Papers.arxiv_2405_09742.ogdImplicit_regret_le`) and a direct completing-the-square regret bound (`Papers.arxiv_2405_09742.ogdExplicit_regret_le`) for `ogdExplicitUpdate` used in Theorem 4.2 and the SGDM equivalences (`Papers.arxiv_2405_09742.sgdmExpIterate_eq_expO2NCIterate`, `Papers.arxiv_2405_09742.sgdmRandomTrace_eq_expO2NCIterate`), preserving the full convergence rate in `SGDMConvergence.lean`.

5. **Quantifier order in Corollary 5.1 (`lower.tex:15-18`, `arXiv:2405.09742v2`)**
   - **Source statement**: States "For any $F^*, c, \epsilon$ and $G \ge \sqrt{F^*}(c\epsilon)^{1/4}$, there exists objective $F$ and stochastic gradient $\nabla f$ such that ... any randomized algorithm using $\nabla f$ requires $\Omega(F^* G^2 c^{1/2} \epsilon^{-7/2})$ iterations to find $(c,\epsilon)$-stationary point of $F$."
   - **Counterexample & resolution**: Placing "any randomized algorithm" inside "there exists objective $F$" allows an algorithm tailored to $F$ to output an approximate stationary point of $F$ in one query. `Papers.arxiv_2405_09742.erratum_lower_bound_quantifier_order` proves universally across every dimension $d$, every $F^*, c, \varepsilon > 0$, $G \ge 0$, and every admissible $(F, \nabla f, \mu_Z)$ that there exists a $1$-query `Optimization.RandFirstOrderAlg` achieving $(c, 2\varepsilon)$-stationarity with probability $1$ and expected stationarity norm $\le \varepsilon$; `Papers.arxiv_2405_09742.erratum_lower_bound_quantifier_order_witness` exhibits a concrete $d = 1$, $K = 1$ witness at $(F^*, c, \varepsilon, G) = (2, 1, 10^{-6}, 1)$ with $F(x) = 10^{-3}\sin(x_0)$ satisfying both `HasStochasticGradOracle` and $\mathbb{E}\|\nabla f(x, z)\|^2 \le 2 G^2$. `Papers.arxiv_2405_09742.lower_bound_cor` and `Papers.arxiv_2405_09742.lower_bound_cor_from` (`LowerBound.lean`) formalize the intended minimax quantifier order ($\forall \mathrm{alg},\; \exists (F, \nabla f, \mu_Z)$) with a universal constant `lowerBoundConst > 0`.

6. **Missing small-`ε` regime in Corollary 5.1 (`lower.tex:15-18`, `arXiv:2405.09742v2`)**
   - **Source statement**: States only "$F^*, c, \epsilon$ and $G \ge \sqrt{F^*}(c\epsilon)^{1/4}$", omitting positivity $F^*, c, \varepsilon > 0$ and any small-$\varepsilon$ / nontrivial-horizon bound on $\varepsilon^2 / (F^*\sqrt{c\varepsilon})$.
   - **Counterexample & resolution**: When $\sqrt{F^*}(c\varepsilon)^{1/4} \le G < \varepsilon$, every $G$-Lipschitz differentiable objective satisfies $\|\nabla F(x)\|_c \le \|\nabla F(x)\| \le G < \varepsilon$ everywhere, so every algorithm (for any query budget $K$, including $K = 0$) outputs a $(c, 2\varepsilon)$-stationary point with probability $1$ and $\mathbb{E}\|\nabla F(x_{\mathrm{out}})\|_c < \varepsilon$. At $(F^*, c, \varepsilon, G) = (1, 1, 100, \sqrt{10})$, `Papers.arxiv_2405_09742.erratum_lower_bound_large_eps` proves this universal triviality across every dimension $d$, budget $K$, `Optimization.RandFirstOrderAlg`, and measurable $(F, \nabla f, \mu_Z)$, and exhibits a joint witness satisfying both `HasStochasticGradOracle` and $\mathbb{E}\|\nabla f(x, z)\|^2 \le 2 G^2$. `Papers.arxiv_2405_09742.lower_bound_cor` includes $F^*, c, \varepsilon > 0$ and the small-$\varepsilon$ regime $25000000\,\varepsilon^2 \le F^*\sqrt{c\varepsilon}$.

7. **Minor proof-detail adjustments**:
   - *Unattained infimum in `stationarityNorm` (`appendix/pre_proof.tex:9, 37`)*: `CriterionReduction.lean` proves both Lemma 2.3 and Lemma 2.4 unconditionally by passing to $(\varepsilon + \eta)$-suboptimal witness distributions (`exists_measure_of_isCStationary`), yielding the strict bound $\|x - x'\| < \delta$ in `exists_isGoldsteinStationary_of_isCStationary`.
   - *Scaling typo in `appendix/o2nc_proof.tex:135`*: Writes $\mu_t = \frac{24 c D^2}{(1 - \beta)^2} \beta^{-t}$ with an extra factor of $D$, whereas `o2nc.tex:173` and `appendix/o2nc_proof.tex:16` state the intended $\mu_t = \frac{24 c D}{\alpha^2} \beta^{-t}$; `ExponentiatedO2NC.lean` uses the intended schedule throughout.
   - *Exponent and notation typos in `appendix/design_proof.tex:37` and `appendix/sgdm_proof.tex:37, 119, 129, 134`*: `design_proof.tex:37` prints $2\|\Delta_t\|^p$ for $2\|\Delta_t\|^2$; `sgdm_proof.tex:37, 119, 129, 134` omit subscript $t$ in $D_\psi(w_{t+1}, w_t)$, print $(G + D)$ for $(G + \sigma)$, print $\mathbb{E}\|u\|^2$ for $\|u_n\|^2$, and omit the conditional unbiasedness step $\mathbb{E}\langle \nabla F(x_t), \nabla F(x_t) - g_t \rangle = 0$ (which `SGDMConvergence.lean` establishes directly via conditional expectation / martingale orthogonality).

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2405_09742'
```
