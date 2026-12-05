# Formalization of `arXiv:2411.03828` (preprint `ModPropOddsREV1_v5.tex`)

Lean 4 formalization of *Stochastic orders and shape properties for a new distorted proportional odds model* (`arXiv:2411.03828`, preprint `ModPropOddsREV1_v5.tex`; no separate versioned `arXiv_metadata.json` is staged locally), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. All sound definitions, propositions, theorems, corollaries, remarks, and worked examples are proved; four minor statement discrepancies are accompanied by compiling counterexamples and adjusted formulations (`## Formalization Notes` §§1–2, 4–5), and Theorem 4.9 in Section 4.2 (`ModPropOddsREV1_v5.tex:587–601`) is formally refuted (`## Formalization Notes` §3, `## Refuted Key Results` below).

## Formalization Notes

While formalizing *Stochastic orders and shape properties for a new distorted proportional odds model* (`arXiv:2411.03828`, preprint `ModPropOddsREV1_v5.tex`; no separate versioned `arXiv_metadata.json` is staged locally), five statement discrepancies were identified between the literal text and the mathematical facts: four are repaired with explicit compiling counterexamples and sharp statements (§§1–2, §4–5), and Theorem 4.9 (§3, Section 4.2, `ModPropOddsREV1_v5.tex:587–601`) is formally refuted under standard Lean axioms.

---

### 1. Reversed Hazard Rate Order Inequality Sign (Section 2, `def:order1`, line 236; Section 3, `cor:hr+`, line 365)

- **Source text**: Definition 2.2(3) defines $F_1 \le_{rh} F_2$ by requiring $\widetilde{h}_{F_1}(x) \ge \widetilde{h}_{F_2}(x)$ (i.e., $f_1(x)/F_1(x) \ge f_2(x)/F_2(x)$), while Corollary 3.5 states that for $\beta \le 1$, $F \le_{rh} G_{\beta,1}$.
- **Note**: In standard stochastic order theory (Shaked and Shanthikumar, 2007, Section 1.B.2), $X \le_{rh} Y$ means $F_Y(x)/F_X(x)$ is nondecreasing, which is equivalent to $\widetilde{h}_{F_1}(x) \le \widetilde{h}_{F_2}(x)$ and implies $F_1 \le_{st} F_2$. With the reversed sign $\widetilde{h}_{F_1}(x) \ge \widetilde{h}_{F_2}(x)$, the ordering direction is inverted: for $\beta \le 1$ in Corollary 3.5, $\widetilde{h}_{G_{\beta,1}}(x)/\widetilde{h}_F(x) = \theta / (\beta F(x)^\theta + \overline{F}(x)^\theta)$ at $\theta = 1$ equals $1 / (\beta F(x) + \overline{F}(x)) \ge 1$, so $\widetilde{h}_F(x) \le \widetilde{h}_{G_{\beta,1}}(x)$.
- **Formalization**:
  - Counterexamples to the literal reversed inequality: `Papers.arxiv_2411_03828.not_literalRevHazardRateLe_expMeasure` (in `Preliminaries.lean`, comparing unit and rate-2 exponential distributions) and `Papers.arxiv_2411_03828.not_literalRevHazardRateLe_oMoMeasure_stdExp` (in `OmoModel.lean`, comparing the unit exponential baseline with $G_{1/2, 1}$).
  - Amended statements under `ProbabilityTheory.RevHazardRateLe`: `orders_oMoMeasure_of_le_one` and `orders_oMoMeasure_of_one_le` (in `OmoModel.lean`).

---

### 2. Omitted $\beta\theta$ Factor at $x = 0$ in d-oMO Hazard-Rate Comparison (Section 4.2, Theorem 4.8 at line 574)

- **Source text**: Writing $H^*(x) = h_{G_{\alpha,\beta,\theta}}(x) / h_F(x) = \beta\theta T_{\alpha,\beta,\theta}(\Lambda_F(x))$, line 573 states $H^*(0) = \alpha^{\theta - 1}$, and the unnumbered theorem at line 574 assumes $\alpha^{\theta - 1} > 1$ (part 1) and $\alpha^{\theta - 1} < 1$ (part 2).
- **Note**: Since $T_{\alpha,\beta,\theta}(0) = \alpha^{\theta - 1}$, the initial ratio is $H^*(0) = \beta\theta\alpha^{\theta - 1}$. Without the factor $\beta\theta$, $H^*(0)$ need not be $\ge 1$ in part 1 or $\le 1$ in part 2.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2411_03828.not_hazardRateLe_dOmoMeasure_counterexample_one` ($\alpha = 2, \theta = 2, \beta = 1/10$ on the unit exponential baseline, where $\alpha^{\theta - 1} = 2 > 1$ and $T_{\alpha,\beta,\theta}$ is increasing on $[0, \infty)$, yet $\beta\theta\alpha^{\theta - 1} = 2/5 < 1$ and $G_{\alpha,\beta,\theta} \not\le_{hr} F$) and `Papers.arxiv_2411_03828.not_hazardRateLe_dOmoMeasure_counterexample_two` ($\alpha = 2, \theta = 1/2, \beta = 10$ on the unit exponential baseline, where $\alpha^{\theta - 1} = 2^{-1/2} < 1$ and $T_{\alpha,\beta,\theta}$ is decreasing on $[0, \infty)$, yet $\beta\theta\alpha^{\theta - 1} = 5/\sqrt{2} > 1$ and $F \not\le_{hr} G_{\alpha,\beta,\theta}$), in `DomoOrders.lean`.
  - Amended theorems: `hazardRateLe_dOmoMeasure_self` (assuming $1 \le \beta\theta\alpha^{\theta - 1}$) and `self_hazardRateLe_dOmoMeasure` (assuming $\beta\theta\alpha^{\theta - 1} \le 1$) in `DomoOrders.lean`.

---

### 3. Refuted Theorem: Likelihood-Ratio Order Comparison for d-oMO (Section 4.2, Theorem 4.9, `ModPropOddsREV1_v5.tex:587–601`, `arXiv:2411.03828`)

- **Source text**: Part 1 (`ModPropOddsREV1_v5.tex:590`) assumes $\theta > 1$ and $F \le_{hr} G_{\alpha,\beta,\theta}$ and concludes $G_{\alpha,\beta,\theta} \le_{lr} F$; part 2 (`ModPropOddsREV1_v5.tex:592`) assumes $\theta < 1$ and $F \ge_{hr} G_{\alpha,\beta,\theta}$ and concludes $G_{\alpha,\beta,\theta} \ge_{lr} F$.
- **Why the theorem does not hold as stated**:
  1. *Universally unsatisfiable hazard-rate premises on continuous $[0, \infty)$ baselines*: For every continuous baseline probability law $F$ on $[0, \infty)$ ($\mu((-\infty, 0)) = 0$ and continuous CDF) and any $\alpha \ge 0$, $\beta > 0$, we have $\overline{G}_{\alpha,\beta,\theta}(0)/\overline{F}(0) = 1$, whereas $\Lambda_{G_{\alpha,\beta,\theta}}(x)/\Lambda_F(x) = \beta((\alpha + \Lambda_F(x))^\theta - \alpha^\theta)/\Lambda_F(x)$ grows arbitrarily large as $\Lambda_F(x) \to +\infty$ when $\theta > 1$ and falls strictly below $1$ as $\Lambda_F(x) \to +\infty$ when $0 < \theta < 1$. Hence $F \le_{hr} G_{\alpha,\beta,\theta}$ is universally impossible for $\theta > 1$, and $G_{\alpha,\beta,\theta} \le_{hr} F$ is universally impossible for $0 < \theta < 1$.
  2. *Failure under the swapped (satisfiable) hazard-rate direction*: Even if the hazard-rate premise is reversed to the satisfiable direction ($G_{\alpha,\beta,\theta} \le_{hr} F$ when $\theta > 1$, or $F \le_{hr} G_{\alpha,\beta,\theta}$ when $0 < \theta < 1$), the proof's density ratio
     $$\frac{g_{\alpha,\beta,\theta}(x)}{f(x)} = \beta\theta\bigl(\alpha + \Lambda_F(x)\bigr)^{\theta - 1}\left(\frac{\overline{G}_{\alpha,\beta,\theta}(x)}{\overline{F}(x)}\right)^2$$
     multiplies two factors of *opposite* monotonicity: when $\theta > 1$ and $G_{\alpha,\beta,\theta} \le_{hr} F$, $(\alpha + \Lambda_F(x))^{\theta - 1}$ is nondecreasing while $(\overline{G}/\overline{F})^2$ is nonincreasing; symmetrically, when $0 < \theta < 1$ and $F \le_{hr} G_{\alpha,\beta,\theta}$, $(\alpha + \Lambda_F(x))^{\theta - 1}$ is nonincreasing while $(\overline{G}/\overline{F})^2$ is nondecreasing. Consequently, neither $F \le_{lr} G_{\alpha,\beta,\theta}$ nor $G_{\alpha,\beta,\theta} \le_{lr} F$ holds in general. (Both HR and LR agree in the PHR special case $\alpha = \beta = 1$ on $\mathrm{Exp}(1)$, and at $\theta = 1$ the model reduces to $G_{\beta, 1}$ covered by Theorem 3.4.)
- **Formalization (`Papers/arxiv_2411_03828/DomoOrders.lean`)**:
  - Standing-hypothesis non-vacuity witness: `Papers.arxiv_2411_03828.dOmoOrders_standing_nonvacuous_witness`.
  - General impossibility of the literal HR premises on continuous $[0, \infty)$ laws: `Papers.arxiv_2411_03828.not_hazardRateLe_self_dOmoMeasure_of_one_lt` and `Papers.arxiv_2411_03828.not_hazardRateLe_dOmoMeasure_self_of_lt_one`.
  - Non-vacuous exponential counterexamples under the swapped satisfiable HR premises: `Papers.arxiv_2411_03828.not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_one_lt` ($\alpha = 2, \beta = 1/4, \theta = 2$) and `Papers.arxiv_2411_03828.not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_lt_one` ($\alpha = 4, \beta = 4, \theta = 1/2$).
  - PHR exponential witnesses retained: `Papers.arxiv_2411_03828.dOmoMeasure_stdExp_one_one_two_witness` and `Papers.arxiv_2411_03828.dOmoMeasure_stdExp_one_one_half_witness`.
  - **Downstream results not formalized (depend on refuted unnumbered Theorem at `ModPropOddsREV1_v5.tex:587`)**: None (no subsequent claims in Section 5 depend on this theorem).

---

### 4. Boundary Behavior at $\alpha = 0, \theta < 1$ in Enlarged Log-Logistic Hazard-Rate Corollaries (Section 5, `cor:genGLLhr-alpha0`, line 791; `cor:genGLLhr-theta-alpha0`, line 828)

- **Source text**: Corollary 5.8 (`cor:genGLLhr-alpha0`) asserts $K_{0,\beta,\theta} \le_{hr} K_{\alpha_1,\beta_1,\theta_1}$ for all $0 < \theta \le 1$, $\theta < \theta_1$, and $(1 - \alpha_1)(\theta_1 - 1) \ge 0$ (with $\alpha_1, \beta, \beta_1 > 0$). Corollary 5.10 (`cor:genGLLhr-theta-alpha0`) asserts $K_{0,\beta,\theta} \le_{hr} K_{\alpha_1,\beta_1,\theta}$ for all $\beta, \theta, \alpha_1, \beta_1 > 0$ satisfying $\beta^{1/\theta} \le (1 - \alpha_1)\beta_1^{1/\theta}$ and either `(HR5)` or `(HR6)` (additionally, `(HR6)` at lines 834–835 and the formula for $x_0$ at line 862 print $1 - \alpha_1^\theta$ in place of $(1 - \alpha_1)^\theta$ as well as $\beta_a$ in place of $\beta_1$ at line 862).
- **Note**: For $\alpha = 0$ and $0 < \theta < 1$, the hazard rate of $K_{0,\beta,\theta}$ on $(0, \infty)$ is
  $$h_{0,\beta,\theta}(x) = \frac{(x/\beta)^{1/\theta - 1}}{\beta\theta\bigl((x/\beta)^{1/\theta} + 1\bigr)},$$
  which satisfies $h_{0,\beta,\theta}(0) = 0$ and $\lim_{x \to 0^+} h_{0,\beta,\theta}(x) = 0$ because $1/\theta - 1 > 0$. By contrast, for $\alpha_1 > 0$, $h_{\alpha_1,\beta_1,\theta_1}(0) = \alpha_1^{1-\theta_1}/(\beta_1\theta_1) > 0$. Therefore $h_{0,\beta,\theta}(x) < h_{\alpha_1,\beta_1,\theta_1}(x)$ for sufficiently small $x > 0$, so $K_{0,\beta,\theta} \le_{hr} K_{\alpha_1,\beta_1,\theta_1}$ cannot hold when $0 < \theta < 1$. In Corollary 5.8, restricting to the boundary $\theta = 1$ (where $h_{0,\beta,1}(0) = 1/\beta$) together with the `(HR1-i)` condition $\beta \le \beta_1\theta_1\alpha_1^{\theta_1 - 1}$ restores the ordering; in Corollary 5.10, restricting to $\theta \ge 1$ together with $\beta^{1/\theta} \le (1 - \alpha_1)\beta_1^{1/\theta}$ restores the ordering.
- **Formalization**:
  - Counterexamples and amended theorems in `Papers.arxiv_2411_03828.EnlargedLogLogisticHazard`:
    `not_hazardRateLe_ellMeasure_alpha0_counterexample`, `hazardRateLe_ellMeasure_alpha0_one`,
    `not_hazardRateLe_ellMeasure_theta_alpha0_counterexample` (verifying $(1 - \alpha_1)(\theta - 1) < 0$ and both the literal $1 - \alpha_1^\theta$ and proof-intended $(1 - \alpha_1)^\theta$ forms of `(HR6)` at $(\alpha, \beta, \theta) = (0, 1/16, 1/2)$ and $(\alpha_1, \beta_1, \theta) = (1/4, 1, 1/2)$), and
    `hazardRateLe_ellMeasure_theta_alpha0_of_one_le`.

---

### 5. Repeated $\alpha$ Exponent in Dispersive-Order Initial-Slope Condition (Section 5, `thm:disp`, line 923)

- **Source text**: Theorem 5.15 states that if $F \in \mathrm{IOR}$, $\theta, \theta_1 \ge 1$, and $\beta\beta_1\theta\theta_1 f(0)\alpha^{\theta - 1}\alpha^{\theta_1 - 1} \ge 1$, then $G_{\alpha,\beta,\theta} \le_{disp} K_{\alpha_1,\beta_1,\theta_1}$ (and the reversed inequalities for $F \in \mathrm{DOR}$ and $\theta, \theta_1 \le 1$).
- **Note**: For $\phi(x) = K_{\alpha_1,\beta_1,\theta_1}^{-1}(G_{\alpha,\beta,\theta}(x)) - x$ with $F(0) = 0$, the derivative at $x = 0$ is $\phi'(0) = \beta\beta_1\theta\theta_1 f(0)\alpha^{\theta - 1}\alpha_1^{\theta_1 - 1} - 1$; the second factor carries $\alpha_1^{\theta_1 - 1}$ rather than $\alpha^{\theta_1 - 1}$.
- **Formalization**:
  - Counterexamples and amended theorems in `Papers.arxiv_2411_03828.ConvexDispersiveOrders`:
    `not_dispersiveLe_dOmoMeasure_ellMeasure_literal_counterexample`,
    `not_dispersiveLe_ellMeasure_dOmoMeasure_literal_counterexample`,
    `dispersiveLe_dOmoMeasure_ellMeasure_of_isIOR`, and
    `dispersiveLe_ellMeasure_dOmoMeasure_of_isDOR`.

## Source & Attribution

- **Title**: *Stochastic orders and shape properties for a new distorted proportional odds model*
- **Author(s)**: Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira
- **Copyright**: Copyright © 2025 Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03828 (`arXiv:2411.03828`, preprint `ModPropOddsREV1_v5.tex`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers Sections 2–5 of `arXiv:2411.03828` (preprint `ModPropOddsREV1_v5.tex`):

- **Section 2 (`sec:prelim`)**: Hazard rate (`InformationTheory.hazardRate`), reversed hazard rate (`ProbabilityTheory.revHazardRate`), odds rate, `IFR`/`DFR`/`IOR`/`DOR` and log-odds convexity/concavity aging classes (with concrete non-degenerate witnesses on `stdLogisticMeasure`, `stdLogLogisticMeasure`, and an exponential-tilt law), usual stochastic dominance, hazard-rate order, reversed hazard-rate order, likelihood-ratio order, odds-function characterization of usual stochastic dominance (`prop:oddsa`), and Van Zwet's convex transform order (`def:vanZwet`).
- **Section 3 (`sec:firstmodel`)**: The odds-Marshall-Olkin (oMO) model $G_{\beta,\theta}$ (`def:model1`), concavity/convexity preservation (`prop:conv`), preservation of aging classes (`thm:classes`), likelihood-ratio ordering (`thm:lr`), hazard-rate and reversed hazard-rate orderings and explicit hazard-rate bounds (`cor:hr+`), non-comparability for $\theta \ne 1$ (`cor:noncomp`), and the Prentice--Bennett Gamma baseline example (`ex:Prentice`).
- **Section 4 (`sec:distmodel`)**: The distorted odds-Marshall-Olkin (d-oMO) model $G_{\alpha,\beta,\theta}$ (`def:model2`), special cases (oMO, PHR, MPHR), Lebesgue density, hazard-rate factorization via $T_{\alpha,\beta,\theta}$, geometric extreme stability (`thm:geomstab`), aging-class preservation (`thm:GLL-IHR`, `thm:GLL-IOR`), stochastic and hazard-rate comparisons (`thm:GLLst` and Theorem 4.8 at line 574), and the formal refutation of Theorem 4.9 (unlabeled likelihood-ratio theorem at line 587).
- **Section 5 (`sec:GLL`)**: The enlarged log-logistic family $\mathrm{ELL}(\alpha,\beta,\theta)$ (`def:GLL`), special cases (log-logistic, generalized Pareto, Pareto), `DFR`/`IOR`/`DOR` classifications (`thm:GLL-IHRIOR`), usual stochastic orderings (`thm:genGLLst`, `cor:odds-point`, `cor:odds-point-alt`, `cor:genGLLst`), hazard-rate orderings (`thm:genGLLhr`, `cor:genGLLhr-alpha0`, `cor:genGLLhr-theta`, `cor:genGLLhr-theta-alpha0`), convex transform orderings and nested `IOR` inclusions (`thm:GLLclasses`, `cor:GLLclasses`, Remark `inclusion`), convex transform and dispersive orderings between $G_{\alpha,\beta,\theta}$ and $\mathrm{ELL}$ (`thm:conv-gen`, `thm:disp`), and dispersive-to-stochastic consequences.

**Figures & regularity/totalization guards**:
- Density-plot figures `fig1.png`–`fig8.png` (`ModPropOddsREV1_v5.tex:312–317, 471–476, 636–641`) are illustrative plots and contain no mathematical claims.
- Explicit mathematical domain and totalization guards are added where needed so statements are faithful to real analysis without Lean `0/0 = 0` or `0 ^ (-c) = 0` artifacts: `0 < (p : ℝ)` in `thm:geomstab` (ruling out degenerate $p = 0$ where $\beta/p$ is undefined and $N = \infty$ a.s.); `θ < 1 → 0 < α` in `(ST1)`/`(ST2)` and `0 < α, α₁` in Theorem 4.7 (`thm:GLLst`) and `thm:disp`; `0 < survivalFun` positivity guards in `prop:oddsa` and hazard/odds identities; and explicit CDF/derivative regularity (`Continuous (cdf μ)`, `StrictMonoOn`, `HasDerivWithinAt`) in `cor:noncomp`, Remark `inclusion`, `thm:conv-gen`, and `thm:disp`.

## Refuted Key Results

- **Theorem 4.9 (ModPropOddsREV1_v5.tex:587, arXiv:2411.03828)** (unlabeled Section 4.2 likelihood-ratio theorem): Claims that for $\theta > 1$, $F \le_{hr} G_{\alpha,\beta,\theta} \implies G_{\alpha,\beta,\theta} \le_{lr} F$, and for $\theta < 1$, $F \ge_{hr} G_{\alpha,\beta,\theta} \implies G_{\alpha,\beta,\theta} \ge_{lr} F$. Formally refuted under standard Lean axioms in `DomoOrders.lean` via `Papers.arxiv_2411_03828.not_hazardRateLe_self_dOmoMeasure_of_one_lt`, `Papers.arxiv_2411_03828.not_hazardRateLe_dOmoMeasure_self_of_lt_one`, `Papers.arxiv_2411_03828.not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_one_lt`, and `Papers.arxiv_2411_03828.not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_lt_one`, with standing-hypothesis non-vacuity witness `Papers.arxiv_2411_03828.dOmoOrders_standing_nonvacuous_witness` (see `## Formalization Notes` §3 for the full proof analysis and PHR special-case witnesses).
**Downstream results not formalized (depend on refuted Theorem 4.9)**: None (no subsequent claims in Section 5 depend on this theorem).

## Module Map

| Module | Source Coverage |
|:--- |:--- |
| `Papers.arxiv_2411_03828` | Root export module importing all formalization components. |
| `Papers.arxiv_2411_03828.Preliminaries` | Section 2 (`def:classes`, `def:order1`, `prop:oddsa`, `def:vanZwet`), reference exponential/log-logistic/logistic laws, log-odds class witnesses, and Stieltjes/calculus helpers. |
| `Papers.arxiv_2411_03828.OmoModel` | Section 3 (`def:model1`, `prop:conv`, `thm:classes`, `thm:lr`, `cor:hr+`, `cor:noncomp`, `ex:Prentice`). |
| `Papers.arxiv_2411_03828.DomoModel` | Section 4 (`def:model2`, `eq:nGbar12`, `eq:nGbar12alt`, `thm:geomstab`, `dOmoT`, `dOmoD`, `hazardRate_dOmoMeasure`). |
| `Papers.arxiv_2411_03828.DomoAging` | Section 4.1 (`thm:GLL-IHR`, `thm:GLL-IOR`) and intended-domain non-vacuity witnesses. |
| `Papers.arxiv_2411_03828.DomoOrders` | Section 4.2 (`thm:GLLst`, unnumbered hazard-rate comparison theorem with counterexamples/repairs, and formal refutations of the unnumbered likelihood-ratio theorem at line 587). |
| `Papers.arxiv_2411_03828.EnlargedLogLogistic` | Section 5a (`def:GLL`, special cases, `thm:GLL-IHRIOR`, `thm:genGLLst`, `cor:genGLLst`). |
| `Papers.arxiv_2411_03828.EnlargedLogLogisticHazard` | Section 5a (`cor:odds-point`, `cor:odds-point-alt`, `thm:genGLLhr`, `cor:genGLLhr-alpha0`, `cor:genGLLhr-theta`, `cor:genGLLhr-theta-alpha0`). |
| `Papers.arxiv_2411_03828.ConvexDispersiveOrders` | Section 5b (`thm:GLLclasses`, `cor:GLLclasses`, Remark `inclusion`, `thm:conv-gen`, `thm:disp`, and dispersive-to-stochastic remark). |
| `PaperLib.Statistics.Survival.OddsRate` | Reusable survival odds function and `IsIOR` / `IsDOR` aging classes on `Measure ℝ`. |
| `PaperLib.Statistics.Survival.TransformOrders` | Reusable ratio criteria and continuity-point inequalities for `RevHazardRateLe`, quantile-composition and location-scale criteria for `ConvexTransformLe`, dispersive-order bridges (`DispersiveLe`), and exponential/uniform/log-logistic witnesses. |
