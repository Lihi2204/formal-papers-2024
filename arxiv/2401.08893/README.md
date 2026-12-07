# MADA: Meta-Adaptive Optimizers through hyper-gradient Descent

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, propositions, lemmas, and
convergence theorems of **MADA: Meta-Adaptive Optimizers through hyper-gradient Descent**
(`arXiv:2401.08893v3`), proved in `namespace Papers.arxiv_2401_08893` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies and formalization notes identified while
formalizing Kaan Ozkara, Can Karakus, Parameswaran Raman, Mingyi Hong, Shoham Sabach, Branislav
Kveton, and Volkan Cevher, *MADA: Meta-Adaptive Optimizers through hyper-gradient Descent*
(`arXiv:2401.08893v3`), together with the corresponding Lean 4 counterexamples and amended theorems
in `namespace Papers.arxiv_2401_08893` proved under standard Lean axioms.

*(Note on declaration naming: Lean declaration prefixes follow the source TeX identifiers:*
- ***Theorem 1** (Section 4.2 / Appendix A, interpolated Adam–AVGrad): `thm3_*`;*
- ***Theorem 2** (Appendix B / B.1, AVGrad without momentum): `thm1_*`;*
- ***Theorem 3** (Appendix B / B.2, AVGrad with momentum): `thm2_*`.)*

### 1. Section 4.1, Proposition 1

- **Compiled statement**: Proposition 1 (stated without proof in Section 4.1) asserts that if
  $\rho_t \le \frac{1}{t(1-\beta_2)+1}$, then the effective learning rate of the interpolated
  moment estimator is non-increasing, whether the base learning rate is constant or decays as
  $\alpha_t = \alpha / \sqrt{t}$.
- **Note**: Under the pointwise upper bound $\rho_t \le \frac{1}{t(1-\beta_2)+1}$ alone, if
  $g_{t+1,i} = 0$ after a nonzero gradient, both $v_{t+1,i} < v_{t,i}$ and
  $(t+1) v_{t+1,i} < t v_{t,i}$ can occur, causing both the constant-step effective learning rate
  $\frac{\alpha}{\sqrt{v_{t,i}} + \epsilon}$ (`effectiveLRConst`) and the decaying-step effective
  learning rate $\frac{\alpha/\sqrt{t}}{\sqrt{\epsilon/t + v_{t,i}}} =
  \frac{\alpha}{\sqrt{\epsilon + t v_{t,i}}}$ (`effectiveLRDecay`) to strictly increase from step
  $t$ to step $t + 1$. (In addition, because AVGrad time-averages past second-moment EMAs as
  $\tilde{v}_t = \frac{1}{t}\sum_{j=1}^t \bar{v}_j$, $t v_t$ rather than unscaled $v_t$ is the
  monotone quantity when $g_{t+1} = 0$.)
- **Counterexample**: `Papers.arxiv_2401_08893.exists_propAvgrad_effectiveLR_increase_counterexample`
  (`AVGradSoundness.lean`) sets $\beta_2 = 1/10 \in (0, 1)$, $g_1 = 0, g_2 = 1, g_3 = 0$, and
  $\rho_t = \frac{1}{t(1-\beta_2)+1}$ (`Antitone ρ`), yielding $v_3 = 981/3700 < 171/280 = v_2$ and
  $3 v_3 = 2943/3700 < 171/140 = 2 v_2$, so both `effectiveLRConst α ε` and `effectiveLRDecay α ε`
  strictly increase from $t = 2$ to $t = 3$ for all $\alpha > 0$ and $\epsilon > 0$.
- **Amended theorems**: `Papers.arxiv_2401_08893.le_propAvgradBound_iff` characterizes the
  pointwise bound $\rho \le \frac{1}{t(1-\beta_2)+1}$ algebraically as
  $\rho \le \rho \beta_2 + \frac{1-\rho}{t}$ for $t \ge 1$, while
  `Papers.arxiv_2401_08893.mul_interpSecondMoment_mono_of_le` and
  `Papers.arxiv_2401_08893.effectiveLRDecay_anti_of_le` prove the sharp sufficient step condition
  $t \rho_t \le (1 + t \rho_{t+1})\beta_2$ (with $0 \le \rho_{t+1} \le \rho_t \le 1$) for
  $t v_t \le (t+1)v_{t+1}$ and antitonicity of `effectiveLRDecay`, and
  `Papers.arxiv_2401_08893.mul_interpSecondMoment_mono_of_div_t` and
  `Papers.arxiv_2401_08893.effectiveLRDecay_anti_of_div_t` verify this condition for the harmonic
  interpolation schedule $\rho_t = \rho / t$ whenever $0 \le \rho \le \beta_2 \le 1$.

### 2. Appendix B.2, Lemma 3

- **Compiled statement**: Lemma 3 states the remainder term
  $-\frac{3 R \sqrt{1-\beta_2}}{\sqrt{1-\beta_1}} \sum_{k=0}^{t-1} \sqrt{k+1}\beta_1^k
  \mathbb{E}[\|U_{t-k}\|^2]$, with $\sqrt{1-\beta_2}$ in the numerator.
- **Note**: In the proof of Lemma 3 in Appendix B.2, the bound
  $A_1^2 \le \frac{(k+1)R^2}{1-\beta_2}$ yields $A_1 \le \frac{R\sqrt{k+1}}{\sqrt{1-\beta_2}}$
  rather than $A_1 \le R\sqrt{k+1}\sqrt{1-\beta_2}$. As $\beta_2 \to 1^-$, the numerator factor
  $\sqrt{1-\beta_2}$ vanishes and the printed lower bound can strictly exceed the left-hand side.
- **Counterexample**: `Papers.arxiv_2401_08893.exists_lemma3_beta2_num_counterexample`
  (`MomentumDescent.lean`) constructs the bounded-below $L$-smooth non-convex 1D objective
  $F(x) = \frac{1}{10}(1 + \sin x_0) \ge 0$ ($F_{\inf} = 0$, $L = 1/10 > 0$) and a two-point
  unbiased bounded stochastic gradient oracle on `Bool` ($t = 1$, $x_0 = 0$,
  $\beta_1 = 3/4 \in (0, 1)$, $\beta_2 = 1 - 10^{-6} \in (0, 1)$, $R = 1$, $\epsilon = 1/100$)
  satisfying all standing assumptions where the printed Lemma 3 bound strictly exceeds the expected
  inner product.
- **Formalized statement**: `Papers.arxiv_2401_08893.lemma3_approx_descent_repaired`
  (`MomentumDescent.lean`) proves Lemma 3 for all $\beta_1, \beta_2 \in [0, 1)$ with the repaired
  denominator coefficient $\frac{3 R}{\sqrt{1-\beta_2}\sqrt{1-\beta_1}}$.

### 3. Section 4.2 & Appendices A–B, Theorems 1, 2, and 3

- **Compiled statements**: Theorem 1 (Section 4.2 and its Appendix A precise statement), Theorem 2
  (Appendix B / B.1, the $\rho = 0$ pure-AVGrad specialization), and Theorem 3 (Appendix B / B.2,
  AVGrad with momentum) state explicit upper bounds with prefactor $R$ under
  $\|\nabla f(\omega, x)\|_\infty \le R$ for arbitrary $\epsilon > 0$, and Theorem 3 states
  $C = \frac{\alpha R L}{\sqrt{1-\beta_2}(1-\beta_1)} +
  \frac{2\beta_1\alpha^2 L^2}{(1-\beta_2)(1-\beta_1)^3} + \frac{12 R^2}{\sqrt{1-\beta_1}}$.
- **Discrepancies & formalization notes**:
  1. While the asymptotic main-text statement of Theorem 1 (formalized in
     `Papers.arxiv_2401_08893.thm3_interp_convergence`) holds **unconditionally** for all
     $\epsilon > 0$ without modification (since $R_\epsilon \le \sqrt{R^2 + \epsilon}$ is absorbed
     into the problem-dependent constants $C_1, C_2, C_3$ independent of $T, \rho, \beta_2$), the
     explicit-constant proofs in Appendix A and Appendix B.2 bound
     $\sqrt{\epsilon + \tilde{\psi}_{t,i}}$ by
     $\frac{R\sqrt{\rho + (1-\rho)T}}{\sqrt{1-\beta_2}}$ and
     $\sqrt{\epsilon + \tilde{v}_{t,k+1,i}^{(\mathrm{sum})}}$ by
     $\frac{R\sqrt{T}}{\sqrt{1-\beta_2}}$, dropping the additive $\epsilon > 0$ inside the radical.
     Retaining $\epsilon$ replaces $R$ by $R_\epsilon = \sqrt{R^2 + \epsilon(1-\beta_2)}$ for
     $S \ge 1$, whereas when $\epsilon \gg R^2/(1-\beta_2)$ the unadjusted-$R$ bound can be
     strictly smaller than the actual squared gradient norms.
  2. In the proof of Theorem 3 in Appendix B.2, dividing $B + C + D$ (with Lemma 3's repaired
     $\sqrt{1-\beta_2}$ denominator in term $D$) by the coefficient
     $\frac{\alpha\sqrt{1-\beta_2}}{2(1-\beta_1) R_\epsilon \sqrt{T}}$ of term $A$ yields the
     amended constant
     $C_{\mathrm{rep}} = \frac{\alpha R_\epsilon L}{\sqrt{1-\beta_2}(1-\beta_1)} +
     \frac{2\beta_1\alpha^2 L^2 R_\epsilon}{R(1-\beta_2)(1-\beta_1)^3} +
     \frac{12 R R_\epsilon}{(1-\beta_2)(1-\beta_1)}$ (`thm2_avgrad_momentum_repaired`), and under
     the strengthened bound $(\nabla_i f(\omega, x))^2 + \epsilon(1-\beta_2) \le R^2$ ($R_\epsilon
     = R$) the third term of $C_R$ is $\frac{12 R^2}{(1-\beta_2)(1-\beta_1)}$ rather than
     $\frac{12 R^2}{\sqrt{1-\beta_1}}$ (`thm2_avgrad_momentum_of_sq_add_eps_le`).
  3. In `InterpolatedConvergence.lean`, `thm3_interp_convergence`, `thm3_precise_repaired`,
     `thm3_precise_of_sq_add_eps_le`, `thm1_avgrad_no_momentum_repaired`, and
     `thm1_avgrad_no_momentum_of_sq_add_eps_le` state their left-hand side as the expected pre-step
     gradient average $\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla F(x_t)\|^2]$ derived directly
     in the summed descent inequality after Lemma 1 in Appendix A, matching the $T$ stochastic
     gradient queries at $x_0, \dots, x_{T-1}$ and the random stopping index
     $\tau_T \in \{0, \dots, T-1\}$ of Theorem 3.
- **Counterexamples**:
  - `Papers.arxiv_2401_08893.exists_thm1_thm3_large_eps_counterexample`
    (`InterpolatedConvergence.lean`) exhibits the 1-smooth bounded-gradient non-convex objective
    $F(x) = 1 - \cos x_0 \ge 0$ at $x_0 = \pi/2$ with $R = 1$, $L = 1$, $\beta_2 = 3/4 \in (0, 1)$,
    $\alpha = 16$, $\epsilon = 1600$, and $T = 1$, proving simultaneously for every
    $\rho \in [0, \beta_2]$ that the unadjusted-$R$ right-hand side is strictly smaller than both
    $\|\nabla F(x_1)\|^2$ and $\|\nabla F(x_0)\|^2 = 1$.
  - `Papers.arxiv_2401_08893.exists_thm2_large_eps_counterexample`
    (`MomentumConvergence.lean`) exhibits the same 1-smooth objective $F(x) = 1 - \cos x_0 \ge 0$
    at $x_0 = \pi/2$ with $R = 1$, $L = 1$, $\beta_1 = 1/3 \in (0, 1)$, $\beta_2 = 3/4 \in (0, 1)$,
    $\tilde{T} = 1/2 > 0$, $\alpha = 16$, $\epsilon = 40000$, and $T = 1$, where both the printed
    Theorem 3 bound (with $\frac{12 R^2}{\sqrt{1-\beta_1}}$) and the unadjusted-$R$ bound
    (with $\frac{12 R^2}{(1-\beta_2)(1-\beta_1)}$) are strictly less than
    $\mathbb{E}[\|\nabla F(x_\tau)\|^2] = 1$.
- **Amended theorems**:
  - Unconditional asymptotic bound (Theorem 1):
    `Papers.arxiv_2401_08893.thm3_interp_convergence` (`InterpolatedConvergence.lean`).
  - General $\epsilon > 0$ explicit bounds with $R_\epsilon = \sqrt{R^2 + \epsilon(1-\beta_2)}$:
    `Papers.arxiv_2401_08893.thm3_precise_repaired`,
    `Papers.arxiv_2401_08893.thm1_avgrad_no_momentum_repaired` (`InterpolatedConvergence.lean`),
    and `Papers.arxiv_2401_08893.thm2_avgrad_momentum_repaired` (`MomentumConvergence.lean`).
  - Literal prefactor $R$ under the strengthened bound
    $(\nabla_i f(\omega, x))^2 + \epsilon(1-\beta_2) \le R^2$:
    `Papers.arxiv_2401_08893.thm3_precise_of_sq_add_eps_le`,
    `Papers.arxiv_2401_08893.thm1_avgrad_no_momentum_of_sq_add_eps_le`
    (`InterpolatedConvergence.lean`), and
    `Papers.arxiv_2401_08893.thm2_avgrad_momentum_of_sq_add_eps_le` (`MomentumConvergence.lean`).

## Source & Attribution

- **Title**: *MADA: Meta-Adaptive Optimizers through hyper-gradient Descent*
- **Author(s)**: Kaan Ozkara, Can Karakus, Parameswaran Raman, Mingyi Hong, Shoham Sabach, Branislav Kveton, Volkan Cevher
- **Copyright**: Copyright © 2024 Kaan Ozkara, Can Karakus, Parameswaran Raman, Mingyi Hong, Shoham Sabach, Branislav Kveton, Volkan Cevher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08893 (`arXiv:2401.08893v3`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical shared carriers**: Finite-dimensional Euclidean parameter spaces
  `EuclideanSpace ℝ (Fin d)`, interval projections `Set.projIcc` (bridged via
  `projIcc_eq_setProjIcc`), Fréchet derivatives `HasFDerivAt` / `HasDerivAt`, $L$-smooth
  objectives `TauCeti.HasLipschitzGrad L F gradF` (`PaperLib.Optimization.FirstOrder.Smoothness`),
  and probability spaces `(μ : Measure Ξ) [IsProbabilityMeasure μ]` with Bochner expectations
  `∫ ω, ... ∂μ` and $T$-fold i.i.d. product measures `Measure.pi (fun _ : Fin T ↦ μ)`.
- **Formalized mathematical content vs. empirical benchmarks**: Every mathematical definition,
  optimizer parameterization, exact corner recovery theorem, hyper-gradient chain-rule identity,
  synthetic online convex optimization problem (Appendix C.3), intermediate analytical result
  (Proposition 1, Lemmas 1–4, Facts 1–3), and non-convex stochastic convergence theorem
  (Theorems 1, 2, and 3) in `arXiv:2401.08893v3` is formalized. Empirical deep-learning benchmark
  tables, plots, and resource summaries in Sections 5.2–5.3, Appendices C.2–C.3 (GPT-2, 5-layer
  CNN, and ResNet-9 experiments), and Appendix D (FLOPs/memory computational burden) state no
  mathematical theorems. Statement discrepancies in Proposition 1, Lemma 3, and the
  explicit-constant forms of Theorems 1–3 (along with the expected pre-step gradient average
  convention from the summed descent inequality after Lemma 1 in Appendix A) are documented with
  compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2401_08893.lean`](Papers/arxiv_2401_08893/): Umbrella module re-exporting all
  seven formalization modules.
- [`ParameterizedOptimizers.lean`](Papers/arxiv_2401_08893/ParameterizedOptimizers.lean): Five-coefficient four-optimizer
  parameterization $q = (\beta_1, \beta_2, \beta_3, \rho, c) \in [0, 1]^5$ (`ParamOptCoeffs`,
  `ParamOptState`, `paramOptStep`) with exact corner recovery theorems for Adam, AMSGrad, Adan, and
  Yogi (`paramOptStep_adam`, `paramOptStep_amsgrad`, `paramOptStep_adan`, `paramOptStep_yogi`,
  Section 2), and orthogonal hypercube projections and projected hyper-gradient MADA updates
  (`projIcc`, `projIcc_eq_setProjIcc`, `projBoxCoeffs`, `projUnitCube`, `madaStep`, `madaRollout`)
  together with the exact Fréchet derivative chain rule with respect to $\rho$
  (`hasDerivAt_loss_comp_paramOpt_rho`, Section 3).
- [`ExperimentalOptimizers.lean`](Papers/arxiv_2401_08893/ExperimentalOptimizers.lean): Eight-coefficient five-optimizer
  experimental parameterization
  $(\beta_1, \beta_2, \beta_3, \beta_1^{\mathrm{lion}}, \beta_2^{\mathrm{lion}}, \rho, c, \gamma)$
  combining Adam, AVGrad, Yogi, Adan, and Lion with decoupled weight decay (`ExpParamCoeffs`,
  `ExpParamState`, `expParamStep`) and exact corner recovery theorems for all five optimizers
  (`expParamStep_avgrad`, `expParamStep_adam`, `expParamStep_adan`, `expParamStep_yogi`,
  `expParamStep_lion`, Section 5.1 & Appendix C.1); the Reddi et al. (2018) 101-periodic synthetic
  online convex loss (`reddiSyntheticLoss`, `reddiPeriodLoss`, `reddiSyntheticLoss_period_sum`,
  `reddiSyntheticLoss_period_strictMin`, Appendix C.3); and a 2D non-vacuity witness
  (`exists_mada_and_expParam_rollout_witness`).
- [`AVGradSoundness.lean`](Papers/arxiv_2401_08893/AVGradSoundness.lean): Time-averaged second-moment recursion
  (`avgradTildeV`, `avgradTildeV_eq_sum_div`), the Proposition 1 pointwise-bound counterexample
  (`exists_propAvgrad_effectiveLR_increase_counterexample`) together with the sharp sufficient
  condition $t \rho_t \le (1 + t \rho_{t+1})\beta_2$ ($0 \le \rho_{t+1} \le \rho_t \le 1$) and its
  harmonic specialization $\rho_t = \rho / t$ ($0 \le \rho \le \beta_2 \le 1$) for monotonicity of
  $t v_t$ and `effectiveLRDecay` (`mul_interpSecondMoment_mono_of_le`, `effectiveLRDecay_anti_of_le`,
  `mul_interpSecondMoment_mono_of_div_t`, `effectiveLRDecay_anti_of_div_t`, Section 4.1), exact
  step equivalence under $(1-\beta_1)/\sqrt{1-\beta_2}$ and $1/\sqrt{t}$ learning-rate absorption
  (`avgrad_interp_step_eq_absorbed_step`), strict optimality of $\rho = \beta_2$ in the
  interpolated convergence bound (`interp_conv_bound_strict_min_at_beta2`, Section 4.2 Remark &
  Figures 1–2), logarithmic potential telescope bounds (`thm3_lemma2`,
  `sum_div_add_cumEmaSum_le_log`, Appendix A Lemma 2), and weighted geometric-series and EMA ratio
  bounds (`lemma4_sum_sq_div_le`, `fact_sum_pow_mul_le`, `fact_sum_pow_mul_sqrt_le`,
  `fact_sum_pow_mul_sqrt_succ_le`, `fact_sum_pow_mul_sqrt_mul_succ_le`, Appendix B Lemma 4 &
  Facts 1–3).
- [`InterpolatedConvergence.lean`](Papers/arxiv_2401_08893/InterpolatedConvergence.lean): Stochastic minibatch prefix
  expectations (`condExpStep`, `expectPrefix`), the unnormalized interpolated Adam–AVGrad
  trajectory without momentum (`interpX`, `interpU`, `interpPsiBar`, `interpPsiTilde`), the
  approximate descent inequality (`thm3_lemma1_approx_descent`, Appendix A Lemma 1), the
  unconditional asymptotic-form bound (`thm3_interp_convergence`, Section 4.2 Theorem 1), and
  explicit-constant non-asymptotic bounds for interpolated Adam–AVGrad (`thm3_precise_repaired`,
  `thm3_precise_of_sq_add_eps_le`, Appendix A precise form of Theorem 1) and pure AVGrad without
  momentum (`thm1_avgrad_no_momentum_repaired`, `thm1_avgrad_no_momentum_of_sq_add_eps_le`,
  Appendix B / B.1 Theorem 2) stated on the expected pre-step gradient average
  $\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla F(x_t)\|^2]$ from the summed descent inequality
  after Lemma 1 in Appendix A, alongside the smooth 1D counterexample
  `exists_thm1_thm3_large_eps_counterexample`.
- [`MomentumTrajectory.lean`](Papers/arxiv_2401_08893/MomentumTrajectory.lean): Windowed multi-step conditional
  expectations (`avgradMomCondExpAfter`, `avgradMomExpect`, `avgradMomCondExpAfter_add`),
  filtration and bounded-measurability predicates (`DependsUpTo`, `IsBddMeas`), and the stochastic
  AVGrad-with-momentum trajectory (`avgradMomX`, `avgradMomM`, `avgradMomV`, `avgradMomVSum`,
  `avgradMomSmallU`, `avgradMomBigU`, `avgradMomVTildeSum`, Appendix B.2).
- [`MomentumDescent.lean`](Papers/arxiv_2401_08893/MomentumDescent.lean): Repaired momentum approximate descent inequality
  (`lemma3_approx_descent_repaired`, Appendix B.2 Lemma 3) and bounded-below smooth two-point
  stochastic counterexample (`exists_lemma3_beta2_num_counterexample`) showing that
  $\sqrt{1-\beta_2}$ must appear in the denominator of the squared-step remainder.
- [`MomentumConvergence.lean`](Papers/arxiv_2401_08893/MomentumConvergence.lean): Random-stopping weights and effective
  horizon (`avgradMomWeight`, `avgradMomTildeT`, `sum_avgradMomWeight_ge_tildeT`), convergence of
  AVGrad with first-order momentum (`thm2_avgrad_momentum_repaired`,
  `thm2_avgrad_momentum_of_sq_add_eps_le`, Appendix B / B.2 Theorem 3), cross-module trajectory
  bridges (`avgradMomExpect_eq_expectPrefix`, `avgradMomX_zero_beta1_eq_interpX`), canonical
  $T$-fold product-measure expectation identities and baseline-sequence independence
  (`seqOfPrefix`, `expectPrefix_eq_integral_pi`, `avgradMomExpect_eq_integral_pi`,
  `interpGradSq_expectPrefix_indep_baseline`, `avgradMomRandomGradSq_indep_baseline`), smooth 1D
  large-$\epsilon$ counterexample (`exists_thm2_large_eps_counterexample`), and a concrete 2D
  non-convex trigonometric optimization witness (`exists_avgrad_intended_domain_witness`) jointly
  satisfying all hypotheses of Theorems 1, 2, and 3.
