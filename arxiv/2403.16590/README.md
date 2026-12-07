# Extremal Properties of Max-ARMA$(p,q)$ Processes (`arXiv:2403.16590v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eleanor D'Arcy and Jonathan A. Tawn, *Extremal properties of max-autoregressive moving average processes for modelling extreme river flows* (`arXiv:2403.16590v1`), constructed over canonical `Mathlib`, `TauCeti`, and `PaperLib` probability and statistical carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record twelve mathematical statement discrepancies identified while formalizing Eleanor D'Arcy and Jonathan A. Tawn, *Extremal properties of max-autoregressive moving average processes for modelling extreme river flows* (`arXiv:2403.16590v1`, source under the source archive). Each item cites the exact compiled source location, states a compiling Lean counterexample satisfying all standing model assumptions under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and records the sharp corrected statement proved in the formalization.

1. **Remark 2 (`Sections/marginal.tex` L31–32) — Moving-average identifiability sufficient conditions**
   - *Source statement*: For a stationary $\mathrm{Max\text{-}ARMA}(p, q)$ process, $\beta_j$ is stated to be identifiable whenever $\beta_j > \alpha_j$ for $1 \le j \le \min\{p, q\}$, and whenever $\beta_j > 0$ for $j \in \{p + 1, \dots, q\}$ when $q > p$.
   - *Counterexamples*: Both sufficient conditions omit dominance by earlier moving-average terms propagating through the autoregressive recursion ($\max_{k \ge 1} \text{terms} \ge \beta_1 \alpha_1$, etc.).
     - In `Identifiability.lean` (`counterexample_remark2_beta_gt_alpha`), the stationary $\mathrm{Max\text{-}ARMA}(2, 2)$ process with $\alpha = (0.8, 0.7)$ and $\beta = (1, 0.9, 0.71)$ satisfies $\beta_2 = 0.71 > 0.7 = \alpha_2$, yet $\beta_2 \le \beta_1 \alpha_1 = 0.72$, so $\beta_2$ is not identifiable.
     - In `Identifiability.lean` (`counterexample_remark2_beta_pos_of_q_gt_p`), the stationary $\mathrm{Max\text{-}ARMA}(1, 2)$ process with $\alpha = (0.5)$ and $\beta = (1, 0.8, 0.3)$ satisfies $2 > 1$ and $\beta_2 = 0.3 > 0$, yet $\beta_2 \le \beta_1 \alpha_1 = 0.4$, so $\beta_2$ is not identifiable.
   - *Formalized characterization*: $\beta_j$ ($j \ge 1$) is identifiable if and only if $\beta_j > \gamma_j(\alpha, \beta^{(j \mapsto 0)})$ (`isMaCoeffIdentifiable_iff_lt_beta`, `Identifiability.lean`), which reduces to $\beta_1 > \alpha_1$ at $j = 1$ (`isMaCoeffIdentifiable_one_iff`).

2. **Proposition 1 (`Sections/marginal.tex` L38–46, Eq. (2.5)) & `Sections/proofs.tex` L7, L52 — Missing $q = 0$ restriction, $0 < \alpha_1$, and $\le$ relaxation**
   - *Source statement*: Proposition 1 is stated for general stationary $\mathrm{Max\text{-}ARMA}(p, q)$ processes with $p \ge 2$: if $\alpha_1, \dots, \alpha_{k-1}$ are identifiable and $\max_{i=1,\dots,\lfloor k/2 \rfloor} \{\alpha_i \alpha_{k-i}\} < \alpha_k$ (Eq. (2.5)), then $\alpha_k$ is identifiable. In addition, `Sections/proofs.tex` L7 and L52 relax the strict inequality $<$ in Proposition 1's pairwise condition and conclusion to non-strict $\le$ ($\max_{i=1,\dots,\lfloor k/2 \rfloor} \{\alpha_i \alpha_{k-i}\} \le \alpha_k$).
   - *Counterexamples*: Both the missing $q = 0$ restriction and the $\le$ relaxation admit stationary counterexamples (`Identifiability.lean`):
     - For $q \ge 1$, `counterexample_prop1_ma` gives a stationary $\mathrm{Max\text{-}ARMA}(3, 2)$ process with $\alpha = (0.5, 0.3, 0.8)$ and $\beta = (1, 0.1, 0.9)$ where $\alpha_1, \alpha_3$ are identifiable and $\max_{i=1,\dots,\lfloor k/2 \rfloor} \alpha_i \alpha_{k-i} < \alpha_k$ holds for all $k \in \{2, 3\}$, yet $\beta_0 \alpha_2 = 0.3 < 0.9 = \beta_2$, so $\alpha_2$ is not identifiable.
     - For the $\le$ relaxation in `Sections/proofs.tex` L7 and L52, `counterexample_prop1_proof_le` gives a pure stationary $\mathrm{Max\text{-}AR}(2)$ ($q = 0$) process with $\alpha = (0.5, 0.25)$ and $\beta = (1)$ satisfying $0 < \alpha_1$ and $\alpha_1^2 = 0.25 \le \alpha_2$, yet $\alpha_2$ is not identifiable.
   - *Formalized characterization*: Proposition 1 holds in the pure autoregressive case $q = 0$ under strict inequality $<$ and $0 < \alpha_1$ (`isArCoeffIdentifiable_pureAR_of_pair_bounds`, `Identifiability.lean`; the $\alpha_1 = 0$ case is treated in Remark 4 via `isArCoeffIdentifiable_pureAR_of_alpha_fst_zero`).

3. **O'Brien extremal index limit (`Sections/extremal_index.tex` L5–10, Eq. (3.1)) — Block length $p_n = \mathcal{O}(n)$ vs $p_n = o(n)$**
   - *Source statement*: Equation (3.1) states $\theta = \lim_{n \to \infty} \Pr(X_2 \le u_n, \dots, X_{p_n} \le u_n \mid X_1 > u_n)$ for an increasing sequence $p_n = \mathcal{O}(n)$ (matching `L5` $p_n = \mathcal{O}(n)$ for cluster sizes).
   - *Counterexample*: When $p_n$ grows linearly with $n$ alongside unit Fréchet scaling $u_n = n x$, the non-exceedance probability over $p_n - 1$ steps contributes a nontrivial exponential factor from future innovations. In `ExtremalIndex.lean` (`counterexample_obrien_linear_block_len`), stationary $\mathrm{Max\text{-}ARMA}(1, 0)$ with $\alpha_1 = 1/2$, $\beta_0 = 1$, $\sigma = 1$, $p_n = n$, and $u_n = n$ has $\theta = 1/2$, whereas the conditional limit equals $\exp(-1/2) \cdot (1/2) \neq 1/2$.
   - *Formalized characterization*: O'Brien's limit holds whenever $p_n \to \infty$ with $p_n / u_n \to 0$ (`tendsto_obrien_of_isMaxArmaProcess`, `ExtremalIndex.lean`), in particular $p_n = o(n)$ for $u_n = n x$.

4. **Finite-$n$ block-maximum expressions in the proof of Proposition 2 (`Sections/proofs.tex` L116, L120)**
   - *Source statement*: `Sections/proofs.tex` L116 writes a finite-$n$ factorization for $\Pr(M_n / n \le x)$ with $n - q$ interior factors and an extra factor $\exp(-(\gamma/(nx))(\beta_{\max} - 1))$, and L120 rewrites this using exponent multiplier $1 - (q - 2)/n$ while retaining the $\beta_{\max} - 1$ boundary factor.
   - *Counterexample*: In `ExtremalIndex.lean` (`counterexample_prop2_finite_n_proof_formula`), for stationary $\mathrm{Max\text{-}ARMA}(1, 2)$ with $\alpha = (1/2)$, $\beta = (1, 0, 2)$, $\sigma = 1$, $n = 4 > q = 2$, and $x = 1$ ($\gamma = 2/11$), the exact block-maximum probability is $\exp(-12\gamma / 4)$, whereas `paperProofBlockMaxFormula` (L116) equals $\exp(-(21/2)\gamma / 4)$ and `paperProofBlockMaxExpandedFormula` (L120) equals $\exp(-(33/2)\gamma / 4)$—all three values are strictly distinct.
   - *Formalized proof*: Proposition 2 is proved directly via the exact block-threshold weight sum `blockMaxWeightSum` and its uniform asymptotic bounds (`hasExtremalIndex_of_isMaxArmaProcess`, `ExtremalIndex.lean`).

5. **Burn-in length formula (`Sections/sim.tex` L9) — $m \ge q - \min\{p, q\}$ is insufficient**
   - *Source statement*: After drawing $\tilde{X}_1, \dots, \tilde{X}_p$ independently from a unit Fréchet distribution, `Sections/sim.tex` L9 states that a burn-in period of length $m \ge q - \min\{p, q\}$ ensures the simulated series has the stationary dependence structure.
   - *Counterexample*: For $q = 0$, $q - \min\{p, q\} = 0$ prescribes zero burn-in, leaving the initial independent draws propagating permanently through the autoregressive recursion. In `Simulation.lean` (`counterexample_burnin_min_formula`), for stationary $\mathrm{Max\text{-}ARMA}(2, 0)$ with $\alpha = (1/2, 1/4)$ and $\beta = (1)$ ($\gamma = 1/2, \chi_1 = 1/2$), zero burn-in yields joint CDF $\Pr(\tilde{X}_0 \le 1, \tilde{X}_1 \le 1) = \exp(-2) \neq \exp(-3/2) = \Pr(X_0 \le 1, X_1 \le 1)$, and even the marginal at step $2$ equals $\exp(-5/4) \neq \exp(-1)$.
   - *Formalized characterization*: Forward simulation converges geometrically in the burn-in length $m \to \infty$ to all finite-dimensional stationary joint distributions (`tendsto_burnin_forwardMaxArma_joint_cdf`, `Simulation.lean`).

6. **Table 1 Series 3 identifiability (`Sections/sim.tex` L11, Table 1)**
   - *Source statement*: The text states that the parameters in Table 1 are chosen to ensure identifiability except for Series 2 ($\alpha_2 = 0$). Series 3 is $\mathrm{Max\text{-}ARMA}(3, 3)$ with $\alpha = (0.85, 0.77, 0.7)$ and $\beta = (2, 1, 0.9)$ (with $\beta_0 = 1$).
   - *Counterexample*: `series3_beta_unidentifiable` (`SimulationExamples.lean`) proves that while $\beta_0 = 1$ and $\beta_1 = 2$ are identifiable, $\beta_2 = 1$ ($\le \beta_1 \alpha_1 = 1.7$) and $\beta_3 = 0.9$ ($\le \beta_1 \alpha_2 = 1.54$) are both unidentifiable.

7. **Parameter-space uniqueness claim for $\Theta_{p,q}$ (`Sections/inference.tex` L5, L20)**
   - *Source statement*: The text asserts that restricting parameters to $\Theta_{p,q}$ removes identifiability redundancy so that distinct parameter points do not produce identical sample paths for identical innovation realizations $\{Z_t\}$.
   - *Counterexamples*: Because $\Theta_{p,q}$ only imposes pairwise Remark 2 inequalities ($\alpha_i > \max_j \alpha_j \alpha_{i-j}$ at $i = p$ and $\beta_j \ge \alpha_j$), it neither guarantees identifiability of $\alpha_2, \dots, \alpha_{p-1}$ or $\beta_1, \dots, \beta_q$ nor prevents distinct parameter points in $\Theta_{p,q}$ from inducing identical impulse-response weights $\gamma_\tau$ and identical sample paths:
     - `counterexample_paramSpace_nonunique_ma` (`Parameterization.lean`): for $(p, q) = (2, 2)$, $\alpha = (0.8, 0.7)$ with $\beta_1 = (1, 0.9, 0.71)$ and $\beta_2 = (1, 0.9, 0.72)$ both lie in $\Theta_{2,2}$, yet yield identical $\gamma_\tau$, identical sample paths, identical $\theta$ and $\chi_\kappa$, and identical generalized moments objective `genMomentsObjective` in $\tilde{\Theta}_{2,2}$ (`genMomentsObjective_nonunique_in_tildeParamSpace`, `Estimation.lean`).
     - `counterexample_paramSpace_nonunique_ar` (`Parameterization.lean`): for $(p, q) = (3, 2)$, $(\alpha_1, \beta) = ((0.5, 0.3, 0.8), (1, 0.6, 0.9))$ and $(\alpha_2, \beta) = ((0.5, 0.25, 0.8), (1, 0.6, 0.9))$ both lie in $\Theta_{3,2}$, yet yield identical $\gamma_\tau$ and identical sample paths.

8. **Subscript typo in $\tilde{\Theta}_{p,q}$ (`Sections/inference.tex` L35, Eq. (5.3))**
   - *Source statement*: Equation (5.3) writes the upper-bound condition for $\delta_p$ as $0 < \delta_p < \Delta_i$ rather than $0 < \delta_p < \Delta_p$.
   - *Counterexample*: In `Parameterization.lean` (`counterexample_tildeParamSpace_subscript_typo`), taking $(p, q) = (2, 0)$ with $\delta = (0.8, 0.9)$ satisfies $0 \le \delta_1 < \Delta_1 = 1$, literal $0 < \delta_2 < \Delta_1 = 1$, and `IsMaxArmaCoeffs` on $(\alpha(\delta), \beta(\delta, \epsilon))$, yet $\delta_2 \ge \Delta_2 = 0.36$, $(\delta, \epsilon) \notin \tilde{\Theta}_{2,0}$, and $\alpha_2 = 1.54 \ge 1$ violates stationarity.
   - *Formalized repair*: `InTildeParamSpace` (`Parameterization.lean`) uses the intended upper bound `deltaUpperBound δ ⟨p - 1, _⟩` ($\Delta_p$), yielding the exact bijection `maxArmaParamEquiv : Θ_{p,q} ≃ Θ̃_{p,q}`.

9. **River Thames $\mathrm{Max\text{-}ARMA}(3, 3)$ parameter identifiability (`Sections/illustration.tex` L29)**
   - *Source statement*: For the fitted River Thames model with $\hat{\alpha} = (0.69, 0.78, 0.54)$ and $\hat{\beta} = (3.15, 2.16, 0.99)$ ($\beta_0 = 1$), the text states that all $\beta_j$ are identifiable because $\beta_j > \alpha_j$.
   - *Counterexample*: `thames_three_three_identifiability` (`Parameterization.lean`) proves that while $\alpha_1, \alpha_2, \alpha_3, \beta_0, \beta_1$ are identifiable, $\beta_2 = 2.16 \le \beta_1 \alpha_1 = 2.1735$ and $\beta_3 = 0.99 \le \beta_1 \alpha_2 = 2.457$ are both unidentifiable; setting $\beta_2 = \beta_3 = 0$ leaves all $\gamma_\tau$ and every causal sample path unchanged.

10. **Discontinuity of the combined marginal CDF $\hat{F}_Y$ at an in-sample threshold (`Sections/inference.tex` L98, L109–112)**
    - *Source statement*: The marginal threshold $u_M$ is chosen within the sample of observed $\{Y_t\}$ values (`L98`), $\hat{d} = n_u / n$ counts strict exceedances $y_j > u_M$ (`L109`), $\hat{F}_Y(y)$ is estimated by the empirical CDF for $y < u_M$ (`L111`), and the two pieces of $\hat{F}_Y$ are claimed to be continuous at $u_M$ (`L112`).
    - *Counterexample*: Because the right-continuous empirical CDF jumps at every sample value $y_j = u_M$, any in-sample threshold $u_M \in \mathrm{range}(y)$ satisfies $\hat{F}_Y(t) \le \hat{F}_Y(u_M) - 1/n$ for all $t < u_M$, creating a jump discontinuity at $u_M$ (`not_continuousAt_combinedMarginalCdf_of_mem_range` and concrete 2-point witness `counterexample_combinedMarginalCdf_discontinuous`, `Estimation.lean`).
    - *Formalized repair*: `combinedMarginalCdf` is continuous at $u_M$ whenever $u_M \notin \mathrm{range}(y)$ (`continuousAt_combinedMarginalCdf_of_notMem_range`, `Estimation.lean`).

11. **Pareto quantile back-transform domain (`Sections/inference.tex` L115)**
    - *Source statement*: Inverting the upper-tail model $\Pr(Y_t > y) = d (u_M / y)^c$ ($y \ge u_M$) is stated to define $\hat{F}_Y^{-1}(v)$ for $d \le v < 1$ (with linear interpolation on $0 < v < d$).
    - *Counterexample*: Whenever $0 < d < 1/2$ (including the Thames $0.98$-quantile fit $\hat{d} = 0.02$), we have $d < 1 - d$ and the Pareto back-transform $u_M (d / (1 - v))^{1/c}$ at $v = d$ evaluates strictly below $u_M$ (`paretoTailQuantile_at_exceedProp_lt`, `thames_marginal_estimates_and_quantile_erratum`, `Estimation.lean`), outside the Pareto tail support $[u_M, \infty)$.
    - *Formalized repair*: The Pareto quantile `paretoTailQuantile uM c d v` maps $[1 - d, 1)$ onto $[u_M, \infty)$ and inverts Eq. (5.6) on $v \in [1 - d, 1)$ (`paretoTailQuantile_ge_threshold`, `one_sub_tail_paretoTailQuantile`, `paretoTailQuantile_one_sub_tail`, `Estimation.lean`).

12. **Positivity of $\chi_\tau$ at all lags (`Sections/discuss.tex` L1–2)**
    - *Source statement*: The Discussion states that every stationary $\mathrm{Max\text{-}ARMA}(p, q)$ process is asymptotically dependent at all lags, i.e., $\chi_\tau > 0$ for all $\tau \ge 1$.
    - *Counterexample*: In `ExtremalDependence.lean` (`chiParam_two_zero_odd_eq_zero`, `counterexample_discuss_all_lags_chi_pos`), stationary $\mathrm{Max\text{-}ARMA}(2, 0)$ with $\alpha = (0, 1/2)$ and $\beta = (1)$ has $\chi_\kappa = 0$ for every odd lag $\kappa$ (and in particular $\lim_{u \to \infty} \Pr(X_1 > u, X_0 > u) / \Pr(X_0 > u) = 0$).
    - *Formalized repair*: $\chi_\kappa > 0$ holds for all $\kappa \in \mathbb{Z}$ under the condition $\alpha_1 > 0$ (`chiParam_pos_of_alpha_fst_pos`, `ExtremalDependence.lean`).

## Source & Attribution

- **Title**: *Extremal properties of max-autoregressive moving average processes for modelling extreme river flows*
- **Author(s)**: Eleanor D'Arcy, Jonathan A Tawn
- **Copyright**: Copyright © 2024 Eleanor D'Arcy, Jonathan A Tawn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16590 (`arXiv:2403.16590v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, propositions, remarks, proofs, simulation convergence theorems, Table 1 evaluations, Davis–Resnick estimation asymptotics, generalized moments estimation properties, Pareto tail MLE optimality, combined marginal CDF analysis, and probability integral transform theorems in `Papers/arxiv-2403.16590/` compile with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture assumptions.

Data-dependent plots and empirical optimization outputs on the observed River Thames hydrological time series (`Sections/illustration.tex`, Figures 1 and 3–6), Monte Carlo simulation draws (`10^6` samples in Table 1 parentheses and Figure 2), and speculative future-work models in the Discussion (`pMax-ARMA` and $L_r$-norm extensions) are empirical analyses and open research directions rather than mathematical theorems; the formal mathematical statements associated with those sections (Thames balanced moment weight $\omega$, $(2,0)$ lag schedule, River Thames $\mathrm{Max\text{-}ARMA}(3,3)$ coefficients and identifiability, Thames Pareto threshold/shape/quantile analysis, Table 1 theoretical formulas, and the Discussion asymptotic-dependence claim counterexample) are formally verified.

## Module Map

Root module: `Papers/arxiv-2403.16590.lean` (`Papers.arxiv_2403_16590`).

1. **`Defs.lean`** (`Sections/definition.tex`, `Sections/marginal.tex`): coefficient predicates (`IsMaxArmaCoeffs`, `IsStationaryMaxArmaCoeffs`), `arLowerBound`, causal weight sequences `gammaSeq` ($\gamma_\tau$) with DP recurrence and geometric tail decay, scale parameter `gammaParam` ($\gamma(\sigma)$), stationarity processes `IsTwoSidedStationary` and `IsMaxArmaProcess`.
2. **`Stationarity.lean`** (`Sections/marginal.tex`): causal series `causalMaxArma`, Borel–Cantelli almost-sure convergence, finite-dimensional joint CDF formula via `TauCeti.Probability.blockLaw` and `measure_setOf_max_le_indep`, and Fréchet marginal law (`Remark 1` forward direction).
3. **`CausalStationarity.lean`** (`Sections/definition.tex`, `Sections/marginal.tex`): recursion satisfaction, future innovation independence (`indepFun_causalMaxArma_of_lt`), two-sided stationarity, and existence of stationary `Max-ARMA(p, q)` processes on canonical `Measure.infinitePi`.
4. **`StationarityUniqueness.lean`** (`Sections/marginal.tex`): necessity of $\alpha_i < 1$, almost-sure uniqueness of stationary causal solutions, `Remark 1` equivalence (`remark1_stationary_frechet_iff`), and `Max-ARMA(1, 0)` specialization ($\gamma = 1 - \alpha_1$).
5. **`Identifiability.lean`** (`Sections/marginal.tex`, `Sections/proofs.tex`): pathwise AR/MA identifiability (`IsArCoeffIdentifiable`, `IsMaCoeffIdentifiable`), `Remark 2` counterexamples, `Proposition 1` for pure AR ($q = 0$) plus its $q \ge 1$ counterexample, and `Remarks 3` & `4`.
6. **`ExtremalIndex.lean`** (`Sections/extremal_index.tex`, `Sections/proofs.tex`): `Proposition 2` connecting to `ProbabilityTheory.HasExtremalIndex` ($\theta = \gamma \max_j \beta_j$), O'Brien's conditional limit under $p_n = o(u_n)$ plus its $p_n = \mathcal{O}(n)$ counterexample, finite-$n$ proof-formula counterexample, and `Max-ARMA(1, 0)` specialization ($\theta = 1 - \alpha_1$).
7. **`ExtremalDependence.lean`** (`Sections/chi.tex`, `Sections/proofs.tex`, `Sections/discuss.tex`): `Proposition 3` ($\chi_\kappa = \gamma \sum_{\delta=0}^\infty \min\{\gamma_\delta, \gamma_{\delta+\kappa}\}$), extremogram specialization, geometric tail decay $\chi_\kappa \to 0$, `Remarks 5` & `6`, `Max-ARMA(1, 0)` ($\chi_\kappa = \alpha_1^\kappa$), and the Discussion $\chi_1 = 0$ counterexample.
8. **`Simulation.lean`** (`Sections/sim.tex`): truncated $\gamma$ approximation convergence (`approxGammaParam`), exact `Max-ARMA(1, 0)` forward simulation (`forwardMaxArmaOneZero`), general `Max-ARMA(p, q)` forward simulation (`forwardMaxArma`) with geometric burn-in convergence, and the $m \ge q - \min\{p,q\}$ burn-in counterexample.
9. **`SimulationExamples.lean`** (`Sections/sim.tex`, Table 1): exact rational evaluations and two-decimal-place bounds for $\gamma, \theta, \chi_1, \chi_2, \chi_3$ across Table 1 Series 1–4, stationary process existence witnesses, and Series 3 $\beta_2, \beta_3$ non-identifiability.
10. **`Parameterization.lean`** (`Sections/inference.tex` §5.1, `Sections/illustration.tex`): $\Theta_{p,q}$ (`InMaxArmaParamSpace`), orthogonal reparameterization $\tilde{\Theta}_{p,q}$ (`InTildeParamSpace`), explicit bijection `maxArmaParamEquiv`, zero-redundancy lemmas, non-uniqueness counterexamples in $\Theta_{p,q}$, and the River Thames `(3, 3)` identifiability verification.
11. **`DavisResnick.lean`** (`Sections/inference.tex` §5.2): super-efficient Davis–Resnick ratio estimator (`davisResnickEst`), lower-bound property, positive finite-sample exact-recovery probability, geometric decay of $\Pr(\hat{\alpha}_i \neq \alpha_i)$, and convergence $\Pr(\hat{\alpha}_i = \alpha_i) \to 1$.
12. **`Estimation.lean`** (`Sections/inference.tex` §§5.2–5.3, `Sections/illustration.tex`): empirical $\hat{\theta}(u)$, $\hat{\chi}_\kappa(u)$, equispaced lag schedule `momentLagSchedule`, generalized moments objective `genMomentsObjective`, non-uniqueness in $\tilde{\Theta}_{p,q}$, Thames weights and `(2, 0)` lags, Pareto upper-tail MLE optimality connected to `ProbabilityTheory.hillEstimator` and `paretoMeasure`, combined marginal CDF `combinedMarginalCdf` with continuity and discontinuity counterexample, Fréchet/Gumbel probability integral transform `frechetPit`, and Pareto quantile back-transform `paretoTailQuantile` with domain counterexample.

## Upstream Canonical Carriers

Key shared carriers reused from `Mathlib`, `TauCeti`, and `PaperLib`:
- `ProbabilityTheory.frechetScaleMeasure`, `ProbabilityTheory.frechetMeasure`
- `ProbabilityTheory.HasExtremalIndex`, `ProbabilityTheory.IsStationaryProcess`
- `ProbabilityTheory.paretoMeasure`, `ProbabilityTheory.paretoPDFReal`, `ProbabilityTheory.hillEstimator`
- `ProbabilityTheory.empiricalCdfOfFintype`
- `MeasureTheory.Measure.infinitePi`, `TauCeti.Probability.blockLaw`, `TauCeti.Probability.iIndepFun_eval_infinitePi`, `TauCeti.Probability.measure_setOf_max_le_indep`
- `TauCeti.Probability.cdf_paretoMeasure_eq`, `TauCeti.Probability.quantile_paretoMeasure`, `TauCeti.Probability.uniformMeasure`, `TauCeti.Probability.gumbelMeasure`, `TauCeti.orderStatistic`
