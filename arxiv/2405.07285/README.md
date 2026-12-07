# Lean 4 Formalization of `arXiv:2405.07285v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ganbileg Bat-Ochir, Khongorzul Dorjgotov, and Uuganbayar Zunderiya, *Solutions of time fractional anomalous diffusion equations with coefficients depending on both time and space variables* (`arXiv:2405.07285v1`).

All definitions, theorems, and counterexamples in `Papers.arxiv_2405_07285` (together with the reusable Fox $H$-function and generalized Wright library modules in `PaperLib.Analysis.SpecialFunctions.FoxH.*`) are proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Solutions of time fractional anomalous diffusion equations with coefficients depending on both time and space variables*
- **Author(s)**: Ganbileg Bat-Ochir, Khongorzul Dorjgotov, Uuganbayar Zunderiya
- **Copyright**: Copyright © 2024 Ganbileg Bat-Ochir, Khongorzul Dorjgotov, Uuganbayar Zunderiya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07285 (`arXiv:2405.07285v1` / `arXiv:2405.07285v1`); DOI: https://doi.org/10.1007/s13540-026-00565-y; Springer Mathematics Journals (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Repaired Statement Discrepancies

The formalization covers every compiled definition, special-function identity, preparation lemma, Euler–Cauchy ODE proposition, similarity reduction, main PDE theorem, and exponential corollary in `main.tex` (`arXiv:2405.07285v1`):

- **Standing mathematical assumptions**: $A > 0$, $B, C \in \mathbb{R}$, $m \in \mathbb{N}$, $a \in \mathbb{R}$, and $(x, t) \in (0, \infty)^2$, using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.riemannLiouvilleDerivOrder`, `MeasureTheory.riemannLiouvilleDeriv`, `Complex.foxHAuto`, `Complex.foxWright`, `Real.foxWright`, `Complex.mittagLeffler`, `Real.mittagLeffler`, `Complex.wright`, `Real.wright`, `Polynomial.eulerCauchyCharPoly`).
- **Complex and real discriminant branches**: In `(9)` and the $\alpha = 1$ Corollary, when $(1 - B/A)^2 - 4C/A < 0$, the characteristic roots $s_{1,2}$ and the exponent choice in `main.tex:167` form complex conjugate pairs; our complex definitions (`charSqrtDiscriminant`, `charRootPair`, `anomalousFoxHSol`, `anomalousWrightSol`, `anomalousExpSol`) and real-part PDE theorems (`re_anomalousFoxHSol_solves_real_pde`, `re_anomalousWrightSol_solves_real_pde`, `re_anomalousExpSol_solves_classical_pde`, `re_anomalousExpSol_solves_rl_pde`) hold for all $\Delta \in \mathbb{R}$, while real-radical expressions (`realAnomalousWrightSol`, `realAnomalousExpSol`) carry `0 ≤ charDiscriminant A B C`.
- **Repaired source discrepancies**: Several local discrepancies in the compiled preprint—concerning negative scaling weights in `(3)` and the index condition in Lemma 1, the $k = 0$ term in `(8)`, the printed $d = 2$ expression in Theorem 1(3), the terminal mode $k = \lfloor \alpha \rfloor_+ + 1$ at integer $\alpha \in \mathbb{N}$, upper Gamma pole avoidance in Lemma 1(2) and Proposition 1(2), and algebraic/prefactor typos in Proposition 1 and `(18)`—are repaired with sharp hypotheses and verified counterexamples under standard Lean axioms. See `README.md#formalization-notes`.

## Repository Architecture

### Reusable `PaperLib` Special-Function Modules

Paper-independent analytic machinery supporting the formalization lives in:

- `PaperLib/Analysis/SpecialFunctions/FoxH/Contour.lean`: Mellin–Barnes pole-separation strip `Real.foxHStrip`, angular index `Real.foxHOmega`, canonical abscissa `Real.foxHAbscissa`, vertical Stirling decay, contour independence, and `Complex.foxHAuto`.
- `PaperLib/Analysis/SpecialFunctions/FoxH/GaussEuler.lean`: Bohr–Mollerup / Stirling proof of Gauss's Gamma multiplication formula over $\mathbb{R}$ and $\mathbb{C}$, shifted Gamma step-product identities, Riemann–Liouville positive-dilation scaling, and Euler–Cauchy polynomial factorization (`Polynomial.eulerCauchyCharPoly`, `Complex.realEulerLinearChain`, `Real.eulerLinearChain`).
- `PaperLib/Analysis/SpecialFunctions/FoxH/Identities.lean`: reciprocal duality, power scaling, power shifts, Gauss order reduction, $H_{0,1}^{1,0}$ closed form, and conjugate-permutation realness.
- `PaperLib/Analysis/SpecialFunctions/FoxH/Operators.lean`: $C^\infty$ smoothness, Euler shift identities, and Riemann–Liouville fractional derivatives of $H_{p,q}^{m,0}[c z^{-\alpha_p}]$.
- `PaperLib/Analysis/SpecialFunctions/FoxH/WrightSeries.lean`: `Real.foxWright`, critical-disk ($\Delta = -1$) holomorphy, $\Delta = -2$ divergence sharpness, and reductions to `mittagLeffler` and `wright`.
- `PaperLib/Analysis/SpecialFunctions/FoxH/WrightOperators.lean`: smoothness, Euler operator shifts, and Riemann–Liouville fractional derivatives of power-weighted generalized Wright series.

### Paper Modules (`Papers.arxiv_2405_07285`)

- `Papers/arxiv_2405_07285.lean`: root export module importing all paper submodules.
- `Papers/arxiv_2405_07285/Defs.lean`: spatial/Euler–Cauchy operators, Fox $H$, generalized Wright, degenerate $d = 2$, and exponential solution definitions, characteristic quantities, similarity variable, and real-to-complex coercion bridges.
- `Papers/arxiv_2405_07285/FoxHIdentities.lean`: Mellin–Barnes convergence/decay, Fox $H$ identities `(4)–(7)`, Lemma 2, and Lemma 3.
- `Papers/arxiv_2405_07285/WrightIdentities.lean`: generalized Wright convergence `(3)`, conjugate-permutation symmetry, Mittag-Leffler / Wright reductions `(8)`, and Lemma 1.
- `Papers/arxiv_2405_07285/WrightDivergence.lean`: counterexamples for negative scaling weights in `(3)` and the printed shift-sum condition in Lemma 1.
- `Papers/arxiv_2405_07285/EulerCauchyODE.lean`: Euler–Cauchy characteristic operator factorization `(12)` and Proposition 1 Part 1 ($0 < \alpha < n$).
- `Papers/arxiv_2405_07285/EulerCauchyWright.lean`: Proposition 1 Part 2 ($\alpha > n$).
- `Papers/arxiv_2405_07285/SimilarityReduction.lean`: similarity substitution `(17)–(18)`, quadratic factorization across all discriminant signs, and ansatz bridges.
- `Papers/arxiv_2405_07285/ExponentialReduction.lean`: $\alpha = 1, d \ne 2$ Gauss-multiplication reduction `(10)` and closed-form exponential Corollary.
- `Papers/arxiv_2405_07285/AnomalousDiffusion.lean`: Theorem 1 Parts 1–3 (complex, real-valuedness, and real PDE theorems) and joint non-vacuity witnesses.
- `Papers/arxiv_2405_07285/Counterexamples.lean`: genuine-carrier counterexamples for repaired discrepancies in Theorem 1, Proposition 1, and the Corollary.

## Source Correspondence

| Source item (`main.tex`) | Primary Lean declaration(s) in `Papers.arxiv_2405_07285` | Module |
| :--- | :--- | :--- |
| Eq. `(1)` `\label{appl}` (`44–48`) | `anomalousSpatialOp`, `realAnomalousSpatialOp` | `Defs.lean` |
| Eq. `(2)` `\label{int1}` (`58–76`) | `Complex.foxHAuto` (upstream), `foxH_vertical_integrable`, `foxH_contour_indep`, `foxH_zero_left_rapid_decay_and_tendsto_zero` | `FoxHIdentities.lean` |
| Eq. `(3)` `\label{ub3}` (`78–86`) | `foxWright_abs_summable`, `foxWright_entire`, `foxWright_abs_summable_of_delta_eq_neg_one`, `not_summable_foxWright_of_neg_weight_counterexample` | `WrightIdentities.lean`, `WrightDivergence.lean` |
| Eqs. `(4)–(7)` `\label{eq9}`–`\label{eq12}` (`88–118`) | `foxH_reciprocal_identity`, `foxH_power_scaling_identity`, `foxH_power_shift_identity`, `foxH_gauss_multiplication_identity_zero_left` | `FoxHIdentities.lean` |
| Eq. `(8)` `\label{eq13}` (`120–130`) | `mittagLeffler_eq_foxWright`, `real_mittagLeffler_eq_foxWright`, `foxWright_zero_one_eq_wright`, `foxWright_zero_one_eq_inv_Gamma_add_series`, `foxWright_zero_one_ne_pos_index_series_counterexample` | `WrightIdentities.lean` |
| Eq. `(9)` (`154–157`) | `charConstantK`, `charDiscriminant`, `charSqrtDiscriminant`, `charRootPlus`, `charRootMinus`, `charRootPair`, `realCharRootPair` | `Defs.lean` |
| **Theorem 1(1)** `\label{main}`, `\label{nem1}` (`135–141`) | `anomalousFoxHSol_solves_pde`, `anomalousFoxHSol_solves_pde_of_lt_one`, `im_anomalousFoxHSol_eq_zero`, `re_anomalousFoxHSol_solves_real_pde`, `theorem1_part1_nonvacuous_witness` | `AnomalousDiffusion.lean` |
| **Theorem 1(2)** `\label{main}` (`142–148`) | `anomalousWrightSol_solves_pde`, `anomalousWright_Icc_ceil_solves_pde`, `im_anomalousWrightSol_eq_zero`, `re_anomalousWrightSol_solves_real_pde`, `realAnomalousWrightSol_solves_real_pde`, `theorem1_part2_nonvacuous_witness` | `AnomalousDiffusion.lean` |
| **Theorem 1(3)** `\label{main}` (`149–153`) | `anomalousDegenerateSol_solves_pde`, `anomalousDegenerate_Icc_ceil_solves_pde`, `realAnomalousDegenerateSol_solves_real_pde`, `realAnomalousDegenerate_Icc_ceil_solves_real_pde`, `theorem1_part3_nonvacuous_witness` | `AnomalousDiffusion.lean`, `Counterexamples.lean` |
| Eq. `(10)` `\label{uuu1}` & **Corollary** (`160–182`) | `expChoiceA`, `foxH_alpha_one_expChoiceA_eq_foxH_zero_one`, `anomalousFoxHSol_alpha_one_eq_anomalousExpSol`, `anomalousExpSol_solves_classical_pde`, `realAnomalousExpSol_solves_classical_pde`, `realAnomalousExpSol_solves_rl_pde`, `corollary_exp_nonvacuous_witness` | `ExponentialReduction.lean`, `AnomalousDiffusion.lean` |
| **Lemma 1** `\label{le3}` (`186–214`) | `foxWright_rlDeriv_shift`, `real_foxWright_rlDeriv_shift`, `foxWright_euler_shift`, `real_foxWright_euler_shift`, `not_summable_foxWright_of_shift_delta_pos_counterexample` | `WrightIdentities.lean`, `WrightDivergence.lean` |
| **Lemma 2** `\label{le5}` (`215–241`) | `foxH_rlDeriv_rpow_neg`, `foxH_euler_shift_rpow_neg`, `foxH_euler_shift_rpow_neg_of_pos` | `FoxHIdentities.lean` |
| Eqs. `(11)–(12)` `\label{a1}`, `\label{char}` (`246–264`) | `eulerCauchyOp`, `realEulerCauchyOp`, `eulerCauchyOp_eq_realEulerLinearChain`, `realEulerCauchyOp_eq_eulerLinearChain` | `Defs.lean`, `EulerCauchyODE.lean` |
| **Lemma 3** `\label{lem1}`, `\label{lemeq}` (`266–277`) | `prod_Gamma_step_eq_inv_pow_mul_prod_rising`, `inv_Gamma_mul_prod_Gamma_step`, `real_inv_Gamma_mul_prod_Gamma_step` | `FoxHIdentities.lean` |
| **Proposition 1(1)** `\label{thm1}`, `\label{uuu2}` (`279–287, 296–343`) | `contDiffOn_eulerCauchyFoxHSol`, `eulerCauchyFoxHSol_solves_ode`, `eulerCauchyFoxHSol_solves_ode_of_lt_one`, `re_eulerCauchyFoxHSol_solves_ode`, `prop1_part1_alpha_add_n_typo_counterexample` | `EulerCauchyODE.lean`, `Counterexamples.lean` |
| **Proposition 1(2)** `\label{thm1}`, `\label{uuu3}` (`288–295, 344–382`) | `contDiffOn_eulerCauchyWrightSol`, `eulerCauchyWright_Icc_ceil_solves_ode`, `eulerCauchyWrightSol_solves_ode`, `re_eulerCauchyWrightSol_solves_real_ode`, `prop1_part2_spurious_b0_counterexample`, `prop1_part2_alpha_euler_chain_valid_and_pole_counterexample` | `EulerCauchyWright.lean`, `Counterexamples.lean` |
| Similarity ansatz `(17)–(18)` `\label{ansatz}`, `\label{a3}` (`385–419`) | `similarityVar`, `reducedCoeffs`, `eulerCauchyCharPoly_reducedCoeffs_eq`, `anomalousSpatialOp_ansatz`, `riemannLiouvilleDerivOrder_ansatz`, `ansatz_solves_anomalous_pde_of_reduced_ode`, `printed_charEq_AC_typo_counterexample` | `SimilarityReduction.lean` |

## Verification

All modules verify cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build PaperLib.Analysis.SpecialFunctions.FoxH.{Contour,GaussEuler,Identities,Operators,WrightSeries,WrightOperators}
lake exe runLinter --no-build PaperLib.Analysis.SpecialFunctions.FoxH.{Contour,GaussEuler,Identities,Operators,WrightSeries,WrightOperators}
lake exe module-system 'Papers.arxiv_2405_07285' PaperLib.Analysis.SpecialFunctions.FoxH.{Contour,GaussEuler,Identities,Operators,WrightSeries,WrightOperators}
lake exe axioms --module 'Papers.arxiv_2405_07285' --module PaperLib.Analysis.SpecialFunctions.FoxH.Contour --module PaperLib.Analysis.SpecialFunctions.FoxH.GaussEuler --module PaperLib.Analysis.SpecialFunctions.FoxH.Identities --module PaperLib.Analysis.SpecialFunctions.FoxH.Operators --module PaperLib.Analysis.SpecialFunctions.FoxH.WrightSeries --module PaperLib.Analysis.SpecialFunctions.FoxH.WrightOperators
```

## Formalization Notes

All entries below document discrepancies in `main.tex` (`arXiv:2405.07285v1`, DOI `10.1007/s13540-026-00565-y`) under the paper's standing assumptions, together with the repaired Lean 4 formulations and explicit counterexample theorems proved in `namespace Papers.arxiv_2405_07285` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Scaling Weights in Generalized Wright Series (`\label{ub3}`, `main.tex:85-86`)

- **Printed statement**: Equation `(3)` defines ${}_p\Psi_q$ for $\alpha_i, \beta_j \in \mathbb{R} \setminus \{0\}$ and states absolute convergence on $\mathbb{C}$ when $\Delta = \sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$.
- **Discrepancy**: When negative scaling weights $\alpha_i < 0$ are permitted, Gamma asymptotics invert so the series can diverge for all $z \ne 0$ even when all Gamma arguments avoid poles and both $\Delta > -1$ and $\sum_{j=1}^q B_j - \sum_{i=1}^p A_i > -1$ hold.
- **Counterexample (`WrightDivergence.lean`)**: `Papers.arxiv_2405_07285.not_summable_foxWright_of_neg_weight_counterexample` constructs a Liouville-type parameter `Papers.arxiv_2405_07285.negWeightTheta` $\theta \in (0, 1]$ with $\alpha_2 = -\theta < 0$, $\Delta = \theta > -1$, pole-free terms, and divergence of ${}_2\Psi_1$ at every $x \ne 0$.
- **Repair (`WrightIdentities.lean`)**: All convergence and operator theorems require positive scaling weights $\alpha_i > 0, \beta_j > 0$.

### 2. Starting Index of the Wright Reduction (`\label{eq13}`, `main.tex:126`)

- **Printed statement**: Equation `(8)` prints $\Psi(z; \alpha, \beta) = \sum_{k=1}^\infty \frac{1}{\Gamma(\alpha k + \beta)} \frac{z^k}{k!} = {}_0\Psi_1[z \mid -; (\beta, \alpha)]$.
- **Discrepancy**: The ${}_0\Psi_1$ sum starts at $k = 0$, so the $k \ge 1$ series omits the $k = 0$ constant term $\Gamma(\beta)^{-1}$.
- **Counterexample (`WrightIdentities.lean`)**: `Papers.arxiv_2405_07285.foxWright_zero_one_ne_pos_index_series_counterexample` proves at $\alpha = \beta = 1, z = 0$ that the $k \ge 1$ series equals $0$ whereas ${}_0\Psi_1[0 \mid -; (1, 1)] = 1$.
- **Repair (`WrightIdentities.lean`)**: `Papers.arxiv_2405_07285.foxWright_zero_one_eq_wright`, `Papers.arxiv_2405_07285.foxWright_zero_one_eq_inv_Gamma_add_series`, and `Papers.arxiv_2405_07285.foxWright_zero_one_eq_pos_index_series_of_inv_Gamma_eq_zero` record the exact identity with $\Gamma(\beta)^{-1}$ included and the vanishing criterion $\Gamma(\beta)^{-1} = 0$.

### 3. Theorem 1(3) Printed Formula for $d = 2$ (`\label{main}`, `main.tex:150-153` vs. `416-417`)

- **Printed statement**: The summary display in Theorem 1(3) (`main.tex:151-152`) prints ${}_{m+1}\Psi_1$ with argument $K t^{\alpha+m}$ and lower parameter $(\alpha - 1, \alpha + m)$.
- **Discrepancy**: As derived in `main.tex:416-417`, the ${}_{m+1}\Psi_1$ argument carries the factor $(\alpha + m)^m$ (i.e., $K(\alpha + m)^m t^{\alpha+m}$) and the lower parameter is $(1 + \alpha - k, \alpha + m)$.
- **Counterexamples (`Counterexamples.lean`)**:
  - `Papers.arxiv_2405_07285.degenerate_printed_missing_factor_counterexample` ($\alpha = 3/2, m = 1, k = 2$, isolating the missing $(\alpha + m)^m$ factor),
  - `Papers.arxiv_2405_07285.degenerate_printed_lower_param_counterexample` ($\alpha = 3/2, m = 0, k = 1$, isolating $(\alpha - 1, \alpha + m)$ vs. $(1 + \alpha - k, \alpha + m)$),
  - `Papers.arxiv_2405_07285.degenerate_printed_missing_factor_and_param_counterexample` ($\alpha = 3/2, m = 1, k = 1$, when both differ simultaneously).
- **Repair (`Defs.lean`, `AnomalousDiffusion.lean`)**: `Papers.arxiv_2405_07285.anomalousDegenerateMode` and `Papers.arxiv_2405_07285.anomalousDegenerateSol` follow `main.tex:416-417`, and `anomalousDegenerateSol_solves_pde` / `realAnomalousDegenerateSol_solves_real_pde` verify the $d = 2$ PDE.

### 4. Upper Summation Limit `[\alpha] + 1` at Integer Orders (`\label{main}`, `main.tex:144, 151, 290, 410, 416`)

- **Printed statement**: Theorem 1(2),(3) and Proposition 1(2) sum modes over $k = 1, \dots, [\alpha] + 1$ without excluding integer orders $\alpha \in \mathbb{N}$.
- **Discrepancy**: When $\alpha \in \mathbb{N}$, the top mode $k = [\alpha] + 1 = \alpha + 1$ carries $t^{\alpha - k} = t^{-1}$, which is not locally integrable near $0$ in the Riemann–Liouville integral and gives $B_1 = 1 + \alpha - k = 0$ outside Lemma 1(1) ($B_1 > 0$).
- **Counterexamples (`Counterexamples.lean`)**:
  - `Papers.arxiv_2405_07285.integer_order_upper_index_nonintegrable_counterexample` proves $\neg\,\mathrm{RiemannLiouvilleIntegrable}(1, 0, t \mapsto t^{-1}, 1)$ and $1 + \alpha - (\lfloor \alpha \rfloor_+ + 1) = 0$ at $\alpha = 1, 3$,
  - `Papers.arxiv_2405_07285.degenerate_integer_order_last_mode_fails_pde` ($d = 2, \alpha = 1, m = 1, k = 2$) and `Papers.arxiv_2405_07285.wright_integer_order_last_mode_fails_ode` ($\alpha = 3 > 2, m = 1, n = 2, k = 4$) additionally record the discrepancy of the $k = \alpha + 1$ formula itself.
- **Repair (`EulerCauchyWright.lean`, `AnomalousDiffusion.lean`)**: Arbitrary-order theorems sum over `Finset.Icc 1 ⌈α⌉₊` (valid for all $\alpha > n$ or $\alpha > 0$, including $\alpha \in \mathbb{N}$), while `⌊α⌋₊ + 1` theorems carry the explicit non-integrality hypothesis `¬ ∃ N : ℕ, α = N`.

### 5. Lemma 1 Convergence Condition (`\label{le3}`, `main.tex:186-187`)

- **Printed statement**: Lemma 1 states $\Delta = \sum_{j=1}^q B_j - \sum_{i=1}^p A_i > -1$.
- **Discrepancy**: Absolute convergence of ${}_p\Psi_q$ is governed by the scaling-weight index $\Delta = \sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ (`main.tex:86`), not the shift-parameter sum $\sum B_j - \sum A_i$.
- **Counterexample (`WrightDivergence.lean`)**: `Papers.arxiv_2405_07285.not_summable_foxWright_of_shift_delta_pos_counterexample` exhibits a ${}_2\Psi_1$ tuple with $\alpha_i, \beta_j > 0$, $B_0 = 5 > 0$, $A_0 = \alpha_0 = 1$, and $\sum B_j - \sum A_i = 3 > -1$, yet $\Delta = -2 < -1$ and the series diverges at every $x \ne 0$.
- **Repair (`WrightIdentities.lean`)**: `foxWright_rlDeriv_shift`, `real_foxWright_rlDeriv_shift`, `foxWright_euler_shift`, and `real_foxWright_euler_shift` require `-1 < foxWrightIndex A B`.

### 6. Upper Gamma Pole Avoidance in Lemma 1(2) and Proposition 1(2) (`main.tex:202-213, 345-350`)

- **Printed statement**: Lemma 1(2) and the Euler shift in Proposition 1(2) (`main.tex:345-350`) omit the condition that the shifted upper Gamma argument avoids nonpositive integers.
- **Discrepancy**: When $((\alpha - k) - s_l)/(\alpha + m) \in -\mathbb{N}_0$, the leading series coefficient on the LHS encounters a pole of $\Gamma$ (so the unshifted term is classically undefined, whereas the shifted RHS starts with $\Gamma(1) = 1$).
- **Counterexample (`Counterexamples.lean`)**: `Papers.arxiv_2405_07285.prop1_part2_alpha_euler_chain_valid_and_pole_counterexample` proves the $\alpha$-rescaled Euler shift away from upper Gamma poles, verifies the exact pole $((3 - 1) - 2)/(3 + 1) = 0$ at $\alpha = 3, m = 1, n = 1, s = ![2], k = 1$, and records the resulting discrepancy of the Euler-shift equality.
- **Repair (`EulerCauchyWright.lean`, `AnomalousDiffusion.lean`)**: Theorems in the $\alpha > n$ and $\alpha > 2$ generalized Wright regimes include the explicit pole-avoidance hypothesis `hs_pole`, jointly witnessed in `Papers.arxiv_2405_07285.theorem1_part2_nonvacuous_witness`.

### 7. Proposition 1(1) Proof Factor $(\alpha + n)^{m+n}$ (`main.tex:331, 336`)

- **Printed statement**: Lines `331` and `336` print $(\alpha + n)^{m+n}$ in front of $H_{1, m+n}^{m+n, 0}$.
- **Discrepancy**: The correct scaling prefactor is $(\alpha + m)^{m+n}$, which matches $(\alpha + n)^{m+n}$ only when $m = n$.
- **Counterexample (`Counterexamples.lean`)**: `Papers.arxiv_2405_07285.prop1_part1_alpha_add_n_typo_counterexample` ($\alpha = 1, m = 1, n = 2$).
- **Repair (`EulerCauchyODE.lean`)**: `Papers.arxiv_2405_07285.eulerCauchyFoxHSol_solves_ode` proves the exact identity with $(\alpha + m)^{m+n}$.

### 8. Proposition 1(2) Proof Prefactor `b_0` (`main.tex:366, 371, 375`)

- **Printed statement**: The left-hand side derivation in Proposition 1(2) introduces an undefined prefactor $b_0$ (`main.tex:366, 371, 375`).
- **Discrepancy**: The Riemann–Liouville shift yields exact prefactor $1$ (`b_0 = 1`), and any $b_0 \ne 1$ invalidates the equality; the duplicate $(1, 1)$ and $(2, 1)$ pairs at `main.tex:368-370` also cancel cleanly via `Complex.foxWright_cons_cancel`.
- **Counterexample (`Counterexamples.lean`)**: `Papers.arxiv_2405_07285.prop1_part2_spurious_b0_counterexample` ($\alpha = 5/2, m = 1, n = 2, s = ![0, 1], k = 1$).
- **Repair (`EulerCauchyWright.lean`)**: `Papers.arxiv_2405_07285.eulerCauchyWrightMode_solves_ode` establishes the exact prefactor $1$.

### 9. Reduced Characteristic Equation Constant Term (`main.tex:398`)

- **Printed statement**: Line `398` prints `+ Aa(a-1) + Ba + AC = 0` for the reduced characteristic equation of `(18)`.
- **Discrepancy**: Both `(18)` (`main.tex:393`) and the roots `(9)` (`main.tex:156`) have constant term $Aa(a-1) + Ba + C$, not $+AC$.
- **Counterexample (`SimilarityReduction.lean`)**: `Papers.arxiv_2405_07285.printed_charEq_AC_typo_counterexample` at $(A, B, C, a, d, \alpha, m) = (2, 1, 1, 0, 1, 1, 0)$ (where the root gives $1 \ne 0$ in the printed formula).
- **Repair (`Defs.lean`, `SimilarityReduction.lean`)**: `reducedCoeffs` and `eulerCauchyCharPoly_reducedCoeffs_eq` use `A * a ^ 2 - A * a + B * a + C`.
