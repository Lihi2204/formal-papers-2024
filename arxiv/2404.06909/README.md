# On Weighted Failure Rate, Its Means and Associated Quantile Version

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the reliability theory paper *On weighted failure rate, its means and associated quantile version* (`arXiv:2404.06909v1`, 2024-04-10) in `namespace Papers.arxiv_2404_06909`.

## Formalization Notes

The notes below record statement and example discrepancies encountered when formalizing the compiled LaTeX source (`main.tex`) of Subarna Bhattacharjee, S. M. Sunoj, and Sabana Anwar, *"On weighted failure rate, its means and associated quantile version"* (`arXiv:2404.06909v1`, `2024-04-10`). Only compiled source content (strictly prior to `\end{document}`, excluding `%`-comments and `\begin{comment}...\end{comment}` blocks) is considered. Every entry below is backed by a compiling Lean counterexample on genuine probability measures and functions satisfying the paper's standing assumptions, together with the corresponding amended theorem.

---

### 1. Proportionality Solution for Weighted Harmonic Mean Failure Rate (`main.tex:183`)

- **Source location**: Proposition 2.2(iii) (`\label{propo}`, `main.tex:183`), `arXiv:2404.06909v1` (`2024-04-10`).
- **Note**: For $H^w(x) = c h(x)$, the source prints
  $$h(x) = \left(\frac{1}{kc} \int_0^x w(u)\,du\right)^{1 - c},$$
  with the integration constant $k$ placed inside the $(1 - c)$-th power. When $c = 1$, $( \cdots )^{1 - c}$ collapses identically to $1$ for every $k \neq 0$, missing all constant hazard rates $h(x) = r \neq 1$.
- **Lean counterexample**: `weightedHFR_eq_mul_source_erratum_at_one` (`Characterizations.lean`) verifies that `expMeasure 2` with unit weight satisfies `weightedHFR (fun _ ↦ 1) (hazardRate (expMeasure 2)) x = 1 * hazardRate (expMeasure 2) x` for all `x > 0`, whereas the printed RHS evaluates to `1 ≠ 2 = hazardRate (expMeasure 2) 1` for every `k : ℝ`.
- **Amended formalization**: `weightedHFR_eq_mul_iff` (`Characterizations.lean`) proves that for every `c > 0`, `weightedHFR w h x = c * h x` on `(0, ∞)` if and only if $h(x) = k \left(\int_0^x w(u)\,du\right)^{1 - c}$ for some `k > 0`; `weightedHFR_eq_mul_iff_source_form` confirms equivalence with the printed form whenever $c \neq 1$.

---

### 2. Unrestricted Exponential-Weight Impossibility Claim Following Proposition 2.2 (`main.tex:188`)

- **Source location**: Discussion following Proposition 2.2 (`main.tex:188`), `arXiv:2404.06909v1` (`2024-04-10`).
- **Note**: Following the power-weight specialization $w(x) = x^n$, the text asserts without restriction on $n$ or the proportionality constant that *"if we choose $w(x) = e^{nx},$ then the resultant failure rate function is $h(x)$ does not correspond to a well defined probability distribution, underlying the fact that proportionality of weighted means and hazard rate do not hold good."* Solving Proposition 2.2(i) ($A^w(x) = a h(x)$, $a > 0$) gives $h(x) = k \bigl((e^{nx} - 1)/n\bigr)^{(1 - a)/a}$. When $n < 0$, $\int_0^x e^{nu}\,du \to (-n)^{-1} > 0$, so $h(x) \to k (-n)^{-(1-a)/a} > 0$ as $x \to \infty$ and $\int_0^\infty h(u)\,du = \infty$ for all $a, k > 0$; similarly, when $n > 0$ and $0 < a \le 1$, $h(x)$ is bounded below or exponentially growing so $\int_0^\infty h(u)\,du = \infty$. In both regimes $h$ satisfies Marshall–Olkin postulates (i)–(iii) and generates a genuine probability law. Failure occurs specifically when $n > 0$ and $a > 1$ (where $(1 - a)/a < 0$ makes $\int_0^\infty h(u)\,du < \infty$).
- **Lean witnesses** (`Characterizations.lean`):
  - `exp_weight_neg_prob_measure_afr_witness`: for $w(x) = e^{-x}$ ($n = -1$) and $h(x) = 1 - e^{-x}$ ($a = 1/2, k = 1$), `μ := weightedSurvivalMeasure (fun _ ↦ 1) h` satisfies `IsProbabilityMeasure μ`, `hazardRate μ x = h x`, and `weightedAFR w (hazardRate μ) x = (1 / 2) * hazardRate μ x` for all `x > 0`.
  - `exp_weight_pos_prob_measure_afr_witness`: for $w(x) = e^x$ ($n = 1$) and $h(x) = e^x - 1$ ($a = 1/2, k = 1$), `μ := weightedSurvivalMeasure (fun _ ↦ 1) h` satisfies `IsProbabilityMeasure μ`, `hazardRate μ x = h x`, and `weightedAFR w (hazardRate μ) x = (1 / 2) * hazardRate μ x` for all `x > 0`.
  - `not_tendsto_integral_exp_weight_pos_of_one_lt`: proves that for every `n > 0`, `a > 1`, and `k > 0`, `h u = k * ((exp (n * u) - 1) / n) ^ ((1 - a) / a)` has uniformly bounded integral on `[0, ∞)` and fails `IsProbabilityMeasure (weightedSurvivalMeasure (fun _ ↦ 1) h)`.

---

### 3. Inequality Directions and Weight Thresholds for Iterated Weighted Means (`main.tex:230, 232–233`)

- **Source location**: Theorem 2.1(i), (iii), and (iv) (`\label{inter}`, `main.tex:230, 232–233`), `arXiv:2404.06909v1` (`2024-04-10`).
- **Note**:
  1. **Part (i) (`main.tex:230`)**: With $h_k(x) = (w(x))^k h(x)$ ($n = k$ in the printed index), the inequality signs are swapped relative to the monotone/antitone hypotheses, and the RHS writes the reciprocal ratio $\int_0^x w(u)\,du / \int_0^x (w(u))^{k+1}\,du$ instead of $\int_0^x (w(u))^{k+1}\,du / \int_0^x w(u)\,du$.
  2. **Part (iii) (`main.tex:232`)**: The inequality directions are swapped: when $h$ and $w$ are monotonic in the same (resp. opposite) direction, $H^w_{h_k}(x) / H^w_h(x) \le (\ge) \int_0^x w(u)\,du / \int_0^x (w(u))^{1-k}\,du$, because replacing $h$ by $1/h$ reverses the direction of covariation with $w^k$.
  3. **Part (iv) (`main.tex:233`)**: The threshold condition on $w$ is reversed: $w \ge 1$ increases $A^w_{h_k}$ and $H^w_{h_k}$ above $A^w_h \ge A$ and $H^w_h \ge H$ (in the same-direction case), while $0 < w \le 1$ decreases them below $A$ and $H$ (in the opposite-direction case).
- **Lean counterexamples** (`Bounds.lean`):
  - `erratum_theorem2_1_i_same_direction`: `weightedSurvivalMeasure (fun _ ↦ 1) (fun t ↦ 1 + t)` with $w(u) = 10 + u$, $k = 1$, $x = 1$.
  - `erratum_theorem2_1_i_opposite_direction`: same measure with $w(u) = 1 - u/2$, $k = 1$, $x = 1$.
  - `erratum_theorem2_1_iii`: same measure with $w(u) = 1 + u$, $k = 2$, $x = 1$ (evaluating to $2 < 3 / (2 \ln 2)$).
  - `erratum_theorem2_1_iv_le_one` and `erratum_theorem2_1_iv_one_le`: `expMeasure 1` with $w = 1/2$ and $w = 2$ at $k = 1, x = 1$.
- **Repaired formalization** (`Bounds.lean`): `div_pow_le_weightedAFR_iteratedHazard_div_of_monovaryOn`, `weightedAFR_iteratedHazard_div_le_div_pow_of_antivaryOn`, `weightedHFR_iteratedHazard_div_le_of_monovaryOn`, `le_weightedHFR_iteratedHazard_div_of_antivaryOn`, `unweightedAFR_le_weightedAFR_iteratedHazard_of_monovaryOn`, `unweightedHFR_le_weightedHFR_iteratedHazard_of_monovaryOn`, `weightedAFR_iteratedHazard_le_unweightedAFR_of_antivaryOn`, and `weightedHFR_iteratedHazard_le_unweightedHFR_of_antivaryOn`.

---

### 4. Exponential-Weight Integrability, $A^w(x)$ Monotonicity, and Series-System Counterexample (`main.tex:273–312, 364–368`)

- **Source location**: Example 3.1 (`\label{impex}`, `main.tex:273–312`) and Counterexample 3.1 (`\label{impcou}`, `main.tex:364–368`), `arXiv:2404.06909v1` (`2024-04-10`).
- **Discrepancies**:
  1. **Defective weighted survival law (`main.tex:273–286, 366`)**: For $w(t) = e^{nt}$ ($n < 0$) and Weibull baseline hazard $h(t) = \alpha\beta t^{\beta-1}$ ($\alpha, \beta > 0$), the cumulative weighted hazard $\int_0^x e^{nt}\alpha\beta t^{\beta-1}\,dt \le \alpha\beta(-n)^{-\beta}\Gamma(\beta) < \infty$ for all $x \ge 0$. This violates Marshall–Olkin postulate (iii) ($\int_0^\infty w(u)h(u)\,du = \infty$, `main.tex:111`), so $X_1^w$ is defective (total mass strictly less than $1$). Note also the minor sign slip in `main.tex:292`, which prints $x \ge (\beta - 1)/n$ instead of $(\beta - 1)/m$ ($m = -n > 0$).
  2. **Monotonicity and nonexistence of a change point for $A^w(x)$ when $\beta > 1$ (`main.tex:299, 312`)**: For $w(t) = e^{nt}$ ($n < 0$), $h(t) = \alpha\beta t^{\beta-1}$ ($\alpha > 0$), line 299 claims that *"for $\beta > 1,$ $A^w(x)$ is upside-[down] bathtub"* and line 312 claims that the change point of $A^w(x)$ solves $\gamma(\beta, -nx) + P(x) = 0$ where $P(x) = (e^{nx} - 1)(-nx)^{\beta - 1}$. In fact, for all $\beta > 1$ and $y = -nx > 0$, $\gamma(\beta, y) + (e^{-y} - 1)y^{\beta - 1} = \int_0^y (t^{\beta - 1} - y^{\beta - 1}) e^{-t}\,dt < 0$, and $(A^w)'(x) > 0$ for all $x > 0$: $A^w(x)$ is strictly increasing on $(0, \infty)$ with no change point (while for $0 < \beta < 1$, $\gamma(\beta, y) + (e^{-y} - 1)y^{\beta - 1} > 0$ and $A^w(x)$ is strictly decreasing on $(0, \infty)$).
  3. **Monotonicity of component 2 (`main.tex:367–368`)**: With $w_2(t) = 1 - e^{nt}$ ($n < 0$) and $h_2(t) = a b t^{b-1}$ ($a > 0, b > 1$), the product $h_2^{w_2}(t) = a b t^{b-1}(1 - e^{-mt})$ is a product of two positive strictly increasing functions on $(0, \infty)$, so it is strictly increasing (`IsIFR`) rather than upside-down bathtub shaped.
  4. **Underspecified parameters (`main.tex:366–368`)**: The claim allows arbitrary $\alpha, a > 0$ and $\beta, b > 1$, under which equal parameters (e.g. $\alpha = a = 1$, $\beta = b = 2$) yield series hazard $h(t) = 2t$, which lies in both `IsIFR` and `IsIFRA`.
  5. **Weight conflation and series-closure claim (`main.tex:364–368`)**: The text conflates baseline `IsIwAFR w_i` (with distinct component weights $w_1 \neq w_2$) with `IsIFRA` / unit-weight `IsIwAFR (fun _ ↦ 1)` on the weighted lifetimes $X_1^{w_1}$ and $X_2^{w_2}$, and further argues that non-monotonicity of $h$ transmits to $A$ via Theorem 3.1 (`main.tex:255`, which only establishes forward monotonicity preservation). In fact, for a common weight $w$, `IsIwAFR w` is closed under finite independent series minima (paralleling `ProbabilityTheory.isIFRA_min_indep`); conversely, with the distinct weights $w_1 \neq w_2$ of Counterexample 3.1, the first weighted component `counterexampleComp1` already fails both `IsIFRA` and `IsIwAFR (fun _ ↦ 1)`.
- **Lean counterexamples** (`AgingClasses.lean`, `SeriesCounterexample.lean`):
  - `not_tendsto_integral_exp_mul_weibullHazard` (`AgingClasses.lean`) and `not_isProbabilityMeasure_weightedSurvivalMeasure_raw1` (`SeriesCounterexample.lean`: total mass at most `ENNReal.ofReal (1 - Real.exp (-200)) < 1`).
  - `lowerIncompleteGamma_add_exp_sub_one_mul_lt_zero`, `strictMonoOn_weightedAFR_exp_weibull_of_one_lt`, and `erratum_weightedAFR_exp_weibull_one_lt_no_change_point` (`AgingClasses.lean`: strict positivity of `deriv (weightedAFR ...)` and strict monotonicity of $A^w$ on $(0, \infty)$ for all $n < 0, \alpha > 0, \beta > 1$, together with `zero_lt_lowerIncompleteGamma_add_exp_sub_one_mul` and `strictAntiOn_weightedAFR_exp_weibull_of_lt_one` for $0 < \beta < 1$).
  - `strictMonoOn_weightedFailureRate_comp2_erratum` (`SeriesCounterexample.lean`: strict monotonicity for all $a > 0$, $b > 1$, $m > 0$).
  - `isIFR_and_isIFRA_series_of_equal_params_erratum` (`SeriesCounterexample.lean`: equal parameters $\alpha = a = 1, \beta = b = 2$).
  - `isIwAFR_min_indep` (`AgingClasses.lean`), `not_isIFRA_counterexampleComp1`, and `not_isIwAFR_one_counterexampleComp1` (`SeriesCounterexample.lean`).
- **Repaired formalization** (`AgingClasses.lean`, `SeriesCounterexample.lean`): Common-weight closure is established unconditionally in `isIwAFR_min_indep` and `isDwAFR_min_indep` (`AgingClasses.lean`). For the two-weight construction (`SeriesCounterexample.lean`), perturbing $w_1(t) = e^{-t} + 1/1000$ with $h_1(t) = 200t$, $w_2(t) = 1 - e^{-t}$, $h_2(t) = 2t$ yields genuine probability laws `counterexampleComp1` and `counterexampleComp2` (`isProbabilityMeasure_counterexampleComp1`, `isProbabilityMeasure_counterexampleComp2`) whose baseline Weibull laws satisfy `IsIwAFR` for distinct weights $w_1 \neq w_2$, where `counterexampleComp1` already fails `IsIFRA` and `IsIwAFR 1`, and whose independent series minimum `counterexampleSeriesMeasure` fails both `IsIFRA` and `IsIwAFR 1` (`not_isIFRA_counterexampleSeriesMeasure`, `not_isIwAFR_one_counterexampleSeriesMeasure`). Additionally, `counterexampleRawSeriesMeasure` proves that the unperturbed hazard sum `200 * t * exp (-t) + 2 * t * (1 - exp (-t))` is not `IsIFRA`.

---

### 5. Sign discrepancy in Weighted Star-Shaped Definition (`main.tex:327`)

- **Source location**: Definition 3.2 (`main.tex:327`), `arXiv:2404.06909v1` (`2024-04-10`).
- **Note**: Definition 3.2 writes that $g$ is weighted star-shaped if $-\left(\int_0^x w(u)\,du\right)^{-1} g(x)$ is increasing in $x > 0$, whereas the stated equivalent inequality $g(\alpha x) \le \left(\int_0^{\alpha x} w(u)\,du / \int_0^x w(u)\,du\right) g(x)$ ($\alpha \in [0, 1]$) requires $+\left(\int_0^x w(u)\,du\right)^{-1} g(x)$ to be increasing.
- **Lean counterexample**: `weightedStarShaped_sq_witness` (`AgingClasses.lean`) shows that for $w = 1$ and $g(x) = x^2$, the ray inequality holds for all $\alpha \in [0, 1]$ and $x > 0$, while $x \mapsto (-1 / \int_0^x 1) \cdot x^2 = -x$ is not monotone on $(0, \infty)$.
- **Amended formalization**: `IsWeightedStarShaped` / `IsWeightedAntiStarShaped` (`AgingClasses.lean`) omit the spurious minus sign and match the ray-inequality characterizations (`isWeightedStarShaped_iff_forall_mul_le`, `isIwAFR_tfae`, `isIwGFR_tfae`).

---

### 6. Missing $Q(0^+) = 0$ Boundary Condition in Section 4 Monotonicity Transmission and Theorem 4.2 (`main.tex:447, 478`)

- **Source location**: Section 4 (`main.tex:447`) and Theorem 4.2 (`main.tex:478`), `arXiv:2404.06909v1` (`2024-04-10`).
- **Note**:
  1. **Monotonicity transmission (`main.tex:447`)**: Transmission of monotonicity/antitonicity from $h_q$ to $QA, QG, QH$ requires $Q(0^+) = 0$ so that $Q(u) = \int_0^u q(p)\,dp$ holds without an additive offset $Q(0^+) > 0$.
  2. **Exponential characterization (`main.tex:478`)**: Constant quantile means $QA(u) = c$, $QG(u) = c$, or $QH(u) = c$ fail to distinguish an exponential law from a shifted exponential unless $Q(0^+) = 0$ (and for $QA$, the $u$-dependent numerator $-\ln(1 - u)$ prevents any constant $Q(0) > 0$ solution anyway). Note also that `main.tex:478` refers to $c > 0$ as the "shape parameter", which is the exponential rate parameter.
- **Lean counterexamples**:
  - `paretoMeasure_one_one_quantileAFR_not_antitoneOn` (`QuantileMeans.lean`): for `paretoMeasure 1 1` ($Q(0^+) = 1 > 0$), $h_q(u) = 1 - u$ is strictly decreasing on $(0, 1)$, yet `quantileAFR (paretoMeasure 1 1).quantile` strictly increases from `1 / 10` to `1 / 2`.
  - `shifted_expMeasure_quantileGFR_eq_one_ne` (`QuantileModels.lean`): `(expMeasure 1).map (fun x ↦ 1 + x)` ($Q(0^+) = 1$) satisfies `quantileGFR μ.quantile (fun u ↦ (1 - u)⁻¹) u = 1` for all $u \in (0, 1)$, yet does not equal `expMeasure 1`.
- **Amended formalization**: `monotoneOn_quantile{AFR,GFR,HFR}_of_monotoneOn`, `antitoneOn_quantile{AFR,GFR,HFR}_of_antitoneOn` (`QuantileMeans.lean`), and `tfae_expMeasure_of_quantileMeans` (`QuantileModels.lean`) state $Q(0^+) = 0$ explicitly.

---

### 7. Quantile Proportionality Characterizations (`main.tex:457–459`)

- **Source location**: Proposition 4.1(i)–(iii) (`\label{propo1}`, `main.tex:457–459`), `arXiv:2404.06909v1` (`2024-04-10`).
- **Discrepancies**:
  1. **Spurious constant $A$ (`main.tex:457–459`)**: The printed solutions include an arbitrary constant $A$ inside $\ln(A/(1 - u))$. Because $QA(u) = -\ln(1 - u)/Q(u)$ and the boundary condition $Q(0^+) = 0$ fixes the integration constant, $A = 1$ is forced.
  2. **Missing upper bound $b < e$ in (ii) (`main.tex:458`)**: The exponent $1/\ln(e/b)$ requires $0 < b < e$ for $Q(0^+) = 0$ and positivity of $1 - \ln b$.
  3. **Copy-pasted formula and missing bound $c < 2$ in (iii) (`main.tex:459`)**: Part (iii) prints the formula of part (ii) (with $\ln(e/b)$ instead of $2 - c$), and omits the integrability / positivity condition $0 < c < 2$.
- **Lean counterexamples** (`QuantileMeans.lean`):
  - `prop41_i_erratum_A_gt_one`: taking $A = e, a = 1, k = 1$ gives the quantile function $1 - \ln(1 - u)$ of `(expMeasure 1).map (1 + ·)`, which fails `QA(1/2) = 1 * h_q(1/2)`.
  - `not_exists_quantileGFR_eq_mul_of_exp_le`: proves that among continuous quantile functions satisfying $Q(0) = 0$ with $Q' = q > 0$ on $(0, 1)$, no admissible $(Q, q)$ satisfies `quantileGFR Q q u = b * hazardQuantileFun q u` on `(0, 1)` when `Real.exp 1 ≤ b`.
  - `prop41_iii_erratum_copy_paste` and `not_exists_quantileHFR_eq_mul_of_two_le`: taking $b = 2, k = 1, A = 1$ yields a genuine Weibull law (`β = Real.log (Real.exp 1 / 2)`) that fails `QH(u) = 1 * h_q(u)` everywhere on `(0, 1)`, and among regular quantile pairs with $Q(0) = 0$, no admissible $(Q, q)$ satisfies `quantileHFR Q q u = c * hazardQuantileFun q u` when `2 ≤ c`.
- **Repaired formalization** (`QuantileMeans.lean`): `prop41_i`, `prop41_ii` (requiring `b < Real.exp 1`), and `prop41_iii` (requiring `c < 2` with `Q u = ((2 - c) / k) ^ (1 / (2 - c)) * (-Real.log (1 - u)) ^ (1 / (2 - c))`), verified on `weibullMeasure` via `weibullMeasure_satisfies_prop41_hyps`.

---

### 8. Omitted Logarithm in Transformed Quantile Geometric Mean (`main.tex:473`)

- **Source location**: Theorem 4.1(ii) (`main.tex:473`), `arXiv:2404.06909v1` (`2024-04-10`).
- **Note**: In the integrand for $QG_{T(X)}(u)$, the paper prints
  $$T'(Q_X(p)) q(p) \bigl[\log(1 - p)\, T'(Q_X(p)) q(p)\bigr]$$
  instead of
  $$T'(Q_X(p)) q(p) \ln\bigl[(1 - p)\, T'(Q_X(p)) q(p)\bigr].$$
- **Lean counterexample**: `thm41_ii_erratum_missing_log` (`QuantileModels.lean`) evaluates both expressions on `expMeasure 1` with $T = \mathrm{id}$ at $u = 1/2$: the true value is $1$, whereas the expression omitting `Real.log` around $T'(Q_X(p)) q(p)$ is strictly greater than $1$.
- **Amended formalization**: `quantileGFR_map` and `quantileGFR_map_deriv` (`QuantileModels.lean`).

---

### 9. Proportional Hazards Quantile Formulas for $QG_Y$ and $QH_Y$ (`main.tex:516, 520`)

- **Source location**: Proportional hazards quantile comparisons (`main.tex:516, 520`), `arXiv:2404.06909v1` (`2024-04-10`).
- **Note**:
  1. **`QG_Y` (`main.tex:516`)**: After substituting $s = 1 - (1 - p)^{1/\theta}$ (so $ds = \theta^{-1}(1 - p)^{1/\theta - 1}\,dp = \theta^{-1}(1 - s)^{1 - \theta}\,dp$), the printed formula writes $1/Q_X(u)$ instead of $1/Q_X(1 - (1 - u)^{1/\theta})$ in front of the integral and retains an extraneous factor $\theta^{-1}(1 - p)^{1 - \theta}$ inside the integrand.
  2. **`QH_Y` (`main.tex:520`)**: The factor outside $q_Y(p)^2$ should be $\theta^{-2}(1 - p)^{2/\theta - 1}$ rather than $\theta^{-1}(1 - p)^{2/\theta - 1}$, and the integrand should evaluate $q_X$ at $1 - (1 - p)^{1/\theta}$ rather than at the outer variable $u$.
- **Lean counterexamples** (`QuantileModels.lean`):
  - `phm_quantileGFR_line516_erratum`: on $\mu = \mathrm{Exp}(1)$, $\nu = \mathrm{Exp}(2)$ ($\theta = 2$), $u = 1/2$, the printed line-516 expression evaluates to $\exp((\sqrt{2} - 1)/2) < 2 = QG_Y(1/2)$.
  - `phm_quantileHFR_line520_erratum`: on the same pair at $u = 1/2$, the printed line-520 expression evaluates to $\ln 2 < 2 = QH_Y(1/2)$.
- **Repaired formalization** (`QuantileModels.lean`): `quantileGFR_of_hasProportionalHazards_repaired`, `quantileGFR_of_hasProportionalHazards`, `quantileHFR_of_hasProportionalHazards_repaired`, and `quantileHFR_of_hasProportionalHazards`.

## Source & Attribution

- **Title**: *On weighted failure rate, its means and associated quantile version*
- **Author(s)**: Subarna Bhattacharjee, S. M. Sunoj, Sabana Anwar
- **Copyright**: Copyright © 2024 Subarna Bhattacharjee, S. M. Sunoj, Sabana Anwar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06909 (`arXiv:2404.06909v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Methodology

- **Axioms and completeness**: All definitions, theorems, examples, and counterexamples across Sections 1–4 of the compiled source (`main.tex`, `arXiv:2404.06909v1`, dated `2024-04-10`) are formalized in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Canonical carriers**: Distributions are modeled as genuine `MeasureTheory.Measure ℝ` probability laws (`expMeasure`, `weibullMeasure`, `paretoMeasure`, `weightedSurvivalMeasure`, pushforward transforms `μ.map T`, and product series minima), using standard `survivalFun`, `cdf`, `cumHazardFun`, `hazardRate`, and `Measure.quantile` functions alongside reusable incomplete-gamma and exponential-integral special functions.
- **Explicit hypotheses & parameter conventions**:
  - Routine positivity, differentiability, continuity, interval-integrability, and right-limit boundary conditions (`Q(0⁺) = 0`) are stated explicitly on theorems where required.
  - In Subsection 2.1 (`main.tex:188`), the two-parameter Weibull hazard $h(x) = \alpha\beta x^{\beta-1}$ uses rate parameterization $\alpha = s^{-\beta}$ matching `TauCeti.Probability.weibullMeasure β s`.
  - In the quantile-AFR Weibull characterization (`main.tex:484`), $QA(u) = (Q(u))^{C - 1}$ matches `weibullMeasure C 1`, aligning the exponent notation $\lambda$ in $Q(u) = (-\ln(1 - u))^{1/\lambda}$ with $C$.
  - In the proportional-hazards non-commutativity example (`main.tex:480–482`, `remark41_phm_noncommutativity`), the Weibull witness uses shape $\beta = 1/2 < 2$ (`μ = weibullMeasure (1 / 2) 1`, `ν = weibullMeasure (1 / 2) (1 / 4)`, multiplier $\theta = 2$), ensuring that $(1 - p)q(p)^2$ is integrable near $0$ and all three quantile means (`quantileAFR`, `quantileGFR`, `quantileHFR`) are finite.
- **Statement discrepancies**: Nine statement or example discrepancies in the compiled source are repaired and paired with Lean counterexamples on genuine probability measures in `## Formalization Notes`.

## Module Correspondence

| Source location (`main.tex`) | Module | Summary of formalized content |
|:--- |:--- |:--- |
| Sec. 1–2 (`lines 61–127, 218`) | [`Defs.lean`](Papers/arxiv_2404_06909/Defs.lean) | `unweightedAFR`/`GFR`/`HFR`, `weightedAFR`/`GFR`/`HFR`, weighted AM–GM–HM inequalities and equality conditions, `weightedSurvivalMeasure` and necessary/sufficient Marshall–Olkin postulates (`isProbabilityMeasure_weightedSurvivalMeasure_iff`), Marshall–Olkin tilt, MPHR (`mphrCDF`, `mphrSurvival`), $n$-component mixture (`ProbabilityTheory.mixtureMeasure`) vs. independent series decomposition (`hazardRate_mixtureMeasure`, `hazardRate_min_indep_weightedSurvivalMeasure`), Weibull / additive-Weibull / Kies form-invariance examples |
| Subsec. 2.2 (`lines 198–206`) | [`Wijsman.lean`](Papers/arxiv_2404_06909/Wijsman.lean) | Cross-product integral identity, general `SFinite` Wijsman ratio inequalities and equality characterization, interval-integral, finite-sum, and discrete counting specializations |
| Subsec. 2.1 (`lines 136–195`) | [`Characterizations.lean`](Papers/arxiv_2404_06909/Characterizations.lean) | Constant-mean and pairwise-equality exponential characterizations (`tfae_expMeasure_of_weightedMeans`), proportionality ODE characterizations (`weightedAFR_eq_mul_iff`, `weightedGFR_eq_mul_iff`, repaired `weightedHFR_eq_mul_iff`), power-weight Weibull formulas, weight-independent monotonicity criteria |
| Subsec. 2.2 (`lines 208–240`) | [`Bounds.lean`](Papers/arxiv_2404_06909/Bounds.lean) | Unweighted AM–GM–HM chain, weighted vs. unweighted comparisons, global aging-mean bounds, `iteratedHazard`, ratio and comparison bounds for iterated weights, limiting divergence of `weightedGFR`, and counterexamples for reversed inequality/threshold directions |
| Sec. 3 (`lines 241–363, 388–395`) | [`AgingClasses.lean`](Papers/arxiv_2404_06909/AgingClasses.lean) | Predicates `IsIwAFR`/`IsDwAFR`, `IsIwGFR`/`IsDwGFR`, `IsIwHFR`/`IsDwHFR`, monotonicity preservation from `IsIFR`/`IsDFR`, derivative formulas, exponential-weight Weibull formulas, inclusion chains, `IsWeightedStarShaped`/`AntiStarShaped` `List.TFAE` characterizations, coherent-system survival lower bound (`coherent_weightedSurvivalFun_ge_of_isIwAFR`), and common-weight series closure (`isIwAFR_min_indep`, `isDwAFR_min_indep`) |
| Subsec. 3.2 (`lines 273–292, 364–368`) | [`SeriesCounterexample.lean`](Papers/arxiv_2404_06909/SeriesCounterexample.lean) | Repaired two-component series analysis (`counterexampleComp1`, `counterexampleSeriesMeasure`), showing `counterexampleComp1` already fails `IsIFRA` and `IsIwAFR 1` while baseline Weibull laws satisfy `IsIwAFR` for distinct weights $w_1 \neq w_2$ |
| Sec. 4 (`lines 396–463`) | [`QuantileMeans.lean`](Papers/arxiv_2404_06909/QuantileMeans.lean) | `hazardQuantileFun`, `hazardQuantile`, `quantileAFR`/`GFR`/`HFR`, bridges to `weightedAFR`/`GFR`/`HFR`, quantile AM–GM–HM bounds, differential identities, monotonicity transmission (and `paretoMeasure 1 1` witness for $Q(0^+) > 0$), Pareto-I closed forms, repaired quantile proportionality characterizations (`prop41_i`, `prop41_ii`, `prop41_iii`) |
| Sec. 4 (`lines 464–522`) | [`QuantileModels.lean`](Papers/arxiv_2404_06909/QuantileModels.lean) | Pushforward quantile formulas (`quantileAFR_map`, repaired `quantileGFR_map`, `quantileHFR_map`), four-way exponential (`tfae_expMeasure_of_quantileMeans`) and Weibull (`eq_weibullMeasure_one_iff_quantileAFR`) characterizations, distribution vs. quantile behavior under `HasProportionalHazards`, and non-commutativity witnesses |

## Verification

Build the umbrella module cleanly with:

```bash
lake build
```
