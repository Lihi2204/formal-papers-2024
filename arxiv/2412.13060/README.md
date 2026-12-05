# Exact Simulation of the First-Passage Time of SDEs to Time-Dependent Thresholds

Lean 4 formalization of Devika Khurana, Sascha Desmettre, and Evelyn Buckwar,
*Exact simulation of the first-passage time of SDEs to time-dependent thresholds*
(`arXiv:2412.13060v1`).

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex`
of Devika Khurana, Sascha Desmettre, and Evelyn Buckwar, *Exact simulation of the
first-passage time of SDEs to time-dependent thresholds* (`arXiv:2412.13060v1`). All
referenced declarations reside in `namespace Papers.arxiv_2412_13060`.

---

### 1. Theorem 2.1 — Direction of the Radon–Nikodym Density Factor

- **Source location**: Section 2, Theorem 2.1 (`main.tex`, lines 191–199, `arXiv:2412.13060v1`).
- **Note**: Theorem 2.1 defines the measure $\mathbb{Q}$ by
  $d\mathbb{Q}(\omega) = M_{\mathcal{T}}(\omega)\,d\mathbb{P}(\omega)$ (line 191) with
  $M_{\mathcal{T}} = \exp\bigl(\int_0^{\mathcal{T}} \alpha\,dB_s - \frac{1}{2}\int_0^{\mathcal{T}} \alpha^2\,ds\bigr)$
  (line 193), and then concludes $\mathbb{E}_{\mathbb{P}}[\Psi] = \mathbb{E}_{\mathbb{Q}}[\Psi M_{\mathcal{T}}]$
  (line 199) with the same uninverted factor $M_{\mathcal{T}}$ on the right-hand side.
  When $d\mathbb{Q} = M_{\mathcal{T}}\,d\mathbb{P}$ with $\mathbb{E}_{\mathbb{P}}[M_{\mathcal{T}}] = 1$
  and $M_{\mathcal{T}}$ non-constant, $\mathbb{E}_{\mathbb{Q}}[M_{\mathcal{T}}] = \mathbb{E}_{\mathbb{P}}[M_{\mathcal{T}}^2] > 1 = \mathbb{E}_{\mathbb{P}}[1]$
  (taking $\Psi \equiv 1$). In addition, to remove the drift $+\alpha(X_t)\,dt$ from $X_t$
  when passing from $\mathbb{P}$ to $\mathbb{Q}$, the density $d\mathbb{Q}/d\mathbb{P}$ is
  $\mathcal{E}(-\alpha \bullet B)_{\mathcal{T}}$ and the inverse density $d\mathbb{P}/d\mathbb{Q}$
  is $\mathcal{E}(+\alpha \bullet X)_{\mathcal{T}}$.
- **Counterexample**: `Papers.arxiv_2412_13060.girsanov_direction_variance_gt_one`
  and `Papers.arxiv_2412_13060.exists_wiener_girsanov_direction_counterexample`
  in `Papers/arxiv-2412.13060/Section2LampertiGirsanov.lean` (on canonical Wiener space with unit
  drift $\alpha \equiv 1$ at $\mathcal{T} = 1$, $\mathbb{E}_{\mathbb{Q}}[M_1] = e > 1 = \mathbb{E}_{\mathbb{P}}[1]$).
- **Formalized statement**: `girsanov_stopping_time_finite_horizon`,
  `girsanov_stopping_time_novikov`, and `girsanov_unbounded_stopping_time` in
  `Papers/arxiv-2412.13060/Section2LampertiGirsanov.lean` (with
  $\mathbb{E}_{\mathbb{Q}}[\Psi] = \mathbb{E}_{\mathbb{P}}[\Psi M_{\mathcal{T}}]$,
  $\mathbb{E}_{\mathbb{P}}[\Psi] = \mathbb{E}_{\mathbb{Q}}[\Psi M_{\mathcal{T}}^{-1}]$, and
  $d\mathbb{P} = \mathcal{E}(\alpha(X) \bullet W)_\tau\,d\mathbb{Q}$ matching Theorem 2.2).

---

### 2. Section 2.2 — Scale Parameter of the Constant-Threshold Brownian FPT Law

- **Source location**: Section 2.2 (`main.tex`, line 286, `arXiv:2412.13060v1`).
- **Note**: For a constant threshold $\beta > 0$ (starting from $x_0 = 0$), line 286
  writes $\tau_{\beta}^{W} \sim \beta / g^2$ with $g \sim \mathcal{N}(0, 1)$, corresponding to a
  Lévy law with scale $\beta$. By the reflection principle,
  $\mathbb{P}(\tau_{\beta}^{W} \le t) = 2\mathbb{P}(W_t \ge \beta) = \mathbb{P}(\beta^2 / g^2 \le t)$,
  so the distribution is $\mathrm{L\acute{e}vy}(0, \beta^2)$ (i.e. $\tau_{\beta}^{W} \sim \beta^2 / g^2$,
  having scale $\beta^2$ rather than $\beta$). At $\beta = 2$, the scale $\beta^2 = 4$ gives a
  strictly different measure from $\beta = 2$.
- **Counterexample**: `Papers.arxiv_2412_13060.levyMeasure_sq_ne_self_two` in
  `Papers/arxiv-2412.13060/Section3LinearAndEx1.lean` (`levyMeasure 0 (2 ^ 2) ≠ levyMeasure 0 2`).
- **Formalized statement**: `hasLaw_movingBoundaryPassageTime_const_levyMeasure` in
  `Papers/arxiv-2412.13060/Section3LinearAndEx1.lean` (proving `HasLaw` with
  `levyMeasure 0 (b ^ 2)` for all $b > 0$).

---

### 3. Section 2.2, Algorithm 2 Step 4 — Time-Reversal Direction in the 3D Bessel Bridge

- **Source location**: Section 2.2, Algorithm 2, Step 4 (`main.tex`, line 358 vs. line 307,
  `arXiv:2412.13060v1`).
- **Note**: Line 307 defines the Bessel bridge by time reversal from the hitting time,
  $R_s = \beta(\tau_{\beta} - s) - X^{\mathbb{Q}}_{\tau_{\beta} - s}$ for $s \in [0, \tau_{\beta}^W]$,
  so $R_0 = 0$ and $R_{\tau_{\beta}^W} = \beta(0) - x_0$ (matching Algorithm 1, Step 1, line 313).
  However, Algorithm 2 Step 4 (line 358) evaluates $\gamma_2$ at
  $\beta(\mathcal{E}_1) - \|\mathcal{E}_1(\beta(0) - x_0)(1, 0, 0)/\tau_{\beta}^W + l\|$, which
  subtracts the *forward* 3D Bessel bridge at $s_1 = \mathcal{E}_1$ from $\beta(\mathcal{E}_1)$.
  Using the forward bridge yields $\beta(0) \neq x_0$ at $s_1 = 0$ and
  $\beta(\tau_{\beta}^W) - (\beta(0) - x_0) \neq \beta(\tau_{\beta}^W)$ at $s_1 = \tau_{\beta}^W$
  whenever $x_0 < \beta(0)$; evaluating the bridge at the time-reversed argument
  $\tau_{\beta}^W - s_1$ recovers both endpoints $x_0$ and $\beta(\tau_{\beta}^W)$.
- **Counterexample**: `Papers.arxiv_2412_13060.besselBridge3D_forward_endpoints_mismatch`
  in `Papers/arxiv-2412.13060/AppendixABesselBridge.lean`.
- **Formalized statement**: `besselBridge3D_timeReversed_endpoints` in
  `Papers/arxiv-2412.13060/AppendixABesselBridge.lean` (alongside `besselBridge3D_eq_norm_algorithm2`).

---

### 4. Section 3, Example 1 — Upper Bound vs. Supremum for $\kappa_2$

- **Source location**: Section 3, Example 1 (`main.tex`, lines 389–401, `arXiv:2412.13060v1`).
- **Note**: For $\gamma_2(x) = \frac{1}{2}((K + \sin x)^2 + \cos x)$, lines 396–401
  state that the supremum $\kappa_2 = \sup_{x \in \mathbb{R}} \gamma_2(x)$ equals
  $\frac{(K+1)^2 + 1}{2}$ for $K \ge 1.6$ and $\frac{(K-1)^2 + 1}{2}$ for $K \le -1.6$.
  Because $\sin x$ and $\cos x$ cannot simultaneously attain $1$ (or $-1$ and $1$), these
  values are valid strict upper bounds sufficient for defining the rejection box
  $B_2 = [0, \kappa]$, but they strictly exceed $\sup_{x \in \mathbb{R}} \gamma_2(x)$
  (by at least $3/8$ for all $K \ge 0$ or $K \le 0$).
- **Counterexample**: `sSup_range_ex1Gamma2_lt_of_nonneg` and
  `sSup_range_ex1Gamma2_lt_of_nonpos` in `Papers/arxiv-2412.13060/Section3LinearAndEx1.lean`.
- **Formalized statement**: `ex1Gamma2_le_of_nonneg` and `ex1Gamma2_le_of_nonpos` in
  `Papers/arxiv-2412.13060/Section3LinearAndEx1.lean` establish these quantities as global upper
  bounds on $\gamma_2$.

---

### 5. Section 3, Example 1 — Novikov Integral Bound and Exponential Integrability

- **Source location**: Section 3, Example 1 (`main.tex`, lines 436–449, `arXiv:2412.13060v1`).
- **Note**:
  1. Line 444 bounds $\int_0^{\tau_\beta^W} (K + \sin(X_s))^2\,ds \le (K + 1)^2 \tau_\beta$
     without restricting $K \ge 0$. For $K < 0$, $2 K \sin(X_s)$ is bounded above by
     $2 |K| = -2 K$, not $2 K$; e.g., at $K = -2$, $X \equiv -\pi/2$, $T = 1$, the integral
     is $9 > 1 = (K + 1)^2 \cdot 1$.
  2. Line 448 omits the expectation on the right-hand side and asserts that the exponential
     upper bound is finite for $\tau_\beta^W \sim \mathrm{IG}(-b/a, b^2)$ ($a < 0$, $b > 0$).
     An inverse Gaussian law $\mathrm{IG}(-b/a, b^2)$ has finite exponential moment
     $\mathbb{E}[e^{t \tau_\beta^W}] < \infty$ if and only if $t \le a^2 / 2$. Consequently,
     $\mathbb{E}[\exp(\frac{1}{2}(|K|+1)^2 \tau_\beta^W)] < \infty$ holds if and only if
     $(|K|+1)^2 \le a^2$. At the parameters of Figure 1 ($K = 1.6, a = -1, b = 0.5$),
     $(K+1)^2/2 = 3.38 > 0.5 = a^2/2$, so the upper bound has infinite expectation; and
     for $K = 3, a = -1, b = 0.5$, $(K + \sin x)^2 \ge 4 > a^2$ everywhere, so the Novikov
     expectation $\mathbb{E}[\exp(\frac{1}{2}\int_0^{\tau_\beta^W} (K + \sin(X_s))^2\,ds)]$
     itself diverges for every continuous process $X$.
- **Counterexamples**: `ex1Novikov_pathwise_counterexample_neg_K`,
  `not_integrable_ex1Novikov_bound_fig1`, `not_integrable_ex1Novikov_of_K_three`, and
  `exists_gluedWiener_ex1Novikov_witness` in
  `Papers/arxiv-2412.13060/Section3NovikovAndEx2.lean`.
- **Amended statements**: `integral_ex1Drift_sq_le`,
  `integrable_exp_mul_of_hasLaw_linearIG_iff`, and `integrable_ex1Novikov_of_sq_le` in
  `Papers/arxiv-2412.13060/Section3NovikovAndEx2.lean` (establishing the sharp bound
  $(|K|+1)^2 T$ and exact integrability threshold $(|K|+1)^2 \le a^2$).

---

### 6. Section 3.1, Example 2 — Monotonicity of $\gamma_1$ for $b \ge 0$

- **Source location**: Section 3.1, Example 2 (`main.tex`, line 536, `arXiv:2412.13060v1`).
- **Note**: For $\beta(t) = a e^{-b t}$ and
  $\gamma_1(t) = a b e^{-b t}(K + \sin(a e^{-b t}))$, line 536 states that $\gamma_1$ is a
  decreasing function when $b \ge 0$ so its supremum must occur at $t = 0$. However,
  setting $u = a e^{-b t}$, the derivative of $u \mapsto u(K + \sin u)$ is
  $K + \sin u + u \cos u$, which can be negative for large $u$ (e.g., at $a = 3\pi/2$,
  $b = 1$, $K = 8/5$, we have $\gamma_1(0) = \frac{9\pi}{10} < \frac{13\pi}{10} = \gamma_1(\ln 3)$).
- **Counterexample**: `ex2Gamma1_not_antitone_counterexample` in
  `Papers/arxiv-2412.13060/Section3NovikovAndEx2.lean`.
- **Amended statements**: `ex2Gamma1_le_of_nonneg` proves the global upper bound
  $\gamma_1(t) \le |a b|(|K| + 1)$ for all $b \ge 0, t \ge 0$, and
  `antitoneOn_ex2Gamma1_Ici` / `sSup_ex2Gamma1_Ici_eq_zero` prove monotonicity and
  attainment of the supremum at $t = 0$ under the sufficient condition
  $0 \le a \le \pi/2$, $b \ge 0$, $K \ge 1$.

---

### 7. Section 4.1 — Infimum of a Sum of Two Non-Negative Functions

- **Source location**: Section 4.1 (`main.tex`, line 593, `arXiv:2412.13060v1`).
- **Note**: Line 593 writes that "the infimum of the sum of two non-negative
  functions should be equal to the sum of the infimum of the individual functions," while
  line 595 writes the valid superadditivity inequality
  $\gamma_{0,1} + \gamma_{0,2} \le \inf_{t \ge 0}(\gamma_1(t) + \gamma_2(X_t^{\mathbb{Q}}))$.
  Equality does not hold in general (for example, $f(t) = \sin^2 t$ and $g(t) = \cos^2 t$
  on $[0, \infty)$ satisfy $\inf f = \inf g = 0$ while $\inf(f + g) = 1$).
- **Counterexample**: `sInf_add_strict_lt_counterexample` in
  `Papers/arxiv-2412.13060/Section4Complexity.lean`.
- **Formalized statement**: `sInf_add_le_sInf_add_comp_Ici` and `shifted_sum_nonneg_and_le`
  in `Papers/arxiv-2412.13060/Section4Complexity.lean` prove the superadditivity inequality and
  the resulting non-negativity and reduced upper bound for the shifted function.

---

### 8. Section 4.2.1 — Stage-1 Measure Expectation Equality in Space Splitting

- **Source location**: Section 4.2.1 (`main.tex`, lines 620 and 625, `arXiv:2412.13060v1`).
- **Note**: After writing a factor $\mathbb{E}_{\mathbb{Q}}[\Psi(\tau_{\beta_1})] / \mathbb{E}_{\mathbb{P}}[\Psi(\tau_{\beta_1})]$
  on line 620, line 625 states that knowing the realized first-stage hitting time $\tau_{\beta_1}$
  implies $\mathbb{E}_{\mathbb{Q}}[\Psi(\tau_{\beta_1})] = \mathbb{E}_{\mathbb{P}}[\Psi(\tau_{\beta_1})]$.
  Under nonzero drift ($\alpha \not\equiv 0$), changing between $\mathbb{P}$ and the Brownian
  measure $\mathbb{Q}$ alters the distribution of $\tau_{\beta_1}$, so unconditional expectations
  of bounded observables generally differ (e.g., for $\alpha \equiv 1$, $\beta_1(t) = -t + 1$,
  $x_0 = 0$, and $\Psi(t) = e^{-\max(t,0)}$, $\mathbb{E}_{\mathbb{Q}}[\Psi(\tau_{\beta_1})] = e^{1 - \sqrt{3}} \neq e^{2 - \sqrt{6}} = \mathbb{E}_{\mathbb{P}}[\Psi(\tau_{\beta_1})]$).
  The intended Stage-2 reweighting formula holds conditionally on the realized Stage-1 hitting
  time $t_1$ via the Girsanov factorization across $t_1$.
- **Counterexample**: `Papers.arxiv_2412_13060.exists_wiener_spaceSplitting_expectation_ne`
  in `Papers/arxiv-2412.13060/Section4Complexity.lean`.
- **Amended statements**: `spaceSplitting_girsanovWeight_factorization` and
  `spaceSplitting_stage2_girsanov_fpt_expectation` in
  `Papers/arxiv-2412.13060/Section4Complexity.lean`.

---

### 9. Section 5, Equation (16) — Placement of $e^{-\sigma x}$ in $\gamma_2$

- **Source location**: Section 5, eq. (16) (`main.tex`, line 710, `arXiv:2412.13060v1`).
- **Note**: For $\alpha(x) = \bigl(\frac{\sigma}{2} - \frac{I}{\sigma} - \frac{V_r}{\tau\sigma}\bigr) + \frac{1}{\tau\sigma}e^{-\sigma x}$,
  eq. (16) prints
  $$
    \frac{1}{2}\left[\left(\frac{\sigma}{2} - \frac{I}{\sigma} - \frac{V_r}{\tau\sigma}\right)^2
    + \frac{1}{\tau^2\sigma^2}e^{-2\sigma x}
    - \frac{2}{\tau\sigma}\left(\frac{I}{\sigma} + \frac{V_r}{\tau\sigma}e^{-\sigma x}\right)\right],
  $$
  placing $e^{-\sigma x}$ inside the parentheses so that it multiplies only
  $V_r / (\tau\sigma)$. Expanding $\frac{1}{2}(\alpha'(x) + \alpha(x)^2)$ cancels the
  $\frac{\sigma}{2}$ cross term against $\alpha'(x) = -\frac{1}{\tau}e^{-\sigma x}$ and
  leaves $-\frac{2}{\tau\sigma}\bigl(\frac{I}{\sigma} + \frac{V_r}{\tau\sigma}\bigr)e^{-\sigma x}$.
- **Counterexample**: `qlifGamma2_printed_ne` in
  `Papers/arxiv-2412.13060/Section5Novikov.lean` (at $\sigma = \tau = V_r = I = x = 1$).
- **Formalized statement**: `qlifGamma2` and `qlifGamma2_eq` in
  `Papers/arxiv-2412.13060/Section5Novikov.lean`.

---

### 10. Section 5 — Missing Cross-Term Factor in the Quadratic LIF Novikov Integral Bound

- **Source location**: Section 5 (`main.tex`, lines 723 and 733, `arXiv:2412.13060v1`).
- **Note**: Expanding $\int_0^{\tau_\beta} (c + \frac{1}{\tau\sigma}e^{-\sigma X_s})^2\,ds$
  with $c = \frac{\sigma}{2} - \frac{I}{\sigma} - \frac{V_r}{\tau\sigma}$, lines 723 and
  733 omit the factor $c$ in the cross term $\frac{2 c}{\tau\sigma}\int_0^{\tau_\beta} e^{-\sigma X_s}\,ds$,
  producing an invalid upper bound whenever $c / \tau > 1$ or $c / \tau < 0$ is mishandled.
  At the parameters of Figure 4 ($\tau = -1, V_r = 1, \sigma = 1, I = 20$) with $b = 0$,
  $X \equiv 0$, $T = 1$, the integral equals $(-19.5)^2 = 380.25$, while the printed right-hand
  side on line 733 evaluates to $(-18.5)^2 + 1 - 2 = 341.25 < 380.25$.
- **Counterexample**: `qlifNovikov_printed_bound_false` in
  `Papers/arxiv-2412.13060/Section5Novikov.lean`.
- **Amended statements**: `integral_qlifDrift_sq_eq` (exact expansion with the factor $c$),
  `integral_qlifDrift_sq_le` (sharp pathwise upper bound
  $(|c| + \frac{1}{|\tau|\sigma} e^{-\sigma b})^2 T$), and
  `integrable_qlifNovikov_of_exp_tau` in `Papers/arxiv-2412.13060/Section5Novikov.lean`.

---

### 11. Appendix A, Proposition A.1 — Scope of the 3D Bessel Bridge Invariance for Moving Thresholds

- **Source location**: Appendix A, Proposition A.1 (`main.tex`, lines 773–775, `arXiv:2412.13060v1`).
- **Note**: Proposition A.1 states without restriction on $\beta$ that the time-reversed
  distance $R_t = \beta(\tau_{\beta} - t) - W_{\tau_{\beta} - t}$ ($t \in [0, \tau_{\beta}]$) is a
  3D Bessel bridge. When $\beta(t) = a t + b$ is constant or linear, subtracting the slope $a t$ via
  Girsanov yields a Radon–Nikodym weight depending only on the terminal distance $R_t$, so the
  killed Brownian path-space law matches the radial 3D Bessel law weighted at $R_t$. When
  $\beta$ is curved ($\beta'' \not\equiv 0$), changing coordinates by $\beta(t) - \beta(0)$
  introduces a path-integral term $-\int \beta''(s)(x_0 + W_s)\,ds$ in the Girsanov density,
  which skews the interior path distribution away from the 3D Bessel bridge. On standard Wiener
  space, for every terminal tolerance $\varepsilon \in (0, 1)$, there exists a smooth curved
  threshold $\beta$ with $\beta(0) = \beta(1) = 1$ and $\beta'' \neq 0$ whose conditioned midpoint
  distance expectation strictly exceeds both the constant-threshold expectation and the midpoint
  expectation of `besselBridge3D 1 (β 0 - 0)`.
- **Counterexample**: `Papers.arxiv_2412_13060.curved_boundary_killed_ratio_ne_const`
  in `Papers/arxiv-2412.13060/AppendixAKilledAndB.lean`.
- **Amended statements**: `lintegral_killed_below_threshold_eq_bessel3D`,
  `integral_killed_below_threshold_eq_bessel3D`,
  `lintegral_killed_below_linear_threshold_eq_bessel3D`, and
  `integral_killed_below_linear_threshold_eq_bessel3D` in
  `Papers/arxiv-2412.13060/AppendixAKilledAndB.lean` (establishing the exact path-space radial
  equivalence for all constant and linear moving boundaries).

---

### 12. Appendix B — Sign Condition and Initial Gap in the Tilted-Line Scheme

- **Source location**: Appendix B (`main.tex`, lines 785 and 802, `arXiv:2412.13060v1`).
- **Note**:
  1. For an upper curved boundary ($\beta(0) > 0$), line 785 states $r > \rho$ where
     $\rho \le \inf_{t \ge 0} \beta'(t)$, whereas the update
     $H \leftarrow \beta(T + \hat{G}) - \beta(T) + r\hat{G}$ stays strictly positive (and
     the tilted line $\beta(T) - r(t - T)$ stays strictly below $\beta(t)$) under
     $r > -\inf_{t \ge 0} \beta'(t)$ (i.e., $-r < \beta'(t)$ for all $t \ge 0$). For
     $\beta(t) = e^{-t}$ ($\inf_{t \ge 0}\beta'(t) = -1$), choosing $\rho = -1$ and
     $r = 1/2 > \rho$ gives $H = e^{-1/2} - 1 + 1/4 < 0$ at $T = 0, \hat{G} = 1/2$.
  2. For a lower curved boundary ($\beta(0) < 0$), line 802 initializes $H = \beta(0) < 0$,
     which violates the loop guard $H > \varepsilon > 0$ and gives a negative inverse
     Gaussian mean parameter $H / r$; the positive initial vertical distance is $-\beta(0) > 0$.
- **Counterexamples**: `htStepUpper_printed_sign_counterexample` and
  `htStepLower_initial_sign_negative` in `Papers/arxiv-2412.13060/AppendixAKilledAndB.lean`.
- **Amended statements**: `htStepUpper_pos_and_below` and `htStepLower_pos_and_above` in
  `Papers/arxiv-2412.13060/AppendixAKilledAndB.lean`.

## Source & Attribution

- **Title**: Exact simulation of the first-passage time of SDEs to time-dependent thresholds
- **Author(s)**: Devika Khurana, Sascha Desmettre, Evelyn Buckwar
- **Copyright**: Copyright © 2024 Devika Khurana, Sascha Desmettre, and Evelyn Buckwar (retained
  under the source license).
- **Source**: [https://arxiv.org/abs/2412.13060](https://arxiv.org/abs/2412.13060)
  (`arXiv:2412.13060v1`, posted December 17, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is licensed under CC BY 4.0 without warranties
  or representations of any kind (see Section 5 of the
  [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2412.13060.lean` and
  `Papers/arxiv-2412.13060/*.lean`), together with `README.md`, are an
  AI-generated formalization adapted from the source preprint `arXiv:2412.13060v1`. Mathematical
  statements, proofs, and selected statement repairs have been translated and verified in Lean 4.
  No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All results are proved in Lean with standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorems.

- **Covered**: All mathematical definitions, stochastic-calculus reductions, theorems, analytic
  bounds, complexity estimates, neuron-model derivations, and algorithmic invariants in
  Sections 1–5 and Appendices A–B of `arXiv:2412.13060v1`, including:
  - Lamperti transformation to unit-diffusion Itô processes and first-passage invariance;
  - Stopping-time Girsanov transformations (finite-horizon, Novikov, and unbounded stopping-time
    versions);
  - Theorem 2.2 (Itô–Girsanov exponent reduction and conditional acceptance weight $\eta$);
  - Theorem 2.3 (Poisson point-process thinning / void probability under $\gamma_1 + \gamma_2$
    and product-space unbiasedness);
  - Theorem 2.4 (rejection-sampling accepted density, normalizing constant $N_c$, and Algorithm 2
    Step 3 Brownian-bridge update covariance and variance);
  - Exact Brownian first-passage laws to constant (Lévy) and linear (inverse Gaussian / defective
    inverse Gaussian) boundaries;
  - Section 3 Examples 1 and 2 ($\gamma_1, \gamma_2$ non-negativity, upper bounds, sharp Novikov
    integrability criterion, and dominated convergence for $\eta^\varepsilon \to \eta$);
  - Section 4 geometric trial-count expectation, exponential lower bound on acceptance
    probability, shifting $\gamma_1 + \gamma_2$, two-stage space-splitting Girsanov factorization,
    and linear complexity bounds via optimal space splitting ($ab < 0$, $ab > 0$, and $a = 0$);
  - Section 5 quadratic leaky integrate-and-fire (LIF) neuron model (adaptive exponentially
    declining threshold ODE and jump update, Lamperti log-transform via Itô's formula,
    order-reversing passage-time equivalence, $\gamma_1$, repaired $\gamma_2$, uniform
    boundedness, and sharp Novikov integral bounds with global Wiener-space strong solution);
  - Appendix A Bessel process radial generator/martingale properties, 3D Bessel bridge
    representation matching Algorithm 2 Step 4 (including time-reversed vs. forward endpoint
    analysis), killed 1D Brownian / 3D Bessel path-space radial equivalence for constant and
    linear moving boundaries, and a curved-boundary counterexample;
  - Appendix B Herrmann–Tanré tilted-line step updates and repaired positivity/domination
    invariants.
- **Outside scope**: Empirical Monte Carlo plots, Kolmogorov–Smirnov p-value tables, wall-clock
  timing measurements (Figures 1–4, Tables 1–2), and the full nonlinear-boundary convergence
  proof of the external Herrmann–Tanré (2016) Brownian first-passage approximation algorithm.
- **Statement discrepancies**: Twelve statement and formula discrepancies found in
  `arXiv:2412.13060v1` are recorded in `## Formalization Notes`, each accompanied by
  a compiling Lean counterexample and a proved amended theorem.

## Module Structure

All paper-specific declarations live in `namespace Papers.arxiv_2412_13060` and are re-exported
from `Papers/arxiv-2412.13060.lean`:

| Module | Paper sections | Main contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2412.13060/Section2LampertiGirsanov.lean` | Sections 1–2 (lines 139–211, 223–282) | `gamma1`, `gamma2`, `driftPotential`, `pathExpWeight`, `shiftedGamma1`, `shiftedGamma2`, `rejectionDomain`, `acceptedDensity`, Lamperti Itô reduction, Theorem 2.1 stopping-time Girsanov & direction counterexample |
| `Papers/arxiv-2412.13060/Section2RejectionSampling.lean` | Section 2 (lines 212–368) | Theorem 2.2 (`stochasticExp_eq_pathExpWeight_at_passage`, `theorem_2_2_girsanov_fpt_expectation`, `theorem_2_2_girsanov_fpt_condExp`), Theorem 2.3 Poisson thinning, Theorem 2.4 accepted density & normalizing constant, Algorithm 2 Step 3 bridge update, Wiener-space witness |
| `Papers/arxiv-2412.13060/Section3LinearAndEx1.lean` | Section 2.2 (lines 284–290), Section 3 (lines 372–418) | Constant and linear Brownian FPT laws, `levyMeasure_sq_ne_self_two`, Example 1 (`ex1Drift`, `ex1Gamma1`, `ex1Gamma2`, exact $\kappa_1$ suprema, strict $\kappa_2$ gap, Euler–Maruyama grid) |
| `Papers/arxiv-2412.13060/Section3NovikovAndEx2.lean` | Section 3 (lines 436–577) | Sharp Example 1 Novikov threshold & counterexamples, `continuous_pathExpWeight`, dominated convergence for $\eta^\varepsilon \to \eta$, Example 2 (`ex2Threshold`, `ex2Gamma1`, monotonicity & global upper bound) |
| `Papers/arxiv-2412.13060/Section4Complexity.lean` | Section 4 (lines 578–658) | Expected geometric trial count & acceptance lower bound, Wiener-space joint witness, infimum shifting, two-stage space-splitting Girsanov factorization, and linear complexity bounds ($ab < 0$, $ab > 0$, $a = 0$) |
| `Papers/arxiv-2412.13060/Section5ThresholdSDE.lean` | Section 5 (lines 659–703, 725–730) | Adaptive threshold ODE and jump update, quadratic LIF Lamperti log-transform (`isItoProcess_qlifTransform`), order-reversing passage-time equivalence, Wiener-space strong solution witness |
| `Papers/arxiv-2412.13060/Section5Novikov.lean` | Section 5 (lines 704–734) | `qlifGamma1`, repaired `qlifGamma2`, uniform boundedness on $[b, \infty)$, exact quadratic Novikov integral expansion, sharp repaired Novikov bounds, Figure 4 counterexample |
| `Papers/arxiv-2412.13060/AppendixABesselBridge.lean` | Algorithm 2 Step 4 (lines 307, 358), Appendix A (lines 756–772) | Bessel process radial generator/martingale, canonical 3D Bessel bridge (`besselBridge3D`), norm identity, forward-vs-time-reversed endpoint analysis, path continuity |
| `Papers/arxiv-2412.13060/AppendixAKilledAndB.lean` | Appendix A (lines 773–775), Appendix B (lines 777–806) | Killed Brownian / 3D Bessel equivalence for constant and linear thresholds, curved-boundary counterexample, Wiener-space witness, Herrmann–Tanré tilted-line updates & invariants |
| `Papers/arxiv-2412.13060.lean` | Umbrella export | Public re-export of all nine section modules |
