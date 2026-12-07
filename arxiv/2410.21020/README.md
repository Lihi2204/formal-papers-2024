# Performance of User-Assisted Nonlinear Energy Harvesting NOMA Network with Alamouti/MRC

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical discrepancies found in the compiled source manuscript
`Manuscript_ArXiv.tex` (`arXiv:2410.21020v1`: Büşra Demirkol and
Oğuz Kucur, *Performance of User-Assisted Nonlinear Energy Harvesting NOMA Network with
Alamouti/MRC*), together with the amended definitions/theorems and compiling genuine-carrier
counterexamples in `Papers.arxiv_2410_21020`.

1. **Section II, Nakagami/Gamma CDF and PDF (`Manuscript_ArXiv.tex`, line 131) — Generic Erlang
   shape and rate across channels of different dimensions**:
   - *Source statement*: Prints the cumulative distribution function of $\|h_X\|_F^2$ for all
     $X \in \{1, 2, 0\}$ using the single summation upper limit $mN - 1$, and prints the
     probability density function across all $X \in \{1, 2, 0\}$ as
     $\frac{(m/\Omega_1)^{2mN} x^{2mN-1}}{\Gamma(2mN)} e^{-x m / \Omega_X}$.
   - *Mathematical issue*: For i.i.d. Nakagami-$m$ entries, $\|h_2\|_F^2$ ($2 \times 1$ matrix,
     spread $\Omega_2$) follows a $\mathrm{Gamma}(2m, m/\Omega_2)$ law (summation up to $2m - 1$),
     $\|h_1\|_F^2$ ($2 \times N$ matrix, spread $\Omega_1$) follows a $\mathrm{Gamma}(2mN, m/\Omega_1)$
     law (summation up to $2mN - 1$), and $\|h_0\|_F^2$ ($1 \times N$ matrix, spread $\Omega_0$)
     follows a $\mathrm{Gamma}(mN, m/\Omega_0)$ law (summation up to $mN - 1$), matching the channel
     antenna dimensions and Section III derivations.
   - *Counterexample & repair*: `Papers.arxiv_2410_21020.counterexample_line131_erlang_shape`
     proves five strict mismatches at $m = 1, N = 2, \Omega_2 = 1, \Omega_1 = 4/9, \Omega_0 = 4, x = 1$:
     cross-channel CDF ($\mathrm{GammaCDF}(2mN, m/\Omega_1, 1) \neq \mathrm{GammaCDF}(2m, m/\Omega_2, 1)$),
     $X = 2$ CDF ($m$-shape vs. $2m$-shape), $X = 1$ CDF ($mN$-shape vs. $2mN$-shape), $X = 2$ PDF,
     and $X = 0$ PDF. Amended in `Papers.arxiv_2410_21020.hasLaw_frobeniusNormSq_of_isNakagamiChannel`
     and `gammaCDF_nat_eq`.

2. **Section III.A.1 (`Manuscript_ArXiv.tex`, line 138) — Omitted feasibility condition
   $a_2 > 2\phi_1 \gamma_{\mathrm{th}_2}$**:
   - *Source statement*: Derives the outage probability $P_2$ of $U_2$ assuming only the NOMA power
     allocation ordering $a_1 > a_2$ (and $a_1 > (a_2 + 2\phi_1)\gamma_{\mathrm{th}_1}$), without
     requiring $a_2 > 2\phi_1 \gamma_{\mathrm{th}_2}$.
   - *Mathematical issue*: In the linear energy-harvesting regime $P_{\mathrm{in}} \le P_{\mathrm{th}}$,
     the SINR $\gamma_{2,2}$ at $U_2$ for decoding $x_2$ is bounded above by
     $a_2 / (2\phi_1)$ as $\|h_2\|_F^2 \to \infty$. When $a_2 \le 2\phi_1 \gamma_{\mathrm{th}_2}$,
     the threshold $\tau_2$ is negative or undefined and $\gamma_{2,2} \le \gamma_{\mathrm{th}_2}$
     throughout the linear-EH regime.
   - *Counterexample & repair*: `Papers.arxiv_2410_21020.counterexample_line138_infeasible_a2`
     exhibits valid standing parameters ($a_1 = 9/10, a_2 = 1/10, \rho = 1/2, \eta = 4/5, \varpi = 1,
     \sigma_{\mathrm{SI}}^2 = 1, \sigma^2 = 1, P_S = 1, P_{\mathrm{th}} = 1, \gamma_{\mathrm{th}_1} = 1/5,
     \gamma_{\mathrm{th}_2} = 1$) where $(a_2 + 2\phi_1)\gamma_{\mathrm{th}_1} < a_1$ holds yet
     $\tau_2 < 0$ and $\gamma_{2,2}(x) \le \gamma_{\mathrm{th}_2}$ for all $x \in [0, \beta_1]$.
     Repaired by including `(ha2_th : 2 * phi1 η ρ ϖ σSI2 * γth2 < a2)` in `outageProbU2_eq_exact`.

3. **Section III.A.1, Eq. (5) (`\label{Equation12}`, `Manuscript_ArXiv.tex`, lines 161–163) —
   Multiplication instead of subtraction in $\Upsilon_3$**:
   - *Source statement*: Evaluates the integral $\Upsilon_3 = \int_{\tau_3^*}^{\beta_1}
     f_{\|h_2\|_F^2}(x) F_{\|h_0\|_F^2}(\gamma_{\mathrm{th}_1}/(\phi_2 P_S x))\,dx$ by multiplying
     $\Delta = F_{\|h_2\|_F^2}(\beta_1) - F_{\|h_2\|_F^2}(\tau_3^*)$ with the incomplete-Gamma series
     $D$ instead of subtracting $D$.
   - *Mathematical issue*: Substituting the Erlang finite-sum representation
     $F_{\|h_0\|_F^2}(z) = 1 - e^{-(m/\Omega_0)z} \sum_{n=0}^{mN-1} \frac{((m/\Omega_0)z)^n}{n!}$
     into the integral yields $\int_{\tau_3^*}^{\beta_1} f_{\|h_2\|_F^2}(x)\,dx$ **minus** the
     integrated exponential-polynomial series $D$, i.e., $\Upsilon_3 = \Delta - D$.
   - *Counterexample & repair*:
     `Papers.arxiv_2410_21020.counterexample_eq5_upsilon3_product_vs_sub` proves at
     $m = N = \Omega_2 = \Omega_0 = 1$, $a_1 = 4/5$, $a_2 = 1/5$, $\rho = 1/2$, $\eta = 7/10$,
     $\varpi = \sigma_{\mathrm{SI}}^2 = 0$, $\sigma^2 = P_S = \gamma_{\mathrm{th}_1} = 1$,
     $P_{\mathrm{th}} = 4$ that the literal Eq. (5) formula satisfies
     $\Delta \cdot D = \Delta (\Delta - \Upsilon_3) \neq \Upsilon_3$.
     Amended in `upsilon3Series` and `upsilon3Integral_eq_series`.

4. **Section III.A.1 (`Manuscript_ArXiv.tex`, line 166) — Undefined composite threshold
   $\beta_3^*$**:
   - *Source statement*: Uses $\beta_3^*$ in $\Upsilon_4$ and the high-SNR expansion of $P_1^\infty$
     without defining $\beta_3^*$.
   - *Mathematical issue*: Matching the saturated-EH decoding-success region $\|h_2\|_F^2 >
     \max\{\beta_1, \beta_2\}$ in $\Upsilon_4$ (and likewise in $\chi_2$) requires
     $\beta_3^* = \max\{\beta_1, \beta_2\}$.
   - *Repair*: Explicitly defined as `Papers.arxiv_2410_21020.beta3Star` and used in
     `upsilon4`, `outageProbU1NoDLExact`, `outageProbU1NoDLAsymp`, `chi2`, and `chi2Asymp`.

5. **Section III.A.2 (`Manuscript_ArXiv.tex`, line 168) — Missing $\max\{0, \cdot\}$ guard and
   reversed sign in $P_2^\infty$**:
   - *Source statement*: Writes
     $P_2^\infty = \frac{(m/\Omega_2)^{2m}}{\Gamma(2m+1)} \bigl((P_S \beta_1^*)^{2m} + (P_S \tau_1^*)^{2m} - (P_S \beta_1)^{2m}\bigr) P_S^{-2m}$
     (alongside the non-asymptotic $F_{\|h_2\|_F^2}(\tau_1^*)$ in the middle step), reversing the
     sign on $F_{\|h_2\|_F^2}^\infty(\beta_1) - F_{\|h_2\|_F^2}^\infty(\tau_1^*)$ and omitting the
     $\max\{0, \cdot\}$ guard.
   - *Mathematical issue*: From the exact formula $P_2 = F_{\|h_2\|_F^2}(\beta_1^*) -
     \max\{0, F_{\|h_2\|_F^2}(\beta_1) - F_{\|h_2\|_F^2}(\tau_1^*)\}$, the high-SNR expansion must
     subtract $\max\{0, F_{\|h_2\|_F^2}^\infty(\beta_1) - F_{\|h_2\|_F^2}^\infty(\tau_1^*)\}$.
     Whenever $\beta_1 < \tau_1^*$, the source formula adds $+ F^\infty(\tau_1^*) - F^\infty(\beta_1)$
     instead of $0$, yielding an incorrect leading constant.
   - *Counterexample & repair*: `Papers.arxiv_2410_21020.counterexample_line168_u2Asymp` proves
     at $m = \Omega_2 = \sigma^2 = \gamma_{\mathrm{th}_1} = \gamma_{\mathrm{th}_2} = 1$, $a_1 = 4/5$,
     $a_2 = 1/5$, $\rho = 1/2$, $\eta = 7/10$, $\varpi = \sigma_{\mathrm{SI}}^2 = 0$,
     $P_{\mathrm{th}} = 1/10$ (where $\beta_1 < \tau_1^*$) that the source formula satisfies
     $P_S^{2m} P_2^{\infty,\mathrm{paper}}(P_S) = 19999/50 \neq 200 = \lim_{P_S \to \infty} P_S^{2m} P_2(P_S)$
     and strictly disagrees with `outageProbU2Asymp` at $P_S = 1$. Amended in `outageProbU2Asymp`,
     `outageProbU2Asymp_mul_rpow_eq`, and `tendsto_outageProbU2Exact_div_asymp`.

6. **Section III.A.2 (`Manuscript_ArXiv.tex`, line 173) — Threshold arguments, signs,
   missing guard, and asymptotic approximation in $P_1^\infty$ without direct link**:
   - *Source statement*: For $\nu = m(2 - N) \neq 0$, writes $P_1^\infty = (A + B + D + F) P_S^{-2m}
     + C P_S^0$, evaluating $B$ at $\tau_1$ and $\beta_2$ with reversed sign (instead of $\beta_2$
     and $\beta_1$ with $\max\{0, \cdot\}$ guard and $\tau_2^*$ separation), adding $+ D P_S^{-2m}$
     instead of subtracting $- D P_S^{-2m}$, evaluating $F$ at $\beta_2$ instead of $\beta_1$,
     omitting the $\tau_3^* < \beta_1$ guard on $E, F$, and using
     $F_{\|h_0\|_F^2}^\infty(\gamma_{\mathrm{th}_1}\sigma^2/(\eta P_{\mathrm{th}}))$ inside $C$
     rather than the exact CDF.
   - *Mathematical issue*: From the small-argument expansion $F_{\|h_2\|_F^2}(x) \sim
     \frac{(m x / \Omega_2)^{2m}}{\Gamma(2m+1)}$, $\Upsilon_1$ depends on $\tau_2^* =
     \min\{\tau_1, \beta_1\}$, $\Upsilon_2$ contributes $\max\{0, F^\infty(\beta_2) -
     F^\infty(\beta_1)\}$, $1 - F_{\|h_2\|_F^2}(\beta_3^*)$ contributes $- D P_S^{-2m}$ (with
     exact $F_{\|h_0\|_F^2}$ in $C$, ensuring $P_1(P_S) / P_1^\infty(P_S) \to 1$), and
     $\Upsilon_3^\infty$ integrates over $(\tau_3^*, \beta_1)$ only when $\tau_3^* < \beta_1$
     (note `upsilon3Asymp` matches the subleading $\Upsilon_3^\infty$ integral of lines 169–172,
     which applies $F_{\|h_0\|_F^2}^\infty$ on an $O(1)$ argument at order $O(P_S^{-2m})$).
   - *Counterexample & repair*:
     `Papers.arxiv_2410_21020.counterexample_line173_asymptotic_constants` proves at
     $m = N = \Omega_2 = \Omega_0 = \varpi = \sigma^2 = \gamma_{\mathrm{th}_1} = 1$, $a_1 = 4/5$,
     $a_2 = 1/5$, $\rho = 1/2$, $\eta = 7/10$, $\sigma_{\mathrm{SI}}^2 = 1/10$, $P_{\mathrm{th}} = 4$,
     $P_S = 10$ that the source asymptotic $C$ strictly differs from the exact saturation floor
     $F_{\|h_0\|_F^2}(\gamma_{\mathrm{th}_1}\sigma^2/(\eta P_{\mathrm{th}}))$ and that the source
     formula strictly exceeds `outageProbU1NoDLAsymp`, which is amended to use exact `gammaCDF` in
     $C$ (`tendsto_outageProbU1NoDLAsymp_errorFloor`, `tendsto_outageProbU1NoDLExact_div_asymp`).

7. **Section III.B.1 (`Manuscript_ArXiv.tex`, line 194 and Eq. (8),
   line 200) — Lower limit $\beta_2^*$, non-vanishing of $\chi_1$ (listed as $\chi_1 = 0$), and $\beta_2^*$ versus
   $\beta_3^*$ in Eq. (8)**:
   - *Source statement*: Writes the outer lower integration limit of $\chi_1$ as $\beta_2^* =
     \max\{0, \beta_2\}$, states that $\beta_1 < \beta_2^*$ always holds so $\chi_1 = 0$ identically,
     and uses $\bar{F}_{\|h_2\|_F^2}(\beta_2^*)$ in Eq. (8) (`\label{Equation17}`, line 200) for
     $\chi_2$.
   - *Mathematical issue*: In the linear-EH regime $0 < \|h_2\|_F^2 \le \beta_1$, the condition
     $\gamma_{2,1} > \gamma_{\mathrm{th}_1}$ is equivalent to $\|h_2\|_F^2 > \tau_1$, so the outer
     integration domain of $\chi_1$ is $(\tau_3^*, \beta_1)$ where $\tau_3^* = \max\{0, \tau_1\}$.
     Moreover, $\tau_1 < \beta_1$ (and equivalently $\beta_2 < \beta_1$) holds whenever
     $P_{\mathrm{th}}$ is sufficiently large relative to $\gamma_{\mathrm{th}_1}$, yielding $\chi_1 > 0$.
     In Eq. (8), the saturated-EH decoding-success domain is
     $\|h_2\|_F^2 > \max\{\beta_1, \beta_2\} = \beta_3^*$, not $\|h_2\|_F^2 > \beta_2^*$.
   - *Counterexample & repair*: `Papers.arxiv_2410_21020.counterexample_line194_chi1_nonzero`
     constructs feasible parameters ($a_1 = 4/5, a_2 = 1/5, \rho = 1/2, \eta = 7/10, \varpi = 0,
     \sigma_{\mathrm{SI}}^2 = 0, \sigma^2 = 1, P_S = 1, P_{\mathrm{th}} = 4, \gamma_{\mathrm{th}_1} = 1$)
     where $\beta_2^* = 20/3 < 8 = \beta_1$ and $0 < \chi_1$. Amended in `chi1Integral`,
     `chi1Integral_pos_of_tau1_lt_beta1`, and `chi2` (using `beta3Star`).

8. **Section III.B.1, Eq. (9) (`\label{Equation18}`, `Manuscript_ArXiv.tex`, line 207) — Wrong
   channel index and missing $\sigma^2$ in exponential prefactor of $X_{21}$**:
   - *Source statement*: Prints the leading CDF term of $X_{21}$ as $F_{\|h_0\|_F^2}(\theta_1)$
     and the exponential prefactor as $e^{2m / (a_2 P_S \Omega_1)}$.
   - *Mathematical issue*: The outer integration in $X_{21}$ is over $\|h_1\|_F^2 \in (0, \theta_1)$
     with PDF $f_{\|h_1\|_F^2}$, so the leading term is $F_{\|h_1\|_F^2}(\theta_1)$. Under the
     change of variables $u = a_2 (P_S / 2) y + \sigma^2$, the exponential factor
     $\exp(-(m/\Omega_1) y) = \exp(\frac{2m\sigma^2}{a_2 P_S \Omega_1}) \exp(-\frac{2m u}{a_2 P_S
     \Omega_1})$ carries $\sigma^2$ in the numerator.
   - *Counterexample & repair*:
     `Papers.arxiv_2410_21020.counterexample_eq9_cdf_and_exp_factor` proves both factors
     strictly differ from the true values whenever $\Omega_1 \neq \Omega_0$ and $\sigma^2 \neq 1$.
     Amended in `chi2X21Series` and `chi2X21Integral_eq_series`.

9. **Section III.B.1 (`Manuscript_ArXiv.tex`, line 220) — Subtraction in $\chi_3$ and wrong
   thresholds $(\beta_3, \beta_2)$ in $\chi_4$**:
   - *Source statement*: Writes $\chi_3 = F_{\|h_2\|_F^2}(\tau_2^*) - F_{\|h_1\|_F^2}(\theta_1)$
     and $\chi_4 = (F_{\|h_2\|_F^2}(\beta_3) - F_{\|h_2\|_F^2}(\beta_2))
     F_{\|h_1\|_F^2}(\theta_1)$.
   - *Mathematical issue*: Because $\|h_2\|_F^2$ and $\|h_1\|_F^2$ are independent, the joint
     outage probability $\mathbb{P}(\|h_2\|_F^2 \le \tau_2^*, \|h_1\|_F^2 < \theta_1)$ is the
     **product** $F_{\|h_2\|_F^2}(\tau_2^*) F_{\|h_1\|_F^2}(\theta_1)$. Similarly, in the
     saturated-EH regime $\|h_2\|_F^2 > \beta_1$, decoding $x_1$ at $U_2$ fails when
     $\|h_2\|_F^2 \le \beta_2$, giving probability $\max\{0, F_{\|h_2\|_F^2}(\beta_2) -
     F_{\|h_2\|_F^2}(\beta_1)\} F_{\|h_1\|_F^2}(\theta_1)$ (independent of $\beta_3$ and
     $\gamma_{\mathrm{th}_2}$).
   - *Counterexample & repair*: `Papers.arxiv_2410_21020.counterexample_line220_chi3_chi4`
     demonstrates that both source formulas become strictly negative on valid parameters whereas
     `chi3` and `chi4` are nonnegative probabilities. Amended in `chi3`, `chi4`, and
     `outageProbU1DL_eq_exact`.

10. **Section III.B.2 (`Manuscript_ArXiv.tex`, line 222) — Broken $(\beta_3, \beta_2)$ terms,
    wrong $\beta_2^*$ threshold, omitted $\chi_1^\infty$, and $F_{\|h_0\|_F^2}^\infty$ on an $O(1)$
    argument in $P_1^\infty$ with direct link**:
    - *Source statement*: Writes
      $P_1^\infty = \bigl(F_{\|h_2\|_F^2}^\infty(\tau_2^*) + F_{\|h_2\|_F^2}^\infty(\beta_3) - F_{\|h_2\|_F^2}^\infty(\beta_2)\bigr) F_{\|h_1\|_F^2}^\infty(\theta_1) + \chi_2^\infty$
      with $1 - F_{\|h_2\|_F^2}^\infty(\beta_2^*)$ in $\chi_2^\infty$, omitting $\chi_1^\infty$ and
      substituting $F_{\|h_0\|_F^2}^\infty$ for $F_{\|h_0\|_F^2}$ at the argument
      $\frac{\sigma^2}{\eta P_{\mathrm{th}}}(\gamma_{\mathrm{th}_1} - \beta)$.
    - *Mathematical issue*:
      (i) $(F_{\|h_2\|_F^2}^\infty(\beta_3) - F_{\|h_2\|_F^2}^\infty(\beta_2))
      F_{\|h_1\|_F^2}^\infty(\theta_1)$ becomes strictly negative whenever $\beta_3 < \beta_2$; the
      true $\chi_4^\infty$ term is $\max\{0, F_{\|h_2\|_F^2}^\infty(\beta_2) -
      F_{\|h_2\|_F^2}^\infty(\beta_1)\} F_{\|h_1\|_F^2}^\infty(\theta_1)$.
      (ii) The saturated-EH decoding-success prefactor in $\chi_2^\infty$ is
      $1 - F_{\|h_2\|_F^2}^\infty(\beta_3^*)$ ($\beta_3^* = \max\{\beta_1, \beta_2\}$), not
      $1 - F_{\|h_2\|_F^2}^\infty(\beta_2^*)$ (since $\beta_2^* < \beta_3^*$ when $\beta_2 < \beta_1$).
      (iii) The linear-EH component $\chi_1^\infty$ is omitted (subleading at order
      $O(P_S^{-2m(N+1)})$ relative to $\chi_2^\infty$ at $O(P_S^{-2mN})$).
      (iv) Because $\frac{\sigma^2}{\eta P_{\mathrm{th}}}(\gamma_{\mathrm{th}_1} - \beta)$ is $O(1)$
      rather than $o(1)$ as $P_S \to \infty$ (with $y = t / P_S$ for $t \in (0, T_1)$), replacing
      the exact $F_{\|h_0\|_F^2}$ by $F_{\|h_0\|_F^2}^\infty(z) = \frac{(m z / \Omega_0)^{mN}}{\Gamma(mN+1)}$
      strictly overestimates $F_{\|h_0\|_F^2}$. Consequently, the `F_{‖h₀‖_F²}^∞`-based scaling
      limit $C_{\mathrm{asymp},\infty}$ strictly exceeds the true exact scaling limit
      $C_{\mathrm{exact}}$ (`0 < C_exact < C_asymp_inf`), so
      $P_1(P_S) / P_1^\infty(P_S) \to C_{\mathrm{exact}} / C_{\mathrm{asymp},\infty} < 1$ rather than $1$.
    - *Counterexample & repair*:
      `Papers.arxiv_2410_21020.counterexample_line222_dl_asymptotic_discrepancies` proves at
      $m = N = \Omega_2 = \Omega_1 = \Omega_0 = \sigma^2 = \gamma_{\mathrm{th}_1} = 1$,
      $a_1 = 4/5$, $a_2 = 1/5$, $\rho = 1/2$, $\eta = 7/10$, $\varpi = \sigma_{\mathrm{SI}}^2 = 0$,
      $P_{\mathrm{th}} = 4$, $\gamma_{\mathrm{th}_2} = 1/10$, $P_S = 10$ that
      $\beta_3 < \beta_2 < \beta_1$, $(F_2^\infty(\beta_3) - F_2^\infty(\beta_2)) F_1^\infty(\theta_1) < 0$
      whereas $\max\{0, F_2^\infty(\beta_2) - F_2^\infty(\beta_1)\} F_1^\infty(\theta_1) = 0$,
      $\beta_2^* < \beta_3^*$ with $1 - F_2^\infty(\beta_2^*) \neq 1 - F_2^\infty(\beta_3^*)$, and
      $0 < C_{\mathrm{exact}} < C_{\mathrm{asymp},\infty}$ with
      $P_1(P_S) / P_1^\infty(P_S) \to C_{\mathrm{exact}} / C_{\mathrm{asymp},\infty} \neq 1$.
      The general inequality $0 < C_{\mathrm{exact}} < C_{\mathrm{asymp},\infty}$ is proved in
      `outageProbU1DL_scaling_limit_lt_asymp`, the true exact scaling limit $C_{\mathrm{exact}}$ is
      proved in `tendsto_outageProbU1DL_mul_rpow`, and the repaired algebraic evaluation of the
      `F_{‖h₀‖_F²}^∞`-based `χ₂^∞` / `P_1^∞` expressions (with $\beta_3^*$ and repaired $\chi_4^\infty$)
      is formalized in `chi2Asymp` and `outageProbU1DLAsymp`.

11. **Section III.B.2, Eq. (11) (`\label{Equation28}`, `Manuscript_ArXiv.tex:227`–`232`) —
    Omitted prefactor, incorrect binomial expansion powers, and wrong logarithmic branch index
    $\kappa = 1$**:
    - *Source statement*: Expresses $\chi_2^\infty$ without the factor $(1 -
      F_{\|h_2\|_F^2}^\infty(\beta_3^*))$, prints $(a_1/a_2)^{mN} ((\gamma_{\mathrm{th}_1}
      a_1/a_2 - 1)/\sigma^2)^{mN - p}$ instead of $(a_1/a_2)^p (\gamma_{\mathrm{th}_1} -
      a_1/a_2)^{mN - p} \sigma^{2p}$, and places the logarithmic branch $\ln(\varepsilon_1) -
      \ln(\varepsilon_2)$ at $\kappa = 1$ instead of $\kappa = 0$ (for $\kappa = p - t - 1$).
    - *Mathematical issue*: Expanding $\gamma_{\mathrm{th}_1} - \frac{a_1 (u - \sigma^2)}{a_2 u} =
      (\gamma_{\mathrm{th}_1} - \frac{a_1}{a_2}) + \frac{a_1 \sigma^2}{a_2} u^{-1}$ to the power
      $mN$ gives $\sum_{p=0}^{mN} \binom{mN}{p} (a_1/a_2)^p (\gamma_{\mathrm{th}_1} -
      a_1/a_2)^{mN - p} \sigma^{2p} u^{-p}$, and $\int_{\varepsilon_2}^{\varepsilon_1} u^{t - p}\,du$
      is logarithmic precisely when $t - p = -1$, i.e., $\kappa = p - t - 1 = 0$. Setting the
      logarithmic branch at $\kappa = 1$ causes $(t, p) = (0, 1)$ to evaluate $0/0$ division by
      zero and causes $(t, p) = (0, 2)$ (present for $N \ge 2$) to falsely take the logarithm.
    - *Counterexample & repair*: `Papers.arxiv_2410_21020.counterexample_eq11_chi2Asymp` proves
      $(1 : \mathbb{Z}) - 0 - 1 = 0$, $(2 : \mathbb{Z}) - 0 - 1 = 1$, and at $m = N = 1, P_S = 10$
      shows $0 < \chi_2^\infty < \mathrm{paperEq11LogZero}$, $0 < \chi_2^\infty < \mathrm{paperEq11}$,
      and $\mathrm{paperEq11} \neq \chi_2^\infty$ (counterexample to both the literal Eq. (11) expression
      `paperEq11` and the $\kappa = 0$-branched variant `paperEq11LogZero`). The exact repaired
      algebraic integral identity for `chi2Asymp` is proved in `chi2Asymp_integral_eq`.

12. **Section III.B.2 and Section IV (`Manuscript_ArXiv.tex:235`, `Manuscript_ArXiv.tex:263`) — Claimed
    diversity order of $U_1$ with direct link ($2m(N + 1)$ vs. $2mN$)**:
    - *Source statement*: Claims that the diversity order of $U_1$ with a direct link is
      $2m(N + 1)$ (giving $4, 6, 8$ for $m = 1$ and $N = 1, 2, 3$).
    - *Mathematical issue*: Because $P_{\mathrm{th}}$ is a fixed saturation cap independent of
      $P_S$, $\chi_2 \sim C_{\mathrm{exact}} P_S^{-2mN}$ while $\chi_1, \chi_3, \chi_4 =
      O(P_S^{-2m(N+1)})$. Hence $P_1(P_S) = \Theta(P_S^{-2mN})$ as $P_S \to \infty$, so the true
      diversity order is $\lim_{P_S \to \infty} (-\log P_1(P_S) / \log P_S) = 2mN$ ($2, 4, 6$ for
      $m = 1$ and $N = 1, 2, 3$). Note that the `F_{‖h₀‖_F²}^∞`-based `outageProbU1DLAsymp` also
      scales as $\Theta(P_S^{-2mN})$ (with prefactor $C_{\mathrm{asymp},\infty} > C_{\mathrm{exact}}$)
      and therefore also has diversity order $2mN$.
    - *Counterexample & repair*:
      `Papers.arxiv_2410_21020.counterexample_diversity_order_U1DL` proves under the Section IV
      parameters ($m = 1, N = 2$) that the diversity order converges to $4 \neq 6$. Amended in
      `outageProbU1DLExact_highSNR_bounds`, `diversityOrder_outageProbU1DL`,
      `outageProbU1DLAsymp_highSNR_bounds`, and `diversityOrder_outageProbU1DLAsymp`.

### Minor Notational Typos (Non-Substantive)

- `Manuscript_ArXiv.tex`, line 117: Prints $(1 - \rho)\mathbf{n}_2[n]$ instead of
  $\sqrt{1 - \rho}\,\mathbf{n}_2[n]$ for the information-splitting additive noise variance
  (subsequent SINR expressions at line 118 use the intended $(1 - \rho)\sigma^2$).
- `Manuscript_ArXiv.tex`, line 149: Prose introducing $\Upsilon_3, \Upsilon_4$ copies
  $\gamma_{2,1} < \gamma_{\mathrm{th}_1}, \gamma_{1,1} < \gamma_{\mathrm{th}_1}$ in place of
  $\gamma_{2,1} > \gamma_{\mathrm{th}_1}, \gamma_{1,2} < \gamma_{\mathrm{th}_1}$.
- `Manuscript_ArXiv.tex`, line 168: Omits the `^\infty` superscript on $F(\tau_1^*)$ and includes a
  stray closing parenthesis `)` in the middle step of $P_2^\infty$.
- `Manuscript_ArXiv.tex`, line 203: Prints the change of variables as
  $a_2 \bar{\gamma}/2\,y + 1 = u$ (missing the factor $\sigma^2$) before writing the transformed
  limits $\sigma^2$ and $a_2 (P_S/2)\theta_1 + \sigma^2$ in Eq. (9) (`\label{Equation18}`, line
  210), which correspond to $u = a_2 (P_S/2) y + \sigma^2$.
- `Manuscript_ArXiv.tex`, line 222: Prints $\lambda_1 (\gamma_{\mathrm{th}_1} - \beta)\,dx$ instead of
  $\lambda_1 (\gamma_{\mathrm{th}_1} - \beta)\,dy$ for the integration variable in $\chi_2^\infty$.

## Source & Attribution

- **Title**: *Performance of User-Assisted Nonlinear Energy Harvesting NOMA Network with Alamouti/MRC*
- **Author(s)**: Büşra Demirkol, Oğuz Kucur
- **Copyright**: Copyright © 2024 IEEE
- **Source**: https://arxiv.org/abs/2410.21020 (`arXiv:2410.21020v1`); arXiv eess.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a `sorry`-free Lean 4 formalization of the system model, SINR derivations,
exact outage probability formulas, high-SNR asymptotic expansions, and diversity-order theorems of
Büşra Demirkol and Oğuz Kucur, *Performance of User-Assisted Nonlinear Energy Harvesting NOMA
Network with Alamouti/MRC* (`arXiv:2410.21020v1`), verified entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Twelve mathematical discrepancies in the compiled preprint—including the claimed diversity order
$2m(N + 1)$ versus the true diversity order $2mN$ for $U_1$ with a direct link, the omitted
feasibility constraint $a_2 > 2\phi_1 \gamma_{\mathrm{th}_2}$, the inaccurate $F_{\|h_0\|_F^2}^\infty$
approximation on $O(1)$ arguments in $P_1^\infty$ (both without and with a direct link), and
algebraic/sign/index discrepancies in Eqs. (5), (8)–(9), (11) and lines 131, 166, 168, 173, 194,
220, 222—are formally demonstrated via genuine-carrier counterexamples and replaced by proved
amended theorems in `Papers.arxiv_2410_21020` (detailed in `## Formalization Notes`).

All declarations live in `namespace Papers.arxiv_2410_21020` and are built on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`TauCeti.Probability.nakagamiMeasure`,
`ProbabilityTheory.gammaMeasure`, `TauCeti.regularizedGamma`, `Real.upperIncompleteGamma`,
`Matrix.frobeniusNormedAddCommGroup`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2410_21020.lean` | Root umbrella re-exporting all formalization modules. |
| `Papers/arxiv_2410_21020/ChannelModel.lean` | Section II system model (`RelayMode`, `sinrThreshold`, `pathLossGain`), `2 × 2` Alamouti space-time block code (`alamoutiMatrix`, orthogonality, Frobenius-norm preservation), i.i.d. Nakagami-`m` matrix channel distributions (`IsNakagamiChannel`, Gamma laws, Erlang CDFs, incomplete-Gamma integrals), and piecewise-linear saturated energy harvesting (`harvestedPower`, `harvestedPower_eq_fixedPoint`). |
| `Papers/arxiv_2410_21020/Thresholds.lean` | Received SINR expressions (`sinr21`, `sinr22`, `sinr11`, `sinr12`, `sinr1`), SNR/channel thresholds (`tau1`, `tau2`, `beta1`, `beta2`, `beta3`, `theta1`, `tau1Star`, `tau2Star`, `tau3Star`, `beta1Star`, `beta2Star`, `beta3Star`), and threshold equivalence lemmas across linear and saturated EH regimes. |
| `Papers/arxiv_2410_21020/WithoutDirectLink.lean` | Section III.A.1 exact outage probabilities `P_2` (`outageProbU2_eq_exact`) and `P_1` without direct link (`outageProbU1NoDL_eq_exact`, `upsilon3Integral_eq_series`, `outageProbU1NoDL_eq_series`). |
| `Papers/arxiv_2410_21020/WithoutDirectLinkAsymptotics.lean` | Section III.A.2 repaired high-SNR asymptotics and diversity orders without direct link (`outageProbU2Asymp_mul_rpow_eq`, `tendsto_outageProbU2_mul_rpow`, `tendsto_outageProbU2Exact_div_asymp`, `diversityOrder_outageProbU2`, `upsilon3Asymp_integral_eq`, `tendsto_outageProbU1NoDL_errorFloor`, `tendsto_outageProbU1NoDLAsymp_errorFloor`, `tendsto_outageProbU1NoDLExact_div_asymp`, `diversityOrder_outageProbU1NoDL`). |
| `Papers/arxiv_2410_21020/WithDirectLink.lean` | Section III.B.1 exact outage probability `P_1 = χ₁ + χ₂ + χ₃ + χ₄` with direct-link MRC combining (`outageProbU1DL_eq_exact`, `chi1Integral_pos_of_tau1_lt_beta1`, `chi2X21Integral_eq_series`). |
| `Papers/arxiv_2410_21020/WithDirectLinkAsymptotics.lean` | Section III.B.2 exact high-SNR scaling limit `C_exact` and diversity order `2mN` with direct link (`tendsto_outageProbU1DL_mul_rpow`, `outageProbU1DLExact_highSNR_bounds`, `diversityOrder_outageProbU1DL`), repaired algebraic evaluation of the source's `F_{‖h₀‖_F²}^∞`-based `χ₂^∞`/`P_1^∞` formulas (`chi2Asymp_integral_eq`, `tendsto_chi2Asymp_mul_rpow`, `tendsto_outageProbU1DLAsymp_mul_rpow`, `outageProbU1DLAsymp_highSNR_bounds`, `diversityOrder_outageProbU1DLAsymp`), and strict separation `0 < C_exact < C_asymp_inf` (`outageProbU1DL_scaling_limit_lt_asymp`). |
| `Papers/arxiv_2410_21020/NumericalAndCounterexamples.lean` | Section IV product Nakagami-`m` joint non-vacuity instantiation (`sectionIV_joint_nonvacuity`, `sectionIV_noDL_rates_feasible`) and formal counterexamples (`counterexample_*`) for all mathematical discrepancies in `## Formalization Notes`. |

## Theorem-by-Theorem Correspondence

| Source Location (`arXiv:2410.21020v1`) | Mathematical Result | Lean Declaration (`Papers.arxiv_2410_21020.*`) |
|:--- |:--- |:--- |
| Sec. II, Fig. 1 (`SystemModel.pdf`), Eq. (1) (`\label{Equation1}`, lines 98–118) | Alamouti STBC orthogonality, Frobenius norm preservation, and nonlinear EH fixed-point model $P_R = \min\{P_{\mathrm{th}}, \phi_1 P_S \|h_2\|_F^2\}$ | `alamoutiMatrix_conjTranspose_mul`, `frobeniusNormSq_alamoutiMatrix_mul`, `harvestedPower_eq_fixedPoint` |
| Sec. II, line 131 | Gamma distribution and Erlang finite-sum CDF of $\|h_X\|_F^2$ for i.i.d. Nakagami-$m$ matrix channels (repaired dimensions) | `hasLaw_frobeniusNormSq_of_isNakagamiChannel`, `gammaCDF_nat_eq`, `counterexample_line131_erlang_shape` |
| Sec. III, line 134 & Sec. II, lines 118, 124–129 | Target SINR threshold $\gamma_{\mathrm{th}_l}$, received SINRs $\gamma_{2,1}, \gamma_{2,2}, \gamma_{1,2}$, and threshold equivalences | `sinrThreshold_pos`, `sinr21_gt_iff_of_le_beta1`, `sinr21_gt_iff_of_gt_beta1`, `sinr22_gt_iff_of_le_beta1`, `sinr22_gt_iff_of_gt_beta1`, `sinr12_lt_iff_of_pos_le_beta1`, `sinr12_lt_iff_of_gt_beta1` |
| Sec. III.A.1, line 138 | Exact outage probability $P_2 = F_{\|h_2\|_F^2}(\beta_1^*) - \max\{0, F_{\|h_2\|_F^2}(\beta_1) - F_{\|h_2\|_F^2}(\tau_1^*)\}$ under $a_2 > 2\phi_1 \gamma_{\mathrm{th}_2}$ | `outageProbU2Exact`, `outageProbU2_eq_exact`, `outageProbU2Exact_pos`, `counterexample_line138_infeasible_a2` |
| Sec. III.A.1, Eqs. (3)–(5) (`\label{Equation10}`–`\label{Equation12}`, lines 140–166) | Exact outage probability $P_1 = \Upsilon_1 + \Upsilon_2 + \Upsilon_3 + \Upsilon_4$ without direct link, repaired incomplete-Gamma series for $\Upsilon_3$, and defined $\beta_3^*$ | `outageProbU1NoDLExact`, `outageProbU1NoDL_eq_exact`, `upsilon3Integral_eq_series`, `outageProbU1NoDL_eq_series`, `counterexample_eq5_upsilon3_product_vs_sub` |
| Sec. III.A.2, line 168 | Repaired high-SNR scaling, asymptotic equivalence $P_2 / P_2^\infty \to 1$, and diversity order $2m$ of $U_2$ | `outageProbU2Asymp`, `outageProbU2Asymp_mul_rpow_eq`, `tendsto_outageProbU2_mul_rpow`, `tendsto_outageProbU2Exact_div_asymp`, `diversityOrder_outageProbU2`, `counterexample_line168_u2Asymp` |
| Sec. III.A.2, lines 169–174 | Subleading `Υ₃^∞` integral, repaired asymptotic `P_1^∞` (exact `gammaCDF` saturation floor $C$), $P_1 / P_1^\infty \to 1$, and diversity order $0$ of $U_1$ without direct link | `upsilon3Asymp_integral_eq`, `outageProbU1NoDLAsymp`, `tendsto_outageProbU1NoDL_errorFloor`, `tendsto_outageProbU1NoDLAsymp_errorFloor`, `tendsto_outageProbU1NoDLExact_div_asymp`, `diversityOrder_outageProbU1NoDL`, `counterexample_line173_asymptotic_constants` |
| Sec. II, Eq. (2) (`\label{Equation4}`, lines 120–129) & Sec. III.B.1, line 194 | Direct-link SINR $\gamma_{1,1}$ and MRC combined SINR $\gamma_1 = \gamma_{1,1} + \gamma_{1,2}$ threshold equivalences | `sinr11_lt_iff`, `sinr1_lt_iff_of_pos_le_beta1`, `sinr1_lt_iff_of_gt_beta1` |
| Sec. III.B.1, Eqs. (6)–(10) (`\label{Equation15}`–`\label{Equation19}`, lines 179–220) | Repaired exact outage probability $P_1 = \chi_1 + \chi_2 + \chi_3 + \chi_4$ with direct link (`χ₁` possibly positive, `β₃*` in `χ₂`), repaired `X_{21}` series, and repaired `χ₃`, `χ₄` | `outageProbU1DLExact`, `outageProbU1DL_eq_exact`, `chi1Integral_pos_of_tau1_lt_beta1`, `chi2X21Integral_eq_series`, `counterexample_line194_chi1_nonzero`, `counterexample_eq9_cdf_and_exp_factor`, `counterexample_line220_chi3_chi4` |
| Sec. III.B.2, line 222 & Eq. (11) (`\label{Equation28}`, lines 224–235) | True exact scaling limit $P_S^{2mN} P_1(P_S) \to C_{\mathrm{exact}}$ and diversity order $2mN$; repaired algebraic evaluation of source `χ₂^∞` / `P_1^∞` (`F_{‖h₀‖_F²}^∞`-based limit $C_{\mathrm{asymp},\infty}$); strict bound $0 < C_{\mathrm{exact}} < C_{\mathrm{asymp},\infty}$ (`P_1 / P_1^∞ → C_exact / C_asymp_inf`); refutation of Eq. (11), line 222, and $2m(N+1)$ | `tendsto_outageProbU1DL_mul_rpow`, `outageProbU1DLExact_highSNR_bounds`, `diversityOrder_outageProbU1DL`, `chi2Asymp_integral_eq`, `tendsto_chi2Asymp_mul_rpow`, `tendsto_outageProbU1DLAsymp_mul_rpow`, `outageProbU1DLAsymp_highSNR_bounds`, `diversityOrder_outageProbU1DLAsymp`, `outageProbU1DL_scaling_limit_lt_asymp`, `counterexample_line222_dl_asymptotic_discrepancies`, `counterexample_eq11_chi2Asymp`, `counterexample_diversity_order_U1DL` |
| Sec. IV, lines 237, 263 | Joint non-vacuity instantiation on product Nakagami-$m$ channels with Section IV parameters and rate feasibility | `sectionIV_joint_nonvacuity`, `sectionIV_noDL_rates_feasible` |

## Scope & Verification

- **Axioms**: Every theorem in `Papers.arxiv_2410_21020` depends solely on the standard Lean axioms
  `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`s and zero custom axioms).
- **Refuted & Repaired Source Claims**: Twelve discrepancies in `arXiv:2410.21020v1`—most notably
  the claimed diversity order $2m(N + 1)$ of $U_1$ with a direct link
  (`Papers.arxiv_2410_21020.counterexample_diversity_order_U1DL`, repaired to $2mN$ in
  `diversityOrder_outageProbU1DL` and `diversityOrder_outageProbU1DLAsymp`), the missing feasibility
  condition $a_2 > 2\phi_1 \gamma_{\mathrm{th}_2}$, the non-identically-zero $\chi_1$, inaccurate
  $F_{\|h_0\|_F^2}^\infty$ approximations on $O(1)$ arguments in $P_1^\infty$ (repaired in
  `outageProbU1NoDLAsymp` so $P_1 / P_1^\infty \to 1$, and strictly separated via
  `0 < C_exact < C_asymp_inf` in `outageProbU1DL_scaling_limit_lt_asymp` for the source's
  `F_{‖h₀‖_F²}^∞`-based `outageProbU1DLAsymp`), sign/guard discrepancies in $P_2^\infty, \chi_3, \chi_4$,
  and algebraic/index discrepancies in Eqs. (5), (8)–(9), (11) and line 131—are documented with
  compiling counterexamples and amended theorems in `## Formalization Notes`.
- **Numerical figures**: The analytical parameter configurations and diversity-order claims in
  Section IV are verified in `Papers/arxiv_2410_21020/NumericalAndCounterexamples.lean`; the Monte
  Carlo simulation curves plotted in Figures 2–5 of the source paper are empirical plots rather than
  formal mathematical claims.
