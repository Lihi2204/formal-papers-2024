# Formalization of `arXiv:2405.06123v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Antonio Di Crescenzo and Paola Paraggio, *"Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous birth-death process"* (`arXiv:2405.06123v1`, accepted in *Mathematical Methods in the Applied Sciences*), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Mathematical Coverage

Every mathematical definition, proposition, remark, example, closed-form expression, asymptotic limit, and tabular classification in Sections 2–7 of `Paper-MMAS-arXiv.tex` (`arXiv:2405.06123v1`) is formalized in `namespace Papers.arxiv_2405_06123` (Section 8 presents empirical Twitter/X dataset MSE/RAE curve-fitting tables and plots with no mathematical theorems):

- **Section 2 — Stochastic Model & Kolmogorov Forward System** (`Model.lean`, `KolmogorovKernel.lean`, `CanonicalProcess.lean`): linear birth and inactivation rates, jump probability $\pi(t)$, reachable state space $S_j$, absorbing set $A_j$, two-parameter Markov transition kernel (`IsMarkovTransitionKernel`) with Chapman–Kolmogorov semigroup and infinitesimal rate equations, finite-dimensional Markov property (`IsMarkovProcessWithKernel`), Kolmogorov forward differential equations and initial condition, explicit constructive transition kernel `transKernel` ($K_{j;n,k}(t)$) with uniqueness and total mass $1$, uniform moment bounds, and an unconditional continuous-time Markov path-space probability measure `canonicalMeasure` on `CanonicalSpace := ℝ → ℕ × ℕ` constructed via projective limit extension (`MeasureTheory.projectiveLimitExtension`) inhabiting `IsTwoDimBirthDeathProcess` for all continuous nonnegative rate functions $(\lambda, \mu)$ and $j \in \mathbb{N}$.
- **Section 3 — Bivariate Probability-Generating Function & Extinction** (`GeneratingFunction.lean`, `PGFBranching.lean`): power-series representation, characteristic PDE (Proposition 3.1), one-dimensional specialization at $z_2 = 1$ (Remark 3.1), branching factorization $G_j(z_1, z_2, t) = G_1(z_1, z_2, t)^j$, and absorption probability $p_{A_j}(t) = G_j(0, 1, t)$.
- **Section 4 — Conditional Moments and Adimensional Correlation Index** (`MomentExpectations.lean`, `MixedPGF.lean`, `Moments.lean`, `Characteristics.lean`): conditional means $m_X(t; j)$ and $m_Y(t; j)$ (Proposition 4.1), variances $\mathrm{Var}_X(t; j)$ and $\mathrm{Var}_Y(t; j)$, second moments $m_{2,X}(t; j)$ and $m_{2,Y}(t; j)$ (Proposition 4.2), mixed moment $m_{X\cdot Y}(t; j)$ (Proposition 4.3), Fano factors, coefficients of variation, and the adimensional correlation index $r(t; j)$ (Definition 4.1) together with its covariance-sign trichotomy ($r < 1$, $r = 1$, $r > 1$).
- **Section 5 — Time-Homogeneous (Constant) Intensities** (`ConstantPGF.lean`, `ConstantMoments.lean`, `ConstantCorrelation.lean`): characteristic roots $\xi_{1,2}(z_2)$, closed-form PGF, long-time outbreak-size ballot/Catalan distribution, absorption probability and large-time limit, Example 5.1 for $p_{0,1}(t)$, moments, dispersion regimes, Table 1 mean comparisons, covariance, Pearson correlation, correlation index $r(t; j)$, unique sign-change time $t^*$, and asymptotic limits.
- **Section 6 — Proportional Time-Inhomogeneous Intensities** (`ProportionalRates.lean`, `ProportionalMoments.lean`): closed-form PGF under $\lambda(t) = \rho\mu(t)$ in terms of cumulative inactivity intensity $M(t)$, absorption probability and finite-/infinite-$M$ limits, Example 6.1 for $p_{0,1}(t)$, periodic cosine inactivity rate analysis, conditional moments, convexity/concavity of $m_Y(t; j)$, Table 2 mean comparisons, and correlation index $r(t; j)$.
- **Section 7 — Sigmoidal Growth-Curve Special Cases** (`SpecialCasesX.lean`, `SpecialCasesXKorf.lean`, `SpecialCasesXLogistic.lean`, `SpecialCasesY.lean`, `SpecialCasesYMitscherlich.lean`): complete analysis of Cases (i)–(vi) for $m_X(t; j)$ (classical Gompertz, generalized Gompertz, classical logistic, extended logistic, multisigmoidal logistic, modified Korf) and Cases (I)–(II) for $m_Y(t; j)$ (classical Korf, Mitscherlich), covering Tables 3, 4, 5, and 6.

Typographical and domain-condition discrepancies identified in the source text and tables are amended in the main theorems and refuted via explicit canonical-process counterexamples documented in [Formalization Notes](#formalization-notes).

## Module Structure

- [`Papers/arxiv_2405_06123/Model.lean`](Papers/arxiv_2405_06123/Model.lean) — transition rates, state spaces $S_j, A_j$, `IsMarkovTransitionKernel`, `IsMarkovProcessWithKernel`, `IsTwoDimBirthDeathProcess`, and Kolmogorov forward equations.
- [`Papers/arxiv_2405_06123/KolmogorovKernel.lean`](Papers/arxiv_2405_06123/KolmogorovKernel.lean) — explicit two-parameter Markov transition kernel `transKernel` ($K_{j;n,k}(t)$ at $s = 0$), Chapman–Kolmogorov semigroup law, uniqueness, total mass $1$, and moment bounds.
- [`Papers/arxiv_2405_06123/CanonicalProcess.lean`](Papers/arxiv_2405_06123/CanonicalProcess.lean) — canonical path space `CanonicalSpace` and projective-limit Markovian probability measure `canonicalMeasure`.
- [`Papers/arxiv_2405_06123/GeneratingFunction.lean`](Papers/arxiv_2405_06123/GeneratingFunction.lean) — bivariate PGF power series and characteristic PDEs.
- [`Papers/arxiv_2405_06123/PGFBranching.lean`](Papers/arxiv_2405_06123/PGFBranching.lean) — branching identity $G_j = G_1^j$ and absorption probability $p_{A_j}(t)$.
- [`Papers/arxiv_2405_06123/MomentExpectations.lean`](Papers/arxiv_2405_06123/MomentExpectations.lean) — factorial and mixed moment extraction from PGF derivatives.
- [`Papers/arxiv_2405_06123/MixedPGF.lean`](Papers/arxiv_2405_06123/MixedPGF.lean) — auxiliary integral functions $\eta(t), \phi_X(t), \phi_Y(t), \gamma(t)$.
- [`Papers/arxiv_2405_06123/Moments.lean`](Papers/arxiv_2405_06123/Moments.lean) — general time-inhomogeneous formulas for $m_X(t; j)$, $\mathrm{Var}_X(t; j)$, and $m_Y(t; j)$.
- [`Papers/arxiv_2405_06123/Characteristics.lean`](Papers/arxiv_2405_06123/Characteristics.lean) — general formulas for $m_{2,Y}(t; j)$, $m_{X\cdot Y}(t; j)$, Fano factors, coefficients of variation, and $r(t; j)$.
- [`Papers/arxiv_2405_06123/ConstantPGF.lean`](Papers/arxiv_2405_06123/ConstantPGF.lean) — Section 5 closed-form PGF, outbreak-size ballot limits, absorption probability, and Example 5.1 ($p_{0,1}(t)$).
- [`Papers/arxiv_2405_06123/ConstantMoments.lean`](Papers/arxiv_2405_06123/ConstantMoments.lean) — Sections 5.1–5.2 moments, dispersion, Table 1 comparisons, and counterexamples.
- [`Papers/arxiv_2405_06123/ConstantCorrelation.lean`](Papers/arxiv_2405_06123/ConstantCorrelation.lean) — Section 5.3 covariance, Pearson correlation, index $r(t; j)$, and counterexamples.
- [`Papers/arxiv_2405_06123/ProportionalRates.lean`](Papers/arxiv_2405_06123/ProportionalRates.lean) — Section 6 proportional-rate PGF, absorption, $X(t)$ moments, and counterexamples.
- [`Papers/arxiv_2405_06123/ProportionalMoments.lean`](Papers/arxiv_2405_06123/ProportionalMoments.lean) — Sections 6.2–6.3 $Y(t)$ moments, Table 2 comparisons, index $r(t; j)$, and counterexamples.
- [`Papers/arxiv_2405_06123/SpecialCasesX.lean`](Papers/arxiv_2405_06123/SpecialCasesX.lean) — Section 7 Cases (i) Gompertz and (ii) generalized Gompertz.
- [`Papers/arxiv_2405_06123/SpecialCasesXKorf.lean`](Papers/arxiv_2405_06123/SpecialCasesXKorf.lean) — Section 7 Cases (v) multisigmoidal logistic and (vi) modified Korf.
- [`Papers/arxiv_2405_06123/SpecialCasesXLogistic.lean`](Papers/arxiv_2405_06123/SpecialCasesXLogistic.lean) — Section 7 Cases (iii) classical logistic and (iv) extended logistic.
- [`Papers/arxiv_2405_06123/SpecialCasesY.lean`](Papers/arxiv_2405_06123/SpecialCasesY.lean) — Section 7 Case (I) classical Korf model for $m_Y(t; j)$.
- [`Papers/arxiv_2405_06123/SpecialCasesYMitscherlich.lean`](Papers/arxiv_2405_06123/SpecialCasesYMitscherlich.lean) — Section 7 Case (II) Mitscherlich model for $m_Y(t; j)$.

Reusable library foundations added in `PaperLib/`:
- [`PaperLib/Probability/Moments/FanoFactor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/FanoFactor.lean) — `ProbabilityTheory.fanoFactor` and dispersion regimes (`IsUnderdispersed`, `IsEquidispersed`, `IsOverdispersed`).
- [`PaperLib/Probability/Moments/JointGeneratingFunction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/JointGeneratingFunction.lean) — `ProbabilityTheory.jointPgf` for pairs of $\mathbb{N}$-valued random variables.

## Formalization Notes

All items below record typographical or domain-condition discrepancies found in the compiled LaTeX source `Paper-MMAS-arXiv.tex` (`arXiv:2405.06123v1`) under all standing hypotheses of the paper ($\lambda(t), \mu(t) > 0$, $j \in \mathbb{N}$ with $j \ge 1$, and $\rho > 1$ in Section 7). Each discrepancy is accompanied by a machine-checked counterexample theorem on the canonical two-dimensional birth-death process (`Papers.arxiv_2405_06123.CanonicalSpace`) proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the amended theorem used in the formalization.

---

### Section 5: Time-Homogeneous (Constant) Intensities ($\lambda, \mu > 0$)

1. **Limit of $\mathrm{Var}_X(t; j)$ as $t \to +\infty$ when $\lambda = \mu$ (`Paper-MMAS-arXiv.tex:646`)**
   - **Source statement:** Lists $\lim_{t \to +\infty} \mathrm{Var}_X(t; j) = 0$ for $\lambda \le \mu$.
   - **Discrepancy:** For $\lambda = \mu > 0$ and $j \ge 1$, $\mathrm{Var}_X(t; j) = 2 j \mu t \to +\infty$ as $t \to +\infty$.
   - **Formalization:** Amended in `Papers.arxiv_2405_06123.tendsto_varX_const_atTop_of_eq` (with `<` in `tendsto_varX_const_atTop_of_lt`); refuted at $\lambda = \mu = 1, j = 1$ in `Papers.arxiv_2405_06123.erratum_varX_limit_eq_counterexample`.

2. **Underdispersion threshold for $X(t)$ (`Paper-MMAS-arXiv.tex:670-675`)**
   - **Source statement:** States $D_X(t; j) < 1$ for $t < \log\frac{2\lambda}{\lambda - \mu}$ when $\lambda \ne \mu$ (and $t < \frac{1}{2\mu}$ when $\lambda = \mu$).
   - **Discrepancy:** Since $D_X(t; j) = \frac{\lambda + \mu}{\lambda - \mu}(e^{(\lambda - \mu)t} - 1)$, solving $D_X(t; j) < 1$ yields $e^{(\lambda - \mu)t} < \frac{2\lambda}{\lambda + \mu}$, i.e., $t < \frac{1}{\lambda - \mu} \log\frac{2\lambda}{\lambda + \mu}$ when $\lambda \ne \mu$ (the denominator inside the logarithm is $\lambda + \mu$ rather than $\lambda - \mu$, and the prefactor $\frac{1}{\lambda - \mu}$ is required so that the inequality holds for both $\lambda > \mu$ and $0 < \lambda < \mu$).
   - **Formalization:** Amended in `Papers.arxiv_2405_06123.isUnderdispersed_X_const_iff`; refuted at $\lambda = 2, \mu = 1, j = 1, t = 1$ in `Papers.arxiv_2405_06123.erratum1_underdispersion_counterexample`.

3. **Limit of $\sigma_X(t; j)$ as $t \to +\infty$ when $\lambda < \mu$ (`Paper-MMAS-arXiv.tex:691`)**
   - **Source statement:** Lists $\lim_{t \to +\infty} \sigma_X(t; j) = 0$ for $\lambda < \mu$.
   - **Discrepancy:** Since $\sigma_X(t; j) = \sqrt{\frac{\lambda + \mu}{j(\mu - \lambda)}(e^{(\mu - \lambda)t} - 1)}$, when $\lambda < \mu$ and $j \ge 1$ we have $\sigma_X(t; j) \to +\infty$ as $t \to +\infty$.
   - **Formalization:** Amended in `Papers.arxiv_2405_06123.tendsto_cvX_const_atTop_of_lt`; refuted at $\lambda = 1, \mu = 2, j = 1$ in `Papers.arxiv_2405_06123.erratum2_cvX_limit_lt_counterexample`.

4. **Sign comparison $m_X(t; j) > m_Y(t; j)$ in Table 1 (`Paper-MMAS-arXiv.tex:725`, `739`, Table 1)**
   - **Source statement:** Row 1 of Table 1 (`0 < \lambda < \mu`) states $m_X(t; j) > m_Y(t; j) \iff t > \widetilde t$, where $\widetilde t = \frac{1}{\lambda - \mu}\log\frac{\mu}{2\mu - \lambda} > 0$.
   - **Discrepancy:** At $t = 0 < \widetilde t$, $m_X(0; j) = j > 0 = m_Y(0; j)$, whereas as $t \to +\infty$, $m_X(t; j) \to 0 < \frac{j\mu}{\mu - \lambda} = \lim_{t \to +\infty} m_Y(t; j)$. The equivalence for $0 < \lambda < \mu$ is $m_X(t; j) > m_Y(t; j) \iff t < \widetilde t$ (matching the prose on line 725).
   - **Formalization:** Amended in `Papers.arxiv_2405_06123.meanY_lt_meanX_const_iff_of_lt_two_mul`; refuted at $\lambda = 1, \mu = 2, j = 1, t = 0$ in `Papers.arxiv_2405_06123.erratum3_table1_counterexample`.

5. **Closed-form expression for $\sigma_Y(t; j)$ when $\lambda \ne \mu$ (`Paper-MMAS-arXiv.tex:798`)**
   - **Source statement:** Writes $e^{(\lambda-\mu)t}(\mu-\lambda)(\lambda(4\mu t - 1)\lambda - \mu)$ inside the numerator of $\sigma_Y(t; j)$.
   - **Discrepancy:** Comparing with $\mathrm{Var}_Y(t; j)$ on line 763, the inner factor contains a spurious trailing $\lambda$ (reading $\lambda(4\mu t - 1)\lambda - \mu$ instead of $\lambda(4\mu t - 1) - \mu$).
   - **Formalization:** Amended in `Papers.arxiv_2405_06123.cvY_const_ne` and `Papers.arxiv_2405_06123.cvY_const`; refuted at $\lambda = 2, \mu = 1, j = 1, t = 1$ in `Papers.arxiv_2405_06123.erratum4_cvY_counterexample`.

6. **Covariance factor $\mathcal{C}(t)$ (`Paper-MMAS-arXiv.tex:826-827`)**
   - **Source statement:** Defines $\mathcal{C}(t) = e^{(\lambda-\mu)t}\frac{e^{(\lambda-\mu)t}(\lambda+\mu) - (\lambda+\mu+2\lambda(\lambda-\mu))t}{(\lambda-\mu)^2}$ for $\lambda \ne \mu$, and $\mathcal{C}(t) = \mu t - 1$ for $\lambda = \mu$.
   - **Discrepancy:** For $\lambda \ne \mu$, the subtracted term is $(\lambda + \mu) + 2\lambda(\lambda - \mu)t$ (only $2\lambda(\lambda-\mu)$ is multiplied by $t$, matching $m_{X\cdot Y} - m_X m_Y$ from line 816); for $\lambda = \mu$, $\mathcal{C}(t) = t(\mu t - 1)$ (missing the outer factor $t$, so $\mathrm{Cov}(0; j) = 0$).
   - **Formalization:** Amended in `Papers.arxiv_2405_06123.covXY_const_ne` and `Papers.arxiv_2405_06123.covXY_const_eq`; refuted at $\lambda = 2, \mu = 1, j = 1, t = 2$ and $\lambda = \mu = 1, j = 1, t = 2$ in `Papers.arxiv_2405_06123.erratum5_covXY_ne_counterexample` and `Papers.arxiv_2405_06123.erratum5_covXY_eq_counterexample`.

7. **Correlation coefficient $\mathrm{Corr}(t; j)$ when $\lambda \ne \mu$ (`Paper-MMAS-arXiv.tex:836`)**
   - **Source statement:** Writes $\left[(\lambda+\mu)(e^{(\lambda-\mu)t}-1) - 2(\lambda-\mu)t\right]\sqrt{\frac{\mu e^{(\lambda-\mu)t}}{(\lambda+\mu)(\alpha_1(t)+\alpha_2(t))}}$ for $\mathrm{Corr}(t; j)$.
   - **Discrepancy:** The front bracket omits the factor $\lambda$ on the linear term, reading $-2(\lambda-\mu)t$ instead of $-2\lambda(\lambda-\mu)t$ (matching the numerator of $\mathcal{C}(t)$ and causing the printed expression to exceed $1$ at $\lambda = 2, \mu = 1, j = 1, t = 1$); the square-root factor $\sqrt{\frac{\mu e^{(\lambda-\mu)t}}{(\lambda+\mu)(\alpha_1(t)+\alpha_2(t))}}$ is unchanged.
   - **Formalization:** Amended in `Papers.arxiv_2405_06123.corrXY_const_ne`; refuted at $\lambda = 2, \mu = 1, j = 1, t = 1$ in `Papers.arxiv_2405_06123.erratum6_corrXY_counterexample`.

8. **Limit of $\mathrm{Corr}(t; j)$ as $t \to +\infty$ when $\lambda = \mu$ (`Paper-MMAS-arXiv.tex:859`)**
   - **Source statement:** States $\lim_{t \to +\infty} \mathrm{Corr}(t; j) = \frac{\sqrt{3}}{3}$ for $\lambda = \mu$.
   - **Discrepancy:** From $\mathrm{Corr}(t; j) = \frac{\sqrt{3}(\mu t - 1)}{\sqrt{6 - 6\mu t + 4\mu^2 t^2}}$ (line 837), dividing numerator and denominator by $\mu t$ gives $\lim_{t \to +\infty} \mathrm{Corr}(t; j) = \frac{\sqrt{3}}{2}$.
   - **Formalization:** Amended in `Papers.arxiv_2405_06123.tendsto_corrXY_const_atTop_of_eq`; refuted at $\lambda = \mu = 1, j = 1$ in `Papers.arxiv_2405_06123.erratum_corrXY_limit_eq_counterexample`.

9. **Initial derivative $\left.\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Cov}(t; j)\right|_{t \to 0}$ (`Paper-MMAS-arXiv.tex:869`)**
   - **Source statement:** Claims $\left.\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Cov}(t; j)\right|_{t \to 0} < 0$ when $\mu \le 1/2$ or ($\mu > 1/2$ and $\lambda < \mu(2\mu+1)/(2\mu-1)$), and $> 0$ otherwise.
   - **Discrepancy:** Direct differentiation at $t = 0$ yields $\left.\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Cov}(t; j)\right|_{t = 0^+} = -j\mu < 0$ for all $\lambda, \mu > 0$ and $j \ge 1$ (since $\mathrm{Cov}(t; j) = -j\mu t + O(t^2)$).
   - **Formalization:** Amended in `Papers.arxiv_2405_06123.derivWithin_covXY_const_zero` and `Papers.arxiv_2405_06123.derivWithin_covXY_const_zero_neg`; refuted at $\lambda = 4, \mu = 1, j = 1$ in `Papers.arxiv_2405_06123.erratum7_covXY_deriv_zero_counterexample`.

---

### Section 6: Proportional Time-Inhomogeneous Intensities ($\lambda(t) = \rho\mu(t)$, $\rho > 0$)

10. **Closed-form PGF $G_j(z_1, z_2, t)$, absorption probability $p_{A_j}(t)$, and Example 6.1 $p_{0,1}(t)$ (`Paper-MMAS-arXiv.tex:921`, `937`, `946`, `966`, Section 6)**
    - **Source statement:** In the $\rho \ne 1$ branches, writes $\exp((\xi_2 - \xi_1) M(t))$ in $G_j$, $\left(\frac{e^{\frac{\rho-1}{\rho}M(t)} - 1}{\rho e^{\frac{\rho-1}{\rho}M(t)} - 1}\right)^j$ in $p_{A_j}(t)$ (and its finite-$M$ limit), and $\frac{1 - e^{-\frac{1+\rho}{\rho}M(t)}}{1+\rho}$ in Example 6.1 ($p_{0,1}(t)$) (also stating $(X(0), Y(0)) = (0, 1)$ absorbed in $(1, 0)$ for $(1, 0) \to (0, 1)$).
    - **Discrepancy:** With $\lambda(t) = \rho\mu(t)$, the characteristic exponent is $\int_0^t \lambda(\tau)(\xi_2 - \xi_1)\,\mathrm{d}\tau = \rho(\xi_2 - \xi_1) M(t)$ rather than $(\xi_2 - \xi_1) M(t)$ (note $\xi_2 - \xi_1 = \frac{\sqrt{(\rho+1)^2 - 4 z_2 \rho}}{\rho}$ divides by $\rho$, so $\rho(\xi_2 - \xi_1) = \sqrt{(\rho+1)^2 - 4 z_2 \rho}$). Consequently, $p_{A_j}(t) = \left(\frac{e^{(\rho-1)M(t)} - 1}{\rho e^{(\rho-1)M(t)} - 1}\right)^j$ for $\rho \ne 1$, and $p_{0,1}(t) = \frac{1 - e^{-(\rho+1)M(t)}}{\rho+1}$ for $j = 1$ (consistent with Section 5 when $\mu(t) \equiv \mu$ and $\rho = \lambda/\mu$).
    - **Formalization:** Amended in `Papers.arxiv_2405_06123.bivariatePGF_prop`, `absorptionProb_prop`, `tendsto_absorptionProb_prop_of_tendsto`, and `stateProb_zero_one_prop`; refuted at $\rho = 2, \mu \equiv 1, j = 1, t = 1$ in `Papers.arxiv_2405_06123.erratum_prop_pgf_and_absorption_counterexample` and `Papers.arxiv_2405_06123.erratum_prop_stateProb_zero_one_counterexample`.

11. **Sign comparison $m_X(t; j) > m_Y(t; j)$ in Table 2 (`Paper-MMAS-arXiv.tex:1059`, Table 2)**
    - **Source statement:** Row 1 (`0 < \rho < 1`) states $m_X(t; j) > m_Y(t; j) \iff M(t) > \frac{1}{\rho - 1}\log\left(\frac{1}{2 - \rho}\right)$.
    - **Discrepancy:** Because $\rho - 1 < 0$ when $0 < \rho < 1$, dividing by $\rho - 1$ reverses the inequality: $m_X(t; j) > m_Y(t; j) \iff M(t) < \frac{1}{\rho - 1}\log\left(\frac{1}{2 - \rho}\right)$ (in particular, at $t = 0$, $M(0) = 0$ and $m_X(0; j) = j > 0 = m_Y(0; j)$).
    - **Formalization:** Amended in `Papers.arxiv_2405_06123.meanX_gt_meanY_iff_prop`; refuted at $\rho = 1/2, \mu \equiv 1, j = 1, t = 3$ in `Papers.arxiv_2405_06123.erratum_prop_table2_counterexample`.

12. **Limit of $m_{2,Y}(t; j)$ as $M(t) \to +\infty$ when $\rho < 1$ (`Paper-MMAS-arXiv.tex:1085`)**
    - **Source statement:** States $\lim_{t \to +\infty} m_{2,Y}(t; j) = \frac{j(j(\rho-1) + (3 - 5\rho)\rho)}{(\rho - 1)^3}$ for $\rho < 1$.
    - **Discrepancy:** Evaluating the closed-form second moment $m_{2,Y}(t; j)$ (line 1071) as $e^{(\rho-1)M(t)} \to 0$ gives $\frac{-j(\rho+1-2j)}{(\rho-1)^2} - \frac{j(1 + j(\rho-1) + \rho)}{(\rho-1)^3} = \frac{j(j(\rho-1) - \rho(\rho+1))}{(\rho-1)^3} = \frac{j(\rho(\rho+1) + j(1-\rho))}{(1-\rho)^3}$ (the paper's expression gives $2 < 4 = (\lim m_Y)^2$ at $\rho = 1/2, j = 1$).
    - **Formalization:** Amended in `Papers.arxiv_2405_06123.tendsto_meanY_secondMomentY_prop_atTop`; refuted at $\rho = 1/2, \mu \equiv 1, j = 1$ in `Papers.arxiv_2405_06123.erratum_prop_secondMomentY_limit_counterexample`.

13. **Correlation index $r(t; j)$ and its limits (`Paper-MMAS-arXiv.tex:1106`, `1119`, `1122`)**
    - **Source statement:** Writes $r(t; j) = 1 + \frac{1}{j} + \frac{2}{\rho-1} - \frac{2M(t)\rho}{j(e^{(\rho-1)M(t)}-1)}$ for $\rho \ne 1$, $\lim_{t \to +\infty} r(t; j) = 1 + \frac{1}{j} + \frac{2}{\rho-1}$ for $\rho > 1$, and claims $r(0, j) > 1$ when $\rho > 1$.
    - **Discrepancy:** Dividing $m_{X\cdot Y}(t; j)$ (line 1095) by $m_X(t; j) m_Y(t; j)$ gives $r(t; j) = 1 + \frac{1}{j} + \frac{2}{j(\rho-1)} - \frac{2M(t)\rho}{j(e^{(\rho-1)M(t)}-1)}$ (missing $1/j$ in the $\frac{2}{\rho-1}$ term and its $t \to +\infty$ limit). Moreover, as $t \to 0^+$ (when $M(t) \to 0^+$), $\lim_{t \to 0^+} r(t; j) = 1 - \frac{1}{j} \le 1$ for all $\rho > 0$ and $j \ge 1$ (specifically $< 1$ for $j \ge 2$ and $= 0 < 1$ for $j = 1$; at $t = 0$ literally, $m_Y(0; j) = 0$).
    - **Formalization:** Amended in `Papers.arxiv_2405_06123.corrIndex_prop`, `tendsto_mixedMoment_corrIndex_prop_atTop`, and `tendsto_corrIndex_prop_nhdsGT_zero`; refuted at $\rho = 2, \mu \equiv 1, j = 2$ and $\rho = 2, \mu \equiv 1, j = 1$ in `Papers.arxiv_2405_06123.erratum_prop_corrIndex_counterexample` and `Papers.arxiv_2405_06123.erratum_prop_corrIndex_rightLimit_counterexample`.

---

### Section 7: Sigmoidal Growth-Curve Special Cases ($\rho > 1$)

### Case (i): Classical Gompertz (`Paper-MMAS-arXiv.tex:1164`, `1176-1177`, `1202-1204`, `1286-1289`, `1325-1326`, `1337`, `1347`, Tables 3, 5, 6)

14. **Gompertz Table 3, Table 5, and Table 6 formulas**
    - **Table 3 (`m_X > m_Y` threshold, L1164):** States $\widetilde t = -\frac{1}{\beta}(1 - \frac{1}{\alpha}\log(\rho - 2))$ for $1 < \rho < 2$ (where $\log(\rho - 2)$ is undefined for $\rho \le 2$!) and $0$ otherwise; the true threshold for $1 < \rho < 2$ is $\widetilde t = -\frac{1}{\beta}\log\left(1 - \frac{1}{\alpha}\log\frac{1}{2-\rho}\right)$ when $\alpha > \log\frac{1}{2-\rho}$, and $0$ otherwise (`Papers.arxiv_2405_06123.meanX_gt_meanY_gompertz`, refuted in `erratum_gompertz_mean_comparison_counterexample`).
    - **Table 3 (underdispersion, L1176-1177):** Writes $\log 2 + \log(1 + \rho)$ instead of $\log\frac{2}{1+\rho}$ in the denominator of $\widetilde t$ (`Papers.arxiv_2405_06123.isUnderdispersed_X_gompertz`, refuted in `erratum_gompertz_underdispersion_counterexample`).
    - **Table 3 & prose ($\operatorname{sgn}(\mathrm{Corr}(t; j))$, L1164, L1202, L1204):** Claims $\mathrm{Corr}(t; j) > 0$ (and $r(t; j) > 1$) for all $t \ge 0$; at $t = 0$, $\mathrm{Cov}(0; j) = 0$ and $\lim_{t \to 0^+} r(t; j) = 1 - \frac{1}{j} < 1$ for $j \ge 2$ (`erratum_gompertz_corr_sign_counterexample`).
    - **Table 5 ($\alpha \to 0, \alpha \to +\infty, \beta \to 0, \beta \to +\infty$, L1286-1289):** Lists $\mathrm{Var}_Y \to \mathcal{V}_{1,2}(t)$ as $\alpha \to 0$ (actually $0$), $\mathrm{Var}_Y \to 0$ as $\alpha \to +\infty$ (actually $+\infty$), $r \to 1 + 1/j$ as $\alpha \to 0$ and $\beta \to 0$ (actually $1 - 1/j$), and $\mathrm{Var}_Y \to +\infty$ as $\beta \to +\infty$ (actually finite $\mathcal{V}_{1,1}(j)$) (`Papers.arxiv_2405_06123.tendsto_gompertz_nhdsGT_zero_alpha`, `tendsto_gompertz_atTop_alpha`, `tendsto_gompertz_nhdsGT_zero_beta`, `tendsto_gompertz_atTop_beta`, refuted in `erratum_gompertz_table5_param_counterexamples`).
    - **Table 6 ($\mathcal{V}_{1,1}, \mathcal{V}_{1,2}, \mathcal{C}_{1,1}, \mathcal{R}_{1,1}$, L1325-1326, L1337, L1347):** Typographical swaps between $(\alpha, \rho)$ and $(j, t)$ in the limit expressions (`Papers.arxiv_2405_06123.tendsto_gompertz_atTop_t`, refuted in `erratum_gompertz_table6_counterexamples`).

### Case (ii): Generalized Gompertz (`Paper-MMAS-arXiv.tex:1165`, `1179-1181`, `1338`, Tables 3, 6)

15. **Generalized Gompertz Table 3 and Table 6 formulas**
    - **Table 3 (`m_X > m_Y`, L1165):** States $\widetilde t = 0$ if $\rho > 2$ and $+\infty$ otherwise; for $1 < \rho < 2$, $m_X(t; j) > m_Y(t; j)$ holds on $[0, \widetilde t)$ when $Ab > \log\frac{1}{2-\rho}$ (and for all $t \ge 0$ when $Ab \le \log\frac{1}{2-\rho}$) (`Papers.arxiv_2405_06123.meanX_gt_meanY_genGompertz`, refuted in `erratum_genGompertz_mean_comparison_counterexample`).
    - **Table 3 (underdispersion, L1179-1180):** Reverses the inequality direction on $\widetilde t$ (`Papers.arxiv_2405_06123.isUnderdispersed_X_genGompertz`, refuted in `erratum_genGompertz_underdispersion_counterexample`).
    - **Table 3 ($\sigma_X(t; j)$, L1181):** Writes $\sqrt{\frac{j(\rho+1)}{\rho-1}(1 - \exp\frac{Abt}{b+t})}$ (negative radicand for $t > 0$ and $j$ in numerator instead of denominator); the amended formula is $\sqrt{\frac{\rho+1}{j(\rho-1)}(1 - \exp(-\frac{Abt}{b+t}))}$ (`Papers.arxiv_2405_06123.cvX_genGompertz`, refuted in `erratum_genGompertz_cvX_counterexample`).
    - **Table 6 ($\mathcal{C}_{2,1}(j)$, L1338):** Prints $2^{Ab}$ instead of $e^{Ab}$ and includes a spurious $2j$ term (`Papers.arxiv_2405_06123.tendsto_genGompertz_atTop_t`, refuted in `erratum_genGompertz_C21_counterexample`).

### Case (iii): Classical Logistic (`Paper-MMAS-arXiv.tex:1166`, `1183`, `1201`, `1296-1299`, `1328`, `1349`, Tables 3, 5, 6)

16. **Classical Logistic Table 3, Table 5, and Table 6 formulas**
    - **Table 3 (`m_X > m_Y`, L1166):** Writes $t \ge \widetilde t$ instead of $t < \widetilde t$ in the $1 < \rho < 2, C > \frac{j}{2-\rho}$ branch (`Papers.arxiv_2405_06123.meanX_gt_meanY_logistic`, refuted in `erratum_logistic_mean_comparison_counterexample`).
    - **Table 3 (underdispersion, L1183):** Prints $\log\frac{(C-j)(\rho-1)}{\rho(C-j)+C+j}$ (negative for $C > j, \rho > 1$); the true threshold is $\widetilde t = \frac{1}{r}\log\frac{(C-j)(\rho+1)}{C(\rho+1) - j(\rho-1)}$ when $C > \frac{2j}{\rho+1}$ (`Papers.arxiv_2405_06123.isUnderdispersed_X_logistic`, refuted in `erratum_logistic_underdispersion_counterexample`).
    - **L1201, Table 5 (L1296, L1298, L1299), and Table 6 ($\mathcal{V}_{3,1}, \mathcal{R}_{3,1}$, L1328, L1349):** $\mathrm{Var}_Y(t; j)$ converges to a finite limit as $t \to +\infty$ and $r \to +\infty$ (not $+\infty$) and to $0$ as $r \to 0^+$ (not $\frac{j(1+\rho+j(\rho-1))}{(\rho-1)^3}$); $\mathcal{V}_{3,1}$ has $e^{2rt}$ coefficient $\rho + 1$ rather than $2 - j + \rho(2 + j)$; and $\mathcal{R}_{3,1}(j) = 1 + \frac{1+\rho}{j(\rho-1)} - \frac{2\rho\log(C/j)}{(\rho-1)(C-j)}$ (`Papers.arxiv_2405_06123.tendsto_logistic_atTop_t`, `tendsto_logistic_atTop_r`, `tendsto_logistic_nhdsGT_zero_r`, `tendsto_logistic_atTop_C`; refuted in `erratum_logistic_varY_and_R31_counterexamples` and `erratum_logistic_V31_counterexample`).

### Case (iv): Extended Logistic (`Paper-MMAS-arXiv.tex:1155`, `1303`, Table 3, Table 5)

17. **Extended Logistic $M^{(el)}(t)$ and $N \to +\infty$ limit**
    - **Table 3 formula for $M^{(el)}(t)$ (`Paper-MMAS-arXiv.tex:1155`):** Prints $N(\varepsilon - 1) - 2\varepsilon j$ in the second numerator term instead of $2\varepsilon j + N - \varepsilon N = N(1 - \varepsilon) + 2\varepsilon j$ (which can make the logarithm argument negative, e.g., at $N = 2, \varepsilon = 0, \rho = 2, j = 1, t = 1$) (`Papers.arxiv_2405_06123.cumInact_extLogistic`, refuted in `erratum_extLogistic_cumInact_counterexample`).
    - **Table 5 ($N \to +\infty$, L1303):** Requires $\varepsilon < 1$; when $\varepsilon = 1$, $\lim_{N \to +\infty} m_X(t; j) = j e^{2t} < +\infty$ (and similarly $m_Y$, $\mathrm{Var}_X$, $\mathrm{Var}_Y$ converge to finite limits) (`Papers.arxiv_2405_06123.tendsto_extLogistic_atTop_N` vs `tendsto_extLogistic_atTop_N_eps_one`, refuted in `erratum_extLogistic_N_atTop_eps_one_counterexample`).

### Case (v): Multisigmoidal Logistic (`Paper-MMAS-arXiv.tex:1168`, `1269`, `1304-1307`, Table 3, Fig. 9, Table 5)

18. **Multisigmoidal Logistic $M(t)$, Figure 9 polynomial, and Table 5 limits**
    - **Table 3 ($M(t)$, L1168):** Writes $Q_\beta(t)$ instead of $-Q_\beta(t)$ in the leading term (`Papers.arxiv_2405_06123.cumInact_multisig`, refuted together with Figure 9's $Q_\beta(t) = t - t^2 + 10t^3 - t^4$ having $Q_\beta'(0) = 1 > 0 \implies \mu(0) < 0$ in `erratum_multisig_cumInact_and_fig23_counterexample`).
    - **Table 5 ($\beta_i \to +\infty$, L1306):** Sending $\beta_i \to +\infty$ makes $Q_\beta(t) \to +\infty$ for $t > 0$ (violating $\mu(s) \ge 0$), and for any nonnegative proportional birth-death process with $\rho > 1$ and $j \ge 1$, $m_X(t; j) \ge j > 0$ cannot tend to $0$ (`erratum_multisig_beta_atTop_counterexample`).
    - **Table 5 ($t \to +\infty, \beta_i \to -\infty, C \to +\infty$, L1304-1305, L1307):** Under $\beta_n < 0$, $Q_\beta(t) \to -\infty$ as $t \to +\infty$, so $m_X \to C$, $m_Y \to \frac{C-j}{\rho-1}$, $\mathrm{Var}_X \to \frac{C(C-j)(\rho+1)}{j(\rho-1)}$ (swapped with the $\beta_i \to +\infty$ row), and $C \to +\infty$ has $+Q_\beta(t)$ in $\mathrm{Var}_X$ and $\frac{1}{j}$ scaling in $r$ (`Papers.arxiv_2405_06123.tendsto_multisig_atTop_t`, `tendsto_multisig_atBot_beta`, `tendsto_multisig_atTop_C`; refuted in `erratum_multisig_table5_counterexamples`).

### Case (vi): Modified Korf (`Paper-MMAS-arXiv.tex:1169`, `1189-1192`, `1312`, Tables 3, 5)

19. **Modified Korf Table 3 and Table 5 formulas**
    - **Table 3 (`m_X > m_Y` threshold, L1169):** Prints $e^{-1/\beta}(1 + \frac{\beta}{\alpha}\log(2-\rho))$ (and omits the $1 < \rho < 2$ condition) instead of $(1 + \frac{\beta}{\alpha}\log(2-\rho))^{-1/\beta} - 1$ for $1 < \rho < 2, \alpha + \beta\log(2-\rho) > 0$ (`Papers.arxiv_2405_06123.meanX_gt_meanY_modKorf`, refuted in `erratum_modKorf_mean_comparison_counterexample`).
    - **Table 3 (underdispersion, L1189-1192):** Uses weak inequality $t \ge \widetilde t$ (at $t = \widetilde t$, $D_X = 1$) and prints $\log\frac{2\rho}{\rho+1}$ instead of $\log\frac{2\rho}{\rho-1}$ (`Papers.arxiv_2405_06123.isUnderdispersed_X_modKorf`, refuted in `erratum_modKorf_underdispersion_counterexample`).
    - **Table 5 ($\beta \to +\infty$, L1312):** $\mathrm{Var}_Y(t; j) \to 0$ as $\beta \to +\infty$, not $+\infty$ (`Papers.arxiv_2405_06123.tendsto_modKorf_atTop_beta`, refuted in `erratum_modKorf_beta_atTop_varY_counterexample`).

### Cases (I)–(II): Korf and Mitscherlich Models for $m_Y(t; j)$ (`Paper-MMAS-arXiv.tex:1209`, `1218-1222`, `1230`, `1233-1234`, `1243-1247`, Table 4)

20. **Classical Korf for $m_Y(t; j)$ (`Paper-MMAS-arXiv.tex:1209`, `1218`, `1230`, `1243-1247`, Table 4)**
    - **`m_X > m_Y` threshold (L1218 & L1209):** Table 4 prints $\widetilde t = (\frac{\alpha}{\beta\log\frac{2-\rho}{\rho-1}})^{1/\beta}$ for $\frac{3}{2} < \rho \le 2$ (where $\frac{2-\rho}{\rho-1} < 1$ makes the logarithm negative!) and $t \ge \widetilde t$; the amended condition is $m_X(t; j) > m_Y(t; j)$ for all $t \ge 0$ when $\rho \ge \frac{3}{2}$, and $0 \le t < (\frac{\alpha}{\beta\log\frac{\rho-1}{2-\rho}})^{1/\beta}$ when $1 < \rho < \frac{3}{2}$ (`Papers.arxiv_2405_06123.meanY_lt_meanX_korf_of_ge`, `meanY_lt_meanX_korf_iff`; refuted in `erratum_korf_mean_comparison_counterexample`).
    - **Underdispersion (L1230 & L1209):** Table 4 prints $t \ge \widetilde t = (-\frac{\alpha}{\beta\log\frac{\rho-1}{\rho+1}})^{1/\beta}$; the amended condition is $0 \le t < (\frac{\alpha}{\beta\log\frac{\rho+1}{\rho-1}})^{1/\beta}$ (so $X(t)$ is underdispersed near $t = 0$, not for large $t$) (`Papers.arxiv_2405_06123.isUnderdispersed_X_korf_iff`, refuted in `erratum_korf_underdispersion_counterexample`).
    - **Coefficient of variation $\sigma_X(t; j)$ (L1230):** Prints $\frac{1}{j(\rho-1)\sqrt{1 + \exp(\frac{\alpha}{\beta}t^{-\beta})}}$ instead of $\sqrt{\frac{\rho+1}{j(\rho-1)(1 + \exp(\frac{\alpha}{\beta}t^{-\beta}))}}$ (`Papers.arxiv_2405_06123.cvX_korf`, refuted in `erratum_korf_cvX_counterexample`).
    - **Limits of $r(t; j)$ (L1243-1247):** For $t \to +\infty, \alpha \to 0^+, \beta \to +\infty$, the numerator has $1 - j$ rather than $j - 1$ (`tendsto_korf_atTop_t`, `tendsto_korf_nhdsGT_zero_alpha`, `tendsto_korf_atTop_beta`; refuted in `erratum_korf_corrIndex_large_limit_counterexample`); for $\alpha \to +\infty$ and $\beta \to 0^+$, $r(t; j) \to \frac{j-1}{j}$ (`tendsto_korf_atTop_alpha`, `tendsto_korf_nhdsGT_zero_beta`; refuted in `erratum_korf_corrIndex_alpha_atTop_counterexample` and `erratum_korf_corrIndex_beta_zero_counterexample`).

21. **Mitscherlich for $m_Y(t; j)$ (`Paper-MMAS-arXiv.tex:1209`, `1219-1222`, `1233`, Table 4)**
    - **Cumulative inactivity intensity $M(t)$ (L1219):** Table 4 prints $\frac{1}{\rho-1}\log(2 - e^{-\alpha t})$, omitting the factor $\frac{(\rho-1)\beta}{j}$; the amended formula is $M(t) = \frac{1}{\rho-1}\log\left(1 + \frac{(\rho-1)\beta}{j}(1 - e^{-\alpha t})\right)$ (`Papers.arxiv_2405_06123.cumInact_mitscherlich`, refuted in `erratum_mitscherlich_cumInact_counterexample`).
    - **`m_X > m_Y` threshold (L1219-1222 & L1209):** Table 4 states $t \ge \widetilde t$ for $\rho \le \frac{2\beta - j}{\beta}$; the amended condition is $m_X(t; j) > m_Y(t; j)$ for all $t \ge 0$ when $\rho \ge \frac{2\beta - j}{\beta}$ (including equality $\rho = \frac{2\beta - j}{\beta}$), and $0 \le t < \frac{1}{\alpha}\log\frac{\beta(2-\rho)}{\beta(2-\rho) - j}$ when $1 < \rho < \frac{2\beta - j}{\beta}$ (`Papers.arxiv_2405_06123.meanY_lt_meanX_mitscherlich_of_ge`, `meanY_lt_meanX_mitscherlich_iff`; refuted in `erratum_mitscherlich_mean_comparison_counterexample`).
    - **Underdispersion (L1233):** Table 4 uses $t \le \widetilde t$ without guarding $j < \beta(\rho + 1)$; the amended condition is all $t \ge 0$ when $\beta(\rho + 1) \le j$, and strict inequality $0 \le t < \frac{1}{\alpha}\log\frac{\beta(\rho+1)}{\beta(\rho+1) - j}$ when $j < \beta(\rho + 1)$ (`Papers.arxiv_2405_06123.isUnderdispersed_X_mitscherlich_of_le`, `isUnderdispersed_X_mitscherlich_iff`; refuted in `erratum_mitscherlich_underdispersion_counterexample`).

## Source & Attribution

- **Title**: *Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous birth-death process*
- **Author(s)**: Antonio Di Crescenzo, Paola Paraggio
- **Copyright**: Copyright © 2024 the authors; accepted in *Mathematical Methods in the Applied Sciences*, © John Wiley & Sons Ltd.
- **Source**: https://arxiv.org/abs/2405.06123 (`arXiv:2405.06123v1`; arXiv `math.PR`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
