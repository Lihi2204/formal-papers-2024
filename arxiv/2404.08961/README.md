# Queues with Resetting: A Perspective (`arXiv:2404.08961v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the queueing and stochastic-resetting theory in Reshmi Roy, Arup Biswas, and Arnab Pal, *Queues with resetting: a perspective* (`arXiv:2404.08961v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in `queue_main.tex` (`arXiv:2404.08961v1`, Reshmi Roy, Arup Biswas, Arnab Pal, *Queues with resetting: a perspective*) during formalization in Lean 4 under standard Lean axioms.

### 1. Missing Factor of 2 in Zero-Overhead Second Moment (Subsection 5.1, Eq. (19), line 279)

- **Location**: `queue_main.tex`, Subsection 5.1 (*Resetting with no overhead*), Eq. (19), line 279 (following Eq. (17)).
- **Source statement**: When $S_{on} = 0$, the source writes
  $$\langle S_r^2 \rangle = \frac{2 r \frac{d\widetilde{S}(r)}{dr} - \widetilde{S}(r) + 1}{r^2 \widetilde{S}(r)^2}.$$
- **Note**: Substituting $\langle S_{on} \rangle = 0$ and $\langle S_{on}^2 \rangle = 0$ into the general Poisson-resetting second moment (Eq. (9), line 206) yields
  $$\langle S_r^2 \rangle = \frac{2 r \frac{d\widetilde{S}(r)}{dr} - 2\widetilde{S}(r) + 2}{r^2 \widetilde{S}(r)^2},$$
  so the last two numerator terms in line 279 omit a factor of $2$.
- **Lean witness**: `Papers.arxiv_2404_08961.poissonSecondMomentService_dirac_zero` (`OptimalResetting.lean`) proves the corrected formula, and `Papers.arxiv_2404_08961.errata_zero_overhead_second_moment_counterexample` (`Comparison.lean`) verifies that for $S \sim \mathrm{Exp}(1)$ and $S_{on} = 0$ at $r = 2$, the printed expression evaluates to $1/2$ whereas the true second moment equals $2$.

### 2. Variance Written as $\sigma(S)$ in Log-Normal Moments (Section 6, Eq. (29), line 346)

- **Location**: `queue_main.tex`, Section 6, Eq. (29), line 346.
- **Source statement**: After defining $\sigma^2(X)$ as variance in Section 1 (line 122) and using $\sigma(X)$ for standard deviation in Section 5 (Eq. (13), lines 238 and 241), Eq. (29) prints
  $$\sigma(S) = (e^{\alpha^2} - 1)e^{2\mu + \alpha^2}.$$
- **Note**: The right-hand side $(e^{\alpha^2} - 1)e^{2\mu + \alpha^2}$ is the variance $\sigma^2(S)$ rather than the standard deviation $\sigma(S) = \sqrt{e^{\alpha^2} - 1}\,e^{\mu + \alpha^2/2}$ (as confirmed by dividing by $\langle S \rangle^2 = e^{2\mu + \alpha^2}$ in the very next display, Eq. (30), to obtain $CV^2 = e^{\alpha^2} - 1$).
- **Lean formalization**: `Papers.arxiv_2404_08961.serviceVariance_logNormalMeasure` (`Applications.lean`) states the identity for `serviceVariance`, and `serviceCVSq_logNormalMeasure` derives $CV^2 = e^{\alpha^2} - 1$.

### 3. Sufficiency Remark for $CV_u > 1$ in Appendix C.3 (line 682)

- **Location**: `queue_main.tex`, Appendix C.3, line 682.
- **Source statement**: For broadly dispersed overhead ($CV_{on} > 1$), line 682 states: *"Thus the condition $\langle N_{r^*}^{II} \rangle < \langle N \rangle$ will be satisfied only when $CV_u > 1$."* (In addition to the superscript $\langle N_{r^*}^{II} \rangle$ in place of $\langle N_{r^*}^{III} \rangle$, the phrasing mirrors Appendix C.2 where $CV_{on} = 1$.)
- **Note**: When $CV_{on} > 1$, the resetting-induced efficiency threshold (Eq. (C.2), line 665) requires
  $$CV_u^2 > 1 + \left(\frac{\langle S_{on} \rangle}{\langle S_u \rangle}\right)^2 (CV_{on}^2 - 1) > 1,$$
  and queue-length reduction (Eq. (26), line 332) involves the stricter threshold $1 + (\langle S_{on} \rangle / \langle S_u \rangle)^2 \widetilde{S}(r^*)^{-1}(CV_{on}^2 - 1)$. Thus $CV_u > 1$ alone is necessary but not sufficient for either condition when $CV_{on} > 1$.
- **Lean witness**: `Papers.arxiv_2404_08961.errata_cvg1_insufficiency_witness` (`Comparison.lean`) constructs an explicit log-normal service and Weibull overhead pair ($\alpha = 1$, $k = 1/2$, $\nu = 1/4$) satisfying $CV_{on}^2 > 1$ and $CV_u^2 > 1$ while violating the efficiency threshold (Eq. (C.2)).

### 4. Minor Typographical Notes in Compiled TeX

- **Appendix A (lines 540 and 542)**: Line 540 prints the indicator subscripts swapped as $\langle I(R \le S)e^{-p S_{min}} \rangle + \langle I(S < R)e^{-p R_{min} - p S_R'} \rangle$ before restoring the intended conditioning $\Pr(S < R)\widetilde{S}_{min}(p) + \Pr(R \le S)\widetilde{R}_{min}(p)\widetilde{S}_R(p)$ in lines 544–550; line 542 also prints $R_{min} \equiv \{R|R<R\}$ for $\{R|R \le S\}$.
- **Subsection 6.3 (line 388)**: In the Weibull density $f_{S_{on}}(t) = \frac{k}{\nu}(\frac{t}{\nu})^{k-1}\exp(-(\frac{t}{\nu})^k)$, the prose immediately following the display refers to the scale parameter as $\lambda > 0$ rather than $\nu > 0$.

## Source & Attribution

- **Title**: *Queues with resetting: a perspective*
- **Author(s)**: Reshmi Roy, Arup Biswas, Arnab Pal
- **Copyright**: Copyright © 2024 Reshmi Roy, Arup Biswas, Arnab Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.08961 (`arXiv:2404.08961v1`); DOI: https://doi.org/10.1088/2632-072X/ad3e5a; arXiv cond-mat.stat-mech (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate derivations, and analytical theorems across Sections 2–7 and Appendices A–D of `queue_main.tex` (`arXiv:2404.08961v1`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without additional axioms or `sorry`.

Every random service time, resetting time, and overhead time is modeled by its probability law on $\mathbb{R}$ (`MeasureTheory.Measure ℝ`) using shared queueing-theory and probability carriers (`PaperLib.Probability.Queueing.PollaczekKhinchin` and `TauCeti.Probability.Distributions.*`). Numerical plot curves in Figures 2–5 are represented via their underlying analytical formulas, parametric variability identities, regime orderings, and dominance inequalities rather than numerical quadrature tables.

## Module Map

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_08961.lean` | Umbrella | Re-exports all seven modules in `namespace Papers.arxiv_2404_08961` |
| `Papers/arxiv_2404_08961/Basic.lean` | Sec. 2–3, App. A | Little's law & Pollaczek–Khinchin formulas (Eqs. (1), (3)), compound service $S_u = S + S_{on}$ (Eq. (14)), renewal equation `IsResetServiceLaw` (Eqs. (4)–(5)), constructive series law `resetServiceLaw`, general Laplace transform (Eqs. (A.2)–(A.6)), first two moments (Eqs. (6)–(7)), and $L^2$ nonnegativity |
| `Papers/arxiv_2404_08961/RenewalProperties.lean` | Sec. 2–3, App. A | Strict monotonicity and $\rho \to 1^-$ divergence of the Pollaczek–Khinchin formula, variability sign ($CV_u < 1$ vs. $CV_u > 1$), positive-rate Laplace derivatives, $O(r^2)$ right-hand Taylor expansion at $r \to 0^+$, and higher moments via $(-1)^n \widetilde{Z}^{(n)}(0)$ (Eq. (A.7)) |
| `Papers/arxiv_2404_08961/PoissonResetting.lean` | Sec. 4, App. B | Exponential resetting $R \sim \mathrm{Exp}(r)$: completion probability $\Pr(S < R) = \widetilde{S}(r)$, CDF (Eq. (B.3)) and density (Eq. (B.4)) of $\min(S, R)$, moments (Eqs. (B.9), (B.11)), Laplace transform, mean (Eq. (8)), second moment (Eq. (9)), and Pollaczek–Khinchin formula (Eq. (10)) |
| `Papers/arxiv_2404_08961/OptimalResetting.lean` | Sec. 5, App. C | First-order optimality condition (Eq. (11)), universal variability identity at criticality (Eq. (13)), queue length at criticality (Eq. (16)), resetting-induced efficiency criterion (Eqs. (17), (C.2)), global minimizer existence on $(0, \infty)$, and Subsections 5.1–5.4 regime inequalities (Eqs. (21)–(26), (C.5)) |
| `Papers/arxiv_2404_08961/Applications.lean` | Sec. 6.1–6.4 | Log-normal service density, moments, and $\mu$-independent $CV^2 = e^{\alpha^2} - 1$ (Eqs. (27)–(30)), deterministic (Eq. (31)), exponential (Eq. (32)), and Weibull (Eq. (35), plus $CV_{on}^2 > 1$ for all $0 < k < 1$) overhead models, and unreset queue-length ordering (Fig. 3, Eq. (36)) |
| `Papers/arxiv_2404_08961/SharpResetting.lean` | Sec. 7, App. D | Survival probability $q_S(t) = \Pr(S > t)$, log-normal `erf` survival formula, deterministic resetting $R \sim \delta_\tau$ (Appendix D), mean (Eq. (39)), second moment (Eq. (40)), Pollaczek–Khinchin formula (Eq. (42)), and sharp resetting dominance $\inf_\tau \langle S_\tau \rangle \le \langle S_R \rangle$ over arbitrary stochastic and Poissonian resetting protocols |
| `Papers/arxiv_2404_08961/Comparison.lean` | Sec. 5.1, 6.4, 7, App. C | Resetting-induced queue-length order reversal across overhead variability regimes (Fig. 3, Eq. (37)), sharp-vs-Poisson utilization bound and queue-length comparison (Fig. 5), and compiling witnesses for the source discrepancies documented in `## Formalization Notes` |
