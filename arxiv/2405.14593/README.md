# Formalization of `arXiv:2405.14593v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the secular and coplanar lunar perturbation dynamics for Galileo satellites in `namespace Papers.arxiv_2405_14593`.

## Source & Attribution

- **Title**: *On the role of the fast oscillations in the secular dynamics of the lunar coplanar perturbation on Galileo satellites*
- **Author(s)**: Elisa Maria Alessi, Inmaculada Baldomá, Mar Giralt, Marcel Guardia, Alexandre Pousse
- **Copyright**: Copyright © 2024 Elisa Maria Alessi, Inmaculada Baldomá, Mar Giralt, Marcel Guardia, Alexandre Pousse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14593 (`arXiv:2405.14593v1`); arXiv astro-ph.EP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

- **Compiled source formalized**: `Averaged.tex` (`arXiv:2405.14593v1`, lines 1–4369, excluding commented blocks `% ...` and `\begin{comment} ... \end{comment}`), covering Sections 2, 3.1, 3.2, 4.1–4.8, 5.1–5.2, and Appendix A (`Table 1`–`Table 4`).
- **Statement discrepancies & repairs**: Seven statement-level discrepancies in `arXiv:2405.14593v1` are documented under `## Formalization Notes` below, together with compiling genuine-carrier counterexamples and repaired theorems (`C0Paper` vs `C0True` in `(3.5)`, the missing minus sign in Section 4.8 and inverted center/saddle labels in Theorem 3.5 / Proposition 5.15, collision/circular-boundary ranges in Theorem 3.5, the inverted `T0Paper` prefactor in `(3.16)`, the omitted `O(\delta^2)` resonant trace shift at `k = 1, 2` in Lemma 6.4 / Theorem 3.15 / Corollary 3.16, the resulting `O(\delta^{(3-\nu)/2})` rate & `k = 1, \nu = 1` counterexample in Theorem 3.19, and the literal `\hat{d}_{1,2}` coefficients in Proposition 3.12). Additional formula normalization notes (prefactor and constant discrepancies) are also recorded under `## Formalization Notes`.
- **Non-theorem material**: Numerical plots and exploratory figures (`fig:PO_example`, `fig:PO_example_periods`, `fig:approximated_eigenvalues`, `fig:eigenvalues_Gamma`, `fig:lambdas`, `fig:Gamhy`, `figyahatvss`, `figyahatvssmin`, `fig:abstractGammaneg`, `figgammaneg`) are outside the formal theorem scope; the paper's explicit analytical and Galileo numerical assertions are proved in Lean (`nonvacuity_galileo_eccentric_three_equilibria`, `nonvacuity_galileo_periodic_orbit`, `rem_monodromy_galileo_witness`).

## Formalization Notes

All line numbers, labels, and equations below refer to the compiled LaTeX source `Averaged.tex` in `arXiv:2405.14593v1` (excluding `%`-comments and `\begin{comment}...\end{comment}` blocks). Each discrepancy below is established by a compiling Lean counterexample on the paper's canonical domain objects satisfying all standing assumptions, paired with its repaired theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Coefficient $C_0$ in Theorem 3.2 (`(3.5)`, `Averaged.tex:701`) and the $C_0$ formula (`Averaged.tex:1217`)

- **Source statement**: Equation `(3.5)` (`Averaged.tex:701`) and the $C_0$ formula (`Averaged.tex:1217`) write the linear $\delta$-coefficient as
  $$C_0^{\mathrm{paper}} = \frac{5 U_2^{1,0} (m + 3)\sqrt{3 - 2m - 4m^2}}{3(16 + 20m)}.$$
- **Discrepancy**: Implicit differentiation of $\mathbf{A}_\pm(\tilde{\sigma}_\pm(\delta);\delta) = 0$ at $\delta = 0$ uses $\mathbf{b}(m/2) = (m + 3)\sqrt{3 - 2m - m^2}$ (`Averaged.tex:1442`, `Averaged.tex:1574`–1576), so the true coefficient is
  $$C_0^{\mathrm{true}} = \frac{5 U_2^{1,0} (m + 3)\sqrt{3 - 2m - m^2}}{3(16 + 20m)} > C_0^{\mathrm{paper}}$$
  (matching the lower bound in Proposition 3.3, `Averaged.tex:719`). Using $C_0^{\mathrm{paper}}$ breaks the $O(\delta^2)$ error estimate in `(3.5)` for small $\delta > 0$.
- **Compiling counterexample**: [`hatGamma_C0Paper_not_quadratic`](Papers/arxiv_2405_14593/CircularCritical.lean#L529-L545) (with [`C0Paper_lt_C0True`](Papers/arxiv_2405_14593/Constants.lean#L469-L480)) proves that for every $C \in \mathbb{R}$, there exists $\delta \in (0, \delta_{\max})$ with $C\delta^2 < \lvert\hat{\Gamma}_\pm(\delta) - m/2 \mp C_0^{\mathrm{paper}}\delta\rvert$.
- **Repaired formulation**: [`hatGamma_quadratic_error`](Papers/arxiv_2405_14593/CircularCritical.lean#L488-L501) and [`thm_origin_average`](Papers/arxiv_2405_14593/CircularCritical.lean#L549-L588) prove the sharp $O(\delta^2)$ expansion using `C0True`.

### 2. Missing Minus Sign in Section 4.8 Linearization (`Averaged.tex:2568`) and Inverted Center/Saddle Labels (Proposition 5.15, Theorem 3.5)

- **Source statement**: At `Averaged.tex:2568`, the eigenvalues of $M^L(y)$ are written as $\lambda^2 = g(y;L)h(y,\Gamma_\pm;L)[\partial_y X_2 \pm \partial_y X_1] = +g h \mathcal{E}_\pm$, leading Proposition 5.15 (`Averaged.tex:2587`–2600) and Theorem 3.5 (`Averaged.tex:762`–787) to classify $(0, y_+)$ and $(\pi, y_-^2)$ as saddles and $(\pi, y_-)$ and $(\pi, y_-^1)$ as centers.
- **Discrepancy**: The `(0, 1)` entry of $M^L(y)$ at `Averaged.tex:2562` is $-g(\partial_y X_1 \pm \partial_y X_2)$ while the `(1, 0)` entry at `Averaged.tex:2563` is $\pm h$, so the product gives $\det(M^L(y)) = \pm g h (\partial_y X_1 \pm \partial_y X_2) = g h \mathcal{E}_\pm$ and $\lambda^2 = -\det(M^L(y)) = -g h \mathcal{E}_\pm$. Since $g h > 0$, $\mathcal{E}_\pm > 0$ yields pure imaginary eigenvalues ($\det(M^L) > 0$, linear centers) and $\mathcal{E}_\pm < 0$ yields real opposite eigenvalues ($\det(M^L) < 0$, Lyapunov-unstable saddles). Every center/saddle assignment in Proposition 5.15 and Theorem 3.5 is therefore reversed: $(0, y_+)$ and $(\pi, y_-^2)$ are linear centers, while $(\pi, y_-)$ and $(\pi, y_-^1)$ are Lyapunov-unstable saddles.
- **Compiling counterexample**: [`erratum_eccentric_stability_sign_galileo`](Papers/arxiv_2405_14593/EccentricGeneral.lean#L1357-L1480) exhibits explicit interior collision-free equilibria $(0, 0.4\,L_{\mathrm{Gal}})$ (center, $\det > 0$), $(\pi, 0.35\,L_{\mathrm{Gal}})$ (Lyapunov-unstable saddle, $\det < 0$), and $(\pi, 0.35\,L_{\min})$ (Lyapunov-unstable saddle, $\det < 0$), satisfying `(3.6)`, `(3.7)`, and `(3.8)`.
- **Repaired formulation**: [`prop_fixedpointscharacter`](Papers/arxiv_2405_14593/EccentricGeneral.lean#L1202-L1348) and [`thm_AveragedHam_generalcase`](Papers/arxiv_2405_14593/EccentricClassification.lean#L344-L716).

### 3. Collision Condition and Circular-Boundary Domain in Theorem 3.5 (`Averaged.tex:762`–787)

- **Source statement**: Theorem 3.5 states that for $\Gamma \in [L\hat{\Gamma}_0, L\hat{\Gamma}_3(L)]$ (including $\Gamma = L\hat{\Gamma}_3(L)$) and $\Gamma = L\hat{\Gamma}_2(L)$ when $L \in (L_*, L_{\max}]$, all listed eccentric critical points lie in `(3.6)` ($\mathbb{T} \times (0, L/2)$) and satisfy the non-collision bound `(3.8)` ($y/L \ge \hat{y}_{\mathrm{col}}$).
- **Discrepancy**: Because $\hat{\Gamma}_+( \cdot ; L)$ is strictly increasing from $\hat{\Gamma}_0 = \hat{\Gamma}_+(\hat{y}_{\min}; L)$ to $\hat{\Gamma}_3(L) = \hat{\Gamma}_+(1/2; L)$ with $\hat{y}_{\min} < \hat{y}_{\mathrm{col}} < 1/2$, for every $\Gamma \in [L\hat{\Gamma}_0, L\hat{\Gamma}_+(\hat{y}_{\mathrm{col}}; L))$ the unique `(0, y_+)` equilibrium satisfies $y_+ / L < \hat{y}_{\mathrm{col}}$ (violating `(3.8)`). Furthermore, at $\Gamma = L\hat{\Gamma}_3(L)$ the `(0, y_+)` branch reaches the circular boundary $y_+ = L/2$ outside `(0, L/2)` (where $h = 0$ and $\det = 0$), and for $L > L_*$ at $\Gamma = L\hat{\Gamma}_2(L)$ the $(\pi, y_-^2)$ branch similarly meets $y = L/2$.
- **Compiling counterexample**: [`erratum_thm34_collision_and_boundary`](Papers/arxiv_2405_14593/EccentricClassification.lean#L729-L767).
- **Repaired formulation**: [`thm_AveragedHam_generalcase`](Papers/arxiv_2405_14593/EccentricClassification.lean#L344-L716) characterizes the full `[L\hat{y}_{\min}, L/2]` domain, interior `(0, L/2)` linearization, circular boundary points, and the exact collision-free interval `\Gamma \ge L\hat{\Gamma}_+(\hat{y}_{\mathrm{col}}; L)`.

### 4. Inverted Time-Scaling Factor $\mathcal{T}^{(0)}$ in `(3.16)` (`Averaged.tex:1118`)

- **Source statement**: Equation `(3.16)` (`Averaged.tex:1118`) defines
  $$\mathcal{T}^{(0)}(\Gamma; L) = \frac{3\rho_0}{4 L^7}\frac{2\pi}{\lvert\hat{a}_0(\hat{\Gamma};\delta)\rvert}, \qquad \mu_{\CP}^{(0)}(\Gamma;L) = \exp\!\big(\mathcal{T}^{(0)}(\Gamma;L)\lambda_{\AV}(\Gamma;L)\big).$$
- **Discrepancy**: Matching the true time rescaling $t = \frac{4L^7}{3\rho_0} s$ (`(3.12)` and the rescaled period formula) and $\lambda_{\AV}(\Gamma;L) = \frac{3\rho_0}{4L^7}\hat{\lambda}_{\AV}(\hat{\Gamma};\delta)$ (Proposition 3.3, `Averaged.tex:727`), the dimensional prefactor in $\mathcal{T}^{(0)}$ is $\frac{4L^7}{3\rho_0}$ rather than $\frac{3\rho_0}{4L^7}$. With the printed prefactor $\frac{3\rho_0}{4L^7}$, the product $\mathcal{T}^{(0)}\lambda_{\AV}$ has norm strictly less than $1 < \pi$ at Galileo semi-major axis across $(0, L_{\mathrm{Gal}}/2)$, so $\mu_{\CP}^{(0)}(\Gamma; L_{\mathrm{Gal}}) = -1$ has no solutions and Lemma 3.18 ($k = 1$) fails under the literal printed definition.
- **Compiling counterexample**: [`erratum_muCP0Paper_no_minus_one_galileo`](Papers/arxiv_2405_14593/MonodromyResonance.lean#L1441-L1446).
- **Repaired formulation**: [`lem_Gamkpm`](Papers/arxiv_2405_14593/MonodromyResonance.lean#L1353-L1389) using `T0True` and `muCP0True`.

### 5. Omitted $O(\delta^2)$ Trace Shift at Parametric Resonances $k = 1, 2$ in Lemma 6.4 (`Averaged.tex:3315`–3324), Theorem 3.15 (`Averaged.tex:1110`–1128), and Corollary 3.16 (`Averaged.tex:1130`–1138)

- **Source statement**: Lemma 6.4 asserts globally that
  $$\mathrm{tr}(\widehat{\Psi}) = \mathrm{tr}(\widehat{\Psi}_0) + \mathcal{O}(\mathbf{L}\delta^2) + \delta^3 T(\delta),$$
  from which Theorem 3.15 concludes $\lvert\mu_\CP - \mu_\CP^{(0)}\rvert \le C_*\delta^{3/2}$ uniformly for all admissible $\Gamma_0$ and Corollary 3.16 concludes ellipticity for fixed $s_0 \notin [\hat{\Gamma}_-(\delta), \hat{\Gamma}_+(\delta)]$ and uniformly for $s_0 \in [m, 1/2)$.
- **Discrepancy**: Writing $\widehat{\Psi} = \widehat{\Psi}_0(I + \delta \widehat{N}_1 + W)$ with $\det \widehat{\Psi} = \det \widehat{\Psi}_0 = 1$ and $\mathrm{tr}(\widehat{N}_1) = 0$ yields
  $$\mathrm{tr}(\widehat{\Psi}) = \mathrm{tr}(\widehat{\Psi}_0) - \frac{1}{2}\mathrm{tr}(\widehat{\Psi}_0)\,\delta^2 \det(\widehat{N}_1) + \mathcal{O}(\mathbf{L}\delta^2 + \delta^3)$$
  (equivalently, in the diagonalizing coordinates of `Averaged.tex:3444`–3466, $b_{12}$ and $b_{21}$ are $\mathcal{O}(1)$ rather than $\mathcal{O}(\mathbf{L})$ near $k = 1, 2$, leaving $-\beta_1\beta_2 \delta^2$ in $\det(\widetilde{\Psi}) = 1$). Near $k = 0$ ($\sigma_0 \le 0.12$), $\widehat{N}_1$ is small ($\mathcal{O}(\widehat{\mathcal{T}}\lvert\hat{\lambda}_0\rvert + \delta)$) and the bound holds. At the $k = 1, 2$ parametric resonances ($\mathbf{L} = 0$, $\sigma_0 \to \widehat{\Gamma}_0^{(k)}$), $\det(\widehat{N}_1)$ converges to $-\lvert\hat{N}_{1,\mathrm{res}}^{(k)}\rvert^2$ with values in $(-20.71, -20.70)$ for $k = 1$ and $(-0.091, -0.090)$ for $k = 2$, shifting $(-1)^k \mathrm{tr}(\widehat{\Psi})$ strictly above $2 + c_k\delta^2$ (hyperbolic splitting). Consequently, $\lvert\mu_\CP - \mu_\CP^{(0)}\rvert \ge c_k' \delta$ at $k = 1, 2$ exact resonances and at fixed $s_0 = \widehat{\Gamma}_0^{(1)}$, where the periodic orbit is strictly hyperbolic/saddle rather than elliptic.
- **Compiling counterexamples**:
  - [`erratum_lem_trace_fondamental_matrix_resonance`](Papers/arxiv_2405_14593/MonodromyResonantSplitting.lean#L1099-L1221) ($k = 1$ with $c_1 = 20$ and $k = 2$ with $c_2 = 0.08$).
  - [`erratum_prop_eigenvalues_monodromy_resonance`](Papers/arxiv_2405_14593/MonodromyEigenvalues.lean#L1346-L1471) ($c_1 = 2$, $c_2 = 0.1$, and fixed $s_0 = \widehat{\Gamma}_0^{(1)}$ with lower bound $\delta$).
  - [`erratum_cor_fixed_hatGamma0_1_hyperbolic`](Papers/arxiv_2405_14593/MonodromyStability.lean#L1235-L1278) (`IsSaddlePeriodicOrbit L (hatGamma0_1 * L)` while `hatGamma0_1 ∉ Icc (hatGammaMinus (delta L)) (hatGammaPlus (delta L))`).
- **Repaired formulations**:
  - [`monodromyNormal_trace_master`](Papers/arxiv_2405_14593/MonodromyTrace.lean#L435-L524) and [`lem_trace_fondamental_matrix_near_zero`](Papers/arxiv_2405_14593/MonodromyTrace.lean#L693-L820).
  - [`prop_eigenvalues_monodromy_near_zero`](Papers/arxiv_2405_14593/MonodromyEigenvalues.lean#L634-L646) and [`prop_eigenvalues_monodromy_repaired`](Papers/arxiv_2405_14593/MonodromyEigenvalues.lean#L652-L831) (excluding $c\delta^{1/2}$-neighborhoods of $\widehat{\Gamma}_0^{(1,2)}$).
  - [`cor_periodic_stability_repaired`](Papers/arxiv_2405_14593/MonodromyStability.lean#L901-L1228) (requiring $s_0 \neq \widehat{\Gamma}_0^{(1)}$ pointwise and $c\delta^{1/2}$-exclusions around $\widehat{\Gamma}_0^{(1,2)}$ uniformly).

### 6. Refined Error Exponent and $k = 1, \nu = 1$ Exclusion in Theorem 3.19 (`Averaged.tex:1236`–1269, Proof `Averaged.tex:3587`–3698)

- **Source statement**: For $C \in (0, C_0)$ and $\nu \in [1, 2]$, Theorem 3.19 asserts that if $\sigma_0 \notin I_{\pm,\nu}^{(0)}(\delta) \cup I_\nu^{(1)}(\delta) \cup I_\nu^{(2)}(\delta)$ with $I_\nu^{(k)}(\delta) = \{\sigma : \lvert\sigma - \widehat{\Gamma}_0^{(k)}\rvert \le C\delta^{(1+\nu)/2}\}$, then $\lvert\mu_\CP - \mu_\CP^{(0)}\rvert \le C_*\delta^{(5-\nu)/2}$ (in particular, $\mathcal{O}(\delta^2)$ at $\nu = 1$).
- **Discrepancy**: Because Lemma 6.4 has an omitted $\Theta(\delta^2)$ trace shift near $k = 1, 2$ (and in the proof at `Averaged.tex:3655`–3657, $\Delta\mu \le M\delta^3 \mathbf{L}^{-1}$ uses the $k = 0$ bound of Lemma 6.6 where $\mathrm{tr}(\widehat{\Psi}) - \mathrm{tr}(\widehat{\Psi}_0) = \mathcal{O}(\delta^3)$ rather than $\mathcal{O}(\delta^2)$), dividing the true $\Theta(\delta^2)$ trace shift by $\mathbf{L} \asymp \delta^{(1+\nu)/2}$ yields $\Theta(\delta^{(3-\nu)/2})$ instead of $\mathcal{O}(\delta^{(5-\nu)/2})$ near $\widehat{\Gamma}_0^{(1,2)}$. In particular, at $k = 1, \nu = 1$, $s_0 = \widehat{\Gamma}_0^{(1)} + 0.1128\delta$ avoids $I_{\pm,1}^{(0)}(\delta) \cup I_1^{(1)}(\delta) \cup I_1^{(2)}(\delta)$ for every $C \in (0, C_0^{\mathrm{true}})$, produces an elliptic periodic orbit, and leaves every 4D monodromy eigenvalue separated from $\mu_\CP^{(0)}(\Gamma_\CP^{(0)}(\Gamma_0;L);L)$ by at least $1.5\delta$ (rather than $\mathcal{O}(\delta^2)$).
- **Compiling counterexample**: [`erratum_thm_eigenvalues_monodromy_more_k1`](Papers/arxiv_2405_14593/MonodromyRefined.lean#L641-L1003).
- **Repaired formulations**:
  - [`thm_eigenvalues_monodromy_more_near_zero`](Papers/arxiv_2405_14593/MonodromyRefined.lean#L173-L350) ($\mathcal{O}(\delta^{(5-\nu)/2})$ on $\sigma_0 \le 0.12$ avoiding only $I_{\pm,\nu}^{(0)}(\delta)$).
  - [`thm_eigenvalues_monodromy_more_sharp_global`](Papers/arxiv_2405_14593/MonodromyRefined.lean#L357-L477) (sharp global $\mathcal{O}(\delta^{(3-\nu)/2})$ rate under the original exclusion neighborhoods).
  - [`thm_eigenvalues_monodromy_more_repaired`](Papers/arxiv_2405_14593/MonodromyRefined.lean#L483-L630) (full global $\mathcal{O}(\delta^{(5-\nu)/2})$ rate using enlarged $c\delta^{(\nu-1)/2}$-neighborhoods around $\widehat{\Gamma}_0^{(1,2)}$).

### 7. Angle Coefficients $\hat{d}_{1,2}$ in Proposition 3.12 (`(3.11)`, `Averaged.tex:988`–992, Proof `Averaged.tex:2987`)

- **Source statement**: Equations `(3.11)` (`Averaged.tex:988`–992) write the first-order angle coefficients of Proposition 3.12 with numerators $(5 - 12\sigma - 12\sigma^2)$ and $(1 - 12\sigma - 12\sigma^2)$, and assert an $\mathcal{O}(\delta^2)$ error for `h(t)` over one period.
- **Discrepancy**: At `Averaged.tex:2987` in the proof, the expansion $\hat{a}_0(\hat{\Gamma}_0 + \delta \hat{\Gamma}_1; \delta) = \hat{a}_0(\hat{\Gamma}_0; \delta) + \delta \hat{a}_0'\hat{\Gamma}_1 + \delta a_1$ is written with a flipped sign before $\delta a_1$ relative to Theorem 3.7 (`Averaged.tex:867`). Solving with the true ODE sign gives numerators $(1 + 2\sigma)^2$ (`hatD1`) and $(5 + 4\sigma + 4\sigma^2)$ (`hatD2`). With the literal printed `hatD1Paper` and `hatD2Paper`, the fast-angle error at $\Gamma_0 = 0$ and $s = \pi / (2\lvert\hat{a}_0(0;\delta)\rvert)$ grows linearly as $\Theta(\delta)$ rather than $\mathcal{O}(\delta^2)$ for small $\delta > 0$.
- **Compiling counterexample**: [`erratum_prop_firstaproximation_hatD_paper`](Papers/arxiv_2405_14593/PeriodicAsymptoticsErrata.lean#L64-L237) (using [`hatD1Paper`](Papers/arxiv_2405_14593/PeriodicAsymptoticsErrata.lean#L50-L52) and [`hatD2Paper`](Papers/arxiv_2405_14593/PeriodicAsymptoticsErrata.lean#L56-L57)).
- **Repaired formulation**: [`prop_firstaproximation_periodic`](Papers/arxiv_2405_14593/PeriodicAsymptotics.lean#L1157-L1276) using `hatD1` and `hatD2`.

### Formula Normalization Notes

In addition to the seven items above, the following printed formulas in `Averaged.tex` (`arXiv:2405.14593v1`) carry minor algebraic or numerical discrepancies relative to the underlying system; the formalization proves and uses the mathematically consistent expressions:

1. **Quoted value of $\rho$ (`Averaged.tex:1394`)**: The paper specifies $\rho = 1.762157978551987 \times 10^{-18}$, whereas evaluating $\rho_1/\rho_0$ from the tabulated parameters $\mu, \mu_M, e_M, J_2, R$ yields $\approx 1.770075 \times 10^{-18}$. Both lie in $(1.75 \times 10^{-18}, 1.78 \times 10^{-18})$ ([`rhoExact_bounds`](Papers/arxiv_2405_14593/Constants.lean#L411-L438)).
2. **Remark (`Averaged.tex:929`) prefactor**: Printed as $\frac{\rho}{L^5} \frac{\mathcal{H}_{\CP,1} - \mathcal{H}_{\AV,1}}{\partial_\Gamma \mathcal{H}_{\AV}}$; the exact dimensional scaling matching `(3.10)` is $\frac{1}{\rho L^5}$ ([`hatC0_eq_div`](Papers/arxiv_2405_14593/PeriodicAsymptotics.lean#L178-L186)).
3. **Resonance equation (`Averaged.tex:1196`)**: Printed as $\frac{2\pi}{\hat{a}_0(\widehat{\Gamma}_0^{(k)};0)}\lvert 1 - 16\widehat{\Gamma}_0^{(k)} - 20(\widehat{\Gamma}_0^{(k)})^2\rvert = k\pi$, omitting the factor $\frac{1}{4}$ and absolute values on $\hat{a}_0$; `Averaged.tex:1198` gives the exact algebraic condition ([`hatGamma0_1_resPhase`](Papers/arxiv_2405_14593/MonodromyResonance.lean#L924-L930), [`hatGamma0_2_resPhase`](Papers/arxiv_2405_14593/MonodromyResonance.lean#L932-L938)).
4. **Section 4.8 $h(y, \Gamma; L)$ prefactor (`Averaged.tex:2541`)**: Printed as $\frac{1}{128}\frac{\rho\alpha^3}{L^4 y^5}\sqrt{P_1}\mathcal{A}_1$, whereas $\mathcal{A}_1 = d_1 Q_1$ already contains $\rho$; the exact prefactor matching the $h$-averaged equations of motion is $\frac{1}{128}\frac{\alpha^3}{L^4 y^5}\sqrt{P_1}\mathcal{A}_1$ ([`rHAVFieldY_eq_ecc`](Papers/arxiv_2405_14593/EccentricGeneral.lean#L199-L202)).
5. **Time rescaling and $\widehat{B}(s)$ in Lemma 6.2 (`Averaged.tex:3191`, `Averaged.tex:3207`, `Averaged.tex:3220`)**: `Averaged.tex:3207` and `Averaged.tex:3220` invert $\frac{4L^7}{3\rho_0}$ and $\frac{3\rho_0}{4L^7}$ relative to `Averaged.tex:3170` ($s = \frac{3\rho_0 t}{4L^7}$), and $\widehat{B}(s)$ in the variational equation includes both the direct perturbation matrix and the oscillatory action Taylor term $(\hat{c}_1 \cos(\hat{a}_0 s) + \hat{c}_2 \cos(2\hat{a}_0 s))\partial_\sigma \mathbf{X}(\sigma_0)$ so that the variational remainder is uniformly $\mathcal{O}(\delta^2)$ ([`lem_scaled_eigenvalues`](Papers/arxiv_2405_14593/MonodromyPropagator.lean#L948-L1035)).

## Canonical Carriers & Upstream Machinery

The formalization uses canonical `Mathlib`, `TauCeti`, and `PaperLib` types and infrastructure:
- Phase spaces and matrices: `Real.Angle`, `ℝ × ℝ`, `Fin 2 → ℝ`, `Fin 4 → ℝ`, `Matrix (Fin 2) (Fin 2) ℝ`, `Matrix (Fin 2) (Fin 2) ℂ`, `Matrix (Fin 4) (Fin 4) ℝ`.
- ODE flows, Dyson propagators, and Floquet theory: `TauCeti.dysonSeriesLeft`, `TauCeti.hasDerivAt_dysonSeriesLeft`, `TauCeti.hillDiscriminant`, `ODE.IsNonautODESolOn`, `ODE.IsNonautPeriodicODESol`, `ODE.IsLyapunovStable`, `PaperLib.Analysis.ODE.Floquet`, `PaperLib.Analysis.ODE.ParametricLinear`, `PaperLib.Analysis.ODE.PlanarEquilibrium`, `PaperLib.Analysis.ODE.PlanarStability`, and `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`.

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [Papers/arxiv-2405.14593.lean](Papers/arxiv_2405_14593/) | Root umbrella importing and exporting all 22 leaf modules |
| [`Constants.lean`](Papers/arxiv_2405_14593/Constants.lean) | Physical parameters, Giacaglia/Kaula constants (`Table 3`, `cCoeff_eq_cHat`, `U2Trig_epsObl_close`), `δ`, `mResonance`, `C0Paper` vs `C0True`, `hatYCol`, `hatGamma0_1`, `hatGamma0_2` |
| [`Hamiltonian.lean`](Papers/arxiv_2405_14593/Hamiltonian.lean) | Symplectic charts (`UDelaunay`, `poincareOfSlowFast`), `rHCP`, `calHCP`, `rHAV`, `calHAV`, exact `$h$`-averaging, Section 4.1 polynomials |
| [`HamiltonianFields.lean`](Papers/arxiv_2405_14593/HamiltonianFields.lean) | Hamiltonian vector fields `rHAVField`, `calHAVField`, circular flow invariance on `\Pi = {\eta = \xi = 0}`, `calHCPCirc` |
| [`CircularSetup.lean`](Papers/arxiv_2405_14593/CircularSetup.lean) | Circular linearization `originJac`, implicit curves `tildeSigmaPlus`/`tildeSigmaMinus`, `lem_previsigmapm` (`lem:previsigmapm`) |
| [`CircularCritical.lean`](Papers/arxiv_2405_14593/CircularCritical.lean) | `GammaMinus`/`GammaPlus`, real analyticity, `hatGamma_quadratic_error`, `hatGamma_C0Paper_not_quadratic`, `thm_origin_average` (`thm:origin_average`) |
| [`CircularEigenvalues.lean`](Papers/arxiv_2405_14593/CircularEigenvalues.lean) | `lambdaAV`, `hatLambdaAV`, saddle maximizer `GammaStar`, `prop_origin_modulus_eigenvalue` (`prop:origin_modulus_eigenvalue`) |
| [`EccentricSetup.lean`](Papers/arxiv_2405_14593/EccentricSetup.lean) | Eccentric equilibrium equations `\mathcal{F}_\pm`, `\mathcal{G}_\pm`, `lem_bcposneg` (`lem:bcposneg`), `lem_existencefixedpointsG` (`lem:existencefixedpointsG`), `existence_fixed_points_elliptic` |
| [`EccentricBifurcation.lean`](Papers/arxiv_2405_14593/EccentricBifurcation.lean) | Family `(0, y)` (`prop_fixedpointscasepos`), turning-point curve `yHatStar`, `aStar`, `LStar` (`lem_yaast`) |
| [`EccentricStability.lean`](Papers/arxiv_2405_14593/EccentricStability.lean) | Family `(\pi, y)` (`lem_Gammanegincreasing`, `rmk_positionGammaast`, `prop_fixedpointscaseneg`) |
| [`EccentricGeneral.lean`](Papers/arxiv_2405_14593/EccentricGeneral.lean) | Section 4.8 linearization, repaired `prop_fixedpointscharacter`, counterexample `erratum_eccentric_stability_sign_galileo` |
| [`EccentricClassification.lean`](Papers/arxiv_2405_14593/EccentricClassification.lean) | `rem_AveragedHam_bounds`, repaired `thm_AveragedHam_generalcase`, `erratum_thm34_collision_and_boundary`, `nonvacuity_galileo_eccentric_three_equilibria` |
| [`PeriodicOrbits.lean`](Papers/arxiv_2405_14593/PeriodicOrbits.lean) | `lem_firstcondition_op`, energy-level curves, periodic orbits on `Real.Angle × ℝ`, `thm_existence_periodic_orbits` (`thm:existence_periodic_orbits`) |
| [`PeriodicAsymptotics.lean`](Papers/arxiv_2405_14593/PeriodicAsymptotics.lean) | `hatA0_eq_deriv_calHAV`, `hatC0_eq_div`, `cor_gammaCPAV`, `prop_firstaproximation_periodic`, `hatPeriodOfEnergy_first_order`, `nonvacuity_galileo_periodic_orbit` |
| [`PeriodicAsymptoticsErrata.lean`](Papers/arxiv_2405_14593/PeriodicAsymptoticsErrata.lean) | Literal printed `hatD1Paper`/`hatD2Paper` coefficients and counterexample `erratum_prop_firstaproximation_hatD_paper` |
| [`MonodromySetup.lean`](Papers/arxiv_2405_14593/MonodromySetup.lean) | `tildeBHat`, `hatBMat`, 4D block-diagonal Jacobian (`hasFDerivAt_calHCPFullField_circ`) |
| [`MonodromyPropagator.lean`](Papers/arxiv_2405_14593/MonodromyPropagator.lean) | `lem_scaled_eigenvalues`, 4D monodromy `monodromy4D` and characteristic polynomial factorization (`monodromy4D_charpoly_eq`) |
| [`MonodromyTrace.lean`](Papers/arxiv_2405_14593/MonodromyTrace.lean) | `hatPsi0`, `hatN1`, `monodromyNormal_trace_master`, `lem_trace_fondamental_matrix_near_zero`, `hatN1_limit_one`, `hatN1_limit_two` |
| [`MonodromyResonantSplitting.lean`](Papers/arxiv_2405_14593/MonodromyResonantSplitting.lean) | Resonant `hatN1_det_near_resonance`, counterexample `erratum_lem_trace_fondamental_matrix_resonance` (`k = 1, 2`) |
| [`MonodromyResonance.lean`](Papers/arxiv_2405_14593/MonodromyResonance.lean) | `rem_mathbfL`, `lem_mathbfL`, `lem_Gamkpm`, `muCP0True` vs `muCP0Paper`, `erratum_muCP0Paper_no_minus_one_galileo` |
| [`MonodromyEigenvalues.lean`](Papers/arxiv_2405_14593/MonodromyEigenvalues.lean) | `exclZero`, `exclRes`, `prop_eigenvalues_monodromy_near_zero`, `prop_eigenvalues_monodromy_repaired`, `erratum_prop_eigenvalues_monodromy_resonance` |
| [`MonodromyStability.lean`](Papers/arxiv_2405_14593/MonodromyStability.lean) | Floquet stability (`elliptic_of_abs_trace_lt_two`, `saddle_of_two_lt_abs_trace`), `cor_periodic_stability_repaired`, `erratum_cor_fixed_hatGamma0_1_hyperbolic`, `rem_monodromy_galileo_witness` |
| [`MonodromyRefined.lean`](Papers/arxiv_2405_14593/MonodromyRefined.lean) | `thm_eigenvalues_monodromy_more_near_zero`, `thm_eigenvalues_monodromy_more_sharp_global`, `thm_eigenvalues_monodromy_more_repaired`, `erratum_thm_eigenvalues_monodromy_more_k1` |

## Verification

Build, lint, and audit the formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2405_14593'
```
