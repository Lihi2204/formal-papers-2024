# Formalization of `arXiv:2411.08364` (Roy and You, 2024)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies and proof refinements found while formalizing Arindam Roy and Kevin You, *Non-zero values of a family of approximations of a class of $L$-functions* (`arXiv:2411.08364`), referencing `main.tex`. Every item below is paired with a repaired formal statement and/or a formal counterexample proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine `GeneralDirichletSeries` instances.

### Summary of Statement Discrepancies

1. **Lemma 2.4 (`main.tex:345-350, 372-389`): sign of the $\lambda$-exponent and false $\prod_{i=1}^k e^{\alpha_i t}$ factor**
   - **Source statement**: Lemma 2.4 states
     $$\left|\frac{1}{G(s)}\right| \gg \lambda^{2\sigma-\delta} \prod_{i=1}^k e^{\alpha_i t} \left(\frac{|\alpha_i s|}{2e}\right)^{\alpha_i (2\sigma - \delta)}$$
     for sufficiently large $\sigma$ and $t$.
   - **Discrepancies**:
     1. *Sign of the $\lambda$-exponent*: Since $G(s) := \lambda^{2s-\delta} \Omega(\delta - s)/\Omega(s)$ (`main.tex:201`), its reciprocal satisfies $|G(s)^{-1}| = \lambda^{\delta - 2\sigma} |\Omega(s)/\Omega(\delta - s)|$ with exponent $\delta - 2\sigma = -(2\sigma - \delta)$, not $2\sigma - \delta$. For any $\lambda > 1$ (e.g. $\lambda = 4$), the factor $\lambda^{2\sigma-\delta}$ grows exponentially faster than the Stirling product on horizontal rays ($\sigma \to +\infty$ at fixed $t$), contradicting the stated lower bound.
     2. *False exponential factor $\prod_{i=1}^k e^{\alpha_i t}$*: In `main.tex:372-373, 384-388`, the proof bounds $|\sin(\pi z_2)| \ge e^{\pi \alpha_i t}/4 \ge e^{\alpha_i t}/4$ ($z_2 = \alpha_i s + 1 - \alpha_i \delta - \beta_i$) while silently omitting Stirling's exponential factor $e^{-\mathrm{Im}(z)\arg(z)}$ on **both** $\Gamma(z_1)$ ($z_1 = \alpha_i s + \beta_i$) and $\Gamma(z_2)$. At fixed $\sigma$ as $t \to +\infty$, $\mathrm{Im}(z_1) = \mathrm{Im}(z_2) = \alpha_i t$ and $\arg(z_j) = \pi/2 - O_\sigma(t^{-1})$, so the combined Stirling factor $e^{-z_1.\mathrm{im}\,\arg(z_1) - z_2.\mathrm{im}\,\arg(z_2)} \asymp_\sigma e^{-\pi \alpha_i t}$ completely cancels $|\sin(\pi z_2)| \asymp e^{\pi \alpha_i t}$, leaving only polynomial growth $|G(\sigma + it)^{-1}| \asymp_\sigma \lambda^{\delta - 2\sigma} t^{A(2\sigma - \delta)}$. Consequently, even after correcting $\lambda^{2\sigma - \delta}$ to $\lambda^{\delta - 2\sigma}$, the lower bound with $\prod_{i=1}^k e^{\alpha_i t}$ fails as $t \to +\infty$ at every fixed $\sigma \ge 2$.
     *(Note that the proof of Lemma 2.5 at `main.tex:399-412` still succeeds without $\prod e^{\alpha_i t}$ because the Stirling powers $(|\alpha_i s|/(2e))^{\alpha_i(2\sigma - \delta)}$ dominate any exponential $\lambda^{2\sigma}$ once $\sigma \ge \sigma_a N^\gamma$; `main.tex:410` also writes $\max \alpha_i$ where $\min \alpha_i$ is used for the lower bound.)*
   - **Formalization & Counterexamples**:
     - Amended bound: `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_norm_inv_G_ge` (`Papers/arxiv_2411_08364/GammaRatio.lean`) proves the sharp lower bound with $\lambda^{\delta - 2\sigma}$ and without $\prod_{i=1}^k e^{\alpha_i t}$ for $\sigma_0 \le \mathrm{Re}(s)$ and $t_0 \le |\mathrm{Im}(s)|$.
     - Counterexample ($\lambda$-sign): `Papers.arxiv_2411_08364.errata_chi_bound_lambda_sign` (`Papers/arxiv_2411_08364/Sharpness.lean`) constructs `lambdaFourSeries` ($\lambda = 4$, $k = 1$, $\alpha_0 = 1/2$, $\beta_0 = 0$, $\delta = 1$, $a_n = 1$, $\lambda_n = n$) and disproves the $\lambda^{2\sigma-\delta}$ inequality as $\sigma \to +\infty$ at fixed $t \ge 2$.
     - Counterexample ($\prod e^{\alpha_i t}$ factor): `Papers.arxiv_2411_08364.errata_chi_bound_exp_t` and `errata_chi_bound_exp_t_of_re` (`Papers/arxiv_2411_08364/Sharpness.lean`) show on `riemannZetaSeries` ($\lambda = \sqrt{\pi}$, $k = 1$, $\alpha_0 = 1/2$, $\beta_0 = 0$, $\delta = 1$) that even with the corrected $\lambda^{\delta - 2\sigma}$ factor, the inequality with $\prod_{i=1}^k e^{\alpha_i t}$ fails as $t \to +\infty$ at every fixed $\sigma \ge 2$.

2. **Theorem 1.3 (`main.tex:220-232, 598-602, 696-700`): sign of $2\Psi$ when $a_1 = 0$, error-term typo, and $U \ge 0$**
   - **Source statement**: Theorem 1.3 defines
     $$2\Psi = \begin{cases} \log \lambda_2 & \text{if } a \neq a_1 = 0 \\ -\log \lambda_2 & \text{if } a = a_1 \neq 0 \\ 0 & \text{otherwise} \end{cases}$$
     (`main.tex:226-230`), deriving this in `main.tex:598-602` from $\Delta_{\varphi_3} \arg(\zeta_N^*(\delta - s) + a) = U \log \lambda_2 + O(1)$ when $a_1 = 0$. At the end of Section 4 (`main.tex:698-699`), the error is printed as $O_a(N^\gamma(T+U))$ (missing $\log$, cf. `main.tex:223`) and $\Psi = -\log \lambda_2$ is written instead of $2\Psi = -\log \lambda_2$.
   - **Note**: Along the downward left vertical edge $\varphi_3$ (from $-r + i(T+U)$ to $-r + iT$), when $a_1 = 0$, the leading term of $\zeta_N^*(\delta - s) + a = \zeta_N(\delta - s)$ is $a_2 \lambda_2^{-(\delta - s)} = a_2 \lambda_2^{-(\delta + r)} \lambda_2^{it}$, whose argument decreases by $U \log \lambda_2$ as $t$ runs down from $T + U$ to $T$. Thus $\Delta_{\varphi_3} \arg(\zeta_N^*(\delta - s) + a) = -U \log \lambda_2 + O(1)$ (not $+U \log \lambda_2 + O(1)$), matching the right-edge contribution when $a = a_1$. Consequently, the true value is
     $$2\Psi = -\bigl(\mathbf{1}_{a = a_1} + \mathbf{1}_{a_1 = 0}\bigr)\log \lambda_2,$$
     which equals $-\log \lambda_2$ if $a \neq a_1 = 0$ and $-2\log \lambda_2$ if $a = a_1 = 0$. In addition, Theorem 1.3 requires $U \ge 0$ (as well as $N \ge 2$; for $U \le 0$ the strip $T < t < T + U$ is empty while the asymptotic RHS is negative for large $-U$).
   - **Formalization & Counterexamples**:
     - Amended definition & theorem: `GeneralDirichletSeries.psiShift` (`Papers/arxiv_2411_08364/Defs.lean`) and `GeneralDirichletSeries.aValueCount_asymptotic` (`Papers/arxiv_2411_08364/Count.lean`, with `U ≥ 0` and `O_a(N^\gamma \log(T + U))`).
     - Counterexamples: on the genuine instance `zeroFirstSeries` ($a_1 = 0$, $a_n = 1$ for $n \ge 2$, $\lambda_n = n$, $\delta = 1$, $\lambda = \sqrt{\pi}$), `errata_count_psi_nonzero_a_zero_a1` (`Sharpness.lean`) disproves $2\Psi = +\log \lambda_2$ at $a = 1 \neq a_1 = 0$, and `errata_count_psi_zero_a_zero_a1` (`Sharpness.lean`) disproves $2\Psi = 0$ at $a = a_1 = 0$.

3. **Standing hypothesis $N \ge 2$ (`main.tex:171-173, 220-295`)**
   - **Source statement**: Theorems 1.2–1.8 do not explicitly state a lower bound on the truncation parameter $N$ (Section 1 mentions $a_2 \neq 0, a_3 \neq 0$ for the series $F$ at `main.tex:182` and notes $N \ge 3$ in Gonek–Montgomery at `main.tex:167`).
   - **Note**: At $N = 1$, Theorems 1.8, 1.7, and 1.2 all fail for $\tilde{Z}_1(s) = 1 + \chi(s)$:
     - for $a = 1$, $(\tilde{Z}_1(s) - 1) 2^s = \chi(s) 2^s \to 0$ as $\sigma \to +\infty$, leaving the disk $D(1, 1/2)$ (contradicting Theorem 1.8);
     - for $a = 2$, $\tilde{Z}_1(1/2 + it) = 2$ whenever $\chi(1/2 + it) = 1$, producing $\asymp U \log T$ critical-line $2$-values whereas $C U \log 1 = 0$ (contradicting Theorem 1.7);
     - consequently $N_{2,0}(T_0, T) / N_2(T_0, T)$ stays bounded away from $0$ along arbitrarily large $T$ (contradicting Theorem 1.2).
   - **Formalization & Counterexample**:
     - Amended theorems: `2 ≤ N` is stated explicitly in `strip_zero_free_region`, `aValueCount_asymptotic`, `aValue_cluster_bound`, `critical_zero_lower_bound`, `critical_aValue_upper_bound`, `tendsto_riemannZetaSeries_critical_aValue_proportion_zero`, and `tendsto_zetaTilde_critical_aValue_proportion_zero_fixed`. (The simplicity clause `critical_aValue_simple` in `Critical.lean` remains valid for all $N \ge 1$.)
     - Counterexample: `Papers.arxiv_2411_08364.errata_N_eq_one_counterexample` (`Papers/arxiv_2411_08364/SharpnessNOne.lean`) disproves all three conclusions at $N = 1$ on `riemannZetaSeries` ($\tilde{Z}_1(s)$).

4. **Theorem 1.6 (`main.tex:260-263`): omitted positive lower bound on $U$**
   - **Source statement**: Theorem 1.6 states that for real $a_n$ there exists $T_0 > 0$ such that for $T \ge T_0$,
     $$N_{0,0}(T, U) \ge \frac{A}{\pi}\bigl((T + U)\log(T + U) - T\log T\bigr) + O(U \log N)$$
     with no lower bound on $U > 0$.
   - **Note**: For any fixed $N \ge 2$ and large $T$, the zeros of $\zeta_N(s)$ in $[T, T + 1]$ on $\mathrm{Re}(s) = \delta/2$ are finite, so there exists a zero-free open subinterval $(T', T' + U) \subseteq (T, T + 1)$ with $U > 0$ and $N_{0,0}(T', U) = 0$, whereas the right-hand side is strictly positive once $\frac{A}{\pi}\log T > C \log N$.
   - **Formalization & Counterexample**:
     - Amended theorem: `GeneralDirichletSeries.critical_zero_lower_bound` (`Papers/arxiv_2411_08364/CriticalZero.lean`) proves the bound for all $N \ge 2$, $T \ge T_0$, and $U \ge U_0$ with $U_0 = 4$.
     - Counterexample: `Papers.arxiv_2411_08364.errata_critical_zero_small_U` (`Papers/arxiv_2411_08364/Sharpness.lean`) constructs such zero-free intervals on `riemannZetaSeries` at $N = 2$ for every $T_0, C \in \mathbb{R}$.

5. **Theorem 1.5 proof (`main.tex:720, 736-738, 756-757`): right-abscissa choice and notation**
   - **Note**: In the proof of Theorem 1.5 (`main.tex:720, 738`), taking the right boundary at $\sigma_r = \sigma_a N^\gamma$ in the $a = a_1$ case yields a lower bound $\int_T^{T+U} \log|\zeta_N(\sigma_r + it) - a|\,dt > (-\sigma_r \log \lambda_2 + \log(|a_2|/2)) U$, whose magnitude is $O(U N^\gamma)$ rather than $O_a(U)$ (or $O_a(U \log N)$). In addition, `main.tex:756-757` writes $N_{a,\epsilon}(T + U)$ instead of $N_{a,\epsilon}(T, U)$, and Theorem 1.5 implicitly requires $U \ge 0$.
   - **Formalization**: `Papers/arxiv_2411_08364/ClusterBounds.lean` (`GeneralDirichletSeries.aValue_cluster_bound`) repairs the proof by choosing an $N$-independent right abscissa $\sigma_R > \delta/2$ (depending only on $d$ and $a$) together with $T \ge T_a N^\gamma$ and $U \ge 0$, obtaining the stated $O_a(U \log N/\varepsilon) + O_a(N^{2\gamma}\log(T+U)/\varepsilon)$ bound.

6. **Theorem 1.7 proof (`main.tex:903, 908, 918, 923, 926`): sign of $b_2$ for negative real $a_n$**
   - **Note**: The proof defines $b_n = 2 a_n \lambda_n^{-\delta/2} \log \lambda_n$ (`main.tex:903`) and writes $|g(ic)| \ge b_2/10$ (`main.tex:908`) and $\sum_{n=3}^N b_n \le N^\nu$ (`main.tex:923`). When $a_2 < 0$, $b_2 < 0$ makes $|g(ic)| \ge b_2/10$ vacuous and flips the sign of the $b_2$-term in `main.tex:918`.
   - **Formalization**: `Papers/arxiv_2411_08364/Critical.lean` (`exists_critical_aValue_bound_of_sum_log_bound` and `critical_aValue_upper_bound`) uses $|b_n| = 2\|a_n\|\lambda_n^{-\delta/2}\log\lambda_n$ (`‖d.a 2‖`) throughout, yielding the bound $|g(ic)| \ge |b_2|/10$ valid for arbitrary real coefficients $a_n \in \mathbb{R}$.

7. **Theorem 1.8 (`main.tex:292`): center of the exterior right-half-plane disk**
   - **Source statement**: Theorem 1.8 states that if $\sigma \ge \sigma_a N^\gamma$ and $t \ge T_0$, then $\zeta_N(s) - a \in D(|a_1 - a|, |a_1 - a|/2)$ when $a \neq a_1$.
   - **Note**: The proof (`main.tex:521`) shows $|\zeta_N(s) - a_1| \le |a_1 - a|/2$, which places $\zeta_N(s) - a$ in the disk $D(a_1 - a, |a_1 - a|/2)$ centered at $a_1 - a \in \mathbb{C}$, not at the nonnegative real number $|a_1 - a|$. For instance, on `riemannZetaSeries` ($a_1 = 1$) with $a = 2$, $\zeta_N(s) - 2 \to -1$ lies in $D(-1, 1/2)$ and outside $D(|a_1 - 2|, |a_1 - 2|/2) = D(1, 1/2)$ for all $N \ge 2$ and arbitrarily large $\sigma, t$.
   - **Formalization & Counterexample**:
     - Amended theorem: `Papers.arxiv_2411_08364.GeneralDirichletSeries.strip_zero_free_region` (`Papers/arxiv_2411_08364/Strip.lean`) proves `d.h N a s ∈ Metric.ball (d.a 1 - a) (‖d.a 1 - a‖ / 2)` for $a \neq d.a\,1$ and $N \ge 2$.
     - Counterexample: `Papers.arxiv_2411_08364.errata_strip_disk_center` (`Papers/arxiv_2411_08364/Sharpness.lean`) proves that for every $N \ge 2$ and $T_0, \sigma_a, \gamma \in \mathbb{R}$, there exists $s$ with $T_0 \le \mathrm{Im}(s)$ and $\sigma_a N^\gamma \le \mathrm{Re}(s)$ such that $\tilde{Z}_N(s) - 2 \notin D(|a_1 - 2|, |a_1 - 2|/2)$.

## Source & Attribution

- **Title**: *Non-zero values of a family of approximations of a class of $L$-functions*
- **Author(s)**: Arindam Roy, Kevin You
- **Copyright**: Copyright © 2024 Arindam Roy, Kevin You (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08364 (`arXiv:2411.08364v2`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all mathematical definitions, preliminary lemmas, theorems, remarks, and proportion corollaries in `main.tex` (`arXiv:2411.08364`), together with formal counterexamples and adjusted formulations for the statement discrepancies documented in `## Formalization Notes`.

All declarations in `Papers.arxiv_2411_08364` and the supporting reusable modules in `PaperLib` are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no external megatheorem axioms.

Note on context and standing conventions:
- **Open conjecture context**: Conjecture 1.1 (`main.tex:135-142`, the $0\%$ critical-line $a$-value conjecture for $\zeta(s)$ itself) is defined as the `Prop` predicate `RiemannZeta.LesterConjecture` in `PaperLib/NumberTheory/LSeries/ZetaAValues.lean` for mathematical context; Theorems 1.2–1.8 establish the corresponding results unconditionally for $\tilde{Z}_N(s)$ and $\zeta_N(s)$ under standard Lean axioms.
- **Standing hypotheses**: All counting, strip, cluster, and critical-line theorems are formalized with the required truncation bound $N \ge 2$ (and $U \ge 0$, or $U \ge U_0 = 4$ in Theorem 1.6; see `## Formalization Notes` for why $N = 1$ and arbitrarily small $U > 0$ fail).
- **Non-vacuity**: `Papers.arxiv_2411_08364.generalDirichletSeries_nonvacuity` (`MainTheorems.lean`) exhibits `riemannZetaSeries` ($\tilde{Z}_N(s)$) as a concrete `GeneralDirichletSeries` with real coefficients (`IsRealCoeff`).

## Main Theorems & Source Map

All source references point to `main.tex` (`arXiv:2411.08364`).

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2411_08364.`) | Module |
|:--- |:--- |:--- |
| Conjecture 1.1 (135–142) | `RiemannZeta.LesterConjecture` | `PaperLib/NumberTheory/LSeries/ZetaAValues.lean` |
| Definitions of $F$, $\zeta_N$, $F_N$, $G$ (176–208) | `GeneralDirichletSeries`, `.F`, `.G`, `.zetaApprox`, `.aValueCount`, `.aValueStripCount`, `.aValueCriticalCount`, `riemannChi`, `zetaTilde`, `riemannZetaSeries` | `Defs.lean` |
| Theorem 1.2 (171–173, 286) | `tendsto_riemannZetaSeries_critical_aValue_proportion_zero`, `tendsto_zetaTilde_critical_aValue_proportion_zero_fixed` | `MainTheorems.lean` |
| Theorem 1.3 (220–232; Sec. 4, 555–702) | `GeneralDirichletSeries.aValueCount_asymptotic`, `GeneralDirichletSeries.exists_count_asymp_of_F_bound` | `Count.lean` |
| Remarks 1.4 & 1.9 for Theorem 1.3 (233–246, 303–308) | `riemannZetaSeries_count_asymptotic_of_one_lt_gamma` | `Count.lean` |
| Theorem 1.5 (248–259; Sec. 5, 704–760) | `GeneralDirichletSeries.aValue_cluster_bound`, `GeneralDirichletSeries.exists_cluster_bound_of_F_bound`, `riemannZetaSeries_cluster_of_one_lt_gamma` | `Cluster.lean`, `ClusterBounds.lean` |
| Clustering limit (254–257) | `GeneralDirichletSeries.tendsto_aValueStripCount_div_aValueCount` | `MainTheorems.lean` |
| Theorem 1.6 (260–263; Sec. 6, 760–861) | `GeneralDirichletSeries.critical_zero_lower_bound` | `CriticalZeroFactor.lean`, `CriticalZero.lean` |
| $100\%$ zero proportion (265–269) | `GeneralDirichletSeries.tendsto_critical_zero_proportion` | `MainTheorems.lean` |
| Theorem 1.7 (273–279; Sec. 7, 863–943) & Remark 1.10 (309–314) | `GeneralDirichletSeries.critical_aValue_simple`, `GeneralDirichletSeries.critical_aValue_upper_bound`, `riemannZetaSeries_critical_of_one_half_lt_nu` | `Critical.lean` |
| $0\%$ critical $a$-values (282–286) | `GeneralDirichletSeries.tendsto_critical_aValue_proportion_zero` | `MainTheorems.lean` |
| Theorem 1.8 (291–295; Sec. 3, 501–553) & Remark 1.9 (303–308) | `GeneralDirichletSeries.strip_zero_free_region`, `riemannZetaSeries_strip_of_one_lt_gamma`, `errata_strip_disk_center` | `Strip.lean`, `Sharpness.lean` |
| Lemma 2.1 (Littlewood, 318–329) | `littlewood_lemma_rectangle`, `exists_three_edge_argLift` | `DirichletEstimates.lean` |
| Lemma 2.2 (Stirling, 334–337) & Lemma 2.3 (digamma, 339–343) | `exists_gamma_stirling_asymptotic`, `norm_digamma_asymptotic_le` | `GammaRatio.lean` |
| Lemma 2.4 (345–350, repaired) | `GeneralDirichletSeries.exists_norm_inv_G_ge` | `GammaRatio.lean` |
| Lemma 2.5 (392–396) & Section 4.3 $\log\|g_N\|$ bound (685) | `GeneralDirichletSeries.exists_t0_for_G_decay`, `GeneralDirichletSeries.exists_norm_G_mul_rpow_lt`, `GeneralDirichletSeries.exists_log_norm_G_le_of_im_ge` | `GammaRatio.lean` |
| Lemma 2.6 (415–429) | `GeneralDirichletSeries.exists_norm_F_rpow_bound`, `.exists_norm_F_sub_a_one_le`, `.exists_norm_F_sub_a_one_mul_lam_two_sub_a_two_le` | `DirichletEstimates.lean` |
| Lemma 2.7 (436–444) | `projAlpha`, `existsUnique_orthog_decomp`, `two_mul_projAlpha_eq_two_mul_re` | `DirichletEstimates.lean` |
| Lemma 2.8 (456–464) | `abs_integral_sin_mul_sin_le`, `integral_sin_sq_ge` | `DirichletEstimates.lean` |
| Lemma 2.9 (480–497) & vertical $\arg G$ asymptotics (Sec. 4.2, Sec. 6) | `GeneralDirichletSeries.argLiftG`, `.hasDerivAt_argLiftG`, `.exists_deriv_argLiftG_lt_zero`, `.exists_strictAntiOn_argLiftG`, `.exists_abs_argLiftG_sub_asymptotic_le` | `GammaArgument.lean` |
| Formalization notes counterexamples | `errata_chi_bound_lambda_sign`, `errata_chi_bound_exp_t`, `errata_chi_bound_exp_t_of_re`, `errata_count_psi_nonzero_a_zero_a1`, `errata_count_psi_zero_a_zero_a1`, `errata_critical_zero_small_U`, `errata_strip_disk_center`, `errata_N_eq_one_counterexample` | `Sharpness.lean`, `SharpnessNOne.lean` |

## Module Structure

### Paper Formalization (`Papers/arxiv_2411_08364/`)

- `Papers/arxiv_2411_08364.lean`: Root module re-exporting all 14 paper modules.
- `Papers/arxiv_2411_08364/Defs.lean`: `GeneralDirichletSeries`, $\zeta_N$, $h_N$, `psiShift`, `aValueCount`, `aValueStripCount`, `aValueCriticalCount`, `shift`, `conj`, `riemannChi`, `zetaTilde`, `riemannZetaSeries`, and analyticity/reflection lemmas.
- `Papers/arxiv_2411_08364/GammaRatio.lean`: Sectorial Stirling/digamma bounds, amended Lemma 2.4 (`exists_norm_inv_G_ge`), super-exponential decay (Lemma 2.5), and the Section 4.3 $\log|g_N|$ bound.
- `Papers/arxiv_2411_08364/GammaArgument.lean`: Smooth vertical argument lift `argLiftG`, derivative formula, eventual monotonicity (Lemma 2.9), and uniform vertical variation asymptotics (Sections 4.2 and 6).
- `Papers/arxiv_2411_08364/DirichletEstimates.lean`: Littlewood's rectangle formula (Lemma 2.1), Dirichlet polynomial growth/tail bounds (Lemma 2.6, Remarks 1.9–1.10), $\mathrm{proj}_\alpha$ (Lemma 2.7), sine integral estimates (Lemma 2.8), and compact zero finiteness.
- `Papers/arxiv_2411_08364/Strip.lean`: Zero-free vertical strip and exterior bounds (Theorem 1.8, Remark 1.9) and Backlund horizontal argument variation (Section 4.3).
- `Papers/arxiv_2411_08364/Count.lean`: $a$-value counting asymptotic $N_a(T, U)$ (Theorem 1.3, Remarks 1.4 and 1.9).
- `Papers/arxiv_2411_08364/Cluster.lean`: Monotonicity $N_{a,\varepsilon}(T, U) \le N_a(T, U)$ in the upper half-plane.
- `Papers/arxiv_2411_08364/ClusterBounds.lean`: Cluster upper bound for $N_a(T, U) - N_{a,\varepsilon}(T, U)$ (Theorem 1.5, Remark 1.9).
- `Papers/arxiv_2411_08364/Critical.lean`: Critical-line simplicity and $O(U \log N)$ upper bound for non-zero $a$-values (Theorem 1.7, Remark 1.10).
- `Papers/arxiv_2411_08364/CriticalZeroFactor.lean`: Phase-crossing bound, `t * log t` calculus helpers, divisor polynomial factorization, and right-edge bounds for $F_N$.
- `Papers/arxiv_2411_08364/CriticalZero.lean`: Critical-line zero lower bound (Theorem 1.6, repaired with $U_0 = 4$).
- `Papers/arxiv_2411_08364/MainTheorems.lean`: Headline proportion limits, Theorem 1.2 for $\tilde{Z}_N(s)$ (both growing-$N$ and fixed-$N$ forms), and non-vacuity witness.
- `Papers/arxiv_2411_08364/Sharpness.lean`: Genuine `GeneralDirichletSeries` witnesses (`lambdaFourSeries`, `zeroFirstSeries`) and counterexamples for Lemma 2.4 ($\lambda$-exponent sign and $\prod e^{\alpha_i t}$ factor), Theorem 1.3, small-$U$ failure of Theorem 1.6, and the Theorem 1.8 exterior disk center.
- `Papers/arxiv_2411_08364/SharpnessNOne.lean`: Counterexamples at $N = 1$ for Theorems 1.8, 1.7, and 1.2 on `riemannZetaSeries` ($\tilde{Z}_1(s)$).
- `## Formalization Notes`: Detailed statement discrepancies, repairs, and counterexample references.

### Supporting Reusable `PaperLib` Modules

- `PaperLib/Analysis/Complex/LittlewoodRectangle/Basic.lean`: Argument-lift algebra and rectangle argument principle on `Complex.IsArgLift` (`PaperLib/Analysis/Complex/ArgumentLift.lean`).
- `PaperLib/Analysis/Complex/LittlewoodRectangle/Rectangle.lean`: General Littlewood rectangle theorem equating weighted zero real parts to boundary log-modulus and argument integrals.
- `PaperLib/Analysis/Complex/LittlewoodRectangle/Backlund.lean`: Jensen--Backlund bound for argument variation of a holomorphic function along horizontal/vertical segments.
- `PaperLib/NumberTheory/LSeries/ZetaAValues.lean`: Open-conjecture predicate `RiemannZeta.LesterConjecture` for critical-line $a$-values of $\zeta(s)$.

## Verification

Checked on the final commit via:

```bash
lake build \
  PaperLib.Analysis.Complex.LittlewoodRectangle.Basic \
  PaperLib.Analysis.Complex.LittlewoodRectangle.Rectangle \
  PaperLib.Analysis.Complex.LittlewoodRectangle.Backlund \
  PaperLib.NumberTheory.LSeries.ZetaAValues
lake exe runLinter --no-build \
  PaperLib.Analysis.Complex.LittlewoodRectangle.Basic \
  PaperLib.Analysis.Complex.LittlewoodRectangle.Rectangle \
  PaperLib.Analysis.Complex.LittlewoodRectangle.Backlund \
  PaperLib.NumberTheory.LSeries.ZetaAValues
lake exe module-system Papers.arxiv_2411_08364 \
  PaperLib.Analysis.Complex.LittlewoodRectangle.Basic \
  PaperLib.Analysis.Complex.LittlewoodRectangle.Rectangle \
  PaperLib.Analysis.Complex.LittlewoodRectangle.Backlund \
  PaperLib.NumberTheory.LSeries.ZetaAValues
lake exe axioms --module Papers.arxiv_2411_08364
lake exe axioms --module PaperLib.Analysis.Complex.LittlewoodRectangle.Basic
lake exe axioms --module PaperLib.Analysis.Complex.LittlewoodRectangle.Rectangle
lake exe axioms --module PaperLib.Analysis.Complex.LittlewoodRectangle.Backlund
lake exe axioms --module PaperLib.NumberTheory.LSeries.ZetaAValues
```

All checks pass with zero warnings, zero `sorry`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
