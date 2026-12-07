# Formalization of `arXiv:2412.19410`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Félix del Teso and Julio D. Rossi, *Game theoretical asymptotic mean value properties for non-homogeneous $p$-Laplace problems* (`arXiv:2412.19410`, DOI `10.1007/s00526-025-03181-5`).

## Scope

Every compiled definition, lemma, proposition, theorem, and corollary of `main.tex` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms. Three minor printed discrepancies in the source TeX (Theorem 1.2 remainder order, Lemma 3.4 ball-radius subscript, and Theorem 2.6 / Theorem 2.7 / Theorem 5.2 truncation parameter range $\varepsilon \in (0, 1]$) are accompanied by formal counterexamples and sharp repairs; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Game theoretical asymptotic mean value properties for non-homogeneous $p$-Laplace problems*
- **Author(s)**: Félix del Teso, Julio D. Rossi
- **Copyright**: Copyright © 2025 Félix del Teso, Julio D. Rossi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19410 (`arXiv:2412.19410v1`); DOI: https://doi.org/10.1007/s00526-025-03181-5; Calculus of Variations and Partial Differential Equations
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2412_19410` and are exported via `Papers/arxiv_2412_19410.lean`.

### Shared Library Foundations (`PaperLib/`)

- `PaperLib/Analysis/NonlinearPotentialPDE/PLaplacian/ViscositySolution.lean` (`namespace Viscosity`): viscosity sub-, super-, and solutions of the $p$-Laplace equation $\Delta_p u = f$ (`IsPLaplaceSubsolOn`, `IsPLaplaceSupersolOn`, `IsPLaplaceSolOn`), semijet and classical $C^2$ characterizations, and test-function regularity reductions.
- `PaperLib/Analysis/NonlinearPotentialPDE/PLaplacian/ViscosityComparison.lean` (`namespace Viscosity`): unconditional viscosity comparison principle (`Viscosity.pLaplace_comparison`, `Viscosity.pLaplace_comparison_of_continuousOn`) and Dirichlet uniqueness (`Viscosity.pLaplace_dirichlet_unique`) for $p > 2$ via sup-/inf-convolution, Alexandrov's theorem, and Tartar–Lindqvist monotonicity.

### Paper Modules (`Papers/arxiv_2412_19410/`)

- `Defs.lean`: parameters ($\alpha, \beta, \gamma$), signed power $J_p$, Appendix A geometric-arithmetic mean identities (`geom_mean_eq_ciInf_arith_mean`, `abs_geom_mean_sub_csInf_Icc_le`), truncations `(M-m)` and `(H_T)` (`IsTruncationPair`, `isTruncationPair_truncLower_truncUpper`), normalized $p$-Laplacian $\Delta_p^{\mathrm{N}}$, averaging operators $\mathcal{M}_r, \mathcal{A}_\varepsilon^\pm, \mathcal{A}_\varepsilon$, Lemma 3.2 well-definedness (`exists_eps_wellDefined_avgOp`), uniform exterior ball condition `(A_Ω)` (`HasUniformExteriorBall`), and Appendix B viscosity definitions and Remark B.1–B.4 bridges.
- `BaseExpansions.lean`: Taylor and ball-moment identities, Lemma 3.5 (`abs_sup_ball_sub_grad_le`, `sup_ball_sub_isLittleO_grad`), Lemma 3.4 (`exists_abs_tugOfWarMean_sub_le` + `counterexample_tugOfWarMean_unscaled_ball`), and Theorem 1.1 (`tugOfWarMean_sub_isLittleO`, `tugOfWar_viscosity_iff`).
- `DelTesoLindgren.lean`: Theorem 1.2 (`delTesoLindgrenOp_sub_isLittleO`, `delTesoLindgren_viscosity_iff`, and `counterexample_delTesoLindgren_littleO_sq`).
- `AsymptoticExpansion.lean`: Proposition 3.3 (`avgOpPos_sub_isLittleO`, `avgOpNeg_sub_isLittleO`, `avgOpSmooth_sub_isLittleO`), Proposition 3.6 (`exists_abs_avgOpPos_sub_le`, `exists_abs_avgOpNeg_sub_le`, `exists_abs_avgOpSmooth_sub_le`), Theorem 2.1 (`main_asymptotic_expansion_p_gt_two`, `avgOpSmooth_neg_at_zero_asymptotic_expansion`), Proposition 3.7 / Theorem 2.3 (`classicalPLaplacian_le_iff_avgOpPos`, `le_classicalPLaplacian_iff_avgOpPos`, `classicalPLaplacian_le_iff_avgOpNeg`, `le_classicalPLaplacian_iff_avgOpNeg`), and Corollary 2.4 / Corollary 3.8 (`isPLaplaceSolOn_iff_isAMVPSolOn_avgOpUpper`, `isPLaplaceSolOn_iff_isAMVPSolOn_avgOpLower`).
- `DPP.lean`: Borel measurability of $\mathcal{A}_\varepsilon^\pm[\varphi]$, Lemma 4.2 comparison and uniqueness (`dpp_comparison_upper`, `dpp_comparison_lower`, `dpp_unique_upper`, `dpp_unique_lower`), Lemma 4.3 barriers (`exists_dpp_barriers_upper`, `exists_dpp_barriers_lower`), and Lemma 4.4 monotone iteration and existence/uniqueness (`dppIter_converges_upper`, `dppIter_converges_lower`, `existsUnique_dppSol_upper`, `existsUnique_dppSol_lower`, `existsUnique_dppSol_trunc_Ioo_upper`, `existsUnique_dppSol_trunc_Ioo_lower`).
- `DPPBarrier.lean`: radial barrier $W(x) = \|x\|^{-(p+d-2)/(p-1)}$, Lemma 4.5 uniform $L^\infty$ bounds and boundary estimates (`dpp_uniform_bound_upper`, `dpp_uniform_bound_lower`, `dpp_boundary_tendsto_upper`, `dpp_boundary_tendsto_lower`, `dpp_boundary_limsup_le_upper`, `dpp_boundary_le_liminf_upper`), plus boundary/truncation sharpness witnesses (`not_hasUniformExteriorBall_punctured_ball`, `empty_truncation_interval_pathology`).
- `DPPConvergence.lean`: Barles–Souganidis scheme (`dppScheme`), Lemma 4.6 monotonicity and shift invariance (`dppScheme_mono_upper`, `dppScheme_shift_add_upper` and lower counterparts), half-relaxed limit viscosity sub-/supersolution proofs (`isDirichletPLaplaceSubsol_upperHalfRelaxedLimit_upper`, `isDirichletPLaplaceSupersol_lowerHalfRelaxedLimit_upper`), and Theorem 2.6 (`thm_DPPexsandconv_upper`, `thm_DPPexsandconv_lower`, `dpp_existsUnique_and_tendstoUniformlyOn_upper`, `dpp_existsUnique_and_tendstoUniformlyOn_lower`).
- `GameMeasure.lean`: measurable history-dependent strategies (`GameStrategy`), Markov transition kernel (`gameKernel`), Ionescu–Tulcea trajectory probability measure (`gameMeasure`), exit stopping time (`exitTime`), geometric exit tail and uniform finite expected stopping time (`exitTime_geometric_tail`, `ae_exitTime_ne_top`, `exists_uniform_exitTime_bound`), realized and expected payoffs (`gamePayoff`, `expectedPayoff`), game values (`gameValueI`, `gameValueII`), uniform $L^1$ payoff bounds (`exists_uniform_expectedPayoff_bound`), and minimax inequality (`gameValueI_le_gameValueII`).
- `Game.lean`: Borel measurable $\delta$-optimal ball and parameter selectors (`optStrategyI`), optional stopping comparison (`gameValueI_ge_of_dppSubsol`, `gameValueII_le_of_dppSupersol`), Theorem 5.2 (`teo_valor_DPP`, `teo_valor_DPP_trunc`), and Theorem 2.7 (the general sign-changing game value theorem of Section 2.2: `gameValue_eq_dppSol_upper`, `gameValue_eq_dppSol_lower`, `gameValue_eq_unique_dppSol_upper_trunc`, `gameValue_eq_unique_dppSol_lower_trunc`).

## Main Statement Correspondence

| Source Reference | Lean Declaration (`Papers.arxiv_2412_19410.*`) |
| --- | --- |
| Theorem 1.1 (`thm:MaPaRo10`) | `tugOfWarMean_sub_isLittleO`, `tugOfWar_viscosity_iff` |
| Theorem 1.2 (`thm:dTLi21`) | `delTesoLindgrenOp_sub_isLittleO`, `delTesoLindgren_viscosity_iff`, `counterexample_delTesoLindgren_littleO_sq` |
| Theorem 2.1 (`thm:main-p-greater2`) | `main_asymptotic_expansion_p_gt_two`, `avgOpSmooth_neg_at_zero_asymptotic_expansion` |
| Theorem 2.3 (`thm:subsupersmooth-bis`) / Prop. 3.7 | `classicalPLaplacian_le_iff_avgOpPos`, `le_classicalPLaplacian_iff_avgOpPos`, `classicalPLaplacian_le_iff_avgOpNeg`, `le_classicalPLaplacian_iff_avgOpNeg` |
| Corollary 2.4 (`teo-f>0-intro-bis`) / Cor. 3.8 | `isPLaplaceSolOn_iff_isAMVPSolOn_avgOpUpper`, `isPLaplaceSolOn_iff_isAMVPSolOn_avgOpLower` |
| Theorem 2.6 (`thm:DPPexsandconv`) | `thm_DPPexsandconv_upper`, `thm_DPPexsandconv_lower`, `dpp_existsUnique_and_tendstoUniformlyOn_upper`, `dpp_existsUnique_and_tendstoUniformlyOn_lower` |
| Theorem 2.7 / Theorem 5.2 (`teo.valor.DPP`) | `teo_valor_DPP`, `teo_valor_DPP_trunc`, `gameValue_eq_dppSol_upper`, `gameValue_eq_dppSol_lower`, `gameValue_eq_unique_dppSol_upper_trunc`, `gameValue_eq_unique_dppSol_lower_trunc` |
| Lemma 3.2 | `exists_eps_wellDefined_avgOp` |
| Proposition 3.3 (`pro:asexp-greater2`) | `avgOpPos_sub_isLittleO`, `avgOpNeg_sub_isLittleO`, `avgOpSmooth_sub_isLittleO` |
| Lemma 3.4 (`lem:asexp-plapnorm`) | `exists_abs_tugOfWarMean_sub_le`, `counterexample_tugOfWarMean_unscaled_ball` |
| Lemma 3.5 (`lem:asexp-gradmod`) | `abs_sup_ball_sub_grad_le`, `abs_inf_ball_sub_grad_le` |
| Proposition 3.6 (`pro:asexp-greater2-quantitative`) | `exists_abs_avgOpPos_sub_le`, `exists_abs_avgOpNeg_sub_le`, `exists_abs_avgOpSmooth_sub_le` |
| Lemma 4.2 (`lem:comparisonDPP`) | `dpp_comparison_upper`, `dpp_comparison_lower`, `dpp_unique_upper`, `dpp_unique_lower` |
| Lemma 4.3 (`lem:barrier`) | `exists_dpp_barriers_upper`, `exists_dpp_barriers_lower` |
| Lemma 4.4 | `dppIter_converges_upper`, `dppIter_converges_lower`, `existsUnique_dppSol_upper`, `existsUnique_dppSol_lower` |
| Lemma 4.5 (`lem:unifBarr+boundaryesti`) | `dpp_uniform_bound_upper`, `dpp_uniform_bound_lower`, `dpp_boundary_tendsto_upper`, `dpp_boundary_tendsto_lower` |
| Lemma 4.6 | `dppScheme_mono_upper`, `dppScheme_mono_lower`, `dppScheme_shift_add_upper`, `dppScheme_shift_add_lower` |
| Lemma A.1 (`lem:ident-crucial`) | `geom_mean_eq_ciInf_arith_mean` |
| Lemma A.2 (`lem:gm-am-aprox`) | `abs_geom_mean_sub_csInf_Icc_le` |
| Appendix B (Defs. B.1, B.2, B.3; Rems. B.1–B.4) | `IsBallPLaplaceSolOn`, `IsDirichletPLaplaceSol`, `IsAMVPSolOn`, `isBallPLaplaceSubsolOn_iff_isPLaplaceSubsolOn`, `isBallPLaplaceSupersolOn_iff_isPLaplaceSupersolOn` |

## Formalization Notes

Source verified against `main.tex` (`arXiv:2412.19410`, DOI `10.1007/s00526-025-03181-5`, Félix del Teso and Julio D. Rossi, *Game theoretical asymptotic mean value properties for non-homogeneous $p$-Laplace problems*). All three items below are minor, locally repairable discrepancies in the printed statements that do not affect the main theorems of the paper.

### 1. Theorem 1.2 (`thm:dTLi21`, `main.tex:336`) — Remainder order in the viscosity characterization

- **Compiled claim**: In the concluding sentence of Theorem 1.2 (`main.tex:336`), it is stated that a continuous function $u$ satisfies $\Delta_p u(x) = f(x)$ in the viscosity sense if and only if $\mathcal{L}_r[u](x) = f(x) + o(r^2)$ in the viscosity sense.
- **Discrepancy**: Because the operator $\mathcal{L}_r[\varphi](x)$ in `main.tex:329` is already normalized by $r^{-p}$, its $C^2$ asymptotic expansion in `main.tex:333` has remainder $o(1)$ (and $O(r^2)$ for smooth functions with nonvanishing gradient, not $o(r^2)$).
- **Counterexample**: `Papers.arxiv_2412_19410.counterexample_delTesoLindgren_littleO_sq` (`Papers/arxiv_2412_19410/DelTesoLindgren.lean`) shows under standard Lean axioms that for $d = 1$, $p = 4$, $\Omega = B_1(0) \subset \mathbb{R}$, $u(y) = y_0 + \frac{1}{2} y_0^2$, and $f(y) = 3(1 + y_0)^2$, the function $u \in C^\infty(\Omega)$ is a classical and viscosity solution of $\Delta_4 u = f$ with $\nabla u(0) \ne 0$, yet $\mathcal{L}_r[u](0) - f(0) = \frac{5}{28} r^2 \ne o(r^2)$ as $r \to 0^+$.
- **Repair**: Replacing $o(r^2)$ by $o(1)$ yields the sharp equivalence, proved in `Papers.arxiv_2412_19410.delTesoLindgren_viscosity_iff` (with one-sided versions `isPLaplaceSubsolOn_iff_delTesoLindgren` and `isPLaplaceSupersolOn_iff_delTesoLindgren`).

### 2. Lemma 3.4 (`lem:asexp-plapnorm`, `main.tex:1024`) — Ball radius in the $\|D^3 \varphi\|_{L^\infty}$ subscript

- **Compiled claim**: Lemma 3.4 (`main.tex:1016–1027`) bounds the remainder $E_1(\varphi, r)$ in $\mathcal{M}_r[\varphi](x) - \varphi(x) = r^2 \Delta_p^{\mathrm{N}} \varphi(x) + r^2 E_1(\varphi, r)$ for $r \in (0, \overline{R})$ by $K \bigl(\|D^3 \varphi\|_{L^\infty(B_{\overline{R}}(x))} + |D^2\varphi(x)|^2 / |\nabla\varphi(x)|\bigr) r$.
- **Discrepancy**: The tug-of-war averaging operator $\mathcal{M}_r[\varphi](x)$ samples $\varphi$ on the scaled ball $B_{\gamma r}(x)$ with $\gamma = \sqrt{2(p + d)} > 1$. When $r \in (0, \overline{R})$ approaches $\overline{R}$, $B_{\gamma r}(x)$ extends outside $B_{\overline{R}}(x)$, so the $L^\infty$ norm of $D^3 \varphi$ over $B_{\overline{R}}(x)$ alone cannot control $\mathcal{M}_r[\varphi](x)$ for arbitrary $\varphi \in C^3(B_R(x))$.
- **Counterexample**: `Papers.arxiv_2412_19410.counterexample_tugOfWarMean_unscaled_ball` (`Papers/arxiv_2412_19410/BaseExpansions.lean`) shows under standard Lean axioms that for $d = 1$, $p = 2$, and every constant $K > 0$, the smooth function $\varphi(y) = y_0 + \mathrm{expNegInvGlue}(y_0)$ (with $\nabla \varphi(0) \ne 0$) violates the unscaled $B_{\overline{R}}(0)$ bound for every $\overline{R} \in (0, R)$ at an explicit radius $r = \frac{2}{3}\overline{R} \in (0, \overline{R})$.
- **Repair**: Choosing $\overline{R} > 0$ with $\gamma \overline{R} \le R / 2$ and taking the third-derivative norm over $B_{\gamma \overline{R}}(x)$ gives the sharp quantitative estimate proved in `Papers.arxiv_2412_19410.abs_tugOfWarMean_sub_le_of_le` and `Papers.arxiv_2412_19410.exists_abs_tugOfWarMean_sub_le`, which suffices for Proposition 3.6 and all subsequent results.

### 3. Theorem 2.6 (`thm:DPPexsandconv`, `main.tex:734`), Theorem 2.7 (`main.tex:804`), and Theorem 5.2 (`teo.valor.DPP`, `main.tex:1777`) — Truncation parameter range $\varepsilon \in (0, 1]$

- **Compiled claim**: Theorem 2.6 (`main.tex:734`) asserts existence and uniqueness of a bounded Borel solution $u_\varepsilon$ of the DPP "For every $\varepsilon > 0$" under the canonical truncations `(M-m)` ($m(\varepsilon) = \varepsilon^{2/(2+\alpha)} = \varepsilon^{2(p-1)/(3p-4)}$, $M(\varepsilon) = \varepsilon^{-2/(2-\alpha)} = \varepsilon^{-2(p-1)/p}$, where $\alpha = (p-2)/(p-1)$), and Theorem 2.7 (`main.tex:804`) / Theorem 5.2 (`main.tex:1777`) likewise omit the explicit upper bound $\varepsilon \le 1$ (whereas Section 4 Lemmas 4.2–4.5 restrict to $\varepsilon \in (0, 1)$).
- **Discrepancy**: For any $p > 2$ and $\varepsilon > 1$, one has $m(\varepsilon) > 1 > M(\varepsilon)$, so the parameter interval $[m(\varepsilon), M(\varepsilon)]$ in the infimum/supremum defining $\mathcal{A}_\varepsilon^\pm$ is empty (making $\inf_\emptyset = +\infty$ and $\sup_\emptyset = -\infty$ in $\overline{\mathbb{R}}$, and in the real-valued formalization collapsing $\mathcal{A}_\varepsilon^+[1](x)$ to $0 \ne 1$).
- **Counterexample**: `Papers.arxiv_2412_19410.empty_truncation_interval_pathology` and `Papers.arxiv_2412_19410.avgOpPos_const_one_eq_zero_of_one_lt` (`Papers/arxiv_2412_19410/DPPBarrier.lean`) prove under standard Lean axioms that for every $p > 2$ and $\varepsilon > 1$, $M(\varepsilon) < m(\varepsilon)$, $[m(\varepsilon), M(\varepsilon)] = \emptyset$, the extended-real infimum/supremum collapse to $\top$/$\bot$, and $\mathcal{A}_\varepsilon^+[1](x) = 0$.
- **Repair**: Restricting to $\varepsilon \in (0, 1]$ (equivalently $0 < m(\varepsilon) \le M(\varepsilon)$) yields the sharp existence, uniqueness, uniform convergence, and game-value theorems proved in `Papers.arxiv_2412_19410.dpp_existsUnique_and_tendstoUniformlyOn_upper`, `dpp_existsUnique_and_tendstoUniformlyOn_lower`, `thm_DPPexsandconv_upper`, `thm_DPPexsandconv_lower`, `gameValue_eq_unique_dppSol_upper_trunc`, `gameValue_eq_unique_dppSol_lower_trunc`, and `teo_valor_DPP_trunc`.
