# Clustering in Causal Attention Masking (`arXiv:2411.04990v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikita Karagodin, Yury Polyanskiy, and Philippe Rigollet, *"Clustering in Causal Attention Masking"* (`arXiv:2411.04990v2`, 2024).

## Source & Attribution

- **Title**: *Clustering in Causal Attention Masking*
- **Author(s)**: Nikita Karagodin, Yury Polyanskiy, Philippe Rigollet
- **Copyright**: Copyright © 2024 Nikita Karagodin, Yury Polyanskiy, Philippe Rigollet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.04990 (`arXiv:2411.04990v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Open conjectures Conjecture 1 and Conjecture 2 (`main_arxiv.tex:453-467`) are formalized as explicit `Prop` definitions (`Papers.arxiv_2411_04990.ConjectureSingleTopEigenvalueClustering` and `Papers.arxiv_2411_04990.ConjectureMultiTopEigenvalueClustering`) rather than axioms.

## Overview & Module Structure

All paper declarations live inside `namespace Papers.arxiv_2411_04990` and are organized across the modules under [`Papers/arxiv_2411_04990/`](Papers/arxiv_2411_04990/). Reusable paper-independent foundations were extracted into four depth-3 `PaperLib` modules under standard Lean axioms (`PaperLib.Dynamics.Hyperbolic.{ShiftedDichotomy,CenterStableGraph,CenterStableBasin}` and `PaperLib.Geometry.Sphere.CapAreaExact`).

| Paper Statement (`main_arxiv.tex`) | Lean Declaration (`Papers.arxiv_2411_04990.*`) | Module | Notes |
| --- | --- | --- | --- |
| Eq. `(SA)` (`L285-292`) | `selfAttentionZ`, `selfAttentionField` | `Defs` | Full attention normalizing factor and spherical tangent field |
| Eq. `(CSA)` (`L300-307`) | `causalAttentionZ`, `causalAttentionField`, `IsCausalAttentionSolution` | `Defs` | Causally masked normalizing factor, vector field, and ODE predicate |
| Lemma 1 (`L395-401`) | `single_token_asymptotic_rates`, `lemma1_shared_constant_counterexample` | `SingleTokenDynamics`, `SingleTokenCounterexample` | Proved with independent rates $C_1 e^{-c_1 t}$ and $C_2 t^{-1}$; shared-$c$ counterexample on $\mathbb{R}^3$ |
| Theorem 4.1 (`L435-440`) | `causalAttention_identity_value_ae_clustering`, `thm1_dim_one_counterexample` | `GlobalCollapse` | Almost-sure global collapse to $x_1(0)$ for $V = I_d$, $d \ge 2$, $n \ge 1$; $d = 1$ counterexample |
| Conjecture 1 (`L453-459`) | `ConjectureSingleTopEigenvalueClustering` | `Defs` | Open conjecture for simple top positive eigenvalue ($\{\xi, -\xi\}$) |
| Conjecture 2 (`L462-467`) | `ConjectureMultiTopEigenvalueClustering` | `Defs` | Open conjecture for higher-multiplicity top positive eigenvalue ($\dim L \ge 2$) |
| Eqs. `(CSA-2d)`, `(IntPot)` (`L574-584`) | `interactionH`, `interactionG`, `causalAttention2DZ`, `causalAttention2DField` | `Defs` | Polar interaction potential $h(x)$, derivative $g(x) = h'(x)$, and 2D ODE |
| Rényi & Strong Rényi centers (`L593-603`) | `IsRenyiCenterSubseq`, `IsStrongRenyiCenterSubseq` | `Defs` | Subsequence predicates on $\mathbb{S}^{d-1}$ |
| Lemma 2 (`L634-655`) | `lemma_meta`, `lemma_meta_sphericalDist`, `lemma_meta_subseq` | `StrongRenyi` | Metastability bound on $[0, T]$ for strong Rényi centers |
| Remark 1 (after Lemma 2, `L676-691`) | `remark_meta_c_of_one_lt`, `remark_meta_time_bd` | `StrongRenyi` | Sufficient conditions $c > 1$ (for $\beta > 1$) and $T_j s_j < e^{c^2/2 - c^4/(24\beta)} \varepsilon$ |
| Theorem 5.1 (`L721-746`) | `thm_fixed_centers`, `thm_fixed_centers_ae_addCircle`, `thm_fixed_centers_ae_real` | `FixedCentersTheorem`, `FixedCentersErrata` | Almost-sure exponential convergence to $\varepsilon \beta^{-1/2}$-clustered equilibria (with repaired sign on $-N g(\dots)$); non-vacuity and sharpness witnesses |
| Lemma 3 (`L765-777`) | `lemma_convergence_ae_sphere`, `lemma_convergence_ae_addCircle`, `lemma_convergence_ae_real`, `lemma_convergence_c1_counterexample` | `SequentialGradientTheorems`, `SequentialGradientCounterexample` | Almost-everywhere exponential convergence of sequential gradient-like flows ($E_k \in C^2$); $C^1$ sliding-mode counterexample |
| Remark 2 (`L781-794`) | `remark_interaction_sufficient`, `remark_interaction_numerical_witness_and_erratum` | `FixedCentersTheorem`, `FixedCentersErrata` | Explicit logarithmic parameter regime $\beta \gtrsim \log N$ and exact threshold analysis for $\varepsilon = 0.1, c = 6.5$ |
| Lemma 4 (`L888-914`) | `interactionH_periodic`, `interactionG_periodic`, `interactionH_neg`, `interactionG_neg`, `interactionH_nonneg_of_mem_Icc`, `strictMonoOn_interactionH_Icc_tauStar`, `strictAntiOn_interactionH_Icc_tauStar_pi`, `inv_sqrt_add_half_lt_tauStar`, `tauStar_lt_inv_sqrt`, `interactionH_lt_of_pos`, `lemma_interaction_lower_of_mem_Ioc`, `interactionG_gt_of_lt`, `interactionG_gt_neg_of_mem_Ioc_pi_div_two`, `interactionG_gt_neg_of_one_le` | `InteractionPotential` | Complete properties of $h$ and $g$, plus domain counterexamples `lemma_interaction_item4_counterexample` and `lemma_interaction_item5_counterexample` |
| Lemma 5 (`L1018-1030`) | `lem_interaction`, `lem_interaction_eq_bound`, `lem_interaction_counterexample_neg_eps`, `lem_interaction_counterexample_large_eps` | `InteractionPotential` | Sufficient inequalities for Theorem 5.1 under $0 < \varepsilon \le 0.1$, with counterexamples outside $0 < \varepsilon \le 0.1$ |
| Lemma 6 (`L1206-1215`) | `inner_mul_inner_le_of_abs_inner_le`, `inner_mul_inner_eq_iff` | `InteractionPotential` | Unit-vector inner product inequality and equality characterization |
| Appendix D.4 Lemma (`L1816-1825`) | `lintegral_strongRenyiCount_uniform`, `lintegral_strongRenyiCount_uniform_scaling`, `lintegral_strongRenyiCount_finrank_two`, `lintegral_strongRenyiCount_finrank_three`, `strongRenyi_dim_three_counterexample` | `StrongRenyi`, `StrongRenyiScaling` | Expected strong Rényi center count $1 / \sigma^{d-1}(B_\delta)$ for general $d$ with $\Theta(\delta^{-(d-1)})$ scaling, $d = 2$ ($\pi \delta^{-1}$), and repaired $d = 3$ ($(\sin^2(\delta/2))^{-1}$), plus $d = 3$ counterexample |

## Formalization Notes

During formalization of `arXiv:2411.04990v2` (`main_arxiv.tex`), nine minor statement discrepancies were identified and resolved with verified counterexamples and sharp repairs strictly under standard Lean axioms:

1. **Shared rate constant in Lemma 1 (`main_arxiv.tex:395-401`)**:
   - The compiled statement reuses the same constant $c > 0$ in both $\mathrm{dist}(x(t), L' \cap \mathbb{S}^{d-1}) \le C e^{-ct}$ and $\mathrm{dist}(x(t), L \cap \mathbb{S}^{d-1}) \le c t^{-1}$. When $L \subsetneq L'$ and the spectral gap is strictly less than $1$, the exponential rate $c_1$ is bounded above by the spectral gap whereas the $t^{-1}$ coefficient $C_2$ is bounded below by $1$ for generic initial conditions.
   - Counterexample: `Papers.arxiv_2411_04990.lemma1_shared_constant_counterexample` (`SingleTokenCounterexample.lean`) exhibits $V = \left(\begin{smallmatrix} 0 & 1 & 0 \\ 0 & 0 & 0 \\ 0 & 0 & -1/100 \end{smallmatrix}\right)$ on $\mathbb{R}^3$, where any exponential bound requires $c \le 1/100$ while any $O(t^{-1})$ bound requires $1 \le c$.
   - Repair: `Papers.arxiv_2411_04990.single_token_asymptotic_rates` (`SingleTokenDynamics.lean`) proves the theorem with independent positive constants $C_1, c_1, C_2 > 0$.

2. **Dimension bound $d \ge 2$ in Theorem 4.1 (`main_arxiv.tex:435-440`)**:
   - The compiled statement does not explicitly state $d \ge 2$ (or $n \ge 1$), whereas the center-stable manifold instability argument requires $\dim(\mathbb{S}^{d-1}) = d - 1 \ge 1$.
   - Counterexample: `Papers.arxiv_2411_04990.thm1_dim_one_counterexample` (`GlobalCollapse.lean`) proves that for $d = 1$ and $n = 2$, $\mathbb{S}^0 = \{-1, +1\}$ has zero-dimensional tangent spaces, so every constant trajectory $x(t) = x_0$ solves the causal attention ODE with $V = I_1$, the antipodal event $\{x_0 \mid x_0(1) \ne x_0(0)\}$ has product uniform spherical measure $1/2$, and almost-sure clustering fails.
   - Repair: `Papers.arxiv_2411_04990.causalAttention_identity_value_ae_clustering` (`GlobalCollapse.lean`) proves almost-sure clustering to $x_0(0)$ under the explicit hypotheses $d \ge 2$ and $n \ge 1$.

3. **Missing minus sign and energy scaling in Theorem 5.1 (`main_arxiv.tex:740, 1686`)**:
   - Line 740 writes $N g((c - 2\varepsilon)\beta^{-1/2}) < g(\varepsilon \beta^{-1/2})$, and line 1686 writes $E_k$ without the $\beta^{-1}$ prefactor. Since $g((c - 2\varepsilon)\beta^{-1/2}) < 0$ in the clustering regime, omitting the minus sign makes line 740 hold even when $g(\varepsilon \beta^{-1/2}) = 0$, whereas the proof (`main_arxiv.tex:1747`) and Lemma 5 (`main_arxiv.tex:1028`) require $-N g((c - 2\varepsilon)\beta^{-1/2}) < g(\varepsilon \beta^{-1/2})$ (and $\beta^{-1}$ scaling in $E_k$ to match the ODE derivative).
   - Witnesses: `Papers.arxiv_2411_04990.thm_fixed_centers_missing_minus_sign_witness` (`FixedCentersErrata.lean`) exhibits $(\beta, c, N, \varepsilon) = (20, 7, 3, \tau_{20}^* \sqrt{20})$ where line 740 holds while $-N g((c - 2\varepsilon)\beta^{-1/2}) < g(\varepsilon \beta^{-1/2})$ fails; `Papers.arxiv_2411_04990.thm_fixed_centers_raw_angle_separation_counterexample` (`FixedCentersErrata.lean`) records why circular geodesic separation on $\mathbb{S}^1$ (rather than unwrapped real differences) is needed.
   - Repair: `Papers.arxiv_2411_04990.fixedCentersE` (`FixedCentersAnalysis.lean`) includes the $-\beta^{-1}$ prefactor and `Papers.arxiv_2411_04990.thm_fixed_centers` (`FixedCentersTheorem.lean`) proves the theorem under $-N g((c - 2\varepsilon)\beta^{-1/2}) < g(\varepsilon \beta^{-1/2})$ and circular geodesic separation.

4. **Regularity of sequential energies in Lemma 3 (`main_arxiv.tex:771`)**:
   - The compiled statement assumes only $E_k \in C^1$, whereas the proof (`main_arxiv.tex:1655, 1678`) requires Lipschitz/absolute-continuity regularity of $\dot{\phi}_n$ and the $C^1$ center-stable manifold theorem.
   - Counterexample: `Papers.arxiv_2411_04990.lemma_convergence_c1_counterexample` (`SequentialGradientCounterexample.lean`) constructs $2\pi$-periodic causal $C^1$ energies on $\mathbb{R}^2$ with $Z_k \equiv 1$, isolated 1D critical points, and hyperbolic prefix equilibria, for which a positive-measure open rectangle slides in finite time onto the strongly unstable equilibrium $(0, 0)$.
   - Repair: `Papers.arxiv_2411_04990.lemma_convergence_ae_real`, `Papers.arxiv_2411_04990.lemma_convergence_ae_addCircle`, and `Papers.arxiv_2411_04990.lemma_convergence_ae_sphere` (`SequentialGradientTheorems.lean`) prove almost-everywhere exponential convergence under $E_k \in C^2$.

5. **Numerical thresholds in Remark 2 (`main_arxiv.tex:793`)**:
   - At $\varepsilon = 0.1$ and $c = 6.5$, $(c - 1 - 2\varepsilon)^2 / 2 = 5.3^2 / 2 = 14.045 > 14$ and $\frac{0.1}{5.5}\exp(3 \cdot 5.3^2 / 8) \approx 682.95 < 700$, so the example values $\beta = 14$ and $N = 700$ fall slightly outside the analytical inequalities.
   - Witness & repair: `Papers.arxiv_2411_04990.remark_interaction_numerical_witness_and_erratum` (`FixedCentersErrata.lean`) verifies both that $\beta = 14, N = 700$ violate the thresholds and that all $\beta \ge 2809/200$ (`14.045`) and $N \le 682$ satisfy all inequalities; `Papers.arxiv_2411_04990.remark_interaction_sufficient` (`FixedCentersTheorem.lean`) proves the regime theorem for all $0 < \varepsilon \le 1/10$.

6. **Domain restrictions for interaction potential bounds in Lemma 4 (`main_arxiv.tex:903-912`)**:
   - Item 4 (`main_arxiv.tex:903-906`) asserts $e^{-\beta x^2/2}(x - x^3/6) < h(x)$ for all $x > 0$ (which fails for $x \in (\pi, 2\pi)$, e.g. $x = 3\pi/2, \beta = 1$), and Item 5 (`main_arxiv.tex:911`) asserts $g(x) > -e^{-\beta x^2/2 + \beta x^4/24}\beta x^2$ for all $x > 0$ without $\beta \ge 1$ or $x \le \pi/2$ (which fails e.g. at $\beta = 1/100, x = \pi$).
   - Counterexamples & repairs: `Papers.arxiv_2411_04990.lemma_interaction_item4_counterexample` and `Papers.arxiv_2411_04990.lemma_interaction_item5_counterexample` (`InteractionPotential.lean`); repaired statements `Papers.arxiv_2411_04990.lemma_interaction_lower_of_mem_Ioc` (for $x \in (0, \pi]$), `Papers.arxiv_2411_04990.interactionG_gt_neg_of_mem_Ioc_pi_div_two` (for $\beta > 0, x \in (0, \pi/2]$), and `Papers.arxiv_2411_04990.interactionG_gt_neg_of_one_le` (for $\beta \ge 1, x > 0$).

7. **Omitted range $0 < \varepsilon \le 0.1$ in Lemma 5 (`main_arxiv.tex:1020-1025`)**:
   - The statement omits $0 < \varepsilon \le 0.1$, although the proof (`main_arxiv.tex:1033, 1051, 1061`) uses $\varepsilon < 0.1$ (and the bound fails for negative $\varepsilon$ or large $\varepsilon$).
   - Counterexamples & repairs: `Papers.arxiv_2411_04990.lem_interaction_counterexample_neg_eps`, `Papers.arxiv_2411_04990.lem_interaction_counterexample_large_eps`, and repaired theorems `Papers.arxiv_2411_04990.lem_interaction` and `Papers.arxiv_2411_04990.lem_interaction_eq_bound` (`InteractionPotential.lean`).

8. **Prefactor in expected strong Rényi center count for $d = 3$ (Appendix D.4, `main_arxiv.tex:1822`)**:
   - Line 1822 writes $1/\sigma^{d-1}(B_\delta) = (3 \sin^2(\delta/2))^{-1}$ for $d = 3$. On $\mathbb{S}^2 \subset \mathbb{R}^3$ with normalized probability measure $\sigma^2$ ($\sigma^2(\mathbb{S}^2) = 1$), the spherical cap of geodesic radius $\delta \in (0, \pi]$ has measure $\sin^2(\delta/2)$ (so a hemisphere $\delta = \pi/2$ has measure $1/2$ and expected count $2$, rather than $2/3$).
   - Counterexample & repair: `Papers.arxiv_2411_04990.strongRenyi_dim_three_counterexample` and `Papers.arxiv_2411_04990.lintegral_strongRenyiCount_finrank_three` (`StrongRenyi.lean`), alongside the general-dimension $\Theta(\delta^{-(d-1)})$ scaling theorem `Papers.arxiv_2411_04990.lintegral_strongRenyiCount_uniform_scaling` (`StrongRenyiScaling.lean`).

9. **Projection subspace notation in Conjecture 2 (`main_arxiv.tex:463`)**:
   - The prose defines $\xi$ as *"the normalized $L$-component of $x_1(0)$"*, while the accompanying formula writes $y_1 := \mathbf{P}_{L^\perp}(x_1(0))$ (where $\mathbf{P}_x$ in Section 2 projects onto $x^\perp$). Since the tokens are driven onto $L$ (not $L^\perp$), `Papers.arxiv_2411_04990.ConjectureMultiTopEigenvalueClustering` (`Defs.lean`) uses orthogonal projection onto $L$ (`L.starProjection`).
