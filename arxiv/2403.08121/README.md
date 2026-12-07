# Early Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Akshay Kumar and Jarvis Haupt, *"Early Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations"* (`arXiv:2403.08121v3`, 2025).

## Source & Attribution

- **Title**: *Early Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations*
- **Author(s)**: Akshay Kumar, Jarvis Haupt
- **Copyright**: Copyright © 2025 Akshay Kumar, Jarvis Haupt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08121 (`arXiv:2403.08121v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all theoretical results of `arXiv:2403.08121v3` (`main.tex`), including Assumption 1, Theorem 1 (early directional convergence of small-initialization empirical-loss gradient flow for $L > 2$ under square, logistic, and general locally Lipschitz losses), Lemma 2 (NCF gradient-flow convergence dichotomy and finite-time blowup rate via the unbounded o-minimal Kurdyka–Łojasiewicz inequality), Theorem 3 (rank-one KKT characterization for deep Leaky ReLU networks), Theorem 4 (rank-one KKT characterization for deep polynomial Leaky ReLU networks, $p \ge 2$), Remark 1, and Lemmas 5–19, together with non-vacuity witnesses on concrete multi-dimensional networks.
- **Verified discrepancies & repairs**: Six compiled statement or proof-step discrepancies found during formalization (including an $L = 3$ kink-hyperplane counterexample to unconditional necessity in Theorem 3(i), the $\mathbf{u}(t) \to \mathbf{0}$ counterexample to Lemma 2(2), and the un-convexified Clarke backpropagation inclusion in Lemma 16) are documented with compiling Lean 4 counterexamples and proved sharp repairs in [Formalization Notes](#formalization-notes). In addition, in the $\mathbf{u}(t) \to \mathbf{0}$ branch of the proof of Theorem 1 (`main.tex:947`), the trajectory bound on $[0, T_\varepsilon]$ is instantiated with $B_\varepsilon = 1 = \|\mathbf{w}_0\|_2 \ge \|\mathbf{u}(t)\|_2$ rather than $\varepsilon$, leaving the statement of Theorem 1 (with scenario choice and fixed KKT limit $\mathbf{u}_*$ quantified independently of $\varepsilon$ and $\delta$) unaffected.
- **Empirical sections outside mathematical scope**: Section 5.3 (Numerical Experiments), Appendix C.4 (Experimental Details), Remark 2 (`main.tex:1849–1851`), Tables 1–2, and Figures 1–5 describe PyTorch experiments, empirical visualizations, and stochastic projected gradient ascent heuristics and contain no mathematical claims to formalize.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`PaperLib/Optimization/VariationalAnalysis/UnboundedKL.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/UnboundedKL.lean) | Paper-independent unbounded o-minimal Kurdyka–Łojasiewicz inequality on $\{x \mid 1 < \|x\|\}$, radial/spherical gradient decomposition, and sharpness counterexamples |
| [`Defs.lean`](Papers/arxiv_2403_08121/Defs.lean) | Problem setup (`netOutputVec`, `netJacobian`, `IsSmoothHomogeneousNet`, `IsHomogeneousNet`), losses (`empiricalLoss`, `IsAdmissibleLoss`, `squareLoss`, `logisticLoss`), NCF (`ncf`, `normalizedNCF`, `sphereMaxProgram`), smooth/Clarke KKT predicates, and feed-forward architectures (`FFWeights`, `ffNet`, `ffNCF`, `leakyReLU`, `polyLeakyReLU`, `rankOneWeights`, `reducedNCF`) |
| [`FeedForwardClarke.lean`](Papers/arxiv_2403_08121/FeedForwardClarke.lean) | Local Lipschitz and $C^k$ regularity of activations and `ffNCF`, Remark 1 (`remark_zero_output_kkt_local`, `remark_zero_output_kkt`), and Lemma 15 (`lemma_chain_rule_non_diff`) |
| [`FeedForwardBackprop.lean`](Papers/arxiv_2403_08121/FeedForwardBackprop.lean) | Lemma 16 (`lemma_gd_nn_convexHull`, `lemma_gd_nn_contDiff`) and $3$-layer ReLU counterexample (`gd_nn_without_convexHull_counterexample`) |
| [`FeedForwardBalance.lean`](Papers/arxiv_2403_08121/FeedForwardBalance.lean) | Top-layer Clarke subgradient formula (`clarkeGrad_last_eq_sum`) and Lemmas 5 & 17 layerwise norm balance (`lemma_balance_ncf_diag`, `lemma_balance_ncf_linear`, `lemma_balance_ncf_rankOne`) |
| [`PolyLeakyReLUSmooth.lean`](Papers/arxiv_2403_08121/PolyLeakyReLUSmooth.lean) | Polynomial Leaky ReLU ($p \ge 2$) homogeneity, $C^1$ regularity, KKT equivalence bridges, and layer/node balance (`layer_euler_ffNCF`, `node_balance_ffNCF`) |
| [`PolyLeakyReLURankOne.lean`](Papers/arxiv_2403_08121/PolyLeakyReLURankOne.lean) | Rank-one forward propagation (`ffHiddenAct_rankOne`, `ffNCF_rankOne`) and layerwise partial gradients (`grad_ffNCF_last_mat`, `grad_ffNCF_hidden_mat`, `grad_reducedNCF_ofLp`) |
| [`PolyLeakyReLUKKT.lean`](Papers/arxiv_2403_08121/PolyLeakyReLUKKT.lean) | Theorem 4 (`thm_poly_leaky_relu_kkt_ne_one`, `thm_poly_leaky_relu_kkt_eq_one` and smooth variants) + Squared-ReLU witness (`exists_nonvacuous_poly_leaky_relu_kkt`) |
| [`HomogeneousAux.lean`](Papers/arxiv_2403_08121/HomogeneousAux.lean) | Lemmas 6–13, 18, 19 (`lemma_desing_func`, `lemma_euler_gen`, `lemma_gronwall_integral*`, `lemma_gronwall_monotone`, `lemma_euler`, `lemma_N_tilde_def`, `lemma_kkt_ncf`, `lemma_descent_lemma`, `lemma_pos_init`, `lemma_ncf_two_bound`, `lemma_ncf_two_global`, `lemma_gd_pgd`) and counterexamples |
| [`NCFConvergence.lean`](Papers/arxiv_2403_08121/NCFConvergence.lean) | Maximal NCF flow, Lemma 2 dichotomy (`lemma_ncf_convg`, `lemma_ncf_convg_ico`, `lemma_ncf_convg_global`), `u t → 0` counterexamples (`ncf_convg_zero_limit_nonneg_kkt_counterexample*`), blowup rate $\kappa / (T^* - t)^{1/(L-2)}$ (`ncf_blowup_rate_of_ico`), and Lemma 14 (`lemma_low_bd_U`) |
| [`DirectionalConvergence.lean`](Papers/arxiv_2403_08121/DirectionalConvergence.lean) | Theorem 1 (`thm_align_init`, `thm_align_init_exists`, `thm_align_init_squareLoss`, `thm_align_init_logisticLoss`), rescaled Grönwall closeness & local empirical flow existence (`rescaled_flow_closeness_and_existence`), and Squared-ReLU alignment witness (`exists_nonvacuous_squared_relu_thm_align_init`) |
| [`LeakyReLUKKTBase.lean`](Papers/arxiv_2403_08121/LeakyReLUKKTBase.lean) | Piecewise-linear iteration calculus, neighborhood perturbations of rank-one Leaky ReLU networks, and Bouligand backpropagation helpers |
| [`LeakyReLUKKTNecTwo.lean`](Papers/arxiv_2403_08121/LeakyReLUKKTNecTwo.lean) | Two-layer (`L = 2`) necessity reduction for rank-one Leaky ReLU KKT points (`two_layer_row_mem_clarkeGradSubdiff`) |
| [`LeakyReLUKKTNec.lean`](Papers/arxiv_2403_08121/LeakyReLUKKTNec.lean) | General-depth off-hyperplane necessity reduction (`off_hyperplane_row_mem_clarkeGradSubdiff`) |
| [`LeakyReLUKKTLinear.lean`](Papers/arxiv_2403_08121/LeakyReLUKKTLinear.lean) | Linear (`α = 1`) rank-one KKT characterization (`thm_leaky_relu_kkt_eq_one_aux`, `thm_leaky_relu_kkt_eq_one_smooth_aux`) |
| [`LeakyReLUKKTSuff.lean`](Papers/arxiv_2403_08121/LeakyReLUKKTSuff.lean) | Nonlinear (`α ≠ 1`) unconditional sufficiency direction (`thm_leaky_relu_kkt_ne_one_suff_aux`) |
| [`LeakyReLUKKT.lean`](Papers/arxiv_2403_08121/LeakyReLUKKT.lean) | Theorem 3 (`thm_leaky_relu_kkt_eq_one`, `thm_leaky_relu_kkt_ne_one_suff`, `thm_leaky_relu_kkt_ne_one_nec_norms_align`, `thm_leaky_relu_kkt_ne_one_two_layer`, `thm_leaky_relu_kkt_ne_one_off_hyperplane`), $L = 3$ counterexample (`leaky_relu_kkt_three_layer_counterexample`), and non-vacuity witness (`exists_nonvacuous_leaky_relu_kkt`) |
| [`../arxiv_2403_08121.lean`](Papers/arxiv_2403_08121/) | Top-level umbrella re-exporting all 16 paper modules |
| [Formalization Notes](#formalization-notes) | Mathematical discrepancies, compiling counterexamples, and repaired statements |

## Main Source Mapping

| Source Result | Location (`main.tex`) | Primary Lean Declaration(s) |
| :--- | :--- | :--- |
| Assumption 1 | 122–124 | `IsSmoothHomogeneousNet`, `IsHomogeneousNet` (`Defs.lean`) |
| Theorem 1 | 150–165 | `thm_align_init`, `thm_align_init_exists`, `thm_align_init_squareLoss`, `thm_align_init_logisticLoss` (`DirectionalConvergence.lean`) |
| Lemma 2 | 184–195 | `lemma_ncf_convg`, `ncf_blowup_rate_of_ico`, `not_global_ncf_flow_of_pos`, `ncf_convg_zero_limit_nonneg_kkt_counterexample*` (`NCFConvergence.lean`) |
| Theorem 3 | 285–301 | `thm_leaky_relu_kkt_eq_one`, `thm_leaky_relu_kkt_ne_one_suff`, `thm_leaky_relu_kkt_ne_one_nec_norms_align`, `thm_leaky_relu_kkt_ne_one_two_layer`, `thm_leaky_relu_kkt_ne_one_off_hyperplane` (`LeakyReLUKKT.lean`) |
| Theorem 4 | 307–324 | `thm_poly_leaky_relu_kkt_ne_one`, `thm_poly_leaky_relu_kkt_eq_one` (`PolyLeakyReLUKKT.lean`) |
| Remark 1 | 346–348 | `remark_zero_output_kkt_local`, `remark_zero_output_kkt` (`FeedForwardClarke.lean`) |
| Lemmas 5 & 17 | 443–455, 1166–1249 | `lemma_balance_ncf_diag`, `lemma_balance_ncf_linear`, `lemma_balance_ncf_rankOne` (`FeedForwardBalance.lean`) |
| Lemma 6 | 494–501 | `VariationalAnalysis.exists_unbounded_oMinimal_kl` (`UnboundedKL.lean`), `lemma_desing_func` (`HomogeneousAux.lean`) |
| Lemma 7 | 505–518 | `lemma_euler_gen` (`HomogeneousAux.lean`) |
| Lemma 8 | 521–538 | `lemma_gronwall_integral`, `lemma_gronwall_integral_real`, `lemma_gronwall_integral_of_integrable`, `lemma_gronwall_monotone` (`HomogeneousAux.lean`) |
| Lemmas 9–13 | 559–637 | `lemma_euler`, `lemma_N_tilde_def`, `lemma_kkt_ncf`, `lemma_descent_lemma`, `lemma_pos_init` (`HomogeneousAux.lean`) |
| Lemma 14 | 890–906 | `lemma_low_bd_U` (`NCFConvergence.lean`) |
| Lemma 15 | 1123–1126 | `lemma_chain_rule_non_diff` (`FeedForwardClarke.lean`) |
| Lemma 16 | 1130–1144 | `lemma_gd_nn_convexHull`, `lemma_gd_nn_contDiff` (`FeedForwardBackprop.lean`) |
| Lemma 18 | 1959–1965 | `lemma_ncf_two_bound`, `lemma_ncf_two_global` (`HomogeneousAux.lean`) |
| Lemma 19 | 1974–1987 | `lemma_gd_pgd` (`HomogeneousAux.lean`) |

## Formalization Notes

All items below concern compiled text in Akshay Kumar and Jarvis Haupt, *"Early Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations"* (`arXiv:2403.08121v3`, `main.tex`). Each entry is backed by a compiling Lean 4 counterexample satisfying all standing and local assumptions of the paper, together with a proved sharp repair, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 3(i): Necessity at Kink Hyperplanes for $L \ge 3$

- **Source location**: `arXiv:2403.08121v3`, `main.tex`, lines 285–293 (statement) and lines 1372–1435 (proof, specifically lines 1401–1404).
- **Discrepancy**: Theorem 3(i) asserts for all $L \ge 2$, $\alpha \ne 1$, and non-negative $\{\mathbf{a}_l\}_{l=1}^{L-1}, \{\mathbf{b}_l\}_{l=2}^{L-1}$ that $\overline{\mathbf{W}}_{1:L}$ is a non-zero Clarke KKT point of the constrained NCF if and only if the norm/alignment conditions hold and $\mathbf{b}_1$ is a non-zero Clarke KKT point of the reduced NCF problem (Eq. (11)). While sufficiency holds unconditionally for every $L \ge 2$ and $\alpha \in \mathbb{R}$, and necessity holds unconditionally when $L = 2$ or whenever $\mathbf{b}_1^\top \mathbf{x}_i \ne 0$ for every nonzero sample $\mathbf{x}_i$, necessity of the reduced-NCF KKT condition for $\mathbf{b}_1$ can fail at $L \ge 3$ when $\mathbf{b}_1^\top \mathbf{x}_i = 0$ on a nonzero sample (at a kink hyperplane). In that setting, the proof step `main.tex:1401–1404` relies on an un-convexified subdifferential substitution where an inner neuron can combine opposing slopes across the hyperplane.
- **Counterexample**: `leaky_relu_kkt_three_layer_counterexample` in [`LeakyReLUKKT.lean`](Papers/arxiv_2403_08121/LeakyReLUKKT.lean) constructs an explicit 3-layer ReLU network ($L = 3$, $\alpha = 0$, widths `![2, 2, 1, 1]`) on three samples $\mathbf{x}_1 = (1, 0)$, $\mathbf{x}_2 = (0, 1)$, $\mathbf{x}_3 = (0, -1)$ with $\mathbf{y} = (1, 1, -1)$ and balanced non-negative rank-one weights (`a`, `b`, `wBar`) with $\mathbf{b}_1 = (3^{-1/4}, 0)$ (so $\mathbf{b}_1^\top \mathbf{x}_2 = \mathbf{b}_1^\top \mathbf{x}_3 = 0$) that is a non-zero Clarke sphere KKT point of `ffNCF (leakyReLU 0) X y`, whereas `b 0` is not a Clarke sphere KKT point of `reducedNCF (leakyReLU 0) 2 X y`.
- **Repaired formalizations**:
  - Unconditional sufficiency for all $L \ge 2$ and $\alpha \in \mathbb{R}$: `thm_leaky_relu_kkt_ne_one_suff` ([`LeakyReLUKKT.lean`](Papers/arxiv_2403_08121/LeakyReLUKKT.lean)).
  - Necessary norm and alignment conditions for all $L \ge 2$ and $\alpha \ne 1$: `thm_leaky_relu_kkt_ne_one_nec_norms_align` ([`LeakyReLUKKT.lean`](Papers/arxiv_2403_08121/LeakyReLUKKT.lean)).
  - Full equivalence for $L = 2$: `thm_leaky_relu_kkt_ne_one_two_layer` ([`LeakyReLUKKT.lean`](Papers/arxiv_2403_08121/LeakyReLUKKT.lean)).
  - Full equivalence for arbitrary $L \ge 2$ off sample kink hyperplanes ($\forall i,\ \mathbf{x}_i \ne \mathbf{0} \implies \mathbf{b}_1^\top \mathbf{x}_i \ne 0$): `thm_leaky_relu_kkt_ne_one_off_hyperplane` ([`LeakyReLUKKT.lean`](Papers/arxiv_2403_08121/LeakyReLUKKT.lean)).

### 2. Lemma 16: Missing Convex Hull in Nonsmooth Backpropagation Inclusion

- **Source location**: `arXiv:2403.08121v3`, `main.tex`, line 1142 (Lemma 16).
- **Discrepancy**: Lemma 16 states $\partial_{\mathbf{W}_l} \left(\sum_{i=1}^n y_i \mathcal{H}(\mathbf{x}_i; \mathbf{W}_1, \dots, \mathbf{W}_L)\right) \subseteq \sum_{i=1}^n \mathbf{e}_i^l (\phi_i^{l-1})^\top$ without taking the convex hull on the right-hand side. For nonsmooth activations such as ReLU ($\sigma(x) = \max(x, 0)$), the Clarke subdifferential is convex by definition and can contain convex combinations of distinct outer products corresponding to distinct active subgradient selections in the hidden layers.
- **Counterexample**: `gd_nn_without_convexHull_counterexample` in [`FeedForwardBackprop.lean`](Papers/arxiv_2403_08121/FeedForwardBackprop.lean) exhibits a 3-layer unit-norm ReLU network (`dims = ![1, 2, 2, 1]`, $n = 1$, $x_1 = 1$, $y_1 = 9$) whose layer-1 Clarke subdifferential contains the midpoint $(1/2, 1/2)^\top$ that does not lie in the un-convexified set $\sum_{i=1}^n \mathbf{e}_i^1 (\phi_i^0)^\top$.
- **Repaired formalizations**: `lemma_gd_nn_convexHull` (wrapping the right-hand side in `convexHull ℝ`) and `lemma_gd_nn_contDiff` (exact equality without `convexHull ℝ` for $C^1$ activations) in [`FeedForwardBackprop.lean`](Papers/arxiv_2403_08121/FeedForwardBackprop.lean).

### 3. Lemma 8: Lower Integration Limit in Grönwall's Integral Inequality

- **Source location**: `arXiv:2403.08121v3`, `main.tex`, line 530 (Lemma 8, first bullet).
- **Discrepancy**: For an integral inequality $u(t) \le \alpha(t) + \int_a^t \beta(s) u(s)\,ds$ on $[a, b]$, the first bullet writes the outer lower integration limit of the conclusion as $0$ instead of $a$: $u(t) \le \alpha(t) + \int_0^t \alpha(s)\beta(s)\exp(\int_s^t \beta(r)\,dr)\,ds$. When $a \ne 0$ and $\alpha$ takes negative values on $[0, a]$, the integral over $[0, t]$ differs from the integral over $[a, t]$.
- **Counterexample**: `gronwall_zero_lower_limit_counterexample` in [`HomogeneousAux.lean`](Papers/arxiv_2403_08121/HomogeneousAux.lean) takes $[a, b] = [1, 2]$, $\alpha(t) = 10t - 9$, $\beta(t) = 1$, $u(t) = 1$; all hypotheses of Lemma 8 hold, yet at $t = 1$ the $0$-lower-limit right-hand side evaluates to $e - 10 < 1 = u(1)$.
- **Repaired formalization**: `lemma_gronwall_integral` (with lower integration limit `a`, the source's `IntervalIntegrable (fun s ↦ min (α s) 0) volume a b` assumption, and extended-real `EReal` conclusion), `lemma_gronwall_integral_real` (guarded real-valued specialization), `lemma_gronwall_integral_of_integrable` (specialization for `IntervalIntegrable α volume a b`), alongside the second-bullet monotone bound `lemma_gronwall_monotone` in [`HomogeneousAux.lean`](Papers/arxiv_2403_08121/HomogeneousAux.lean).

### 4. Lemma 18: Additive vs. Multiplicative Bound in the Proof

- **Source location**: `arXiv:2403.08121v3`, `main.tex`, line 1971 (proof of Lemma 18).
- **Discrepancy**: The proof of Lemma 18 deduces from $\frac{1}{2}\frac{d}{dt}\|\mathbf{u}\|_2^2 \le 2\beta \|\mathbf{u}\|_2^2 \|\mathbf{z}\|_2$ the additive bound $\|\mathbf{u}(T)\|_2^2 \le \|\mathbf{u}_0\|_2^2 + e^{4T\beta\|\mathbf{z}\|_2}$ rather than the multiplicative Grönwall bound $\|\mathbf{u}(T)\|_2^2 \le \|\mathbf{u}_0\|_2^2 e^{4T\beta\|\mathbf{z}\|_2}$. The main statement of Lemma 18 (finite norm for all $T \ge 0$) remains true.
- **Counterexample**: `ncf_two_add_bound_counterexample` (and its o-minimal-structure-free counterpart `ncf_two_add_bound_counterexample_unconditional`) in [`HomogeneousAux.lean`](Papers/arxiv_2403_08121/HomogeneousAux.lean) constructs the 1-dimensional 2-homogeneous network $H(x; w) = w^2$ with $X = [0]$, $z = [1]$, $u(0) = [2]$, and $T = 1$, where the exact trajectory $u(t) = [2e^{2t}]$ satisfies $\|u(1)\|_2^2 = 4e^4 > 4 + e^4 = \|u(0)\|_2^2 + e^{4\cdot 1 \cdot \beta \|z\|_2}$.
- **Repaired formalizations**: `lemma_ncf_two_bound` (proving the multiplicative Grönwall bound) and `lemma_ncf_two_global` (proving Lemma 18) in [`HomogeneousAux.lean`](Papers/arxiv_2403_08121/HomogeneousAux.lean).

### 5. Lemma 19: Step-Size Exponent $L - 2$ vs. $q - 2$

- **Source location**: `arXiv:2403.08121v3`, `main.tex`, lines 1982 and 2004–2005 (Lemma 19).
- **Discrepancy**: Lemma 19 considers a $q$-homogeneous function $F$ ($q \ge 2$), but line 1982 defines $\eta_t = \eta \left(\prod_{m=0}^{t-1} c_m\right)^{L-2}$ using $L - 2$ (an undefined symbol in the statement, and matching $q$ only when $L = q$) instead of $q - 2$ (and similarly uses $L - 1$ and $L - 2$ in the proof lines 2004–2005).
- **Counterexample**: `gd_pgd_lemma_L_vs_q_counterexample` in [`HomogeneousAux.lean`](Papers/arxiv_2403_08121/HomogeneousAux.lean) constructs $F(w) = \max(w, 0)^3$ on $\mathbb{R}^1$ (positively $q$-homogeneous with $q = 3$) and $L = 2$ with $w_0 = [1]$, $\eta = 1$, $c_0 = 2$, $c_1 = 1$, yielding $v(2) = [200] \ne [104] = (c_0 c_1) u_{\mathrm{bad}}(2)$ under the $L - 2$ exponent.
- **Repaired formalization**: `lemma_gd_pgd` (proved with exponent $q - 2$ for all $q > 0$) in [`HomogeneousAux.lean`](Papers/arxiv_2403_08121/HomogeneousAux.lean).

### 6. Lemma 2(2): Non-Negative KKT Claim When $\mathbf{u}(t) \to \mathbf{0}$

- **Source location**: `arXiv:2403.08121v3`, `main.tex`, lines 192 (statement) and 843 (proof).
- **Discrepancy**: For global trajectories ($\|\mathbf{u}(t)\|_2 < \infty$ for all $t \ge 0$), Lemma 2(2) unconditionally claims that if $\lim_{t\to\infty}\mathbf{u}(t)/\|\mathbf{u}(t)\|_2$ exists then it is a non-negative KKT point of the constrained NCF problem (Eq. (5)). However, when $\mathbf{u}(t) \to \mathbf{0}$, the limiting unit direction $\mathbf{u}_*$ can satisfy $\mathcal{N}_{\mathbf{z}, \mathcal{H}}(\mathbf{u}_*) < 0$ (proof line 843 omits the $\mathbf{u}(t) \to \mathbf{0}$ case when arguing directional convergence implies non-negative KKT).
- **Counterexample**: `ncf_convg_zero_limit_nonneg_kkt_counterexample` (and its o-minimal-structure-free counterpart `ncf_convg_zero_limit_nonneg_kkt_counterexample_unconditional`) in [`NCFConvergence.lean`](Papers/arxiv_2403_08121/NCFConvergence.lean) exhibits the 1-dimensional 3-homogeneous network $H(x; w) = -w^3$ with $X = [[1]]$, $z = [1]$, and initialization $u_0 = [1]$, whose global NCF flow $u(t) = [(1 + 3t)^{-1}]$ satisfies $u(t) \to 0$ and $u(t)/\|u(t)\|_2 \to [1]$, while $\mathcal{N}_{z, H}([1]) = -1 < 0$, so $[1]$ is not a non-negative sphere KKT point.
- **Repaired formalizations**: `lemma_ncf_convg_global` and `lemma_ncf_convg` (proving the sharp dichotomy `Tendsto u atTop (𝓝 0) ∨ ∃ u_star, IsNonnegSphereKKTPoint ...`), together with `limit_direction_isNonnegSphereKKTPoint_global` (establishing the KKT property whenever $\|u(t)\|_2 \ge \eta > 0$ for large $t$) in [`NCFConvergence.lean`](Papers/arxiv_2403_08121/NCFConvergence.lean).
