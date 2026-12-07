# Formalization of *Advancing the Understanding of Fixed Point Iterations in Deep Neural Networks: A Detailed Analytical Study*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies in the compiled LaTeX source of `arXiv:2410.11279v1` affect formalizability under standard mathematical meaning and are documented with Lean counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2410_11279/ErrataCounterexamples.lean) and repaired in the corresponding theorem modules.

1. **Contractivity domain quantifier** (`3_preli.tex:31`, Definition 3.2; `10_tools.tex:16`, Definition A.2, `arXiv:2410.11279v1`):
   - *Source text*: States $\|f(x) - f(x')\|_V \le K \|x - x'\|_V$ for all $x, x' \in V$ (or $\mathbb{R}^d$), even though $f : D \to V$ is only specified on $D \subseteq V$.
   - *Counterexample*: `erratum_contractive_domain_typo` exhibits a map contractive on $D = [0, 1]$ with constant $K = 0$ that is not globally Lipschitz with any $K < 1$ on $\mathbb{R}$.
   - *Formalization*: `IsContractiveOn` in [BanachTools.lean](Papers/arxiv_2410_11279/BanachTools.lean) restricts $x, y$ to $D$.

2. **Convexity hypothesis in differentiable contraction lemmas** (`3_preli.tex:57-78`, Lemma 3.4; `4_main_res.tex:8-31`, Theorem 4.1; `4_main_res.tex:66-86`, Theorem 4.2; `10_tools.tex:43-132`, Lemma A.4, Lemma A.5, and Lemma A.6, `arXiv:2410.11279v1`):
   - *Source text*: Assumes $D$ is nonempty and closed (with nonempty and closed also omitted in Theorem 4.1), without assuming $D$ is convex when applying the Mean Value Theorem along line segments. In addition, the Lemma A.6 error bounds (`10_tools.tex:127-129`) write $|\cdot|$ rather than the matrix max norm $\|\cdot\|_\infty$.
   - *Counterexample*: `erratum_disconnected_closed_domain` constructs the nonempty closed non-convex set $D = [0, 1] \cup [2, 3] \subset \mathbb{R}$ and a locally constant self-map $f : D \to D$ with derivative $0$ everywhere on $D$ and no fixed point.
   - *Formalization*: `scalar_banach_fixed_point`, `vector_banach_fixed_point`, and `matrix_banach_fixed_point` in [BanachTools.lean](Papers/arxiv_2410_11279/BanachTools.lean), as well as `general_loopedNN_fixedPoints` and `robust_scalar_banach_fixed_point` in [LoopedNN.lean](Papers/arxiv_2410_11279/LoopedNN.lean), include `Convex ℝ D` (and `Nonempty`/`IsClosed` for each $D_i$), and the matrix error bounds use the entrywise max norm.

3. **Bias term and domain diameter in the general looped-network theorem** (`4_main_res.tex:8-47`, Theorem 4.1, `arXiv:2410.11279v1`):
   - *Source text*: The derivative condition (`4_main_res.tex:17`) writes $|g'(\langle w_j, x \rangle)| \cdot \|w_j\|_1 \le K_i$, omitting the bias $+ b_j$ of the layer $f(x; W, b) = g(Wx + b)$. In the proof (`4_main_res.tex:41-44`), $\epsilon_i := \sup_{y,z \in D_i} \|y - z\|_\infty$ can be $0$ on singletons or $+\infty$ on unbounded domains $D_i$, and the rate exponent is written $K_i^t$ rather than $K_i^L$.
   - *Counterexample*: `erratum_general_theorem_missing_bias` constructs a 1D looped neural network on $D_0 = [0, 1]$ with $W = [1]$, $b = [1]$, and an everywhere differentiable $C^1$ cubic-spline activation $g$ satisfying $g' = 0$ on $[0, 1]$ (so the unshifted derivative bound holds with $K = 0$), while $p = [1/2]$ is an unstable fixed point lacking any neighborhood of convergence.
   - *Formalization*: `general_loopedNN_fixedPoints` and `general_loopedNN_fixedPoints_of_differentiable` in [LoopedNN.lean](Papers/arxiv_2410_11279/LoopedNN.lean) evaluate $g'$ at $(W x)_j + b_j$ and establish the convergence rate using $\epsilon_i = 1$, $c_i = 2 / (1 - K_i)$, and exponent $K_i^L$.

4. **Domain invariance under perturbations in the robust Banach theorem** (`4_main_res.tex:66-112`, Theorem 4.2, `arXiv:2410.11279v1`):
   - *Source text*: Assumes $f(x) \in D$ for $x \in D$ and $|h(x)| \le 1/m$, without requiring $f(x) + h(x) \in D$ so that perturbed iterates remain in $D$. In the proof (`4_main_res.tex:107`), the geometric series sum is indexed from $i = 1$ to $t - 1$ rather than $i = 0$ to $t - 1$.
   - *Counterexample*: `erratum_robust_scalar_iterate_leaves_domain` constructs an everywhere differentiable map $f$ on $D = [0, 1]$ with $f(D) \subseteq D$, $|f'(x)| \le 0$ on $D$, and fixed point $0$, such that for every $m > 0$ the constant perturbation $h(x) = -1/m$ leaves $D$ at step 1 and violates $|x^{(2)} - p| \le K |x^{(1)} - p| + 1/m$.
   - *Formalization*: `robust_scalar_banach_fixed_point` in [LoopedNN.lean](Papers/arxiv_2410_11279/LoopedNN.lean) requires `∀ x ∈ D, f x + h x ∈ D` and proves the geometric bound directly by induction.

5. **Polynomial activation case study estimates, weight sign, and coupled fixed points** (`12_app_poly.tex:7-41,62,151-189`, Lemma B.1, Lemma B.2, Lemma B.6; `6_case.tex:11-56`, Theorem 5.1, `arXiv:2410.11279v1`):
   - *Source text*:
     1. In the proof of Lemma B.1 (`12_app_poly.tex:31`), around the positive fixed point $p_2 \approx 1.4028$ on $[p_2 - 0.1, p_2 + 0.1]$, the text states $f(x) \in [1.347, 1.397]$ and $|f'(x)| < K_2 = 0.92$, whereas $f(p_2) = p_2 > 1.397$ and $|f'(p_2 + 0.1)| > 0.92$ (also exceeding the bound $K_i < 0.9$ in Theorem 5.1).
     2. In the proof of Lemma B.2 (`12_app_poly.tex:62`), $w_1$ is written $[1, 1, 1 - C]^\top$ instead of $[1, 1, C - 1]^\top$ as in the statement (`12_app_poly.tex:48,58`).
     3. In Theorem 5.1 (`6_case.tex:17,26,38-54`), $|h(x)| \le 1/m$ denotes $\|h(x)\|_\infty \le 1/m$, the perturbed update uses the single-layer map $\mathsf{NN}(x^{(t-1)}; W, b, 1) + h(x^{(t-1)})$, the rate exponent is $K_i^L$, and $m$ must be sufficiently large relative to $d$ and the box margin (not merely $m > d$). Moreover, for finite coupling $1/m^2$ ($m > 2$), the uncoupled fixed point $(0, p_2)$ is not a fixed point of the coupled layer (the true fixed points sit $O(1/m^2)$ away inside each invariant box). In Lemma B.6 (`12_app_poly.tex:163,174-175`), the perturbation $h$ is omitted in the iteration display while the $+10/m$ bound is kept, and the proof display writes $+b_1$ in all three rows.
   - *Counterexamples*: `erratum_poly_derivative_and_decoupled_point` and `erratum_poly_decoupled_point_not_limit` in [ErrataCounterexamples.lean](Papers/arxiv_2410_11279/ErrataCounterexamples.lean).
   - *Formalization*: `polyReduced_two_fixed_points` in [PolyCaseStudy.lean](Papers/arxiv_2410_11279/PolyCaseStudy.lean) uses $\epsilon_1 = 1/4, K_1 = 43/50$ and $\epsilon_2 = 1/25, K_2 = 18/25$ (both $< 0.9$); `poly_loopedNN_exp_many_robust_fixedPoints` and `poly_nn_3d_robust_fixed_points` establish the existence of $2^d$ distinct perturbed fixed points inside product boxes for all $m \ge M_0 > d$.

6. **Exponential activation constant, $d$-dimensional domain, and exponent typo** (`13_app_exp.tex:57,71,143,171`, Lemma C.2, Lemma C.3, Lemma C.6, Lemma C.7; `6_case.tex:68,77,87`, Theorem 5.2, `arXiv:2410.11279v1`):
   - *Source text*:
     1. In the proof of Lemma C.2 (`13_app_exp.tex:57`), $w_1$ is written $[1, 1, 1 - C]^\top$ instead of $[1, 1, C - 1]^\top$.
     2. In Lemma C.3 and Lemma C.6 (`13_app_exp.tex:71,143`), writing $C \approx -2.15$ leaves a nonzero constant offset $C^3 + 2C^2 + \ln 2 \in (-3 \times 10^{-4}, 0)$ when $C = -2.15$ is substituted literally; exact cancellation requires the root $C = \mathrm{expExactC} \in (-2.15, -2.14)$ of $C^3 + 2C^2 + \ln 2 = 0$.
     3. In Lemma C.7 (`13_app_exp.tex:171`), the initial-point box is written $[p_{i,1} - \epsilon_i, p_{i,1} + \epsilon_i] \times \{1\} \times \{1\}$ instead of $[p_{i,1} - \epsilon_i, p_{i,1} + \epsilon_i] \times \{1\}^{d-1}$.
     4. In Theorem 5.2 (`6_case.tex:68,77,87`), $|h(x)| \le 1/m$ denotes $\|h(x)\|_\infty \le 1/m$, the perturbed update uses the single-layer map, the rate exponent is $K_i^L$, and the proof's display $\exp(x_j^3 - 2x_j) - 1$ omits the square in $\exp(x_j^3 - 2x_j^2) - 1$ (likewise, Section 6 prose at `7_experiments.tex:23` prints $\exp(x^3 - 3x^2) - 1$, whereas Figure 1 shows $\exp(x^3 - 2x^2) - 1$).
   - *Counterexample*: `erratum_exp_approx_constant_mismatch` in [ErrataCounterexamples.lean](Papers/arxiv_2410_11279/ErrataCounterexamples.lean).
   - *Formalization*: `exp_dummy_reduction` and `exp_dummy_reduction_d` use `expExactC`, while `exp_nn_3d_two_fixed_points`, `exp_nn_d_two_fixed_points`, and `exp_loopedNN_exp_many_robust_fixedPoints` in [ExpCaseStudy.lean](Papers/arxiv_2410_11279/ExpCaseStudy.lean) prove the full basin and robustness bounds at $C = -2.15$ via uniform perturbed 1D estimates (`perturbed_exp_two_basins`).

## Source & Attribution

- **Title**: *Advancing the Understanding of Fixed Point Iterations in Deep Neural Networks: A Detailed Analytical Study*
- **Author(s)**: Yekun Ke, Xiaoyu Li, Yingyu Liang, Zhenmei Shi, Zhao Song
- **Copyright**: Copyright © 2024 Yekun Ke, Xiaoyu Li, Yingyu Liang, Zhenmei Shi, Zhao Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11279 (`arXiv:2410.11279v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, and theorem from `arXiv:2410.11279v1` (Sections 3–5 and Appendices A–C: `10_tools.tex`, `12_app_poly.tex`, and `13_app_exp.tex`) is formalized and machine-checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms. The single-layer looped map is built directly on `NeuralNetwork.AffineLayer` and `NeuralNetwork.multidimAct` from `PaperLib.NumericalAnalysis.NeuralNetwork.Defs`, and the Banach fixed-point theorems build on Mathlib's `ContractingWith` and mean value theorem APIs.

The informal remark in Section 3.3 (`3_preli.tex`, comparing looped neural networks with recurrent neural networks) and the numerical Matplotlib simulations in Section 6 (`7_experiments.tex`) contain no mathematical theorem statements. Statement discrepancies found in the compiled TeX source are amended in the main theorems and documented with explicit Lean counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / File | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.2 (`3_preli.tex`), Appendix A (`10_tools.tex`) | [BanachTools.lean](Papers/arxiv_2410_11279/BanachTools.lean) | `IsFixedPtOn`, `IsContractiveOn`, `banach_fixed_point`, `banach_fixed_point_rd`, `scalar_banach_fixed_point`, `vector_banach_fixed_point`, `matrix_banach_fixed_point`, `brouwer_1d_Icc`, `banach_1d_Icc`, `success_case_quadratic`, `failed_case_one_quadratic`, `failed_case_two_exp`, `quadratic_not_two_attracting_fixedPoints` |
| Section 3.3 (`3_preli.tex`), Section 4 (`4_main_res.tex`) | [LoopedNN.lean](Papers/arxiv_2410_11279/LoopedNN.lean) | `loopLayer`, `loopedNN`, `loopLayerFDeriv`, `hasFDerivAt_loopLayer`, `general_loopedNN_fixedPoints`, `general_loopedNN_fixedPoints_of_differentiable`, `general_loopedNN_fixedPoints_witness`, `perturbed_contraction_error_bounds`, `robust_scalar_banach_fixed_point`, `loopedNN_box_contraction_and_perturbation` |
| Section 5 (`6_case.tex`, Thm. 5.1), Appendix B (`12_app_poly.tex`) | [PolyCaseStudy.lean](Papers/arxiv_2410_11279/PolyCaseStudy.lean) | `polyC`, `polyAct`, `polyReduced`, `polyReduced_two_fixed_points`, `poly_act_3d_representation`, `poly_dummy_reduction`, `poly_nn_3d_two_fixed_points`, `poly_nn_3d_without_dummy`, `poly_loopedNN_exp_many_robust_fixedPoints`, `poly_nn_3d_robust_fixed_points` |
| Section 5 (`6_case.tex`, Thm. 5.2), Appendix C (`13_app_exp.tex`) | [ExpCaseStudy.lean](Papers/arxiv_2410_11279/ExpCaseStudy.lean) | `expApproxC`, `expExactC`, `expActWith`, `expAct`, `expReduced`, `expReduced_two_fixed_points`, `exp_act_3d_representation`, `exp_dummy_reduction`, `exp_nn_3d_two_fixed_points`, `exp_act_d_representation`, `exp_dummy_reduction_d`, `exp_nn_d_two_fixed_points`, `exp_loopedNN_exp_many_robust_fixedPoints` |
| Formalization notes witnesses | [ErrataCounterexamples.lean](Papers/arxiv_2410_11279/ErrataCounterexamples.lean) | `erratum_contractive_domain_typo`, `erratum_disconnected_closed_domain`, `erratum_general_theorem_missing_bias`, `erratum_robust_scalar_iterate_leaves_domain`, `erratum_poly_derivative_and_decoupled_point`, `erratum_poly_decoupled_point_not_limit`, `erratum_exp_approx_constant_mismatch` |

All public declarations live in `namespace Papers.arxiv_2410_11279` and are re-exported by [../arxiv-2410.11279.lean](Papers/arxiv_2410_11279/).
