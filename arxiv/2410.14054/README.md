# Adaptive Gradient Normalization and Independent Sampling for (Stochastic) Generalized-Smooth Optimization

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Yufeng Yang, Erin E. Tripp, Yifan Sun, Shaofeng Zou, and Yi Zhou, *Adaptive Gradient Normalization and Independent Sampling for (Stochastic) Generalized-Smooth Optimization* (`arXiv:2410.14054`, Transactions on Machine Learning Research 07/2025 camera-ready source).

## Formalization Notes

All section, equation, and appendix citations below follow the compiled numbering of the TMLR 07/2025 camera-ready version of `arXiv:2410.14054` (note that in the paper's LaTeX source, Appendix G carries , Appendix H carries , and Appendix I carries ).

---

### 1. Global Assumptions 1 and 2 with $0 < \rho < 2$ force constancy

- **Source location**: Section 4 Assumption 1, Section 5 Assumption 2, Section 5 Theorem 1, Section 5.1 Proposition 1, and Section 6.3 Lemma 3 (`arXiv:2410.14054`, TMLR 07/2025 camera-ready version).
- **Note**: Assumption 1 requires the asymmetric generalized-smoothness inequality
  $$\|\nabla f(w) - \nabla f(w')\| \le (L_0 + L_1 \|\nabla f(w')\|^\alpha) \|w - w'\|$$
  globally for all $w, w' \in \mathbb{R}^d$ (with $\alpha \in [0, 1]$), which implies at most linear growth of $\|\nabla f(w)\|$ anchored at any fixed point, and hence at most quadratic growth $f(w) - f^* \le B(1 + \|w\|)^2$ globally. On the other hand, Assumption 2 requires the generalized Polyak–Łojasiewicz inequality
  $$\|\nabla f(w)\|^\rho \ge 2\mu (f(w) - f^*)$$
  globally for all $w \in \mathbb{R}^d$. When $0 < \rho < 2$, starting from any $w_0$ with $f(w_0) > f^*$ and iterating the gradient-ascent step $w_{k+1} = w_k + t_k \nabla f(w_k) / \|\nabla f(w_k)\|$ of length $t_k = \min(1, \|\nabla f(w_k)\|) / (2(L_0 + L_1)) \le \delta_0$ keeps $\|w_k\| \le \|w_0\| + k \delta_0$ while forcing $f(w_k) - f^*$ to grow either exponentially (for $\rho \le 1$) or at least at rate $\Omega(k^{\rho / (\rho - 1)})$ with $\rho / (\rho - 1) > 2$ (for $1 < \rho < 2$), contradicting the global quadratic upper bound unless $f$ is constant.
- **Formalized proof**: `Optimization.const_of_isAsymGenSmooth_of_isGenPL_lt_two` in `Papers/arxiv_2410_14054/GlobalImpossibility.lean` proves that on any real Hilbert space $E$ (in particular $\mathbb{R}^d$), every objective satisfying both global `IsAsymGenSmooth L₀ L₁ α f` and global `IsGenPL μ ρ f` with $0 < \rho < 2$ satisfies $f(w) = \inf_x f(x)$ for all $w \in E$.
- **Resolution in the formalization**:
  1. The theorems in `DeterministicConvergence.lean` and `IANSGDPL.lean` are formalized faithfully under the paper's exact global Assumptions 1 and 2 (which are non-vacuously inhabited on nonconvex, non-$L$-smooth objectives at $\rho = 2$, witnessed by `Optimization.fresnelQuadratic` and `Optimization.cosQuadratic` in `GlobalImpossibility.lean`).
  2. To preserve the non-trivial content of the $0 < \rho < 2$ regimes (which arise naturally under Hessian-based $(L_0, L_1)$-smoothness or on bounded sublevel sets / local neighborhoods where global quadratic growth is not imposed), `DeterministicConvergence.lean` also proves the abstract discrete recurrence theorems `case1_abstract_potential_ge`, `case1_abstract_rate`, `case2_abstract_linear`, `case3_abstract_superlinear`, `case3_abstract_threshold_zero`, and `case3_abstract_finite_time` directly from the one-step descent inequalities.

---

### 2. Theorem 1 Case III iteration-complexity derivation and threshold

- **Source location**: Section 5 Theorem 1 item 3 (eq. (9)) and Appendix E Case III (`arXiv:2410.14054`, TMLR 07/2025 camera-ready version).
- **Statement discrepancies**:
  1. **Immediate threshold termination and negative inner logarithm at $\rho = 2$**: Any nonnegative sequence satisfying the Case III descent recursion $\Delta_{t+1} \le \Delta_t - c \Delta_t^{1/\omega}$ ($\omega = \rho / (2 - \beta) > 1$, $c = C\gamma > 0$) must satisfy either $\Delta_t = 0$ or $\Delta_t \ge M := c^{\omega / (\omega - 1)}$ (`Optimization.case3_abstract_threshold_zero`), because $0 \le \Delta_{t+1} \le \Delta_t - c \Delta_t^{1/\omega}$ forces $c \Delta_t^{1/\omega} \le \Delta_t$. In particular, for AN-GD under global Assumptions 1 and 2, any iterate $T_0$ entering $\Delta_{T_0} < M$ already satisfies $\Delta_{T_0} \le \varepsilon$ (zero additional iterations needed; `Optimization.anGd_convergence_case3_of_le_threshold`). Moreover, in the only non-constant global regime $\rho = 2$ (Item 1 above), `Optimization.mu_le_add_of_isAsymGenSmooth_of_isGenPL_two` implies $\mu \le L_0 + L_1$, so $M < \varepsilon / 256$ for all $\beta \in (0, 1]$ (`Optimization.case3_threshold_lt_eps_of_rho_two`), and the inner logarithm in Theorem 1 Case III eq. (9) is strictly negative on valid intended-domain instances.
  2. **Reversed inequality in Appendix E**: Starting from the valid doubly-exponential contraction $\Delta_{T_0 + k} \le M (\Delta_{T_0} / M)^{\omega^k}$, solving for $\Delta_{T_0 + k} \le \varepsilon$ requires
     $$\omega^k \log(M / \Delta_{T_0}) \ge \log(M / \varepsilon).$$
     Appendix E instead bounds $\log(M / \Delta_{T_0})$ *above* by $M / \Delta_{T_0}$ (via $\log x \le x$) and solves $\omega^k (M / \Delta_{T_0}) \ge \log(\hat{C} / \varepsilon)$ for $k$, which reverses the inequality direction needed for a sufficient iteration bound when $\Delta_{T_0} < M$.
- **Compiling counterexamples**:
  - `Optimization.case3_eq9_fresnel_counterexample` in `Papers/arxiv_2410_14054/GlobalImpossibility.lean` exhibits a genuine nonconvex, non-$L$-smooth objective (`fresnelQuadratic`, satisfying global `IsAsymGenSmooth 5 1 1` and global `IsGenPL 2 2`) with $\beta = 1$ and valid $\varepsilon = 1/10 \le \min(1, 1/(2\mu))$ where the inner argument of $\log(\log(\cdots))$ in Theorem 1 eq. (9) equals $10 / 2401 < 1$, making the inner logarithm strictly negative.
  - `Optimization.case3_paper_log_bound_counterexample` exhibits $\omega = 3/2$, $M = 1000$, $\Delta_{T_0} = 500$, $\varepsilon = 1$, and $k = 4$ satisfying $\log(M / \varepsilon) \le \omega^k (M / \Delta_{T_0})$ while $M (\Delta_{T_0} / M)^{\omega^k} > \varepsilon$.
- **Amended formalization**: `DeterministicConvergence.lean` proves (1) the exact doubly-exponential contraction `Optimization.anGd_case3_superlinear` and `Optimization.case3_abstract_superlinear`, (2) immediate threshold termination `Optimization.anGd_convergence_case3_of_le_threshold` ($\Delta_{T_0} < M \implies \Delta_{T_0} \le \varepsilon$), and (3) the unconditional global finite-time convergence bound `Optimization.anGd_convergence_case3` and `Optimization.case3_abstract_finite_time` (showing $\exists t \le T,\ \Delta_t \le \varepsilon$ whenever $T \ge \Delta_0^{1-p} / ((1-p) C \gamma)$ with $p = (2 - \beta)/\rho \in (0, 1)$).

---

### 3. Proof notes on true statements (Appendices I and J)

The following two items do **not** affect the truth of the stated theorems (both are proved faithfully as stated in Lean), and are recorded only as proof-level notes:

- **Appendix I (Theorem 2)**: The proof in Appendix I splits $\{0, \dots, T-1\}$ into subsets $K$ and $K^c$ depending on the random iterate norm $\|\nabla F(w_t)\|$ and then moves the expectation inside $\sum_{t \in K}$ while treating $|K|$ and $|K^c|$ as deterministic constants. Our formalization (`Optimization.ianSgd_convergence` and `Optimization.ianSgd_convergence_zero_beta` in `Papers/arxiv_2410_14054/IANSGDConvergence.lean`) proves the exact stated Theorem 2 bound directly via Markov's inequality on the nonnegative random sum $\sum_{t=0}^{T-1} \min\{(\gamma/4)\|\nabla F(w_t)\|^2,\, \|\nabla F(w_t)\|^{2-\beta} / C_k\}$.
- **Appendix J (Lemma 3)**: Intermediate display equations in Appendix J omit the exponent $1/2$ on $L_1(2\tau_1^2 + 1)$ (restored in the next step) and omit an inner square on $(1 + 4\tau_2^2)$ after invoking Appendix H's bound containing $(1 + 4\tau_2^2)^2$. Lemma 3 holds exactly as stated nonetheless: splitting $\|\nabla F(w_t)\| \le 1$ versus $\|\nabla F(w_t)\| > 1$ directly on the un-weakened noise term (`Optimization.ianSgd_pl_noise_absorption` in `Papers/arxiv_2410_14054/IANSGDPL.lean`) proves `Optimization.ianSgd_genPL_descent` (and `Optimization.ianSgd_genPL_descent_zero_beta`) under the exact step-size rule of Lemma 3.

## Source & Attribution

- **Title**: Adaptive Gradient Normalization and Independent Sampling for (Stochastic) Generalized-Smooth Optimization
- **Authors**: Yufeng Yang, Erin E. Tripp, Yifan Sun, Shaofeng Zou, and Yi Zhou
- **Copyright**: Copyright © 2025 the authors (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2410.14054](https://arxiv.org/abs/2410.14054) (`arXiv:2410.14054v4`, Transactions on Machine Learning Research (TMLR), 07/2025 camera-ready LaTeX source; OpenReview: `https://openreview.net/forum?id=KKSQQMlEfw`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties as stated in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint/camera-ready paper, translating its definitions, theorems, lemmas, and proofs into Lean 4 and documenting statement discrepancies in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable theoretical definitions, lemmas, propositions, and theorems in Sections 4–6 and Appendices B–J of the TMLR 07/2025 camera-ready version of `arXiv:2410.14054` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — with zero `sorry`s and zero external axioms:

- **Deterministic generalized-smooth optimization** (Sections 4–5, Appendices B–F): Assumption 1 (`Optimization.IsAsymGenSmooth`), Lemma 1 (descent lemma, Appendix B), Remark 2 (`Optimization.IsSymGenSmooth`), Appendix C (nonconvex phase retrieval symmetric `(L₀, L₁, 2/3)`-generalized smoothness), Assumption 2 (`Optimization.IsGenPL`), Appendix D (Chen et al. 2023 Lemma 5 and the generalized-PŁ descent lemma for AN-GD), Theorem 1 (Appendix E: Cases I, II, and repaired sharp Case III bounds), Proposition 1 (Appendix F: standard GD under `α = ρ = 1`), and abstract discrete recurrence theorems covering locally smooth or Hessian-smooth objectives.
- **Stochastic generalized-smooth optimization** (Section 6, Appendices G–J): IAN-SGD updates and iterates, Assumptions 3–4, Lemma 2 (Appendix G), Appendix H noise-term lemma, Theorem 2 (Appendix I: `Optimization.ianSgd_convergence` for `0 < β ≤ 1` and `Optimization.ianSgd_convergence_zero_beta` for `α = β = 0`, $\mathcal{O}(\varepsilon^{-4})$ sample complexity with probability at least $1/2$), and Lemma 3 (Appendix J: `Optimization.ianSgd_genPL_descent` and `Optimization.ianSgd_genPL_descent_zero_beta`, expected descent inequality directly on IAN-SGD iterates under generalized PŁ geometry).
- **Statement discrepancies & intended-domain witnesses**: Two statement-level discrepancies identified during formalization (global Assumptions 1 + 2 forcing constancy on any real Hilbert space when $0 < \rho < 2$, and the threshold dichotomy / reversed logarithm inequality in Theorem 1 Case III) are formalized with compiling proofs and genuine-carrier counterexamples in `GlobalImpossibility.lean` and documented in `## Formalization Notes`. Concrete non-vacuity witnesses verify that all hypotheses of Theorem 1 Case II (`cosQuadratic`, nonconvex, $\alpha = \beta = 0, \rho = 2$), Theorem 1 Case III (`fresnelQuadratic`, nonconvex and non-$L$-smooth, $\alpha = \beta = 1, \rho = 2$), Theorem 2, Lemma 3 (`ianSgd_stochastic_witness`), and Appendix C (`phaseRetrieval_fin2_witness`) are jointly inhabited on genuine objectives.

Section 7 (numerical experiments on phase retrieval, DRO, and ResNet training on CIFAR-10) and Appendix A (ablation plots) are empirical benchmarks and are outside the scope of formal proof.

## Module Structure

| Module | Paper Section(s) | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2410_14054.Foundations` | Section 4, Section 5, Appendices B & D | `IsAsymGenSmooth`, `IsSymGenSmooth`, `IsAsymGenSmooth.descent` (Lemma 1), `IsAsymGenSmooth.isSymGenSmooth` (Remark 2), `IsGenPL`, `mul_rpow_le_rpow_add_rpow`, `anGdStep`, `anGdIterate`, `gdStep`, `gdIterate` |
| `Papers.arxiv_2410_14054.PhaseRetrieval` | Section 4, Section 7.1, Appendix C | `phaseRetrievalSampleLoss`, `phaseRetrievalEmpiricalLoss`, `phaseRetrieval_norm_gradient_rpow_ge`, `phaseRetrievalSample_isSymGenSmooth`, `phaseRetrievalEmpirical_norm_gradient_sub_le` |
| `Papers.arxiv_2410_14054.DeterministicConvergence` | Section 5, Appendices D, E, F | `anGdStepSize`, `anGd_descent_unified`, `anGd_descent_genPL`, `anGd_descent_genPL_of_gt`, `case1_abstract_potential_ge`, `case1_abstract_rate`, `case2_abstract_linear`, `case3_abstract_superlinear`, `case3_abstract_threshold_zero`, `case3_abstract_finite_time`, `anGd_convergence_case1`, `anGd_convergence_case2`, `anGd_case3_superlinear`, `anGd_convergence_case3_of_le_threshold`, `anGd_convergence_case3` (Theorem 1), `gd_descent_alpha_one`, `gd_recursion_genPL`, `gd_convergence_rate`, `gd_convergence`, `gd_convergence_min_step` (Proposition 1) |
| `Papers.arxiv_2410_14054.IANSGD` | Section 6, Appendices G, H, I | `ianSgdNorm`, `ianSgdStep`, `ianSgdIterate`, `ianSgdIterate_ae_bdd`, `IsUnbiasedStochasticGrad`, `HasAffineGradError`, `stochastic_grad_norm_bounds` (Lemma 2), `ianSgd_noise_term_bound` (Appendix H), `ianSgd_coeff_le_half`, `ianSgd_progress_lower_bound`, `ianSgd_one_step_expected_descent`, `ianSgd_one_step_expected_descent_zero_beta` |
| `Papers.arxiv_2410_14054.IANSGDConvergence` | Section 6.3, Appendix I | `ianSgdStepSize`, `ianSgd_convergence`, `ianSgd_convergence_zero_beta` (Theorem 2) |
| `Papers.arxiv_2410_14054.IANSGDPL` | Section 6.3, Appendix J | `ianSgdPLStepSize`, `ianSgd_pl_progress_lower_bound`, `ianSgd_pl_noise_absorption`, `ianSgd_genPL_descent`, `ianSgd_genPL_descent_zero_beta` (Lemma 3) |
| `Papers.arxiv_2410_14054.GlobalImpossibility` | Sections 4–6, Appendices C & E | `const_of_isAsymGenSmooth_of_isGenPL_lt_two`, `mu_le_add_of_isAsymGenSmooth_of_isGenPL_two`, `case3_threshold_lt_eps_of_rho_two`, `case3_paper_log_bound_counterexample`, `case3_eq9_fresnel_counterexample`, `fresnelQuadratic` (nonconvex, non-$L$-smooth Case III / stochastic witness), `cosQuadratic` (nonconvex Case II witness), `phaseRetrieval_fin2_witness`, `ianSgd_stochastic_witness` |
| `Papers.arxiv_2410_14054` | Umbrella export | Re-exports all seven modules above |

## Verification

Build and check the complete formalization via:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2410_14054'
```
