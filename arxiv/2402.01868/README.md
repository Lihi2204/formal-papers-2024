# Formalization of `arXiv:2402.01868v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pratik Rathore, Weimu Lei, Zachary Frangella, Lu Lu, and Madeleine Udell,
*Challenges in Training PINNs: A Loss Landscape Perspective* (`arXiv:2402.01868v2`).

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled text of
*Challenges in Training PINNs: A Loss Landscape Perspective* (`arXiv:2402.01868v2`) during
formalization in Lean 4, together with formalized counterexamples and verified repairs.

### 1. Typographical slip in residual-weighted second-derivative Hessian terms

- **Compiled location**: `sections/appendix_theory.tex`, lines 38 and 43 (Appendix F.1, Lemma F.1).
- **Note**: The formulas for $H_{L_\infty}(w)$ and $H_L(w)$ write
  $\mathcal{D}[\nabla_w^2 u(x; w)](\mathcal{D}[\nabla_w u(x; w)] - f(x))$, whereas the scalar
  residual multiplying the second-order parameter derivative of $\mathcal{D}[u]$ is
  $\mathcal{D}[u(x; w)] - f(x)$.
- **Formalization**: `hessianMatrix_pinnWeightedEmpiricalLoss` and `hessianMatrix_pinnPopulationLoss`
  in `Papers/arxiv_2402_01868/PopulationOperator.lean` use the scalar residuals
  `duVal i w - fVal i` and `du w x - f x`, yielding the exact Hessians and reducing to $G_r + G_b$
  at interpolating minimizers (`hessianMatrix_pinnWeightedEmpiricalLoss_of_mem_minimizerSet`).

### 2. Missing $\log(8 d_{\mathrm{eff}}^\gamma / \delta)$ and effective-dimension factors in sample complexity

- **Compiled location**: `sections/theory.tex`, Theorem 7.4 (line 124);
  `sections/appendix_theory.tex`, Proposition F.8 (line 247) and Theorem F.9 (lines 277 and 299).
- **Note**: Theorem 7.4 writes $\sqrt{n_{\mathrm{res}}} = \Omega(\log(1/\delta))$ and
  Proposition F.8 / Theorem F.9 state $\sqrt{n_{\mathrm{res}}} \ge 40 C_1 \chi^\gamma(G_\infty(w))
  \log(1/\delta)$ without the $\log(8 d_{\mathrm{eff}}^\gamma(G_\infty(w)) / \delta)$ factor
  required by Lemma F.7 (line 208). When $n_{\mathrm{res}} = 1$ and $G_\infty
  = 100 I_1$, the stated unlogged condition $40 C_1 \chi^\gamma \log(1/\delta) \le 1$ is satisfied
  for $\delta = \exp(-\min(1/2, 1/(40 C_1))) \in (0, 1)$, yet $G_r = 100 I_1$ satisfies
  $\lambda_1(G_r) = 100 > 1 = n_{\mathrm{res}}^{-\alpha}$, so the event holds with probability $0 <
  1 - \delta$. In addition, Theorem F.9 (line 299) invokes Cauchy interlacing on $K_{\mathcal{F}}$
  with unweighted $G_r = J_{\mathcal{F}_{\mathrm{res}}}^T J_{\mathcal{F}_{\mathrm{res}}}$, whereas
  $K_{\mathcal{F}_{\mathrm{res}}}$ matches $n_{\mathrm{res}} G_r$ unless $\mathcal{F}_{\mathrm{res}}$
  is scaled by $1 / \sqrt{n_{\mathrm{res}}}$.
- **Formalized counterexample**: `exists_counterexample_emp_gn_spectrum_unlogged` in
  `Papers/arxiv_2402_01868/EmpiricalConditioning.lean`.
- **Formalization**: `emp_gn_spectrum_decay` and `ill_conditioned_operator_hard_optimization` in
  `Papers/arxiv_2402_01868/EmpiricalConditioning.lean` include the explicit factor
  $40 C_1 \chi^\gamma(G_\infty) \log(8 C_1 \sqrt{n_{\mathrm{res}}} / \delta) \le
  \sqrt{n_{\mathrm{res}}}$ (with `C₁ = polyDecayConst C α`) and match the $1/\sqrt{n_{\mathrm{res}}}$
  residual scaling with the corresponding eigenvalue scale.

### 3. Fixed-target $\mathrm{P\L}^\star$ vs. tangent-kernel $\mathrm{P\L}^\star$ in ill-conditioning and full-rank arguments

- **Compiled location**: `sections/theory.tex`, Definition 7.2 (lines 73–80) and Theorem 7.4;
  `sections/appendix_theory.tex`, Theorem F.9 (lines 274–313), Lemma G.7 (item 4, lines 616 and
  644–649), and Lemma G.8 (item 2, lines 661 and 689).
- **Note**: Definition 7.2 defines $\mu$-$\mathrm{P\L}^\star$ via the gradient-norm inequality
  $L(w) \le \|\nabla L(w)\|^2 / (2\mu)$ on $\mathcal{S}$, whereas the proofs of Theorem F.9 and Lemma
  G.7(4)/G.8(2) instead invoke the uniform tangent-kernel bound $\lambda_{\min}(K_{\mathcal{F}}(w))
  \ge \mu$ from Liu, Zhu, and Belkin (2022). Under the gradient-norm definition alone:
  (a) taking $L(w) = \frac{c^2}{2} w_0^2$ on $\mathcal{S} = \{0\} \subset \mathbb{R}^2$ gives
  $\mu$-$\mathrm{P\L}^\star$ for arbitrarily small $\mu > 0$ and $\kappa_L(\{0\}) < B$ for any
  $B > 0$, even though $K_{\mathcal{F}}(0)$ has zero eigenvalue;
  (b) taking $\mathcal{F}(w_0, w_1) = (w_0, 0)$ on $\mathbb{R}^2$ satisfies $L(w) = \frac{1}{2} w_0^2$,
  global $1$-$\mathrm{P\L}^\star$, and interpolation, while $\mathrm{rank}(J_{\mathcal{F}}(w)) = 1 < 2$
  everywhere.
- **Formalized counterexamples**: `exists_counterexample_ill_cond_pointwise_plStar` in
  `Papers/arxiv_2402_01868/EmpiricalConditioning.lean` and
  `exists_counterexample_plStar_not_full_row_rank` in
  `Papers/arxiv_2402_01868/LocalDampedNewton.lean`.
- **Formalization**: `Defs.lean` separates the gradient-norm condition `IsPLStarOn` from the
  tangent-kernel condition `IsNTKPLStarOn`, and `GlobalGradientDescent.lean` proves `IsNTKPLStarOn`
  implies `IsPLStarOn`. Theorems relying on $\lambda_{\min}(K_{\mathcal{F}}) \ge \mu$ explicitly
  assume `IsNTKPLStarOn` (or `(ntkMatrix F w_star - μ • 1).PosSemidef`).

### 4. Domain of local regularity and damping stepsize consistency in GDND convergence

- **Compiled location**: `sections/appendix_theory.tex`, Corollary G.4, Lemma G.6–G.11,
  Theorem G.12, and Theorem G.13.
- **Note**:
  1. Appendix G.2 defines Hessian Lipschitz regularity $\mathcal{L}_{H_L}$ and
     $\mathcal{L}_{J_{\mathcal{F}}}$ on $B(w_0, 2R)$ alone. When $w_0 = w_\star$ is already a
     minimizer ($L(w_0) = 0$, $R = 0$), $B(w_0, 2R) = \{w_\star\}$, which does not constrain $H_L$ on
     the positive-radius ellipsoid $\mathcal{N}_{\varepsilon_{\mathrm{loc}}}(w_\star)$; for
     $\mathcal{F}(w) = \frac{1}{50}\sin(50 w)$, $H_L(w) = \cos(100 w)$ violates the damped-Hessian
     lower bound of Lemma G.6(1) inside $\mathcal{N}_{\varepsilon_{\mathrm{loc}}}(w_\star)$.
  2. Theorem G.13 specifies $\eta_{\mathrm{DN}} = 5/6$ with $\varepsilon = 1/6$,
     whereas Theorem G.12 uses $\eta_{\mathrm{DN}} = (1 + \varepsilon)^{-1}
     = 6/7$. (In addition, the proof of Lemma G.11 cites $L(\tilde w_0) \le 2(1+\varepsilon)
     \|w_{\mathrm{loc}} - w_\star\|_{H_L(w_\star)+\mu I}^2$, whereas Lemma G.8 gives the sharper
     factor $(1+\varepsilon)/2$.)
- **Formalized counterexample**: `exists_counterexample_local_hess_ball_only` in
  `Papers/arxiv_2402_01868/LocalDampedNewton.lean`.
- **Formalization**: `LocalDampedNewton.lean` and `GDNDConvergence.lean` assume
  `HasLocalSecondOrderReg` on the local ellipsoids $\mathcal{N}_{\varepsilon_{\mathrm{loc}}}(w_\star)$
  (and `IsNTKPLStarOn` on $B(w_0, 2R)$ for Phase II), and `gdnd_convergence_of_mem_Icc` establishes
  the $(2/3)^k$ contraction rate and $3 \log(L(w_{K_{\mathrm{GD}}}) / \varepsilon)$ complexity bound
  for every $\eta_{\mathrm{DN}} \in [5/6, 6/7]$, specializing to both `gdnd_convergence`
  ($\eta_{\mathrm{DN}} = 5/6$) and `gdnd_convergence_six_sevenths` ($\eta_{\mathrm{DN}} = 6/7$).

## Source & Attribution

- **Title**: *Challenges in Training PINNs: A Loss Landscape Perspective*
- **Author(s)**: Pratik Rathore, Weimu Lei, Zachary Frangella, Lu Lu, Madeleine Udell
- **Copyright**: Copyright © 2024 Pratik Rathore, Weimu Lei, Zachary Frangella, Lu Lu, Madeleine Udell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01868 (`arXiv:2402.01868v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope vs. empirical evaluation**: All compiled mathematical definitions, PDE/ODE
  benchmark identities and trivial-residual results (Appendices A–B), L-BFGS preconditioning and
  unrolling identities (Appendix C), NNCG preconditioners and Armijo backtracking (Appendix E),
  and all optimization and spectral conditioning theory in Section 7 and Appendices F–G are
  formalized in full, together with a joint non-vacuity witness
  (`exists_nondegenerate_pinn_gdnd_instance`). Empirical GPU experiment plots, hyperparameter tuning
  sweeps, and PyTorch wall-clock timings (Sections 3–6, Figure 10, and Table 1) are outside the
  mathematical proof scope.
- **Discrepancies**: Minor mathematical gaps in the compiled source text are documented with
  formalized counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [`Papers/arxiv_2402_01868.lean`](Papers/arxiv_2402_01868/) | Root export umbrella | All |
| [`Defs.lean`](Papers/arxiv_2402_01868/Defs.lean) | PINN losses, Jacobian/NTK/Gauss-Newton/Hessian matrices, interpolation, PŁ*, condition number, ellipsoids, GDND | Sec. 2.1, Sec. 7.1, App. F.1, App. G.1–G.3 |
| [`BenchmarksAndAlgorithms.lean`](Papers/arxiv_2402_01868/BenchmarksAndAlgorithms.lean) | Convection/reaction/wave exact solutions, trivial-residual L2RE, L-BFGS preconditioning/unrolling/MVP, Nyström PCG preconditioners, Armijo line search | App. A, App. B, App. C, App. E |
| [`PopulationOperator.lean`](Papers/arxiv_2402_01868/PopulationOperator.lean) | Population/empirical PINN Hessians, block NTK, $L^2(\Omega, \mu)$ synthesis $T(w)$, $G_\infty = T^*\mathcal{A}T$, spectral correspondence | App. F.1–F.2 (Lemma F.1, Lemma F.3, Theorem F.4) |
| [`EmpiricalConditioning.lean`](Papers/arxiv_2402_01868/EmpiricalConditioning.lean) | Rectangular intrinsic-dimension matrix Bernstein, $\gamma$-effective dimension & coherence, finite-sample $G_r$ concentration, empirical decay, $\kappa_L$ lower bound | Sec. 7.2 (Theorem 7.4), App. F.3–F.4 (matrix Bernstein, Lemma F.7, Proposition F.8, Theorem F.9) |
| [`GlobalGradientDescent.lean`](Papers/arxiv_2402_01868/GlobalGradientDescent.lean) | Least-squares calculus, NTK-to-PŁ* bridge, global GD convergence, PŁ* descent principle, warm-start ball entry | App. G.1–G.2 (Theorem G.2, Lemma G.3, Corollary G.4) |
| [`LocalDampedNewton.lean`](Papers/arxiv_2402_01868/LocalDampedNewton.lean) | Matrix sandwich lemma, local damped-Hessian/NTK/GN Loewner bounds, full row rank, preconditioned smoothness & PŁ*, 1-step descent & evolution | App. G.3 (Lemmas G.5–G.10) |
| [`GDNDConvergence.lean`](Papers/arxiv_2402_01868/GDNDConvergence.lean) | Trapped damped-Newton iterates, condition-number-free local convergence, two-phase GDND theorems, joint PINN non-vacuity witness | Sec. 7.3 (Theorem 7.5), App. G.3–G.4 (Lemma G.11, Theorem G.12, Theorem G.13) |
