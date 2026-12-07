# Efficient Optimization Algorithms for Linear Adversarial Training (`arXiv:2410.12677v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, optimization reformulations, projection formulas,
and convergence guarantees of *"Efficient Optimization Algorithms for Linear Adversarial Training"*
(`arXiv:2410.12677v2`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Antônio H. Ribeiro, Thomas B. Schön, Dave Zachariah, and Francis Bach, *"Efficient Optimization
Algorithms for Linear Adversarial Training"*, `arXiv:2410.12677v2` (`main.tex`).
Each entry below cites the compiled source location, states a concrete counterexample formalized
under standard Lean axioms in `Papers.arxiv_2410_12677` (`Counterexamples.lean`), and identifies
the corresponding amended theorem.

1. **Smoothness constant in Proposition 1 (Section 3.1, `main.tex:213-221`, proof `main.tex:250-262`)**
   - **Source statement**: Assumes $h$ is non-increasing, $1$-smooth, and convex, and asserts that
     $\mathcal{R}(\beta, t) = \frac{1}{n}\sum_{i=1}^n h(y_i x_i^\top \beta - \rho t)$ is $L$-smooth
     with $L \le \frac{1}{2}\lambda_{\max}\!\left(\frac{1}{n}\sum_i x_i x_i^\top\right)$ whenever
     $\rho^2 \le \lambda_{\max}\!\left(\frac{1}{n}\sum_i x_i x_i^\top\right)$.
   - **Note**: Because $(y_i x_i^\top u - \rho s)^2 \le 2 (x_i^\top u)^2 + 2 \rho^2 s^2$,
     for a general $M$-smooth margin loss $h$ the Lipschitz constant of $\nabla \mathcal{R}$ satisfies
     $L \le 2 M \max\!\left(\lambda_{\max}(\hat\Sigma), \rho^2\right)$. The factor $\frac{1}{2}$ in
     Eq. (4) arises specifically for $(1/4)$-smooth losses such as the
     logistic loss $h(z) = \log(1 + e^{-z})$ ($2 \cdot \frac{1}{4} = \frac{1}{2}$), not for
     arbitrary $1$-smooth losses.
   - **Counterexample**: `Papers.arxiv_2410_12677.counterexample_classif_smoothness_one_smooth`
     ($n = p = 1$, $x_1 = (1)$, $y_1 = 1$, $\rho = 1$, $h(z) = \frac{1}{2}\max(0, -z)^2$, where
     $\|\nabla \mathcal{R}(-1, 0) - \nabla \mathcal{R}(-2, 1)\|_2 = 2\|(-1, 0) - (-2, 1)\|_2$).
   - **Amended theorems**: `Papers.arxiv_2410_12677.hasLipschitzGrad_classifObj`,
     `Papers.arxiv_2410_12677.hasLipschitzGrad_classifObj_of_sq_le` ($2 M \lambda_{\max}$ for
     $M$-smooth $h$), and `Papers.arxiv_2410_12677.hasLipschitzGrad_classifObj_logistic`
     ($\frac{1}{2}\lambda_{\max}$ for `logisticLoss`).

2. **Polar-cone branch in Proposition 2, Part 1 (Section 3.2, `main.tex:282-283`, proof `main.tex:1056-1059`)**
   - **Source statement**: For $C = \{(\beta, t) : \rho t \ge \delta \|\beta\|_2\}$ and any
     $(\tilde\beta, \tilde t) \notin C$, sets
     $t^{\mathrm{proj}} = \delta \frac{\rho \|\tilde\beta\|_2 + \delta \tilde t}{\delta^2 + \rho^2}$
     and $\beta^{\mathrm{proj}} = \frac{\rho t^{\mathrm{proj}}}{\delta \|\tilde\beta\|_2}\tilde\beta$.
   - **Note**: When $\rho \|\tilde\beta\|_2 + \delta \tilde t \le 0$ (i.e., $(\tilde\beta, \tilde t)$
     lies in the polar cone of the Lorentz cone $C$), the formula produces $t^{\mathrm{proj}} \le 0$
     (exiting $C$ whenever $\rho \|\tilde\beta\|_2 + \delta \tilde t < 0$, or dividing by zero when
     $\tilde\beta = 0$), whereas the Euclidean projection onto $C$ is $(0, 0)$.
   - **Counterexample**: `Papers.arxiv_2410_12677.counterexample_proj_l2_polar_branch`
     ($p = 1$, $\delta = \rho = 1$, $w_0 = (1, -2) \notin C$).
   - **Amended theorems**: `Papers.arxiv_2410_12677.convexProj_classifCone_l2_polar`,
     `Papers.arxiv_2410_12677.convexProj_classifCone_l2_boundary`, and
     `Papers.arxiv_2410_12677.convexProj_classifCone_l2`.

3. **Scaling factor in Proposition 2, Part 2 (Section 3.2, Eq. (5), `main.tex:285-292`)**
   - **Source statement**: Writes the piecewise-linear multiplier equation in the main text as
     $\sum_{i=1}^p (|\tilde\beta_i| - \delta \lambda)_+ = \tilde t + \rho \lambda$ and states
     existence and uniqueness for $\tilde t > 0$.
   - **Note**: Matching the boundary condition $\delta \|\beta^{\mathrm{proj}}\|_1 = \rho t^{\mathrm{proj}}$
     (as derived in Appendix B.1, `main.tex:1112`) requires multiplying the right-hand side by
     $\rho / \delta$, giving
     $\sum_{i=1}^p (|\tilde\beta_i| - \delta \lambda)_+ = \frac{\rho}{\delta}(\tilde t + \rho \lambda)$,
     which admits a unique root $\lambda > 0$ for every infeasible $(\tilde\beta, \tilde t) \notin C$
     without restricting to $\tilde t > 0$.
   - **Counterexample**: `Papers.arxiv_2410_12677.counterexample_proj_l1_missing_ratio`
     ($p = 1$, $\delta = 1$, $\rho = 2$, $w_0 = (3, 1) \notin C$ with $\tilde t = 1 > 0$).
   - **Amended theorems**: `Papers.arxiv_2410_12677.existsUnique_l1ProjMultiplier` and
     `Papers.arxiv_2410_12677.convexProj_classifCone_linf`.

4. **Vanishing derivative case in Proposition 6 (Appendix B.2, `main.tex:1120-1130`)**
   - **Source statement**: For non-increasing convex $h$, states that the $\ell_\infty$-adversarial
     inner maximum of $h(y_i (x_i + d_i)^\top \beta)$ over $\|d_i\|_\infty \le \delta$ is attained
     at the FGSM perturbation $d_i = \delta \,\mathrm{sign}(\nabla_x J_i(x_i))$ where
     $J_i(x) = h(y_i x^\top \beta)$.
   - **Note**: Because $\nabla_x J_i(x_i) = h'(y_i x_i^\top \beta)\, y_i \beta$, if
     $h'(y_i x_i^\top \beta) = 0$ (for example for the squared hinge loss $h(z) = \max(1 - z, 0)^2$
     cited on `main.tex:197, 972` when $y_i x_i^\top \beta \ge 1$), $\mathrm{sign}(0) = 0$ yields
     $d_i = 0$, which need not attain the inner maximum when $y_i x_i^\top \beta - \delta \|\beta\|_1 < 1$.
   - **Counterexample**: `Papers.arxiv_2410_12677.counterexample_fgsm_flat_derivative`
     ($p = 1$, $x_i = (1)$, $y_i = 1$, $\beta = (1)$, $\delta = 1$, $h(z) = \max(1 - z, 0)^2$).
   - **Amended theorems**: `Papers.arxiv_2410_12677.advSampleLoss_linf_attained_neg_sign`
     (attainment by $-\delta y_i \,\mathrm{sign}(\beta)$ for arbitrary antitone $h$),
     `Papers.arxiv_2410_12677.fgsmPerturb_attains_advSampleLoss` (under $h'(y_i x_i^\top \beta) < 0$),
     and `Papers.arxiv_2410_12677.fgsmPerturb_logistic_attains_advSampleLoss` (unconditional for
     `logisticLoss`).

5. **Bilinear-inverse term in Proposition 7, Part 2 (Appendix C.1, `main.tex:1203-1212`)**
   - **Source statement**: Asserts that $f_2(x, Y) = b^\top Y^{-1} A x$ is jointly convex on
     $\mathcal{D}_1 = \{(x, Y) : Y \succ 0\}$ and on positive diagonal matrices $\mathcal{D}_2$.
   - **Note**: In dimension $1$ with $A = 1$ and $b = 1$, $f_2(x, y) = x / y$ on
     $\mathbb{R} \times (0, \infty)$ has indefinite Hessian with determinant $-y^{-4} < 0$ everywhere
     and is not convex on $\mathcal{D}_1$ or $\mathcal{D}_2$. Joint convexity of
     $(y - X\beta)^\top (H^{(0)})^{-1} (y - X\beta)$ holds instead without expanding the square, via
     the Schur-complement epigraph characterization of $(x, Y) \mapsto (Ax - b)^\top Y^{-1} (Ax - b)$.
   - **Counterexample**: `Papers.arxiv_2410_12677.counterexample_joint_convexity_f2`.
   - **Amended theorems**: `Papers.arxiv_2410_12677.convexOn_matrixQuadFormAff` (together with
     Parts 1 and 3 in `Papers.arxiv_2410_12677.convexOn_matrixQuadForm_f1` and
     `Papers.arxiv_2410_12677.convexOn_matrixQuadForm_f3`).

6. **Squared radius factor $\delta^2$ and $\varepsilon$-stabilization in Proposition 3 (Section 4.1, Eq. (8), `main.tex:414-422`, `442-443`) and Appendix C.3 (`main.tex:1295-1302`)**
   - **Source statement**: Writes the simplex-extended regression objective $\mathcal{G}_\infty$
     with coefficient $\delta \sum_{j=1}^p \sum_{i=1}^n \frac{\beta_j^2}{\eta_j^{(i)}}$ and
     stabilization $\varepsilon \sum_{j=1}^p \sum_{i=1}^n \frac{1}{\eta_j^{(i)}}$ (omitting $t = 0$),
     and similarly writes linear $\delta$ (or $1$) in $\mathcal{G}_2$ (`main.tex:1295, 1302`).
   - **Note**: Applying the variational $\eta$-trick (Proposition 4) to
     $(|y_i - x_i^\top \beta| + \sum_{j=1}^p \delta |\beta_j|)^2$ sets $a_j = \delta |\beta_j|$, so
     $a_j^2 = \delta^2 \beta_j^2$ rather than $\delta \beta_j^2$ (and stabilizing all $p + 1$
     simplex coordinates $t \in \{0, \dots, p\}$ is required when $y_i = x_i^\top \beta$). With linear
     $\delta$, the infimum over $\eta \in \Delta$ equals $(|y_i - x_i^\top \beta| + \sqrt{\delta}\|\beta\|_*)^2$,
     which differs from the adversarial regression objective whenever $\delta \notin \{0, 1\}$ and
     $\beta \ne 0$.
   - **Counterexamples**: `Papers.arxiv_2410_12677.counterexample_eta_formulation_linear_delta`
     and `Papers.arxiv_2410_12677.counterexample_eta_formulation_minimizer_mismatch`.
   - **Amended theorems**: `Papers.arxiv_2410_12677.sInf_regrEtaObjLinf_zero`,
     `Papers.arxiv_2410_12677.regrEtaObjLinf_min_eps`,
     `Papers.arxiv_2410_12677.tendsto_regrEtaObjLinf_min_zero`,
     `Papers.arxiv_2410_12677.sInf_regrEtaObjL2_zero`,
     `Papers.arxiv_2410_12677.regrEtaObjL2_min_eps`, and
     `Papers.arxiv_2410_12677.tendsto_regrEtaObjL2_min_zero`.

7. **Inner diagonal inverse in the Woodbury ridge identity (Section 4.3, Eqs. (14)–(15), `main.tex:486-489`)**
   - **Source statement**: Writes
     $(X^\top W X + \delta \Gamma)^{-1} X^\top W y = \Gamma^{-1} X^\top (X \Gamma X^\top + \delta W^{-1})^{-1} y$.
   - **Note**: The push-through / Woodbury matrix identity requires $\Gamma^{-1}$ rather than
     $\Gamma$ inside the dual $n \times n$ capacitance matrix:
     $(X^\top W X + \delta \Gamma)^{-1} X^\top W y = \Gamma^{-1} X^\top (X \Gamma^{-1} X^\top + \delta W^{-1})^{-1} y$.
   - **Counterexample**: `Papers.arxiv_2410_12677.counterexample_ridge_inversion_lemma`
     ($n = p = 1$, $X = (1)$, $W = (1)$, $\delta = 1$, $\Gamma = (2)$, $y = (1)$, yielding
     $1/3 \ne 1/6$).
   - **Formalized statement**: `Papers.arxiv_2410_12677.ridgeSolution_woodbury_eq`.

## Source & Attribution

- **Title**: *Efficient Optimization Algorithms for Linear Adversarial Training*
- **Author(s)**: Antônio H. Ribeiro, Thomas B. Schön, Dave Zachariah, Francis Bach
- **Copyright**: Copyright © 2025 Antônio H. Ribeiro, Thomas B. Schön, Dave Zachariah, Francis Bach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12677 (`arXiv:2410.12677v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: Covers all mathematical definitions, propositions, theorems,
  closed-form derivations, and algorithmic guarantees in Sections 1, 3, and 4 and Appendices A, B,
  and C of `arXiv:2410.12677v2`. Seven mathematical discrepancies in the source text are paired with
  compiling counterexamples on canonical carriers in `Counterexamples.lean` and sharp repaired
  theorems; see `## Formalization Notes`.
- **Empirical sections not formalized**: Numerical benchmark tables, dataset descriptions, runtime
  comparisons against CVXPY/MOSEK, and empirical convergence plots (Section 5 and Appendix D) are
  experimental evaluations rather than mathematical theorems.

## Module Map

All declarations reside in `namespace Papers.arxiv_2410_12677` and are exported via
`Papers/arxiv-2410.12677.lean`:

- `Papers/arxiv-2410.12677/Defs.lean` — $\ell_1$, $\ell_2$, $\ell_\infty$, and general dual norms on
  `EuclideanSpace ℝ (Fin p)`, finite-dimensional Hahn–Banach bidual identity
  (`dualNorm_dualNormSeminorm`), min-max adversarial risk (`advSampleLoss`, `advEmpiricalRisk`),
  logistic loss derivatives and `(1/4)`-smoothness, augmented classification objective and cone,
  and simplex-extended regression objectives.
- `Papers/arxiv-2410.12677/AdversarialReformulation.lean` — Appendix A endpoint reduction for
  arbitrary convex losses (`advSampleLoss_eq_max_endpoints`, `advSampleLoss_eq_sSup_pm`),
  monotone-absolute regression and antitone-margin classification specializations, necessary and
  sufficient zero-solution threshold (`isMinOn_advRegObj_zero_iff`), and the slow-rate
  $\ell_\infty$ prediction error bound (`linf_advRegObj_prediction_error_le`).
- `Papers/arxiv-2410.12677/Projection.lean` — Section 3.2 and Appendix B.1 Euclidean projections
  (`Optimization.convexProj`) onto the $\ell_2$ Lorentz cone (`convexProj_classifCone_l2`, with
  feasible, polar-cone, and boundary branches) and onto the $\ell_1$ cone
  (`existsUnique_l1ProjMultiplier`, `convexProj_classifCone_linf`).
- `Papers/arxiv-2410.12677/Classification.lean` — Section 3 and Appendix B.2–B.3 equivalence,
  joint convexity, and `TauCeti.HasLipschitzGrad` smoothness of the augmented classification
  formulation (`isMinOn_advEmpiricalRisk_margin_iff_classifObj`, `hasLipschitzGrad_classifObj`,
  `hasLipschitzGrad_classifObj_logistic`), closed-form FGSM optimality (`fgsmPerturb_attains_advSampleLoss`),
  projected GD $O(L/k)$ rate (`classifObj_pgdIter_sub_le`), accelerated projected GD / FISTA
  $O(L/k^2)$ rate (`classifObj_apgdIter_sub_le`), Beck–Teboulle backtracking line search
  (`exists_backtrack_accept`, `classifObj_backtrack_decrease`), projected SGD, and projected SAGA
  invariant, unbiasedness, and zero-variance-at-optimum properties.
- `Papers/arxiv-2410.12677/Regression.lean` — Section 4 and Appendix C variational $\eta$-trick
  (`existsUnique_isMinOn_etaTrick`, `sInf_etaTrick_zero`), Schur-complement joint convexity
  (`convexOn_matrixQuadFormAff`, `convexOn_matrixQuadForm_f1`, `convexOn_matrixQuadForm_f3`),
  $\ell_\infty$ and $\ell_2$ extended formulations and $\varepsilon \to 0^+$ convergence, IRRR
  monotone alternating minimization (`irrrLinfStep_descent`, `irrrL2Step_descent`), repaired
  Woodbury ridge identity (`ridgeSolution_woodbury_eq`), Preconditioned Conjugate Gradient Chebyshev
  bound (`energyNorm_pcgIterate_sub_le`, `energyNorm_jacobiPcg_ridge_le`), and Iterative Conjugate
  Gradient (`icgLinfStep`, `icgL2Step`).
- `Papers/arxiv-2410.12677/Counterexamples.lean` — Compiling counterexamples for each item in
  `## Formalization Notes`.
