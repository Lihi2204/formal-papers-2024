# Gaussian Mixture Taylor Approximations of Risk Measures Constrained by PDEs (`arXiv:2408.06615v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dingcheng Luo, Joshua Chen, Peng Chen, and Omar Ghattas, *Gaussian mixture
Taylor approximations of risk measures constrained by PDEs with Gaussian random field inputs*
(`arXiv:2408.06615v1`), inside `namespace Papers.arxiv_2408_06615`.

## Source & Attribution

- **Title**: *Gaussian mixture Taylor approximations of risk measures constrained by PDEs with Gaussian random field inputs*
- **Author(s)**: Dingcheng Luo, Joshua Chen, Peng Chen, Omar Ghattas
- **Copyright**: Copyright © 2024 Dingcheng Luo, Joshua Chen, Peng Chen, Omar Ghattas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.06615 (`arXiv:2408.06615`, formalized version `arXiv:2408.06615v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, derivations, lemmas, propositions, and proofs in Sections 2–5 and
Appendices A–B of `arXiv:2408.06615v1` — on both finite-dimensional Euclidean spaces and
infinite-dimensional separable Hilbert spaces — are formalized and proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 6 reports empirical finite-element
and Monte Carlo numerical benchmark experiments and plots for two-dimensional
advection–diffusion–reaction and Helmholtz equations rather than mathematical theorem statements.

Five typographical and statement discrepancies in the compiled preprint (an `=` in place of `≤`
for multi-mode tensor-product total variation when $r_K \ge 2$ in Section 5.1; an omitted square
and $1/2$ factor in the transcribed low-rank quadratic sampling display in Section 3.1.1 and
Appendix A; typographical variable substitutions in the second-order PDE Hessian Lagrangian
displays of Section 2.2; an omitted $(1 - \alpha)^{-1}$ factor in the single-Gaussian quadratic
SAA CVaR minimization in Section 3.1.1; and $\mathrm{CVaR}_1[Q] = \|Q\|_{L^\infty(\nu)}$ failing
for signed or negative quantities of interest in Section 2) are documented under
[Formalization Notes](#formalization-notes) below together with compiling counterexamples on
canonical carriers and proofs of the sharp repaired statements.

## Formalization Notes

This section records five statement and typographical discrepancies encountered while formalizing
Dingcheng Luo, Joshua Chen, Peng Chen, and Omar Ghattas, *Gaussian mixture Taylor approximations of
risk measures constrained by PDEs with Gaussian random field inputs*, `arXiv:2408.06615v1`
(https://arxiv.org/abs/2408.06615). In each case the underlying mathematical argument establishes a
clean repaired statement, formalized alongside a compiling counterexample to the literal
display on canonical carriers satisfying all standing assumptions of the source.

### 1. Multi-Direction Karhunen–Loève Tensor-Product Total-Variation Bound (`taylorgm_main.tex:766-777`)

- **Compiled location**: Section 5.1, unlabelled Proposition at `taylorgm_main.tex:766-772`
  (display equation `(5.6)` at line 769; proof at lines 773–777), `arXiv:2408.06615v1`.
- **Printed statement**: For a non-degenerate Gaussian $\nu = \mathcal{N}(\bar{m}, \mathcal{C})$ on
  $\mathbb{R}^n$ and an $r_K$-mode Karhunen–Loève tensor-product Gaussian mixture
  $\nu_{\mathrm{mix}}$ constructed from one-dimensional mixtures $\nu_{0,\mathrm{mix}}^{(k)}$ along
  the first $r_K$ orthonormal eigenmodes of $\mathcal{C}$, the display at `taylorgm_main.tex:769`
  writes equality:
  $$\mathrm{TV}(\nu, \nu_{\mathrm{mix}}) = \sum_{k=1}^{r_K} \mathrm{TV}(\nu_0, \nu_{0,\mathrm{mix}}^{(k)}).$$
- **Mathematical note**: As the proof at `taylorgm_main.tex:774-777` explains, $\nu_{\mathrm{mix}}$
  is obtained by recursively decomposing each mode $k = 1, \dots, r_K$ and applying the recursive
  mixture inequality (Lemma 5.4, `taylorgm_main.tex:737-746`). Because each recursive step invokes
  the triangle inequality for total-variation distance, the resulting multi-mode relation is an
  upper bound ($\le$) rather than an identity ($=$) whenever $r_K \ge 2$ (for $r_K = 1$, equality
  holds by Proposition 5.2). In particular, normalized total-variation distance between probability
  measures is bounded above by $1$, whereas for $r_K = 2$ the sum
  $\sum_{k=1}^2 \mathrm{TV}(\nu_0, \nu_{0,\mathrm{mix}}^{(k)})$ exceeds $1$ whenever each
  one-dimensional mixture has total-variation distance strictly greater than $1/2$ from
  $\mathcal{N}(0, 1)$.
- **Counterexample & repaired theorem in Lean**:
  - Counterexample (`r_K = 2` on $\mathbb{R}^2$ with $\mathcal{C} = I_2$, orthonormal eigenvectors
    $e_1, e_2$ with $\lambda_1 = \lambda_2 = 1$, equal weights $w = (1/2, 1/2)$, means
    $\mu = (-10, 10)$, and uniform component standard deviation $\sigma = 2^{-1/2}$ corresponding
    to $N = 2, p = 1/2 \in (0, 1)$):
    `Papers.arxiv_2408_06615.exists_counterexample_kleTensorMixture_tv_eq`
    (`Papers/arxiv-2408.06615/MultivariateMixtureTV.lean`).
  - Exact product-measure reduction:
    `Papers.arxiv_2408_06615.probTvDist_kleTensorMixture_eq_pi`.
  - Single-mode (`r_K = 1`) equality:
    `Papers.arxiv_2408_06615.probTvDist_kleTensorMixture_fin_one`.
  - Sharp multi-mode upper bound ($\le$ for all $r_K \in \mathbb{N}$):
    `Papers.arxiv_2408_06615.probTvDist_kleTensorMixture_le`.

### 2. Low-Rank Quadratic Taylor Sampling Formula (`taylorgm_main.tex:320-324`, `appendix_low_rank_quad.tex:69,73-75`)

- **Compiled location**: Section 3.1.1, low-rank quadratic sampling display
  (`taylorgm_main.tex:320-324`), and Appendix A (`appendix_low_rank_quad.tex:69` and lines 73–75),
  `arXiv:2408.06615v1`.
- **Printed statement**: Both `taylorgm_main.tex:320-324` and `appendix_low_rank_quad.tex:73-75`
  write the $(r_{\mathcal{H}} + 1)$-dimensional standard-normal sampling representation of
  $Q_{\mathrm{quad},\mathrm{LR}}(m)$ as
  $$Q_{\mathrm{quad},\mathrm{LR}} \stackrel{d}{=} Q(\bar{m})
    + \left(\langle g, \mathcal{C} g \rangle_{\mathcal{M}}
      - \sum_{j=1}^{r_{\mathcal{H}}} \langle g, \phi_j \rangle_{\mathcal{M}}\right)^{1/2} y_0
    + \sum_{j=1}^{r_{\mathcal{H}}} \bigl(\langle g, \phi_j \rangle_{\mathcal{M}} y_j
      + \lambda_j y_j^2\bigr)$$
  for i.i.d. $y_0, \dots, y_{r_{\mathcal{H}}} \sim \mathcal{N}(0, 1)$.
- **Mathematical note**: Earlier in the same Appendix A derivation, `appendix_low_rank_quad.tex:46`
  records the reduced-subspace component as
  $\zeta_1 = Q(\bar{m}) + \langle g, \mathcal{C}^{1/2}\Psi_{r_{\mathcal{H}}} x_{r_{\mathcal{H}}}
  \rangle_{\mathcal{M}} + \frac{1}{2}\langle x_{r_{\mathcal{H}}}, \Lambda_{r_{\mathcal{H}}}
  x_{r_{\mathcal{H}}} \rangle_{\mathcal{M}}$, and `appendix_low_rank_quad.tex:63` derives the
  residual variance
  $(\sigma'_{r_{\mathcal{H}}})^2 = \langle g, \mathcal{C} g \rangle_{\mathcal{M}} -
  \sum_{j=1}^{r_{\mathcal{H}}} \langle g, \phi_j \rangle_{\mathcal{M}}^2$ (which is nonnegative by
  $\mathcal{C}^{-1}$-orthonormality of $\phi_1, \dots, \phi_{r_{\mathcal{H}}}$). In the final
  transcribed displays (`appendix_low_rank_quad.tex:69,73-75` and `taylorgm_main.tex:320-324`), the
  exponent $2$ on $\langle g, \phi_j \rangle_{\mathcal{M}}$ inside the square root and the factor
  $\frac{1}{2}$ multiplying $\lambda_j y_j^2$ are omitted:
  1. Without the square on $\langle g, \phi_j \rangle_{\mathcal{M}}$, the quantity inside the
     square root can be strictly negative (e.g., $\mathcal{C} = I_2$, $\bar{m} = 0$, $\phi_0 = e_0$,
     and smooth $Q_1(m) = \frac{1}{2} m_0$ with $g_1 = \nabla Q_1(0) = \frac{1}{2} e_0$ and
     $H_2 = D^2 Q_1(0) = 0$ gives $\frac{1}{4} - \frac{1}{2} = -\frac{1}{4} < 0$), and even when
     strictly positive (e.g., smooth $Q_2(m) = -m_0$ with $g_2 = \nabla Q_2(0) = -e_0$ and
     $H_2 = D^2 Q_2(0) = 0$, giving $1 - (-1) = 2 > 0$) yields variance $3$ rather than
     $\mathrm{Var}[Q_{\mathrm{quad},\mathrm{LR}}] = 1$.
  2. Without the factor $\frac{1}{2}$ on $\lambda_j y_j^2$, for smooth $Q(m) = m_0^2$ at
     $\bar{m} = 0$ (so $g = \nabla Q(0) = 0$, $H_2 = D^2 Q(0) = \mathrm{diag}(2, 0)$, and
     $(\lambda_0, \phi_0) = (2, e_0)$, where both radicals vanish), the literal expression has
     expectation $2$ rather than $\mathbb{E}[Q_{\mathrm{quad},\mathrm{LR}}] = 1$.
- **Counterexamples & repaired theorem in Lean**:
  - Smooth $C^3$ counterexamples on `EuclideanSpace ℝ (Fin 2)` satisfying $\mathcal{C} \succ 0$,
    $H_2 = H_2^T$, $g = \nabla Q(\bar{m})$, $H_2 = D^2 Q(\bar{m})$,
    $\langle \phi_i, \mathcal{C}^{-1}\phi_j \rangle = \delta_{ij}$, and
    $H_2 \phi_j = \lambda_j \mathcal{C}^{-1}\phi_j$:
    `Papers.arxiv_2408_06615.exists_counterexample_literal_lowRank_radical_neg_and_law_ne` and
    `Papers.arxiv_2408_06615.exists_counterexample_literal_lowRank_missing_half_law_ne`
    (`Papers/arxiv-2408.06615/LowRankSampling.lean`).
  - Nonnegativity of the residual variance $\langle g, \mathcal{C} g \rangle - \sum_j \langle g,
    \phi_j \rangle^2 \ge 0$:
    `Papers.arxiv_2408_06615.sub_sum_inner_sq_nonneg_of_inv_orthonormal`.
  - Repaired distributional identity matching `appendix_low_rank_quad.tex:46,63`:
    `Papers.arxiv_2408_06615.map_lowRankQuadTaylorApprox_multivariateGaussian_eq`
    (`Papers/arxiv-2408.06615/LowRankSampling.lean`).

### 3. Second-Order PDE Hessian Lagrangian Displays (`taylorgm_main.tex:204,209,216-217`)

- **Compiled location**: Section 2.2, prose sentence at `taylorgm_main.tex:204` and the incremental
  adjoint (`taylorgm_main.tex:208-211`) and Hessian action (`taylorgm_main.tex:212-218`) displays,
  `arXiv:2408.06615v1`.
- **Printed statement**: After defining the second-order Lagrangian
  $\mathcal{L}_H(u, m, v, \hat{u}, \hat{m}, \hat{v}) := \langle \partial_u \mathcal{L}, \hat{u}
  \rangle + \langle \partial_v \mathcal{L}, \hat{v} \rangle + \langle \partial_m \mathcal{L},
  \hat{m} \rangle$ (`taylorgm_main.tex:199-203`), line 204 writes $\partial^2_{mm} q\,\hat{m} =
  \partial_m \mathcal{L}_H$, the incremental adjoint display (`:209`) writes
  $$\langle \partial_u \mathcal{R}^* v, \tilde{u} \rangle = -\langle \langle \partial^2_{uu}
    \mathcal{R}\hat{u} + \partial^2_{mu}\mathcal{R}\hat{m}, \tilde{u}\rangle, v\rangle -
    \langle \partial^2_{uu} q\,\hat{u} + \partial^2_{mu} q\,\hat{m}, \tilde{u}\rangle,$$
  and the Hessian action display (`:213-217`) writes
  $$\langle D^2 Q\,\hat{m}, \tilde{m} \rangle = \langle \partial_m \mathcal{R}\tilde{m}, \hat{v}
    \rangle + \langle \langle \partial^2_{um}\mathcal{R}\hat{m} + \partial^2_{mm}\mathcal{R}\hat{m},
    \tilde{m}\rangle, v\rangle + \langle \partial^2_{um} Q\,\hat{m} + \partial^2_{mm} Q\,\hat{m},
    \tilde{m}\rangle.$$
- **Mathematical note**: Differentiating $\mathcal{L}_H$ with respect to $u$ and $m$ at
  $(u(\bar{m}), \bar{m})$ shows three typographical variable substitutions in the printed lines:
  1. Setting $\partial_u \mathcal{L}_H = 0$ differentiates $\langle \partial_v \mathcal{L}(u, m, v),
     \hat{v} \rangle = \langle \mathcal{R}(u, m), \hat{v} \rangle$ with respect to $u$, giving the
     incremental adjoint variable $\hat{v}$ (as noted in prose at line 220) rather than the first-
     order adjoint $v$ on the left-hand side $\langle \partial_u \mathcal{R}^* \hat{v}, \tilde{u}
     \rangle$ of the incremental adjoint display (`:209`).
  2. The total reduced Hessian action equals $\partial_m \mathcal{L}_H$: line 204 writes the partial
     derivative $\partial^2_{mm} q\,\hat{m}$ in place of $D^2 Q(\bar{m})\hat{m}$.
  3. Differentiating $\langle \partial_u \mathcal{L}(u, m, v), \hat{u} \rangle$ with respect to $m$
     acts on the incremental state $\hat{u}$ and objective $q(u, m)$, giving
     $\partial^2_{um}\mathcal{R}[\hat{u}, \tilde{m}]$ and
     $\partial^2_{um} q[\hat{u}, \tilde{m}] + \partial^2_{mm} q[\hat{m}, \tilde{m}]$ in the
     Hessian action display (`:216-217`) rather than $\partial^2_{um}\mathcal{R}\hat{m}$ and
     $\partial^2_{um} Q\,\hat{m} + \partial^2_{mm} Q\,\hat{m}$ (indeed $Q(m) = q(u(m), m)$ is a
     function of $m$ alone).
- **Counterexample & repaired theorems in Lean**:
  - Smooth $C^2$ Hilbert-space counterexample ($U = M = V = \mathbb{R}$, $\mathcal{R}(u, m) =
    u - 2m$, $u(m) = 2m$, $q(u, m) = u m$ so $Q(m) = 2m^2$, $\bar{m} = 0$, $\hat{m} = \tilde{m} = 1$,
    $v = 0$, $\hat{u} = 2$, $\hat{v} = -1$):
    `Papers.arxiv_2408_06615.exists_counterexample_literal_pde_hessian_eqs`
    (`Papers/arxiv-2408.06615/PdeAdjoint.lean`).
  - Repaired incremental state, incremental adjoint, and reduced Hessian-action theorems on general
    Banach/Hilbert spaces:
    `Papers.arxiv_2408_06615.fderiv_pdeHessianLagrangian_adjoint_eq_zero_iff`,
    `Papers.arxiv_2408_06615.fderiv_pdeHessianLagrangian_state_eq_zero_iff`,
    `Papers.arxiv_2408_06615.fderiv_fderiv_qoi_eq_fderiv_pdeHessianLagrangian`,
    `Papers.arxiv_2408_06615.fderiv_fderiv_qoi_eq_adjoint_hessian`, and
    `Papers.arxiv_2408_06615.inner_hessianOperator_qoi_eq_adjoint_hilbert`
    (`Papers/arxiv-2408.06615/PdeAdjoint.lean`).

### 4. Single-Gaussian Quadratic SAA CVaR Objective (`taylorgm_main.tex:330-334`)

- **Compiled location**: Section 3.1.1, single-Gaussian quadratic sample-average approximation
  (SAA) CVaR display at `taylorgm_main.tex:332`, `arXiv:2408.06615v1`.
- **Printed statement**: The minimization problem for the quadratic SAA CVaR estimator is printed as
  $$(\widehat{C}_\alpha)_{\mathrm{quad}} := \min_{t \in \mathbb{R}}
    t + \frac{1}{M} \sum_{j=1}^M (Q_{\mathrm{quad}}^{(j)} - t)^+,$$
  omitting the factor $(1 - \alpha)^{-1}$ multiplying $M^{-1} \sum_{j=1}^M
  (Q_{\mathrm{quad}}^{(j)} - t)^+$ (which is present in the CVaR definition at line 110, the
  mixture variational approximation at line 340, and the mixture SAA CVaR display at line 384).
- **Mathematical note**: Without $(1 - \alpha)^{-1}$, $(q_j - t)^+ \ge q_j - t$ for every
  $t \in \mathbb{R}$, with equality whenever $t \le \min_{1 \le j \le M} q_j$. Consequently, the
  global minimum over $t \in \mathbb{R}$ equals the sample mean $M^{-1}\sum_{j=1}^M q_j$ for every
  $M \ge 1$ and every confidence level $\alpha \in (0, 1)$, failing to depend on $\alpha$ or
  recover the empirical CVaR.
- **Counterexample & repaired theorem in Lean**:
  - General sample-mean collapse `Papers.arxiv_2408_06615.isLeast_range_saaCVaRObjLiteral` and
    `Papers.arxiv_2408_06615.saaCVaRLiteral_eq_mean`
    (`Papers/arxiv-2408.06615/EmpiricalCVaR.lean`).
  - Smooth $C^3$ genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 2)` ($\mathcal{C} = I_2$,
    $\bar{m} = 0$, $Q(m) = m_0$, $M = 2$, $q = (0, 2)$, $\alpha = 1/2$, giving literal infimum $1$
    versus repaired SAA CVaR $2$):
    `Papers.arxiv_2408_06615.exists_counterexample_literal_saaCVaR`
    (`Papers/arxiv-2408.06615/EmpiricalCVaR.lean`).
  - Repaired $(1 - \alpha)^{-1}$-scaled SAA CVaR variational attainment and empirical expected
    shortfall equivalence: `Papers.arxiv_2408_06615.saaCVaR_eq_expectedShortfall`,
    `Papers.arxiv_2408_06615.isLeast_range_saaCVaRObj`, and
    `Papers.arxiv_2408_06615.mixtureSaaCVaR_eq_expectedShortfall`
    (`Papers/arxiv-2408.06615/EmpiricalCVaR.lean`).

### 5. Section 2 Worst-Case CVaR Boundary Identity (`taylorgm_main.tex:122-125`)

- **Compiled location**: Section 2, prose lines `taylorgm_main.tex:123-124`, `arXiv:2408.06615v1`.
- **Printed statement**: After defining $\mathrm{CVaR}_\alpha[Q]$ for $\alpha \in [0, 1]$, lines
  123–124 state that $\mathrm{CVaR}_0[Q] = \mathbb{E}_\nu[Q]$ and
  $\mathrm{CVaR}_1[Q] = \|Q\|_{L^\infty(\nu)}$.
- **Mathematical note**: While $\mathrm{CVaR}_0[Q] = \mathbb{E}_\nu[Q]$ holds for all integrable
  $Q$, the worst-case boundary value $\lim_{\alpha \to 1^-} \mathrm{CVaR}_\alpha[Q]$ equals the
  essential supremum $\mathrm{ess\,sup}_\nu Q$ (and $+\infty$ if $Q$ is not essentially bounded
  above). Only when $Q \ge 0$ $\nu$-a.e. does $\mathrm{ess\,sup}_\nu Q = \|Q\|_{L^\infty(\nu)}$.
  For any negative or signed QoI with $\mathrm{ess\,sup}_\nu Q < 0$, one has
  $\mathrm{CVaR}_\alpha[Q] \le \mathrm{ess\,sup}_\nu Q < 0 \le \|Q\|_{L^\infty(\nu)}$ for every
  $\alpha \in [0, 1)$ (and direct evaluation at $\alpha = 1$ in the Rockafellar–Uryasev formula
  divides by $1 - \alpha = 0$).
- **Counterexample & repaired theorems in Lean**:
  - Boundary identity at $\alpha = 0$:
    `Papers.arxiv_2408_06615.rvExpectedShortfall_zero_eq_integral`.
  - Sharp $\alpha \to 1^-$ limits (`essSup Q ν`, `‖Q‖_{L^∞}` under $Q \ge 0$ a.e., and `+∞` when
    unbounded above): `Papers.arxiv_2408_06615.tendsto_rvExpectedShortfall_nhdsLT_one_essSup`,
    `Papers.arxiv_2408_06615.tendsto_rvExpectedShortfall_nhdsLT_one_eLpNorm`, and
    `Papers.arxiv_2408_06615.tendsto_rvExpectedShortfall_nhdsLT_one_atTop`.
  - Smooth $C^3$ negative-QoI counterexample on `EuclideanSpace ℝ (Fin 2)` ($\nu = \mathcal{N}(0,
    I_2)$, $Q(m) = -2 + \cos(m_0) \in [-3, -1]$ giving $\mathrm{CVaR}_\alpha[Q] \le -1 < 0 < 1 \le
    \|Q\|_{L^\infty(\nu)}$ for all $\alpha \in [0, 1)$):
    `Papers.arxiv_2408_06615.exists_counterexample_cvar_one_ne_eLpNorm`
    (`Papers/arxiv-2408.06615/EmpiricalCVaR.lean`).

## Module Map

| Module | Sections in `arXiv:2408.06615v1` | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv-2408.06615/Defs.lean` | Sections 2–5, Appendices A–B | Canonical definitions & `@[simp]` APIs for `linearTaylorApprox`, `quadTaylorApprox`, `covPrecondHessian`, `matrixPrecondHessian`, `pdeLagrangian`, `pdeHessianLagrangian`, `mixtureTaylorMean`, `mixtureTaylorVar`, `mixtureTaylorCVaR`, `saaCVaR`, `saaCVaRLiteral`, `mixtureSaaCVaR`, `lowRankQuadTaylorApprox`, `lowRankQuadSampleRV`, `unifGridMixture`, `dirDecompMixturePhi`, and `kleTensorMixture` |
| `Papers/arxiv-2408.06615/PdeAdjoint.lean` | Section 2.2 | First-order PDE Lagrangian weak state, adjoint, and Fréchet gradient formulas (`fderiv_qoi_eq_fderiv_pdeLagrangian`, `fderiv_qoi_eq_adjoint_hilbert`), second-order Hessian Lagrangian incremental state/adjoint and reduced Hessian-action theorems (`fderiv_pdeHessianLagrangian_adjoint_eq_zero_iff`, `fderiv_pdeHessianLagrangian_state_eq_zero_iff`, `fderiv_fderiv_qoi_eq_adjoint_hessian`, `inner_hessianOperator_qoi_eq_adjoint_hilbert`), and Hilbert-space typo counterexample (`exists_counterexample_literal_pde_hessian_eqs`) |
| `Papers/arxiv-2408.06615/TaylorMoments.lean` | Sections 2.1, 3 | Hilbert-space linear Gaussian moments, multivariate Gaussian mean/variance of linear and quadratic Taylor approximations, pointwise Hilbert-space and finite-dimensional $O(\mathrm{Tr}(\mathcal{C})^{3/2})$ third-derivative quadratic truncation error bounds (`abs_sub_quadTaylorApprox_le`, `integral_abs_sub_quadTaylorApprox_gradient_hessian_le`), and Euclidean mixture mean/variance identities |
| `Papers/arxiv-2408.06615/HilbertTaylorMoments.lean` | Sections 2.1, 3 | Infinite-dimensional separable Hilbert-space (`hilbertGaussian`) quadratic Taylor moments (`integral_quadTaylorApprox_hilbertGaussian`, `variance_quadTaylorApprox_hilbertGaussian`), covariance-preconditioned operator trace formulations, global third-derivative quadratic truncation bound (`integral_abs_sub_quadTaylorApprox_hilbertGaussian_le`), and Hilbert-space mixture mean/variance identities |
| `Papers/arxiv-2408.06615/EmpiricalCVaR.lean` | Sections 2, 3.1.1, 3.1.2 | Empirical Rockafellar–Uryasev attainment and expected-shortfall equivalences for single-Gaussian (`saaCVaR_eq_expectedShortfall`) and mixture (`mixtureSaaCVaR_eq_expectedShortfall`) quadratic SAA CVaR estimators, literal sample-mean collapse (`saaCVaRLiteral_eq_mean`) and counterexample (`exists_counterexample_literal_saaCVaR`), and Section 2 CVaR boundary identities at $\alpha = 0$ (`rvExpectedShortfall_zero_eq_integral`) and $\alpha \to 1^-$ (`tendsto_rvExpectedShortfall_nhdsLT_one_essSup`, `tendsto_rvExpectedShortfall_nhdsLT_one_eLpNorm`, `exists_counterexample_cvar_one_ne_eLpNorm`) |
| `Papers/arxiv-2408.06615/LowRankSampling.lean` | Section 3.1, Appendix A | Gaussian excess-loss / call payoff formula (`callPriceMeasure_gaussianReal`), exact linear & mixture-linear CVaR closed forms on both separable Hilbert and Euclidean spaces (`rvExpectedShortfall_linearTaylorApprox_hilbertGaussian`, `mixtureTaylorCVaR_linearTaylorApprox_hilbertGaussian_eq_closedForm`, `mixtureTaylorCVaR_linearTaylorApprox_eq_closedForm`), generalized Hessian eigenpairs, and low-rank quadratic distributional equivalence (`map_lowRankQuadTaylorApprox_multivariateGaussian_eq`) |
| `Papers/arxiv-2408.06615/DirectionDecomposition.lean` | Sections 4.2, 4.3 | Equivalence of white-noise $(\varphi)$ and physical $(\psi)$ mixture decompositions, KLE specialization, positive definiteness, determinant & Sherman–Morrison inverse formulas (`inv_dirDecompCovPsi`), trace reduction, Rayleigh quotient optimality (`trace_dirDecompCovPsi_eigenvector_le`), and infinite-dimensional trace-class Hilbert Gaussian operators |
| `Papers/arxiv-2408.06615/MultivariateMixtureTV.lean` | Section 5.1 | Dimension-independent single-direction TV identity (`probTvDist_dirDecompMixturePhi_eq`, Proposition 5.2), recursive component replacement bounds (`probTvDist_replaceMixtureComponent`, `probTvDist_finiteMixtureMeasure_le`, Lemmas 5.3–5.4), and multi-direction KLE tensor-product TV bound (`probTvDist_kleTensorMixture_le`, Proposition 5.5 repaired) |
| `Papers/arxiv-2408.06615/UnivariateConvergence.lean` | Section 5.1, Appendix B | Midpoint Riemann-sum & moving-window density-ratio limits (`tendsto_unifGridMixturePDFReal_div_of_abs_lt`, `tendsto_unifGridMixturePDFReal_div_of_lt_abs`), uniform eventual ratio bound (`eventually_unifGridMixturePDFReal_div_le`, Lemma B.1), and constructive 1D Gaussian mixture convergence in total variation (`exists_unifGridMixture_probTvDist_le`, `exists_univariate_gaussianMixture_probTvDist_le`, Proposition 5.1) |
| `Papers/arxiv-2408.06615/RiskErrorBounds.lean` | Section 5.2 | Law–Stuart–Zygalakis $L^2$–TV moment inequality, mixture Taylor expectation error bound (`abs_integral_sub_mixtureTaylorMean_le`, Proposition 5.6) with Hilbert & Euclidean specializations, dominant-mode trace reduction (`quadMixtureTaylor_error_bound_reduction_ge`), Rockafellar–Uryasev attainment (`isLeast_range_mixtureTaylorCVaRObj`), mixture Taylor CVaR error bound (`abs_rvExpectedShortfall_sub_mixtureTaylorCVaR_le`, Proposition 5.7) with Hilbert & Euclidean specializations, and non-degenerate $\mathbb{R}^2$ witness (`nonvacuity_twoDim_quadMixtureTaylor_bounds`) |
| `Papers/arxiv-2408.06615/MixtureTaylorPipeline.lean` | Sections 2–5, Appendices A–B | End-to-end Hilbert-space directional TV identity (`probTvDist_hilbertDirDecomp_of_apply_eq`, `probTvDist_hilbertDirDecomp_eigenvector_eq`), constructive Euclidean and Hilbert-space directional TV convergence, and directional pre-asymptotic quadratic mixture Taylor expectation, trace-reduction, and CVaR bounds on both Euclidean and separable Hilbert spaces |
| `Papers/arxiv-2408.06615.lean` | Umbrella | Public umbrella re-exporting all submodules |
