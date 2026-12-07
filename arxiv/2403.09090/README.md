# Dissipative Gradient Descent Ascent Method (`arXiv:2403.09090v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tianqi Zheng, Nicolas Loizou, Pengcheng You, and Enrique Mallada,
*Dissipative Gradient Descent Ascent Method: A Control Theory Inspired Algorithm for Min-max
Optimization* (`arXiv:2403.09090v1`).

## Formalization Notes

Formalization notes for Tianqi Zheng, Nicolas Loizou, Pengcheng You, and Enrique Mallada,
*Dissipative Gradient Descent Ascent Method: A Control Theory Inspired Algorithm for Min-max
Optimization* (`arXiv:2403.09090v1`, compiled source `main.tex`).

### 1. Basepoint in Strong Convexity Definition (`def: strongly convex concave`, `main.tex:148-151`)

- **Compiled statement**: Definition 2 writes
  $f(w) \ge f(w') + \nabla f(w)^T (w - w') + \frac{\mu}{2} \|w - w'\|^2$,
  evaluating the gradient at $w$ rather than at $w'$.
- **Discrepancy & counterexample**: For $f(x) = x^2$ on $\mathbb{R}$ ($\mu = 2$, $2$-strongly
  convex), setting $w = 1$ and $w' = 0$ yields $1 \ge 0 + 2(1)(1 - 0) + \frac{2}{2}(1 - 0)^2 = 3$,
  which is false. Verified in `errata_def2_basepoint_counterexample`
  ([`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean)).
- **Formalization resolution**: `strongConvex_firstOrder_iff` and `strongConcave_firstOrder_iff`
  in [`Defs.lean`](Papers/arxiv_2403_09090/Defs.lean) use the standard first-order characterization with gradient at $w'$,
  $f(w) \ge f(w') + \langle \nabla f(w'), w - w' \rangle + \frac{\mu}{2}\|w - w'\|^2$.

### 2. Matrix Dimensions in Bilinear Assumption (`ass: Bilinear`, `main.tex:167-169`)

- **Compiled statement**: Assumption 2 writes $f(x, y) = x^T A y$ for $x \in \mathbb{R}^n$,
  $y \in \mathbb{R}^m$, and states $A \in \mathbb{R}^{m \times n}$ is full rank with $m \le n$.
- **Note**: For $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$, the bilinear form
  $x^T A y$ requires $A \in \mathbb{R}^{n \times m}$ with full column rank $\mathrm{rank}(A) = m \le n$
  (matching Eq. (12), `eq: Numerical Str`, in Section 5.2 and the block matrix $M = \begin{bmatrix} 0 & A \\ -A^T & 0 \end{bmatrix}$
  in Section 4.1 and Appendix B).
- **Formalization resolution**: `bilinObj` and `IsFullRankBilinear` in [`Defs.lean`](Papers/arxiv_2403_09090/Defs.lean)
  type `A : Matrix (Fin n) (Fin m) ℝ` with `0 < m`, `m ≤ n`, and `A.rank = m`.

### 3. Cross Term in Controlled 2D Energy Identity (`eq:V-controlled`, `main.tex:233-235`)

- **Compiled statement**: Eq. (3) writes
  $V(z_{k+1}) = (1 + \eta^2) V(z_k) + 2 u_k^T z_k + \|u_k\|^2$
  for $z_{k+1} = (I - \eta M) z_k + u_k$ with $M = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$.
- **Discrepancy & counterexample**: Expanding $\|(I - \eta M) z_k + u_k\|^2$ produces the
  additional cross term $-2\eta u_k^T M z_k$. At $\eta = 1$, $z_k = (1, 0)$, and $u_k = (0, 1)$,
  $V(z_{k+1}) = 5 \ne 3 = (1 + \eta^2) V(z_k) + 2 u_k^T z_k + \|u_k\|^2$. Verified in
  `errata_eq6_controlled_energy_counterexample`
  ([`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean)).
- **Formalization resolution**: `controlledSimpleGda_energy` in [`Defs.lean`](Papers/arxiv_2403_09090/Defs.lean) proves
  the exact identity including $-2\eta \langle u_k, M z_k \rangle$.

### 4. Augmented Surrogate Regularization Weight Under Vanilla GDA (`eq:augmented saddle flow`, `main.tex:317-320, 351`)

- **Compiled statement**: Section 3.3 states that the DGDA update (`eq: Dissipative`, with step size
  $\eta$ and damping weight $\rho$) corresponds to applying a vanilla GDA update (`eq: GD`, step
  size $\eta$) to the augmented surrogate
  $f(x, y, \hat{x}, \hat{y}) := f(x, y) + \frac{\rho}{2}\|x - \hat{x}\|^2 - \frac{\rho}{2}\|y - \hat{y}\|^2$.
- **Discrepancy & counterexample**: Differentiating $f(x, y, \hat{x}, \hat{y})$ gives regularization
  gradients $\rho(x - \hat{x})$ and $\rho(\hat{x} - x)$, so a vanilla GDA step with step size
  $\eta$ produces damping terms $\eta\rho(x - \hat{x})$ rather than $\rho(x - \hat{x})$ whenever
  $\eta \ne 1$ and $\rho \ne 0$; recovering DGDA requires regularization weight $\frac{\rho}{2\eta}$
  (i.e., `augmentedSaddle f (ρ / η)`). For $f(x, y) = xy$ on $\mathbb{R}$ at $\eta = 2$,
  $\rho = 1/2$, and $(x, \hat{x}, y, \hat{y}) = (1, 0, 0, 0)$, vanilla GDA on `augmentedSaddle f ρ`
  gives $(0, 1, 2, 0) \ne (1/2, 1/2, 2, 0) = \mathrm{DGDA}(1, 0, 0, 0)$. Verified in
  `errata_augmented_saddle_weight_counterexample`
  ([`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean)).
- **Formalization resolution**: `hasFDerivAt_augmentedSaddle_left`,
  `hasFDerivAt_augmentedSaddle_right`, and `dgdaStep_eq_gdaStep_augmentedSaddle` in
  [`Defs.lean`](Papers/arxiv_2403_09090/Defs.lean) establish the partial Fréchet gradients of `augmentedSaddle f (ρ / η)`
  on `WithLp 2` product spaces and prove exact step equivalence with `dgdaStep gradX gradY η ρ` for
  all $\eta \ne 0$.

### 5. Proximal Point Lagrangian Regularization Weight (`eq:Proximal Point Lagrangian`, `main.tex:338-350, 702-714`)

- **Compiled statement**: Section 3.3 and Appendix A write
  $\mathrm{prox}_\eta(x_k, y_k) := \arg\min_x \max_y f(x, y) + \frac{\eta}{2}\|x - x_k\|^2 - \frac{\eta}{2}\|y - y_k\|^2$
  and claim its optimality conditions yield the implicit Proximal Point update (`eq: PPM`)
  $x_{k+1} = x_k - \eta \nabla_x f(x_{k+1}, y_{k+1})$,
  $y_{k+1} = y_k + \eta \nabla_y f(x_{k+1}, y_{k+1})$.
- **Discrepancy & counterexample**: First-order stationarity of the displayed Lagrangian gives
  $\nabla_x f(x_{k+1}, y_{k+1}) + \eta(x_{k+1} - x_k) = 0$, i.e., step size $1/\eta$ rather than
  $\eta$; recovering (`eq: PPM`) requires regularization weight $\frac{1}{2\eta}$. For
  $f(x, y) = xy$ on $\mathbb{R}$ at $\eta = 2$ and $(x_k, y_k) = (1, 0)$, (`eq: PPM`) gives
  $(1/5, 2/5)$, whereas the displayed $\frac{\eta}{2}$ objective has unique saddle point
  $(4/5, 2/5) \ne (1/5, 2/5)$ (`errata_ppm_lagrangian_scaling_counterexample` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean)).
- **Formalization resolution**: `IsProximalPointStep` in [`Defs.lean`](Papers/arxiv_2403_09090/Defs.lean) formalizes the
  standard implicit update (`eq: PPM`) directly.

### 6. Damping Range, Non-Unique Saddle Points, and Jordan Corner in Theorem 2 (`thm: Bilinear linear convergence`, `main.tex:417-451`, Appendix B `main.tex:733-840`)

- **Compiled statement**: Theorem 2 assumes $\rho > 0$ and $0 < \eta \le \frac{2\rho}{\sigma_{\max}(A)}$
  for rectangular $A$ ($m \le n$) and claims $V_k \le \mathcal{O}(r^k) V_0$ for
  $r = 1 - 2\rho + 2\rho^2 + (1 - \rho)\sqrt{4\rho^2 - \eta^2 \sigma_{\min}^2(A)}$.
- **Discrepancies & counterexamples**:
  1. **Upper bound $\rho < 1$**: For $\rho \ge 1$, the modes in $\ker(A^T)$ (with multiplier
     $1 - 2\rho$) and the singular modes fail to contract. At $\rho = 1, \eta = 1$ on $1 \times 1$
     $A = [1]$, the trajectory from $(1, 0, 0, 0)$ is periodic of period $12$ with
     $V_k \in \{1, 2\}$ for all $k \ge 0$ (`errata_thm1_rho_ge_one_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean)).
  2. **Non-uniqueness of saddle points when $m < n$**: When $m < n$, the saddle-point set is the
     $(n - m)$-dimensional subspace $\ker(A^T) \times \{0\}$, and DGDA converges specifically to
     $(x^*_{\mathrm{lim}}, 0)$ where $x^*_{\mathrm{lim}} = \frac{1}{2} P_{\ker A^T}(x_0 + \hat{x}_0)$
     (`bilinLimSaddleX` and `bilinLimSaddleX_unique` in [`Bilinear.lean`](Papers/arxiv_2403_09090/Bilinear.lean)). On
     $A = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$ ($n = 2, m = 1$), $(0, 0)$ is a saddle point, yet
     starting from $x_0 = \hat{x}_0 = e_2 \in \ker(A^T)$ and $y_0 = \hat{y}_0 = 0$ leaves the
     iterates fixed at distance $V_k(0, 0) = 2$ from $(0, 0)$ for all $k \ge 0$
     (`errata_thm1_nonsquare_saddle_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean)).
  3. **Defective Jordan block at $\eta = 2\rho / \sigma_{\max}(A)$ when $\kappa = 1$**: At
     $\rho = 1/2, \eta = 1$ on $1 \times 1$ $A = [1]$ ($\sigma_{\min} = \sigma_{\max} = 1$,
     $r = 1/2$), the block matrix has a defective $2 \times 2$ Jordan block and
     $V_k = (k^2 + k + 1)(1/2)^k V_0$, so no constant $\beta > 0$ independent of $k$ satisfies
     $V_k \le \beta (1/2)^k V_0$ (`errata_thm1_boundary_jordan_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean)).
- **Formalization resolution**: `dgdaIter_bilin_poly_rate` proves $V_k \le \beta (k + 1)^2 r^k V_0$
  for all $\rho \in (0, 1)$ and $0 < \eta \le 2\rho / \|A\|$ using canonical `Matrix.minSingularValue`
  and spectral norm $\|A\|$; `dgdaIter_bilin_strict_rate` proves pure geometric decay
  $V_k \le \beta r^k V_0$ whenever $\eta < 2\rho / \|A\|$ or $A.\mathrm{minSingularValue} < \|A\|$;
  and `dgdaIter_bilin_optimal_rate` proves pure geometric decay
  $V_k \le \beta (1 - \frac{1}{4\kappa})^k V_0$ at $\rho = 1/2, \eta = 1/\|A\|$ for all
  $\kappa \ge 1$ (since $1/2 < 3/4$ absorbs $(k + 1)^2$ at $\kappa = 1$).

### 7. Eigenvalue Modulus Formula in Remark 2 (`main.tex:846-851`)

- **Compiled statement**: Remark 2 writes $|\mu_j|^2 = 1 \pm \frac{1}{2}\eta^2 \sigma_j^2$ when
  $\rho = 0$ and $\eta > 0$.
- **Discrepancy & counterexample**: When $\rho = 0$, the eigenvalues of the $2 \times 2$ block are
  $\mu_j = 1 \pm i\eta\sigma_j$, so $|\mu_j|^2 = 1 + \eta^2 \sigma_j^2$ identically (for instance,
  at $\eta = \sigma_j = 1$, $|\mu_j|^2 = 2 \notin \{3/2, 1/2\}$; verified in
  `errata_remark2_eigenvalue_counterexample` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean)).
- **Formalization resolution**: `gdaIter_bilin_divergence_exact` in [`Bilinear.lean`](Papers/arxiv_2403_09090/Bilinear.lean)
  proves the exact growth identity $\|z_k\|^2 = (1 + \eta^2 \sigma^2)^k \|z_0\|^2$.

### 8. Leading Prefactor and Appendix C IQC / LMI Certificate in Theorem 3 (`thm: Strongly monotone linear convergence`, `main.tex:491-563`, Appendix C `main.tex:933-1003`)

- **Compiled statement**: Eq. (11) (`eq: Str Mon linear rate`) writes
  $V_k \le (1 - \kappa^{-1} + \mathcal{O}(\kappa^{-2}))^k V_0$ without a leading constant
  $\beta > 1$, and Appendix C asserts that any saddle operator $F(z) = (\nabla_x f, -\nabla_y f)$
  satisfying Assumption 1 (`ass: Str`) satisfies the quadratic supply inequality
  $2\mu L \|z\|^2 + 2(-\mu + L)\langle z, w\rangle + 2\|w\|^2 \le 0$ for $w = F(z)$ (assuming
  $z^* = 0$) and that $P = (L + \mu)^2 I$ with $\alpha^2 = \mathrm{dgdaScscRate}(\mu, L)$ makes the
  resulting $3 \times 3$ LMI (`eq: Dis LMI`) negative semidefinite.
- **Discrepancies & counterexamples**:
  1. **Single-step energy growth requiring a prefactor $\beta > 1$**: On the scalar quadratic
     saddle problem $f(x, y) = \frac{3}{2} x^2 - \frac{3}{2} y^2 + 12 x y$ (which satisfies
     Assumption 1 with $\mu = 3$, $L = 15$, and unique saddle point $(0, 0)$), one step of DGDA
     with $\rho = 1/2$ and $\eta = 1/(L + \mu) = 1/18$ from $(x_0, \hat{x}_0, y_0, \hat{y}_0) = (1, 1, 0, 0)$
     gives $V_0 = 2$ and $V_1 = \frac{77}{36} > 2 = V_0$, so $V_1 \le r V_0$ fails for every
     $r \le 1$ without a multiplicative constant $\beta > 1$
     (`errata_thm2_no_prefactor_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean)).
  2. **Sector IQC failure on non-gradient saddle operators**: Lessard–Recht–Packard (2016, Lemma 6)
     and Hu–Lessard (2017, Eq. (7)) establish co-coercivity
     $2\mu L \|z\|^2 - 2(L + \mu)\langle z, w\rangle + 2\|w\|^2 \le 0$ for gradients of
     $\mu$-strongly convex $L$-smooth functions, whereas saddle operators under Assumption 1 have a
     skew-symmetric component and satisfy neither the paper's $(-\mu + L)$ quadratic form nor the
     convex-gradient $-(L + \mu)$ form: on $f(x, y) = \frac{3}{2}x^2 - \frac{3}{2}y^2 + 12xy$
     ($\mu = 3, L = 15$) at $z = (1, 0)$, $w = F(z) = (3, -12)$, those forms evaluate to
     $468 > 0$ and $288 > 0$, respectively (`errata_appendixC_iqc_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean)).
  3. **Indefiniteness of the displayed $3 \times 3$ LMI with $(-\mu + L)I$**: With the paper's
     displayed matrix $X$ (having $(1, 3)$ entry $-\mu + L$), $P = (L + \mu)^2 I$, $\rho = 1/2$,
     $\eta = 1/(L + \mu)$, and $\alpha^2 = \mathrm{dgdaScscRate}(\mu, L)$, the matrix in Eq. (18)
     (`eq: Dis LMI`) is indefinite rather than negative semidefinite: at $\mu = 1, L = 3$
     ($\alpha^2 = 7/8$) and $v = (1, 1, -4)^T$, $v^T (-M_{\mathrm{LMI}}) v = -30 < 0$
     (`errata_appendixC_lmi_counterexample` in
     [`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean)).
- **Formalization resolution**: `dgdaIter_scsc_linear_rate` in
  [`StronglyMonotone.lean`](Papers/arxiv_2403_09090/StronglyMonotone.lean) establishes the true geometric convergence bound
  $V_k \le 30 \, \alpha^2(\mu, L)^k V_0$ directly from $\mu$-strong monotonicity and
  $L$-Lipschitzness on arbitrary real Hilbert spaces via a coupled two-step Popov Lyapunov
  functional, `dgdaScscRate_asymptotic_le` verifies
  $\alpha^2(\mu, L) \le 1 - \kappa^{-1} + 4\kappa^{-2}$, and `dissipativity_lmi_step` /
  `dissipativity_lmi_linear_rate` in [`DissipativityLMI.lean`](Papers/arxiv_2403_09090/DissipativityLMI.lean) formalize
  Theorem 5 (`thm: Dissipative`, Hu–Lessard 2017, Theorem 2) verbatim.

## Source & Attribution

- **Title**: *Dissipative Gradient Descent Ascent Method: A Control Theory Inspired Algorithm for Min-max Optimization*
- **Author(s)**: Tianqi Zheng, Nicolas Loizou, Pengcheng You, Enrique Mallada
- **Copyright**: Copyright © 2024 Tianqi Zheng, Nicolas Loizou, Pengcheng You, Enrique Mallada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09090v1 (`arXiv:2403.09090v1`, submitted 2024-03-14); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theoretical definition, assumption, lemma, theorem, corollary, and analytical remark in
`main.tex` (Sections 2–4 and Appendices A–D) is formalized and
proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
alongside the strongly convex–strongly concave quadratic min-max problem of Section 5.2
(`scscQuadObj`). Empirical plots in Section 5 (`fig:bilinear2d`, `fig:distance_bilinear`, `fig:2d`,
`fig:str`) are numerical simulation illustrations rather than mathematical claims and lie outside
the formal theorem scope. Statement discrepancies and their compiling counterexamples are recorded
in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2403_09090.lean`](Papers/arxiv_2403_09090/) | Public root module re-exporting all formalization modules |
| [`Defs.lean`](Papers/arxiv_2403_09090/Defs.lean) | Definitions 1–3 (`IsSaddlePoint`, `isSaddlePoint_iff_isSaddlePointOn`, `strongConvex_firstOrder_iff`, `IsLipschitzOp`, `isLipschitzOp_iff_lipschitzWith`), Assumptions 1–2 (`IsStronglyConvexConcaveSmooth`, `IsFullRankBilinear`), algorithms (`gdaStep`, `dgdaStep`, `egStep`, `ogdaStep`, `IsProximalPointStep`, `smoothedGdaStep`), 2D motivating bilinear system (`controlledSimpleGda_energy`, `dissipationFilter_energy`, `dissipationFilter_energy_contract`), augmented surrogate (`augmentedSaddle`, `hasFDerivAt_augmentedSaddle_left`, `hasFDerivAt_augmentedSaddle_right`, `dgdaStep_eq_gdaStep_augmentedSaddle`), and Lemma 1 (`isSaddlePoint_augmentedSaddle_iff`, `not_strongConvexOn_augmentedSaddle`, `not_strongConcaveOn_augmentedSaddle`) |
| [`BilinearBlock.lean`](Papers/arxiv_2403_09090/BilinearBlock.lean) | Bilinear gradients, Gram positive definiteness (`bilinGramPosDef`), singular value bounds via `Matrix.minSingularValue` and spectral norm `‖A‖` (`bilin_minSingularValue_pos`, `bilin_opNorm_pos`, `one_le_bilinCondNum`), rate comparison (`dgdaBilinRate_half_le_opt`), and `2 × 2` complex / `4 × 4` real block spectral decay (`dgdaBlockSeq_diag_bound`, `dgdaBlockSeq_jordan_bound`, `realBlockSeq_poly_bound`, `realBlockSeq_diag_geom_bound`) |
| [`Bilinear.lean`](Papers/arxiv_2403_09090/Bilinear.lean) | Linear system recurrence (`dgdaIter_bilin_sub_saddle`), canonical projected saddle point in $\ker(A^T)$ (`bilinLimSaddleX`, `bilinLimSaddleX_unique`), Theorem 2 (`dgdaIter_bilin_poly_rate`, `dgdaIter_bilin_strict_rate`, `dgdaIter_bilin_optimal_rate`, `dgdaIter_bilin_square_optimal_rate`), Remark 1 (`dgdaBilin_remark1_eigenvalue_bound`), Remark 2 (`gdaIter_bilin_divergence_exact`), and 2D witnesses (`bilin_twoDim_witness`, `bilin_twoDim_dgda_witness`) |
| [`StronglyMonotone.lean`](Papers/arxiv_2403_09090/StronglyMonotone.lean) | Strong monotonicity of the saddle operator (`saddleOp_stronglyMonotone`, `isStronglyMonotoneOperatorOn_saddleOperator`), Theorem 3 (`dgdaIter_scsc_linear_rate`, `dgdaScscRate_mem_Ico`, `dgdaScscRate_asymptotic_le`), and Corollary 4 (`dgdaScscRate_le_eg_rate`) |
| [`DissipativityLMI.lean`](Papers/arxiv_2403_09090/DissipativityLMI.lean) | Section 5.2 quadratic problem and intended-domain witnesses (`scscQuadObj`, `isStronglyConvexConcaveSmooth_scscQuadObj`, `scscQuadObj_twoDim_witness`, `scscQuadObj_twoDim_dgda_witness`), and Appendix C Theorem 5 (`quadStorage`, `quadStorage_nonneg_of_posSemidef`, `dissipativityLmiMat`, `dissipativity_lmi_step`, `dissipativity_lmi_linear_rate`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2403_09090/ErrataCounterexamples.lean) | Compiling counterexamples for every statement discrepancy documented in `## Formalization Notes` |

## Main Formalized Results

- **Saddle-Point Invariance (Lemma 1)**: `isSaddlePoint_augmentedSaddle_iff` proves that for
  `ρ > 0`, $(x^*, y^*)$ is a saddle point of $f$ with $\hat{x}^* = x^*$ and $\hat{y}^* = y^*$ if
  and only if $((x^*, \hat{x}^*), (y^*, \hat{y}^*))$ is a saddle point of
  $f_{\mathrm{aug}}(x, \hat{x}, y, \hat{y}) = f(x, y) + \frac{\rho}{2}\|x - \hat{x}\|^2 - \frac{\rho}{2}\|y - \hat{y}\|^2$,
  while `not_strongConvexOn_augmentedSaddle` and `not_strongConcaveOn_augmentedSaddle` show
  $f_{\mathrm{aug}}$ is neither strongly convex in $(x, \hat{x})$ nor strongly concave in
  $(y, \hat{y})$ for bilinear $f(x, y) = xy$.
- **Linear Convergence of DGDA — Bilinear Case (Theorem 2)**:
  - `dgdaIter_bilin_poly_rate` establishes $V_k \le \beta (k + 1)^2 r(\rho, \eta, A.\mathrm{minSingularValue})^k V_0$
    with $r(\rho, \eta, A.\mathrm{minSingularValue}) < 1$ for every rectangular full-column-rank
    matrix $A \in \mathbb{R}^{n \times m}$ ($0 < m \le n$, $\mathrm{rank}(A) = m$), $\rho \in (0, 1)$,
    and $0 < \eta \le 2\rho / \|A\|$, converging to the canonical projected saddle
    point $(\frac{1}{2} P_{\ker A^T}(x_0 + \hat{x}_0), 0)$ (which equals $(0, 0)$ when $m = n$).
  - `dgdaIter_bilin_strict_rate` removes the $(k + 1)^2$ factor whenever either
    $\eta < 2\rho / \|A\|$ or $A.\mathrm{minSingularValue} < \|A\|$.
  - `dgdaIter_bilin_optimal_rate` and `dgdaIter_bilin_square_optimal_rate` prove pure
    geometric convergence $V_k \le \beta (1 - \frac{1}{4\kappa})^k V_0$ at $\rho = 1/2$ and
    $\eta = 1 / \|A\|$ for all $\kappa = \|A\|^2 / A.\mathrm{minSingularValue}^2 \ge 1$.
- **Linear Convergence of DGDA — Strongly Convex–Strongly Concave Case (Theorem 3, Corollary 4 & Theorem 5)**:
  - `dgdaIter_scsc_linear_rate` proves $V_k \le 30 \, \alpha^2(\mu, L)^k V_0$ on arbitrary real
    Hilbert spaces $(X, Y)$ for $\rho = 1/2$ and $\eta = 1 / (L + \mu)$, where
    $\alpha^2(\mu, L) = \frac{3L^2 + 2L\mu + 3\mu^2 + \sqrt{(L+\mu)^4 + 16L^2\mu^2}}{4(L+\mu)^2} < 1$,
    and `dgdaScscRate_asymptotic_le` verifies $\alpha^2(\mu, L) \le 1 - \kappa^{-1} + 4\kappa^{-2}$
    for $\kappa = L / \mu$.
  - `dgdaScscRate_le_eg_rate` proves $\alpha^2(\mu, L) \le 1 - \frac{1}{4\kappa}$ for all
    $\kappa \ge 2$.
  - `dissipativity_lmi_step` and `dissipativity_lmi_linear_rate` formalize Theorem 5 (Hu–Lessard
    2017, Theorem 2) for discrete-time linear systems under quadratic supply rates.
