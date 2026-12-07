# Information Theory in a Darwinian Evolution Population Dynamics Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eddy Kwessi, *Information Theory in a Darwinian Evolution Population
Dynamics Model* (`arXiv:2403.05044v1`), proved with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies and formalization refinements between the
compiled source preprint (`Paper1_edited.tex`, `arXiv:2403.05044v1`) and the verified Lean 4
statements in `Papers.arxiv_2403_05044`, together with their adjusted formulations and compiling
counterexamples.

### 1. Example 1 (`Paper1_edited.tex:405`): Rate vs. Scale Parametrization of the Exponential Law

- **Source statement**: For a random variable $X$ with rate density $f(x, \theta) = \theta e^{-\theta x}$
  ($\theta > 0$, $x > 0$) and sample mean $T = \frac{1}{n}\sum_{i=1}^n X_i$, Example 1 states
  $\mathbb{E}[X_i] = \theta$, $\mathbb{E}[T] = \theta$ (so $T$ is unbiased for $\theta$ with
  $\frac{d}{d\theta}\mathbb{E}[T] = 1$), and $\mathrm{Var}(T) = \frac{\theta^2}{n} = \frac{1}{I_n(\theta)}$.
- **Note**: For the rate-parametrized density $f(x, \theta) = \theta e^{-\theta x}$, the
  Fisher information is indeed $I(\theta) = \theta^{-2}$ and $I_n(\theta) = n\,\theta^{-2}$, but
  $\mathbb{E}[X_i] = \theta^{-1}$ and $\mathrm{Var}(X_i) = \theta^{-2}$. Hence
  $\mathbb{E}[T] = \theta^{-1}$ (so $T$ is unbiased for the scale parameter $\psi(\theta) = \theta^{-1}$,
  with $\psi'(\theta) = -\theta^{-2}$) and $\mathrm{Var}(T) = \frac{1}{n\,\theta^2}$, which equals
  $\frac{\theta^2}{n}$ only when $\theta = 1$.
- **Lean counterexample & repair** (`Papers/arxiv_2403_05044/FisherReview.lean`):
  - Counterexample at $\theta = 2 > 0$, $n = 1$: `example1_rate_vs_scale_counterexample` (and
    general characterization `example1_rate_vs_scale_ne_of_ne_one` for $\theta \neq 1$).
  - Sharp amended results: `example1_single_fisherInfo` ($I(\theta) = \theta^{-2}$),
    `example1_sample_fisherInfo` ($I_n(\theta) = n\,\theta^{-2}$), `example1_sampleMean_expectation`
    ($\mathbb{E}[T_n] = \theta^{-1}$), `example1_sampleMean_variance`
    ($\mathrm{Var}(T_n) = (n\,\theta^2)^{-1}$), and `example1_sampleMean_cramerRao_eq`
    ($(\psi'(\theta))^2 = \mathrm{Var}(T_n)\,I_n(\theta)$).

### 2. Equations (3.2) and (3.3) (`Paper1_edited.tex:421–427`): Omitted $b'(\theta)$ Factor

- **Source statement**: For $G(x, \theta, u) = b(\theta) e^{-c_u(\theta) x}$, the equilibrium
  system Equation (3.2) writes $\frac{1}{b(\theta)} = c_u'(\theta) x$, reducing to
  Equation (3.3): $\frac{\ln(b(\theta))}{c_u(\theta)} = \frac{1}{b(\theta) c_u'(\theta)}$.
- **Note**: Differentiating $\lambda(x, \theta) = \ln(b(\theta)) - c_u(\theta) x$ gives
  $g(x, \theta) = \frac{b'(\theta)}{b(\theta)} - c_u'(\theta) x$, so $g(x, \theta) = 0$ is
  equivalent to $\frac{b'(\theta)}{b(\theta)} = c_u'(\theta) x$ and
  $\frac{\ln(b(\theta))}{c_u(\theta)} = \frac{b'(\theta)}{b(\theta) c_u'(\theta)}$. The factor
  $b'(\theta)$ equals $1$ in the linear special case $b(\theta) = \theta$ (`Paper1_edited.tex:480`),
  but is not identically $1$ for the Gaussian birth function $b(\theta) = b_0 e^{-\theta^2/(2w^2)}$.
- **Lean counterexample & repair** (`Papers/arxiv_2403_05044/SingleTrait.lean`):
  - Counterexample: `oneTrait_cond_missing_deriv_counterexample` (at `paperExampleParams`,
    namely $w = 3, \kappa = 3, b_0 = 10, c_0 = 0.5, u = 1, \sigma = 5$, at the positive
    nontrivial fixed point $(x_{*+}, \theta_{*+})$ with $x_{*+} > 0$).
  - Sharp repaired equivalence & special-case verification: `oneTraitStep_eq_self_iff` and
    `expSpecial_cond_holds`.

### 3. Theorem 3.1 & Theorem 3.6 (`Paper1_edited.tex:429–434, 572–582, 728–737, 797–803`): Unnormalized vs. Normalized Density Expectation

- **Source statement**: Theorem 3.1 (Equation (3.4)) states
  $I(\theta) = \frac{1}{w^2} + \kappa^2 \Gamma_u(\theta)$ with $\Gamma_u(\theta) = \frac{b(\theta)}{c_u(\theta)}$,
  and Theorem 3.6 (Equation (3.9)) states
  $I_{ij}(\Theta) = \delta_{ij} w_i^{-2} + \kappa_i \kappa_j \Gamma_{\mathbf{U}}(\Theta)$.
- **Formalization note**: In Appendices $A_1$ and $B$, the author evaluates the second term using
  the unnormalized integral $\int_0^\infty x G(x, \theta)\,dx = \frac{b(\theta)}{c_u(\theta)^2}$
  while keeping the constant term $\frac{1}{w^2}$ unscaled. Under the normalized exponential
  probability measure `ProbabilityTheory.expMeasure (c_u θ)` with density $c_u(\theta) e^{-c_u(\theta) x}$,
  $\mathbb{E}[X] = c_u(\theta)^{-1}$, giving $-\mathbb{E}[h(X, \theta)] = \frac{1}{w^2} + \kappa^2$
  and true parametric Fisher information $\kappa^2$.
- **Lean formalization** (`Papers/arxiv_2403_05044/SingleTrait.lean`, `Papers/arxiv_2403_05044/MultiTrait.lean`):
  Both identities are formalized: `thm_fishOneSpecOneTrait` and `appendixB_integral_formula`
  establish the exact Appendix $A_1$/$B$ formulas, while `neg_integral_oneTraitHessG_expMeasure`,
  `toReal_fisherInfo_expMeasure_oneTraitComp`, `neg_integral_multiTraitHessG_expMeasure`, and
  `multiTraitFisherMatrix_eq_toReal_fisherInfo_expMeasure` establish the normalized probability
  expectations and Fisher information.

### 4. Appendix $A_2$ (`Paper1_edited.tex:740–757`): $b_0 / c_0$ Normalization in the Gaussian-Kernel Specialization

- **Source statement**: In Appendix $A_2$ (the proof of Corollary 3.2), the author assumes
  $\frac{b_0}{c_0} = \frac{1}{\kappa\sqrt{2\pi w \kappa}} e^{\kappa u - (w\kappa)^2 / 2}$ and
  writes $I(\theta) = \frac{1}{w^2} + \frac{1}{w\sqrt{2\pi}} e^{-(\theta - w^2\kappa)^2 / (2w^2)}$.
- **Note**: Substituting this ratio into the completed-square formula
  $I(\theta) = \frac{1}{w^2} + \kappa^2 \frac{b_0}{c_0} e^{(w\kappa)^2/2 - \kappa u} e^{-(\theta - w^2\kappa)^2 / (2w^2)}$
  produces prefactor $\kappa^2 \cdot (\kappa\sqrt{2\pi w \kappa})^{-1} = \kappa / \sqrt{2\pi w \kappa}$
  (which also requires $w\kappa > 0$), equaling $(w\sqrt{2\pi})^{-1}$ only when $w\kappa = 1$ and $w > 0$.
  For the Gaussian kernel prefactor to equal $(|w|\sqrt{2\pi})^{-1}$ across all $w \neq 0$ and
  $\kappa \neq 0$, the denominator in the $b_0/c_0$ hypothesis must be $|w|\kappa^2\sqrt{2\pi}$
  rather than $\kappa\sqrt{2\pi w \kappa}$. Meanwhile, Corollary 3.2 itself (existence and uniqueness
  of the global maximum $I_{\max}$ at $\theta_{\max} = w^2\kappa$, Equation (3.5)) holds
  unconditionally for all $b_0 > 0$, $c_0 > 0$, $w \neq 0$, and $\kappa \neq 0$ without any
  assumption on $b_0/c_0$.
- **Lean repair** (`Papers/arxiv_2403_05044/SingleTrait.lean`):
  - `oneTraitFisherInfo_gaussian_kernel` repairs the Appendix $A_2$ hypothesis to
    `p.b₀ / p.c₀ = (1 / (|p.w| * p.κ ^ 2 * Real.sqrt (2 * Real.pi))) * Real.exp (p.κ * p.u - (p.w * p.κ) ^ 2 / 2)`,
    yielding `1 / p.w ^ 2 + (1 / (|p.w| * Real.sqrt (2 * Real.pi))) * Real.exp (-(θ - p.w ^ 2 * p.κ) ^ 2 / (2 * p.w ^ 2))`.
  - Unconditional Corollary 3.2 results: `oneTraitFisherInfo_eq_gaussian`,
    `cor_fishOneSpecOneTrait_max`, and `cor_fishOneSpecOneTrait_eq_max_iff`.

### 5. Proposition 3.3 (`Paper1_edited.tex:451–458`): Missing Square on $\theta_{*\pm}^2$, Index Typo $\xi_0$, and $b_0 \neq 1$ Nontriviality Guard

- **Source statement**: Proposition 3.3 writes the equilibrium population coordinate as
  $x_{*\pm} = \frac{\ln(b_0) - \frac{\theta_{*\pm}}{2w^2}}{c_0 e^{-\kappa(\theta_{*\pm}-u)}}$
  and writes $\theta_{*\pm} = -\frac{1}{\kappa} \pm \sqrt{\xi_0}$.
- **Note**:
  1. From $G(x_*, \theta_*) = 1$, $\ln(b_0) - \frac{\theta_*^2}{2w^2} - c_u(\theta_*) x_* = 0$,
     so the numerator of $x_{*\pm}$ requires $\theta_{*\pm}^2$ (matching Equations (3.10) and
     (3.14) in `Paper1_edited.tex:595–599, 636–640`), and the radical is $\sqrt{\xi_1}$ where
     $\xi_1 = \frac{1}{\kappa^2} + 2w^2 \ln(b_0)$.
  2. In the $\xi_1 > 0$ branch, when $b_0 = 1$ we have $\ln(b_0) = 0$ and $\xi_1 = \kappa^{-2} > 0$,
     so one of the two roots $\theta_{*\pm} = -\kappa^{-1} \pm |\kappa|^{-1}$ equals $0$, causing
     its population coordinate $x_{*\pm} = 0$ to collapse to the extinction level rather than a
     nontrivial ($x \neq 0$) fixed point. Requiring $b_0 \neq 1$ is both necessary and sufficient
     for both roots to have $x_{*\pm} \neq 0$.
- **Lean counterexample & repair** (`Papers/arxiv_2403_05044/SingleTrait.lean`):
  - Counterexample: `prop33_missing_square_counterexample`.
  - Sharp repaired trichotomy: `prop_oneTraitFixedPoints_neg`, `prop_oneTraitFixedPoints_zero`, and
    `prop_oneTraitFixedPoints_pos` (which characterizes all solutions to $G(x, \theta) = 1 \wedge g(x, \theta) = 0$
    for $\xi_1 > 0$ and includes the sharp nontriviality guard `p.b₀ ≠ 1 → x_{*+} ≠ 0 ∧ x_{*-} ≠ 0`).

### 6. Section 3.1 Discussion (`Paper1_edited.tex:543`): $\operatorname{Argmin}$ vs. $\operatorname{Argmax}$ of $\ln G(x, \theta)$

- **Source statement**: Line 543 states
  $\operatorname{Argmax}_{\theta \in \Omega} G(x, \theta) = \operatorname{Argmin}_{\theta \in \Omega} \ln(G(x, \theta)) \supseteq \{(x, \theta) \in \mathcal{X} \times \Omega : g(x, \theta) = 0\}$.
- **Note**: Because $\ln$ is strictly increasing on $(0, \infty)$, maximizing $G(x, \theta) > 0$
  is equivalent to maximizing $\ln G(x, \theta)$ (equivalently minimizing $-\ln G(x, \theta)$), not
  minimizing $\ln G(x, \theta)$.
- **Lean counterexample & repair** (`Papers/arxiv_2403_05044/SingleTrait.lean`):
  - Counterexample: `discussion_argmin_log_counterexample` (for $G(x, \theta) = \theta e^{-\theta x}$
    at $x = 1$, proves $\theta = 1$ maximizes both $\theta e^{-\theta}$ and $\ln(\theta e^{-\theta})$
    on $(0, \infty)$ while failing to minimize $\ln(\theta e^{-\theta})$).
  - Sharp repaired equivalences: `isMaxOn_iff_isMaxOn_log` and
    `deriv_log_eq_zero_iff_isMaxOn_of_concaveOn`.

### 7. Proposition 3.7 & Corollary 3.8 (`Paper1_edited.tex:587–658` vs. `807–881`): Row vs. Column Normalization, Rank-1 Sufficiency, Non-Degeneracy $\nu \neq 0$, and Zero-Discriminant Equilibrium

- **Source statement**: Line 589 defines $\mu_{ij} = \frac{\sigma_{ij}}{\sigma_{ii}}$, whereas
  Appendix C (`Paper1_edited.tex:869–872`) divides the $j$-th row equation
  $\sum_{i=1}^n \sigma_{ji} g_i(x, \Theta) = 0$ by $\sigma_{jj} \neq 0$, yielding ratios
  $\tilde{\mu}_{ji} = \frac{\sigma_{ji}}{\sigma_{jj}}$ (and $\nu_j = \kappa_j + \sum_{i \neq j} \tilde{\mu}_{ji}\kappa_i$).
  Proposition 3.7 also states that when $\det(\Sigma) = 0$ and $\xi_{nj} \ge 0$, the system has a
  nontrivial solution $(x_*, \Theta_*)$ with unique $\Theta_* = (-1/\nu, -\mu_2/\nu, \dots, -\mu_n/\nu)$
  when $\xi_{nj} = 0$ (and Corollary 3.8 gives the analogous $n = 2$ statement at $\xi_2 = 0$).
- **Note**:
  1. For $n \ge 3$, $\det(\Sigma) = 0$ with $\sigma_{ii} \neq 0$ does not imply $\mathrm{rank}(\Sigma) = 1$:
     vanishing of row $j$ of $\Sigma g$ localizes any nontrivial fixed point $\Theta_*$ to the
     row-$j$ ellipsoid (Equation (3.11))—or to the center coordinate $\theta_i = -\tilde{\mu}_{ji}/\nu_j$
     when $\xi_{nj} = 0$—while full equilibrium $\Sigma g = 0$ requires all rows to vanish
     simultaneously (automatic when $\mathrm{rank}(\Sigma) = 1$, including $n = 2$ with
     $\sigma_{11}, \sigma_{22} \neq 0$ and $\det(\Sigma) = 0$).
  2. In the zero-discriminant branch ($\xi_{nj} = 0$ in Proposition 3.7 and $\xi_2 = 0$ in
     Corollary 3.8), `nontrivial_fixedPoint_trichotomy_zero` and `twoTrait_trichotomy_zero` establish
     uniqueness of any nontrivial fixed point, while `nontrivial_fixedPoint_zero_iff_of_rankOne` and
     `twoTrait_fixedPoint_zero_iff` combine this with `nontrivial_fixedPoint_of_rankOne_row` to prove
     full existence and uniqueness (`↔`) in the rank-1 and 2-trait cases. Moreover, at $\xi_{nj} = 0$
     (resp. $\xi_2 = 0$, or $\xi_1 = 0$ in Proposition 3.3), the unique equilibrium density satisfies
     $x_*(\Theta_*) < 0$ (hence $x_*(\Theta_*) \neq 0$), so it is a genuine fixed point in
     $\mathbb{R} \times \mathbb{R}^n$ rather than a positive population density.
  3. Both Proposition 3.7 and Corollary 3.8 also require the non-degeneracy hypothesis
     $\nu_j \neq 0$ (`rowNu p j ≠ 0`)—respectively $\nu \neq 0$ (`twoTraitNu p ≠ 0`)—to divide
     by $\nu_j$ / $\nu$ in $\xi_{nj}$ / $\xi_2$ and the ellipsoid center. This condition is omitted
     in `Paper1_edited.tex:588, 637` and can fail even when all $\kappa_i > 0$,
     $\sigma_{ii} \neq 0$, and $\det(\Sigma) = 0$ (e.g. $\kappa = (1, 1)$ and
     $\Sigma = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$), in which case the equilibrium locus
     degenerates into an unbounded line of fixed points (`twoTrait_nu_zero_counterexample`).
- **Lean repair** (`Papers/arxiv_2403_05044/MultiTrait.lean`, `Papers/arxiv_2403_05044/SingleTrait.lean`):
  Formalized using row-normalized ratios `rowRatio p j i = p.Σ j i / p.Σ j j` and explicit
  non-degeneracy `rowNu p j ≠ 0` / `twoTraitNu p ≠ 0` in
  `nontrivial_fixedPoint_ellipsoid`, `nontrivial_fixedPoint_trichotomy_neg`,
  `nontrivial_fixedPoint_trichotomy_zero`, `nontrivial_fixedPoint_trichotomy_pos`,
  `nontrivial_fixedPoint_of_rankOne_row`, `nontrivial_fixedPoint_zero_iff_of_rankOne`, and the
  two-trait specializations `twoTrait_trichotomy_neg`, `twoTrait_trichotomy_zero`,
  `twoTrait_fixedPoint_zero_iff`, `twoTrait_trichotomy_pos`,
  `twoTrait_row1_row2_ellipse_invariance`, and `twoTrait_nu_zero_counterexample` (with
  `oneTraitEquilX_neg_of_discriminant_zero` in `SingleTrait.lean`).

### 8. Section 3.2 Discussion (`Paper1_edited.tex:690–703`, Equation (3.16)): Constrained Maximizers of $f(u, v)$ vs. $f_*(u, v)$ on the Equilibrium Ellipse

- **Source statement**: For the constrained optimization problem $\max_{(u, v)} f(u, v)$ subject
  to $(u, v)$ lying on the Corollary 3.8 equilibrium ellipse (`Paper1_edited.tex:690`), after
  factoring
  $f(u, v) = c_0^{-1}\left(\ln(b_0) - \frac{u^2}{2w_1^2} - \frac{v^2}{2w_2^2}\right)e^{\kappa_1(u - u_1) + \kappa_2(v - u_2)}$
  (with $u_1, u_2$ in place of the repeated $u_i$ in the source display), the discussion states
  that for $\kappa_1, \kappa_2 > 0$, maximizing $f(u, v)$ amounts to maximizing
  $f_*(u, v) = \ln(b_0) - \frac{u^2}{2w_1^2} - \frac{v^2}{2w_2^2}$ (Equation (3.16)).
- **Note**: Although $c_0^{-1} e^{\kappa_1(u - u_1) + \kappa_2(v - u_2)} > 0$ is strictly
  increasing in each coordinate when $\kappa_1, \kappa_2 > 0$ (so $f$ and $f_*$ have identical sign),
  maximizing $f_*$ and maximizing $f$ on the equilibrium ellipse coincide only in special cases
  such as $(w_1^{-2}, \mu_2 w_2^{-2}) \propto (\kappa_1, \kappa_2)$ (where $f_*$ restricts on the
  ellipse to a positive affine function of $\kappa_1 u + \kappa_2 v$). Whenever
  $(w_1^{-2}, \mu_2 w_2^{-2}) \not\propto (\kappa_1, \kappa_2)$, the non-constant exponential
  factor shifts the constrained maximizer along the ellipse away from the constrained maximizer
  of $f_*$.
- **Lean counterexample & repair** (`Papers/arxiv_2403_05044/MultiTrait.lean`):
  - Counterexample: `discussion_fstar_maximizer_counterexample` (for $b_0 = e^{24/25}$, $c_0 = 1$,
    $w_1 = w_2 = 1$, $\kappa = (4, 1)$, $u = (0, 0)$, and
    $\Sigma = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, $(4/5, 4/5)$ is the unique
    constrained maximizer of $f_*$ on the valid Corollary 3.8 ellipse
    $(u + 1/5)^2 + (v + 1/5)^2 = 2$, yet $(6/5, 0)$ lies on the same ellipse and gives strictly
    larger equilibrium density $f(6/5, 0) > f(4/5, 4/5) > 0$).
  - Exact factorization & monotonicity lemmas: `twoTraitEquilDensity_eq_factorization`,
    `twoTraitExpFactor_pos`, `twoTraitExpFactor_strictMono_left`,
    `twoTraitExpFactor_strictMono_right`, `twoTraitParaboloid_le_zero_zero`, and
    `twoTraitParaboloid_lt_zero_zero_of_ne`.

### 9. Section 2, Equations (2.2)–(2.4) (`Paper1_edited.tex:383–404`): Multivariate Fisher Information Sign, Positive Definiteness, and Unbiased Cramér–Rao Bound

- **Source statement**: Equation (2.2) writes $I_{kl} = \mathbb{E}_X\left[\frac{\partial^2 \lambda(X, \Theta)}{\partial \theta_k \partial \theta_l}\right]$
  and describes $I(\Theta)$ as positive definite; Equation (2.4) states that for an unbiased
  estimator $T$ of $\Theta \in \mathbb{R}^n$, $\nabla_\Theta \mathbb{E}[T] = \mathbf{1}$ (a vector of
  ones in $\mathbb{R}^n$) and $\mathrm{Var}(T) = I_n(\Theta)^{-1}$.
- **Note**:
  1. Differentiating $\int G(x, \Theta)\,dx = 1$ twice gives
     $\mathbb{E}_X[g_k g_l] = -\mathbb{E}_X\left[\frac{\partial^2 \lambda(X, \Theta)}{\partial \theta_k \partial \theta_l}\right]$,
     so Equation (2.2) omits the minus sign present in Definition 2.1 (Equation (2.1)) and
     Appendix B (`Paper1_edited.tex:380, 796, 803`); without the minus sign the expectation is
     negative even for the 1D rate-exponential density at $\theta = 1$. Moreover, $I(\Theta)$ is
     positive semidefinite in general and positive definite if and only if the score operator $S$ is
     injective.
  2. For a locally unbiased vector estimator $\mathbb{E}_{P_\Theta}[T] = \Theta \in \mathbb{R}^n$,
     the Jacobian matrix of $\Theta \mapsto \mathbb{E}[T]$ is the identity matrix $I_n$ (rather than
     the vector $\mathbf{1}$, which corresponds to the gradient of a scalar estimator of $\sum_i \theta_i$
     in Equation (2.3)), and unbiasedness yields the Cramér–Rao Loewner inequality
     $w^T I_n(\Theta)^{-1} w \le \mathrm{Var}(w \cdot T)$ for all $w \in \mathbb{R}^n$, with equality
     holding if and only if $T$ is efficient ($w \cdot (T - \Theta) = S(I_n(\Theta)^{-1} w)$ a.e.).
- **Lean counterexamples & repairs** (`Papers/arxiv_2403_05044/FisherReview.lean`):
  - Counterexamples: `eq22_missing_minus_counterexample` and `eq24_unbiased_ne_efficient_counterexample`.
  - Sharp repaired multivariate theorems: `integral_mvScoreFun_mul_eq_neg_integral_mvHessianLogDensity`,
    `mvFisherMatrix_isSymm`, `mvFisherMatrix_posSemidef`, `mvFisherMatrix_posDef_iff_injective`,
    `fisherMatrix_mvSampleScoreOp`, `mv_cramerRao_scalar_bound`, `mv_cramerRao_scalar_bound_pi`,
    `mv_cramerRao_matrix_bound`, `mv_cramerRao_matrix_bound_pi`, `mv_cramerRao_unbiased_bound`,
    `mv_cramerRao_unbiased_bound_pi`, and `mv_isEfficient_iff_cramerRao_eq`.

### 10. Section 3.1 Special Case (`Paper1_edited.tex:491`): Singularity at $\theta = 0$

- **Source statement**: Line 491 lists $E_0 = (0, 0)$ alongside $E_1 = (e^{-1}, e)$ as an
  equilibrium of the exponential special-case system $x_{t+1} = x_t \theta_t e^{-\theta_t x_t}$,
  $\theta_{t+1} = \theta_t + \sigma^2(\theta_t^{-1} - x_t)$.
- **Note**: While $(0, 0)$ is a genuine singularity-free extinction fixed point in the Gaussian
  birth-rate model (`oneTraitStep_extinction_equilibrium`), in the special case $b(\theta) = c_u(\theta) = \theta$,
  the score function $g(x, \theta) = \theta^{-1} - x$ has a pole at $\theta = 0$, and for $\sigma \neq 0$
  the trait update $\theta + \sigma^2 \theta^{-1}$ diverges to $+\infty$ as $\theta \to 0^+$. Thus
  $x_{t+1} = 0$ holds at $(0, \theta)$ for $\theta > 0$, while $(0, 0)$ lies at the $\theta = 0$
  singularity.
- **Lean formalization** (`Papers/arxiv_2403_05044/SingleTrait.lean`):
  `oneTraitStep_extinction_equilibrium`, `expSpecialStep_equilibria`, and `expSpecialStep_pole_tendsto_atTop`.

## Source & Attribution

- **Title**: *Information Theory in a Darwinian Evolution Population Dynamics Model*
- **Author(s)**: Eddy Kwessi
- **Copyright**: Copyright © 2024 Eddy Kwessi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05044 (`arXiv:2403.05044v1`); arXiv q-bio.PE (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All mathematical definitions, theorems, propositions, corollaries, examples, remarks,
  and appendix proofs in `Paper1_edited.tex` (`arXiv:2403.05044v1`,
  Sections 2–3 and Appendices $A_1, A_2, B, C$) are formalized. Numerical trajectory plots and
  Monte Carlo simulation figures (Figures 1–8) are illustrative plots rather than theorem
  statements, while the paper's explicit parameter sets (`paperExampleParams` in Section 3.1 and
  `twoTrait_numerical_example_fixedPoint` in Section 3.2) are verified analytically.

## Module Map

- **`Papers/arxiv_2403_05044/FisherReview.lean`**:
  Section 2 — regularity conditions $A_1, A_2, A_3$ (`RegularDensityFamily`),
  Definition 2.1 (Equation (2.1)) equivalence
  $\mathbb{E}_X[(g(X, \theta))^2] = -\mathbb{E}_X[h(X, \theta)]$, i.i.d. product sample Fisher
  information $I_n(\theta) = n\,I(\theta)$ via `InformationTheory.HasScoreAt.fisherInfo_pi`,
  Definition 2.2 unbiased/efficient estimators and scalar Cramér–Rao bounds, multivariate matrix
  Fisher information and $m$-sample scaling (`mvScoreFun`, `mvHessianLogDensity`, `mvSampleScoreOp`,
  `fisherMatrix_mvSampleScoreOp`), scalar-estimator matrix quadratic form and vector Loewner
  Cramér–Rao bounds (Equations (2.2)–(2.4), `mv_cramerRao_scalar_bound`,
  `mv_cramerRao_matrix_bound`, `mv_cramerRao_unbiased_bound`, `mv_isEfficient_iff_cramerRao_eq`),
  Example 1 (rate-parametrized exponential distribution `expMeasure θ`, sample mean Cramér–Rao
  equality for $\theta^{-1}$), and counterexamples `eq22_missing_minus_counterexample`,
  `eq24_unbiased_ne_efficient_counterexample`, and `example1_rate_vs_scale_counterexample`.
- **`Papers/arxiv_2403_05044/SingleTrait.lean`**:
  Section 3.1 & Appendices $A_1, A_2$ — 1-trait Darwinian dynamical system (Equation (3.1)),
  equilibrium characterization and extinction fixed point $(0, 0)$ (`oneTraitStep_eq_self_iff`,
  `oneTraitStep_extinction_equilibrium`), Theorem 3.1 (Equation (3.4)), Corollary 3.2 (Equation (3.5)),
  Proposition 3.3 discriminant trichotomy in $\xi_1 = \kappa^{-2} + 2w^2\ln b_0$ (including
  `oneTraitEquilX_neg_of_discriminant_zero`), exponential special case $b(\theta) = c_u(\theta) = \theta$
  (Equation (3.6), Remark 3.4 on $\sigma$ stability) with equilibrium $(e^{-1}, e)$, $\theta = 0$
  pole divergence, and Jacobian/oscillatory instability threshold $|\sigma| > e\sqrt{2}$
  (`expSpecialStep_equilibria`, `expSpecialStep_pole_tendsto_atTop`,
  `expSpecialStep_hasFDerivAt_equil`, `expSpecialStep_instability_threshold`,
  `expSpecialStep_local_oscillation`), and Section 3.1 Discussion $\operatorname{Argmax}$ equivalence.
- **`Papers/arxiv_2403_05044/MultiTrait.lean`**:
  Section 3.2 & Appendices B, C — $n$-trait Darwinian dynamical system (Equations (3.7)–(3.8))
  under $H_1, H_2, H_3$, Remark 3.5 ($\Theta = \mathbf{U}$), Theorem 3.6 (Equation (3.9)) Fisher
  information matrix and positive definiteness, Proposition 3.7 (Equations (3.10)–(3.11))
  singular-$\Sigma$ row-wise discriminant trichotomy, ellipsoid localization, and rank-1
  zero-discriminant existence/uniqueness (`nontrivial_fixedPoint_zero_iff_of_rankOne`),
  Corollary 3.8 (Equations (3.12)–(3.15)) 2-trait zero-discriminant existence/uniqueness
  (`twoTrait_fixedPoint_zero_iff`), ellipse geometry, row invariance, and $\nu = 0$ sharpness
  (`twoTrait_nu_zero_counterexample`), and Section 3.2 Discussion equilibrium density factorization
  (Equation (3.16)) with constrained counterexample (`discussion_fstar_maximizer_counterexample`).
- **`## Formalization Notes`**:
  Statement discrepancies and formalization notes for `arXiv:2403.05044v1`, with references to
  compiling Lean counterexamples and amended statements.
