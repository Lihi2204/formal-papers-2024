# Information Theory in a Darwinian Evolution Population Dynamics Model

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
  - Counterexample: `oneTrait_cond_missing_deriv_counterexample` (at $b_0 = c_0 = \kappa = w = 1$,
    $u = 0$, $\theta = 0$).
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
    at $x = 1$, $\theta = 1$ maximizes $\ln G(1, \theta) = \ln \theta - \theta$ rather than
    minimizing it).
  - Sharp repaired equivalences: `isMaxOn_iff_isMaxOn_log` and
    `deriv_log_eq_zero_iff_isMaxOn_of_concaveOn`.

### 7. Proposition 3.7 & Corollary 3.8 (`Paper1_edited.tex:587–646` vs. `806–887`): Row vs. Column Normalization, Rank-1 Sufficiency, and Zero-Discriminant Uniqueness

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
     Corollary 3.8), `nontrivial_fixedPoint_trichotomy_zero` and `twoTrait_trichotomy_zero` prove
     **uniqueness** of the fixed point (assuming a nontrivial fixed point $s = (x, \Theta)$ with
     $x \neq 0$ and `multiTraitStep p s = s`, they conclude $\theta_i = -\tilde{\mu}_{ji}/\nu_j$
     and $x = x_*(\Theta)$) rather than unconditional existence. For general $n \ge 3$ with
     $\mathrm{rank}(\Sigma) > 1$, the remaining rows of $\Sigma g = 0$ need not vanish at the row-$j$
     center; in the rank-1 case (including $n = 2$ with $\sigma_{11} \neq 0$ and $\det \Sigma = 0$),
     `nontrivial_fixedPoint_of_rankOne_row` establishes the fixed-point equation
     `multiTraitStep p (multiTraitEquilX p Θ, Θ) = (multiTraitEquilX p Θ, Θ)` on the ellipsoid,
     noting that at $\xi_{nj} = 0$ (resp. $\xi_2 = 0$) the equilibrium density $x_*(\Theta_*)$ is
     strictly negative ($-\nu_j^{-2}(\sum_i \tilde{\mu}_{ji}^2 w_i^{-2})/c_{\mathbf{U}}(\Theta_*) < 0$).
- **Lean repair** (`Papers/arxiv_2403_05044/MultiTrait.lean`):
  Formalized using row-normalized ratios `rowRatio p j i = p.Σ j i / p.Σ j j` in
  `nontrivial_fixedPoint_ellipsoid`, `nontrivial_fixedPoint_trichotomy_neg`,
  `nontrivial_fixedPoint_trichotomy_zero`, `nontrivial_fixedPoint_trichotomy_pos`,
  `nontrivial_fixedPoint_of_rankOne_row`, and the two-trait specializations `twoTrait_trichotomy_neg`,
  `twoTrait_trichotomy_zero`, `twoTrait_trichotomy_pos`, and `twoTrait_row1_row2_ellipse_invariance`.

### 8. Section 3.2 Discussion (`Paper1_edited.tex:691–702`, Equation (3.16)): Maximizers of $f(u, v)$ vs. $f_*(u, v)$

- **Source statement**: After factoring
  $f(u, v) = c_0^{-1}\left(\ln(b_0) - \frac{u^2}{2w_1^2} - \frac{v^2}{2w_2^2}\right)e^{\kappa_1(u - u_1) + \kappa_2(v - u_2)}$
  (with $u_1, u_2$ in place of the repeated $u_i$ in the source display), the discussion states
  that for $\kappa_1, \kappa_2 > 0$, maximizing $f(u, v)$ amounts to maximizing
  $f_*(u, v) = \ln(b_0) - \frac{u^2}{2w_1^2} - \frac{v^2}{2w_2^2}$ (Equation (3.16)).
- **Note**: Although $c_0^{-1} e^{\kappa_1(u - u_1) + \kappa_2(v - u_2)} > 0$ is strictly
  increasing in each coordinate when $\kappa_1, \kappa_2 > 0$ (so $f$ and $f_*$ have identical sign),
  multiplying the downward paraboloid $f_*(u, v)$ by this positive non-constant exponential factor
  shifts critical points and shifts the unconstrained maximizer away from $(0, 0)$ whenever
  $\kappa_1, \kappa_2 > 0$ and $b_0 > 1$.
- **Lean counterexample & repair** (`Papers/arxiv_2403_05044/MultiTrait.lean`):
  - Counterexample: `discussion_fstar_maximizer_counterexample` (for $b_0 = e$, $c_0 = w_1 = w_2 = \kappa_1 = \kappa_2 = 1$,
    $u_1 = u_2 = 0$, $(0, 0)$ is the unique global maximizer of $f_*$, yet $f(1/2, 0) > f(0, 0)$).
  - Exact factorization & monotonicity lemmas: `twoTraitEquilDensity_eq_factorization`,
    `twoTraitExpFactor_pos`, `twoTraitExpFactor_strictMono_left`,
    `twoTraitExpFactor_strictMono_right`, `twoTraitParaboloid_le_zero_zero`, and
    `twoTraitParaboloid_lt_zero_zero_of_ne`.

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

- **`Papers/arxiv_2403_05044.lean`** (`Papers.arxiv_2403_05044`):
  Root umbrella exporting all modules of the formalization.
- **`Papers/arxiv_2403_05044/FisherReview.lean`**:
  Section 2 — regularity conditions $A_1, A_2, A_3$ (`RegularDensityFamily`),
  Definition 2.1 (Equation (2.1)) equivalence
  $\mathbb{E}_X[(g(X, \theta))^2] = -\mathbb{E}_X[h(X, \theta)]$, i.i.d. product sample Fisher
  information $I_n(\theta) = n\,I(\theta)$ via `InformationTheory.HasScoreAt.fisherInfo_pi`,
  Definition 2.2 unbiased/efficient estimators and Cramér–Rao bounds (Equations (2.3)–(2.4)),
  and Example 1 (rate-parametrized exponential distribution `expMeasure θ`, sample mean Cramér–Rao
  equality for $\theta^{-1}$, and counterexample at $\theta = 2, n = 1$ to the paper's
  rate-vs.-scale formula).
- **`Papers/arxiv_2403_05044/SingleTrait.lean`**:
  Section 3.1 & Appendices $A_1, A_2$ — 1-trait Darwinian dynamical system (Equation (3.1)),
  equilibrium characterization (Equations (3.2)–(3.3)), Theorem 3.1 (Equation (3.4)),
  Corollary 3.2 (Equation (3.5)), Proposition 3.3 discriminant trichotomy in
  $\xi_1 = \kappa^{-2} + 2w^2\ln b_0$, exponential special case $b(\theta) = c_u(\theta) = \theta$
  (Equation (3.6), Remark 3.4 on $\sigma$ stability) with equilibria $(0, 0)$ and $(e^{-1}, e)$,
  and Section 3.1 Discussion $\operatorname{Argmax}$ equivalence.
- **`Papers/arxiv_2403_05044/MultiTrait.lean`**:
  Section 3.2 & Appendices B, C — $n$-trait Darwinian dynamical system (Equations (3.7)–(3.8))
  under $H_1, H_2, H_3$, Remark 3.5 ($\Theta = \mathbf{U}$), Theorem 3.6 (Equation (3.9)) Fisher
  information matrix and positive definiteness, Proposition 3.7 (Equations (3.10)–(3.11))
  singular-$\Sigma$ row-wise discriminant trichotomy and ellipsoid localization, Corollary 3.8
  (Equations (3.12)–(3.15)) 2-trait ellipse geometry and row invariance, and Section 3.2
  Discussion equilibrium density factorization (Equation (3.16)).
- **`## Formalization Notes`**:
  Statement discrepancies and formalization notes for `arXiv:2403.05044v1`, with references to
  compiling Lean counterexamples and amended statements.
