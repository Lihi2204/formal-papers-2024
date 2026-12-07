# Mirror and Preconditioned Gradient Descent in Wasserstein Space (`arXiv:2406.08938`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in:

> Clément Bonet, Théo Uscidda, Adam David, Pierre-Cyril Aubin-Frankowski, and Anna Korba,
> *Mirror and Preconditioned Gradient Descent in Wasserstein Space*, `arXiv:2406.08938` (2024).

## Scope

All declarations live in `namespace Papers.arxiv_2406_08938` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and
zero open-conjecture hypotheses.

The formalization covers all mathematical definitions, propositions, lemmas, remarks, examples,
closed-form Gaussian recursions, and application bounds across the main text (Sections 2–5) and
Appendices A–I of `arXiv:2406.08938`:

- **$L^2(\mu)$ Bregman geometry, relative convexity/smoothness, and Legendre duality**
  (`BregmanL2.lean`, `VariationalDuality.lean`): Gâteaux Bregman divergences, three-point identity
  and convex/composite three-point inequalities (`lemma:3pt_id`, `lemma:3pt_ineq`, `rk:3pt_ineq`),
  equivalent characterizations `(a1)–(a4)` and `(b1)–(b4)` (`background_l2.tex`), Fenchel–Legendre
  invertibility on reflexive Hilbert spaces (`lemma:fenchel_transform_invertible`), gradient-dual
  Bregman swap (`lemma:link_bregman_div_grad`), dual relative convexity/smoothness
  (`prop:relative_cvx_legendre`), gradient iterate limits (`lem:inversion_cv_iterees_gradient`),
  and supercoercivity of potential energies and zero-mean interaction energies.
- **Wasserstein subdifferentials, Gâteaux/Fréchet lifts, tangent gradient of $\mathcal{W}_2^2$, and Wasserstein Hessians**
  (`WassersteinCalculus.lean`, `WassersteinDistGrad.lean`, `WassersteinHessian.lean`, `EnergyHessians.lean`):
  Wasserstein sub- and super-differentials (`background_wasserstein.tex`), strong differentiability and pushforward
  gradient identity $\nabla \tilde{\mathcal{F}}_\mu(T) = \nabla_{\mathcal{W}_2}\mathcal{F}(T_\#\mu) \circ T$
  (`prop:strong_diff_w`, `prop:frechet_derivative`), Wasserstein tangent-space membership of `idLp` and
  convex extended-real gradients plus the tangent Wasserstein gradient $\mathrm{id} - T_{\nu_0}^\rho$
  of $\frac{1}{2}\mathcal{W}_2^2(\cdot, \rho)$ (`hasTangentWassersteinGradAt_half_dist_sq`),
  Wasserstein Hessian along continuity-equation and acceleration-free curves (`def:wass_hessian`,
  `hess:wass_hessian_acc_free`, `lemma:derivative_grad`, `prop:hessian`), explicit potential and interaction
  energy Hessians (`example:hessian_potential`, `example:hessian_interaction`), equivalent characterizations
  `(c1)–(c4)` of $\lambda$-convexity along curves (`def:lambda_convex`, `prop:equivalences_w_convex`,
  including the $x^4$ comparison), and curvewise relative convexity/smoothness
  (`def:rel_convexity_smoothness`, `prop:relative_convexity_wasserstein`).
- **Optimal Bregman transport, pushforward compatibility, canonical divergences, and Kalman–Wasserstein schemes**
  (`BregmanFormulas.lean`, `BregmanTransport.lean`, `KalmanWasserstein.lean`): optimal Bregman coupling
  $\mathcal{W}_\phi(\nu, \mu)$ (`eq:optimal_bregman`, `rk:related_work_bregman_ot`), Brenier characterization
  of forward and inverse optimal Bregman maps (`prop:ot_map`, `exists_unique_bregmanOptimalCoupling`),
  minimum-divergence assumption and three-point triangle inequality (`assumption:min`,
  `prop:pushforward_compatible`), invertibility of regularized interaction and entropy mirror gradients
  (`lem:grad_w_invertible`, `lem:grad_h_invertible`), closed-form $L^2(\mu)$ Bregman divergences,
  interaction mirror descent (`eq:md_interaction`, `eq:md_interaction_bis`), and lifted relative
  convexity/smoothness for potential and interaction energies (`lemma:d_v`, `prop:convexity_V`,
  `lemma:d_w`, `prop:convexity_W`), squared $\mathcal{W}_2$ distance divergence (`lemma:bregman_w2`),
  linear operator mirror descent (`eq:scheme_operators`), and Kalman–Wasserstein Bregman divergence,
  quadratic OT equivalence, Brenier maps, and fixed-preconditioner triangular inequality.
- **Convergence rates for Mirror Descent, Preconditioned Gradient Descent, and Proximal Gradient**
  (`ConvergenceRates.lean`, `ProximalGradient.lean`): Lu's telescoping rate lemma (`lemma:ineq_lu`),
  Wasserstein Mirror Descent first-order optimality (`eq:md_pushforward_compatible`, `eq:scheme_V`),
  descent lemma, and $O(1/k)$ / linear $(1 - \tau\alpha)^k$ convergence rates (`eq:md`,
  `prop:descent_mirror`, `prop:bound_md`), Preconditioned Wasserstein Gradient Descent gradient-norm
  descent, global convergence rates, and Fenchel dual sufficient conditions (`eq:pwgf`, `eq:pgd`,
  `prop:descent_pgd`, `prop:bound_pgd`, `prop:sufficient_conditions_pgd`), equivalence of the
  forward–backward and proximal-gradient schemes (`eq:forward_backward2`, `eq:prox_grad_scheme2`,
  `prop:equivalence_schemes`), composite Bregman proximal-gradient convergence (`prop:cv_prox_grad`),
  and preservation of Lebesgue absolute continuity along forward mirror steps via the inverse
  function theorem and Jacobian area inequality (`lemma:pushforward_ac`).
- **Gaussian closed-form schemes, relative smoothness of KL wrt negative entropy, and applications**
  (`GaussianEntropy.lean`, `GaussianSchemes.lean`, `Applications.lean`): multivariate Gaussian
  differential entropy and KL decomposition, Negative Entropy Mirror (NEM) closed-form covariance
  recursion (`eq:md_nem_bw`, `eq:nem`) and continuous-time pure-entropy flow, KL Mirror (KLM)
  mean/covariance updates and commuting matrix-quadratic solution, Preconditioned Forward–Backward
  (PFB) forward/backward Gaussian pushforwards and commuting closed form (`eq:closed_form_pfb`),
  relative smoothness of $\mathcal{F} = \mathcal{V} + \mathcal{H}$ with respect to $\mathcal{H}$
  along bounded-covariance Gaussian interpolants (`prop:relative_smoothness_f_to_H`), sum relative
  convexity, quartic ring and $\Sigma$-preconditioned ellipsoid interaction kernels ($K_4$, $K_2$,
  $K_4^\Sigma$, $K_2^\Sigma$), and open-simplex negative-entropy / softmax mirror map bijection.
- **Non-degenerate joint domain witnesses & source discrepancies** (`Witnesses.lean`, `Errata.lean`,
  `## Formalization Notes`): explicit 1D non-Dirac Gaussian witnesses verifying joint satisfiability of all
  hypotheses and conclusions for `prop:bound_md`, `prop:bound_pgd`, `prop:equivalence_schemes`,
  `prop:cv_prox_grad`, `lemma:pushforward_ac`, `prop:relative_smoothness_f_to_H`, and
  `hasAccFreeHessianAt_of_closedForm`, alongside machine-checked counterexamples on canonical
  carriers paired with sharp amended statements (Notes #1–#7 in `## Formalization Notes`, including the
  state-dependent Kalman–Wasserstein `assumption:min` counterexample).

Empirical particle/Gaussian benchmark scripts and plots in Section 5 / Appendix G are numerical
illustrations of the analytical schemes formalized above.

## Module Map

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2406.08938/BregmanL2.lean` | §2, App. B, App. I.1 | Gâteaux Bregman divergence, `lemma:3pt_id`, `(a1)–(a4)`, `(b1)–(b4)`, `lemma:3pt_ineq`, `rk:3pt_ineq` |
| `Papers/arxiv-2406.08938/VariationalDuality.lean` | §2, §4, App. E.1 | `lemma:fenchel_transform_invertible`, `lemma:link_bregman_div_grad`, `prop:relative_cvx_legendre`, `lem:inversion_cv_iterees_gradient`, supercoercivity |
| `Papers/arxiv-2406.08938/WassersteinCalculus.lean` | §2, App. C.1, C.3, App. H.1, H.10 | Wasserstein subdifferentials, `prop:strong_diff_w`, `prop:frechet_derivative` |
| `Papers/arxiv-2406.08938/WassersteinDistGrad.lean` | App. C.1, App. I.3 | `idLp_mem_wassersteinTangentSpace`, `gradient_convex_ereal_mem_wassersteinTangentSpace`, `hasTangentWassersteinGradAt_half_dist_sq` |
| `Papers/arxiv-2406.08938/WassersteinHessian.lean` | App. C.2, App. H.8–H.9 | `def:wass_hessian`, `hess:wass_hessian_acc_free`, `lemma:derivative_grad`, `prop:hessian`, `def:lambda_convex`, `prop:equivalences_w_convex`, `prop:relative_convexity_wasserstein` |
| `Papers/arxiv-2406.08938/EnergyHessians.lean` | App. C.2–C.3, App. E.2 | `example:hessian_potential`, `example:hessian_interaction` |
| `Papers/arxiv-2406.08938/BregmanFormulas.lean` | §2, App. D.3, App. E.2, App. I.3 | `lemma:d_v`, `prop:convexity_V`, `lemma:d_w`, `prop:convexity_W`, `eq:md_interaction`, `eq:md_interaction_bis`, `lemma:bregman_w2` |
| `Papers/arxiv-2406.08938/BregmanTransport.lean` | §3, App. D.1, App. H.2 | `eq:optimal_bregman`, `rk:related_work_bregman_ot`, `prop:ot_map`, `assumption:min`, `prop:pushforward_compatible`, `lem:grad_w_invertible`, `lem:grad_h_invertible` |
| `Papers/arxiv-2406.08938/KalmanWasserstein.lean` | App. D.4 | `eq:scheme_operators`, `covMatrix` positive definiteness, Kalman–Wasserstein Bregman divergence, OT/Brenier maps, fixed-$C$ triangle inequality |
| `Papers/arxiv-2406.08938/ConvergenceRates.lean` | §§3–4, App. H.3–H.7, App. I.2 | `lemma:ineq_lu`, `eq:scheme_V`, `prop:descent_mirror`, `prop:bound_md`, `prop:descent_pgd`, `prop:bound_pgd`, `prop:sufficient_conditions_pgd` |
| `Papers/arxiv-2406.08938/ProximalGradient.lean` | §3, App. F, App. H.11–H.13, App. I.1 | `eq:forward_backward2`, `eq:prox_grad_scheme2`, `prop:equivalence_schemes`, `prop:cv_prox_grad`, `lemma:pushforward_ac` |
| `Papers/arxiv-2406.08938/GaussianEntropy.lean` | §5, App. D.2–D.3 | Gaussian entropy & KL decomposition, NEM (`eq:nem`), pure-entropy decay, KLM updates |
| `Papers/arxiv-2406.08938/GaussianSchemes.lean` | §5, App. F, App. G.3, App. H.14 | PFB closed form (`eq:closed_form_pfb`), `prop:relative_smoothness_f_to_H` |
| `Papers/arxiv-2406.08938/Applications.lean` | §5, App. G.1–G.3, G.5 | Sum relative convexity, quartic/compact-support/$K^\Sigma$ interaction bounds, simplex softmax mirror map |
| `Papers/arxiv-2406.08938/Witnesses.lean` | §§2–5, App. C.2, F, G.3, H | Joint domain witnesses for `prop:bound_md`, `prop:bound_pgd`, `prop:equivalence_schemes`, `prop:cv_prox_grad`, `lemma:pushforward_ac`, `prop:relative_smoothness_f_to_H`, `prop:hessian` |
| `Papers/arxiv-2406.08938/Errata.lean` | See `## Formalization Notes` | Compiling counterexamples for verified source discrepancies (Notes #1–#7) |

## Formalization Notes

Machine-checked notes on minor mathematical discrepancies encountered while formalizing
Clément Bonet, Théo Uscidda, Adam David, Pierre-Cyril Aubin-Frankowski, and Anna Korba,
*Mirror and Preconditioned Gradient Descent in Wasserstein Space*, `arXiv:2406.08938`
(https://arxiv.org/abs/2406.08938), together with the corresponding counterexamples and sharp
amended statements proved under standard Lean axioms in `Papers/arxiv-2406.08938/`.

---

### 1. Extended-real vs. everywhere-finite convex Brenier potential (`appendix/mirror_descent.tex:26–36`, `prop:ot_map`)

- **Source location (`arXiv:2406.08938`)**: Appendix D.1, Proposition 15 (`prop:ot_map`, item 2,
  `appendix/mirror_descent.tex`, lines 31–32).
- **Statement in source**: For $\mu, \nu \in \mathcal{P}_{2,\mathrm{ac}}(\mathbb{R}^d)$ with
  $\nabla_{\mathcal{W}_2}\phi(\mu)$ invertible, item 2 states that there exists a real-valued
  convex function $v : \mathbb{R}^d \to \mathbb{R}$ such that
  $\bar{T}_{\phi_\nu}^{\nu,\mu} = \nabla_{\mathcal{W}_2}\phi(\mu)^{-1} \circ \nabla v$ holds
  $\nu$-almost everywhere and pushes $\nu$ forward to $\mu$ (and similarly item 1 states
  $u : \mathbb{R}^d \to \mathbb{R}$ on all of $\mathbb{R}^d$).
- **Note**: In Brenier's polar factorization theorem (Brenier, *Comm. Pure
  Appl. Math.* 44 (1991), 375–417), the optimal convex potential takes values in the extended
  reals $\overline{\mathbb{R}} = \mathbb{R} \cup \{+\infty\}$ (with effective domain containing
  the support of the source measure up to a null set). When $\nu \in \mathcal{P}_{2,\mathrm{ac}}(\mathbb{R})$
  has bounded support $[-1, 1]$ and $\mu = \mathcal{N}(0, 1) \in \mathcal{P}_{2,\mathrm{ac}}(\mathbb{R})$
  has unbounded support (with $\phi(\rho) = \frac{1}{2}\int x^2\,\mathrm{d}\rho$, so
  $\nabla_{\mathcal{W}_2}\phi(\mu) = \mathrm{id}$), any convex function $v : \mathbb{R} \to \mathbb{R}$
  finite on all of $\mathbb{R}$ has $\nu$-almost everywhere derivative bounded on $(-1, 1)$ by its
  finite secant slopes at $-2, -1$ and $1, 2$, so $v'_\#\nu$ has compact support and cannot equal
  $\mathcal{N}(0, 1)$.
- **Machine-checked counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2406_08938.prop_ot_map_finite_convex_counterexample` in
    `Papers/arxiv-2406.08938/Errata.lean`.
  - Amended statement: `Papers.arxiv_2406_08938.exists_unique_bregmanOptimalCoupling` in
    `Papers/arxiv-2406.08938/BregmanTransport.lean`, proving existence and uniqueness of the
    optimal coupling, optimal transport maps, mutual a.e. inverses, and minimum-divergence
    characterizations using extended-real lower semicontinuous convex potentials
    `u, v : E → EReal`.

---

### 2. Translation invariance vs. supercoercivity of uncentered interaction energies on $L^2(\mu)$ (`appendix/relative_convexity.tex:84–96`)

- **Source location (`arXiv:2406.08938`)**: Appendix E.1
  (`appendix/relative_convexity.tex`, lines 84–96).
- **Statement in source**: For an $\alpha$-strongly convex, even, differentiable interaction
  kernel $W : \mathbb{R}^d \to \mathbb{R}$, the text writes
  $W(T(x) - T(y)) - W(0) \ge \frac{\alpha}{2}\|T(x) - T(y)\|_2^2 \ge \frac{\alpha}{2}\inf_{z \in \mathbb{R}^d}\|T(x) - z\|_2^2$
  and concludes after integrating over $\mu \otimes \mu$ and dividing by $\|T\|_{L^2(\mu)}$ that
  $\phi_\mu^W(T) = \iint W(T(x) - T(y))\,\mathrm{d}\mu(x)\,\mathrm{d}\mu(y)$ is superlinear
  (supercoercive) on $L^2(\mu)$.
- **Note**: First, $\inf_{z \in \mathbb{R}^d}\|T(x) - z\|_2^2 = 0$ at
  $z = T(x)$ (the infimum cannot be moved outside the integral before fixing $z$). Second, even
  the sharp variance lower bound
  $\phi_\mu^W(T) - W(0) \ge \frac{\alpha}{2}\inf_{z \in \mathbb{R}^d}\int \|T(x) - z\|_2^2\,\mathrm{d}\mu(x) = \frac{\alpha}{2}\|T - \mathbb{E}_\mu[T]\|_{L^2(\mu)}^2$
  is invariant under constant shifts $T_c(x) = c$: along $T_c$, $\|T_c\|_{L^2(\mu)} = |c| \to \infty$
  while $\phi_\mu^W(T_c) = W(0)$ remains constant, so $\phi_\mu^W$ is not supercoercive on the
  full space $L^2(\mu)$. Supercoercivity holds on the zero-mean subspace
  $L^2_0(\mu) = \{T \in L^2(\mu) : \int T\,\mathrm{d}\mu = 0\}$.
- **Machine-checked counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2406_08938.uncentered_interaction_not_supercoercive` in
    `Papers/arxiv-2406.08938/Errata.lean`.
  - Amended statement: `Papers.arxiv_2406_08938.isSupercoercive_integral_interaction_centered`
    on `centeredLpSubmodule` in `Papers/arxiv-2406.08938/VariationalDuality.lean`.

---

### 3. Extraneous factor of $1/2$ in the second derivative of $\mathcal{V}(\mu_t)$ (`appendix/proofs.tex:463, 476, 480–490`)

- **Source location (`arXiv:2406.08938`)**: Appendix H.14, proof of Proposition 27
  (`prop:relative_smoothness_f_to_H`, stated in Appendix G.3,
  `appendix/applications.tex`, lines 147–150; proved in
  `appendix/proofs.tex`, lines 463, 476, and 480–490).
- **Statement in source**: For $V(x) = \frac{1}{2} x^\top \Sigma^{-1} x$ and
  $\mu_t = ((1 - t)\mathrm{id} + t T_{k+1})_\#\mu_k$, the displayed identity (`proofs.tex:463`)
  writes
  $\frac{\mathrm{d}^2}{\mathrm{d}t^2}\mathcal{V}(\mu_t) = \frac{1}{2}\int (T_{k+1} - \mathrm{id})^\top \nabla^2 V (T_{k+1} - \mathrm{id})\,\mathrm{d}\mu_k$,
  yielding the relative smoothness constant $1 + \frac{1}{2}\lambda \sigma_{\max}(\nabla^2 V)$ in
  `proofs.tex:490`.
- **Note**: Because
  $\mathcal{V}(\mu_t) = \frac{1}{2}\int \langle ((1-t)\mathrm{id} + t T_{k+1})(x), \Sigma^{-1}((1-t)\mathrm{id} + t T_{k+1})(x)\rangle\,\mathrm{d}\mu_k(x)$
  is quadratic in $t$, differentiating twice cancels the prefactor $\frac{1}{2}$:
  $\frac{\mathrm{d}^2}{\mathrm{d}t^2}\mathcal{V}(\mu_t) = \int (T_{k+1} - \mathrm{id})^\top \Sigma^{-1} (T_{k+1} - \mathrm{id})\,\mathrm{d}\mu_k$
  (consistent with Example 1, `background_wasserstein.tex:140–145`). On a 1D NEM step with
  $\lambda = 1$, $\Sigma = 1$, $\Sigma_k = \frac{4}{5}$, $\tau = \frac{1}{2}$, and
  $\Sigma_{k+1} = \frac{80}{81}$, all hypotheses of Proposition 27 hold, yet
  $\mathsf{D}_{\tilde{\mathcal{F}}_{\mu_k}}(T_{k+1}, \mathrm{id}) > \bigl(1 + \frac{1}{2}\lambda \sigma_{\max}(\Sigma^{-1})\bigr)\mathsf{D}_{\tilde{\mathcal{H}}_{\mu_k}}(T_{k+1}, \mathrm{id})$.
  The sharp constant is $L = 1 + \lambda \sigma_{\max}(\Sigma^{-1})$.
- **Machine-checked counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2406_08938.relative_smoothness_half_factor_counterexample` in
    `Papers/arxiv-2406.08938/GaussianSchemes.lean`.
  - Amended statements: `Papers.arxiv_2406_08938.prop_relative_smoothness_f_to_H` and
    `Papers.arxiv_2406_08938.prop_relative_smoothness_f_to_H_nem` in
    `Papers/arxiv-2406.08938/GaussianSchemes.lean`.

---

### 4. Pairwise difference bound $3M$ vs. $12M$ for compactly supported interaction energies (`appendix/applications.tex:74–77, 96–98`)

- **Source location (`arXiv:2406.08938`)**: Appendix G.2
  (`appendix/applications.tex`, lines 74–77 and 96–98).
- **Statement in source**: Assuming $\|x\|_2^2 \le M$ for $\mu$-almost every $x$, line 76 bounds
  $v^\top \nabla^2 W(z) v = 2\langle z, v\rangle^2 + (\|z\|_2^2 - 1)\|v\|_2^2 \le 3\|z\|_2^2\|v\|_2^2 \le 3 M \|v\|_2^2$
  and concludes that $\tilde{\mathcal{W}}_\mu$ is $3M$-smooth relative to $\phi_\mu^{K_2}$ (and
  similarly with $\|z\|_{\Sigma^{-1}}^2$ on line 97).
- **Note**: In the interaction energy
  $\mathcal{W}(\mu) = \frac{1}{2}\iint W(x - x')\,\mathrm{d}\mu(x)\,\mathrm{d}\mu(x')$, the
  kernel is evaluated at pairwise differences $z = T(x) - T(x')$. When $\|x\|_2^2 \le M$ and
  $\|x'\|_2^2 \le M$ (e.g. $x = 1, x' = -1$ under
  $\mu = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$ with $M = 1$), $\|x - x'\|_2^2$ reaches
  $4M$ rather than $M$, so both the Hessian bound with $3M$ ($11 > 3$) and the $L^2(\mu)$
  interaction Bregman bound with $3M$ fail. On a ball $\|z\|_2 \le R$ in difference space the
  bound is $3 R^2$; for maps supported in $\{\|x\|_2^2 \le M\}$ the sharp pairwise bound is $12M$.
- **Machine-checked counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2406_08938.compact_support_ring_three_M_counterexample` in
    `Papers/arxiv-2406.08938/Errata.lean`.
  - Amended statements: proved in `Papers/arxiv-2406.08938/Applications.lean` (both the $3 R^2$
    bound on `Metric.closedBall 0 R` and the $12 M$ lifted interaction bound under $\|x\|^2 \le M$).

---

### 5. Sign of the quadratic term in $K_4^\Sigma$ (`appendix/applications.tex:85` vs. `main.tex:392`)

- **Source location (`arXiv:2406.08938`)**: Appendix G.2
  (`appendix/applications.tex`, line 85) compared with Section 5
  (`main.tex`, line 392).
- **Statement in source**: Section 5 (`main.tex:392`) defines the preconditioned quartic Bregman
  kernel as $K_4^\Sigma(z) = \frac{1}{4}\|z\|_{\Sigma^{-1}}^4 + \frac{1}{2}\|z\|_{\Sigma^{-1}}^2$,
  whereas `appendix/applications.tex:85` writes
  $K_4^\Sigma(z) = \frac{1}{4}(z^\top \Sigma^{-1} z)^2 - \frac{1}{2}(z^\top \Sigma^{-1} z)$
  with a minus sign (matching $W^\Sigma$ rather than $K_4^\Sigma$).
- **Note**: With a minus sign, $K_4^\Sigma$ equals the non-convex target
  kernel $W^\Sigma$: already for $d = 1$ and $\Sigma = 1$, $\mathsf{D}_{K_4^-}(1/2, 0) = -7/64 < 0$,
  so $K_4^-$ is not convex and $W^\Sigma$ is not $4$-smooth relative to $K_4^-$. With the plus
  sign of `main.tex:392`, $K_4^\Sigma$ is convex and $W^\Sigma$ is both $1$-smooth and $4$-smooth
  relative to $K_4^\Sigma$.
- **Machine-checked counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2406_08938.precond_quartic_minus_sign_not_relSmooth_four` in
    `Papers/arxiv-2406.08938/Errata.lean`.
  - Amended statements: proved for `precondQuarticKernel` in
    `Papers/arxiv-2406.08938/Applications.lean`.

---

### 6. Matrix transpose placement in non-commuting Gaussian PFB covariances (`appendix/proximal_gradient.tex:110, 123, 138`)

- **Source location (`arXiv:2406.08938`)**: Appendix F
  (`appendix/proximal_gradient.tex`, lines 110, 123, and 138,
  `eq:closed_form_pfb`).
- **Statement in source**: For the affine forward map
  $S_{k+1}(x) = (I_d - \tau \Lambda \Sigma^{-1})x + \tau \Lambda \Sigma^{-1} m$ applied to
  $x \sim \mathcal{N}(m_k, \Sigma_k)$, lines 110 and 138 write the pushforward covariance as
  $\Sigma_{k+1/2} = (I_d - \tau \Lambda \Sigma^{-1})^\top \Sigma_k (I_d - \tau \Lambda \Sigma^{-1})$,
  and line 123 similarly writes
  $\Sigma_{k+1/2} = (I_d - \tau \Lambda \Sigma_{k+1}^{-1})^\top \Sigma_{k+1} (I_d - \tau \Lambda \Sigma_{k+1}^{-1})$.
- **Note**: Pushing $\mathcal{N}(m_k, \Sigma_k)$ forward by $x \mapsto A x + b$
  with $A = I_d - \tau \Lambda \Sigma^{-1}$ produces covariance $A \Sigma_k A^\top$, not
  $A^\top \Sigma_k A$. Because $\Lambda$ and $\Sigma^{-1}$ are symmetric, $A$ is symmetric if and
  only if $\Lambda$ and $\Sigma$ commute; for non-commuting positive definite matrices
  $\Lambda = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$,
  $\Sigma = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$, and $\Sigma_k = I_2$ at $\tau = 1$,
  $A \Sigma_k A^\top \ne A^\top \Sigma_k A$. When $\Lambda$ and $\Sigma$ commute (in particular for
  the ideally preconditioned choice $\Lambda = \Sigma$), the two expressions coincide.
- **Machine-checked counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2406_08938.pfbForward_noncommuting_transpose_witness` in
    `Papers/arxiv-2406.08938/GaussianSchemes.lean`.
  - Amended statements: `Papers.arxiv_2406_08938.pfbForward_map_multivariateGaussian`,
    `Papers.arxiv_2406_08938.pfbHalfCov_eq_transpose_left_of_commute`, and
    `Papers.arxiv_2406_08938.pfbBackward_inverse_map_multivariateGaussian` in
    `Papers/arxiv-2406.08938/GaussianSchemes.lean`.

---

### 7. `assumption:min` for state-dependent Kalman–Wasserstein divergence (`appendix/mirror_descent.tex:303`)

- **Source location (`arXiv:2406.08938`)**: Appendix D.4
  (`appendix/mirror_descent.tex`, line 303).
- **Statement in source**: Section `section:functionals_not_pc` introduces the Kalman–Wasserstein
  Bregman functional $\phi_\mu(T) = \frac{1}{2}\int \langle T(x), C(\mu) T(x)\rangle\,\mathrm{d}\mu(x)$
  with the state-dependent inverse covariance preconditioner $C(\mu) = \mathrm{Cov}(\mu)^{-1}$,
  motivated as a class of divergences falling outside pushforward compatibility
  (`prop:pushforward_compatible`) for which `assumption:min` (`SatisfiesBregmanTriangle`) is
  considered directly.
- **Note**: When $C(\mu) = \mathrm{Cov}(\mu)^{-1}$ varies with the base
  measure $\mu$, the triangular inequality
  $\mathsf{D}_{\phi_\rho}(U_{\mathrm{opt}}, \mathrm{id}) \le \mathsf{D}_{\phi_\mu}(T_{\mathrm{opt}}, S)$
  for $S_\#\mu = \rho$ fails whenever $\rho$ is more concentrated than $\mu$ (so
  $C(\rho) > C(\mu)$). On $\mathbb{R}$ (`EuclideanSpace ℝ (Fin 1)`) with
  $\mu = \mathcal{N}(0, 4)$, $\rho = \mathcal{N}(0, 1)$, $\nu = \mathcal{N}(0, 9)$, and
  $S = \frac{1}{2}\mathrm{id}$, the optimal Bregman maps are $T_{\mathrm{opt}} = \frac{3}{2}\mathrm{id}$
  (between $\mu$ and $\nu$) and $U_{\mathrm{opt}} = 3\,\mathrm{id}$ (between $\rho$ and $\nu$), giving
  $\mathsf{D}_{\phi_\mu}(T_{\mathrm{opt}}, S) = \frac{1}{8}\|T_{\mathrm{opt}} - S\|_{L^2(\mu)}^2 = \frac{1}{2} < 2 = \frac{1}{2}\|U_{\mathrm{opt}} - \mathrm{id}\|_{L^2(\rho)}^2 = \mathsf{D}_{\phi_\rho}(U_{\mathrm{opt}}, \mathrm{id})$.
  In contrast, for any fixed positive-definite matrix $C$ independent of $\mu$,
  `satisfiesBregmanTriangle_kalmanWasserstein_const` holds.
- **Machine-checked counterexample & fixed-$C$ theorem**:
  - Counterexample: `Papers.arxiv_2406_08938.kalman_wasserstein_bregman_triangle_counterexample`
    in `Papers/arxiv-2406.08938/Errata.lean`.
  - Fixed-matrix theorem: `Papers.arxiv_2406_08938.satisfiesBregmanTriangle_kalmanWasserstein_const`
    in `Papers/arxiv-2406.08938/KalmanWasserstein.lean`.

## Source & Attribution

- **Title**: *Mirror and Preconditioned Gradient Descent in Wasserstein Space*
- **Author(s)**: Clément Bonet, Théo Uscidda, Adam David, Pierre-Cyril Aubin-Frankowski, Anna Korba
- **Copyright**: Copyright © 2024 Clément Bonet, Théo Uscidda, Adam David, Pierre-Cyril Aubin-Frankowski, Anna Korba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08938v2 (`arXiv:2406.08938v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
