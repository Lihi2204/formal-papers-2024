# Formalization of `arXiv:2402.06005v1`: *The Almost Sure Evolution of Hierarchy Among Similar Competitors*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Almost Sure Evolution of Hierarchy Among Similar Competitors*
- **Author(s)**: Christopher Cebra, Alexander Strang
- **Copyright**: Copyright © 2024 Christopher Cebra, Alexander Strang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.06005 (`arXiv:2402.06005v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Formalization Scope

This directory contains a Lean 4 formalization of **all compiled definitions, lemmas, propositions, theorems, corollaries, dynamical equations, and game-theoretic / Fourier examples** in `main.tex` (`arXiv:2402.06005v1`), including both the main text (Section 1: Theory) and the Supplementary Analysis and Numerical Supplement, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where literal statements in `main.tex` omit regularity or non-degeneracy hypotheses, reverse an inequality direction, or contain normalization or transpose typos, we prove both **explicit counterexamples** to the literal wording and **sharp repaired theorems** (documented below in `## Formalization Notes`).

### Reusable Upstream Contribution (`PaperLib`)

- `PaperLib/Combinatorics/SimpleGraph/EdgeFlowHodge.lean`:
  Finite simple-graph combinatorial Helmholtz–Hodge decomposition (`SimpleGraph.edgeFlowSpace`, `SimpleGraph.edgeFlowCoboundary`, `SimpleGraph.edgeFlowDivergence`, `SimpleGraph.edgeFlowTransitiveSubspace`, `SimpleGraph.edgeFlowCyclicSubspace`, orthogonal projections `edgeFlowTransitive` / `edgeFlowCyclic`, Pythagorean decomposition, closed-form complete-graph rating formula `SimpleGraph.completeAvgRating`, and the triangular norm criterion `SimpleGraph.isAcyclic_edgeFlowToStrictDigraph_finThree_of_norm_sq_le` / `SimpleGraph.isAcyclic_edgeFlowToDigraph_finThree_of_ne_zero`).

### Paper Modules (`Papers.arxiv_2402_06005`)

- `Papers/arxiv-2402.06005.lean`: Root umbrella module re-exporting all submodules.
- `Papers/arxiv-2402.06005/Defs.lean`: Skew-symmetric performance functions (`IsSkewSymmetric`), competitive digraphs (`competitiveDigraph`, `competitiveStrictDigraph`), weak/strict/strong/perfect transitivity (`IsTransitiveNetwork`, `IsStrictTransitiveNetwork`, `IsStrongTransitiveNetwork`, `IsPerfectlyTransitiveNetwork`), advantage edge flows (`competitiveEdgeFlow`), continuous HHD (`hhdMarginalRating`, `hhdCyclicResidual`, `advantageCorrelation`, `momentRatioEpsilon`), asymptotic decay rates (`DecaysAtLeastAs`, `DecaysExactRate`, `DecaysFasterThan`, `DecaysSlowerThan`), quadratic Taylor approximability (`IsQuadraticallyApproximableAt`), and concentration classes (`HasTailConcentration`, `HasQuadraticCovBound`, `ConcentratesAtRate`).
- `Papers/arxiv-2402.06005/Expectation/HHD.lean`: Continuous $L^2$ Helmholtz–Hodge decomposition, Pythagorean identity, correlation bounds $0 \le \rho \le 1/2$, **Lemma 1** (`lemma1_hhd_rho_epsilon`, `lemma1_quadratic_centered`, `lemma1_quadratic_centered_rho_epsilon`), 1D quadratic perfect transitivity (`quad_1d_perfectly_transitive`), and counterexamples (`lemma1_linear_rating_counterexample`, `strong_transitivity_order_counterexample`).
- `Papers/arxiv-2402.06005/Expectation/GraphMoments.lean`: Variational characterization of the HHD marginal rating (`hhd_variational_identity`, `hhd_variational_le`), exchangeability and exact $L^2$ expected norms of `competitiveEdgeFlow`, `edgeFlowTransitive`, and `edgeFlowCyclic` on arbitrary finite simple graphs and $K_V$, plus asymptotic Taylor error helpers.
- `Papers/arxiv-2402.06005/Expectation/Theorem1.lean`: **Theorem 1** upper bounds (`theorem1_upper_bounds`, `theorem1_upper_bounds_grad_zero`), exact $\mathcal{O}_=(\kappa^2)$ / $\mathcal{O}_=(\kappa^4)$ / $\mathcal{O}_{\le}(\kappa^4)$ convergence rates and $H_{xy} \ne 0$ characterization (`theorem1_exact_rates_grad_nonzero`, `theorem1_exact_rates_grad_zero`), **Supplementary Corollary 1.1** (`supp_corollary1_1_of_graph`, `supp_corollary1_1`), and sharpness counterexamples (`theorem1_grad_zero_var_r2_counterexample`, `theorem1_cov_degeneracy_counterexample`).
- `Papers/arxiv-2402.06005/Expectation/Counterexamples.lean`: Sharpness counterexamples showing the necessity of the 4th-moment tail bound (`theorem1_tail4_counterexample`) and the global 4th-moment bound (`theorem1_fourth_moment_counterexample`) in Theorem 1.
- `Papers/arxiv-2402.06005/GraphReduction/Combinatorial.lean`: Monotonicity of transitivity under subgraph inclusion, triangle characterization of complete-graph transitivity (`isTransitiveNetwork_top_iff_triangles`, `isStrictTransitiveNetwork_top_iff_triangles`), **Supplementary Lemma 1** (`supp_lemma1_prob_transitive_ge_complete`), and the repaired union bound for **Supplementary Lemma 2** (`supp_lemma2_union_bound_repair`).
- `Papers/arxiv-2402.06005/GraphReduction/TriangleReduction.lean`: **Supplementary Corollary 2.1** (`supp_corollary2_1_tendsto_one_of_triangle`), **Lemma 2 / Supplementary Lemma 3** (`supp_lemma3_triangle_strict`, `supp_lemma3_triangle_of_ne_zero`), **Supplementary Corollary 3.1** union bound (`supp_corollary3_1_repaired_union_bound`), and **Supplementary Lemma 4** (`supp_lemma4_prob_transitive_of_separator`).
- `Papers/arxiv-2402.06005/GraphReduction/Counterexamples.lean`: Explicit counterexamples for tie cycles on $K_4$, reversed conditional inequality in Supplementary Lemma 2 / Corollary 3.1 on 4-vertex Rock–Paper–Scissors graphs, and weak-tie counterexamples to Supplementary Lemma 3.
- `Papers/arxiv-2402.06005/AlmostSureTransitivity/Core.lean`: **Theorem 2** (`theorem2_almost_sure_transitivity`, `theorem2_almost_sure_transitivity_strict`), hyperplane-slab cylinder Lebesgue measure bound (`volume_slice_cylinder_le`), **Theorem 3** (`theorem3_almost_sure_transitivity`, `theorem3_almost_sure_transitivity_strict` via lacunary nested union), and repaired **Supplementary Corollary 3.1** (`supp_corollary3_1_of_ae_grad_nonzero`).
- `Papers/arxiv-2402.06005/AlmostSureTransitivity/Witnesses.lean` and `Papers/arxiv-2402.06005/AlmostSureTransitivity/NonVacuity.lean`: Isotropic Gaussian concentration family verification (`gaussianIsotropic_hasTailConcentration`, `gaussianIsotropic_hasQuadraticCovBound`, `gaussianIsotropic_concentratesAtRate`), nonconstant zero-gradient counterexample to literal Supplementary Corollary 3.1 (`supp_corollary3_1_nonconstant_counterexample`), and unconditional non-degenerate joint-hypothesis witness theorems (`theorem1_grad_nonzero_nonvacuity`, `theorem1_grad_zero_nonvacuity`, `theorem2_and_theorem3_nonvacuity`, `supp_corollary3_1_nonvacuity`, `replicator_nonvacuity`).
- `Papers/arxiv-2402.06005/Replicator/GaussianPDE.lean`: **Lemma 3 (Gaussian Invariance)** (`lemma3_gaussian_invariance_pde`, `lemma3_gaussian_invariance_iff`) and the Eq. (7) vs. Eq. (9) factor-of-2 counterexample (`lemma3_literal_eq7_factor_two_counterexample`).
- `Papers/arxiv-2402.06005/Replicator/NoMutation.lean`: **Lemma 4 (Covariance Dynamics Sans Mutation)** (`lemma4_covNoMutation_posDef_of_negSemidef`, `lemma4_covNoMutation_decay_of_negDef`, `lemma4_covNoMutation_blowup_of_not_negSemidef`), zero-Hessian counterexample (`lemma4_negSemidef_zero_counterexample`), and mean convergence (`mean_convergence_sans_mutation`).
- `Papers/arxiv-2402.06005/Replicator/SteadyState.lean`: Steady-state covariance existence and singular-value norm bounds (`replicator_steadyState_exists`, `steadyState_spectralNorm_bounds`), Gaussian steady-state $\epsilon$ formulas and scale invariance (`gaussian_epsilon_eq_frobenius_ratio`, `epsilon_no_mutation_limit`, `steadyState_epsilon_scale_invariant`), logit equilibrium Gaussian characterization (`logit_equilibrium_iff_gaussian`, `logit_steadyState_epsilon`), OU Fokker–Planck steady-state Lyapunov PDE (`ou_steady_state_lyapunov_pde`), and the literal symmetric-Lyapunov impossibility theorem & counterexample (`ou_symmetric_lyapunov_no_posDef_of_skew_ne_zero`, `ou_symmetric_lyapunov_counterexample`).
- `Papers/arxiv-2402.06005/Examples/GamesAndFourier.lean`: Pure and mixed Nash equilibrium classifications for Prisoner's Dilemma, Stag Hunt, and Chicken (`pdPayoff_*`, `stagHuntPayoff_*`, `chickenPayoff_*`), 1D mixed-bimatrix perfect transitivity (`bimatrixExpectedAdvantage_isPerfectlyTransitiveNetwork`, `symBimatrixPerf_isPerfectlyTransitiveNetwork`), and multi-dimensional random Fourier performance ensembles (`randomFourierPerformance_*`).

---

## Formalization Notes

The following notes record concrete mathematical discrepancies and missing hypotheses identified in `main.tex` (`arXiv:2402.06005v1`), together with their verified Lean 4 counterexamples and sharp repairs in `Papers.arxiv_2402_06005`.

### 1. Strong Transitivity vs. Weak Preferences on Ties (`main.tex:152`)

- **Compiled source claim (`main.tex:152`, `arXiv:2402.06005v1`):**
  *"Strong transitivity requires that $f(x_{i(1)}, x_{i(m)})$ is nondecreasing in $m$ for any sequence such that $x_{i(m+1)} \succeq x_{i(m)}$."* (where $j \succeq i$ is defined at `main.tex:146` as $f(x_j, x_i) \ge 0$).
- **Analysis (repairable):** Because $\succeq$ includes ties ($f(x_{i(m+1)}, x_{i(m)}) = 0$), a chain with ties can cycle, and even along a transitive linear order $f(x, y) = x - y$ on $(x_0, x_1, x_2) = (0, 1, 2)$ one has $f(x_0, x_1) = -1 > -2 = f(x_0, x_2)$ (so $m \mapsto f(x_{i(1)}, x_{i(m)})$ is nonincreasing rather than nondecreasing).
- **Verified counterexample & sharp repair:**
  - Counterexample: `Papers.arxiv_2402_06005.strong_transitivity_order_counterexample` (`Papers/arxiv-2402.06005/Expectation/HHD.lean`).
  - Repaired definition: `Papers.arxiv_2402_06005.IsStrongTransitiveNetwork` (`Papers/arxiv-2402.06005/Defs.lean`).

### 2. Linear vs. HHD Marginal Rating in Lemma 1 (`main.tex:166-176`)

- **Compiled source claim (`main.tex:166-176`, `arXiv:2402.06005v1`):**
  Writing $f(x, y) = r(x \mid z) - r(y \mid z) + h(x, y \mid z)$ where $r(\cdot \mid z)$ linearizes $f$ about $z$, Lemma 1 asserts $\epsilon = \mathbb{E}_{X,Y}[h(X,Y \mid z)^2] / (2 \mathbb{V}_X[r(X \mid z)])$ and $\rho = \frac{1}{2(1 + \epsilon)}$.
- **Analysis (repairable):** Using the linearization $r_{\mathrm{lin}}(x) = \langle g, x - z \rangle$ instead of the HHD marginal rating $r_{\mathrm{HHD}}(x) = \mathbb{E}_Y[f(x, Y)]$ fails when $H_{xx} \ne 0$: for $f(x, y) = x - y + x^2 - y^2$ with $\pi = \frac{1}{4}\delta_{-1} + \frac{1}{2}\delta_0 + \frac{1}{4}\delta_1$, the true HHD correlation is $\rho = 1/2$ ($\epsilon = 0$), whereas $r_{\mathrm{lin}}(x) = x$ gives $\mathbb{E}[h_{\mathrm{lin}}^2] = 1/2$, $\mathbb{V}[r_{\mathrm{lin}}] = 1/2$, $\epsilon_{\mathrm{lin}} = 1/2 \ne 0$, and $(2(1+\epsilon_{\mathrm{lin}}))^{-1} = 1/3 \ne 1/2 = \rho$.
- **Verified counterexample & sharp repair:**
  - Counterexample: `Papers.arxiv_2402_06005.lemma1_linear_rating_counterexample` (`Papers/arxiv-2402.06005/Expectation/HHD.lean`).
  - Exact HHD identity and centered quadratic HHD identity: `Papers.arxiv_2402_06005.lemma1_hhd_rho_epsilon`, `Papers.arxiv_2402_06005.lemma1_quadratic_centered`, and `Papers.arxiv_2402_06005.lemma1_quadratic_centered_rho_epsilon` (`Papers/arxiv-2402.06005/Expectation/HHD.lean`).

### 3. Theorem 1 Lower-Bound, Moment & Covariance Non-Degeneracy Hypotheses (`main.tex:196-224, 1062-1088`)

- **Compiled source claim (`main.tex:196-224`, `arXiv:2402.06005v1`):**
  Theorem 1 states tail concentration $p(\kappa) = \mathcal{O}_<(\kappa^4)$ for $R(\kappa) = \mathcal{O}_<(\kappa^{4/5})$, without lower bounds on $\Sigma(\kappa)$ (when $\nabla_x f(z, z) \ne 0$) or on $\mathbb{V}[r_2(X)]$ (when $\nabla_x f(z, z) = 0$ and $H_{xx}(z, z) \ne 0$), nor finite 4th moments (`MemLp id 4 (π κ)`), the 4th-moment tail bound $\int_{\|x-z\| > R(\kappa)} \|x-z\|^4 \, d\pi_\kappa = \mathcal{O}_<(\kappa^4)$, or the global 4th-moment bound $\mathbb{E}[\|X_\kappa - z\|^4] = \mathcal{O}_{\le}(\kappa^4)$ when $\nabla_x f(z, z) = 0$.
- **Analysis (repairable):**
  1. Concentrating $\pi_\kappa$ along $\ker(g^\top)$ when $g \ne 0$ yields $\mathbb{E}[\|F\|^2] = \mathbb{E}[\|F_t\|^2] = 0 \ne \mathcal{O}_=(\kappa^2)$ even with $\mathrm{Cov}(X_\kappa) = \mathcal{O}_=(\kappa^2)$.
  2. When $g = 0$ and $H_{xx} = I_2$ on the axis-aligned 4-point measure $X_\kappa \sim \frac{1}{4}(\delta_{(\kappa, 0)} + \delta_{(-\kappa, 0)} + \delta_{(0, \kappa)} + \delta_{(0, -\kappa)})$, $\|X_\kappa\|^2 = \kappa^2$ is constant on the support, so $\mathbb{V}[r_2(X_\kappa)] = 0$ and $\mathbb{E}[\|F_t\|^2] = 0 \ne \mathcal{O}_=(\kappa^4)$ despite non-degenerate $\mathrm{Cov}(X_\kappa) = \frac{1}{2}\kappa^2 I_2$.
  3. Without the 4th-moment tail bound $\int_{\|x-z\| > R(\kappa)} \|x-z\|^4 \, d\pi_\kappa = \mathcal{O}_<(\kappa^4)$, a symmetric 6-point family putting mass $\frac{1}{4} - \frac{1}{8}\kappa^5$ at $(\pm\kappa, 0), (0, \pm\kappa)$ and mass $\frac{1}{4}\kappa^5$ at $(\pm\kappa^{-1}, 0)$ satisfies `HasTailConcentration`, `MemLp id 4`, `HasQuadraticCovBound`, and uniform lower covariance bounds, yet $\mathbb{V}[r_2(X_\kappa)]$ grows as $\Theta(\kappa) \gg \kappa^2$, refuting $\mathbb{E}[f^2] - 2\mathbb{V}[r_2] = \mathcal{O}_<(\kappa^2)$.
  4. When $g = 0$ and $H_{xx} = I_2$, `HasTailConcentration`, `HasQuadraticCovBound`, and zero 4th-moment tail do not imply $\mathbb{E}[\|X_\kappa - z\|^4] = \mathcal{O}_{\le}(\kappa^4)$: placing mass $1 - \kappa^{1/3}$ at $0$ and $\frac{1}{4}\kappa^{1/3}$ at $(\pm \kappa^{5/6}, 0), (0, \pm \kappa^{5/6})$ has support inside radius $R(\kappa) = \kappa^{5/6} = \mathcal{O}_<(\kappa^{4/5})$ (so tail probability and tail 4th moment vanish identically) and $\mathrm{Cov}(X_\kappa) = \frac{1}{2}\kappa^2 I_2$, yet $\mathbb{E}[f^2] = \Theta(\kappa^{11/3}) \ne \mathcal{O}_{\le}(\kappa^4)$ (likewise for $\mathbb{E}[\|F\|^2]$ and $\mathbb{E}[\|F_t\|^2]$). Finite 4th moments (`MemLp id 4 (π κ)`) are correspondingly required for $\mathbb{V}[r_2(X_\kappa)]$ and these 4th-moment integrals.
- **Verified counterexamples & sharp repairs:**
  - Counterexamples (`Papers/arxiv-2402.06005/Expectation/Theorem1.lean` and `Papers/arxiv-2402.06005/Expectation/Counterexamples.lean`): `Papers.arxiv_2402_06005.theorem1_cov_degeneracy_counterexample`, `Papers.arxiv_2402_06005.theorem1_grad_zero_var_r2_counterexample`, `Papers.arxiv_2402_06005.theorem1_tail4_counterexample`, `Papers.arxiv_2402_06005.theorem1_fourth_moment_counterexample`.
  - Sharp upper bounds and exact rates (`Papers/arxiv-2402.06005/Expectation/Theorem1.lean`): `Papers.arxiv_2402_06005.theorem1_upper_bounds`, `Papers.arxiv_2402_06005.theorem1_upper_bounds_grad_zero`, `Papers.arxiv_2402_06005.theorem1_exact_rates_grad_nonzero`, `Papers.arxiv_2402_06005.theorem1_exact_rates_grad_zero`.

### 4. Ties & Union-Bound Direction in Supplementary Graph Reduction (`main.tex:970-1030`)

- **Compiled source claims (`main.tex:970-1030`, `arXiv:2402.06005v1`):**
  Complete-graph triangle reduction (`main.tex:970`), Supplementary Lemma 2 (`main.tex:973-986`: $\Pr\{\mathcal{K}(X, f) \text{ trans}\} \ge \Pr\{\triangle_{i,j,k}(X, f) \text{ trans}\}$), Supplementary Corollary 2.1 (`main.tex:993-996`), Supplementary Lemma 3 (`main.tex:1021-1022`: $\|F_c\|^2 \le \frac{1}{3}\|F\|^2 \implies$ transitive), and Supplementary Corollary 3.1 (`main.tex:1027-1028`).
- **Analysis (repairable):**
  - Under weak transitivity (`IsTransitiveNetwork`, $f(x_j, x_i) \ge 0$), triangle reduction on $K_V$ (`isTransitiveNetwork_top_iff_triangles`) holds unconditionally for $|V| \ge 3$ (even with ties), whereas any tie $f(x_i, x_j) = 0$ creates a 2-cycle that violates Supplementary Lemma 3 on $F = (1, -1, 0)$ (`supp_lemma3_tie_counterexample`). Under strict transitivity (`IsStrictTransitiveNetwork`, $f(x_j, x_i) > 0$), Supplementary Lemma 3 holds unconditionally (`supp_lemma3_triangle_strict`), whereas ties violate $K_4$ triangle reduction (`isStrictTransitiveNetwork_top_finFour_tie_counterexample`), which requires no-ties (`isStrictTransitiveNetwork_top_iff_triangles`).
  - In Supplementary Lemma 2 (`main.tex:979`), $\Pr\{\mathcal{K} \text{ trans} \mid \triangle \text{ trans}\} \le 1$ is applied in the wrong direction; on a tie-free 3-interval Rock–Paper–Scissors partition of $[0, 3)$, $\Pr\{\triangle \text{ trans}\} = 7/9$ while $\Pr\{K_4 \text{ trans}\} = 5/9 < 7/9$. The valid bound is the union bound $\Pr\{\mathcal{K} \text{ not trans}\} \le \binom{|V|}{3} \Pr\{\triangle \text{ not trans}\}$, which still implies Supplementary Corollary 2.1.
- **Verified counterexamples & sharp repairs:**
  - Counterexamples (`Papers/arxiv-2402.06005/GraphReduction/Counterexamples.lean`): `isStrictTransitiveNetwork_top_finFour_tie_counterexample`, `supp_corollary2_1_strict_counterexample`, `supp_lemma2_counterexample`, `supp_lemma2_counterexample_strict`, `supp_lemma3_tie_counterexample`, `supp_corollary3_1_counterexample_finThree_ties`, `supp_corollary3_1_counterexample_finFour_no_ties`.
  - Sharp repairs (`Papers/arxiv-2402.06005/GraphReduction/{Combinatorial,TriangleReduction}.lean`): `isTransitiveNetwork_top_iff_triangles`, `isStrictTransitiveNetwork_top_iff_triangles`, `supp_lemma2_union_bound_repair`, `supp_corollary2_1_tendsto_one_of_triangle`, `supp_lemma3_triangle_strict`, `supp_lemma3_triangle_of_ne_zero`, `supp_corollary3_1_repaired_union_bound`.

### 5. Theorem 3 Nested-Set Direction & Fixed-$\kappa'$ Supremum Argument (`main.tex:1274-1315`)

- **Compiled proof claim (`main.tex:1274-1315`, `arXiv:2402.06005v1`):**
  The proof reverses the nesting direction ($\kappa' \ge \kappa$ at `main.tex:1283` vs. Definition 1 at `main.tex:289, 1150`) and applies Definition 1's single-parameter nested-set axiom directly to the $(x, \kappa)$-dependent fibers $S_x(\kappa)$ at `main.tex:1305-1308`.
- **Sharp repair (`Papers/arxiv-2402.06005/AlmostSureTransitivity/Core.lean`):**
  Theorem 3 holds as stated (under `HasQuadraticCovBound` needed for Corollary 1.1). `Papers.arxiv_2402_06005.theorem3_almost_sure_transitivity` proves it by extracting a lacunary sequence $\kappa_{k+1} \le \kappa_k / 2$ along a putative $\limsup \ge \delta > 0$ and forming a single nested union $S(t) = \bigcup_{\kappa_k \le t} A(x_k, \kappa_k)$ of Lebesgue volume $\mathcal{O}(t^{T + 1/4}) = \mathcal{O}_<(t^T)$.

### 6. Supplementary Corollary 3.1 Missing A.E. Non-Vanishing Gradient Hypothesis (`main.tex:1333-1337`)

- **Compiled source claim (`main.tex:1333-1337`, `arXiv:2402.06005v1`):**
  Asserts that if $f$ is nonconstant on open sets and smooth, then almost-sure transitivity holds for almost all $z$.
- **Analysis (repairable):** Smoothness and nonconstancy on open sets do not guarantee $\nabla_x f(z, z) \ne 0$ a.e.: $f(x, y) = (3(x_0 - y_0)^2 (x_1 - y_1) - (x_1 - y_1)^3) / (1 + ((x_0 - y_0)^2 + (x_1 - y_1)^2)^2)$ on $\mathbb{R}^2$ is bounded, smooth, and nonconstant on every nonempty open set, yet has $g(z) = 0, H_{xx}(z) = 0, H_{xy}(z) = 0$ everywhere and positive strict 3-cycle probability uniformly in $\kappa > 0$ under $\mathcal{N}(z, \kappa^2 I_2)$.
- **Verified counterexample & sharp repair:**
  - Counterexample: `Papers.arxiv_2402_06005.supp_corollary3_1_nonconstant_counterexample` (`Papers/arxiv-2402.06005/AlmostSureTransitivity/Witnesses.lean`).
  - Sharp repair (adding `∀ᵐ z ∂volume, g z ≠ 0`): `Papers.arxiv_2402_06005.supp_corollary3_1_of_ae_grad_nonzero` (`Papers/arxiv-2402.06005/AlmostSureTransitivity/Core.lean`).

### 7. Replicator PDE Diffusivity Factor of 2 (`main.tex:314, 335`)

- **Compiled source claim (`main.tex:314, 335`, `arXiv:2402.06005v1`):**
  Eq. (7) writes $\partial_t \pi(x, t) = \mathbb{E}_Y[f(x, Y)] \pi(x, t) + \nabla \cdot D \nabla \pi$ without a $1/2$ factor, while Eq. (9) writes $\dot{\Sigma} = D + \Sigma^\top H_{xx} \Sigma$.
- **Analysis (repairable):** Matching $\partial_t \log \pi$ for $\mathcal{N}(\mu(t), \Sigma(t))$ gives $\dot{\Sigma} = 2 c_{\mathrm{diff}} D + \Sigma^\top H_{xx} \Sigma$, requiring $c_{\mathrm{diff}} = 1/2$ for Eq. (9) or $2 D$ in Eq. (9) when $c_{\mathrm{diff}} = 1$.
- **Verified counterexample & general theorem (`Papers/arxiv-2402.06005/Replicator/GaussianPDE.lean`):**
  `Papers.arxiv_2402_06005.lemma3_literal_eq7_factor_two_counterexample`, `Papers.arxiv_2402_06005.lemma3_gaussian_invariance_pde`, and `Papers.arxiv_2402_06005.lemma3_gaussian_invariance_iff`.

### 8. Lemma 4 Negative-Semidefinite Decay & Blow-up Classification (`main.tex:348, 350`)

- **Compiled source claim (`main.tex:348, 350`, `arXiv:2402.06005v1`):**
  Asserts $\Sigma(t) \to 0$ at rate $\mathcal{O}(t^{-1})$ whenever $H_{xx}$ is negative semi-definite, and otherwise finite-time blow-up when an eigenvalue of $I - \Sigma(0) H_{xx} t$ crosses zero.
- **Analysis (repairable):** When $H_{xx}$ is merely negative semidefinite with a zero eigenvalue (e.g. $H_{xx} = 0$), $\Sigma(t) = \Sigma(0) \not\to 0$; $\mathcal{O}(t^{-1})$ decay requires strict negative definiteness (`(-Hxx).PosDef`), while blow-up occurs at $t_* = \lambda_{\max}(\Sigma(0)^{1/2} H_{xx} \Sigma(0)^{1/2})^{-1} > 0$.
- **Verified counterexample & sharp repairs (`Papers/arxiv-2402.06005/Replicator/NoMutation.lean`):**
  `Papers.arxiv_2402_06005.lemma4_negSemidef_zero_counterexample`, `Papers.arxiv_2402_06005.lemma4_covNoMutation_posDef_of_negSemidef`, `Papers.arxiv_2402_06005.lemma4_covNoMutation_decay_of_negDef`, and `Papers.arxiv_2402_06005.lemma4_covNoMutation_blowup_of_not_negSemidef`.

### 9. Ornstein–Uhlenbeck Steady-State Lyapunov Equation Transpose Typo (`main.tex:419, 422`)

- **Compiled source claim (`main.tex:419, 422`, `arXiv:2402.06005v1`):**
  Writes the steady-state Lyapunov equation as $\Sigma_* J + J \Sigma_* = -D$ instead of $J \Sigma_* + \Sigma_* J^\top = -D$.
- **Analysis (repairable):** Since $J = H_{xx} + H_{xy}$ is non-symmetric whenever $H_{xy} \ne 0$, taking transposes of $\Sigma_* J + J \Sigma_* = -D$ for symmetric $\Sigma_* \succ 0$ and symmetric $D$ forces $H_{xy} = 0$.
- **Verified impossibility theorem, witness & repaired Fokker–Planck PDE (`Papers/arxiv-2402.06005/Replicator/SteadyState.lean`):**
  `Papers.arxiv_2402_06005.ou_symmetric_lyapunov_no_posDef_of_skew_ne_zero`, `Papers.arxiv_2402_06005.ou_symmetric_lyapunov_counterexample`, and `Papers.arxiv_2402_06005.ou_steady_state_lyapunov_pde`.

### 10. Prisoner's Dilemma & Chicken Pure Nash Equilibrium Counts (`main.tex:1368`)

- **Compiled source claim (`main.tex:1368`, `arXiv:2402.06005v1`):**
  States that Prisoner's Dilemma has two pure-strategy Nash equilibria (both cooperate or both defect), and similarly describes symmetric pure-strategy Nash equilibria for Chicken.
- **Analysis (repairable):** For the payoff matrices in Table 2 (`main.tex:460-471`), always defecting $(1, 1)$ is the unique pure-strategy (and mixed-strategy) Nash equilibrium in Prisoner's Dilemma (since mutual cooperation yields payoff $2 < 3$), while in Chicken the pure-strategy Nash equilibria are the asymmetric profiles $(0, 1)$ and $(1, 0)$ (always staying straight $(1, 1)$ yields $0 < 999$).
- **Verified classification theorems (`Papers/arxiv-2402.06005/Examples/GamesAndFourier.lean`):**
  `Papers.arxiv_2402_06005.pdPayoff_pure_ne_iff`, `Papers.arxiv_2402_06005.pdPayoff_not_pure_ne_cooperate`, `Papers.arxiv_2402_06005.pdPayoff_mixed_ne_iff`, `Papers.arxiv_2402_06005.chickenPayoff_pure_ne_iff`, and `Papers.arxiv_2402_06005.chickenPayoff_not_pure_ne_stay`.
