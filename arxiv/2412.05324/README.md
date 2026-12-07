# Residual Growth Control for General Maps and an Approximate Inverse Function Result

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mario Amrein, *Residual growth control for general maps and an approximate inverse function result* (`arXiv:2412.05324v1`, published in *Archiv der Mathematik*, 2024), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor mathematical statement discrepancies identified while formalizing Mario Amrein, *Residual growth control for general maps and an approximate inverse function result* (`arXiv:2412.05324v1`), together with their repaired Lean 4 statements and compiling counterexamples in `Papers/arxiv_2412_05324/`.

### 1. Sign Convention in the One-Sided Approximate Inverse Theorems

- **Source statement (`arXiv:2412.05324v1`, Section 2, Theorem 2.4 & Subsection 2.1, Theorem 2.10)**:
  Given $\Psi$ with $\Psi(0) = 0$ and $g \in Y$, the theorem assumes that for every $x \in b_r(0)$ there exists $h \in B_r(0)$ with one-sided right-hand directional derivative
  $$\lim_{t \searrow 0} \frac{\Psi(x + th) - \Psi(x)}{t} = \mathcal{A}(x)g$$
  and concludes $\|\Psi(u) - g\| \le \kappa \|g\|$ where $\kappa = \sup_{x \in B_r(0)} \|\mathcal{A}(x) + \mathrm{Id}_Y\|$.
- **Note**:
  In the proof, setting $\mathcal{F}(x) = \Psi(x) - g$ with $\Psi(0) = 0$ yields $\mathcal{F}(0) = -g$. Consequently, applying Theorem 2.1 or Theorem 2.9 at $x_0 = 0$ requires $\lim_{t \searrow 0} (\mathcal{F}(x + th) - \mathcal{F}(x))/t = \mathcal{A}(x)\mathcal{F}(0) = -\mathcal{A}(x)g$, rather than $+\mathcal{A}(x)g$.
- **Counterexample (`Papers.arxiv_2412_05324.counterexample_approx_inverse_unnegated_slope`)**:
  On $E_1 = \mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`) with $r = 1$, $g = e_0$, $\Psi(x) = -|x_0|\,e_0$, and $\mathcal{A}(x) = -\mathrm{Id}_{E_1}$, we have $\Psi(0) = 0$, $\kappa = 0$, and for every $x \in b_1(0)$ the direction $h = e_0$ (for $x_0 \ge 0$) or $h = -e_0$ (for $x_0 < 0$) satisfies $\lim_{t \searrow 0} (\Psi(x + th) - \Psi(x))/t = -e_0 = \mathcal{A}(x)g$, yet $\|\Psi(u) - g\| = |u_0| + 1 \ge 1 > 0 = \kappa \|g\|$ for all $u \in E_1$.
- **Formalized resolutions**:
  All three sharp corrected versions are proved in `BanachCore.lean`, `EuclideanResults.lean`, and `InfiniteDimWitness.lean`:
  1. Right-hand slope $-\mathcal{A}(x)g$ with $\kappa = \sup \|\mathcal{A}(x) + \mathrm{Id}_Y\|$ (`exists_approx_inverse_neg_slope`, `exists_approx_inverse_neg_slope_euclidean`).
  2. Right-hand slope $+\mathcal{A}(x)g$ with $\kappa_- = \sup \|\mathcal{A}(x) - \mathrm{Id}_Y\|$ (`exists_approx_inverse_sub_id`, `exists_approx_inverse_sub_id_euclidean`).
  3. Two-sided line derivative `HasLineDerivAt ℝ Ψ (A x g) x h` with $\kappa = \sup \|\mathcal{A}(x) + \mathrm{Id}_Y\|$ (`exists_approx_inverse_hasLineDerivAt`, `exists_approx_inverse_hasLineDerivAt_euclidean`), where symmetry $h \mapsto -h$ absorbs the sign.

### 2. Local vs. Global Contraction Constant in Iterated Residual Control

- **Source statement (`arXiv:2412.05324v1`, Section 2, Corollary 2.2)**:
  Assuming the hypotheses of Theorem 2.1 hold for every $x_0 \in \mathbb{R}^n$, the corollary states that for every $i \in \mathbb{N}$ there exists $u_i \in \mathbb{R}^n$ with $\|\mathcal{F}(u_i)\| \le \kappa^i \|\mathcal{F}(u_0)\|$.
- **Note**:
  Applying Theorem 2.1 inductively at $x_0 = u_{i-1}$ produces the ball-dependent constant $\kappa(u_{i-1}) = \max_{x \in B_r(u_{i-1})} \|\mathcal{A}(x) + \mathrm{Id}_{\mathbb{R}^m}\|$, yielding the product bound $\|\mathcal{F}(u_i)\| \le \bigl(\prod_{j=0}^{i-1} \kappa(u_j)\bigr) \|\mathcal{F}(u_0)\|$. Without a uniform upper bound $\kappa_{\mathrm{glob}} = \sup_{x \in \mathbb{R}^n} \|\mathcal{A}(x) + \mathrm{Id}_{\mathbb{R}^m}\| < \infty$ across all shifted balls $B_r(u_j)$, the constant $\kappa(u_0)$ on the initial ball $B_r(u_0)$ need not bound subsequent steps.
- **Counterexample (`Papers.arxiv_2412_05324.counterexample_iterated_local_kappa`)**:
  On $E_1 = \mathbb{R}^1$ with $r = 2$, $u_0 = 0$, $\mathcal{F}(x) = (1 + \mathrm{e}^{-x_0})\,e_0$, and $\mathcal{A}(x) = -\frac{2}{\mathrm{e}^{x_0} + \mathrm{e}^2}\mathrm{Id}_{E_1}$, the hypotheses of Theorem 2.1 hold at every basepoint $x_0 \in E_1$ (choosing $h = \mathcal{F}(x_0) \in B_2(0)$), and the initial constant on $B_2(0)$ is $\kappa_0 = 1 - \mathrm{e}^{-2} < 1$ with $\|\mathcal{F}(0)\| = 2$, whereas $\|\mathcal{F}(u)\| = 1 + \mathrm{e}^{-u_0} > 1$ for every $u \in E_1$, so $\|\mathcal{F}(u_i)\| \le \kappa_0^i \|\mathcal{F}(0)\|$ fails for all sufficiently large $i$.
- **Formalized resolutions**:
  `EuclideanResults.lean` proves both the exact step-product bound (`exists_iterated_seq_prod_le_euclidean`) and the uniform geometric decay bound (`exists_iterated_seq_pow_le_euclidean`) under `BddAbove` of $x \mapsto \|\mathcal{A}(x) + \mathrm{Id}\|$ on $\mathbb{R}^n$.

### 3. Compact-Embedding Direction and Operator Codomain in Subsection 2.1

- **Source statement (`arXiv:2412.05324v1`, Subsection 2.1, Theorems 2.9 & 2.10)**:
  The introductory paragraph writes that $\widetilde{X} \subseteq X$ is compactly embedded in $X$ while describing this as every bounded sequence in $X$ having a subsequence in $\widetilde{X}$ converging in $X$, and writes $\mathcal{A}(x) \in \mathcal{L}(X; Y)$ where the expressions $\mathcal{A}(x)\mathcal{F}(x_0)$ and $\mathcal{A}(x) + \mathrm{Id}_Y$ act on elements of $Y$.
- **Note**:
  In an infinite-dimensional Banach space such as $X = \ell^2(\mathbb{N})$, bounded sequences need not admit norm-convergent subsequences (`not_exists_subseq_convergent_lp_two_basis`), and if $\iota : \widetilde{X} \to X$ is a compact embedding into $X$, an affine map $\mathcal{F}(x) = x - y_0$ with $y_0 \in \overline{B}_1(0) \setminus \mathrm{range}(\iota)$ and $\mathcal{A}(x) = -\mathrm{Id}_X$ satisfies all assumptions while admitting no path in $\mathrm{range}(\iota)$ meeting the residual bound (`counterexample_reversed_compact_embedding_lp_two`). Placing the compact linear map in the forward direction $j : X \to \widetilde{X}$ (so bounded subsets of $X$ have precompact images in $\widetilde{X}$, along which $\mathcal{F}$ and $\mathcal{A}$ are continuous) and taking $\mathcal{A} : X \to \mathcal{L}(Y, Y)$ makes both the proof and the algebraic expressions $\mathcal{A}(x)\mathcal{F}(x_0)$ and $\mathcal{A}(x) + \mathrm{Id}_Y$ valid.
- **Formalized resolutions**:
  `BanachCore.lean` and `InfiniteDimWitness.lean` formalize Theorems 2.9 and 2.10 in this forward compact-map setting (`exists_lipschitz_path_norm_sub_le`, `exists_lipschitz_path_of_j_continuous_op`, `exists_approx_inverse_neg_slope_of_j_continuous_op`) and instantiate them on a non-affine quadratic perturbation on $X = \widetilde{X} = \ell^2(\mathbb{N})$ (`exists_nonlinear_lp_two_residual_path`, `exists_nonlinear_lp_two_approx_inverse`).

## Source & Attribution

- **Title**: *Residual Growth Control for General Maps and an Approximate Inverse Function Result*
- **Author(s)**: Mario Amrein
- **Copyright**: Copyright © 2024 Mario Amrein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05324 (`arXiv:2412.05324v1`, submitted 2024-08-30; manuscript dated June 27, 2024); DOI: https://doi.org/10.1007/s00013-024-02035-4; *Archiv der Mathematik* (2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2412_05324` and are exported via `Papers/arxiv_2412_05324.lean`. Every theorem and counterexample is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or `sorry`:

1. **ODE Motivation & Time Reparametrization (`Papers/arxiv_2412_05324/OdeMotivation.lean`)**:
   - Exact residual identities along trajectories of Davidenko's ODE $\dot{x}(t) = -[\mathcal{F}'(x(t))]^{-1}\mathcal{F}(x_0)$ and the continuous Newton ODE $\dot{z}(t) = -[\mathcal{F}'(z(t))]^{-1}\mathcal{F}(z(t))$.
   - Order-isomorphic time reparametrization $w(t) = 1 - \mathrm{e}^{-t}$ and $w^{-1}(s) = \ln(1 / (1 - s))$ conjugating solutions of Davidenko's method on $[0, 1)$ and continuous Newton's method on $[0, \infty)$.
   - Bochner-integral representation of the residual homotopy $H(x, t) = \mathcal{F}(x) - (1 - t)\mathcal{F}(x_0)$ and trajectory residual estimates for preconditioned flows $\dot{x}(t) = \mathcal{M}(x(t))\mathcal{F}(x_0)$ with $\mathcal{A}(u) = \mathcal{F}'(u)\mathcal{M}(u)$ and $\kappa = \sup_{u \in U} \|\mathcal{A}(u) + \mathrm{Id}_Y\|$.
2. **Banach-Space & Compact-Embedding Core (`Papers/arxiv_2412_05324/BanachCore.lean`)**:
   - Incremental open- and closed-ball residual step lemmas via supremum-attaining closed subsets of $[0, 1 - t]$.
   - Existence of $r$-Lipschitz residual-control paths $x : [0, 1] \to X$ inside $\overline{B}_r(x_0)$ satisfying $\|\mathcal{F}(x(t)) - (1 - t)\mathcal{F}(x_0)\| \le \kappa t \|\mathcal{F}(x_0)\|$ under an injective compact linear map $j : X \to \widetilde{X}$, constructed via dyadic piecewise-linear interpolants and Arzelà–Ascoli compactness.
   - Infinite-dimensional approximate inverse function theorems under negated right-hand slopes, subtracted-identity deviation constants, and two-sided line derivatives.
3. **Finite-Dimensional Euclidean & Matrix Results (`Papers/arxiv_2412_05324/EuclideanResults.lean`)**:
   - $L^2$ operator-norm ratio supremum characterization and `Matrix.toEuclideanCLM` norm bridges.
   - Finite-dimensional residual bounds, incremental step lemmas, Lipschitz homotopy paths, and approximate inverse function theorems for maps between canonical Euclidean spaces `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` and matrix-valued preconditioners `Matrix (Fin m) (Fin m) ℝ`.
   - Iterated residual sequences, compactness-based zero existence for bounded sequences when $\kappa < 1$, global continuous ray paths $x : [0, \infty) \to \mathbb{R}^n$, and a two-dimensional coupled nonlinear benchmark.
4. **Infinite-Dimensional Corollaries & $\ell^2(\mathbb{N})$ Witness (`Papers/arxiv_2412_05324/InfiniteDimWitness.lean`)**:
   - Automatic supremum attainment and self-contained path and approximate inverse corollaries for `j`-continuous operator families.
   - Concrete instantiation on the infinite-dimensional Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` using the compact diagonal operator $j(x)_n = 2^{-n} x_n$ and a non-affine quadratic perturbation with $\kappa = 1 / 4$, alongside counterexamples to the reversed compact-embedding direction.
5. **Sharpness Witnesses & Statement Discrepancies (`Papers/arxiv_2412_05324/Counterexamples.lean`)**:
   - Concrete one-dimensional Euclidean witnesses on `EuclideanSpace ℝ (Fin 1)` demonstrating the sign convention in the one-sided approximate inverse theorems and the distinction between local and global deviation constants in iterated residual decay. See `## Formalization Notes`.

## Source Correspondence

| Source (`arXiv:2412.05324v1`) | Lean Declarations (`Papers.arxiv_2412_05324`) |
|:--- |:--- |
| Section 1 | `davidenkoTime`, `davidenkoInvTime`, `davidenkoTimeOrderIso`, `davidenko_trajectory_eq`, `davidenko_one_eq_zero`, `continuousNewton_trajectory_eq`, `continuousNewton_of_davidenko`, `davidenko_of_continuousNewton` |
| Section 1 (`\label{eq:03}`–`\label{eq:general_path}`) | `residualHomotopy`, `residualDeviationSup`, `preconditioned_ode_integral_eq`, `preconditioned_ode_homotopy_integral_eq`, `norm_residualHomotopy_preconditioned_ode_le`, `norm_apply_one_preconditioned_ode_le`, `opNorm_euclidean_eq_sSup_div` |
| Section 2, Theorem 2.1 | `isGreatest_norm_add_id_closedBall_euclidean`, `exists_mem_closedBall_norm_le_euclidean`, `exists_mem_closedBall_norm_le_matrix` |
| Section 2, Corollary 2.2 | `exists_iterated_seq_prod_le_euclidean`, `exists_iterated_seq_pow_le_euclidean`, `counterexample_iterated_local_kappa` |
| Section 2, Corollary 2.3 (unlabelled) | `exists_zero_of_isBounded_seq_pow_le`, `exists_zero_of_iterated_seq_isBounded_euclidean` |
| Section 2, Theorem 2.4 | `exists_approx_inverse_neg_slope_euclidean`, `exists_approx_inverse_sub_id_euclidean`, `exists_approx_inverse_hasLineDerivAt_euclidean`, `counterexample_approx_inverse_unnegated_slope` |
| Section 2, Lemma 2.6 | `exists_closedBall_step_norm_le`, `exists_ball_step_norm_le`, `exists_ball_step_norm_le_euclidean` |
| Section 2, Theorem 2.5 | `exists_continuous_path_norm_sub_le_euclidean`, `exists_continuous_path_norm_sub_le_matrix`, `exists_continuous_path_residualHomotopy_le_euclidean` |
| Section 2, Corollary 2.7 (unlabelled) | `nonneg_and_exists_mem_closedBall_norm_le_euclidean` |
| Section 2, Corollary 2.8 (unlabelled) | `exists_ray_path_pow_le_euclidean`, `exists_zero_of_ray_path_isBounded_euclidean` |
| Subsection 2.1, Theorem 2.9 | `exists_lipschitz_path_norm_sub_le`, `exists_lipschitz_path_of_j_continuous_op`, `exists_nonlinear_lp_two_residual_path`, `counterexample_reversed_compact_embedding_lp_two` |
| Subsection 2.1, Theorem 2.10 | `exists_approx_inverse_neg_slope`, `exists_approx_inverse_sub_id`, `exists_approx_inverse_hasLineDerivAt`, `exists_nonlinear_lp_two_approx_inverse` |
| Section 3 | `residualHomotopy`, `residualHomotopy_self_zero` |
