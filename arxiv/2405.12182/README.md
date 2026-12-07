# Nearest Neighbors GParareal (`arXiv:2405.12182`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **Nearest Neighbors GParareal (`nnGParareal`)** from:

> Guglielmo Gattiglio, Lyudmila Grigoryeva, and Massimiliano Tamborrino, *"Nearest Neighbors GParareal: Improving Scalability of Gaussian Processes for Parallel-in-Time Solvers"*, `arXiv:2405.12182`, *SIAM Journal on Scientific Computing* (2025), DOI: `10.1137/24m1663648`.

## Formalization Notes

**Source**: Guglielmo Gattiglio, Lyudmila Grigoryeva, and Massimiliano Tamborrino, *"Nearest Neighbors GParareal: Improving Scalability of Gaussian Processes for Parallel-in-Time Solvers"*, `arXiv:2405.12182v2` (`https://arxiv.org/abs/2405.12182`, DOI: `https://doi.org/10.1137/24m1663648`).

During the Lean 4 formalization of the source archive, three minor statement discrepancies in `nngpara.tex` involving the Gaussian process regularization nugget $\sigma_{\mathrm{reg}}^2$ were identified, paired with compiling genuine-carrier counterexamples in `Papers/arxiv_2405_12182/Errata.lean`, and resolved by proving both the noiseless ($\sigma_{\mathrm{reg}}^2 = 0$) and regularized ($\sigma_{\mathrm{reg}}^2 \ge 0$) formulations under standard Lean axioms.

---

### 1. Nugget Regularization Bias in Local GP Consistency (`nngpara.tex:386-394`, Theorem 4.2)

- **Compiled statement**: Theorem 4.2 (`nngpara.tex:386-394`, following Definition 4.1 on RKHS and adapted from Wu and Schaback (1993), *Local error estimates for radial basis function interpolation of scattered data*, IMA J. Numer. Anal. 13(1):13--27, Theorem 5) states that for the squared-exponential kernel Equation (3.3), $f = \mathscr{F} - \mathscr{G} \in H_{\mathcal{K}}(\mathcal{U})$, $\widehat{f} = \widehat{f}_{\mathrm{nnGPara}}$, and given $\delta > 0$, there exists $C > 0$ such that
  $$\|f(\boldsymbol{U}') - \widehat{f}(\boldsymbol{U}')\| \le C \, d_\delta(\boldsymbol{U}') \, \|f\|_{H_{\mathcal{K}}(\mathcal{U})} \qquad \forall \boldsymbol{U}' \in \mathcal{U}.$$
- **Context**: In Section 3 (`nngpara.tex:93-129`, Equation (3.6)), Table 1 (`nngpara.tex:141-162`), and Section 4.2 Step 3 (`nngpara.tex:233-238`), the GP and `nnGParareal` posterior mean predictors invert $\mathcal{K}(\boldsymbol{U}, \boldsymbol{U}) + \sigma_{\mathrm{reg}}^2 \mathbb{I}$ with a nugget/jitter parameter $\sigma_{\mathrm{reg}}^2$, whereas Wu and Schaback (1993, Theorem 5) applies to exact noiseless radial basis function interpolation ($\sigma_{\mathrm{reg}}^2 = 0$). When $\sigma_{\mathrm{reg}}^2 > 0$, the posterior mean performs Tikhonov-regularized kernel ridge regression and incurs a non-zero shrinkage bias even at observed data points where $d_\delta(\boldsymbol{U}') = 0$ (or as $\delta \to 0$, as invoked in `nngpara.tex:449-453`).
- **Counterexamples (`Papers.arxiv_2405_12182.Errata`)**:
  - `errata_thm4_2_false_of_pos_reg`: on the two-point subset $\mathcal{U} = \{0, e_0\} \subseteq [-1, 1]$ (`unitHypercube 1`) with $\sigma_{\mathrm{o}}^2 = 1$, $\sigma_{\mathrm{i}}^2 = 2$, $\sigma_{\mathrm{reg}}^2 > 0$, $f(u) = \Delta t^2 \mathcal{K}(u, 0) e_0 \in H_{\mathcal{K}}(\mathcal{U})$, and sample $x_0 = 0$, every $\delta \in (0, 1)$ satisfies $d_\delta(0) = 0$, whereas $\|f(0) - \widehat{f}_{\mathrm{nnGPara}}(0)\| = \Delta t^2 \sigma_{\mathrm{reg}}^2 / (1 + \sigma_{\mathrm{reg}}^2) > 0$.
  - `errata_thm4_2_no_delta_uniform_const_on_unitHypercube`: on the full continuum hypercube $\mathcal{U} = [-1, 1]$ (`unitHypercube 1`) with $\sigma_{\mathrm{reg}}^2 > 0$, no $\delta$-independent constant $C > 0$ can satisfy the homogeneous bound across all $\delta > 0$ and $\boldsymbol{U}' \in [-1, 1]$.
- **Formalized repairs (`Papers.arxiv_2405_12182.LocalConsistency`)**:
  - `nngp_consistency_zero_reg` and `exists_nngp_consistency_zero_reg`: prove the exact homogeneous bound of Theorem 4.2 with explicit constant $C = \sqrt{2 \sigma_{\mathrm{o}}^2 / \sigma_{\mathrm{i}}^2} > 0$ when $\sigma_{\mathrm{reg}}^2 = 0$ and the $m$ selected neighbor inputs are pairwise distinct (guaranteed automatically by deduplicated state selection `dedupNngpSelector` when $m \le |\mathcal{U}_k|$).
  - `nngp_consistency_reg` and `nngp_consistency_pos_reg`: prove the sharp Tikhonov-regularized bound for all $\sigma_{\mathrm{reg}}^2 \ge 0$:
    $$\|f(\boldsymbol{U}') - \widehat{f}_{\mathrm{nnGPara}}(\boldsymbol{U}')\| \le \left(\sqrt{\frac{2 \sigma_{\mathrm{o}}^2}{\sigma_{\mathrm{i}}^2}} \, d_\delta(\boldsymbol{U}') + \sqrt{\sigma_{\mathrm{reg}}^2}\right) \|f\|_{H_{\mathcal{K}}(\mathcal{U})}.$$

---

### 2. Nugget Floor in Multi-Iteration `nnGParareal` Error Bound (`nngpara.tex:408-417`, Theorem 4.3)

- **Compiled statement**: Under Assumptions 1--4 and the conditions of Theorem 4.2, Theorem 4.3 (`nngpara.tex:408-417`) bounds the trajectory error $E_i^k = \|\boldsymbol{U}_i - \boldsymbol{U}_i^k\|$ for $k + 1 \le i \le N$ by the homogeneous binomial sum
  $$E_i^k \le \gamma \eta^k \sum_{l=0}^{i - k - 1} \binom{l + k}{l} (\alpha + \beta + \eta)^l,$$
  setting the inhomogeneous floor parameter $\Lambda = 0$ when invoking Lemma B.1 of Pentland et al. (2022) (`nngpara.tex:463`). (Note also the minor index typo `n-k-1` for `i-k-1` in the display `nngpara.tex:411`, clarified as $n = i$ in `nngpara.tex:463`.)
- **Context**: As in Item 1, setting $\Lambda = 0$ holds in the noiseless RBF interpolation limit ($\sigma_{\mathrm{reg}}^2 = 0$). When $\sigma_{\mathrm{reg}}^2 > 0$, each predictor-corrector step inherits an additive $O(\sqrt{\sigma_{\mathrm{reg}}^2} \|f\|_{H_{\mathcal{K}}(\mathcal{U})})$ regularization term, so at $k = 1, i = 2$ ($k + 1 \le i \le N$) an order-$p$ coarse solver with $\|f\|_{H_{\mathcal{K}}(\mathcal{U})} = \Theta(\Delta t^{p+1})$ exhibits $E_2^1 = \Theta(\Delta t^{p+1})$ while $\gamma \eta = \Theta(\Delta t^{2p+2})$.
- **Counterexamples (`Papers.arxiv_2405_12182.Errata`)**:
  - `errata_thm4_3_false_of_pos_reg`: for the non-stationary smooth 1D autonomous ODE $u'(t) = e_0 \ne 0$ on `StateSpace 1` with $N = 2$, $m = 1$, $p = 1$, $\Delta t = 1/10$, $C_1 = C_2 = C_3 = 1$, $\boldsymbol{\theta} = (\sigma_{\mathrm{i}}^2, \sigma_{\mathrm{o}}^2, \sigma_{\mathrm{reg}}^2) = (2, 1, 1)$, and Euclidean nearest-neighbor selection, all standing hypotheses hold simultaneously while the homogeneous bound at $(k, i) = (1, 2)$ with $C = \sqrt{2 \sigma_{\mathrm{o}}^2 / \sigma_{\mathrm{i}}^2} = 1$ gives $1/5000 < 1/200 \le E_2^1$.
  - `errata_thm4_3_false_for_any_const_of_pos_reg`: for every $\Delta t$-independent constant $C > 0$, choosing $\Delta t = \min(1/10, 1/(4C + 1)) \in (0, 1/10]$ yields $\gamma \eta = 2 C \Delta t^4 < \frac{1}{2} \Delta t^2 \le E_2^1$ under all standing hypotheses.
- **Formalized repairs (`Papers.arxiv_2405_12182.ErrorAnalysis`)**:
  - `nngParareal_error_bound_zero_reg` and `nngParareal_error_bound_zero_reg_dedup`: prove both finite-step exactness ($E_i^k = 0$ for $i \le k \le N$) and the exact homogeneous binomial bound of Theorem 4.3 for $k + 1 \le i \le N$ when $\sigma_{\mathrm{reg}}^2 = 0$ on distinct $m$-neighbor subsets (with `nngParareal_error_bound_zero_reg_dedup` discharging pairwise distinctness automatically via `dedupNngpSelector` whenever the initial coarse sweep visits at least $m$ distinct states).
  - `nngParareal_error_bound_reg`: proves the general inhomogeneous recurrence bound (`NumericalAnalysis.pararealRecurrenceBound` with $\Lambda = \sqrt{\sigma_{\mathrm{reg}}^2} \|f\|_{H_{\mathcal{K}}(\mathcal{U})}$) for all $\sigma_{\mathrm{reg}}^2 \ge 0$, reducing to `nngParareal_error_bound_zero_reg` at $\sigma_{\mathrm{reg}}^2 = 0$.

---

### 3. Unregularized Determinant in the GParareal Marginal Log-Likelihood (`nngpara.tex:120-123`, Equation (3.8))

- **Compiled display**: Equation (3.8) (`nngpara.tex:120-123`) writes the GParareal marginal log-likelihood objective for coordinate $s$ as
  $$\log p(\mathcal{Y}_s \mid U, \boldsymbol{\theta}_s) \propto -\mathcal{Y}_s^\top (\mathcal{K}_{\boldsymbol{\theta}_s}(U, U) + \sigma_{\mathrm{reg}, s}^2 \mathbb{I}_{Nk})^{-1} \mathcal{Y}_s - \log \det(\mathcal{K}_{\boldsymbol{\theta}_s}(U, U)),$$
  omitting $+\,\sigma_{\mathrm{reg}, s}^2 \mathbb{I}_{Nk}$ inside $\log \det(\cdot)$.
- **Context**: Because every GParareal iteration $j \ge 0$ starts at the fixed initial value $\boldsymbol{U}_0^j = \boldsymbol{u}_0$ (`nngpara.tex:48, 108`), for all $N \ge 1$ and $k \ge 2$ the accumulated input dataset $\mathcal{D}_k$ contains the duplicate input $\boldsymbol{U}_0^0 = \boldsymbol{U}_0^1 = \boldsymbol{u}_0$ in two distinct rows, making $\mathcal{K}_{\boldsymbol{\theta}_s}(U, U)$ singular ($\det \mathcal{K}_{\boldsymbol{\theta}_s}(U, U) = 0$) whereas $\det(\mathcal{K}_{\boldsymbol{\theta}_s}(U, U) + \sigma_{\mathrm{reg}, s}^2 \mathbb{I}_{Nk}) > 0$ for $\sigma_{\mathrm{reg}, s}^2 > 0$.
- **Counterexample and formalization**:
  - `det_gpCovMatrix_datasetInput_eq_zero`, `det_gpCovMatrix_gpararealTraj_eq_zero` (`Papers.arxiv_2405_12182.PredictorCorrector`), and `errata_eq3_8_det_gpCovMatrix_zero` (`Papers.arxiv_2405_12182.Errata`) prove that $\det \mathcal{K}(U, U) = 0$ and $\det(\mathcal{K}(U, U) + \sigma_{\mathrm{reg}}^2 \mathbb{I}_{Nk}) > 0$ for every GParareal trajectory with $N \ge 1$, $k \ge 2$, and $\sigma_{\mathrm{reg}}^2 > 0$.
  - `gpLogLikObjective` (`Papers.arxiv_2405_12182.Defs`) uses the standard Gaussian marginal log-likelihood term $-\log \det(\mathcal{K}(U, U) + \sigma_{\mathrm{reg}}^2 \mathbb{I})$.

## Source & Attribution

- **Title**: *Nearest Neighbors GParareal: Improving Scalability of Gaussian Processes for Parallel-in-Time Solvers*
- **Author(s)**: Guglielmo Gattiglio, Lyudmila Grigoryeva, Massimiliano Tamborrino
- **Copyright**: Copyright © 2025 Guglielmo Gattiglio, Lyudmila Grigoryeva, Massimiliano Tamborrino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12182 (`arXiv:2405.12182`); DOI: https://doi.org/10.1137/24m1663648; *SIAM Journal on Scientific Computing* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  1. **Predictor-corrector PinT framework & GP/nnGP surrogates** (Sections 1--3, 4.1--4.3, Appendices B, C, I): Euclidean vs. $\ell_\infty$ state-space norm equivalence, $[-1, 1]^d$ coordinate rescaling and IVP conjugation, sub-interval classical IVP gluing, Parareal / GParareal / $m$-NN Parareal / `nnGParareal` trajectory recurrences, prefix freezing after sequential convergence, finite-step exactness ($k = N$), strict positive definiteness of squared-exponential and compositional space-time kernels, posterior variance bounds, jitter spectral condition-number monotonicity, order-statistic Lipschitz error bounds for $m$-NN Parareal, and tie-breaking / $m = 2$ vs. $m = 1$ witnesses.
  2. **Computational complexity & parallel speed-up** (Section 4.5): closed-form parallel runtime and speed-up identities, Amdahl-type upper bounds ($S_{\mathrm{alg}} \le N / K_{\mathrm{alg}}$), monotonicity in coarse-solver and surrogate costs, strict decay of the per-iteration `nnGParareal` worker pool $(N - k)$, and asymptotic Big-O complexity separating cubic-per-dataset GParareal ($O(N^3 k^4)$, or $O(N^7)$ when $k \asymp N$) from log-linear `nnGParareal` ($O(N k^2 \log(N k))$), with asymptotic cost ratio tending to $0$.
  3. **RKHS local consistency & multi-iteration `nnGParareal` error analysis** (Section 4.6): scattered-data global fill distance $h_{\mathcal{D}}$ and local observation density $d_\delta(\boldsymbol{U}')$, hypercube compactness and convexity, autonomous exact flow propagators and $\mathcal{C}^\infty$ order-$p$ local truncation Lipschitz bounds, index-level and deduplicated distinct-state $m$-nearest-neighbor selection (`dedupNngpSelector`) and previous-iterate inclusion criteria, canonical Kolmogorov RKHS identification of scalar GP posterior mean with `RKHS.regNodalInterpolant`, Wu--Schaback local fill-distance consistency bounds (`nngp_consistency_zero_reg` and Tikhonov-regularized `nngp_consistency_reg`), multi-iteration `nnGParareal` error bounds (`nngParareal_error_bound_zero_reg`, `nngParareal_error_bound_zero_reg_dedup`, and `nngParareal_error_bound_reg`), and a joint intended-domain non-vacuity witness on `StateSpace 2`.
  4. **Benchmark ODE and PDE dynamical systems** (Section 5 & Appendices A, H): mathematical definitions and structural properties of all benchmark systems in the paper — non-autonomous Hopf bifurcation and its autonomous polar-coordinate lift, Thomas labyrinth cyclic symmetry and global Lipschitz bound, FitzHugh--Nagumo ODE and semi-discrete 2D reaction-diffusion PDE, Rössler, Brusselator unique equilibrium, Lorenz $\mathbb{Z}_2$ symmetry, double pendulum denominator positivity, mass-conserving semi-discrete viscous Burgers' equation, and the closed-form analytical solution of the 1D Heat boundary-initial value problem.
- **Empirical experiments outside formal theorem scope**: Empirical wall-clock timings, HPC processor benchmarks, hyperparameter random-start tables, and numerical trajectory plots in Section 5 and Appendices D--G report floating-point experiments rather than mathematical theorems and are outside formal proof scope.
- **Statement repairs**: Three minor nugget-regularization discrepancies in Equation (3.8), Theorem 4.2, and Theorem 4.3 are documented with compiling genuine-carrier counterexamples in `## Formalization Notes` and `Papers/arxiv_2405_12182/Errata.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2405_12182.lean` | Top-level umbrella exporting `Papers.arxiv_2405_12182`. |
| `Papers/arxiv_2405_12182/Defs.lean` | Core carriers, IVP predicate, Parareal / GParareal / $m$-NN / `nnGParareal` recurrences, GP/nnGP predictors, space-time kernel, and parallel speed-up definitions. |
| `Papers/arxiv_2405_12182/PredictorCorrector.lean` | Coordinate normalization, IVP gluing, predictor-corrector properties, GP positivity, posterior variance, jitter conditioning, $m$-NN Parareal, and space-time kernel theorems. |
| `Papers/arxiv_2405_12182/Complexity.lean` | Parallel runtime and speed-up identities, Amdahl bounds, active-pool decay, and asymptotic Big-O scaling of GParareal vs. `nnGParareal`. |
| `Papers/arxiv_2405_12182/BenchmarkModels.lean` | Benchmark ODEs and semi-discrete PDEs (Hopf, Thomas, FitzHugh--Nagumo ODE/PDE, Rössler, Brusselator, Lorenz, double pendulum, viscous Burgers') and exact 1D Heat PDE solution. |
| `Papers/arxiv_2405_12182/LocalConsistency.lean` | Global fill distance, local observation density, hypercube geometry, deduplicated $m$-NN selection, Kolmogorov RKHS bridge, and local GP consistency bounds. |
| `Papers/arxiv_2405_12182/ErrorAnalysis.lean` | Autonomous flow propagators, smooth order-$p$ truncation Lipschitz bounds, multi-iteration `nnGParareal` error bounds, and joint non-vacuity witness on `StateSpace 2`. |
| `Papers/arxiv_2405_12182/Errata.lean` | Compiling genuine-carrier counterexamples for Equation (3.8), Theorem 4.2, and Theorem 4.3 when $\sigma_{\mathrm{reg}}^2 > 0$. |
