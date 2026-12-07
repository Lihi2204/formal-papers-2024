# Finite Horizon Optimization: Framework and Applications (`arXiv:2412.21068`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Yushun Zhang, Dmitry Rybin, Zhi-Quan Luo, *Finite Horizon Optimization: Framework and Applications*, `arXiv:2412.21068` (2024).

All definitions, theorems, counterexamples, and amended statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) under `namespace Papers.arxiv_2412_21068` and exported via `Papers/arxiv-2412.21068.lean`.

## Formalization Notes

All items below refer to the compiled LaTeX source in `main.tex` (`arXiv:2412.21068`) and are accompanied by compiling counterexamples in `Papers/arxiv-2412.21068/ErrataCounterexamples.lean` (under standard Lean axioms, satisfying all standing LP hypotheses `IsStandingLPData`) and amended theorems in the main modules.

### 1. Strict Inequality `β > 2 / μ` Required at the Spectral Boundary

- **Source locations**: `main.tex:917` (Proposition 1), `main.tex:947` (Theorem 1), `main.tex:1008` (Lemma 1), `main.tex:1384` (Section 5.1, Baseline 2 `(b)`).
- **Note**: The paper states the standing condition $\beta \ge 2/\mu$. When $\beta = 2/\mu$ and a singular value attains $\sigma_i = \mu$, the eigenvalues collapse ($\lambda_+(\beta,\mu) = \lambda_-(\beta,\mu) = \mu$), the $2 \times 2$ block $B(\mu)$ has a nontrivial Jordan block and is not diagonalizable, and the denominator $\beta^2 \mu^2 - 4$ in $\gamma = 4 / (\beta^2 \mu^2 - 4)$ and $\lambda_{i,1} - \lambda_{i,2}$ vanishes.
- **Counterexamples**: `boundary_standing_lp`, `boundary_updateM_nilpotent_shift`, `boundary_not_diagonalizable`, and `boundary_eigen_collapse_and_gamma_denom` (at $m = n = 1$, $A = [1]$, $\mu = L = 1$, $\beta = 2$).
- **Amended formalization**: `lemma_M`, `prop_constant_lower_bound`, and `theorem1` assume strict inequality $2/\mu < \beta$.

### 2. Transposed $2 \times 2$ Block $B_i$ in Lemma 2

- **Source locations**: `main.tex:1038–1042` and `main.tex:1240–1253` (Lemma 2), compared with the column expansion in `main.tex:1232–1236`.
- **Note**: The column expansion $\Omega \Gamma x_{i,1} = \delta_{i,1} c_{i,1} x_{i,1} + \delta_{i,1} c_{i,2} x_{i,2}$ and $\Omega \Gamma x_{i,2} = \delta_{i,2} d_{i,1} x_{i,1} + \delta_{i,2} d_{i,2} x_{i,2}$ places $\delta_{i,1}$ in column 1 and $\delta_{i,2}$ in column 2 of the matrix $B_i$ satisfying $\Omega \Gamma X = X \mathrm{diag}(B_1, \dots, B_m, I)$. The displayed matrix $B_i$ in `main.tex:1039–1042` and `1241–1244` is the transpose of this coefficient matrix, placing $\delta_{i,1}$ across row 1 instead.
- **Counterexample**: `transposed_Bi_counterexample` (at $A = [1]$, $\beta = 4$, $T = 1$, $\eta = [1/2]$), showing $(X^{-1} \Gamma^\top \Gamma X)_{0,1} = -(2 + \sqrt{3})$ whereas the squared printed matrix `(paperB1 ...)^2` has $(0,1)$ entry $-(2 - \sqrt{3})$.
- **Amended formalization**: `blockBi`, `omega_gamma_mul_eigMatrix`, and `lemma_block_diag_gamma` in `SpectralBlocks.lean`.

### 3. Proposition 1 (Constant-Stepsize Lower Bound)

- **Source locations**: `main.tex:914–936` (Proposition 1 and its optimal constant stepsize and rate equations).
- **Discrepancies**:
  1. **Missing $1/T$ exponent (`main.tex:921`)**: The definition of $\eta^*$ in Proposition 1 omits the $1/T$ root on $\|(I - \eta M)^T (z^0 - z^*)\|_2 / \|z^0 - z^*\|_2$ (unlike Baseline 2 at `main.tex:1379`). Without the $1/T$ exponent, the $\limsup$ equals $0$ for every $\eta \in (0, 2/(\beta L^2))$, rendering $\arg\min_\eta$ non-unique (`prop_constant_missing_inv_T_exponent`).
  2. **Formula for $\eta^*$ (`main.tex:924`)**: The stated $\eta^* = (\lambda_+(L) + \lambda_-(\mu))^{-1}$ omits the factor $2$ and replaces $\lambda_-(\beta, L)$ with $\lambda_-(\beta, \mu)$. The true minimax asymptotic optimal stepsize is $2 / (\lambda_+(\beta, L) + \lambda_-(\beta, L)) = 2 / (\beta L^2)$ (`prop_constant_wrong_eta_star`).
  3. **Worst-case rate denominator (`main.tex:928`)**: Proposition 1 `(ii)` writes $\lambda_+(\beta, L) / \lambda_-(\beta, \mu)$ instead of $\lambda_+(\beta, L) / \lambda_-(\beta, L)$ (`prop_constant_wrong_lambda_minus_mu`).
- **Amended formalization**: `optConstStepsize`, `asympWorstRate`, `prop_constant_lower_bound_part_i`, `prop_constant_lower_bound_part_ii`, `prop_constant_lower_bound_worst_case`, and `prop_constant_lower_bound` in `ConstantLowerBound.lean`.

### 4. Theorem 1 (Finite-Horizon Upper Bound), Step 4, and SDP Factorization

- **Source locations**: `main.tex:944–958` (Theorem 1 and its finite-horizon rate equations), `main.tex:1113–1116` (Step 4), `main.tex:796` (Step 2 `(b)`), and `main.tex:878` (Algorithm 1 polynomial factorization).
- **Discrepancies**:
  1. **$\lambda_-(\beta, \mu)$ vs $\lambda_-(\beta, L)$ in Theorem 1 (`main.tex:950`)**: Using $\lambda_+(\beta, L) / \lambda_-(\beta, \mu)$ instead of $\lambda_+(\beta, L) / \lambda_-(\beta, L)$ produces a rate bound strictly smaller than the true minimax contraction at $\mu = 1, L = 2, \beta = 2 + 10^{-10}, T = 61$ (`theorem1_wrong_lambda_minus_mu`).
  2. **Instance-dependent $\kappa(M)$ phrasing in Theorem 1 (`main.tex:955–957`)**: Interpreting $\kappa$ as the condition number of an individual matrix $M$ while optimizing a single worst-case schedule over $\sigma(A) \subseteq [\mu, L]$ fails at $T = 2, \mu = 1, L = 100, \beta = 4$ across $A \in \{[1], [10], [100]\}$ (`theorem1_instance_kappa_impossible`); the uniform bound holds with $\kappa_{\max} = \lambda_+(\beta, L) / \lambda_-(\beta, L)$.
  3. **Omitted factor $2$ in Step 4 `(c)` (`main.tex:1114–1116`)**: $T_T((\kappa+1)/(\kappa-1))^{-1}$ is bounded above by $2 ((\sqrt{\kappa}-1)/(\sqrt{\kappa}+1))^T$, not $((\sqrt{\kappa}-1)/(\sqrt{\kappa}+1))^T$; at $T = 1, \kappa = 4$, $3/5 > 1/3$ (`missing_factor_two_chebyshev_bound`).
  4. **Real vs complex polynomial roots (`main.tex:796`, `878`)**: Minimizing $\|I + \sum_{k=1}^T a_k B(\sigma)^k\|_{\mathrm{op}}$ over real coefficients $(a_1, \dots, a_T) \in \mathbb{R}^T$ is strictly looser than minimizing over real stepsizes $(\eta_1, \dots, \eta_T) \in \mathbb{R}^T$: for $T = 2, \mu = 1, L = 2, \beta = 4$, the coefficients $a = (-3/25, 19/2500)$ have complex roots ($a_1^2 - 4 a_2 < 0$) and achieve $\sup_{\sigma \in [1, 2]} \|P(\sigma)\|_{\mathrm{op}} < 1$ (`nonreal_roots_polyBlockMatrix_lt_one`), whereas every real stepsize pair $\eta \in \mathbb{R}^2$ has $\max_{\sigma \in \{1, 2\}} \|(I - \eta_2 B(\sigma))(I - \eta_1 B(\sigma))\|_{\mathrm{op}} \ge 1$ (`real_stepsize_max_blockB_ge_one`).
- **Amended formalization**: `FinHorizonChebBound`, `theorem1_chebyshev`, `theorem1_minimax_stepsize`, `theorem1_sdp_polynomial`, and `theorem1` in `ConvergenceRates.lean` (plus `inv_T_eval_kappa_ratio_le` and `lt_inv_T_eval_kappa_ratio` in `ChebyshevOpt.lean`).

### 5. Additional Formulation, Projection, Equioscillation, and Toy LP Notes

- **Positive-part shift in the primal update identity (`main.tex:524–525`, step `(i)`)**: $(u)^+ - x^* = (u - x^*)^+$ fails when $x^*_i > 0$ and $u_i < x^*_i$ (`posPartVec_sub_counterexample` at $u = [-1]$, $x^* = [1]$); the exact projected error identity on the active region is `primalDualStep_sub_kkt_diag` in `Formulation.lean`.
- **Expected random-projection expansion (`main.tex:641–645`, Section 2.2)**: Expanding $\prod_{t=1}^T (I - \eta_t M - p_{\mathrm{proj}} (\tilde{I} - \eta_t \tilde{M}))$ produces alternating signs $(-p_{\mathrm{proj}})^k$ rather than $+p_{\mathrm{proj}}^k$, and the quadratic sum ranges over $1 \le i < j \le T$ rather than $1 \le i, j \le T$ (`expected_product_sign_and_quad_counterexample`); exact expansions are `projExpected_prod_expansion` and `projExpected_prod_powersetCard_expansion` in `Formulation.lean`.
- **Section 5.1 toy LP multiplier sign (`main.tex:1350`)**: Under the paper's Lagrangian $\mathcal{L}_\beta(x, y) = c^\top x + y^\top(Ax - b) + \frac{\beta}{2}\|Ax - b\|_2^2$ with $c = A = 1, b = 200$, stationarity $c + A^\top y^* = 0$ gives $(x^*, y^*) = (200, -1)$ rather than $(200, 1)$ (`toy_lp_multiplier_sign_counterexample`, repaired by `toy_isEqKKTSol` and `toy_isKKTSol`).
- **Chebyshev equioscillation ordering (`main.tex:1296–1304`, Proposition 3)**: Defining $x_k = \cos(k\pi/t)$ gives a strictly decreasing sequence with $T_t(x_k) = (-1)^k$, whereas an increasing sequence $x_0 < \dots < x_t$ via $-\cos(k\pi/t)$ satisfies $T_t(x_k) = (-1)^{t - k}$ (`chebyshev_equi_sign_and_order_counterexample`, repaired by `prop_chebyshev_equi_cos` and `prop_chebyshev_equi`).
- **Young's stepsize indexing (`main.tex:278`, Section 1.2, Example 1)**: With zero-based $t \in \{0, \dots, T-1\}$, $(t - 1/2)\pi/T$ repeats the cosine magnitude at $t = 0$ and $t = 1$ when $T = 2$ (`young_stepsize_index_counterexample`); the symmetric Chebyshev roots correspond to $(t + 1/2)\pi/T$ (`ChebyshevOpt.lean`).

## Source & Attribution

- **Title**: *Finite Horizon Optimization: Framework and Applications*
- **Author(s)**: Yushun Zhang, Dmitry Rybin, Zhi-Quan Luo
- **Copyright**: Copyright © 2024 Yushun Zhang, Dmitry Rybin, Zhi-Quan Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.21068 (`arXiv:2412.21068v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, formulation, lemma, proposition, theorem, and analytical Section 5.1 toy LP calculation in `arXiv:2412.21068` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Formulation.lean`)**: standard-form LP augmented Lagrangian, primal–dual KKT predicates (`IsEqKKTSol`, `IsKKTSol`) connected to `LinearProgramming.IsPrimalOptimal` / `IsDualOptimal`, primal–dual error recursions (unprojected and diagonal-projected), Bernoulli random-projection expectation and `p_proj` powerset expansion (derived in the source paper before specializing its convergence proofs to the unprojected update), orthogonal SVD `2 × 2` block-diagonalization `M = Q Λ Qᵀ` (`m ≤ n`), and exact equivalence between `2 × 2` matrix-polynomial operator-norm bounds and `4 × 4` LMIs.
- **Section 3 & 4.1 (`ConstantLowerBound.lean`)**: existence of equality-constrained KKT solutions from `b ∈ range A` and `c ∈ range Aᵀ`, instance condition number `condNumberM`, and the repaired asymptotic constant-stepsize optimal stepsize (`2 / (β L²)`) and worst-case lower bound (`prop_constant_lower_bound`).
- **Section 3 & 4.2 (`ConvergenceRates.lean`)**: repaired finite-horizon Chebyshev, real-stepsize minimax (`worstNonProjContraction`), and continuous `4 × 4` LMI SDP (`sdpInfVal`) convergence bounds (`theorem1_chebyshev`, `theorem1_minimax_stepsize`, `theorem1_sdp_polynomial`, `theorem1`), together with the joint Section 5.1 toy LP convergence witness (`toy_lp_convergence_witness`).
- **Section 4.3–4.4 (`ChebyshevOpt.lean`, `SpectralBlocks.lean`)**: spectral eigenvalue functions (`eigPlus`, `eigMinus`, `gammaConst`), Chebyshev equioscillation (`prop_chebyshev_equi`), Chebyshev minimax polynomial optimality (`prop_chebyshev_minimax`), hyperbolic rate bounds (`inv_T_eval_kappa_ratio_le`, `lt_inv_T_eval_kappa_ratio`), explicit eigendecomposition of `M` (`lemma_M`), `2 × 2` block-diagonalization of `Γᵀ Γ` (`lemma_block_diag_gamma`), and the Step 3 Rayleigh-quotient / KKT-distance bound (`eq_gamma_upper_bound_dist_kkt`).
- **Statement Discrepancies (`ErrataCounterexamples.lean` & `## Formalization Notes`)**: compiling Lean counterexamples on genuine matrix and LP instances satisfying all standing assumptions of the paper (including the non-real-root obstruction `nonreal_roots_polyBlockMatrix_lt_one` for the `4 × 4` LMI polynomial factorization in Algorithm 1), paired with amended statements.
- **Empirical Solver & Benchmark Notes**: Section 5.2 (Netlib benchmark tables and figures), Appendix `additional_experiments.tex` (Figure 7 curves), and the `cvxpy`/`SCS`/`scipy` numerical discretization (Section 2.2, discretized 4x4 SDP) and companion-matrix root-extraction solver steps (Algorithm 1) present empirical numerical experiments and plots containing no additional mathematical theorems beyond the formalized continuous theory; for inequality-constrained iterates (Section 2.2, projected minimax formulation), the source paper proves its Section 3–4 convergence guarantees for the unprojected / equality-constrained update after deriving the Section 2 expectation decomposition formalized in `Formulation.lean`.

## Module Architecture & Source Mapping

| Module | Source sections / statements | Main formalizations |
|:--- |:--- |:--- |
| `Formulation.lean` | Sec. 2 (standard-form LP, matrix `M`, primal update, expected product, block-diagonalization, 4x4 SDP), Sec. 5.1 toy LP | `IsEqKKTSol`, `IsKKTSol`, `updateM`, `blockB`, `projExpected_prod_powersetCard_expansion`, `svdBlockQ`, `updateM_eq_svdBlockQ_mul`, `posSemidef_lmi4x4Poly_iff_opNorm_le`, `toy_isKKTSol` |
| `ChebyshevOpt.lean` | Sec. 4.3–4.4 (eigenvalues of `M`, Proposition 3 equioscillation, Proposition 2 minimax, Step 4) | `eigPlus`, `eigMinus`, `gammaConst`, `prop_chebyshev_equi`, `prop_chebyshev_minimax`, `T_eval_kappa_ratio`, `inv_T_eval_kappa_ratio_le`, `lt_inv_T_eval_kappa_ratio` |
| `SpectralBlocks.lean` | Sec. 4.3–4.4 (Lemma 1, Lemma 2, eigenvalues of `B_i^2`, Step 3 norm bound) | `eigMatrix`, `lemma_M`, `kktClosestProj`, `omegaMatrix`, `blockBi`, `lemma_block_diag_gamma`, `charpoly_blockBi_sq`, `eq_gamma_upper_bound`, `eq_gamma_upper_bound_dist_kkt` |
| `ConstantLowerBound.lean` | Sec. 3 & 4.1 (equality-constrained LP, Proposition 1) | `exists_isEqKKTSol_of_mem_range`, `optConstStepsize`, `orthKerWorstRatio`, `asympWorstRate`, `prop_constant_lower_bound_part_i`, `prop_constant_lower_bound_part_ii`, `prop_constant_lower_bound` |
| `ConvergenceRates.lean` | Sec. 3 & 4.2 (Theorem 1, finite-horizon rate), Sec. 5.1 (toy LP) | `chebStepsize`, `theorem1_chebyshev`, `theorem1_minimax_stepsize`, `theorem1_sdp_polynomial`, `theorem1`, `toy_rate_comparisons`, `toy_lp_convergence_witness` |
| `ErrataCounterexamples.lean` | Discrepancies across Sec. 1, 2.2, 3, 4.1–4.4, 5.1 | `boundary_not_diagonalizable`, `transposed_Bi_counterexample`, `prop_constant_wrong_eta_star`, `theorem1_wrong_lambda_minus_mu`, `nonreal_roots_polyBlockMatrix_lt_one`, and 10 further disproofs |

## Verification

All modules compile cleanly with zero `sorry`s, pass `runLinter`, `module-system`, and axiom audits (`Papers.arxiv_2412_21068` depends solely on standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).
