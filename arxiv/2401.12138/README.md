# Formalization of `arXiv:2401.12138`: *Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models for Equations with Gradient Structure*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled mathematical statement discrepancies and formalization notes encountered when formalizing Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models for Equations with Gradient Structure*, `arXiv:2401.12138v2` (`manuscript_R1.tex`, compiled text strictly before `\end{document}` at line 1907) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All counterexamples below are proved in Lean 4 on genuine canonical matrix and Euclidean spaces satisfying every standing and local hypothesis of the corresponding source statement.

---

### 1. Section 3.2, Equation (17) (`manuscript_R1.tex`, lines 599–608): Regularization Constant $\alpha$ for General Hermitian $\mathbf{M}$

#### Compiled source statement (`arXiv:2401.12138`)

In *GP-OpInf-P*, Equation (17) defines the regularization shift for $\mathbf{M} = \mathbf{F}_r \mathbf{F}_r^\intercal$ (noting at line 569 that numerical errors can introduce small negative eigenvalues in $\mathbf{F}_r \mathbf{F}_r^\intercal$) as

$$\epsilon = \begin{cases} \max(c_0,\, \alpha |\min(\lambda(\mathbf{F}_r\mathbf{F}_r^\intercal))|) & \text{if } \min(\lambda(\mathbf{F}_r\mathbf{F}_r^\intercal)) \le c_0, \\ 0 & \text{otherwise}, \end{cases}$$

with a small positive constant $c_0 > 0$ and "a positive constant $\alpha$" (`manuscript_R1.tex`, lines 600–608), to prevent eigenvalues of $\mathbf{F}_r\mathbf{F}_r^\intercal + \epsilon \mathbf{I}$ from being non-positive.

#### Note

- When $\mathbf{M}$ is genuinely positive semi-definite (exact $\mathbf{F}_r \mathbf{F}_r^\intercal$), any $c_0 > 0$ and $\alpha \ge 0$ already ensure $\mathbf{M} + \epsilon \mathbf{I} \succ 0$ (`Papers.arxiv_2401_12138.posDef_add_epsilonReg_of_posSemidef`).
- However, in the perturbed setting described at lines 569 and 599 where $\mathbf{M}$ is symmetric/Hermitian with a negative minimum eigenvalue $\lambda_{\min}(\mathbf{M}) < 0$, taking $0 < \alpha \le 1$ (for instance $\alpha = 1$) and $c_0 \le \alpha |\lambda_{\min}(\mathbf{M})|$ yields $\lambda_{\min}(\mathbf{M}) + \epsilon = \lambda_{\min}(\mathbf{M}) + \alpha (-\lambda_{\min}(\mathbf{M})) \le 0$, so $\mathbf{M} + \epsilon \mathbf{I}$ fails to be positive definite. Strictly positive definiteness for arbitrary Hermitian matrices with negative eigenvalues requires $\alpha > 1$ (matching the paper's numerical choice $\alpha = 2$ in Section 5).

#### Counterexample and amended statements

- **Counterexamples (`Papers/arxiv-2401.12138/ConservativeRegularization.lean` & `Papers/arxiv-2401.12138/ConservativeOptWitnesses.lean`)**:
  - `Papers.arxiv_2401_12138.not_posDef_add_epsilonReg_of_neg_eigenvalue` proves that whenever $\lambda_{\min}(\mathbf{M}) < 0$, $\alpha \le 1$, and $0 \le c_0 \le \alpha |\lambda_{\min}(\mathbf{M})|$, the shifted matrix $\mathbf{M} + \epsilon \mathbf{I}$ is not positive definite.
  - `Papers.arxiv_2401_12138.epsilonReg_alpha_one_not_posDef_witness_fin_two` constructs `M = Matrix.diagonal ![-1, 2]` with `c₀ = 1 / 2`: at `alpha = 1`, `epsilonReg M hM 1 (1 / 2) = 1` and `M + epsilonReg M hM 1 (1 / 2) • 1` is not positive definite, whereas at `alpha = 3 / 2 > 1` it is positive definite.
- **Amended statements (`Papers/arxiv-2401.12138/ConservativeRegularization.lean`)**:
  - `Papers.arxiv_2401_12138.posDef_add_epsilonReg_of_posSemidef` proves `(M + epsilonReg M hM.isHermitian alpha c0 • 1).PosDef` for any positive semi-definite `M` and `0 < c0`.
  - `Papers.arxiv_2401_12138.posDef_add_epsilonReg_of_one_lt_alpha` proves `(M + epsilonReg M hM alpha c0 • 1).PosDef` for any Hermitian `M` when `0 < c0` and `1 < alpha`.

---

### 2. Section 3.2, Equation (19) (`manuscript_R1.tex`, lines 642–647): Dropped Transpose in the Negated-Transposed Lyapunov Equation

#### Compiled source statement (`arXiv:2401.12138`)

Starting from $\mathbf{F}_r \mathbf{F}_r^\intercal \widehat{\mathbf{D}}_r + \widehat{\mathbf{D}}_r \mathbf{F}_r \mathbf{F}_r^\intercal = \dot{\mathbf{Y}}_r \mathbf{F}_r^\intercal - \mathbf{F}_r \dot{\mathbf{Y}}_r^\intercal$ (Equation (18)), the text states:

> After transposing both sides of (18) and taking the negative, we obtain
> $$-\mathbf{F}_r \mathbf{F}_r^\intercal \widehat{\mathbf{D}}_r - \widehat{\mathbf{D}}_r \mathbf{F}_r \mathbf{F}_r^\intercal = \dot{\mathbf{Y}}_r \mathbf{F}_r^\intercal - \mathbf{F}_r \dot{\mathbf{Y}}_r^\intercal. \qquad \text{(19)}$$

#### Note

Transposing the symmetric matrix product $(\mathbf{F}_r \mathbf{F}_r^\intercal) \widehat{\mathbf{D}}_r + \widehat{\mathbf{D}}_r (\mathbf{F}_r \mathbf{F}_r^\intercal)$ replaces $\widehat{\mathbf{D}}_r$ with $\widehat{\mathbf{D}}_r^\intercal$, so the true transposed-negated identity is

$$-\mathbf{F}_r \mathbf{F}_r^\intercal \widehat{\mathbf{D}}_r^\intercal - \widehat{\mathbf{D}}_r^\intercal \mathbf{F}_r \mathbf{F}_r^\intercal = \dot{\mathbf{Y}}_r \mathbf{F}_r^\intercal - \mathbf{F}_r \dot{\mathbf{Y}}_r^\intercal.$$

Without the transpose on $\widehat{\mathbf{D}}_r$, adding (18) and literal (19) gives $\mathbf{0} = 2(\dot{\mathbf{Y}}_r \mathbf{F}_r^\intercal - \mathbf{F}_r \dot{\mathbf{Y}}_r^\intercal)$, forcing the right-hand side to vanish identically. Notice also that when $\mathbf{F}_r \mathbf{F}_r^\intercal$ is only positive semi-definite (singular Gram matrix), (18) may admit non-skew-symmetric solutions $\widehat{\mathbf{D}}_r$, and averaging $\frac{1}{2}(\widehat{\mathbf{D}}_r - \widehat{\mathbf{D}}_r^\intercal)$ still solves (14) unconditionally via the corrected transposed equation.

#### Counterexample and amended statements

- **Counterexamples (`Papers/arxiv-2401.12138/ConservativeRegularization.lean` & `Papers/arxiv-2401.12138/ConservativeOptWitnesses.lean`)**:
  - `Papers.arxiv_2401_12138.rhs_eq_zero_of_lyapunov_and_literal_neg_lyapunov` proves that (18) together with literal (19) implies `Ydotr * Frᵀ - Fr * Ydotrᵀ = 0`.
  - `Papers.arxiv_2401_12138.gpOpInf_singular_skewPart_witness_fin_two` constructs a rank-$1$ matrix `Fr` and non-skew solution `Dhat = !![0, -1; 1, 5]` satisfying (18) with nonzero right-hand side `Ydotr * Frᵀ - Fr * Ydotrᵀ ≠ 0`, failing literal (19), satisfying the corrected transposed equation, and producing a distinct global minimizer `skewPart Dhat` of (10).
- **Amended statements (`Papers/arxiv-2401.12138/ConservativeRegularization.lean`)**:
  - `Papers.arxiv_2401_12138.lyapunov_neg_transpose_of_lyapunov` proves `-(Fr * Frᵀ) * Dhatᵀ - Dhatᵀ * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ`.
  - `Papers.arxiv_2401_12138.skewPart_lyapunov_sol` and `Papers.arxiv_2401_12138.skewPart_isSkewSymmMinimizer` prove unconditionally (even for singular `Fr * Frᵀ` and without uniqueness) that `skewPart Dhat` solves the Lyapunov equation and globally minimizes (10).

---

### 3. Section 4, Theorem 1 (`manuscript_R1.tex`, lines 775–792 and 899): Leading Coefficient $C(T)$

#### Compiled source statement (`arXiv:2401.12138`)

Theorem 1 states:

$$\int_0^T \|\mathbf{y} - \mathbf{\Phi} \mathbf{y}_r\|^2\,\mathrm{d}t \le C(T)\left(\int_0^T \|\mathbf{y} - \mathbf{\Phi}\mathbf{\Phi}^\intercal \mathbf{y}\|^2\,\mathrm{d}t + \int_0^T \|\dot{\mathbf{y}} - \mathcal{D}_t[\mathbf{y}]\|^2\,\mathrm{d}t + \int_0^T \|\mathbf{\Phi}^\intercal \mathcal{D}_t[\mathbf{y}] - \mathbf{D}_r \mathbf{\Phi}^\intercal \nabla_{\mathbf{y}} H(\mathbf{y})\|^2\,\mathrm{d}t\right),$$

where $C(T) = \max\{1 + C_2^2, 2\} T \alpha(T)$ and $\alpha(T) = 2 \int_0^T e^{2 C_1(T - \tau)}\,\mathrm{d}\tau$.

#### Note

In the proof (`manuscript_R1.tex`, line 899), the Pythagorean decomposition $\mathbf{e} = \boldsymbol{\rho} + \boldsymbol{\theta}$ yields the sharp bound

$$\int_0^T \|\mathbf{e}(t)\|^2\,\mathrm{d}t \le (1 + C_2^2 T \alpha(T)) \int_0^T \|\boldsymbol{\rho}\|^2\,\mathrm{d}t + 2 T \alpha(T) \int_0^T (\|\boldsymbol{\zeta}\|^2 + \|\boldsymbol{\eta}\|^2)\,\mathrm{d}t.$$

Pulling $T\alpha(T)$ outside the $1$ on the projection term replaces $1 + C_2^2 T \alpha(T)$ with $(1 + C_2^2) T \alpha(T)$, which is strictly smaller whenever $T \alpha(T) < 1$. In fact, as $T \to 0^+$, $T \alpha(T) \sim 2 T^2 \to 0$, so for $0 < T < 1$ with nonzero projection error $\int_0^T \|\boldsymbol{\rho}\|^2 > 0$ and zero $\boldsymbol{\theta}$, $\boldsymbol{\zeta}$, $\boldsymbol{\eta}$, the left-hand side equals $\int_0^T \|\boldsymbol{\rho}\|^2$ while $\max\{1 + C_2^2, 2\} T \alpha(T) \int_0^T \|\boldsymbol{\rho}\|^2$ can be strictly smaller.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv-2401.12138/ErrorEstimateWitnesses.lean`)**:
  - `Papers.arxiv_2401_12138.thm1_literal_coeff_counterexample_fin_two` constructs a canonical `Fin 2` linear FOM (`D = 0`, `gradH = id`, `y(t) = (1, 0)`, orthonormal `Phi = [0, 1]ᵀ`, `Dr = 0`, `yr = 0`, `Dt_y = 0`, `T = 1 / 4`), verifies every hypothesis of Theorem 1 (including `C₁ = 0`, `C₂ = 0`, `α(1/4) = 1/2`), and proves the literal right-hand side evaluates to `1 / 16 < 1 / 4` (strictly below the true integrated error `1 / 4`), while the amended bound holds with `1 / 4 ≤ 1 / 4`.
- **Amended statements (`Papers/arxiv-2401.12138/ErrorEstimate.lean`)**:
  - `Papers.arxiv_2401_12138.fom_integral_qNormSq_one_romApproxError_le_refined` proves the unpooled bound with coefficients $1 + C_2^2 T\alpha(T)$ and $2 T\alpha(T)$.
  - `Papers.arxiv_2401_12138.fom_integral_qNormSq_one_romApproxError_le` and `Papers.arxiv_2401_12138.gpOpInf_integral_qNormSq_one_romApproxError_le` prove the single-constant bound with `errorBoundCoeff C₁ C₂ T = max (1 + C₂^2 * (T * α(T))) (2 * (T * α(T)))` for all $T \ge 0$.
  - `Papers.arxiv_2401_12138.fom_integral_qNormSq_one_romApproxError_le_of_one_le` proves the literal formula when $1 \le T \alpha(T)$.
  - `Papers.arxiv_2401_12138.fom_integral_qNormSq_one_romApproxError_le_proj` and `Papers.arxiv_2401_12138.gpOpInf_integral_qNormSq_one_romApproxError_le_proj` prove the corresponding bounds for the projected-snapshot gradient data (29) (`manuscript_R1.tex`, lines 920–925).

---

### 4. Section 5.2.2, Semi-Discrete KdV Hamiltonian (`manuscript_R1.tex`, line 1312): Missing $1 / \Delta x^2$ Factor in $H(\mathbf{u})$

#### Compiled source statement (`arXiv:2401.12138`)

In Section 5.2.2 (`manuscript_R1.tex`, lines 1312–1316), the semi-discrete KdV Hamiltonian and ODE are written as $\overline{H}(t) \coloneqq \Delta x H(\mathbf{u})$ with

$$H(\mathbf{u}) = \sum_j \left[\frac{\alpha}{6} u_j^3 - \frac{\nu}{2} (u_{j+1} - u_j)^2\right], \qquad \dot{\mathbf{u}} = \mathbf{A} \left(\frac{\alpha}{2}\mathbf{u}^2 + \nu \mathbf{B} \mathbf{u}\right), \qquad \text{(34)}$$

where $\mathbf{A} = \frac{1}{2\Delta x} \mathbf{S}_n$ and $\mathbf{B} = \frac{1}{\Delta x^2} \mathbf{L}_n$ (lines 1327–1331).

#### Note

In line 1312, the finite-difference gradient term $-\frac{\nu}{2} (u_{j+1} - u_j)^2$ omits the factor $1 / \Delta x^2$ present in the continuous Hamiltonian $\int_\Omega \left(\frac{\alpha}{6} u^3 - \frac{\nu}{2} u_x^2\right)\mathrm{d}x$ (line 1310) and in the discrete operator $\mathbf{B} = \frac{1}{\Delta x^2}\mathbf{L}_n$ in (34) (compare also the wave Hamiltonian at line 1026 and the 1D Allen–Cahn Lyapunov functional at line 1568, both of which include $1 / \Delta x^2$). Consequently, $\nabla_{\mathbf{u}} H_{\mathrm{lit}}(\mathbf{u})_i = \frac{\alpha}{2} u_i^2 + \nu (\mathbf{L}_n \mathbf{u})_i$, which does not match the vector $\frac{\alpha}{2} \mathbf{u}^2 + \nu \mathbf{B}\mathbf{u}$ in (34) unless $\Delta x = 1$; for the paper's setting $\Delta x = 0.01$, $H_{\mathrm{lit}}(\mathbf{u})$ is not conserved along solutions of (34).

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv-2401.12138/KdVWitnesses.lean`)**:
  - `Papers.arxiv_2401_12138.kdv_literal_H_gradient_mismatch_zmod_three` evaluates the literal L1312 functional `kdvHLiteral` at the paper's parameters `α = -6`, `ν = -1`, `Δx = 1/100` on `ZMod 3` at `u₀ = (1, 2, 0)`, showing that its Fréchet gradient differs from `kdvGradH`, its directional derivative along `v₀ = fomRhs (kdvA dx 3) (kdvGradH alpha nu dx 3) u₀` equals `8999100 ≠ 0`, and `kdvHLiteral` is non-constant on every non-degenerate interval `[0, T]` (`T > 0`) along any solution of (34) starting at `u₀`.
- **Amended statements (`Papers/arxiv-2401.12138/KdVModels.lean`)**:
  - `Papers.arxiv_2401_12138.kdvH` restores the factor $1 / \Delta x^2$ on the difference term $-\frac{\nu}{2\Delta x^2}(u_{j+1} - u_j)^2$.
  - `Papers.arxiv_2401_12138.hasFDerivAt_kdvH` proves $\nabla_{\mathbf{u}} H(\mathbf{u}) = \frac{\alpha}{2}\mathbf{u}^2 + \nu \mathbf{B} \mathbf{u}$, and `Papers.arxiv_2401_12138.kdv_fom_conserves_H`, `Papers.arxiv_2401_12138.kdv_fom_conserves_scaledH`, `Papers.arxiv_2401_12138.kdv_spg_conserves_H`, and `Papers.arxiv_2401_12138.kdv_gpOpInf_conserves_H` establish conservation of `kdvH` and `kdvScaledH`.

---

### 5. Appendix A (`manuscript_R1.tex`, lines 1837–1885): Odd-Dimension Barrier Sign, Cofactor Typos, and Gradient-Step Symmetry

#### Compiled source statement (`arXiv:2401.12138`)

Appendix A derives the gradient of the logarithmic barrier $g(\mathbf{X}) = \sum_{i=1}^r \log(-\lambda_i(\mathbf{X})) = \log((-1)^r \det(\mathbf{X}))$ on negative-definite $r \times r$ matrices:
1. **Even-dimension reduction (lines 1840–1856)**: "Without loss of generality, we consider an even $r$ here", replacing $g(\mathbf{X})$ with $\log(\det(\mathbf{X}))$ and differentiating $\frac{1}{\det(\mathbf{X})} \frac{\partial \det(\mathbf{X})}{\partial X_{ij}}$.
2. **Cofactor formula typos (lines 1849–1852)**: Line 1849 sums to $s$ instead of $r$ (`\sum_{k=1}^{s} X_{ik} C_{ik}`), and line 1852 drops $\partial$ in the denominator (`\frac{\partial X_{ik}}{X_{ij}}`).
3. **Unprojected gradient descent step (lines 1883–1885)**: Defines $\mathbf{D}_r^{k+1} = \mathbf{D}_r^k - \tau^k \nabla f_\beta(\mathbf{D}_r^k)$ for $\tau^k \ge 0$.

#### Note

1. **Odd dimension $r$**: On any odd-dimensional negative-definite matrix ($-\mathbf{X} \succ 0$, `Odd r`), $\det(\mathbf{X}) = (-1)^r \det(-\mathbf{X}) < 0$, so $\det(\mathbf{X}) \notin (0, \infty)$ and $\log(\det(\mathbf{X}))$ is undefined over $\mathbb{R}$, whereas $(-1)^r \det(\mathbf{X}) = \det(-\mathbf{X}) > 0$ makes $\log((-1)^r \det(\mathbf{X}))$ well-defined for all $r$ with the same gradient $\mathbf{X}^{-\intercal}$.
2. **Matrix symmetry along the gradient descent step**: Even when $\mathbf{X}$ is symmetric negative definite, the Frobenius gradient $\nabla f(\mathbf{X}) = -2(\dot{\mathbf{Y}}_r - \mathbf{X}\mathbf{F}_r)\mathbf{F}_r^\intercal$ (Appendix A, line 1874) is generally **not symmetric** unless $\dot{\mathbf{Y}}_r \mathbf{F}_r^\intercal$ is symmetric (and $f(\mathbf{X})$ is defined over all $\mathbb{R}^{r \times r}$ rather than restricted to $\mathbb{S}^r$). Consequently, the unprojected step $\mathbf{X} - \tau \nabla f_\beta(\mathbf{X})$ leaves the symmetric negative-definite cone $\{ \mathbf{M} : (-\mathbf{M}) \succ 0 \}$ for general data $(\dot{\mathbf{Y}}_r, \mathbf{F}_r)$, although for small $\tau > 0$ it preserves strict quadratic-form dissipativity $\mathbf{v}^\intercal (\mathbf{X} - \tau \nabla f_\beta(\mathbf{X})) \mathbf{v} < 0$ for all $\mathbf{v} \neq \mathbf{0}$, $\det(-(\mathbf{X} - \tau \nabla f_\beta(\mathbf{X}))) > 0$, and strict descent. Preserving symmetric positive definiteness of $-\mathbf{D}_r^{k+1}$ requires symmetrizing the update via $\mathbf{X} - \tau \frac{1}{2}(\nabla f_\beta(\mathbf{X}) + \nabla f_\beta(\mathbf{X})^\intercal)$.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv-2401.12138/AppendixBarrierCalculus.lean` & `Papers/arxiv-2401.12138/BarrierWitnesses.lean`)**:
  - `Papers.arxiv_2401_12138.det_neg_of_neg_posDef_of_odd` and `Papers.arxiv_2401_12138.appendixA_odd_dim_det_neg_witness` prove for `Fin 3` (`X = diagonal ![-1, -2, -3]`) that `(-X).PosDef`, `X.det = -6 < 0` (`∉ Set.Ioi 0`), while `(-1)^3 * X.det = (-X).det = 6 > 0`.
  - `Papers.arxiv_2401_12138.fin3_nonsymm_dissipative_witness` exhibits a static nonsymmetric `Fin 3` matrix `M` (`¬ M.IsSymm`) satisfying `∀ v ≠ 0, 0 < v ⬝ᵥ (-M) *ᵥ v`, `M.det < 0`, `0 < (-M).det`, and `HasGradientAt logBarrier M⁻¹ᵀ M`.
  - `Papers.arxiv_2401_12138.fin3_barrierGDStep_nonsymm_witness` proves on `Fin 3` with symmetric `(-X).PosDef` and nonsymmetric `Ydot * Fᵀ` (`Ydot = [[0, 1], [0, 0], [0, 0]]`, `F = [[1, 0], [0, 1], [0, 0]]`, `beta = 1`, `tau = 1/4`) that `barrierGDStep` produces a strictly nonsymmetric matrix `¬ X_step.IsSymm` (hence `¬ (-X_step).PosDef`), whereas `symBarrierGDStep` preserves `X_sym.IsSymm` and `(-X_sym).PosDef` and achieves strict descent `augmentedBarrierObj Ydot F beta X_sym < augmentedBarrierObj Ydot F beta X`.
- **Amended statements (`Papers/arxiv-2401.12138/AppendixBarrierCalculus.lean` & `Papers/arxiv-2401.12138/BarrierGradientDescent.lean`)**:
  - `Papers.arxiv_2401_12138.hasGradientAt_log_neg_one_pow_mul_det_of_det_ne_zero` and `Papers.arxiv_2401_12138.hasGradientAt_logBarrier_of_neg_posDef` prove $\nabla g(\mathbf{X}) = \mathbf{X}^{-\intercal}$ uniformly for all finite dimensions (even and odd) via `logBarrier X = Real.log ((-1) ^ card ι * X.det)`.
  - `Papers.arxiv_2401_12138.exists_pos_strict_descent_barrierGDStep_of_neg_posDef` proves quadratic-form dissipativity, positive determinant of the negative, and strict descent for `barrierGDStep`.
  - `Papers.arxiv_2401_12138.exists_pos_neg_posDef_symBarrierGDStep` and `Papers.arxiv_2401_12138.exists_pos_strict_descent_neg_posDef_symBarrierGDStep` prove symmetric cone preservation and strict descent for `symBarrierGDStep`.

## Source & Attribution

- **Title**: *Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models for Equations with Gradient Structure*
- **Authors**: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang
- **Publication**: *Computer Methods in Applied Mechanics and Engineering*, Vol. 427, 2024, 117033 (DOI `10.1016/j.cma.2024.117033`)
- **Copyright Notice**: Copyright © 2024 Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang (retained under CC BY 4.0)
- **Source Preprint**: [`arXiv:2401.12138`](https://arxiv.org/abs/2401.12138) (2024-01-22; local metadata in `NOTICE`, compiled manuscript in `manuscript_R1.tex`)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind under Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: This formalization—comprising [`Papers/arxiv-2401.12138.lean`](Papers/arxiv_2401_12138/), the twenty-four Lean 4 modules in [`Papers/arxiv-2401.12138/`](./), this `README.md`, and `## Formalization Notes`—is an AI-generated adaptation translated and formalized into Lean 4 (`Apache-2.0`) from `manuscript_R1.tex` (compiled text strictly before `\end{document}` at line 1907). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All results are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2401_12138`, with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Formalized under standard Lean axioms**:
  - **Gradient-structured FOMs and intrusive *SP-G* ROMs (Section 2)**: Canonical symplectic matrix, gradient full-order vector fields $\dot{\mathbf{y}} = \mathbf{D}\,\nabla_{\mathbf{y}} H(\mathbf{y})$, Hamiltonian conservation for skew-symmetric $\mathbf{D}$ and port-Hamiltonian specialization, energy dissipation for negative (semi-)definite $\mathbf{D}$, non-parametric and parametric snapshot matrices, linear and centered POD ansätze, and intrusive Galerkin-projected *SP-G* ROMs with preserved conservation/dissipation laws and initial-condition projection remarks.
  - ***GP-OpInf* framework and optimization formulations (Section 3)**: Non-intrusive *GP-OpInf* trajectories and energy laws, full-state and projected-state gradient snapshot matrices $\mathbf{F}$, second-order finite-difference time derivative operator $\mathcal{D}_t$ (exact on quadratic and affine trajectories), conservative, regularized conservative, and dissipative constrained optimization formulations.
  - **Conservative optimization, Lyapunov equations, regularization & skew-symmetrization (Section 3.2)**: Exact Lagrangian KKT equivalence with the continuous-time Lyapunov equation $\mathbf{F}_r \mathbf{F}_r^\intercal \mathbf{D}_r + \mathbf{D}_r \mathbf{F}_r \mathbf{F}_r^\intercal = \dot{\mathbf{Y}}_r \mathbf{F}_r^\intercal - \mathbf{F}_r \dot{\mathbf{Y}}_r^\intercal$, Pythagorean global optimality, unique solvability and consistency error bounds for regularized *GP-OpInf-P*, adaptive spectral regularization thresholds for $\epsilon$, and exact skew-symmetrization (`skewPart`) solving the singular-Gram Lyapunov equation without consistency error.
  - **Preasymptotic *a priori* error analysis (Section 4)**: Euclidean weighted-norm Lipschitz/log-Lipschitz bridges, orthogonal decomposition $\mathbf{e} = \boldsymbol{\rho} + \boldsymbol{\theta}$, derivative splitting, Grönwall-based $L^2(0, T)$ error bounds for both standard and projected-snapshot gradient data (formulated for both general reduced gradient trajectories and `IsGPOpInfTrajectoryOn`), and sharp analysis of the leading coefficient $C(T)$.
  - **Discrete error measures, periodic stencils & PDE models (Section 5 definitions & analytical theory)**: Time-discretized approximation, POD projection, optimization, and gradient-projection error measures with discrete Pythagorean decomposition; periodic 1D finite-difference matrices $\mathbf{L}_n$ and $\mathbf{S}_n$; block POD and cotangent-lift symplectic congruence; semi-discrete models, energy conservation/dissipation, initial profiles, and error/log-Lipschitz bounds for the parameterized wave equation, KdV equation, 3D linear elastic cantilever plate, 1D Allen–Cahn equation, and 2D Allen–Cahn equation.
  - **Logarithmic barrier calculus & gradient descent (Appendix A)**: Matrix log-det barrier $g(\mathbf{X})$ and extended-real continuation on the negative definite cone, odd-dimension determinant sign correction, Fréchet derivatives and Frobenius gradients, augmented barrier objective gradient, decaying barrier schedules, and stepsize theorems guaranteeing cone preservation and strict descent (both for quadratic-form positivity and symmetrized cone updates).
- **Computational boundary**: Empirical numerical experiments—specifically SVD-based POD basis extraction, midpoint/AVF time-marching simulations, Picard nonlinear solves, external Lyapunov and interior-point SDP solver executions (`MATLAB`, `SciPy`, `CVXPY`/`MOSEK`), CPU timings, and error/energy plots in Section 5—are computational benchmarks rather than formal theorem statements and lie outside the deductive scope.

## Module Mapping

| Source Section (`manuscript_R1.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 (L322–415) | Gradient FOM conservation/dissipation laws, snapshots, linear/centered ansatz | [`FOMAndIntrusiveROM.lean`](Papers/arxiv_2401_12138/FOMAndIntrusiveROM.lean) |
| Section 2 (L416–441) | Intrusive *SP-G* ROM operators, conservation/dissipation laws, initial-condition projections | [`IntrusiveSPGROM.lean`](Papers/arxiv_2401_12138/IntrusiveSPGROM.lean) |
| Section 2 (L322–441) | Concrete conservative/dissipative FOM and *SP-G* ROM witnesses and equilibrium sharpness | [`GradientROMWitnesses.lean`](Papers/arxiv_2401_12138/GradientROMWitnesses.lean) |
| Section 3.1 (L461–534), Section 3.3 ((21), L720–740), Section 4 ((29), L920) | *GP-OpInf* ROM trajectories, gradient/projected-gradient snapshots, finite-difference $\mathcal{D}_t$, optimization formulations | [`GPOpInfFramework.lean`](Papers/arxiv_2401_12138/GPOpInfFramework.lean) |
| Section 3.2 (L538–565) | Conservative Lagrangian KKT optimality and Lyapunov characterization | [`ConservativeOptimality.lean`](Papers/arxiv_2401_12138/ConservativeOptimality.lean) |
| Section 3.2 (L566–634) | Regularized *GP-OpInf-P* KKT/Lyapunov unique solvability and consistency error bounds | [`GPOpInfOptimization.lean`](Papers/arxiv_2401_12138/GPOpInfOptimization.lean) |
| Section 3.2 (L599–655) | Adaptive $\epsilon$ spectral regularization thresholds and singular-Gram skew-symmetrization (`skewPart`) | [`ConservativeRegularization.lean`](Papers/arxiv_2401_12138/ConservativeRegularization.lean) |
| Section 3.2 (L538–655) | Concrete `Fin 2` witnesses and counterexamples for conservative *GP-OpInf* and *GP-OpInf-P* | [`ConservativeOptWitnesses.lean`](Papers/arxiv_2401_12138/ConservativeOptWitnesses.lean) |
| Section 4 (L760–855) | Euclidean $Q = I$ norm bridges, orthogonal splitting $\mathbf{e} = \boldsymbol{\rho} + \boldsymbol{\theta}$, derivative residuals $\boldsymbol{\zeta}, \boldsymbol{\eta}$ | [`ErrorDecomposition.lean`](Papers/arxiv_2401_12138/ErrorDecomposition.lean) |
| Section 4 (L775–926) | Grönwall *a priori* $L^2(0, T)$ error bounds (standard & projected-snapshot, FOM & *GP-OpInf* forms) | [`ErrorEstimate.lean`](Papers/arxiv_2401_12138/ErrorEstimate.lean) |
| Section 4 (L775–926) | Leading-coefficient counterexample and dissipative *GP-OpInf* error-estimate witness | [`ErrorEstimateWitnesses.lean`](Papers/arxiv_2401_12138/ErrorEstimateWitnesses.lean) |
| Section 5.1 (L935–977), L1098–1104, L1479–1484, L1534 | Discrete error measures, $\mathbf{L}_n$ / $\mathbf{S}_n$ periodic stencils, block POD symplectic congruence | [`DiscreteErrorMeasures.lean`](Papers/arxiv_2401_12138/DiscreteErrorMeasures.lean) |
| Section 5.2.1 (L995–1294) | Cubic B-spline initial profiles, semi-discrete wave Hamiltonian, *SP-G* / *GP-OpInf* conservation & error bounds | [`WaveEquationModels.lean`](Papers/arxiv_2401_12138/WaveEquationModels.lean) |
| Section 5.2.1 (L995–1294) | Concrete `ZMod 4` wave FOM / *SP-G* / *GP-OpInf* trajectory witness | [`WaveEquationWitness.lean`](Papers/arxiv_2401_12138/WaveEquationWitness.lean) |
| Section 5.2.2 (L1299–1425) | Semi-discrete KdV Hamiltonian, $\mathrm{sech}^2$ profile, conservation laws, literal L1312 energy functional | [`KdVModels.lean`](Papers/arxiv_2401_12138/KdVModels.lean) |
| Section 5.2.2 (L1299–1425) | Concrete `ZMod 4` KdV witness and `ZMod 3` discrete Hamiltonian discrepancy counterexample | [`KdVWitnesses.lean`](Papers/arxiv_2401_12138/KdVWitnesses.lean) |
| Section 5.2.3 (L1434–1540) | Semi-discrete 3D linear elastic cantilever plate Hamiltonian, conservation laws, gradient-projection independence | [`ElasticPlateModels.lean`](Papers/arxiv_2401_12138/ElasticPlateModels.lean) |
| Section 5.3.1 (L1555–1666) | 1D Allen–Cahn Lyapunov functional, energy dissipation, uniform log-Lipschitz bound, periodic initial data | [`AllenCahn1DModel.lean`](Papers/arxiv_2401_12138/AllenCahn1DModel.lean) |
| Section 5.3.1 (L1555–1666) | Concrete `ZMod 3` 1D Allen–Cahn FOM / *SP-G* / non-symmetric *GP-OpInf* witness | [`AllenCahn1DWitness.lean`](Papers/arxiv_2401_12138/AllenCahn1DWitness.lean) |
| Section 5.3.2 (L1671–1763) | 2D Allen–Cahn Kronecker Laplacian, Lyapunov dissipation, uniform log-Lipschitz bound, two-disk $\tanh$ initial data | [`AllenCahn2DModel.lean`](Papers/arxiv_2401_12138/AllenCahn2DModel.lean) |
| Section 5.3.2 (L1671–1763) | Concrete `ZMod 3` 2D Allen–Cahn FOM / *SP-G* / non-symmetric *GP-OpInf* witness | [`AllenCahn2DWitness.lean`](Papers/arxiv_2401_12138/AllenCahn2DWitness.lean) |
| Appendix A (L1828–1868) | Logarithmic barrier differential calculus, odd-dimension sign repair, Fréchet & Frobenius gradients | [`AppendixBarrierCalculus.lean`](Papers/arxiv_2401_12138/AppendixBarrierCalculus.lean) |
| Appendix A (L1869–1898) & Section 3.3 ((21), L724–740) | Augmented barrier objective, decaying barrier schedules, strict descent & cone-preserving gradient steps | [`BarrierGradientDescent.lean`](Papers/arxiv_2401_12138/BarrierGradientDescent.lean) |
| Appendix A (L1828–1898) | Concrete `Fin 3` barrier witnesses and nonsymmetric gradient-step counterexamples | [`BarrierWitnesses.lean`](Papers/arxiv_2401_12138/BarrierWitnesses.lean) |
| Umbrella re-export | Re-exports all twenty-four modules under `namespace Papers.arxiv_2401_12138` | [`Papers/arxiv-2401.12138.lean`](Papers/arxiv_2401_12138/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2401_12138'
lake exe axioms --module 'Papers.arxiv_2401_12138'
```
