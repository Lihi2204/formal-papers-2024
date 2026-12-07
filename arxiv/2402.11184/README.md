# A Modified Version of the PRESB Preconditioner for a Class of Non-Hermitian Complex Systems of Linear Equations (`arXiv:2402.11184v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Owe Axelsson and Davod Khojasteh Salkuyeh, *A modified version of the PRESB preconditioner for a class of non-Hermitian complex systems of linear equations* (`arXiv:2402.11184v2`).

## Formalization Notes

Documented mathematical statement discrepancies in Owe Axelsson and Davod Khojasteh Salkuyeh, *A modified version of the PRESB preconditioner for a class of non-Hermitian complex systems of linear equations* (`DKS-OA-Mod.tex`, `arXiv:2402.11184v2`).

### 1. Unsigned Angular Frequency $\omega$ in Theorem 2

- **Source location**: `DKS-OA-Mod.tex`, Section 3, Theorem 2 (`\label{Thm3}`, line 371 of `arXiv:2402.11184v2`).
- **Note**: In Equation `(12)` (`\label{RC1}`, lines 335–341) and Theorem 2 (`\label{Thm3}`, lines 368–374), the time-harmonic angular frequency $\omega \in \mathbb{R}$ is an arbitrary real parameter (representing modes $e^{\mathrm{i}\omega t}$) with no sign assumption $\omega \ge 0$. In the proof (line 385), the eigenvalues of $\mathbf{R}^{-1}\mathbf{Q}$ satisfy
  $$\Im(\lambda) = \pm \sqrt{\nu}\,\omega\,\frac{1}{1 + \sqrt{\nu}\,\frac{y^* S y}{y^* y}},$$
  where $S = M^{-1/2} K M^{-1/2}$ is symmetric positive semidefinite and $y = M^{1/2} x \ne 0$. Taking absolute values yields $|\Im(\lambda)| = \sqrt{\nu}\,|\omega|\,\frac{1}{1 + \sqrt{\nu}\,(y^* S y)/(y^* y)}$. Line 371 omits the absolute value around $\omega$ and states
  $$\frac{\sqrt{\nu}\,\omega}{1 + \sqrt{\nu}\,\lambda_{\max}(S)} \le |\Im(\lambda)| \le \frac{\sqrt{\nu}\,\omega}{1 + \sqrt{\nu}\,\lambda_{\min}(S)}.$$
  Whenever $\omega < 0$ and $\nu > 0$, the right-hand side is strictly negative whereas $|\Im(\lambda)| > 0$, so the upper bound does not hold. (All numerical experiments in Section 4 choose $\omega \in [10^{-2}, 10^{4}]$, where $\omega > 0$ and $|\omega| = \omega$.)
- **Compiling Lean counterexample**: `Papers.arxiv_2402_11184.erratum_thm3_neg_omega_counterexample` in [`ModelProblem.lean`](Papers/arxiv_2402_11184/ModelProblem.lean) instantiates the $1 \times 1$ symmetric positive definite matrices $M = [1]$ and $K = [1]$ with $\nu = 1$ and $\omega = -1$. Every standing and local hypothesis of Theorem 2 is satisfied ($M$ and $K$ are SPD, $\nu > 0$, $S = [1]$ has $\lambda_{\min}(S) = \lambda_{\max}(S) = 1$), $\lambda = 1 + \frac{1}{2}\mathrm{i} \in \sigma(\mathbf{R}^{-1}\mathbf{Q})$ satisfies $|\Im(\lambda)| = \frac{1}{2}$, and the unguarded upper bound evaluates to $\frac{\sqrt{1}\cdot(-1)}{1 + \sqrt{1}\cdot 1} = -\frac{1}{2} < \frac{1}{2}$.
- **Sharp amended statement**:
  - `Papers.arxiv_2402_11184.opt_mpresb_inv_mul_presb_eigenvalue_bounds` in [`ModelProblem.lean`](Papers/arxiv_2402_11184/ModelProblem.lean) proves the unconditional two-sided enclosure for all $\omega \in \mathbb{R}$:
    $$\frac{\sqrt{\nu}\,|\omega|}{1 + \sqrt{\nu}\,\lambda_{\max}(S)} \le |\Im(\lambda)| \le \frac{\sqrt{\nu}\,|\omega|}{1 + \sqrt{\nu}\,\lambda_{\min}(S)}.$$
  - `Papers.arxiv_2402_11184.opt_mpresb_inv_mul_presb_eigenvalue_bounds_of_nonneg` proves the exact printed formula with $\sqrt{\nu}\,\omega$ under the explicit hypothesis $0 \le \omega$.

## Source & Attribution

- **Title**: *A modified version of the PRESB preconditioner for a class of non-Hermitian complex systems of linear equations*
- **Author(s)**: Owe Axelsson, Davod Khojasteh Salkuyeh (listed as Dovod Khojasteh Slakuyeh in arXiv metadata)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2402.11184 (`arXiv:2402.11184v2`); arXiv math.NA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized mathematical content**: All definitions, matrix factorizations, invertibility proofs, spectral enclosures, the three-step preconditioner solver (`Algorithm 1`), the continuous and discrete time-harmonic PDE-constrained optimal control system, comparison preconditioners ($\mathbf{P}_{BD}$, $\mathbf{P}_{BAS}$), and 2D bilinear $Q_1$ finite-element non-vacuity instantiations across Sections 1–4 of `arXiv:2402.11184v2` are formalized.
- **Empirical benchmarks**: The CPU timing and GMRES(20) iteration-count tables in Section 4 (`Tables 1–5`, `Figures 1–4`) report numerical experiment measurements rather than mathematical theorems and are not formalized as theorem claims; instead, the underlying 2D/3D target functions, comparison preconditioners, and 2D $Q_1$ discrete systems (including the $h = 2^{-4}$ system of dimension $450$) are formalized and proven nonsingular.

## Module & Source Correspondence

| Source location (`DKS-OA-Mod.tex`) | Lean module | Key declarations (`Papers.arxiv_2402_11184.*`) |
|:--- |:--- |:--- |
| Section 1 (line 135): complex PD/PSD & HPD/HPSD bridges | [`Defs.lean`](Papers/arxiv_2402_11184/Defs.lean) | `isStrictlyAccretive_iff_re_star_dotProduct_pos`, `re_star_dotProduct_pos_iff_posDef_add_conjTranspose`, `isAccretive_iff_re_star_dotProduct_nonneg`, `re_star_dotProduct_nonneg_iff_posSemidef_add_conjTranspose`, `posDef_iff_isHermitian_and_isStrictlyAccretive`, `posSemidef_iff_isHermitian_and_isAccretive` |
| Section 1: $2 \times 2$ block system & real-complex equivalence | [`Defs.lean`](Papers/arxiv_2402_11184/Defs.lean) | `blockSystemMatrix`, `realBlockMatrix`, `complex_mulVec_eq_iff_realBlockMatrix`, `realBlockMatrix_map_ofReal_eq_blockSystemMatrix`, `isStrictlyAccretive_blockSystemMatrix`, `isUnit_blockSystemMatrix` |
| Section 1: PRESB preconditioner, factorization & $[1/2, 1]$ spectrum | [`Defs.lean`](Papers/arxiv_2402_11184/Defs.lean) | `presbRealMatrix`, `presbMatrix`, `presbFactorMatrix`, `unitUpperBlock`, `invUnitUpperBlock`, `presbMatrix_eq_factorization`, `isUnit_presbMatrix`, `presb_inv_mul_eigenvalue_mem_Icc`, `presbReal_inv_mul_eigenvalue_mem_Icc` |
| Section 2: MPRESB preconditioner $\mathbf{R}$, factorization & invertibility | [`Defs.lean`](Papers/arxiv_2402_11184/Defs.lean), [`Spectral.lean`](Papers/arxiv_2402_11184/Spectral.lean) | `mpresbMatrix`, `mpresbFactorMatrix`, `mpresbMatrix_eq_factorization`, `posDef_add_half_add_conjTranspose`, `isUnit_mpresbMatrix`, `mpresbFactorMatrix_inv`, `mpresbFactorMatrix_inv_mul_presbFactorMatrix`, `mpresb_inv_mul_presb_eq_conj` |
| Section 2, Theorem 1: spectrum of $\mathbf{R}^{-1}\mathbf{Q}$ | [`Spectral.lean`](Papers/arxiv_2402_11184/Spectral.lean) | `spectrum_mpresb_inv_mul_presb_eq_union`, `star_dotProduct_add_half_add_conjTranspose_pos`, `re_star_dotProduct_conjTranspose_sub_eq_zero`, `mpresb_inv_mul_presb_eigenvalue_formula`, `exists_mpresb_nonHermitian_spectral_witness` |
| Section 2, Remark 1 & condition-number bound (lines 289–312) | [`Spectral.lean`](Papers/arxiv_2402_11184/Spectral.lean) | `hermitianPart`, `skewHermitianPart`, `hermitianPart_add_skewHermitianPart`, `mpresb_inv_mul_presb_eigenvalue_eq_one_of_isHermitian`, `mpresb_inv_mul_system_eq_mul`, `l2CondNumber_mpresb_inv_mul_system_le` |
| Section 3: time-harmonic optimal control system & preconditioners | [`ModelProblem.lean`](Papers/arxiv_2402_11184/ModelProblem.lean) | `costFunctional`, `costFunctional_nonneg`, `optControlBlock`, `optSystemMatrix`, `optSystemMatrix_mulVec_eq_iff_kkt`, `isUnit_optSystemMatrix`, `optMpresbRealMatrix`, `optPresbMatrix`, `isUnit_optMpresbRealMatrix`, `isUnit_optPresbMatrix` |
| Section 3, Theorem 2: spectral bounds for $\mathbf{R}^{-1}\mathbf{Q}$ | [`ModelProblem.lean`](Papers/arxiv_2402_11184/ModelProblem.lean) | `transformedStiffness`, `isSymm_transformedStiffness`, `posSemidef_transformedStiffness`, `opt_mpresb_inv_mul_presb_eigenvalue_bounds`, `opt_mpresb_inv_mul_presb_eigenvalue_bounds_of_nonneg`, `erratum_thm3_neg_omega_counterexample` |
| Section 3, `Algorithm 1` (lines 424–429): three-step MPRESB solve | [`ModelProblem.lean`](Papers/arxiv_2402_11184/ModelProblem.lean) | `posDef_mass_add_sqrt_stiffness`, `mpresbAlg1Step`, `mpresbAlg1Step_spec` |
| Section 4 (`\label{Sec4}`, $\mathbf{P}_{BD}$, $\mathbf{P}_{BAS}$, $J(\alpha)$, $\alpha$, 2D $Q_1$ FEM) | [`Experiments.lean`](Papers/arxiv_2402_11184/Experiments.lean) | `targetFunction2D`, `targetFunction3D`, `continuousOn_targetFunction2D`, `continuousOn_targetFunction3D`, `bdPreconditioner`, `posDef_bdPreconditioner`, `basInvolutoryFactor`, `basOptimalAlpha`, `basPreconditioner`, `isUnit_basPreconditioner`, `presb_subsystem_add`, `presb_subsystem_add_conjTranspose`, `q1OptSystemMatrix`, `q1OptSystemMatrix_nonvacuity`, `q1OptSystemMatrix_nonvacuity_fifteen` |
