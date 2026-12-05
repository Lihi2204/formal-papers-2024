module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Difeng Cai, Edmond Chow, Yuanzhe Xi,
   "Posterior Covariance Structures in Gaussian Processes", arXiv:2408.07379 (v1),
   https://arxiv.org/abs/2408.07379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2408_07379.Defs
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Posterior Covariance Structures: Indicators, Regularization & Algorithmic Formulas

Formalization of the benchmark estimates (Section 3.3), noisy spectral regularization and
Sherman–Morrison–Woodbury identity (Section 3.4), geometric posterior covariance and posterior
variance indicators (Section 3.5), cost-equivalent rank formula (Section 4.5), Adaptive Factorized
Nyström (AFN) preconditioner block Cholesky factorization (Section 4.6), and the exponential prior
covariance kernel contrast (Section 4.7) from `main.tex`
(`arXiv:2408.07379v1`).

## Main declarations

- **Benchmark estimates**:
  `Papers.arxiv_2408_07379.caseIEstimateUpper`, `Papers.arxiv_2408_07379.caseIEstimateLower`,
  `Papers.arxiv_2408_07379.caseIIEstimate`,
  `Papers.arxiv_2408_07379.caseIEstimateLower_le_caseIEstimateUpper`,
  `Papers.arxiv_2408_07379.exists_caseIEstimateLower_neg`.
- **Noisy spectral regularization & Woodbury**:
  `Papers.arxiv_2408_07379.rayleigh_noisyKernelMatrix_gt`,
  `Papers.arxiv_2408_07379.rayleigh_noisyKernelMatrix_ge`,
  `Papers.arxiv_2408_07379.isHermitian_noisyKernelMatrix`,
  `Papers.arxiv_2408_07379.eigenvalue_noisyKernelMatrix_gt`,
  `Papers.arxiv_2408_07379.eigenvalue_noisyKernelMatrix_ge`,
  `Papers.arxiv_2408_07379.woodbury_lowRank_add_noise`.
- **Geometric posterior covariance & variance indicators**:
  `Papers.arxiv_2408_07379.scaledInfDist`, `Papers.arxiv_2408_07379.scaledL2Dist`,
  `Papers.arxiv_2408_07379.smallBandwidthIndicator`,
  `Papers.arxiv_2408_07379.largeBandwidthIndicator`,
  `Papers.arxiv_2408_07379.absIndicator`,
  `Papers.arxiv_2408_07379.iSup_absIndicator_eq`,
  `Papers.arxiv_2408_07379.iSup_absIndicator_eq_of_isCompact`,
  `Papers.arxiv_2408_07379.smallBandwidthVarIndicator`,
  `Papers.arxiv_2408_07379.scaledSmallBandwidthVarIndicator`,
  `Papers.arxiv_2408_07379.tendsto_pointSetDist_atTop_cocompact`,
  `Papers.arxiv_2408_07379.tendsto_scaledSmallBandwidthVarIndicator_cocompact`,
  `Papers.arxiv_2408_07379.largeBandwidthVarIndicator`.
- **Algorithmic formulas and exponential covariance**:
  `Papers.arxiv_2408_07379.costEquivRank`, `Papers.arxiv_2408_07379.costEquivRank_sq_add`,
  `Papers.arxiv_2408_07379.le_costEquivRank`,
  `Papers.arxiv_2408_07379.afnPreconditioner`, `Papers.arxiv_2408_07379.afnPreconditioner_eq`,
  `Papers.arxiv_2408_07379.isSymm_afnPreconditioner`,
  `Papers.arxiv_2408_07379.afnPreconditioner_exact`,
  `Papers.arxiv_2408_07379.cholesky_kernelMatrix_gaussianCov`,
  `Papers.arxiv_2408_07379.expCov`, `Papers.arxiv_2408_07379.isStrictlyPosDefKernel_expCov`,
  `Papers.arxiv_2408_07379.not_differentiableAt_expCov_diag`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2408.07379v1`):
- Section 3.3: benchmark estimates $\eta_1, \eta_2, \eta_3$
  (`caseIEstimateUpper`, `caseIEstimateLower`, `caseIIEstimate`,
  `caseIEstimateLower_le_caseIEstimateUpper`, `exists_caseIEstimateLower_neg`).
- Section 3.4: noisy kernel matrix spectral regularization and Sherman--Morrison--Woodbury
  identity (`rayleigh_noisyKernelMatrix_gt`, `rayleigh_noisyKernelMatrix_ge`,
  `eigenvalue_noisyKernelMatrix_gt`, `eigenvalue_noisyKernelMatrix_ge`,
  `woodbury_lowRank_add_noise`).
- Section 3.5: scaled distances (`scaledInfDist`, `scaledL2Dist`), relative
  covariance indicators `\eqref{eq:gsmall}` (`smallBandwidthIndicator`) and `\eqref{eq:glarge}`
  (`largeBandwidthIndicator`), rescaled absolute indicator (`absIndicator`,
  `iSup_absIndicator_eq_of_isCompact`), small-bandwidth posterior variance indicators
  `\eqref{eq:VarEst}` (`smallBandwidthVarIndicator`) and `\eqref{eq:GP-var}`
  (`scaledSmallBandwidthVarIndicator`, `tendsto_scaledSmallBandwidthVarIndicator_cocompact`), and
  large-bandwidth posterior variance indicator `\eqref{eq:GP-var2}` (`largeBandwidthVarIndicator`).
- Section 4.5: cost-equivalent rank `\eqref{eq:rankmap}`
  (`costEquivRank`, `costEquivRank_sq_add`, `le_costEquivRank`).
- Section 4.6: Adaptive Factorized Nyström (AFN)
  preconditioner block Cholesky factorization (`afnPreconditioner`, `afnPreconditioner_eq`,
  `afnPreconditioner_exact`, `cholesky_kernelMatrix_gaussianCov`).
- Section 4.7: exponential covariance kernel (`expCov`,
  `isStrictlyPosDefKernel_expCov`, `not_differentiableAt_expCov_diag`).

## Formalization Notes

None in this module; see `Papers/arxiv_2408_07379/Errata.lean` and
`README.md#formalization-notes`.
-/

public section

open Matrix Filter
open scoped Topology

namespace Papers.arxiv_2408_07379

/-! ### 1. Benchmark Estimates -/

section BenchmarkEstimates

/-- Small-bandwidth upper benchmark estimate $\eta_1(x)$, obtained by setting
$\omega = \|x - y_*\|/(\sqrt{2}\rho)$ and $\hat{\omega} = \mathrm{dist}(y_*, S)/(\sqrt{2}\rho)$:
$\eta_1(x) = \kappa_\rho(x, y_*) + \sqrt{r} \exp(-\mathrm{dist}(y_*, S)^2 / (2\rho^2))
\|K_{SS}^{-1} K_{Sy_*}\|_2$. -/
noncomputable def caseIEstimateUpper {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (ystar x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianCov ρ x ystar +
    Real.sqrt (Fintype.card ι) * Real.exp (-(pointSetDist s ystar ^ 2 / (2 * ρ ^ 2))) *
      ‖WithLp.toLp 2 (krigingWeights s ρ ystar)‖

/-- Definitional unfolding of `caseIEstimateUpper`. -/
theorem caseIEstimateUpper_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (ystar x : EuclideanSpace ℝ (Fin d)) :
    caseIEstimateUpper s ρ ystar x =
      gaussianCov ρ x ystar +
        Real.sqrt (Fintype.card ι) * Real.exp (-(pointSetDist s ystar ^ 2 / (2 * ρ ^ 2))) *
          ‖WithLp.toLp 2 (krigingWeights s ρ ystar)‖ := by rfl

/-- Small-bandwidth lower benchmark estimate $\eta_2(x)$:
$\eta_2(x) = \kappa_\rho(x, y_*) - \sqrt{r} \exp(-\mathrm{dist}(y_*, S)^2 / (2\rho^2))
\|K_{SS}^{-1} K_{Sy_*}\|_2$. -/
noncomputable def caseIEstimateLower {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (ystar x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianCov ρ x ystar -
    Real.sqrt (Fintype.card ι) * Real.exp (-(pointSetDist s ystar ^ 2 / (2 * ρ ^ 2))) *
      ‖WithLp.toLp 2 (krigingWeights s ρ ystar)‖

/-- Definitional unfolding of `caseIEstimateLower`. -/
theorem caseIEstimateLower_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (ystar x : EuclideanSpace ℝ (Fin d)) :
    caseIEstimateLower s ρ ystar x =
      gaussianCov ρ x ystar -
        Real.sqrt (Fintype.card ι) * Real.exp (-(pointSetDist s ystar ^ 2 / (2 * ρ ^ 2))) *
          ‖WithLp.toLp 2 (krigingWeights s ρ ystar)‖ := by rfl

/-- Large-bandwidth geometric benchmark estimate $\eta_3(x) = \mathrm{dist}(x, S)$. -/
noncomputable def caseIIEstimate {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pointSetDist s x

/-- Definitional unfolding of `caseIIEstimate`. -/
theorem caseIIEstimate_def {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    caseIIEstimate s x = pointSetDist s x := by rfl

/-- The lower benchmark estimate never exceeds the upper benchmark estimate:
$\eta_2(x) \le \eta_1(x)$. -/
theorem caseIEstimateLower_le_caseIEstimateUpper {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (ystar x : EuclideanSpace ℝ (Fin d)) :
    caseIEstimateLower s ρ ystar x ≤ caseIEstimateUpper s ρ ystar x := by
  rw [caseIEstimateLower_def, caseIEstimateUpper_def]
  have hnn : 0 ≤ Real.sqrt (Fintype.card ι) *
      Real.exp (-(pointSetDist s ystar ^ 2 / (2 * ρ ^ 2))) *
      ‖WithLp.toLp 2 (krigingWeights s ρ ystar)‖ := by positivity
  linarith

/-- Concrete example illustrating that $\eta_2(x) < 0$ can occur for arbitrarily large bandwidth
$\rho$: taking $d = 1$, $S = \{0\}$, $y_* = 1$, and $x = 3$, we have
$\eta_2(x) = \exp(-2/\rho^2) - \exp(-1/\rho^2) < 0$ for every $\rho > 0$. -/
theorem exists_caseIEstimateLower_neg (ρ₀ : ℝ) :
    ∃ (s : Fin 1 → EuclideanSpace ℝ (Fin 1)) (ρ : ℝ) (ystar x : EuclideanSpace ℝ (Fin 1)),
      ρ₀ < ρ ∧ 0 < ρ ∧ Function.Injective s ∧ caseIEstimateLower s ρ ystar x < 0 := by
  let ρ := max ρ₀ 0 + 1
  let s : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let ystar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 : ℝ))
  have hρ_gt : ρ₀ < ρ := by simp only [ρ]; linarith [le_max_left ρ₀ 0]
  have hρ_pos : 0 < ρ := by simp only [ρ]; linarith [le_max_right ρ₀ 0]
  refine ⟨s, ρ, ystar, x, hρ_gt, hρ_pos, Function.injective_of_subsingleton _, ?_⟩
  have hnorm_y : ‖ystar‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [ystar]
  have hnorm_xy : ‖x - ystar‖ = 2 := by
    rw [PiLp.norm_eq_of_L2]
    have hsub : ∀ i : Fin 1, (x - ystar) i = (2 : ℝ) := fun i ↦ by
      fin_cases i
      change (3 : ℝ) - 1 = 2
      norm_num
    simp [hsub]
  have hdist_y : pointSetDist s ystar = 1 := by
    have hrange : Set.range s = {0} := by
      ext z
      simp [s]
    rw [pointSetDist_def, hrange, Metric.infDist_singleton, dist_zero_right, hnorm_y]
  have hK : kernelMatrix (gaussianCov ρ) s s = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [s]
  have hkrig : krigingWeights s ρ ystar = fun _ ↦ Real.exp (-(1 / (2 * ρ ^ 2))) := by
    rw [krigingWeights_def, hK, inv_one, Matrix.one_mulVec]
    ext i
    rw [gaussianCov_eq_exp]
    simp [s, hnorm_y]
  have hnorm_krig : ‖WithLp.toLp 2 (krigingWeights s ρ ystar)‖ =
      Real.exp (-(1 / (2 * ρ ^ 2))) := by
    rw [hkrig, PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq (Real.exp_pos _).le]
  rw [caseIEstimateLower_def, gaussianCov_eq_exp, hnorm_xy, hdist_y, hnorm_krig]
  have hcard : Real.sqrt (Fintype.card (Fin 1) : ℝ) = 1 := by norm_num
  rw [hcard, one_mul, one_pow, ← Real.exp_add]
  have hlt : -(2 ^ 2 / (2 * ρ ^ 2)) < -(1 / (2 * ρ ^ 2)) + -(1 / (2 * ρ ^ 2)) := by
    have hpos : 0 < 1 / ρ ^ 2 := by positivity
    linarith [show -(2 ^ 2 / (2 * ρ ^ 2)) = -2 * (1 / ρ ^ 2) by ring,
      show -(1 / (2 * ρ ^ 2)) + -(1 / (2 * ρ ^ 2)) = -(1 / ρ ^ 2) by ring]
  linarith [Real.exp_lt_exp.mpr hlt]

end BenchmarkEstimates

/-! ### 2. Noisy Spectral Regularization and Woodbury Identity -/

section NoisySpectral

/-- Strict Rayleigh-quotient lower bound for the noisy kernel matrix $K_{SS} + \tau^2 I$:
for $\rho > 0$, injective nodes $s$, and nonzero $v \in \mathbb{R}^\iota$,
$\tau^2 \|v\|_2^2 < v^{\mathsf{T}} (K_{SS} + \tau^2 I) v$. -/
theorem rayleigh_noisyKernelMatrix_gt {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (τ : ℝ) {v : ι → ℝ} (hv : v ≠ 0) :
    τ ^ 2 * dotProduct v v < dotProduct v (noisyKernelMatrix s ρ τ *ᵥ v) := by
  have hpos : 0 < dotProduct v (kernelMatrix (gaussianCov ρ) s s *ᵥ v) := by
    simpa only [star_trivial] using (posDef_kernelMatrix_gaussianCov hρ hs).dotProduct_mulVec_pos hv
  have hsplit : dotProduct v (noisyKernelMatrix s ρ τ *ᵥ v) =
      dotProduct v (kernelMatrix (gaussianCov ρ) s s *ᵥ v) + τ ^ 2 * dotProduct v v := by
    simp [noisyKernelMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul]
  linarith

/-- Non-strict Rayleigh-quotient lower bound for $K_{SS} + \tau^2 I$ without requiring node
injectivity: $\tau^2 \|v\|_2^2 \le v^{\mathsf{T}} (K_{SS} + \tau^2 I) v$ for all $v$. -/
theorem rayleigh_noisyKernelMatrix_ge {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (v : ι → ℝ) :
    τ ^ 2 * dotProduct v v ≤ dotProduct v (noisyKernelMatrix s ρ τ *ᵥ v) := by
  have hpsd : 0 ≤ dotProduct v (kernelMatrix (gaussianCov ρ) s s *ᵥ v) := by
    simpa only [star_trivial] using
      (posSemidef_kernelMatrix_gaussianCov hρ s).dotProduct_mulVec_nonneg v
  have hsplit : dotProduct v (noisyKernelMatrix s ρ τ *ᵥ v) =
      dotProduct v (kernelMatrix (gaussianCov ρ) s s *ᵥ v) + τ ^ 2 * dotProduct v v := by
    simp [noisyKernelMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul]
  linarith

/-- Hermitian property of `noisyKernelMatrix` over $\mathbb{R}$. -/
theorem isHermitian_noisyKernelMatrix {d : ℕ} {ι : Type*} [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) :
    (noisyKernelMatrix s ρ τ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_noisyKernelMatrix s ρ τ

/-- Every eigenvalue of $K_{SS} + \tau^2 I$ is strictly greater than $\tau^2$ for $\rho > 0$ and
pairwise distinct nodes $s$. -/
theorem eigenvalue_noisyKernelMatrix_gt {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (τ : ℝ) (i : ι) :
    τ ^ 2 < (isHermitian_noisyKernelMatrix s ρ τ).eigenvalues i := by
  set hH := isHermitian_noisyKernelMatrix s ρ τ
  set v : ι → ℝ := ⇑(hH.eigenvectorBasis i)
  have hnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : hH.eigenvectorBasis i = 0 := by
      ext j
      exact congr_fun hv0 j
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hvv : dotProduct v v = 1 := by
    have hinner : @inner ℝ (EuclideanSpace ℝ ι) _
        (hH.eigenvectorBasis i) (hH.eigenvectorBasis i) = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    simpa only [v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      using hinner
  have heig : hH.eigenvalues i = dotProduct v (noisyKernelMatrix s ρ τ *ᵥ v) := by
    simpa only [v, star_trivial, RCLike.re_to_real] using hH.eigenvalues_eq i
  rw [heig]
  simpa only [hvv, mul_one] using rayleigh_noisyKernelMatrix_gt hρ hs τ hv_ne

/-- Every eigenvalue of $K_{SS} + \tau^2 I$ is at least $\tau^2$ for $\rho > 0$ on any node family
$s$ (without injectivity). -/
theorem eigenvalue_noisyKernelMatrix_ge {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (i : ι) :
    τ ^ 2 ≤ (isHermitian_noisyKernelMatrix s ρ τ).eigenvalues i := by
  set hH := isHermitian_noisyKernelMatrix s ρ τ
  set v : ι → ℝ := ⇑(hH.eigenvectorBasis i)
  have hnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hvv : dotProduct v v = 1 := by
    have hinner : @inner ℝ (EuclideanSpace ℝ ι) _
        (hH.eigenvectorBasis i) (hH.eigenvectorBasis i) = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    simpa only [v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      using hinner
  have heig : hH.eigenvalues i = dotProduct v (noisyKernelMatrix s ρ τ *ᵥ v) := by
    simpa only [v, star_trivial, RCLike.re_to_real] using hH.eigenvalues_eq i
  rw [heig]
  simpa only [hvv, mul_one] using rayleigh_noisyKernelMatrix_ge hρ s τ v

/-- Sherman–Morrison–Woodbury inversion formula for low-rank-plus-noise matrices
$(\tau^2 I + U Q U^{\mathsf{T}})^{-1}$ with $\tau \ne 0$ and symmetric positive definite
core $Q$. -/
theorem woodbury_lowRank_add_noise {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {τ : ℝ} (hτ : τ ≠ 0)
    (U : Matrix ι κ ℝ) {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) :
    ((τ ^ 2) • (1 : Matrix ι ι ℝ) + U * Q * Uᵀ)⁻¹ =
      (τ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) -
        (τ ^ 2)⁻¹ • U * (Q⁻¹ + (τ ^ 2)⁻¹ • (Uᵀ * U))⁻¹ * ((τ ^ 2)⁻¹ • Uᵀ) := by
  have hP : ((τ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hτ)
  have hP_inv : ((τ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (τ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    have hsq : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
    let _ : Invertible (τ ^ 2) := invertibleOfNonzero hsq
    rw [Matrix.inv_smul (1 : Matrix ι ι ℝ) (τ ^ 2) (by simp), inv_one]
    rfl
  have hU : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hwood := hP.woodbury_inv_eq_sub' hQ U
  rw [hU, hP_inv] at hwood
  rw [hwood]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end NoisySpectral

/-! ### 3. Geometric Posterior Covariance and Variance Indicators -/

section GeometricIndicators

/-- Scaled nearest-node distance metric $h_\infty(x) = \rho^{-1} \mathrm{dist}(x, S)$. -/
noncomputable def scaledInfDist {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρ⁻¹ * pointSetDist s x

/-- Definitional unfolding of `scaledInfDist`. -/
theorem scaledInfDist_def {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledInfDist s ρ x = ρ⁻¹ * pointSetDist s x := by rfl

/-- Nonnegativity of `scaledInfDist` for $\rho > 0$. -/
theorem scaledInfDist_nonneg {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ scaledInfDist s ρ x := by
  rw [scaledInfDist_def]
  exact mul_nonneg (inv_nonneg.mpr hρ.le) (pointSetDist_nonneg s x)

/-- Vanishing of `scaledInfDist` at every observation node $s_i \in S$. -/
@[simp]
theorem scaledInfDist_node {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (i : ι) :
    scaledInfDist s ρ (s i) = 0 := by
  rw [scaledInfDist_def, pointSetDist_def, Metric.infDist_zero_of_mem (Set.mem_range_self i),
    mul_zero]

/-- Continuity of $x \mapsto h_\infty(x)$ on $\mathbb{R}^d$. -/
theorem continuous_scaledInfDist {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    Continuous (scaledInfDist s ρ) := by
  rw [show scaledInfDist s ρ = fun x ↦ ρ⁻¹ * Metric.infDist x (Set.range s) from
    funext fun x ↦ by rw [scaledInfDist_def, pointSetDist_def]]
  exact continuous_const.mul (Metric.continuous_infDist_pt (Set.range s))

/-- Scaled root-sum-of-squares distance metric
$h_2(x) = \rho^{-1} \left(\sum_{i \in \iota} \|x - s_i\|^2\right)^{1/2}$. -/
noncomputable def scaledL2Dist {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρ⁻¹ * Real.sqrt (∑ i : ι, ‖x - s i‖ ^ 2)

/-- Definitional unfolding of `scaledL2Dist`. -/
theorem scaledL2Dist_def {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledL2Dist s ρ x = ρ⁻¹ * Real.sqrt (∑ i : ι, ‖x - s i‖ ^ 2) := by rfl

/-- Nonnegativity of `scaledL2Dist` for $\rho > 0$. -/
theorem scaledL2Dist_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ scaledL2Dist s ρ x := by
  rw [scaledL2Dist_def]
  exact mul_nonneg (inv_nonneg.mpr hρ.le) (Real.sqrt_nonneg _)

/-- Continuity of $x \mapsto h_2(x)$ on $\mathbb{R}^d$. -/
theorem continuous_scaledL2Dist {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    Continuous (scaledL2Dist s ρ) := by
  rw [show scaledL2Dist s ρ = fun x ↦ ρ⁻¹ * Real.sqrt (∑ i : ι, ‖x - s i‖ ^ 2) from rfl]
  fun_prop

/-- Small-bandwidth relative posterior covariance indicator:
$g_{\mathrm{small}}(x, y) = \sqrt{h_\infty(x) h_\infty(y)}\, \kappa_\rho(x, y)$. -/
noncomputable def smallBandwidthIndicator {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (scaledInfDist s ρ x * scaledInfDist s ρ y) * gaussianCov ρ x y

/-- Definitional unfolding of `smallBandwidthIndicator`. -/
theorem smallBandwidthIndicator_def {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    smallBandwidthIndicator s ρ x y =
      Real.sqrt (scaledInfDist s ρ x * scaledInfDist s ρ y) * gaussianCov ρ x y := by rfl

/-- Nonnegativity of `smallBandwidthIndicator` for all bandwidths $\rho$. -/
theorem smallBandwidthIndicator_nonneg {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ smallBandwidthIndicator s ρ x y := by
  rw [smallBandwidthIndicator_def]
  exact mul_nonneg (Real.sqrt_nonneg _) (gaussianCov_pos ρ x y).le

/-- Symmetry of `smallBandwidthIndicator`:
$g_{\mathrm{small}}(x, y) = g_{\mathrm{small}}(y, x)$. -/
theorem smallBandwidthIndicator_symm {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    smallBandwidthIndicator s ρ x y = smallBandwidthIndicator s ρ y x := by
  rw [smallBandwidthIndicator_def, smallBandwidthIndicator_def, mul_comm (scaledInfDist s ρ x),
    gaussianCov_symm]

/-- Vanishing of `smallBandwidthIndicator` whenever $x \in \mathrm{range}(s)$. -/
theorem smallBandwidthIndicator_eq_zero_left {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Set.range s) (y : EuclideanSpace ℝ (Fin d)) :
    smallBandwidthIndicator s ρ x y = 0 := by
  rcases hx with ⟨i, rfl⟩
  simp [smallBandwidthIndicator_def]

/-- Vanishing of `smallBandwidthIndicator` whenever $y \in \mathrm{range}(s)$. -/
theorem smallBandwidthIndicator_eq_zero_right {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Set.range s) :
    smallBandwidthIndicator s ρ x y = 0 := by
  rw [smallBandwidthIndicator_symm]
  exact smallBandwidthIndicator_eq_zero_left s ρ hy x

/-- Joint continuity of `smallBandwidthIndicator` on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem continuous_smallBandwidthIndicator {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      smallBandwidthIndicator s ρ p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      smallBandwidthIndicator s ρ p.1 p.2) =
      fun p ↦ Real.sqrt (scaledInfDist s ρ p.1 * scaledInfDist s ρ p.2) *
        gaussianCov ρ p.1 p.2 from rfl]
  exact (((continuous_scaledInfDist s ρ).comp continuous_fst).mul
    ((continuous_scaledInfDist s ρ).comp continuous_snd)).sqrt.mul (continuous_gaussianCov ρ)

/-- Large-bandwidth relative posterior covariance indicator:
$g_{\mathrm{large}}(x, y) = h_\infty(x) h_\infty(y) h_2(x) h_2(y)$. -/
noncomputable def largeBandwidthIndicator {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  scaledInfDist s ρ x * scaledInfDist s ρ y * scaledL2Dist s ρ x * scaledL2Dist s ρ y

/-- Definitional unfolding of `largeBandwidthIndicator`. -/
theorem largeBandwidthIndicator_def {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    largeBandwidthIndicator s ρ x y =
      scaledInfDist s ρ x * scaledInfDist s ρ y * scaledL2Dist s ρ x * scaledL2Dist s ρ y := by
  rfl

/-- Tensor-product factorization of `largeBandwidthIndicator`:
$g_{\mathrm{large}}(x, y) = (h_\infty(x) h_2(x)) (h_\infty(y) h_2(y))$. -/
theorem largeBandwidthIndicator_eq_mul {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    largeBandwidthIndicator s ρ x y =
      (scaledInfDist s ρ x * scaledL2Dist s ρ x) *
        (scaledInfDist s ρ y * scaledL2Dist s ρ y) := by
  rw [largeBandwidthIndicator_def]
  ring

/-- Nonnegativity of `largeBandwidthIndicator` for $\rho > 0$. -/
theorem largeBandwidthIndicator_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ largeBandwidthIndicator s ρ x y := by
  rw [largeBandwidthIndicator_eq_mul]
  exact mul_nonneg (mul_nonneg (scaledInfDist_nonneg s hρ x) (scaledL2Dist_nonneg s hρ x))
    (mul_nonneg (scaledInfDist_nonneg s hρ y) (scaledL2Dist_nonneg s hρ y))

/-- Symmetry of `largeBandwidthIndicator`:
$g_{\mathrm{large}}(x, y) = g_{\mathrm{large}}(y, x)$. -/
theorem largeBandwidthIndicator_symm {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    largeBandwidthIndicator s ρ x y = largeBandwidthIndicator s ρ y x := by
  rw [largeBandwidthIndicator_def, largeBandwidthIndicator_def]
  ring

/-- Vanishing of `largeBandwidthIndicator` whenever $x \in \mathrm{range}(s)$. -/
theorem largeBandwidthIndicator_eq_zero_left {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Set.range s) (y : EuclideanSpace ℝ (Fin d)) :
    largeBandwidthIndicator s ρ x y = 0 := by
  rcases hx with ⟨i, rfl⟩
  simp [largeBandwidthIndicator_def]

/-- Vanishing of `largeBandwidthIndicator` whenever $y \in \mathrm{range}(s)$. -/
theorem largeBandwidthIndicator_eq_zero_right {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Set.range s) :
    largeBandwidthIndicator s ρ x y = 0 := by
  rw [largeBandwidthIndicator_symm]
  exact largeBandwidthIndicator_eq_zero_left s ρ hy x

/-- Joint continuity of `largeBandwidthIndicator` on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem continuous_largeBandwidthIndicator {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      largeBandwidthIndicator s ρ p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      largeBandwidthIndicator s ρ p.1 p.2) =
      fun p ↦ scaledInfDist s ρ p.1 * scaledInfDist s ρ p.2 *
        scaledL2Dist s ρ p.1 * scaledL2Dist s ρ p.2 from rfl]
  exact ((((continuous_scaledInfDist s ρ).comp continuous_fst).mul
    ((continuous_scaledInfDist s ρ).comp continuous_snd)).mul
    ((continuous_scaledL2Dist s ρ).comp continuous_fst)).mul
    ((continuous_scaledL2Dist s ρ).comp continuous_snd)

/-- Rescaled absolute posterior covariance indicator on a domain $\Omega$:
$\left(\sup_{p \in \Omega \times \Omega} |R(p_1, p_2)|\right) \cdot
\frac{g(x, y)}{\sup_{p \in \Omega \times \Omega} g(p_1, p_2)}$. -/
noncomputable def absIndicator {E : Type*} (R g : E → E → ℝ) (Ω : Set E) (x y : E) : ℝ :=
  (⨆ p : Ω × Ω, |R p.1 p.2|) * (g x y / ⨆ p : Ω × Ω, g p.1 p.2)

/-- Definitional unfolding of `absIndicator`. -/
theorem absIndicator_def {E : Type*} (R g : E → E → ℝ) (Ω : Set E) (x y : E) :
    absIndicator R g Ω x y =
      (⨆ p : Ω × Ω, |R p.1 p.2|) * (g x y / ⨆ p : Ω × Ω, g p.1 p.2) := by rfl

/-- Nonnegativity of `absIndicator` whenever $g(x, y) \ge 0$ and the supremum of $g$ over
$\Omega \times \Omega$ is nonnegative. -/
theorem absIndicator_nonneg {E : Type*} (R g : E → E → ℝ) (Ω : Set E) {x y : E}
    (hg_xy : 0 ≤ g x y) (hg_sup : 0 ≤ ⨆ p : Ω × Ω, g p.1 p.2) :
    0 ≤ absIndicator R g Ω x y := by
  rw [absIndicator_def]
  exact mul_nonneg (Real.iSup_nonneg fun p ↦ abs_nonneg _) (div_nonneg hg_xy hg_sup)

/-- Peak-matching normalization of `absIndicator`: whenever the supremum of $g$ over
$\Omega \times \Omega$ is strictly positive, the supremum of `absIndicator R g Ω` over
$\Omega \times \Omega$ equals the supremum of $|R|$ over $\Omega \times \Omega$. -/
theorem iSup_absIndicator_eq {E : Type*} (R g : E → E → ℝ) (Ω : Set E)
    (hg_pos : 0 < ⨆ p : Ω × Ω, g p.1 p.2) :
    (⨆ p : Ω × Ω, absIndicator R g Ω p.1 p.2) = ⨆ p : Ω × Ω, |R p.1 p.2| := by
  have hR_nonneg : 0 ≤ ⨆ p : Ω × Ω, |R p.1 p.2| := Real.iSup_nonneg fun p ↦ abs_nonneg _
  set M := ⨆ p : Ω × Ω, |R p.1 p.2|
  set G := ⨆ p : Ω × Ω, g p.1 p.2
  have hrew : (fun p : Ω × Ω ↦ absIndicator R g Ω p.1 p.2) =
      fun p ↦ (M / G) * g p.1 p.2 := by
    ext p
    rw [absIndicator_def]
    ring
  rw [hrew, ← Real.mul_iSup_of_nonneg (div_nonneg hR_nonneg hg_pos.le)]
  exact div_mul_cancel₀ M hg_pos.ne'

/-- Peak-matching normalization of `absIndicator` on a compact domain $\Omega$: if $g$ is
jointly continuous on $E \times E$ and strictly positive at some $(x_0, y_0) \in \Omega \times
\Omega$, then the supremum of `absIndicator R g Ω` over $\Omega \times \Omega$ equals the
supremum of $|R|$ over $\Omega \times \Omega$. -/
theorem iSup_absIndicator_eq_of_isCompact {E : Type*} [TopologicalSpace E] (R g : E → E → ℝ)
    {Ω : Set E} (hΩ : IsCompact Ω) (hg_cont : Continuous (fun p : E × E ↦ g p.1 p.2))
    {x₀ y₀ : E} (hx₀ : x₀ ∈ Ω) (hy₀ : y₀ ∈ Ω) (hg_pos : 0 < g x₀ y₀) :
    (⨆ p : Ω × Ω, absIndicator R g Ω p.1 p.2) = ⨆ p : Ω × Ω, |R p.1 p.2| := by
  have _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  have hg_sub_cont : Continuous (fun p : Ω × Ω ↦ g p.1 p.2) :=
    hg_cont.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  have hg_bdd : BddAbove (Set.range fun p : Ω × Ω ↦ g p.1 p.2) :=
    (isCompact_range hg_sub_cont).bddAbove
  have hsup_pos : 0 < ⨆ p : Ω × Ω, g p.1 p.2 :=
    lt_of_lt_of_le hg_pos (le_ciSup hg_bdd (⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩))
  exact iSup_absIndicator_eq R g Ω hsup_pos

/-- Small-bandwidth unit-variance posterior variance indicator:
$\mathcal{V}(x) = 1 - \exp(-\mathrm{dist}(x, S)^2 / (2\rho^2))$. -/
noncomputable def smallBandwidthVarIndicator {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - Real.exp (-(pointSetDist s x ^ 2 / (2 * ρ ^ 2)))

/-- Definitional unfolding of `smallBandwidthVarIndicator`. -/
theorem smallBandwidthVarIndicator_def {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smallBandwidthVarIndicator s ρ x =
      1 - Real.exp (-(pointSetDist s x ^ 2 / (2 * ρ ^ 2))) := by rfl

/-- Nonnegativity of `smallBandwidthVarIndicator`: $0 \le \mathcal{V}(x)$. -/
theorem smallBandwidthVarIndicator_nonneg {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ smallBandwidthVarIndicator s ρ x := by
  rw [smallBandwidthVarIndicator_def, sub_nonneg, Real.exp_le_one_iff]
  have hnn : 0 ≤ pointSetDist s x ^ 2 / (2 * ρ ^ 2) := by positivity
  linarith

/-- Strict unit upper bound on `smallBandwidthVarIndicator`: $\mathcal{V}(x) < 1$. -/
theorem smallBandwidthVarIndicator_lt_one {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smallBandwidthVarIndicator s ρ x < 1 := by
  rw [smallBandwidthVarIndicator_def]
  linarith [Real.exp_pos (-(pointSetDist s x ^ 2 / (2 * ρ ^ 2)))]

/-- Exact vanishing of `smallBandwidthVarIndicator` at every observation node $s_i \in S$. -/
@[simp]
theorem smallBandwidthVarIndicator_node {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (i : ι) :
    smallBandwidthVarIndicator s ρ (s i) = 0 := by
  rw [smallBandwidthVarIndicator_def, pointSetDist_def,
    Metric.infDist_zero_of_mem (Set.mem_range_self i)]
  simp

/-- Scaled small-bandwidth posterior variance indicator:
$\mathcal{V}_{\sigma^2}(x) = \sigma^2 \left(1 - \exp(-\mathrm{dist}(x, S)^2 / (2\rho^2))\right)$. -/
noncomputable def scaledSmallBandwidthVarIndicator {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ ^ 2 * smallBandwidthVarIndicator s ρ x

/-- Definitional unfolding of `scaledSmallBandwidthVarIndicator`. -/
theorem scaledSmallBandwidthVarIndicator_def {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledSmallBandwidthVarIndicator s σ ρ x = σ ^ 2 * smallBandwidthVarIndicator s ρ x := by rfl

/-- Nonnegativity of `scaledSmallBandwidthVarIndicator`: $0 \le \mathcal{V}_{\sigma^2}(x)$. -/
theorem scaledSmallBandwidthVarIndicator_nonneg {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ scaledSmallBandwidthVarIndicator s σ ρ x := by
  rw [scaledSmallBandwidthVarIndicator_def]
  exact mul_nonneg (sq_nonneg σ) (smallBandwidthVarIndicator_nonneg s ρ x)

/-- Prior-variance upper bound on `scaledSmallBandwidthVarIndicator`:
$\mathcal{V}_{\sigma^2}(x) \le \sigma^2$. -/
theorem scaledSmallBandwidthVarIndicator_le_sq {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledSmallBandwidthVarIndicator s σ ρ x ≤ σ ^ 2 := by
  rw [scaledSmallBandwidthVarIndicator_def]
  have hle : smallBandwidthVarIndicator s ρ x ≤ 1 :=
    (smallBandwidthVarIndicator_lt_one s ρ x).le
  nlinarith [sq_nonneg σ]

/-- Exact vanishing of `scaledSmallBandwidthVarIndicator` at every observation node
$s_i \in S$. -/
@[simp]
theorem scaledSmallBandwidthVarIndicator_node {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ) (i : ι) :
    scaledSmallBandwidthVarIndicator s σ ρ (s i) = 0 := by
  rw [scaledSmallBandwidthVarIndicator_def, smallBandwidthVarIndicator_node, mul_zero]

/-- Asymptotic convergence of `pointSetDist s x` to $+\infty$ along `cocompact` for any finite
nonempty observation family `s`. -/
theorem tendsto_pointSetDist_atTop_cocompact {d : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) :
    Tendsto (pointSetDist s) (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [tendsto_atTop]
  intro B
  let M : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ ‖s i‖)
  have hM : ∀ i : ι, ‖s i‖ ≤ M := fun i ↦ Finset.le_sup' (fun j : ι ↦ ‖s j‖) (Finset.mem_univ i)
  have hmem : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max B 0 + M))ᶜ ∈
      cocompact (EuclideanSpace ℝ (Fin d)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) _).compl_mem_cocompact
  refine Filter.mem_of_superset hmem fun x hx ↦ ?_
  have hx_gt : max B 0 + M < ‖x‖ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx
  obtain ⟨i, hi⟩ := exists_mem_pointSetDist s x
  have htri : ‖x‖ - ‖s i‖ ≤ ‖x - s i‖ := norm_sub_norm_le x (s i)
  change B ≤ pointSetDist s x
  rw [← hi]
  linarith [hM i, le_max_left B 0]

/-- Convergence of the scaled small-bandwidth posterior variance indicator to the prior variance
$\sigma^2$ as $x \to \infty$ (along `cocompact`), for every $\rho > 0$ and finite nonempty
observation set $S$. -/
theorem tendsto_scaledSmallBandwidthVarIndicator_cocompact {d : ℕ} {ι : Type*} [Finite ι]
    [Nonempty ι] (s : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (scaledSmallBandwidthVarIndicator s σ ρ)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 (σ ^ 2)) := by
  have hdist : Tendsto (pointSetDist s) (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
    tendsto_pointSetDist_atTop_cocompact s
  have hsq : Tendsto (fun x ↦ pointSetDist s x ^ 2)
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
    have hpow : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    exact hpow.comp hdist
  have hdiv : Tendsto (fun x ↦ pointSetDist s x ^ 2 / (2 * ρ ^ 2))
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
    hsq.atTop_div_const (by positivity)
  have hneg : Tendsto (fun x ↦ -(pointSetDist s x ^ 2 / (2 * ρ ^ 2)))
      (cocompact (EuclideanSpace ℝ (Fin d))) atBot :=
    tendsto_neg_atTop_atBot.comp hdiv
  have hexp : Tendsto (fun x ↦ Real.exp (-(pointSetDist s x ^ 2 / (2 * ρ ^ 2))))
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hsub : Tendsto (smallBandwidthVarIndicator s ρ)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    rw [show smallBandwidthVarIndicator s ρ =
        fun x ↦ 1 - Real.exp (-(pointSetDist s x ^ 2 / (2 * ρ ^ 2))) from
      funext fun x ↦ smallBandwidthVarIndicator_def s ρ x]
    simpa only [sub_zero] using tendsto_const_nhds.sub hexp
  have hmul : Tendsto (scaledSmallBandwidthVarIndicator s σ ρ)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 (σ ^ 2 * 1)) := by
    rw [show scaledSmallBandwidthVarIndicator s σ ρ =
        fun x ↦ σ ^ 2 * smallBandwidthVarIndicator s ρ x from
      funext fun x ↦ scaledSmallBandwidthVarIndicator_def s σ ρ x]
    exact tendsto_const_nhds.mul hsub
  simpa only [mul_one] using hmul

/-- Large-bandwidth posterior variance indicator relative to a reference point $z$:
$\mathcal{V}_{\sigma^2}(x) = \frac{\mathrm{dist}(x, S)}{\mathrm{dist}(z, S)}\,
\mathrm{Var}^{(\sigma)}(z)$. -/
noncomputable def largeBandwidthVarIndicator {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (pointSetDist s x / pointSetDist s z) * scaledPosteriorVar s σ ρ z

/-- Definitional unfolding of `largeBandwidthVarIndicator`. -/
theorem largeBandwidthVarIndicator_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) :
    largeBandwidthVarIndicator s σ ρ z x =
      (pointSetDist s x / pointSetDist s z) * scaledPosteriorVar s σ ρ z := by rfl

/-- Exact vanishing of `largeBandwidthVarIndicator` at every observation node $s_i \in S$. -/
@[simp]
theorem largeBandwidthVarIndicator_node {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (i : ι) :
    largeBandwidthVarIndicator s σ ρ z (s i) = 0 := by
  rw [largeBandwidthVarIndicator_def, pointSetDist_def,
    Metric.infDist_zero_of_mem (Set.mem_range_self i), zero_div, zero_mul]

/-- Exactness of `largeBandwidthVarIndicator` at any reference point $z \notin \mathrm{range}(s)$
for a finite nonempty observation set. -/
theorem largeBandwidthVarIndicator_self {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∉ Set.range s) :
    largeBandwidthVarIndicator s σ ρ z z = scaledPosteriorVar s σ ρ z := by
  rw [largeBandwidthVarIndicator_def]
  have hpos : 0 < pointSetDist s z := pointSetDist_pos_of_notMem s hz
  rw [div_self hpos.ne', one_mul]

/-- Nonnegativity of `largeBandwidthVarIndicator` for $\rho > 0$, injective $s$, and arbitrary
prior amplitude $\sigma \in \mathbb{R}$. -/
theorem largeBandwidthVarIndicator_nonneg {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (σ : ℝ) (z x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ largeBandwidthVarIndicator s σ ρ z x := by
  rw [largeBandwidthVarIndicator_def]
  have hratio : 0 ≤ pointSetDist s x / pointSetDist s z :=
    div_nonneg (pointSetDist_nonneg s x) (pointSetDist_nonneg s z)
  have hvar : 0 ≤ scaledPosteriorVar s σ ρ z := by
    by_cases hσ : σ = 0
    · subst hσ
      simp [scaledPosteriorVar_def, scaledPosteriorCov_def, scaledGaussianCov_def]
    · rw [scaledPosteriorVar_eq_sq_mul s hσ ρ z]
      exact mul_nonneg (sq_nonneg σ) (posteriorVar_nonneg hρ hs z)
  exact mul_nonneg hratio hvar

end GeometricIndicators

/-! ### 4. Algorithmic Formulas and Exponential Covariance -/

section AlgorithmicAndExponential

/-- Cost-equivalent rank $k$ solving $k^2 + N k = r_0^2 + N r_0 + \mathrm{nnz}$:
$k = \frac{-N + \sqrt{N^2 + 4(r_0^2 + N r_0 + \mathrm{nnz})}}{2}$. -/
noncomputable def costEquivRank (N r₀ nnz : ℝ) : ℝ :=
  (-N + Real.sqrt (N ^ 2 + 4 * (r₀ ^ 2 + N * r₀ + nnz))) / 2

/-- Definitional unfolding of `costEquivRank`. -/
theorem costEquivRank_def (N r₀ nnz : ℝ) :
    costEquivRank N r₀ nnz =
      (-N + Real.sqrt (N ^ 2 + 4 * (r₀ ^ 2 + N * r₀ + nnz))) / 2 := by rfl

/-- Storage-cost quadratic identity: for $N, r_0, \mathrm{nnz} \ge 0$,
$k = \mathrm{costEquivRank}(N, r_0, \mathrm{nnz})$ satisfies
$k^2 + N k = r_0^2 + N r_0 + \mathrm{nnz}$. -/
theorem costEquivRank_sq_add {N r₀ nnz : ℝ} (hN : 0 ≤ N) (hr₀ : 0 ≤ r₀) (hnnz : 0 ≤ nnz) :
    costEquivRank N r₀ nnz ^ 2 + N * costEquivRank N r₀ nnz = r₀ ^ 2 + N * r₀ + nnz := by
  rw [costEquivRank_def]
  have hdisc : 0 ≤ N ^ 2 + 4 * (r₀ ^ 2 + N * r₀ + nnz) := by positivity
  have hsq : Real.sqrt (N ^ 2 + 4 * (r₀ ^ 2 + N * r₀ + nnz)) ^ 2 =
      N ^ 2 + 4 * (r₀ ^ 2 + N * r₀ + nnz) := Real.sq_sqrt hdisc
  nlinarith

/-- Monotonicity of `costEquivRank`: adding a sparse correction ($\mathrm{nnz} \ge 0$) yields
a cost-equivalent rank $k \ge r_0$ whenever $N, r_0, \mathrm{nnz} \ge 0$. -/
theorem le_costEquivRank {N r₀ nnz : ℝ} (hN : 0 ≤ N) (hr₀ : 0 ≤ r₀) (hnnz : 0 ≤ nnz) :
    r₀ ≤ costEquivRank N r₀ nnz := by
  rw [costEquivRank_def]
  have hle : (N + 2 * r₀) ^ 2 ≤ N ^ 2 + 4 * (r₀ ^ 2 + N * r₀ + nnz) := by nlinarith
  have hsqrt : N + 2 * r₀ ≤ Real.sqrt (N ^ 2 + 4 * (r₀ ^ 2 + N * r₀ + nnz)) := by
    calc N + 2 * r₀ = Real.sqrt ((N + 2 * r₀) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (N ^ 2 + 4 * (r₀ ^ 2 + N * r₀ + nnz)) := Real.sqrt_le_sqrt hle
  linarith

/-- Adaptive Factorized Nyström (AFN) preconditioner in $2 \times 2$ block Cholesky form:
$M = \begin{bmatrix} L & 0 \\ K_{TS} L^{-\mathsf{T}} & G^{-1} \end{bmatrix}
\begin{bmatrix} L^{\mathsf{T}} & L^{-1} K_{ST} \\ 0 & G^{-\mathsf{T}} \end{bmatrix}$. -/
noncomputable def afnPreconditioner {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (K_TS : Matrix κ ι ℝ) (K_ST : Matrix ι κ ℝ)
    (L : Matrix ι ι ℝ) (G : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks L 0 (K_TS * L⁻¹ᵀ) G⁻¹ * Matrix.fromBlocks Lᵀ (L⁻¹ * K_ST) 0 G⁻¹ᵀ

/-- Definitional unfolding of `afnPreconditioner`. -/
theorem afnPreconditioner_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (K_TS : Matrix κ ι ℝ) (K_ST : Matrix ι κ ℝ)
    (L : Matrix ι ι ℝ) (G : Matrix κ κ ℝ) :
    afnPreconditioner K_TS K_ST L G =
      Matrix.fromBlocks L 0 (K_TS * L⁻¹ᵀ) G⁻¹ * Matrix.fromBlocks Lᵀ (L⁻¹ * K_ST) 0 G⁻¹ᵀ := by
  rfl

/-- Explicit block expansion of `afnPreconditioner`: if $L$ is nonsingular with
$L L^{\mathsf{T}} = K_{SS}$, then
$M = \begin{bmatrix} K_{SS} & K_{ST} \\ K_{TS} & K_{TS} K_{SS}^{-1} K_{ST} + (G^{\mathsf{T}} G)^{-1}
\end{bmatrix}$. -/
theorem afnPreconditioner_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {K_SS : Matrix ι ι ℝ} {K_TS : Matrix κ ι ℝ} {K_ST : Matrix ι κ ℝ}
    {L : Matrix ι ι ℝ} {G : Matrix κ κ ℝ}
    (hL : IsUnit L.det) (hLL : L * Lᵀ = K_SS) :
    afnPreconditioner K_TS K_ST L G =
      Matrix.fromBlocks K_SS K_ST K_TS (K_TS * K_SS⁻¹ * K_ST + (Gᵀ * G)⁻¹) := by
  rw [afnPreconditioner_def, Matrix.fromBlocks_multiply]
  have hLT : IsUnit Lᵀ.det := by simpa [Matrix.det_transpose] using hL
  have hKinv : K_SS⁻¹ = L⁻¹ᵀ * L⁻¹ := by
    rw [← hLL, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv L]
  have hGinv : G⁻¹ * G⁻¹ᵀ = (Gᵀ * G)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv G]
  congr 1
  · rw [Matrix.zero_mul, add_zero, hLL]
  · rw [Matrix.zero_mul, add_zero, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hL, Matrix.one_mul]
  · rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc, Matrix.transpose_nonsing_inv L,
      Matrix.nonsing_inv_mul Lᵀ hLT, Matrix.mul_one]
  · rw [hKinv, hGinv]
    simp only [Matrix.mul_assoc]

/-- Symmetry of `afnPreconditioner` whenever $K_{TS} = K_{ST}^{\mathsf{T}}$. -/
theorem isSymm_afnPreconditioner {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {K_TS : Matrix κ ι ℝ} {K_ST : Matrix ι κ ℝ}
    (L : Matrix ι ι ℝ) (G : Matrix κ κ ℝ) (hsym : K_TS = K_STᵀ) :
    (afnPreconditioner K_TS K_ST L G).IsSymm := by
  simp [Matrix.IsSymm, afnPreconditioner_def, Matrix.transpose_mul, Matrix.fromBlocks_transpose,
    hsym]

/-- Exact recovery theorem for `afnPreconditioner`: when $G^{\mathsf{T}} G$ equals the exact
Schur-complement inverse $(K_{TT} - K_{TS} K_{SS}^{-1} K_{ST})^{-1}$, the AFN preconditioner
recovers the exact $2 \times 2$ block matrix
$\begin{bmatrix} K_{SS} & K_{ST} \\ K_{TS} & K_{TT} \end{bmatrix}$. -/
theorem afnPreconditioner_exact {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {K_SS : Matrix ι ι ℝ} {K_TS : Matrix κ ι ℝ} {K_ST : Matrix ι κ ℝ} {K_TT : Matrix κ κ ℝ}
    {L : Matrix ι ι ℝ} {G : Matrix κ κ ℝ}
    (hL : IsUnit L.det) (hLL : L * Lᵀ = K_SS)
    (hR : IsUnit (K_TT - K_TS * K_SS⁻¹ * K_ST).det)
    (hGG : Gᵀ * G = (K_TT - K_TS * K_SS⁻¹ * K_ST)⁻¹) :
    afnPreconditioner K_TS K_ST L G = Matrix.fromBlocks K_SS K_ST K_TS K_TT := by
  rw [afnPreconditioner_eq hL hLL, hGG, Matrix.nonsing_inv_nonsing_inv _ hR,
    add_sub_cancel]

/-- Concrete canonical Cholesky factor $L$ of the Gaussian nodal kernel matrix $K_{SS}$ on
`Fin r` obtained via `TauCeti.cholesky`, satisfying $L L^{\mathsf{T}} = K_{SS}$ and
$\mathrm{IsUnit}(\det L)$. -/
theorem cholesky_kernelMatrix_gaussianCov {d r : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {s : Fin r → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s) :
    let K_SS := kernelMatrix (gaussianCov ρ) s s
    let hPD : K_SS.PosDef := posDef_kernelMatrix_gaussianCov hρ hs
    let A : TauCeti.PosDefMatrix r :=
      ⟨⟨K_SS, hPD.isHermitian⟩, hPD⟩
    let L : Matrix (Fin r) (Fin r) ℝ := (TauCeti.cholesky A).1
    L * Lᵀ = K_SS ∧ IsUnit L.det := by
  dsimp only
  set K_SS := kernelMatrix (gaussianCov ρ) s s
  have hPD : K_SS.PosDef := posDef_kernelMatrix_gaussianCov hρ hs
  let A : TauCeti.PosDefMatrix r := ⟨⟨K_SS, hPD.isHermitian⟩, hPD⟩
  let L : Matrix (Fin r) (Fin r) ℝ := (TauCeti.cholesky A).1
  have hLL : L * Lᵀ = K_SS := TauCeti.cholesky_mul_transpose A
  refine ⟨hLL, ?_⟩
  have hdet_sq : L.det * L.det = K_SS.det := by
    calc L.det * L.det = L.det * Lᵀ.det := by rw [Matrix.det_transpose]
      _ = (L * Lᵀ).det := (Matrix.det_mul L Lᵀ).symm
      _ = K_SS.det := by rw [hLL]
  have hdet_ne : L.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_sq
    exact hPD.det_pos.ne' hdet_sq.symm
  exact Ne.isUnit hdet_ne

/-- Exponential prior covariance kernel $\kappa_\rho^{\mathrm{exp}}(u, v) =
\exp(-\|u - v\| / \rho)$, realized via the canonical Matérn $C^0$ kernel
`RadialBasis.maternC0Kernel (1 / ρ)`. -/
noncomputable def expCov {d : ℕ} (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RadialBasis.maternC0Kernel (1 / ρ) u v

/-- Definitional unfolding of `expCov`. -/
theorem expCov_def {d : ℕ} (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    expCov ρ u v = RadialBasis.maternC0Kernel (1 / ρ) u v := by rfl

/-- Explicit exponential formula for `expCov`:
$\kappa_\rho^{\mathrm{exp}}(u, v) = \exp(-\|u - v\| / \rho)$. -/
theorem expCov_eq_exp {d : ℕ} (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    expCov ρ u v = Real.exp (-(‖u - v‖ / ρ)) := by
  rw [expCov_def, RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def]
  ring_nf

/-- Strict positive definiteness of `expCov ρ` for every bandwidth $\rho > 0$. -/
theorem isStrictlyPosDefKernel_expCov {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    Matrix.IsStrictlyPosDefKernel (expCov (d := d) ρ) := by
  rw [show expCov (d := d) ρ = RadialBasis.maternC0Kernel (1 / ρ) from rfl]
  exact RadialBasis.isStrictlyPosDefKernel_maternC0Kernel (by positivity)

/-- Non-differentiability of the one-dimensional exponential covariance kernel along the diagonal
(smoothness contrast with the smooth Gaussian kernel `gaussianCov`): for $\rho > 0$,
$x \mapsto \kappa_\rho^{\mathrm{exp}}(x, 0)$ is not differentiable at $0$. -/
theorem not_differentiableAt_expCov_diag {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ DifferentiableAt ℝ
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ expCov ρ x 0) 0 := by
  intro hdiff
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  have hdiff0 : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ expCov ρ x 0) (ι 0) := by
    rwa [map_zero]
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ expCov ρ (ι t) 0) 0 :=
    hdiff0.comp 0 ι.differentiableAt
  have heq : (fun t : ℝ ↦ expCov ρ (ι t) 0) =
      fun t : ℝ ↦ RadialBasis.maternC0Kernel (1 / ρ) t 0 := by
    ext t
    have hnorm : ‖ι t - 0‖ = ‖t - 0‖ := by
      rw [sub_zero, sub_zero, PiLp.norm_eq_of_L2]
      simp [ι, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [expCov_def, RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Kernel_def, hnorm]
  rw [heq] at hcomp
  exact RadialBasis.not_differentiableAt_maternC0Kernel_diag (by positivity) hcomp

end AlgorithmicAndExponential

end Papers.arxiv_2408_07379
