module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassilis Kalantzis, Yuanzhe Xi, Lior
   Horesh, Yousef Saad, "Straggler-Tolerant Stationary Methods for Linear Systems",
   arXiv:2407.01098, https://arxiv.org/abs/2407.01098, DOI: https://doi.org/10.1137/24m1673346.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01098.SamplingRealizations

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Straggler-Tolerant Richardson Iteration and Convergence in Expectation (`arXiv:2407.01098`)

Deterministic and stochastic convergence analysis of stationary Richardson iteration and its
straggler-tolerant row-sampled counterpart (`arXiv:2407.01098`):
1. Classical Richardson error recurrence, Euclidean $\ell_2$ norm contraction bound, spectral-radius
   convergence, and optimal SPD step size $\omega_{\mathrm{CR}} = 2 / (\lambda_1 + \lambda_N)$ with
   contraction factor $1 - 2 / (1 + \kappa(A))$.
2. Fixed-point mismatch when $\omega \neq \widehat{\omega}$ even under $\mathcal{T} = \{1, \dots,
   N\}$, unrolled iterate expansions, and a $2 \times 2$ SPD counterexample to the stray $\omega$
   factor on `paper.tex:457`.
3. Unbiasedness $\mathbb{E}[\widehat{z}_m] = z_m$ under $\widehat{\omega} = (N / \mathbb{E}[T])
   \omega$, asymptotic bias under $\widehat{\omega} = \omega$, and convergence $\lim_{m \to \infty}
   \mathbb{E}[\widehat{z}_m] = A^{-1} v$.

## Main declarations

- `Papers.arxiv_2407_01098.classicalRichardsonIter_sub_eq_pow_mulVec`,
  `Papers.arxiv_2407_01098.norm_toLp_classicalRichardsonIter_sub_le`,
  `Papers.arxiv_2407_01098.tendsto_classicalRichardsonIter_of_spectralRadius_lt_one`,
  `Papers.arxiv_2407_01098.optimalRichardsonOmega`,
  `Papers.arxiv_2407_01098.l2_opNorm_one_sub_optimalRichardsonOmega_smul`,
  `Papers.arxiv_2407_01098.spectralRadius_one_sub_optimalRichardsonOmega_smul`.
- `Papers.arxiv_2407_01098.stragglerRichardsonStep_univ_ne_self`,
  `Papers.arxiv_2407_01098.stragglerRichardsonIter_eq_revProd_add_sum`,
  `Papers.arxiv_2407_01098.classicalRichardsonIter_eq_pow_add_sum`,
  `Papers.arxiv_2407_01098.lem2_display_extra_omega_counterexample`.
- `Papers.arxiv_2407_01098.integrable_stragglerRichardsonIter`,
  `Papers.arxiv_2407_01098.integral_stragglerRichardsonIter_eq`,
  `Papers.arxiv_2407_01098.integral_stragglerRichardsonIter_eq_classicalRichardsonIter`,
  `Papers.arxiv_2407_01098.integral_stragglerRichardsonIter_sub_classicalRichardsonIter_eq`,
  `Papers.arxiv_2407_01098.tendsto_integral_stragglerRichardsonIter_unscaled_sub`,
  `Papers.arxiv_2407_01098.not_tendsto_integral_stragglerRichardsonIter_unscaled_sub_zero`,
  `Papers.arxiv_2407_01098.tendsto_integral_stragglerRichardsonIter`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2407.01098`) Section 3
(`\label{sec4}`, lines 290–550).

## Formalization Notes

In `\label{lem2}` (`paper.tex:457`), the displayed classical expansion writes an extra factor of
$\omega$ before $(I - \omega A)$, refuted on a $2 \times 2$ SPD system by
`Papers.arxiv_2407_01098.lem2_display_extra_omega_counterexample` and repaired in
`Papers.arxiv_2407_01098.classicalRichardsonIter_eq_pow_add_sum`.
-/

public section

namespace Papers.arxiv_2407_01098

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator BigOperators

/-- Optimal classical Richardson step size $\omega_{\mathrm{CR}} = 2 / (\lambda_1 + \lambda_N)$ for
extremal eigenvalues $\lambda_1$ and $\lambda_N$ of a symmetric positive definite matrix. -/
noncomputable def optimalRichardsonOmega (lam₁ lam_N : ℝ) : ℝ := 2 / (lam₁ + lam_N)

/-- Definitional unfolding of `optimalRichardsonOmega`. -/
theorem optimalRichardsonOmega_def (lam₁ lam_N : ℝ) :
    optimalRichardsonOmega lam₁ lam_N = 2 / (lam₁ + lam_N) := by rfl

private lemma map_ofReal_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

section ClassicalRichardson
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma classicalRichardsonIter_succ_sub_of_mulVec_eq {R : Type*} [CommRing R]
    (A : Matrix ι ι R) (ω : R) {v z : ι → R} (hAz : A *ᵥ z = v) (z₀ : ι → R) (m : ℕ) :
    classicalRichardsonIter A ω v z₀ (m + 1) - z =
      (1 - ω • A) *ᵥ (classicalRichardsonIter A ω v z₀ m - z) := by
  have hz : (1 - ω • A) *ᵥ z + ω • v = z := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hAz, sub_add_cancel]
  rw [classicalRichardsonIter_succ, Matrix.mulVec_sub]; conv_lhs => rw [← hz]
  abel

/-- Exact $m$-step classical Richardson error recurrence: if $A z = v$, then
$z_m - z = (I - \omega A)^m (z_0 - z)$. -/
theorem classicalRichardsonIter_sub_eq_pow_mulVec {R : Type*} [CommRing R] (A : Matrix ι ι R)
    (ω : R) {v z : ι → R} (hAz : A *ᵥ z = v) (z₀ : ι → R) (m : ℕ) :
    classicalRichardsonIter A ω v z₀ m - z = ((1 - ω • A) ^ m) *ᵥ (z₀ - z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [classicalRichardsonIter_succ_sub_of_mulVec_eq A ω hAz z₀ m, ih, Matrix.mulVec_mulVec,
      pow_succ']

/-- Nonsingular specialization of `classicalRichardsonIter_sub_eq_pow_mulVec`: when `IsUnit A`,
$z_m - A^{-1} v = (I - \omega A)^m (z_0 - A^{-1} v)$. -/
theorem classicalRichardsonIter_sub_inv_mulVec {R : Type*} [CommRing R] {A : Matrix ι ι R}
    (hA : IsUnit A) (ω : R) (v z₀ : ι → R) (m : ℕ) :
    classicalRichardsonIter A ω v z₀ m - A⁻¹ *ᵥ v = ((1 - ω • A) ^ m) *ᵥ (z₀ - A⁻¹ *ᵥ v) := by
  refine classicalRichardsonIter_sub_eq_pow_mulVec A ω ?_ z₀ m
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

/-- Euclidean $\ell_2$ norm error estimate for classical Richardson iteration: if $A z = v$, then
$\|z_m - z\|_2 \le \|I - \omega A\|_2^m \|z_0 - z\|_2$. -/
theorem norm_toLp_classicalRichardsonIter_sub_le (A : Matrix ι ι ℝ) (ω : ℝ) {v z : ι → ℝ}
    (hAz : A *ᵥ z = v) (z₀ : ι → ℝ) (m : ℕ) :
    ‖WithLp.toLp 2 (classicalRichardsonIter A ω v z₀ m - z)‖ ≤
      ‖1 - ω • A‖ ^ m * ‖WithLp.toLp 2 (z₀ - z)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [classicalRichardsonIter_succ_sub_of_mulVec_eq A ω hAz z₀ m, pow_succ', mul_assoc]
    have hstep := Matrix.l2_opNorm_mulVec (1 - ω • A)
      (WithLp.toLp 2 (classicalRichardsonIter A ω v z₀ m - z))
    change ‖WithLp.toLp 2 ((1 - ω • A) *ᵥ (classicalRichardsonIter A ω v z₀ m - z))‖ ≤
      ‖1 - ω • A‖ * ‖WithLp.toLp 2 (classicalRichardsonIter A ω v z₀ m - z)‖ at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- If $\rho(I - \omega A) < 1$, then `A` is nonsingular (`IsUnit A`). -/
theorem isUnit_of_spectralRadius_one_sub_smul_lt_one {A : Matrix ι ι ℝ} {ω : ℝ}
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) : IsUnit A := by
  have hUnit : IsUnit (ω • A) := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_spectralRadius_map_lt_one hrho
  have hdet : (ω • A).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero
  rw [Matrix.det_smul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet))

/-- On a nonempty index type, if $\rho(I - \omega A) < 1$, then $\omega \neq 0$. -/
theorem omega_ne_zero_of_spectralRadius_one_sub_smul_lt_one [Nonempty ι] {A : Matrix ι ι ℝ}
    {ω : ℝ} (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) : ω ≠ 0 := by
  intro hω
  have hUnit : IsUnit (ω • A) := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_spectralRadius_map_lt_one hrho
  have hdet : (ω • A).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero
  rw [hω, zero_smul, Matrix.det_zero] at hdet; exact hdet rfl

/-- When $\rho(I - \omega A) < 1$, $A^{-1} v$ solves $A z = v$. -/
theorem mulVec_inv_mulVec_of_spectralRadius_one_sub_smul_lt_one {A : Matrix ι ι ℝ} {ω : ℝ}
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) (v : ι → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ v) = v := by
  have hA := isUnit_of_spectralRadius_one_sub_smul_lt_one hrho
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

/-- Unique solution characterization when $\rho(I - \omega A) < 1$: $A z = v$ iff $z = A^{-1} v$. -/
theorem mulVec_eq_iff_eq_inv_mulVec_of_spectralRadius_one_sub_smul_lt_one {A : Matrix ι ι ℝ}
    {ω : ℝ} (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) (v z : ι → ℝ) :
    A *ᵥ z = v ↔ z = A⁻¹ *ᵥ v := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp
    (isUnit_of_spectralRadius_one_sub_smul_lt_one hrho)
  refine ⟨fun hAz ↦ ?_, fun hz ↦ ?_⟩
  · rw [← hAz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  · rw [hz, mulVec_inv_mulVec_of_spectralRadius_one_sub_smul_lt_one hrho v]

/-- Global convergence of classical Richardson iteration: if $\rho(I - \omega A) < 1$, then
$z_m \to A^{-1} v$ as $m \to \infty$ for every initial guess $z_0$. -/
theorem tendsto_classicalRichardsonIter_of_spectralRadius_lt_one {A : Matrix ι ι ℝ} {ω : ℝ}
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) (v z₀ : ι → ℝ) :
    Tendsto (fun m ↦ classicalRichardsonIter A ω v z₀ m) atTop (𝓝 (A⁻¹ *ᵥ v)) := by
  have hA := isUnit_of_spectralRadius_one_sub_smul_lt_one hrho
  have hpow := (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_map_lt_one (1 - ω • A)).mpr hrho
  rw [← tendsto_sub_nhds_zero_iff]; simp_rw [classicalRichardsonIter_sub_inv_mulVec hA ω v z₀]
  simpa only [Function.comp_def, matrixMulVecCLM_apply, Matrix.zero_mulVec] using
    ((matrixMulVecCLM (ι := ι) (z₀ - A⁻¹ *ᵥ v)).continuous.tendsto (0 : Matrix ι ι ℝ)).comp hpow

private lemma isHermitian_spectralRadius_map_ofReal {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal ‖M‖ := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hstar_map : ∀ X : Matrix ι ι ℝ, (Xᴴ).map Complex.ofReal = (X.map Complex.ofReal)ᴴ :=
    fun X ↦ by ext i j; simp
  have hone_map : (1 : Matrix ι ι ℝ).map Complex.ofReal = (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hUC_mem : U.map Complex.ofReal ∈ Matrix.unitaryGroup ι ℂ := by
    have hU_mem : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← hstar_map, ← map_ofReal_mul,
      ← Matrix.star_eq_conjTranspose, hU_mem, hone_map]
  let uC : Matrix.unitaryGroup ι ℂ := ⟨U.map Complex.ofReal, hUC_mem⟩
  have hdiag : M.map Complex.ofReal =
      (uC : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) *
        star (uC : Matrix ι ι ℂ) := by
    conv_lhs => rw [hM.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, map_ofReal_mul, map_ofReal_mul]
    congr 1
    · congr 1; ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · exact hstar_map U
  have hnorm_eq : ‖M.map Complex.ofReal‖ = ‖M‖ := by
    rw [hdiag, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal, hM.l2_opNorm_eq_norm_eigenvalues]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
        simpa using norm_le_pi_norm hM.eigenvalues i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
        simpa using norm_le_pi_norm (fun j ↦ (hM.eigenvalues j : ℂ)) i)
  have hsa : IsSelfAdjoint (M.map Complex.ofReal) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, ← hstar_map, hM.eq]
  rw [hsa.spectralRadius_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hnorm_eq]

/-- For SPD `A` with smallest eigenvalue $\lambda_1$ and largest eigenvalue $\lambda_N$,
$\kappa_2(A) = \lambda_N / \lambda_1$ and $\|I - \omega_{\mathrm{CR}} A\|_2 = 1 - 2 / (1 +
\kappa_2(A))$. -/
theorem l2_opNorm_one_sub_optimalRichardsonOmega_smul {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lam₁ lam_N : ℝ} (hmin : IsLeast (spectrum ℝ A) lam₁) (hmax : IsGreatest (spectrum ℝ A) lam_N) :
    A.l2CondNumber = lam_N / lam₁ ∧
      ‖1 - optimalRichardsonOmega lam₁ lam_N • A‖ = 1 - 2 / (1 + A.l2CondNumber) := by
  have hcond := hA.l2CondNumber_eq_div_of_isLeast_isGreatest hmin hmax
  have hopt := (hA.l2_opNorm_one_sub_optimal_smul_eq hmin hmax).2
  have hden : 1 + A.l2CondNumber ≠ 0 := by linarith [Matrix.l2CondNumber_nonneg A]
  have hden' : A.l2CondNumber + 1 ≠ 0 := by linarith [Matrix.l2CondNumber_nonneg A]
  exact ⟨hcond, by rw [optimalRichardsonOmega_def]; exact hopt.trans (by field_simp; ring)⟩

/-- Spectral-radius formula at $\omega_{\mathrm{CR}}$: $\rho(I - \omega_{\mathrm{CR}} A) =
1 - 2 / (1 + \kappa_2(A))$. -/
theorem spectralRadius_one_sub_optimalRichardsonOmega_smul {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lam₁ lam_N : ℝ} (hmin : IsLeast (spectrum ℝ A) lam₁) (hmax : IsGreatest (spectrum ℝ A) lam_N) :
    spectralRadius ℂ ((1 - optimalRichardsonOmega lam₁ lam_N • A).map Complex.ofReal) =
      ENNReal.ofReal (1 - 2 / (1 + A.l2CondNumber)) := by
  have hHerm : (1 - optimalRichardsonOmega lam₁ lam_N • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, star_trivial, hA.isHermitian.eq]
  rw [isHermitian_spectralRadius_map_ofReal hHerm,
    (l2_opNorm_one_sub_optimalRichardsonOmega_smul hA hmin hmax).2]

/-- Strict spectral contraction $\rho(I - \omega_{\mathrm{CR}} A) < 1$ for any SPD matrix `A` with
extremal eigenvalues $\lambda_1$ and $\lambda_N$. -/
theorem spectralRadius_one_sub_optimalRichardsonOmega_smul_lt_one {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lam₁ lam_N : ℝ} (hmin : IsLeast (spectrum ℝ A) lam₁) (hmax : IsGreatest (spectrum ℝ A) lam_N) :
    spectralRadius ℂ ((1 - optimalRichardsonOmega lam₁ lam_N • A).map Complex.ofReal) < 1 := by
  rw [spectralRadius_one_sub_optimalRichardsonOmega_smul hA hmin hmax]
  have hpos := div_pos zero_lt_two (by linarith [Matrix.l2CondNumber_nonneg A] :
    0 < 1 + A.l2CondNumber)
  exact ENNReal.ofReal_lt_one.mpr (by linarith)

/-- Global convergence of classical Richardson iteration at the optimal SPD parameter
$\omega_{\mathrm{CR}} = 2 / (\lambda_1 + \lambda_N)$. -/
theorem tendsto_classicalRichardsonIter_optimalRichardsonOmega {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {lam₁ lam_N : ℝ} (hmin : IsLeast (spectrum ℝ A) lam₁) (hmax : IsGreatest (spectrum ℝ A) lam_N)
    (v z₀ : ι → ℝ) :
    Tendsto (fun m ↦ classicalRichardsonIter A (optimalRichardsonOmega lam₁ lam_N) v z₀ m)
      atTop (𝓝 (A⁻¹ *ᵥ v)) := by
  exact tendsto_classicalRichardsonIter_of_spectralRadius_lt_one
    (spectralRadius_one_sub_optimalRichardsonOmega_smul_lt_one hA hmin hmax) v z₀

end ClassicalRichardson

section FixedPointMismatchAndExpansions
section GenericIndex
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma stragglerRichardsonStep_univ_of_mulVec_eq {R : Type*} [CommRing R] (A : Matrix ι ι R)
    (ω_hat ω : R) {v z : ι → R} (hAz : A *ᵥ z = v) :
    stragglerRichardsonStep A ω_hat ω v Finset.univ z = z + (ω - ω_hat) • v := by
  rw [stragglerRichardsonStep_def, rowSelectionMatrix_univ, Matrix.one_mul, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, hAz, sub_smul]
  abel

/-- Fixed-point mismatch of straggler-tolerant Richardson: when $\omega \neq \widehat{\omega}$ and
$v \neq 0$, a solution $z$ of $A z = v$ is not a fixed point of `stragglerRichardsonStep` even when
all $N$ rows are sampled (`U = Finset.univ`). -/
theorem stragglerRichardsonStep_univ_ne_self {K : Type*} [Field K] (A : Matrix ι ι K)
    {ω_hat ω : K} (hω : ω ≠ ω_hat) {v z : ι → K} (hv : v ≠ 0) (hAz : A *ᵥ z = v) :
    stragglerRichardsonStep A ω_hat ω v Finset.univ z ≠ z := by
  rw [stragglerRichardsonStep_univ_of_mulVec_eq A ω_hat ω hAz]
  intro hfix
  have hzero : (ω - ω_hat) • v = 0 := by simpa using congr_arg (fun x ↦ -z + x) hfix
  exact (smul_eq_zero.mp hzero).elim (sub_ne_zero.mpr hω) hv

/-- Unrolled expansion of $m$-step straggler-tolerant Richardson iteration in terms of the
perturbed operators $I - \widehat{\omega} A + E_i$. -/
theorem stragglerRichardsonIter_eq_revProd_add_sum {R : Type*} [CommRing R] (A : Matrix ι ι R)
    (ω_hat ω : R) (v : ι → R) (U : ℕ → Finset ι) (z₀ : ι → R) (m : ℕ) :
    stragglerRichardsonIter A ω_hat ω v U z₀ m =
      revProd (fun i ↦ 1 - ω_hat • A + errMatrix A ω_hat (U i)) 0 m *ᵥ z₀ +
        ω • ((∑ k ∈ Finset.range m,
          revProd (fun i ↦ 1 - ω_hat • A + errMatrix A ω_hat (U i)) (m - k) k) *ᵥ v) := by
  have hM : (fun i ↦ 1 - ω_hat • (rowSelectionMatrix (R := R) (U i) * A)) =
      fun i ↦ 1 - ω_hat • A + errMatrix A ω_hat (U i) :=
    funext fun i ↦ one_sub_smul_rowSelectionMatrix_mul_eq A ω_hat (U i)
  rw [stragglerRichardsonIter_def, hM, affineMatrixIter_eq_revProd_add_sum, Matrix.mulVec_smul]

/-- Unrolled expansion of $m$-step classical Richardson iteration:
$z_m = (I - \omega A)^m z_0 + \omega \left(\sum_{k=0}^{m-1} (I - \omega A)^k\right) v$. -/
theorem classicalRichardsonIter_eq_pow_add_sum {R : Type*} [CommRing R] (A : Matrix ι ι R) (ω : R)
    (v z₀ : ι → R) (m : ℕ) :
    classicalRichardsonIter A ω v z₀ m =
      ((1 - ω • A) ^ m) *ᵥ z₀ + ω • ((∑ k ∈ Finset.range m, (1 - ω • A) ^ k) *ᵥ v) := by
  rw [classicalRichardsonIter_eq_affineMatrixIter, affineMatrixIter_const_eq_pow_add_sum,
    Matrix.mulVec_smul]

end GenericIndex

/-- Counterexample on a non-scalar $2 \times 2$ SPD discrete Laplacian at its optimal parameter
$\omega = \omega_{\mathrm{CR}} = 1 / 2$ refuting the extra scalar factor of $\omega$ before
$(I - \omega A)$ in the displayed classical expansion at $m = 2$. -/
theorem lem2_display_extra_omega_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
    let ω : ℝ := optimalRichardsonOmega 1 3
    let z₀ : Fin 2 → ℝ := 0
    let v : Fin 2 → ℝ := ![1, 0]
    A.PosDef ∧ (¬ ∃ c : ℝ, A = c • 1) ∧
      IsLeast (spectrum ℝ A) 1 ∧ IsGreatest (spectrum ℝ A) 3 ∧
      spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1 ∧
      classicalRichardsonIter A ω v z₀ 2 ≠
        ((1 - ω • A) ^ 2) *ᵥ z₀ + ω • ((ω • (1 - ω • A) + 1) *ᵥ v) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
  have hHerm : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hPos : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (by ext i; fin_cases i <;> simp [h.1, h.2])
    have hsq_pos : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
      rcases hnz with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hval : star x ⬝ᵥ (A *ᵥ x) = (x 0 - x 1) ^ 2 + ((x 0) ^ 2 + (x 1) ^ 2) := by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hval]; nlinarith [sq_nonneg (x 0 - x 1)]
  have hspec_sub : spectrum ℝ A ⊆ Set.Icc 1 3 := by
    intro r hr
    obtain ⟨u, hu_ne, hAu⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hr
    have h0 : 2 * u 0 - u 1 = r * u 0 := by
      have h := congr_fun hAu 0; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linarith
    have h1 : -u 0 + 2 * u 1 = r * u 1 := by
      have h := congr_fun hAu 1; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linarith
    by_cases hsum : u 0 + u 1 = 0
    · have hdiff : u 0 - u 1 ≠ 0 := fun hd ↦ hu_ne (by
        ext i; fin_cases i <;> simp [show u 0 = 0 by linarith, show u 1 = 0 by linarith])
      rcases mul_eq_zero.mp (by linarith : (r - 3) * (u 0 - u 1) = 0) with hr_eq | hd_eq
      · exact ⟨by linarith, by linarith⟩
      · exact (hdiff hd_eq).elim
    · rcases mul_eq_zero.mp (by linarith : (r - 1) * (u 0 + u 1) = 0) with hr_eq | hs_eq
      · exact ⟨by linarith, by linarith⟩
      · exact (hsum hs_eq).elim
  have hmem1 : (1 : ℝ) ∈ spectrum ℝ A :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨![1, 1], fun h ↦ by have := congr_fun h 0; norm_num at this, by
        ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num⟩
  have hmem3 : (3 : ℝ) ∈ spectrum ℝ A :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨![1, -1], fun h ↦ by have := congr_fun h 0; norm_num at this, by
        ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num⟩
  have hmin : IsLeast (spectrum ℝ A) 1 := ⟨hmem1, fun r hr ↦ (hspec_sub hr).1⟩
  have hmax : IsGreatest (spectrum ℝ A) 3 := ⟨hmem3, fun r hr ↦ (hspec_sub hr).2⟩
  refine ⟨hPos, fun ⟨c, hc⟩ ↦ by have h01 := congr_fun (congr_fun hc 0) 1; simp [A] at h01,
    hmin, hmax, spectralRadius_one_sub_optimalRichardsonOmega_smul_lt_one hPos hmin hmax, ?_⟩
  intro heq; have h1 := congr_fun heq 1
  simp only [optimalRichardsonOmega_def, classicalRichardsonIter_succ, classicalRichardsonIter_zero,
    Matrix.mulVec_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, A, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

end FixedPointMismatchAndExpansions

section ExpectationAndConvergence
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] [DecidableEq ι]

private lemma inv_smul_matrix_real {c : ℝ} (hc : c ≠ 0) {X : Matrix ι ι ℝ} (hX : IsUnit X) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
    Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp hX), one_smul]

private lemma iIndepFun_stragglerFactor {S : ℕ → Ω → Finset ι} (hIndep : iIndepFun S μ)
    (A : Matrix ι ι ℝ) (ω_hat : ℝ) :
    iIndepFun (fun j ω₀ ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) (S j ω₀) * A)) μ := by
  exact hIndep.comp (fun _ U ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) U * A))
    (fun _ ↦ Measurable.of_discrete)

private lemma measurable_stragglerFactor {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (A : Matrix ι ι ℝ) (ω_hat : ℝ) (j : ℕ) :
    Measurable (fun ω₀ ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) (S j ω₀) * A)) := by
  exact (Measurable.of_discrete (f := fun U ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) U * A))).comp
    (hModel j).measurable_S

variable [IsProbabilityMeasure μ] {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}

private lemma integrable_stragglerRevProd (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i))
    (hIndep : iIndepFun S μ) (A : Matrix ι ι ℝ) (ω_hat : ℝ) (i k : ℕ) :
    Integrable (fun ω₀ ↦
      revProd (fun j ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) (S j ω₀) * A)) i k) μ := by
  exact integrable_matrixRevProd_of_iIndepFun (iIndepFun_stragglerFactor hIndep A ω_hat)
    (measurable_stragglerFactor hModel A ω_hat)
    (fun j ↦ (hModel j).integrable_one_sub_smul_rowSelectionMatrix_mul A ω_hat) i k

/-- Expectation of an ordered product of $k$ independent perturbed Richardson factors with common
mean cardinality $\mathbb{E}[T_0]$ equals $(I - (\mathbb{E}[T_0] / N) \widehat{\omega} A)^k$. -/
theorem integral_revProd_errMatrix_perturbation_eq_pow
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    (A : Matrix ι ι ℝ) (ω_hat : ℝ) (i k : ℕ) :
    ∫ ω₀, revProd (fun j ↦ 1 - ω_hat • A + errMatrix A ω_hat (S j ω₀)) i k ∂μ =
      (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A) ^ k := by
  have heq : (fun ω₀ ↦ revProd (fun j ↦ 1 - ω_hat • A + errMatrix A ω_hat (S j ω₀)) i k) =
      fun ω₀ ↦ revProd (fun j ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) (S j ω₀) * A)) i k :=
    funext fun ω₀ ↦ revProd_congr fun j _ ↦
      (one_sub_smul_rowSelectionMatrix_mul_eq A ω_hat (S j ω₀)).symm
  rw [heq]
  exact integral_matrixRevProd_const_of_iIndepFun (iIndepFun_stragglerFactor hIndep A ω_hat)
    (measurable_stragglerFactor hModel A ω_hat)
    (fun j ↦ (hModel j).integrable_one_sub_smul_rowSelectionMatrix_mul A ω_hat)
    (fun j ↦ by rw [(hModel j).integral_one_sub_smul_rowSelectionMatrix_mul A ω_hat, hMeanT j]) i k

/-- Bochner integrability of the $m$-th straggler-tolerant Richardson iterate under mutually
independent conditional-uniform row sampling. -/
theorem integrable_stragglerRichardsonIter (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i))
    (hIndep : iIndepFun S μ) (A : Matrix ι ι ℝ) (ω_hat ω : ℝ) (v z₀ : ι → ℝ) (m : ℕ) :
    Integrable (fun ω₀ ↦ stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) z₀ m) μ := by
  have hIntProd := integrable_stragglerRevProd hModel hIndep A ω_hat
  have heq : (fun ω₀ ↦ stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) z₀ m) =
      fun ω₀ ↦ matrixMulVecCLM z₀
        (revProd (fun j ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) (S j ω₀) * A)) 0 m) +
        ω • matrixMulVecCLM v (∑ k ∈ Finset.range m,
          revProd (fun j ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) (S j ω₀) * A)) (m - k) k) := by
    funext ω₀; rw [stragglerRichardsonIter_def, affineMatrixIter_eq_revProd_add_sum,
      Matrix.mulVec_smul, matrixMulVecCLM_apply, matrixMulVecCLM_apply]
  rw [heq]
  exact ((matrixMulVecCLM z₀).integrable_comp (hIntProd 0 m)).add
    (((matrixMulVecCLM v).integrable_comp
      (integrable_finsetSum _ fun k _ ↦ hIntProd (m - k) k)).smul ω)

/-- Exact expectation formula for straggler-tolerant Richardson iterates at arbitrary relaxation
parameter $\widehat{\omega}$ when $\mathbb{E}[T_i] = \mathbb{E}[T_0]$ for all $i$. -/
theorem integral_stragglerRichardsonIter_eq (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i))
    (hIndep : iIndepFun S μ) (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    (A : Matrix ι ι ℝ) (ω_hat ω : ℝ) (v z₀ : ι → ℝ) (m : ℕ) :
    ∫ ω₀, stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) z₀ m ∂μ =
      ((1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A) ^ m) *ᵥ z₀ +
        ω • ((∑ k ∈ Finset.range m,
          (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A) ^ k) *ᵥ v) := by
  let M : ℕ → Ω → Matrix ι ι ℝ := fun j ω₀ ↦ 1 - ω_hat • A + errMatrix A ω_hat (S j ω₀)
  have hIntProd : ∀ i k, Integrable (fun ω₀ ↦ revProd (fun j ↦ M j ω₀) i k) μ := fun i k ↦ by
    have heq : (fun ω₀ ↦ revProd (fun j ↦ M j ω₀) i k) = fun ω₀ ↦
        revProd (fun j ↦ 1 - ω_hat • (rowSelectionMatrix (R := ℝ) (S j ω₀) * A)) i k :=
      funext fun ω₀ ↦ revProd_congr fun j _ ↦
        (one_sub_smul_rowSelectionMatrix_mul_eq A ω_hat (S j ω₀)).symm
    exact heq ▸ integrable_stragglerRevProd hModel hIndep A ω_hat i k
  have hIntSum := integrable_finsetSum (Finset.range m) fun k _ ↦ hIntProd (m - k) k
  have hInt1 : Integrable (fun ω₀ ↦ (revProd (fun j ↦ M j ω₀) 0 m) *ᵥ z₀) μ := by
    simpa only [Function.comp_def, matrixMulVecCLM_apply] using
      (matrixMulVecCLM z₀).integrable_comp (hIntProd 0 m)
  have hInt2 : Integrable (fun ω₀ ↦ ω •
      ((∑ k ∈ Finset.range m, revProd (fun j ↦ M j ω₀) (m - k) k) *ᵥ v)) μ :=
    Integrable.smul ω (by simpa only [Function.comp_def, matrixMulVecCLM_apply] using
      (matrixMulVecCLM v).integrable_comp hIntSum)
  simp_rw [stragglerRichardsonIter_eq_revProd_add_sum]
  rw [integral_add hInt1 hInt2, ← integral_matrix_mulVec (hIntProd 0 m) z₀,
    integral_revProd_errMatrix_perturbation_eq_pow hModel hIndep hMeanT A ω_hat 0 m,
    integral_smul, ← integral_matrix_mulVec hIntSum v,
    integral_finsetSum _ fun k _ ↦ hIntProd (m - k) k]
  congr 3
  exact Finset.sum_congr rfl fun k _ ↦
    integral_revProd_errMatrix_perturbation_eq_pow hModel hIndep hMeanT A ω_hat (m - k) k

/-- Unbiasedness of straggler-tolerant Richardson in expectation: with rescaled step size
$\widehat{\omega} = (N / \mathbb{E}[T_0]) \omega$ and shared initial guess $f$,
$\mathbb{E}[\widehat{z}_m] = z_m$ for all $m \in \mathbb{N}$. -/
theorem integral_stragglerRichardsonIter_eq_classicalRichardsonIter
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    (A : Matrix ι ι ℝ) (ω : ℝ) (v f : ι → ℝ) (m : ℕ) :
    ∫ ω₀, stragglerRichardsonIter A
        (((Fintype.card ι : ℝ) / ∫ ω', (T 0 ω' : ℝ) ∂μ) * ω) ω v (fun i ↦ S i ω₀) f m ∂μ =
      classicalRichardsonIter A ω v f m := by
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := by
    have := (hModel 0).nonempty; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT_ne : ∫ ω', (T 0 ω' : ℝ) ∂μ ≠ 0 := (hModel 0).integral_T_pos.ne'
  have hcancel : ((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) *
      (((Fintype.card ι : ℝ) / ∫ ω', (T 0 ω' : ℝ) ∂μ) * ω) = ω := by field_simp
  rw [integral_stragglerRichardsonIter_eq hModel hIndep hMeanT, hcancel,
    classicalRichardsonIter_eq_pow_add_sum]

/-- Identically distributed cardinality corollary for unbiasedness in expectation
$\mathbb{E}[\widehat{z}_m] = z_m$. -/
theorem integral_stragglerRichardsonIter_eq_classicalRichardsonIter_of_identDistrib
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hIdent : ∀ i, IdentDistrib (T i) (T 0) μ μ)
    (A : Matrix ι ι ℝ) (ω : ℝ) (v f : ι → ℝ) (m : ℕ) :
    ∫ ω₀, stragglerRichardsonIter A
        (((Fintype.card ι : ℝ) / ∫ ω', (T 0 ω' : ℝ) ∂μ) * ω) ω v (fun i ↦ S i ω₀) f m ∂μ =
      classicalRichardsonIter A ω v f m := by
  refine integral_stragglerRichardsonIter_eq_classicalRichardsonIter hModel hIndep
    (fun i ↦ ?_) A ω v f m
  exact ((hIdent i).comp (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ)))).integral_eq

/-- Exact expected discrepancy between unscaled straggler-tolerant Richardson ($\widehat{\omega} =
\omega$) and classical Richardson starting from $f$, decomposing along the directions
$((I - (\mathbb{E}[T_0] / N) \omega A)^k - (I - \omega A)^k) v$ for $1 \le k < m$. -/
theorem integral_stragglerRichardsonIter_sub_classicalRichardsonIter_eq
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    (A : Matrix ι ι ℝ) (ω : ℝ) (v f : ι → ℝ) (m : ℕ) :
    ∫ ω₀, (stragglerRichardsonIter A ω ω v (fun i ↦ S i ω₀) f m -
        classicalRichardsonIter A ω v f m) ∂μ =
      (((1 - ((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) • (ω • A)) ^ m -
          (1 - ω • A) ^ m) *ᵥ f) +
        ω • ((∑ k ∈ Finset.Ico 1 m,
          ((1 - ((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) • (ω • A)) ^ k -
            (1 - ω • A) ^ k)) *ᵥ v) := by
  set τ : ℝ := (∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)
  rw [integral_sub (integrable_stragglerRichardsonIter hModel hIndep A ω ω v f m)
      (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_stragglerRichardsonIter_eq hModel hIndep hMeanT A ω ω v f m,
    classicalRichardsonIter_eq_pow_add_sum, mul_smul τ ω A]
  have hsum : ∑ k ∈ Finset.range m, ((1 - τ • (ω • A)) ^ k - (1 - ω • A) ^ k) =
      ∑ k ∈ Finset.Ico 1 m, ((1 - τ • (ω • A)) ^ k - (1 - ω • A) ^ k) := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), pow_zero, pow_zero, sub_self, zero_add]
  have hvec : ((1 - τ • (ω • A)) ^ m - (1 - ω • A) ^ m) *ᵥ f +
      ω • ((∑ k ∈ Finset.Ico 1 m, ((1 - τ • (ω • A)) ^ k - (1 - ω • A) ^ k)) *ᵥ v) =
      (((1 - τ • (ω • A)) ^ m) *ᵥ f - ((1 - ω • A) ^ m) *ᵥ f) +
        (ω • ((∑ k ∈ Finset.range m, (1 - τ • (ω • A)) ^ k) *ᵥ v) -
          ω • ((∑ k ∈ Finset.range m, (1 - ω • A) ^ k) *ᵥ v)) := by
    rw [← hsum, Finset.sum_sub_distrib, Matrix.sub_mulVec, Matrix.sub_mulVec, smul_sub]
  rw [hvec]; abel

/-- Expected discrepancy for initial iterate $f = \omega v$ under unscaled $\widehat{\omega} =
\omega$: the directional sum runs over $k \in \{1, \dots, m\}$. -/
theorem integral_stragglerRichardsonIter_sub_classicalRichardsonIter_smul_eq
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    (A : Matrix ι ι ℝ) (ω : ℝ) (v : ι → ℝ) (m : ℕ) :
    ∫ ω₀, (stragglerRichardsonIter A ω ω v (fun i ↦ S i ω₀) (ω • v) m -
        classicalRichardsonIter A ω v (ω • v) m) ∂μ =
      ω • ((∑ k ∈ Finset.Icc 1 m,
        ((1 - ((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) • (ω • A)) ^ k -
          (1 - ω • A) ^ k)) *ᵥ v) := by
  rw [integral_stragglerRichardsonIter_sub_classicalRichardsonIter_eq hModel hIndep hMeanT A ω v
    (ω • v) m]
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · rw [Matrix.mulVec_smul, ← smul_add, ← Matrix.add_mulVec]; congr 2
    have hsplit : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]

/-- Asymptotic bias limit of unscaled straggler-tolerant Richardson ($\widehat{\omega} = \omega$):
$\mathbb{E}[\widehat{z}_m] - z_m \to (N / \mathbb{E}[T_0] - 1) A^{-1} v$ as $m \to \infty$. -/
theorem tendsto_integral_stragglerRichardsonIter_unscaled_sub
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) {A : Matrix ι ι ℝ} {ω : ℝ}
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1)
    (hrho_tau : spectralRadius ℂ
      ((1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω) • A).map Complex.ofReal) < 1)
    (v f : ι → ℝ) :
    Tendsto (fun m ↦ ∫ ω₀, stragglerRichardsonIter A ω ω v (fun i ↦ S i ω₀) f m ∂μ -
        classicalRichardsonIter A ω v f m)
      atTop (𝓝 (((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ - 1) • (A⁻¹ *ᵥ v))) := by
  have hne : Nonempty ι := (hModel 0).nonempty
  have hA : IsUnit A := isUnit_of_spectralRadius_one_sub_smul_lt_one hrho
  have hω_ne : ω ≠ 0 := omega_ne_zero_of_spectralRadius_one_sub_smul_lt_one hrho
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT_ne : ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ ≠ 0 := (hModel 0).integral_T_pos.ne'
  set τ : ℝ := (∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)
  let G : Matrix ι ι ℝ := 1 - (τ * ω) • A
  have hpowG := (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_map_lt_one G).mpr hrho_tau
  have hsumG := tendsto_geom_sum_of_spectralRadius_map_lt_one hrho_tau
  have h1 : Tendsto (fun m : ℕ ↦ (G ^ m) *ᵥ f) atTop (𝓝 0) := by
    simpa only [Function.comp_def, matrixMulVecCLM_apply, Matrix.zero_mulVec] using
      ((matrixMulVecCLM (ι := ι) f).continuous.tendsto 0).comp hpowG
  have h2 : Tendsto (fun m : ℕ ↦ ω • ((∑ k ∈ Finset.range m, G ^ k) *ᵥ v)) atTop
      (𝓝 (ω • ((1 - G)⁻¹ *ᵥ v))) :=
    Tendsto.const_smul (by simpa only [Function.comp_def, matrixMulVecCLM_apply] using
      ((matrixMulVecCLM (ι := ι) v).continuous.tendsto (1 - G)⁻¹).comp hsumG) ω
  have hlim_hat : Tendsto (fun m ↦ ∫ ω₀, stragglerRichardsonIter A ω ω v (fun i ↦ S i ω₀) f m ∂μ)
      atTop (𝓝 (((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) • (A⁻¹ *ᵥ v))) := by
    simp_rw [integral_stragglerRichardsonIter_eq hModel hIndep hMeanT A ω ω v f]
    have htarget : (0 : ι → ℝ) + ω • ((1 - G)⁻¹ *ᵥ v) =
        ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) • (A⁻¹ *ᵥ v) := by
      have h1G : 1 - G = (τ * ω) • A := sub_sub_cancel 1 ((τ * ω) • A)
      rw [zero_add, h1G, inv_smul_matrix_real (mul_ne_zero (div_ne_zero hT_ne hN_ne) hω_ne) hA,
        Matrix.smul_mulVec, smul_smul]
      congr 1; field_simp [τ]
    rw [← htarget]; exact h1.add h2
  have hdiff := hlim_hat.sub (tendsto_classicalRichardsonIter_of_spectralRadius_lt_one hrho v f)
  rwa [sub_smul, one_smul]

/-- Non-convergence of $\mathbb{E}[\widehat{z}_m] - z_m$ to `0` when $\widehat{\omega} = \omega$,
$\mathbb{E}[T_0] < N$, and $v \neq 0$. -/
theorem not_tendsto_integral_stragglerRichardsonIter_unscaled_sub_zero
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    (hStrag : ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ < (Fintype.card ι : ℝ))
    {A : Matrix ι ι ℝ} {ω : ℝ} {v : ι → ℝ} (hv : v ≠ 0)
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1)
    (f : ι → ℝ) :
    ¬ Tendsto (fun m ↦ ∫ ω₀, stragglerRichardsonIter A ω ω v (fun i ↦ S i ω₀) f m ∂μ -
        classicalRichardsonIter A ω v f m) atTop (𝓝 0) := by
  intro hzero
  have hne : Nonempty ι := (hModel 0).nonempty
  have hω_ne : ω ≠ 0 := omega_ne_zero_of_spectralRadius_one_sub_smul_lt_one hrho
  set τ : ℝ := (∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)
  let G : Matrix ι ι ℝ := 1 - (τ * ω) • A
  let u : ℕ → ι → ℝ := fun m ↦ ∫ ω₀, stragglerRichardsonIter A ω ω v (fun i ↦ S i ω₀) f m ∂μ
  have hu_eq : ∀ m, u m = affineMatrixIter (fun _ ↦ G) (ω • v) f m := fun m ↦ by
    dsimp only [u, G, τ]
    rw [integral_stragglerRichardsonIter_eq hModel hIndep hMeanT A ω ω v f m,
      affineMatrixIter_const_eq_pow_add_sum, Matrix.mulVec_smul]
  have hu_step : ∀ m, u (m + 1) = G *ᵥ u m + ω • v := fun m ↦ by
    rw [hu_eq (m + 1), hu_eq m, affineMatrixIter_succ]
  have hu_lim : Tendsto u atTop (𝓝 (A⁻¹ *ᵥ v)) := by
    simpa only [sub_add_cancel, zero_add] using
      hzero.add (tendsto_classicalRichardsonIter_of_spectralRadius_lt_one hrho v f)
  have hu_succ : Tendsto (fun m ↦ u (m + 1)) atTop (𝓝 (A⁻¹ *ᵥ v)) :=
    hu_lim.comp (tendsto_add_atTop_nat 1)
  have hG_cont : Continuous (fun x : ι → ℝ ↦ G *ᵥ x) := by
    rw [show (fun x : ι → ℝ ↦ G *ᵥ x) = ⇑G.mulVecLin from
      funext fun x ↦ (Matrix.mulVecLin_apply G x).symm]
    exact LinearMap.continuous_of_finiteDimensional G.mulVecLin
  have hu_rhs : Tendsto (fun m ↦ u (m + 1)) atTop (𝓝 (G *ᵥ (A⁻¹ *ᵥ v) + ω • v)) := by
    simp_rw [hu_step]
    exact ((hG_cont.tendsto (A⁻¹ *ᵥ v)).comp hu_lim).add tendsto_const_nhds
  have hfix : A⁻¹ *ᵥ v = G *ᵥ (A⁻¹ *ᵥ v) + ω • v := tendsto_nhds_unique hu_succ hu_rhs
  have hAv := mulVec_inv_mulVec_of_spectralRadius_one_sub_smul_lt_one hrho v
  have hzero_vec : ((1 - τ) * ω) • v = 0 := by
    have hcalc : G *ᵥ (A⁻¹ *ᵥ v) + ω • v = A⁻¹ *ᵥ v + ((1 - τ) * ω) • v := by
      dsimp only [G]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hAv, sub_mul, one_mul,
        sub_smul]
      abel
    rw [hcalc] at hfix
    simpa using congr_arg (fun x ↦ -(A⁻¹ *ᵥ v) + x) hfix.symm
  have hτ_lt : τ < 1 := (div_lt_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr hStrag
  exact (smul_eq_zero.mp hzero_vec).elim (mul_ne_zero (by linarith) hω_ne) hv

/-- Convergence in expectation of straggler-tolerant Richardson with rescaled step size
$\widehat{\omega} = (N / \mathbb{E}[T_0]) \omega$: when $\rho(I - \omega A) < 1$, `A` is
nonsingular, $A (A^{-1} v) = v$, and $\lim_{m \to \infty} \mathbb{E}[\widehat{z}_m] = A^{-1} v$. -/
theorem tendsto_integral_stragglerRichardsonIter
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) {A : Matrix ι ι ℝ} {ω : ℝ}
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) (v f : ι → ℝ) :
    IsUnit A ∧ A *ᵥ (A⁻¹ *ᵥ v) = v ∧
      Tendsto (fun m ↦ ∫ ω₀, stragglerRichardsonIter A
          (((Fintype.card ι : ℝ) / ∫ ω', (T 0 ω' : ℝ) ∂μ) * ω) ω v (fun i ↦ S i ω₀) f m ∂μ)
        atTop (𝓝 (A⁻¹ *ᵥ v)) := by
  refine ⟨isUnit_of_spectralRadius_one_sub_smul_lt_one hrho,
    mulVec_inv_mulVec_of_spectralRadius_one_sub_smul_lt_one hrho v, ?_⟩
  simp_rw [integral_stragglerRichardsonIter_eq_classicalRichardsonIter hModel hIndep hMeanT A ω v f]
  exact tendsto_classicalRichardsonIter_of_spectralRadius_lt_one hrho v f

/-- Identically distributed cardinality corollary for convergence in expectation
$\lim_{m \to \infty} \mathbb{E}[\widehat{z}_m] = A^{-1} v$. -/
theorem tendsto_integral_stragglerRichardsonIter_of_identDistrib
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hIdent : ∀ i, IdentDistrib (T i) (T 0) μ μ) {A : Matrix ι ι ℝ} {ω : ℝ}
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) (v f : ι → ℝ) :
    IsUnit A ∧ A *ᵥ (A⁻¹ *ᵥ v) = v ∧
      Tendsto (fun m ↦ ∫ ω₀, stragglerRichardsonIter A
          (((Fintype.card ι : ℝ) / ∫ ω', (T 0 ω' : ℝ) ∂μ) * ω) ω v (fun i ↦ S i ω₀) f m ∂μ)
        atTop (𝓝 (A⁻¹ *ᵥ v)) := by
  refine tendsto_integral_stragglerRichardsonIter hModel hIndep (fun i ↦ ?_) hrho v f
  exact ((hIdent i).comp (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ)))).integral_eq

/-- Solution-form convergence in expectation: if $A z = v$ and $\rho(I - \omega A) < 1$, then
$\lim_{m \to \infty} \mathbb{E}[\widehat{z}_m] = z$ under $\widehat{\omega} =
(N / \mathbb{E}[T_0]) \omega$. -/
theorem tendsto_integral_stragglerRichardsonIter_of_mulVec_eq
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) {A : Matrix ι ι ℝ} {ω : ℝ}
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1)
    {v z : ι → ℝ} (hAz : A *ᵥ z = v) (f : ι → ℝ) :
    Tendsto (fun m ↦ ∫ ω₀, stragglerRichardsonIter A
        (((Fintype.card ι : ℝ) / ∫ ω', (T 0 ω' : ℝ) ∂μ) * ω) ω v (fun i ↦ S i ω₀) f m ∂μ)
      atTop (𝓝 z) := by
  rw [(mulVec_eq_iff_eq_inv_mulVec_of_spectralRadius_one_sub_smul_lt_one hrho v z).mp hAz]
  exact (tendsto_integral_stragglerRichardsonIter hModel hIndep hMeanT hrho v f).2.2

end ExpectationAndConvergence

end Papers.arxiv_2407_01098
