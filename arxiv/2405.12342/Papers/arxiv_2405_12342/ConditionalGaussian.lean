module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Covington, Nan Chen, Stephen
   Wiggins, Evelyn Lunasin, "Probabilistic Eddy Identification with Uncertainty Quantification",
   arXiv:2405.12342, https://arxiv.org/abs/2405.12342. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Conditional Gaussian Nonlinear Data Assimilation: Filter, Smoother, and Backward Sampling

Conditional Gaussian (CG) nonlinear data assimilation framework from Appendix D
of Covington, Chen, Wiggins, and Lunasin, *"Probabilistic Eddy Identification with Uncertainty
Quantification"* (`arXiv:2405.12342`), and stationary complex Ornstein–Uhlenbeck equilibria from
Appendix C, inside `Papers.arxiv_2405_12342`.

## Main declarations

- **Drifts**: `cgObsDrift`, `cgUnobsDrift`, `cgObsDrift_sub`, `cgUnobsDrift_sub`,
  `cgObsDrift_combo`, `cgUnobsDrift_combo`.
- **Filter**: `cgKalmanGain`, `cgFilterMeanRHS`, `cgFilterCovRHS`, `SolvesCGFilterOn`,
  `isHermitian_cgFilterCovRHS`, `cgFilterCovRHS_eq_joseph`, `posSemidef_joseph_forcing`,
  `posSemidef_cgFilter_joseph_forcing`.
- **Smoother & discrepancy witnesses**: `cgSmootherOperator`, `cgSmootherMeanRHS`,
  `cgSmootherCovLiteralRHS`, `cgSmootherCovRHS`, `cgSmootherOperator_conjTranspose`,
  `cgSmootherCovRHS_eq_of_isHermitian`, `cgSmootherCovLiteralRHS_eq_of_commute`,
  `cgSmootherCovLiteralRHS_eq_of_unique`, `isHermitian_cgSmootherCovRHS`, `cgErratumFilterCov`,
  `cgErratumNoise`, `posDef_cgErratumFilterCov`, `posDef_cgErratumNoise_mul_conjTranspose`,
  `not_isHermitian_cgSmootherCovLiteralRHS_witness`, `isHermitian_of_hasDerivAt`,
  `no_hermitian_curve_hasDerivAt_cgSmootherCovLiteralRHS`.
- **Backward ODEs, Bryson–Frazier & OU equilibrium**: `SolvesCGSmootherBackwardOn`,
  `hasDerivWithinAt_backward_Icc_iff`, `solvesCGSmootherBackwardOn_iff_forward`,
  `solvesCGFilterOn_noiseless_constDrift`, `solvesCGSmootherBackwardOn_noiseless_constDrift`,
  `noiseless_constDrift_smoother_eq_filter`, `noiseless_constDrift_literal_forward_ne_filter`,
  `smootherCov_bryson_frazier`, `posSemidef_filterCov_sub_smootherCov`,
  `scalarBrysonFrazierAdjoint`, `scalarBrysonFrazierSmootherCov`,
  `scalar_bryson_frazier_strict_variance_reduction`, `cgOUDriftMatrix`, `cgOUNoiseMatrix`,
  `cgOUEqMean`, `cgOUEqCov`, `posDef_cgOUEqCov`, `cgSmootherOperator_ou_eq`,
  `cgOU_stationary_equilibrium`.
- **Backward sampling**: `cgBackwardSampleStep`, `cgBackwardSampleStep_sub_meanStep`,
  `integral_cgBackwardSampleStep`, `cgBackwardStepCov`, `posSemidef_cgBackwardStepCov`,
  `integral_cgBackwardSampleStep_cov`, `hasDerivAt_cgBackwardStepCov_zero`,
  `hasDerivWithinAt_integral_cgBackwardSampleStep_cov_zero`.

## Source correspondence

Compiled `draft_PhysicaD.tex` (`arXiv:2405.12342`), Appendix D (, lines 550–599;
`%`-commented lines 591–592 omitted) and Appendix C (, lines 499–512):
- `\eqref{eqn:observed}`–`\eqref{eqn:unobserved}`: `cgObsDrift`, `cgUnobsDrift`, `cgObsDrift_sub`,
  `cgUnobsDrift_sub`, `cgObsDrift_combo`, `cgUnobsDrift_combo`.
- `\eqref{eqn:filtermean}`–`\eqref{eqn:filtercov}`: `cgKalmanGain`, `cgFilterMeanRHS`,
  `cgFilterCovRHS`, `SolvesCGFilterOn`, `isHermitian_cgFilterCovRHS`, `cgFilterCovRHS_eq_joseph`,
  `posSemidef_joseph_forcing`, `posSemidef_cgFilter_joseph_forcing`.
- `\eqref{eqn:smoothermean}`–`\eqref{eqn:smoothercov}`: `cgSmootherOperator`, `cgSmootherMeanRHS`,
  `cgSmootherCovLiteralRHS`, `cgSmootherCovRHS`, `SolvesCGSmootherBackwardOn`,
  `isHermitian_cgSmootherCovRHS` (plus consistency properties `smootherCov_bryson_frazier`,
  `posSemidef_filterCov_sub_smootherCov`, `scalar_bryson_frazier_strict_variance_reduction`).
- `\eqref{eqn:ouprocess}`–`\eqref{eqn:eqstats}`: `cgOUDriftMatrix`, `cgOUNoiseMatrix`, `cgOUEqMean`,
  `cgOUEqCov`, `posDef_cgOUEqCov`, `cgSmootherOperator_ou_eq`, `cgOU_stationary_equilibrium`.
- `\eqref{eqn:backwardsampling}`: `cgBackwardSampleStep`, `cgBackwardSampleStep_sub_meanStep`,
  `integral_cgBackwardSampleStep`, `cgBackwardStepCov`, `integral_cgBackwardSampleStep_cov`,
  `hasDerivAt_cgBackwardStepCov_zero`, `hasDerivWithinAt_integral_cgBackwardSampleStep_cov_zero`.

## Formalization Notes

1. **Adjoint order in `\eqref{eqn:smoothercov}` (line 588)**: writes
   `-R_s * (a₁ᴴ + (b * bᴴ) * R_f⁻¹)` instead of `-R_s * (a₁ + (b * bᴴ) * R_f⁻¹)ᴴ =
   -R_s * (a₁ᴴ + R_f⁻¹ * (b * bᴴ))` (Chen–Majda 2020); compare
   `cgSmootherCovLiteralRHS_eq_of_commute` with `not_isHermitian_cgSmootherCovLiteralRHS_witness`
   and `no_hermitian_curve_hasDerivAt_cgSmootherCovLiteralRHS`.
2. **Backward-time derivative in `\eqref{eqn:smoothermean}`–`\eqref{eqn:backwardsampling}`
   (lines 587–596)**: writes `d/dt` for backward-time `d/dτ` (`τ = T - t`, i.e. `-d/dt` in forward
   time); see `noiseless_constDrift_smoother_eq_filter` vs.
   `noiseless_constDrift_literal_forward_ne_filter`.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_12342

open MeasureTheory Set
open scoped ComplexOrder Matrix

section PrivateHelpers
private lemma hasDerivAt_matrix_const {m n : Type*} [Finite n] (t : ℝ) (C : Matrix m n ℂ) :
    HasDerivAt (fun _ : ℝ ↦ C) 0 t := by
  cases nonempty_fintype n
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const t (C i j)
private lemma hasDerivAt_matrix_within {m n : Type*} [Finite n] {M : ℝ → Matrix m n ℂ}
    {M' : Matrix m n ℂ} {t : ℝ} (s : Set ℝ) (h : HasDerivAt M M' t) :
    HasDerivWithinAt M M' s t := by
  cases nonempty_fintype n; exact hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j).hasDerivWithinAt
private lemma hasDerivWithinAt_matrix_congr {m n : Type*} [Finite n] {M N : ℝ → Matrix m n ℂ}
    {M' : Matrix m n ℂ} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt M M' s t)
    (hEq : EqOn N M s) (ht : N t = M t) : HasDerivWithinAt N M' s t := by
  cases nonempty_fintype n; exact hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦
    (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h i) j).congr
      (fun u hu ↦ by rw [hEq hu]) (by rw [ht])
private lemma hasDerivAt_matrix_sub {m n : Type*} [Finite n] {A B : ℝ → Matrix m n ℂ}
    {A' B' : Matrix m n ℂ} {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s - B s) (A' - B') t := by
  cases nonempty_fintype n; exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).fun_sub
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB i) j)
private lemma hasDerivAt_matrix_add {m n : Type*} [Finite n] {A B : ℝ → Matrix m n ℂ}
    {A' B' : Matrix m n ℂ} {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s + B s) (A' + B') t := by
  cases nonempty_fintype n; exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).fun_add
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB i) j)
private lemma hasDerivAt_matrix_smul_const {m n : Type*} [Finite n] {c : ℝ → ℝ} {c' : ℝ} {t : ℝ}
    (hc : HasDerivAt c c' t) (M : Matrix m n ℂ) : HasDerivAt (fun s ↦ c s • M) (c' • M) t := by
  cases nonempty_fintype n; exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
    simpa only [Matrix.smul_apply] using hc.smul_const (M i j)
private lemma hasDerivAt_matrix_mul {l m n : Type*} [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℂ} {B : ℝ → Matrix m n ℂ} {A' : Matrix l m ℂ} {B' : Matrix m n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  cases nonempty_fintype n; exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun k ↦ by
    simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).fun_mul
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB j) k)
private lemma smoother_cov_sub_expand {n : Type*} [Fintype n] [DecidableEq n]
    (A Ah Q R Ri Ht : Matrix n n ℂ) (hL : Ri * R = 1) (hR : R * Ri = 1) :
    -(-(A + Q * Ri) * (R - R * Ht * R) - (R - R * Ht * R) * (Ah + Ri * Q) + Q) =
      A * R + R * Ah + Q - A * R * Ht * R - Q * Ht * R - R * Ht * R * Ah - R * Ht * Q := by
  have h1 : Q * Ri * R = Q := by rw [Matrix.mul_assoc, hL, Matrix.mul_one]
  have h2 : R * (Ri * Q) = Q := by rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
  have h3 : Q * Ri * (R * Ht * R) = Q * Ht * R := by
    calc Q * Ri * (R * Ht * R) = Q * (Ri * R) * Ht * R := by simp only [Matrix.mul_assoc]
      _ = Q * Ht * R := by rw [hL, Matrix.mul_one]
  have h4 : (R * Ht * R) * (Ri * Q) = R * Ht * Q := by
    calc (R * Ht * R) * (Ri * Q) = R * Ht * (R * Ri) * Q := by simp only [Matrix.mul_assoc]
      _ = R * Ht * Q := by rw [hR, Matrix.mul_one]
  rw [neg_mul, add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, h1, h2, h3, h4]
  simp only [Matrix.mul_assoc]; noncomm_ring
private lemma bryson_frazier_algebra {n : Type*} [Fintype n] (A Ah Q M R Ht : Matrix n n ℂ) :
    A * R + R * Ah + Q - A * R * Ht * R - Q * Ht * R - R * Ht * R * Ah - R * Ht * Q =
      (A * R + R * Ah + Q - R * M * R) - (((A * R + R * Ah + Q - R * M * R) * Ht +
        R * (-(Ah - M * R) * Ht - Ht * (A - R * M) - M)) * R +
        R * Ht * (A * R + R * Ah + Q - R * M * R)) := by noncomm_ring
private lemma real_smul_matrix {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) : r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]
private lemma smul_one_mul_smul_one {n : Type*} [Fintype n] [DecidableEq n] (x y : ℂ) :
    (x • (1 : Matrix n n ℂ)) * (y • 1) = (x * y) • 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
private lemma eq_affine_of_hasDerivWithinAt_const {T : ℝ} {g : ℝ → ℂ} {c : ℂ}
    (hg : ∀ s ∈ Icc 0 T, HasDerivWithinAt g c (Icc 0 T) s) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hT : T ∈ Icc 0 T) : g t = g T + c * ((t : ℂ) - (T : ℂ)) := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with _ | hpos
  · have htEq : t = T := le_antisymm ht.2 (by linarith [ht.1]); subst htEq; simp
  · have hcD : ∀ s, HasDerivWithinAt (fun u : ℝ ↦ c * (u : ℂ)) c (Icc 0 T) s := fun s ↦ by
      simpa using (((hasDerivAt_id s).ofReal_comp).const_mul c).hasDerivWithinAt
    have hDiff : DifferentiableOn ℝ (fun u ↦ g u - c * (u : ℂ)) (Icc 0 T) := fun s hs ↦
      ((hg s hs).fun_sub (hcD s)).differentiableWithinAt
    have hZero : ∀ s ∈ Icc 0 T, fderivWithin ℝ (fun u ↦ g u - c * (u : ℂ)) (Icc 0 T) s = 0 :=
      fun s hs ↦ by
        simpa using ((hg s hs).fun_sub (hcD s)).hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc hpos s hs)
    linear_combination (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero hDiff hZero ht hT
private lemma mapsTo_sub_Icc (T : ℝ) : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 T) (Icc 0 T) :=
  fun _ hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
private lemma mulVec_integrable_and_integral_zero {Ω n r : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype r] (M : Matrix n r ℂ) (U : Ω → r → ℂ)
    (hInt : ∀ a, Integrable (fun ω ↦ U ω a) μ) (hZero : ∀ a, (∫ ω, U ω a ∂μ) = 0) (i : n) :
    Integrable (fun ω ↦ (M.mulVec (U ω)) i) μ ∧ (∫ ω, (M.mulVec (U ω)) i ∂μ) = 0 := by
  refine ⟨integrable_finsetSum Finset.univ fun a _ ↦ (hInt a).const_mul (M i a), ?_⟩
  change (∫ ω, (∑ a ∈ Finset.univ, M i a * U ω a) ∂μ) = 0
  rw [integral_finsetSum Finset.univ fun a _ ↦ (hInt a).const_mul (M i a)]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [integral_const_mul, hZero a, mul_zero]
private lemma bilinear_mulVec_integrable_and_integral {Ω n r s : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype r] [Fintype s] (M : Matrix n r ℂ) (N : Matrix n s ℂ)
    (U : Ω → r → ℂ) (V : Ω → s → ℂ) (C : Matrix r s ℂ)
    (hInt : ∀ a b, Integrable (fun ω ↦ U ω a * star (V ω b)) μ)
    (hMean : ∀ a b, (∫ ω, U ω a * star (V ω b) ∂μ) = C a b) (i j : n) :
    Integrable (fun ω ↦ (M.mulVec (U ω)) i * star ((N.mulVec (V ω)) j)) μ ∧
      (∫ ω, (M.mulVec (U ω)) i * star ((N.mulVec (V ω)) j) ∂μ) = (M * C * Nᴴ) i j := by
  have hEq : ∀ ω, (M.mulVec (U ω)) i * star ((N.mulVec (V ω)) j) =
      ∑ a, ∑ b, (M i a * star (N j b)) * (U ω a * star (V ω b)) := fun ω ↦ by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  refine ⟨by simp_rw [hEq]; exact integrable_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ (hInt a b).const_mul _, ?_⟩
  simp_rw [hEq]; rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ
    fun b _ ↦ (hInt a b).const_mul _]
  have hInner : ∀ a, (∫ ω, ∑ b, (M i a * star (N j b)) * (U ω a * star (V ω b)) ∂μ) =
      ∑ b, (M i a * star (N j b)) * C a b := fun a ↦ by
    rw [integral_finsetSum Finset.univ fun b _ ↦ (hInt a b).const_mul _]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [integral_const_mul, hMean a b]
  simp_rw [hInner]; rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
end PrivateHelpers

/-! ### 1. Conditional Gaussian Drift Operators -/
section DriftOperators
variable {α m n : Type*} [Fintype n]
section ObsDrift
variable (A₀ : α → ℝ → (m → ℂ)) (A₁ : α → ℝ → Matrix m n ℂ) (X : α) (t : ℝ)
/-- Observed-state conditional drift `A₀ X t + (A₁ X t) *ᵥ Y`. -/
def cgObsDrift (Y : n → ℂ) : m → ℂ := A₀ X t + (A₁ X t).mulVec Y
lemma cgObsDrift_def (Y : n → ℂ) : cgObsDrift A₀ A₁ X t Y = A₀ X t + (A₁ X t).mulVec Y := by rfl
@[simp, grind =] lemma cgObsDrift_apply (Y : n → ℂ) (i : m) :
    cgObsDrift A₀ A₁ X t Y i = A₀ X t i + (A₁ X t).mulVec Y i := by rfl
/-- Differences of `cgObsDrift` for fixed `(X, t)` are linear in `Y₁ - Y₂`. -/
theorem cgObsDrift_sub (Y₁ Y₂ : n → ℂ) :
    cgObsDrift A₀ A₁ X t Y₁ - cgObsDrift A₀ A₁ X t Y₂ = (A₁ X t).mulVec (Y₁ - Y₂) := by
  rw [cgObsDrift_def, cgObsDrift_def, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
/-- Conditional affine-linearity of `cgObsDrift` in `Y` for fixed `(X, t)`. -/
theorem cgObsDrift_combo (c : ℂ) (Y₁ Y₂ : n → ℂ) : cgObsDrift A₀ A₁ X t ((1 - c) • Y₁ + c • Y₂) =
    (1 - c) • cgObsDrift A₀ A₁ X t Y₁ + c • cgObsDrift A₀ A₁ X t Y₂ := by
  ext i; simp only [cgObsDrift_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; ring
end ObsDrift
section UnobsDrift
variable (a₀ : α → ℝ → (n → ℂ)) (a₁ : α → ℝ → Matrix n n ℂ) (X : α) (t : ℝ)
/-- Unobserved-state conditional drift `a₀ X t + (a₁ X t) *ᵥ Y`. -/
def cgUnobsDrift (Y : n → ℂ) : n → ℂ := a₀ X t + (a₁ X t).mulVec Y
lemma cgUnobsDrift_def (Y : n → ℂ) : cgUnobsDrift a₀ a₁ X t Y = a₀ X t + (a₁ X t).mulVec Y := by rfl
@[simp, grind =] lemma cgUnobsDrift_apply (Y : n → ℂ) (i : n) :
    cgUnobsDrift a₀ a₁ X t Y i = a₀ X t i + (a₁ X t).mulVec Y i := by rfl
/-- Differences of `cgUnobsDrift` for fixed `(X, t)` are linear in `Y₁ - Y₂`. -/
theorem cgUnobsDrift_sub (Y₁ Y₂ : n → ℂ) :
    cgUnobsDrift a₀ a₁ X t Y₁ - cgUnobsDrift a₀ a₁ X t Y₂ = (a₁ X t).mulVec (Y₁ - Y₂) :=
  cgObsDrift_sub a₀ a₁ X t Y₁ Y₂
/-- Conditional affine-linearity of `cgUnobsDrift` in `Y` for fixed `(X, t)`. -/
theorem cgUnobsDrift_combo (c : ℂ) (Y₁ Y₂ : n → ℂ) :
    cgUnobsDrift a₀ a₁ X t ((1 - c) • Y₁ + c • Y₂) =
      (1 - c) • cgUnobsDrift a₀ a₁ X t Y₁ + c • cgUnobsDrift a₀ a₁ X t Y₂ :=
  cgObsDrift_combo a₀ a₁ X t c Y₁ Y₂
end UnobsDrift
end DriftOperators

/-! ### 2. Liptser–Shiryaev / Kalman–Bucy Filter Forward ODEs -/
section FilterEquations
variable {m n p q : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype p] [Fintype q]
/-- Continuous-time Kalman–Bucy gain `R_f * A₁ᴴ * (B * Bᴴ)⁻¹`. -/
def cgKalmanGain (R_f : Matrix n n ℂ) (A₁ : Matrix m n ℂ) (B : Matrix m p ℂ) : Matrix n m ℂ :=
  R_f * A₁ᴴ * (B * Bᴴ)⁻¹
lemma cgKalmanGain_def (R_f : Matrix n n ℂ) (A₁ : Matrix m n ℂ) (B : Matrix m p ℂ) :
    cgKalmanGain R_f A₁ B = R_f * A₁ᴴ * (B * Bᴴ)⁻¹ := by rfl
@[simp, grind =] lemma cgKalmanGain_apply (R_f : Matrix n n ℂ) (A₁ : Matrix m n ℂ)
    (B : Matrix m p ℂ) (i : n) (j : m) :
    cgKalmanGain R_f A₁ B i j = ((R_f * A₁ᴴ * (B * Bᴴ)⁻¹ : Matrix n m ℂ) i j) := by rfl
section FilterMeanDef
variable (a₀ : n → ℂ) (a₁ : Matrix n n ℂ) (A₀ dX : m → ℂ) (A₁ : Matrix m n ℂ)
  (B : Matrix m p ℂ) (μ_f : n → ℂ) (R_f : Matrix n n ℂ)
/-- Forward ODE right-hand side for the conditional Gaussian filter mean `μ_f`. -/
def cgFilterMeanRHS : n → ℂ :=
  (a₀ + a₁.mulVec μ_f) + (cgKalmanGain R_f A₁ B).mulVec (dX - (A₀ + A₁.mulVec μ_f))
lemma cgFilterMeanRHS_def : cgFilterMeanRHS a₀ a₁ A₀ dX A₁ B μ_f R_f =
    (a₀ + a₁.mulVec μ_f) + (cgKalmanGain R_f A₁ B).mulVec (dX - (A₀ + A₁.mulVec μ_f)) := by rfl
@[simp, grind =] lemma cgFilterMeanRHS_apply (i : n) : cgFilterMeanRHS a₀ a₁ A₀ dX A₁ B μ_f R_f i =
    a₀ i + a₁.mulVec μ_f i + (cgKalmanGain R_f A₁ B).mulVec (dX - (A₀ + A₁.mulVec μ_f)) i := by rfl
end FilterMeanDef
section FilterCovDef
variable (a₁ : Matrix n n ℂ) (A₁ : Matrix m n ℂ) (b : Matrix n q ℂ) (B : Matrix m p ℂ)
/-- Forward Riccati ODE right-hand side for the conditional Gaussian filter covariance `R_f`. -/
def cgFilterCovRHS (R_f : Matrix n n ℂ) : Matrix n n ℂ :=
  a₁ * R_f + R_f * a₁ᴴ + b * bᴴ - (R_f * A₁ᴴ) * (B * Bᴴ)⁻¹ * (A₁ * R_f)
lemma cgFilterCovRHS_def (R_f : Matrix n n ℂ) : cgFilterCovRHS a₁ A₁ b B R_f =
    a₁ * R_f + R_f * a₁ᴴ + b * bᴴ - (R_f * A₁ᴴ) * (B * Bᴴ)⁻¹ * (A₁ * R_f) := by rfl
@[simp, grind =] lemma cgFilterCovRHS_apply (R_f : Matrix n n ℂ) (i j : n) :
    cgFilterCovRHS a₁ A₁ b B R_f i j = ((a₁ * R_f + R_f * a₁ᴴ + b * bᴴ -
      (R_f * A₁ᴴ) * (B * Bᴴ)⁻¹ * (A₁ * R_f) : Matrix n n ℂ) i j) := by rfl
/-- `cgFilterCovRHS` preserves Hermitian symmetry whenever `R_f` is Hermitian. -/
theorem isHermitian_cgFilterCovRHS {R_f : Matrix n n ℂ} (hRf : R_f.IsHermitian) :
    (cgFilterCovRHS a₁ A₁ b B R_f).IsHermitian := by
  have hS : ((B * Bᴴ)⁻¹).IsHermitian := (Matrix.isHermitian_mul_conjTranspose_self B).inv
  rw [cgFilterCovRHS_def, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (Matrix.isHermitian_mul_conjTranspose_self b).eq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRf.eq, hS.eq,
    add_comm (R_f * a₁ᴴ) (a₁ * R_f)]; simp only [Matrix.mul_assoc]
/-- **Joseph / Bucy completion of squares** for `cgFilterCovRHS` when `R_f` is Hermitian and
`B * Bᴴ` is invertible. -/
theorem cgFilterCovRHS_eq_joseph {R_f : Matrix n n ℂ}
    (hRf : R_f.IsHermitian) (hBB : IsUnit (B * Bᴴ)) :
    cgFilterCovRHS a₁ A₁ b B R_f = (a₁ - cgKalmanGain R_f A₁ B * A₁) * R_f +
      R_f * (a₁ - cgKalmanGain R_f A₁ B * A₁)ᴴ + b * bᴴ +
      cgKalmanGain R_f A₁ B * (B * Bᴴ) * (cgKalmanGain R_f A₁ B)ᴴ := by
  have hS : ((B * Bᴴ)⁻¹).IsHermitian := (Matrix.isHermitian_mul_conjTranspose_self B).inv
  have hInv : (B * Bᴴ)⁻¹ * (B * Bᴴ) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hBB)
  have hKh : (cgKalmanGain R_f A₁ B)ᴴ = (B * Bᴴ)⁻¹ * (A₁ * R_f) := by
    rw [cgKalmanGain_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hS.eq, hRf.eq]
  have hK1 : cgKalmanGain R_f A₁ B * A₁ * R_f = (R_f * A₁ᴴ) * (B * Bᴴ)⁻¹ * (A₁ * R_f) := by
    simp only [cgKalmanGain_def, Matrix.mul_assoc]
  have hK2 : R_f * (cgKalmanGain R_f A₁ B * A₁)ᴴ = (R_f * A₁ᴴ) * (B * Bᴴ)⁻¹ * (A₁ * R_f) := by
    rw [Matrix.conjTranspose_mul, hKh]; simp only [Matrix.mul_assoc]
  have hK3 : cgKalmanGain R_f A₁ B * (B * Bᴴ) * (cgKalmanGain R_f A₁ B)ᴴ =
      (R_f * A₁ᴴ) * (B * Bᴴ)⁻¹ * (A₁ * R_f) := by
    rw [hKh, cgKalmanGain_def]
    calc R_f * A₁ᴴ * (B * Bᴴ)⁻¹ * (B * Bᴴ) * ((B * Bᴴ)⁻¹ * (A₁ * R_f))
        = (R_f * A₁ᴴ) * ((B * Bᴴ)⁻¹ * (B * Bᴴ)) * ((B * Bᴴ)⁻¹ * (A₁ * R_f)) := by
          simp only [Matrix.mul_assoc]
      _ = (R_f * A₁ᴴ) * (B * Bᴴ)⁻¹ * (A₁ * R_f) := by
          rw [hInv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [cgFilterCovRHS_def, sub_mul, Matrix.conjTranspose_sub, mul_sub, hK1, hK2, hK3]; abel
end FilterCovDef
section SolvesFilterDef
variable (a₀ : ℝ → n → ℂ) (a₁ : ℝ → Matrix n n ℂ) (A₀ dX : ℝ → m → ℂ)
  (A₁ : ℝ → Matrix m n ℂ) (b : ℝ → Matrix n q ℂ) (B : ℝ → Matrix m p ℂ)
  (T : ℝ) (μ_f : ℝ → n → ℂ) (R_f : ℝ → Matrix n n ℂ)
/-- Predicate asserting that `(μ_f, R_f)` solves the forward CG filter ODE system on `[0, T]`. -/
def SolvesCGFilterOn : Prop := (∀ t ∈ Icc 0 T, HasDerivWithinAt μ_f
    (cgFilterMeanRHS (a₀ t) (a₁ t) (A₀ t) (dX t) (A₁ t) (B t) (μ_f t) (R_f t)) (Icc 0 T) t) ∧
  (∀ t ∈ Icc 0 T,
    HasDerivWithinAt R_f (cgFilterCovRHS (a₁ t) (A₁ t) (b t) (B t) (R_f t)) (Icc 0 T) t)
lemma solvesCGFilterOn_def : SolvesCGFilterOn a₀ a₁ A₀ dX A₁ b B T μ_f R_f = ((∀ t ∈ Icc 0 T,
    HasDerivWithinAt μ_f (cgFilterMeanRHS (a₀ t) (a₁ t) (A₀ t) (dX t) (A₁ t) (B t)
      (μ_f t) (R_f t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,
    HasDerivWithinAt R_f (cgFilterCovRHS (a₁ t) (A₁ t) (b t) (B t) (R_f t)) (Icc 0 T) t)) := by rfl
@[simp, grind =] lemma solvesCGFilterOn_iff : SolvesCGFilterOn a₀ a₁ A₀ dX A₁ b B T μ_f R_f ↔
    (∀ t ∈ Icc 0 T, HasDerivWithinAt μ_f (cgFilterMeanRHS (a₀ t) (a₁ t) (A₀ t) (dX t)
      (A₁ t) (B t) (μ_f t) (R_f t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,
      HasDerivWithinAt R_f (cgFilterCovRHS (a₁ t) (A₁ t) (b t) (B t) (R_f t)) (Icc 0 T) t) := by rfl
end SolvesFilterDef
end FilterEquations

section JosephForcing
/-- Positive semidefiniteness of the Joseph forcing matrix `b * bᴴ + K * (B * Bᴴ) * Kᴴ`. -/
theorem posSemidef_joseph_forcing {m n p q : Type*} [Fintype m] [Finite n] [Fintype p] [Fintype q]
    (b : Matrix n q ℂ) (B : Matrix m p ℂ) (K : Matrix n m ℂ) :
    (b * bᴴ + K * (B * Bᴴ) * Kᴴ).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose b).add
    ((Matrix.posSemidef_self_mul_conjTranspose B).mul_mul_conjTranspose_same K)
/-- Positive semidefiniteness of the Kalman-gain Joseph forcing in `cgFilterCovRHS_eq_joseph`. -/
theorem posSemidef_cgFilter_joseph_forcing {m n p q : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype p] [Fintype q]
    (R_f : Matrix n n ℂ) (A₁ : Matrix m n ℂ) (b : Matrix n q ℂ) (B : Matrix m p ℂ) :
    (b * bᴴ + cgKalmanGain R_f A₁ B * (B * Bᴴ) * (cgKalmanGain R_f A₁ B)ᴴ).PosSemidef :=
  posSemidef_joseph_forcing b B (cgKalmanGain R_f A₁ B)
end JosephForcing

/-! ### 3. Chen–Majda Smoother Operators, Discrepancy Counterexamples, and Repaired Theory -/
section SmootherOperators
variable {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q]
/-- Backward smoother drift matrix `a₁ + (b * bᴴ) * R_f⁻¹`. -/
def cgSmootherOperator (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ) (R_f : Matrix n n ℂ) : Matrix n n ℂ :=
  a₁ + (b * bᴴ) * R_f⁻¹
lemma cgSmootherOperator_def (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ) (R_f : Matrix n n ℂ) :
    cgSmootherOperator a₁ b R_f = a₁ + (b * bᴴ) * R_f⁻¹ := by rfl
@[simp, grind =] lemma cgSmootherOperator_apply (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ)
    (R_f : Matrix n n ℂ) (i j : n) :
    cgSmootherOperator a₁ b R_f i j = ((a₁ + (b * bᴴ) * R_f⁻¹ : Matrix n n ℂ) i j) := by rfl
section SmootherMeanDef
variable (a₀ : n → ℂ) (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ) (R_f : Matrix n n ℂ) (μ_f μ_s : n → ℂ)
/-- Backward-time ODE right-hand side for the smoother posterior mean `μ_s`. -/
def cgSmootherMeanRHS : n → ℂ := -a₀ - a₁.mulVec μ_s + ((b * bᴴ) * R_f⁻¹).mulVec (μ_f - μ_s)
lemma cgSmootherMeanRHS_def : cgSmootherMeanRHS a₀ a₁ b R_f μ_f μ_s =
    -a₀ - a₁.mulVec μ_s + ((b * bᴴ) * R_f⁻¹).mulVec (μ_f - μ_s) := by rfl
@[simp, grind =] lemma cgSmootherMeanRHS_apply (i : n) : cgSmootherMeanRHS a₀ a₁ b R_f μ_f μ_s i =
    -a₀ i - a₁.mulVec μ_s i + ((b * bᴴ) * R_f⁻¹).mulVec (μ_f - μ_s) i := by rfl
/-- Affine decomposition of `cgSmootherMeanRHS` in terms of `cgSmootherOperator`. -/
theorem cgSmootherMeanRHS_eq_operator : cgSmootherMeanRHS a₀ a₁ b R_f μ_f μ_s =
    -a₀ + ((b * bᴴ) * R_f⁻¹).mulVec μ_f - (cgSmootherOperator a₁ b R_f).mulVec μ_s := by
  rw [cgSmootherMeanRHS_def, cgSmootherOperator_def, Matrix.mulVec_sub, Matrix.add_mulVec]; abel
end SmootherMeanDef
section SmootherCovOps
variable (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ)
/-- Literal smoother covariance right-hand side with unreversed product `(b * bᴴ) * R_f⁻¹`. -/
def cgSmootherCovLiteralRHS (R_f R_s : Matrix n n ℂ) : Matrix n n ℂ :=
  -(a₁ + (b * bᴴ) * R_f⁻¹) * R_s - R_s * (a₁ᴴ + (b * bᴴ) * R_f⁻¹) + b * bᴴ
lemma cgSmootherCovLiteralRHS_def (R_f R_s : Matrix n n ℂ) : cgSmootherCovLiteralRHS a₁ b R_f R_s =
    -(a₁ + (b * bᴴ) * R_f⁻¹) * R_s - R_s * (a₁ᴴ + (b * bᴴ) * R_f⁻¹) + b * bᴴ := by rfl
@[simp, grind =] lemma cgSmootherCovLiteralRHS_apply (R_f R_s : Matrix n n ℂ) (i j : n) :
    cgSmootherCovLiteralRHS a₁ b R_f R_s i j = ((-(a₁ + (b * bᴴ) * R_f⁻¹) * R_s -
      R_s * (a₁ᴴ + (b * bᴴ) * R_f⁻¹) + b * bᴴ : Matrix n n ℂ) i j) := by rfl
/-- Adjoint-consistent Chen–Majda smoother covariance right-hand side. -/
def cgSmootherCovRHS (R_f R_s : Matrix n n ℂ) : Matrix n n ℂ :=
  -(cgSmootherOperator a₁ b R_f) * R_s - R_s * (cgSmootherOperator a₁ b R_f)ᴴ + b * bᴴ
lemma cgSmootherCovRHS_def (R_f R_s : Matrix n n ℂ) : cgSmootherCovRHS a₁ b R_f R_s =
    -(cgSmootherOperator a₁ b R_f) * R_s - R_s * (cgSmootherOperator a₁ b R_f)ᴴ + b * bᴴ := by rfl
@[simp, grind =] lemma cgSmootherCovRHS_apply (R_f R_s : Matrix n n ℂ) (i j : n) :
    cgSmootherCovRHS a₁ b R_f R_s i j = ((-(cgSmootherOperator a₁ b R_f) * R_s -
      R_s * (cgSmootherOperator a₁ b R_f)ᴴ + b * bᴴ : Matrix n n ℂ) i j) := by rfl
/-- Conjugate transpose of `cgSmootherOperator` when `R_f` is Hermitian. -/
theorem cgSmootherOperator_conjTranspose {R_f : Matrix n n ℂ} (hRf : R_f.IsHermitian) :
    (cgSmootherOperator a₁ b R_f)ᴴ = a₁ᴴ + R_f⁻¹ * (b * bᴴ) := by
  rw [cgSmootherOperator_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    hRf.inv.eq, (Matrix.isHermitian_mul_conjTranspose_self b).eq]
/-- Expanded Chen–Majda form of `cgSmootherCovRHS` when `R_f` is Hermitian. -/
theorem cgSmootherCovRHS_eq_of_isHermitian {R_f : Matrix n n ℂ} (R_s : Matrix n n ℂ)
    (hRf : R_f.IsHermitian) : cgSmootherCovRHS a₁ b R_f R_s =
      -(a₁ + (b * bᴴ) * R_f⁻¹) * R_s - R_s * (a₁ᴴ + R_f⁻¹ * (b * bᴴ)) + b * bᴴ := by
  rw [cgSmootherCovRHS_def, cgSmootherOperator_conjTranspose a₁ b hRf, cgSmootherOperator_def]
/-- When `R_f` is Hermitian and `b * bᴴ` commutes with `R_f⁻¹`, literal and repaired RHSs agree. -/
theorem cgSmootherCovLiteralRHS_eq_of_commute {R_f : Matrix n n ℂ} (R_s : Matrix n n ℂ)
    (hRf : R_f.IsHermitian) (hComm : Commute (b * bᴴ) R_f⁻¹) :
    cgSmootherCovLiteralRHS a₁ b R_f R_s = cgSmootherCovRHS a₁ b R_f R_s := by
  rw [cgSmootherCovRHS_eq_of_isHermitian a₁ b R_s hRf, cgSmootherCovLiteralRHS_def, hComm.eq]
/-- On `[Unique n]`, `cgSmootherCovLiteralRHS` and `cgSmootherCovRHS` agree for Hermitian `R_f`. -/
theorem cgSmootherCovLiteralRHS_eq_of_unique [Unique n] {R_f : Matrix n n ℂ} (R_s : Matrix n n ℂ)
    (hRf : R_f.IsHermitian) :
    cgSmootherCovLiteralRHS a₁ b R_f R_s = cgSmootherCovRHS a₁ b R_f R_s := by
  refine cgSmootherCovLiteralRHS_eq_of_commute a₁ b R_s hRf ?_
  ext i j; rw [Unique.eq_default i, Unique.eq_default j]; simp [Matrix.mul_apply, mul_comm]
/-- `cgSmootherCovRHS` preserves Hermitian symmetry when `R_s` is Hermitian. -/
theorem isHermitian_cgSmootherCovRHS (R_f : Matrix n n ℂ) {R_s : Matrix n n ℂ}
    (hRs : R_s.IsHermitian) : (cgSmootherCovRHS a₁ b R_f R_s).IsHermitian := by
  rw [cgSmootherCovRHS_def, Matrix.IsHermitian, neg_mul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hRs.eq,
    (Matrix.isHermitian_mul_conjTranspose_self b).eq]; abel
end SmootherCovOps
end SmootherOperators

/-! ### 3A. Statement Discrepancy 1: Non-Hermitian Adjoint Order Counterexample on `Fin 2` -/
section AdjointOrderCounterexample
/-- Positive-definite `2 × 2` filter covariance witness `[[2, -1], [-1, 1]]`. -/
def cgErratumFilterCov : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else -1
lemma cgErratumFilterCov_def : cgErratumFilterCov =
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else -1 := by
  rfl
@[simp, grind =] lemma cgErratumFilterCov_apply (i j : Fin 2) :
    cgErratumFilterCov i j = if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else -1 := by rfl
/-- Anisotropic `2 × 2` diffusion coefficient witness `diag(2, 1)`. -/
def cgErratumNoise : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), 1]
lemma cgErratumNoise_def : cgErratumNoise = Matrix.diagonal ![(2 : ℂ), 1] := by rfl
@[simp, grind =] lemma cgErratumNoise_apply (i j : Fin 2) :
    cgErratumNoise i j = Matrix.diagonal ![(2 : ℂ), 1] i j := by rfl
/-- `cgErratumFilterCov` is Hermitian positive definite. -/
theorem posDef_cgErratumFilterCov : cgErratumFilterCov.PosDef := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  have hLL : L * L = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hInj : Function.Injective L.mulVec := fun x y hxy ↦ by
    rw [← Matrix.one_mulVec x, ← Matrix.one_mulVec y, ← hLL, ← Matrix.mulVec_mulVec, hxy,
      Matrix.mulVec_mulVec]
  have hGram : Lᴴ * L = cgErratumFilterCov := by
    ext i j; (fin_cases i <;> fin_cases j <;>
      simp [L, cgErratumFilterCov, Matrix.mul_apply, Fin.sum_univ_two]); norm_num
  rw [← hGram]; exact Matrix.PosDef.conjTranspose_mul_self L hInj
/-- `cgErratumNoise * cgErratumNoiseᴴ` is Hermitian positive definite. -/
theorem posDef_cgErratumNoise_mul_conjTranspose : (cgErratumNoise * cgErratumNoiseᴴ).PosDef := by
  have hDiag : cgErratumNoise * cgErratumNoiseᴴ = Matrix.diagonal ![(4 : ℂ), 1] := by
    ext i j; (fin_cases i <;> fin_cases j <;>
      simp [cgErratumNoise, Matrix.mul_apply, Fin.sum_univ_two]); norm_num
  rw [hDiag]; refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> simp
/-- At `R_s = R_f` with `a₁ = 0`, `cgSmootherCovLiteralRHS` is not Hermitian. -/
theorem not_isHermitian_cgSmootherCovLiteralRHS_witness :
    ¬ (cgSmootherCovLiteralRHS 0 cgErratumNoise
        cgErratumFilterCov cgErratumFilterCov).IsHermitian := by
  let RInv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 2 else 1
  have hMul : cgErratumFilterCov * RInv = 1 := by
    ext i j; (fin_cases i <;> fin_cases j <;>
      simp [cgErratumFilterCov, RInv, Matrix.mul_apply, Fin.sum_univ_two]) <;> norm_num
  intro hHerm; have h01 := hHerm.apply 0 1
  rw [cgSmootherCovLiteralRHS_def, Matrix.inv_eq_right_inv hMul] at h01; revert h01
  simp [cgErratumFilterCov, cgErratumNoise, RInv, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  norm_num
/-- Every globally Hermitian finite-dimensional matrix curve has a Hermitian derivative. -/
theorem isHermitian_of_hasDerivAt {n : Type*} [Finite n] {R : ℝ → Matrix n n ℂ}
    {R' : Matrix n n ℂ} {t : ℝ} (hHerm : ∀ s, (R s).IsHermitian) (hDeriv : HasDerivAt R R' t) :
    R'.IsHermitian := by
  cases nonempty_fintype n; refine Matrix.IsHermitian.ext fun i j ↦ ?_
  have hij := hasDerivAt_pi.mp (hasDerivAt_pi.mp hDeriv i) j
  have hstar := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hDeriv j) i).star
  have hfun : (fun s ↦ star (R s j i)) = fun s ↦ R s i j := funext fun s ↦ (hHerm s).apply i j
  rw [hfun] at hstar; exact hstar.unique hij
/-- No globally Hermitian curve `R_s` with `R_s T = cgErratumFilterCov` can have derivative
`±cgSmootherCovLiteralRHS` at `T`. -/
theorem no_hermitian_curve_hasDerivAt_cgSmootherCovLiteralRHS (T : ℝ)
    (R_s : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hHerm : ∀ t, (R_s t).IsHermitian)
    (hTerm : R_s T = cgErratumFilterCov) :
    ¬ HasDerivAt R_s (cgSmootherCovLiteralRHS 0 cgErratumNoise cgErratumFilterCov (R_s T)) T ∧
    ¬ HasDerivAt R_s (-cgSmootherCovLiteralRHS 0 cgErratumNoise cgErratumFilterCov (R_s T)) T := by
  refine ⟨fun hPos ↦ ?_, fun hNeg ↦ ?_⟩
  · have hH := isHermitian_of_hasDerivAt hHerm hPos
    rw [hTerm] at hH; exact not_isHermitian_cgSmootherCovLiteralRHS_witness hH
  · have hH := Matrix.isHermitian_neg_iff.mp (isHermitian_of_hasDerivAt hHerm hNeg)
    rw [hTerm] at hH; exact not_isHermitian_cgSmootherCovLiteralRHS_witness hH
end AdjointOrderCounterexample

/-! ### 3B. Statement Discrepancy 2: Backward-Time Formulation and Constant-Drift Witness -/
section BackwardTimeSmoother
/-- Equivalence between `HasDerivWithinAt` in backward time `τ ∈ [0, T]` (`t = T - τ`) and negated
`HasDerivWithinAt` in forward time `t ∈ [0, T]`. -/
theorem hasDerivWithinAt_backward_Icc_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (f g : ℝ → E) :
    (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ f (T - s)) (g (T - τ)) (Icc 0 T) τ) ↔
      (∀ t ∈ Icc 0 T, HasDerivWithinAt f (-g t) (Icc 0 T) t) := by
  have hφ : ∀ x, HasDerivWithinAt (fun s : ℝ ↦ T - s) (-1) (Icc 0 T) x := fun x ↦ by
    simpa using ((hasDerivAt_const x T).fun_sub (hasDerivAt_id x)).hasDerivWithinAt
  refine ⟨fun hBack t ht ↦ ?_, fun hFwd τ hτ ↦ ?_⟩
  · have hComp := (hBack (T - t) (mapsTo_sub_Icc T ht)).scomp t (hφ t) (mapsTo_sub_Icc T)
    have hFun : ((fun s ↦ f (T - s)) ∘ fun s ↦ T - s) = f :=
      funext fun s ↦ by dsimp; rw [sub_sub_cancel]
    simpa [hFun, sub_sub_cancel] using hComp
  · simpa [Function.comp_def] using
      (hFwd (T - τ) (mapsTo_sub_Icc T hτ)).scomp τ (hφ τ) (mapsTo_sub_Icc T)
/-- Noiseless constant-drift solution `(μ_f t = t, R_f t = R₀)` of `SolvesCGFilterOn`. -/
theorem solvesCGFilterOn_noiseless_constDrift {m n p q : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype p] [Fintype q]
    (dX : ℝ → m → ℂ) (B : ℝ → Matrix m p ℂ) (R₀ : Matrix n n ℂ) (T : ℝ) :
    SolvesCGFilterOn (fun _ _ ↦ (1 : ℂ)) 0 0 dX 0 (0 : ℝ → Matrix n q ℂ) B T
      (fun t _ ↦ (t : ℂ)) (fun _ ↦ R₀) := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hμ : HasDerivAt (fun (s : ℝ) (_ : n) ↦ (s : ℂ)) (fun _ ↦ (1 : ℂ)) t :=
      hasDerivAt_pi.mpr fun _ ↦ by simpa using (hasDerivAt_id t).ofReal_comp
    convert hμ.hasDerivWithinAt using 1; ext i; simp [cgKalmanGain_def]
  · convert hasDerivAt_matrix_within (Icc 0 T) (hasDerivAt_matrix_const t R₀) using 1
    simp [cgFilterCovRHS_def]
variable {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q]
section SolvesSmootherDef
variable (a₀ : ℝ → n → ℂ) (a₁ : ℝ → Matrix n n ℂ) (b : ℝ → Matrix n q ℂ) (T : ℝ)
  (μ_f : ℝ → n → ℂ) (R_f : ℝ → Matrix n n ℂ) (μ_s : ℝ → n → ℂ) (R_s : ℝ → Matrix n n ℂ)
/-- Backward-time CG smoother solution on `[0, T]` in coordinate `τ ∈ [0, T]` (`t = T - τ`), with
terminal condition `(μ_s T, R_s T) = (μ_f T, R_f T)`. -/
def SolvesCGSmootherBackwardOn : Prop := μ_s T = μ_f T ∧ R_s T = R_f T ∧
  (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ μ_s (T - s)) (cgSmootherMeanRHS (a₀ (T - τ))
    (a₁ (T - τ)) (b (T - τ)) (R_f (T - τ)) (μ_f (T - τ)) (μ_s (T - τ))) (Icc 0 T) τ) ∧
  (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ R_s (T - s))
    (cgSmootherCovRHS (a₁ (T - τ)) (b (T - τ)) (R_f (T - τ)) (R_s (T - τ))) (Icc 0 T) τ)
lemma solvesCGSmootherBackwardOn_def : SolvesCGSmootherBackwardOn a₀ a₁ b T μ_f R_f μ_s R_s =
    (μ_s T = μ_f T ∧ R_s T = R_f T ∧
    (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ μ_s (T - s)) (cgSmootherMeanRHS (a₀ (T - τ))
      (a₁ (T - τ)) (b (T - τ)) (R_f (T - τ)) (μ_f (T - τ)) (μ_s (T - τ))) (Icc 0 T) τ) ∧
    (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ R_s (T - s))
      (cgSmootherCovRHS (a₁ (T - τ)) (b (T - τ)) (R_f (T - τ)) (R_s (T - τ))) (Icc 0 T) τ)) := by
  rfl
@[simp, grind =] lemma solvesCGSmootherBackwardOn_iff :
    SolvesCGSmootherBackwardOn a₀ a₁ b T μ_f R_f μ_s R_s ↔ μ_s T = μ_f T ∧ R_s T = R_f T ∧
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ μ_s (T - s)) (cgSmootherMeanRHS (a₀ (T - τ))
        (a₁ (T - τ)) (b (T - τ)) (R_f (T - τ)) (μ_f (T - τ)) (μ_s (T - τ))) (Icc 0 T) τ) ∧
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ R_s (T - s))
        (cgSmootherCovRHS (a₁ (T - τ)) (b (T - τ)) (R_f (T - τ)) (R_s (T - τ))) (Icc 0 T) τ) := by
  rfl
/-- Forward-time characterization of `SolvesCGSmootherBackwardOn`. -/
theorem solvesCGSmootherBackwardOn_iff_forward :
    SolvesCGSmootherBackwardOn a₀ a₁ b T μ_f R_f μ_s R_s ↔
      μ_s T = μ_f T ∧ R_s T = R_f T ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt μ_s
          (-cgSmootherMeanRHS (a₀ t) (a₁ t) (b t) (R_f t) (μ_f t) (μ_s t)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt R_s
          (-cgSmootherCovRHS (a₁ t) (b t) (R_f t) (R_s t)) (Icc 0 T) t) := by
  have hMat : (∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ R_s (T - s))
        (cgSmootherCovRHS (a₁ (T - τ)) (b (T - τ)) (R_f (T - τ)) (R_s (T - τ))) (Icc 0 T) τ) ↔
      (∀ t ∈ Icc 0 T, HasDerivWithinAt R_s (-cgSmootherCovRHS (a₁ t) (b t) (R_f t) (R_s t))
        (Icc 0 T) t) :=
    ⟨fun h t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦
        (hasDerivWithinAt_backward_Icc_iff T (fun s ↦ R_s s i)
          (fun s ↦ cgSmootherCovRHS (a₁ s) (b s) (R_f s) (R_s s) i)).mp
          (fun τ hτ ↦ hasDerivWithinAt_pi.mp (h τ hτ) i) t ht,
     fun h τ hτ ↦ hasDerivWithinAt_pi.mpr fun i ↦
        (hasDerivWithinAt_backward_Icc_iff T (fun s ↦ R_s s i)
          (fun s ↦ cgSmootherCovRHS (a₁ s) (b s) (R_f s) (R_s s) i)).mpr
          (fun t ht ↦ hasDerivWithinAt_pi.mp (h t ht) i) τ hτ⟩
  rw [solvesCGSmootherBackwardOn_iff, hasDerivWithinAt_backward_Icc_iff T μ_s
      (fun t ↦ cgSmootherMeanRHS (a₀ t) (a₁ t) (b t) (R_f t) (μ_f t) (μ_s t)), hMat]
end SolvesSmootherDef
/-- In the noiseless constant-drift system, `(μ_f, fun _ ↦ R_f T)` solves
`SolvesCGSmootherBackwardOn`. -/
theorem solvesCGSmootherBackwardOn_noiseless_constDrift (R_f : ℝ → Matrix n n ℂ) (T : ℝ) :
    SolvesCGSmootherBackwardOn (fun _ _ ↦ (1 : ℂ)) 0 (0 : ℝ → Matrix n q ℂ) T
      (fun t _ ↦ (t : ℂ)) R_f (fun t _ ↦ (t : ℂ)) (fun _ ↦ R_f T) := by
  rw [solvesCGSmootherBackwardOn_iff_forward]; refine ⟨rfl, rfl, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hμ : HasDerivAt (fun (s : ℝ) (_ : n) ↦ (s : ℂ)) (fun _ ↦ (1 : ℂ)) t :=
      hasDerivAt_pi.mpr fun _ ↦ by simpa using (hasDerivAt_id t).ofReal_comp
    convert hμ.hasDerivWithinAt using 1; ext i; simp
  · convert hasDerivAt_matrix_within (Icc 0 T) (hasDerivAt_matrix_const t (R_f T)) using 1
    simp [cgSmootherCovRHS_def, cgSmootherOperator_def]
/-- **Noiseless constant-drift smoother consistency**: under `SolvesCGSmootherBackwardOn`, every
smoother solution on `[0, T]` satisfies `μ_s t = μ_f t` and `R_s t = R_f T`. -/
theorem noiseless_constDrift_smoother_eq_filter (R_f : ℝ → Matrix n n ℂ) (μ_s : ℝ → n → ℂ)
    (R_s : ℝ → Matrix n n ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hSol : SolvesCGSmootherBackwardOn (fun _ _ ↦ (1 : ℂ)) 0 (0 : ℝ → Matrix n q ℂ) T
      (fun t _ ↦ (t : ℂ)) R_f μ_s R_s) :
    (∀ t ∈ Icc 0 T, μ_s t = fun _ ↦ (t : ℂ)) ∧ (∀ t ∈ Icc 0 T, R_s t = R_f T) := by
  rw [solvesCGSmootherBackwardOn_iff_forward] at hSol
  rcases hSol with ⟨hμT, hRT, hμDeriv, hRDeriv⟩
  refine ⟨fun t ht ↦ funext fun i ↦ ?_, fun t ht ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hAff := eq_affine_of_hasDerivWithinAt_const (c := 1)
      (fun s hs ↦ by simpa using hasDerivWithinAt_pi.mp (hμDeriv s hs) i) ht ⟨hT, le_rfl⟩
    rw [hμT] at hAff; linear_combination hAff
  · have hAff := eq_affine_of_hasDerivWithinAt_const (c := 0)
      (fun s hs ↦ by simpa [cgSmootherCovRHS_def, cgSmootherOperator_def] using
        hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hRDeriv s hs) i) j) ht ⟨hT, le_rfl⟩
    rw [hRT] at hAff; linear_combination hAff
/-- **Literal forward-time smoother inconsistency witness**: for `T > 0` and `[Nonempty n]`, the
literal forward-time ODE `dμ_s/dt = cgSmootherMeanRHS` with `μ_s T = μ_f T` is inhabited by
`t ↦ 2 * T - t` and forces `μ_s 0 = 2 * T ≠ 0 = μ_f 0`. -/
theorem noiseless_constDrift_literal_forward_ne_filter [Nonempty n] (R_f : ℝ → Matrix n n ℂ)
    {T : ℝ} (hT : 0 < T) :
    ((fun t (_ : n) ↦ ((2 * T - t : ℝ) : ℂ)) T = (fun _ ↦ (T : ℂ)) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s (_ : n) ↦ ((2 * T - s : ℝ) : ℂ))
        (cgSmootherMeanRHS (fun _ ↦ (1 : ℂ)) 0 (0 : Matrix n q ℂ)
          (R_f t) (fun _ ↦ (t : ℂ)) (fun _ ↦ ((2 * T - t : ℝ) : ℂ))) (Icc 0 T) t) ∧
    ∀ μ_s : ℝ → n → ℂ, μ_s T = (fun _ ↦ (T : ℂ)) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt μ_s
        (cgSmootherMeanRHS (fun _ ↦ (1 : ℂ)) 0 (0 : Matrix n q ℂ)
          (R_f t) (fun _ ↦ (t : ℂ)) (μ_s t)) (Icc 0 T) t) →
      μ_s 0 = (fun _ ↦ ((2 * T : ℝ) : ℂ)) ∧ μ_s 0 ≠ (fun _ ↦ ((0 : ℝ) : ℂ)) := by
  refine ⟨⟨by ext i; push_cast; ring, fun t _ ↦ ?_⟩, fun μ_s hTerm hDeriv ↦ ?_⟩
  · have hLit : HasDerivAt (fun (s : ℝ) (_ : n) ↦ ((2 * T - s : ℝ) : ℂ)) (fun _ ↦ (-1 : ℂ)) t :=
      hasDerivAt_pi.mpr fun _ ↦ by
        simpa using ((hasDerivAt_const t (2 * T)).fun_sub (hasDerivAt_id t)).ofReal_comp
    convert hLit.hasDerivWithinAt using 1; ext i; simp
  · have hAt0 : μ_s 0 = fun _ ↦ ((2 * T : ℝ) : ℂ) := funext fun i ↦ by
      have hAff := eq_affine_of_hasDerivWithinAt_const (c := -1)
        (fun s hs ↦ by simpa using hasDerivWithinAt_pi.mp (hDeriv s hs) i)
        ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
      rw [hTerm] at hAff; push_cast at hAff ⊢; linear_combination hAff
    refine ⟨hAt0, fun hEq ↦ ?_⟩; obtain ⟨i₀⟩ := ‹Nonempty n›
    have hi := congr_fun (hAt0.symm.trans hEq) i₀; norm_cast at hi; linarith
end BackwardTimeSmoother

/-! ### 3C. Bryson–Frazier Smoother Identity, Variance Reduction, and Complex OU Equilibrium -/
section BrysonFrazier
/-- **Bryson–Frazier exact smoother covariance identity**: if `R_f` solves the filter Riccati ODE at
`t` with `R_f t` Hermitian and invertible and `H` solves `H' = -Fᴴ H - H F - M`, then
`R_s = R_f - R_f H R_f` solves `R_s' = -cgSmootherCovRHS` at `t`. -/
theorem smootherCov_bryson_frazier {m n p q : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (a₁ : ℝ → Matrix n n ℂ) (A₁ : ℝ → Matrix m n ℂ)
    (b : ℝ → Matrix n q ℂ) (B : ℝ → Matrix m p ℂ) (R_f H : ℝ → Matrix n n ℂ) (t : ℝ)
    (hRf_deriv : HasDerivAt R_f (cgFilterCovRHS (a₁ t) (A₁ t) (b t) (B t) (R_f t)) t)
    (hRf_herm : (R_f t).IsHermitian) (hRf_unit : IsUnit (R_f t))
    (hH_deriv : HasDerivAt H
      (-(a₁ t - R_f t * (A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t)ᴴ * H t -
        H t * (a₁ t - R_f t * (A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t) -
        (A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t) t) :
    HasDerivAt (fun s ↦ R_f s - R_f s * H s * R_f s)
      (-cgSmootherCovRHS (a₁ t) (b t) (R_f t) (R_f t - R_f t * H t * R_f t)) t := by
  have hStep := hasDerivAt_matrix_sub hRf_deriv
    (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hRf_deriv hH_deriv) hRf_deriv)
  suffices hEq : -cgSmootherCovRHS (a₁ t) (b t) (R_f t) (R_f t - R_f t * H t * R_f t) =
      cgFilterCovRHS (a₁ t) (A₁ t) (b t) (B t) (R_f t) -
        ((cgFilterCovRHS (a₁ t) (A₁ t) (b t) (B t) (R_f t) * H t +
          R_f t * (-(a₁ t - R_f t * (A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t)ᴴ * H t -
            H t * (a₁ t - R_f t * (A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t) -
            (A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t)) * R_f t +
          R_f t * H t * cgFilterCovRHS (a₁ t) (A₁ t) (b t) (B t) (R_f t)) by rw [hEq]; exact hStep
  have hDet : IsUnit (R_f t).det := (Matrix.isUnit_iff_isUnit_det _).mp hRf_unit
  have hS : ((B t * (B t)ᴴ)⁻¹).IsHermitian := (Matrix.isHermitian_mul_conjTranspose_self (B t)).inv
  have hFh : (a₁ t - R_f t * (A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t)ᴴ =
      (a₁ t)ᴴ - (A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t * R_f t := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS.eq, hRf_herm.eq]
    simp only [Matrix.mul_assoc]
  rw [cgSmootherCovRHS_eq_of_isHermitian (a₁ t) (b t) _ hRf_herm, cgFilterCovRHS_def, hFh,
    smoother_cov_sub_expand (a₁ t) (a₁ t)ᴴ (b t * (b t)ᴴ) (R_f t) (R_f t)⁻¹ (H t)
      (Matrix.nonsing_inv_mul _ hDet) (Matrix.mul_nonsing_inv _ hDet)]
  have hRMR : (R_f t * (A₁ t)ᴴ) * (B t * (B t)ᴴ)⁻¹ * (A₁ t * R_f t) =
      R_f t * ((A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t) * R_f t := by simp only [Matrix.mul_assoc]
  have hRM : R_f t * (A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t =
      R_f t * ((A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t) := by simp only [Matrix.mul_assoc]
  rw [hRMR, hRM]
  exact bryson_frazier_algebra (a₁ t) (a₁ t)ᴴ (b t * (b t)ᴴ)
    ((A₁ t)ᴴ * (B t * (B t)ᴴ)⁻¹ * A₁ t) (R_f t) (H t)
/-- **Loewner variance reduction**: if `(R_f t).IsHermitian` and `(H t).PosSemidef`, then
`R_f t - (R_f t - R_f t * H t * R_f t)` is positive semidefinite. -/
theorem posSemidef_filterCov_sub_smootherCov {n : Type*} [Fintype n]
    (R_f H : ℝ → Matrix n n ℂ) (t : ℝ) (hRf : (R_f t).IsHermitian) (hH : (H t).PosSemidef) :
    (R_f t - (R_f t - R_f t * H t * R_f t)).PosSemidef := by
  have hSub : R_f t - (R_f t - R_f t * H t * R_f t) = R_f t * H t * (R_f t)ᴴ := by
    rw [sub_sub_cancel, hRf.eq]
  rw [hSub]; exact hH.mul_mul_conjTranspose_same (R_f t)
/-- Scalar (`Fin 1`) Bryson–Frazier adjoint trajectory `((1 - exp(2(s - T))) / 2) • 1`. -/
def scalarBrysonFrazierAdjoint (T s : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  ((1 - Real.exp (2 * (s - T))) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
lemma scalarBrysonFrazierAdjoint_def (T s : ℝ) : scalarBrysonFrazierAdjoint T s =
    ((1 - Real.exp (2 * (s - T))) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by rfl
@[simp, grind =] lemma scalarBrysonFrazierAdjoint_apply (T s : ℝ) (i j : Fin 1) :
    scalarBrysonFrazierAdjoint T s i j =
      ((((1 - Real.exp (2 * (s - T))) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) i j) := by rfl
/-- Scalar (`Fin 1`) smoother covariance trajectory `1 - scalarBrysonFrazierAdjoint T s`. -/
def scalarBrysonFrazierSmootherCov (T s : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  (1 : Matrix (Fin 1) (Fin 1) ℂ) - scalarBrysonFrazierAdjoint T s
lemma scalarBrysonFrazierSmootherCov_def (T s : ℝ) : scalarBrysonFrazierSmootherCov T s =
    (1 : Matrix (Fin 1) (Fin 1) ℂ) - scalarBrysonFrazierAdjoint T s := by rfl
@[simp, grind =] lemma scalarBrysonFrazierSmootherCov_apply (T s : ℝ) (i j : Fin 1) :
    scalarBrysonFrazierSmootherCov T s i j =
      (((1 : Matrix (Fin 1) (Fin 1) ℂ) - scalarBrysonFrazierAdjoint T s) i j) := by rfl
/-- **Strict variance-reduction witness**: for `a₁ = 0` and `A₁ = b = B = R_f = 1` on `Fin 1`,
`H T = 0`, `R_s` solves the smoother ODE, and `(R_f t - R_s t).PosDef` holds for every `t < T`. -/
theorem scalar_bryson_frazier_strict_variance_reduction (T : ℝ) :
    let R_f : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let H := scalarBrysonFrazierAdjoint T
    let R_s := scalarBrysonFrazierSmootherCov T
    H T = 0 ∧ R_s T = R_f T ∧
    (∀ s : ℝ, HasDerivAt R_f (cgFilterCovRHS 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) (R_f s)) s) ∧
    (∀ s : ℝ, HasDerivAt R_s (-cgSmootherCovRHS 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (R_f s) (R_s s)) s) ∧ (∀ t < T, (R_f t - R_s t).PosDef) := by
  let I₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hFilter : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ I₁) (cgFilterCovRHS 0 I₁ I₁ I₁ I₁) s := fun s ↦ by
    convert hasDerivAt_matrix_const s I₁ using 1; simp [I₁, cgFilterCovRHS_def]
  have hAdjoint : ∀ s : ℝ, HasDerivAt (scalarBrysonFrazierAdjoint T)
      (-((0 : Matrix (Fin 1) (Fin 1) ℂ) - I₁ * I₁ᴴ * (I₁ * I₁ᴴ)⁻¹ * I₁)ᴴ *
          scalarBrysonFrazierAdjoint T s -
        scalarBrysonFrazierAdjoint T s * (0 - I₁ * I₁ᴴ * (I₁ * I₁ᴴ)⁻¹ * I₁) -
        I₁ᴴ * (I₁ * I₁ᴴ)⁻¹ * I₁) s := fun s ↦ by
    have hLin : HasDerivAt (fun u : ℝ ↦ 2 * (u - T)) 2 s := by
      simpa using ((hasDerivAt_id s).fun_sub (hasDerivAt_const s T)).const_mul (2 : ℝ)
    have hExp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * (u - T))) (Real.exp (2 * (s - T)) * 2) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (2 * (s - T))).comp s hLin
    have hScal : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (2 * (u - T))) / 2)
        (-Real.exp (2 * (s - T))) s := by
      convert ((hasDerivAt_const s (1 : ℝ)).fun_sub hExp).div_const (2 : ℝ) using 1; ring
    have hFnEq : scalarBrysonFrazierAdjoint T =
        fun u ↦ ((1 - Real.exp (2 * (u - T))) / 2) • I₁ := rfl
    have hMat : HasDerivAt (scalarBrysonFrazierAdjoint T) ((-Real.exp (2 * (s - T))) • I₁) s := by
      rw [hFnEq]; exact hasDerivAt_matrix_smul_const hScal I₁
    convert hMat using 1; ext i j; fin_cases i; fin_cases j
    rw [scalarBrysonFrazierAdjoint_def]; dsimp only [I₁]; set e : ℝ := Real.exp (2 * (s - T))
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, inv_one, zero_sub,
      Matrix.conjTranspose_neg, neg_neg, mul_neg, sub_neg_eq_add, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_neg]; ring
  refine ⟨by simp [scalarBrysonFrazierAdjoint_def],
    by simp [scalarBrysonFrazierSmootherCov_def, scalarBrysonFrazierAdjoint_def],
    hFilter, fun s ↦ ?_, fun t ht ↦ ?_⟩
  · have hBF := smootherCov_bryson_frazier (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ I₁)
      (fun _ ↦ I₁) (fun _ ↦ I₁) (fun _ ↦ I₁) (scalarBrysonFrazierAdjoint T) s
      (hFilter s) Matrix.isHermitian_one isUnit_one (hAdjoint s)
    have hFn : (fun u : ℝ ↦ I₁ - I₁ * scalarBrysonFrazierAdjoint T u * I₁) =
        scalarBrysonFrazierSmootherCov T := by ext u i j; simp [I₁]
    rw [hFn] at hBF; simpa [I₁, scalarBrysonFrazierSmootherCov_def] using hBF
  · rw [scalarBrysonFrazierSmootherCov_def, sub_sub_cancel, scalarBrysonFrazierAdjoint_def]
    have hExpLt : Real.exp (2 * (t - T)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact Matrix.PosDef.smul Matrix.PosDef.one (by linarith)
end BrysonFrazier

section ComplexOUEquilibrium
/-- Complex Ornstein–Uhlenbeck linear drift matrix `(-a + φ * I) • 1`. -/
def cgOUDriftMatrix {n : Type*} [DecidableEq n] (a φ : ℝ) : Matrix n n ℂ :=
  ((-a : ℂ) + (φ : ℂ) * Complex.I) • (1 : Matrix n n ℂ)
lemma cgOUDriftMatrix_def {n : Type*} [DecidableEq n] (a φ : ℝ) :
    cgOUDriftMatrix (n := n) a φ = ((-a : ℂ) + (φ : ℂ) * Complex.I) • (1 : Matrix n n ℂ) := by rfl
@[simp, grind =] lemma cgOUDriftMatrix_apply {n : Type*} [DecidableEq n] (a φ : ℝ) (i j : n) :
    cgOUDriftMatrix (n := n) a φ i j =
      ((((-a : ℂ) + (φ : ℂ) * Complex.I) • (1 : Matrix n n ℂ)) i j) := by rfl
/-- Complex Ornstein–Uhlenbeck white-noise amplitude matrix `σ • 1`. -/
def cgOUNoiseMatrix {n : Type*} [DecidableEq n] (σ : ℝ) : Matrix n n ℂ :=
  (σ : ℂ) • (1 : Matrix n n ℂ)
lemma cgOUNoiseMatrix_def {n : Type*} [DecidableEq n] (σ : ℝ) :
    cgOUNoiseMatrix (n := n) σ = (σ : ℂ) • (1 : Matrix n n ℂ) := by rfl
@[simp, grind =] lemma cgOUNoiseMatrix_apply {n : Type*} [DecidableEq n] (σ : ℝ) (i j : n) :
    cgOUNoiseMatrix (n := n) σ i j = (((σ : ℂ) • (1 : Matrix n n ℂ)) i j) := by rfl
/-- Stationary complex Ornstein–Uhlenbeck equilibrium mean vector `f k / (a - φ * I)`. -/
def cgOUEqMean {n : Type*} (a φ : ℝ) (f : n → ℂ) : n → ℂ :=
  fun k ↦ f k / ((a : ℂ) - (φ : ℂ) * Complex.I)
lemma cgOUEqMean_def {n : Type*} (a φ : ℝ) (f : n → ℂ) :
    cgOUEqMean a φ f = fun k ↦ f k / ((a : ℂ) - (φ : ℂ) * Complex.I) := by rfl
@[simp, grind =] lemma cgOUEqMean_apply {n : Type*} (a φ : ℝ) (f : n → ℂ) (k : n) :
    cgOUEqMean a φ f k = f k / ((a : ℂ) - (φ : ℂ) * Complex.I) := by rfl
/-- Stationary complex Ornstein–Uhlenbeck equilibrium covariance matrix `(σ ^ 2 / (2 * a)) • 1`. -/
def cgOUEqCov {n : Type*} [DecidableEq n] (a σ : ℝ) : Matrix n n ℂ :=
  (σ ^ 2 / (2 * a)) • (1 : Matrix n n ℂ)
lemma cgOUEqCov_def {n : Type*} [DecidableEq n] (a σ : ℝ) :
    cgOUEqCov (n := n) a σ = (σ ^ 2 / (2 * a)) • (1 : Matrix n n ℂ) := by rfl
@[simp, grind =] lemma cgOUEqCov_apply {n : Type*} [DecidableEq n] (a σ : ℝ) (i j : n) :
    cgOUEqCov (n := n) a σ i j = (((σ ^ 2 / (2 * a)) • (1 : Matrix n n ℂ)) i j) := by rfl
/-- When `0 < a` and `0 < σ`, `cgOUEqCov a σ` is positive definite. -/
theorem posDef_cgOUEqCov {n : Type*} [DecidableEq n] {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    (cgOUEqCov (n := n) a σ).PosDef :=
  Matrix.PosDef.smul Matrix.PosDef.one (div_pos (sq_pos_of_pos hσ) (by positivity))
/-- At `cgOUEqCov a σ` (`0 < a`, `0 < σ`), `cgSmootherOperator` flips damping from `-a` to `+a`. -/
theorem cgSmootherOperator_ou_eq {n : Type*} [Fintype n] [DecidableEq n]
    {a σ : ℝ} (φ : ℝ) (ha : 0 < a) (hσ : 0 < σ) :
    cgSmootherOperator (cgOUDriftMatrix (n := n) a φ) (cgOUNoiseMatrix (n := n) σ)
        (cgOUEqCov (n := n) a σ) = ((a : ℂ) + (φ : ℂ) * Complex.I) • (1 : Matrix n n ℂ) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hInv : (cgOUEqCov (n := n) a σ)⁻¹ = (((2 * a) / σ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    refine Matrix.inv_eq_right_inv ?_; rw [cgOUEqCov_def, real_smul_matrix, smul_one_mul_smul_one]
    suffices (((σ ^ 2 / (2 * a) : ℝ) : ℂ) * (((2 * a) / σ ^ 2 : ℝ) : ℂ)) = 1 by rw [this, one_smul]
    push_cast; field_simp [haC, hσC]
  rw [cgSmootherOperator_def, hInv, cgOUDriftMatrix_def, cgOUNoiseMatrix_def,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
    smul_one_mul_smul_one, smul_one_mul_smul_one, ← add_smul]
  congr 1; push_cast; field_simp [hσC]; ring
/-- **Stationary complex Ornstein–Uhlenbeck filter–smoother equilibrium**: for `0 < a`, `0 < σ`, and
`A₁ = 0`, `cgOUEqMean a φ f` and `cgOUEqCov a σ` annihilate all four filter and smoother RHSs. -/
theorem cgOU_stationary_equilibrium {m n p : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p]
    {a σ : ℝ} (φ : ℝ) (f : n → ℂ) (A₀ dX : m → ℂ) (B : Matrix m p ℂ) (ha : 0 < a) (hσ : 0 < σ) :
    (cgOUEqCov (n := n) a σ).PosDef ∧
      cgFilterMeanRHS f (cgOUDriftMatrix (n := n) a φ) A₀ dX (0 : Matrix m n ℂ) B
        (cgOUEqMean a φ f) (cgOUEqCov (n := n) a σ) = 0 ∧
      cgFilterCovRHS (cgOUDriftMatrix (n := n) a φ) (0 : Matrix m n ℂ)
        (cgOUNoiseMatrix (n := n) σ) B (cgOUEqCov (n := n) a σ) = 0 ∧
      cgSmootherMeanRHS f (cgOUDriftMatrix (n := n) a φ) (cgOUNoiseMatrix (n := n) σ)
        (cgOUEqCov (n := n) a σ) (cgOUEqMean a φ f) (cgOUEqMean a φ f) = 0 ∧
      cgSmootherCovRHS (cgOUDriftMatrix (n := n) a φ) (cgOUNoiseMatrix (n := n) σ)
        (cgOUEqCov (n := n) a σ) (cgOUEqCov (n := n) a σ) = 0 := by
  have hDenom : ((a : ℂ) - (φ : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0; simp at hre; linarith
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hMean : f + (cgOUDriftMatrix (n := n) a φ).mulVec (cgOUEqMean a φ f) = 0 := by
    ext k; simp only [Pi.add_apply, Pi.zero_apply, cgOUDriftMatrix_def, cgOUEqMean_def,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hNeg : ((-a : ℂ) + (φ : ℂ) * Complex.I) = -((a : ℂ) - (φ : ℂ) * Complex.I) := by ring
    rw [hNeg, neg_mul, mul_div_cancel₀ _ hDenom, add_neg_cancel]
  refine ⟨posDef_cgOUEqCov ha hσ, by simp [cgFilterMeanRHS_def, cgKalmanGain_def, hMean],
    ?_, ?_, ?_⟩
  · simp only [cgFilterCovRHS_def, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, cgOUDriftMatrix_def, cgOUNoiseMatrix_def, cgOUEqCov_def, real_smul_matrix,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_one_mul_smul_one, ← add_smul]
    suffices ((-a : ℂ) + (φ : ℂ) * Complex.I) * ((σ ^ 2 / (2 * a) : ℝ) : ℂ) +
        ((σ ^ 2 / (2 * a) : ℝ) : ℂ) * star ((-a : ℂ) + (φ : ℂ) * Complex.I) +
        (σ : ℂ) * star (σ : ℂ) = 0 by rw [this, zero_smul]
    simp only [map_add, map_neg, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast; field_simp [haC]; ring
  · rw [cgSmootherMeanRHS_def, sub_self, Matrix.mulVec_zero, add_zero]
    have hNegEq : -f - (cgOUDriftMatrix (n := n) a φ).mulVec (cgOUEqMean a φ f) =
        -(f + (cgOUDriftMatrix (n := n) a φ).mulVec (cgOUEqMean a φ f)) := by abel
    rw [hNegEq, hMean, neg_zero]
  · rw [cgSmootherCovRHS_def, cgSmootherOperator_ou_eq φ ha hσ]
    simp only [cgOUNoiseMatrix_def, cgOUEqCov_def, real_smul_matrix, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, ← neg_smul, smul_one_mul_smul_one, ← sub_smul, ← add_smul]
    suffices -((a : ℂ) + (φ : ℂ) * Complex.I) * ((σ ^ 2 / (2 * a) : ℝ) : ℂ) -
        ((σ ^ 2 / (2 * a) : ℝ) : ℂ) * star ((a : ℂ) + (φ : ℂ) * Complex.I) +
        (σ : ℂ) * star (σ : ℂ) = 0 by rw [this, zero_smul]
    simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast; field_simp [haC]; ring
end ComplexOUEquilibrium

/-! ### 4. Backward Trajectory Sampling Moment Consistency -/
section BackwardSampling
variable {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q]
section SampleStepDef
variable (Δτ : ℝ) (a₀ : n → ℂ) (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ) (R_f : Matrix n n ℂ)
  (μ_f : n → ℂ)
/-- Backward-time Euler–Maruyama trajectory sampling step reusing precomputed `μ_f` and `R_f`. -/
def cgBackwardSampleStep (Y : n → ℂ) (ξ : q → ℂ) : n → ℂ :=
  Y + Δτ • cgSmootherMeanRHS a₀ a₁ b R_f μ_f Y + b.mulVec ξ
lemma cgBackwardSampleStep_def (Y : n → ℂ) (ξ : q → ℂ) :
    cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f Y ξ =
      Y + Δτ • cgSmootherMeanRHS a₀ a₁ b R_f μ_f Y + b.mulVec ξ := by rfl
@[simp, grind =] lemma cgBackwardSampleStep_apply (Y : n → ℂ) (ξ : q → ℂ) (i : n) :
    cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f Y ξ i =
      Y i + Δτ • cgSmootherMeanRHS a₀ a₁ b R_f μ_f Y i + b.mulVec ξ i := by rfl
/-- Exact fluctuation identity for `cgBackwardSampleStep` around the Euler smoother mean step. -/
theorem cgBackwardSampleStep_sub_meanStep (μ_s Y : n → ℂ) (ξ : q → ℂ) :
    cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f Y ξ -
        (μ_s + Δτ • cgSmootherMeanRHS a₀ a₁ b R_f μ_f μ_s) =
      (1 - Δτ • cgSmootherOperator a₁ b R_f).mulVec (Y - μ_s) + b.mulVec ξ := by
  rw [cgBackwardSampleStep_def, cgSmootherMeanRHS_eq_operator a₀ a₁ b R_f μ_f Y,
    cgSmootherMeanRHS_eq_operator a₀ a₁ b R_f μ_f μ_s, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_sub]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]; ring
end SampleStepDef
/-- **Mean consistency of backward trajectory sampling**: for integrable `Y` and zero-mean
integrable noise `ξ`, `𝔼[cgBackwardSampleStep]` equals the Euler smoother mean step at `𝔼[Y]`. -/
theorem integral_cgBackwardSampleStep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Δτ : ℝ) (a₀ : n → ℂ) (a₁ : Matrix n n ℂ)
    (b : Matrix n q ℂ) (R_f : Matrix n n ℂ) (μ_f : n → ℂ) (Y : Ω → n → ℂ) (ξ : Ω → q → ℂ)
    (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ) (hξ_int : ∀ k, Integrable (fun ω ↦ ξ ω k) μ)
    (hξ_zero : ∀ k, (∫ ω, ξ ω k ∂μ) = 0) (i : n) :
    (∫ ω, cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (ξ ω) i ∂μ) =
      ((fun j ↦ ∫ ω, Y ω j ∂μ) +
        Δτ • cgSmootherMeanRHS a₀ a₁ b R_f μ_f (fun j ↦ ∫ ω, Y ω j ∂μ)) i := by
  let μ_s : n → ℂ := fun j ↦ ∫ ω, Y ω j ∂μ
  let G : Matrix n n ℂ := 1 - Δτ • cgSmootherOperator a₁ b R_f
  let mStep : n → ℂ := μ_s + Δτ • cgSmootherMeanRHS a₀ a₁ b R_f μ_f μ_s
  obtain ⟨hInt2, hI2⟩ := mulVec_integrable_and_integral_zero G (fun ω ↦ Y ω - μ_s)
    (fun j ↦ (hY j).sub (integrable_const (μ_s j)))
    (fun j ↦ by simp_rw [Pi.sub_apply]; rw [integral_sub (hY j) (integrable_const (μ_s j)),
      integral_const, probReal_univ, one_smul, sub_self]) i
  obtain ⟨hInt3, hI3⟩ := mulVec_integrable_and_integral_zero b ξ hξ_int hξ_zero i
  have hDecomp : ∀ ω, cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (ξ ω) i =
      (mStep i + (G.mulVec (Y ω - μ_s)) i) + (b.mulVec (ξ ω)) i := fun ω ↦ by
    have hSub := congr_fun (cgBackwardSampleStep_sub_meanStep Δτ a₀ a₁ b R_f μ_f μ_s (Y ω) (ξ ω)) i
    rw [eq_add_of_sub_eq hSub]; dsimp only [G, mStep]; simp only [Pi.add_apply]; ring
  have hInt12 : Integrable (fun ω ↦ mStep i + (G.mulVec (Y ω - μ_s)) i) μ :=
    (integrable_const (mStep i)).add hInt2
  simp_rw [hDecomp]; rw [integral_add hInt12 hInt3, integral_add (integrable_const (mStep i)) hInt2,
    integral_const, probReal_univ, one_smul, hI2, hI3, add_zero, add_zero]
/-- Single-step covariance update operator for `cgBackwardSampleStep` with noise covariance
`Δτ • 1`. -/
def cgBackwardStepCov (Δτ : ℝ) (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ)
    (R_f R_s : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 - Δτ • cgSmootherOperator a₁ b R_f) * R_s *
    (1 - Δτ • cgSmootherOperator a₁ b R_f)ᴴ + Δτ • (b * bᴴ)
lemma cgBackwardStepCov_def (Δτ : ℝ) (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ)
    (R_f R_s : Matrix n n ℂ) : cgBackwardStepCov Δτ a₁ b R_f R_s =
    (1 - Δτ • cgSmootherOperator a₁ b R_f) * R_s *
      (1 - Δτ • cgSmootherOperator a₁ b R_f)ᴴ + Δτ • (b * bᴴ) := by rfl
@[simp, grind =] lemma cgBackwardStepCov_apply (Δτ : ℝ) (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ)
    (R_f R_s : Matrix n n ℂ) (i j : n) : cgBackwardStepCov Δτ a₁ b R_f R_s i j =
    (((1 - Δτ • cgSmootherOperator a₁ b R_f) * R_s *
      (1 - Δτ • cgSmootherOperator a₁ b R_f)ᴴ + Δτ • (b * bᴴ) : Matrix n n ℂ) i j) := by rfl
/-- `cgBackwardStepCov` preserves positive semidefiniteness for `0 ≤ Δτ`. -/
theorem posSemidef_cgBackwardStepCov (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ) (R_f : Matrix n n ℂ)
    {Δτ : ℝ} {R_s : Matrix n n ℂ} (hΔτ : 0 ≤ Δτ) (hRs : R_s.PosSemidef) :
    (cgBackwardStepCov Δτ a₁ b R_f R_s).PosSemidef :=
  (hRs.mul_mul_conjTranspose_same (1 - Δτ • cgSmootherOperator a₁ b R_f)).add
    ((Matrix.posSemidef_self_mul_conjTranspose b).smul hΔτ)
/-- **Covariance drift consistency of backward trajectory sampling**: at `Δτ = 0`, the derivative
of `cgBackwardStepCov` equals `cgSmootherCovRHS`. -/
theorem hasDerivAt_cgBackwardStepCov_zero (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ)
    (R_f R_s : Matrix n n ℂ) :
    HasDerivAt (fun Δτ ↦ cgBackwardStepCov Δτ a₁ b R_f R_s) (cgSmootherCovRHS a₁ b R_f R_s) 0 := by
  let G := cgSmootherOperator a₁ b R_f
  have hL : HasDerivAt (fun Δτ : ℝ ↦ (1 : Matrix n n ℂ) - Δτ • G) (-G) 0 := by
    simpa using hasDerivAt_matrix_sub (hasDerivAt_matrix_const 0 1)
      (hasDerivAt_matrix_smul_const (hasDerivAt_id (0 : ℝ)) G)
  have hR : HasDerivAt (fun Δτ : ℝ ↦ ((1 : Matrix n n ℂ) - Δτ • G)ᴴ) (-Gᴴ) 0 := by
    have hEq : (fun Δτ : ℝ ↦ ((1 : Matrix n n ℂ) - Δτ • G)ᴴ) =
        fun Δτ : ℝ ↦ (1 : Matrix n n ℂ) - Δτ • Gᴴ := by
      ext Δτ i j; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, star_trivial]
    rw [hEq]; simpa using hasDerivAt_matrix_sub (hasDerivAt_matrix_const 0 1)
      (hasDerivAt_matrix_smul_const (hasDerivAt_id (0 : ℝ)) Gᴴ)
  have hLR : HasDerivAt (fun Δτ : ℝ ↦ (1 - Δτ • G) * R_s) (-G * R_s) 0 := by
    simpa using hasDerivAt_matrix_mul hL (hasDerivAt_matrix_const 0 R_s)
  have hQuad : HasDerivAt (fun Δτ : ℝ ↦ (1 - Δτ • G) * R_s * (1 - Δτ • G)ᴴ)
      ((-G * R_s) * 1 + (1 * R_s) * (-Gᴴ)) 0 := by simpa using hasDerivAt_matrix_mul hLR hR
  have hNoise : HasDerivAt (fun Δτ : ℝ ↦ Δτ • (b * bᴴ)) (b * bᴴ) 0 := by
    simpa using hasDerivAt_matrix_smul_const (hasDerivAt_id (0 : ℝ)) (b * bᴴ)
  have hFn : (fun Δτ ↦ cgBackwardStepCov Δτ a₁ b R_f R_s) =
      fun s ↦ (1 - s • G) * R_s * (1 - s • G)ᴴ + s • (b * bᴴ) := rfl
  rw [hFn]; convert hasDerivAt_matrix_add hQuad hNoise using 1
  rw [cgSmootherCovRHS_def, Matrix.mul_one, Matrix.one_mul, mul_neg]; dsimp only [G]; abel
section SampleStepMoments
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [DecidableEq q]
  (a₀ : n → ℂ) (a₁ : Matrix n n ℂ) (b : Matrix n q ℂ) (R_f R_s : Matrix n n ℂ)
  (μ_f μ_s : n → ℂ) (Y : Ω → n → ℂ) (ζ : Ω → q → ℂ)
  (hYY_int : ∀ i j, Integrable (fun ω ↦ (Y ω i - μ_s i) * star (Y ω j - μ_s j)) μ)
  (hYζ_int : ∀ i k, Integrable (fun ω ↦ (Y ω i - μ_s i) * star (ζ ω k)) μ)
  (hζζ_int : ∀ k l, Integrable (fun ω ↦ ζ ω k * star (ζ ω l)) μ)
  (hRs : ∀ i j, (∫ ω, (Y ω i - μ_s i) * star (Y ω j - μ_s j) ∂μ) = R_s i j)
  (hUncorr : ∀ i k, (∫ ω, (Y ω i - μ_s i) * star (ζ ω k) ∂μ) = 0)
  (hUnit : ∀ k l, (∫ ω, ζ ω k * star (ζ ω l) ∂μ) = (1 : Matrix q q ℂ) k l)
include hYY_int hYζ_int hζζ_int hRs hUncorr hUnit
/-- **Second-moment consistency of backward trajectory sampling**: for `0 ≤ Δτ` and scaled
unit-covariance noise `√Δτ • ζ` uncorrelated with `Y - μ_s`, the step covariance around the Euler
smoother mean step equals `cgBackwardStepCov`. -/
theorem integral_cgBackwardSampleStep_cov {Δτ : ℝ} (hΔτ : 0 ≤ Δτ) (i j : n) :
    (let mStep := μ_s + Δτ • cgSmootherMeanRHS a₀ a₁ b R_f μ_f μ_s
      ∫ ω, (cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) i - mStep i) *
        star (cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) j - mStep j)
        ∂μ) = cgBackwardStepCov Δτ a₁ b R_f R_s i j := by
  let G : Matrix n n ℂ := 1 - Δτ • cgSmootherOperator a₁ b R_f
  let Bₛ : Matrix n q ℂ := Real.sqrt Δτ • b
  let δY : Ω → n → ℂ := fun ω r ↦ Y ω r - μ_s r
  let mStep := μ_s + Δτ • cgSmootherMeanRHS a₀ a₁ b R_f μ_f μ_s
  have hFluct : ∀ ω r,
      cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) r - mStep r =
        (G.mulVec (δY ω)) r + (Bₛ.mulVec (ζ ω)) r := fun ω r ↦ by
    have hSub := congr_fun
      (cgBackwardSampleStep_sub_meanStep Δτ a₀ a₁ b R_f μ_f μ_s (Y ω) (Real.sqrt Δτ • ζ ω)) r
    change cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) r - mStep r =
      (G.mulVec (δY ω)) r + (b.mulVec (Real.sqrt Δτ • ζ ω)) r at hSub
    rw [hSub]; dsimp only [Bₛ]; rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
  have hζY_int : ∀ k r, Integrable (fun ω ↦ ζ ω k * star (δY ω r)) μ := fun k r ↦ by
    have hStar : Integrable (fun ω ↦ Complex.conjCLE (δY ω r * star (ζ ω k))) μ :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hYζ_int r k)
    have hEq : (fun ω ↦ Complex.conjCLE (δY ω r * star (ζ ω k))) = fun ω ↦ ζ ω k * star (δY ω r) :=
      funext fun ω ↦ by change star (δY ω r * star (ζ ω k)) = _; rw [star_mul', star_star, mul_comm]
    rwa [hEq] at hStar
  have hζY_zero : ∀ k r, (∫ ω, ζ ω k * star (δY ω r) ∂μ) = 0 := fun k r ↦ by
    have hEq : (fun ω ↦ ζ ω k * star (δY ω r)) =
        fun ω ↦ (starRingEnd ℂ) ((δY ω r) * star (ζ ω k)) := funext fun ω ↦ by
      change _ = star ((δY ω r) * star (ζ ω k)); rw [star_mul', star_star, mul_comm]
    rw [hEq, integral_conj, hUncorr r k, map_zero]
  obtain ⟨hInt11, hVal11⟩ := bilinear_mulVec_integrable_and_integral G G δY δY R_s hYY_int hRs i j
  obtain ⟨hInt12, hVal12⟩ := bilinear_mulVec_integrable_and_integral G Bₛ δY ζ 0 hYζ_int
    (fun r k ↦ by simpa using hUncorr r k) i j
  obtain ⟨hInt21, hVal21⟩ := bilinear_mulVec_integrable_and_integral Bₛ G ζ δY 0 hζY_int
    (fun k r ↦ by simpa using hζY_zero k r) i j
  obtain ⟨hInt22, hVal22⟩ :=
    bilinear_mulVec_integrable_and_integral Bₛ Bₛ ζ ζ (1 : Matrix q q ℂ) hζζ_int hUnit i j
  have hIntL : Integrable (fun ω ↦ G.mulVec (δY ω) i * star (G.mulVec (δY ω) j) +
      G.mulVec (δY ω) i * star (Bₛ.mulVec (ζ ω) j)) μ := hInt11.add hInt12
  have hIntR : Integrable (fun ω ↦ Bₛ.mulVec (ζ ω) i * star (G.mulVec (δY ω) j) +
      Bₛ.mulVec (ζ ω) i * star (Bₛ.mulVec (ζ ω) j)) μ := hInt21.add hInt22
  have hExpand : ∀ ω,
      (cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) i - mStep i) *
        star (cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) j - mStep j) =
      ((G.mulVec (δY ω) i * star (G.mulVec (δY ω) j) +
          G.mulVec (δY ω) i * star (Bₛ.mulVec (ζ ω) j)) +
        (Bₛ.mulVec (ζ ω) i * star (G.mulVec (δY ω) j) +
          Bₛ.mulVec (ζ ω) i * star (Bₛ.mulVec (ζ ω) j))) := fun ω ↦ by
    rw [hFluct ω i, hFluct ω j, star_add]; ring
  have hBB : Bₛ * (1 : Matrix q q ℂ) * Bₛᴴ = Δτ • (b * bᴴ) := by
    dsimp only [Bₛ]; rw [Matrix.mul_one, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hΔτ]
  change (∫ ω, (cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) i - mStep i) *
      star (cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) j - mStep j) ∂μ) =
    cgBackwardStepCov Δτ a₁ b R_f R_s i j
  simp_rw [hExpand]
  have hZ12 : (G * (0 : Matrix n q ℂ) * Bₛᴴ) i j = 0 := by simp
  have hZ21 : (Bₛ * (0 : Matrix q n ℂ) * Gᴴ) i j = 0 := by simp
  rw [integral_add hIntL hIntR, integral_add hInt11 hInt12, integral_add hInt21 hInt22,
    hVal11, hVal12, hVal21, hVal22, hZ12, hZ21, hBB, add_zero, zero_add, cgBackwardStepCov_apply]
  rfl
/-- Right-hand derivative at `Δτ = 0` on `[0, ∞)` of the Bochner-integrated backward sampling step
covariance equals `cgSmootherCovRHS`. -/
theorem hasDerivWithinAt_integral_cgBackwardSampleStep_cov_zero :
    HasDerivWithinAt (fun Δτ ↦ Matrix.of fun i j ↦
      let mStep := μ_s + Δτ • cgSmootherMeanRHS a₀ a₁ b R_f μ_f μ_s
      ∫ ω, (cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) i - mStep i) *
        star (cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) j - mStep j) ∂μ)
      (cgSmootherCovRHS a₁ b R_f R_s) (Ici 0) 0 := by
  set empCov : ℝ → Matrix n n ℂ := fun Δτ ↦ Matrix.of fun i j ↦
    let mStep := μ_s + Δτ • cgSmootherMeanRHS a₀ a₁ b R_f μ_f μ_s
    ∫ ω, (cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) i - mStep i) *
      star (cgBackwardSampleStep Δτ a₀ a₁ b R_f μ_f (Y ω) (Real.sqrt Δτ • ζ ω) j - mStep j) ∂μ
  have hEqOn : EqOn empCov (fun Δτ ↦ cgBackwardStepCov Δτ a₁ b R_f R_s) (Ici 0) :=
    fun Δτ hΔτ ↦ Matrix.ext fun i j ↦ integral_cgBackwardSampleStep_cov μ a₀ a₁ b R_f R_s
      μ_f μ_s Y ζ hYY_int hYζ_int hζζ_int hRs hUncorr hUnit hΔτ i j
  exact hasDerivWithinAt_matrix_congr
    (hasDerivAt_matrix_within (Ici 0) (hasDerivAt_cgBackwardStepCov_zero a₁ b R_f R_s))
    hEqOn (hEqOn (mem_Ici.mpr le_rfl))
end SampleStepMoments
end BackwardSampling

end Papers.arxiv_2405_12342
