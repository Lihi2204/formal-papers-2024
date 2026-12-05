module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Periodic Trigonometric Galerkin Basis, Poincaré Bounds, and `H^m` Sobolev Convergence

1D `2π`-periodic real orthonormal trigonometric basis, finite-dimensional Galerkin projection,
Euclidean isometry, Bessel/Parseval identities, sharp Poincaré–Wirtinger and `L^∞` Sobolev bounds,
integration-by-parts derivative interpolation, and `H^5` uniform limit extraction for
`arXiv:2405.03431v1`, proved completely under standard Lean axioms.

## Main declarations

- `trigFreq`, `trigMode`, `trigCoeff`, `trigEval`, `trigProj`, `trigCoeffVec`
- `integral_trigMode_mul_trigMode`, `integral_trigEval_mul_trigEval`, `integral_sq_trigEval`,
  `integral_trigProj_mul_trigEval`, `integral_sq_trigProj_le`, `hasSum_sq_trigCoeff`,
  `iteratedDeriv_trigProj`
- `poincare_periodic_2pi`, `poincare_periodic_2pi_of_integral_eq_zero`,
  `abs_sub_mean_le_sqrt_two_pi_mul_l2_deriv`, `sq_integral_sq_iteratedDeriv_succ_le`
- `periodicSobolevWeight`, `IsPeriodicSobolev`, `periodicHmSq`,
  `contDiff_three_of_isPeriodicSobolev_five`,
  `exists_limit_isPeriodicSobolev_five_of_galerkin_cauchy`

## Source correspondence

- Standard Fourier–Galerkin, `H^m` Sobolev norm, Poincaré–Wirtinger, and uniform `C³`
  compactness infrastructure supporting the 1D periodic barotropic Euler existence and
  bootstrap energy analysis of `arXiv:2405.03431v1` (Section III, and
  `\label{eq:nomrs}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set Filter

/-! ### 1. Real Orthonormal Trigonometric Basis on `[0, 2π]` and Galerkin Subspace -/

private lemma nat_cases_mode (m : ℕ) :
    m = 0 ∨ (∃ k : ℕ, m = 2 * k + 1) ∨ (∃ k : ℕ, m = 2 * k + 2) := by
  rcases m with _ | m
  · exact Or.inl rfl
  · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩ <;>
      [exact Or.inr (Or.inl ⟨k, rfl⟩); exact Or.inr (Or.inr ⟨k, by omega⟩)]

/-- Integer spatial frequency `(m + 1) / 2` associated with mode index `m : ℕ`. -/
def trigFreq (m : ℕ) : ℕ := (m + 1) / 2
theorem trigFreq_def : trigFreq = fun m ↦ (m + 1) / 2 := by rfl
@[simp, grind =] theorem trigFreq_apply (m : ℕ) : trigFreq m = (m + 1) / 2 := by rfl
/-- At mode `0`, the trigonometric frequency is `0`. -/
theorem trigFreq_zero : trigFreq 0 = 0 := by rfl
/-- At odd mode `2k + 1`, the trigonometric frequency is `k + 1`. -/
theorem trigFreq_two_mul_add_one (k : ℕ) : trigFreq (2 * k + 1) = k + 1 := by
  simp only [trigFreq_apply]; omega
/-- At positive even mode `2k + 2`, the trigonometric frequency is `k + 1`. -/
theorem trigFreq_two_mul_add_two (k : ℕ) : trigFreq (2 * k + 2) = k + 1 := by
  simp only [trigFreq_apply]; omega

/-- Real `L²(0, 2π)`-orthonormal trigonometric mode on `[0, 2π]`. -/
def trigMode (m : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then 1 / Real.sqrt (2 * Real.pi)
  else if m % 2 = 1 then Real.cos ((trigFreq m : ℝ) * x) / Real.sqrt Real.pi
  else Real.sin ((trigFreq m : ℝ) * x) / Real.sqrt Real.pi
theorem trigMode_def : trigMode = fun m x ↦ if m = 0 then 1 / Real.sqrt (2 * Real.pi)
    else if m % 2 = 1 then Real.cos ((trigFreq m : ℝ) * x) / Real.sqrt Real.pi
    else Real.sin ((trigFreq m : ℝ) * x) / Real.sqrt Real.pi := by rfl
@[simp, grind =] theorem trigMode_apply (m : ℕ) (x : ℝ) : trigMode m x =
    if m = 0 then 1 / Real.sqrt (2 * Real.pi)
    else if m % 2 = 1 then Real.cos ((trigFreq m : ℝ) * x) / Real.sqrt Real.pi
    else Real.sin ((trigFreq m : ℝ) * x) / Real.sqrt Real.pi := by rfl
/-- Formula for the constant zero-frequency mode `trigMode 0`. -/
theorem trigMode_zero (x : ℝ) : trigMode 0 x = 1 / Real.sqrt (2 * Real.pi) := by
  simp only [trigMode_apply, ↓reduceIte]
/-- Formula for the odd cosine mode `trigMode (2k + 1)`. -/
theorem trigMode_two_mul_add_one (k : ℕ) (x : ℝ) :
    trigMode (2 * k + 1) x = Real.cos (((k + 1 : ℕ) : ℝ) * x) / Real.sqrt Real.pi := by
  rw [trigMode_apply, trigFreq_two_mul_add_one,
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
/-- Formula for the positive even sine mode `trigMode (2k + 2)`. -/
theorem trigMode_two_mul_add_two (k : ℕ) (x : ℝ) :
    trigMode (2 * k + 2) x = Real.sin (((k + 1 : ℕ) : ℝ) * x) / Real.sqrt Real.pi := by
  rw [trigMode_apply, trigFreq_two_mul_add_two,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Real Fourier coefficient of `f` against `trigMode m` on `[0, 2π]`. -/
def trigCoeff (f : ℝ → ℝ) (m : ℕ) : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), f x * trigMode m x
theorem trigCoeff_def :
    trigCoeff = fun f m ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), f x * trigMode m x := by rfl
@[simp, grind =] theorem trigCoeff_apply (f : ℝ → ℝ) (m : ℕ) :
    trigCoeff f m = ∫ x in (0 : ℝ)..(2 * Real.pi), f x * trigMode m x := by rfl

/-- Synthesis map evaluating `c ∈ ℝ^{2N+1}` in the trigonometric basis. -/
def trigEval (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) (x : ℝ) : ℝ :=
  ∑ i : Fin (2 * N + 1), c i * trigMode i.1 x
theorem trigEval_def :
    trigEval = fun N c x ↦ ∑ i : Fin (2 * N + 1), c i * trigMode i.1 x := by rfl
@[simp, grind =] theorem trigEval_apply (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1)))
    (x : ℝ) : trigEval N c x = ∑ i : Fin (2 * N + 1), c i * trigMode i.1 x := by rfl

/-- Orthogonal Galerkin projection of `f` onto the first `2N + 1` trigonometric modes. -/
def trigProj (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (2 * N + 1), trigCoeff f m * trigMode m x
theorem trigProj_def : trigProj = fun N f x ↦
    ∑ m ∈ Finset.range (2 * N + 1), trigCoeff f m * trigMode m x := by rfl
@[simp, grind =] theorem trigProj_apply (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    trigProj N f x = ∑ m ∈ Finset.range (2 * N + 1), trigCoeff f m * trigMode m x := by rfl

/-- Euclidean vector of the first `2N + 1` real Fourier coefficients of `f`. -/
def trigCoeffVec (N : ℕ) (f : ℝ → ℝ) : EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  WithLp.toLp 2 (fun i : Fin (2 * N + 1) ↦ trigCoeff f i.1)
theorem trigCoeffVec_def : trigCoeffVec = fun N f ↦
    WithLp.toLp 2 (fun i : Fin (2 * N + 1) ↦ trigCoeff f i.1) := by rfl
@[simp, grind =] theorem trigCoeffVec_apply (N : ℕ) (f : ℝ → ℝ) (i : Fin (2 * N + 1)) :
    trigCoeffVec N f i = trigCoeff f i.1 := by rfl

/-- Every basis mode `trigMode m` is `2π`-periodic. -/
theorem periodic_trigMode (m : ℕ) : Function.Periodic (trigMode m) (2 * Real.pi) := fun x ↦ by
  rcases nat_cases_mode m with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [trigMode_zero, trigMode_zero]
  · simp only [trigMode_two_mul_add_one, show ((k + 1 : ℕ) : ℝ) * (x + 2 * Real.pi) =
      ((k + 1 : ℕ) : ℝ) * x + (k + 1 : ℕ) * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
  · simp only [trigMode_two_mul_add_two, show ((k + 1 : ℕ) : ℝ) * (x + 2 * Real.pi) =
      ((k + 1 : ℕ) : ℝ) * x + (k + 1 : ℕ) * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi]

/-- Every basis mode `trigMode m` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_trigMode (m : ℕ) : ContDiff ℝ ⊤ (trigMode m) := by
  rcases nat_cases_mode m with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact (funext trigMode_zero) ▸ contDiff_const
  · rw [funext (trigMode_two_mul_add_one k)]
    exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _
  · rw [funext (trigMode_two_mul_add_two k)]
    exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _

/-- Every Galerkin trigonometric polynomial `trigEval N c` is `2π`-periodic. -/
theorem periodic_trigEval (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    Function.Periodic (trigEval N c) (2 * Real.pi) := fun x ↦ by
  simp only [trigEval_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [periodic_trigMode i.1 x]

/-- Every Galerkin trigonometric polynomial `trigEval N c` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_trigEval (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    ContDiff ℝ ⊤ (trigEval N c) :=
  trigEval_def ▸ ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_trigMode i.1)

/-- Evaluating `trigEval N` on `trigCoeffVec N f` yields `trigProj N f`. -/
theorem trigEval_trigCoeffVec_eq_trigProj (N : ℕ) (f : ℝ → ℝ) :
    trigEval N (trigCoeffVec N f) = trigProj N f := by
  ext x; simp only [trigEval_apply, trigCoeffVec_apply, trigProj_apply]
  exact Fin.sum_univ_eq_sum_range (fun m ↦ trigCoeff f m * trigMode m x) (2 * N + 1)

/-- Every Galerkin projection `trigProj N f` is `2π`-periodic. -/
theorem periodic_trigProj (N : ℕ) (f : ℝ → ℝ) : Function.Periodic (trigProj N f) (2 * Real.pi) :=
  trigEval_trigCoeffVec_eq_trigProj N f ▸ periodic_trigEval N (trigCoeffVec N f)

/-- Every Galerkin projection `trigProj N f` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_trigProj (N : ℕ) (f : ℝ → ℝ) : ContDiff ℝ ⊤ (trigProj N f) :=
  trigEval_trigCoeffVec_eq_trigProj N f ▸ contDiff_trigEval N (trigCoeffVec N f)

private lemma integral_cos_int (n : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * x)) =
      if n = 0 then 2 * Real.pi else 0 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := fun y ↦ Real.sin ((n : ℝ) * y) / (n : ℝ)) (f' := fun x ↦ Real.cos ((n : ℝ) * x))
    (fun x _ ↦ by
      convert (((hasDerivAt_id' x).const_mul (n : ℝ)).sin).div_const (n : ℝ) using 1; field_simp)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  have hp : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    simpa [zsmul_eq_mul] using Real.sin_periodic.int_mul n 0
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, hftc, hp]; simp

private lemma integral_sin_int (n : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * x)) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := fun y ↦ -Real.cos ((n : ℝ) * y) / (n : ℝ)) (f' := fun x ↦ Real.sin ((n : ℝ) * x))
    (fun x _ ↦ by
      convert (((hasDerivAt_id' x).const_mul (n : ℝ)).cos.neg).div_const (n : ℝ) using 1
      field_simp)
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [hftc]; simp

private lemma integral_cos_sub_add (s : ℝ) (k₁ k₂ : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (Real.cos (((k₁ + 1 : ℕ) : ℝ) * x - ((k₂ + 1 : ℕ) : ℝ) * x) +
        s * Real.cos (((k₁ + 1 : ℕ) : ℝ) * x + ((k₂ + 1 : ℕ) : ℝ) * x))) =
      if k₁ = k₂ then 2 * Real.pi else 0 := by
  have hc (m : ℤ) : IntervalIntegrable (fun x ↦ Real.cos ((m : ℝ) * x)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  set m₁ : ℤ := (k₁ : ℤ) - (k₂ : ℤ); set m₂ : ℤ := k₁ + k₂ + 2
  have h1 (x : ℝ) : ((k₁ + 1 : ℕ) : ℝ) * x - ((k₂ + 1 : ℕ) : ℝ) * x = (m₁ : ℝ) * x := by
    simp only [m₁]; push_cast; ring
  have h2 (x : ℝ) : ((k₁ + 1 : ℕ) : ℝ) * x + ((k₂ + 1 : ℕ) : ℝ) * x = (m₂ : ℝ) * x := by
    simp only [m₂]; push_cast; ring
  simp_rw [h1, h2]
  rw [intervalIntegral.integral_add (hc m₁) ((hc m₂).const_mul s),
    intervalIntegral.integral_const_mul, integral_cos_int, integral_cos_int,
    ite_eq_right_iff.mpr (by omega : m₂ = 0 → _), mul_zero, add_zero]
  by_cases hk : k₁ = k₂
  · subst hk; simp [m₁]
  · rw [ite_eq_right_iff.mpr (by omega : m₁ = 0 → _),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

/-- Exact `L²(0, 2π)` orthonormality of the real trigonometric modes `trigMode`. -/
theorem integral_trigMode_mul_trigMode (i j : ℕ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), trigMode i x * trigMode j x) = if i = j then 1 else 0 := by
  let tag (m : ℕ) : ℕ := if m = 0 then 0 else if m % 2 = 1 then 1 else 2
  wlog htag : tag i ≤ tag j generalizing i j
  · simpa only [mul_comm (trigMode i _), eq_comm] using this j i (le_of_not_ge htag)
  have hpi := Real.pi_pos; have h2pi := Real.two_pi_pos
  have hs (m : ℤ) : IntervalIntegrable (fun x ↦ Real.sin ((m : ℝ) * x)) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rcases nat_cases_mode i with rfl | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases nat_cases_mode j with rfl | ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
  · simp only [trigMode_zero, ↓reduceIte, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt h2pi.le, mul_div_cancel₀ _ h2pi.ne']
  · simp only [show (0 : ℕ) ≠ 2 * k₂ + 1 by omega, ↓reduceIte, trigMode_zero,
      trigMode_two_mul_add_one]
    rw [show (fun x ↦ 1 / Real.sqrt (2 * Real.pi) *
        (Real.cos (((k₂ + 1 : ℕ) : ℝ) * x) / Real.sqrt Real.pi)) = fun x ↦
        (Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi)⁻¹ *
          Real.cos ((((k₂ + 1 : ℕ) : ℤ) : ℝ) * x) by ext x; push_cast; ring,
      intervalIntegral.integral_const_mul, integral_cos_int, ite_eq_right_iff.mpr (by omega),
      mul_zero]
  · simp only [show (0 : ℕ) ≠ 2 * k₂ + 2 by omega, ↓reduceIte, trigMode_zero,
      trigMode_two_mul_add_two]
    rw [show (fun x ↦ 1 / Real.sqrt (2 * Real.pi) *
        (Real.sin (((k₂ + 1 : ℕ) : ℝ) * x) / Real.sqrt Real.pi)) = fun x ↦
        (Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi)⁻¹ *
          Real.sin ((((k₂ + 1 : ℕ) : ℤ) : ℝ) * x) by ext x; push_cast; ring,
      intervalIntegral.integral_const_mul, integral_sin_int, mul_zero]
  · simp [tag] at htag
  · simp only [trigMode_two_mul_add_one]
    rw [show (fun x ↦ Real.cos (((k₁ + 1 : ℕ) : ℝ) * x) / Real.sqrt Real.pi *
        (Real.cos (((k₂ + 1 : ℕ) : ℝ) * x) / Real.sqrt Real.pi)) = fun x ↦ (2 * Real.pi)⁻¹ *
        (Real.cos (((k₁ + 1 : ℕ) : ℝ) * x - ((k₂ + 1 : ℕ) : ℝ) * x) +
          1 * Real.cos (((k₁ + 1 : ℕ) : ℝ) * x + ((k₂ + 1 : ℕ) : ℝ) * x)) by
        ext x; rw [div_mul_div_comm, Real.mul_self_sqrt hpi.le, one_mul,
          ← Real.two_mul_cos_mul_cos]; field_simp [hpi.ne'],
      intervalIntegral.integral_const_mul, integral_cos_sub_add 1 k₁ k₂]
    by_cases hk : k₁ = k₂
    · subst hk; simp only [↓reduceIte]; field_simp [hpi.ne']
    · simp only [hk, ↓reduceIte, mul_zero, show 2 * k₁ + 1 ≠ 2 * k₂ + 1 by omega]
  · rw [ite_eq_right_iff.mpr (by omega : 2 * k₁ + 1 = 2 * k₂ + 2 → _)]
    simp only [trigMode_two_mul_add_one, trigMode_two_mul_add_two]
    set m₁ : ℤ := (k₂ : ℤ) - (k₁ : ℤ); set m₂ : ℤ := k₂ + k₁ + 2
    rw [show (fun x ↦ Real.cos (((k₁ + 1 : ℕ) : ℝ) * x) / Real.sqrt Real.pi *
        (Real.sin (((k₂ + 1 : ℕ) : ℝ) * x) / Real.sqrt Real.pi)) =
        fun x ↦ (2 * Real.pi)⁻¹ * (Real.sin ((m₁ : ℝ) * x) + Real.sin ((m₂ : ℝ) * x)) by
        ext x; rw [div_mul_div_comm, Real.mul_self_sqrt hpi.le,
          show (m₁ : ℝ) * x = ((k₂ + 1 : ℕ) : ℝ) * x - ((k₁ + 1 : ℕ) : ℝ) * x by
            simp only [m₁]; push_cast; ring,
          show (m₂ : ℝ) * x = ((k₂ + 1 : ℕ) : ℝ) * x + ((k₁ + 1 : ℕ) : ℝ) * x by
            simp only [m₂]; push_cast; ring, mul_comm (Real.cos _), ← Real.two_mul_sin_mul_cos]
        field_simp [hpi.ne'],
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hs m₁) (hs m₂),
      integral_sin_int, integral_sin_int, add_zero, mul_zero]
  · simp [tag] at htag
  · simp [tag] at htag
  · simp only [trigMode_two_mul_add_two]
    rw [show (fun x ↦ Real.sin (((k₁ + 1 : ℕ) : ℝ) * x) / Real.sqrt Real.pi *
        (Real.sin (((k₂ + 1 : ℕ) : ℝ) * x) / Real.sqrt Real.pi)) = fun x ↦ (2 * Real.pi)⁻¹ *
        (Real.cos (((k₁ + 1 : ℕ) : ℝ) * x - ((k₂ + 1 : ℕ) : ℝ) * x) +
          (-1) * Real.cos (((k₁ + 1 : ℕ) : ℝ) * x + ((k₂ + 1 : ℕ) : ℝ) * x)) by
        ext x; rw [div_mul_div_comm, Real.mul_self_sqrt hpi.le, neg_one_mul, ← sub_eq_add_neg,
          ← Real.two_mul_sin_mul_sin]; field_simp [hpi.ne'],
      intervalIntegral.integral_const_mul, integral_cos_sub_add (-1) k₁ k₂]
    by_cases hk : k₁ = k₂
    · subst hk; simp only [↓reduceIte]; field_simp [hpi.ne']
    · simp only [hk, ↓reduceIte, mul_zero, show 2 * k₁ + 2 ≠ 2 * k₂ + 2 by omega]

/-! ### 2. Euclidean Isometry, Galerkin Self-Adjointness, Bessel, and Parseval -/

private lemma sum_range_two_mul_succ (g : ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range (2 * (N + 1) + 1), g m) =
      (∑ m ∈ Finset.range (2 * N + 1), g m) + g (2 * N + 1) + g (2 * N + 2) := by
  rw [show 2 * (N + 1) + 1 = (2 * N + 2) + 1 by omega, Finset.sum_range_succ,
    show 2 * N + 2 = (2 * N + 1) + 1 by omega, Finset.sum_range_succ]

private lemma intervalIntegral_sq_sub {a b : ℝ} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    (∫ x in a..b, (u x - v x) ^ 2) = (∫ x in a..b, u x ^ 2) -
      2 * (∫ x in a..b, u x * v x) + ∫ x in a..b, v x ^ 2 := by
  have h1 : IntervalIntegrable (fun x ↦ u x ^ 2) volume a b := (hu.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x ↦ 2 * (u x * v x)) volume a b :=
    ((hu.mul hv).const_mul 2).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun x ↦ v x ^ 2) volume a b := (hv.pow 2).intervalIntegrable _ _
  rw [show (fun x ↦ (u x - v x) ^ 2) = fun x ↦ (u x ^ 2 - 2 * (u x * v x)) + v x ^ 2 by
      ext x; ring,
    intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul]

/-- Exact `L²(0, 2π)` inner-product isometry for `trigEval N`. -/
theorem integral_trigEval_mul_trigEval (N : ℕ) (c d : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), trigEval N c x * trigEval N d x) = inner ℝ c d := by
  have hc (m : ℕ) := (contDiff_trigMode m).continuous
  have hexp : (fun x ↦ trigEval N c x * trigEval N d x) = fun x ↦
      ∑ i : Fin (2 * N + 1), ∑ j : Fin (2 * N + 1),
        (c i * d j) * (trigMode i.1 x * trigMode j.1 x) := by
    ext x; simp only [trigEval_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hisum := intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (s := (Finset.univ : Finset (Fin (2 * N + 1))))
    (f := fun i x ↦ ∑ j : Fin (2 * N + 1), (c i * d j) * (trigMode i.1 x * trigMode j.1 x))
    fun i _ ↦ (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((hc i.1).mul (hc j.1))).intervalIntegrable _ _
  rw [hexp, hisum]; simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (continuous_const.mul ((hc i.1).mul (hc j.1))).intervalIntegrable _ _]
  have hsum : (∑ j : Fin (2 * N + 1),
      ∫ x in (0 : ℝ)..(2 * Real.pi), (c i * d j) * (trigMode i.1 x * trigMode j.1 x)) =
      ∑ j : Fin (2 * N + 1), if j = i then d j * c i else 0 := Finset.sum_congr rfl fun j _ ↦ by
    rw [intervalIntegral.integral_const_mul, integral_trigMode_mul_trigMode]
    by_cases hij : j = i
    · subst hij; simp only [↓reduceIte]; ring
    · simp only [hij, show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h.symm), ↓reduceIte, mul_zero]
  rw [hsum, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]

/-- Exact `L²(0, 2π)` norm isometry `∫_0^{2π} (trigEval N c)² = ‖c‖²`. -/
theorem integral_sq_trigEval (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), trigEval N c x ^ 2) = ‖c‖ ^ 2 := by
  simpa only [sq, real_inner_self_eq_norm_sq] using integral_trigEval_mul_trigEval N c c

/-- Fourier coefficients of a Galerkin trigonometric polynomial `trigEval N c`. -/
theorem trigCoeff_trigEval (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) (m : ℕ) :
    trigCoeff (trigEval N c) m = if hm : m < 2 * N + 1 then c ⟨m, hm⟩ else 0 := by
  have hc (k : ℕ) := (contDiff_trigMode k).continuous
  simp only [trigCoeff_apply, trigEval_apply, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
      ((continuous_const.mul (hc i.1)).mul (hc m)).intervalIntegrable _ _]
  have hsum : (∑ i : Fin (2 * N + 1),
      ∫ x in (0 : ℝ)..(2 * Real.pi), c i * trigMode i.1 x * trigMode m x) =
      ∑ i : Fin (2 * N + 1), if i.1 = m then c i else 0 := Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun x ↦ c i * trigMode i.1 x * trigMode m x) =
      fun x ↦ c i * (trigMode i.1 x * trigMode m x) by ext x; ring,
      intervalIntegral.integral_const_mul, integral_trigMode_mul_trigMode]
    split_ifs <;> ring
  rw [hsum]; split_ifs with hm
  · rw [Finset.sum_congr rfl fun i _ ↦ show (if i.1 = m then c i else 0) =
      if i = ⟨m, hm⟩ then c i else 0 by simp only [Fin.ext_iff], Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ i.2) hm

/-- Extracting the first `2N + 1` coefficients of `trigEval N c` recovers `c`. -/
@[simp] theorem trigCoeffVec_trigEval (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    trigCoeffVec N (trigEval N c) = c := by
  ext i; rw [trigCoeffVec_apply, trigCoeff_trigEval]; simp only [i.2, ↓reduceDIte]

/-- `trigProj N` fixes every element `trigEval N c` of the Galerkin subspace. -/
@[simp] theorem trigProj_trigEval (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    trigProj N (trigEval N c) = trigEval N c := by
  rw [← trigEval_trigCoeffVec_eq_trigProj, trigCoeffVec_trigEval]

/-- Fourier coefficients of `trigProj N f` truncate at `2N + 1`. -/
theorem trigCoeff_trigProj (N : ℕ) (f : ℝ → ℝ) (m : ℕ) :
    trigCoeff (trigProj N f) m = if m < 2 * N + 1 then trigCoeff f m else 0 := by
  rw [← trigEval_trigCoeffVec_eq_trigProj, trigCoeff_trigEval]
  split_ifs with hm <;> [exact trigCoeffVec_apply N f ⟨m, hm⟩; rfl]

/-- Galerkin orthogonality / self-adjointness against test functions `trigEval N c`. -/
theorem integral_trigProj_mul_trigEval (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), trigProj N f x * trigEval N c x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), f x * trigEval N c x := by
  rw [← trigEval_trigCoeffVec_eq_trigProj, integral_trigEval_mul_trigEval]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, trigCoeffVec_apply, trigEval_apply,
    Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
      (hf.mul (continuous_const.mul (contDiff_trigMode i.1).continuous)).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun x ↦ f x * (c i * trigMode i.1 x)) = fun x ↦ c i * (f x * trigMode i.1 x) by
      ext x; ring, intervalIntegral.integral_const_mul, ← trigCoeff_apply]

/-- Squared `L²(0, 2π)` norm of `trigProj N f` equals the sum of squared Fourier coefficients. -/
theorem integral_sq_trigProj (N : ℕ) (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), trigProj N f x ^ 2) =
      ∑ m ∈ Finset.range (2 * N + 1), trigCoeff f m ^ 2 := by
  rw [← trigEval_trigCoeffVec_eq_trigProj, integral_sq_trigEval, EuclideanSpace.norm_sq_eq]
  simp only [trigCoeffVec_apply, Real.norm_eq_abs, sq_abs]
  exact Fin.sum_univ_eq_sum_range (fun m ↦ trigCoeff f m ^ 2) (2 * N + 1)

/-- Bessel's inequality for the real trigonometric Galerkin projection on `[0, 2π]`. -/
theorem integral_sq_trigProj_le (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), trigProj N f x ^ 2) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), f x ^ 2 := by
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), (f x - trigProj N f x) ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  rw [intervalIntegral_sq_sub hf (contDiff_trigProj N f).continuous] at h0
  have horth := integral_trigProj_mul_trigEval N hf (trigCoeffVec N f)
  rw [trigEval_trigCoeffVec_eq_trigProj] at horth; simp only [← sq] at horth; linarith

private lemma hasSum_of_nonneg_of_tendsto_odd {a : ℕ → ℝ} {S : ℝ} (ha : ∀ n, 0 ≤ a n)
    (htend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N + 1), a m) atTop (nhds S)) :
    HasSum a S := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have hsum : Summable a := summable_of_sum_range_le
      (c := max (S + 1) (∑ m ∈ Finset.range (2 * N₀ + 1), a m)) ha fun M ↦ by
    by_cases hM : M ≤ 2 * N₀ + 1
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM)
        fun i _ _ ↦ ha i).trans (le_max_right _ _)
    · have hd := abs_lt.mp (Real.dist_eq _ _ ▸ hN₀ M (by omega))
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : M ≤ 2 * M + 1))
        fun i _ _ ↦ ha i).trans ((by linarith : _ ≤ S + 1).trans (le_max_left _ _))
  exact tendsto_nhds_unique (hsum.hasSum.tendsto_sum_nat.comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩)) htend ▸ hsum.hasSum

/-- Parseval's identity on `[0, 2π]` for the real orthonormal trigonometric basis `trigMode`. -/
theorem hasSum_sq_trigCoeff {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun m : ℕ ↦ trigCoeff f m ^ 2) (∫ x in (0 : ℝ)..(2 * Real.pi), f x ^ 2) := by
  have hab : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let F : ℝ → ℂ := fun x ↦ (f x : ℂ)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp hf).continuousOn
  have hp := hasSum_sq_fourierCoeffOn hab (MemLp.of_bound
    (Complex.continuous_ofReal.comp hf).aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hC x (Ioc_subset_Icc_self hx)))
  rw [show (∫ x in (0 : ℝ)..(2 * Real.pi), ‖(Complex.ofReal ∘ f) x‖ ^ 2) =
    ∫ x in (0 : ℝ)..(2 * Real.pi), f x ^ 2 from intervalIntegral.integral_congr fun _ _ ↦ by simp,
    sub_zero, smul_eq_mul] at hp
  have hnsq (n : ℤ) : 2 * Real.pi * ‖fourierCoeffOn hab F n‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ((∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.cos ((n : ℝ) * x)) ^ 2 +
        (∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.sin ((n : ℝ) * x)) ^ 2) := by
    have hce : fourierCoeffOn hab F n = ((2 * Real.pi)⁻¹ : ℝ) *
        ((∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.cos ((n : ℝ) * x) : ℝ) -
          (∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.sin ((n : ℝ) * x) : ℝ) * Complex.I) := by
      rw [fourierCoeffOn_eq_integral]; simp only [sub_zero, one_div, Complex.real_smul]; congr 1
      have hi : (∫ x in (0 : ℝ)..(2 * Real.pi),
          fourier (-n) (x : AddCircle (2 * Real.pi - 0)) • F x) =
          ∫ x in (0 : ℝ)..(2 * Real.pi), (((f x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
            ((f x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I) :=
        intervalIntegral.integral_congr fun x _ ↦ by
          rw [fourier_coe_apply, smul_eq_mul, sub_zero,
            show 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑(2 * Real.pi) =
              -(((n : ℝ) * x : ℝ) : ℂ) * Complex.I by
              have hne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hab.ne'
              push_cast; field_simp [hne],
            Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [F, Complex.ofReal_mul]; ring
      have hc1 : IntervalIntegrable
          (fun x ↦ ((f x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
        (Complex.continuous_ofReal.comp (hf.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      have hs1 : IntervalIntegrable
          (fun x ↦ ((f x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I) volume 0 (2 * Real.pi) :=
        ((Complex.continuous_ofReal.comp (hf.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id)))).mul continuous_const).intervalIntegrable _ _
      exact hi.trans ((intervalIntegral.integral_sub hc1 hs1).trans (by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
          intervalIntegral.integral_ofReal]))
    rw [hce, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, Complex.mul_im,
      Complex.sub_im, zero_sub]
    field_simp [hab.ne']
  have hzero : 2 * Real.pi * ‖fourierCoeffOn hab F 0‖ ^ 2 = trigCoeff f 0 ^ 2 := by
    rw [hnsq 0, trigCoeff_apply]
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one, Real.sin_zero, mul_zero,
      intervalIntegral.integral_zero, trigMode_zero, intervalIntegral.integral_mul_const]
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hab.le]; ring
  have hpair (k : ℕ) : 2 * Real.pi * ‖fourierCoeffOn hab F (k + 1)‖ ^ 2 +
      2 * Real.pi * ‖fourierCoeffOn hab F (-(k + 1 : ℤ))‖ ^ 2 =
      trigCoeff f (2 * k + 1) ^ 2 + trigCoeff f (2 * k + 2) ^ 2 := by
    rw [hnsq (k + 1), hnsq (-(k + 1 : ℤ)), trigCoeff_apply, trigCoeff_apply]
    have hc_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.cos (-(k + 1 : ℝ) * x)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.cos (((k + 1 : ℕ) : ℝ) * x) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [show -(k + 1 : ℝ) * x = -(((k + 1 : ℕ) : ℝ) * x) by push_cast; ring, Real.cos_neg]
    have hs_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.sin (-(k + 1 : ℝ) * x)) =
        -∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.sin (((k + 1 : ℕ) : ℝ) * x) := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [show -(k + 1 : ℝ) * x = -(((k + 1 : ℕ) : ℝ) * x) by push_cast; ring, Real.sin_neg]; ring
    rw [show ((-(k + 1 : ℤ) : ℤ) : ℝ) = -(k + 1 : ℝ) by push_cast; rfl,
      show ((k + 1 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, hc_eq, hs_eq]
    simp only [trigMode_two_mul_add_one, trigMode_two_mul_add_two, div_eq_mul_inv,
      ← mul_assoc, intervalIntegral.integral_mul_const, mul_pow, inv_pow,
      Real.sq_sqrt Real.pi_pos.le]
    field_simp [Real.pi_pos.ne']; ring
  have hIcc (N : ℕ) : (∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      2 * Real.pi * ‖fourierCoeffOn hab F i‖ ^ 2) =
      ∑ m ∈ Finset.range (2 * N + 1), trigCoeff f m ^ 2 := by
    induction N with
    | zero => simp [hzero]
    | succ N ih =>
      have hs : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) = insert ((N + 1 : ℕ) : ℤ)
          (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        sum_range_two_mul_succ (fun m ↦ trigCoeff f m ^ 2) N,
        show ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 by omega]
      linarith [hpair N]
  have hsc := hp.mul_left (2 * Real.pi)
  rw [← mul_assoc, mul_inv_cancel₀ hab.ne', one_mul] at hsc
  have ht := hsc.comp (tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN z hz ↦ by
    have := (Finset.le_sup hz).trans hN; rw [Finset.mem_Icc]; omega⟩ :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop)
  change Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    2 * Real.pi * ‖fourierCoeffOn hab F i‖ ^ 2) atTop _ at ht
  simp_rw [hIcc] at ht; exact hasSum_of_nonneg_of_tendsto_odd (fun _ ↦ sq_nonneg _) ht

/-! ### 3. Derivatives of Trigonometric Modes and Commutation with `trigProj` -/

private lemma deriv_trigMode_zero : deriv (trigMode 0) = 0 := by
  ext x; rw [funext trigMode_zero, deriv_const]; rfl

private lemma deriv_trigMode_two_mul_add_one (k : ℕ) (x : ℝ) :
    deriv (trigMode (2 * k + 1)) x = -((k + 1 : ℕ) : ℝ) * trigMode (2 * k + 2) x := by
  rw [funext (trigMode_two_mul_add_one k), trigMode_two_mul_add_two]
  exact HasDerivAt.deriv (by convert (((hasDerivAt_id' x).const_mul
    ((k + 1 : ℕ) : ℝ)).cos).div_const (Real.sqrt Real.pi) using 1; ring)

private lemma deriv_trigMode_two_mul_add_two (k : ℕ) (x : ℝ) :
    deriv (trigMode (2 * k + 2)) x = ((k + 1 : ℕ) : ℝ) * trigMode (2 * k + 1) x := by
  rw [funext (trigMode_two_mul_add_two k), trigMode_two_mul_add_one]
  exact HasDerivAt.deriv (by convert (((hasDerivAt_id' x).const_mul
    ((k + 1 : ℕ) : ℝ)).sin).div_const (Real.sqrt Real.pi) using 1; ring)

private lemma periodic_deriv {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  simpa [deriv_comp_add_const] using congr_fun (congr_arg deriv (funext hf)) x

private lemma periodic_iteratedDeriv (k : ℕ) {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (iteratedDeriv k f) (2 * Real.pi) :=
  match k with
  | 0 => by simpa using hf
  | k + 1 => by rw [iteratedDeriv_succ]; exact periodic_deriv (periodic_iteratedDeriv k hf)

private lemma integral_deriv_mul_periodic {u v : ℝ → ℝ}
    (hu_per : Function.Periodic u (2 * Real.pi)) (hv_per : Function.Periodic v (2 * Real.pi))
    (hu_reg : ContDiff ℝ 1 u) (hv_reg : ContDiff ℝ 1 v) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), deriv u x * v x) =
      -∫ x in (0 : ℝ)..(2 * Real.pi), u x * deriv v x := by
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := 2 * Real.pi)
    (fun x _ ↦ (hu_reg.differentiable_one x).hasDerivAt)
    (fun x _ ↦ (hv_reg.differentiable_one x).hasDerivAt)
    ((hu_reg.continuous_deriv le_rfl).intervalIntegrable _ _)
    ((hv_reg.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hb : u (2 * Real.pi) * v (2 * Real.pi) - u 0 * v 0 = 0 := by
    have h1 := hu_per 0; have h2 := hv_per 0; simp only [zero_add] at h1 h2; rw [h1, h2, sub_self]
  rw [hb, intervalIntegral.integral_add (f := fun x ↦ deriv u x * v x)
    (g := fun x ↦ u x * deriv v x)
    (((hu_reg.continuous_deriv le_rfl).mul hv_reg.continuous).intervalIntegrable _ _)
    ((hu_reg.continuous.mul (hv_reg.continuous_deriv le_rfl)).intervalIntegrable _ _)] at hibp
  linarith

private lemma trigCoeff_deriv_zero {f : ℝ → ℝ} (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_reg : ContDiff ℝ 1 f) : trigCoeff (deriv f) 0 = 0 := by
  rw [trigCoeff_apply, integral_deriv_mul_periodic hf_per (periodic_trigMode 0) hf_reg
    ((contDiff_trigMode 0).of_le le_top), deriv_trigMode_zero]; simp

private lemma trigCoeff_deriv_two_mul_add_one {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ 1 f) (k : ℕ) :
    trigCoeff (deriv f) (2 * k + 1) = ((k + 1 : ℕ) : ℝ) * trigCoeff f (2 * k + 2) := by
  rw [trigCoeff_apply, integral_deriv_mul_periodic hf_per (periodic_trigMode (2 * k + 1)) hf_reg
    ((contDiff_trigMode (2 * k + 1)).of_le le_top),
    show (fun x ↦ f x * deriv (trigMode (2 * k + 1)) x) =
      fun x ↦ -((k + 1 : ℕ) : ℝ) * (f x * trigMode (2 * k + 2) x) by
      ext x; rw [deriv_trigMode_two_mul_add_one]; ring,
    intervalIntegral.integral_const_mul, ← trigCoeff_apply]; ring

private lemma trigCoeff_deriv_two_mul_add_two {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ 1 f) (k : ℕ) :
    trigCoeff (deriv f) (2 * k + 2) = -((k + 1 : ℕ) : ℝ) * trigCoeff f (2 * k + 1) := by
  rw [trigCoeff_apply, integral_deriv_mul_periodic hf_per (periodic_trigMode (2 * k + 2)) hf_reg
    ((contDiff_trigMode (2 * k + 2)).of_le le_top),
    show (fun x ↦ f x * deriv (trigMode (2 * k + 2)) x) =
      fun x ↦ ((k + 1 : ℕ) : ℝ) * (f x * trigMode (2 * k + 1) x) by
      ext x; rw [deriv_trigMode_two_mul_add_two]; ring,
    intervalIntegral.integral_const_mul, ← trigCoeff_apply]; ring

/-- Spatial differentiation commutes with `trigProj N` on `2π`-periodic `C¹` functions. -/
theorem deriv_trigProj (N : ℕ) {f : ℝ → ℝ} (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_reg : ContDiff ℝ 1 f) : deriv (trigProj N f) = trigProj N (deriv f) := by
  ext x
  have hd (K : ℕ) : deriv (trigProj K f) x =
      ∑ m ∈ Finset.range (2 * K + 1), trigCoeff f m * deriv (trigMode m) x :=
    (HasDerivAt.fun_sum fun m _ ↦
      (((contDiff_trigMode m).of_le le_top).differentiable_one x).hasDerivAt.const_mul _).deriv
  rw [hd N, trigProj_apply]
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, deriv_trigMode_zero,
      Pi.zero_apply, mul_zero, trigCoeff_deriv_zero hf_per hf_reg, zero_mul]
  | succ N ih =>
    rw [sum_range_two_mul_succ, sum_range_two_mul_succ, ih, deriv_trigMode_two_mul_add_one,
      deriv_trigMode_two_mul_add_two, trigCoeff_deriv_two_mul_add_one hf_per hf_reg,
      trigCoeff_deriv_two_mul_add_two hf_per hf_reg]; ring

/-- Iterated spatial differentiation commutes with `trigProj N` on `2π`-periodic `C^k` functions. -/
theorem iteratedDeriv_trigProj (k N : ℕ) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ k f) :
    iteratedDeriv k (trigProj N f) = trigProj N (iteratedDeriv k f) := by
  induction k generalizing f with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [contDiff_nat_succ_iff_contDiff_one_iteratedDeriv] at hf_reg
    rw [iteratedDeriv_succ, ih hf_per hf_reg.1,
      deriv_trigProj N (periodic_iteratedDeriv k hf_per) hf_reg.2, ← iteratedDeriv_succ]

/-- Every iterated derivative of `trigEval N c` is fixed by `trigProj N`. -/
theorem trigProj_iteratedDeriv_trigEval (k N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    trigProj N (iteratedDeriv k (trigEval N c)) = iteratedDeriv k (trigEval N c) := by
  rw [← iteratedDeriv_trigProj k N (periodic_trigEval N c)
    ((contDiff_trigEval N c).of_le le_top), trigProj_trigEval]

/-- The spatial derivative of `trigEval N c` is fixed by `trigProj N`. -/
theorem trigProj_deriv_trigEval (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    trigProj N (deriv (trigEval N c)) = deriv (trigEval N c) := by
  simpa only [iteratedDeriv_one] using trigProj_iteratedDeriv_trigEval 1 N c

/-- Every iterated derivative of `trigEval N c` belongs to `Set.range (trigEval N)`. -/
theorem iteratedDeriv_trigEval_mem_range (k N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    iteratedDeriv k (trigEval N c) ∈ Set.range (trigEval N) :=
  ⟨trigCoeffVec N (iteratedDeriv k (trigEval N c)),
    (trigEval_trigCoeffVec_eq_trigProj N _).trans (trigProj_iteratedDeriv_trigEval k N c)⟩

/-- The first spatial derivative `deriv (trigEval N c)` belongs to `Set.range (trigEval N)`. -/
theorem deriv_trigEval_mem_range (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    deriv (trigEval N c) ∈ Set.range (trigEval N) := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_trigEval_mem_range 1 N c

/-! ### 4. Sharp Periodic Poincaré–Wirtinger, `L^∞` Embedding, and Derivative Interpolation -/

private lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    (∫ x in a..b, g x * h x) ^ 2 ≤ (∫ x in a..b, g x ^ 2) * (∫ x in a..b, h x ^ 2) := by
  set A := ∫ x in a..b, g x ^ 2; set B := ∫ x in a..b, g x * h x; set C := ∫ x in a..b, h x ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    have h0 : 0 ≤ ∫ x in a..b, (t * g x - h x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hc_tg : Continuous (fun x ↦ t * g x) := continuous_const.mul hg
    rw [intervalIntegral_sq_sub hc_tg hh,
      show (fun x ↦ (t * g x) ^ 2) = fun x ↦ t ^ 2 * g x ^ 2 by ext x; ring,
      show (fun x ↦ t * g x * h x) = fun x ↦ t * (g x * h x) by ext x; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    linarith
  rcases eq_or_lt_of_le hA0 with hA | hA
  · by_cases hB : B = 0
    · simp only [hB, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ← hA, zero_mul,
        le_refl]
    · have := hquad ((C + 1) / (2 * B))
      have : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith [show ((C + 1) / (2 * B)) ^ 2 * A = 0 by rw [← hA, mul_zero]]
  · have := hquad (B / A)
    have h2 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by field_simp; ring
    have h3 : 0 ≤ (C - B ^ 2 / A) * A := mul_nonneg (by linarith) hA.le
    linarith [show (C - B ^ 2 / A) * A = A * C - B ^ 2 by field_simp]

/-- Sharp `2π`-periodic Poincaré–Wirtinger inequality with optimal constant `1`. -/
theorem poincare_periodic_2pi {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ 1 f) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (f x - (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), f y) ^ 2) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), deriv f x ^ 2 := by
  set μ : ℝ := (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), f y
  let g : ℝ → ℝ := fun x ↦ f x - μ
  have hg_zero : trigCoeff g 0 = 0 := by
    rw [trigCoeff_apply]; simp only [g, trigMode_zero, sub_mul]
    rw [intervalIntegral.integral_sub (f := fun x ↦ f x * (1 / Real.sqrt (2 * Real.pi)))
      (g := fun _ ↦ μ * (1 / Real.sqrt (2 * Real.pi)))
      ((hf_reg.continuous.mul continuous_const).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, μ]
    have h2pi := Real.two_pi_pos.ne'; have hrt := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    field_simp [h2pi, hrt]; ring
  have hg_pos (m : ℕ) (hm : m ≠ 0) : trigCoeff g m = trigCoeff f m := by
    rw [trigCoeff_apply, trigCoeff_apply]; simp only [g, sub_mul]
    rw [intervalIntegral.integral_sub (f := fun x ↦ f x * trigMode m x)
        (g := fun _ ↦ μ * trigMode m _)
        ((hf_reg.continuous.mul (contDiff_trigMode m).continuous).intervalIntegrable _ _)
        ((continuous_const.mul (contDiff_trigMode m).continuous).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    have ho := integral_trigMode_mul_trigMode m 0
    simp only [hm, ↓reduceIte, trigMode_zero, intervalIntegral.integral_mul_const] at ho
    rw [(mul_eq_zero.mp ho).resolve_right
      (one_div_ne_zero (Real.sqrt_ne_zero'.mpr Real.two_pi_pos)), mul_zero, sub_zero]
  have hsubseq : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩
  refine le_of_tendsto_of_tendsto
    ((hasSum_sq_trigCoeff (hf_reg.continuous.sub continuous_const)).tendsto_sum_nat.comp hsubseq)
    ((hasSum_sq_trigCoeff (hf_reg.continuous_deriv le_rfl)).tendsto_sum_nat.comp hsubseq)
    (Eventually.of_forall fun N ↦ ?_)
  change (∑ m ∈ Finset.range (2 * N + 1), trigCoeff g m ^ 2) ≤
    ∑ m ∈ Finset.range (2 * N + 1), trigCoeff (deriv f) m ^ 2
  induction N with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, hg_zero,
      trigCoeff_deriv_zero hf_per hf_reg, le_refl]
  | succ N ih =>
    rw [sum_range_two_mul_succ, sum_range_two_mul_succ, hg_pos (2 * N + 1) (by omega),
      hg_pos (2 * N + 2) (by omega), trigCoeff_deriv_two_mul_add_one hf_per hf_reg,
      trigCoeff_deriv_two_mul_add_two hf_per hf_reg]
    have hge : 1 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos N); nlinarith
    nlinarith [sq_nonneg (trigCoeff f (2 * N + 1)), sq_nonneg (trigCoeff f (2 * N + 2))]

/-- Zero-mean `2π`-periodic Poincaré–Wirtinger inequality `∫ f² ≤ ∫ (f')²`. -/
theorem poincare_periodic_2pi_of_integral_eq_zero {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ 1 f)
    (hf_mean : (∫ y in (0 : ℝ)..(2 * Real.pi), f y) = 0) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), f x ^ 2) ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), deriv f x ^ 2 := by
  simpa only [hf_mean, mul_zero, sub_zero] using poincare_periodic_2pi hf_per hf_reg

/-- Pointwise `L^∞` deviation from the periodic mean bounded by `√(2π) ‖f'‖_{L²(0, 2π)}`. -/
theorem abs_sub_mean_le_sqrt_two_pi_mul_l2_deriv {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ 1 f) (x : ℝ) :
    |f x - (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), f y| ≤
      Real.sqrt (2 * Real.pi) * Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), deriv f y ^ 2) := by
  have h2pi := Real.two_pi_pos; have hdf_c := hf_reg.continuous_deriv le_rfl
  have hsf : (∫ y in x..(x + 2 * Real.pi), f y) = ∫ y in (0 : ℝ)..(2 * Real.pi), f y := by
    simpa using hf_per.intervalIntegral_add_eq x 0
  have hsdf : (∫ y in x..(x + 2 * Real.pi), deriv f y ^ 2) =
      ∫ y in (0 : ℝ)..(2 * Real.pi), deriv f y ^ 2 := by
    have hp : Function.Periodic (fun y ↦ deriv f y ^ 2) (2 * Real.pi) :=
      fun y ↦ by simp [periodic_deriv hf_per y]
    simpa using hp.intervalIntegral_add_eq x 0
  have hl1 : (∫ s in x..(x + 2 * Real.pi), |deriv f s|) ≤
      Real.sqrt (2 * Real.pi) * Real.sqrt (∫ s in (0 : ℝ)..(2 * Real.pi), deriv f s ^ 2) := by
    have hcs := intervalIntegral_mul_sq_le (by linarith : x ≤ x + 2 * Real.pi)
      (g := fun _ ↦ (1 : ℝ)) (h := fun s ↦ |deriv f s|) continuous_const hdf_c.abs
    simp only [one_mul, one_pow, sq_abs, intervalIntegral.integral_const,
      add_sub_cancel_left, smul_eq_mul, mul_one, hsdf] at hcs
    rw [← Real.sqrt_mul h2pi.le, ← Real.sqrt_sq
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  have hpt : ∀ y ∈ Icc x (x + 2 * Real.pi),
      |f x - f y| ≤ ∫ s in x..(x + 2 * Real.pi), |deriv f s| := fun y hy ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := y)
      (fun s _ ↦ (hf_reg.differentiable_one s).hasDerivAt) (hdf_c.intervalIntegrable _ _)
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := x) (b := y)
      (c := x + 2 * Real.pi) (hdf_c.abs.intervalIntegrable _ _) (hdf_c.abs.intervalIntegrable _ _)
    have hrem : 0 ≤ ∫ s in y..(x + 2 * Real.pi), |deriv f s| :=
      intervalIntegral.integral_nonneg hy.2 fun _ _ ↦ abs_nonneg _
    have habs : |f y - f x| ≤ ∫ s in x..y, |deriv f s| :=
      hftc ▸ intervalIntegral.abs_integral_le_integral_abs (μ := volume) hy.1
    rw [abs_sub_comm]; linarith
  have hid : f x - (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), f y =
      (2 * Real.pi)⁻¹ * ∫ y in x..(x + 2 * Real.pi), (f x - f y) := by
    rw [← hsf, intervalIntegral.integral_sub (f := fun _ ↦ f x) (g := f)
      (continuous_const.intervalIntegrable _ _) (hf_reg.continuous.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    field_simp [h2pi.ne']
  rw [hid, abs_mul, abs_of_pos (inv_pos.mpr h2pi)]
  have hm1 := intervalIntegral.abs_integral_le_integral_abs (f := fun y ↦ f x - f y)
    (a := x) (b := x + 2 * Real.pi) (μ := volume) (by linarith)
  have hm2 := intervalIntegral.integral_mono_on (a := x) (b := x + 2 * Real.pi) (μ := volume)
    (f := fun y ↦ |f x - f y|) (g := fun _ ↦ ∫ s in x..(x + 2 * Real.pi), |deriv f s|)
    (by linarith) ((continuous_const.sub hf_reg.continuous).abs.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) hpt
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hm2
  exact (mul_le_mul_of_nonneg_left (hm1.trans hm2) (inv_nonneg.mpr h2pi.le)).trans
    ((inv_mul_cancel_left₀ h2pi.ne' _).trans_le hl1)

/-- Pointwise `L^∞` bound `|f x| ≤ √(2π) ‖f'‖_{L²(0, 2π)}` for zero-mean `2π`-periodic `C¹` `f`. -/
theorem abs_le_sqrt_two_pi_mul_l2_deriv_of_integral_eq_zero {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ 1 f)
    (hf_mean : (∫ y in (0 : ℝ)..(2 * Real.pi), f y) = 0) (x : ℝ) :
    |f x| ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), deriv f y ^ 2) := by
  simpa only [hf_mean, mul_zero, sub_zero] using
    abs_sub_mean_le_sqrt_two_pi_mul_l2_deriv hf_per hf_reg x

/-- Pointwise `L^∞` bound on `deriv g` for a `2π`-periodic `C²` function `g`. -/
theorem abs_deriv_le_sqrt_two_pi_mul_l2_deriv_deriv {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg_reg : ContDiff ℝ 2 g) (x : ℝ) :
    |deriv g x| ≤ Real.sqrt (2 * Real.pi) *
      Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), deriv (deriv g) y ^ 2) := by
  have hg1 : ContDiff ℝ 1 g := hg_reg.of_le (by norm_num)
  have hdg1 : ContDiff ℝ 1 (deriv g) := by
    simpa using ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1)).mp hg_reg).2
  have hmean : (∫ y in (0 : ℝ)..(2 * Real.pi), deriv g y) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (hg1.differentiable_one y).hasDerivAt)
      ((hg1.continuous_deriv le_rfl).intervalIntegrable _ _)]
    have hp := hg_per 0; simp only [zero_add] at hp; linarith
  exact abs_le_sqrt_two_pi_mul_l2_deriv_of_integral_eq_zero (periodic_deriv hg_per) hdg1 hmean x

/-- Periodic integration-by-parts derivative interpolation inequality. -/
theorem sq_integral_sq_iteratedDeriv_succ_le (k : ℕ) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ (k + 2 : ℕ) f) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv (k + 1) f x ^ 2) ^ 2 ≤
      (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv k f x ^ 2) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv (k + 2) f x ^ 2) := by
  have hk2 := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := k + 1)).mp hf_reg
  have hk1 := ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := k)).mp hk2.1).2
  have hibp := integral_deriv_mul_periodic (periodic_iteratedDeriv (k + 1) hf_per)
    (periodic_iteratedDeriv k hf_per) hk2.2 hk1
  rw [← iteratedDeriv_succ, ← iteratedDeriv_succ] at hibp
  have hcomm : (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv (k + 2) f x * iteratedDeriv k f x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv k f x * iteratedDeriv (k + 2) f x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hsq : (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv (k + 1) f x ^ 2) ^ 2 =
      (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv k f x * iteratedDeriv (k + 2) f x) ^ 2 := by
    simp only [sq]; rw [← hcomm, hibp, neg_mul, mul_neg, neg_neg]
  rw [hsq]; exact intervalIntegral_mul_sq_le Real.two_pi_pos.le hk1.continuous
    (hf_reg.continuous_iteratedDeriv' (k + 2))

/-! ### 5. Periodic Sobolev Space `IsPeriodicSobolev` (`H^m`) and Uniform Convergence -/

/-- Spectral Sobolev weight `1 + (trigFreq n)^{2m}` on mode index `n`. -/
def periodicSobolevWeight (m n : ℕ) : ℝ := 1 + ((trigFreq n : ℝ) ^ (2 * m))
theorem periodicSobolevWeight_def :
    periodicSobolevWeight = fun m n ↦ 1 + ((trigFreq n : ℝ) ^ (2 * m)) := by rfl
@[simp, grind =] theorem periodicSobolevWeight_apply (m n : ℕ) :
    periodicSobolevWeight m n = 1 + ((trigFreq n : ℝ) ^ (2 * m)) := by rfl

private lemma periodicSobolevWeight_nonneg (m n : ℕ) : 0 ≤ periodicSobolevWeight m n := by
  rw [periodicSobolevWeight_apply]; positivity

/-- Membership in the `2π`-periodic Sobolev space `H^m` characterized via Fourier coefficients. -/
def IsPeriodicSobolev (m : ℕ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Function.Periodic f (2 * Real.pi) ∧
    Summable (fun n : ℕ ↦ periodicSobolevWeight m n * trigCoeff f n ^ 2)
theorem isPeriodicSobolev_def : IsPeriodicSobolev = fun m f ↦
    Continuous f ∧ Function.Periodic f (2 * Real.pi) ∧
      Summable (fun n : ℕ ↦ periodicSobolevWeight m n * trigCoeff f n ^ 2) := by rfl
@[simp, grind =] theorem isPeriodicSobolev_iff (m : ℕ) (f : ℝ → ℝ) :
    IsPeriodicSobolev m f ↔ Continuous f ∧ Function.Periodic f (2 * Real.pi) ∧
      Summable (fun n : ℕ ↦ periodicSobolevWeight m n * trigCoeff f n ^ 2) := Iff.rfl

/-- Squared periodic Sobolev norm `‖f‖_{H^m}² = ∑_{n=0}^∞ (1 + freq(n)^{2m}) |c_n(f)|²`. -/
def periodicHmSq (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, periodicSobolevWeight m n * trigCoeff f n ^ 2
theorem periodicHmSq_def :
    periodicHmSq = fun m f ↦ ∑' n : ℕ, periodicSobolevWeight m n * trigCoeff f n ^ 2 := by rfl
@[simp, grind =] theorem periodicHmSq_apply (m : ℕ) (f : ℝ → ℝ) :
    periodicHmSq m f = ∑' n : ℕ, periodicSobolevWeight m n * trigCoeff f n ^ 2 := by rfl

private lemma periodicHmSq_nonneg (m : ℕ) (f : ℝ → ℝ) : 0 ≤ periodicHmSq m f :=
  tsum_nonneg fun n ↦ mul_nonneg (periodicSobolevWeight_nonneg m n) (sq_nonneg _)

private lemma trigCoeff_iteratedDeriv_pair_sq (m : ℕ) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ m f) (k : ℕ) :
    trigCoeff (iteratedDeriv m f) (2 * k + 1) ^ 2 +
      trigCoeff (iteratedDeriv m f) (2 * k + 2) ^ 2 = (((k + 1 : ℕ) : ℝ) ^ (2 * m)) *
        (trigCoeff f (2 * k + 1) ^ 2 + trigCoeff f (2 * k + 2) ^ 2) := by
  induction m with
  | zero => simp only [iteratedDeriv_zero, Nat.mul_zero, pow_zero, one_mul]
  | succ m ih =>
    rw [contDiff_nat_succ_iff_contDiff_one_iteratedDeriv] at hf_reg
    rw [iteratedDeriv_succ,
      trigCoeff_deriv_two_mul_add_one (periodic_iteratedDeriv m hf_per) hf_reg.2,
      trigCoeff_deriv_two_mul_add_two (periodic_iteratedDeriv m hf_per) hf_reg.2,
      show (((k + 1 : ℕ) : ℝ) * trigCoeff (iteratedDeriv m f) (2 * k + 2)) ^ 2 +
        (-((k + 1 : ℕ) : ℝ) * trigCoeff (iteratedDeriv m f) (2 * k + 1)) ^ 2 =
        (((k + 1 : ℕ) : ℝ) ^ 2) * (trigCoeff (iteratedDeriv m f) (2 * k + 1) ^ 2 +
          trigCoeff (iteratedDeriv m f) (2 * k + 2) ^ 2) by ring,
      ih hf_reg.1, show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]; ring

private lemma hasSum_periodicSobolevWeight_of_contDiff (m : ℕ) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ m f) :
    HasSum (fun n : ℕ ↦ periodicSobolevWeight m n * trigCoeff f n ^ 2)
      ((∫ x in (0 : ℝ)..(2 * Real.pi), f x ^ 2) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv m f x ^ 2)) := by
  have hpart (N : ℕ) : (∑ n ∈ Finset.range (2 * N + 1),
      periodicSobolevWeight m n * trigCoeff f n ^ 2) =
      (∑ n ∈ Finset.range (2 * N + 1), trigCoeff f n ^ 2) +
        (∑ n ∈ Finset.range (2 * N + 1), trigCoeff (iteratedDeriv m f) n ^ 2) := by
    induction N with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton]
      rcases m with _ | m
      · rw [periodicSobolevWeight_apply, iteratedDeriv_zero, Nat.mul_zero, pow_zero]; ring
      · rw [contDiff_nat_succ_iff_contDiff_one_iteratedDeriv] at hf_reg
        rw [iteratedDeriv_succ, trigCoeff_deriv_zero (periodic_iteratedDeriv m hf_per) hf_reg.2,
          periodicSobolevWeight_apply, trigFreq_zero, Nat.cast_zero, zero_pow (by omega)]; ring
    | succ N ih =>
      rw [sum_range_two_mul_succ, sum_range_two_mul_succ, sum_range_two_mul_succ, ih,
        periodicSobolevWeight_apply, trigFreq_two_mul_add_one,
        periodicSobolevWeight_apply, trigFreq_two_mul_add_two]
      linarith [trigCoeff_iteratedDeriv_pair_sq m hf_per hf_reg N]
  have hsubseq : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩
  have ht := ((hasSum_sq_trigCoeff hf_reg.continuous).tendsto_sum_nat.comp hsubseq).add
    ((hasSum_sq_trigCoeff (hf_reg.continuous_iteratedDeriv' m)).tendsto_sum_nat.comp hsubseq)
  simp_rw [Function.comp_def, ← hpart] at ht
  exact hasSum_of_nonneg_of_tendsto_odd
    (fun n ↦ mul_nonneg (periodicSobolevWeight_nonneg m n) (sq_nonneg _)) ht

/-- Every `2π`-periodic `C^m` function belongs to `IsPeriodicSobolev m`. -/
theorem isPeriodicSobolev_of_contDiff (m : ℕ) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ m f) :
    IsPeriodicSobolev m f :=
  ⟨hf_reg.continuous, hf_per, (hasSum_periodicSobolevWeight_of_contDiff m hf_per hf_reg).summable⟩

/-- For a `2π`-periodic `C^m` function `f`, `periodicHmSq m f = ∫ f² + ∫ (∂^m f)²`. -/
theorem periodicHmSq_eq_of_contDiff (m : ℕ) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_reg : ContDiff ℝ m f) :
    periodicHmSq m f = (∫ x in (0 : ℝ)..(2 * Real.pi), f x ^ 2) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv m f x ^ 2) :=
  (hasSum_periodicSobolevWeight_of_contDiff m hf_per hf_reg).tsum_eq

/-- Galerkin projection `trigProj N` is a contraction in `periodicHmSq m`. -/
theorem periodicHmSq_trigProj_le (m N : ℕ) {f : ℝ → ℝ} (hf : IsPeriodicSobolev m f) :
    periodicHmSq m (trigProj N f) ≤ periodicHmSq m f := by
  rw [periodicHmSq_apply, periodicHmSq_apply]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (isPeriodicSobolev_of_contDiff m (periodic_trigProj N f)
      ((contDiff_trigProj N f).of_le le_top)).2.2 hf.2.2
  rw [trigCoeff_trigProj]; split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (periodicSobolevWeight_nonneg m n) (sq_nonneg _)

private lemma abs_iteratedDeriv_trigMode_le (k n : ℕ) (x : ℝ) :
    |iteratedDeriv k (trigMode n) x| ≤ (trigFreq n : ℝ) ^ k := by
  have hpi1 : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have h2pi1 : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  induction k generalizing n with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero]
    rcases nat_cases_mode n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [trigMode_zero, abs_of_pos (by positivity)]; exact div_le_one_of_le₀ h2pi1 (by positivity)
    · rw [trigMode_two_mul_add_one, abs_div, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
      exact div_le_one_of_le₀ ((Real.abs_cos_le_one _).trans hpi1) (by positivity)
    · rw [trigMode_two_mul_add_two, abs_div, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
      exact div_le_one_of_le₀ ((Real.abs_sin_le_one _).trans hpi1) (by positivity)
  | succ k ih =>
    rw [iteratedDeriv_succ']
    rcases nat_cases_mode n with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [deriv_trigMode_zero, Pi.zero_def, iteratedDeriv_fun_const_zero, abs_zero]; positivity
    · rw [funext (deriv_trigMode_two_mul_add_one j), iteratedDeriv_const_mul_field, abs_mul,
        abs_neg, abs_of_nonneg (by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ)),
        trigFreq_two_mul_add_one, pow_succ']
      have h2 := ih (2 * j + 2); rw [trigFreq_two_mul_add_two] at h2; gcongr
    · rw [funext (deriv_trigMode_two_mul_add_two j), iteratedDeriv_const_mul_field, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ)),
        trigFreq_two_mul_add_two, pow_succ']
      have h1 := ih (2 * j + 1); rw [trigFreq_two_mul_add_one] at h1; gcongr

private lemma trigCoeff_sub {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 (2 * Real.pi))) (hv : ContinuousOn v (Icc 0 (2 * Real.pi)))
    (m : ℕ) : trigCoeff (u - v) m = trigCoeff u m - trigCoeff v m := by
  have hi (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 (2 * Real.pi))) :
      IntervalIntegrable (fun x ↦ w x * trigMode m x) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le).mpr
      (hw.mul (contDiff_trigMode m).continuous.continuousOn).integrableOn_Icc
  simp only [trigCoeff_apply, Pi.sub_apply, sub_mul]
  exact intervalIntegral.integral_sub (hi u hu) (hi v hv)

private lemma abs_trigCoeff_sub_le {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 (2 * Real.pi))) (hv : ContinuousOn v (Icc 0 (2 * Real.pi)))
    {C : ℝ} (huv : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), |u x - v x| ≤ C) (m : ℕ) :
    |trigCoeff u m - trigCoeff v m| ≤ (2 * Real.pi) * C := by
  have hc : ContinuousOn (trigMode m) (Icc 0 (2 * Real.pi)) :=
    (contDiff_trigMode m).continuous.continuousOn
  rw [← trigCoeff_sub hu hv m, trigCoeff_apply]
  refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) Real.two_pi_pos.le).trans ?_
  have hm := intervalIntegral.integral_mono_on Real.two_pi_pos.le (μ := volume)
    (f := fun x ↦ |(u - v) x * trigMode m x|) (g := fun _ ↦ C)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le).mpr
      (((hu.sub hv).mul hc).abs.integrableOn_Icc))
    (continuous_const.intervalIntegrable _ _) fun x hx ↦ by
      rw [abs_mul]
      have hb : |trigMode m x| ≤ 1 := by
        simpa only [iteratedDeriv_zero, pow_zero] using abs_iteratedDeriv_trigMode_le 0 m x
      exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (huv x hx)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hm

private lemma sum_Ico_high_modes_le {f : ℝ → ℝ} (hf : IsPeriodicSobolev 5 f)
    {k K : ℕ} (hk : k ≤ 3) (hK : 1 ≤ K) (L : ℕ) :
    (∑ n ∈ Finset.Ico (2 * K + 1) (2 * (K + L) + 1), (trigFreq n : ℝ) ^ k * |trigCoeff f n|) ≤
      Real.sqrt ((2 / (K : ℝ)) * periodicHmSq 5 f) := by
  set s := Finset.Ico (2 * K + 1) (2 * (K + L) + 1)
  have hrew : (∑ n ∈ s, (trigFreq n : ℝ) ^ k * |trigCoeff f n|) =
      ∑ n ∈ s, (((trigFreq n : ℝ) ^ 2)⁻¹) * ((trigFreq n : ℝ) ^ (k + 2) * |trigCoeff f n|) :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hfn : 0 < (trigFreq n : ℝ) := by
        rw [Finset.mem_Ico] at hn; exact_mod_cast (by rw [trigFreq_apply]; omega : 1 ≤ trigFreq n)
      rw [pow_add]; field_simp [hfn.ne']
  have hu_le : (∑ n ∈ s, (((trigFreq n : ℝ) ^ 2)⁻¹) ^ 2) ≤ 2 / (K : ℝ) := by
    suffices htel : ∀ M : ℕ, (∑ n ∈ Finset.Ico (2 * K + 1) (2 * (K + M) + 1),
        (((trigFreq n : ℝ) ^ 2)⁻¹) ^ 2) ≤ 2 * ((K : ℝ)⁻¹ - ((K + M : ℕ) : ℝ)⁻¹) by
      have hp : 0 ≤ ((K + L : ℕ) : ℝ)⁻¹ := by positivity
      linarith [htel L, show 2 * (K : ℝ)⁻¹ = 2 / (K : ℝ) by ring]
    intro M; induction M with
    | zero => simp
    | succ M ihM =>
      have hs_eq : Finset.Ico (2 * K + 1) (2 * (K + (M + 1)) + 1) =
          insert (2 * (K + M) + 2) (insert (2 * (K + M) + 1)
            (Finset.Ico (2 * K + 1) (2 * (K + M) + 1))) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hs_eq, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
        trigFreq_two_mul_add_two, trigFreq_two_mul_add_one]
      let a : ℝ := ((K + M : ℕ) : ℝ)
      have ha : 1 ≤ a := Nat.one_le_cast.mpr (by omega)
      rw [show ((K + M + 1 : ℕ) : ℝ) = a + 1 by simp [a],
        show ((K + (M + 1) : ℕ) : ℝ) = a + 1 by simp [a, add_assoc]]
      have hstep : (((a + 1) ^ 2)⁻¹) ^ 2 ≤ a⁻¹ - (a + 1)⁻¹ := by
        rw [inv_pow, show a⁻¹ - (a + 1)⁻¹ = (a * (a + 1))⁻¹ by
          have : a ≠ 0 := by linarith
          have : a + 1 ≠ 0 := by linarith
          field_simp; ring]
        exact inv_anti₀ (by positivity) (by nlinarith)
      linarith
  have hv_le : (∑ n ∈ s, ((trigFreq n : ℝ) ^ (k + 2) * |trigCoeff f n|) ^ 2) ≤
      periodicHmSq 5 f := by
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
      (hf.2.2.sum_le_tsum s fun n _ ↦ mul_nonneg (periodicSobolevWeight_nonneg 5 n) (sq_nonneg _))
    rw [Finset.mem_Ico] at hn
    have hf1 : 1 ≤ (trigFreq n : ℝ) := Nat.one_le_cast.mpr (by rw [trigFreq_apply]; omega)
    have hp : (trigFreq n : ℝ) ^ (2 * (k + 2)) ≤ 1 + (trigFreq n : ℝ) ^ (2 * 5) := by
      linarith [pow_le_pow_right₀ hf1 (by omega : 2 * (k + 2) ≤ 2 * 5)]
    rw [mul_pow, sq_abs, ← pow_mul, mul_comm (k + 2) 2, periodicSobolevWeight_apply]
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  have hcs := hrew ▸ Finset.sum_mul_sq_le_sq_mul_sq s (fun n ↦ ((trigFreq n : ℝ) ^ 2)⁻¹)
    (fun n ↦ (trigFreq n : ℝ) ^ (k + 2) * |trigCoeff f n|)
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact Real.sqrt_le_sqrt
    (hcs.trans (mul_le_mul hu_le hv_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)))

private lemma exists_cutoff_sqrt_lt {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (m : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ m < 2 * K + 1 ∧ Real.sqrt ((2 / (K : ℝ)) * B) < η := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * B) / (η ^ 2) + (m : ℝ) + 1)
  have h0 : 0 ≤ (2 * B) / (η ^ 2) := by positivity
  have hK1 : 1 ≤ K := by exact_mod_cast (by linarith : (1 : ℝ) < (K : ℝ)).le
  have hmK : m < K := by exact_mod_cast (by linarith : (m : ℝ) < (K : ℝ))
  refine ⟨K, hK1, by omega, (Real.sqrt_sq hη.le) ▸ Real.sqrt_lt_sqrt (by positivity) ?_⟩
  have h1 := (div_lt_iff₀ (sq_pos_of_pos hη)).mp (by linarith : (2 * B) / (η ^ 2) < (K : ℝ))
  rw [div_mul_eq_mul_div, div_lt_iff₀ (Nat.cast_pos.mpr hK1)]; linarith

private lemma summable_freq_pow_mul_abs_trigCoeff {f : ℝ → ℝ} (hf : IsPeriodicSobolev 5 f)
    {k : ℕ} (hk : k ≤ 3) : Summable (fun n : ℕ ↦ (trigFreq n : ℝ) ^ k * |trigCoeff f n|) := by
  refine summable_of_sum_range_le (c := (∑ n ∈ Finset.range 3, (trigFreq n : ℝ) ^ k *
      |trigCoeff f n|) + Real.sqrt ((2 / (1 : ℝ)) * periodicHmSq 5 f)) (fun _ ↦ by positivity)
    fun M ↦ ?_
  have hsub : (∑ n ∈ Finset.range M, (trigFreq n : ℝ) ^ k * |trigCoeff f n|) ≤
      ∑ n ∈ Finset.range (2 * (1 + M) + 1), (trigFreq n : ℝ) ^ k * |trigCoeff f n| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ by positivity
  have hsp : Finset.range (2 * (1 + M) + 1) = Finset.range 3 ∪ Finset.Ico 3 (2 * (1 + M) + 1) := by
    ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)] at hsub
  have hhi := sum_Ico_high_modes_le hf hk le_rfl M
  rw [show 2 * 1 + 1 = 3 by omega, Nat.cast_one] at hhi
  exact hsub.trans (add_le_add_right hhi _)

private lemma abs_tsum_tail_le {f : ℝ → ℝ} (hf : IsPeriodicSobolev 5 f)
    {k N : ℕ} (hk : k ≤ 3) (hN : 1 ≤ N) (x : ℝ) :
    |(∑' n : ℕ, trigCoeff f n * iteratedDeriv k (trigMode n) x) -
      ∑ m ∈ Finset.range (2 * N + 1), trigCoeff f m * iteratedDeriv k (trigMode m) x| ≤
      Real.sqrt ((2 / (N : ℝ)) * periodicHmSq 5 f) := by
  have hsx : Summable (fun m : ℕ ↦ trigCoeff f m * iteratedDeriv k (trigMode m) x) :=
    .of_norm_bounded (summable_freq_pow_mul_abs_trigCoeff hf hk) fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_iteratedDeriv_trigMode_le k m x) (abs_nonneg _)
  have hsub : Tendsto (fun L : ℕ ↦ 2 * (N + L) + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ _ ↦ by omega⟩
  refine le_of_tendsto ((hsx.hasSum.tendsto_sum_nat.comp hsub).sub_const _).abs
    (Eventually.of_forall fun L ↦ ?_)
  change |∑ m ∈ Finset.range (2 * (N + L) + 1), trigCoeff f m * iteratedDeriv k (trigMode m) x -
    ∑ m ∈ Finset.range (2 * N + 1), trigCoeff f m * iteratedDeriv k (trigMode m) x| ≤ _
  have hsp : Finset.range (2 * (N + L) + 1) =
      Finset.range (2 * N + 1) ∪ Finset.Ico (2 * N + 1) (2 * (N + L) + 1) := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ ↦ ?_).trans
    (sum_Ico_high_modes_le hf hk hN L))
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_iteratedDeriv_trigMode_le k m x) (abs_nonneg _)

private lemma eq_tsum_trigMode_of_isPeriodicSobolev_five {f : ℝ → ℝ} (hf : IsPeriodicSobolev 5 f) :
    ContDiff ℝ 3 f ∧ ∀ k ≤ 3, ∀ x : ℝ,
      iteratedDeriv k f x = ∑' n : ℕ, trigCoeff f n * iteratedDeriv k (trigMode n) x := by
  let g : ℝ → ℝ := fun x ↦ ∑' n : ℕ, trigCoeff f n * trigMode n x
  let v : ℕ → ℕ → ℝ := fun k n ↦ (trigFreq n : ℝ) ^ k * |trigCoeff f n|
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ (3 : ℕ) → Summable (v k) := fun k hk ↦
    summable_freq_pow_mul_abs_trigCoeff hf (WithTop.coe_le_coe.mp hk)
  have hterm_reg : ∀ n : ℕ, ContDiff ℝ (3 : ℕ∞) (fun x ↦ trigCoeff f n * trigMode n x) :=
    fun n ↦ contDiff_const.mul ((contDiff_trigMode n).of_le le_top)
  have hterm_bound : ∀ (k n : ℕ) (x : ℝ), (k : ℕ∞) ≤ (3 : ℕ) →
      ‖iteratedFDeriv ℝ k (fun y ↦ trigCoeff f n * trigMode n y) x‖ ≤ v k n := fun k n x _ ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field, Real.norm_eq_abs,
      abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_iteratedDeriv_trigMode_le k n x) (abs_nonneg _)
  have hg_reg : ContDiff ℝ 3 g := contDiff_tsum hterm_reg hv_sum hterm_bound
  have hg_deriv : ∀ k ≤ 3, ∀ x : ℝ,
      iteratedDeriv k g x = ∑' n : ℕ, trigCoeff f n * iteratedDeriv k (trigMode n) x := by
    intro k hk x
    let L : (ℝ [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.toContinuousLinearEquiv
    have hs_fd : Summable (fun n : ℕ ↦
        iteratedFDeriv ℝ k (fun y ↦ trigCoeff f n * trigMode n y) x) :=
      .of_norm_bounded (hv_sum k (WithTop.coe_le_coe.mpr hk))
        fun n ↦ hterm_bound k n x (WithTop.coe_le_coe.mpr hk)
    have heq : L (iteratedFDeriv ℝ k g x) =
        ∑' n : ℕ, L (iteratedFDeriv ℝ k (fun y ↦ trigCoeff f n * trigMode n y) x) :=
      (congr_arg L (iteratedFDeriv_tsum_apply hterm_reg hv_sum hterm_bound
        (WithTop.coe_le_coe.mpr hk) x)).trans (hs_fd.hasSum.mapL L).tsum_eq.symm
    exact (congr_fun iteratedDeriv_eq_equiv_comp x).trans (heq.trans (tsum_congr fun n ↦ by
      change iteratedDeriv k (fun y ↦ trigCoeff f n * trigMode n y) x = _
      rw [iteratedDeriv_const_mul_field]))
  have hcoeff_eq : ∀ m : ℕ, trigCoeff (f - g) m = 0 := fun m ↦ by
    rw [trigCoeff_sub hf.1.continuousOn hg_reg.continuous.continuousOn m]; by_contra hne
    set ε := |trigCoeff f m - trigCoeff g m|
    have hε : 0 < ε := abs_pos.mpr hne
    obtain ⟨K, hK1, hmK, hsqrt⟩ := exists_cutoff_sqrt_lt (periodicHmSq_nonneg 5 f)
      (div_pos hε (by linarith [Real.two_pi_pos] : 0 < 4 * Real.pi)) m
    have hproj_m : trigCoeff (trigProj K f) m = trigCoeff f m := by
      rw [trigCoeff_trigProj, ite_eq_left_iff.mpr fun h ↦ absurd hmK h]
    have hle := abs_trigCoeff_sub_le (contDiff_trigProj K f).continuous.continuousOn
      hg_reg.continuous.continuousOn (fun x _ ↦ by
        rw [abs_sub_comm]
        simpa only [g, trigProj_apply, iteratedDeriv_zero] using
          abs_tsum_tail_le hf (Nat.zero_le 3) hK1 x) m
    rw [hproj_m] at hle
    have hlt : (2 * Real.pi) * Real.sqrt ((2 / (K : ℝ)) * periodicHmSq 5 f) < ε / 2 :=
      (mul_lt_mul_of_pos_left hsqrt Real.two_pi_pos).trans_eq
        (by have := Real.pi_pos.ne'; field_simp; ring)
    change ε ≤ _ at hle; linarith
  have hl2_zero : (∫ x in (0 : ℝ)..(2 * Real.pi), (f x - g x) ^ 2) = 0 := by
    have hp := (hasSum_sq_trigCoeff (hf.1.sub hg_reg.continuous)).tsum_eq.symm
    simp only [Pi.sub_apply] at hp; rw [hp]; simp_rw [hcoeff_eq]; simp
  have hcsq : Continuous (fun z ↦ (f z - g z) ^ 2) := (hf.1.sub hg_reg.continuous).pow 2
  have hfg_on : EqOn (fun z ↦ (f z - g z) ^ 2) 0 (Icc 0 (2 * Real.pi)) :=
    Measure.eqOn_Icc_of_ae_eq (μ := volume) Real.two_pi_pos.ne
      (by simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using
        (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae Real.two_pi_pos.le
          (ae_of_all _ fun z ↦ sq_nonneg _) (hcsq.intervalIntegrable _ _)).mp hl2_zero)
      hcsq.continuousOn continuousOn_const
  have hfg_eq : f = g := by
    ext x
    have hper : Function.Periodic (fun z ↦ f z - g z) (2 * Real.pi) := fun z ↦ by
      have hg_per_z : g (z + 2 * Real.pi) = g z :=
        tsum_congr fun n ↦ by simp only [periodic_trigMode n z]
      change f (z + 2 * Real.pi) - g (z + 2 * Real.pi) = f z - g z
      rw [hf.2.1 z, hg_per_z]
    obtain ⟨y, hy1, hy2⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos x
    have hsq0 := hfg_on (Ico_subset_Icc_self hy1)
    rw [Pi.zero_apply, sq_eq_zero_iff] at hsq0
    exact sub_eq_zero.mp (hy2.trans hsq0)
  exact ⟨hfg_eq ▸ hg_reg, fun k hk x ↦ hfg_eq ▸ hg_deriv k hk x⟩

/-- Periodic Sobolev embedding `H^5(𝕋¹) ↪ C³(ℝ)` on `2π`-periodic functions. -/
theorem contDiff_three_of_isPeriodicSobolev_five {f : ℝ → ℝ} (hf : IsPeriodicSobolev 5 f) :
    ContDiff ℝ 3 f := (eq_tsum_trigMode_of_isPeriodicSobolev_five hf).1

private lemma iteratedDeriv_trigProj_eq_sum (k N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (trigProj N f) x =
      ∑ m ∈ Finset.range (2 * N + 1), trigCoeff f m * iteratedDeriv k (trigMode m) x := by
  rw [trigProj_def]
  exact (iteratedDeriv_fun_sum (I := Finset.range (2 * N + 1)) (𝕜 := ℝ) (x := x) (n := k)
    (f := fun m y ↦ trigCoeff f m * trigMode m y) fun m _ ↦
      (contDiff_const.mul ((contDiff_trigMode m).of_le le_top)).contDiffAt).trans
    (Finset.sum_congr rfl fun m _ ↦ iteratedDeriv_const_mul_field _ _)

private lemma abs_iteratedDeriv_trigProj_sub_le {f : ℝ → ℝ} (hf : IsPeriodicSobolev 5 f)
    {k N : ℕ} (hk : k ≤ 3) (hN : 1 ≤ N) (x : ℝ) :
    |iteratedDeriv k (trigProj N f) x - iteratedDeriv k f x| ≤
      Real.sqrt ((2 / (N : ℝ)) * periodicHmSq 5 f) := by
  rw [iteratedDeriv_trigProj_eq_sum, (eq_tsum_trigMode_of_isPeriodicSobolev_five hf).2 k hk x,
    abs_sub_comm]
  exact abs_tsum_tail_le hf hk hN x

/-- Uniform spatial convergence up to 3rd derivatives of `trigProj N f` to `f` for `f ∈ H^5`. -/
theorem uniform_iteratedDeriv_trigProj_of_isPeriodicSobolev_five {f : ℝ → ℝ}
    (hf : IsPeriodicSobolev 5 f) {k : ℕ} (hk : k ≤ 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : ℝ, |iteratedDeriv k (trigProj N f) x - iteratedDeriv k f x| < ε := by
  obtain ⟨N₀, hN1, -, hrt⟩ := exists_cutoff_sqrt_lt (periodicHmSq_nonneg 5 f) hε 0
  refine ⟨N₀, fun N hN x ↦ (abs_iteratedDeriv_trigProj_sub_le hf hk (hN1.trans hN) x).trans_lt ?_⟩
  exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two
    (Nat.cast_pos.mpr hN1) (Nat.cast_le.mpr hN)) (periodicHmSq_nonneg 5 f))).trans_lt hrt

/-- Supremum-norm convergence to `0` of `iteratedDeriv k (trigProj N f) - iteratedDeriv k f`
for `k ≤ 3` and `f ∈ H^5`. -/
theorem tendsto_sSup_abs_iteratedDeriv_trigProj_sub {f : ℝ → ℝ}
    (hf : IsPeriodicSobolev 5 f) {k : ℕ} (hk : k ≤ 3) :
    Tendsto (fun N : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |iteratedDeriv k (trigProj N f) x - iteratedDeriv k f x|)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := uniform_iteratedDeriv_trigProj_of_isPeriodicSobolev_five hf hk (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hle : sSup (Set.range fun x : ℝ ↦
      |iteratedDeriv k (trigProj N f) x - iteratedDeriv k f x|) ≤ ε / 2 :=
    csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ (hN₀ N hN x).le
  have hge : 0 ≤ sSup (Set.range fun x : ℝ ↦
      |iteratedDeriv k (trigProj N f) x - iteratedDeriv k f x|) :=
    (abs_nonneg _).trans (le_csSup ⟨ε / 2, fun _ ⟨x, hx⟩ ↦ hx ▸ (hN₀ N hN x).le⟩ ⟨0, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hge]; linarith

/-! ### 6. Uniform `C³` Limit Extraction for `H^5`-Bounded `L²`-Cauchy Sequences -/

private lemma isPeriodicSobolev_sub {m : ℕ} {f g : ℝ → ℝ}
    (hf : IsPeriodicSobolev m f) (hg : IsPeriodicSobolev m g) :
    IsPeriodicSobolev m (f - g) ∧
      periodicHmSq m (f - g) ≤ 2 * periodicHmSq m f + 2 * periodicHmSq m g := by
  have hdom (n : ℕ) : periodicSobolevWeight m n * trigCoeff (f - g) n ^ 2 ≤
      2 * (periodicSobolevWeight m n * trigCoeff f n ^ 2) +
        2 * (periodicSobolevWeight m n * trigCoeff g n ^ 2) := by
    rw [trigCoeff_sub hf.1.continuousOn hg.1.continuousOn n]
    nlinarith [sq_nonneg (trigCoeff f n + trigCoeff g n), periodicSobolevWeight_nonneg m n]
  have hrhs := (hf.2.2.mul_left 2).add (hg.2.2.mul_left 2)
  have hsum := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (periodicSobolevWeight_nonneg m n) (sq_nonneg _)) hdom hrhs
  refine ⟨⟨hf.1.sub hg.1, fun x ↦ by simp [hf.2.1 x, hg.2.1 x], hsum⟩, ?_⟩
  simpa only [periodicHmSq_apply, (hf.2.2.mul_left 2).tsum_add (hg.2.2.mul_left 2), tsum_mul_left]
    using hsum.tsum_le_tsum hdom hrhs

private lemma abs_iteratedDeriv_sub_le_of_sob_five {f g : ℝ → ℝ}
    (hf : IsPeriodicSobolev 5 f) (hg : IsPeriodicSobolev 5 g)
    {M : ℝ} (hfM : periodicHmSq 5 f ≤ M) (hgM : periodicHmSq 5 g ≤ M)
    {k K : ℕ} (hk : k ≤ 3) (hK : 1 ≤ K) (x : ℝ) :
    |iteratedDeriv k f x - iteratedDeriv k g x| ≤
      ((2 * K + 1 : ℕ) : ℝ) * ((K : ℝ) ^ k) *
        Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), (f y - g y) ^ 2) +
      Real.sqrt ((2 / (K : ℝ)) * (4 * M)) := by
  have hsub := isPeriodicSobolev_sub hf hg
  have h1 := (contDiff_three_of_isPeriodicSobolev_five hf).of_le
    (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ (3 : ℕ) from WithTop.coe_le_coe.mpr hk))
  have h2 := (contDiff_three_of_isPeriodicSobolev_five hg).of_le
    (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ (3 : ℕ) from WithTop.coe_le_coe.mpr hk))
  rw [← iteratedDeriv_sub h1.contDiffAt h2.contDiffAt]
  set h := f - g
  have hlow : |iteratedDeriv k (trigProj K h) x| ≤ ((2 * K + 1 : ℕ) : ℝ) * ((K : ℝ) ^ k) *
      Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), (f y - g y) ^ 2) := by
    rw [iteratedDeriv_trigProj_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ (K : ℝ) ^ k * Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), h y ^ 2))
      fun m hm ↦ ?_).trans ?_)
    · rw [Finset.mem_range] at hm; rw [abs_mul, mul_comm]
      have hm1 := (abs_iteratedDeriv_trigMode_le k m x).trans
        (pow_le_pow_left₀ (by positivity)
          (Nat.cast_le.mpr (by rw [trigFreq_apply]; omega) : (trigFreq m : ℝ) ≤ K) k)
      have hc1 : |trigCoeff h m| ≤ Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), h y ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
        exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_range.mpr hm)).trans ((integral_sq_trigProj K h).symm.trans_le
          (integral_sq_trigProj_le K hsub.1.1))
      exact mul_le_mul hm1 hc1 (abs_nonneg _) (by positivity)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]; exact le_rfl
  have htri := abs_add_le (iteratedDeriv k (trigProj K h) x)
    (iteratedDeriv k h x - iteratedDeriv k (trigProj K h) x)
  rw [add_sub_cancel, abs_sub_comm] at htri
  have hhi : Real.sqrt ((2 / (K : ℝ)) * periodicHmSq 5 h) ≤
      Real.sqrt ((2 / (K : ℝ)) * (4 * M)) := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (by linarith [hsub.2]) (by positivity))
  have hle_proj := abs_iteratedDeriv_trigProj_sub_le hsub.1 hk hK x
  change |iteratedDeriv k h x| ≤ _; linarith

private lemma exists_l2_eps_of_hm5 {M : ℝ} (hM : 0 ≤ M) {k : ℕ} (hk : k ≤ 3) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ {f g : ℝ → ℝ}, IsPeriodicSobolev 5 f → IsPeriodicSobolev 5 g →
      periodicHmSq 5 f ≤ M → periodicHmSq 5 g ≤ M →
      (∫ y in (0 : ℝ)..(2 * Real.pi), (f y - g y) ^ 2) < δ ^ 2 →
      ∀ x : ℝ, |iteratedDeriv k f x - iteratedDeriv k g x| < ε := by
  obtain ⟨K, hK1, -, htail⟩ := exists_cutoff_sqrt_lt (by positivity : 0 ≤ 4 * M) (half_pos hε) 0
  set Ck : ℝ := ((2 * K + 1 : ℕ) : ℝ) * ((K : ℝ) ^ k)
  have hCk : 0 < Ck := by have : 0 < (K : ℝ) := Nat.cast_pos.mpr hK1; positivity
  refine ⟨ε / (2 * Ck), by positivity, fun {f g} hf hg hfM hgM hl2 x ↦ ?_⟩
  have hinterp := abs_iteratedDeriv_sub_le_of_sob_five hf hg hfM hgM hk hK1 x
  have hrt : Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), (f y - g y) ^ 2) < ε / (2 * Ck) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (2 * Ck))]
    exact Real.sqrt_lt_sqrt
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _) hl2
  have hl : Ck * Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), (f y - g y) ^ 2) < ε / 2 :=
    (mul_lt_mul_of_pos_left hrt hCk).trans_eq (by field_simp [hCk.ne'])
  linarith

private lemma continuousOn_trigCoeff {a b : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ)) (m : ℕ) :
    ContinuousOn (fun t ↦ trigCoeff (g t) m) (Icc a b) := by
  have hp : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hg.mono (prod_mono Subset.rfl (subset_univ _))
  have hu := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hp)
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  have hden : 0 < 2 * Real.pi + 1 := by linarith [Real.two_pi_pos]
  obtain ⟨δ, hδ_pos, hδ⟩ := hu (ε / (2 * Real.pi + 1)) (div_pos hε hden)
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq]
  refine (abs_trigCoeff_sub_le
    (hp.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩)
    (hp.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht₀, hx⟩)
    (fun x hx ↦ (Real.dist_eq _ _ ▸ hδ (t, x) ⟨ht, hx⟩ (t₀, x) ⟨ht₀, hx⟩
      (by simpa [Prod.dist_eq] using hdist)).le) m).trans_lt ?_
  exact (mul_lt_mul_of_pos_right (by linarith) (div_pos hε hden)).trans_eq
    (mul_div_cancel₀ ε hden.ne')

/-- Compact `C³` limit theorem for `2π`-periodic `H^5`-bounded, uniformly `L²`-Cauchy
sequences on `[a, b] × ℝ`. -/
theorem exists_limit_isPeriodicSobolev_five_of_galerkin_cauchy {a b M : ℝ}
    {u : ℕ → ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hu_per : ∀ N, ∀ t ∈ Icc a b, Function.Periodic (u N t) (2 * Real.pi))
    (hu_reg : ∀ N, ∀ t ∈ Icc a b, ContDiff ℝ 5 (u N t))
    (hu_cont : ∀ N, ContinuousOn (Function.uncurry (u N)) (Icc a b ×ˢ univ))
    (hu_bound : ∀ N, ∀ t ∈ Icc a b, periodicHmSq 5 (u N t) ≤ M)
    (hu_cauchy : ∀ ε > 0, ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀, ∀ t ∈ Icc a b,
      (∫ x in (0 : ℝ)..(2 * Real.pi), (u m t x - u n t x) ^ 2) < ε) :
    ∃ uLim : ℝ → ℝ → ℝ,
      (∀ t ∈ Icc a b,
        IsPeriodicSobolev 5 (uLim t) ∧ periodicHmSq 5 (uLim t) ≤ M ∧ ContDiff ℝ 3 (uLim t)) ∧
      (∀ k ≤ 3, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (uLim p.1) p.2)
          (Icc a b ×ˢ univ) ∧
        ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc a b, ∀ x : ℝ,
          |iteratedDeriv k (u N t) x - iteratedDeriv k (uLim t) x| < ε) := by
  have hM : 0 ≤ M := (periodicHmSq_nonneg 5 (u 0 a)).trans (hu_bound 0 a ⟨le_rfl, hab⟩)
  have hu_sob : ∀ N, ∀ t ∈ Icc a b, IsPeriodicSobolev 5 (u N t) :=
    fun N t ht ↦ isPeriodicSobolev_of_contDiff 5 (hu_per N t ht) (hu_reg N t ht)
  have hunif_cauchy : ∀ k ≤ 3, ∀ ε > 0, ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀, ∀ t ∈ Icc a b, ∀ x : ℝ,
      |iteratedDeriv k (u m t) x - iteratedDeriv k (u n t) x| < ε := fun k hk ε hε ↦ by
    obtain ⟨δ, hδ, hδ_imp⟩ := exists_l2_eps_of_hm5 hM hk hε
    obtain ⟨N₀, hN₀⟩ := hu_cauchy (δ ^ 2) (sq_pos_of_pos hδ)
    exact ⟨N₀, fun m hm n hn t ht x ↦ hδ_imp (hu_sob m t ht) (hu_sob n t ht)
      (hu_bound m t ht) (hu_bound n t ht) (hN₀ m hm n hn t ht) x⟩
  let uLim : ℝ → ℝ → ℝ := fun t x ↦ limUnder atTop (fun N : ℕ ↦ u N t x)
  have hpt : ∀ t ∈ Icc a b, ∀ x : ℝ, Tendsto (fun N : ℕ ↦ u N t x) atTop (nhds (uLim t x)) :=
    fun t ht x ↦ (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := hunif_cauchy 0 (Nat.zero_le 3) ε hε
      exact ⟨N₀, fun m hm n hn ↦ by
        simpa [Real.dist_eq] using hN₀ m hm n hn t ht x⟩).tendsto_limUnder
  have hunif0 : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ∈ Icc a b, ∀ x : ℝ,
      |u N t x - uLim t x| < ε := fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := hunif_cauchy 0 (Nat.zero_le 3) (ε / 2) (half_pos hε)
    simp only [iteratedDeriv_zero] at hN₀
    refine ⟨N₀, fun N hN t ht x ↦ lt_of_le_of_lt (le_of_tendsto
      (((tendsto_const_nhds (x := u N t x)).sub (hpt t ht x)).abs)
      (eventually_atTop.mpr ⟨N₀, fun n hn ↦ (hN₀ N hN n hn t ht x).le⟩)) (half_lt_self hε)⟩
  have huLim_cont : ContinuousOn (Function.uncurry uLim) (Icc a b ×ˢ univ) :=
    TendstoUniformlyOn.continuousOn (F := fun N ↦ Function.uncurry (u N))
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := hunif0 ε hε
        exact eventually_atTop.mpr ⟨N₀, fun N hN p hp ↦ by
          simpa [Function.uncurry, Real.dist_eq, abs_sub_comm] using hN₀ N hN p.1 hp.1 p.2⟩)
      (Frequently.of_forall hu_cont)
  have huLim_sob : ∀ t ∈ Icc a b,
      IsPeriodicSobolev 5 (uLim t) ∧ periodicHmSq 5 (uLim t) ≤ M ∧ ContDiff ℝ 3 (uLim t) := by
    intro t ht
    have htc : Continuous (uLim t) :=
      huLim_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
    have htp : Function.Periodic (uLim t) (2 * Real.pi) := fun x ↦ tendsto_nhds_unique
      (by simpa [hu_per _ t ht x] using hpt t ht (x + 2 * Real.pi)) (hpt t ht x)
    have hct (n : ℕ) : Tendsto (fun N ↦ trigCoeff (u N t) n) atTop (nhds (trigCoeff (uLim t) n)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        have hden : 0 < 2 * Real.pi + 1 := by linarith [Real.two_pi_pos]
        obtain ⟨N₀, hN₀⟩ := hunif0 (ε / (2 * Real.pi + 1)) (div_pos hε hden)
        refine ⟨N₀, fun N hN ↦ ?_⟩
        rw [Real.dist_eq]
        exact (abs_trigCoeff_sub_le (hu_reg N t ht).continuous.continuousOn htc.continuousOn
          (fun x _ ↦ (hN₀ N hN t ht x).le) n).trans_lt
          ((mul_lt_mul_of_pos_right (by linarith) (div_pos hε hden)).trans_eq
            (mul_div_cancel₀ ε hden.ne'))
    have hr (R : ℕ) :
        (∑ n ∈ Finset.range R, periodicSobolevWeight 5 n * trigCoeff (uLim t) n ^ 2) ≤ M :=
      le_of_tendsto (tendsto_finsetSum (Finset.range R) fun n _ ↦
          ((hct n).pow 2).const_mul (periodicSobolevWeight 5 n))
        (Eventually.of_forall fun N ↦ ((hu_sob N t ht).2.2.sum_le_tsum (Finset.range R)
          fun n _ ↦ mul_nonneg (periodicSobolevWeight_nonneg 5 n) (sq_nonneg _)).trans
          (hu_bound N t ht))
    have hsum := summable_of_sum_range_le
      (fun n ↦ mul_nonneg (periodicSobolevWeight_nonneg 5 n) (sq_nonneg _)) hr
    exact ⟨⟨htc, htp, hsum⟩, hsum.tsum_le_of_sum_range_le hr,
      contDiff_three_of_isPeriodicSobolev_five ⟨htc, htp, hsum⟩⟩
  refine ⟨uLim, huLim_sob, fun k hk ↦ ⟨?_, ?_⟩⟩
  · have htu : TendstoUniformlyOn
        (fun K (p : ℝ × ℝ) ↦ iteratedDeriv k (trigProj K (uLim p.1)) p.2)
        (fun p : ℝ × ℝ ↦ iteratedDeriv k (uLim p.1) p.2) atTop (Icc a b ×ˢ univ) :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
        obtain ⟨K₀, hK1, -, hrt⟩ := exists_cutoff_sqrt_lt hM hε 0
        refine eventually_atTop.mpr ⟨K₀, fun K hK p hp ↦ ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        exact (abs_iteratedDeriv_trigProj_sub_le (huLim_sob p.1 hp.1).1 hk (hK1.trans hK)
          p.2).trans_lt ((Real.sqrt_le_sqrt (mul_le_mul (div_le_div_of_nonneg_left zero_le_two
            (Nat.cast_pos.mpr hK1) (Nat.cast_le.mpr hK)) (huLim_sob p.1 hp.1).2.1
            (periodicHmSq_nonneg 5 _) (by positivity))).trans_lt hrt)
    refine htu.continuousOn (Frequently.of_forall fun K ↦ ?_)
    rw [show (fun p : ℝ × ℝ ↦ iteratedDeriv k (trigProj K (uLim p.1)) p.2) =
        fun p ↦ ∑ m ∈ Finset.range (2 * K + 1),
          trigCoeff (uLim p.1) m * iteratedDeriv k (trigMode m) p.2 by
        ext p; exact iteratedDeriv_trigProj_eq_sum k K (uLim p.1) p.2]
    exact continuousOn_finsetSum (Finset.range (2 * K + 1)) fun m _ ↦
      ((continuousOn_trigCoeff huLim_cont m).comp continuous_fst.continuousOn
        fun _ (hp : _ ∈ Icc a b ×ˢ univ) ↦ hp.1).mul
        ((((contDiff_trigMode m).of_le le_top).continuous_iteratedDeriv' k).comp
          continuous_snd).continuousOn
  · intro ε hε
    obtain ⟨δ, hδ, hδ_imp⟩ := exists_l2_eps_of_hm5 hM hk hε
    set η : ℝ := δ / (2 * Real.sqrt (2 * Real.pi))
    have hrt_2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
    obtain ⟨N₀, hN₀⟩ := hunif0 η (by positivity)
    refine ⟨N₀, fun N hN t ht x ↦ hδ_imp (hu_sob N t ht) (huLim_sob t ht).1
      (hu_bound N t ht) (huLim_sob t ht).2.1 ?_ x⟩
    have hm := intervalIntegral.integral_mono_on Real.two_pi_pos.le (μ := volume)
      (f := fun y ↦ (u N t y - uLim t y) ^ 2) (g := fun _ ↦ η ^ 2)
      ((((hu_reg N t ht).continuous.sub (huLim_sob t ht).1.1).pow 2).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun y _ ↦ by
        have := abs_lt.mp (hN₀ N hN t ht y); nlinarith
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    have heq : 2 * Real.pi * η ^ 2 = δ ^ 2 / 4 := by
      simp only [η, div_pow, mul_pow, Real.sq_sqrt Real.two_pi_pos.le]
      field_simp [Real.two_pi_pos.ne']; ring
    linarith [sq_pos_of_pos hδ]

end Papers.arxiv_2405_03431
