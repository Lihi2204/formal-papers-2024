module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shantanu Singh, Nikolaos Bekiaris-Liberis,
   "Numerical and Lyapunov-Based Investigation of the Effect of Stenosis on Blood Transport
   Stability Using a Control-Theoretic PDE Model of Cardiovascular Flow", arXiv:2408.01058,
   https://arxiv.org/abs/2408.01058v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Weighted Quadratic Lyapunov Functional and $2 \times 2$ Loewner Dissipation Theory

This module develops under standard Lean axioms the spatial $L^2([0, L]; \mathbb{R}^2)$ norm, the
exponentially weighted diagonal Lyapunov weight matrix
$\mathcal{P}(x) = \mathrm{diag}(p_1 e^{-\mu x}, p_2 e^{\mu x})$, the quadratic Lyapunov functional
$\mathcal{V}$, and the $2 \times 2$ symmetric minimum-eigenvalue and Loewner dominance theory for
the interior dissipation matrix $R(x, t)$ in Section IV of Singh and Bekiaris-Liberis
(`arXiv:2408.01058v1`).

## Main declarations

- `Papers.arxiv_2408_01058.spatialL2Norm`,
  `Papers.arxiv_2408_01058.spatialL2Norm_sq_eq_integral`,
  `Papers.arxiv_2408_01058.spatialL2Norm_eq_zero_iff_eq_zero_on`: spatial
  $L^2([0, L]; \mathbb{R}^2)$ norm via `MeasureTheory.eLpNorm` on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2408_01058.lyapunovWeightMatrix`,
  `Papers.arxiv_2408_01058.lyapunovWeightDerivMatrix`,
  `Papers.arxiv_2408_01058.lyapunovMinWeight`, `Papers.arxiv_2408_01058.lyapunovMaxWeight`,
  `Papers.arxiv_2408_01058.lyapunovFunctional`,
  `Papers.arxiv_2408_01058.lyapunovMinWeight_mul_spatialL2Norm_sq_le`,
  `Papers.arxiv_2408_01058.lyapunovFunctional_le_lyapunovMaxWeight_mul_spatialL2Norm_sq`:
  weight matrix $\mathcal{P}(x) = \mathrm{diag}(p_1 e^{-\mu x}, p_2 e^{\mu x})$, spectral extrema
  $m, M$, quadratic Lyapunov functional $\mathcal{V}$, and squared $L^2$ norm equivalence bounds.
- `Papers.arxiv_2408_01058.dissipationMatrix`, `Papers.arxiv_2408_01058.symmMinEig2`,
  `Papers.arxiv_2408_01058.symmMaxEig2`,
  `Papers.arxiv_2408_01058.posSemidef_sub_smul_one_iff_le_symmMinEig2`,
  `Papers.arxiv_2408_01058.posSemidef_sub_div_smul_lyapunovWeightMatrix`,
  `Papers.arxiv_2408_01058.forall_posSemidef_sub_smul_lyapunovWeightMatrix_iff`:
  dissipation matrix $R(x, t)$, $2 \times 2$ minimum eigenvalue, and Loewner dominance theory.

## Source correspondence

Corresponds to `BloodFlow_Lyapunov_Numerical_Analysis.tex`
(`arXiv:2408.01058v1`):
- Section IV-A, Proposition IV.1, eqs. (27)–(29), (32):
  `lyapunovWeightMatrix`, `lyapunovFunctional`, `dissipationMatrix`,
  `lyapunovMinWeight_mul_spatialL2Norm_sq_le`,
  `lyapunovFunctional_le_lyapunovMaxWeight_mul_spatialL2Norm_sq`.
- Section IV-B, eq. (38): `symmMinEig2`,
  `posSemidef_sub_smul_one_iff_le_symmMinEig2`, `posSemidef_sub_smul_one_of_div_le_div`,
  `posSemidef_sub_div_smul_lyapunovWeightMatrix`,
  `forall_posSemidef_sub_smul_lyapunovWeightMatrix_iff`.

## Formalization Notes

- Section IV-A, eq. (29) omits the exponent $2$ on $\|z\|_{L^2}$ (cf. eqs.
  (33), (37)); refuted by scaling in `not_forall_unsquared_lyapunovFunctional_bounds_of_pos`,
  `exists_lt_lyapunovMinWeight_mul_spatialL2Norm`, and
  `exists_lyapunovMaxWeight_mul_spatialL2Norm_lt`.
- Section IV-B, eq. (38) writes $R \ge \delta \mathcal{P}(x)$ from
  $\lambda_{\min}(R) / M \ge \delta / M$; in fact this yields $R \ge \delta I$ and
  $R \ge (\delta / M) \mathcal{P}(x)$ (`posSemidef_sub_div_smul_lyapunovWeightMatrix`), while
  $R \ge \delta \mathcal{P}(x)$ requires $\lambda_{\min}(R) \ge \delta M$
  (`forall_posSemidef_sub_smul_lyapunovWeightMatrix_iff`,
  `exists_not_posSemidef_sub_smul_lyapunovWeightMatrix_of_one_lt`).
-/

public section

namespace Papers.arxiv_2408_01058

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

/-! ### 1. Spatial $L^2([0, L]; \mathbb{R}^2)$ Norm -/

/-- Spatial $L^2([0, L]; \mathbb{R}^2)$ norm via `MeasureTheory.eLpNorm` on $[0, L]$. -/
noncomputable def spatialL2Norm (L : ℝ) (e₁ e₂ : ℝ → ℝ) : ℝ :=
  (MeasureTheory.eLpNorm (fun x ↦ (!₂[e₁ x, e₂ x] : EuclideanSpace ℝ (Fin 2))) 2
    (MeasureTheory.volume.restrict (Set.Icc 0 L))).toReal

/-- Definitional unfolding of `spatialL2Norm`. -/
theorem spatialL2Norm_def (L : ℝ) (e₁ e₂ : ℝ → ℝ) :
    spatialL2Norm L e₁ e₂ =
      (MeasureTheory.eLpNorm (fun x ↦ (!₂[e₁ x, e₂ x] : EuclideanSpace ℝ (Fin 2))) 2
        (MeasureTheory.volume.restrict (Set.Icc 0 L))).toReal := by rfl

/-- The spatial $L^2$ norm is nonnegative. -/
theorem spatialL2Norm_nonneg (L : ℝ) (e₁ e₂ : ℝ → ℝ) : 0 ≤ spatialL2Norm L e₁ e₂ :=
  ENNReal.toReal_nonneg

/-- The spatial $L^2$ norm of the zero pair is zero. -/
@[simp, grind =] theorem spatialL2Norm_zero (L : ℝ) :
    spatialL2Norm L (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  have hzero : (fun _ : ℝ ↦ (!₂[(0 : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) = 0 := by
    ext x i; fin_cases i <;> simp
  simp [spatialL2Norm, hzero]

/-- Positive homogeneity of `spatialL2Norm` under scalar multiplication. -/
theorem spatialL2Norm_const_mul (L c : ℝ) (e₁ e₂ : ℝ → ℝ) :
    spatialL2Norm L (fun x ↦ c * e₁ x) (fun x ↦ c * e₂ x) = |c| * spatialL2Norm L e₁ e₂ := by
  have hsmul : (fun x ↦ (!₂[c * e₁ x, c * e₂ x] : EuclideanSpace ℝ (Fin 2))) =
      c • (fun x ↦ (!₂[e₁ x, e₂ x] : EuclideanSpace ℝ (Fin 2))) := by ext x i; fin_cases i <;> simp
  rw [spatialL2Norm, spatialL2Norm, MeasureTheory.toReal_eLpNorm, MeasureTheory.toReal_eLpNorm,
    hsmul, MeasureTheory.lpNorm_const_smul]; simp

private lemma continuousOn_vec2 {s : Set ℝ} {e₁ e₂ : ℝ → ℝ}
    (he₁ : ContinuousOn e₁ s) (he₂ : ContinuousOn e₂ s) :
    ContinuousOn (fun x ↦ (!₂[e₁ x, e₂ x] : EuclideanSpace ℝ (Fin 2))) s :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ by fin_cases i <;> simpa)

/-- Interval-integral representation of the squared spatial $L^2$ norm for continuous functions. -/
theorem spatialL2Norm_sq_eq_integral {L : ℝ} {e₁ e₂ : ℝ → ℝ} (hL : 0 ≤ L)
    (he₁ : ContinuousOn e₁ (Set.Icc 0 L)) (he₂ : ContinuousOn e₂ (Set.Icc 0 L)) :
    spatialL2Norm L e₁ e₂ ^ 2 = ∫ x in (0 : ℝ)..L, (e₁ x ^ 2 + e₂ x ^ 2) := by
  set f : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[e₁ x, e₂ x]
  have hf_meas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Icc 0 L)) :=
    (continuousOn_vec2 he₁ he₂).aestronglyMeasurable measurableSet_Icc
  rw [spatialL2Norm, MeasureTheory.toReal_eLpNorm,
    MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf_meas]
  have hnorm : ∀ x, ‖f x‖ ^ (2 : ℝ≥0∞).toReal = e₁ x ^ 2 + e₂ x ^ 2 := fun x ↦ by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [f]
  simp_rw [hnorm, ENNReal.toReal_ofNat]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
    ← Real.rpow_two, ← Real.rpow_mul (intervalIntegral.integral_nonneg hL fun _ _ ↦ by positivity)]
  norm_num

/-- For $0 < L$ and continuous $e_1, e_2$ on $[0, L]$, `spatialL2Norm L e₁ e₂ = 0` iff both
components vanish identically on $[0, L]$. -/
theorem spatialL2Norm_eq_zero_iff_eq_zero_on {L : ℝ} {e₁ e₂ : ℝ → ℝ} (hL : 0 < L)
    (he₁ : ContinuousOn e₁ (Set.Icc 0 L)) (he₂ : ContinuousOn e₂ (Set.Icc 0 L)) :
    spatialL2Norm L e₁ e₂ = 0 ↔ ∀ x ∈ Set.Icc 0 L, e₁ x = 0 ∧ e₂ x = 0 := by
  constructor
  · intro hzero x₀ hx₀
    have hint_zero : ∫ x in (0 : ℝ)..L, (e₁ x ^ 2 + e₂ x ^ 2) = 0 := by
      rw [← spatialL2Norm_sq_eq_integral hL.le he₁ he₂, hzero, sq, zero_mul]
    set g : ℝ → ℝ := fun x ↦ e₁ x ^ 2 + e₂ x ^ 2
    have hg_cont : ContinuousOn g (Set.Icc 0 L) := (he₁.pow 2).add (he₂.pow 2)
    by_contra hne
    have hg_pos : 0 < g x₀ := (not_and_or.mp hne).elim
      (fun h1 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _))
      (fun h2 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2))
    rcases Metric.continuousWithinAt_iff.mp (hg_cont x₀ hx₀) (g x₀ / 2) (half_pos hg_pos) with
      ⟨δ, hδ, hball⟩
    set u : ℝ := max 0 (x₀ - δ / 2); set v : ℝ := min L (x₀ + δ / 2)
    have hu0 : 0 ≤ u := le_max_left _ _; have hvL : v ≤ L := min_le_left _ _
    have huv : u < v :=
      max_lt (lt_min hL (by linarith [hx₀.1])) (lt_min (by linarith [hx₀.2]) (by linarith))
    have hu_mem : u ∈ Set.Icc 0 L := ⟨hu0, huv.le.trans hvL⟩
    have hv_mem : v ∈ Set.Icc 0 L := ⟨hu0.trans huv.le, hvL⟩
    have hg_lower : ∀ x ∈ Set.Icc u v, g x₀ / 2 ≤ g x := fun x hx ↦ by
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [(le_max_right 0 (x₀ - δ / 2)).trans hx.1,
          hx.2.trans (min_le_right L (x₀ + δ / 2))]
      have hlt := hball ⟨hu0.trans hx.1, hx.2.trans hvL⟩ hdist
      rw [Real.dist_eq, abs_lt] at hlt; linarith
    have hint1 : 0 ≤ ∫ x in (0 : ℝ)..u, g x :=
      intervalIntegral.integral_nonneg hu0 fun _ _ ↦ by positivity
    have hint3 : 0 ≤ ∫ x in v..L, g x :=
      intervalIntegral.integral_nonneg hvL fun _ _ ↦ by positivity
    have hint2 : (v - u) * g x₀ / 2 ≤ ∫ x in u..v, g x := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on huv.le (intervalIntegrable_const (μ := volume))
          ((hg_cont.mono (Icc_subset_Icc hu0 hvL)).intervalIntegrable_of_Icc huv.le) hg_lower
    have h_uv := intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.mono (uIcc_subset_Icc ⟨le_rfl, hL.le⟩ hu_mem)).intervalIntegrable (μ := volume))
      ((hg_cont.mono (uIcc_subset_Icc hu_mem hv_mem)).intervalIntegrable (μ := volume))
    have h_vL := intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.mono (uIcc_subset_Icc ⟨le_rfl, hL.le⟩ hv_mem)).intervalIntegrable (μ := volume))
      ((hg_cont.mono (uIcc_subset_Icc hv_mem ⟨hL.le, le_rfl⟩)).intervalIntegrable (μ := volume))
    linarith [div_pos (mul_pos (sub_pos.mpr huv) hg_pos) two_pos]
  · intro hzero_on
    have hcongr : ∫ x in (0 : ℝ)..L, (e₁ x ^ 2 + e₂ x ^ 2) = ∫ _ in (0 : ℝ)..L, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rcases hzero_on x (uIcc_of_le hL.le ▸ hx) with ⟨h1, h2⟩; simp [h1, h2]
    exact sq_eq_zero_iff.mp (by
      rw [spatialL2Norm_sq_eq_integral hL.le he₁ he₂, hcongr, intervalIntegral.integral_zero])

/-! ### 2. Exponential Weight Matrix, Eigenvalue Extrema, and Quadratic Lyapunov Functional -/

/-- Exponentially weighted diagonal matrix $\mathcal{P}(x) = \mathrm{diag}(p_1 e^{-\mu x},
p_2 e^{\mu x})$. -/
noncomputable def lyapunovWeightMatrix (p₁ p₂ μ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![p₁ * Real.exp (-μ * x), p₂ * Real.exp (μ * x)]

/-- Definitional unfolding of `lyapunovWeightMatrix`. -/
theorem lyapunovWeightMatrix_def (p₁ p₂ μ x : ℝ) :
    lyapunovWeightMatrix p₁ p₂ μ x =
      Matrix.diagonal ![p₁ * Real.exp (-μ * x), p₂ * Real.exp (μ * x)] := by rfl

@[simp, grind =] theorem lyapunovWeightMatrix_apply_zero_zero (p₁ p₂ μ x : ℝ) :
    lyapunovWeightMatrix p₁ p₂ μ x 0 0 = p₁ * Real.exp (-μ * x) := by rfl
@[simp, grind =] theorem lyapunovWeightMatrix_apply_zero_one (p₁ p₂ μ x : ℝ) :
    lyapunovWeightMatrix p₁ p₂ μ x 0 1 = 0 := by rfl
@[simp, grind =] theorem lyapunovWeightMatrix_apply_one_zero (p₁ p₂ μ x : ℝ) :
    lyapunovWeightMatrix p₁ p₂ μ x 1 0 = 0 := by rfl
@[simp, grind =] theorem lyapunovWeightMatrix_apply_one_one (p₁ p₂ μ x : ℝ) :
    lyapunovWeightMatrix p₁ p₂ μ x 1 1 = p₂ * Real.exp (μ * x) := by rfl

/-- The weight matrix $\mathcal{P}(x)$ is symmetric. -/
theorem isSymm_lyapunovWeightMatrix (p₁ p₂ μ x : ℝ) :
    (lyapunovWeightMatrix p₁ p₂ μ x).IsSymm := Matrix.isSymm_diagonal _

/-- For $p_1 > 0$ and $p_2 > 0$, the weight matrix $\mathcal{P}(x)$ is positive definite. -/
theorem posDef_lyapunovWeightMatrix {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (μ x : ℝ) :
    (lyapunovWeightMatrix p₁ p₂ μ x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_lyapunovWeightMatrix p₁ p₂ μ x)) fun w hw ↦ ?_
  have hw_or : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra h; push Not at h; exact hw (by ext i; fin_cases i <;> simp [h])
  have hdot : star w ⬝ᵥ (lyapunovWeightMatrix p₁ p₂ μ x *ᵥ w) =
      p₁ * Real.exp (-μ * x) * w 0 ^ 2 + p₂ * Real.exp (μ * x) * w 1 ^ 2 := by
    simp [lyapunovWeightMatrix, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]; ring
  rw [hdot]
  exact hw_or.elim
    (fun h0 ↦ add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sq_pos_of_ne_zero h0))
      (by positivity))
    (fun h1 ↦ add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (by positivity) (sq_pos_of_ne_zero h1)))

/-- Spatial derivative $\frac{\mathrm{d}\mathcal{P}}{\mathrm{d}x}(x) =
\mathrm{diag}(-\mu p_1 e^{-\mu x}, \mu p_2 e^{\mu x})$ of the weight matrix. -/
noncomputable def lyapunovWeightDerivMatrix (p₁ p₂ μ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-μ * p₁ * Real.exp (-μ * x), μ * p₂ * Real.exp (μ * x)]

/-- Definitional unfolding of `lyapunovWeightDerivMatrix`. -/
theorem lyapunovWeightDerivMatrix_def (p₁ p₂ μ x : ℝ) :
    lyapunovWeightDerivMatrix p₁ p₂ μ x =
      Matrix.diagonal ![-μ * p₁ * Real.exp (-μ * x), μ * p₂ * Real.exp (μ * x)] := by rfl

@[simp, grind =] theorem lyapunovWeightDerivMatrix_apply_zero_zero (p₁ p₂ μ x : ℝ) :
    lyapunovWeightDerivMatrix p₁ p₂ μ x 0 0 = -μ * p₁ * Real.exp (-μ * x) := by rfl
@[simp, grind =] theorem lyapunovWeightDerivMatrix_apply_zero_one (p₁ p₂ μ x : ℝ) :
    lyapunovWeightDerivMatrix p₁ p₂ μ x 0 1 = 0 := by rfl
@[simp, grind =] theorem lyapunovWeightDerivMatrix_apply_one_zero (p₁ p₂ μ x : ℝ) :
    lyapunovWeightDerivMatrix p₁ p₂ μ x 1 0 = 0 := by rfl
@[simp, grind =] theorem lyapunovWeightDerivMatrix_apply_one_one (p₁ p₂ μ x : ℝ) :
    lyapunovWeightDerivMatrix p₁ p₂ μ x 1 1 = μ * p₂ * Real.exp (μ * x) := by rfl

/-- Entrywise spatial derivative of `lyapunovWeightMatrix`. -/
theorem hasDerivAt_lyapunovWeightMatrix_apply (p₁ p₂ μ x : ℝ) (i j : Fin 2) :
    HasDerivAt (fun y ↦ lyapunovWeightMatrix p₁ p₂ μ y i j)
      (lyapunovWeightDerivMatrix p₁ p₂ μ x i j) x := by
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun y ↦ p₁ * Real.exp (-μ * y)) (-μ * p₁ * Real.exp (-μ * x)) x
    exact (((hasDerivAt_id' x).const_mul (-μ)).exp.const_mul p₁).congr_deriv (by ring)
  · exact hasDerivAt_const x (0 : ℝ)
  · exact hasDerivAt_const x (0 : ℝ)
  · change HasDerivAt (fun y ↦ p₂ * Real.exp (μ * y)) (μ * p₂ * Real.exp (μ * x)) x
    exact (((hasDerivAt_id' x).const_mul μ).exp.const_mul p₂).congr_deriv (by ring)

/-- Minimum eigenvalue bound $m = \min(\min(p_1, p_1 e^{-\mu L}), \min(p_2, p_2 e^{\mu L}))$. -/
noncomputable def lyapunovMinWeight (L p₁ p₂ μ : ℝ) : ℝ :=
  min (min p₁ (p₁ * Real.exp (-μ * L))) (min p₂ (p₂ * Real.exp (μ * L)))

/-- Definitional unfolding of `lyapunovMinWeight`. -/
theorem lyapunovMinWeight_def (L p₁ p₂ μ : ℝ) :
    lyapunovMinWeight L p₁ p₂ μ =
      min (min p₁ (p₁ * Real.exp (-μ * L))) (min p₂ (p₂ * Real.exp (μ * L))) := by rfl

/-- Maximum eigenvalue bound $M = \max(\max(p_1, p_1 e^{-\mu L}), \max(p_2, p_2 e^{\mu L}))$. -/
noncomputable def lyapunovMaxWeight (L p₁ p₂ μ : ℝ) : ℝ :=
  max (max p₁ (p₁ * Real.exp (-μ * L))) (max p₂ (p₂ * Real.exp (μ * L)))

/-- Definitional unfolding of `lyapunovMaxWeight`. -/
theorem lyapunovMaxWeight_def (L p₁ p₂ μ : ℝ) :
    lyapunovMaxWeight L p₁ p₂ μ =
      max (max p₁ (p₁ * Real.exp (-μ * L))) (max p₂ (p₂ * Real.exp (μ * L))) := by rfl

/-- Positivity of `lyapunovMinWeight` for $p_1 > 0, p_2 > 0$. -/
theorem lyapunovMinWeight_pos {p₁ p₂ : ℝ} (L μ : ℝ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    0 < lyapunovMinWeight L p₁ p₂ μ := by unfold lyapunovMinWeight; positivity

/-- Positivity of `lyapunovMaxWeight` for $p_1 > 0$. -/
theorem lyapunovMaxWeight_pos {p₁ : ℝ} (L p₂ μ : ℝ) (hp₁ : 0 < p₁) :
    0 < lyapunovMaxWeight L p₁ p₂ μ :=
  lt_of_lt_of_le hp₁ ((le_max_left _ _).trans (le_max_left _ _))

/-- `lyapunovMinWeight` is bounded above by `lyapunovMaxWeight`. -/
theorem lyapunovMinWeight_le_lyapunovMaxWeight (L p₁ p₂ μ : ℝ) :
    lyapunovMinWeight L p₁ p₂ μ ≤ lyapunovMaxWeight L p₁ p₂ μ :=
  ((min_le_left _ _).trans (min_le_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- For $0 \le L, 0 < p_1, 0 < p_2, 0 \le \mu$, $m = \min(p_1 e^{-\mu L}, p_2)$. -/
theorem lyapunovMinWeight_eq_of_nonneg {L p₁ p₂ μ : ℝ} (hL : 0 ≤ L) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (hμ : 0 ≤ μ) :
    lyapunovMinWeight L p₁ p₂ μ = min (p₁ * Real.exp (-μ * L)) p₂ := by
  rw [lyapunovMinWeight]
  congr 1
  · exact min_eq_right (by nlinarith [Real.exp_le_one_iff.mpr (by nlinarith : -μ * L ≤ 0)])
  · exact min_eq_left (by nlinarith [Real.one_le_exp (by positivity : 0 ≤ μ * L)])

/-- For $0 \le L, 0 < p_1, 0 < p_2, 0 \le \mu$, $M = \max(p_1, p_2 e^{\mu L})$. -/
theorem lyapunovMaxWeight_eq_of_nonneg {L p₁ p₂ μ : ℝ} (hL : 0 ≤ L) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (hμ : 0 ≤ μ) :
    lyapunovMaxWeight L p₁ p₂ μ = max p₁ (p₂ * Real.exp (μ * L)) := by
  rw [lyapunovMaxWeight]
  congr 1
  · exact max_eq_left (by nlinarith [Real.exp_le_one_iff.mpr (by nlinarith : -μ * L ≤ 0)])
  · exact max_eq_right (by nlinarith [Real.one_le_exp (by positivity : 0 ≤ μ * L)])

private lemma mul_exp_bounds_on_Icc {L p c x : ℝ} (hp : 0 ≤ p) (hx : x ∈ Set.Icc 0 L) :
    min p (p * Real.exp (c * L)) ≤ p * Real.exp (c * x) ∧
      p * Real.exp (c * x) ≤ max p (p * Real.exp (c * L)) := by
  rcases le_total 0 c with hc | hc
  · have h0 := Real.one_le_exp (mul_nonneg hc hx.1)
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hc)
    exact ⟨(min_le_left _ _).trans (by nlinarith),
      (by nlinarith : p * Real.exp (c * x) ≤ p * Real.exp (c * L)).trans (le_max_right _ _)⟩
  · have h0 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc hx.1)
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.2 hc)
    exact ⟨(min_le_right _ _).trans (by nlinarith),
      (by nlinarith : p * Real.exp (c * x) ≤ p).trans (le_max_left _ _)⟩

/-- Pointwise lower bound $m \le p_1 e^{-\mu x}$ on $[0, L]$. -/
theorem lyapunovMinWeight_le_first {L p₁ x : ℝ} (p₂ μ : ℝ) (hp₁ : 0 ≤ p₁) (hx : x ∈ Set.Icc 0 L) :
    lyapunovMinWeight L p₁ p₂ μ ≤ p₁ * Real.exp (-μ * x) :=
  (min_le_left _ _).trans (mul_exp_bounds_on_Icc hp₁ hx).1

/-- Pointwise lower bound $m \le p_2 e^{\mu x}$ on $[0, L]$. -/
theorem lyapunovMinWeight_le_second {L p₂ x : ℝ} (p₁ μ : ℝ) (hp₂ : 0 ≤ p₂) (hx : x ∈ Set.Icc 0 L) :
    lyapunovMinWeight L p₁ p₂ μ ≤ p₂ * Real.exp (μ * x) :=
  (min_le_right _ _).trans (mul_exp_bounds_on_Icc hp₂ hx).1

/-- Pointwise upper bound $p_1 e^{-\mu x} \le M$ on $[0, L]$. -/
theorem first_le_lyapunovMaxWeight {L p₁ x : ℝ} (p₂ μ : ℝ) (hp₁ : 0 ≤ p₁) (hx : x ∈ Set.Icc 0 L) :
    p₁ * Real.exp (-μ * x) ≤ lyapunovMaxWeight L p₁ p₂ μ :=
  (mul_exp_bounds_on_Icc hp₁ hx).2.trans (le_max_left _ _)

/-- Pointwise upper bound $p_2 e^{\mu x} \le M$ on $[0, L]$. -/
theorem second_le_lyapunovMaxWeight {L p₂ x : ℝ} (p₁ μ : ℝ) (hp₂ : 0 ≤ p₂) (hx : x ∈ Set.Icc 0 L) :
    p₂ * Real.exp (μ * x) ≤ lyapunovMaxWeight L p₁ p₂ μ :=
  (mul_exp_bounds_on_Icc hp₂ hx).2.trans (le_max_right _ _)

private lemma mem_eigenvalues_lyapunovWeightMatrix (L p₁ p₂ μ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    let S := {eig : ℝ | ∃ y ∈ Set.Icc 0 L, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      lyapunovWeightMatrix p₁ p₂ μ y *ᵥ v = eig • v}
    p₁ * Real.exp (-μ * x) ∈ S ∧ p₂ * Real.exp (μ * x) ∈ S :=
  ⟨⟨x, hx, ![1, 0], fun h ↦ one_ne_zero (congr_fun h 0),
      by ext i; fin_cases i <;> simp [lyapunovWeightMatrix, mulVec_diagonal]⟩,
   ⟨x, hx, ![0, 1], fun h ↦ one_ne_zero (congr_fun h 1),
      by ext i; fin_cases i <;> simp [lyapunovWeightMatrix, mulVec_diagonal]⟩⟩

private lemma eigenvalue_lyapunovWeightMatrix_eq_or {p₁ p₂ μ x eig : ℝ} {v : Fin 2 → ℝ}
    (hv_ne : v ≠ 0) (hv_eq : lyapunovWeightMatrix p₁ p₂ μ x *ᵥ v = eig • v) :
    eig = p₁ * Real.exp (-μ * x) ∨ eig = p₂ * Real.exp (μ * x) := by
  have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; exact hv_ne (by ext i; fin_cases i <;> simp [h])
  refine hv_or.imp (fun hv0 ↦ ?_) (fun hv1 ↦ ?_)
  · have h0 := congr_fun hv_eq 0
    simp only [lyapunovWeightMatrix, mulVec_diagonal, Matrix.cons_val_zero, Pi.smul_apply,
      smul_eq_mul] at h0
    exact mul_right_cancel₀ hv0 h0.symm
  · have h1 := congr_fun hv_eq 1
    simp only [lyapunovWeightMatrix, mulVec_diagonal, Matrix.cons_val_one, Pi.smul_apply,
      smul_eq_mul] at h1
    exact mul_right_cancel₀ hv1 h1.symm

/-- `lyapunovMinWeight` equals the infimum of all eigenvalues of $\mathcal{P}(x)$ on $[0, L]$. -/
theorem sInf_eigenvalues_lyapunovWeightMatrix {L p₁ p₂ μ : ℝ} (hL : 0 ≤ L) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) :
    sInf {eig : ℝ | ∃ x ∈ Set.Icc 0 L, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      lyapunovWeightMatrix p₁ p₂ μ x *ᵥ v = eig • v} = lyapunovMinWeight L p₁ p₂ μ := by
  set S := {eig : ℝ | ∃ x ∈ Set.Icc 0 L, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
    lyapunovWeightMatrix p₁ p₂ μ x *ᵥ v = eig • v}
  have hm0 := mem_eigenvalues_lyapunovWeightMatrix L p₁ p₂ μ (⟨le_rfl, hL⟩ : (0 : ℝ) ∈ Set.Icc 0 L)
  have hmL := mem_eigenvalues_lyapunovWeightMatrix L p₁ p₂ μ (⟨hL, le_rfl⟩ : L ∈ Set.Icc 0 L)
  have hlow : ∀ eig ∈ S, lyapunovMinWeight L p₁ p₂ μ ≤ eig := by
    rintro eig ⟨x, hx, v, hv_ne, hv_eq⟩
    exact (eigenvalue_lyapunovWeightMatrix_eq_or hv_ne hv_eq).elim
      (· ▸ lyapunovMinWeight_le_first p₂ μ hp₁ hx) (· ▸ lyapunovMinWeight_le_second p₁ μ hp₂ hx)
  have hbdd : BddBelow S := ⟨lyapunovMinWeight L p₁ p₂ μ, hlow⟩
  exact le_antisymm
    (le_min (le_min (by simpa using csInf_le hbdd hm0.1) (csInf_le hbdd hmL.1))
      (le_min (by simpa using csInf_le hbdd hm0.2) (csInf_le hbdd hmL.2)))
    (le_csInf ⟨_, hm0.1⟩ hlow)

/-- `lyapunovMaxWeight` equals the supremum of all eigenvalues of $\mathcal{P}(x)$ on $[0, L]$. -/
theorem sSup_eigenvalues_lyapunovWeightMatrix {L p₁ p₂ μ : ℝ} (hL : 0 ≤ L) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) :
    sSup {eig : ℝ | ∃ x ∈ Set.Icc 0 L, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      lyapunovWeightMatrix p₁ p₂ μ x *ᵥ v = eig • v} = lyapunovMaxWeight L p₁ p₂ μ := by
  set S := {eig : ℝ | ∃ x ∈ Set.Icc 0 L, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
    lyapunovWeightMatrix p₁ p₂ μ x *ᵥ v = eig • v}
  have hm0 := mem_eigenvalues_lyapunovWeightMatrix L p₁ p₂ μ (⟨le_rfl, hL⟩ : (0 : ℝ) ∈ Set.Icc 0 L)
  have hmL := mem_eigenvalues_lyapunovWeightMatrix L p₁ p₂ μ (⟨hL, le_rfl⟩ : L ∈ Set.Icc 0 L)
  have hhigh : ∀ eig ∈ S, eig ≤ lyapunovMaxWeight L p₁ p₂ μ := by
    rintro eig ⟨x, hx, v, hv_ne, hv_eq⟩
    exact (eigenvalue_lyapunovWeightMatrix_eq_or hv_ne hv_eq).elim
      (· ▸ first_le_lyapunovMaxWeight p₂ μ hp₁ hx) (· ▸ second_le_lyapunovMaxWeight p₁ μ hp₂ hx)
  have hbdd : BddAbove S := ⟨lyapunovMaxWeight L p₁ p₂ μ, hhigh⟩
  exact le_antisymm (csSup_le ⟨_, hm0.1⟩ hhigh)
    (max_le (max_le (by simpa using le_csSup hbdd hm0.1) (le_csSup hbdd hmL.1))
      (max_le (by simpa using le_csSup hbdd hm0.2) (le_csSup hbdd hmL.2)))

/-- Exponentially weighted quadratic Lyapunov functional
$\mathcal{V}(e_1, e_2) = \int_0^L (p_1 e^{-\mu x} e_1(x)^2 + p_2 e^{\mu x} e_2(x)^2)\,\mathrm{d}x$.
-/
noncomputable def lyapunovFunctional (L p₁ p₂ μ : ℝ) (e₁ e₂ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (p₁ * Real.exp (-μ * x) * e₁ x ^ 2 + p₂ * Real.exp (μ * x) * e₂ x ^ 2)

/-- Definitional unfolding of `lyapunovFunctional`. -/
theorem lyapunovFunctional_def (L p₁ p₂ μ : ℝ) (e₁ e₂ : ℝ → ℝ) :
    lyapunovFunctional L p₁ p₂ μ e₁ e₂ =
      ∫ x in (0 : ℝ)..L,
        (p₁ * Real.exp (-μ * x) * e₁ x ^ 2 + p₂ * Real.exp (μ * x) * e₂ x ^ 2) := by rfl

/-- The quadratic Lyapunov functional vanishes on the zero pair. -/
@[simp, grind =] theorem lyapunovFunctional_zero (L p₁ p₂ μ : ℝ) :
    lyapunovFunctional L p₁ p₂ μ (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by simp [lyapunovFunctional]

/-- Representation of `lyapunovFunctional` as $\int_0^L z(x)^\top \mathcal{P}(x) z(x)\,\mathrm{d}x$.
-/
theorem lyapunovFunctional_eq_quadForm_integral (L p₁ p₂ μ : ℝ) (e₁ e₂ : ℝ → ℝ) :
    lyapunovFunctional L p₁ p₂ μ e₁ e₂ =
      ∫ x in (0 : ℝ)..L, ![e₁ x, e₂ x] ⬝ᵥ (lyapunovWeightMatrix p₁ p₂ μ x *ᵥ ![e₁ x, e₂ x]) := by
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp [lyapunovWeightMatrix, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]; ring

/-- Quadratic homogeneity $\mathcal{V}(c e_1, c e_2) = c^2 \mathcal{V}(e_1, e_2)$. -/
theorem lyapunovFunctional_const_mul (L p₁ p₂ μ c : ℝ) (e₁ e₂ : ℝ → ℝ) :
    lyapunovFunctional L p₁ p₂ μ (fun x ↦ c * e₁ x) (fun x ↦ c * e₂ x) =
      c ^ 2 * lyapunovFunctional L p₁ p₂ μ e₁ e₂ := by
  unfold lyapunovFunctional; rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Nonnegativity of `lyapunovFunctional` for $0 \le L, 0 \le p_1, 0 \le p_2$. -/
theorem lyapunovFunctional_nonneg {L p₁ p₂ μ : ℝ} (hL : 0 ≤ L) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (e₁ e₂ : ℝ → ℝ) : 0 ≤ lyapunovFunctional L p₁ p₂ μ e₁ e₂ :=
  intervalIntegral.integral_nonneg hL fun _ _ ↦ by positivity

private lemma intervalIntegrable_lyapunovIntegrand {L : ℝ} (p₁ p₂ μ : ℝ) {e₁ e₂ : ℝ → ℝ}
    (hL : 0 ≤ L) (he₁ : ContinuousOn e₁ (Set.Icc 0 L)) (he₂ : ContinuousOn e₂ (Set.Icc 0 L)) :
    IntervalIntegrable
      (fun x ↦ p₁ * Real.exp (-μ * x) * e₁ x ^ 2 + p₂ * Real.exp (μ * x) * e₂ x ^ 2)
      volume 0 L :=
  (by fun_prop : ContinuousOn _ (Set.Icc 0 L)).intervalIntegrable_of_Icc hL

/-- Lower equivalence bound $m \|z\|_{L^2}^2 \le \mathcal{V}(z)$. -/
theorem lyapunovMinWeight_mul_spatialL2Norm_sq_le {L p₁ p₂ μ : ℝ} {e₁ e₂ : ℝ → ℝ}
    (hL : 0 ≤ L) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (he₁ : ContinuousOn e₁ (Set.Icc 0 L)) (he₂ : ContinuousOn e₂ (Set.Icc 0 L)) :
    lyapunovMinWeight L p₁ p₂ μ * spatialL2Norm L e₁ e₂ ^ 2 ≤
      lyapunovFunctional L p₁ p₂ μ e₁ e₂ := by
  rw [spatialL2Norm_sq_eq_integral hL he₁ he₂, ← intervalIntegral.integral_const_mul,
    lyapunovFunctional]
  refine intervalIntegral.integral_mono_on hL
    ((continuousOn_const.mul ((he₁.pow 2).add (he₂.pow 2))).intervalIntegrable_of_Icc hL)
    (intervalIntegrable_lyapunovIntegrand p₁ p₂ μ hL he₁ he₂) fun x hx ↦ ?_
  nlinarith [lyapunovMinWeight_le_first p₂ μ hp₁.le hx, lyapunovMinWeight_le_second p₁ μ hp₂.le hx,
    sq_nonneg (e₁ x), sq_nonneg (e₂ x)]

/-- Upper equivalence bound $\mathcal{V}(z) \le M \|z\|_{L^2}^2$. -/
theorem lyapunovFunctional_le_lyapunovMaxWeight_mul_spatialL2Norm_sq {L p₁ p₂ μ : ℝ}
    {e₁ e₂ : ℝ → ℝ} (hL : 0 ≤ L) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (he₁ : ContinuousOn e₁ (Set.Icc 0 L)) (he₂ : ContinuousOn e₂ (Set.Icc 0 L)) :
    lyapunovFunctional L p₁ p₂ μ e₁ e₂ ≤
      lyapunovMaxWeight L p₁ p₂ μ * spatialL2Norm L e₁ e₂ ^ 2 := by
  rw [spatialL2Norm_sq_eq_integral hL he₁ he₂, ← intervalIntegral.integral_const_mul,
    lyapunovFunctional]
  refine intervalIntegral.integral_mono_on hL
    (intervalIntegrable_lyapunovIntegrand p₁ p₂ μ hL he₁ he₂)
    ((continuousOn_const.mul ((he₁.pow 2).add (he₂.pow 2))).intervalIntegrable_of_Icc hL)
    fun x hx ↦ ?_
  nlinarith [first_le_lyapunovMaxWeight p₂ μ hp₁.le hx, second_le_lyapunovMaxWeight p₁ μ hp₂.le hx,
    sq_nonneg (e₁ x), sq_nonneg (e₂ x)]

/-- Scaling refutation of the unsquared bounds $m \|z\|_{L^2} \le \mathcal{V}(z) \le M \|z\|_{L^2}$
as $c \to 0^+$ and $c \to +\infty$. -/
theorem not_forall_unsquared_lyapunovFunctional_bounds_of_pos {L p₁ p₂ μ : ℝ} {e₁ e₂ : ℝ → ℝ}
    (hL : 0 ≤ L) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (he₁ : ContinuousOn e₁ (Set.Icc 0 L)) (he₂ : ContinuousOn e₂ (Set.Icc 0 L))
    (hN : 0 < spatialL2Norm L e₁ e₂) :
    (∃ c > 0, lyapunovFunctional L p₁ p₂ μ (fun x ↦ c * e₁ x) (fun x ↦ c * e₂ x) <
        lyapunovMinWeight L p₁ p₂ μ *
          spatialL2Norm L (fun x ↦ c * e₁ x) (fun x ↦ c * e₂ x)) ∧
      (∃ c > 0, lyapunovMaxWeight L p₁ p₂ μ *
          spatialL2Norm L (fun x ↦ c * e₁ x) (fun x ↦ c * e₂ x) <
        lyapunovFunctional L p₁ p₂ μ (fun x ↦ c * e₁ x) (fun x ↦ c * e₂ x)) := by
  set m := lyapunovMinWeight L p₁ p₂ μ; set M := lyapunovMaxWeight L p₁ p₂ μ
  set N := spatialL2Norm L e₁ e₂; set V := lyapunovFunctional L p₁ p₂ μ e₁ e₂
  have hm : 0 < m := lyapunovMinWeight_pos L μ hp₁ hp₂
  have hM : 0 < M := lyapunovMaxWeight_pos L p₂ μ hp₁
  have hV : 0 < V := lt_of_lt_of_le (by positivity)
    (lyapunovMinWeight_mul_spatialL2Norm_sq_le hL hp₁ hp₂ he₁ he₂)
  constructor
  · set c := m * N / (2 * V); have hc : 0 < c := by positivity
    refine ⟨c, hc, ?_⟩
    rw [lyapunovFunctional_const_mul, spatialL2Norm_const_mul, abs_of_pos hc]
    have hcV : c * V = m * N / 2 := by dsimp [c]; field_simp
    calc c ^ 2 * V = c * (m * N / 2) := by rw [sq, mul_assoc, hcV]
      _ < m * (c * N) := by nlinarith [mul_pos hm hN]
  · set c := 2 * M * N / V; have hc : 0 < c := by positivity
    refine ⟨c, hc, ?_⟩
    rw [lyapunovFunctional_const_mul, spatialL2Norm_const_mul, abs_of_pos hc]
    have hcV : c * V = 2 * M * N := by dsimp [c]; field_simp
    calc M * (c * N) < c * (2 * M * N) := by nlinarith [mul_pos hM hN]
      _ = c ^ 2 * V := by rw [← hcV, sq, mul_assoc]

private lemma spatialL2Norm_const_one_pos {L : ℝ} (hL : 0 < L) :
    0 < spatialL2Norm L (fun _ ↦ 1) (fun _ ↦ 0) := by
  have hsq : spatialL2Norm L (fun _ ↦ 1) (fun _ ↦ 0) ^ 2 = L := by
    rw [spatialL2Norm_sq_eq_integral hL.le continuousOn_const continuousOn_const]; simp
  refine lt_of_le_of_ne (spatialL2Norm_nonneg L _ _) fun hz ↦ ?_
  rw [← hz] at hsq; linarith

/-- Small-amplitude counterexample on $[0, L]$ ($0 < L$) refuting $m \|z\|_{L^2} \le \mathcal{V}$.
-/
theorem exists_lt_lyapunovMinWeight_mul_spatialL2Norm {L p₁ p₂ μ : ℝ}
    (hL : 0 < L) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    ∃ c > 0, lyapunovFunctional L p₁ p₂ μ (fun _ ↦ c) (fun _ ↦ 0) <
      lyapunovMinWeight L p₁ p₂ μ * spatialL2Norm L (fun _ ↦ c) (fun _ ↦ 0) := by
  obtain ⟨c, hc, hlt⟩ := (not_forall_unsquared_lyapunovFunctional_bounds_of_pos hL.le hp₁ hp₂
    continuousOn_const continuousOn_const (spatialL2Norm_const_one_pos hL)).1
  exact ⟨c, hc, by simpa using hlt⟩

/-- Large-amplitude counterexample on $[0, L]$ ($0 < L$) refuting $\mathcal{V} \le M \|z\|_{L^2}$.
-/
theorem exists_lyapunovMaxWeight_mul_spatialL2Norm_lt {L p₁ p₂ μ : ℝ}
    (hL : 0 < L) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    ∃ c > 0, lyapunovMaxWeight L p₁ p₂ μ * spatialL2Norm L (fun _ ↦ c) (fun _ ↦ 0) <
      lyapunovFunctional L p₁ p₂ μ (fun _ ↦ c) (fun _ ↦ 0) := by
  obtain ⟨c, hc, hlt⟩ := (not_forall_unsquared_lyapunovFunctional_bounds_of_pos hL.le hp₁ hp₂
    continuousOn_const continuousOn_const (spatialL2Norm_const_one_pos hL)).2
  exact ⟨c, hc, by simpa using hlt⟩

/-! ### 3. Dissipation Matrix $R(x, t)$ and $2 \times 2$ Symmetric Minimum Eigenvalue Theory -/

/-- Interior Lyapunov dissipation matrix
$R(x) = \mathcal{P}(x) \Gamma + \Gamma^\top \mathcal{P}(x) -
\frac{\mathrm{d}\mathcal{P}}{\mathrm{d}x}(x) \Lambda - \mathcal{P}(x) \Lambda_x$. -/
noncomputable def dissipationMatrix (p₁ p₂ μ : ℝ) (Λ₁ Λ₂ Λ₁x Λ₂x : ℝ)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  lyapunovWeightMatrix p₁ p₂ μ x * Γ + Γᵀ * lyapunovWeightMatrix p₁ p₂ μ x -
    lyapunovWeightDerivMatrix p₁ p₂ μ x * Matrix.diagonal ![Λ₁, Λ₂] -
    lyapunovWeightMatrix p₁ p₂ μ x * Matrix.diagonal ![Λ₁x, Λ₂x]

/-- Definitional unfolding of `dissipationMatrix`. -/
theorem dissipationMatrix_def (p₁ p₂ μ : ℝ) (Λ₁ Λ₂ Λ₁x Λ₂x : ℝ)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    dissipationMatrix p₁ p₂ μ Λ₁ Λ₂ Λ₁x Λ₂x Γ x =
      lyapunovWeightMatrix p₁ p₂ μ x * Γ + Γᵀ * lyapunovWeightMatrix p₁ p₂ μ x -
        lyapunovWeightDerivMatrix p₁ p₂ μ x * Matrix.diagonal ![Λ₁, Λ₂] -
        lyapunovWeightMatrix p₁ p₂ μ x * Matrix.diagonal ![Λ₁x, Λ₂x] := by rfl

@[simp, grind =] theorem dissipationMatrix_apply_zero_zero (p₁ p₂ μ Λ₁ Λ₂ Λ₁x Λ₂x : ℝ)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    dissipationMatrix p₁ p₂ μ Λ₁ Λ₂ Λ₁x Λ₂x Γ x 0 0 =
      p₁ * Real.exp (-μ * x) * (2 * Γ 0 0 + μ * Λ₁ - Λ₁x) := by
  simp [dissipationMatrix, lyapunovWeightMatrix, lyapunovWeightDerivMatrix, Matrix.mul_apply,
    Fin.sum_univ_two]; ring

@[simp, grind =] theorem dissipationMatrix_apply_zero_one (p₁ p₂ μ Λ₁ Λ₂ Λ₁x Λ₂x : ℝ)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    dissipationMatrix p₁ p₂ μ Λ₁ Λ₂ Λ₁x Λ₂x Γ x 0 1 =
      p₁ * Real.exp (-μ * x) * Γ 0 1 + p₂ * Real.exp (μ * x) * Γ 1 0 := by
  simp [dissipationMatrix, lyapunovWeightMatrix, lyapunovWeightDerivMatrix, Matrix.mul_apply,
    Fin.sum_univ_two]; ring

@[simp, grind =] theorem dissipationMatrix_apply_one_zero (p₁ p₂ μ Λ₁ Λ₂ Λ₁x Λ₂x : ℝ)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    dissipationMatrix p₁ p₂ μ Λ₁ Λ₂ Λ₁x Λ₂x Γ x 1 0 =
      p₁ * Real.exp (-μ * x) * Γ 0 1 + p₂ * Real.exp (μ * x) * Γ 1 0 := by
  simp [dissipationMatrix, lyapunovWeightMatrix, lyapunovWeightDerivMatrix, Matrix.mul_apply,
    Fin.sum_univ_two]; ring

@[simp, grind =] theorem dissipationMatrix_apply_one_one (p₁ p₂ μ Λ₁ Λ₂ Λ₁x Λ₂x : ℝ)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    dissipationMatrix p₁ p₂ μ Λ₁ Λ₂ Λ₁x Λ₂x Γ x 1 1 =
      p₂ * Real.exp (μ * x) * (2 * Γ 1 1 - μ * Λ₂ - Λ₂x) := by
  simp [dissipationMatrix, lyapunovWeightMatrix, lyapunovWeightDerivMatrix, Matrix.mul_apply,
    Fin.sum_univ_two]; ring

/-- Symmetry of `dissipationMatrix`. -/
theorem isSymm_dissipationMatrix (p₁ p₂ μ Λ₁ Λ₂ Λ₁x Λ₂x : ℝ)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    (dissipationMatrix p₁ p₂ μ Λ₁ Λ₂ Λ₁x Λ₂x Γ x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Minimum eigenvalue $\lambda_{\min}(R)$ of a symmetric $2 \times 2$ real matrix $R$. -/
noncomputable def symmMinEig2 (R : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((R 0 0 + R 1 1) - Real.sqrt ((R 0 0 - R 1 1) ^ 2 + 4 * R 0 1 ^ 2)) / 2

/-- Definitional unfolding of `symmMinEig2`. -/
theorem symmMinEig2_def (R : Matrix (Fin 2) (Fin 2) ℝ) :
    symmMinEig2 R = ((R 0 0 + R 1 1) - Real.sqrt ((R 0 0 - R 1 1) ^ 2 + 4 * R 0 1 ^ 2)) / 2 := by
  rfl

/-- Maximum eigenvalue $\lambda_{\max}(R)$ of a symmetric $2 \times 2$ real matrix $R$. -/
noncomputable def symmMaxEig2 (R : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((R 0 0 + R 1 1) + Real.sqrt ((R 0 0 - R 1 1) ^ 2 + 4 * R 0 1 ^ 2)) / 2

/-- Definitional unfolding of `symmMaxEig2`. -/
theorem symmMaxEig2_def (R : Matrix (Fin 2) (Fin 2) ℝ) :
    symmMaxEig2 R = ((R 0 0 + R 1 1) + Real.sqrt ((R 0 0 - R 1 1) ^ 2 + 4 * R 0 1 ^ 2)) / 2 := by
  rfl

/-- On $\mathrm{diag}(d_1, d_2)$, `symmMinEig2` equals $\min(d_1, d_2)$. -/
@[simp, grind =] theorem symmMinEig2_diagonal (d₁ d₂ : ℝ) :
    symmMinEig2 (Matrix.diagonal ![d₁, d₂]) = min d₁ d₂ := by
  simp only [symmMinEig2, diagonal_apply_eq, diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.sqrt ((d₁ - d₂) ^ 2 + 4 * 0 ^ 2) = |d₁ - d₂| by simp [Real.sqrt_sq_eq_abs]]
  rcases le_total d₁ d₂ with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring

/-- On $\mathrm{diag}(d_1, d_2)$, `symmMaxEig2` equals $\max(d_1, d_2)$. -/
@[simp, grind =] theorem symmMaxEig2_diagonal (d₁ d₂ : ℝ) :
    symmMaxEig2 (Matrix.diagonal ![d₁, d₂]) = max d₁ d₂ := by
  simp only [symmMaxEig2, diagonal_apply_eq, diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.sqrt ((d₁ - d₂) ^ 2 + 4 * 0 ^ 2) = |d₁ - d₂| by simp [Real.sqrt_sq_eq_abs]]
  rcases le_total d₁ d₂ with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; ring

/-- On $r \cdot I_2$, `symmMinEig2` equals $r$. -/
@[simp, grind =] theorem symmMinEig2_smul_one (r : ℝ) :
    symmMinEig2 (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = r := by simp [symmMinEig2]

/-- Infimum of `symmMinEig2 (lyapunovWeightMatrix p₁ p₂ μ x)` on $[0, L]$ equals
`lyapunovMinWeight`. -/
theorem sInf_symmMinEig2_lyapunovWeightMatrix {L p₁ p₂ μ : ℝ} (hL : 0 ≤ L) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) :
    sInf ((fun x ↦ symmMinEig2 (lyapunovWeightMatrix p₁ p₂ μ x)) '' Set.Icc 0 L) =
      lyapunovMinWeight L p₁ p₂ μ := by
  set S := (fun x ↦ symmMinEig2 (lyapunovWeightMatrix p₁ p₂ μ x)) '' Set.Icc 0 L
  have hlow : ∀ y ∈ S, lyapunovMinWeight L p₁ p₂ μ ≤ y := by
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [lyapunovWeightMatrix_def, symmMinEig2_diagonal]
    exact le_min (lyapunovMinWeight_le_first p₂ μ hp₁ hx) (lyapunovMinWeight_le_second p₁ μ hp₂ hx)
  have hbdd : BddBelow S := ⟨lyapunovMinWeight L p₁ p₂ μ, hlow⟩
  have h0 : sInf S ≤ min p₁ p₂ := by
    simpa [lyapunovWeightMatrix_def] using csInf_le hbdd ⟨0, ⟨le_rfl, hL⟩, rfl⟩
  have hLm : sInf S ≤ min (p₁ * Real.exp (-μ * L)) (p₂ * Real.exp (μ * L)) := by
    simpa [lyapunovWeightMatrix_def] using csInf_le hbdd ⟨L, ⟨hL, le_rfl⟩, rfl⟩
  exact le_antisymm (le_min (le_min (h0.trans (min_le_left _ _)) (hLm.trans (min_le_left _ _)))
    (le_min (h0.trans (min_le_right _ _)) (hLm.trans (min_le_right _ _))))
    (le_csInf ⟨_, ⟨0, ⟨le_rfl, hL⟩, rfl⟩⟩ hlow)

/-- Supremum of `symmMaxEig2 (lyapunovWeightMatrix p₁ p₂ μ x)` on $[0, L]$ equals
`lyapunovMaxWeight`. -/
theorem sSup_symmMaxEig2_lyapunovWeightMatrix {L p₁ p₂ μ : ℝ} (hL : 0 ≤ L) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) :
    sSup ((fun x ↦ symmMaxEig2 (lyapunovWeightMatrix p₁ p₂ μ x)) '' Set.Icc 0 L) =
      lyapunovMaxWeight L p₁ p₂ μ := by
  set S := (fun x ↦ symmMaxEig2 (lyapunovWeightMatrix p₁ p₂ μ x)) '' Set.Icc 0 L
  have hhigh : ∀ y ∈ S, y ≤ lyapunovMaxWeight L p₁ p₂ μ := by
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [lyapunovWeightMatrix_def, symmMaxEig2_diagonal]
    exact max_le (first_le_lyapunovMaxWeight p₂ μ hp₁ hx) (second_le_lyapunovMaxWeight p₁ μ hp₂ hx)
  have hbdd : BddAbove S := ⟨lyapunovMaxWeight L p₁ p₂ μ, hhigh⟩
  have h0 : max p₁ p₂ ≤ sSup S := by
    simpa [lyapunovWeightMatrix_def] using le_csSup hbdd ⟨0, ⟨le_rfl, hL⟩, rfl⟩
  have hLm : max (p₁ * Real.exp (-μ * L)) (p₂ * Real.exp (μ * L)) ≤ sSup S := by
    simpa [lyapunovWeightMatrix_def] using le_csSup hbdd ⟨L, ⟨hL, le_rfl⟩, rfl⟩
  exact le_antisymm (csSup_le ⟨_, ⟨0, ⟨le_rfl, hL⟩, rfl⟩⟩ hhigh)
    (max_le (max_le ((le_max_left _ _).trans h0) ((le_max_left _ _).trans hLm))
      (max_le ((le_max_right _ _).trans h0) ((le_max_right _ _).trans hLm)))

private lemma symmMinEig2_quad_identity {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.IsSymm)
    (w : Fin 2 → ℝ) :
    let a := R 0 0; let d := R 1 1; let b := R 0 1
    let s := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
    2 * (a - d + s) * (w ⬝ᵥ (R *ᵥ w) - symmMinEig2 R * (w 0 ^ 2 + w 1 ^ 2)) =
      ((a - d + s) * w 0 + 2 * b * w 1) ^ 2 := by
  intro a d b s
  have hR10 : R 1 0 = b := by simpa [Matrix.transpose_apply, b] using congr_fun (congr_fun hR 0) 1
  have hs_sq : s ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have hdot : w ⬝ᵥ (R *ᵥ w) = a * w 0 ^ 2 + 2 * b * w 0 * w 1 + d * w 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, a, d, b, hR10]; ring
  rw [hdot, symmMinEig2]
  change 2 * (a - d + s) *
      (a * w 0 ^ 2 + 2 * b * w 0 * w 1 + d * w 1 ^ 2 - ((a + d - s) / 2) * (w 0 ^ 2 + w 1 ^ 2)) =
    ((a - d + s) * w 0 + 2 * b * w 1) ^ 2
  calc 2 * (a - d + s) * (a * w 0 ^ 2 + 2 * b * w 0 * w 1 + d * w 1 ^ 2 -
        ((a + d - s) / 2) * (w 0 ^ 2 + w 1 ^ 2))
      = (a - d + s) ^ 2 * w 0 ^ 2 + 4 * b * (a - d + s) * w 0 * w 1 +
          (s ^ 2 - (a - d) ^ 2) * w 1 ^ 2 := by ring
    _ = ((a - d + s) * w 0 + 2 * b * w 1) ^ 2 := by rw [hs_sq]; ring

/-- Rayleigh quotient lower bound $\lambda_{\min}(R) (w_0^2 + w_1^2) \le w^\top R w$. -/
theorem symmMinEig2_mul_norm_sq_le_dotProduct_mulVec {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R.IsSymm) (w : Fin 2 → ℝ) :
    symmMinEig2 R * (w 0 ^ 2 + w 1 ^ 2) ≤ w ⬝ᵥ (R *ᵥ w) := by
  set a := R 0 0; set d := R 1 1; set b := R 0 1
  set s := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hs_sq : s ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have hs_abs : |a - d| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  rcases eq_or_lt_of_le (by linarith [neg_abs_le (a - d), hs_abs] : 0 ≤ a - d + s) with h0 | hpos
  · have hs_eq : s = d - a := by linarith [h0]
    have hs_sq' : s ^ 2 = (a - d) ^ 2 := by rw [hs_eq]; ring
    have hb : b = 0 := by nlinarith [hs_sq, hs_sq']
    have hR10 : R 1 0 = 0 := by
      simpa [Matrix.transpose_apply, b, hb] using congr_fun (congr_fun hR 0) 1
    have hmin : symmMinEig2 R = a := by change ((a + d) - s) / 2 = a; linarith
    have hdot : w ⬝ᵥ (R *ᵥ w) = a * w 0 ^ 2 + d * w 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, a, d, b, hb, hR10]; ring
    rw [hmin, hdot]
    nlinarith [Real.sqrt_nonneg ((a - d) ^ 2 + 4 * b ^ 2), hs_eq, sq_nonneg (w 1)]
  · have hid := symmMinEig2_quad_identity hR w
    change 2 * (a - d + s) * (w ⬝ᵥ (R *ᵥ w) - symmMinEig2 R * (w 0 ^ 2 + w 1 ^ 2)) =
      ((a - d + s) * w 0 + 2 * b * w 1) ^ 2 at hid
    nlinarith [sq_nonneg ((a - d + s) * w 0 + 2 * b * w 1)]

/-- Attainment of `symmMinEig2 R` on the unit circle in $\mathbb{R}^2$. -/
theorem exists_unit_dotProduct_mulVec_eq_symmMinEig2 {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R.IsSymm) :
    ∃ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 = 1 ∧ w ⬝ᵥ (R *ᵥ w) = symmMinEig2 R := by
  set a := R 0 0; set d := R 1 1; set b := R 0 1
  set s := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hs_abs : |a - d| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  rcases eq_or_lt_of_le (by linarith [neg_abs_le (a - d), hs_abs] : 0 ≤ a - d + s) with h0 | hpos
  · have hs_eq : s = d - a := by linarith [h0]
    refine ⟨![1, 0], by norm_num, ?_⟩
    have hmin : symmMinEig2 R = a := by change ((a + d) - s) / 2 = a; linarith
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, a, hmin]
  · set N := Real.sqrt (4 * b ^ 2 + (a - d + s) ^ 2)
    have hN_sq_pos : 0 < 4 * b ^ 2 + (a - d + s) ^ 2 := by positivity
    have hN_pos : 0 < N := Real.sqrt_pos.mpr hN_sq_pos
    have hN_sq : N ^ 2 = 4 * b ^ 2 + (a - d + s) ^ 2 := Real.sq_sqrt hN_sq_pos.le
    set w : Fin 2 → ℝ := ![-2 * b / N, (a - d + s) / N]
    have hw_unit : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hN_pos.ne')]
      linarith [hN_sq]
    refine ⟨w, hw_unit, ?_⟩
    have hid := symmMinEig2_quad_identity hR w
    change 2 * (a - d + s) * (w ⬝ᵥ (R *ᵥ w) - symmMinEig2 R * (w 0 ^ 2 + w 1 ^ 2)) =
      ((a - d + s) * w 0 + 2 * b * w 1) ^ 2 at hid
    have hlin : (a - d + s) * w 0 + 2 * b * w 1 = 0 := by
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hN_pos.ne']; ring
    rw [hlin, hw_unit, mul_one] at hid; nlinarith

private lemma isHermitian_sub_smul_of_isSymm {R P : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R.IsSymm) (hP : P.IsSymm) (c : ℝ) : (R - c • P).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
    hR.eq, hP.eq]

/-- Loewner characterization: $(R - \delta I_2).\mathrm{PosSemidef} \iff \delta \le
\lambda_{\min}(R)$ for symmetric $2 \times 2$ real matrices. -/
theorem posSemidef_sub_smul_one_iff_le_symmMinEig2 {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R.IsSymm) (δ : ℝ) :
    (R - δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ↔ δ ≤ symmMinEig2 R := by
  have hHerm := isHermitian_sub_smul_of_isSymm hR Matrix.isSymm_one δ
  have hquad : ∀ w : Fin 2 → ℝ,
      star w ⬝ᵥ ((R - δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w) =
        w ⬝ᵥ (R *ᵥ w) - δ * (w 0 ^ 2 + w 1 ^ 2) := fun w ↦ by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hnonneg⟩
    obtain ⟨w, hw_unit, hw_eq⟩ := exists_unit_dotProduct_mulVec_eq_symmMinEig2 hR
    have hw0 := hnonneg w
    rw [hquad, hw_unit, hw_eq, mul_one] at hw0; linarith
  · intro hle
    refine ⟨hHerm, fun w ↦ ?_⟩
    rw [hquad]
    nlinarith [symmMinEig2_mul_norm_sq_le_dotProduct_mulVec hR w,
      add_nonneg (sq_nonneg (w 0)) (sq_nonneg (w 1))]

/-- If $R$ is symmetric, $0 < M$, and $\delta / M \le \lambda_{\min}(R) / M$, then $R \ge \delta I$.
-/
theorem posSemidef_sub_smul_one_of_div_le_div {R : Matrix (Fin 2) (Fin 2) ℝ} {δ M : ℝ}
    (hR : R.IsSymm) (hM : 0 < M) (hle : δ / M ≤ symmMinEig2 R / M) :
    (R - δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
  (posSemidef_sub_smul_one_iff_le_symmMinEig2 hR δ).mpr ((div_le_div_iff_of_pos_right hM).mp hle)

/-- Sufficient spectral condition $\delta M \le \lambda_{\min}(R)$ for $R \ge \delta \mathcal{P}(x)$
on $[0, L]$. -/
theorem posSemidef_sub_smul_lyapunovWeightMatrix_of_mul_le {R : Matrix (Fin 2) (Fin 2) ℝ}
    {L p₁ p₂ μ δ : ℝ} (hR : R.IsSymm) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hδ : 0 ≤ δ)
    (hle : δ * lyapunovMaxWeight L p₁ p₂ μ ≤ symmMinEig2 R) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    (R - δ • lyapunovWeightMatrix p₁ p₂ μ x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_sub_smul_of_isSymm hR (isSymm_lyapunovWeightMatrix p₁ p₂ μ x) δ) fun w ↦ ?_
  have hquad : star w ⬝ᵥ ((R - δ • lyapunovWeightMatrix p₁ p₂ μ x) *ᵥ w) =
      w ⬝ᵥ (R *ᵥ w) - δ *
        (p₁ * Real.exp (-μ * x) * w 0 ^ 2 + p₂ * Real.exp (μ * x) * w 1 ^ 2) := by
    simp [lyapunovWeightMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
      dotProduct, Fin.sum_univ_two]; ring
  rw [hquad]
  have hP_le : p₁ * Real.exp (-μ * x) * w 0 ^ 2 + p₂ * Real.exp (μ * x) * w 1 ^ 2 ≤
      lyapunovMaxWeight L p₁ p₂ μ * (w 0 ^ 2 + w 1 ^ 2) := by
    nlinarith [first_le_lyapunovMaxWeight p₂ μ hp₁ hx, second_le_lyapunovMaxWeight p₁ μ hp₂ hx,
      sq_nonneg (w 0), sq_nonneg (w 1)]
  have hsmul_le : δ * (p₁ * Real.exp (-μ * x) * w 0 ^ 2 + p₂ * Real.exp (μ * x) * w 1 ^ 2) ≤
      symmMinEig2 R * (w 0 ^ 2 + w 1 ^ 2) :=
    calc δ * (p₁ * Real.exp (-μ * x) * w 0 ^ 2 + p₂ * Real.exp (μ * x) * w 1 ^ 2)
        ≤ δ * (lyapunovMaxWeight L p₁ p₂ μ * (w 0 ^ 2 + w 1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hP_le hδ
      _ = (δ * lyapunovMaxWeight L p₁ p₂ μ) * (w 0 ^ 2 + w 1 ^ 2) := by ring
      _ ≤ symmMinEig2 R * (w 0 ^ 2 + w 1 ^ 2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  linarith [symmMinEig2_mul_norm_sq_le_dotProduct_mulVec hR w]

/-- Repaired Loewner bound: $\delta / M \le \lambda_{\min}(R) / M$ implies
$R \ge (\delta / M) \mathcal{P}(x)$ on $[0, L]$. -/
theorem posSemidef_sub_div_smul_lyapunovWeightMatrix {R : Matrix (Fin 2) (Fin 2) ℝ}
    {L p₁ p₂ μ δ M : ℝ} (hR : R.IsSymm) (hp₁ : 0 < p₁) (hp₂ : 0 ≤ p₂) (hδ : 0 ≤ δ)
    (hM_ge : lyapunovMaxWeight L p₁ p₂ μ ≤ M) (hle : δ / M ≤ symmMinEig2 R / M)
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    (R - (δ / M) • lyapunovWeightMatrix p₁ p₂ μ x).PosSemidef := by
  have hM_pos : 0 < M := lt_of_lt_of_le (lyapunovMaxWeight_pos L p₂ μ hp₁) hM_ge
  have hδ_le : δ ≤ symmMinEig2 R := (div_le_div_iff_of_pos_right hM_pos).mp hle
  refine posSemidef_sub_smul_lyapunovWeightMatrix_of_mul_le hR hp₁.le hp₂
    (div_nonneg hδ hM_pos.le) ?_ hx
  calc (δ / M) * lyapunovMaxWeight L p₁ p₂ μ
      ≤ (δ / M) * M := mul_le_mul_of_nonneg_left hM_ge (div_nonneg hδ hM_pos.le)
    _ = δ := div_mul_cancel₀ δ hM_pos.ne'
    _ ≤ symmMinEig2 R := hδ_le

/-- Exact bidirectional criterion for unscaled Loewner dominance $R \ge \delta \mathcal{P}(x)$ over
all symmetric $2 \times 2$ matrices $R$ with $\lambda_{\min}(R) \ge r$. -/
theorem forall_posSemidef_sub_smul_lyapunovWeightMatrix_iff {L p₁ p₂ μ δ r : ℝ}
    (hL : 0 ≤ L) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hδ : 0 ≤ δ) :
    (∀ R : Matrix (Fin 2) (Fin 2) ℝ, R.IsSymm → r ≤ symmMinEig2 R →
        ∀ x ∈ Set.Icc 0 L, (R - δ • lyapunovWeightMatrix p₁ p₂ μ x).PosSemidef) ↔
      δ * lyapunovMaxWeight L p₁ p₂ μ ≤ r := by
  constructor
  · intro hall
    have hR_symm : (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hpsd := hall (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) hR_symm (by simp)
    have h00 : δ * p₁ ≤ r := by
      simpa [lyapunovWeightMatrix] using (hpsd 0 ⟨le_rfl, hL⟩).diag_nonneg (i := 0)
    have hL0 : δ * (p₁ * Real.exp (-μ * L)) ≤ r := by
      simpa [lyapunovWeightMatrix] using (hpsd L ⟨hL, le_rfl⟩).diag_nonneg (i := 0)
    have h01 : δ * p₂ ≤ r := by
      simpa [lyapunovWeightMatrix] using (hpsd 0 ⟨le_rfl, hL⟩).diag_nonneg (i := 1)
    have hL1 : δ * (p₂ * Real.exp (μ * L)) ≤ r := by
      simpa [lyapunovWeightMatrix] using (hpsd L ⟨hL, le_rfl⟩).diag_nonneg (i := 1)
    rw [lyapunovMaxWeight]
    rcases max_choice (max p₁ (p₁ * Real.exp (-μ * L))) (max p₂ (p₂ * Real.exp (μ * L))) with
      hmax | hmax <;> rw [hmax]
    · rcases max_choice p₁ (p₁ * Real.exp (-μ * L)) with h1 | h1 <;> rw [h1] <;> assumption
    · rcases max_choice p₂ (p₂ * Real.exp (μ * L)) with h2 | h2 <;> rw [h2] <;> assumption
  · intro hmul R hR hr x hx
    exact posSemidef_sub_smul_lyapunovWeightMatrix_of_mul_le hR hp₁ hp₂ hδ (hmul.trans hr) hx

/-- Counterexample refuting $R(x, t) \ge \delta \mathcal{P}(x)$ when $M > 1$ and
$R = \delta I_2$ ($\delta > 0$). -/
theorem exists_not_posSemidef_sub_smul_lyapunovWeightMatrix_of_one_lt {L p₁ p₂ μ δ : ℝ}
    (hL : 0 ≤ L) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hδ : 0 < δ)
    (hM_gt : 1 < lyapunovMaxWeight L p₁ p₂ μ) :
    let R : Matrix (Fin 2) (Fin 2) ℝ := δ • 1
    let M : ℝ := lyapunovMaxWeight L p₁ p₂ μ
    R.IsSymm ∧ symmMinEig2 R = δ ∧ δ / M ≤ symmMinEig2 R / M ∧
      ∃ x ∈ Set.Icc 0 L, ¬ (R - δ • lyapunovWeightMatrix p₁ p₂ μ x).PosSemidef := by
  intro R M
  have hR_symm : R.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  have heig : symmMinEig2 R = δ := symmMinEig2_smul_one δ
  refine ⟨hR_symm, heig, by rw [heig], ?_⟩
  by_contra hall
  push Not at hall
  have hiff := forall_posSemidef_sub_smul_lyapunovWeightMatrix_iff
    (L := L) (p₁ := p₁) (p₂ := p₂) (μ := μ) (δ := δ) (r := δ) hL hp₁.le hp₂.le hδ.le
  have hall_ge : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsSymm → δ ≤ symmMinEig2 Q →
      ∀ x ∈ Set.Icc 0 L, (Q - δ • lyapunovWeightMatrix p₁ p₂ μ x).PosSemidef := by
    intro Q hQ hQ_eig x hx
    have hQ_sub : (Q - R).PosSemidef :=
      (posSemidef_sub_smul_one_iff_le_symmMinEig2 hQ δ).mpr hQ_eig
    have hsum : Q - δ • lyapunovWeightMatrix p₁ p₂ μ x =
        (Q - R) + (R - δ • lyapunovWeightMatrix p₁ p₂ μ x) := by abel
    exact hsum ▸ hQ_sub.add (hall x hx)
  nlinarith [hiff.mp hall_ge]

end Papers.arxiv_2408_01058
