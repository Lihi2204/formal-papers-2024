module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v1),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2412_05673.Assumptions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Order.Compact

/-!
# SPH Loss Convexity, Mode Optimality, Taylor Bounds, and Generalized Posterior API

Deterministic calculus, convex-optimization, second-order Taylor, and measure-theoretic posterior
foundations for scaled pseudo-Huber ridge and spike-and-slab regression (`arXiv:2412.05673v1`).

## Main declarations

* `Papers.arxiv_2412_05673.hasDerivAt_sphLoss`, `Papers.arxiv_2412_05673.convexOn_sphLoss`,
  `Papers.arxiv_2412_05673.sphLoss_lower_linear`, `Papers.arxiv_2412_05673.sphLoss_upper_linear`
* `Papers.arxiv_2412_05673.strictConvexOn_ridgeObjective`,
  `Papers.arxiv_2412_05673.isMinOn_ridgePosteriorMode`,
  `Papers.arxiv_2412_05673.ridgePosteriorMode_first_order`,
  `Papers.arxiv_2412_05673.norm_ridgePosteriorMode_sub_le_of_sphere`,
  `Papers.arxiv_2412_05673.restrictedRidgeObjective_sub_ge_of_sphere`
* `Papers.arxiv_2412_05673.ridgeObjective_sub_lower_bound`,
  `Papers.arxiv_2412_05673.ridgeObjective_mode_quadratic_lower`,
  `Papers.arxiv_2412_05673.ridgeObjective_mode_quadratic_upper`
* `Papers.arxiv_2412_05673.integral_exp_neg_mul_norm_sq`,
  `Papers.arxiv_2412_05673.isProbabilityMeasure_ridgePosterior`,
  `Papers.arxiv_2412_05673.ridgePosterior_real_eq_integral_ratio`,
  `Papers.arxiv_2412_05673.isProbabilityMeasure_spikeSlabPosteriorOn`,
  `Papers.arxiv_2412_05673.spikeSlabPosteriorOn_real_singleton`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v1`): `\label{taylor}`, `\label{ts:upper}` (lines 437–455,
  1110–1156,
  1530–1563, 1608–1615, 1762–1785, 1893–1980).

## Formalization Notes

* None.
-/

public section
noncomputable section
namespace Papers.arxiv_2412_05673
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. SPH loss calculus, derivative bounds, and linear sandwich -/

/-- Algebraic identity $\alpha \sqrt{1 + \alpha^{-2}} = \sqrt{1 + \alpha^2}$ (`0 < α`). -/
theorem mul_sqrt_one_add_inv_sq {α : ℝ} (hα : 0 < α) :
    α * Real.sqrt (1 + α⁻¹ ^ 2) = Real.sqrt (1 + α ^ 2) := by
  calc α * Real.sqrt (1 + α⁻¹ ^ 2)
      = Real.sqrt (α ^ 2) * Real.sqrt (1 + α⁻¹ ^ 2) := by rw [Real.sqrt_sq hα.le]
    _ = Real.sqrt (1 + α ^ 2) := by
        rw [← Real.sqrt_mul (sq_nonneg α)]; congr 1; field_simp [hα.ne']; ring

private lemma mul_sqrt_one_add_div_sq {α : ℝ} (hα : 0 < α) (t : ℝ) :
    α * Real.sqrt (1 + (t / α) ^ 2) = Real.sqrt (α ^ 2 + t ^ 2) := by
  calc α * Real.sqrt (1 + (t / α) ^ 2)
      = Real.sqrt (α ^ 2) * Real.sqrt (1 + (t / α) ^ 2) := by rw [Real.sqrt_sq hα.le]
    _ = Real.sqrt (α ^ 2 + t ^ 2) := by
        rw [← Real.sqrt_mul (sq_nonneg α)]; congr 1; field_simp [hα.ne']

private lemma sphLoss_eq_sqrt_mul_sub {α : ℝ} (hα : 0 < α) (t : ℝ) :
    sphLoss α t = Real.sqrt (1 + α ^ 2) * (Real.sqrt (α ^ 2 + t ^ 2) - α) := by
  rw [sphLoss_def, show α ^ 2 + 1 = 1 + α ^ 2 by ring,
    show α * Real.sqrt (1 + α ^ 2) * (Real.sqrt (1 + (t / α) ^ 2) - 1) =
      Real.sqrt (1 + α ^ 2) * (α * Real.sqrt (1 + (t / α) ^ 2) - α) by ring,
    mul_sqrt_one_add_div_sq hα t]

/-- First derivative of `sphLoss α` at `t` (`0 < α`). -/
theorem hasDerivAt_sphLoss {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (sphLoss α) (sphLossDeriv α t) t := by
  have hpos : 0 < 1 + (t / α) ^ 2 := by positivity
  have h_in : HasDerivAt (fun x : ℝ ↦ 1 + (x / α) ^ 2) (2 * (t / α) * α⁻¹) t := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id' t).mul_const α⁻¹).pow 2).const_add 1
  have h_sc := (((Real.hasDerivAt_sqrt hpos.ne').comp t h_in).sub_const 1).const_mul
    (α * Real.sqrt (α ^ 2 + 1))
  have h_eq : α * Real.sqrt (α ^ 2 + 1) *
      (1 / (2 * Real.sqrt (1 + (t / α) ^ 2)) * (2 * (t / α) * α⁻¹)) = sphLossDeriv α t := by
    rw [sphLossDeriv_def, show α ^ 2 + 1 = 1 + α ^ 2 by ring, ← mul_sqrt_one_add_inv_sq hα]
    field_simp [hα.ne', (Real.sqrt_pos.mpr hpos).ne']
  rw [h_eq] at h_sc
  rwa [show sphLoss α = fun x ↦ α * Real.sqrt (α ^ 2 + 1) * (Real.sqrt (1 + (x / α) ^ 2) - 1)
    from funext (sphLoss_def α)]

/-- Differentiability of `sphLoss α` on `ℝ` (`0 < α`). -/
theorem differentiable_sphLoss {α : ℝ} (hα : 0 < α) : Differentiable ℝ (sphLoss α) :=
  fun t ↦ (hasDerivAt_sphLoss hα t).differentiableAt

/-- First derivative of `sphLossDeriv α` (`sphLossSecondDeriv α t`) at `t` (`0 < α`). -/
theorem hasDerivAt_sphLossDeriv {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (sphLossDeriv α) (sphLossSecondDeriv α t) t := by
  set u : ℝ → ℝ := fun x ↦ 1 + (x / α) ^ 2
  have hu_pos : ∀ x, 0 < u x := fun x ↦ by dsimp [u]; positivity
  have hu_d : HasDerivAt u (2 * (t / α) * α⁻¹) t := by
    simpa [u, div_eq_mul_inv] using (((hasDerivAt_id' t).mul_const α⁻¹).pow 2).const_add 1
  have h_rp := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hu_pos t).ne')).comp t hu_d
  have h_pr := ((hasDerivAt_id' t).mul h_rp).const_mul (Real.sqrt (1 + α⁻¹ ^ 2))
  have h_fn : sphLossDeriv α = fun x ↦ Real.sqrt (1 + α⁻¹ ^ 2) * (x * (u x) ^ (-(1 / 2 : ℝ))) := by
    ext x; rw [sphLossDeriv_def, div_eq_mul_inv]
    change Real.sqrt (1 + α⁻¹ ^ 2) * x * (Real.sqrt (u x))⁻¹ = _
    rw [Real.sqrt_eq_rpow (u x), ← Real.rpow_neg (hu_pos x).le]; ring
  have h_val : Real.sqrt (1 + α⁻¹ ^ 2) * (1 * (u t) ^ (-(1 / 2 : ℝ)) +
      t * (-(1 / 2 : ℝ) * (u t) ^ (-(1 / 2 : ℝ) - 1) * (2 * (t / α) * α⁻¹))) =
      sphLossSecondDeriv α t := by
    have hp1 : (u t) ^ (-(1 / 2 : ℝ)) = u t * (u t) ^ (-(3 / 2 : ℝ)) := by
      conv_lhs => rw [show (-(1 / 2 : ℝ)) = 1 + (-(3 / 2 : ℝ)) by ring]
      rw [Real.rpow_add (hu_pos t), Real.rpow_one]
    rw [sphLossSecondDeriv_def, hp1, show (-(1 / 2 : ℝ) - 1 : ℝ) = -(3 / 2 : ℝ) by ring]
    dsimp [u]; field_simp [hα.ne']; ring
  rw [h_fn, ← h_val]; exact h_pr

/-- Differentiability of `sphLossDeriv α` on `ℝ` (`0 < α`). -/
theorem differentiable_sphLossDeriv {α : ℝ} (hα : 0 < α) : Differentiable ℝ (sphLossDeriv α) :=
  fun t ↦ (hasDerivAt_sphLossDeriv hα t).differentiableAt

/-- Nonnegativity of `sphLoss α t` (`0 ≤ α`). -/
theorem sphLoss_nonneg {α : ℝ} (hα : 0 ≤ α) (t : ℝ) : 0 ≤ sphLoss α t := by
  rw [sphLoss_def]
  have h1 : 1 ≤ Real.sqrt (1 + (t / α) ^ 2) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (t / α)])
  exact mul_nonneg (mul_nonneg hα (Real.sqrt_nonneg _)) (sub_nonneg.mpr h1)

/-- Uniform bound $|\ell_{\mathrm{SPH},\alpha}'(t)| \le \alpha\sqrt{1 + \alpha^{-2}}$ (`0 < α`). -/
theorem abs_sphLossDeriv_le_mul {α : ℝ} (hα : 0 < α) (t : ℝ) :
    |sphLossDeriv α t| ≤ α * Real.sqrt (1 + α⁻¹ ^ 2) := by
  rw [sphLossDeriv_def, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have ht : |t| ≤ α * Real.sqrt (1 + (t / α) ^ 2) := by
    rw [mul_sqrt_one_add_div_sq hα t, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg α])
  nlinarith [Real.sqrt_nonneg (1 + α⁻¹ ^ 2)]

/-- Uniform bound $|\ell_{\mathrm{SPH},\alpha}'(t)| \le \sqrt{1 + \alpha^2}$ (`0 < α`). -/
theorem abs_sphLossDeriv_le {α : ℝ} (hα : 0 < α) (t : ℝ) :
    |sphLossDeriv α t| ≤ Real.sqrt (1 + α ^ 2) :=
  (abs_sphLossDeriv_le_mul hα t).trans_eq (mul_sqrt_one_add_inv_sq hα)

/-- Strict positivity $\ell_{\mathrm{SPH},\alpha}''(t) > 0$ (`0 < α`). -/
theorem sphLossSecondDeriv_pos {α : ℝ} (hα : 0 < α) (t : ℝ) : 0 < sphLossSecondDeriv α t := by
  rw [sphLossSecondDeriv_def]
  exact mul_pos (Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos (inv_pos.mpr hα)]))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- Upper bound $\ell_{\mathrm{SPH},\alpha}''(t) \le \sqrt{1 + \alpha^{-2}}$ (`0 < α`). -/
theorem sphLossSecondDeriv_le {α : ℝ} (hα : 0 < α) (t : ℝ) :
    sphLossSecondDeriv α t ≤ Real.sqrt (1 + α⁻¹ ^ 2) := by
  rw [sphLossSecondDeriv_def]
  exact mul_le_of_le_one_right (Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos (inv_pos.mpr hα)])).le
    (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (t / α)]) (by norm_num))

/-- Lower linear sandwich $\sqrt{1+\alpha^2}(|t|-\alpha) \le \ell_{\mathrm{SPH},\alpha}(t)$
(`0 < α`). -/
theorem sphLoss_lower_linear {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Real.sqrt (1 + α ^ 2) * (|t| - α) ≤ sphLoss α t := by
  rw [sphLoss_eq_sqrt_mul_sub hα]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ α) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg α])

/-- Upper linear sandwich $\ell_{\mathrm{SPH},\alpha}(t) \le \sqrt{1+\alpha^2}|t|$ (`0 < α`). -/
theorem sphLoss_upper_linear {α : ℝ} (hα : 0 < α) (t : ℝ) :
    sphLoss α t ≤ Real.sqrt (1 + α ^ 2) * |t| := by
  rw [sphLoss_eq_sqrt_mul_sub hα]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hsum := Real.sqrt_le_iff.mpr
    ⟨by positivity, show α ^ 2 + t ^ 2 ≤ (α + |t|) ^ 2 by
      nlinarith [sq_abs t, mul_nonneg hα.le (abs_nonneg t)]⟩
  linarith

/-- Strict convexity of `sphLoss α` on `ℝ` (`0 < α`). -/
theorem strictConvexOn_sphLoss {α : ℝ} (hα : 0 < α) : StrictConvexOn ℝ Set.univ (sphLoss α) := by
  have hd1 : deriv (sphLoss α) = sphLossDeriv α := funext fun t ↦ (hasDerivAt_sphLoss hα t).deriv
  refine strictConvexOn_of_deriv2_pos' convex_univ
    (differentiable_sphLoss hα).continuous.continuousOn fun t _ ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, hd1, (hasDerivAt_sphLossDeriv hα t).deriv]
  exact sphLossSecondDeriv_pos hα t

/-- Convexity of `sphLoss α` on `ℝ` (`0 < α`). -/
theorem convexOn_sphLoss {α : ℝ} (hα : 0 < α) : ConvexOn ℝ Set.univ (sphLoss α) :=
  (strictConvexOn_sphLoss hα).convexOn

/-! ### 2. Coordinate embedding and subvector linear algebra -/

/-- Additivity of coordinate restriction `subVec s`. -/
theorem subVec_add {p : ℕ} (s : Finset (Fin p)) (a₁ a₂ : EuclideanSpace ℝ (Fin p)) :
    subVec s (a₁ + a₂) = subVec s a₁ + subVec s a₂ := by ext j; simp

/-- Scalar-multiplication linearity of coordinate restriction `subVec s`. -/
theorem subVec_smul {p : ℕ} (s : Finset (Fin p)) (c : ℝ) (a : EuclideanSpace ℝ (Fin p)) :
    subVec s (c • a) = c • subVec s a := by ext j; simp

@[simp, grind =]
theorem fillVec_zero {p : ℕ} (s : Finset (Fin p)) : fillVec s (0 : EuclideanSpace ℝ s) = 0 := by
  ext j; by_cases hj : j ∈ s <;> simp [hj]

/-- Additivity of zero-filling coordinate extension `fillVec s`. -/
theorem fillVec_add {p : ℕ} (s : Finset (Fin p)) (b₁ b₂ : EuclideanSpace ℝ s) :
    fillVec s (b₁ + b₂) = fillVec s b₁ + fillVec s b₂ := by
  ext j; by_cases hj : j ∈ s <;> simp [hj]

/-- Scalar-multiplication linearity of zero-filling coordinate extension `fillVec s`. -/
theorem fillVec_smul {p : ℕ} (s : Finset (Fin p)) (c : ℝ) (b : EuclideanSpace ℝ s) :
    fillVec s (c • b) = c • fillVec s b := by
  ext j; by_cases hj : j ∈ s <;> simp [hj]

@[simp, grind =]
theorem inner_fillVec_right {p : ℕ} (s : Finset (Fin p)) (x : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ s) : ⟪x, fillVec s b⟫ = ⟪subVec s x, b⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; classical
  rw [← Finset.sum_subset (Finset.subset_univ s), ← Finset.sum_attach s]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  · intro j _ hj; simp [hj]

@[simp, grind =]
theorem norm_fillVec {p : ℕ} (s : Finset (Fin p)) (b : EuclideanSpace ℝ s) :
    ‖fillVec s b‖ = ‖b‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_fillVec_right, subVec_fillVec]

/-- Zero-filling `subVec s β₀` recovers `β₀` whenever `trueSupport β₀ ⊆ s`. -/
theorem fillVec_subVec_of_subset {p : ℕ} {s : Finset (Fin p)} {β₀ : EuclideanSpace ℝ (Fin p)}
    (hs : trueSupport β₀ ⊆ s) : fillVec s (subVec s β₀) = β₀ := by
  ext j; by_cases hj : j ∈ s
  · simp [hj]
  · rw [fillVec_apply_of_notMem _ hj]; symm
    exact not_not.mp fun hne ↦ hj (hs ((mem_trueSupport_iff β₀ j).mpr hne))

/-- Coordinate restriction is norm-nonexpansive: $\|a_s\| \le \|a\|$. -/
theorem norm_subVec_le {p : ℕ} (s : Finset (Fin p)) (a : EuclideanSpace ℝ (Fin p)) :
    ‖subVec s a‖ ≤ ‖a‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  simp only [subVec_apply]; classical
  rw [Finset.univ_eq_attach, Finset.sum_attach s (fun j ↦ ‖a j‖ ^ 2)]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg ‖a j‖

/-- Re-embedding `b : EuclideanSpace ℝ s` into a superset `s'` preserves `fillVec`. -/
theorem fillVec_subVec_fillVec_of_subset {p : ℕ} {s s' : Finset (Fin p)} (hss' : s ⊆ s')
    (b : EuclideanSpace ℝ s) : fillVec s' (subVec s' (fillVec s b)) = fillVec s b := by
  ext j; by_cases hj' : j ∈ s'
  · simp [hj']
  · simp [hj', show j ∉ s from fun h ↦ hj' (hss' h)]

/-- Explicit subvector formula for `restrictedRidgeObjective`. -/
theorem restrictedRidgeObjective_eq {n p : ℕ} (α τ_sq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p))
    (b : EuclideanSpace ℝ s) :
    restrictedRidgeObjective α τ_sq X Y s b =
      α⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, sphLoss α (Y i - ⟪subVec s (X i), b⟫)) +
        (τ_sq / ((n : ℝ) * α)) * ‖b‖ ^ 2 := by
  simp only [restrictedRidgeObjective_def, ridgeObjective_def, sphEmpiricalLoss_def,
    inner_fillVec_right, norm_fillVec]

/-! ### 3. Strict convexity, posterior modes, first-order optimality, and sphere-barrier -/

private def genRidgeObj {n : ℕ} {ι : Type*} [Fintype ι] (α τ_sq : ℝ)
    (Z : Fin n → EuclideanSpace ℝ ι) (Y : Fin n → ℝ) (b : EuclideanSpace ℝ ι) : ℝ :=
  α⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, sphLoss α (Y i - ⟪Z i, b⟫)) + (τ_sq / ((n : ℝ) * α)) * ‖b‖ ^ 2

private lemma ridgeObjective_eq_gen {n p : ℕ} (α τ_sq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    ridgeObjective α τ_sq X Y = genRidgeObj α τ_sq X Y := by
  ext β; simp only [ridgeObjective_def, sphEmpiricalLoss_def, genRidgeObj]

private lemma restrictedRidgeObjective_eq_gen {n p : ℕ} (α τ_sq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    restrictedRidgeObjective α τ_sq X Y s = genRidgeObj α τ_sq (fun i ↦ subVec s (X i)) Y := by
  ext b; rw [restrictedRidgeObjective_eq, genRidgeObj]

private lemma genRidgeObj_combo_diff {n : ℕ} {ι : Type*} [Fintype ι] {α τ_sq : ℝ} (hα : 0 < α)
    (Z : Fin n → EuclideanSpace ℝ ι) (Y : Fin n → ℝ) (x y : EuclideanSpace ℝ ι) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (τ_sq / ((n : ℝ) * α)) * (a * b * ‖x - y‖ ^ 2) ≤
      a * genRidgeObj α τ_sq Z Y x + b * genRidgeObj α τ_sq Z Y y -
        genRidgeObj α τ_sq Z Y (a • x + b • y) := by
  have hsum : ∑ i : Fin n, sphLoss α (Y i - ⟪Z i, a • x + b • y⟫) ≤
      a * ∑ i : Fin n, sphLoss α (Y i - ⟪Z i, x⟫) +
        b * ∑ i : Fin n, sphLoss α (Y i - ⟪Z i, y⟫) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlin : Y i - ⟪Z i, a • x + b • y⟫ = a * (Y i - ⟪Z i, x⟫) + b * (Y i - ⟪Z i, y⟫) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]; linear_combination -Y i * hab
    simpa [smul_eq_mul, hlin] using
      @(convexOn_sphLoss hα).2 (Y i - ⟪Z i, x⟫) trivial (Y i - ⟪Z i, y⟫) trivial a b ha hb hab
  have hloss := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ α⁻¹ * (n : ℝ)⁻¹)
  have hq : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      show b = 1 - a by linarith]; ring
  dsimp [genRidgeObj]; linear_combination (τ_sq / ((n : ℝ) * α)) * hq.symm + hloss

private lemma convexOn_genRidgeObj {n : ℕ} {ι : Type*} [Fintype ι] {α τ_sq : ℝ} (hα : 0 < α)
    (hτ : 0 ≤ τ_sq) (Z : Fin n → EuclideanSpace ℝ ι) (Y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (genRidgeObj α τ_sq Z Y) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hd := genRidgeObj_combo_diff (τ_sq := τ_sq) hα Z Y x y ha hb hab
    have hnn : 0 ≤ (τ_sq / ((n : ℝ) * α)) * (a * b * ‖x - y‖ ^ 2) := by positivity
    simp only [smul_eq_mul]; linarith⟩

private lemma strictConvexOn_genRidgeObj {n : ℕ} {ι : Type*} [Fintype ι] {α τ_sq : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq) (Z : Fin n → EuclideanSpace ℝ ι) (Y : Fin n → ℝ) :
    StrictConvexOn ℝ Set.univ (genRidgeObj α τ_sq Z Y) :=
  ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hd := genRidgeObj_combo_diff (τ_sq := τ_sq) hα Z Y x y ha.le hb.le hab
    have hpos : 0 < (τ_sq / ((n : ℝ) * α)) * (a * b * ‖x - y‖ ^ 2) :=
      mul_pos (by positivity) (mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)))
    simp only [smul_eq_mul]; linarith⟩

private lemma continuous_genRidgeObj {n : ℕ} {ι : Type*} [Fintype ι] {α τ_sq : ℝ} (hα : 0 < α)
    (Z : Fin n → EuclideanSpace ℝ ι) (Y : Fin n → ℝ) : Continuous (genRidgeObj α τ_sq Z Y) := by
  have hloss : Continuous (sphLoss α) := (differentiable_sphLoss hα).continuous
  unfold genRidgeObj; fun_prop

private lemma strict_lt_of_strictConvexOn_isMinOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : StrictConvexOn ℝ Set.univ f) {x₀ x : E} (hmin : IsMinOn f Set.univ x₀)
    (hne : x ≠ x₀) : f x₀ < f x := by
  by_contra hle; push Not at hle
  have hmid := @hf.2 x₀ trivial x trivial hne.symm (1 / 2) (1 / 2)
    (by positivity) (by positivity) (by ring)
  have hm_ge : f x₀ ≤ f ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x) := hmin trivial
  simp only [smul_eq_mul] at hmid; linarith

private lemma existsUnique_isMinOn_genRidgeObj {n : ℕ} {ι : Type*} [Fintype ι] {α τ_sq : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq) (Z : Fin n → EuclideanSpace ℝ ι) (Y : Fin n → ℝ) :
    ∃! b, IsMinOn (genRidgeObj α τ_sq Z Y) Set.univ b := by
  set f := genRidgeObj α τ_sq Z Y; set c : ℝ := τ_sq / ((n : ℝ) * α)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < c := by positivity
  have hcoer : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ f x := fun x ↦ by
    dsimp [f, genRidgeObj, c]
    have hnn : 0 ≤ α⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, sphLoss α (Y i - ⟪Z i, x⟫)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sphLoss_nonneg hα.le _))
    linarith
  have hf0_nn : 0 ≤ f 0 := by simpa using hcoer 0
  set R : ℝ := Real.sqrt (f 0 / c) + 1
  have h0_mem : (0 : EuclideanSpace ℝ ι) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self (by positivity)
  obtain ⟨x₀, _, hx₀min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).exists_isMinOn
    ⟨0, h0_mem⟩ (continuous_genRidgeObj hα Z Y).continuousOn
  have hx₀_univ : IsMinOn f Set.univ x₀ := fun x _ ↦ by
    by_cases hxK : x ∈ Metric.closedBall 0 R
    · exact hx₀min hxK
    · have hnorm : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hxK
      have h := pow_lt_pow_left₀ (show Real.sqrt (f 0 / c) < ‖x‖ by linarith)
        (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt (div_nonneg hf0_nn hc.le)] at h
      exact (hx₀min h0_mem).trans ((by linarith [(div_lt_iff₀ hc).mp h] : f 0 ≤ _).trans (hcoer x))
  exact ⟨x₀, hx₀_univ, fun y hy ↦ by_contra fun hy_ne ↦ (hy trivial).not_gt
    (strict_lt_of_strictConvexOn_isMinOn (strictConvexOn_genRidgeObj hn hα hτ Z Y) hx₀_univ hy_ne)⟩

private lemma genRidgeObj_first_order {n : ℕ} {ι : Type*} [Fintype ι] {α τ_sq : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (Z : Fin n → EuclideanSpace ℝ ι) (Y : Fin n → ℝ)
    {b_hat : EuclideanSpace ℝ ι} (hmin : IsMinOn (genRidgeObj α τ_sq Z Y) Set.univ b_hat)
    (v : EuclideanSpace ℝ ι) :
    -(n : ℝ)⁻¹ * ∑ i : Fin n, sphLossDeriv α (Y i - ⟪Z i, b_hat⟫) * ⟪Z i, v⟫ +
      (2 * τ_sq / (n : ℝ)) * ⟪b_hat, v⟫ = 0 := by
  have hterm : ∀ i : Fin n, HasDerivAt (fun ξ : ℝ ↦ sphLoss α (Y i - ⟪Z i, b_hat + ξ • v⟫))
      (-(sphLossDeriv α (Y i - ⟪Z i, b_hat⟫) * ⟪Z i, v⟫)) 0 := fun i ↦ by
    have hlin : HasDerivAt (fun ξ : ℝ ↦ (Y i - ⟪Z i, b_hat⟫) - ξ * ⟪Z i, v⟫) (-⟪Z i, v⟫) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪Z i, v⟫).const_sub (Y i - ⟪Z i, b_hat⟫)
    have hc := (hasDerivAt_sphLoss hα ((Y i - ⟪Z i, b_hat⟫) - 0 * ⟪Z i, v⟫)).comp 0 hlin
    rw [zero_mul, sub_zero, mul_neg] at hc
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only [Function.comp_apply]; congr 1; rw [inner_add_right, inner_smul_right]; ring)
  have hemp := ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).const_mul
    (n : ℝ)⁻¹).const_mul α⁻¹
  have hquad : HasDerivAt (fun ξ : ℝ ↦ ‖b_hat + ξ • v‖ ^ 2) (2 * ⟪b_hat, v⟫ + 0) 0 := by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ ‖b_hat‖ ^ 2 + 2 * ξ * ⟪b_hat, v⟫) (2 * ⟪b_hat, v⟫) 0 := by
      simpa [mul_assoc] using
        (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).mul_const ⟪b_hat, v⟫).const_add (‖b_hat‖ ^ 2)
    have h2 : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2 * ‖v‖ ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2)
    exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only [Pi.add_apply]
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs]; nlinarith [sq_abs ξ])
  have htot := (hemp.add (hquad.const_mul (τ_sq / ((n : ℝ) * α)))).congr_of_eventuallyEq
    (f := fun ξ : ℝ ↦ genRidgeObj α τ_sq Z Y (b_hat + ξ • v))
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hloc : IsLocalMin (fun ξ : ℝ ↦ genRidgeObj α τ_sq Z Y (b_hat + ξ • v)) 0 :=
    Filter.Eventually.of_forall fun ξ ↦ by simpa using (hmin trivial : _ ≤ genRidgeObj _ _ _ _ _)
  have hzero := hloc.hasDerivAt_eq_zero htot; rw [Finset.sum_neg_distrib, add_zero] at hzero
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have hrew : α⁻¹ * (-(n : ℝ)⁻¹ * ∑ i : Fin n, sphLossDeriv α (Y i - ⟪Z i, b_hat⟫) * ⟪Z i, v⟫ +
      (2 * τ_sq / (n : ℝ)) * ⟪b_hat, v⟫) = 0 := by
    convert hzero using 1; field_simp [hα.ne', hn_ne]
  exact (mul_eq_zero.mp hrew).resolve_left (inv_ne_zero hα.ne')

private lemma convex_ray_ineq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x₀ x : E} {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x - x₀‖) :
    ∃ u : E, ‖u‖ = 1 ∧ f (x₀ + r • u) - f x₀ ≤ (r / ‖x - x₀‖) * (f x - f x₀) := by
  set d := ‖x - x₀‖; have hd_pos : 0 < d := lt_of_lt_of_le hr hx
  let u : E := d⁻¹ • (x - x₀); set θ := r / d
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  have hcomb : (1 - θ) • x₀ + θ • x = x₀ + r • u := by
    have hθu : θ • (x - x₀) = r • u := by simp only [θ, u, div_eq_mul_inv, mul_smul]
    rw [sub_smul, one_smul, ← hθu, smul_sub]; abel
  have hconv := @hf.2 x₀ trivial x trivial (1 - θ) θ (sub_nonneg.mpr ((div_le_one hd_pos).mpr hx))
    (div_nonneg hr.le hd_pos.le) (by ring)
  rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv; exact ⟨u, hu, by linarith⟩

private lemma convex_sub_ge_of_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x₀ x : E} {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    (hsphere : ∀ u : E, ‖u‖ = 1 → m ≤ f (x₀ + r • u) - f x₀) (hx : r ≤ ‖x - x₀‖) :
    m ≤ f x - f x₀ := by
  obtain ⟨u, hu, hray⟩ := convex_ray_ineq hf hr hx
  have hd_pos : 0 < ‖x - x₀‖ := lt_of_lt_of_le hr hx
  have hdiff_nn := nonneg_of_mul_nonneg_right (hm.trans ((hsphere u hu).trans hray))
    (div_pos hr hd_pos)
  nlinarith [(hsphere u hu).trans hray, (div_le_one hd_pos).mpr hx]

private lemma norm_sub_le_of_isMinOn_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x_hat x₀ : E} (hmin : IsMinOn f Set.univ x_hat)
    {r : ℝ} (hr : 0 < r) (hsphere : ∀ u : E, ‖u‖ = 1 → f x₀ < f (x₀ + r • u)) :
    ‖x_hat - x₀‖ ≤ r := by
  refine le_of_lt (by_contra fun hge ↦ ?_); push Not at hge
  obtain ⟨u, hu, hray⟩ := convex_ray_ineq hf hr hge
  have hθ_nn : 0 ≤ r / ‖x_hat - x₀‖ := div_nonneg hr.le (lt_of_lt_of_le hr hge).le
  have hopt : f x_hat ≤ f x₀ := hmin trivial
  nlinarith [hsphere u hu]

section RidgeOptimization
variable {n p : ℕ} {α τ_sq : ℝ}

/-- Convexity of `ridgeObjective α τ_sq X Y` (`0 < α`, `0 ≤ τ_sq`). -/
theorem convexOn_ridgeObjective (hα : 0 < α) (hτ : 0 ≤ τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (ridgeObjective α τ_sq X Y) :=
  ridgeObjective_eq_gen α τ_sq X Y ▸ convexOn_genRidgeObj hα hτ X Y

/-- Convexity of `restrictedRidgeObjective α τ_sq X Y s` (`0 < α`, `0 ≤ τ_sq`). -/
theorem convexOn_restrictedRidgeObjective (hα : 0 < α) (hτ : 0 ≤ τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    ConvexOn ℝ Set.univ (restrictedRidgeObjective α τ_sq X Y s) :=
  restrictedRidgeObjective_eq_gen α τ_sq X Y s ▸
    convexOn_genRidgeObj hα hτ (fun i ↦ subVec s (X i)) Y

/-- Strict convexity of `ridgeObjective α τ_sq X Y` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem strictConvexOn_ridgeObjective (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    StrictConvexOn ℝ Set.univ (ridgeObjective α τ_sq X Y) :=
  ridgeObjective_eq_gen α τ_sq X Y ▸ strictConvexOn_genRidgeObj hn hα hτ X Y

/-- Strict convexity of `restrictedRidgeObjective α τ_sq X Y s` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem strictConvexOn_restrictedRidgeObjective (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    StrictConvexOn ℝ Set.univ (restrictedRidgeObjective α τ_sq X Y s) :=
  restrictedRidgeObjective_eq_gen α τ_sq X Y s ▸
    strictConvexOn_genRidgeObj hn hα hτ (fun i ↦ subVec s (X i)) Y

/-- Unique global minimizer for `ridgeObjective α τ_sq X Y` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem existsUnique_isMinOn_ridgeObjective (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    ∃! β, IsMinOn (ridgeObjective α τ_sq X Y) Set.univ β :=
  ridgeObjective_eq_gen α τ_sq X Y ▸ existsUnique_isMinOn_genRidgeObj hn hα hτ X Y

/-- Unique global minimizer for `restrictedRidgeObjective` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem existsUnique_isMinOn_restrictedRidgeObjective (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    ∃! b, IsMinOn (restrictedRidgeObjective α τ_sq X Y s) Set.univ b :=
  restrictedRidgeObjective_eq_gen α τ_sq X Y s ▸
    existsUnique_isMinOn_genRidgeObj hn hα hτ (fun i ↦ subVec s (X i)) Y

/-- `ridgePosteriorMode` globally minimizes `ridgeObjective` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem isMinOn_ridgePosteriorMode (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    IsMinOn (ridgeObjective α τ_sq X Y) Set.univ (ridgePosteriorMode α τ_sq X Y) := by
  have hex := existsUnique_isMinOn_ridgeObjective hn hα hτ X Y
  rw [ridgePosteriorMode_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.1

/-- Strict mode optimality when `β ≠ ridgePosteriorMode` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem ridgeObjective_lt_of_ne_mode (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : β ≠ ridgePosteriorMode α τ_sq X Y) :
    ridgeObjective α τ_sq X Y (ridgePosteriorMode α τ_sq X Y) < ridgeObjective α τ_sq X Y β :=
  strict_lt_of_strictConvexOn_isMinOn (strictConvexOn_ridgeObjective hn hα hτ X Y)
    (isMinOn_ridgePosteriorMode hn hα hτ X Y) hβ

/-- Global optimality of `restrictedPosteriorMode` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem isMinOn_restrictedPosteriorMode (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    IsMinOn (restrictedRidgeObjective α τ_sq X Y s) Set.univ
      (restrictedPosteriorMode α τ_sq X Y s) := by
  have hex := existsUnique_isMinOn_restrictedRidgeObjective hn hα hτ X Y s
  rw [restrictedPosteriorMode_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.1

/-- Strict optimality for `b ≠ restrictedPosteriorMode` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem restrictedRidgeObjective_lt_of_ne_mode (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p))
    {b : EuclideanSpace ℝ s} (hb : b ≠ restrictedPosteriorMode α τ_sq X Y s) :
    restrictedRidgeObjective α τ_sq X Y s (restrictedPosteriorMode α τ_sq X Y s) <
      restrictedRidgeObjective α τ_sq X Y s b :=
  strict_lt_of_strictConvexOn_isMinOn (strictConvexOn_restrictedRidgeObjective hn hα hτ X Y s)
    (isMinOn_restrictedPosteriorMode hn hα hτ X Y s) hb

/-- Superset monotonicity of restricted mode values (`1 ≤ n`, `0 < α`, `0 < τ_sq`, `s ⊆ s'`). -/
theorem restrictedRidgeObjective_mode_mono_of_subset (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    {s s' : Finset (Fin p)} (hss' : s ⊆ s') :
    restrictedRidgeObjective α τ_sq X Y s' (restrictedPosteriorMode α τ_sq X Y s') ≤
      restrictedRidgeObjective α τ_sq X Y s (restrictedPosteriorMode α τ_sq X Y s) :=
  (isMinOn_restrictedPosteriorMode hn hα hτ X Y s'
      (a := subVec s' (fillVec s (restrictedPosteriorMode α τ_sq X Y s))) trivial).trans_eq
    (by simp only [restrictedRidgeObjective_def, fillVec_subVec_fillVec_of_subset hss'])

/-- First-order directional optimality for `ridgePosteriorMode` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem ridgePosteriorMode_first_order (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    -(n : ℝ)⁻¹ * ∑ i : Fin n,
        sphLossDeriv α (Y i - ⟪X i, ridgePosteriorMode α τ_sq X Y⟫) * ⟪X i, v⟫ +
      (2 * τ_sq / (n : ℝ)) * ⟪ridgePosteriorMode α τ_sq X Y, v⟫ = 0 :=
  genRidgeObj_first_order hn hα X Y
    (ridgeObjective_eq_gen α τ_sq X Y ▸ isMinOn_ridgePosteriorMode hn hα hτ X Y) v

/-- First-order optimality for `restrictedPosteriorMode` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem restrictedPosteriorMode_first_order (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p))
    (v : EuclideanSpace ℝ s) :
    -(n : ℝ)⁻¹ * ∑ i : Fin n,
        sphLossDeriv α (Y i - ⟪subVec s (X i), restrictedPosteriorMode α τ_sq X Y s⟫) *
          ⟪subVec s (X i), v⟫ +
      (2 * τ_sq / (n : ℝ)) * ⟪restrictedPosteriorMode α τ_sq X Y s, v⟫ = 0 :=
  genRidgeObj_first_order hn hα (fun i ↦ subVec s (X i)) Y
    (restrictedRidgeObjective_eq_gen α τ_sq X Y s ▸
      isMinOn_restrictedPosteriorMode hn hα hτ X Y s) v

/-- Convex ray lower bound outside a sphere around `β₀` (`0 < α`, `0 ≤ τ_sq`, `0 < r`, `0 ≤ m`). -/
theorem ridgeObjective_sub_ge_of_sphere (hα : 0 < α) (hτ : 0 ≤ τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) {β₀ : EuclideanSpace ℝ (Fin p)}
    {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m) (hsphere : ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 →
      m ≤ ridgeObjective α τ_sq X Y (β₀ + r • u) - ridgeObjective α τ_sq X Y β₀)
    {β : EuclideanSpace ℝ (Fin p)} (hβ : r ≤ ‖β - β₀‖) :
    m ≤ ridgeObjective α τ_sq X Y β - ridgeObjective α τ_sq X Y β₀ :=
  convex_sub_ge_of_sphere (convexOn_ridgeObjective hα hτ X Y) hr hm hsphere hβ

/-- Convex ray lower bound outside a sphere around `b₀` (`0 < α`, `0 ≤ τ_sq`, `0 < r`, `0 ≤ m`). -/
theorem restrictedRidgeObjective_sub_ge_of_sphere (hα : 0 < α) (hτ : 0 ≤ τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p))
    {b₀ : EuclideanSpace ℝ s} {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m)
    (hsphere : ∀ u : EuclideanSpace ℝ s, ‖u‖ = 1 →
      m ≤ restrictedRidgeObjective α τ_sq X Y s (b₀ + r • u) -
        restrictedRidgeObjective α τ_sq X Y s b₀)
    {b : EuclideanSpace ℝ s} (hb : r ≤ ‖b - b₀‖) :
    m ≤ restrictedRidgeObjective α τ_sq X Y s b - restrictedRidgeObjective α τ_sq X Y s b₀ :=
  convex_sub_ge_of_sphere (convexOn_restrictedRidgeObjective hα hτ X Y s) hr hm hsphere hb

/-- Sphere-barrier bound `‖ridgePosteriorMode - β₀‖ ≤ r` (`1 ≤ n`, `0 < α`, `0 < τ_sq`, `0 < r`). -/
theorem norm_ridgePosteriorMode_sub_le_of_sphere (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) {β₀ : EuclideanSpace ℝ (Fin p)}
    {r : ℝ} (hr : 0 < r) (hsphere : ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 →
      ridgeObjective α τ_sq X Y β₀ < ridgeObjective α τ_sq X Y (β₀ + r • u)) :
    ‖ridgePosteriorMode α τ_sq X Y - β₀‖ ≤ r :=
  norm_sub_le_of_isMinOn_sphere (convexOn_ridgeObjective hα hτ.le X Y)
    (isMinOn_ridgePosteriorMode hn hα hτ X Y) hr hsphere

/-- Restricted sphere-barrier bound `‖b_hat - b₀‖ ≤ r` (`1 ≤ n`, `0 < α`, `0 < τ_sq`, `0 < r`). -/
theorem norm_restrictedPosteriorMode_sub_le_of_sphere (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p))
    {b₀ : EuclideanSpace ℝ s} {r : ℝ} (hr : 0 < r) (hsphere : ∀ u : EuclideanSpace ℝ s, ‖u‖ = 1 →
      restrictedRidgeObjective α τ_sq X Y s b₀ <
        restrictedRidgeObjective α τ_sq X Y s (b₀ + r • u)) :
    ‖restrictedPosteriorMode α τ_sq X Y s - b₀‖ ≤ r :=
  norm_sub_le_of_isMinOn_sphere (convexOn_restrictedRidgeObjective hα hτ.le X Y s)
    (isMinOn_restrictedPosteriorMode hn hα hτ X Y s) hr hsphere

end RidgeOptimization

/-! ### 4. Second-order Taylor bounds around `β₀` and around the mode -/

private lemma nonneg_on_Icc_of_hasDerivAt_nonneg {ψ ψ' : ℝ → ℝ} (h0 : ψ 0 = 0)
    (hd : ∀ t, HasDerivAt ψ (ψ' t) t) (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ' t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ t := fun t ht ↦ by
  have hdf : Differentiable ℝ ψ := fun s ↦ (hd s).differentiableAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hdf.continuous.continuousOn
    hdf.differentiableOn fun s hs ↦ (hd s).deriv.symm ▸ hnn s (interior_subset hs)
  linarith [hm ⟨le_rfl, zero_le_one⟩ ht ht.1]

private lemma second_order_lower_of_hasDerivAt {φ φ' φ'' : ℝ → ℝ} {m : ℝ}
    (hd1 : ∀ t, HasDerivAt φ (φ' t) t) (hd2 : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ≤ φ'' t) : φ' 0 + (1 / 2 : ℝ) * m ≤ φ 1 - φ 0 := by
  let g : ℝ → ℝ := fun t ↦ φ t - φ 0 - t * φ' 0 - (1 / 2 : ℝ) * m * t ^ 2
  let g' : ℝ → ℝ := fun t ↦ φ' t - φ' 0 - m * t
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * φ' 0) (φ' 0) t := by
      simpa using (hasDerivAt_id' t).mul_const (φ' 0)
    have hq : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * m * x ^ 2) (m * t) t := by
      convert (((hasDerivAt_id' t).pow 2).const_mul ((1 / 2 : ℝ) * m)) using 1; ring
    exact (((hd1 t).sub_const (φ 0)).sub hlin).sub hq
  have hg' : ∀ t, HasDerivAt g' (φ'' t - m) t := fun t ↦
    ((hd2 t).sub_const (φ' 0)).sub (by simpa using (hasDerivAt_id' t).const_mul m)
  have hg'_nn := nonneg_on_Icc_of_hasDerivAt_nonneg (by simp [g']) hg'
    fun t ht ↦ sub_nonneg.mpr (hm t ht)
  have hg1 := nonneg_on_Icc_of_hasDerivAt_nonneg (by simp [g]) hg hg'_nn 1 ⟨zero_le_one, le_rfl⟩
  dsimp [g] at hg1; linarith

private lemma sphLoss_sub_bounds {α : ℝ} (hα : 0 < α) (e d : ℝ) :
    (-sphLossDeriv α e * d + (Real.sqrt (1 + α⁻¹ ^ 2) / 2) *
        ((1 + 2 * α⁻¹ ^ 2 * e ^ 2 + 2 * α⁻¹ ^ 2 * d ^ 2) ^ (-(3 / 2 : ℝ)) * d ^ 2) ≤
      sphLoss α (e - d) - sphLoss α e) ∧
    (sphLoss α (e - d) - sphLoss α e ≤
      -sphLossDeriv α e * d + (Real.sqrt (1 + α⁻¹ ^ 2) / 2) * d ^ 2) := by
  let φ : ℝ → ℝ := fun t ↦ sphLoss α (e - t * d)
  let φ' : ℝ → ℝ := fun t ↦ -sphLossDeriv α (e - t * d) * d
  let φ'' : ℝ → ℝ := fun t ↦ sphLossSecondDeriv α (e - t * d) * d ^ 2
  have hl : ∀ t, HasDerivAt (fun x : ℝ ↦ e - x * d) (-d) t := fun t ↦ by
    simpa using ((hasDerivAt_id' t).mul_const d).const_sub e
  have hd1 : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hc := (hasDerivAt_sphLoss hα (e - t * d)).comp t (hl t)
    dsimp only [φ']; rw [mul_neg] at hc; rwa [neg_mul]
  have hd2 : ∀ t, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hc := ((hasDerivAt_sphLossDeriv hα (e - t * d)).comp t (hl t)).neg.mul_const d
    rwa [show -(sphLossSecondDeriv α (e - t * d) * -d) * d = φ'' t by dsimp [φ'']; ring] at hc
  refine ⟨?_, ?_⟩
  · have hcurv : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (1 + α⁻¹ ^ 2) *
        (1 + 2 * α⁻¹ ^ 2 * e ^ 2 + 2 * α⁻¹ ^ 2 * d ^ 2) ^ (-(3 / 2 : ℝ)) * d ^ 2 ≤ φ'' t := by
      intro t ⟨ht0, ht1⟩; dsimp [φ'']; rw [sphLossSecondDeriv_def]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        (sq_nonneg d)
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have hq : (e - t * d) ^ 2 ≤ 2 * e ^ 2 + 2 * d ^ 2 := by
        nlinarith [sq_nonneg (e + t * d), mul_pow t d 2, sq_nonneg d]
      have hdiv : 1 + ((e - t * d) / α) ^ 2 ≤ 1 + 2 * α⁻¹ ^ 2 * e ^ 2 + 2 * α⁻¹ ^ 2 * d ^ 2 := by
        rw [div_eq_mul_inv, mul_pow]; nlinarith [sq_nonneg α⁻¹]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hdiv (by norm_num)
    have h := second_order_lower_of_hasDerivAt hd1 hd2 hcurv
    simp only [φ, φ', zero_mul, one_mul, sub_zero] at h; linarith
  · have hcurv : ∀ t ∈ Set.Icc (0 : ℝ) 1, -(Real.sqrt (1 + α⁻¹ ^ 2) * d ^ 2) ≤ -φ'' t :=
      fun t _ ↦ neg_le_neg (mul_le_mul_of_nonneg_right (sphLossSecondDeriv_le hα _) (sq_nonneg d))
    have h := second_order_lower_of_hasDerivAt (fun t ↦ (hd1 t).neg) (fun t ↦ (hd2 t).neg) hcurv
    dsimp only [Pi.neg_apply, φ, φ'] at h; simp only [zero_mul, one_mul, sub_zero] at h; linarith

private lemma genRidgeObj_mode_taylor {n : ℕ} {ι : Type*} [Fintype ι] {α τ_sq : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (Z : Fin n → EuclideanSpace ℝ ι) (Y : Fin n → ℝ)
    {b_hat : EuclideanSpace ℝ ι} (hmin : IsMinOn (genRidgeObj α τ_sq Z Y) Set.univ b_hat)
    (v : EuclideanSpace ℝ ι) :
    ((Real.sqrt (1 + α⁻¹ ^ 2) / 2) * ∑ i : Fin n,
        (1 + 2 * α⁻¹ ^ 2 * (Y i - ⟪Z i, b_hat⟫) ^ 2 +
            2 * α⁻¹ ^ 2 * ⟪Z i, v⟫ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪Z i, v⟫ ^ 2 + τ_sq * ‖v‖ ^ 2 ≤
      (n : ℝ) * α * (genRidgeObj α τ_sq Z Y (b_hat + v) - genRidgeObj α τ_sq Z Y b_hat)) ∧
    (τ_sq * ‖v‖ ^ 2 ≤
      (n : ℝ) * α * (genRidgeObj α τ_sq Z Y (b_hat + v) - genRidgeObj α τ_sq Z Y b_hat)) ∧
    ((n : ℝ) * α * (genRidgeObj α τ_sq Z Y (b_hat + v) - genRidgeObj α τ_sq Z Y b_hat) ≤
      (Real.sqrt (1 + α⁻¹ ^ 2) / 2) * (∑ i : Fin n, ⟪Z i, v⟫ ^ 2) + τ_sq * ‖v‖ ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have hfo := genRidgeObj_first_order hn hα Z Y hmin v
  have hfo_sum : -(∑ i : Fin n, sphLossDeriv α (Y i - ⟪Z i, b_hat⟫) * ⟪Z i, v⟫) +
      2 * τ_sq * ⟪b_hat, v⟫ = 0 := by
    have hm := congrArg ((n : ℝ) * ·) hfo; rw [mul_zero] at hm
    linear_combination (norm := (field_simp [hn_ne]; ring)) hm
  have hExp : (n : ℝ) * α * (genRidgeObj α τ_sq Z Y (b_hat + v) - genRidgeObj α τ_sq Z Y b_hat) =
      (∑ i : Fin n, (sphLoss α ((Y i - ⟪Z i, b_hat⟫) - ⟪Z i, v⟫) -
          sphLoss α (Y i - ⟪Z i, b_hat⟫))) + (2 * τ_sq * ⟪b_hat, v⟫ + τ_sq * ‖v‖ ^ 2) := by
    simp only [genRidgeObj, inner_add_right, sub_add_eq_sub_sub, norm_add_sq_real,
      Finset.sum_sub_distrib]
    field_simp [hn_ne, hα.ne']; ring
  have hneg_id : (∑ i : Fin n, -sphLossDeriv α (Y i - ⟪Z i, b_hat⟫) * ⟪Z i, v⟫) =
      -(∑ i : Fin n, sphLossDeriv α (Y i - ⟪Z i, b_hat⟫) * ⟪Z i, v⟫) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlow := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ ↦
    (sphLoss_sub_bounds hα (Y i - ⟪Z i, b_hat⟫) ⟪Z i, v⟫).1
  have hupp := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ ↦
    (sphLoss_sub_bounds hα (Y i - ⟪Z i, b_hat⟫) ⟪Z i, v⟫).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hneg_id] at hlow hupp
  have hnn : 0 ≤ (Real.sqrt (1 + α⁻¹ ^ 2) / 2) * ∑ i : Fin n,
      (1 + 2 * α⁻¹ ^ 2 * (Y i - ⟪Z i, b_hat⟫) ^ 2 +
          2 * α⁻¹ ^ 2 * ⟪Z i, v⟫ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪Z i, v⟫ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
  rw [hExp]; exact ⟨by linarith, by linarith, by linarith⟩

section TaylorBounds
variable {n p : ℕ} {α τ_sq : ℝ}

/-- Taylor lower bound around `β₀` under $Y_i = \langle X_i, \beta_0\rangle + \varepsilon_i$
(`1 ≤ n`, `0 < α`, `0 ≤ τ_sq`). -/
theorem ridgeObjective_sub_lower_bound (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 ≤ τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
    (ε : Fin n → ℝ) (hY : ∀ i : Fin n, Y i = ⟪X i, β₀⟫ + ε i) (u : EuclideanSpace ℝ (Fin p)) :
    -(1 / ((n : ℝ) * α)) * ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪X i, u⟫ -
        (2 * τ_sq / ((n : ℝ) * α)) * ‖u‖ * ‖β₀‖ + (τ_sq / ((n : ℝ) * α)) * ‖u‖ ^ 2 +
        (Real.sqrt (1 + α⁻¹ ^ 2) / (2 * (n : ℝ) * α)) * ∑ i : Fin n,
          (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 + 2 * α⁻¹ ^ 2 * ⟪X i, u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
            ⟪X i, u⟫ ^ 2 ≤
      ridgeObjective α τ_sq X Y (β₀ + u) - ridgeObjective α τ_sq X Y β₀ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hres0 : ∀ i : Fin n, Y i - ⟪X i, β₀⟫ = ε i := fun i ↦ by rw [hY i]; ring
  have hresu : ∀ i : Fin n, Y i - ⟪X i, β₀ + u⟫ = ε i - ⟪X i, u⟫ := fun i ↦ by
    rw [hY i, inner_add_right]; ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ ↦
    (sphLoss_sub_bounds hα (ε i) ⟪X i, u⟫).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    show (∑ i : Fin n, -sphLossDeriv α (ε i) * ⟪X i, u⟫) =
      -(∑ i : Fin n, sphLossDeriv α (ε i) * ⟪X i, u⟫) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum
  have hloss : (1 / ((n : ℝ) * α)) * (-(∑ i : Fin n, sphLossDeriv α (ε i) * ⟪X i, u⟫) +
        (Real.sqrt (1 + α⁻¹ ^ 2) / 2) * ∑ i : Fin n,
          (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 + 2 * α⁻¹ ^ 2 * ⟪X i, u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
            ⟪X i, u⟫ ^ 2) ≤
      α⁻¹ * sphEmpiricalLoss α X Y (β₀ + u) - α⁻¹ * sphEmpiricalLoss α X Y β₀ := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    simp only [sphEmpiricalLoss_def, hres0, hresu, Finset.sum_sub_distrib]
    field_simp [hn_pos.ne', hα.ne']
  have hcs : -(‖u‖ * ‖β₀‖) ≤ ⟪β₀, u⟫ := by
    linarith [neg_le_of_abs_le (abs_real_inner_le_norm β₀ u), mul_comm ‖β₀‖ ‖u‖]
  have hpen : -(2 * τ_sq / ((n : ℝ) * α)) * ‖u‖ * ‖β₀‖ + (τ_sq / ((n : ℝ) * α)) * ‖u‖ ^ 2 ≤
      (τ_sq / ((n : ℝ) * α)) * ‖β₀ + u‖ ^ 2 - (τ_sq / ((n : ℝ) * α)) * ‖β₀‖ ^ 2 := by
    rw [norm_add_sq_real]
    linear_combination mul_le_mul_of_nonneg_left (show 2 * -(‖u‖ * ‖β₀‖) ≤ 2 * ⟪β₀, u⟫ by linarith)
      (by positivity : 0 ≤ τ_sq / ((n : ℝ) * α))
  rw [ridgeObjective_def, ridgeObjective_def]
  refine (le_of_eq ?_).trans ((add_le_add hloss hpen).trans_eq (by ring))
  field_simp [hn_pos.ne', hα.ne']; ring

/-- Restricted Taylor lower bound around `subVec s β₀` (`trueSupport β₀ ⊆ s`, `1 ≤ n`, `0 < α`,
`0 ≤ τ_sq`). -/
theorem restrictedRidgeObjective_sub_lower_bound (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 ≤ τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
    (ε : Fin n → ℝ) {s : Finset (Fin p)} (hs : trueSupport β₀ ⊆ s)
    (hY : ∀ i : Fin n, Y i = ⟪X i, β₀⟫ + ε i) (w : EuclideanSpace ℝ s) :
    -(1 / ((n : ℝ) * α)) * ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec s (X i), w⟫ -
        (2 * τ_sq / ((n : ℝ) * α)) * ‖w‖ * ‖β₀‖ + (τ_sq / ((n : ℝ) * α)) * ‖w‖ ^ 2 +
        (Real.sqrt (1 + α⁻¹ ^ 2) / (2 * (n : ℝ) * α)) * ∑ i : Fin n,
          (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 + 2 * α⁻¹ ^ 2 * ⟪subVec s (X i), w⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
            ⟪subVec s (X i), w⟫ ^ 2 ≤
      restrictedRidgeObjective α τ_sq X Y s (subVec s β₀ + w) -
        restrictedRidgeObjective α τ_sq X Y s (subVec s β₀) := by
  simpa only [restrictedRidgeObjective_def, fillVec_add, fillVec_subVec_of_subset hs,
    inner_fillVec_right, norm_fillVec] using
    ridgeObjective_sub_lower_bound hn hα hτ X Y β₀ ε hY (fillVec s w)

/-- Curvature lower bound around `restrictedPosteriorMode` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem restrictedRidgeObjective_mode_curvature_lower (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p))
    (v : EuclideanSpace ℝ s) :
    (Real.sqrt (1 + α⁻¹ ^ 2) / 2) * ∑ i : Fin n,
        (1 + 2 * α⁻¹ ^ 2 * (Y i - ⟪subVec s (X i), restrictedPosteriorMode α τ_sq X Y s⟫) ^ 2 +
            2 * α⁻¹ ^ 2 * ⟪subVec s (X i), v⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
          ⟪subVec s (X i), v⟫ ^ 2 + τ_sq * ‖v‖ ^ 2 ≤
      (n : ℝ) * α *
        (restrictedRidgeObjective α τ_sq X Y s (restrictedPosteriorMode α τ_sq X Y s + v) -
          restrictedRidgeObjective α τ_sq X Y s (restrictedPosteriorMode α τ_sq X Y s)) := by
  have hmin := isMinOn_restrictedPosteriorMode hn hα hτ X Y s
  rw [restrictedRidgeObjective_eq_gen] at hmin ⊢
  exact (genRidgeObj_mode_taylor hn hα (fun i ↦ subVec s (X i)) Y hmin v).1

/-- Quadratic lower bound around `ridgePosteriorMode` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem ridgeObjective_mode_quadratic_lower (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    τ_sq * ‖v‖ ^ 2 ≤ (n : ℝ) * α *
      (ridgeObjective α τ_sq X Y (ridgePosteriorMode α τ_sq X Y + v) -
        ridgeObjective α τ_sq X Y (ridgePosteriorMode α τ_sq X Y)) := by
  have hmin := isMinOn_ridgePosteriorMode hn hα hτ X Y
  rw [ridgeObjective_eq_gen] at hmin ⊢; exact (genRidgeObj_mode_taylor hn hα X Y hmin v).2.1

/-- Quadratic upper bound around `ridgePosteriorMode` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem ridgeObjective_mode_quadratic_upper (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (n : ℝ) * α * (ridgeObjective α τ_sq X Y (ridgePosteriorMode α τ_sq X Y + v) -
        ridgeObjective α τ_sq X Y (ridgePosteriorMode α τ_sq X Y)) ≤
      (Real.sqrt (1 + α⁻¹ ^ 2) / 2) * (∑ i : Fin n, ⟪X i, v⟫ ^ 2) + τ_sq * ‖v‖ ^ 2 := by
  have hmin := isMinOn_ridgePosteriorMode hn hα hτ X Y
  rw [ridgeObjective_eq_gen] at hmin ⊢; exact (genRidgeObj_mode_taylor hn hα X Y hmin v).2.2

/-- Quadratic lower bound around `restrictedPosteriorMode` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem restrictedRidgeObjective_mode_quadratic_lower (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p))
    (v : EuclideanSpace ℝ s) :
    τ_sq * ‖v‖ ^ 2 ≤ (n : ℝ) * α *
      (restrictedRidgeObjective α τ_sq X Y s (restrictedPosteriorMode α τ_sq X Y s + v) -
        restrictedRidgeObjective α τ_sq X Y s (restrictedPosteriorMode α τ_sq X Y s)) := by
  have hmin := isMinOn_restrictedPosteriorMode hn hα hτ X Y s
  rw [restrictedRidgeObjective_eq_gen] at hmin ⊢
  exact (genRidgeObj_mode_taylor hn hα (fun i ↦ subVec s (X i)) Y hmin v).2.1

/-- Quadratic upper bound around `restrictedPosteriorMode` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem restrictedRidgeObjective_mode_quadratic_upper (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p))
    (v : EuclideanSpace ℝ s) :
    (n : ℝ) * α *
        (restrictedRidgeObjective α τ_sq X Y s (restrictedPosteriorMode α τ_sq X Y s + v) -
          restrictedRidgeObjective α τ_sq X Y s (restrictedPosteriorMode α τ_sq X Y s)) ≤
      (Real.sqrt (1 + α⁻¹ ^ 2) / 2) * (∑ i : Fin n, ⟪subVec s (X i), v⟫ ^ 2) + τ_sq * ‖v‖ ^ 2 := by
  have hmin := isMinOn_restrictedPosteriorMode hn hα hτ X Y s
  rw [restrictedRidgeObjective_eq_gen] at hmin ⊢
  exact (genRidgeObj_mode_taylor hn hα (fun i ↦ subVec s (X i)) Y hmin v).2.2

end TaylorBounds

/-! ### 5. Generalized posterior probability, Gaussian integral, and integral-ratio API -/

private lemma exp_neg_mul_norm_sq_eq_prod {ι : Type*} [Fintype ι] (a : ℝ)
    (v : EuclideanSpace ℝ ι) : Real.exp (-a * ‖v‖ ^ 2) = ∏ i : ι, Real.exp (-a * (v i) ^ 2) := by
  have hnorm : ‖v‖ ^ 2 = ∑ i : ι, (v i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm, Finset.mul_sum, ← Real.exp_sum]

/-- Integrability of $\exp(-a\|v\|^2)$ on `EuclideanSpace ℝ ι` (`0 < a`). -/
theorem integrable_exp_neg_mul_norm_sq {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : EuclideanSpace ℝ ι ↦ Real.exp (-a * ‖v‖ ^ 2)) MeasureTheory.volume := by
  have hpi : Integrable (fun x : ι → ℝ ↦ ∏ i : ι, Real.exp (-a * (x i) ^ 2))
      MeasureTheory.volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ha
  let e := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  have hmp : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  exact ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hpi).congr
    (Filter.Eventually.of_forall fun v ↦ (exp_neg_mul_norm_sq_eq_prod a v).symm)

/-- Multivariate Gaussian integral $\int \exp(-a\|v\|^2)\,dv = (\pi / a)^{|\iota|/2}$ (`0 < a`). -/
theorem integral_exp_neg_mul_norm_sq {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) :
    ∫ v : EuclideanSpace ℝ ι, Real.exp (-a * ‖v‖ ^ 2) =
      (Real.pi / a) ^ ((Fintype.card ι : ℝ) / 2) := by
  let e := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  have hmp : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  calc ∫ v : EuclideanSpace ℝ ι, Real.exp (-a * ‖v‖ ^ 2)
      = ∫ v : EuclideanSpace ℝ ι, ∏ i : ι, Real.exp (-a * (e v i) ^ 2) :=
          integral_congr_ae (Filter.Eventually.of_forall fun v ↦ exp_neg_mul_norm_sq_eq_prod a v)
    _ = ∫ x : ι → ℝ, ∏ i : ι, Real.exp (-a * (x i) ^ 2) :=
          hmp.integral_comp e.measurableEmbedding (fun x ↦ ∏ i : ι, Real.exp (-a * (x i) ^ 2))
    _ = (∫ t : ℝ, Real.exp (-a * t ^ 2)) ^ Fintype.card ι :=
          MeasureTheory.integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-a * t ^ 2))
    _ = (Real.pi / a) ^ ((Fintype.card ι : ℝ) / 2) := by
          rw [integral_gaussian a, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_mul (div_nonneg Real.pi_pos.le ha.le)]
          congr 1; ring

/-- Scaling $n\alpha Q_\alpha(\beta) = n H_\alpha(\beta) + \tau^2\|\beta\|^2$ (`1 ≤ n`, `0 < α`). -/
theorem mul_ridgeObjective_eq {n p : ℕ} {α : ℝ} (hn : 1 ≤ n) (hα : 0 < α) (τ_sq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    (n : ℝ) * α * ridgeObjective α τ_sq X Y β =
      (n : ℝ) * sphEmpiricalLoss α X Y β + τ_sq * ‖β‖ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  rw [ridgeObjective_def]; field_simp [hn_ne, hα.ne']

private lemma integrable_and_pos_genRidgeObj {n : ℕ} {ι : Type*} [Fintype ι] {α τ_sq : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq) (Z : Fin n → EuclideanSpace ℝ ι) (Y : Fin n → ℝ) :
    Integrable (fun b ↦ Real.exp (-(n : ℝ) * α * genRidgeObj α τ_sq Z Y b)) MeasureTheory.volume ∧
      0 < ∫ b, Real.exp (-(n : ℝ) * α * genRidgeObj α τ_sq Z Y b) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have hcont : Continuous (fun b ↦ Real.exp (-(n : ℝ) * α * genRidgeObj α τ_sq Z Y b)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_genRidgeObj hα Z Y))
  have hint : Integrable (fun b ↦ Real.exp (-(n : ℝ) * α * genRidgeObj α τ_sq Z Y b))
      MeasureTheory.volume := by
    refine (integrable_exp_neg_mul_norm_sq hτ).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun b ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; refine Real.exp_le_exp.mpr ?_
    have heq : (n : ℝ) * α * genRidgeObj α τ_sq Z Y b =
        (∑ i : Fin n, sphLoss α (Y i - ⟪Z i, b⟫)) + τ_sq * ‖b‖ ^ 2 := by
      dsimp [genRidgeObj]; field_simp [hn_ne, hα.ne']
    have hnn : 0 ≤ ∑ i : Fin n, sphLoss α (Y i - ⟪Z i, b⟫) :=
      Finset.sum_nonneg fun _ _ ↦ sphLoss_nonneg hα.le _
    linarith
  have hpart := ProbabilityTheory.gibbsPartition_pos
    (ψ₀ := (MeasureTheory.volume : Measure (EuclideanSpace ℝ ι)))
    (Φ := fun b ↦ (n : ℝ) * α * genRidgeObj α τ_sq Z Y b) (by simpa [neg_mul] using hint)
  rw [ProbabilityTheory.gibbsPartition_eq_integral,
    show (fun θ ↦ Real.exp (-((n : ℝ) * α * genRidgeObj α τ_sq Z Y θ))) =
      fun b ↦ Real.exp (-(n : ℝ) * α * genRidgeObj α τ_sq Z Y b) from
        funext fun _ ↦ by ring_nf] at hpart
  exact ⟨hint, hpart⟩

section RidgePosteriorAPI
variable {n p : ℕ} {α τ_sq : ℝ}

/-- Integrability of $\exp(-n\alpha Q_\alpha(\beta))$ (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem integrable_exp_neg_ridgeObjective (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    Integrable (fun β ↦ Real.exp (-(n : ℝ) * α * ridgeObjective α τ_sq X Y β))
      MeasureTheory.volume := by
  simp_rw [ridgeObjective_eq_gen]; exact (integrable_and_pos_genRidgeObj hn hα hτ X Y).1

/-- Positivity $\int \exp(-n\alpha Q_\alpha(\beta))\,d\beta > 0$ (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem integral_exp_neg_ridgeObjective_pos (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    0 < ∫ β, Real.exp (-(n : ℝ) * α * ridgeObjective α τ_sq X Y β) := by
  simp_rw [ridgeObjective_eq_gen]; exact (integrable_and_pos_genRidgeObj hn hα hτ X Y).2

/-- Integrability of $\exp(-n\alpha Q_\alpha(\beta_s))$ (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem integrable_exp_neg_restrictedRidgeObjective (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    Integrable (fun b : EuclideanSpace ℝ s ↦
      Real.exp (-(n : ℝ) * α * restrictedRidgeObjective α τ_sq X Y s b)) MeasureTheory.volume := by
  simp_rw [restrictedRidgeObjective_eq_gen]
  exact (integrable_and_pos_genRidgeObj hn hα hτ (fun i ↦ subVec s (X i)) Y).1

/-- Strict positivity of restricted normalizing integral (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem integral_exp_neg_restrictedRidgeObjective_pos (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    0 < ∫ b : EuclideanSpace ℝ s,
      Real.exp (-(n : ℝ) * α * restrictedRidgeObjective α τ_sq X Y s b) := by
  simp_rw [restrictedRidgeObjective_eq_gen]
  exact (integrable_and_pos_genRidgeObj hn hα hτ (fun i ↦ subVec s (X i)) Y).2

/-- `ridgePosterior α τ_sq X Y` is a probability measure (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem isProbabilityMeasure_ridgePosterior (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    IsProbabilityMeasure (ridgePosterior α τ_sq X Y) := by
  rw [ridgePosterior_def]; refine ProbabilityTheory.isProbabilityMeasure_gibbsPosterior ?_
  refine (integrable_exp_neg_ridgeObjective hn hα hτ X Y).congr (Filter.Eventually.of_forall ?_)
  intro β; dsimp only; rw [← mul_ridgeObjective_eq hn hα τ_sq X Y β]; ring_nf

/-- Integral-ratio formula for `(ridgePosterior ...).real S` (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem ridgePosterior_real_eq_integral_ratio (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin p))} (hS : MeasurableSet S) :
    (ridgePosterior α τ_sq X Y).real S =
      (∫ β in S, Real.exp (-(n : ℝ) * α * ridgeObjective α τ_sq X Y β)) /
        (∫ β, Real.exp (-(n : ℝ) * α * ridgeObjective α τ_sq X Y β)) := by
  let Φ : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun β ↦ (n : ℝ) * sphEmpiricalLoss α X Y β + τ_sq * ‖β‖ ^ 2
  have hexp : (fun β ↦ Real.exp (-Φ β)) =
      fun β ↦ Real.exp (-(n : ℝ) * α * ridgeObjective α τ_sq X Y β) := by
    ext β; dsimp only [Φ]; rw [← mul_ridgeObjective_eq hn hα τ_sq X Y β]; ring_nf
  have hint : Integrable (fun β ↦ Real.exp (-Φ β)) MeasureTheory.volume :=
    hexp.symm ▸ integrable_exp_neg_ridgeObjective hn hα hτ X Y
  have hZ : 0 < ProbabilityTheory.gibbsPartition MeasureTheory.volume Φ :=
    ProbabilityTheory.gibbsPartition_pos hint
  have hd_int : Integrable (ProbabilityTheory.gibbsDensity MeasureTheory.volume Φ)
      (MeasureTheory.volume.restrict S) := by
    rw [ProbabilityTheory.gibbsDensity_def, ProbabilityTheory.weightedGibbsDensity_def]
    exact (hint.congr (Filter.Eventually.of_forall fun _ ↦ by simp)).restrict.const_mul _
  have hd_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict S]
      ProbabilityTheory.gibbsDensity MeasureTheory.volume Φ :=
    Filter.Eventually.of_forall fun β ↦ by
      rw [ProbabilityTheory.gibbsDensity_apply]
      exact mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_nonneg _)
  rw [measureReal_def, ridgePosterior_def, ProbabilityTheory.gibbsPosterior_apply _ _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hd_int hd_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hd_nn)]
  simp_rw [ProbabilityTheory.gibbsDensity_apply]
  rw [integral_const_mul, ProbabilityTheory.gibbsPartition_eq_integral, hexp, inv_mul_eq_div]

/-- Two-reference shifted integral-ratio representation (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem ridgePosterior_real_eq_two_ref_integral_ratio (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (β₁ β₂ : EuclideanSpace ℝ (Fin p))
    {S : Set (EuclideanSpace ℝ (Fin p))} (hS : MeasurableSet S) :
    (ridgePosterior α τ_sq X Y).real S =
      Real.exp ((n : ℝ) * α * (ridgeObjective α τ_sq X Y β₂ - ridgeObjective α τ_sq X Y β₁)) *
        ((∫ β in S, Real.exp (-(n : ℝ) * α *
            (ridgeObjective α τ_sq X Y β - ridgeObjective α τ_sq X Y β₁))) /
          (∫ β, Real.exp (-(n : ℝ) * α *
            (ridgeObjective α τ_sq X Y β - ridgeObjective α τ_sq X Y β₂)))) := by
  have hsh : ∀ (μ : Measure (EuclideanSpace ℝ (Fin p))) (β_r : EuclideanSpace ℝ (Fin p)),
      (∫ β, Real.exp (-(n : ℝ) * α * ridgeObjective α τ_sq X Y β) ∂μ) =
        Real.exp (-(n : ℝ) * α * ridgeObjective α τ_sq X Y β_r) * ∫ β, Real.exp (-(n : ℝ) * α *
          (ridgeObjective α τ_sq X Y β - ridgeObjective α τ_sq X Y β_r)) ∂μ := fun μ β_r ↦ by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun β ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hexp : Real.exp ((n : ℝ) * α * (ridgeObjective α τ_sq X Y β₂ -
        ridgeObjective α τ_sq X Y β₁)) = Real.exp (-(n : ℝ) * α * ridgeObjective α τ_sq X Y β₁) /
        Real.exp (-(n : ℝ) * α * ridgeObjective α τ_sq X Y β₂) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [ridgePosterior_real_eq_integral_ratio hn hα hτ X Y hS, hsh _ β₁, hsh _ β₂, hexp]
  field_simp [Real.exp_ne_zero]

/-- Single-reference shifted integral-ratio representation (`1 ≤ n`, `0 < α`, `0 < τ_sq`). -/
theorem ridgePosterior_real_eq_shifted_integral_ratio (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (β_ref : EuclideanSpace ℝ (Fin p))
    {S : Set (EuclideanSpace ℝ (Fin p))} (hS : MeasurableSet S) :
    (ridgePosterior α τ_sq X Y).real S =
      (∫ β in S, Real.exp (-(n : ℝ) * α *
          (ridgeObjective α τ_sq X Y β - ridgeObjective α τ_sq X Y β_ref))) /
        (∫ β, Real.exp (-(n : ℝ) * α *
          (ridgeObjective α τ_sq X Y β - ridgeObjective α τ_sq X Y β_ref))) := by
  simpa using ridgePosterior_real_eq_two_ref_integral_ratio hn hα hτ X Y β_ref β_ref hS

end RidgePosteriorAPI

/-- Recentered Laplace-expansion form of `spikeSlabPatternWeight` around any `b_ref`. -/
theorem spikeSlabPatternWeight_eq_exp_mul_shifted_integral {n p : ℕ} (α τ q : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p))
    (b_ref : EuclideanSpace ℝ s) :
    spikeSlabPatternWeight α τ q X Y s =
      (q * τ / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ s.card *
        Real.exp (-(n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) X Y s b_ref) *
        ∫ v : EuclideanSpace ℝ s, Real.exp (-(n : ℝ) * α *
          (restrictedRidgeObjective α (τ ^ 2) X Y s (b_ref + v) -
            restrictedRidgeObjective α (τ ^ 2) X Y s b_ref)) := by
  rw [spikeSlabPatternWeight_def, mul_assoc]; congr 1
  rw [← integral_add_left_eq_self
    (fun b ↦ Real.exp (-(n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) X Y s b)) b_ref,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [← Real.exp_add]; congr 1; ring

private lemma measure_sum_apply {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (μ : ι → Measure α) (E : Set α) : (∑ i ∈ I, μ i) E = ∑ i ∈ I, μ i E := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih => simp [Finset.sum_insert ha, ih]

section SpikeSlabPosteriorAPI
variable {n p : ℕ} {α τ q : ℝ}

/-- Positivity of `spikeSlabPatternWeight α τ q X Y s` (`1 ≤ n`, `0 < α`, `0 < τ`, `0 < q < 1`). -/
theorem spikeSlabPatternWeight_pos (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ) (hq0 : 0 < q)
    (hq1 : q < 1) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    0 < spikeSlabPatternWeight α τ q X Y s := by
  rw [spikeSlabPatternWeight_def]
  exact mul_pos (pow_pos (div_pos (mul_pos hq0 hτ)
    (mul_pos (sub_pos.mpr hq1) (Real.sqrt_pos.mpr Real.two_pi_pos))) _)
    (integral_exp_neg_restrictedRidgeObjective_pos hn hα (sq_pos_of_pos hτ) X Y s)

/-- Posterior odds ratio `spikeSlabProbOn 𝒜 s / spikeSlabProbOn 𝒜 s₀` equals the weight ratio. -/
theorem spikeSlabProbOn_div_eq_weight_div {𝒜 : Finset (Finset (Fin p))} (hn : 1 ≤ n) (hα : 0 < α)
    (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q < 1) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    {s s₀ : Finset (Fin p)} (hs : s ∈ 𝒜) (hs₀ : s₀ ∈ 𝒜) :
    spikeSlabProbOn 𝒜 α τ q X Y s / spikeSlabProbOn 𝒜 α τ q X Y s₀ =
      spikeSlabPatternWeight α τ q X Y s / spikeSlabPatternWeight α τ q X Y s₀ := by
  simp only [spikeSlabProbOn_def, hs, hs₀, ↓reduceIte]
  have hsum := Finset.sum_pos (fun s' _ ↦ spikeSlabPatternWeight_pos hn hα hτ hq0 hq1 X Y s')
    ⟨s, hs⟩
  field_simp [hsum.ne', (spikeSlabPatternWeight_pos hn hα hτ hq0 hq1 X Y s₀).ne']

/-- Nonnegativity of `spikeSlabProbOn 𝒜 α τ q X Y s` (`1 ≤ n`, `0 < α`, `0 < τ`, `0 < q < 1`). -/
theorem spikeSlabProbOn_nonneg (𝒜 : Finset (Finset (Fin p))) (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ)
    (hq0 : 0 < q) (hq1 : q < 1) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (s : Finset (Fin p)) : 0 ≤ spikeSlabProbOn 𝒜 α τ q X Y s := by
  rw [spikeSlabProbOn_def]; split_ifs with hs
  · exact div_nonneg (spikeSlabPatternWeight_pos hn hα hτ hq0 hq1 X Y s).le
      (Finset.sum_nonneg fun s' _ ↦ (spikeSlabPatternWeight_pos hn hα hτ hq0 hq1 X Y s').le)
  · exact le_rfl

/-- Upper bound `spikeSlabProbOn 𝒜 α τ q X Y s ≤ 1` (`1 ≤ n`, `0 < α`, `0 < τ`, `0 < q < 1`). -/
theorem spikeSlabProbOn_le_one (𝒜 : Finset (Finset (Fin p))) (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ)
    (hq0 : 0 < q) (hq1 : q < 1) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (s : Finset (Fin p)) : spikeSlabProbOn 𝒜 α τ q X Y s ≤ 1 := by
  rw [spikeSlabProbOn_def]; split_ifs with hs
  · rw [div_le_one (Finset.sum_pos
      (fun s' _ ↦ spikeSlabPatternWeight_pos hn hα hτ hq0 hq1 X Y s') ⟨s, hs⟩)]
    exact Finset.single_le_sum
      (fun s' _ ↦ (spikeSlabPatternWeight_pos hn hα hτ hq0 hq1 X Y s').le) hs
  · exact zero_le_one

/-- Normalization `∑ s ∈ 𝒜, spikeSlabProbOn 𝒜 α τ q X Y s = 1` (`𝒜.Nonempty`). -/
theorem sum_spikeSlabProbOn {𝒜 : Finset (Finset (Fin p))} (h𝒜 : 𝒜.Nonempty) (hn : 1 ≤ n)
    (hα : 0 < α) (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q < 1) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) : ∑ s ∈ 𝒜, spikeSlabProbOn 𝒜 α τ q X Y s = 1 := by
  have hsum := Finset.sum_pos (fun s' _ ↦ spikeSlabPatternWeight_pos hn hα hτ hq0 hq1 X Y s') h𝒜
  rw [show ∑ s ∈ 𝒜, spikeSlabProbOn 𝒜 α τ q X Y s = (∑ s ∈ 𝒜, spikeSlabPatternWeight α τ q X Y s) /
      (∑ s' ∈ 𝒜, spikeSlabPatternWeight α τ q X Y s') by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s hs ↦ by simp [spikeSlabProbOn_def, hs],
    div_self hsum.ne']

/-- `spikeSlabPosteriorOn 𝒜 α τ q X Y` is a probability measure (`𝒜.Nonempty`). -/
theorem isProbabilityMeasure_spikeSlabPosteriorOn {𝒜 : Finset (Finset (Fin p))} (h𝒜 : 𝒜.Nonempty)
    (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q < 1)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    IsProbabilityMeasure (spikeSlabPosteriorOn 𝒜 α τ q X Y) := by
  refine ⟨?_⟩; rw [spikeSlabPosteriorOn_def, measure_sum_apply]
  have ht : ∀ s ∈ 𝒜, (ENNReal.ofReal (spikeSlabProbOn 𝒜 α τ q X Y s) • Measure.dirac s) Set.univ =
      ENNReal.ofReal (spikeSlabProbOn 𝒜 α τ q X Y s) := fun s _ ↦ by
    rw [smul_apply, Measure.dirac_apply_of_mem trivial, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl ht,
    ← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ spikeSlabProbOn_nonneg 𝒜 hn hα hτ hq0 hq1 X Y s,
    sum_spikeSlabProbOn h𝒜 hn hα hτ hq0 hq1 X Y, ENNReal.ofReal_one]

/-- Finite-sum formula for `(spikeSlabPosteriorOn 𝒜 α τ q X Y).real E` (`1 ≤ n`, `0 < α`, `0 < τ`,
`0 < q`, `q < 1`). -/
theorem spikeSlabPosteriorOn_real_apply (𝒜 : Finset (Finset (Fin p))) (hn : 1 ≤ n) (hα : 0 < α)
    (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q < 1) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (E : Set (Finset (Fin p))) :
    (spikeSlabPosteriorOn 𝒜 α τ q X Y).real E =
      ∑ s ∈ 𝒜, E.indicator (spikeSlabProbOn 𝒜 α τ q X Y) s := by
  rw [measureReal_def, spikeSlabPosteriorOn_def, measure_sum_apply]
  have hnn := fun s : Finset (Fin p) ↦ spikeSlabProbOn_nonneg 𝒜 hn hα hτ hq0 hq1 X Y s
  have ht : ∀ s ∈ 𝒜, (ENNReal.ofReal (spikeSlabProbOn 𝒜 α τ q X Y s) • Measure.dirac s) E =
      ENNReal.ofReal (E.indicator (spikeSlabProbOn 𝒜 α τ q X Y) s) := fun s _ ↦ by
    rw [smul_apply, Measure.dirac_apply s E, smul_eq_mul]
    by_cases hs : s ∈ E <;> simp [hs]
  have hinn : ∀ s ∈ 𝒜, 0 ≤ E.indicator (spikeSlabProbOn 𝒜 α τ q X Y) s :=
    fun s _ ↦ Set.indicator_nonneg (fun s' _ ↦ hnn s') s
  rw [Finset.sum_congr rfl ht, ← ENNReal.ofReal_sum_of_nonneg hinn,
    ENNReal.toReal_ofReal (Finset.sum_nonneg hinn)]

/-- Singleton mass `(spikeSlabPosteriorOn 𝒜 α τ q X Y).real {s} = spikeSlabProbOn 𝒜 α τ q X Y s`. -/
theorem spikeSlabPosteriorOn_real_singleton (𝒜 : Finset (Finset (Fin p))) (hn : 1 ≤ n)
    (hα : 0 < α) (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q < 1) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    (spikeSlabPosteriorOn 𝒜 α τ q X Y).real {s} = spikeSlabProbOn 𝒜 α τ q X Y s := by
  classical
  rw [spikeSlabPosteriorOn_real_apply 𝒜 hn hα hτ hq0 hq1 X Y {s}]
  by_cases hs : s ∈ 𝒜
  · rw [Finset.sum_eq_single s (fun s' _ hs' ↦ Set.indicator_of_notMem (by simpa using hs') _)
      (fun hns ↦ absurd hs hns), Set.indicator_of_mem (Set.mem_singleton s)]
  · rw [Finset.sum_eq_zero fun s' hs' ↦ Set.indicator_of_notMem
      (by simpa using show s' ≠ s from fun h ↦ hs (h ▸ hs')) _]
    simp [spikeSlabProbOn_def, hs]

end SpikeSlabPosteriorAPI
end Papers.arxiv_2412_05673
