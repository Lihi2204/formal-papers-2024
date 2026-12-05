module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola,
   Jean-Christophe Pesquet, Krzysztof Rutkowski, "Outer Approximation Scheme for Weakly Convex
   Constrained Optimization Problems", arXiv:2409.14895, https://arxiv.org/abs/2409.14895v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2409_14895.OuterApproximation
public import Papers.arxiv_2409_14895.Reformulation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Application: Multiclass Neyman–Pearson Classification

Formalizes the Multiclass Neyman–Pearson Classification problem (`Section 10.1`), logistic loss
derivatives and exact weak-convexity modulus, Remark  gradient and
Hessian bounds, and minimum-norm reformulation via `Reformulation`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2409_14895.logisticLoss`, `Papers.arxiv_2409_14895.logisticLossDeriv`,
  `Papers.arxiv_2409_14895.logisticLossDeriv2`,
  `Papers.arxiv_2409_14895.logisticLossDeriv3`,
  `Papers.arxiv_2409_14895.logisticWeakConvModulus`,
  `Papers.arxiv_2409_14895.neg_logisticWeakConvModulus_le_deriv2`,
  `Papers.arxiv_2409_14895.logisticLossDeriv2_log_two_sub_sqrt_three`,
  `Papers.arxiv_2409_14895.isWeaklyConvex_logisticLoss`: logistic loss, derivatives up to
  order three, exact global minimum `-1 / (6 * √3)` of `ψ''` attained at `log (2 - √3)`, and
  weak convexity of `ψ`.
* `Papers.arxiv_2409_14895.mnpcPairVec`, `Papers.arxiv_2409_14895.mnpcClassLoss`,
  `Papers.arxiv_2409_14895.mnpcWeakConvModulus`,
  `Papers.arxiv_2409_14895.mnpcClassLossGrad`, `Papers.arxiv_2409_14895.mnpcClassLossHess`,
  `Papers.arxiv_2409_14895.hasGradientAt_mnpcClassLoss`,
  `Papers.arxiv_2409_14895.hasFDerivAt_gradient_mnpcClassLoss`,
  `Papers.arxiv_2409_14895.hasDerivAt_mnpcClassLoss_directional_deriv2`,
  `Papers.arxiv_2409_14895.isWeaklyConvex_mnpcClassLoss`,
  `Papers.arxiv_2409_14895.mnpcConstraint`, `Papers.arxiv_2409_14895.mnpcFeasible`,
  `Papers.arxiv_2409_14895.mnpcNormBound`,
  `Papers.arxiv_2409_14895.mem_p0SolutionSet_mnpc_iff_exists_isMinOn_mnpcRefor`:
  MNPC gradient, Hessian, weak-convexity modulus, norm bound, and equivalence between `(NPC)` and
  `(NPC')`.

## Source correspondence

Formalizes Section 10.1 (`CopyWeakConv.tex:2378-2526`) of
`CopyWeakConv.tex` (`arXiv:2409.14895v1`):
* Multiclass Neyman–Pearson Classification , logistic loss derivatives
  and modulus `ρ_ψ = 1 / (6 √3)`, Remark , norm bound , and reformulation
  .
  (The minor slip writing `ψ''(2 - √3)` for `ψ''(log(2 - √3))` in `CopyWeakConv.tex:2422` is
  normalized silently.)
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace Gradient

namespace Papers.arxiv_2409_14895

/-! ### Private Algebraic Helpers -/

section Helpers

private lemma norm_convex_combo_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

private lemma two_sub_sqrt_three_pos : 0 < 2 - Real.sqrt 3 := by
  have hsq : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma logistic_cubic_identity (t : ℝ) :
    (1 + t) ^ 3 + 6 * Real.sqrt 3 * (t * (t - 1)) =
      (t - (2 - Real.sqrt 3)) ^ 2 * (t + 7 + 4 * Real.sqrt 3) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hs]
  linear_combination -(9 * t - 9) * hs - 4 * hs3

end Helpers

/-! ### Logistic Loss and Exact Weak-Convexity Modulus -/

section LogisticLoss

/-- Logistic loss `ψ(ξ) = (1 + exp ξ)⁻¹`. -/
def logisticLoss (ξ : ℝ) : ℝ := (1 + Real.exp ξ)⁻¹

/-- Definitional unfolding of `logisticLoss`. -/
theorem logisticLoss_def : logisticLoss = fun ξ ↦ (1 + Real.exp ξ)⁻¹ := by rfl

/-- Pointwise evaluation of `logisticLoss`. -/
@[simp]
theorem logisticLoss_apply (ξ : ℝ) : logisticLoss ξ = (1 + Real.exp ξ)⁻¹ := by rfl

/-- First derivative `ψ'(ξ) = -exp ξ * (1 + exp ξ)⁻¹ ^ 2`. -/
def logisticLossDeriv (ξ : ℝ) : ℝ := -Real.exp ξ * (1 + Real.exp ξ)⁻¹ ^ 2

/-- Definitional unfolding of `logisticLossDeriv`. -/
theorem logisticLossDeriv_def :
    logisticLossDeriv = fun ξ ↦ -Real.exp ξ * (1 + Real.exp ξ)⁻¹ ^ 2 := by rfl

/-- Pointwise evaluation of `logisticLossDeriv`. -/
@[simp]
theorem logisticLossDeriv_apply (ξ : ℝ) :
    logisticLossDeriv ξ = -Real.exp ξ * (1 + Real.exp ξ)⁻¹ ^ 2 := by rfl

/-- Second derivative `ψ''(ξ) = exp ξ * (exp ξ - 1) * (1 + exp ξ)⁻¹ ^ 3`. -/
def logisticLossDeriv2 (ξ : ℝ) : ℝ :=
  Real.exp ξ * (Real.exp ξ - 1) * (1 + Real.exp ξ)⁻¹ ^ 3

/-- Definitional unfolding of `logisticLossDeriv2`. -/
theorem logisticLossDeriv2_def :
    logisticLossDeriv2 = fun ξ ↦ Real.exp ξ * (Real.exp ξ - 1) * (1 + Real.exp ξ)⁻¹ ^ 3 := by rfl

/-- Pointwise evaluation of `logisticLossDeriv2`. -/
@[simp]
theorem logisticLossDeriv2_apply (ξ : ℝ) :
    logisticLossDeriv2 ξ = Real.exp ξ * (Real.exp ξ - 1) * (1 + Real.exp ξ)⁻¹ ^ 3 := by rfl

/-- Third derivative `ψ'''(ξ) = -exp ξ * (exp (2 * ξ) - 4 * exp ξ + 1) * (1 + exp ξ)⁻¹ ^ 4`. -/
def logisticLossDeriv3 (ξ : ℝ) : ℝ :=
  -Real.exp ξ * (Real.exp (2 * ξ) - 4 * Real.exp ξ + 1) * (1 + Real.exp ξ)⁻¹ ^ 4

/-- Definitional unfolding of `logisticLossDeriv3`. -/
theorem logisticLossDeriv3_def :
    logisticLossDeriv3 =
      fun ξ ↦ -Real.exp ξ * (Real.exp (2 * ξ) - 4 * Real.exp ξ + 1) * (1 + Real.exp ξ)⁻¹ ^ 4 := by
  rfl

/-- Pointwise evaluation of `logisticLossDeriv3`. -/
@[simp]
theorem logisticLossDeriv3_apply (ξ : ℝ) :
    logisticLossDeriv3 ξ =
      -Real.exp ξ * (Real.exp (2 * ξ) - 4 * Real.exp ξ + 1) * (1 + Real.exp ξ)⁻¹ ^ 4 := by rfl

/-- Exact weak-convexity modulus `ρ_ψ = 1 / (6 * √3)` of the logistic loss `ψ`. -/
def logisticWeakConvModulus : ℝ := 1 / (6 * Real.sqrt 3)

/-- Definitional unfolding of `logisticWeakConvModulus`. -/
theorem logisticWeakConvModulus_def : logisticWeakConvModulus = 1 / (6 * Real.sqrt 3) := by rfl

/-- Positivity of `logisticWeakConvModulus`. -/
theorem logisticWeakConvModulus_pos : 0 < logisticWeakConvModulus := by
  rw [logisticWeakConvModulus_def]; positivity

/-- Positivity of the logistic loss `ψ(ξ) > 0` for all `ξ : ℝ`. -/
theorem logisticLoss_pos (ξ : ℝ) : 0 < logisticLoss ξ := by
  rw [logisticLoss_apply]; exact inv_pos.mpr (by linarith [Real.exp_pos ξ])

/-- Nonnegativity of the logistic loss `ψ(ξ) ≥ 0` for all `ξ : ℝ`. -/
theorem logisticLoss_nonneg (ξ : ℝ) : 0 ≤ logisticLoss ξ := (logisticLoss_pos ξ).le

/-- First derivative formula for `logisticLoss`. -/
theorem hasDerivAt_logisticLoss (ξ : ℝ) :
    HasDerivAt logisticLoss (logisticLossDeriv ξ) ξ := by
  have hpos : 1 + Real.exp ξ ≠ 0 := by linarith [Real.exp_pos ξ]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp ξ) ξ := by
    simpa using (Real.hasDerivAt_exp ξ).const_add 1
  have h2 := h1.inv hpos
  rw [logisticLoss_def, logisticLossDeriv_apply]
  convert h2 using 1
  field_simp [hpos]

/-- Second derivative formula for `logisticLoss`. -/
theorem hasDerivAt_logisticLossDeriv (ξ : ℝ) :
    HasDerivAt logisticLossDeriv (logisticLossDeriv2 ξ) ξ := by
  have hpos : 1 + Real.exp ξ ≠ 0 := by linarith [Real.exp_pos ξ]
  have h1 : HasDerivAt (fun x : ℝ ↦ -Real.exp x) (-Real.exp ξ) ξ :=
    (Real.hasDerivAt_exp ξ).neg
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp x)⁻¹)
      (-Real.exp ξ / (1 + Real.exp ξ) ^ 2) ξ :=
    ((Real.hasDerivAt_exp ξ).const_add 1).inv hpos
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp x)⁻¹ ^ 2)
      (2 * (1 + Real.exp ξ)⁻¹ * (-Real.exp ξ / (1 + Real.exp ξ) ^ 2)) ξ := by
    simpa [Nat.cast_ofNat] using hden.fun_pow 2
  rw [logisticLossDeriv_def, logisticLossDeriv2_apply]
  convert h1.fun_mul h2 using 1
  field_simp [hpos]
  ring

/-- Third derivative formula for `logisticLoss`. -/
theorem hasDerivAt_logisticLossDeriv2 (ξ : ℝ) :
    HasDerivAt logisticLossDeriv2 (logisticLossDeriv3 ξ) ξ := by
  have hpos : 1 + Real.exp ξ ≠ 0 := by linarith [Real.exp_pos ξ]
  have ha : HasDerivAt (fun x : ℝ ↦ Real.exp x * (Real.exp x - 1))
      (Real.exp ξ * (Real.exp ξ - 1) + Real.exp ξ * Real.exp ξ) ξ := by
    simpa using (Real.hasDerivAt_exp ξ).fun_mul ((Real.hasDerivAt_exp ξ).sub_const 1)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp x)⁻¹)
      (-Real.exp ξ / (1 + Real.exp ξ) ^ 2) ξ :=
    ((Real.hasDerivAt_exp ξ).const_add 1).inv hpos
  have hb : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp x)⁻¹ ^ 3)
      (3 * (1 + Real.exp ξ)⁻¹ ^ 2 * (-Real.exp ξ / (1 + Real.exp ξ) ^ 2)) ξ := by
    simpa [Nat.cast_ofNat] using hden.fun_pow 3
  rw [logisticLossDeriv2_def, logisticLossDeriv3_apply]
  convert ha.fun_mul hb using 1
  have h2ξ : Real.exp (2 * ξ) = Real.exp ξ ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [h2ξ]
  field_simp [hpos]
  ring

/-- Exact global lower bound `-1 / (6 * √3) ≤ ψ''(ξ)` for all `ξ : ℝ`. -/
theorem neg_logisticWeakConvModulus_le_deriv2 (ξ : ℝ) :
    -logisticWeakConvModulus ≤ logisticLossDeriv2 ξ := by
  rw [logisticWeakConvModulus_def, logisticLossDeriv2_apply]
  set t : ℝ := Real.exp ξ
  have ht : 0 < t := Real.exp_pos ξ
  have hu : 0 < 1 + t := by linarith
  have hs : 0 < 6 * Real.sqrt 3 := by positivity
  have hnum : 0 ≤ (1 + t) ^ 3 + 6 * Real.sqrt 3 * (t * (t - 1)) := by
    rw [logistic_cubic_identity t]; positivity
  rw [← sub_nonneg, sub_neg_eq_add]
  have heq : t * (t - 1) * (1 + t)⁻¹ ^ 3 + 1 / (6 * Real.sqrt 3) =
      ((1 + t) ^ 3 + 6 * Real.sqrt 3 * (t * (t - 1))) / (6 * Real.sqrt 3 * (1 + t) ^ 3) := by
    field_simp [hu.ne', hs.ne']; ring
  rw [heq]
  exact div_nonneg hnum (by positivity)

/-- At `ξ₀ = log (2 - √3)`, the third derivative `ψ'''(ξ₀)` vanishes. -/
theorem logisticLossDeriv3_log_two_sub_sqrt_three :
    logisticLossDeriv3 (Real.log (2 - Real.sqrt 3)) = 0 := by
  rw [logisticLossDeriv3_apply]
  have hexp : Real.exp (Real.log (2 - Real.sqrt 3)) = 2 - Real.sqrt 3 :=
    Real.exp_log two_sub_sqrt_three_pos
  have hexp2 : Real.exp (2 * Real.log (2 - Real.sqrt 3)) = (2 - Real.sqrt 3) ^ 2 := by
    rw [two_mul, Real.exp_add, hexp, sq]
  rw [hexp, hexp2]
  have hzero : (2 - Real.sqrt 3) ^ 2 - 4 * (2 - Real.sqrt 3) + 1 = 0 := by
    linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [hzero, mul_zero, zero_mul]

/-- Exact attainment of the global minimum `ψ''(log (2 - √3)) = -1 / (6 * √3) = -ρ_ψ`. -/
theorem logisticLossDeriv2_log_two_sub_sqrt_three :
    logisticLossDeriv2 (Real.log (2 - Real.sqrt 3)) = -logisticWeakConvModulus := by
  rw [logisticLossDeriv2_apply, logisticWeakConvModulus_def,
    Real.exp_log two_sub_sqrt_three_pos]
  set t : ℝ := 2 - Real.sqrt 3
  have hu : 1 + t ≠ 0 := by linarith [two_sub_sqrt_three_pos]
  have hs : 6 * Real.sqrt 3 ≠ 0 := by positivity
  have hzero : (1 + t) ^ 3 + 6 * Real.sqrt 3 * (t * (t - 1)) = 0 := by
    rw [logistic_cubic_identity t]; simp [t]
  have heq : t * (t - 1) * (1 + t)⁻¹ ^ 3 + 1 / (6 * Real.sqrt 3) =
      ((1 + t) ^ 3 + 6 * Real.sqrt 3 * (t * (t - 1))) / (6 * Real.sqrt 3 * (1 + t) ^ 3) := by
    field_simp [hu, hs]; ring
  have hsum0 : t * (t - 1) * (1 + t)⁻¹ ^ 3 + 1 / (6 * Real.sqrt 3) = 0 := by
    rw [heq, hzero, zero_div]
  linarith

/-- Global `ρ_ψ`-weak convexity of the logistic loss `ψ`. -/
theorem isWeaklyConvex_logisticLoss :
    NonsmoothOptimization.IsWeaklyConvex logisticWeakConvModulus logisticLoss := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  let h : ℝ → ℝ := fun ξ ↦ logisticLoss ξ + (logisticWeakConvModulus / 2) * ξ ^ 2
  have hh_eq : (fun ξ : ℝ ↦ logisticLoss ξ + (logisticWeakConvModulus / 2) * ‖ξ‖ ^ 2) = h := by
    ext ξ; simp only [h, Real.norm_eq_abs, sq_abs]
  rw [hh_eq]
  have hd1 : ∀ ξ : ℝ, HasDerivAt h (logisticLossDeriv ξ + logisticWeakConvModulus * ξ) ξ := by
    intro ξ
    have hq : HasDerivAt (fun x : ℝ ↦ (logisticWeakConvModulus / 2) * x ^ 2)
        (logisticWeakConvModulus * ξ) ξ := by
      convert (show HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ξ) ξ by
        simpa using hasDerivAt_pow 2 ξ).const_mul (logisticWeakConvModulus / 2) using 1
      ring
    exact (hasDerivAt_logisticLoss ξ).add hq
  have hderiv_eq : deriv h = fun ξ ↦ logisticLossDeriv ξ + logisticWeakConvModulus * ξ :=
    funext fun ξ ↦ (hd1 ξ).deriv
  have hd2 : ∀ ξ : ℝ,
      HasDerivAt (deriv h) (logisticLossDeriv2 ξ + logisticWeakConvModulus) ξ := by
    intro ξ
    rw [hderiv_eq]
    have hlin : HasDerivAt (fun x : ℝ ↦ logisticWeakConvModulus * x)
        logisticWeakConvModulus ξ := by
      simpa using (hasDerivAt_id ξ).const_mul logisticWeakConvModulus
    exact (hasDerivAt_logisticLossDeriv ξ).add hlin
  have hmono : Monotone (deriv h) :=
    monotone_of_deriv_nonneg (fun ξ ↦ (hd2 ξ).differentiableAt) fun ξ ↦ by
      rw [(hd2 ξ).deriv]; linarith [neg_logisticWeakConvModulus_le_deriv2 ξ]
  exact hmono.convexOn_univ_of_deriv (fun ξ ↦ (hd1 ξ).differentiableAt)

end LogisticLoss

/-! ### Multiclass Neyman–Pearson Classification -/

section MNPC

/-- Kronecker pair vector `u_{k, ℓ} ⊗ ζ` in `PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))`,
with entry `ζ` at coordinate `k`, `-ζ` at coordinate `ℓ` (when `ℓ ≠ k`), and `0` elsewhere. -/
def mnpcPairVec {K p : ℕ} (k ℓ : Fin K) (ζ : EuclideanSpace ℝ (Fin p)) :
    PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) :=
  WithLp.toLp 2 (fun j : Fin K ↦ (if j = k then ζ else 0) - (if j = ℓ then ζ else 0))

/-- Definitional unfolding of `mnpcPairVec`. -/
theorem mnpcPairVec_def {K p : ℕ} (k ℓ : Fin K) (ζ : EuclideanSpace ℝ (Fin p)) :
    mnpcPairVec k ℓ ζ =
      WithLp.toLp 2 (fun j : Fin K ↦ (if j = k then ζ else 0) - (if j = ℓ then ζ else 0)) := by
  rfl

/-- Coordinate evaluation of `mnpcPairVec`. -/
theorem mnpcPairVec_coord {K p : ℕ} (k ℓ j : Fin K) (ζ : EuclideanSpace ℝ (Fin p)) :
    mnpcPairVec k ℓ ζ j = (if j = k then ζ else 0) - (if j = ℓ then ζ else 0) := by rfl

/-- Inner product identity `⟪u_{k, ℓ} ⊗ ζ, x⟫ = ⟪x k, ζ⟫ - ⟪x ℓ, ζ⟫`. -/
theorem inner_mnpcPairVec {K p : ℕ} (k ℓ : Fin K) (ζ : EuclideanSpace ℝ (Fin p))
    (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    ⟪mnpcPairVec k ℓ ζ, x⟫ = ⟪x k, ζ⟫ - ⟪x ℓ, ζ⟫ := by
  rw [PiLp.inner_apply]
  have hterm : ∀ j : Fin K, ⟪mnpcPairVec k ℓ ζ j, x j⟫ =
      (if j = k then ⟪x j, ζ⟫ else 0) - (if j = ℓ then ⟪x j, ζ⟫ else 0) := by
    intro j
    rw [mnpcPairVec_coord, inner_sub_left]
    split_ifs <;> simp [real_inner_comm]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Squared Euclidean norm `‖u_{k, ℓ} ⊗ ζ‖^2 = 2 * ‖ζ‖^2` for distinct classes `ℓ ≠ k`. -/
theorem norm_sq_mnpcPairVec {K p : ℕ} {k ℓ : Fin K} (h : ℓ ≠ k)
    (ζ : EuclideanSpace ℝ (Fin p)) :
    ‖mnpcPairVec k ℓ ζ‖ ^ 2 = 2 * ‖ζ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ j : Fin K,
      ‖mnpcPairVec k ℓ ζ j‖ ^ 2 =
        (if j = k then ‖ζ‖ ^ 2 else 0) + (if j = ℓ then ‖ζ‖ ^ 2 else 0) := by
    intro j
    rw [mnpcPairVec_coord]
    by_cases hjk : j = k
    · subst hjk; simp [h.symm]
    · by_cases hjℓ : j = ℓ
      · subst hjℓ; simp [hjk]
      · simp [hjk, hjℓ]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Class-`k` average pairwise logistic loss
`F_k(x) = |D|⁻¹ ∑_{ℓ ≠ k} ∑_{t ∈ D} ψ(⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫)` in `(NPC)`. -/
def mnpcClassLoss {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) : ℝ :=
  (D.card : ℝ)⁻¹ *
    ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D, logisticLoss (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫)

/-- Definitional unfolding of `mnpcClassLoss`. -/
theorem mnpcClassLoss_def {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K) :
    mnpcClassLoss D ζ k =
      fun x ↦ (D.card : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D, logisticLoss (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) := by rfl

/-- Pointwise evaluation of `mnpcClassLoss`. -/
@[simp]
theorem mnpcClassLoss_apply {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    mnpcClassLoss D ζ k x =
      (D.card : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D, logisticLoss (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) := by rfl

/-- Nonnegativity of `mnpcClassLoss D ζ k x` for every `x`. -/
theorem mnpcClassLoss_nonneg {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    0 ≤ mnpcClassLoss D ζ k x := by
  rw [mnpcClassLoss_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ logisticLoss_nonneg _

/-- Weak-convexity modulus estimate `ρ_k = (2 * (K - 1) / |D|) * ρ_ψ * ∑_{t ∈ D} ‖ζ t‖^2`. -/
def mnpcWeakConvModulus {ι : Type*} (K : ℕ) (D : Finset ι) {p : ℕ}
    (ζ : ι → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (2 * ((K - 1 : ℕ) : ℝ) / (D.card : ℝ)) * logisticWeakConvModulus * ∑ t ∈ D, ‖ζ t‖ ^ 2

/-- Definitional unfolding of `mnpcWeakConvModulus`. -/
theorem mnpcWeakConvModulus_def {ι : Type*} (K : ℕ) (D : Finset ι) {p : ℕ}
    (ζ : ι → EuclideanSpace ℝ (Fin p)) :
    mnpcWeakConvModulus K D ζ =
      (2 * ((K - 1 : ℕ) : ℝ) / (D.card : ℝ)) * logisticWeakConvModulus *
        ∑ t ∈ D, ‖ζ t‖ ^ 2 := by rfl

/-- Nonnegativity of `mnpcWeakConvModulus`. -/
theorem mnpcWeakConvModulus_nonneg {ι : Type*} (K : ℕ) (D : Finset ι) {p : ℕ}
    (ζ : ι → EuclideanSpace ℝ (Fin p)) :
    0 ≤ mnpcWeakConvModulus K D ζ := by
  rw [mnpcWeakConvModulus_def]
  have h1 : 0 ≤ 2 * ((K - 1 : ℕ) : ℝ) / (D.card : ℝ) := by positivity
  have h2 : 0 ≤ logisticWeakConvModulus := logisticWeakConvModulus_pos.le
  have h3 : 0 ≤ ∑ t ∈ D, ‖ζ t‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- Kronecker-norm sum form of `mnpcWeakConvModulus`:
`(ρ_ψ / |D|) * ∑_{ℓ ≠ k} ∑_{t ∈ D} ‖u_{k, ℓ} ⊗ ζ_t‖^2 = ρ_k`. -/
theorem mnpcWeakConvModulus_eq_sum_norm_sq {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K) :
    (D.card : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
          logisticWeakConvModulus * ‖mnpcPairVec k ℓ (ζ t)‖ ^ 2 =
      mnpcWeakConvModulus K D ζ := by
  rw [mnpcWeakConvModulus_def]
  have hinner : ∀ ℓ ∈ Finset.univ.erase k,
      ∑ t ∈ D, logisticWeakConvModulus * ‖mnpcPairVec k ℓ (ζ t)‖ ^ 2 =
        2 * logisticWeakConvModulus * ∑ t ∈ D, ‖ζ t‖ ^ 2 := by
    intro ℓ hℓ
    have hne : ℓ ≠ k := (Finset.mem_erase.mp hℓ).1
    calc ∑ t ∈ D, logisticWeakConvModulus * ‖mnpcPairVec k ℓ (ζ t)‖ ^ 2
        = ∑ t ∈ D, (2 * logisticWeakConvModulus) * ‖ζ t‖ ^ 2 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [norm_sq_mnpcPairVec hne (ζ t)]; ring
      _ = 2 * logisticWeakConvModulus * ∑ t ∈ D, ‖ζ t‖ ^ 2 := by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Explicit gradient formula `∇ F_k(x)`. -/
def mnpcClassLossGrad {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) :=
  (D.card : ℝ)⁻¹ •
    ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
      logisticLossDeriv (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) • mnpcPairVec k ℓ (ζ t)

/-- Definitional unfolding of `mnpcClassLossGrad`. -/
theorem mnpcClassLossGrad_def {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K) :
    mnpcClassLossGrad D ζ k =
      fun x ↦ (D.card : ℝ)⁻¹ •
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
          logisticLossDeriv (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) • mnpcPairVec k ℓ (ζ t) := by rfl

/-- Pointwise evaluation of `mnpcClassLossGrad`. -/
@[simp]
theorem mnpcClassLossGrad_apply {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    mnpcClassLossGrad D ζ k x =
      (D.card : ℝ)⁻¹ •
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
          logisticLossDeriv (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) • mnpcPairVec k ℓ (ζ t) := by rfl

/-- Explicit Hessian operator `∇^2 F_k(x)`, expressed via rank-one operators
`h ↦ ⟪u_{k, ℓ} ⊗ ζ_t, h⟫ • (u_{k, ℓ} ⊗ ζ_t)`. -/
def mnpcClassLossHess {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) →L[ℝ]
      PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) :=
  (D.card : ℝ)⁻¹ •
    ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
      logisticLossDeriv2 (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) •
        (InnerProductSpace.toDual ℝ _ (mnpcPairVec k ℓ (ζ t))).smulRight
          (mnpcPairVec k ℓ (ζ t))

/-- Definitional unfolding of `mnpcClassLossHess`. -/
theorem mnpcClassLossHess_def {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K) :
    mnpcClassLossHess D ζ k =
      fun x ↦ (D.card : ℝ)⁻¹ •
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
          logisticLossDeriv2 (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) •
            (InnerProductSpace.toDual ℝ _ (mnpcPairVec k ℓ (ζ t))).smulRight
              (mnpcPairVec k ℓ (ζ t)) := by rfl

/-- Action of `mnpcClassLossHess D ζ k x` on a direction `h`. -/
theorem mnpcClassLossHess_apply {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x h : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    mnpcClassLossHess D ζ k x h =
      (D.card : ℝ)⁻¹ •
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
          (logisticLossDeriv2 (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) * ⟪mnpcPairVec k ℓ (ζ t), h⟫) •
            mnpcPairVec k ℓ (ζ t) := by
  rw [mnpcClassLossHess_def]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, smul_smul]

/-- Hessian quadratic form `⟪∇^2 F_k(x) h, h⟫`. -/
theorem inner_mnpcClassLossHess {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x h : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    ⟪mnpcClassLossHess D ζ k x h, h⟫ =
      (D.card : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
          logisticLossDeriv2 (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) *
            ⟪mnpcPairVec k ℓ (ζ t), h⟫ ^ 2 := by
  rw [mnpcClassLossHess_apply, real_inner_smul_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [real_inner_smul_left]; ring

private lemma hasFDerivAt_comp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → ℝ} {φ' : ℝ} (v x : E) (hφ : HasDerivAt φ φ' ⟪v, x⟫) :
    HasFDerivAt (fun y : E ↦ φ ⟪v, y⟫) (InnerProductSpace.toDual ℝ E (φ' • v)) x := by
  have hlin : HasFDerivAt (fun y : E ↦ ⟪v, y⟫) (InnerProductSpace.toDual ℝ E v) x := by
    have heq : (fun y : E ↦ ⟪v, y⟫) = ⇑(InnerProductSpace.toDual ℝ E v) := by
      ext y; simp [InnerProductSpace.toDual_apply_apply]
    rw [heq]; exact (InnerProductSpace.toDual ℝ E v).hasFDerivAt
  rw [map_smul]; exact hφ.comp_hasFDerivAt x hlin

/-- Exact gradient of `mnpcClassLoss`. -/
theorem hasGradientAt_mnpcClassLoss {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    HasGradientAt (mnpcClassLoss D ζ k) (mnpcClassLossGrad D ζ k x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, mnpcClassLoss_def, mnpcClassLossGrad_apply]
  have hterm : ∀ (ℓ : Fin K) (t : ι),
      HasFDerivAt (fun y : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) ↦
          logisticLoss (⟪y k, ζ t⟫ - ⟪y ℓ, ζ t⟫))
        (InnerProductSpace.toDual ℝ _
          (logisticLossDeriv (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) • mnpcPairVec k ℓ (ζ t))) x := by
    intro ℓ t
    have heq : (fun y : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) ↦
        logisticLoss (⟪y k, ζ t⟫ - ⟪y ℓ, ζ t⟫)) =
        (fun y ↦ logisticLoss ⟪mnpcPairVec k ℓ (ζ t), y⟫) := by ext y; rw [inner_mnpcPairVec]
    rw [heq, ← inner_mnpcPairVec k ℓ (ζ t) x]
    exact hasFDerivAt_comp_inner (mnpcPairVec k ℓ (ζ t)) x (hasDerivAt_logisticLoss _)
  have hsum : HasFDerivAt (fun y ↦ (D.card : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D, logisticLoss (⟪y k, ζ t⟫ - ⟪y ℓ, ζ t⟫))
      ((D.card : ℝ)⁻¹ • ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D, InnerProductSpace.toDual ℝ _
        (logisticLossDeriv (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) • mnpcPairVec k ℓ (ζ t))) x := by
    refine (HasFDerivAt.fun_sum fun ℓ _ ↦ HasFDerivAt.fun_sum fun t _ ↦ hterm ℓ t).const_mul _
  convert hsum using 1; simp [map_smul, map_sum]

/-- Explicit value of `gradient (mnpcClassLoss D ζ k) x`. -/
theorem gradient_mnpcClassLoss {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    gradient (mnpcClassLoss D ζ k) x = mnpcClassLossGrad D ζ k x :=
  (hasGradientAt_mnpcClassLoss D ζ k x).gradient

/-- Fréchet derivative of `gradient (mnpcClassLoss D ζ k)` equals `mnpcClassLossHess`. -/
theorem hasFDerivAt_gradient_mnpcClassLoss {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    HasFDerivAt (gradient (mnpcClassLoss D ζ k)) (mnpcClassLossHess D ζ k x) x := by
  have hgrad_eq : gradient (mnpcClassLoss D ζ k) = mnpcClassLossGrad D ζ k :=
    funext fun y ↦ gradient_mnpcClassLoss D ζ k y
  rw [hgrad_eq, mnpcClassLossGrad_def, mnpcClassLossHess_def]
  have hterm : ∀ (ℓ : Fin K) (t : ι),
      HasFDerivAt (fun y : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) ↦
          logisticLossDeriv (⟪y k, ζ t⟫ - ⟪y ℓ, ζ t⟫) • mnpcPairVec k ℓ (ζ t))
        (logisticLossDeriv2 (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) •
          (InnerProductSpace.toDual ℝ _ (mnpcPairVec k ℓ (ζ t))).smulRight
            (mnpcPairVec k ℓ (ζ t))) x := by
    intro ℓ t
    have hscal : HasFDerivAt (fun y : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) ↦
          logisticLossDeriv (⟪y k, ζ t⟫ - ⟪y ℓ, ζ t⟫))
        (InnerProductSpace.toDual ℝ _
          (logisticLossDeriv2 (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) • mnpcPairVec k ℓ (ζ t))) x := by
      have heq : (fun y : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) ↦
          logisticLossDeriv (⟪y k, ζ t⟫ - ⟪y ℓ, ζ t⟫)) =
          (fun y ↦ logisticLossDeriv ⟪mnpcPairVec k ℓ (ζ t), y⟫) := by
        ext y; rw [inner_mnpcPairVec]
      rw [heq, ← inner_mnpcPairVec k ℓ (ζ t) x]
      exact hasFDerivAt_comp_inner (mnpcPairVec k ℓ (ζ t)) x (hasDerivAt_logisticLossDeriv _)
    convert hscal.smul_const (mnpcPairVec k ℓ (ζ t)) using 1
    ext h
    simp [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, smul_smul]
  exact (HasFDerivAt.fun_sum fun ℓ _ ↦ HasFDerivAt.fun_sum fun t _ ↦ hterm ℓ t).const_smul
    (D.card : ℝ)⁻¹

/-- Exact second directional derivative along `h`:
`d/ds|_{s=0} ⟪∇ F_k(x + s • h), h⟫ = |D|⁻¹ ∑_{ℓ ≠ k} ∑_{t ∈ D} ψ''(·) ⟪u_{k,ℓ} ⊗ ζ_t, h⟫^2`. -/
theorem hasDerivAt_mnpcClassLoss_directional_deriv2 {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x h : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    HasDerivAt
      (fun s : ℝ ↦ ⟪gradient (mnpcClassLoss D ζ k) (x + s • h), h⟫)
      ((D.card : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
          logisticLossDeriv2 (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) *
            ⟪mnpcPairVec k ℓ (ζ t), h⟫ ^ 2) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have h0 : x + (0 : ℝ) • h = x := by simp
  have hgrad0 : HasDerivAt (fun s : ℝ ↦ gradient (mnpcClassLoss D ζ k) (x + s • h))
      (mnpcClassLossHess D ζ k x h) 0 := by
    have hf : HasFDerivAt (gradient (mnpcClassLoss D ζ k))
        (mnpcClassLossHess D ζ k x) (x + (0 : ℝ) • h) := by
      rw [h0]; exact hasFDerivAt_gradient_mnpcClassLoss D ζ k x
    exact hf.comp_hasDerivAt 0 hline
  have hdual : HasFDerivAt (fun w ↦ ⟪w, h⟫)
      (InnerProductSpace.toDual ℝ _ h) (gradient (mnpcClassLoss D ζ k) (x + (0 : ℝ) • h)) := by
    have heq : (fun w : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) ↦ ⟪w, h⟫) =
        InnerProductSpace.toDual ℝ _ h := by
      ext w; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [heq]; exact (InnerProductSpace.toDual ℝ _ h).hasFDerivAt
  rw [← inner_mnpcClassLossHess D ζ k x h]
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
    hdual.comp_hasDerivAt 0 hgrad0

/-- Uniform lower bound `-ρ_k * ‖h‖^2 ≤ ⟪∇^2 F_k(x) h, h⟫` on the Hessian quadratic form. -/
theorem neg_mnpcWeakConvModulus_le_inner_hess {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K)
    (x h : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    -mnpcWeakConvModulus K D ζ * ‖h‖ ^ 2 ≤ ⟪mnpcClassLossHess D ζ k x h, h⟫ := by
  rw [inner_mnpcClassLossHess, ← mnpcWeakConvModulus_eq_sum_norm_sq D ζ k]
  have hsum :
      ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
          -(logisticWeakConvModulus * ‖mnpcPairVec k ℓ (ζ t)‖ ^ 2 * ‖h‖ ^ 2) ≤
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
          logisticLossDeriv2 (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) * ⟪mnpcPairVec k ℓ (ζ t), h⟫ ^ 2 := by
    refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    have hcs : ⟪mnpcPairVec k ℓ (ζ t), h⟫ ^ 2 ≤ ‖mnpcPairVec k ℓ (ζ t)‖ ^ 2 * ‖h‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (mnpcPairVec k ℓ (ζ t)) h
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hψ := neg_logisticWeakConvModulus_le_deriv2 (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫)
    have hstep1 : -logisticWeakConvModulus * (‖mnpcPairVec k ℓ (ζ t)‖ ^ 2 * ‖h‖ ^ 2) ≤
        -logisticWeakConvModulus * ⟪mnpcPairVec k ℓ (ζ t), h⟫ ^ 2 := by
      nlinarith [logisticWeakConvModulus_pos]
    have hstep2 : -logisticWeakConvModulus * ⟪mnpcPairVec k ℓ (ζ t), h⟫ ^ 2 ≤
        logisticLossDeriv2 (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) * ⟪mnpcPairVec k ℓ (ζ t), h⟫ ^ 2 :=
      mul_le_mul_of_nonneg_right hψ (sq_nonneg _)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg D.card))
  refine le_trans ?_ hmul
  have hlhs :
      -((D.card : ℝ)⁻¹ *
          ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
            logisticWeakConvModulus * ‖mnpcPairVec k ℓ (ζ t)‖ ^ 2) * ‖h‖ ^ 2 =
        (D.card : ℝ)⁻¹ *
          ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
            -(logisticWeakConvModulus * ‖mnpcPairVec k ℓ (ζ t)‖ ^ 2 * ‖h‖ ^ 2) := by
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
  exact hlhs.le

/-- Composition of a `ρ`-weakly convex scalar function (`0 ≤ ρ`) with a continuous linear
functional `x ↦ ⟪v, x⟫` is `(ρ * ‖v‖^2)`-weakly convex. -/
theorem isWeaklyConvex_comp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → ℝ} {ρ : ℝ} (hφ : NonsmoothOptimization.IsWeaklyConvex ρ φ) (hρ : 0 ≤ ρ) (v : E) :
    NonsmoothOptimization.IsWeaklyConvex (ρ * ‖v‖ ^ 2) (fun x : E ↦ φ ⟪v, x⟫) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff_secant] at hφ ⊢
  intro x y a b ha hb hab
  have hsec := hφ ⟪v, x⟫ ⟪v, y⟫ ha hb hab
  simp only [smul_eq_mul] at hsec
  have hlin : ⟪v, a • x + b • y⟫ = a * ⟪v, x⟫ + b * ⟪v, y⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hlin]
  have hcs : ‖⟪v, x⟫ - ⟪v, y⟫‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖x - y‖ ^ 2 := by
    rw [← inner_sub_right, Real.norm_eq_abs, sq_abs]
    have h1 := abs_real_inner_le_norm v (x - y)
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hmul : (ρ / 2) * a * b * ‖⟪v, x⟫ - ⟪v, y⟫‖ ^ 2 ≤
      (ρ / 2) * a * b * (‖v‖ ^ 2 * ‖x - y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  linarith

/-- Global weak convexity of `mnpcClassLoss D ζ k` with modulus `mnpcWeakConvModulus K D ζ`. -/
theorem isWeaklyConvex_mnpcClassLoss {ι : Type*} {K p : ℕ} (D : Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (k : Fin K) :
    NonsmoothOptimization.IsWeaklyConvex (mnpcWeakConvModulus K D ζ) (mnpcClassLoss D ζ k) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff_secant]
  intro x y a b ha hb hab
  rw [mnpcClassLoss_apply, mnpcClassLoss_apply, mnpcClassLoss_apply,
    ← mnpcWeakConvModulus_eq_sum_norm_sq D ζ k]
  have hterm : ∀ ℓ ∈ Finset.univ.erase k, ∀ t ∈ D,
      logisticLoss (⟪(a • x + b • y) k, ζ t⟫ - ⟪(a • x + b • y) ℓ, ζ t⟫) ≤
        a * logisticLoss (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) +
          b * logisticLoss (⟪y k, ζ t⟫ - ⟪y ℓ, ζ t⟫) +
          (logisticWeakConvModulus * ‖mnpcPairVec k ℓ (ζ t)‖ ^ 2 / 2) * a * b * ‖x - y‖ ^ 2 := by
    intro ℓ _ t _
    have hcomp := isWeaklyConvex_comp_inner isWeaklyConvex_logisticLoss
      logisticWeakConvModulus_pos.le (mnpcPairVec k ℓ (ζ t))
    have hsec := (NonsmoothOptimization.isWeaklyConvex_iff_secant.mp hcomp) x y ha hb hab
    simpa only [inner_mnpcPairVec] using hsec
  have hsum :
      ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
          logisticLoss (⟪(a • x + b • y) k, ζ t⟫ - ⟪(a • x + b • y) ℓ, ζ t⟫) ≤
        ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
          (a * logisticLoss (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) +
            b * logisticLoss (⟪y k, ζ t⟫ - ⟪y ℓ, ζ t⟫) +
            (logisticWeakConvModulus * ‖mnpcPairVec k ℓ (ζ t)‖ ^ 2 / 2) * a * b * ‖x - y‖ ^ 2) :=
    Finset.sum_le_sum fun ℓ hℓ ↦ Finset.sum_le_sum fun t ht ↦ hterm ℓ hℓ t ht
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg D.card))
  refine le_trans hmul ?_
  have hrhs :
      (D.card : ℝ)⁻¹ *
          ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
            (a * logisticLoss (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫) +
              b * logisticLoss (⟪y k, ζ t⟫ - ⟪y ℓ, ζ t⟫) +
              (logisticWeakConvModulus * ‖mnpcPairVec k ℓ (ζ t)‖ ^ 2 / 2) * a * b * ‖x - y‖ ^ 2) =
        a * ((D.card : ℝ)⁻¹ *
            ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D, logisticLoss (⟪x k, ζ t⟫ - ⟪x ℓ, ζ t⟫)) +
          b * ((D.card : ℝ)⁻¹ *
            ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D, logisticLoss (⟪y k, ζ t⟫ - ⟪y ℓ, ζ t⟫)) +
          ((D.card : ℝ)⁻¹ *
            ∑ ℓ ∈ Finset.univ.erase k, ∑ t ∈ D,
              logisticWeakConvModulus * ‖mnpcPairVec k ℓ (ζ t)‖ ^ 2) / 2 * a * b * ‖x - y‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, div_mul_eq_mul_div,
      ← Finset.sum_div]
    ring
  exact hrhs.le

/-- Constraint family of Problem `(NPC)`, indexed by `{k : Fin K // k ≠ 0} ⊕ Fin K`: class-`k`
loss constraints `F_k(x) - r_k ≤ 0` (`k ≠ 0`) and Euclidean ball constraints `‖x_k‖^2 - lam^2 ≤ 0`
(`k ∈ Fin K`). -/
def mnpcConstraint {ι : Type*} {K p : ℕ} [NeZero K] (D : Fin K → Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (r : Fin K → ℝ) (lam : ℝ) :
    ({k : Fin K // k ≠ 0} ⊕ Fin K) →
      PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) → EReal
  | Sum.inl k, x => ((mnpcClassLoss (D k.1) ζ k.1 x - r k.1 : ℝ) : EReal)
  | Sum.inr k, x => ((‖x k‖ ^ 2 - lam ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `mnpcConstraint`. -/
theorem mnpcConstraint_def {ι : Type*} {K p : ℕ} [NeZero K] (D : Fin K → Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (r : Fin K → ℝ) (lam : ℝ) :
    mnpcConstraint D ζ r lam = fun j x ↦
      match j with
      | Sum.inl k => ((mnpcClassLoss (D k.1) ζ k.1 x - r k.1 : ℝ) : EReal)
      | Sum.inr k => ((‖x k‖ ^ 2 - lam ^ 2 : ℝ) : EReal) := by
  ext j x; cases j <;> rfl

/-- Evaluation of `mnpcConstraint` on a class-loss constraint `Sum.inl k`. -/
@[simp]
theorem mnpcConstraint_inl {ι : Type*} {K p : ℕ} [NeZero K] (D : Fin K → Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (r : Fin K → ℝ) (lam : ℝ)
    (k : {k : Fin K // k ≠ 0}) (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    mnpcConstraint D ζ r lam (Sum.inl k) x =
      ((mnpcClassLoss (D k.1) ζ k.1 x - r k.1 : ℝ) : EReal) := by rfl

/-- Evaluation of `mnpcConstraint` on a norm-ball constraint `Sum.inr k`. -/
@[simp]
theorem mnpcConstraint_inr {ι : Type*} {K p : ℕ} [NeZero K] (D : Fin K → Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (r : Fin K → ℝ) (lam : ℝ)
    (k : Fin K) (x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :
    mnpcConstraint D ζ r lam (Sum.inr k) x = ((‖x k‖ ^ 2 - lam ^ 2 : ℝ) : EReal) := by rfl

/-- Feasible set of Problem `(NPC)`. -/
def mnpcFeasible {ι : Type*} {K p : ℕ} [NeZero K] (D : Fin K → Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (r : Fin K → ℝ) (lam : ℝ) :
    Set (PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))) :=
  feasibleSet (mnpcConstraint D ζ r lam)

/-- Definitional unfolding of `mnpcFeasible`. -/
theorem mnpcFeasible_def {ι : Type*} {K p : ℕ} [NeZero K] (D : Fin K → Finset ι)
    (ζ : ι → EuclideanSpace ℝ (Fin p)) (r : Fin K → ℝ) (lam : ℝ) :
    mnpcFeasible D ζ r lam = feasibleSet (mnpcConstraint D ζ r lam) := by rfl

/-- Membership characterization of `mnpcFeasible`. -/
@[simp]
theorem mem_mnpcFeasible_iff {ι : Type*} {K p : ℕ} [NeZero K] {D : Fin K → Finset ι}
    {ζ : ι → EuclideanSpace ℝ (Fin p)} {r : Fin K → ℝ} {lam : ℝ}
    {x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))} :
    x ∈ mnpcFeasible D ζ r lam ↔
      (∀ k : Fin K, k ≠ 0 → mnpcClassLoss (D k) ζ k x ≤ r k) ∧
      (∀ k : Fin K, ‖x k‖ ^ 2 ≤ lam ^ 2) := by
  rw [mnpcFeasible_def, mem_feasibleSet_iff, Sum.forall]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk ↦ ?_, fun k ↦ ?_⟩
    · have hk' := h1 ⟨k, hk⟩
      rw [mnpcConstraint_inl, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hk'; linarith
    · have hk' := h2 k
      rw [mnpcConstraint_inr, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hk'; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun k ↦ ?_⟩
    · rw [mnpcConstraint_inl, ← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith [h1 k hk]
    · rw [mnpcConstraint_inr, ← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith [h2 k]

/-- Weak convexity of every constraint in `(NPC)`: class-`k` constraints (`k ≠ 0`) have modulus
`mnpcWeakConvModulus K (D k) ζ`, and norm-ball constraints are convex (`0`-weakly convex). -/
theorem isWeaklyConvexEReal_mnpcConstraint {ι : Type*} {K p : ℕ} [NeZero K]
    (D : Fin K → Finset ι) (ζ : ι → EuclideanSpace ℝ (Fin p)) (r : Fin K → ℝ) (lam : ℝ)
    (j : {k : Fin K // k ≠ 0} ⊕ Fin K) :
    IsWeaklyConvexEReal (Sum.elim (fun k ↦ mnpcWeakConvModulus K (D k.1) ζ) (fun _ ↦ 0) j)
      (mnpcConstraint D ζ r lam j) := by
  cases j with
  | inl k =>
    have hfun : mnpcConstraint D ζ r lam (Sum.inl k) =
        fun x ↦ ((mnpcClassLoss (D k.1) ζ k.1 x - r k.1 : ℝ) : EReal) :=
      funext (mnpcConstraint_inl D ζ r lam k)
    rw [Sum.elim_inl, hfun, isWeaklyConvexEReal_coe_iff, NonsmoothOptimization.isWeaklyConvex_iff]
    have hwc := NonsmoothOptimization.isWeaklyConvex_iff.mp
      (isWeaklyConvex_mnpcClassLoss (D k.1) ζ k.1)
    convert hwc.add (convexOn_const (-r k.1) convex_univ) using 1
    ext x; simp only [Pi.add_apply]; ring
  | inr k =>
    have hfun : mnpcConstraint D ζ r lam (Sum.inr k) =
        fun x ↦ ((‖x k‖ ^ 2 - lam ^ 2 : ℝ) : EReal) :=
      funext (mnpcConstraint_inr D ζ r lam k)
    rw [Sum.elim_inr, hfun, isWeaklyConvexEReal_coe_iff, NonsmoothOptimization.isWeaklyConvex_iff]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, zero_div, zero_mul, add_zero]
    have hcomb : ‖(a • x + b • y) k‖ ^ 2 =
        a * ‖x k‖ ^ 2 + b * ‖y k‖ ^ 2 - a * b * ‖x k - y k‖ ^ 2 :=
      norm_convex_combo_sq (x k) (y k) ha hb hab
    have hconst : lam ^ 2 = a * lam ^ 2 + b * lam ^ 2 := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_nonneg ha hb, sq_nonneg ‖x k - y k‖]

/-- Norm bound: for every feasible point `x ∈ mnpcFeasible D ζ r lam`,
`‖x‖^2 ≤ K * lam^2 ≤ F_0(x) + K * lam^2`. -/
theorem mnpcNormBound {ι : Type*} {K p : ℕ} [NeZero K] {D : Fin K → Finset ι}
    {ζ : ι → EuclideanSpace ℝ (Fin p)} {r : Fin K → ℝ} {lam : ℝ}
    {x : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))}
    (hx : x ∈ mnpcFeasible D ζ r lam) :
    ‖x‖ ^ 2 ≤ (K : ℝ) * lam ^ 2 ∧
      (K : ℝ) * lam ^ 2 ≤ mnpcClassLoss (D 0) ζ 0 x + (K : ℝ) * lam ^ 2 := by
  have hball := (mem_mnpcFeasible_iff.mp hx).2
  refine ⟨?_, by linarith [mnpcClassLoss_nonneg (D 0) ζ 0 x]⟩
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ k : Fin K, ‖x k‖ ^ 2
      ≤ ∑ _k : Fin K, lam ^ 2 := Finset.sum_le_sum fun k _ ↦ hball k
    _ = (K : ℝ) * lam ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- With `ρ = 2` and `η = K * lam^2`, the reformulation set `reformSetD` of `(NPC)` equals the
entire global solution set `p0SolutionSet` of `(NPC)`. -/
theorem reformSetD_mnpc_eq_p0SolutionSet {ι : Type*} {K p : ℕ} [NeZero K]
    (D : Fin K → Finset ι) (ζ : ι → EuclideanSpace ℝ (Fin p)) (r : Fin K → ℝ) (lam : ℝ) :
    reformSetD (fun x ↦ (mnpcClassLoss (D 0) ζ 0 x : EReal)) (mnpcConstraint D ζ r lam)
      2 ((K : ℝ) * lam ^ 2) =
      p0SolutionSet (fun x ↦ (mnpcClassLoss (D 0) ζ 0 x : EReal)) (mnpcConstraint D ζ r lam) := by
  ext x
  rw [mem_reformSetD_iff, and_iff_left_iff_imp]
  intro hx
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  obtain ⟨h1, h2⟩ := mnpcNormBound (D := D) (ζ := ζ) (r := r) (lam := lam)
    (mem_p0SolutionSet_iff.mp hx).1
  linarith

/-- Explicit form `F_0(x) + K * lam^2 - ‖(x, y_n)‖^2` of the lifted objective constraint in
`(NPC')`. -/
theorem reformConstraint_mnpc_none {ι : Type*} {K p : ℕ} [NeZero K]
    (D : Fin K → Finset ι) (ζ : ι → EuclideanSpace ℝ (Fin p)) (r : Fin K → ℝ) (lam : ℝ)
    (y : WithLp 2 (PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) × ℝ)) :
    reformConstraint (fun x ↦ (mnpcClassLoss (D 0) ζ 0 x : EReal)) (mnpcConstraint D ζ r lam)
      2 ((K : ℝ) * lam ^ 2) none y =
      ((mnpcClassLoss (D 0) ζ 0 y.fst + (K : ℝ) * lam ^ 2 - ‖y‖ ^ 2 : ℝ) : EReal) := by
  rw [reformConstraint_none, ← EReal.coe_add]
  congr 1
  ring

/-- The lifted objective constraint of `(NPC')` is `(ρ_0 + 2)`-weakly convex. -/
theorem isWeaklyConvexEReal_mnpcRefor_none {ι : Type*} {K p : ℕ} [NeZero K]
    (D : Fin K → Finset ι) (ζ : ι → EuclideanSpace ℝ (Fin p)) (r : Fin K → ℝ) (lam : ℝ) :
    IsWeaklyConvexEReal (mnpcWeakConvModulus K (D 0) ζ + 2)
      (reformConstraint (fun x ↦ (mnpcClassLoss (D 0) ζ 0 x : EReal)) (mnpcConstraint D ζ r lam)
        2 ((K : ℝ) * lam ^ 2) none) :=
  isWeaklyConvexEReal_reformConstraint_none
    (isWeaklyConvexEReal_coe_iff.mpr (isWeaklyConvex_mnpcClassLoss (D 0) ζ 0))
    (mnpcWeakConvModulus_nonneg K (D 0) ζ)

/-- Exact equivalence between Problem `(NPC)` and its minimum-norm reformulation `(NPC')`,
obtained by direct invocation of `mem_reformSetD_iff_exists_isMinOn_norm_sq` with `ρ = 2` and
`η = K * lam^2`. -/
theorem mem_p0SolutionSet_mnpc_iff_exists_isMinOn_mnpcRefor {ι : Type*} {K p : ℕ} [NeZero K]
    {D : Fin K → Finset ι} {ζ : ι → EuclideanSpace ℝ (Fin p)} {r : Fin K → ℝ} {lam : ℝ}
    (hne : (p0SolutionSet (fun x ↦ (mnpcClassLoss (D 0) ζ 0 x : EReal))
      (mnpcConstraint D ζ r lam)).Nonempty)
    {xStar : PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p))} :
    xStar ∈ p0SolutionSet (fun x ↦ (mnpcClassLoss (D 0) ζ 0 x : EReal))
        (mnpcConstraint D ζ r lam) ↔
      ∃ y_n : ℝ,
        WithLp.toLp 2 (xStar, y_n) ∈
          feasibleSet (reformConstraint (fun x ↦ (mnpcClassLoss (D 0) ζ 0 x : EReal))
            (mnpcConstraint D ζ r lam) 2 ((K : ℝ) * lam ^ 2)) ∧
        IsMinOn
          (fun y : WithLp 2 (PiLp 2 (fun _ : Fin K ↦ EuclideanSpace ℝ (Fin p)) × ℝ) ↦ ‖y‖ ^ 2)
          (feasibleSet (reformConstraint (fun x ↦ (mnpcClassLoss (D 0) ζ 0 x : EReal))
            (mnpcConstraint D ζ r lam) 2 ((K : ℝ) * lam ^ 2)))
          (WithLp.toLp 2 (xStar, y_n)) := by
  have hneD : (reformSetD (fun x ↦ (mnpcClassLoss (D 0) ζ 0 x : EReal))
      (mnpcConstraint D ζ r lam) 2 ((K : ℝ) * lam ^ 2)).Nonempty := by
    rwa [reformSetD_mnpc_eq_p0SolutionSet]
  rw [← reformSetD_mnpc_eq_p0SolutionSet]
  exact mem_reformSetD_iff_exists_isMinOn_norm_sq two_pos (fun _ ↦ EReal.coe_ne_bot _) hneD

end MNPC

end Papers.arxiv_2409_14895
