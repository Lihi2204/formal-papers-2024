module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwassi Anani, Mensah Folly-Gbetoula, "Exact
   solution to a class of problems for the Burgers' equation on bounded intervals",
   arXiv:2409.19240, https://arxiv.org/abs/2409.19240, DOI:
   https://doi.org/10.1016/j.padiff.2024.100977. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19240/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_19240.Defs
public import Papers.arxiv_2409_19240.Example2ColeSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2409_19240.OperationalSolution

/-!
# Example 2 (Part 3): Corrected Laplace-Domain Operational Formulas (§3.2)

Formalizes the corrected Laplace-domain operational forms `(eq34)–(eq35)` and auxiliary
operators `coleEta`, `coleIntegralOp`, `coleK`, `coleLaplaceSourceDeriv` (`L477–515`) of Section
3.2 (`Anani_Folly_elsarticle-template-num_R1.tex`) of Anani and Folly-Gbetoula
(`arXiv:2409.19240`), proving the split kernel representation, BVP satisfaction, $4 \times 4$
boundary system `(eq22)`, and operational formula agreement `(eq19)`/`(eq28)`.

## Main declarations

* `Papers.arxiv_2409_19240.coleEta`, `Papers.arxiv_2409_19240.coleIntegralOp`,
  `Papers.arxiv_2409_19240.coleK`, `Papers.arxiv_2409_19240.coleLaplaceSourceDeriv`,
  `Papers.arxiv_2409_19240.coleLaplaceSol`, `Papers.arxiv_2409_19240.coleLaplaceSolDeriv`:
  corrected Laplace-domain closed forms `(eq34)–(eq35)` and `R_x`.
* `Papers.arxiv_2409_19240.laplaceSourceKernel_coleInitPotential`: exact single-integral
  (`L477–479`) and corrected split (`L481`) evaluation of `R(x, p)`.
* `Papers.arxiv_2409_19240.hasDerivAt_coleLaplaceSol`,
  `Papers.arxiv_2409_19240.isHeatLaplaceTwoPointBVP_coleLaplaceSol`: BVP verification.
* `Papers.arxiv_2409_19240.boundaryMatrix_mulVec_coleLaplaceSol`,
  `Papers.arxiv_2409_19240.operationalSol_coleLaplaceSol`: $4 \times 4$ boundary system
  `(eq22)` and `(eq19)`/`(eq28)` verification for `(eq34)–(eq35)`.
-/

noncomputable section

@[expose] public section

namespace Papers.arxiv_2409_19240

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Corrected Laplace-domain definitions `(eq34)–(eq35)` -/

/-- Corrected exponential kernel factor `η(ξ, p) = exp(-ξ √p / a)` in §3.2 (`L485`). -/
def coleEta (a p ξ : ℝ) : ℝ :=
  Real.exp (-ξ * Real.sqrt p / a)

/-- Definitional unfolding of `coleEta`. -/
theorem coleEta_def (a p : ℝ) :
    coleEta a p = fun ξ ↦ Real.exp (-ξ * Real.sqrt p / a) := rfl

/-- Pointwise evaluation of `coleEta`. -/
@[simp, grind =]
theorem coleEta_apply (a p ξ : ℝ) :
    coleEta a p ξ = Real.exp (-ξ * Real.sqrt p / a) := rfl

/-- Corrected integral operator `I(l₁, l₂, η, θ) = ∫_{l₁}^{l₂} η(ξ) * exp(θ(ξ)) dξ` (`L488–489`). -/
def coleIntegralOp (l₁ l₂ : ℝ) (η θ : ℝ → ℝ) : ℝ :=
  ∫ ξ in l₁..l₂, η ξ * Real.exp (θ ξ)

/-- Definitional unfolding of `coleIntegralOp`. -/
theorem coleIntegralOp_def (l₁ l₂ : ℝ) (η θ : ℝ → ℝ) :
    coleIntegralOp l₁ l₂ η θ = ∫ ξ in l₁..l₂, η ξ * Real.exp (θ ξ) := rfl

/-- Pointwise evaluation of `coleIntegralOp`. -/
@[simp, grind =]
theorem coleIntegralOp_apply (l₁ l₂ : ℝ) (η θ : ℝ → ℝ) :
    coleIntegralOp l₁ l₂ η θ = ∫ ξ in l₁..l₂, η ξ * Real.exp (θ ξ) := rfl

/-- Constant factor `K(p) = -u₀ / (2 a √p (η(2, p) - 1))` in `(eq34)–(eq35)` (`L500`). -/
def coleK (a p u₀ : ℝ) : ℝ :=
  -u₀ / (2 * a * Real.sqrt p * (coleEta a p 2 - 1))

/-- Definitional unfolding of `coleK`. -/
theorem coleK_def (a p u₀ : ℝ) :
    coleK a p u₀ = -u₀ / (2 * a * Real.sqrt p * (coleEta a p 2 - 1)) := rfl

/-- Pointwise evaluation of `coleK`. -/
@[simp, grind =]
theorem coleK_apply (a p u₀ : ℝ) :
    coleK a p u₀ = -u₀ / (2 * a * Real.sqrt p * (coleEta a p 2 - 1)) := rfl

/-- Corrected `R_x(x, p)` in §3.2 (`L513–514`, corrected `coleEta` definitions). -/
def coleLaplaceSourceDeriv (a p u₀ x : ℝ) : ℝ :=
  -(u₀ / (2 * a ^ 2)) *
    (coleEta a p x * coleIntegralOp 0 x (fun ξ ↦ coleEta a p (-ξ)) (coleTheta a) -
     coleEta a p (-x) * coleIntegralOp x 1 (coleEta a p) (coleTheta a))

/-- Definitional unfolding of `coleLaplaceSourceDeriv`. -/
theorem coleLaplaceSourceDeriv_def (a p u₀ : ℝ) :
    coleLaplaceSourceDeriv a p u₀ = fun x ↦ -(u₀ / (2 * a ^ 2)) *
      (coleEta a p x * coleIntegralOp 0 x (fun ξ ↦ coleEta a p (-ξ)) (coleTheta a) -
       coleEta a p (-x) * coleIntegralOp x 1 (coleEta a p) (coleTheta a)) := rfl

/-- Pointwise evaluation of `coleLaplaceSourceDeriv`. -/
@[simp, grind =]
theorem coleLaplaceSourceDeriv_apply (a p u₀ x : ℝ) :
    coleLaplaceSourceDeriv a p u₀ x = -(u₀ / (2 * a ^ 2)) *
      (coleEta a p x * coleIntegralOp 0 x (fun ξ ↦ coleEta a p (-ξ)) (coleTheta a) -
       coleEta a p (-x) * coleIntegralOp x 1 (coleEta a p) (coleTheta a)) := rfl

/-- Operational Laplace-domain solution `U(x, p)` in `(eq34)` (`L493–495`). -/
def coleLaplaceSol (a p u₀ x : ℝ) : ℝ :=
  coleK a p u₀ * coleIntegralOp 0 1 (coleEta a p) (coleTheta a) *
      (coleEta a p (2 - x) + coleEta a p x) +
    coleK a p u₀ * coleIntegralOp 0 1 (fun ξ ↦ coleEta a p (-ξ)) (coleTheta a) *
      (coleEta a p (2 + x) + coleEta a p (2 - x)) +
    laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) x

/-- Definitional unfolding of `coleLaplaceSol`. -/
theorem coleLaplaceSol_def (a p u₀ : ℝ) :
    coleLaplaceSol a p u₀ = fun x ↦
      coleK a p u₀ * coleIntegralOp 0 1 (coleEta a p) (coleTheta a) *
          (coleEta a p (2 - x) + coleEta a p x) +
        coleK a p u₀ * coleIntegralOp 0 1 (fun ξ ↦ coleEta a p (-ξ)) (coleTheta a) *
          (coleEta a p (2 + x) + coleEta a p (2 - x)) +
        laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) x := rfl

/-- Pointwise evaluation of `coleLaplaceSol`. -/
@[simp, grind =]
theorem coleLaplaceSol_apply (a p u₀ x : ℝ) :
    coleLaplaceSol a p u₀ x =
      coleK a p u₀ * coleIntegralOp 0 1 (coleEta a p) (coleTheta a) *
          (coleEta a p (2 - x) + coleEta a p x) +
        coleK a p u₀ * coleIntegralOp 0 1 (fun ξ ↦ coleEta a p (-ξ)) (coleTheta a) *
          (coleEta a p (2 + x) + coleEta a p (2 - x)) +
        laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) x := rfl

/-- Spatial derivative `U_x(x, p)` of `(eq34)` given in `(eq35)` (`L505–506`). -/
def coleLaplaceSolDeriv (a p u₀ x : ℝ) : ℝ :=
  (Real.sqrt p * coleK a p u₀ / a) * coleIntegralOp 0 1 (coleEta a p) (coleTheta a) *
      (coleEta a p (2 - x) - coleEta a p x) +
    (Real.sqrt p * coleK a p u₀ / a) *
        coleIntegralOp 0 1 (fun ξ ↦ coleEta a p (-ξ)) (coleTheta a) *
      (-coleEta a p (2 + x) + coleEta a p (2 - x)) +
    coleLaplaceSourceDeriv a p u₀ x

/-- Definitional unfolding of `coleLaplaceSolDeriv`. -/
theorem coleLaplaceSolDeriv_def (a p u₀ : ℝ) :
    coleLaplaceSolDeriv a p u₀ = fun x ↦
      (Real.sqrt p * coleK a p u₀ / a) * coleIntegralOp 0 1 (coleEta a p) (coleTheta a) *
          (coleEta a p (2 - x) - coleEta a p x) +
        (Real.sqrt p * coleK a p u₀ / a) *
            coleIntegralOp 0 1 (fun ξ ↦ coleEta a p (-ξ)) (coleTheta a) *
          (-coleEta a p (2 + x) + coleEta a p (2 - x)) +
        coleLaplaceSourceDeriv a p u₀ x := rfl

/-- Pointwise evaluation of `coleLaplaceSolDeriv`. -/
@[simp, grind =]
theorem coleLaplaceSolDeriv_apply (a p u₀ x : ℝ) :
    coleLaplaceSolDeriv a p u₀ x =
      (Real.sqrt p * coleK a p u₀ / a) * coleIntegralOp 0 1 (coleEta a p) (coleTheta a) *
          (coleEta a p (2 - x) - coleEta a p x) +
        (Real.sqrt p * coleK a p u₀ / a) *
            coleIntegralOp 0 1 (fun ξ ↦ coleEta a p (-ξ)) (coleTheta a) *
          (-coleEta a p (2 + x) + coleEta a p (2 - x)) +
        coleLaplaceSourceDeriv a p u₀ x := rfl

/-! ### Kernel representations, derivatives, and BVP verification -/

private lemma hasDerivAt_lin_mul'' (c x : ℝ) : HasDerivAt (fun z : ℝ ↦ c * z) c x := by
  simpa using (hasDerivAt_id x).const_mul c

private lemma coleEta_mul (a p x y : ℝ) :
    coleEta a p x * coleEta a p y = coleEta a p (x + y) := by
  rw [coleEta_apply, coleEta_apply, coleEta_apply, ← Real.exp_add]; congr 1; ring

private lemma coleEta_neg_mul (a p x : ℝ) : coleEta a p x * coleEta a p (-x) = 1 := by
  rw [coleEta_mul, add_neg_cancel, coleEta_apply, neg_zero, zero_mul, zero_div, Real.exp_zero]

private lemma coleEta_zero (a p : ℝ) : coleEta a p 0 = 1 := by
  rw [coleEta_apply, neg_zero, zero_mul, zero_div, Real.exp_zero]

/-- Closed-form representations of `laplaceSourceKernel` for Example 2 (`L477–481`, with corrected
`coleEta` signs in the split): matches both the single kernel integral and the split form via
`coleIntegralOp`. -/
theorem laplaceSourceKernel_coleInitPotential {a p : ℝ} (ha : a ≠ 0) (_hp : 0 < p) (u₀ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) x =
      (u₀ / (2 * a * Real.sqrt p)) *
          ∫ ξ in (0 : ℝ)..1,
            Real.exp (-(2 * |ξ - x| * a * Real.pi * Real.sqrt p -
              Real.cos (Real.pi * ξ) + 1) / (2 * a ^ 2 * Real.pi)) ∧
      laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) x =
        (u₀ / (2 * a * Real.sqrt p)) *
          (coleEta a p x * coleIntegralOp 0 x (fun ξ ↦ coleEta a p (-ξ)) (coleTheta a) +
           coleEta a p (-x) * coleIntegralOp x 1 (coleEta a p) (coleTheta a)) := by
  have hL : laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) x =
      (u₀ / (2 * a * Real.sqrt p)) *
        ∫ ξ in (0 : ℝ)..1, Real.exp (-|ξ - x| * Real.sqrt p / a) * Real.exp (coleTheta a ξ) := by
    rw [laplaceSourceKernel_apply, zero_add, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by rw [coleInitPotential_apply]; ring
  constructor
  · rw [hL]; congr 1
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [← Real.exp_add, coleTheta_apply]; congr 1; field_simp [ha, Real.pi_ne_zero]; ring
  · rw [hL]; congr 1
    have hint : IntervalIntegrable
        (fun ξ ↦ Real.exp (-|ξ - x| * Real.sqrt p / a) * Real.exp (coleTheta a ξ)) volume 0 1 := by
      simp_rw [coleTheta_apply]
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right hx.2))
      (hint.mono_set (by
        rw [Set.uIcc_of_le hx.2, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left hx.1))
    rw [← hadj]
    have hl : (∫ ξ in (0 : ℝ)..x,
        Real.exp (-|ξ - x| * Real.sqrt p / a) * Real.exp (coleTheta a ξ)) =
        coleEta a p x * coleIntegralOp 0 x (fun ξ ↦ coleEta a p (-ξ)) (coleTheta a) := by
      rw [coleIntegralOp_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le hx.1] at hξ
      rw [abs_of_nonpos (sub_nonpos.mpr hξ.2), ← mul_assoc, coleEta_mul]
      change Real.exp (-(-(ξ - x)) * Real.sqrt p / a) * Real.exp (coleTheta a ξ) =
        coleEta a p (x + -ξ) * Real.exp (coleTheta a ξ)
      rw [coleEta_apply]; congr 2; ring
    have hr : (∫ ξ in x..1,
        Real.exp (-|ξ - x| * Real.sqrt p / a) * Real.exp (coleTheta a ξ)) =
        coleEta a p (-x) * coleIntegralOp x 1 (coleEta a p) (coleTheta a) := by
      rw [coleIntegralOp_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le hx.2] at hξ
      rw [abs_of_nonneg (sub_nonneg.mpr hξ.1), ← mul_assoc, coleEta_mul]
      change Real.exp (-(ξ - x) * Real.sqrt p / a) * Real.exp (coleTheta a ξ) =
        coleEta a p (-x + ξ) * Real.exp (coleTheta a ξ)
      rw [coleEta_apply]; congr 2; ring
    rw [hl, hr]

private lemma coleEta_shift_hasDerivAt (a p c₀ c₁ x : ℝ) :
    HasDerivAt (fun y ↦ coleEta a p (c₀ + c₁ * y))
      ((-c₁ * Real.sqrt p / a) * coleEta a p (c₀ + c₁ * x)) x := by
  have h1 : HasDerivAt (fun y ↦ -(c₀ + c₁ * y) * Real.sqrt p / a) (-c₁ * Real.sqrt p / a) x :=
    (((((hasDerivAt_lin_mul'' c₁ x).const_add c₀).neg).mul_const
      (Real.sqrt p)).div_const a).congr_deriv (by ring)
  simp_rw [coleEta_apply]
  exact (h1.exp).congr_deriv (by ring)

private lemma coleEta_hasDerivAt (a p c x : ℝ) :
    HasDerivAt (fun y ↦ coleEta a p (c * y)) ((-c * Real.sqrt p / a) * coleEta a p (c * x)) x := by
  simpa using coleEta_shift_hasDerivAt a p 0 c x

private lemma hasDerivAt_laplaceSourceKernel_cole (a p u₀ x : ℝ) (ha : a ≠ 0) (hp : 0 < p)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) y)
      (coleLaplaceSourceDeriv a p u₀ x) x ∧
    HasDerivAt (fun y ↦ coleLaplaceSourceDeriv a p u₀ y)
      ((p / a ^ 2) * laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) x -
        coleInitPotential a u₀ x / a ^ 2) x := by
  have hq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hq2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  set f₁ : ℝ → ℝ := fun ξ ↦ coleEta a p (-ξ) * Real.exp (coleTheta a ξ)
  set f₂ : ℝ → ℝ := fun ξ ↦ coleEta a p ξ * Real.exp (coleTheta a ξ)
  have hf₁c : Continuous f₁ := by
    change Continuous fun ξ ↦ coleEta a p (-ξ) * Real.exp (coleTheta a ξ)
    simp only [coleEta_apply, coleTheta_apply]; fun_prop
  have hf₂c : Continuous f₂ := by
    change Continuous fun ξ ↦ coleEta a p ξ * Real.exp (coleTheta a ξ)
    simp only [coleEta_apply, coleTheta_apply]; fun_prop
  set I₁ : ℝ → ℝ := fun y ↦ ∫ ξ in (0 : ℝ)..y, f₁ ξ
  set I₂ : ℝ → ℝ := fun y ↦ ∫ ξ in y..1, f₂ ξ
  have hI₁ : ∀ y, HasDerivAt I₁ (f₁ y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hf₁c.intervalIntegrable 0 y)
      (hf₁c.stronglyMeasurableAtFilter _ _) hf₁c.continuousAt
  have hI₂ : ∀ y, HasDerivAt I₂ (-f₂ y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_left (hf₂c.intervalIntegrable y 1)
      (hf₂c.stronglyMeasurableAtFilter _ _) hf₂c.continuousAt
  have he₁ : ∀ y, HasDerivAt (fun z ↦ coleEta a p z) ((-Real.sqrt p / a) * coleEta a p y) y :=
    fun y ↦ by simpa using coleEta_hasDerivAt a p 1 y
  have he₂ : ∀ y, HasDerivAt (fun z ↦ coleEta a p (-z)) ((Real.sqrt p / a) * coleEta a p (-y)) y :=
    fun y ↦ by simpa using coleEta_hasDerivAt a p (-1) y
  have hP₁ : ∀ y, HasDerivAt (fun z ↦ coleEta a p z * I₁ z)
      ((-Real.sqrt p / a) * (coleEta a p y * I₁ y) + coleEta a p y * f₁ y) y := fun y ↦
    ((he₁ y).mul (hI₁ y)).congr_deriv (by ring)
  have hP₂ : ∀ y, HasDerivAt (fun z ↦ coleEta a p (-z) * I₂ z)
      ((Real.sqrt p / a) * (coleEta a p (-y) * I₂ y) - coleEta a p (-y) * f₂ y) y := fun y ↦
    ((he₂ y).mul (hI₂ y)).congr_deriv (by ring)
  have heta1 : coleEta a p x * f₁ x = Real.exp (coleTheta a x) := by
    change coleEta a p x * (coleEta a p (-x) * Real.exp (coleTheta a x)) = _
    rw [← mul_assoc, coleEta_neg_mul a p x, one_mul]
  have heta2 : coleEta a p (-x) * f₂ x = Real.exp (coleTheta a x) := by
    change coleEta a p (-x) * (coleEta a p x * Real.exp (coleTheta a x)) = _
    rw [← mul_assoc, mul_comm (coleEta a p (-x)), coleEta_neg_mul a p x, one_mul]
  have hR_split : HasDerivAt (fun y ↦ (u₀ / (2 * a * Real.sqrt p)) *
      (coleEta a p y * I₁ y + coleEta a p (-y) * I₂ y)) (coleLaplaceSourceDeriv a p u₀ x) x := by
    refine (((hP₁ x).add (hP₂ x)).const_mul (u₀ / (2 * a * Real.sqrt p))).congr_deriv ?_
    rw [coleLaplaceSourceDeriv_apply, coleIntegralOp_apply, coleIntegralOp_apply]
    change (u₀ / (2 * a * Real.sqrt p)) * ((-Real.sqrt p / a) * (coleEta a p x * I₁ x) +
      coleEta a p x * f₁ x + ((Real.sqrt p / a) * (coleEta a p (-x) * I₂ x) -
      coleEta a p (-x) * f₂ x)) = -(u₀ / (2 * a ^ 2)) *
        (coleEta a p x * I₁ x - coleEta a p (-x) * I₂ x)
    rw [show (-Real.sqrt p / a) * (coleEta a p x * I₁ x) + coleEta a p x * f₁ x +
        ((Real.sqrt p / a) * (coleEta a p (-x) * I₂ x) - coleEta a p (-x) * f₂ x) =
        -(Real.sqrt p / a) * (coleEta a p x * I₁ x - coleEta a p (-x) * I₂ x) +
          (coleEta a p x * f₁ x - coleEta a p (-x) * f₂ x) by ring,
      heta1, heta2, sub_self, add_zero]
    field_simp [ha, hq_pos.ne']
  have hR_on : Set.EqOn (fun y ↦ laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) y)
      (fun y ↦ (u₀ / (2 * a * Real.sqrt p)) * (coleEta a p y * I₁ y + coleEta a p (-y) * I₂ y))
      (Set.Icc 0 1) := fun y hy ↦ (laplaceSourceKernel_coleInitPotential ha hp u₀ hy).2
  have hR_le0 : ∀ y ≤ (0 : ℝ), laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) y =
      (u₀ / (2 * a * Real.sqrt p)) * (coleEta a p (-y) * I₂ 0) := fun y hy ↦ by
    rw [laplaceSourceKernel_apply, zero_add, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hξ
    rw [abs_of_nonneg (by linarith [hξ.1]), coleInitPotential_apply]
    have hexp : Real.exp (-(ξ - y) * Real.sqrt p / a) = coleEta a p (-y) * coleEta a p ξ := by
      rw [coleEta_mul]; simp only [coleEta_apply]; congr 1; ring
    change u₀ * Real.exp (coleTheta a ξ) / (2 * a * Real.sqrt p) *
      Real.exp (-(ξ - y) * Real.sqrt p / a) =
      u₀ / (2 * a * Real.sqrt p) * (coleEta a p (-y) * (coleEta a p ξ * Real.exp (coleTheta a ξ)))
    rw [hexp]; ring
  have hR_ge1 : ∀ y ≥ (1 : ℝ), laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) y =
      (u₀ / (2 * a * Real.sqrt p)) * (coleEta a p y * I₁ 1) := fun y hy ↦ by
    rw [laplaceSourceKernel_apply, zero_add, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hξ
    rw [abs_of_nonpos (by linarith [hξ.2]), coleInitPotential_apply]
    have hexp : Real.exp (-(-(ξ - y)) * Real.sqrt p / a) = coleEta a p y * coleEta a p (-ξ) := by
      rw [coleEta_mul]; simp only [coleEta_apply]; congr 1; ring
    change u₀ * Real.exp (coleTheta a ξ) / (2 * a * Real.sqrt p) *
      Real.exp (-(-(ξ - y)) * Real.sqrt p / a) =
      u₀ / (2 * a * Real.sqrt p) *
        (coleEta a p y * (coleEta a p (-ξ) * Real.exp (coleTheta a ξ)))
    rw [hexp]; ring
  have hR_deriv : HasDerivAt (fun y ↦ laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) y)
      (coleLaplaceSourceDeriv a p u₀ x) x := by
    have hsw : HasDerivWithinAt (fun y ↦ laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) y)
        (coleLaplaceSourceDeriv a p u₀ x) (Set.Icc 0 1) x :=
      hR_split.hasDerivWithinAt.congr hR_on (hR_on hx)
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · have hd : HasDerivAt (fun y ↦ (u₀ / (2 * a * Real.sqrt p)) * (coleEta a p (-y) * I₂ 0))
          (coleLaplaceSourceDeriv a p u₀ 0) 0 := by
        refine (((he₂ 0).mul_const (I₂ 0)).const_mul (u₀ / (2 * a * Real.sqrt p))).congr_deriv ?_
        rw [coleLaplaceSourceDeriv_apply, coleIntegralOp_apply, coleIntegralOp_apply,
          intervalIntegral.integral_same, mul_zero, zero_sub, neg_zero, coleEta_zero]
        change (u₀ / (2 * a * Real.sqrt p)) * ((Real.sqrt p / a) * 1 * I₂ 0) =
          -(u₀ / (2 * a ^ 2)) * -(1 * I₂ 0)
        field_simp [ha, hq_pos.ne']
      have hun := ((hd.hasDerivWithinAt (s := Set.Iic 0)).congr
        (fun y hy ↦ hR_le0 y hy) (hR_le0 0 le_rfl)).union hsw
      rw [Set.Iic_union_Icc_eq_Iic zero_le_one] at hun
      exact hun.hasDerivAt (Iic_mem_nhds zero_lt_one)
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · have hd : HasDerivAt (fun y ↦ (u₀ / (2 * a * Real.sqrt p)) * (coleEta a p y * I₁ 1))
            (coleLaplaceSourceDeriv a p u₀ 1) 1 := by
          refine (((he₁ 1).mul_const (I₁ 1)).const_mul (u₀ / (2 * a * Real.sqrt p))).congr_deriv ?_
          rw [coleLaplaceSourceDeriv_apply, coleIntegralOp_apply, coleIntegralOp_apply,
            intervalIntegral.integral_same, mul_zero, sub_zero]
          change (u₀ / (2 * a * Real.sqrt p)) * ((-Real.sqrt p / a) * coleEta a p 1 * I₁ 1) =
            -(u₀ / (2 * a ^ 2)) * (coleEta a p 1 * I₁ 1)
          field_simp [ha, hq_pos.ne']
        have hun := hsw.union ((hd.hasDerivWithinAt (s := Set.Ici 1)).congr
          (fun y hy ↦ hR_ge1 y hy) (hR_ge1 1 le_rfl))
        rw [Set.Icc_union_Ici_eq_Ici zero_le_one] at hun
        exact hun.hasDerivAt (Ici_mem_nhds zero_lt_one)
      · exact hsw.hasDerivAt (Icc_mem_nhds hx0 hx1)
  refine ⟨hR_deriv, ?_⟩
  have hRx_eq : (fun y ↦ coleLaplaceSourceDeriv a p u₀ y) =
      fun y ↦ -(u₀ / (2 * a ^ 2)) * (coleEta a p y * I₁ y - coleEta a p (-y) * I₂ y) :=
    funext fun y ↦ by rw [coleLaplaceSourceDeriv_apply, coleIntegralOp_apply, coleIntegralOp_apply]
  rw [hRx_eq]
  refine (((hP₁ x).sub (hP₂ x)).const_mul (-(u₀ / (2 * a ^ 2)))).congr_deriv ?_
  rw [(laplaceSourceKernel_coleInitPotential ha hp u₀ hx).2, coleInitPotential_apply]
  change -(u₀ / (2 * a ^ 2)) * ((-Real.sqrt p / a) * (coleEta a p x * I₁ x) +
    coleEta a p x * f₁ x - ((Real.sqrt p / a) * (coleEta a p (-x) * I₂ x) -
    coleEta a p (-x) * f₂ x)) = _
  rw [show (-Real.sqrt p / a) * (coleEta a p x * I₁ x) + coleEta a p x * f₁ x -
      ((Real.sqrt p / a) * (coleEta a p (-x) * I₂ x) - coleEta a p (-x) * f₂ x) =
      -(Real.sqrt p / a) * (coleEta a p x * I₁ x + coleEta a p (-x) * I₂ x) +
      (coleEta a p x * f₁ x + coleEta a p (-x) * f₂ x) by ring, heta1, heta2,
    coleIntegralOp_apply, coleIntegralOp_apply]
  field_simp [ha, hq_pos.ne']
  ring_nf; rw [hq2]; ring

/-- For `a ≠ 0`, `p > 0`, `x ∈ [0, 1]`, `coleLaplaceSol` has deriv `coleLaplaceSolDeriv`. -/
theorem hasDerivAt_coleLaplaceSol {a p : ℝ} (ha : a ≠ 0) (hp : 0 < p) (u₀ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ coleLaplaceSol a p u₀ y) (coleLaplaceSolDeriv a p u₀ x) x := by
  have hR := (hasDerivAt_laplaceSourceKernel_cole a p u₀ x ha hp hx).1
  have hA : HasDerivAt (fun y ↦ coleEta a p (2 - y))
      ((Real.sqrt p / a) * coleEta a p (2 - x)) x := by
    simpa [sub_eq_add_neg, neg_one_mul] using coleEta_shift_hasDerivAt a p 2 (-1) x
  have hB : HasDerivAt (fun y ↦ coleEta a p (2 + y))
      ((-Real.sqrt p / a) * coleEta a p (2 + x)) x := by
    simpa [one_mul] using coleEta_shift_hasDerivAt a p 2 1 x
  have hC : HasDerivAt (fun y ↦ coleEta a p y) ((-Real.sqrt p / a) * coleEta a p x) x := by
    simpa using coleEta_hasDerivAt a p 1 x
  simp_rw [coleLaplaceSol_def]
  refine ((((hA.add hC).const_mul _).add ((hB.add hA).const_mul _)).add hR).congr_deriv ?_
  rw [coleLaplaceSolDeriv_apply]; ring

/-- `deriv (coleLaplaceSol a p u₀) x = coleLaplaceSolDeriv a p u₀ x` for `x ∈ [0, 1]`. -/
theorem deriv_coleLaplaceSol {a p : ℝ} (ha : a ≠ 0) (hp : 0 < p) (u₀ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun y ↦ coleLaplaceSol a p u₀ y) x = coleLaplaceSolDeriv a p u₀ x :=
  (hasDerivAt_coleLaplaceSol ha hp u₀ hx).deriv

private lemma hasDerivAt_coleLaplaceSolDeriv {a p : ℝ} (ha : a ≠ 0) (hp : 0 < p) (u₀ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (coleLaplaceSolDeriv a p u₀)
      ((p / a ^ 2) * coleLaplaceSol a p u₀ x - coleInitPotential a u₀ x / a ^ 2) x := by
  have hq2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hRx := (hasDerivAt_laplaceSourceKernel_cole a p u₀ x ha hp hx).2
  have hA : HasDerivAt (fun y ↦ coleEta a p (2 - y))
      ((Real.sqrt p / a) * coleEta a p (2 - x)) x := by
    simpa [sub_eq_add_neg, neg_one_mul] using coleEta_shift_hasDerivAt a p 2 (-1) x
  have hB : HasDerivAt (fun y ↦ coleEta a p (2 + y))
      ((-Real.sqrt p / a) * coleEta a p (2 + x)) x := by
    simpa [one_mul] using coleEta_shift_hasDerivAt a p 2 1 x
  have hC : HasDerivAt (fun y ↦ coleEta a p y) ((-Real.sqrt p / a) * coleEta a p x) x := by
    simpa using coleEta_hasDerivAt a p 1 x
  simp_rw [coleLaplaceSolDeriv_def]
  refine ((((hA.sub hC).const_mul _).add ((hB.neg.add hA).const_mul _)).add hRx).congr_deriv ?_
  rw [coleLaplaceSol_apply]; ring_nf; rw [hq2]; ring

/-- `coleLaplaceSol a p u₀` solves `IsHeatLaplaceTwoPointBVP a p 0 1 0 0 (coleInitPotential a u₀)`
for all `a ≠ 0` and `0 < p`. -/
theorem isHeatLaplaceTwoPointBVP_coleLaplaceSol {a p : ℝ} (ha : a ≠ 0) (hp : 0 < p) (u₀ : ℝ) :
    IsHeatLaplaceTwoPointBVP a p 0 1 0 0 (coleInitPotential a u₀) (coleLaplaceSol a p u₀) := by
  have hq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hη_ne : coleEta a p 2 - 1 ≠ 0 := by
    rw [coleEta_apply]; intro h
    have h0 := (div_eq_zero_iff.mp (Real.exp_injective (by
      simpa [Real.exp_zero] using sub_eq_zero.mp h))).resolve_right ha
    linarith
  have hcontUx : ContinuousOn (deriv (coleLaplaceSol a p u₀)) (Set.Icc 0 1) :=
    ContinuousOn.congr (f := coleLaplaceSolDeriv a p u₀)
      (fun x hx ↦ (hasDerivAt_coleLaplaceSolDeriv ha hp u₀ hx).continuousAt.continuousWithinAt)
      fun x hx ↦ deriv_coleLaplaceSol ha hp u₀ hx
  refine isHeatLaplaceTwoPointBVP_iff.mpr (isLaplaceTwoPointBVP_iff.mpr
    ⟨ha, zero_lt_one, by positivity, by positivity,
      fun x hx ↦ (hasDerivAt_coleLaplaceSol ha hp u₀ hx).continuousAt.continuousWithinAt, hcontUx,
      fun x hx ↦ (hasDerivAt_coleLaplaceSol ha hp u₀ hx).differentiableAt, ?_, ?_, ?_⟩)
  · intro x hx
    have hUx_on : Set.EqOn (deriv (coleLaplaceSol a p u₀)) (coleLaplaceSolDeriv a p u₀)
        (Set.Ioo 0 1) := fun y hy ↦ deriv_coleLaplaceSol ha hp u₀ (Set.Ioo_subset_Icc_self hy)
    have hd2 : HasDerivAt (deriv (coleLaplaceSol a p u₀))
        ((p / a ^ 2) * coleLaplaceSol a p u₀ x - coleInitPotential a u₀ x / a ^ 2) x :=
      (hasDerivAt_coleLaplaceSolDeriv ha hp u₀ (Set.Ioo_subset_Icc_self hx)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo 0 1, isOpen_Ioo.mem_nhds hx, hUx_on⟩)
    refine ⟨hd2.differentiableAt, ?_⟩
    rw [hd2.deriv]; field_simp [ha]; ring
  · rw [deriv_coleLaplaceSol ha hp u₀ ⟨le_rfl, zero_le_one⟩, coleLaplaceSolDeriv_apply,
      coleLaplaceSourceDeriv_apply, coleK_apply]
    simp only [coleIntegralOp_apply, intervalIntegral.integral_same, mul_zero, zero_sub, zero_mul,
      zero_add, sub_zero, add_zero, neg_zero, coleEta_zero, neg_add_cancel]
    field_simp [ha, hq_pos.ne', hη_ne]; ring
  · rw [deriv_coleLaplaceSol ha hp u₀ ⟨zero_le_one, le_rfl⟩, coleLaplaceSolDeriv_apply,
      coleLaplaceSourceDeriv_apply, coleK_apply]
    simp only [coleIntegralOp_apply, intervalIntegral.integral_same, mul_zero, sub_zero, zero_mul,
      zero_add]
    rw [show (2 : ℝ) - 1 = 1 by ring, sub_self, mul_zero, zero_add,
      show (2 : ℝ) + 1 = 1 + 2 by ring, ← coleEta_mul]
    field_simp [ha, hq_pos.ne', hη_ne]; ring

/-- Corrected $4 \times 4$ boundary system `(eq22)` for Example 2:
`boundaryMatrix *ᵥ boundaryVec = boundaryRhs`. -/
theorem boundaryMatrix_mulVec_coleLaplaceSol {a p : ℝ} (ha : a ≠ 0) (hp : 0 < p) (u₀ : ℝ) :
    Matrix.mulVec (boundaryMatrix a 0 p 0 1 0 (2 * a ^ 2) 0 (2 * a ^ 2))
        (boundaryVec 0 1 (coleLaplaceSol a p u₀)) =
      boundaryRhs 0 0
        (laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) 0)
        (laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀) 1) := by
  have hbvp := isHeatLaplaceTwoPointBVP_coleLaplaceSol ha hp u₀
  rw [isHeatLaplaceTwoPointBVP_iff] at hbvp
  have hcont : ContinuousOn (coleInitPotential a u₀) (Set.Icc 0 1) := by
    simp_rw [coleInitPotential_def, coleTheta_apply]
    exact Continuous.continuousOn (by fun_prop)
  exact (isLaplaceTwoPointBVP_implies_operationalSol hbvp (by linarith) hcont).1

/-- Operational representation `(eq19)` reproduces `coleLaplaceSol` `(eq34)` on `[0, 1]`. -/
theorem operationalSol_coleLaplaceSol {a p : ℝ} (ha : a ≠ 0) (hp : 0 < p) (u₀ : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    operationalSol a 0 p 0 1
      (coleLaplaceSol a p u₀ 0) (deriv (coleLaplaceSol a p u₀) 0)
      (coleLaplaceSol a p u₀ 1) (deriv (coleLaplaceSol a p u₀) 1)
      (laplaceSourceKernel a 0 p 0 1 (coleInitPotential a u₀)) x =
      coleLaplaceSol a p u₀ x := by
  have hbvp := isHeatLaplaceTwoPointBVP_coleLaplaceSol ha hp u₀
  rw [isHeatLaplaceTwoPointBVP_iff] at hbvp
  have hcont : ContinuousOn (coleInitPotential a u₀) (Set.Icc 0 1) := by
    simp_rw [coleInitPotential_def, coleTheta_apply]
    exact Continuous.continuousOn (by fun_prop)
  exact ((isLaplaceTwoPointBVP_implies_operationalSol hbvp (by linarith) hcont).2.1 x hx).symm

end Papers.arxiv_2409_19240
