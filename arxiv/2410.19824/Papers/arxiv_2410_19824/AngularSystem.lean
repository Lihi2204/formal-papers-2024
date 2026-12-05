module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Chandrasekhar, Christopher K. R. T.
   Jones, Blake Barker, Rodman Linn, "The impact of a wind switch on the stability of traveling
   fronts in a reaction-diffusion model of fire propagation", arXiv:2410.19824 (v1),
   https://arxiv.org/abs/2410.19824. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19824.WindSwitchFronts

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Angular Eigenvalue ODE and Linearized Sturm–Liouville Problem

Formalization of the intersection classification, tangent orientation determinant, polar angular
eigenvalue ODE, asymptotic equilibria, and Sturm–Liouville weight from Section 6.2
(eqs. (20)–(23)) and Section 4 (eq. (8)) of Chandrasekhar, Jones, Barker, and Linn
(`arXiv:2410.19824v1`).

## Main declarations

* Intersection types & determinant: `Papers.arxiv_2410_19824.IsType1Intersection`,
  `IsType2Intersection`, `windSwitchTangentDet`, `windSwitchTangentDet_eq_cross`,
  `windSwitchTangentDet_deriv_eq`, `windSwitchTangentDet_neg_of_type1`,
  `windSwitchTangentDet_pos_of_type2`.
* Angular eigenvalue system & equilibria: `angularEigenRhs`, `IsAngularEigenSol`,
  `thetaRightUnstable`, `thetaRightStable`, `thetaLeftUnstable`, `thetaLeftStable`,
  `angularEigenRhs_thetaRightUnstable_eq_zero`, `angularEigenRhs_thetaRightStable_eq_zero`,
  `angularEigenRhs_thetaLeftUnstable_eq_zero`, `angularEigenRhs_thetaLeftStable_eq_zero`,
  `polar_to_angularEigenSol`.
* Sturm–Liouville integrating weight & linearized eigenvalue problem: `slWeight`, `slWeight_pos`,
  `continuous_slWeight`, `hasDerivAt_slWeight_left`, `hasDerivAt_slWeight_right`,
  `IsLinearizedEigenSol`, `IsLinearizedEigenvalue`.

## Source correspondence

* Section 6.2, eq. (20): `IsType1Intersection`, `IsType2Intersection`, `windSwitchTangentDet`,
  `windSwitchTangentDet_eq_cross`, `windSwitchTangentDet_deriv_eq`.
* Section 6.2, eq. (21): `angularEigenRhs`, `IsAngularEigenSol`,
  `polar_to_angularEigenSol`.
* Section 6.2, eqs. (22)–(23): `thetaRightUnstable`,
  `thetaRightStable`, `thetaLeftUnstable`, `thetaLeftStable`,
  `angularEigenRhs_thetaRightUnstable_eq_zero`, `angularEigenRhs_thetaRightStable_eq_zero`,
  `angularEigenRhs_thetaLeftUnstable_eq_zero`, `angularEigenRhs_thetaLeftStable_eq_zero`.
* Section 4, eq. (8) & Section 6.2: `slWeight`, `IsLinearizedEigenSol`,
  `IsLinearizedEigenvalue`.

## Formalization notes

* Section 6.2 (`main.tex:437`) swaps the inequalities in the introductory sentence
  (`α < β` vs. `β < α`), whereas Case 1 (`main.tex:441`, `α > β`) defines Type 1 intersections
  and Case 2 (`main.tex:477`, `α < β`) defines Type 2 intersections; additionally, eq. (20)
  (`main.tex:452`) writes `det(A) = (c₁* - c₂*) s² = (β - α) s²`, which is negative for Type 1
  (`β < α`) and positive for Type 2 (`α < β`).
* Eqs. (22)–(23) (`main.tex:463-464`) print `-(c + β)` and `-(c + α)`
  instead of `-(c - β)` and `-(c - α)` from eq. (21); the true equilibria of eq. (21) at `±∞`
  use `-(c - β)` and `-(c - α)` (with `l = -f'(0)`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2410_19824

/-! ### 1. Intersection Classification and Tangent Orientation Determinant -/

section IntersectionClassification

/-- A Type 1 (convergent-wind) intersection occurs when the upstream wind exceeds the downstream
wind (`β < α`). -/
def IsType1Intersection (α β : ℝ) : Prop := β < α

theorem isType1Intersection_def (α β : ℝ) : IsType1Intersection α β = (β < α) := rfl

@[simp, grind =]
theorem isType1Intersection_iff {α β : ℝ} : IsType1Intersection α β ↔ β < α := Iff.rfl

/-- A Type 2 (divergent-wind) intersection occurs when the downstream wind exceeds the upstream
wind (`α < β`). -/
def IsType2Intersection (α β : ℝ) : Prop := α < β

theorem isType2Intersection_def (α β : ℝ) : IsType2Intersection α β = (α < β) := rfl

@[simp, grind =]
theorem isType2Intersection_iff {α β : ℝ} : IsType2Intersection α β ↔ α < β := Iff.rfl

/-- Determinant `(β - α) * s₀ ^ 2` of the matrix `[[u'₋, u'₊], [s'₋, s'₊]]` formed by the left
and right vector fields at the wind switch `z = 0` with `u'₋ = u'₊ = s₀`. -/
def windSwitchTangentDet (α β s₀ : ℝ) : ℝ := (β - α) * s₀ ^ 2

theorem windSwitchTangentDet_def (α β s₀ : ℝ) :
    windSwitchTangentDet α β s₀ = (β - α) * s₀ ^ 2 := rfl

@[simp, grind =]
theorem windSwitchTangentDet_apply (α β s₀ : ℝ) :
    windSwitchTangentDet α β s₀ = (β - α) * s₀ ^ 2 := rfl

/-- Algebraic expansion of `windSwitchTangentDet` as `u'₋ s'₊ - s'₋ u'₊` at `(u₀, s₀)`. -/
theorem windSwitchTangentDet_eq_cross (f : ℝ → ℝ) (c u₀ α β s₀ : ℝ) :
    s₀ * (-(c - β) * s₀ - f u₀) - (-(c - α) * s₀ - f u₀) * s₀ =
      windSwitchTangentDet α β s₀ := by
  rw [windSwitchTangentDet_apply]; ring

/-- Along a wind-switch traveling front `u`, the cross-determinant of the one-sided tangent
vectors `(u'(0), u''(0⁻))` and `(u'(0), u''(0⁺))` equals `windSwitchTangentDet α β (deriv u 0)`. -/
theorem windSwitchTangentDet_deriv_eq {f : ℝ → ℝ} {u₂ α β c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsWindSwitchFront f u₂ α β c u) :
    deriv u 0 * derivWithin (deriv u) (Ici 0) 0 -
      derivWithin (deriv u) (Iic 0) 0 * deriv u 0 =
      windSwitchTangentDet α β (deriv u 0) := by
  rw [(hasDerivWithinAt_deriv_Ici_zero hf hu).derivWithin (uniqueDiffWithinAt_Ici 0),
    (hasDerivWithinAt_deriv_Iic_zero hf hu).derivWithin (uniqueDiffWithinAt_Iic 0)]
  exact windSwitchTangentDet_eq_cross f c (u 0) α β (deriv u 0)

/-- At a Type 1 intersection (`β < α`) with `s₀ ≠ 0`, `windSwitchTangentDet α β s₀ < 0`. -/
theorem windSwitchTangentDet_neg_of_type1 {α β s₀ : ℝ} (hαβ : IsType1Intersection α β)
    (hs₀ : s₀ ≠ 0) : windSwitchTangentDet α β s₀ < 0 :=
  mul_neg_of_neg_of_pos (sub_neg.mpr hαβ) (sq_pos_of_ne_zero hs₀)

/-- At a Type 2 intersection (`α < β`) with `s₀ ≠ 0`, `0 < windSwitchTangentDet α β s₀`. -/
theorem windSwitchTangentDet_pos_of_type2 {α β s₀ : ℝ} (hαβ : IsType2Intersection α β)
    (hs₀ : s₀ ≠ 0) : 0 < windSwitchTangentDet α β s₀ :=
  mul_pos (sub_pos.mpr hαβ) (sq_pos_of_ne_zero hs₀)

end IntersectionClassification

/-! ### 2. Angular Eigenvalue ODE and Asymptotic Equilibria -/

section AngularSystem

/-- Right-hand side `-(f'(u) - ω) cos² θ - (c - w) cos θ sin θ - sin² θ` of the angular
eigenvalue differential equation. -/
def angularEigenRhs (df_u c w ω θ : ℝ) : ℝ :=
  -(df_u - ω) * Real.cos θ ^ 2 - (c - w) * Real.cos θ * Real.sin θ - Real.sin θ ^ 2

theorem angularEigenRhs_def (df_u c w ω θ : ℝ) :
    angularEigenRhs df_u c w ω θ =
      -(df_u - ω) * Real.cos θ ^ 2 - (c - w) * Real.cos θ * Real.sin θ - Real.sin θ ^ 2 := rfl

@[simp, grind =]
theorem angularEigenRhs_apply (df_u c w ω θ : ℝ) :
    angularEigenRhs df_u c w ω θ =
      -(df_u - ω) * Real.cos θ ^ 2 - (c - w) * Real.cos θ * Real.sin θ - Real.sin θ ^ 2 := rfl

/-- A continuous angle function `θ : ℝ → ℝ` solves the piecewise-autonomous angular eigenvalue
system along `u` with damping `c - α` on `(-∞, 0)` and `c - β` on `(0, ∞)`. -/
def IsAngularEigenSol (f : ℝ → ℝ) (α β c ω : ℝ) (u θ : ℝ → ℝ) : Prop :=
  Continuous θ ∧
    (∀ z < 0, HasDerivAt θ (angularEigenRhs (deriv f (u z)) c α ω (θ z)) z) ∧
    (∀ z > 0, HasDerivAt θ (angularEigenRhs (deriv f (u z)) c β ω (θ z)) z)

theorem isAngularEigenSol_def (f : ℝ → ℝ) (α β c ω : ℝ) (u θ : ℝ → ℝ) :
    IsAngularEigenSol f α β c ω u θ =
      (Continuous θ ∧
        (∀ z < 0, HasDerivAt θ (angularEigenRhs (deriv f (u z)) c α ω (θ z)) z) ∧
        (∀ z > 0, HasDerivAt θ (angularEigenRhs (deriv f (u z)) c β ω (θ z)) z)) := rfl

@[simp, grind =]
theorem isAngularEigenSol_iff {f : ℝ → ℝ} {α β c ω : ℝ} {u θ : ℝ → ℝ} :
    IsAngularEigenSol f α β c ω u θ ↔
      Continuous θ ∧
        (∀ z < 0, HasDerivAt θ (angularEigenRhs (deriv f (u z)) c α ω (θ z)) z) ∧
        (∀ z > 0, HasDerivAt θ (angularEigenRhs (deriv f (u z)) c β ω (θ z)) z) := Iff.rfl

/-- Unstable asymptotic angle `θ⁺_u` at `+∞` (`u → u₂`, wind `β`). -/
def thetaRightUnstable (df_u₂ c β ω : ℝ) : ℝ :=
  Real.arctan ((-(c - β) + Real.sqrt ((c - β) ^ 2 + 4 * (ω - df_u₂))) / 2)

theorem thetaRightUnstable_def (df_u₂ c β ω : ℝ) :
    thetaRightUnstable df_u₂ c β ω =
      Real.arctan ((-(c - β) + Real.sqrt ((c - β) ^ 2 + 4 * (ω - df_u₂))) / 2) := rfl

@[simp, grind =]
theorem thetaRightUnstable_apply (df_u₂ c β ω : ℝ) :
    thetaRightUnstable df_u₂ c β ω =
      Real.arctan ((-(c - β) + Real.sqrt ((c - β) ^ 2 + 4 * (ω - df_u₂))) / 2) := rfl

/-- Stable asymptotic angle `θ⁺_s` at `+∞` (`u → u₂`, wind `β`). -/
def thetaRightStable (df_u₂ c β ω : ℝ) : ℝ :=
  Real.arctan ((-(c - β) - Real.sqrt ((c - β) ^ 2 + 4 * (ω - df_u₂))) / 2)

theorem thetaRightStable_def (df_u₂ c β ω : ℝ) :
    thetaRightStable df_u₂ c β ω =
      Real.arctan ((-(c - β) - Real.sqrt ((c - β) ^ 2 + 4 * (ω - df_u₂))) / 2) := rfl

@[simp, grind =]
theorem thetaRightStable_apply (df_u₂ c β ω : ℝ) :
    thetaRightStable df_u₂ c β ω =
      Real.arctan ((-(c - β) - Real.sqrt ((c - β) ^ 2 + 4 * (ω - df_u₂))) / 2) := rfl

/-- Unstable asymptotic angle `θ⁻_u` at `-∞` (`u → 0`, `f'(0) = -l`, wind `α`). -/
def thetaLeftUnstable (l c α ω : ℝ) : ℝ :=
  Real.arctan ((-(c - α) + Real.sqrt ((c - α) ^ 2 + 4 * (ω + l))) / 2)

theorem thetaLeftUnstable_def (l c α ω : ℝ) :
    thetaLeftUnstable l c α ω =
      Real.arctan ((-(c - α) + Real.sqrt ((c - α) ^ 2 + 4 * (ω + l))) / 2) := rfl

@[simp, grind =]
theorem thetaLeftUnstable_apply (l c α ω : ℝ) :
    thetaLeftUnstable l c α ω =
      Real.arctan ((-(c - α) + Real.sqrt ((c - α) ^ 2 + 4 * (ω + l))) / 2) := rfl

/-- Stable asymptotic angle `θ⁻_s` at `-∞` (`u → 0`, `f'(0) = -l`, wind `α`). -/
def thetaLeftStable (l c α ω : ℝ) : ℝ :=
  Real.arctan ((-(c - α) - Real.sqrt ((c - α) ^ 2 + 4 * (ω + l))) / 2)

theorem thetaLeftStable_def (l c α ω : ℝ) :
    thetaLeftStable l c α ω =
      Real.arctan ((-(c - α) - Real.sqrt ((c - α) ^ 2 + 4 * (ω + l))) / 2) := rfl

@[simp, grind =]
theorem thetaLeftStable_apply (l c α ω : ℝ) :
    thetaLeftStable l c α ω =
      Real.arctan ((-(c - α) - Real.sqrt ((c - α) ^ 2 + 4 * (ω + l))) / 2) := rfl

private lemma angularEigenRhs_arctan_eq_zero {df_u c w ω m : ℝ}
    (hm : m ^ 2 + (c - w) * m + (df_u - ω) = 0) :
    angularEigenRhs df_u c w ω (Real.arctan m) = 0 := by
  have hpos : 0 < 1 + m ^ 2 := by positivity
  have hsq : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt hpos.le
  rw [angularEigenRhs_apply, Real.cos_arctan, Real.sin_arctan]
  calc -(df_u - ω) * (1 / Real.sqrt (1 + m ^ 2)) ^ 2 -
        (c - w) * (1 / Real.sqrt (1 + m ^ 2)) * (m / Real.sqrt (1 + m ^ 2)) -
        (m / Real.sqrt (1 + m ^ 2)) ^ 2
      = (-(m ^ 2 + (c - w) * m + (df_u - ω))) / Real.sqrt (1 + m ^ 2) ^ 2 := by ring
    _ = 0 := by rw [hm, neg_zero, zero_div]

private lemma quad_root_plus_eq_zero {b a : ℝ} (hΔ : 0 ≤ b ^ 2 - 4 * a) :
    ((-b + Real.sqrt (b ^ 2 - 4 * a)) / 2) ^ 2 +
      b * ((-b + Real.sqrt (b ^ 2 - 4 * a)) / 2) + a = 0 := by
  have hsq : Real.sqrt (b ^ 2 - 4 * a) ^ 2 = b ^ 2 - 4 * a := Real.sq_sqrt hΔ
  linear_combination (1 / 4 : ℝ) * hsq

private lemma quad_root_minus_eq_zero {b a : ℝ} (hΔ : 0 ≤ b ^ 2 - 4 * a) :
    ((-b - Real.sqrt (b ^ 2 - 4 * a)) / 2) ^ 2 +
      b * ((-b - Real.sqrt (b ^ 2 - 4 * a)) / 2) + a = 0 := by
  have hsq : Real.sqrt (b ^ 2 - 4 * a) ^ 2 = b ^ 2 - 4 * a := Real.sq_sqrt hΔ
  linear_combination (1 / 4 : ℝ) * hsq

/-- `thetaRightUnstable` is an equilibrium of the right-hand angular eigenvalue ODE. -/
theorem angularEigenRhs_thetaRightUnstable_eq_zero {df_u₂ c β ω : ℝ}
    (hΔ : 0 ≤ (c - β) ^ 2 + 4 * (ω - df_u₂)) :
    angularEigenRhs df_u₂ c β ω (thetaRightUnstable df_u₂ c β ω) = 0 := by
  rw [thetaRightUnstable_apply]
  refine angularEigenRhs_arctan_eq_zero ?_
  have hΔ' : 0 ≤ (c - β) ^ 2 - 4 * (df_u₂ - ω) := by linarith
  simpa only [sub_neg_eq_add, show (c - β) ^ 2 - 4 * (df_u₂ - ω) =
    (c - β) ^ 2 + 4 * (ω - df_u₂) by ring] using quad_root_plus_eq_zero hΔ'

/-- `thetaRightStable` is an equilibrium of the right-hand angular eigenvalue ODE. -/
theorem angularEigenRhs_thetaRightStable_eq_zero {df_u₂ c β ω : ℝ}
    (hΔ : 0 ≤ (c - β) ^ 2 + 4 * (ω - df_u₂)) :
    angularEigenRhs df_u₂ c β ω (thetaRightStable df_u₂ c β ω) = 0 := by
  rw [thetaRightStable_apply]
  refine angularEigenRhs_arctan_eq_zero ?_
  have hΔ' : 0 ≤ (c - β) ^ 2 - 4 * (df_u₂ - ω) := by linarith
  simpa only [sub_neg_eq_add, show (c - β) ^ 2 - 4 * (df_u₂ - ω) =
    (c - β) ^ 2 + 4 * (ω - df_u₂) by ring] using quad_root_minus_eq_zero hΔ'

/-- `thetaLeftUnstable` is an equilibrium of the left-hand angular eigenvalue ODE (`f'(0) = -l`). -/
theorem angularEigenRhs_thetaLeftUnstable_eq_zero {l c α ω : ℝ}
    (hΔ : 0 ≤ (c - α) ^ 2 + 4 * (ω + l)) :
    angularEigenRhs (-l) c α ω (thetaLeftUnstable l c α ω) = 0 := by
  rw [thetaLeftUnstable_apply]
  refine angularEigenRhs_arctan_eq_zero ?_
  have hΔ' : 0 ≤ (c - α) ^ 2 - 4 * (-l - ω) := by linarith
  simpa only [show (c - α) ^ 2 - 4 * (-l - ω) =
    (c - α) ^ 2 + 4 * (ω + l) by ring] using quad_root_plus_eq_zero hΔ'

/-- `thetaLeftStable` is an equilibrium of the left-hand angular eigenvalue ODE (`f'(0) = -l`). -/
theorem angularEigenRhs_thetaLeftStable_eq_zero {l c α ω : ℝ}
    (hΔ : 0 ≤ (c - α) ^ 2 + 4 * (ω + l)) :
    angularEigenRhs (-l) c α ω (thetaLeftStable l c α ω) = 0 := by
  rw [thetaLeftStable_apply]
  refine angularEigenRhs_arctan_eq_zero ?_
  have hΔ' : 0 ≤ (c - α) ^ 2 - 4 * (-l - ω) := by linarith
  simpa only [show (c - α) ^ 2 - 4 * (-l - ω) =
    (c - α) ^ 2 + 4 * (ω + l) by ring] using quad_root_minus_eq_zero hΔ'

private lemma hasDerivAt_angular_of_polar_ode {df_u c w ω z : ℝ} {p r θ : ℝ → ℝ}
    (hr_pos : 0 < r z) (hr_d : DifferentiableAt ℝ r z) (hθ_d : DifferentiableAt ℝ θ z)
    (hp_eq : p = fun t ↦ r t * Real.cos (θ t))
    (hdp_eq : deriv p = fun t ↦ r t * Real.sin (θ t))
    (hode : HasDerivAt (deriv p) ((ω - df_u) * p z - (c - w) * deriv p z) z) :
    HasDerivAt θ (angularEigenRhs df_u c w ω (θ z)) z := by
  have hp_d1 : HasDerivAt p (deriv p z) z := by
    rw [hp_eq]
    exact (hr_d.mul
      ((Real.hasDerivAt_cos (θ z)).comp z hθ_d.hasDerivAt).differentiableAt).hasDerivAt
  have hp_d2 : HasDerivAt p
      (deriv r z * Real.cos (θ z) + r z * (-Real.sin (θ z) * deriv θ z)) z := by
    rw [hp_eq]; exact hr_d.hasDerivAt.mul ((Real.hasDerivAt_cos (θ z)).comp z hθ_d.hasDerivAt)
  have h1 : deriv r z * Real.cos (θ z) - r z * Real.sin (θ z) * deriv θ z =
      r z * Real.sin (θ z) := by
    have := hp_d1.unique hp_d2
    rw [hdp_eq] at this; dsimp only at this; linarith
  have hdp_d2 : HasDerivAt (deriv p)
      (deriv r z * Real.sin (θ z) + r z * (Real.cos (θ z) * deriv θ z)) z := by
    rw [hdp_eq]; exact hr_d.hasDerivAt.mul ((Real.hasDerivAt_sin (θ z)).comp z hθ_d.hasDerivAt)
  have h2 : deriv r z * Real.sin (θ z) + r z * Real.cos (θ z) * deriv θ z =
      (ω - df_u) * (r z * Real.cos (θ z)) - (c - w) * (r z * Real.sin (θ z)) := by
    have := hode.unique hdp_d2
    rw [hdp_eq, hp_eq] at this; dsimp only at this; linarith
  have htrig : Real.cos (θ z) ^ 2 + Real.sin (θ z) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ z)
  have hmul : r z * deriv θ z = r z * angularEigenRhs df_u c w ω (θ z) := by
    rw [angularEigenRhs_apply]
    calc r z * deriv θ z
        = r z * (Real.cos (θ z) ^ 2 + Real.sin (θ z) ^ 2) * deriv θ z := by rw [htrig, mul_one]
      _ = Real.cos (θ z) * (deriv r z * Real.sin (θ z) + r z * Real.cos (θ z) * deriv θ z) -
            Real.sin (θ z) * (deriv r z * Real.cos (θ z) - r z * Real.sin (θ z) * deriv θ z) := by
          ring
      _ = Real.cos (θ z) *
            ((ω - df_u) * (r z * Real.cos (θ z)) - (c - w) * (r z * Real.sin (θ z))) -
            Real.sin (θ z) * (r z * Real.sin (θ z)) := by rw [h1, h2]
      _ = r z * (-(df_u - ω) * Real.cos (θ z) ^ 2 -
            (c - w) * Real.cos (θ z) * Real.sin (θ z) - Real.sin (θ z) ^ 2) := by ring
  have hθ_val : deriv θ z = angularEigenRhs df_u c w ω (θ z) :=
    mul_left_cancel₀ hr_pos.ne' hmul
  exact hθ_val ▸ hθ_d.hasDerivAt

/-- **Polar reduction to the angular eigenvalue ODE**: if `p = r cos θ` and `p' = r sin θ` with
`r > 0` solves `-p'' - (c - w(z)) p' - f'(u) p = -ω p` on `(-∞, 0)` and `(0, ∞)`, then `θ` solves
`IsAngularEigenSol f α β c ω u θ`. -/
theorem polar_to_angularEigenSol {f : ℝ → ℝ} {α β c ω : ℝ} {u p r θ : ℝ → ℝ}
    (hθ_cont : Continuous θ) (hr_pos : ∀ z : ℝ, 0 < r z)
    (hr_diff : Differentiable ℝ r) (hθ_diff : Differentiable ℝ θ)
    (hp : ∀ z : ℝ, p z = r z * Real.cos (θ z))
    (hdp : ∀ z : ℝ, deriv p z = r z * Real.sin (θ z))
    (hodeL : ∀ z < 0, HasDerivAt (deriv p) ((ω - deriv f (u z)) * p z - (c - α) * deriv p z) z)
    (hodeR : ∀ z > 0, HasDerivAt (deriv p) ((ω - deriv f (u z)) * p z - (c - β) * deriv p z) z) :
    IsAngularEigenSol f α β c ω u θ :=
  ⟨hθ_cont,
   fun z hz ↦ hasDerivAt_angular_of_polar_ode (hr_pos z) (hr_diff z) (hθ_diff z)
     (funext hp) (funext hdp) (hodeL z hz),
   fun z hz ↦ hasDerivAt_angular_of_polar_ode (hr_pos z) (hr_diff z) (hθ_diff z)
     (funext hp) (funext hdp) (hodeR z hz)⟩

end AngularSystem

/-! ### 3. Sturm–Liouville Integrating Weight and Linearized Eigenvalue Problem -/

section LinearizedEigenvalueProblem

/-- Piecewise-exponential Sturm–Liouville integrating weight `exp((c - α) z)` for `z ≤ 0` and
`exp((c - β) z)` for `z > 0`. -/
def slWeight (α β c z : ℝ) : ℝ :=
  if z ≤ 0 then Real.exp ((c - α) * z) else Real.exp ((c - β) * z)

theorem slWeight_def (α β c : ℝ) :
    slWeight α β c = fun z ↦ if z ≤ 0 then Real.exp ((c - α) * z) else Real.exp ((c - β) * z) :=
  rfl

@[simp, grind =]
theorem slWeight_of_nonpos (α β c : ℝ) {z : ℝ} (hz : z ≤ 0) :
    slWeight α β c z = Real.exp ((c - α) * z) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

@[simp, grind =]
theorem slWeight_of_pos (α β c : ℝ) {z : ℝ} (hz : 0 < z) :
    slWeight α β c z = Real.exp ((c - β) * z) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hz (not_lt.mpr h)

/-- Strict positivity of `slWeight α β c z` for every `z ∈ ℝ`. -/
theorem slWeight_pos (α β c z : ℝ) : 0 < slWeight α β c z := by
  dsimp [slWeight]; split_ifs <;> exact Real.exp_pos _

/-- Continuity of `slWeight α β c` across `z = 0`. -/
theorem continuous_slWeight (α β c : ℝ) : Continuous (slWeight α β c) := by
  rw [slWeight_def]
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    fun z hz ↦ by simp [hz]

/-- Derivative of `slWeight α β c` on `(-∞, 0)`. -/
theorem hasDerivAt_slWeight_left (α β c : ℝ) {z : ℝ} (hz : z < 0) :
    HasDerivAt (slWeight α β c) ((c - α) * slWeight α β c z) z := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp ((c - α) * t))
      (Real.exp ((c - α) * z) * ((c - α) * 1)) z :=
    (Real.hasDerivAt_exp ((c - α) * z)).comp z ((hasDerivAt_id z).const_mul (c - α))
  refine (hd.congr_of_eventuallyEq
    (eventually_of_mem (Iio_mem_nhds hz) fun t ht ↦ slWeight_of_nonpos α β c ht.le)).congr_deriv ?_
  rw [slWeight_of_nonpos α β c hz.le]; ring

/-- Derivative of `slWeight α β c` on `(0, ∞)`. -/
theorem hasDerivAt_slWeight_right (α β c : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (slWeight α β c) ((c - β) * slWeight α β c z) z := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp ((c - β) * t))
      (Real.exp ((c - β) * z) * ((c - β) * 1)) z :=
    (Real.hasDerivAt_exp ((c - β) * z)).comp z ((hasDerivAt_id z).const_mul (c - β))
  refine (hd.congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hz) fun t ht ↦ slWeight_of_pos α β c ht)).congr_deriv ?_
  rw [slWeight_of_pos α β c hz]; ring

/-- A `C¹` function `p : ℝ → ℝ` solves the linearized eigenvalue problem around `u` at eigenvalue
`ω` if `-p'' - (c - α) p' - f'(u) p = -ω p` on `(-∞, 0)` and
`-p'' - (c - β) p' - f'(u) p = -ω p` on `(0, ∞)`. -/
def IsLinearizedEigenSol (f : ℝ → ℝ) (α β c ω : ℝ) (u p : ℝ → ℝ) : Prop :=
  Differentiable ℝ p ∧ Continuous (deriv p) ∧
    (∀ z < 0, HasDerivAt (deriv p) ((ω - deriv f (u z)) * p z - (c - α) * deriv p z) z) ∧
    (∀ z > 0, HasDerivAt (deriv p) ((ω - deriv f (u z)) * p z - (c - β) * deriv p z) z)

theorem isLinearizedEigenSol_def (f : ℝ → ℝ) (α β c ω : ℝ) (u p : ℝ → ℝ) :
    IsLinearizedEigenSol f α β c ω u p =
      (Differentiable ℝ p ∧ Continuous (deriv p) ∧
        (∀ z < 0, HasDerivAt (deriv p) ((ω - deriv f (u z)) * p z - (c - α) * deriv p z) z) ∧
        (∀ z > 0, HasDerivAt (deriv p) ((ω - deriv f (u z)) * p z - (c - β) * deriv p z) z)) :=
  rfl

@[simp, grind =]
theorem isLinearizedEigenSol_iff {f : ℝ → ℝ} {α β c ω : ℝ} {u p : ℝ → ℝ} :
    IsLinearizedEigenSol f α β c ω u p ↔
      Differentiable ℝ p ∧ Continuous (deriv p) ∧
        (∀ z < 0, HasDerivAt (deriv p) ((ω - deriv f (u z)) * p z - (c - α) * deriv p z) z) ∧
        (∀ z > 0, HasDerivAt (deriv p) ((ω - deriv f (u z)) * p z - (c - β) * deriv p z) z) :=
  Iff.rfl

/-- A scalar `ω : ℝ` is an eigenvalue of the linearized operator around `u` if there exists a
nontrivial solution `p` decaying with its derivative to `0` at `±∞`. -/
def IsLinearizedEigenvalue (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω : ℝ) : Prop :=
  ∃ p : ℝ → ℝ, IsLinearizedEigenSol f α β c ω u p ∧ (∃ z : ℝ, p z ≠ 0) ∧
    Tendsto p atBot (𝓝 0) ∧ Tendsto p atTop (𝓝 0) ∧
    Tendsto (deriv p) atBot (𝓝 0) ∧ Tendsto (deriv p) atTop (𝓝 0)

theorem isLinearizedEigenvalue_def (f : ℝ → ℝ) (α β c : ℝ) (u : ℝ → ℝ) (ω : ℝ) :
    IsLinearizedEigenvalue f α β c u ω =
      (∃ p : ℝ → ℝ, IsLinearizedEigenSol f α β c ω u p ∧ (∃ z : ℝ, p z ≠ 0) ∧
        Tendsto p atBot (𝓝 0) ∧ Tendsto p atTop (𝓝 0) ∧
        Tendsto (deriv p) atBot (𝓝 0) ∧ Tendsto (deriv p) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isLinearizedEigenvalue_iff {f : ℝ → ℝ} {α β c : ℝ} {u : ℝ → ℝ} {ω : ℝ} :
    IsLinearizedEigenvalue f α β c u ω ↔
      ∃ p : ℝ → ℝ, IsLinearizedEigenSol f α β c ω u p ∧ (∃ z : ℝ, p z ≠ 0) ∧
        Tendsto p atBot (𝓝 0) ∧ Tendsto p atTop (𝓝 0) ∧
        Tendsto (deriv p) atBot (𝓝 0) ∧ Tendsto (deriv p) atTop (𝓝 0) := Iff.rfl

end LinearizedEigenvalueProblem

end Papers.arxiv_2410_19824
