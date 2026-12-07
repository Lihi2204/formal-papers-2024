module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Ivo Couckuyt, Juergen
   Branke, "Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems",
   arXiv:2408.17387 (v2), https://arxiv.org/abs/2408.17387. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Solution for the Optical Table Test Problem

This module formalizes the forced second-order linear differential equation for the four-spring
optical table test problem from Appendix E.2 of arXiv:2408.17387v2:

* The forced differential equation (Eq. 38, `eq:app-optical-table-ode`) and simple harmonic
  floor forcing (Eq. 39, `eq:app-optical-table-floorshm`).
* Existence and uniqueness of the steady-state harmonic response and its amplitude ratio
  (Eq. 42, `eq:app-optical-table-ampratio`), together with the equilibrium height offset
  `ℓ - g * m / (4 * k)`.
* Homogeneous transient solutions in all three damping regimes (overdamped, critically damped,
  and underdamped) around the exact characteristic discriminant threshold `c^2 = 16 * k * m`,
  plus superposition with the steady-state response.
* Counterexamples witnessing the constant-offset and discriminant-threshold slips in the
  printed expressions of Eq. 40–41 (`eq:app-optical-table-solution`,
  `eq:app-optical-table-solution-transient`) of arXiv:2408.17387v2.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_17387

/-! ### Differential Equation Definitions and Basic API -/

/-- A function `y : ℝ → ℝ` satisfies the forced four-spring optical table differential equation
`m * y'' + c * y' + 4 * k * y = c * y_f' + 4 * k * y_f + 4 * k * ℓ - g * m` for a differentiable
floor displacement `y_f : ℝ → ℝ`. -/
def SatisfiesOpticalTableODE (m c k ℓ g : ℝ) (y_f y : ℝ → ℝ) : Prop :=
  Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ Differentiable ℝ y_f ∧
    ∀ t : ℝ, m * deriv (deriv y) t + c * deriv y t + 4 * k * y t =
      c * deriv y_f t + 4 * k * y_f t + 4 * k * ℓ - g * m

/-- Characterization of `SatisfiesOpticalTableODE`. -/
theorem satisfiesOpticalTableODE_iff (m c k ℓ g : ℝ) (y_f y : ℝ → ℝ) :
    SatisfiesOpticalTableODE m c k ℓ g y_f y ↔
      Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ Differentiable ℝ y_f ∧
        ∀ t : ℝ, m * deriv (deriv y) t + c * deriv y t + 4 * k * y t =
          c * deriv y_f t + 4 * k * y_f t + 4 * k * ℓ - g * m :=
  Iff.rfl

/-- A function `y_c : ℝ → ℝ` satisfies the homogeneous optical table differential equation
`m * y_c'' + c * y_c' + 4 * k * y_c = 0`. -/
def SatisfiesOpticalTableHomogeneousODE (m c k : ℝ) (y_c : ℝ → ℝ) : Prop :=
  Differentiable ℝ y_c ∧ Differentiable ℝ (deriv y_c) ∧
    ∀ t : ℝ, m * deriv (deriv y_c) t + c * deriv y_c t + 4 * k * y_c t = 0

/-- Characterization of `SatisfiesOpticalTableHomogeneousODE`. -/
theorem satisfiesOpticalTableHomogeneousODE_iff (m c k : ℝ) (y_c : ℝ → ℝ) :
    SatisfiesOpticalTableHomogeneousODE m c k y_c ↔
      Differentiable ℝ y_c ∧ Differentiable ℝ (deriv y_c) ∧
        ∀ t : ℝ, m * deriv (deriv y_c) t + c * deriv y_c t + 4 * k * y_c t = 0 :=
  Iff.rfl

/-- Simple harmonic motion of the floor with amplitude `A`, angular frequency `ω`, and phase
offset `φ_f`. -/
@[expose] noncomputable def opticalTableFloorSHM (A ω φ_f : ℝ) (t : ℝ) : ℝ :=
  A * Real.cos (ω * t + φ_f)

/-- Evaluation lemma for `opticalTableFloorSHM`. -/
@[simp]
theorem opticalTableFloorSHM_apply (A ω φ_f t : ℝ) :
    opticalTableFloorSHM A ω φ_f t = A * Real.cos (ω * t + φ_f) :=
  rfl

/-- The steady-state amplitude ratio `B / A` of the optical table forced at angular frequency `ω`,
given combined mass `m`, damping coefficient `c`, and per-spring stiffness `k`. -/
@[expose] noncomputable def opticalTableAmpRatio (m c k ω : ℝ) : ℝ :=
  √((16 * k ^ 2 + c ^ 2 * ω ^ 2) / ((4 * k - m * ω ^ 2) ^ 2 + c ^ 2 * ω ^ 2))

/-- Definitional unfolding lemma for `opticalTableAmpRatio`. -/
theorem opticalTableAmpRatio_def (m c k ω : ℝ) :
    opticalTableAmpRatio m c k ω =
      √((16 * k ^ 2 + c ^ 2 * ω ^ 2) / ((4 * k - m * ω ^ 2) ^ 2 + c ^ 2 * ω ^ 2)) :=
  rfl

/-- The steady-state amplitude ratio is nonnegative. -/
theorem opticalTableAmpRatio_nonneg (m c k ω : ℝ) :
    0 ≤ opticalTableAmpRatio m c k ω :=
  Real.sqrt_nonneg _

/-- The squared steady-state amplitude ratio equals the rational frequency-response magnitude
squared. -/
theorem sq_opticalTableAmpRatio (m c k ω : ℝ) :
    (opticalTableAmpRatio m c k ω) ^ 2 =
      (16 * k ^ 2 + c ^ 2 * ω ^ 2) / ((4 * k - m * ω ^ 2) ^ 2 + c ^ 2 * ω ^ 2) :=
  Real.sq_sqrt (by positivity)

/-- Linearity of the homogeneous optical table differential equation under addition. -/
theorem SatisfiesOpticalTableHomogeneousODE.add {m c k : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h₁ : SatisfiesOpticalTableHomogeneousODE m c k y₁)
    (h₂ : SatisfiesOpticalTableHomogeneousODE m c k y₂) :
    SatisfiesOpticalTableHomogeneousODE m c k (fun t ↦ y₁ t + y₂ t) := by
  have hd : deriv (fun t ↦ y₁ t + y₂ t) = fun t ↦ deriv y₁ t + deriv y₂ t := by
    ext t
    exact deriv_add (h₁.1 t) (h₂.1 t)
  refine ⟨h₁.1.add h₂.1, ?_, fun t ↦ ?_⟩
  · rw [hd]
    exact h₁.2.1.add h₂.2.1
  · have hd2 : deriv (deriv (fun t ↦ y₁ t + y₂ t)) t =
        deriv (deriv y₁) t + deriv (deriv y₂) t := by
      rw [hd]
      exact deriv_add (h₁.2.1 t) (h₂.2.1 t)
    rw [hd2, hd]
    linarith [h₁.2.2 t, h₂.2.2 t]

/-- Superposition principle: adding any solution of the homogeneous differential equation to a
particular solution of the forced optical table differential equation yields a solution of the
forced differential equation. -/
theorem SatisfiesOpticalTableODE.add_homogeneous {m c k ℓ g : ℝ} {y_f y_ss y_c : ℝ → ℝ}
    (hss : SatisfiesOpticalTableODE m c k ℓ g y_f y_ss)
    (hc : SatisfiesOpticalTableHomogeneousODE m c k y_c) :
    SatisfiesOpticalTableODE m c k ℓ g y_f (fun t ↦ y_ss t + y_c t) := by
  have hd : deriv (fun t ↦ y_ss t + y_c t) = fun t ↦ deriv y_ss t + deriv y_c t := by
    ext t
    exact deriv_add (hss.1 t) (hc.1 t)
  refine ⟨hss.1.add hc.1, ?_, hss.2.2.1, fun t ↦ ?_⟩
  · rw [hd]
    exact hss.2.1.add hc.2.1
  · have hd2 : deriv (deriv (fun t ↦ y_ss t + y_c t)) t =
        deriv (deriv y_ss) t + deriv (deriv y_c) t := by
      rw [hd]
      exact deriv_add (hss.2.1 t) (hc.2.1 t)
    rw [hd2, hd]
    linarith [hss.2.2.2 t, hc.2.2 t]

/-! ### Private Derivative Helpers -/

section DerivativeHelpers

private lemma hasDerivAt_harmonic_add_const (B ω φ y₀ t : ℝ) :
    HasDerivAt (fun s ↦ B * Real.cos (ω * s + φ) + y₀)
      (-B * ω * Real.sin (ω * t + φ)) t := by
  have h1 : HasDerivAt (fun s ↦ ω * s + φ) ω t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ω).add_const φ
  have h2 : HasDerivAt (fun s ↦ B * Real.cos (ω * s + φ) + y₀)
      (B * (-Real.sin (ω * t + φ) * ω)) t :=
    ((h1.cos).const_mul B).add_const y₀
  convert h2 using 1
  ring

private lemma hasDerivAt_neg_mul_sin (B ω φ t : ℝ) :
    HasDerivAt (fun s ↦ -B * ω * Real.sin (ω * s + φ))
      (-B * ω ^ 2 * Real.cos (ω * t + φ)) t := by
  have h1 : HasDerivAt (fun s ↦ ω * s + φ) ω t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ω).add_const φ
  have h2 : HasDerivAt (fun s ↦ -B * ω * Real.sin (ω * s + φ))
      (-B * ω * (Real.cos (ω * t + φ) * ω)) t :=
    (h1.sin).const_mul (-B * ω)
  convert h2 using 1
  ring

private lemma deriv_harmonic_add_const (B ω φ y₀ : ℝ) :
    deriv (fun s ↦ B * Real.cos (ω * s + φ) + y₀) =
      fun t ↦ -B * ω * Real.sin (ω * t + φ) := by
  ext t
  exact (hasDerivAt_harmonic_add_const B ω φ y₀ t).deriv

private lemma deriv_deriv_harmonic_add_const (B ω φ y₀ : ℝ) :
    deriv (deriv (fun s ↦ B * Real.cos (ω * s + φ) + y₀)) =
      fun t ↦ -B * ω ^ 2 * Real.cos (ω * t + φ) := by
  rw [deriv_harmonic_add_const]
  ext t
  exact (hasDerivAt_neg_mul_sin B ω φ t).deriv

private lemma hasDerivAt_floorSHM (A ω φ_f t : ℝ) :
    HasDerivAt (opticalTableFloorSHM A ω φ_f) (-A * ω * Real.sin (ω * t + φ_f)) t := by
  have hfun : opticalTableFloorSHM A ω φ_f = fun s ↦ A * Real.cos (ω * s + φ_f) + 0 := by
    ext s
    simp only [opticalTableFloorSHM_apply, add_zero]
  rw [hfun]
  exact hasDerivAt_harmonic_add_const A ω φ_f 0 t

private lemma deriv_floorSHM (A ω φ_f : ℝ) :
    deriv (opticalTableFloorSHM A ω φ_f) = fun t ↦ -A * ω * Real.sin (ω * t + φ_f) := by
  ext t
  exact (hasDerivAt_floorSHM A ω φ_f t).deriv

private lemma hasDerivAt_const_mul_exp (C r t : ℝ) :
    HasDerivAt (fun s ↦ C * Real.exp (r * s)) (C * r * Real.exp (r * t)) t := by
  have h1 : HasDerivAt (fun s ↦ r * s) r t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul r
  have h2 : HasDerivAt (fun s ↦ C * Real.exp (r * s)) (C * (Real.exp (r * t) * r)) t :=
    (h1.exp).const_mul C
  convert h2 using 1
  ring

private lemma hasDerivAt_linear_mul_exp (C₁ C₂ r t : ℝ) :
    HasDerivAt (fun s ↦ (C₁ + C₂ * s) * Real.exp (r * s))
      ((C₂ + r * (C₁ + C₂ * t)) * Real.exp (r * t)) t := by
  have hlin : HasDerivAt (fun s ↦ C₁ + C₂ * s) C₂ t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul C₂).const_add C₁
  have hr : HasDerivAt (fun s ↦ r * s) r t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul r
  have hmul : HasDerivAt (fun s ↦ (C₁ + C₂ * s) * Real.exp (r * s))
      (C₂ * Real.exp (r * t) + (C₁ + C₂ * t) * (Real.exp (r * t) * r)) t :=
    hlin.mul hr.exp
  convert hmul using 1
  ring

private lemma hasDerivAt_damped_trig (a b r β φ_c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (r * s) * (a * Real.cos (β * s + φ_c) +
        b * Real.sin (β * s + φ_c)))
      (Real.exp (r * t) * ((r * a + β * b) * Real.cos (β * t + φ_c) +
        (r * b - β * a) * Real.sin (β * t + φ_c))) t := by
  have harg : HasDerivAt (fun s ↦ β * s + φ_c) β t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul β).add_const φ_c
  have hr : HasDerivAt (fun s ↦ r * s) r t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul r
  have hcos : HasDerivAt (fun s ↦ a * Real.cos (β * s + φ_c))
      (a * (-Real.sin (β * t + φ_c) * β)) t :=
    (harg.cos).const_mul a
  have hsin : HasDerivAt (fun s ↦ b * Real.sin (β * s + φ_c))
      (b * (Real.cos (β * t + φ_c) * β)) t :=
    (harg.sin).const_mul b
  have hsum : HasDerivAt (fun s ↦ a * Real.cos (β * s + φ_c) + b * Real.sin (β * s + φ_c))
      (a * (-Real.sin (β * t + φ_c) * β) + b * (Real.cos (β * t + φ_c) * β)) t :=
    hcos.add hsin
  have hmul : HasDerivAt (fun s ↦ Real.exp (r * s) * (a * Real.cos (β * s + φ_c) +
        b * Real.sin (β * s + φ_c)))
      ((Real.exp (r * t) * r) * (a * Real.cos (β * t + φ_c) + b * Real.sin (β * t + φ_c)) +
        Real.exp (r * t) *
          (a * (-Real.sin (β * t + φ_c) * β) + b * (Real.cos (β * t + φ_c) * β))) t :=
    hr.exp.mul hsum
  convert hmul using 1
  ring

end DerivativeHelpers

/-! ### Steady-State Solution and Amplitude Ratio -/

/-- Existence of a steady-state harmonic solution of the forced optical table ODE with amplitude
`A * opticalTableAmpRatio m c k ω` and equilibrium offset `ℓ - g * m / (4 * k)`. -/
theorem exists_steadyState_phase_opticalTable {m c k ω : ℝ}
    (hk : 0 < k) (hD : 0 < (4 * k - m * ω ^ 2) ^ 2 + c ^ 2 * ω ^ 2)
    (A φ_f ℓ g : ℝ) :
    ∃ φ : ℝ, SatisfiesOpticalTableODE m c k ℓ g (opticalTableFloorSHM A ω φ_f)
      (fun t ↦ (A * opticalTableAmpRatio m c k ω) * Real.cos (ω * t + φ) +
        (ℓ - g * m / (4 * k))) := by
  set D : ℝ := (4 * k - m * ω ^ 2) ^ 2 + c ^ 2 * ω ^ 2
  set R : ℝ := opticalTableAmpRatio m c k ω
  set p : ℝ := (4 * k * (4 * k - m * ω ^ 2) + c ^ 2 * ω ^ 2) / D
  set q : ℝ := -(c * m * ω ^ 3) / D
  have hD_ne : D ≠ 0 := hD.ne'
  have hnum_pos : 0 < 16 * k ^ 2 + c ^ 2 * ω ^ 2 := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hnum_pos hD)
  have hpq : p ^ 2 + q ^ 2 = R ^ 2 := by
    rw [sq_opticalTableAmpRatio]
    change p ^ 2 + q ^ 2 = (16 * k ^ 2 + c ^ 2 * ω ^ 2) / D
    dsimp only [p, q]
    field_simp [hD_ne]
    dsimp only [D]
    ring
  let z : ℂ := ⟨p, q⟩
  have hnorm_z : ‖z‖ = R := by
    have hnsq : Complex.normSq z = R ^ 2 := by
      simp only [z, Complex.normSq_mk, ← sq]
      exact hpq
    rw [Complex.norm_def, hnsq, Real.sqrt_sq hR_pos.le]
  have hz_ne : z ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm_z
    linarith
  have hRcos : R * Real.cos z.arg = p := by
    rw [Complex.cos_arg hz_ne, hnorm_z]
    change R * (p / R) = p
    exact mul_div_cancel₀ p hR_pos.ne'
  have hRsin : R * Real.sin z.arg = q := by
    rw [Complex.sin_arg, hnorm_z]
    change R * (q / R) = q
    exact mul_div_cancel₀ q hR_pos.ne'
  refine ⟨φ_f + z.arg, ?_, ?_, ?_, fun t ↦ ?_⟩
  · exact fun t ↦ (hasDerivAt_harmonic_add_const _ _ _ _ t).differentiableAt
  · rw [deriv_harmonic_add_const]
    exact fun t ↦ (hasDerivAt_neg_mul_sin _ _ _ t).differentiableAt
  · exact fun t ↦ (hasDerivAt_floorSHM A ω φ_f t).differentiableAt
  · rw [deriv_deriv_harmonic_add_const, deriv_harmonic_add_const, deriv_floorSHM]
    simp only [opticalTableFloorSHM_apply]
    have hangle : ω * t + (φ_f + z.arg) = (ω * t + φ_f) + z.arg := by ring
    rw [hangle, Real.cos_add (ω * t + φ_f) z.arg, Real.sin_add (ω * t + φ_f) z.arg]
    have hcoeff_cos : (4 * k - m * ω ^ 2) * (R * Real.cos z.arg) -
        c * ω * (R * Real.sin z.arg) = 4 * k := by
      rw [hRcos, hRsin]
      dsimp only [p, q]
      field_simp [hD_ne]
      dsimp only [D]
      ring
    have hcoeff_sin : (4 * k - m * ω ^ 2) * (R * Real.sin z.arg) +
        c * ω * (R * Real.cos z.arg) = c * ω := by
      rw [hRcos, hRsin]
      dsimp only [p, q]
      field_simp [hD_ne]
      dsimp only [D]
      ring
    have hk_ne : k ≠ 0 := hk.ne'
    have hoff : 4 * k * (ℓ - g * m / (4 * k)) = 4 * k * ℓ - g * m := by
      field_simp [hk_ne]
    linear_combination A * Real.cos (ω * t + φ_f) * hcoeff_cos -
      A * Real.sin (ω * t + φ_f) * hcoeff_sin + hoff

/-- Uniqueness of the equilibrium height offset and steady-state amplitude ratio for any harmonic
solution of the forced optical table differential equation with positive forcing amplitude and
nonzero angular frequency. -/
theorem steadyState_eq_of_satisfiesOpticalTableODE {m c k ℓ g A ω φ_f B φ y₀ : ℝ}
    (hk : k ≠ 0) (hω : ω ≠ 0) (hA : 0 < A) (hB : 0 ≤ B)
    (hsol : SatisfiesOpticalTableODE m c k ℓ g (opticalTableFloorSHM A ω φ_f)
      (fun t ↦ B * Real.cos (ω * t + φ) + y₀)) :
    y₀ = ℓ - g * m / (4 * k) ∧ B / A = opticalTableAmpRatio m c k ω := by
  have heq := hsol.2.2.2
  rw [deriv_deriv_harmonic_add_const, deriv_harmonic_add_const, deriv_floorSHM] at heq
  simp only [opticalTableFloorSHM_apply] at heq
  set ψ : ℝ := φ - φ_f
  set α : ℝ := B * ((4 * k - m * ω ^ 2) * Real.cos ψ - c * ω * Real.sin ψ) - 4 * k * A
  set β : ℝ := -B * ((4 * k - m * ω ^ 2) * Real.sin ψ + c * ω * Real.cos ψ) + c * ω * A
  set γ : ℝ := 4 * k * y₀ - (4 * k * ℓ - g * m)
  have htrig : ∀ θ : ℝ, α * Real.cos θ + β * Real.sin θ + γ = 0 := fun θ ↦ by
    have ht := heq ((θ - φ_f) / ω)
    have hθ₁ : ω * ((θ - φ_f) / ω) + φ_f = θ := by
      rw [mul_div_cancel₀ _ hω]
      ring
    have hθ₂ : ω * ((θ - φ_f) / ω) + φ = θ + ψ := by
      rw [mul_div_cancel₀ _ hω]
      simp only [ψ]
      ring
    rw [hθ₁, hθ₂, Real.cos_add, Real.sin_add] at ht
    dsimp only [α, β, γ]
    linarith
  have h0 : α + γ = 0 := by
    simpa only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] using htrig 0
  have hpi : -α + γ = 0 := by
    simpa only [Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero, add_zero] using htrig Real.pi
  have hpi2 : β + γ = 0 := by
    simpa only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one] using
      htrig (Real.pi / 2)
  have hγ : γ = 0 := by linarith
  have hα : α = 0 := by linarith
  have hβ : β = 0 := by linarith
  have hy₀ : y₀ = ℓ - g * m / (4 * k) := by
    have h4k : 4 * k * y₀ = 4 * k * ℓ - g * m := by
      dsimp only [γ] at hγ
      linarith
    field_simp [hk]
    linarith
  have hsq : B ^ 2 * ((4 * k - m * ω ^ 2) ^ 2 + c ^ 2 * ω ^ 2) =
      A ^ 2 * (16 * k ^ 2 + c ^ 2 * ω ^ 2) := by
    have h1 : B * ((4 * k - m * ω ^ 2) * Real.cos ψ - c * ω * Real.sin ψ) = 4 * k * A := by
      dsimp only [α] at hα
      linarith
    have h2 : B * ((4 * k - m * ω ^ 2) * Real.sin ψ + c * ω * Real.cos ψ) = c * ω * A := by
      dsimp only [β] at hβ
      linarith
    have hcs : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
    linear_combination
      (B * ((4 * k - m * ω ^ 2) * Real.cos ψ - c * ω * Real.sin ψ) + 4 * k * A) * h1 +
      (B * ((4 * k - m * ω ^ 2) * Real.sin ψ + c * ω * Real.cos ψ) + c * ω * A) * h2 -
      B ^ 2 * ((4 * k - m * ω ^ 2) ^ 2 + c ^ 2 * ω ^ 2) * hcs
  have hD_pos : 0 < (4 * k - m * ω ^ 2) ^ 2 + c ^ 2 * ω ^ 2 := by
    have hrhs_pos : 0 < A ^ 2 * (16 * k ^ 2 + c ^ 2 * ω ^ 2) := by positivity
    have hlhs_pos : 0 < B ^ 2 * ((4 * k - m * ω ^ 2) ^ 2 + c ^ 2 * ω ^ 2) := hsq.symm ▸ hrhs_pos
    have hD_nonneg : 0 ≤ (4 * k - m * ω ^ 2) ^ 2 + c ^ 2 * ω ^ 2 := by positivity
    rcases hD_nonneg.eq_or_lt with hD0 | hDlt
    · rw [← hD0, mul_zero] at hlhs_pos
      exact absurd hlhs_pos (lt_irrefl 0)
    · exact hDlt
  have hratio_sq : (B / A) ^ 2 = (opticalTableAmpRatio m c k ω) ^ 2 := by
    rw [sq_opticalTableAmpRatio, div_pow, div_eq_div_iff (pow_ne_zero 2 hA.ne') hD_pos.ne']
    exact hsq.trans (mul_comm _ _)
  have hratio : B / A = opticalTableAmpRatio m c k ω := by
    have h1 := congrArg Real.sqrt hratio_sq
    rw [Real.sqrt_sq (div_nonneg hB hA.le), Real.sqrt_sq (opticalTableAmpRatio_nonneg m c k ω)]
      at h1
    exact h1
  exact ⟨hy₀, hratio⟩

/-! ### Homogeneous Transient Solutions (Three Damping Regimes) -/

private lemma satisfiesOpticalTableHomogeneousODE_exp {m c k C r : ℝ}
    (hchar : m * r ^ 2 + c * r + 4 * k = 0) :
    SatisfiesOpticalTableHomogeneousODE m c k (fun t ↦ C * Real.exp (r * t)) := by
  have hd : deriv (fun t ↦ C * Real.exp (r * t)) = fun t ↦ C * r * Real.exp (r * t) := by
    ext t
    exact (hasDerivAt_const_mul_exp C r t).deriv
  have hd2 : deriv (deriv (fun t ↦ C * Real.exp (r * t))) =
      fun t ↦ C * r * r * Real.exp (r * t) := by
    rw [hd]
    ext t
    exact (hasDerivAt_const_mul_exp (C * r) r t).deriv
  refine ⟨fun t ↦ (hasDerivAt_const_mul_exp C r t).differentiableAt, ?_, fun t ↦ ?_⟩
  · rw [hd]
    exact fun t ↦ (hasDerivAt_const_mul_exp (C * r) r t).differentiableAt
  · rw [hd2, hd]
    linear_combination C * Real.exp (r * t) * hchar

/-- Overdamped homogeneous transient solution (`c^2 > 16 * k * m`): for any real constants
`C₁, C₂`, the linear combination `C₁ * exp (α₁ * t) + C₂ * exp (α₂ * t)` with characteristic
roots `α₁,₂ = (-c ± √(c^2 - 16 * k * m)) / (2 * m)` solves the homogeneous optical table
differential equation. -/
theorem satisfiesOpticalTableHomogeneousODE_overdamped {m c k : ℝ}
    (hm : m ≠ 0) (hd : 16 * k * m < c ^ 2) (C₁ C₂ : ℝ) :
    SatisfiesOpticalTableHomogeneousODE m c k
      (fun t ↦ C₁ * Real.exp ((-c + √(c ^ 2 - 16 * k * m)) / (2 * m) * t) +
        C₂ * Real.exp ((-c - √(c ^ 2 - 16 * k * m)) / (2 * m) * t)) := by
  set s : ℝ := √(c ^ 2 - 16 * k * m)
  have hsq : s ^ 2 = c ^ 2 - 16 * k * m := Real.sq_sqrt (by linarith)
  have hchar₁ : m * ((-c + s) / (2 * m)) ^ 2 + c * ((-c + s) / (2 * m)) + 4 * k = 0 := by
    field_simp [hm]
    nlinarith [hsq]
  have hchar₂ : m * ((-c - s) / (2 * m)) ^ 2 + c * ((-c - s) / (2 * m)) + 4 * k = 0 := by
    field_simp [hm]
    nlinarith [hsq]
  exact (satisfiesOpticalTableHomogeneousODE_exp hchar₁).add
    (satisfiesOpticalTableHomogeneousODE_exp hchar₂)

/-- Critically damped homogeneous transient solution (`c^2 = 16 * k * m`): for any real constants
`C₁, C₂`, `(C₁ + C₂ * t) * exp (-c * t / (2 * m))` solves the homogeneous optical table
differential equation. -/
theorem satisfiesOpticalTableHomogeneousODE_criticallyDamped {m c k : ℝ}
    (hm : m ≠ 0) (hd : c ^ 2 = 16 * k * m) (C₁ C₂ : ℝ) :
    SatisfiesOpticalTableHomogeneousODE m c k
      (fun t ↦ (C₁ + C₂ * t) * Real.exp (-c * t / (2 * m))) := by
  set r : ℝ := -c / (2 * m)
  have hfun : (fun t ↦ (C₁ + C₂ * t) * Real.exp (-c * t / (2 * m))) =
      fun t ↦ (C₁ + C₂ * t) * Real.exp (r * t) := by
    ext t
    simp only [r]
    ring_nf
  rw [hfun]
  have hd1 : deriv (fun t ↦ (C₁ + C₂ * t) * Real.exp (r * t)) =
      fun t ↦ ((C₂ + r * C₁) + (r * C₂) * t) * Real.exp (r * t) := by
    ext t
    rw [(hasDerivAt_linear_mul_exp C₁ C₂ r t).deriv]
    ring
  have hd2 : deriv (deriv (fun t ↦ (C₁ + C₂ * t) * Real.exp (r * t))) =
      fun t ↦ ((r * C₂) + r * ((C₂ + r * C₁) + (r * C₂) * t)) * Real.exp (r * t) := by
    rw [hd1]
    ext t
    exact (hasDerivAt_linear_mul_exp (C₂ + r * C₁) (r * C₂) r t).deriv
  refine ⟨fun t ↦ (hasDerivAt_linear_mul_exp C₁ C₂ r t).differentiableAt, ?_, fun t ↦ ?_⟩
  · rw [hd1]
    exact fun t ↦ (hasDerivAt_linear_mul_exp (C₂ + r * C₁) (r * C₂) r t).differentiableAt
  · rw [hd2, hd1]
    have hcoeff1 : 2 * m * r + c = 0 := by
      dsimp only [r]
      field_simp [hm]
      ring
    have hcoeff2 : m * r ^ 2 + c * r + 4 * k = 0 := by
      dsimp only [r]
      field_simp [hm]
      linarith
    linear_combination C₂ * Real.exp (r * t) * hcoeff1 +
      (C₁ + C₂ * t) * Real.exp (r * t) * hcoeff2

/-- Underdamped homogeneous transient solution (`c^2 < 16 * k * m`): for any real constants
`C, φ_c`, `C * exp (-c * t / (2 * m)) * cos (β * t + φ_c)` with damped natural frequency
`β = √(16 * k * m - c^2) / (2 * m)` solves the homogeneous optical table differential equation. -/
theorem satisfiesOpticalTableHomogeneousODE_underdamped {m c k : ℝ}
    (hm : m ≠ 0) (hd : c ^ 2 < 16 * k * m) (C φ_c : ℝ) :
    SatisfiesOpticalTableHomogeneousODE m c k
      (fun t ↦ C * Real.exp (-c * t / (2 * m)) *
        Real.cos (√(16 * k * m - c ^ 2) / (2 * m) * t + φ_c)) := by
  set r : ℝ := -c / (2 * m)
  set s : ℝ := √(16 * k * m - c ^ 2)
  set β : ℝ := s / (2 * m)
  have hfun : (fun t ↦ C * Real.exp (-c * t / (2 * m)) * Real.cos (β * t + φ_c)) =
      fun t ↦ Real.exp (r * t) * (C * Real.cos (β * t + φ_c) + 0 * Real.sin (β * t + φ_c)) := by
    ext t
    simp only [r, zero_mul, add_zero]
    ring_nf
  rw [hfun]
  have hd1 : deriv (fun t ↦ Real.exp (r * t) *
        (C * Real.cos (β * t + φ_c) + 0 * Real.sin (β * t + φ_c))) =
      fun t ↦ Real.exp (r * t) *
        ((r * C + β * 0) * Real.cos (β * t + φ_c) +
          (r * 0 - β * C) * Real.sin (β * t + φ_c)) := by
    ext t
    exact (hasDerivAt_damped_trig C 0 r β φ_c t).deriv
  have hd2 : deriv (deriv (fun t ↦ Real.exp (r * t) *
        (C * Real.cos (β * t + φ_c) + 0 * Real.sin (β * t + φ_c)))) =
      fun t ↦ Real.exp (r * t) *
        ((r * (r * C + β * 0) + β * (r * 0 - β * C)) * Real.cos (β * t + φ_c) +
          (r * (r * 0 - β * C) - β * (r * C + β * 0)) * Real.sin (β * t + φ_c)) := by
    rw [hd1]
    ext t
    exact (hasDerivAt_damped_trig (r * C + β * 0) (r * 0 - β * C) r β φ_c t).deriv
  refine ⟨fun t ↦ (hasDerivAt_damped_trig C 0 r β φ_c t).differentiableAt, ?_, fun t ↦ ?_⟩
  · rw [hd1]
    exact fun t ↦
      (hasDerivAt_damped_trig (r * C + β * 0) (r * 0 - β * C) r β φ_c t).differentiableAt
  · rw [hd2, hd1]
    have hsq : s ^ 2 = 16 * k * m - c ^ 2 := Real.sq_sqrt (by linarith)
    have hcos_coeff : m * (r ^ 2 - β ^ 2) + c * r + 4 * k = 0 := by
      dsimp only [r, β]
      field_simp [hm]
      nlinarith [hsq]
    have hsin_coeff : 2 * m * r + c = 0 := by
      dsimp only [r]
      field_simp [hm]
      ring
    linear_combination C * Real.exp (r * t) * Real.cos (β * t + φ_c) * hcos_coeff -
      C * β * Real.exp (r * t) * Real.sin (β * t + φ_c) * hsin_coeff

/-! ### Source Arithmetic-Slip Counterexamples -/

/-- Counterexample showing that the constant offset `ℓ - g * m / (2 * k)` does not satisfy the
four-spring optical table differential equation even under zero floor vibration and positive
physical parameters (`m = 220`, `c = 1`, `k = 1`, `ℓ = 1`, `g = 9.81`). -/
theorem opticalTable_source_offset_counterexample :
    ¬ SatisfiesOpticalTableODE 220 1 1 1 (9.81 : ℝ) (opticalTableFloorSHM 0 1 0)
      (fun _ ↦ 1 - (9.81 : ℝ) * 220 / (2 * 1)) := by
  intro hsol
  have ht := hsol.2.2.2 0
  have hd_const : deriv (fun _ : ℝ ↦ (1 : ℝ) - (9.81 : ℝ) * 220 / (2 * 1)) = fun _ ↦ 0 := by
    ext t
    exact deriv_const t _
  have hd_zero : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    ext t
    exact deriv_const t _
  rw [hd_const, hd_zero, deriv_floorSHM] at ht
  simp only [opticalTableFloorSHM_apply] at ht
  norm_num at ht

/-- Counterexample showing that at `c^2 = 8 * k * m` (with `m = 1`, `k = 1`, `c = √8`), the
exponential `exp (-c * t / (2 * m))` does not satisfy the homogeneous four-spring optical table
differential equation, witnessing that the critical-damping threshold is `c^2 = 16 * k * m`
rather than `c^2 = 8 * k * m`. -/
theorem opticalTable_source_transient_counterexample :
    ¬ SatisfiesOpticalTableHomogeneousODE 1 (√8) 1
      (fun t ↦ Real.exp (-√8 * t / (2 * 1))) := by
  intro hsol
  have ht := hsol.2.2 0
  have hfun : (fun t : ℝ ↦ Real.exp (-√8 * t / (2 * 1))) =
      fun t ↦ (1 : ℝ) * Real.exp ((-(√8 / 2)) * t) := by
    ext t
    ring_nf
  have hd1 : deriv (fun t : ℝ ↦ Real.exp (-√8 * t / (2 * 1))) =
      fun t ↦ (1 : ℝ) * (-(√8 / 2)) * Real.exp ((-(√8 / 2)) * t) := by
    rw [hfun]
    ext t
    exact (hasDerivAt_const_mul_exp 1 (-(√8 / 2)) t).deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ Real.exp (-√8 * t / (2 * 1)))) =
      fun t ↦ (1 : ℝ) * (-(√8 / 2)) * (-(√8 / 2)) * Real.exp ((-(√8 / 2)) * t) := by
    rw [hd1]
    ext t
    exact (hasDerivAt_const_mul_exp (1 * (-(√8 / 2))) (-(√8 / 2)) t).deriv
  rw [hd2, hd1] at ht
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one] at ht
  have hsq : √8 ^ 2 = (8 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

end Papers.arxiv_2408_17387
