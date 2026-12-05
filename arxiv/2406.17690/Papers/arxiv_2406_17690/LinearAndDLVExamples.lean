module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Escorcia, Erwin Suazo, "On Explicit
   Solutions for Coupled Reaction-Diffusion and Burgers-Type Equations with Variable
   Coefficients Through a Riccati System", arXiv:2406.17690 (v1),
   https://arxiv.org/abs/2406.17690v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17690.SimilarityTransformations

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Linear Reaction-Diffusion and Diffusive Lotka-Volterra Examples

Formalization of Sections 3.1 and 3.2 of Escorcia and Suazo (`arXiv:2406.17690v1`) under
standard Lean axioms: Examples 3.1.1--3.1.3 (--) and 3.2.1--3.2.3
(--), asymptotic limits `(583)` and `(596)`, and counterexamples to
printed misprints (Ex. 3.1.2 `φ` and `γ` grouping; Ex. 3.2.1 denominator `2 √(1 + tanh t)` and
`√A / 24`; Ex. 3.2.2 `A / (4 B)` and `√A / 24`; Ex. 3.2.3 `- sech t` vs `+ sech t`).
-/

public section
noncomputable section

namespace Papers.arxiv_2406_17690

open Filter Topology

/-! ### Private calculus helpers -/

private theorem hasDerivWithinAt_of_eq {f g : ℝ → ℝ} {S : Set ℝ} {f' t : ℝ}
    (h : HasDerivWithinAt f f' S t) (hfg : ∀ s, g s = f s) : HasDerivWithinAt g f' S t :=
  (funext hfg : g = f) ▸ h

private theorem hasDerivAt_of_eq {f g : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivAt f f' t) (hfg : ∀ s, g s = f s) : HasDerivAt g f' t := (funext hfg : g = f) ▸ h

private theorem hd0 {c r : ℝ} {t : ℝ} {S : Set ℝ} (hr : 0 = r) :
    HasDerivWithinAt (fun _ ↦ c) r S t := (hasDerivWithinAt_const t S c).congr_deriv hr

private theorem sqrt_mul_exp_two {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    Real.sqrt (c * Real.exp (2 * u)) = Real.sqrt c * Real.exp u := by
  rw [Real.sqrt_mul hc, two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos u).le]

private theorem hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  (((hasDerivAt_id' t).const_mul c).exp).congr_deriv (by ring)

private theorem hasDerivAt_one_sub_tanh_sq_lin (k ω ξ τ : ℝ) :
    HasDerivAt (fun x ↦ (1 - Real.tanh (k * x - ω * τ)) ^ 2)
      (-2 * k * (1 - Real.tanh (k * ξ - ω * τ)) * (1 - Real.tanh (k * ξ - ω * τ) ^ 2)) ξ ∧
    HasDerivAt (fun x ↦ deriv (fun y ↦ (1 - Real.tanh (k * y - ω * τ)) ^ 2) x)
      (2 * k ^ 2 * (1 - Real.tanh (k * ξ - ω * τ)) ^ 2 *
        (1 + Real.tanh (k * ξ - ω * τ)) * (1 + 3 * Real.tanh (k * ξ - ω * τ))) ξ ∧
    HasDerivAt (fun t ↦ (1 - Real.tanh (k * ξ - ω * t)) ^ 2)
      (2 * ω * (1 - Real.tanh (k * ξ - ω * τ)) ^ 2 * (1 + Real.tanh (k * ξ - ω * τ))) τ := by
  have hx x : HasDerivAt (fun y ↦ Real.tanh (k * y - ω * τ))
      (k * (1 - Real.tanh (k * x - ω * τ) ^ 2)) x := ((Real.hasDerivAt_tanh _).comp x
    (((hasDerivAt_id' x).const_mul k).sub_const _)).congr_deriv
    (by rw [← Real.one_sub_tanh_sq]; ring)
  have hf x : HasDerivAt (fun y ↦ (1 - Real.tanh (k * y - ω * τ)) ^ 2)
      (-2 * k * (1 - Real.tanh (k * x - ω * τ)) * (1 - Real.tanh (k * x - ω * τ) ^ 2)) x :=
    (((hx x).const_sub 1).pow 2).congr_deriv (by simp [pow_one]; ring)
  have ht : HasDerivAt (fun t ↦ Real.tanh (k * ξ - ω * t))
      (-ω * (1 - Real.tanh (k * ξ - ω * τ) ^ 2)) τ := ((Real.hasDerivAt_tanh _).comp τ
    (((hasDerivAt_id' τ).const_mul ω).const_sub _)).congr_deriv
    (by rw [← Real.one_sub_tanh_sq]; ring)
  refine ⟨hf ξ, ?_, ((ht.const_sub 1).pow 2).congr_deriv (by simp [pow_one]; ring)⟩
  rw [show (fun x ↦ deriv (fun y ↦ (1 - Real.tanh (k * y - ω * τ)) ^ 2) x) = fun x ↦ -2 * k *
    (1 - Real.tanh (k * x - ω * τ)) * (1 - Real.tanh (k * x - ω * τ) ^ 2) from
      funext fun x ↦ (hf x).deriv]
  exact ((((hx ξ).const_sub 1).const_mul _).mul (((hx ξ).pow 2).const_sub 1)).congr_deriv
    (by simp [Pi.pow_apply]; ring)

/-! ### 1. Example 3.1.1: Constant diffusivity and exponential decay -/

/-- Riccati scale parameter `β(t) = exp(-t)` for Example 3.1.1. -/
def ex311Beta (t : ℝ) : ℝ := Real.exp (-t)
@[simp] theorem ex311Beta_apply (t : ℝ) : ex311Beta t = Real.exp (-t) := by rfl
/-- Transformed time `γ(t) = exp(-t) sinh t` for Example 3.1.1. -/
def ex311Gamma (t : ℝ) : ℝ := Real.exp (-t) * Real.sinh t
@[simp] theorem ex311Gamma_apply (t : ℝ) : ex311Gamma t = Real.exp (-t) * Real.sinh t := by rfl
/-- Characteristic factor `μ(t) = exp(2 t)` for Example 3.1.1. -/
def ex311Mu (t : ℝ) : ℝ := Real.exp (2 * t)
@[simp] theorem ex311Mu_apply (t : ℝ) : ex311Mu t = Real.exp (2 * t) := by rfl
/-- Explicit solution component `ψ(x, t)` for Example 3.1.1. -/
def ex311Psi (b₁ b₂ x t : ℝ) : ℝ := Real.exp (-t) * Real.cos (Real.exp (-t) * x) *
  (Real.exp (-(b₁ + 1) * (Real.exp (-t) * Real.sinh t)) +
    Real.exp (-(b₂ + 1) * (Real.exp (-t) * Real.sinh t)))
@[simp] theorem ex311Psi_apply (b₁ b₂ x t : ℝ) : ex311Psi b₁ b₂ x t = Real.exp (-t) *
    Real.cos (Real.exp (-t) * x) * (Real.exp (-(b₁ + 1) * (Real.exp (-t) * Real.sinh t)) +
      Real.exp (-(b₂ + 1) * (Real.exp (-t) * Real.sinh t))) := by rfl
/-- Explicit solution component `φ(x, t)` for Example 3.1.1. -/
def ex311Phi (b₁ b₂ x t : ℝ) : ℝ := (b₁ - b₂) * Real.exp (-t) *
  Real.cos (Real.exp (-t) * x) * Real.exp (-(b₂ + 1) * (Real.exp (-t) * Real.sinh t))
@[simp] theorem ex311Phi_apply (b₁ b₂ x t : ℝ) : ex311Phi b₁ b₂ x t = (b₁ - b₂) * Real.exp (-t) *
    Real.cos (Real.exp (-t) * x) * Real.exp (-(b₂ + 1) * (Real.exp (-t) * Real.sinh t)) := by rfl

/-- Verification that `(0, ex311Beta, ex311Gamma, 0, 0, 0)` solves `IsRiccatiSystemOn` on
`Set.univ` for Example 3.1.1. -/
theorem isRiccatiSystemOn_ex311 :
    IsRiccatiSystemOn (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) ex311Beta ex311Gamma (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Set.univ := by
  rw [isRiccatiSystemOn_iff]; intro t _
  refine ⟨hd0 (by ring), hasDerivWithinAt_of_eq ((hasDerivAt_id' t).neg.exp.hasDerivWithinAt
    |>.congr_deriv (by dsimp only [Pi.neg_apply]; rw [ex311Beta_apply]; ring)) ex311Beta_apply,
    hasDerivWithinAt_of_eq ((((hasDerivAt_id' t).neg.exp).mul
      (Real.hasDerivAt_sinh t)).hasDerivWithinAt.congr_deriv (by
        dsimp only [Pi.neg_apply]; rw [ex311Beta_apply]
        rw [show Real.cosh t = Real.exp (-t) + Real.sinh t by linarith [Real.cosh_sub_sinh t]]
        ring))
      ex311Gamma_apply, hd0 (by ring), hd0 (by ring), hd0 (by ring)⟩

/-- Verification that `(ex311Psi b₁ b₂, ex311Phi b₁ b₂)` solves the generalized linear RD system
-- on `Set.univ`. -/
theorem isGenLinearRDSolOn_ex311 (b₁ b₂ : ℝ) :
    IsGenLinearRDSolOn (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -1) (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t ↦ -b₁ * Real.exp (-2 * t)) (fun t ↦ -b₂ * Real.exp (-2 * t))
      (fun t ↦ Real.exp (-2 * t)) (ex311Psi b₁ b₂) (ex311Phi b₁ b₂) Set.univ := by
  have hsq (t : ℝ) : ex311Beta t ^ 2 = Real.exp (-2 * t) := by
    rw [ex311Beta_apply, sq, ← Real.exp_add]; exact congrArg Real.exp (by ring)
  have hsqrt (t : ℝ) : (Real.sqrt (Real.exp (2 * t)))⁻¹ = Real.exp (-t) := by
    rw [← one_mul (Real.exp (2 * t)), sqrt_mul_exp_two zero_le_one t, Real.sqrt_one, one_mul,
      ← Real.exp_neg]
  let st := similarityTransform ex311Mu (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ex311Beta
    (fun _ ↦ 0) ex311Gamma
  rw [← show st (linearRDSolU 1 b₁ b₂) = ex311Psi b₁ b₂ from by
      ext x t; simp [st, similarityTransform_apply, linearRDSolU_apply, hsqrt]; ring,
    ← show st (linearRDSolV 1 b₁ b₂) = ex311Phi b₁ b₂ from by
      ext x t; simp [st, similarityTransform_apply, linearRDSolV_apply, hsqrt]; ring]
  exact isGenLinearRDSolOn_similarityTransform (isLinearRDSol_linearRDSol 1 b₁ b₂)
    (differentiable_uncurry_linearRDSolU 1 b₁ b₂) (differentiable_uncurry_linearRDSolV 1 b₁ b₂)
    isRiccatiSystemOn_ex311 (fun t _ ↦ Real.exp_pos _) (fun t _ ↦ hasDerivWithinAt_of_eq
      ((hasDerivAt_exp_const_mul 2 t).hasDerivWithinAt.congr_deriv (by rw [ex311Mu_apply]; ring))
      ex311Mu_apply) (fun t _ ↦ by rw [hsq t, one_mul]) (fun t _ ↦ by rw [hsq t]; ring)
    (fun t _ ↦ by rw [hsq t]; ring)

/-! ### 2. Example 3.1.2: Periodic diffusivity and rational decay -/

/-- Positivity domain `{t | 0 < 1 + t (16 e^{-2} - 2)}` for Example 3.1.2. -/
def ex312Domain : Set ℝ := {t : ℝ | 0 < 1 + t * (16 * Real.exp (-2) - 2)}
@[simp] theorem mem_ex312Domain_iff {t : ℝ} :
    t ∈ ex312Domain ↔ 0 < 1 + t * (16 * Real.exp (-2) - 2) := by rfl
/-- Riccati quadratic exponent `α(t)` for Example 3.1.2. -/
def ex312Alpha (t : ℝ) : ℝ := Real.exp (2 * Real.cos t) * (4 + (8 - Real.exp 2) * t) /
  (t * (-16 + 2 * Real.exp 2) - Real.exp 2)
@[simp] theorem ex312Alpha_apply (t : ℝ) : ex312Alpha t = Real.exp (2 * Real.cos t) *
    (4 + (8 - Real.exp 2) * t) / (t * (-16 + 2 * Real.exp 2) - Real.exp 2) := by rfl
/-- Riccati scaling parameter `β(t)` for Example 3.1.2. -/
def ex312Beta (t : ℝ) : ℝ := Real.exp (1 + Real.cos t) / (t * (16 - 2 * Real.exp 2) + Real.exp 2)
@[simp] theorem ex312Beta_apply (t : ℝ) : ex312Beta t = Real.exp (1 + Real.cos t) /
    (t * (16 - 2 * Real.exp 2) + Real.exp 2) := by rfl
/-- Transformed time `γ(t) = t / (t (16 - 2 e^2) + e^2)` (grouped denominator) for Ex. 3.1.2. -/
def ex312Gamma (t : ℝ) : ℝ := t / (t * (16 - 2 * Real.exp 2) + Real.exp 2)
@[simp] theorem ex312Gamma_apply (t : ℝ) :
    ex312Gamma t = t / (t * (16 - 2 * Real.exp 2) + Real.exp 2) := by rfl
/-- Characteristic factor `μ(t) = 1 + t (16 e^{-2} - 2)` for Example 3.1.2. -/
def ex312Mu (t : ℝ) : ℝ := 1 + t * (16 * Real.exp (-2) - 2)
@[simp] theorem ex312Mu_apply (t : ℝ) : ex312Mu t = 1 + t * (16 * Real.exp (-2) - 2) := by rfl
/-- Repaired first solution component `ψ(x, t)` for Example 3.1.2. -/
def ex312Psi (b₁ b₂ x t : ℝ) : ℝ := (Real.cos (ex312Beta t * x) / Real.sqrt (ex312Mu t)) *
  Real.exp (ex312Alpha t * x ^ 2) *
  (Real.exp (-(b₁ + 1) * ex312Gamma t) + Real.exp (-(b₂ + 1) * ex312Gamma t))
@[simp] theorem ex312Psi_apply (b₁ b₂ x t : ℝ) : ex312Psi b₁ b₂ x t =
    (Real.cos (ex312Beta t * x) / Real.sqrt (ex312Mu t)) * Real.exp (ex312Alpha t * x ^ 2) *
      (Real.exp (-(b₁ + 1) * ex312Gamma t) + Real.exp (-(b₂ + 1) * ex312Gamma t)) := by rfl
/-- Repaired second solution component `φ(x, t)` for Example 3.1.2, restoring `exp(α(t) x^2)`. -/
def ex312Phi (b₁ b₂ x t : ℝ) : ℝ := ((b₁ - b₂) * Real.cos (ex312Beta t * x) /
  Real.sqrt (ex312Mu t)) * Real.exp (ex312Alpha t * x ^ 2) * Real.exp (-(b₂ + 1) * ex312Gamma t)
@[simp] theorem ex312Phi_apply (b₁ b₂ x t : ℝ) : ex312Phi b₁ b₂ x t =
    ((b₁ - b₂) * Real.cos (ex312Beta t * x) / Real.sqrt (ex312Mu t)) *
      Real.exp (ex312Alpha t * x ^ 2) * Real.exp (-(b₂ + 1) * ex312Gamma t) := by rfl
/-- Literal Eq. (403) expression for `φ(x, t)` omitting `exp(α(t) x^2)`. -/
def ex312PhiPrinted (b₁ b₂ x t : ℝ) : ℝ := ((b₁ - b₂) * Real.cos (ex312Beta t * x) /
  Real.sqrt (ex312Mu t)) * Real.exp (-(b₂ + 1) * ex312Gamma t)
@[simp] theorem ex312PhiPrinted_apply (b₁ b₂ x t : ℝ) : ex312PhiPrinted b₁ b₂ x t =
    ((b₁ - b₂) * Real.cos (ex312Beta t * x) / Real.sqrt (ex312Mu t)) *
      Real.exp (-(b₂ + 1) * ex312Gamma t) := by rfl

private theorem ex312Denom_pos {t : ℝ} (ht : t ∈ ex312Domain) :
    0 < t * (16 - 2 * Real.exp 2) + Real.exp 2 := by
  have he2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
  linarith [mul_pos (Real.exp_pos 2) ht, show Real.exp 2 * (1 + t * (16 * Real.exp (-2) - 2)) =
    t * (16 - 2 * Real.exp 2) + Real.exp 2 by linear_combination (16 * t) * he2]

private theorem hasDerivAt_ex312Beta {t : ℝ} (ht : t ∈ ex312Domain) :
    HasDerivAt ex312Beta ((-Real.sin t * Real.exp (1 + Real.cos t) * (t * (16 - 2 * Real.exp 2) +
      Real.exp 2) - Real.exp (1 + Real.cos t) * (16 - 2 * Real.exp 2)) /
        (t * (16 - 2 * Real.exp 2) + Real.exp 2) ^ 2) t :=
  hasDerivAt_of_eq ((((Real.hasDerivAt_cos t).const_add 1).exp.div (((hasDerivAt_id' t).mul_const
    _).add_const _) (ex312Denom_pos ht).ne').congr_deriv (by ring)) ex312Beta_apply

private theorem hasDerivAt_ex312Gamma {t : ℝ} (ht : t ∈ ex312Domain) :
    HasDerivAt ex312Gamma (Real.exp 2 / (t * (16 - 2 * Real.exp 2) + Real.exp 2) ^ 2) t :=
  hasDerivAt_of_eq (((hasDerivAt_id' t).div (((hasDerivAt_id' t).mul_const _).add_const _)
    (ex312Denom_pos ht).ne').congr_deriv (by ring)) ex312Gamma_apply

/-- Verification that `(ex312Alpha, ex312Beta, ex312Gamma, 0, 0, 0)` solves `IsRiccatiSystemOn` on
`ex312Domain`. -/
theorem isRiccatiSystemOn_ex312 :
    IsRiccatiSystemOn (fun t ↦ Real.exp (-2 * Real.cos t)) (fun t ↦ -Real.exp (2 * Real.cos t))
      (fun t ↦ 2 - Real.sin t) (fun _ ↦ 0) (fun _ ↦ 0)
      ex312Alpha ex312Beta ex312Gamma (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ex312Domain := by
  rw [isRiccatiSystemOn_iff]; intro t ht
  have hDne : t * (16 - 2 * Real.exp 2) + Real.exp 2 ≠ 0 := (ex312Denom_pos ht).ne'
  have hDn : t * (-16 + 2 * Real.exp 2) - Real.exp 2 ≠ 0 := fun h0 ↦ hDne (by linarith)
  have hec : Real.exp (2 * Real.cos t) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_n : Real.exp (-2 * Real.cos t) = (Real.exp (2 * Real.cos t))⁻¹ := by
    rw [← Real.exp_neg]; exact congrArg Real.exp (by ring)
  have hexp_β : Real.exp (-2 * Real.cos t) * Real.exp (1 + Real.cos t) ^ 2 = Real.exp 2 := by
    rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; exact congrArg Real.exp (by ring)
  refine ⟨hasDerivWithinAt_of_eq (((((Real.hasDerivAt_cos t).const_mul 2).exp.mul
      (((hasDerivAt_id' t).const_mul (8 - Real.exp 2)).const_add 4)).div (((hasDerivAt_id'
      t).mul_const (-16 + 2 * Real.exp 2)).sub_const (Real.exp 2)) hDn).hasDerivWithinAt.congr_deriv
      (by simp only [Pi.mul_apply, ex312Alpha_apply, hexp_n]; field_simp [hDn, hec]; ring))
      ex312Alpha_apply, (hasDerivAt_ex312Beta ht).hasDerivWithinAt.congr_deriv (by
        simp only [ex312Alpha_apply, ex312Beta_apply, hexp_n]; field_simp [hDne, hDn, hec]; ring),
    (hasDerivAt_ex312Gamma ht).hasDerivWithinAt.congr_deriv (by rw [ex312Beta_apply, div_pow,
      mul_div_assoc', hexp_β]), hd0 (by ring), hd0 (by ring), hd0 (by ring)⟩

/-- Verification that `(ex312Psi b₁ b₂, ex312Phi b₁ b₂)` solves the generalized linear RD system
-- on `ex312Domain`. -/
theorem isGenLinearRDSolOn_ex312 (b₁ b₂ : ℝ) :
    IsGenLinearRDSolOn (fun t ↦ Real.exp (-2 * Real.cos t)) (fun t ↦ -Real.exp (2 * Real.cos t))
      (fun t ↦ 2 - Real.sin t) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t ↦ -b₁ * Real.exp 2 / (Real.exp 2 + (16 - 2 * Real.exp 2) * t) ^ 2)
      (fun t ↦ -b₂ * Real.exp 2 / (Real.exp 2 + (16 - 2 * Real.exp 2) * t) ^ 2)
      (fun t ↦ Real.exp 2 / (Real.exp 2 + (16 - 2 * Real.exp 2) * t) ^ 2)
      (ex312Psi b₁ b₂) (ex312Phi b₁ b₂) ex312Domain := by
  have hμ_deriv : ∀ t ∈ ex312Domain, HasDerivWithinAt ex312Mu
      (-2 * ex312Mu t * (2 * Real.exp (-2 * Real.cos t) * ex312Alpha t + 1)) ex312Domain t := by
    intro t ht; refine hasDerivWithinAt_of_eq ((((hasDerivAt_id' t).mul_const _).const_add
      1).hasDerivWithinAt.congr_deriv ?_) ex312Mu_apply
    have hDn : t * (-16 + 2 * Real.exp 2) - Real.exp 2 ≠ 0 := fun h0 ↦
      (ex312Denom_pos ht).ne' (by linarith)
    have hec : Real.exp (-2 * Real.cos t) * Real.exp (2 * Real.cos t) = 1 := by
      rw [← Real.exp_add, show -2 * Real.cos t + 2 * Real.cos t = 0 by ring, Real.exp_zero]
    have he2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
    rw [ex312Mu_apply, ex312Alpha_apply, ← mul_div_assoc, show 2 * Real.exp (-2 * Real.cos t) *
      (Real.exp (2 * Real.cos t) * (4 + (8 - Real.exp 2) * t)) = 2 * (4 + (8 - Real.exp 2) * t)
        by linear_combination 2 * (4 + (8 - Real.exp 2) * t) * hec,
      div_add_one hDn, mul_div_assoc', eq_div_iff hDn]
    linear_combination -16 * he2
  have hcoef (t : ℝ) : Real.exp (-2 * Real.cos t) * ex312Beta t ^ 2 =
      Real.exp 2 / (Real.exp 2 + (16 - 2 * Real.exp 2) * t) ^ 2 := by
    rw [ex312Beta_apply, div_pow, mul_div_assoc', sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    exact congrArg₂ (· / ·) (congrArg Real.exp (by ring)) (by ring)
  let st := similarityTransform ex312Mu ex312Alpha (fun _ ↦ 0) (fun _ ↦ 0) ex312Beta
    (fun _ ↦ 0) ex312Gamma
  rw [← show st (linearRDSolU 1 b₁ b₂) = ex312Psi b₁ b₂ from by
      ext x t; simp [st, similarityTransform_apply, linearRDSolU_apply]; ring,
    ← show st (linearRDSolV 1 b₁ b₂) = ex312Phi b₁ b₂ from by
      ext x t; simp [st, similarityTransform_apply, linearRDSolV_apply]; ring]
  exact isGenLinearRDSolOn_similarityTransform (isLinearRDSol_linearRDSol 1 b₁ b₂)
    (differentiable_uncurry_linearRDSolU 1 b₁ b₂) (differentiable_uncurry_linearRDSolV 1 b₁ b₂)
    isRiccatiSystemOn_ex312 (fun _ ht ↦ ht) hμ_deriv (fun t _ ↦ (hcoef t).symm)
    (fun t _ ↦ by rw [mul_assoc, hcoef t]; ring) (fun t _ ↦ by rw [mul_assoc, hcoef t]; ring)

/-- Counterexample showing that the printed Eq. (403) expression `ex312PhiPrinted` (omitting
`exp(α(t) x^2)`) fails  at `b₁ = 25, b₂ = 1` (`x = 1, t = 0`). -/
theorem not_isGenLinearRDSolOn_ex312_printed :
    ¬ IsGenLinearRDSolOn (fun t ↦ Real.exp (-2 * Real.cos t)) (fun t ↦ -Real.exp (2 * Real.cos t))
      (fun t ↦ 2 - Real.sin t) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t ↦ -(25 : ℝ) * Real.exp 2 / (Real.exp 2 + (16 - 2 * Real.exp 2) * t) ^ 2)
      (fun t ↦ -(1 : ℝ) * Real.exp 2 / (Real.exp 2 + (16 - 2 * Real.exp 2) * t) ^ 2)
      (fun t ↦ Real.exp 2 / (Real.exp 2 + (16 - 2 * Real.exp 2) * t) ^ 2)
      (ex312Psi 25 1) (ex312PhiPrinted 25 1) ex312Domain := by
  intro hsol; rw [isGenLinearRDSolOn_iff] at hsol
  have h0 : (0 : ℝ) ∈ ex312Domain := by simp
  have hOpen : IsOpen ex312Domain := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨_, _, φx, φxx, _, _, _, hφx, hφxx, hφt⟩ := hsol 1 0 h0
  have ⟨hb0, hm0, hg0⟩ : ex312Beta 0 = 1 ∧ ex312Mu 0 = 1 ∧ ex312Gamma 0 = 0 := by
    simp [show (1 : ℝ) + 1 = 2 by norm_num]
  have hd (z : ℝ) : HasDerivAt (fun w ↦ ex312PhiPrinted 25 1 w 0) (-24 * Real.sin z) z :=
    hasDerivAt_of_eq (((Real.hasDerivAt_cos z).const_mul 24).congr_deriv (by ring))
      (fun y ↦ by simp [show (1 : ℝ) + 1 = 2 by norm_num]; norm_num)
  have hφxx_eq : φxx = -24 * Real.cos 1 := hφxx.unique (by
    rw [show deriv (fun z ↦ ex312PhiPrinted 25 1 z 0) = fun z ↦ -24 * Real.sin z from
      funext fun z ↦ (hd z).deriv]
    exact ((Real.hasDerivAt_sin 1).const_mul (-24)).congr_deriv (by ring))
  have hμ : HasDerivAt ex312Mu (16 * Real.exp (-2) - 2) 0 := hasDerivAt_of_eq
    ((((hasDerivAt_id' 0).mul_const _).const_add 1).congr_deriv (by ring)) ex312Mu_apply
  have hφt_act : HasDerivWithinAt (fun s ↦ ex312PhiPrinted 25 1 1 s) (24 * (-Real.sin 1 *
      (2 - 16 * Real.exp (-2)) + Real.cos 1 * (1 - 10 * Real.exp (-2)))) ex312Domain 0 :=
    hasDerivWithinAt_of_eq ((((((Real.hasDerivAt_cos (ex312Beta 0)).comp 0
        (hasDerivAt_ex312Beta h0)).const_mul 24).div ((Real.hasDerivAt_sqrt (x := ex312Mu 0)
        (by rw [hm0]; norm_num)).comp 0 hμ) (by simp)).mul
        (((hasDerivAt_ex312Gamma h0).const_mul (-2 : ℝ)).exp)).hasDerivWithinAt.congr_deriv (by
      simp only [Function.comp_apply, Pi.div_apply, hb0, hm0, hg0, Real.sin_zero, Real.cos_zero,
        Real.sqrt_one, Real.exp_neg, mul_zero, Real.exp_zero, zero_mul, zero_add, mul_one, div_one,
        show (1 : ℝ) + 1 = 2 by norm_num]
      field_simp [(Real.exp_pos 2).ne']; ring)) fun s ↦ by
        simp only [ex312PhiPrinted_apply, Pi.mul_apply, Pi.div_apply, mul_one]; norm_num
  have heq := (hφt.derivWithin (hOpen.uniqueDiffWithinAt h0)).symm.trans
    (hφt_act.derivWithin (hOpen.uniqueDiffWithinAt h0))
  simp only [ex312PhiPrinted_apply, hb0, hm0, hg0, Real.cos_zero, Real.sin_zero, Real.sqrt_one,
    mul_zero, Real.exp_zero, div_one, mul_one, one_pow] at heq
  rw [hφx.unique (hd 1), hφxx_eq, Real.exp_neg, show -1 * Real.exp 2 / (Real.exp 2 + 0) ^ 2 =
    -(Real.exp 2)⁻¹ by field_simp [(Real.exp_pos 2).ne']; ring] at heq
  field_simp [(Real.exp_pos 2).ne'] at heq
  have hdiff : (Real.exp 2 ^ 2 + 8) * Real.cos 1 = 16 * Real.sin 1 :=
    mul_left_cancel₀ (by norm_num : (24 : ℝ) ≠ 0) (by linear_combination heq)
  have hexp2 : (7.29 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
  have hcos : 1 / 2 < Real.cos 1 := by
    rw [← Real.cos_pi_div_three]; exact Real.strictAntiOn_cos ⟨by norm_num, by
      linarith [Real.pi_gt_three]⟩ ⟨by positivity, by linarith [Real.pi_gt_three]⟩
      (by linarith [Real.pi_gt_three])
  nlinarith [Real.sin_le_one 1]

/-! ### 3. Example 3.1.3: Constant diffusivity and periodic interaction -/

/-- Modified Riccati drift `δ(t) = 2 cos(3 t)` for Example 3.1.3. -/
def ex313Delta (t : ℝ) : ℝ := 2 * Real.cos (3 * t)
@[simp] theorem ex313Delta_apply (t : ℝ) : ex313Delta t = 2 * Real.cos (3 * t) := by rfl
/-- Modified Riccati phase `κ₁(t) = -cos^2(3 t)` for Example 3.1.3. -/
def ex313Kappa1 (t : ℝ) : ℝ := -(Real.cos (3 * t) ^ 2)
@[simp] theorem ex313Kappa1_apply (t : ℝ) : ex313Kappa1 t = -(Real.cos (3 * t) ^ 2) := by rfl
/-- Modified Riccati coupling phase `κ₂(t) = -sin^2(3 t)` for Example 3.1.3. -/
def ex313Kappa2 (t : ℝ) : ℝ := -(Real.sin (3 * t) ^ 2)
@[simp] theorem ex313Kappa2_apply (t : ℝ) : ex313Kappa2 t = -(Real.sin (3 * t) ^ 2) := by rfl
/-- Characteristic factor `μ(t) = exp t` for Example 3.1.3. -/
def ex313Mu (t : ℝ) : ℝ := Real.exp t
@[simp] theorem ex313Mu_apply (t : ℝ) : ex313Mu t = Real.exp t := by rfl
/-- Explicit solution component `ψ(x, t)` for Example 3.1.3. -/
def ex313Psi (x t : ℝ) : ℝ := Real.exp (-(x - Real.cos (3 * t)) ^ 2 - t / 2)
@[simp] theorem ex313Psi_apply (x t : ℝ) :
    ex313Psi x t = Real.exp (-(x - Real.cos (3 * t)) ^ 2 - t / 2) := by rfl
/-- Explicit solution component `φ(x, t)` for Example 3.1.3. -/
def ex313Phi (x t : ℝ) : ℝ := Real.exp (-(x - Real.cos (3 * t)) ^ 2 - Real.sin (3 * t) ^ 2 - t / 2)
@[simp] theorem ex313Phi_apply (x t : ℝ) :
    ex313Phi x t = Real.exp (-(x - Real.cos (3 * t)) ^ 2 - Real.sin (3 * t) ^ 2 - t / 2) := by rfl

/-- Verification that `(-1, 0, 0, ex313Delta, 0, ex313Kappa1, ex313Kappa2)` solves
`IsModifiedRiccatiSystemOn` on `Set.univ` for Example 3.1.3. -/
theorem isModifiedRiccatiSystemOn_ex313 :
    IsModifiedRiccatiSystemOn (fun _ ↦ 1 / 2) (fun _ ↦ -2) (fun _ ↦ 2)
      (fun t ↦ -6 * Real.sin (3 * t) - 2 * Real.cos (3 * t)) (fun t ↦ Real.cos (3 * t))
      (fun t ↦ 3 * Real.sin (6 * t) * Real.exp (Real.sin (3 * t) ^ 2)) (fun _ ↦ -1) (fun _ ↦ 0)
      (fun _ ↦ 0) ex313Delta (fun _ ↦ 0) ex313Kappa1 ex313Kappa2 Set.univ := by
  rw [isModifiedRiccatiSystemOn_iff]; intro t _
  have hsin6 : Real.sin (6 * t) = 2 * Real.sin (3 * t) * Real.cos (3 * t) := by
    rw [show 6 * t = 2 * (3 * t) by ring, Real.sin_two_mul]
  have hexp_s : 3 * Real.sin (6 * t) * Real.exp (Real.sin (3 * t) ^ 2) *
      Real.exp (ex313Kappa2 t) = 3 * Real.sin (6 * t) := by
    rw [ex313Kappa2_apply, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hsin3 : HasDerivAt (fun s ↦ Real.sin (3 * s)) (3 * Real.cos (3 * t)) t :=
    ((Real.hasDerivAt_sin (3 * t)).comp t ((hasDerivAt_id' t).const_mul 3)).congr_deriv (by ring)
  have hcos3 : HasDerivAt (fun s ↦ Real.cos (3 * s)) (-3 * Real.sin (3 * t)) t :=
    ((Real.hasDerivAt_cos (3 * t)).comp t ((hasDerivAt_id' t).const_mul 3)).congr_deriv (by ring)
  refine ⟨hd0 (by ring), hd0 (by ring), hd0 (by ring), hasDerivWithinAt_of_eq
      ((hcos3.const_mul 2).hasDerivWithinAt.congr_deriv (by rw [ex313Delta_apply]; ring))
      ex313Delta_apply, hd0 (by ring),
    hasDerivWithinAt_of_eq (((hcos3.pow 2).neg).hasDerivWithinAt.congr_deriv
      (by rw [hexp_s, hsin6, ex313Delta_apply]; simp [pow_one]; ring)) ex313Kappa1_apply,
    hasDerivWithinAt_of_eq (((hsin3.pow 2).neg).hasDerivWithinAt.congr_deriv (by
      rw [neg_mul, hexp_s, hsin6]; simp [pow_one]; ring)) ex313Kappa2_apply⟩

/-- Verification that `(ex313Psi, ex313Phi)` solves the generalized linear RD system
-- (with `L₁ = L₂ = 0`) on `Set.univ`. -/
theorem isGenLinearRDSolOn_ex313 :
    IsGenLinearRDSolOn (fun _ ↦ 1 / 2) (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1 / 2)
      (fun t ↦ -6 * Real.sin (3 * t) - 2 * Real.cos (3 * t)) (fun t ↦ Real.cos (3 * t))
      (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t ↦ 3 * Real.sin (6 * t) * Real.exp (Real.sin (3 * t) ^ 2))
      ex313Psi ex313Phi Set.univ := by
  have hsqrt (t : ℝ) : 1 / Real.sqrt (ex313Mu t) = Real.exp (-t / 2) := by
    rw [ex313Mu_apply, show t = 2 * (t / 2) by ring, ← one_mul (Real.exp (2 * (t / 2))),
      sqrt_mul_exp_two zero_le_one (t / 2), Real.sqrt_one, one_mul, one_div, ← Real.exp_neg]
    exact congrArg Real.exp (by ring)
  rw [← show expLinearRDSolPsi ex313Mu (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 0) ex313Delta
      (fun _ ↦ 0) ex313Kappa1 0 = ex313Psi from by
        ext x t; rw [expLinearRDSolPsi_apply, ex313Psi_apply, hsqrt, ← Real.exp_add,
          ex313Delta_apply, ex313Kappa1_apply]; exact congrArg Real.exp (by ring),
    ← show expLinearRDSolPhi ex313Mu (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 0) ex313Delta (fun _ ↦ 0)
      ex313Kappa1 ex313Kappa2 0 = ex313Phi from by
        ext x t; rw [expLinearRDSolPhi_apply, ex313Phi_apply, hsqrt, ← Real.exp_add,
          ex313Delta_apply, ex313Kappa1_apply, ex313Kappa2_apply]
        exact congrArg Real.exp (by ring)]
  exact isGenLinearRDSolOn_expLinearRDSol isModifiedRiccatiSystemOn_ex313
    (fun t _ ↦ Real.exp_pos t) (fun t _ ↦ (hasDerivWithinAt_of_eq
      (Real.hasDerivAt_exp t).hasDerivWithinAt ex313Mu_apply).congr_deriv (by ring)) 0

/-! ### 4. Example 3.2.1: Two-component DLV with tanh-type interactions -/

/-- Characteristic factor `μ(t) = 1 + tanh t` for Example 3.2.1. -/
def ex321Mu (t : ℝ) : ℝ := 1 + Real.tanh t
@[simp] theorem ex321Mu_apply (t : ℝ) : ex321Mu t = 1 + Real.tanh t := by rfl
/-- Repaired first solution component `ψ(x, t)` for Example 3.2.1 using `√(A / 24)`. -/
def ex321Psi (A B ε₀ κ₀ x t : ℝ) : ℝ := (A * Real.exp κ₀ / (4 * B * Real.sqrt (1 + Real.tanh t))) *
  (1 - Real.tanh (Real.sqrt (A / 24) * (Real.sqrt 2 * x + ε₀) - (5 * A / 12) * t)) ^ 2
@[simp] theorem ex321Psi_apply (A B ε₀ κ₀ x t : ℝ) : ex321Psi A B ε₀ κ₀ x t =
    (A * Real.exp κ₀ / (4 * B * Real.sqrt (1 + Real.tanh t))) * (1 - Real.tanh
      (Real.sqrt (A / 24) * (Real.sqrt 2 * x + ε₀) - (5 * A / 12) * t)) ^ 2 := by rfl
/-- Repaired second solution component `φ(x, t)` for Example 3.2.1 using `√(A / 24)`. -/
def ex321Phi (A B ν₀ ν₁ ε₀ κ₀ x t : ℝ) : ℝ :=
  (Real.exp κ₀ / Real.sqrt (1 + Real.tanh t)) * (ν₀ + ν₁ * (A / (4 * B)) *
    (1 - Real.tanh (Real.sqrt (A / 24) * (Real.sqrt 2 * x + ε₀) - (5 * A / 12) * t)) ^ 2)
@[simp] theorem ex321Phi_apply (A B ν₀ ν₁ ε₀ κ₀ x t : ℝ) : ex321Phi A B ν₀ ν₁ ε₀ κ₀ x t =
    (Real.exp κ₀ / Real.sqrt (1 + Real.tanh t)) * (ν₀ + ν₁ * (A / (4 * B)) * (1 - Real.tanh
      (Real.sqrt (A / 24) * (Real.sqrt 2 * x + ε₀) - (5 * A / 12) * t)) ^ 2) := by rfl

/-- Verification that `(0, √2, t, 0, ε₀, κ₀)` solves `IsRiccatiSystemOn` on `Set.univ` for
Example 3.2.1. -/
theorem isRiccatiSystemOn_ex321 (ε₀ κ₀ : ℝ) :
    IsRiccatiSystemOn (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ Real.sqrt 2) (fun t ↦ t) (fun _ ↦ 0) (fun _ ↦ ε₀) (fun _ ↦ κ₀)
      Set.univ := by
  rw [isRiccatiSystemOn_iff]; intro t _
  exact ⟨hd0 (by ring), hd0 (by ring), (hasDerivWithinAt_id t Set.univ).congr_deriv
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num), hd0 (by ring), hd0 (by ring), hd0 (by ring)⟩

/-- Verification that `(ex321Psi A B ε₀ κ₀, ex321Phi A B ν₀ ν₁ ε₀ κ₀)` solves the repaired
two-component generalized DLV system for Example 3.2.1 on `Set.univ`. -/
theorem isGenTwoCompDLVSolOn_ex321 {a₁ a₂ b₁ b₂ c₁ c₂ A B ν₀ ν₁ : ℝ} (ε₀ κ₀ : ℝ)
    (hA : 0 < A) (hB : B ≠ 0) (ha₁ : a₁ - c₁ * ν₀ = A) (hb₁ : b₁ + c₁ * ν₁ = B)
    (hν₀ : ν₀ * (a₂ - c₂ * ν₀) = 0) (hlin : (a₂ - 2 * c₂ * ν₀) * ν₁ - b₂ * ν₀ = A * ν₁)
    (hquad : (b₂ + c₂ * ν₁) * ν₁ = B * ν₁) :
    IsGenTwoCompDLVSolOn (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ (Real.tanh t - 1) / 2)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ a₁) (fun _ ↦ a₂)
      (fun _ t ↦ -b₁ * Real.exp (-κ₀) * Real.sqrt (1 + Real.tanh t))
      (fun _ t ↦ -c₁ * Real.exp (-κ₀) * Real.sqrt (1 + Real.tanh t))
      (fun _ t ↦ -b₂ * Real.exp (-κ₀) * Real.sqrt (1 + Real.tanh t))
      (fun _ t ↦ -c₂ * Real.exp (-κ₀) * Real.sqrt (1 + Real.tanh t))
      (ex321Psi A B ε₀ κ₀) (ex321Phi A B ν₀ ν₁ ε₀ κ₀) Set.univ := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcf : ∀ k (x t : ℝ), t ∈ (Set.univ : Set ℝ) → -k * Real.exp (-κ₀) *
      Real.sqrt (1 + Real.tanh t) = -k * (1 / 2) * Real.sqrt 2 ^ 2 * Real.sqrt (ex321Mu t) *
        Real.exp (-(0 * x ^ 2 + 0 * x + κ₀)) := fun k x t _ ↦ by simp [hsq2]; ring
  let st := similarityTransform ex321Mu (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ κ₀)
    (fun _ ↦ Real.sqrt 2) (fun _ ↦ ε₀) (fun t ↦ t)
  rw [← show st (twoCompDLVWaveU A B) = ex321Psi A B ε₀ κ₀ from by
      ext x t; simp [st, similarityTransform_apply, twoCompDLVWaveU_apply]; ring,
    ← show st (twoCompDLVWaveV A B ν₀ ν₁) = ex321Phi A B ν₀ ν₁ ε₀ κ₀ from by
      ext x t; simp [st, similarityTransform_apply, twoCompDLVWaveV_apply,
        twoCompDLVWaveU_apply]; ring]
  exact isGenTwoCompDLVSolOn_similarityTransform (isTwoCompDLVSol_twoCompDLVWave hA hB ha₁ hb₁ hν₀
    hlin hquad) (differentiable_uncurry_twoCompDLVWaveU A B)
    (differentiable_uncurry_twoCompDLVWaveV A B ν₀ ν₁) (isRiccatiSystemOn_ex321 ε₀ κ₀)
    (fun t _ ↦ by rw [ex321Mu_apply]; linarith [Real.neg_one_lt_tanh t])
    (fun t _ ↦ hasDerivWithinAt_of_eq (((Real.hasDerivAt_tanh t).const_add
      1).hasDerivWithinAt.congr_deriv (by rw [← Real.one_sub_tanh_sq, ex321Mu_apply]; ring))
      ex321Mu_apply) (fun _ _ ↦ by rw [hsq2]; ring) (fun _ _ ↦ by rw [hsq2]; ring)
    (hcf b₁) (hcf b₂) (hcf c₁) (hcf c₂)

private theorem tendsto_ex321_of_wave {A B ν₀ ν₁ ε₀ κ₀ x L₁ L₂ P₁ P₂ : ℝ}
    (hlim : Tendsto (fun τ ↦ (twoCompDLVWaveU A B (Real.sqrt 2 * x + ε₀) τ,
      twoCompDLVWaveV A B ν₀ ν₁ (Real.sqrt 2 * x + ε₀) τ)) atTop (nhds (L₁, L₂)))
    (hP₁ : (Real.exp κ₀ / Real.sqrt 2) * L₁ = P₁)
    (hP₂ : (Real.exp κ₀ / Real.sqrt 2) * L₂ = P₂) :
    Tendsto (fun t ↦ (ex321Psi A B ε₀ κ₀ x t, ex321Phi A B ν₀ ν₁ ε₀ κ₀ x t))
      atTop (nhds (P₁, P₂)) := by
  have hf : Tendsto (fun t ↦ Real.exp κ₀ / Real.sqrt (1 + Real.tanh t)) atTop
      (nhds (Real.exp κ₀ / Real.sqrt 2)) := tendsto_const_nhds.div
    ((Real.continuous_sqrt.tendsto 2).comp (by
      simpa only [one_add_one_eq_two] using
        (tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_tanh_atTop))
    (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [← hP₁, ← hP₂]
  refine ((hf.mul ((continuous_fst.tendsto _).comp hlim)).congr fun t ↦ by
      simp only [Function.comp_def, twoCompDLVWaveU_apply, ex321Psi_apply]; ring).prodMk_nhds
    ((hf.mul ((continuous_snd.tendsto _).comp hlim)).congr fun t ↦ by
      simp only [Function.comp_def, twoCompDLVWaveV_apply, twoCompDLVWaveU_apply,
        ex321Phi_apply]; ring)

/-- Species-extinction asymptotic behavior `(583)` as `t → +∞` for Example 3.2.1. -/
theorem tendsto_ex321_case1_atTop {a₁ a₂ b₁ b₂ c₁ c₂ A B ν₀ ν₁ : ℝ} (ε₀ κ₀ : ℝ)
    (hA : 0 < A) (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hν₀ : ν₀ = a₂ / c₂) (hAeq : A = a₁ - a₂ * (c₁ / c₂))
    (hB₁ : b₁ + c₁ * ν₁ = B) (hB₂ : b₂ + c₂ * ν₁ = B)
    (hlin : (a₂ - 2 * c₂ * ν₀) * ν₁ - b₂ * ν₀ = A * ν₁) (x : ℝ) :
    Tendsto (fun t ↦ (ex321Psi A B ε₀ κ₀ x t, ex321Phi A B ν₀ ν₁ ε₀ κ₀ x t))
      atTop (nhds (a₁ * Real.exp κ₀ / (Real.sqrt 2 * b₁), 0)) :=
  tendsto_ex321_of_wave (tendsto_twoCompDLVWave_case1_atTop hA ha₁ hb₁ hc₂ hν₀ hAeq hB₁ hB₂ hlin
    (Real.sqrt 2 * x + ε₀)) (by ring) (mul_zero _)

/-- Coexistence asymptotic behavior `(596)` as `t → +∞` for Example 3.2.1. -/
theorem tendsto_ex321_case2_atTop {a₁ b₁ b₂ c₁ c₂ B ν₁ : ℝ} (ε₀ κ₀ : ℝ)
    (ha₁ : 0 < a₁) (hb₂ : b₂ ≠ 0) (hc₂ : c₂ ≠ 0) (hc : c₁ ≠ c₂)
    (hν₁ : ν₁ = (b₁ - b₂) / (c₂ - c₁)) (hB : B = (c₁ * b₂ - b₁ * c₂) / (c₁ - c₂))
    (hdet : c₁ / c₂ - b₁ / b₂ ≠ 0) (x : ℝ) :
    Tendsto (fun t ↦ (ex321Psi a₁ B ε₀ κ₀ x t, ex321Phi a₁ B 0 ν₁ ε₀ κ₀ x t)) atTop
      (nhds (a₁ * (c₁ / c₂ - 1) * Real.exp κ₀ / (Real.sqrt 2 * b₂ * (c₁ / c₂ - b₁ / b₂)),
        a₁ * (1 - b₁ / b₂) * Real.exp κ₀ / (Real.sqrt 2 * c₂ * (c₁ / c₂ - b₁ / b₂)))) :=
  tendsto_ex321_of_wave (tendsto_twoCompDLVWave_case2_atTop ha₁ hb₂ hc₂ hc hν₁ hB hdet
    (Real.sqrt 2 * x + ε₀)) (by field_simp [hb₂, hc₂, hdet]) (by field_simp [hb₂, hc₂, hdet])

/-- Counterexample showing that the printed PDE -- with
`2 * Real.sqrt (1 + Real.tanh t)` in the denominator is not solved by `(ex321Psi, ex321Phi)`. -/
theorem not_isGenTwoCompDLVSolOn_ex321_printed :
    ¬ IsGenTwoCompDLVSolOn (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t ↦ (Real.tanh t - 1) / 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ (24 : ℝ))
      (fun _ ↦ (24 : ℝ)) (fun _ t ↦ -(1 : ℝ) * Real.exp (-(0 : ℝ)) /
        (2 * Real.sqrt (1 + Real.tanh t))) (fun _ _ ↦ 0)
      (fun _ t ↦ -(1 : ℝ) * Real.exp (-(0 : ℝ)) / (2 * Real.sqrt (1 + Real.tanh t)))
      (fun _ _ ↦ 0) (ex321Psi 24 1 0 0) (ex321Phi 24 1 0 0 0 0) Set.univ := by
  intro hprint
  have hrep := isGenTwoCompDLVSolOn_ex321 (a₁ := 24) (a₂ := 24) (b₁ := 1) (b₂ := 1) (c₁ := 0)
    (c₂ := 0) (A := 24) (B := 1) (ν₀ := 0) (ν₁ := 0) 0 0 (by norm_num) one_ne_zero (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [isGenTwoCompDLVSolOn_iff] at hprint hrep
  obtain ⟨ψx₁, ψxx₁, _, _, hψx₁, hψxx₁, hψt₁, _, _, _⟩ := hprint 0 0 (Set.mem_univ 0)
  obtain ⟨ψx₂, ψxx₂, _, _, hψx₂, hψxx₂, hψt₂, _, _, _⟩ := hrep 0 0 (Set.mem_univ 0)
  have ht := (hψt₁.derivWithin uniqueDiffWithinAt_univ).symm.trans
    (hψt₂.derivWithin uniqueDiffWithinAt_univ)
  rw [hψx₁.unique hψx₂, hψxx₁.unique hψxx₂] at ht
  simp only [ex321Psi_apply, ex321Phi_apply, Real.tanh_zero, add_zero, Real.sqrt_one,
    mul_zero, zero_add, sub_zero, Real.exp_zero, neg_zero] at ht; norm_num at ht

/-! ### 5. Example 3.2.2: Two-component DLV with periodic central axes -/

/-- Riccati scale parameter `β(t) = exp(-2 t)` for Example 3.2.2. -/
def ex322Beta (t : ℝ) : ℝ := Real.exp (-2 * t)
@[simp] theorem ex322Beta_apply (t : ℝ) : ex322Beta t = Real.exp (-2 * t) := by rfl
/-- Transformed time `γ(t) = 1 / 8 - exp(-4 t) / 8` for Example 3.2.2. -/
def ex322Gamma (t : ℝ) : ℝ := 1 / 8 - Real.exp (-4 * t) / 8
@[simp] theorem ex322Gamma_apply (t : ℝ) : ex322Gamma t = 1 / 8 - Real.exp (-4 * t) / 8 := by rfl
/-- Riccati drift parameter `δ(t) = 2 sin t` for Example 3.2.2. -/
def ex322Delta (t : ℝ) : ℝ := 2 * Real.sin t
@[simp] theorem ex322Delta_apply (t : ℝ) : ex322Delta t = 2 * Real.sin t := by rfl
/-- Riccati shift parameter `ε(t) = -(1 / 2) exp(-2 t) sin t` for Example 3.2.2. -/
def ex322Epsilon (t : ℝ) : ℝ := -(1 / 2) * Real.exp (-2 * t) * Real.sin t
@[simp] theorem ex322Epsilon_apply (t : ℝ) :
    ex322Epsilon t = -(1 / 2) * Real.exp (-2 * t) * Real.sin t := by rfl
/-- Riccati phase `κ(t) = -(1 / 2) sin^2 t` for Example 3.2.2. -/
def ex322Kappa (t : ℝ) : ℝ := -(1 / 2) * Real.sin t ^ 2
@[simp] theorem ex322Kappa_apply (t : ℝ) : ex322Kappa t = -(1 / 2) * Real.sin t ^ 2 := by rfl
/-- Repaired first solution component `ψ(x, t)` for Example 3.2.2. -/
def ex322Psi (A B x t : ℝ) : ℝ := (A / (4 * B)) * Real.exp (-2 * (x - (1 / 2) * Real.sin t) ^ 2) *
  (1 - Real.tanh (Real.sqrt (A / 24) * Real.exp (-2 * t) * (x - (1 / 2) * Real.sin t) -
    (5 * A / 96) * (1 - Real.exp (-4 * t)))) ^ 2
@[simp] theorem ex322Psi_apply (A B x t : ℝ) : ex322Psi A B x t =
    (A / (4 * B)) * Real.exp (-2 * (x - (1 / 2) * Real.sin t) ^ 2) * (1 - Real.tanh
      (Real.sqrt (A / 24) * Real.exp (-2 * t) * (x - (1 / 2) * Real.sin t) -
        (5 * A / 96) * (1 - Real.exp (-4 * t)))) ^ 2 := by rfl
/-- Repaired second solution component `φ(x, t)` for Example 3.2.2 using `√(A / 24)`. -/
def ex322Phi (A B ν₀ ν₁ x t : ℝ) : ℝ := Real.exp (-2 * (x - (1 / 2) * Real.sin t) ^ 2) *
  (ν₀ + ν₁ * (A / (4 * B)) * (1 - Real.tanh (Real.sqrt (A / 24) * Real.exp (-2 * t) *
    (x - (1 / 2) * Real.sin t) - (5 * A / 96) * (1 - Real.exp (-4 * t)))) ^ 2)
@[simp] theorem ex322Phi_apply (A B ν₀ ν₁ x t : ℝ) : ex322Phi A B ν₀ ν₁ x t =
    Real.exp (-2 * (x - (1 / 2) * Real.sin t) ^ 2) * (ν₀ + ν₁ * (A / (4 * B)) * (1 - Real.tanh
      (Real.sqrt (A / 24) * Real.exp (-2 * t) * (x - (1 / 2) * Real.sin t) -
        (5 * A / 96) * (1 - Real.exp (-4 * t)))) ^ 2) := by rfl
/-- Literal Eq. (614) expression for `ψ(x, t)` omitting `A / (4 B)` and using `√A / 24`. -/
def ex322PsiPrinted (A x t : ℝ) : ℝ := Real.exp (-2 * (x - (1 / 2) * Real.sin t) ^ 2) *
  (1 - Real.tanh ((Real.sqrt A / 24) * Real.exp (-2 * t) * (x - (1 / 2) * Real.sin t) -
    (5 * A / 96) * (1 - Real.exp (-4 * t)))) ^ 2
@[simp] theorem ex322PsiPrinted_apply (A x t : ℝ) : ex322PsiPrinted A x t =
    Real.exp (-2 * (x - (1 / 2) * Real.sin t) ^ 2) * (1 - Real.tanh
      ((Real.sqrt A / 24) * Real.exp (-2 * t) * (x - (1 / 2) * Real.sin t) -
        (5 * A / 96) * (1 - Real.exp (-4 * t)))) ^ 2 := by rfl

/-- Verification that `(-2, ex322Beta, ex322Gamma, ex322Delta, ex322Epsilon, ex322Kappa)` solves
`IsRiccatiSystemOn` on `Set.univ` for Example 3.2.2. -/
theorem isRiccatiSystemOn_ex322 :
    IsRiccatiSystemOn (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0)
      (fun t ↦ Real.sin t + (1 / 2) * Real.cos t)
      (fun _ ↦ -2) ex322Beta ex322Gamma ex322Delta ex322Epsilon ex322Kappa Set.univ := by
  rw [isRiccatiSystemOn_iff]; intro t _
  refine ⟨hd0 (by ring), hasDerivWithinAt_of_eq ((hasDerivAt_exp_const_mul (-2)
      t).hasDerivWithinAt.congr_deriv (by rw [ex322Beta_apply]; ring)) ex322Beta_apply,
    hasDerivWithinAt_of_eq ((((hasDerivAt_exp_const_mul (-4) t).div_const 8).const_sub
      (1 / 8)).hasDerivWithinAt.congr_deriv (by rw [ex322Beta_apply, sq, ← Real.exp_add]; ring_nf))
      ex322Gamma_apply,
    hasDerivWithinAt_of_eq (((Real.hasDerivAt_sin t).const_mul 2).hasDerivWithinAt.congr_deriv
      (by rw [ex322Delta_apply]; ring)) ex322Delta_apply,
    hasDerivWithinAt_of_eq ((((hasDerivAt_exp_const_mul (-2) t).const_mul (-(1 / 2 : ℝ))).mul
      (Real.hasDerivAt_sin t)).hasDerivWithinAt.congr_deriv (by
        rw [ex322Delta_apply, ex322Beta_apply]; ring)) ex322Epsilon_apply,
    hasDerivWithinAt_of_eq ((((Real.hasDerivAt_sin t).pow 2).const_mul
      (-(1 / 2 : ℝ))).hasDerivWithinAt.congr_deriv (by rw [ex322Delta_apply]; simp [pow_one]; ring))
      ex322Kappa_apply⟩

/-- Verification that `(ex322Psi A B, ex322Phi A B ν₀ ν₁)` solves the generalized two-component
DLV system -- on `Set.univ`. -/
theorem isGenTwoCompDLVSolOn_ex322 {a₁ a₂ b₁ b₂ c₁ c₂ A B ν₀ ν₁ : ℝ}
    (hA : 0 < A) (hB : B ≠ 0) (ha₁ : a₁ - c₁ * ν₀ = A) (hb₁ : b₁ + c₁ * ν₁ = B)
    (hν₀ : ν₀ * (a₂ - c₂ * ν₀) = 0) (hlin : (a₂ - 2 * c₂ * ν₀) * ν₁ - b₂ * ν₀ = A * ν₁)
    (hquad : (b₂ + c₂ * ν₁) * ν₁ = B * ν₁) :
    IsGenTwoCompDLVSolOn (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0)
      (fun t ↦ Real.sin t + (1 / 2) * Real.cos t)
      (fun t ↦ (1 / 2) * a₁ * Real.exp (-4 * t)) (fun t ↦ (1 / 2) * a₂ * Real.exp (-4 * t))
      (fun x t ↦ -(1 / 2) * b₁ * Real.exp (-4 * t) * Real.exp (2 * (x - (1 / 2) * Real.sin t) ^ 2))
      (fun x t ↦ -(1 / 2) * c₁ * Real.exp (-4 * t) * Real.exp (2 * (x - (1 / 2) * Real.sin t) ^ 2))
      (fun x t ↦ -(1 / 2) * b₂ * Real.exp (-4 * t) * Real.exp (2 * (x - (1 / 2) * Real.sin t) ^ 2))
      (fun x t ↦ -(1 / 2) * c₂ * Real.exp (-4 * t) * Real.exp (2 * (x - (1 / 2) * Real.sin t) ^ 2))
      (ex322Psi A B) (ex322Phi A B ν₀ ν₁) Set.univ := by
  have hexp_β (t : ℝ) : ex322Beta t ^ 2 = Real.exp (-4 * t) := by
    rw [ex322Beta_apply, sq, ← Real.exp_add]; exact congrArg Real.exp (by ring)
  have hS (x t : ℝ) : -2 * x ^ 2 + ex322Delta t * x + ex322Kappa t =
      -2 * (x - 1 / 2 * Real.sin t) ^ 2 := by rw [ex322Delta_apply, ex322Kappa_apply]; ring
  have harg (x t : ℝ) : Real.sqrt (A / 24) * (ex322Beta t * x + ex322Epsilon t) -
      5 * A / 12 * ex322Gamma t = Real.sqrt (A / 24) * Real.exp (-2 * t) *
        (x - 1 / 2 * Real.sin t) - 5 * A / 96 * (1 - Real.exp (-4 * t)) := by
    simp only [ex322Beta_apply, ex322Epsilon_apply, ex322Gamma_apply]; ring
  have hcf : ∀ k (x t : ℝ), t ∈ (Set.univ : Set ℝ) → -(1 / 2) * k * Real.exp (-4 * t) *
      Real.exp (2 * (x - 1 / 2 * Real.sin t) ^ 2) = -k * (1 / 2) * ex322Beta t ^ 2 *
        Real.sqrt 1 * Real.exp (-((-2 : ℝ) * x ^ 2 + ex322Delta t * x + ex322Kappa t)) :=
    fun k x t _ ↦ by rw [hexp_β, Real.sqrt_one, show -((-2 : ℝ) * x ^ 2 + ex322Delta t * x +
      ex322Kappa t) = 2 * (x - 1 / 2 * Real.sin t) ^ 2 by linarith [hS x t]]; ring
  let st := similarityTransform (fun _ ↦ 1) (fun _ ↦ -2) ex322Delta ex322Kappa ex322Beta
    ex322Epsilon ex322Gamma
  rw [← show st (twoCompDLVWaveU A B) = ex322Psi A B from by
      ext x t; dsimp only [st]; rw [similarityTransform_apply, twoCompDLVWaveU_apply,
        ex322Psi_apply, Real.sqrt_one, hS, harg]; ring,
    ← show st (twoCompDLVWaveV A B ν₀ ν₁) = ex322Phi A B ν₀ ν₁ from by
      ext x t; dsimp only [st]; rw [similarityTransform_apply, twoCompDLVWaveV_apply,
        twoCompDLVWaveU_apply, ex322Phi_apply, Real.sqrt_one, hS, harg]; ring]
  exact isGenTwoCompDLVSolOn_similarityTransform (isTwoCompDLVSol_twoCompDLVWave hA hB ha₁ hb₁ hν₀
    hlin hquad) (differentiable_uncurry_twoCompDLVWaveU A B)
    (differentiable_uncurry_twoCompDLVWaveV A B ν₀ ν₁) isRiccatiSystemOn_ex322
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ hd0 (by ring)) (fun t _ ↦ by rw [hexp_β]; ring)
    (fun t _ ↦ by rw [hexp_β]; ring) (hcf b₁) (hcf b₂) (hcf c₁) (hcf c₂)

/-- Counterexample showing that the printed Eq. (614) expression `ex322PsiPrinted` fails
-- at `A = 24, B = 1, a₁ = a₂ = 24, b₁ = b₂ = 1, c₁ = c₂ = 0`. -/
theorem not_isGenTwoCompDLVSolOn_ex322_printed :
    ¬ IsGenTwoCompDLVSolOn (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 0)
      (fun t ↦ Real.sin t + (1 / 2) * Real.cos t)
      (fun t ↦ (1 / 2) * (24 : ℝ) * Real.exp (-4 * t))
      (fun t ↦ (1 / 2) * (24 : ℝ) * Real.exp (-4 * t))
      (fun x t ↦ -(1 / 2) * (1 : ℝ) * Real.exp (-4 * t) *
        Real.exp (2 * (x - (1 / 2) * Real.sin t) ^ 2)) (fun _ _ ↦ 0)
      (fun x t ↦ -(1 / 2) * (1 : ℝ) * Real.exp (-4 * t) *
        Real.exp (2 * (x - (1 / 2) * Real.sin t) ^ 2)) (fun _ _ ↦ 0)
      (ex322PsiPrinted 24) (ex322Phi 24 1 0 0) Set.univ := by
  intro hsol; rw [isGenTwoCompDLVSolOn_iff] at hsol
  obtain ⟨ψx, ψxx, _, _, hψx, hψxx, hψt, _, _, _⟩ := hsol 0 0 (Set.mem_univ 0)
  let k : ℝ := Real.sqrt 24 / 24; let ω : ℝ := 5 * 24 / 12
  let u : ℝ → ℝ → ℝ := fun ξ τ ↦ (1 - Real.tanh (k * ξ - ω * τ)) ^ 2
  have hu_diff : Differentiable ℝ (Function.uncurry u) := ((differentiable_const 1).sub
    (Differentiable.comp (fun z ↦ (Real.hasDerivAt_tanh z).differentiableAt)
      ((differentiable_fst.const_mul k).sub (differentiable_snd.const_mul ω)))).pow 2
  obtain ⟨hux, huxx, hut⟩ := hasDerivAt_one_sub_tanh_sq_lin k ω 0 0
  have hsim_eq : similarityTransform (fun _ ↦ 1) (fun _ ↦ -2) ex322Delta ex322Kappa ex322Beta
      ex322Epsilon ex322Gamma u = ex322PsiPrinted 24 := by
    ext x t; simp only [similarityTransform_apply, ex322PsiPrinted_apply, ex322Delta_apply,
      ex322Kappa_apply, ex322Beta_apply, ex322Epsilon_apply, ex322Gamma_apply, u, k, ω,
      Real.sqrt_one, div_one, one_mul]
    rw [show -2 * x ^ 2 + 2 * Real.sin t * x + -(1 / 2) * Real.sin t ^ 2 = -2 * (x - 1 / 2 *
        Real.sin t) ^ 2 by ring, show Real.sqrt 24 / 24 * (Real.exp (-2 * t) * x + -(1 / 2) *
        Real.exp (-2 * t) * Real.sin t) - 5 * 24 / 12 * (1 / 8 - Real.exp (-4 * t) / 8) =
        Real.sqrt 24 / 24 * Real.exp (-2 * t) * (x - 1 / 2 * Real.sin t) - 5 * 24 / 96 *
        (1 - Real.exp (-4 * t)) by ring]
  obtain ⟨ψx', ψxx', hψx', hψxx', hψt'⟩ := hasDerivWithinAt_similarityTransform_riccati
    (a := fun _ ↦ 1 / 2) (b := fun _ ↦ 0) (c := fun _ ↦ 2) (d := fun _ ↦ 2) (f := fun _ ↦ 0)
    (g := fun t ↦ Real.sin t + (1 / 2) * Real.cos t) (x := 0) (t := 0) isRiccatiSystemOn_ex322
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ hd0 (by ring)) hu_diff (Set.mem_univ 0)
    (by simpa [u] using hux) (by simpa [u] using huxx) (by simpa [u] using hut)
  rw [hsim_eq] at hψx' hψxx' hψt'
  have ht_eq := (hψt.derivWithin uniqueDiffWithinAt_univ).symm.trans
    (hψt'.derivWithin uniqueDiffWithinAt_univ)
  rw [hψx.unique hψx', hψxx.unique hψxx', show ex322PsiPrinted 24 0 0 = 1 by simp,
    ex322Beta_apply, ex322Kappa_apply] at ht_eq
  have hk2 : k ^ 2 = 1 / 24 := by dsimp [k]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [Real.sin_zero, Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub,
    sub_zero, Real.exp_zero, Real.sqrt_one, div_one, mul_one, one_mul, one_pow] at ht_eq
  rw [hk2] at ht_eq; norm_num [ω] at ht_eq; linarith

/-! ### 6. Example 3.2.3: Three-component DLV with exponential growth -/

/-- Characteristic factor `μ(t) = μ₀ exp(2 t - 2 / cosh t)` for Example 3.2.3. -/
def ex323Mu (μ₀ t : ℝ) : ℝ := μ₀ * Real.exp (2 * t - 2 / Real.cosh t)
@[simp] theorem ex323Mu_apply (μ₀ t : ℝ) :
    ex323Mu μ₀ t = μ₀ * Real.exp (2 * t - 2 / Real.cosh t) := by rfl
/-- Repaired first solution component `ψ(x, t)` for Example 3.2.3 with `+ 1 / Real.cosh t`. -/
def ex323Psi (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) : ℝ := (2 + θ - a₁ / 4) * (Real.sqrt μ₀)⁻¹ *
  Real.exp (-t + 1 / Real.cosh t + κ₀) * (1 - Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀))) ^ 2
@[simp] theorem ex323Psi_apply (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) : ex323Psi a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t =
    (2 + θ - a₁ / 4) * (Real.sqrt μ₀)⁻¹ * Real.exp (-t + 1 / Real.cosh t + κ₀) *
      (1 - Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀))) ^ 2 := by rfl
/-- Repaired second solution component `φ(x, t)` for Example 3.2.3 with `+ 1 / Real.cosh t`. -/
def ex323Phi (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) : ℝ := (a₁ / 4) * (Real.sqrt μ₀)⁻¹ *
  Real.exp (-t + 1 / Real.cosh t + κ₀) * (1 + Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀))) ^ 2
@[simp] theorem ex323Phi_apply (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) : ex323Phi a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t =
    (a₁ / 4) * (Real.sqrt μ₀)⁻¹ * Real.exp (-t + 1 / Real.cosh t + κ₀) *
      (1 + Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀))) ^ 2 := by rfl
/-- Repaired third solution component `ϕ(x, t)` for Example 3.2.3 with `+ 1 / Real.cosh t`. -/
def ex323Chi (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) : ℝ := (a₁ - θ - 2) * (Real.sqrt μ₀)⁻¹ *
  Real.exp (-t + 1 / Real.cosh t + κ₀) * (1 - Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀)))
@[simp] theorem ex323Chi_apply (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) : ex323Chi a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t =
    (a₁ - θ - 2) * (Real.sqrt μ₀)⁻¹ * Real.exp (-t + 1 / Real.cosh t + κ₀) *
      (1 - Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀))) := by rfl
/-- Literal printed first component for Example 3.2.3 with `- 1 / Real.cosh t`. -/
def ex323PsiPrinted (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) : ℝ := (2 + θ - a₁ / 4) * (Real.sqrt μ₀)⁻¹ *
  Real.exp (-t - 1 / Real.cosh t + κ₀) * (1 - Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀))) ^ 2
@[simp] theorem ex323PsiPrinted_apply (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) :
    ex323PsiPrinted a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t = (2 + θ - a₁ / 4) * (Real.sqrt μ₀)⁻¹ *
      Real.exp (-t - 1 / Real.cosh t + κ₀) * (1 - Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀))) ^ 2 :=
  by rfl
/-- Literal printed second component for Example 3.2.3 with `- 1 / Real.cosh t`. -/
def ex323PhiPrinted (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) : ℝ := (a₁ / 4) * (Real.sqrt μ₀)⁻¹ *
  Real.exp (-t - 1 / Real.cosh t + κ₀) * (1 + Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀))) ^ 2
@[simp] theorem ex323PhiPrinted_apply (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) :
    ex323PhiPrinted a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t = (a₁ / 4) * (Real.sqrt μ₀)⁻¹ *
      Real.exp (-t - 1 / Real.cosh t + κ₀) * (1 + Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀))) ^ 2 :=
  by rfl
/-- Literal printed third component for Example 3.2.3 with `- 1 / Real.cosh t`. -/
def ex323ChiPrinted (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) : ℝ := (a₁ - θ - 2) * (Real.sqrt μ₀)⁻¹ *
  Real.exp (-t - 1 / Real.cosh t + κ₀) * (1 - Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀)))
@[simp] theorem ex323ChiPrinted_apply (a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t : ℝ) :
    ex323ChiPrinted a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ x t = (a₁ - θ - 2) * (Real.sqrt μ₀)⁻¹ *
      Real.exp (-t - 1 / Real.cosh t + κ₀) * (1 - Real.tanh (β₀ * x + ε₀ - θ * (t + γ₀))) :=
  by rfl

/-- Verification that `(0, β₀, t + γ₀, 0, ε₀, κ₀)` solves `IsRiccatiSystemOn` on `Set.univ` for
Example 3.2.3 whenever `β₀ ≠ 0`. -/
theorem isRiccatiSystemOn_ex323 {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (γ₀ ε₀ κ₀ : ℝ) :
    IsRiccatiSystemOn (fun _ ↦ 1 / β₀ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ β₀) (fun t ↦ t + γ₀) (fun _ ↦ 0) (fun _ ↦ ε₀) (fun _ ↦ κ₀)
      Set.univ := by
  rw [isRiccatiSystemOn_iff]; intro t _
  exact ⟨hd0 (by ring), hd0 (by ring),
    ((hasDerivAt_id' t).add_const γ₀).hasDerivWithinAt.congr_deriv (by field_simp [hβ₀]),
    hd0 (by ring), hd0 (by ring), hd0 (by ring)⟩

/-- Verification that `(ex323Psi, ex323Phi, ex323Chi)` solves the generalized three-component DLV
system -- on `Set.univ`. -/
theorem isGenThreeCompDLVSolOn_ex323 {a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ : ℝ}
    (hβ₀ : β₀ ≠ 0) (hμ₀ : 0 < μ₀) (ha₁ : a₁ ≠ 0) (hd1 : 8 - a₁ + 4 * θ ≠ 0)
    (hd2 : 2 + θ - a₁ ≠ 0) :
    let coef : ℝ → ℝ → ℝ := fun _ t ↦ Real.sqrt μ₀ * Real.exp (t - 1 / Real.cosh t - κ₀)
    IsGenThreeCompDLVSolOn (fun _ ↦ 1 / β₀ ^ 2) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t ↦ -1 - (Real.cosh t)⁻¹ * Real.tanh t) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ a₁)
      (fun _ ↦ a₁) (fun _ ↦ a₁) (fun x t ↦ -1 * coef x t)
      (fun x t ↦ -(-((4 * θ - a₁ - 16) / a₁)) * coef x t)
      (fun x t ↦ -(-((a₁ - 4 - 2 * θ) / (2 + θ - a₁))) * coef x t)
      (fun x t ↦ -(-((a₁ - 24) / (8 - a₁ + 4 * θ))) * coef x t) (fun x t ↦ -1 * coef x t)
      (fun x t ↦ -(-((a₁ - 4 + 2 * θ) / (2 + θ - a₁))) * coef x t)
      (fun x t ↦ -(-((a₁ - 4 - 2 * θ) / (8 - a₁ + 4 * θ))) * coef x t)
      (fun x t ↦ -(-((2 * θ - a₁ - 4) / a₁)) * coef x t) (fun x t ↦ -1 * coef x t)
      (ex323Psi a₁ θ β₀ γ₀ ε₀ κ₀ μ₀) (ex323Phi a₁ θ β₀ γ₀ ε₀ κ₀ μ₀)
      (ex323Chi a₁ θ β₀ γ₀ ε₀ κ₀ μ₀) Set.univ := by
  intro coef
  have hμ_deriv : ∀ t ∈ (Set.univ : Set ℝ), HasDerivWithinAt (ex323Mu μ₀) (-2 * ex323Mu μ₀ t *
      (2 * (1 / β₀ ^ 2) * 0 + (-1 - (Real.cosh t)⁻¹ * Real.tanh t))) Set.univ t := fun t _ ↦
    hasDerivWithinAt_of_eq (((((hasDerivAt_id t).const_mul 2).sub ((Real.hasDerivAt_inv_cosh
      t).const_mul 2)).exp.const_mul μ₀).hasDerivWithinAt.congr_deriv (by
        dsimp only [Pi.sub_apply, id_eq]; rw [ex323Mu_apply, div_eq_mul_inv]; ring))
      (ex323Mu_apply μ₀)
  have hsqrt (t : ℝ) : Real.sqrt (ex323Mu μ₀ t) =
      Real.sqrt μ₀ * Real.exp (t - 1 / Real.cosh t) := by
    rw [ex323Mu_apply, show 2 * t - 2 / Real.cosh t = 2 * (t - 1 / Real.cosh t) by ring,
      sqrt_mul_exp_two hμ₀.le]
  have hcf : ∀ k (x t : ℝ), t ∈ (Set.univ : Set ℝ) → -k * coef x t = -k * (1 / β₀ ^ 2) *
      β₀ ^ 2 * Real.sqrt (ex323Mu μ₀ t) * Real.exp (-(0 * x ^ 2 + 0 * x + κ₀)) :=
    fun k x t _ ↦ by dsimp only [coef]; rw [hsqrt, show -(0 * x ^ 2 + 0 * x + κ₀) = -κ₀ by ring,
      show Real.exp (t - 1 / Real.cosh t - κ₀) = Real.exp (t - 1 / Real.cosh t) * Real.exp (-κ₀)
        by rw [← Real.exp_add]; exact congrArg Real.exp (by ring)]; field_simp [hβ₀]
  have hpref (x t : ℝ) : 1 / Real.sqrt (ex323Mu μ₀ t) * Real.exp ((0 : ℝ) * x ^ 2 + 0 * x + κ₀) =
      (Real.sqrt μ₀)⁻¹ * Real.exp (-t + 1 / Real.cosh t + κ₀) := by
    rw [hsqrt, show (0 : ℝ) * x ^ 2 + 0 * x + κ₀ = κ₀ by ring, one_div, mul_inv,
      ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    exact congrArg ((Real.sqrt μ₀)⁻¹ * ·) (congrArg Real.exp (by ring))
  let st := similarityTransform (ex323Mu μ₀) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ κ₀)
    (fun _ ↦ β₀) (fun _ ↦ ε₀) (fun t ↦ t + γ₀)
  rw [← show st (threeCompDLVWaveU a₁ θ) = ex323Psi a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ from by
        ext x t; dsimp only [st]; rw [similarityTransform_apply, threeCompDLVWaveU_apply,
          ex323Psi_apply, ← mul_assoc, hpref]; ring,
    ← show st (threeCompDLVWaveV a₁ θ) = ex323Phi a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ from by
        ext x t; dsimp only [st]; rw [similarityTransform_apply, threeCompDLVWaveV_apply,
          ex323Phi_apply, ← mul_assoc, hpref]; ring,
    ← show st (threeCompDLVWaveW a₁ θ) = ex323Chi a₁ θ β₀ γ₀ ε₀ κ₀ μ₀ from by
        ext x t; dsimp only [st]; rw [similarityTransform_apply, threeCompDLVWaveW_apply,
          ex323Chi_apply, ← mul_assoc, hpref]; ring]
  exact isGenThreeCompDLVSolOn_similarityTransform (isThreeCompDLVSol_threeCompDLVWave ha₁ hd1 hd2)
    (differentiable_uncurry_threeCompDLVWaveU a₁ θ) (differentiable_uncurry_threeCompDLVWaveV a₁ θ)
    (differentiable_uncurry_threeCompDLVWaveW a₁ θ) (isRiccatiSystemOn_ex323 hβ₀ γ₀ ε₀ κ₀)
    (fun t _ ↦ mul_pos hμ₀ (Real.exp_pos _)) hμ_deriv (fun _ _ ↦ by field_simp [hβ₀])
    (fun _ _ ↦ by field_simp [hβ₀]) (fun _ _ ↦ by field_simp [hβ₀])
    (hcf 1) (hcf _) (hcf _) (hcf _) (hcf 1) (hcf _) (hcf _) (hcf _) (hcf 1)

/-- Counterexample showing that the printed sign `exp(-t - 1 / cosh t + κ₀)` in Example 3.2.3
fails -- at `a₁ = 4, θ = 0, β₀ = 1, γ₀ = 0, ε₀ = 0, κ₀ = 0,
μ₀ = 1`. -/
theorem not_isGenThreeCompDLVSolOn_ex323_printed :
    let coef : ℝ → ℝ → ℝ := fun _ t ↦ Real.exp (t - 1 / Real.cosh t)
    ¬ IsGenThreeCompDLVSolOn (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t ↦ -1 - (Real.cosh t)⁻¹ * Real.tanh t) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 4) (fun _ ↦ 4) (fun _ ↦ 4)
      (fun x t ↦ -coef x t) (fun x t ↦ -5 * coef x t) (fun _ _ ↦ 0)
      (fun x t ↦ -(5 : ℝ) * coef x t) (fun x t ↦ -coef x t) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun x t ↦ -2 * coef x t) (fun x t ↦ -coef x t)
      (ex323PsiPrinted 4 0 1 0 0 0 1) (ex323PhiPrinted 4 0 1 0 0 0 1)
      (ex323ChiPrinted 4 0 1 0 0 0 1) Set.univ := by
  intro coef hsol; rw [isGenThreeCompDLVSolOn_iff] at hsol
  obtain ⟨_, ψxx, _, _, _, _, _, hψxx, hψt, _⟩ := hsol 0 0 (Set.mem_univ 0)
  have hψxx_act : HasDerivAt (fun y ↦ deriv (fun z ↦ ex323PsiPrinted 4 0 1 0 0 0 1 z 0) y)
      (Real.exp (-1) * 2) 0 := by
    rw [show (fun y ↦ deriv (fun z ↦ ex323PsiPrinted 4 0 1 0 0 0 1 z 0) y) = fun y ↦ Real.exp (-1) *
        deriv (fun z ↦ (1 - Real.tanh (1 * z - 0 * 0)) ^ 2) y from funext fun y ↦ by
      have h := (hasDerivAt_one_sub_tanh_sq_lin 1 0 y 0).1
      rw [show (fun z ↦ ex323PsiPrinted 4 0 1 0 0 0 1 z 0) = fun z ↦ Real.exp (-1) *
        (1 - Real.tanh (1 * z - 0 * 0)) ^ 2 from funext fun z ↦ by simp; norm_num, h.deriv,
        (h.const_mul (Real.exp (-1))).deriv]]
    exact ((hasDerivAt_one_sub_tanh_sq_lin 1 0 0 0).2.1.congr_deriv
      (by norm_num [Real.tanh_zero])).const_mul (Real.exp (-1))
  have hψt_act : HasDerivWithinAt (fun s ↦ ex323PsiPrinted 4 0 1 0 0 0 1 0 s)
      (-Real.exp (-1)) Set.univ 0 := by
    have hinv : HasDerivAt (fun s ↦ 1 / Real.cosh s) 0 0 := by
      simpa [one_div, Real.tanh_zero] using Real.hasDerivAt_inv_cosh 0
    exact hasDerivWithinAt_of_eq ((((hasDerivAt_id' 0).neg.sub hinv).exp).hasDerivWithinAt
      |>.congr_deriv (by simp)) (fun s ↦ by simp; norm_num)
  have ht_eq := (hψt.derivWithin uniqueDiffWithinAt_univ).symm.trans
    (hψt_act.derivWithin uniqueDiffWithinAt_univ)
  rw [hψxx.unique hψxx_act] at ht_eq
  simp only [ex323PsiPrinted_apply, ex323PhiPrinted_apply, ex323ChiPrinted_apply, coef,
    Real.cosh_zero, Real.tanh_zero, Real.sqrt_one, mul_zero, zero_mul, add_zero, sub_zero, zero_sub,
    neg_zero, div_one, inv_one, one_mul, mul_one, one_pow] at ht_eq; norm_num at ht_eq
  nlinarith [Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end Papers.arxiv_2406_17690
