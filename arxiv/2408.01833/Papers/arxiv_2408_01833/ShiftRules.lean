module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Motta, Kevin J. Sung, James Shee,
   "Quantum algorithms for the variational optimization of correlated electronic states with
   stochastic reconfiguration and the linear method", arXiv:2408.01833,
   https://arxiv.org/abs/2408.01833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_01833.VariationalOpt

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_01833.PauliChannels

/-!
# Four-Point Parameter-Shift Rules, Circuit Slices, Overlap Hessian, and Chain Rule

This module formalizes Section IV.A (`main.tex`, lines 354–382,
Eq. `eq:partial_der`), the shift-rule overlap Hessian in Section IV.B (`main.tex:401–425`,
`main.tex:437–443`), and the parameter-to-angle Jacobian transformation in Section IV.D
(`main.tex:545–572`) of Motta, Sung, and Shee (`arXiv:2408.01833`).

## Main definitions

* `Papers.arxiv_2408_01833.TrigPoly2`: degree-2 trigonometric polynomials
  `E(α) = c00 + c10 cos α + c01 sin α + c20 cos² α + c02 sin² α + c11 cos α sin α`.
* `Papers.arxiv_2408_01833.shiftWeight`, `Papers.arxiv_2408_01833.shiftDelta`: the 4-point
  shift-rule weights `y = (1, -1, (√2 - 2)/√8, -(√2 - 2)/√8)` and shifts `(±π/4, ±π/2)`
  (Eq. `eq:partial_der`).
* `Papers.arxiv_2408_01833.circuitRange`, `Papers.arxiv_2408_01833.gateFamily`,
  `Papers.arxiv_2408_01833.circuitState`, `Papers.arxiv_2408_01833.circuitDerivState`:
  ordered unitary circuit slices `U_a^{b-1}`, states `|Ψ(α)⟩`, and exact derivatives
  `|Ψ^g⟩ = U_{g+1}^{N_g-1} i B_g |Φ_g⟩` (`main.tex:237–238, 441–442`).
* `Papers.arxiv_2408_01833.overlapDist`: fidelity-defect function
  `D(δ) = 1 - |⟨Ψ(α) | Ψ(α + δ)⟩|²` (`main.tex:407`).

## Main results

* `Papers.arxiv_2408_01833.sum_abs_shiftWeight`: `‖y‖₁ = 1 + √2`.
* `Papers.arxiv_2408_01833.hasDerivAt_trigPoly2_eq_shiftRule`: exact 4-point first-derivative
  shift rule (Eq. `eq:partial_der`, `main.tex:374`).
* `Papers.arxiv_2408_01833.second_deriv_trigPoly2_eq_shiftRule`,
  `Papers.arxiv_2408_01833.bivariate_mixed_second_deriv_eq_shiftRule`: exact 16-point
  second-derivative and mixed-partial shift rules (`main.tex:381, 415`).
* `Papers.arxiv_2408_01833.expval_trigGate_is_trigPoly2`: expectation values of any gate of
  the form `u₀₀ + cos α • u₁₀ + sin α • u₀₁` are `TrigPoly2` (`main.tex:360–369`).
* `Papers.arxiv_2408_01833.hasDerivAt_circuitState`: exact derivative state formula
  `∂_{α_g} |Ψ(α)⟩ = U_{g+1}^{N_g-1} i B_g |Φ_g⟩` (`main.tex:441–442`).
* `Papers.arxiv_2408_01833.overlapMatrix_eq_half_hessian_overlapDist`:
  `𝒮_{gh} = (1/2) ∂²D / (∂δ_g ∂δ_h)(0)` (`main.tex:405`), plus repaired `D(δ) = 1 - |⟨Φ₀|U†U'|Φ₀⟩|²`
  and counterexample `source_overlap_D_missing_one_sub_counterexample` to literal `main.tex:413`.
* `Papers.arxiv_2408_01833.energy_gradient_chain_rule`,
  `Papers.arxiv_2408_01833.overlap_jacobian_congruence`,
  `Papers.arxiv_2408_01833.hamiltonian_jacobian_congruence`: Section IV.D Jacobian formulas
  (`main.tex:552–572`).
-/

public section

namespace Papers.arxiv_2408_01833

open Complex Matrix Finset
open scoped Matrix.Norms.L2Operator

section TrigShiftRule

/-- A real degree-2 trigonometric polynomial
`c00 + c10 cos α + c01 sin α + c20 cos² α + c02 sin² α + c11 cos α sin α`
(`main.tex:364–367`). -/
@[ext]
structure TrigPoly2 where
  /-- Constant coefficient `E₀₀`. -/
  c00 : ℝ
  /-- `cos α` coefficient `E₁₀`. -/
  c10 : ℝ
  /-- `sin α` coefficient `E₀₁`. -/
  c01 : ℝ
  /-- `cos² α` coefficient `E₂₀`. -/
  c20 : ℝ
  /-- `sin² α` coefficient `E₀₂`. -/
  c02 : ℝ
  /-- `cos α sin α` coefficient `E₁₁`. -/
  c11 : ℝ

/-- Evaluate a `TrigPoly2` at angle `α : ℝ`. -/
noncomputable def TrigPoly2.eval (p : TrigPoly2) (α : ℝ) : ℝ :=
  p.c00 + p.c10 * Real.cos α + p.c01 * Real.sin α +
    p.c20 * (Real.cos α) ^ 2 + p.c02 * (Real.sin α) ^ 2 +
    p.c11 * Real.cos α * Real.sin α

/-- Formal derivative of a `TrigPoly2`, which is again a `TrigPoly2`. -/
def TrigPoly2.derivPoly (p : TrigPoly2) : TrigPoly2 where
  c00 := 0
  c10 := p.c01
  c01 := -p.c10
  c20 := p.c11
  c02 := -p.c11
  c11 := 2 * (p.c02 - p.c20)

/-- Exact derivative of `p.eval` equals `p.derivPoly.eval`. -/
theorem TrigPoly2.hasDerivAt_eval (p : TrigPoly2) (α : ℝ) :
    HasDerivAt p.eval (p.derivPoly.eval α) α := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ p.c00) 0 α := hasDerivAt_const α p.c00
  have h2 : HasDerivAt (fun t ↦ p.c10 * Real.cos t) (p.c10 * (-Real.sin α)) α :=
    (Real.hasDerivAt_cos α).const_mul p.c10
  have h3 : HasDerivAt (fun t ↦ p.c01 * Real.sin t) (p.c01 * Real.cos α) α :=
    (Real.hasDerivAt_sin α).const_mul p.c01
  have h4 : HasDerivAt (fun t ↦ p.c20 * (Real.cos t) ^ 2)
      (p.c20 * (2 * (Real.cos α) ^ (2 - 1) * (-Real.sin α))) α :=
    ((Real.hasDerivAt_cos α).pow 2).const_mul p.c20
  have h5 : HasDerivAt (fun t ↦ p.c02 * (Real.sin t) ^ 2)
      (p.c02 * (2 * (Real.sin α) ^ (2 - 1) * Real.cos α)) α :=
    ((Real.hasDerivAt_sin α).pow 2).const_mul p.c02
  have h6 : HasDerivAt (fun t ↦ p.c11 * Real.cos t * Real.sin t)
      (p.c11 * (-Real.sin α) * Real.sin α + p.c11 * Real.cos α * Real.cos α) α :=
    ((Real.hasDerivAt_cos α).const_mul p.c11).mul (Real.hasDerivAt_sin α)
  have hsum := ((((h1.add h2).add h3).add h4).add h5).add h6
  have hval :
      0 + p.c10 * -Real.sin α + p.c01 * Real.cos α +
        p.c20 * (2 * Real.cos α ^ (2 - 1) * -Real.sin α) +
        p.c02 * (2 * Real.sin α ^ (2 - 1) * Real.cos α) +
        (p.c11 * -Real.sin α * Real.sin α + p.c11 * Real.cos α * Real.cos α) =
      p.derivPoly.eval α := by
    simp only [TrigPoly2.derivPoly, TrigPoly2.eval, Nat.add_one_sub_one, pow_one]
    ring
  rw [hval] at hsum
  exact hsum

/-- Four-point shift-rule weights `y = (1, -1, (√2 - 2)/√8, -(√2 - 2)/√8)`
(Eq. `eq:partial_der`, `main.tex:376`). -/
noncomputable def shiftWeight : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => (Real.sqrt 2 - 2) / Real.sqrt 8
  | ⟨3, _⟩ => -((Real.sqrt 2 - 2) / Real.sqrt 8)

/-- Four-point shift-rule offsets `Δ = (π/4, -π/4, π/2, -π/2)`
(Eq. `eq:partial_der`, `main.tex:378`). -/
noncomputable def shiftDelta : Fin 4 → ℝ
  | ⟨0, _⟩ => Real.pi / 4
  | ⟨1, _⟩ => -(Real.pi / 4)
  | ⟨2, _⟩ => Real.pi / 2
  | ⟨3, _⟩ => -(Real.pi / 2)

@[simp] theorem shiftWeight_zero : shiftWeight 0 = 1 := by rfl
@[simp] theorem shiftWeight_one : shiftWeight 1 = -1 := by rfl
@[simp] theorem shiftWeight_two : shiftWeight 2 = (Real.sqrt 2 - 2) / Real.sqrt 8 := by rfl
@[simp] theorem shiftWeight_three : shiftWeight 3 = -((Real.sqrt 2 - 2) / Real.sqrt 8) := by rfl

@[simp] theorem shiftDelta_zero : shiftDelta 0 = Real.pi / 4 := by rfl
@[simp] theorem shiftDelta_one : shiftDelta 1 = -(Real.pi / 4) := by rfl
@[simp] theorem shiftDelta_two : shiftDelta 2 = Real.pi / 2 := by rfl
@[simp] theorem shiftDelta_three : shiftDelta 3 = -(Real.pi / 2) := by rfl

private lemma sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
  rw [h8, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]

/-- The `ℓ₁` norm of the 4-point shift-rule weights is `‖y‖₁ = 1 + √2`. -/
theorem sum_abs_shiftWeight : ∑ ℓ : Fin 4, |shiftWeight ℓ| = 1 + Real.sqrt 2 := by
  rw [Fin.sum_univ_four]
  simp only [shiftWeight_zero, shiftWeight_one, shiftWeight_two, shiftWeight_three,
    abs_one, abs_neg]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  have hneg : (Real.sqrt 2 - 2) / Real.sqrt 8 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg 8)
  rw [abs_of_nonpos hneg, sqrt_eight_eq]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  nlinarith [hsq]

/-- Four-point parameter-shift identity (Eq. `eq:partial_der`, `main.tex:374–379`):
for every degree-2 trigonometric polynomial `p` and angle `α`,
`p'(α) = ∑_{ℓ=0}^3 y_ℓ p(α + Δ_ℓ)`. -/
theorem trigPoly2_shiftRule_eq_derivPoly (p : TrigPoly2) (α : ℝ) :
    ∑ ℓ : Fin 4, shiftWeight ℓ * p.eval (α + shiftDelta ℓ) = p.derivPoly.eval α := by
  rcases p with ⟨c00, c10, c01, c20, c02, c11⟩
  rw [Fin.sum_univ_four]
  simp only [shiftWeight_zero, shiftWeight_one, shiftWeight_two, shiftWeight_three,
    shiftDelta_zero, shiftDelta_one, shiftDelta_two, shiftDelta_three,
    TrigPoly2.eval, TrigPoly2.derivPoly, sqrt_eight_eq]
  have hcos_p4 : Real.cos (α + Real.pi / 4) =
      (Real.cos α - Real.sin α) * (Real.sqrt 2 / 2) := by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsin_p4 : Real.sin (α + Real.pi / 4) =
      (Real.sin α + Real.cos α) * (Real.sqrt 2 / 2) := by
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hcos_m4 : Real.cos (α + -(Real.pi / 4)) =
      (Real.cos α + Real.sin α) * (Real.sqrt 2 / 2) := by
    rw [Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsin_m4 : Real.sin (α + -(Real.pi / 4)) =
      (Real.sin α - Real.cos α) * (Real.sqrt 2 / 2) := by
    rw [Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hcos_p2 : Real.cos (α + Real.pi / 2) = -Real.sin α := Real.cos_add_pi_div_two α
  have hsin_p2 : Real.sin (α + Real.pi / 2) = Real.cos α := Real.sin_add_pi_div_two α
  have hcos_m2 : Real.cos (α + -(Real.pi / 2)) = Real.sin α := by
    rw [← sub_eq_add_neg]; exact Real.cos_sub_pi_div_two α
  have hsin_m2 : Real.sin (α + -(Real.pi / 2)) = -Real.cos α := by
    rw [← sub_eq_add_neg]; exact Real.sin_sub_pi_div_two α
  rw [hcos_p4, hsin_p4, hcos_m4, hsin_m4, hcos_p2, hsin_p2, hcos_m2, hsin_m2]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
  have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq]
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  ring_nf
  simp only [hsq, hsq3]
  ring

/-- Exact `HasDerivAt` version of the 4-point parameter-shift rule (Eq. `eq:partial_der`,
`main.tex:374`). -/
theorem hasDerivAt_trigPoly2_eq_shiftRule (p : TrigPoly2) (α : ℝ) :
    HasDerivAt p.eval (∑ ℓ : Fin 4, shiftWeight ℓ * p.eval (α + shiftDelta ℓ)) α := by
  rw [trigPoly2_shiftRule_eq_derivPoly]
  exact p.hasDerivAt_eval α

/-- Exact 16-point second-derivative shift rule (`main.tex:381`):
`∂²E/∂α²(α) = ∑_{ℓ,m=0}^3 y_ℓ y_m E(α + Δ_ℓ + Δ_m)`. -/
theorem second_deriv_trigPoly2_eq_shiftRule (p : TrigPoly2) (α : ℝ) :
    HasDerivAt (fun t ↦ deriv p.eval t)
      (∑ ℓ : Fin 4, ∑ m : Fin 4,
        shiftWeight ℓ * shiftWeight m * p.eval (α + shiftDelta ℓ + shiftDelta m)) α := by
  have hfun : (fun t ↦ deriv p.eval t) = p.derivPoly.eval := by
    ext t; exact (p.hasDerivAt_eval t).deriv
  rw [hfun]
  have h2 := hasDerivAt_trigPoly2_eq_shiftRule p.derivPoly α
  have heq :
      ∑ ℓ : Fin 4, shiftWeight ℓ * p.derivPoly.eval (α + shiftDelta ℓ) =
      ∑ ℓ : Fin 4, ∑ m : Fin 4,
        shiftWeight ℓ * shiftWeight m * p.eval (α + shiftDelta ℓ + shiftDelta m) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← trigPoly2_shiftRule_eq_derivPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rwa [heq] at h2

/-- Exact 16-point mixed-partial shift rule (`main.tex:415`): for any bivariate function `F(x, y)`
whose coordinate slices are degree-2 trigonometric polynomials,
`∂_x (∂_y F)(x₀, y₀) = ∑_{ℓ,m} y_ℓ y_m F(x₀ + Δ_ℓ, y₀ + Δ_m)`. -/
theorem bivariate_mixed_second_deriv_eq_shiftRule {F : ℝ → ℝ → ℝ}
    (hx : ∀ y, ∃ p : TrigPoly2, ∀ x, F x y = p.eval x)
    (hy : ∀ x, ∃ q : TrigPoly2, ∀ y, F x y = q.eval y) (x₀ y₀ : ℝ) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ F x y) y₀)
      (∑ ℓ : Fin 4, ∑ m : Fin 4,
        shiftWeight ℓ * shiftWeight m * F (x₀ + shiftDelta ℓ) (y₀ + shiftDelta m)) x₀ := by
  have hslice : ∀ x : ℝ, deriv (fun y ↦ F x y) y₀ =
      ∑ m : Fin 4, shiftWeight m * F x (y₀ + shiftDelta m) := fun x ↦ by
    obtain ⟨q, hq⟩ := hy x
    have hfun : (fun y ↦ F x y) = q.eval := funext hq
    rw [hfun, (hasDerivAt_trigPoly2_eq_shiftRule q y₀).deriv]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [hq]
  have hfun : (fun x ↦ deriv (fun y ↦ F x y) y₀) =
      fun x ↦ ∑ m : Fin 4, shiftWeight m * F x (y₀ + shiftDelta m) := funext hslice
  rw [hfun]
  have hterm : ∀ m : Fin 4,
      HasDerivAt (fun x ↦ shiftWeight m * F x (y₀ + shiftDelta m))
        (shiftWeight m * ∑ ℓ : Fin 4,
          shiftWeight ℓ * F (x₀ + shiftDelta ℓ) (y₀ + shiftDelta m)) x₀ := fun m ↦ by
    obtain ⟨p, hp⟩ := hx (y₀ + shiftDelta m)
    have hf : (fun x ↦ shiftWeight m * F x (y₀ + shiftDelta m)) =
        fun x ↦ shiftWeight m * p.eval x := by ext x; rw [hp]
    rw [hf]
    have hd := (hasDerivAt_trigPoly2_eq_shiftRule p x₀).const_mul (shiftWeight m)
    have hrew : ∑ ℓ : Fin 4, shiftWeight ℓ * p.eval (x₀ + shiftDelta ℓ) =
        ∑ ℓ : Fin 4, shiftWeight ℓ * F (x₀ + shiftDelta ℓ) (y₀ + shiftDelta m) :=
      Finset.sum_congr rfl fun ℓ _ ↦ by rw [hp]
    rwa [hrew] at hd
  have hsum : HasDerivAt (fun x ↦ ∑ m ∈ (Finset.univ : Finset (Fin 4)),
        shiftWeight m * F x (y₀ + shiftDelta m))
      (∑ m ∈ (Finset.univ : Finset (Fin 4)),
        shiftWeight m * ∑ ℓ : Fin 4,
          shiftWeight ℓ * F (x₀ + shiftDelta ℓ) (y₀ + shiftDelta m)) x₀ :=
    HasDerivAt.fun_sum fun m _ ↦ hterm m
  have hcomm' :
      ∑ m : Fin 4, shiftWeight m * ∑ ℓ : Fin 4,
          shiftWeight ℓ * F (x₀ + shiftDelta ℓ) (y₀ + shiftDelta m) =
      ∑ ℓ : Fin 4, ∑ m : Fin 4,
        shiftWeight ℓ * shiftWeight m * F (x₀ + shiftDelta ℓ) (y₀ + shiftDelta m) := by
    calc ∑ m : Fin 4, shiftWeight m * ∑ ℓ : Fin 4,
            shiftWeight ℓ * F (x₀ + shiftDelta ℓ) (y₀ + shiftDelta m)
        = ∑ m : Fin 4, ∑ ℓ : Fin 4,
            shiftWeight ℓ * shiftWeight m * F (x₀ + shiftDelta ℓ) (y₀ + shiftDelta m) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ = ∑ ℓ : Fin 4, ∑ m : Fin 4,
            shiftWeight ℓ * shiftWeight m * F (x₀ + shiftDelta ℓ) (y₀ + shiftDelta m) :=
          Finset.sum_comm
  rwa [hcomm'] at hsum

/-- Expectation value of any operator through a trig-linear parameterized gate
`U(α) = u₀₀ + cos α • u₁₀ + sin α • u₀₁` is a `TrigPoly2` (`main.tex:357–370`). -/
theorem expval_trigGate_is_trigPoly2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H V u00 u10 u01 : Matrix ι ι ℂ) (φ : EuclideanSpace ℂ ι)
    (U : ℝ → Matrix ι ι ℂ)
    (hU : ∀ α : ℝ, U α = u00 + (Complex.cos α) • u10 + (Complex.sin α) • u01) :
    ∃ p : TrigPoly2, ∀ α : ℝ, energyExpect H ((V * U α).toEuclideanLin φ) = p.eval α := by
  let v00 : EuclideanSpace ℂ ι := (V * u00).toEuclideanLin φ
  let v10 : EuclideanSpace ℂ ι := (V * u10).toEuclideanLin φ
  let v01 : EuclideanSpace ℂ ι := (V * u01).toEuclideanLin φ
  let ip := fun a b : EuclideanSpace ℂ ι ↦ (inner ℂ a (H.toEuclideanLin b)).re
  refine ⟨⟨ip v00 v00, ip v00 v10 + ip v10 v00, ip v00 v01 + ip v01 v00,
      ip v10 v10, ip v01 v01, ip v10 v01 + ip v01 v10⟩, fun α ↦ ?_⟩
  have hvec : (V * U α).toEuclideanLin φ =
      v00 + (Real.cos α : ℂ) • v10 + (Real.sin α : ℂ) • v01 := by
    rw [hU α, mul_add, mul_add, mul_smul_comm, mul_smul_comm, map_add, map_add, map_smul, map_smul]
    simp [v00, v10, v01, Complex.ofReal_cos, Complex.ofReal_sin]
  have hHvec : H.toEuclideanLin ((V * U α).toEuclideanLin φ) =
      H.toEuclideanLin v00 + (Real.cos α : ℂ) • H.toEuclideanLin v10 +
        (Real.sin α : ℂ) • H.toEuclideanLin v01 := by
    rw [hvec, map_add, map_add, map_smul, map_smul]
  rw [energyExpect_eq, hHvec, hvec]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul, TrigPoly2.eval, ip]
  ring

end TrigShiftRule

section CircuitSlices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordered product of gates `U_{b-1} * ⋯ * U_a` on the half-open index range `[a, b)`
(empty product `= 1` when `b ≤ a`). This matches the paper's `U_a^{b-1}` (`main.tex:237`) while
handling empty slices cleanly when `g = h`. -/
def circuitRange {G : ℕ} (U : Fin G → Matrix ι ι ℂ) (a b : ℕ) : Matrix ι ι ℂ :=
  ((List.finRange G).drop a |>.take (b - a) |>.map U).foldr (fun M acc ↦ acc * M) 1

private lemma foldr_mul_eq_reverse_prod {α : Type*} [Monoid α] (l : List α) :
    l.foldr (fun M acc ↦ acc * M) 1 = l.reverse.prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.foldr_cons, ih]

private lemma foldr_mul_append {α : Type*} [Monoid α] (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldr (fun M acc ↦ acc * M) 1 =
      l₂.foldr (fun M acc ↦ acc * M) 1 * l₁.foldr (fun M acc ↦ acc * M) 1 := by
  rw [foldr_mul_eq_reverse_prod, foldr_mul_eq_reverse_prod, foldr_mul_eq_reverse_prod,
    List.reverse_append, List.prod_append]

/-- Empty range `circuitRange U a b = 1` whenever `b ≤ a`. -/
theorem circuitRange_of_le {G : ℕ} (U : Fin G → Matrix ι ι ℂ) {a b : ℕ} (hab : b ≤ a) :
    circuitRange U a b = 1 := by
  have hsub : b - a = 0 := Nat.sub_eq_zero_of_le hab
  simp [circuitRange, hsub]

/-- Composition of contiguous circuit slices: `U_a^{c-1} = U_b^{c-1} * U_a^{b-1}` for
`a ≤ b ≤ c`. -/
theorem circuitRange_split {G : ℕ} (U : Fin G → Matrix ι ι ℂ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    circuitRange U a c = circuitRange U b c * circuitRange U a b := by
  have hslice :
      ((List.finRange G).drop a).take (c - a) =
      ((List.finRange G).drop a).take (b - a) ++ ((List.finRange G).drop b).take (c - b) := by
    have hlen : c - a = (b - a) + (c - b) := by omega
    rw [hlen, List.take_add, List.drop_drop, Nat.add_sub_cancel' hab]
  simp only [circuitRange, hslice, List.map_append, foldr_mul_append]

/-- Single-gate slice: `circuitRange U g (g + 1) = U g` for `g : Fin G`. -/
theorem circuitRange_single {G : ℕ} (U : Fin G → Matrix ι ι ℂ) (g : Fin G) :
    circuitRange U g.val (g.val + 1) = U g := by
  have h1 : ((List.finRange G).drop g.val).take (g.val + 1 - g.val) = [g] := by
    have hsub : g.val + 1 - g.val = 1 := by omega
    rw [hsub]
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
    · simp only [List.length_take, List.length_drop, List.length_finRange, List.length_singleton]
      omega
    · simp only [List.length_singleton, Nat.lt_one_iff] at hi2
      subst hi2
      simp
  simp only [circuitRange, h1, List.map_singleton, List.foldr_cons, List.foldr_nil, one_mul]

/-- Extending a slice by one gate on the left (`U_a^g = U_g * U_a^{g-1}`). -/
theorem circuitRange_succ {G : ℕ} (U : Fin G → Matrix ι ι ℂ) {a : ℕ} (g : Fin G)
    (hag : a ≤ g.val) :
    circuitRange U a (g.val + 1) = U g * circuitRange U a g.val := by
  rw [circuitRange_split U hag (Nat.le_succ g.val), circuitRange_single]

/-- Full circuit factored at gate `g`: `U_0^{G-1} = U_{g+1}^{G-1} * U_g * U_0^{g-1}`. -/
theorem circuitRange_factor_at {G : ℕ} (U : Fin G → Matrix ι ι ℂ) (g : Fin G) :
    circuitRange U 0 G =
      circuitRange U (g.val + 1) G * U g * circuitRange U 0 g.val := by
  rw [circuitRange_split U (Nat.zero_le (g.val + 1)) g.isLt,
    circuitRange_succ U g (Nat.zero_le g.val), mul_assoc]

/-- Every slice of a unitary gate family is unitary. -/
theorem circuitRange_mem_unitaryGroup {G : ℕ} {U : Fin G → Matrix ι ι ℂ}
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup ι ℂ) (a b : ℕ) :
    circuitRange U a b ∈ Matrix.unitaryGroup ι ℂ := by
  rw [circuitRange, foldr_mul_eq_reverse_prod]
  have hprod : ∀ l : List (Matrix ι ι ℂ), (∀ M ∈ l, M ∈ Matrix.unitaryGroup ι ℂ) →
      l.prod ∈ Matrix.unitaryGroup ι ℂ := by
    intro l
    induction l with
    | nil => intro _; exact one_mem _
    | cons x t ih =>
        intro hl
        rw [List.prod_cons]
        exact mul_mem (hl x List.mem_cons_self)
          (ih fun M hM ↦ hl M (List.mem_cons_of_mem x hM))
  refine hprod _ fun M hM ↦ ?_
  rw [List.mem_reverse, List.mem_map] at hM
  rcases hM with ⟨g, _, rfl⟩
  exact hU g

/-- Parameterized unitary gate family `U_g(α_g) = exp (i α_g B_g)` (`main.tex:437`). -/
noncomputable def gateFamily {G : ℕ} (B : Fin G → Matrix ι ι ℂ) (α : Fin G → ℝ) (g : Fin G) :
    Matrix ι ι ℂ :=
  NormedSpace.exp ((I * (α g : ℂ)) • B g)

/-- Full circuit unitary `U(α) = U_0^{G-1}(α)`. -/
noncomputable def circuitUnitary {G : ℕ} (B : Fin G → Matrix ι ι ℂ) (α : Fin G → ℝ) :
    Matrix ι ι ℂ :=
  circuitRange (gateFamily B α) 0 G

/-- Intermediate state `|Φ_g(α)⟩ = U_0^g(α) |Φ₀⟩` (`main.tex:238`). -/
noncomputable def circuitPrefixState {G : ℕ} (B : Fin G → Matrix ι ι ℂ) (α : Fin G → ℝ)
    (φ₀ : EuclideanSpace ℂ ι) (g : Fin G) : EuclideanSpace ℂ ι :=
  (circuitRange (gateFamily B α) 0 (g.val + 1)).toEuclideanLin φ₀

/-- Final circuit state `|Ψ(α)⟩ = U(α) |Φ₀⟩` (`main.tex:237`). -/
noncomputable def circuitState {G : ℕ} (B : Fin G → Matrix ι ι ℂ) (α : Fin G → ℝ)
    (φ₀ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (circuitUnitary B α).toEuclideanLin φ₀

/-- Exact analytical derivative state `|Ψ^g(α)⟩ = U_{g+1}^{G-1} i B_g |Φ_g⟩`
(`main.tex:441–442`). -/
noncomputable def circuitDerivState {G : ℕ} (B : Fin G → Matrix ι ι ℂ) (α : Fin G → ℝ)
    (φ₀ : EuclideanSpace ℂ ι) (g : Fin G) : EuclideanSpace ℂ ι :=
  (circuitRange (gateFamily B α) (g.val + 1) G * (I • B g)).toEuclideanLin
    (circuitPrefixState B α φ₀ g)

/-- Evaluation formula for `gateFamily`. -/
theorem gateFamily_apply {G : ℕ} (B : Fin G → Matrix ι ι ℂ) (α : Fin G → ℝ) (g : Fin G) :
    gateFamily B α g = NormedSpace.exp ((I * (α g : ℂ)) • B g) := by
  rfl

/-- Evaluation formula for `circuitUnitary`. -/
theorem circuitUnitary_eq {G : ℕ} (B : Fin G → Matrix ι ι ℂ) (α : Fin G → ℝ) :
    circuitUnitary B α = circuitRange (gateFamily B α) 0 G := by
  rfl

/-- Evaluation formula for `circuitPrefixState`. -/
theorem circuitPrefixState_eq {G : ℕ} (B : Fin G → Matrix ι ι ℂ) (α : Fin G → ℝ)
    (φ₀ : EuclideanSpace ℂ ι) (g : Fin G) :
    circuitPrefixState B α φ₀ g =
      (circuitRange (gateFamily B α) 0 (g.val + 1)).toEuclideanLin φ₀ := by
  rfl

/-- Evaluation formula for `circuitState`. -/
theorem circuitState_eq {G : ℕ} (B : Fin G → Matrix ι ι ℂ) (α : Fin G → ℝ)
    (φ₀ : EuclideanSpace ℂ ι) :
    circuitState B α φ₀ = (circuitUnitary B α).toEuclideanLin φ₀ := by
  rfl

/-- Evaluation formula for `circuitDerivState`. -/
theorem circuitDerivState_eq {G : ℕ} (B : Fin G → Matrix ι ι ℂ) (α : Fin G → ℝ)
    (φ₀ : EuclideanSpace ℂ ι) (g : Fin G) :
    circuitDerivState B α φ₀ g =
      (circuitRange (gateFamily B α) (g.val + 1) G * (I • B g)).toEuclideanLin
        (circuitPrefixState B α φ₀ g) := by
  rfl

/-- `circuitUnitary B α` is unitary whenever each generator `B g` is Hermitian. -/
theorem circuitUnitary_mem_unitaryGroup {G : ℕ} {B : Fin G → Matrix ι ι ℂ}
    (hB : ∀ g, (B g).IsHermitian) (α : Fin G → ℝ) :
    circuitUnitary B α ∈ Matrix.unitaryGroup ι ℂ :=
  circuitRange_mem_unitaryGroup (fun g ↦ exp_I_smul_mem_unitaryGroup (hB g) (α g)) 0 G

/-- Unitary circuit evolution preserves state norms: `‖Ψ(α)‖ = ‖Φ₀‖`. -/
theorem norm_circuitState {G : ℕ} {B : Fin G → Matrix ι ι ℂ} (hB : ∀ g, (B g).IsHermitian)
    (α : Fin G → ℝ) (φ₀ : EuclideanSpace ℂ ι) :
    ‖circuitState B α φ₀‖ = ‖φ₀‖ := by
  have hU := circuitUnitary_mem_unitaryGroup hB α
  have hsq : ‖circuitState B α φ₀‖ ^ 2 = ‖φ₀‖ ^ 2 := by
    have hc : inner ℂ (circuitState B α φ₀) (circuitState B α φ₀) = inner ℂ φ₀ φ₀ := by
      rw [circuitState]
      have hadj : (circuitUnitary B α).toEuclideanLin.adjoint =
          (circuitUnitary B α)ᴴ.toEuclideanLin :=
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint _).symm
      rw [← LinearMap.adjoint_inner_right, hadj, ← toEuclideanLin_mul,
        show (circuitUnitary B α)ᴴ * circuitUnitary B α = 1 from by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU,
        toEuclideanLin_one]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hc
    exact_mod_cast hc
  nlinarith [norm_nonneg (circuitState B α φ₀), norm_nonneg φ₀]

private lemma circuitRange_congr {G : ℕ} {U V : Fin G → Matrix ι ι ℂ} {a b : ℕ}
    (h : ∀ g : Fin G, a ≤ g.val → g.val < b → U g = V g) :
    circuitRange U a b = circuitRange V a b := by
  simp only [circuitRange]
  congr 1
  refine List.map_congr_left fun g hg ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  have hi_take : i < b - a := by
    have hlen : (((List.finRange G).drop a).take (b - a)).length ≤ b - a := List.length_take_le _ _
    omega
  have hval : ((((List.finRange G).drop a).take (b - a))[i]'hi).val = a + i := by
    simp
  exact h _ (by omega) (by omega)

/-- Exact derivative of a single gate `α ↦ exp (i α B)` (`main.tex:438`):
`∂_α U(α) = i B U(α)`. -/
theorem hasDerivAt_exp_I_smul (B : Matrix ι ι ℂ) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((I * (t : ℂ)) • B))
      ((I • B) * NormedSpace.exp ((I * (α : ℂ)) • B)) α := by
  have h := hasDerivAt_exp_smul_const' (I • B) α
  have heq : (fun u : ℝ ↦ NormedSpace.exp (u • (I • B))) =
      fun t : ℝ ↦ NormedSpace.exp ((I * (t : ℂ)) • B) := by
    ext t i j
    have : t • (I • B) = (I * (t : ℂ)) • B := by
      rw [← Complex.coe_smul, smul_smul, mul_comm]
    rw [this]
  rw [heq] at h
  have hα : α • (I • B) = (I * (α : ℂ)) • B := by
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  rwa [hα] at h

/-- Exact derivative state identity (`main.tex:441–442`):
`∂/∂α_g |Ψ(α)⟩ = U_{g+1}^{G-1} i B_g |Φ_g⟩ = circuitDerivState B α φ₀ g`. -/
theorem hasDerivAt_circuitState {G : ℕ} (B : Fin G → Matrix ι ι ℂ) (α : Fin G → ℝ)
    (φ₀ : EuclideanSpace ℂ ι) (g : Fin G) :
    HasDerivAt (fun t : ℝ ↦ circuitState B (Function.update α g t) φ₀)
      (circuitDerivState B α φ₀ g) (α g) := by
  let U_suf := circuitRange (gateFamily B α) (g.val + 1) G
  let U_pre := circuitRange (gateFamily B α) 0 g.val
  have hfun : (fun t : ℝ ↦ circuitUnitary B (Function.update α g t)) =
      fun t : ℝ ↦ U_suf * NormedSpace.exp ((I * (t : ℂ)) • B g) * U_pre := by
    ext t
    rw [circuitUnitary, circuitRange_factor_at _ g]
    have hsuf : circuitRange (gateFamily B (Function.update α g t)) (g.val + 1) G = U_suf :=
      circuitRange_congr fun k hk _ ↦ by
        have hkg : k ≠ g := fun h ↦ by subst h; omega
        simp [gateFamily, Function.update_of_ne hkg]
    have hpre : circuitRange (gateFamily B (Function.update α g t)) 0 g.val = U_pre :=
      circuitRange_congr fun k _ hk ↦ by
        have hkg : k ≠ g := fun h ↦ by subst h; omega
        simp [gateFamily, Function.update_of_ne hkg]
    rw [hsuf, hpre, gateFamily, Function.update_self]
  let fLin : Matrix ι ι ℂ →ₗ[ℝ] EuclideanSpace ℂ ι :=
    { toFun := fun M ↦ M.toEuclideanLin φ₀
      map_add' := fun M N ↦ by simp
      map_smul' := fun r M ↦ by
        have h : (r • M : Matrix ι ι ℂ) = ((r : ℂ) • M) := by
          ext i j; simp [Complex.real_smul]
        rw [h, map_smul, LinearMap.smul_apply, RingHom.id_apply, Complex.coe_smul] }
  let L : Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι :=
    ⟨fLin, fLin.continuous_of_finiteDimensional⟩
  have hmat : HasDerivAt (fun t : ℝ ↦ circuitUnitary B (Function.update α g t))
      (U_suf * ((I • B g) * NormedSpace.exp ((I * (α g : ℂ)) • B g)) * U_pre) (α g) := by
    rw [hfun]
    exact ((hasDerivAt_exp_I_smul (B g) (α g)).const_mul U_suf).mul_const U_pre
  have hvec := L.hasFDerivAt.comp_hasDerivAt (α g) hmat
  have hderiv_eq :
      (U_suf * ((I • B g) * NormedSpace.exp ((I * (α g : ℂ)) • B g)) * U_pre).toEuclideanLin φ₀ =
      circuitDerivState B α φ₀ g := by
    have hmul : U_suf * ((I • B g) * NormedSpace.exp ((I * (α g : ℂ)) • B g)) * U_pre =
        (U_suf * (I • B g)) * circuitRange (gateFamily B α) 0 (g.val + 1) := by
      rw [circuitRange_succ (gateFamily B α) g (Nat.zero_le g.val)]
      simp only [U_pre, gateFamily, mul_assoc]
    rw [hmul, toEuclideanLin_mul, circuitDerivState, circuitPrefixState]
  simpa only [L, fLin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_def, circuitState, hderiv_eq] using hvec

end CircuitSlices

section OverlapHessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fidelity-defect function `D(δ) = 1 - |⟨Ψ(α) | Ψ(α + δ)⟩|²` from Section IV.B
(`main.tex:407`). -/
noncomputable def overlapDist {p : ℕ} (ψ : (Fin p → ℝ) → EuclideanSpace ℂ ι)
    (α δ : Fin p → ℝ) : ℝ :=
  1 - ‖inner ℂ (ψ α) (ψ (α + δ))‖ ^ 2

/-- Repaired circuit expression for `D(δ)` (`main.tex:413`):
`D(δ) = 1 - |⟨Φ₀ | U(α)ᴴ U(α + δ) | Φ₀⟩|²`. -/
theorem overlapDist_eq_one_sub_circuit_prob {G : ℕ} {B : Fin G → Matrix ι ι ℂ}
    (α δ : Fin G → ℝ) (φ₀ : EuclideanSpace ℂ ι) :
    overlapDist (circuitState B · φ₀) α δ =
      1 - ‖inner ℂ φ₀
        (((circuitUnitary B α)ᴴ * circuitUnitary B (α + δ)).toEuclideanLin φ₀)‖ ^ 2 := by
  simp only [overlapDist, circuitState]
  have hadj : (circuitUnitary B α).toEuclideanLin.adjoint = (circuitUnitary B α)ᴴ.toEuclideanLin :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint _).symm
  rw [← LinearMap.adjoint_inner_right, hadj, ← toEuclideanLin_mul]

/-- Counterexample to literal `main.tex:413` (`D(δ) = |⟨Φ₀ | U(α)† U(α+δ) | Φ₀⟩|²`, missing
`1 -`): at `δ = 0` for any unit reference state `Φ₀` and unitary circuit `U`, the definition in
`main.tex:407` evaluates to `0` whereas `main.tex:413` evaluates to `1 ≠ 0`. -/
theorem source_overlap_D_missing_one_sub_counterexample {G : ℕ} {B : Fin G → Matrix ι ι ℂ}
    (hB : ∀ g, (B g).IsHermitian) (α : Fin G → ℝ) {φ₀ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) :
    overlapDist (circuitState B · φ₀) α 0 = 0 ∧
    ‖inner ℂ φ₀ (((circuitUnitary B α)ᴴ * circuitUnitary B (α + 0)).toEuclideanLin φ₀)‖ ^ 2 = 1 ∧
    overlapDist (circuitState B · φ₀) α 0 ≠
      ‖inner ℂ φ₀ (((circuitUnitary B α)ᴴ * circuitUnitary B (α + 0)).toEuclideanLin φ₀)‖ ^ 2 := by
  have hU := circuitUnitary_mem_unitaryGroup hB α
  have hU1 : (circuitUnitary B α)ᴴ * circuitUnitary B α = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hprob :
      ‖inner ℂ φ₀
        (((circuitUnitary B α)ᴴ * circuitUnitary B (α + 0)).toEuclideanLin φ₀)‖ ^ 2 = 1 := by
    rw [add_zero, hU1, toEuclideanLin_one, inner_self_eq_norm_sq_to_K, hφ₀]
    simp
  have hD : overlapDist (circuitState B · φ₀) α 0 = 0 := by
    rw [overlapDist_eq_one_sub_circuit_prob, hprob, sub_self]
  exact ⟨hD, hprob, by rw [hD, hprob]; norm_num⟩

/-- Overlap matrix as half the Hessian of `D(δ)` (`main.tex:405`):
for any unitary circuit `|Ψ(α)⟩ = ∏_g exp(i α_g B_g) |Φ₀⟩` with Hermitian generators `B_g` and
unit reference state `Φ₀`,
`𝒮_{gh} = (1/2) ∂_s ∂_t D(s e_g + t e_h) |_{s=t=0}` for all `g, h : Fin G`. -/
theorem overlapMatrix_eq_half_hessian_overlapDist {G : ℕ} {B : Fin G → Matrix ι ι ℂ}
    (hB : ∀ g, (B g).IsHermitian) (α : Fin G → ℝ) {φ₀ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1)
    (g h : Fin G) :
    overlapMatrix (circuitState B α φ₀) (circuitDerivState B α φ₀) g h =
      (1 / 2 : ℝ) *
        deriv (fun s : ℝ ↦
          deriv (fun t : ℝ ↦
            overlapDist (circuitState B · φ₀) α
              (s • Pi.single g (1 : ℝ) + t • Pi.single h (1 : ℝ))) 0) 0 := by
  let ψ := fun β : Fin G → ℝ ↦ circuitState B β φ₀
  let ψ₀ := ψ α
  let dψ := circuitDerivState B α φ₀
  have hnorm : ∀ β : Fin G → ℝ, ‖ψ β‖ = 1 := fun β ↦ by
    rw [show ψ β = circuitState B β φ₀ from rfl, norm_circuitState hB β φ₀, hφ₀]
  have hslice_t : ∀ s : ℝ,
      let β := α + s • Pi.single g (1 : ℝ)
      HasDerivAt (fun t : ℝ ↦ overlapDist ψ α (s • Pi.single g (1 : ℝ) + t • Pi.single h (1 : ℝ)))
        (-2 * (inner ℂ (ψ β) ψ₀ * inner ℂ ψ₀ (circuitDerivState B β φ₀ h)).re) 0 := fun s ↦ by
    intro β
    have hupd : ∀ t : ℝ, α + (s • Pi.single g (1 : ℝ) + t • Pi.single h (1 : ℝ)) =
        Function.update β h (β h + t) := fun t ↦ by
      ext k
      by_cases hkh : k = h
      · subst hkh; simp [β, Pi.single_eq_same, add_assoc]
      · simp [β, Function.update_of_ne hkh, Pi.single_eq_of_ne hkh]
    have hψ_t : HasDerivAt (fun t : ℝ ↦ ψ (α + (s • Pi.single g (1 : ℝ) + t • Pi.single h (1 : ℝ))))
        (circuitDerivState B β φ₀ h) 0 := by
      have hfun : (fun t : ℝ ↦ ψ (α + (s • Pi.single g (1 : ℝ) + t • Pi.single h (1 : ℝ)))) =
          fun t : ℝ ↦ circuitState B (Function.update β h (β h + t)) φ₀ := by
        ext t; rw [hupd t]
      rw [hfun]
      have hshift : HasDerivAt (fun t : ℝ ↦ β h + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (β h)
      have hbase : HasDerivAt (fun t : ℝ ↦ circuitState B (Function.update β h t) φ₀)
          (circuitDerivState B β φ₀ h) (β h + 0) := by
        simpa only [add_zero] using hasDerivAt_circuitState B β φ₀ h
      have hcomp := HasDerivAt.scomp (0 : ℝ) hbase hshift
      simpa only [Function.comp_def, one_smul] using hcomp
    let L : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
      (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ ι) ψ₀).restrictScalars ℝ
    have hF : HasDerivAt (fun t : ℝ ↦ inner ℂ ψ₀ (ψ (α + (s • Pi.single g (1 : ℝ) +
        t • Pi.single h (1 : ℝ))))) (inner ℂ ψ₀ (circuitDerivState B β φ₀ h)) 0 := by
      have h := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψ_t
      simpa [L, Function.comp_def, InnerProductSpace.toDual_apply_apply] using h
    have hnormsq : HasDerivAt
        (fun t : ℝ ↦ ‖inner ℂ ψ₀ (ψ (α + (s • Pi.single g (1 : ℝ) +
          t • Pi.single h (1 : ℝ))))‖ ^ 2)
        (2 * (inner ℂ (ψ β) ψ₀ * inner ℂ ψ₀ (circuitDerivState B β φ₀ h)).re) 0 := by
      have hn := hF.norm_sq
      have h0 : α + (s • Pi.single g (1 : ℝ) + (0 : ℝ) • Pi.single h (1 : ℝ)) = β := by
        simp [β]
      rw [h0] at hn
      have hinner_eq : inner ℝ (inner ℂ ψ₀ (ψ β)) (inner ℂ ψ₀ (circuitDerivState B β φ₀ h)) =
          (inner ℂ (ψ β) ψ₀ * inner ℂ ψ₀ (circuitDerivState B β φ₀ h)).re := by
        rw [Complex.inner, mul_comm, inner_conj_symm]
      simpa [hinner_eq] using hn
    have hD := hnormsq.const_sub (1 : ℝ)
    have hfunD : (fun t : ℝ ↦ 1 - ‖inner ℂ ψ₀ (ψ (α + (s • Pi.single g (1 : ℝ) +
        t • Pi.single h (1 : ℝ))))‖ ^ 2) =
        fun t : ℝ ↦ overlapDist ψ α (s • Pi.single g (1 : ℝ) + t • Pi.single h (1 : ℝ)) := rfl
    rw [hfunD] at hD
    convert hD using 1
    ring
  have hinner_dψ_s :
      HasDerivAt (fun s : ℝ ↦ circuitDerivState B (α + s • Pi.single g (1 : ℝ)) φ₀ h)
        (let U_h := circuitRange (gateFamily B α) (h.val + 1) G
         let U_pre_h := circuitRange (gateFamily B α) 0 (h.val + 1)
         if h.val < g.val then
           (circuitRange (gateFamily B α) (g.val + 1) G * (I • B g) *
             circuitRange (gateFamily B α) (h.val + 1) (g.val + 1) * (I • B h) *
             U_pre_h).toEuclideanLin φ₀
         else
           (U_h * (I • B h) * circuitRange (gateFamily B α) (g.val + 1) (h.val + 1) *
             (I • B g) * circuitRange (gateFamily B α) 0 (g.val + 1)).toEuclideanLin φ₀) 0 := by
    let fLin : Matrix ι ι ℂ →ₗ[ℝ] EuclideanSpace ℂ ι :=
      { toFun := fun M ↦ M.toEuclideanLin φ₀
        map_add' := fun M N ↦ by simp
        map_smul' := fun r M ↦ by
          have h : (r • M : Matrix ι ι ℂ) = ((r : ℂ) • M) := by
            ext i j; simp [Complex.real_smul]
          rw [h, map_smul, LinearMap.smul_apply, RingHom.id_apply, Complex.coe_smul] }
    let L : Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι :=
      ⟨fLin, fLin.continuous_of_finiteDimensional⟩
    have hupd_s : ∀ s : ℝ, α + s • Pi.single g (1 : ℝ) = Function.update α g (α g + s) := fun s ↦ by
      ext k
      by_cases hkg : k = g
      · subst hkg; simp [Pi.single_eq_same]
      · simp [Function.update_of_ne hkg, Pi.single_eq_of_ne hkg]
    have hshift : HasDerivAt (fun s : ℝ ↦ α g + s) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (α g)
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((I * ((α g + s : ℝ) : ℂ)) • B g))
        ((I • B g) * gateFamily B α g) 0 := by
      have hbase : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((I * (t : ℂ)) • B g))
          ((I • B g) * gateFamily B α g) (α g + 0) := by
        simpa only [add_zero, gateFamily] using hasDerivAt_exp_I_smul (B g) (α g)
      simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp (0 : ℝ) hbase hshift
    split_ifs with hlt
    · have hmat_fun : (fun s : ℝ ↦
          circuitRange (gateFamily B (α + s • Pi.single g (1 : ℝ))) (h.val + 1) G * (I • B h) *
            circuitRange (gateFamily B (α + s • Pi.single g (1 : ℝ))) 0 (h.val + 1)) =
        fun s : ℝ ↦
          circuitRange (gateFamily B α) (g.val + 1) G *
            NormedSpace.exp ((I * ((α g + s : ℝ) : ℂ)) • B g) *
            (circuitRange (gateFamily B α) (h.val + 1) g.val * (I • B h) *
              circuitRange (gateFamily B α) 0 (h.val + 1)) := by
        ext s
        rw [hupd_s s]
        have hsuf :
            circuitRange (gateFamily B (Function.update α g (α g + s))) (h.val + 1) G =
            circuitRange (gateFamily B α) (g.val + 1) G *
              NormedSpace.exp ((I * ((α g + s : ℝ) : ℂ)) • B g) *
              circuitRange (gateFamily B α) (h.val + 1) g.val := by
          rw [circuitRange_split _ (by omega : h.val + 1 ≤ g.val + 1) g.isLt,
            circuitRange_succ _ g (by omega : h.val + 1 ≤ g.val), mul_assoc]
          have h1 : circuitRange (gateFamily B (Function.update α g (α g + s))) (g.val + 1) G =
              circuitRange (gateFamily B α) (g.val + 1) G :=
            circuitRange_congr fun k hk _ ↦ by
              have hkg : k ≠ g := fun h' ↦ by subst h'; omega
              simp [gateFamily, Function.update_of_ne hkg]
          have h2 : circuitRange (gateFamily B (Function.update α g (α g + s))) (h.val + 1) g.val =
              circuitRange (gateFamily B α) (h.val + 1) g.val :=
            circuitRange_congr fun k _ hk ↦ by
              have hkg : k ≠ g := fun h' ↦ by subst h'; omega
              simp [gateFamily, Function.update_of_ne hkg]
          rw [h1, h2, gateFamily, Function.update_self]
        have hpre :
            circuitRange (gateFamily B (Function.update α g (α g + s))) 0 (h.val + 1) =
            circuitRange (gateFamily B α) 0 (h.val + 1) :=
          circuitRange_congr fun k _ hk ↦ by
            have hkg : k ≠ g := fun h' ↦ by subst h'; omega
            simp [gateFamily, Function.update_of_ne hkg]
        rw [hsuf, hpre]
        simp [mul_assoc]
      have hmd := (hexp.const_mul (circuitRange (gateFamily B α) (g.val + 1) G)).mul_const
        (circuitRange (gateFamily B α) (h.val + 1) g.val * (I • B h) *
          circuitRange (gateFamily B α) 0 (h.val + 1))
      rw [← hmat_fun] at hmd
      have hvec := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hmd
      have hfun_eq : (fun s : ℝ ↦
          (circuitRange (gateFamily B (α + s • Pi.single g (1 : ℝ))) (h.val + 1) G * (I • B h) *
            circuitRange (gateFamily B (α + s • Pi.single g (1 : ℝ))) 0 (h.val + 1))
              |>.toEuclideanLin φ₀) =
        fun s : ℝ ↦ circuitDerivState B (α + s • Pi.single g (1 : ℝ)) φ₀ h := by
        ext s
        rw [toEuclideanLin_mul, circuitDerivState, circuitPrefixState]
      have hval_eq :
          circuitRange (gateFamily B α) (g.val + 1) G * ((I • B g) * gateFamily B α g) *
            (circuitRange (gateFamily B α) (h.val + 1) g.val * (I • B h) *
              circuitRange (gateFamily B α) 0 (h.val + 1)) =
          circuitRange (gateFamily B α) (g.val + 1) G * (I • B g) *
            circuitRange (gateFamily B α) (h.val + 1) (g.val + 1) * (I • B h) *
            circuitRange (gateFamily B α) 0 (h.val + 1) := by
        rw [circuitRange_succ (gateFamily B α) g (by omega : h.val + 1 ≤ g.val)]
        simp [mul_assoc]
      simpa only [L, fLin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_def, hfun_eq, hval_eq] using hvec
    · have hle : g.val ≤ h.val := Nat.le_of_not_lt hlt
      have hmat_fun : (fun s : ℝ ↦
          circuitRange (gateFamily B (α + s • Pi.single g (1 : ℝ))) (h.val + 1) G * (I • B h) *
            circuitRange (gateFamily B (α + s • Pi.single g (1 : ℝ))) 0 (h.val + 1)) =
        fun s : ℝ ↦
          (circuitRange (gateFamily B α) (h.val + 1) G * (I • B h) *
            circuitRange (gateFamily B α) (g.val + 1) (h.val + 1)) *
            NormedSpace.exp ((I * ((α g + s : ℝ) : ℂ)) • B g) *
            circuitRange (gateFamily B α) 0 g.val := by
        ext s
        rw [hupd_s s]
        have hsuf :
            circuitRange (gateFamily B (Function.update α g (α g + s))) (h.val + 1) G =
            circuitRange (gateFamily B α) (h.val + 1) G :=
          circuitRange_congr fun k hk _ ↦ by
            have hkg : k ≠ g := fun h' ↦ by subst h'; omega
            simp [gateFamily, Function.update_of_ne hkg]
        have hpre :
            circuitRange (gateFamily B (Function.update α g (α g + s))) 0 (h.val + 1) =
            circuitRange (gateFamily B α) (g.val + 1) (h.val + 1) *
              NormedSpace.exp ((I * ((α g + s : ℝ) : ℂ)) • B g) *
              circuitRange (gateFamily B α) 0 g.val := by
          rw [circuitRange_split _ (Nat.zero_le (g.val + 1)) (by omega : g.val + 1 ≤ h.val + 1),
            circuitRange_succ _ g (Nat.zero_le g.val), mul_assoc]
          have h1 :
              circuitRange (gateFamily B (Function.update α g (α g + s))) (g.val + 1) (h.val + 1) =
              circuitRange (gateFamily B α) (g.val + 1) (h.val + 1) :=
            circuitRange_congr fun k hk _ ↦ by
              have hkg : k ≠ g := fun h' ↦ by subst h'; omega
              simp [gateFamily, Function.update_of_ne hkg]
          have h2 : circuitRange (gateFamily B (Function.update α g (α g + s))) 0 g.val =
              circuitRange (gateFamily B α) 0 g.val :=
            circuitRange_congr fun k _ hk ↦ by
              have hkg : k ≠ g := fun h' ↦ by subst h'; omega
              simp [gateFamily, Function.update_of_ne hkg]
          rw [h1, h2, gateFamily, Function.update_self]
        rw [hsuf, hpre]
        simp [mul_assoc]
      have hmd := (hexp.const_mul (circuitRange (gateFamily B α) (h.val + 1) G * (I • B h) *
        circuitRange (gateFamily B α) (g.val + 1) (h.val + 1))).mul_const
        (circuitRange (gateFamily B α) 0 g.val)
      rw [← hmat_fun] at hmd
      have hvec := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hmd
      have hfun_eq : (fun s : ℝ ↦
          (circuitRange (gateFamily B (α + s • Pi.single g (1 : ℝ))) (h.val + 1) G * (I • B h) *
            circuitRange (gateFamily B (α + s • Pi.single g (1 : ℝ))) 0 (h.val + 1))
              |>.toEuclideanLin φ₀) =
        fun s : ℝ ↦ circuitDerivState B (α + s • Pi.single g (1 : ℝ)) φ₀ h := by
        ext s
        rw [toEuclideanLin_mul, circuitDerivState, circuitPrefixState]
      have hval_eq :
          circuitRange (gateFamily B α) (h.val + 1) G * (I • B h) *
            circuitRange (gateFamily B α) (g.val + 1) (h.val + 1) *
            ((I • B g) * gateFamily B α g) *
            circuitRange (gateFamily B α) 0 g.val =
          circuitRange (gateFamily B α) (h.val + 1) G * (I • B h) *
            circuitRange (gateFamily B α) (g.val + 1) (h.val + 1) * (I • B g) *
            circuitRange (gateFamily B α) 0 (g.val + 1) := by
        rw [circuitRange_succ (gateFamily B α) g (Nat.zero_le g.val)]
        simp [mul_assoc]
      simpa only [L, fLin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_def, hfun_eq, hval_eq] using hvec
  set d2ψ :=
    if h.val < g.val then
      (circuitRange (gateFamily B α) (g.val + 1) G * (I • B g) *
        circuitRange (gateFamily B α) (h.val + 1) (g.val + 1) * (I • B h) *
        circuitRange (gateFamily B α) 0 (h.val + 1)).toEuclideanLin φ₀
    else
      (circuitRange (gateFamily B α) (h.val + 1) G * (I • B h) *
        circuitRange (gateFamily B α) (g.val + 1) (h.val + 1) * (I • B g) *
        circuitRange (gateFamily B α) 0 (g.val + 1)).toEuclideanLin φ₀
  have hinner_d2 : (inner ℂ ψ₀ d2ψ).re = -(inner ℂ (dψ g) (dψ h)).re := by
    have hunit : ∀ a b : ℕ, (circuitRange (gateFamily B α) a b)ᴴ *
        circuitRange (gateFamily B α) a b = 1 := fun a b ↦ by
      have hm := circuitRange_mem_unitaryGroup
        (U := gateFamily B α) (fun k ↦ exp_I_smul_mem_unitaryGroup (hB k) (α k)) a b
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hm
    have hskew : ∀ k : Fin G, (I • B k)ᴴ = -(I • B k) := fun k ↦ by
      rw [Matrix.conjTranspose_smul, (hB k).eq, star_def, Complex.conj_I, neg_smul]
    have hpull : ∀ M N : Matrix ι ι ℂ,
        inner ℂ (M.toEuclideanLin φ₀) (N.toEuclideanLin φ₀) =
          inner ℂ φ₀ ((Mᴴ * N).toEuclideanLin φ₀) := fun M N ↦ by
      have hadj : M.toEuclideanLin.adjoint = Mᴴ.toEuclideanLin :=
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).symm
      rw [← LinearMap.adjoint_inner_right, hadj, ← toEuclideanLin_mul]
    have hdψ_mat : ∀ k : Fin G,
        dψ k = (circuitRange (gateFamily B α) (k.val + 1) G * (I • B k) *
          circuitRange (gateFamily B α) 0 (k.val + 1)).toEuclideanLin φ₀ := fun k ↦ by
      rw [toEuclideanLin_mul]; rfl
    dsimp only [d2ψ]
    split_ifs with hlt
    · have heq_c : inner ℂ ψ₀
          ((circuitRange (gateFamily B α) (g.val + 1) G * (I • B g) *
            circuitRange (gateFamily B α) (h.val + 1) (g.val + 1) * (I • B h) *
            circuitRange (gateFamily B α) 0 (h.val + 1)).toEuclideanLin φ₀) =
        -(inner ℂ (dψ g) (dψ h)) := by
        rw [hdψ_mat g, hdψ_mat h, show ψ₀ = (circuitUnitary B α).toEuclideanLin φ₀ from rfl,
          hpull, hpull, ← inner_neg_right, ← LinearMap.neg_apply, ← map_neg Matrix.toEuclideanLin]
        congr 3
        let A0 := circuitRange (gateFamily B α) 0 (g.val + 1)
        let Ag := circuitRange (gateFamily B α) (g.val + 1) G
        let Am := circuitRange (gateFamily B α) (h.val + 1) (g.val + 1)
        let Ah0 := circuitRange (gateFamily B α) 0 (h.val + 1)
        have hU_eq : circuitUnitary B α = Ag * A0 :=
          circuitRange_split (gateFamily B α) (Nat.zero_le (g.val + 1)) g.isLt
        have hsplit_h : circuitRange (gateFamily B α) (h.val + 1) G = Ag * Am :=
          circuitRange_split (gateFamily B α) (by omega) g.isLt
        have hc1 : Agᴴ * Ag = 1 := hunit (g.val + 1) G
        rw [hU_eq, hsplit_h]
        change (Ag * A0)ᴴ * (Ag * (I • B g) * Am * (I • B h) * Ah0) =
          -((Ag * (I • B g) * A0)ᴴ * (Ag * Am * (I • B h) * Ah0))
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hskew g]
        calc A0ᴴ * Agᴴ * (Ag * (I • B g) * Am * (I • B h) * Ah0)
            = A0ᴴ * ((Agᴴ * Ag) * ((I • B g) * Am * (I • B h) * Ah0)) := by simp only [mul_assoc]
          _ = A0ᴴ * ((I • B g) * Am * (I • B h) * Ah0) := by rw [hc1, one_mul]
          _ = -(A0ᴴ * (-(I • B g) * ((Agᴴ * Ag) * (Am * (I • B h) * Ah0)))) := by
              rw [hc1, one_mul, neg_mul, mul_neg, neg_neg]; simp only [mul_assoc]
          _ = -(A0ᴴ * (-(I • B g) * Agᴴ) * (Ag * Am * (I • B h) * Ah0)) := by
              simp only [mul_assoc]
      rw [heq_c, Complex.neg_re]
    · have hle : g.val ≤ h.val := Nat.le_of_not_lt hlt
      have heq_c : inner ℂ ψ₀
          ((circuitRange (gateFamily B α) (h.val + 1) G * (I • B h) *
            circuitRange (gateFamily B α) (g.val + 1) (h.val + 1) * (I • B g) *
            circuitRange (gateFamily B α) 0 (g.val + 1)).toEuclideanLin φ₀) =
        -(inner ℂ (dψ h) (dψ g)) := by
        rw [hdψ_mat g, hdψ_mat h, show ψ₀ = (circuitUnitary B α).toEuclideanLin φ₀ from rfl,
          hpull, hpull, ← inner_neg_right, ← LinearMap.neg_apply, ← map_neg Matrix.toEuclideanLin]
        congr 3
        let A0 := circuitRange (gateFamily B α) 0 (h.val + 1)
        let Ah := circuitRange (gateFamily B α) (h.val + 1) G
        let Am := circuitRange (gateFamily B α) (g.val + 1) (h.val + 1)
        let Ag0 := circuitRange (gateFamily B α) 0 (g.val + 1)
        have hU_eq : circuitUnitary B α = Ah * A0 :=
          circuitRange_split (gateFamily B α) (Nat.zero_le (h.val + 1)) h.isLt
        have hsplit_g : circuitRange (gateFamily B α) (g.val + 1) G = Ah * Am :=
          circuitRange_split (gateFamily B α) (by omega) h.isLt
        have hc1 : Ahᴴ * Ah = 1 := hunit (h.val + 1) G
        rw [hU_eq, hsplit_g]
        change (Ah * A0)ᴴ * (Ah * (I • B h) * Am * (I • B g) * Ag0) =
          -((Ah * (I • B h) * A0)ᴴ * (Ah * Am * (I • B g) * Ag0))
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hskew h]
        calc A0ᴴ * Ahᴴ * (Ah * (I • B h) * Am * (I • B g) * Ag0)
            = A0ᴴ * ((Ahᴴ * Ah) * ((I • B h) * Am * (I • B g) * Ag0)) := by simp only [mul_assoc]
          _ = A0ᴴ * ((I • B h) * Am * (I • B g) * Ag0) := by rw [hc1, one_mul]
          _ = -(A0ᴴ * (-(I • B h) * ((Ahᴴ * Ah) * (Am * (I • B g) * Ag0)))) := by
              rw [hc1, one_mul, neg_mul, mul_neg, neg_neg]; simp only [mul_assoc]
          _ = -(A0ᴴ * (-(I • B h) * Ahᴴ) * (Ah * Am * (I • B g) * Ag0)) := by
              simp only [mul_assoc]
      rw [heq_c, Complex.neg_re, ← inner_conj_symm (dψ g) (dψ h), Complex.conj_re]
  have hfun_s :
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        overlapDist ψ α (s • Pi.single g (1 : ℝ) + t • Pi.single h (1 : ℝ))) 0) =
      fun s : ℝ ↦
        -2 * (inner ℂ (ψ (α + s • Pi.single g (1 : ℝ))) ψ₀ *
          inner ℂ ψ₀ (circuitDerivState B (α + s • Pi.single g (1 : ℝ)) φ₀ h)).re := by
    ext s; exact (hslice_t s).deriv
  rw [hfun_s]
  have hψ_s : HasDerivAt (fun s : ℝ ↦ ψ (α + s • Pi.single g (1 : ℝ))) (dψ g) 0 := by
    have hfun : (fun s : ℝ ↦ ψ (α + s • Pi.single g (1 : ℝ))) =
        fun s : ℝ ↦ circuitState B (Function.update α g (α g + s)) φ₀ := by
      funext s
      refine congrArg (fun β ↦ circuitState B β φ₀) ?_
      ext k
      by_cases hkg : k = g
      · subst hkg; simp [Pi.single_eq_same]
      · simp [Function.update_of_ne hkg, Pi.single_eq_of_ne hkg]
    rw [hfun]
    have hshift : HasDerivAt (fun s : ℝ ↦ α g + s) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (α g)
    have hbase : HasDerivAt (fun t : ℝ ↦ circuitState B (Function.update α g t) φ₀)
        (dψ g) (α g + 0) := by
      simpa only [add_zero] using hasDerivAt_circuitState B α φ₀ g
    simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp (0 : ℝ) hbase hshift
  let L₁ : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp
      ((InnerProductSpace.toDual ℂ (EuclideanSpace ℂ ι) ψ₀).restrictScalars ℝ)
  let L₂ : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
    (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ ι) ψ₀).restrictScalars ℝ
  have hfactor1 : HasDerivAt (fun s : ℝ ↦ inner ℂ (ψ (α + s • Pi.single g (1 : ℝ))) ψ₀)
      (inner ℂ (dψ g) ψ₀) 0 := by
    have h := L₁.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψ_s
    simpa [L₁, Function.comp_def, InnerProductSpace.toDual_apply_apply, inner_conj_symm] using h
  have hfactor2 : HasDerivAt
      (fun s : ℝ ↦ inner ℂ ψ₀ (circuitDerivState B (α + s • Pi.single g (1 : ℝ)) φ₀ h))
      (inner ℂ ψ₀ d2ψ) 0 := by
    have h := L₂.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hinner_dψ_s
    simpa [L₂, Function.comp_def, InnerProductSpace.toDual_apply_apply] using h
  have hprod_c := hfactor1.mul hfactor2
  have hprod_re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hprod_c).const_mul (-2 : ℝ)
  have h0_eq : α + (0 : ℝ) • Pi.single g (1 : ℝ) = α := by simp
  have hψ0_norm : inner ℂ ψ₀ ψ₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm α]; simp
  have hprod_re' :
      HasDerivAt
        (fun s : ℝ ↦
          -2 * (inner ℂ (ψ (α + s • Pi.single g (1 : ℝ))) ψ₀ *
            inner ℂ ψ₀ (circuitDerivState B (α + s • Pi.single g (1 : ℝ)) φ₀ h)).re)
        (-2 * (inner ℂ (dψ g) ψ₀ * inner ℂ ψ₀ (dψ h) + inner ℂ ψ₀ ψ₀ * inner ℂ ψ₀ d2ψ).re) 0 := by
    simpa only [Function.comp_def, Pi.mul_apply, Complex.reCLM_apply, h0_eq] using hprod_re
  rw [overlapMatrix_apply, hprod_re'.deriv]
  simp only [hψ0_norm, one_mul, Complex.add_re, hinner_d2, Complex.sub_re]
  ring

end OverlapHessian

section ParameterTransformation

variable {ι : Type*} [Fintype ι]

/-- Section IV.D chain rule (`main.tex:552`):
`∂E/∂θ_i = ∑_g (∂α_g/∂θ_i) (∂E/∂α_g)`. -/
theorem energy_gradient_chain_rule {G p : ℕ} {E : EuclideanSpace ℝ (Fin G) → ℝ}
    {α : (Fin p → ℝ) → EuclideanSpace ℝ (Fin G)} {θ : Fin p → ℝ}
    {gα : EuclideanSpace ℝ (Fin G)} {J : Matrix (Fin G) (Fin p) ℝ}
    (hE : HasFDerivAt E (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin G)) gα) (α θ))
    (i : Fin p)
    (hα : HasDerivAt (fun s ↦ α (Function.update θ i s)) (WithLp.toLp 2 fun g ↦ J g i) (θ i)) :
    HasDerivAt (fun s ↦ E (α (Function.update θ i s)))
      (∑ g : Fin G, J g i * gα.ofLp g) (θ i) := by
  have hE' : HasFDerivAt E (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin G)) gα)
      (α (Function.update θ i (θ i))) := by
    simpa only [Function.update_eq_self] using hE
  have hcomp := hE'.comp_hasDerivAt (θ i) hα
  have hinner : inner ℝ gα (WithLp.toLp 2 fun g ↦ J g i) = ∑ g : Fin G, J g i * gα.ofLp g := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, hinner] using hcomp

/-- Section IV.D Jacobian congruence of the overlap matrix (`main.tex:550, 572`):
if `|Ψ^i_θ⟩ = ∑_g J_{gi} |Ψ^g_α⟩`, then `S_θ = Jᵀ S_α J`. -/
theorem overlap_jacobian_congruence {G p : ℕ} (ψ : EuclideanSpace ℂ ι)
    (dψα : Fin G → EuclideanSpace ℂ ι) (J : Matrix (Fin G) (Fin p) ℝ) :
    overlapMatrix ψ (fun i ↦ ∑ g : Fin G, (J g i : ℂ) • dψα g) =
      Jᵀ * overlapMatrix ψ dψα * J := by
  ext i j
  rw [overlapMatrix_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [overlapMatrix_apply]
  have hfac : (J h j : ℂ) * ((J g i : ℂ) * inner ℂ (dψα g) (dψα h)) -
      (J g i : ℂ) * inner ℂ (dψα g) ψ * ((J h j : ℂ) * inner ℂ ψ (dψα h)) =
      ((J g i * J h j : ℝ) : ℂ) *
        (inner ℂ (dψα g) (dψα h) - inner ℂ (dψα g) ψ * inner ℂ ψ (dψα h)) := by
    push_cast; ring
  rw [hfac, Complex.re_ofReal_mul]; ring

variable [DecidableEq ι]

/-- Section IV.D Jacobian transformation of the energy gradient (`main.tex:550–552`):
if `|Ψ^i_θ⟩ = ∑_g J_{gi} |Ψ^g_α⟩`, then `g_θ = Jᵀ g_α`. -/
theorem energyGradient_jacobian_transform {G p : ℕ} (H : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) (dψα : Fin G → EuclideanSpace ℂ ι)
    (J : Matrix (Fin G) (Fin p) ℝ) :
    energyGradient H ψ (fun i ↦ ∑ g : Fin G, (J g i : ℂ) • dψα g) =
      Jᵀ *ᵥ energyGradient H ψ dψα := by
  ext i
  rw [energyGradient_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sum_inner, inner_smul_left,
    Complex.conj_ofReal, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [energyGradient_apply]
  have h1 : ((J g i : ℂ) * inner ℂ (dψα g) (H.toEuclideanLin ψ)).re =
      J g i * (inner ℂ (dψα g) (H.toEuclideanLin ψ)).re := Complex.re_ofReal_mul _ _
  have h2 : ((energyExpect H ψ : ℂ) * ((J g i : ℂ) * inner ℂ (dψα g) ψ)).re =
      J g i * ((energyExpect H ψ : ℂ) * inner ℂ (dψα g) ψ).re := by
    rw [← mul_assoc, mul_comm (energyExpect H ψ : ℂ), mul_assoc, Complex.re_ofReal_mul]
  rw [Complex.sub_re, Complex.sub_re, h1, h2]
  ring

/-- Section IV.D Jacobian congruence of the projected Hamiltonian matrix (`main.tex:550, 572`):
if `|Ψ^i_θ⟩ = ∑_g J_{gi} |Ψ^g_α⟩`, then `ℋ_θ = Jᵀ ℋ_α J`. -/
theorem hamiltonian_jacobian_congruence {G p : ℕ} (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (dψα : Fin G → EuclideanSpace ℂ ι) (J : Matrix (Fin G) (Fin p) ℝ) :
    projectedHamiltonian H ψ (fun i ↦ ∑ g : Fin G, (J g i : ℂ) • dψα g) =
      Jᵀ * projectedHamiltonian H ψ dψα * J := by
  have horth : ∀ i : Fin p,
      orthDeriv ψ (fun i ↦ ∑ g : Fin G, (J g i : ℂ) • dψα g) i =
        ∑ g : Fin G, (J g i : ℂ) • orthDeriv ψ dψα g := fun i ↦ by
    rw [orthDeriv_eq]
    simp only [orthDeriv_eq, inner_sum, inner_smul_right, Finset.sum_smul, smul_smul,
      Finset.sum_sub_distrib, smul_sub]
  ext i j
  rw [projectedHamiltonian_apply, horth i, horth j]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Finset.mul_sum, Complex.re_sum, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  rw [projectedHamiltonian_apply]
  have hfac : (J h j : ℂ) * ((J g i : ℂ) *
      inner ℂ (orthDeriv ψ dψα g) (H.toEuclideanLin (orthDeriv ψ dψα h))) =
      ((J g i * J h j : ℝ) : ℂ) *
        inner ℂ (orthDeriv ψ dψα g) (H.toEuclideanLin (orthDeriv ψ dψα h)) := by
    push_cast; ring
  rw [hfac, Complex.re_ofReal_mul]
  ring

end ParameterTransformation

end Papers.arxiv_2408_01833
