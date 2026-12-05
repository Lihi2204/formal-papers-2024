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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classical Constant-Coefficient Coupled Reaction-Diffusion and Burgers Systems

This module formalizes Section 2 of Escorcia and Suazo (`arXiv:2406.17690v1`),
defining classical solution predicates and verifying explicit solutions under standard Lean axioms
for the linear coupled reaction-diffusion system (--), the two- and
three-component diffusive Lotka--Volterra (DLV) systems (--, including
asymptotic limits and positivity), the Gray--Scott model (--), and
the coupled Burgers system (--, including parameter compatibility and
non-degenerate inhabitation).

## Main declarations

* `IsLinearRDSol`, `linearRDSolU`, `linearRDSolV`, `isLinearRDSol_linearRDSol`.
* `IsTwoCompDLVSol`, `twoCompDLVWaveU`, `twoCompDLVWaveV`, `twoCompDLVCase1_compat`,
  `twoCompDLVCase2_compat`, `isTwoCompDLVSol_twoCompDLVWave`,
  `not_isTwoCompDLVSol_paper_wave_coeff`, `not_isTwoCompDLVSol_case2_unconstrained`,
  `tendsto_twoCompDLVWave_atTop`, `tendsto_twoCompDLVWave_case1_atTop`,
  `tendsto_twoCompDLVWave_extinction_of_ratio`, `tendsto_twoCompDLVWave_case2_atTop`,
  `tendsto_twoCompDLVWave_coexistence_of_ratio`.
* `IsThreeCompDLVSol`, `threeCompDLVWaveU`, `threeCompDLVWaveV`, `threeCompDLVWaveW`,
  `threeCompDLVWave_pos`, `isThreeCompDLVSol_threeCompDLVWave`,
  `isThreeCompDLVSol_threeCompDLVWave_of_pos_bounds`.
* `IsGrayScottSol`, `grayScottTheta`, `grayScottWaveU`, `grayScottWaveV`,
  `isGrayScottSol_grayScottWave`.
* `IsCoupledBurgersSol`, `coupledBurgersAlpha`, `coupledBurgersWaveU`, `coupledBurgersWaveV`,
  `isCoupledBurgersSol_coupledBurgersWave`, `exists_coupledBurgersWave_params`,
  `not_isCoupledBurgersSol_unconstrained`.

## Source correspondence

- --: `IsLinearRDSol`, `linearRDSolU`, `linearRDSolV`,
  `isLinearRDSol_linearRDSol`.
- --: `IsTwoCompDLVSol`, `twoCompDLVWaveU`, `twoCompDLVWaveV`,
  `isTwoCompDLVSol_twoCompDLVWave`, `twoCompDLVCase1_compat`, `twoCompDLVCase2_compat`,
  `not_isTwoCompDLVSol_paper_wave_coeff`, `not_isTwoCompDLVSol_case2_unconstrained`.
- --: `tendsto_twoCompDLVWave_atTop`,
  `tendsto_twoCompDLVWave_case1_atTop`, `tendsto_twoCompDLVWave_extinction_of_ratio`,
  `tendsto_twoCompDLVWave_case2_atTop`, `tendsto_twoCompDLVWave_coexistence_of_ratio`.
- --: `IsThreeCompDLVSol`, `threeCompDLVWaveU`, `threeCompDLVWaveV`,
  `threeCompDLVWaveW`, `threeCompDLVWave_pos`, `isThreeCompDLVSol_threeCompDLVWave`,
  `isThreeCompDLVSol_threeCompDLVWave_of_pos_bounds`.
- --: `IsGrayScottSol`, `grayScottTheta`, `grayScottWaveU`,
  `grayScottWaveV`, `isGrayScottSol_grayScottWave`.
- --: `IsCoupledBurgersSol`, `coupledBurgersAlpha`,
  `coupledBurgersWaveU`, `coupledBurgersWaveV`, `isCoupledBurgersSol_coupledBurgersWave`,
  `exists_coupledBurgersWave_params`, `not_isCoupledBurgersSol_unconstrained`.

## Formalization Notes

- Section 2.2 (--, `Manuscript.tex` lines 168 and 172): the spatial
  wave number inside `\tanh` is printed as `(\sqrt{A}/24)\xi` instead of `\sqrt{A/24}\,\xi`
  (`not_isTwoCompDLVSol_paper_wave_coeff` vs. `isTwoCompDLVSol_twoCompDLVWave`).
- Section 2.2 (`Manuscript.tex` lines 174--181): the Case 2 parameter branch (`ν₀ = a₂/c₂`,
  `c₁ ≠ c₂`, `b₁ ≠ b₂`) requires `a₁ c₂ (b₁ - b₂) + a₂ b₁ (c₂ - c₁) = 0`
  (`twoCompDLVCase2_compat`; unconstrained parameters fail `(RD2)`,
  `not_isTwoCompDLVSol_case2_unconstrained`).
- Section 2.4 (--, `Manuscript.tex` lines 246--254): the wave is
  stated with unconstrained `(b₁, b₂, c₁, c₂, B)` and `A = 4c₁c₂ - 1/(4c₁) - 2`; unconstrained
  choices fail -- (`not_isCoupledBurgersSol_unconstrained`), whereas
  `isCoupledBurgersSol_coupledBurgersWave` and `exists_coupledBurgersWave_params` establish the
  required polynomial compatibility conditions and their non-degenerate satisfiability.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_17690

open Filter Topology

/-! ### Private calculus helpers -/

private theorem hasDerivAt_deriv_const_mul {f f' : ℝ → ℝ} {c f'' ξ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hderiv : HasDerivAt (deriv f) f'' ξ) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ c * f y) x) (c * f'') ξ := by
  rw [show (fun x ↦ deriv (fun y ↦ c * f y) x) = fun x ↦ c * deriv f x from
    funext fun x ↦ by rw [(hf x).deriv, ((hf x).const_mul c).deriv]]
  exact hderiv.const_mul c

private theorem hasDerivAt_deriv_const_add_const_mul {f f' : ℝ → ℝ} {b c f'' ξ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hderiv : HasDerivAt (deriv f) f'' ξ) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ b + c * f y) x) (c * f'') ξ := by
  rw [show (fun x ↦ deriv (fun y ↦ b + c * f y) x) = fun x ↦ c * deriv f x from
    funext fun x ↦ by rw [(hf x).deriv, (((hf x).const_mul c).const_add b).deriv]]
  exact hderiv.const_mul c

private theorem hasDerivAt_deriv_const_sub_const_mul {f f' : ℝ → ℝ} {b c f'' ξ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hderiv : HasDerivAt (deriv f) f'' ξ) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ b - c * f y) x) (-(c * f'')) ξ := by
  rw [show (fun x ↦ deriv (fun y ↦ b - c * f y) x) = fun x ↦ -(c * deriv f x) from
    funext fun x ↦ by rw [(hf x).deriv, (((hf x).const_mul c).const_sub b).deriv]]
  exact (hderiv.const_mul c).neg

private theorem hasDerivAt_deriv_cos (ξ : ℝ) : HasDerivAt (deriv Real.cos) (-Real.cos ξ) ξ := by
  rw [show deriv Real.cos = -Real.sin from funext fun x ↦ (Real.hasDerivAt_cos x).deriv]
  exact (Real.hasDerivAt_sin ξ).neg

private theorem hasDerivAt_tanh_lin (k ω c ξ τ : ℝ) :
    HasDerivAt (fun x ↦ Real.tanh (k * x - ω * τ + c))
      (k * (1 - Real.tanh (k * ξ - ω * τ + c) ^ 2)) ξ ∧
    HasDerivAt (fun x ↦ deriv (fun y ↦ Real.tanh (k * y - ω * τ + c)) x)
      (-2 * k ^ 2 * Real.tanh (k * ξ - ω * τ + c) *
        (1 - Real.tanh (k * ξ - ω * τ + c) ^ 2)) ξ ∧
    HasDerivAt (fun t ↦ Real.tanh (k * ξ - ω * t + c))
      (-ω * (1 - Real.tanh (k * ξ - ω * τ + c) ^ 2)) τ := by
  have hx : ∀ x, HasDerivAt (fun y ↦ Real.tanh (k * y - ω * τ + c))
      (k * (1 - Real.tanh (k * x - ω * τ + c) ^ 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ k * y - ω * τ + c) k x :=
      (((hasDerivAt_id x).const_mul k).sub_const (ω * τ) |>.add_const c).congr_deriv (by ring)
    refine ((Real.hasDerivAt_tanh (k * x - ω * τ + c)).comp x h1).congr_deriv ?_
    rw [← Real.one_sub_tanh_sq]; ring
  refine ⟨hx ξ, ?_, ?_⟩
  · rw [show (fun x ↦ deriv (fun y ↦ Real.tanh (k * y - ω * τ + c)) x) =
        fun x ↦ k * (1 - Real.tanh (k * x - ω * τ + c) ^ 2) from funext fun x ↦ (hx x).deriv]
    refine ((((hx ξ).pow 2).const_sub 1).const_mul k).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]; ring
  · have h1 : HasDerivAt (fun t ↦ k * ξ - ω * t + c) (-ω) τ :=
      ((((hasDerivAt_id τ).const_mul ω).const_sub (k * ξ)).add_const c).congr_deriv (by ring)
    refine ((Real.hasDerivAt_tanh (k * ξ - ω * τ + c)).comp τ h1).congr_deriv ?_
    rw [← Real.one_sub_tanh_sq]; ring

private theorem hasDerivAt_one_sub_tanh_sq_lin (k ω ξ τ : ℝ) :
    HasDerivAt (fun x ↦ (1 - Real.tanh (k * x - ω * τ)) ^ 2)
      (-2 * k * (1 - Real.tanh (k * ξ - ω * τ)) * (1 - Real.tanh (k * ξ - ω * τ) ^ 2)) ξ ∧
    HasDerivAt (fun x ↦ deriv (fun y ↦ (1 - Real.tanh (k * y - ω * τ)) ^ 2) x)
      (2 * k ^ 2 * (1 - Real.tanh (k * ξ - ω * τ)) ^ 2 *
        (1 + Real.tanh (k * ξ - ω * τ)) * (1 + 3 * Real.tanh (k * ξ - ω * τ))) ξ ∧
    HasDerivAt (fun t ↦ (1 - Real.tanh (k * ξ - ω * t)) ^ 2)
      (2 * ω * (1 - Real.tanh (k * ξ - ω * τ)) ^ 2 * (1 + Real.tanh (k * ξ - ω * τ))) τ := by
  have hx : ∀ x, HasDerivAt (fun y ↦ (1 - Real.tanh (k * y - ω * τ)) ^ 2)
      (-2 * k * (1 - Real.tanh (k * x - ω * τ)) * (1 - Real.tanh (k * x - ω * τ) ^ 2)) x :=
    fun x ↦ by
      obtain ⟨hT, _, _⟩ := hasDerivAt_tanh_lin k ω 0 x τ; simp only [add_zero] at hT
      refine ((hT.const_sub 1).pow 2).congr_deriv ?_
      simp only [Nat.add_one_sub_one, pow_one]; ring
  obtain ⟨hT, _, hTt⟩ := hasDerivAt_tanh_lin k ω 0 ξ τ; simp only [add_zero] at hT hTt
  refine ⟨hx ξ, ?_, ((hTt.const_sub 1).pow 2).congr_deriv
    (by simp only [Nat.add_one_sub_one, pow_one]; ring)⟩
  rw [show (fun x ↦ deriv (fun y ↦ (1 - Real.tanh (k * y - ω * τ)) ^ 2) x) =
      fun x ↦ -2 * k * (1 - Real.tanh (k * x - ω * τ)) *
        (1 - Real.tanh (k * x - ω * τ) ^ 2) from funext fun x ↦ (hx x).deriv]
  refine (((hT.const_sub 1).const_mul (-2 * k)).mul ((hT.pow 2).const_sub 1)).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, Pi.pow_apply]; ring

private theorem hasDerivAt_one_add_tanh_sq_lin (k ω ξ τ : ℝ) :
    HasDerivAt (fun x ↦ (1 + Real.tanh (k * x - ω * τ)) ^ 2)
      (2 * k * (1 + Real.tanh (k * ξ - ω * τ)) * (1 - Real.tanh (k * ξ - ω * τ) ^ 2)) ξ ∧
    HasDerivAt (fun x ↦ deriv (fun y ↦ (1 + Real.tanh (k * y - ω * τ)) ^ 2) x)
      (2 * k ^ 2 * (1 + Real.tanh (k * ξ - ω * τ)) ^ 2 *
        (1 - Real.tanh (k * ξ - ω * τ)) * (1 - 3 * Real.tanh (k * ξ - ω * τ))) ξ ∧
    HasDerivAt (fun t ↦ (1 + Real.tanh (k * ξ - ω * t)) ^ 2)
      (-2 * ω * (1 + Real.tanh (k * ξ - ω * τ)) ^ 2 * (1 - Real.tanh (k * ξ - ω * τ))) τ := by
  have hx : ∀ x, HasDerivAt (fun y ↦ (1 + Real.tanh (k * y - ω * τ)) ^ 2)
      (2 * k * (1 + Real.tanh (k * x - ω * τ)) * (1 - Real.tanh (k * x - ω * τ) ^ 2)) x :=
    fun x ↦ by
      obtain ⟨hT, _, _⟩ := hasDerivAt_tanh_lin k ω 0 x τ; simp only [add_zero] at hT
      refine ((hT.const_add 1).pow 2).congr_deriv ?_
      simp only [Nat.add_one_sub_one, pow_one]; ring
  obtain ⟨hT, _, hTt⟩ := hasDerivAt_tanh_lin k ω 0 ξ τ; simp only [add_zero] at hT hTt
  refine ⟨hx ξ, ?_, ((hTt.const_add 1).pow 2).congr_deriv
    (by simp only [Nat.add_one_sub_one, pow_one]; ring)⟩
  rw [show (fun x ↦ deriv (fun y ↦ (1 + Real.tanh (k * y - ω * τ)) ^ 2) x) =
      fun x ↦ 2 * k * (1 + Real.tanh (k * x - ω * τ)) *
        (1 - Real.tanh (k * x - ω * τ) ^ 2) from funext fun x ↦ (hx x).deriv]
  refine (((hT.const_add 1).const_mul (2 * k)).mul ((hT.pow 2).const_sub 1)).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, Pi.pow_apply]; ring

/-! ### 2.1 The linear reaction-diffusion system -/

/-- Constant-coefficient linear RD system `u_τ = a₁ u_{ξξ} - b₁ u + v`, `v_τ = a₁ v_{ξξ} - b₂ v`. -/
def IsLinearRDSol (a₁ b₁ b₂ : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ ξ τ : ℝ, ∃ uξ uξξ vξ vξξ : ℝ,
    HasDerivAt (fun x ↦ u x τ) uξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ u y τ) x) uξξ ξ ∧
    HasDerivAt (fun t ↦ u ξ t) (a₁ * uξξ - b₁ * u ξ τ + v ξ τ) τ ∧
    HasDerivAt (fun x ↦ v x τ) vξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ v y τ) x) vξξ ξ ∧
    HasDerivAt (fun t ↦ v ξ t) (a₁ * vξξ - b₂ * v ξ τ) τ
@[simp, grind =] theorem isLinearRDSol_iff {a₁ b₁ b₂ : ℝ} {u v : ℝ → ℝ → ℝ} :
    IsLinearRDSol a₁ b₁ b₂ u v ↔ ∀ ξ τ : ℝ, ∃ uξ uξξ vξ vξξ : ℝ,
      HasDerivAt (fun x ↦ u x τ) uξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ u y τ) x) uξξ ξ ∧
      HasDerivAt (fun t ↦ u ξ t) (a₁ * uξξ - b₁ * u ξ τ + v ξ τ) τ ∧
      HasDerivAt (fun x ↦ v x τ) vξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ v y τ) x) vξξ ξ ∧
      HasDerivAt (fun t ↦ v ξ t) (a₁ * vξξ - b₂ * v ξ τ) τ := by rfl

/-- Explicit cosine-exponential first component `u(ξ, τ)` for the linear RD system. -/
def linearRDSolU (a₁ b₁ b₂ ξ τ : ℝ) : ℝ :=
  (Real.exp (-(b₁ + a₁) * τ) + Real.exp (-(b₂ + a₁) * τ)) * Real.cos ξ
@[simp] theorem linearRDSolU_apply (a₁ b₁ b₂ ξ τ : ℝ) :
    linearRDSolU a₁ b₁ b₂ ξ τ =
      (Real.exp (-(b₁ + a₁) * τ) + Real.exp (-(b₂ + a₁) * τ)) * Real.cos ξ := by rfl

/-- Explicit cosine-exponential second component `v(ξ, τ)` for the linear RD system. -/
def linearRDSolV (a₁ b₁ b₂ ξ τ : ℝ) : ℝ := (b₁ - b₂) * Real.exp (-(b₂ + a₁) * τ) * Real.cos ξ
@[simp] theorem linearRDSolV_apply (a₁ b₁ b₂ ξ τ : ℝ) :
    linearRDSolV a₁ b₁ b₂ ξ τ = (b₁ - b₂) * Real.exp (-(b₂ + a₁) * τ) * Real.cos ξ := by rfl

/-- Verification that `(linearRDSolU, linearRDSolV)` solves the linear RD system. -/
theorem isLinearRDSol_linearRDSol (a₁ b₁ b₂ : ℝ) :
    IsLinearRDSol a₁ b₁ b₂ (linearRDSolU a₁ b₁ b₂) (linearRDSolV a₁ b₁ b₂) := by
  intro ξ τ
  let c₁ := Real.exp (-(b₁ + a₁) * τ) + Real.exp (-(b₂ + a₁) * τ)
  let c₂ := (b₁ - b₂) * Real.exp (-(b₂ + a₁) * τ)
  have he1 : HasDerivAt (fun t ↦ Real.exp (-(b₁ + a₁) * t))
      (-(b₁ + a₁) * Real.exp (-(b₁ + a₁) * τ)) τ :=
    (((hasDerivAt_id τ).const_mul (-(b₁ + a₁))).exp).congr_deriv (by dsimp only [id_eq]; ring)
  have he2 : HasDerivAt (fun t ↦ Real.exp (-(b₂ + a₁) * t))
      (-(b₂ + a₁) * Real.exp (-(b₂ + a₁) * τ)) τ :=
    (((hasDerivAt_id τ).const_mul (-(b₂ + a₁))).exp).congr_deriv (by dsimp only [id_eq]; ring)
  refine ⟨c₁ * (-Real.sin ξ), c₁ * (-Real.cos ξ), c₂ * (-Real.sin ξ), c₂ * (-Real.cos ξ),
    (Real.hasDerivAt_cos ξ).const_mul c₁,
    hasDerivAt_deriv_const_mul (c := c₁) Real.hasDerivAt_cos (hasDerivAt_deriv_cos ξ), ?_,
    (Real.hasDerivAt_cos ξ).const_mul c₂,
    hasDerivAt_deriv_const_mul (c := c₂) Real.hasDerivAt_cos (hasDerivAt_deriv_cos ξ), ?_⟩
  · exact ((he1.add he2).mul_const (Real.cos ξ)).congr_deriv
      (by dsimp [linearRDSolU, linearRDSolV, c₁]; ring)
  · exact ((he2.const_mul (b₁ - b₂)).mul_const (Real.cos ξ)).congr_deriv
      (by dsimp [linearRDSolV, c₂]; ring)

/-! ### 2.2 The two-component diffusive Lotka-Volterra system -/

/-- Two-component diffusive Lotka--Volterra (DLV) system on `ℝ × ℝ`. -/
def IsTwoCompDLVSol (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ ξ τ : ℝ, ∃ uξ uξξ vξ vξξ : ℝ,
    HasDerivAt (fun x ↦ u x τ) uξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ u y τ) x) uξξ ξ ∧
    HasDerivAt (fun t ↦ u ξ t) (uξξ + u ξ τ * (a₁ - b₁ * u ξ τ - c₁ * v ξ τ)) τ ∧
    HasDerivAt (fun x ↦ v x τ) vξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ v y τ) x) vξξ ξ ∧
    HasDerivAt (fun t ↦ v ξ t) (vξξ + v ξ τ * (a₂ - b₂ * u ξ τ - c₂ * v ξ τ)) τ
@[simp, grind =] theorem isTwoCompDLVSol_iff {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {u v : ℝ → ℝ → ℝ} :
    IsTwoCompDLVSol a₁ a₂ b₁ b₂ c₁ c₂ u v ↔ ∀ ξ τ : ℝ, ∃ uξ uξξ vξ vξξ : ℝ,
      HasDerivAt (fun x ↦ u x τ) uξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ u y τ) x) uξξ ξ ∧
      HasDerivAt (fun t ↦ u ξ t) (uξξ + u ξ τ * (a₁ - b₁ * u ξ τ - c₁ * v ξ τ)) τ ∧
      HasDerivAt (fun x ↦ v x τ) vξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ v y τ) x) vξξ ξ ∧
      HasDerivAt (fun t ↦ v ξ t) (vξξ + v ξ τ * (a₂ - b₂ * u ξ τ - c₂ * v ξ τ)) τ := by rfl

/-- Traveling-wave component `u(ξ, τ)` with wave number `\sqrt{A / 24}` for two-component DLV. -/
def twoCompDLVWaveU (A B ξ τ : ℝ) : ℝ :=
  (A / (4 * B)) * (1 - Real.tanh (Real.sqrt (A / 24) * ξ - (5 * A / 12) * τ)) ^ 2
@[simp] theorem twoCompDLVWaveU_apply (A B ξ τ : ℝ) :
    twoCompDLVWaveU A B ξ τ =
      (A / (4 * B)) * (1 - Real.tanh (Real.sqrt (A / 24) * ξ - (5 * A / 12) * τ)) ^ 2 := by rfl

/-- Traveling-wave component `v(ξ, τ) = ν₀ + ν₁ u(ξ, τ)` for two-component DLV. -/
def twoCompDLVWaveV (A B ν₀ ν₁ ξ τ : ℝ) : ℝ := ν₀ + ν₁ * twoCompDLVWaveU A B ξ τ
@[simp] theorem twoCompDLVWaveV_apply (A B ν₀ ν₁ ξ τ : ℝ) :
    twoCompDLVWaveV A B ν₀ ν₁ ξ τ = ν₀ + ν₁ * twoCompDLVWaveU A B ξ τ := by rfl

/-- Verification that `(twoCompDLVWaveU, twoCompDLVWaveV)` solves the two-component DLV system
under the algebraic compatibility conditions relating `(A, B, ν₀, ν₁)` to `(aᵢ, bᵢ, cᵢ)`. -/
theorem isTwoCompDLVSol_twoCompDLVWave {a₁ a₂ b₁ b₂ c₁ c₂ A B ν₀ ν₁ : ℝ}
    (hA : 0 < A) (hB : B ≠ 0) (ha₁ : a₁ - c₁ * ν₀ = A) (hb₁ : b₁ + c₁ * ν₁ = B)
    (hν₀ : ν₀ * (a₂ - c₂ * ν₀) = 0) (hlin : (a₂ - 2 * c₂ * ν₀) * ν₁ - b₂ * ν₀ = A * ν₁)
    (hquad : (b₂ + c₂ * ν₁) * ν₁ = B * ν₁) :
    IsTwoCompDLVSol a₁ a₂ b₁ b₂ c₁ c₂ (twoCompDLVWaveU A B) (twoCompDLVWaveV A B ν₀ ν₁) := by
  intro ξ τ
  let k := Real.sqrt (A / 24); let ω := 5 * A / 12
  let c := A / (4 * B); let T := Real.tanh (k * ξ - ω * τ)
  obtain ⟨hfx, hfxx, hft⟩ := hasDerivAt_one_sub_tanh_sq_lin k ω ξ τ
  have hk2 : k ^ 2 = A / 24 := Real.sq_sqrt (by positivity)
  refine ⟨c * (-2 * k * (1 - T) * (1 - T ^ 2)),
    c * (2 * k ^ 2 * (1 - T) ^ 2 * (1 + T) * (1 + 3 * T)),
    ν₁ * (c * (-2 * k * (1 - T) * (1 - T ^ 2))),
    ν₁ * (c * (2 * k ^ 2 * (1 - T) ^ 2 * (1 + T) * (1 + 3 * T))), hfx.const_mul c,
    hasDerivAt_deriv_const_mul (c := c) (fun x ↦ (hasDerivAt_one_sub_tanh_sq_lin k ω x τ).1) hfxx,
    ?_, ((hfx.const_mul c).const_mul ν₁).const_add ν₀, ?_, ?_⟩
  · refine (hft.const_mul c).congr_deriv ?_
    change c * (2 * ω * (1 - T) ^ 2 * (1 + T)) =
      c * (2 * k ^ 2 * (1 - T) ^ 2 * (1 + T) * (1 + 3 * T)) +
        c * (1 - T) ^ 2 * (a₁ - b₁ * (c * (1 - T) ^ 2) - c₁ * (ν₀ + ν₁ * (c * (1 - T) ^ 2)))
    rw [show a₁ = A + c₁ * ν₀ by linarith, show b₁ = B - c₁ * ν₁ by linarith, hk2]
    dsimp [c, ω]; field_simp [hB]; ring
  · rw [show (fun y ↦ twoCompDLVWaveV A B ν₀ ν₁ y τ) =
        fun y ↦ ν₀ + (ν₁ * c) * (1 - Real.tanh (k * y - ω * τ)) ^ 2 from
      funext fun y ↦ by dsimp [twoCompDLVWaveV, twoCompDLVWaveU, k, ω, c]; ring]
    exact (hasDerivAt_deriv_const_add_const_mul (b := ν₀) (c := ν₁ * c)
      (fun x ↦ (hasDerivAt_one_sub_tanh_sq_lin k ω x τ).1) hfxx).congr_deriv (by ring)
  · refine (((hft.const_mul c).const_mul ν₁).const_add ν₀).congr_deriv ?_
    change ν₁ * (c * (2 * ω * (1 - T) ^ 2 * (1 + T))) =
      ν₁ * (c * (2 * k ^ 2 * (1 - T) ^ 2 * (1 + T) * (1 + 3 * T))) +
        (ν₀ + ν₁ * (c * (1 - T) ^ 2)) *
          (a₂ - b₂ * (c * (1 - T) ^ 2) - c₂ * (ν₀ + ν₁ * (c * (1 - T) ^ 2)))
    have hexp : (ν₀ + ν₁ * (c * (1 - T) ^ 2)) *
        (a₂ - b₂ * (c * (1 - T) ^ 2) - c₂ * (ν₀ + ν₁ * (c * (1 - T) ^ 2))) =
        ν₀ * (a₂ - c₂ * ν₀) + ((a₂ - 2 * c₂ * ν₀) * ν₁ - b₂ * ν₀) * (c * (1 - T) ^ 2) -
        ((b₂ + c₂ * ν₁) * ν₁) * (c * (1 - T) ^ 2) ^ 2 := by ring
    rw [hexp, hν₀, hlin, hquad, hk2]; dsimp [c, ω]; field_simp [hB]; ring

/-- First parameter branch (`ν₀ = 0`, `a₁ = a₂ = A`) for `isTwoCompDLVSol_twoCompDLVWave`. -/
theorem twoCompDLVCase1_compat {a₁ a₂ b₁ b₂ c₁ c₂ A B ν₁ : ℝ} (ha₁ : a₁ = A) (ha₂ : a₂ = A)
    (hbranch : (c₁ ≠ c₂ ∧ ν₁ = (b₁ - b₂) / (c₂ - c₁) ∧
      B = (c₁ * b₂ - b₁ * c₂) / (c₁ - c₂)) ∨ (c₁ = c₂ ∧ b₁ = b₂ ∧ B = b₁ + c₁ * ν₁)) :
    a₁ - c₁ * 0 = A ∧ b₁ + c₁ * ν₁ = B ∧ 0 * (a₂ - c₂ * 0) = 0 ∧
    (a₂ - 2 * c₂ * 0) * ν₁ - b₂ * 0 = A * ν₁ ∧ (b₂ + c₂ * ν₁) * ν₁ = B * ν₁ := by
  rcases hbranch with ⟨hc, hν, hB⟩ | ⟨hc, hb, hB⟩
  · have hc1 : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hc.symm
    have hc2 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
    exact ⟨by linarith, by rw [hν, hB]; field_simp [hc1, hc2]; ring, by ring,
      by rw [ha₂]; ring, by rw [show b₂ + c₂ * ν₁ = B by rw [hν, hB]; field_simp [hc1, hc2]; ring]⟩
  · subst hc; subst hb; exact ⟨by linarith, hB.symm, by ring, by rw [ha₂]; ring, by rw [hB]⟩

/-- Second parameter branch (`ν₀ = a₂ / c₂`, `A = a₁ - a₂ * (c₁ / c₂)`) for two-component DLV. -/
theorem twoCompDLVCase2_compat {a₁ a₂ b₁ b₂ c₁ c₂ A B ν₀ ν₁ : ℝ}
    (hc₂ : c₂ ≠ 0) (hν₀ : ν₀ = a₂ / c₂) (hA : A = a₁ - a₂ * (c₁ / c₂)) (hB : B = b₁ + c₁ * ν₁)
    (hbranch : (c₁ = c₂ ∧ b₁ = b₂ ∧ a₁ ≠ 0 ∧ ν₁ = -(a₂ * b₁) / (a₁ * c₁)) ∨
      (c₁ ≠ c₂ ∧ ν₁ = (b₁ - b₂) / (c₂ - c₁) ∧ a₁ * c₂ * (b₁ - b₂) + a₂ * b₁ * (c₂ - c₁) = 0)) :
    a₁ - c₁ * ν₀ = A ∧ b₁ + c₁ * ν₁ = B ∧ ν₀ * (a₂ - c₂ * ν₀) = 0 ∧
    (a₂ - 2 * c₂ * ν₀) * ν₁ - b₂ * ν₀ = A * ν₁ ∧ (b₂ + c₂ * ν₁) * ν₁ = B * ν₁ := by
  refine ⟨by rw [hA, hν₀]; ring, hB.symm, by rw [hν₀]; field_simp [hc₂]; ring, ?_, ?_⟩
  · rcases hbranch with ⟨hc, hb, ha₁, hν⟩ | ⟨hc, hν, hcomp⟩
    · subst hc; subst hb; rw [hν₀, hA, hν]; field_simp [hc₂, ha₁]; ring
    · rw [hν₀, hA, hν]; field_simp [hc₂, sub_ne_zero.mpr hc.symm]; linarith
  · rcases hbranch with ⟨hc, hb, _, _⟩ | ⟨hc, hν, _⟩
    · subst hc; subst hb; rw [hB]
    · rw [show b₂ + c₂ * ν₁ = B by rw [hB, hν]; field_simp [sub_ne_zero.mpr hc.symm]; ring]

/-- Counterexample showing that spatial wave number `Real.sqrt A / 24` fails two-component DLV. -/
theorem not_isTwoCompDLVSol_paper_wave_coeff :
    ¬ IsTwoCompDLVSol 24 24 1 1 0 0
      (fun ξ τ ↦ (24 / (4 * 1)) * (1 - Real.tanh ((Real.sqrt 24 / 24) * ξ - (5 * 24 / 12) * τ)) ^ 2)
      (fun _ _ ↦ 0) := by
  intro hsol
  let k : ℝ := Real.sqrt 24 / 24; let ω : ℝ := 5 * 24 / 12
  obtain ⟨_, uξξ, _, _, _, huxx, hut, _, _, _⟩ := hsol 0 0
  obtain ⟨_, hfxx, hft⟩ := hasDerivAt_one_sub_tanh_sq_lin k ω 0 0
  have huξξ_eq := huxx.unique (hasDerivAt_deriv_const_mul (c := 24 / (4 * 1))
    (fun x ↦ (hasDerivAt_one_sub_tanh_sq_lin k ω x 0).1) hfxx)
  have hut_eq := hut.unique (hft.const_mul (24 / (4 * 1)))
  rw [huξξ_eq] at hut_eq
  have hk2 : k ^ 2 = 1 / 24 := by dsimp [k]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [mul_zero, sub_zero, Real.tanh_zero] at hut_eq
  rw [hk2] at hut_eq; norm_num [ω] at hut_eq

/-- Counterexample showing that the Case 2 parameter branch (`ν₀ = a₂/c₂`, `c₁ ≠ c₂`, `b₁ ≠ b₂`)
without the compatibility constraint `a₁ c₂ (b₁ - b₂) + a₂ b₁ (c₂ - c₁) = 0` fails the second
two-component DLV equation (`a₁ = 4, a₂ = 2, b₁ = 2, b₂ = 1, c₁ = 1, c₂ = 2`). -/
theorem not_isTwoCompDLVSol_case2_unconstrained :
    ¬ IsTwoCompDLVSol 4 2 2 1 1 2 (twoCompDLVWaveU 3 3) (twoCompDLVWaveV 3 3 1 1) := by
  intro hsol
  let k : ℝ := Real.sqrt (3 / 24); let ω : ℝ := 5 * 3 / 12
  obtain ⟨_, _, _, vξξ, _, _, _, _, hvxx, hvt⟩ := hsol 0 0
  obtain ⟨_, hfxx, hft⟩ := hasDerivAt_one_sub_tanh_sq_lin k ω 0 0
  have hvξξ_eq : vξξ = 1 * (3 / (4 * 3)) *
      (2 * k ^ 2 * (1 - Real.tanh (k * 0 - ω * 0)) ^ 2 * (1 + Real.tanh (k * 0 - ω * 0)) *
        (1 + 3 * Real.tanh (k * 0 - ω * 0))) := by
    refine hvxx.unique ?_
    rw [show (fun y ↦ twoCompDLVWaveV 3 3 1 1 y 0) =
        fun y ↦ 1 + (1 * (3 / (4 * 3))) * (1 - Real.tanh (k * y - ω * 0)) ^ 2 from
      funext fun y ↦ by dsimp [twoCompDLVWaveV, twoCompDLVWaveU, k, ω]; ring]
    exact hasDerivAt_deriv_const_add_const_mul (b := 1) (c := 1 * (3 / (4 * 3)))
      (fun x ↦ (hasDerivAt_one_sub_tanh_sq_lin k ω x 0).1) hfxx
  have hvt_lhs : HasDerivAt (fun t ↦ twoCompDLVWaveV 3 3 1 1 0 t)
      (1 * (3 / (4 * 3)) *
        (2 * ω * (1 - Real.tanh (k * 0 - ω * 0)) ^ 2 * (1 + Real.tanh (k * 0 - ω * 0)))) 0 := by
    rw [show (fun t ↦ twoCompDLVWaveV 3 3 1 1 0 t) =
        fun t ↦ 1 + (1 * (3 / (4 * 3))) * (1 - Real.tanh (k * 0 - ω * t)) ^ 2 from
      funext fun t ↦ by dsimp [twoCompDLVWaveV, twoCompDLVWaveU, k, ω]; ring]
    exact (hft.const_mul (1 * (3 / (4 * 3)))).const_add 1
  have hvt_eq := hvt.unique hvt_lhs
  rw [hvξξ_eq] at hvt_eq
  have hk2 : k ^ 2 = 3 / 24 := Real.sq_sqrt (by norm_num)
  simp only [twoCompDLVWaveV_apply, twoCompDLVWaveU_apply, mul_zero, sub_zero,
    Real.tanh_zero] at hvt_eq
  rw [hk2] at hvt_eq; norm_num [ω] at hvt_eq

/-- General asymptotic limit as `τ → +∞` for `(twoCompDLVWaveU, twoCompDLVWaveV)` when `0 < A`. -/
theorem tendsto_twoCompDLVWave_atTop {A B ν₀ ν₁ : ℝ} (hA : 0 < A) (ξ : ℝ) :
    Tendsto (fun τ ↦ (twoCompDLVWaveU A B ξ τ, twoCompDLVWaveV A B ν₀ ν₁ ξ τ))
      atTop (nhds (A / B, ν₀ + ν₁ * (A / B))) := by
  have hω : 0 < 5 * A / 12 := by positivity
  have hlin : Tendsto (fun τ ↦ Real.sqrt (A / 24) * ξ - (5 * A / 12) * τ) atTop atBot := by
    rw [Filter.tendsto_atTop_atBot]
    exact fun b ↦ ⟨(Real.sqrt (A / 24) * ξ - b) / (5 * A / 12),
      fun τ hτ ↦ by linarith [(div_le_iff₀ hω).mp hτ]⟩
  have htanh := Real.tendsto_tanh_atBot.comp hlin
  have hu : Tendsto (fun τ ↦ twoCompDLVWaveU A B ξ τ) atTop (nhds (A / B)) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub htanh).pow 2).const_mul (A / (4 * B))
    rwa [show (A / (4 * B)) * (1 - (-1)) ^ 2 = A / B by ring] at h1
  exact hu.prodMk_nhds (tendsto_const_nhds.add (hu.const_mul ν₁))

/-- Species-extinction asymptotic limit `(u, v) → (a₁ / b₁, 0)` as `τ → +∞` when `ν₀ = a₂ / c₂`. -/
theorem tendsto_twoCompDLVWave_case1_atTop {a₁ a₂ b₁ b₂ c₁ c₂ A B ν₀ ν₁ : ℝ}
    (hA : 0 < A) (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hν₀ : ν₀ = a₂ / c₂) (hAeq : A = a₁ - a₂ * (c₁ / c₂))
    (hB₁ : b₁ + c₁ * ν₁ = B) (hB₂ : b₂ + c₂ * ν₁ = B)
    (hlin : (a₂ - 2 * c₂ * ν₀) * ν₁ - b₂ * ν₀ = A * ν₁) (ξ : ℝ) :
    Tendsto (fun τ ↦ (twoCompDLVWaveU A B ξ τ, twoCompDLVWaveV A B ν₀ ν₁ ξ τ))
      atTop (nhds (a₁ / b₁, 0)) := by
  have hlim := tendsto_twoCompDLVWave_atTop (B := B) (ν₀ := ν₀) (ν₁ := ν₁) hA ξ
  have hν₁ : ν₁ = -(a₂ * b₁) / (a₁ * c₂) := by
    have h0 : c₂ * ((a₂ - 2 * c₂ * ν₀) * ν₁ - b₂ * ν₀ - A * ν₁) = 0 := by
      rw [sub_eq_zero.mpr hlin, mul_zero]
    rw [hν₀, hAeq, show b₂ = b₁ + (c₁ - c₂) * ν₁ by linarith] at h0; field_simp [hc₂] at h0
    rw [eq_div_iff (mul_ne_zero ha₁ hc₂)]; linarith
  have hAB : A / B = a₁ / b₁ := by
    rw [show B = b₁ * A / a₁ by rw [← hB₁, hAeq, hν₁]; field_simp [hc₂, ha₁]; ring]
    field_simp [hb₁, ha₁, hA.ne']
  have hVlim : ν₀ + ν₁ * (A / B) = 0 := by rw [hAB, hν₀, hν₁]; field_simp [hc₂, ha₁, hb₁]; ring
  rwa [hVlim, hAB] at hlim

/-- Species-extinction limit under the ratio condition `max (b₁ / b₂) (c₁ / c₂) < a₁ / a₂`. -/
theorem tendsto_twoCompDLVWave_extinction_of_ratio {a₁ a₂ b₁ b₂ c₁ c₂ A B ν₀ ν₁ : ℝ}
    (ha₂ : 0 < a₂) (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hratio : max (b₁ / b₂) (c₁ / c₂) < a₁ / a₂)
    (hν₀ : ν₀ = a₂ / c₂) (hAeq : A = a₁ - a₂ * (c₁ / c₂))
    (hB₁ : b₁ + c₁ * ν₁ = B) (hB₂ : b₂ + c₂ * ν₁ = B)
    (hlin : (a₂ - 2 * c₂ * ν₀) * ν₁ - b₂ * ν₀ = A * ν₁) (ξ : ℝ) :
    Tendsto (fun τ ↦ (twoCompDLVWaveU A B ξ τ, twoCompDLVWaveV A B ν₀ ν₁ ξ τ))
      atTop (nhds (a₁ / b₁, 0)) := by
  have hmul : c₁ / c₂ * a₂ < a₁ := (lt_div_iff₀ ha₂).mp (max_lt_iff.mp hratio).2
  exact tendsto_twoCompDLVWave_case1_atTop (by linarith) ha₁ hb₁ hc₂ hν₀ hAeq hB₁ hB₂ hlin ξ

/-- Coexistence asymptotic limit as `τ → +∞` when `ν₀ = 0` and `a₁ = a₂ > 0`. -/
theorem tendsto_twoCompDLVWave_case2_atTop {a₁ b₁ b₂ c₁ c₂ B ν₁ : ℝ}
    (ha₁ : 0 < a₁) (hb₂ : b₂ ≠ 0) (hc₂ : c₂ ≠ 0) (hc : c₁ ≠ c₂)
    (hν₁ : ν₁ = (b₁ - b₂) / (c₂ - c₁)) (hB : B = (c₁ * b₂ - b₁ * c₂) / (c₁ - c₂))
    (hdet : c₁ / c₂ - b₁ / b₂ ≠ 0) (ξ : ℝ) :
    Tendsto (fun τ ↦ (twoCompDLVWaveU a₁ B ξ τ, twoCompDLVWaveV a₁ B 0 ν₁ ξ τ))
      atTop (nhds (a₁ * (c₁ / c₂ - 1) / (b₂ * (c₁ / c₂ - b₁ / b₂)),
        a₁ * (1 - b₁ / b₂) / (c₂ * (c₁ / c₂ - b₁ / b₂)))) := by
  have hlim := tendsto_twoCompDLVWave_atTop (B := B) (ν₀ := 0) (ν₁ := ν₁) ha₁ ξ
  have hc1 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
  have hnum_ne : c₁ * b₂ - b₁ * c₂ ≠ 0 := fun h0 ↦
    hdet (by rw [div_sub_div _ _ hc₂ hb₂, div_eq_zero_iff]; exact Or.inl (by linarith))
  have hB_ne : B ≠ 0 := by rw [hB]; exact div_ne_zero hnum_ne hc1
  have hUlim : a₁ / B = a₁ * (c₁ / c₂ - 1) / (b₂ * (c₁ / c₂ - b₁ / b₂)) := by
    rw [div_eq_div_iff hB_ne (mul_ne_zero hb₂ hdet), hB]; field_simp [hc1, hc₂, hb₂]
  have hVlim : 0 + ν₁ * (a₁ / B) = a₁ * (1 - b₁ / b₂) / (c₂ * (c₁ / c₂ - b₁ / b₂)) := by
    rw [hUlim, hν₁]; field_simp [sub_ne_zero.mpr hc.symm, hc₂, hb₂, hdet]; ring
  rwa [hVlim, hUlim] at hlim

/-- Coexistence limit and positivity under `(1 < b₁/b₂ ∧ c₁/c₂ < 1) ∨ (1 < c₁/c₂ ∧ b₁/b₂ < 1)`. -/
theorem tendsto_twoCompDLVWave_coexistence_of_ratio {a₁ b₁ b₂ c₁ c₂ B ν₁ : ℝ}
    (ha₁ : 0 < a₁) (hb₂ : 0 < b₂) (hc₂ : 0 < c₂)
    (hratio : (1 < b₁ / b₂ ∧ c₁ / c₂ < 1) ∨ (1 < c₁ / c₂ ∧ b₁ / b₂ < 1))
    (hν₁ : ν₁ = (b₁ - b₂) / (c₂ - c₁)) (hB : B = (c₁ * b₂ - b₁ * c₂) / (c₁ - c₂)) (ξ : ℝ) :
    Tendsto (fun τ ↦ (twoCompDLVWaveU a₁ B ξ τ, twoCompDLVWaveV a₁ B 0 ν₁ ξ τ))
      atTop (nhds (a₁ * (c₁ / c₂ - 1) / (b₂ * (c₁ / c₂ - b₁ / b₂)),
        a₁ * (1 - b₁ / b₂) / (c₂ * (c₁ / c₂ - b₁ / b₂)))) ∧
    0 < a₁ * (c₁ / c₂ - 1) / (b₂ * (c₁ / c₂ - b₁ / b₂)) ∧
    0 < a₁ * (1 - b₁ / b₂) / (c₂ * (c₁ / c₂ - b₁ / b₂)) := by
  have hc : c₁ ≠ c₂ := by
    rintro rfl; rw [div_self hc₂.ne'] at hratio
    rcases hratio with ⟨_, h⟩ | ⟨h, _⟩ <;> exact lt_irrefl 1 h
  have hdet : c₁ / c₂ - b₁ / b₂ ≠ 0 := by rcases hratio with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  refine ⟨tendsto_twoCompDLVWave_case2_atTop ha₁ hb₂.ne' hc₂.ne' hc hν₁ hB hdet ξ, ?_⟩
  rcases hratio with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha₁ (by linarith))
        (mul_neg_of_pos_of_neg hb₂ (by linarith)),
      div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha₁ (by linarith))
        (mul_neg_of_pos_of_neg hc₂ (by linarith))⟩
  · exact ⟨div_pos (mul_pos ha₁ (by linarith)) (mul_pos hb₂ (by linarith)),
      div_pos (mul_pos ha₁ (by linarith)) (mul_pos hc₂ (by linarith))⟩

/-! ### 2.2 The three-component diffusive Lotka-Volterra system -/

/-- Three-component diffusive Lotka--Volterra system on `ℝ × ℝ`. -/
def IsThreeCompDLVSol (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ e₁ e₂ e₃ : ℝ) (u v w : ℝ → ℝ → ℝ) : Prop :=
  ∀ ξ τ : ℝ, ∃ uξ uξξ vξ vξξ wξ wξξ : ℝ,
    HasDerivAt (fun x ↦ u x τ) uξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ u y τ) x) uξξ ξ ∧
    HasDerivAt (fun t ↦ u ξ t) (uξξ + u ξ τ * (a₁ - b₁ * u ξ τ - c₁ * v ξ τ - e₁ * w ξ τ)) τ ∧
    HasDerivAt (fun x ↦ v x τ) vξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ v y τ) x) vξξ ξ ∧
    HasDerivAt (fun t ↦ v ξ t) (vξξ + v ξ τ * (a₂ - b₂ * u ξ τ - c₂ * v ξ τ - e₂ * w ξ τ)) τ ∧
    HasDerivAt (fun x ↦ w x τ) wξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ w y τ) x) wξξ ξ ∧
    HasDerivAt (fun t ↦ w ξ t) (wξξ + w ξ τ * (a₃ - b₃ * u ξ τ - c₃ * v ξ τ - e₃ * w ξ τ)) τ
@[simp, grind =]
theorem isThreeCompDLVSol_iff {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ e₁ e₂ e₃ : ℝ} {u v w : ℝ → ℝ → ℝ} :
    IsThreeCompDLVSol a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ e₁ e₂ e₃ u v w ↔
      ∀ ξ τ : ℝ, ∃ uξ uξξ vξ vξξ wξ wξξ : ℝ,
        HasDerivAt (fun x ↦ u x τ) uξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ u y τ) x) uξξ ξ ∧
        HasDerivAt (fun t ↦ u ξ t) (uξξ + u ξ τ * (a₁ - b₁ * u ξ τ - c₁ * v ξ τ - e₁ * w ξ τ)) τ ∧
        HasDerivAt (fun x ↦ v x τ) vξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ v y τ) x) vξξ ξ ∧
        HasDerivAt (fun t ↦ v ξ t) (vξξ + v ξ τ * (a₂ - b₂ * u ξ τ - c₂ * v ξ τ - e₂ * w ξ τ)) τ ∧
        HasDerivAt (fun x ↦ w x τ) wξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ w y τ) x) wξξ ξ ∧
        HasDerivAt (fun t ↦ w ξ t)
          (wξξ + w ξ τ * (a₃ - b₃ * u ξ τ - c₃ * v ξ τ - e₃ * w ξ τ)) τ := by rfl

/-- Traveling-wave first component `u(ξ, τ)` for the three-component DLV system. -/
def threeCompDLVWaveU (a₁ θ ξ τ : ℝ) : ℝ := (2 + θ - a₁ / 4) * (1 - Real.tanh (ξ - θ * τ)) ^ 2
@[simp] theorem threeCompDLVWaveU_apply (a₁ θ ξ τ : ℝ) :
    threeCompDLVWaveU a₁ θ ξ τ = (2 + θ - a₁ / 4) * (1 - Real.tanh (ξ - θ * τ)) ^ 2 := by rfl

/-- Traveling-wave second component `v(ξ, τ)` for the three-component DLV system. -/
def threeCompDLVWaveV (a₁ θ ξ τ : ℝ) : ℝ := (a₁ / 4) * (1 + Real.tanh (ξ - θ * τ)) ^ 2
@[simp] theorem threeCompDLVWaveV_apply (a₁ θ ξ τ : ℝ) :
    threeCompDLVWaveV a₁ θ ξ τ = (a₁ / 4) * (1 + Real.tanh (ξ - θ * τ)) ^ 2 := by rfl

/-- Traveling-wave third component `w(ξ, τ)` for the three-component DLV system. -/
def threeCompDLVWaveW (a₁ θ ξ τ : ℝ) : ℝ := (a₁ - θ - 2) * (1 - Real.tanh (ξ - θ * τ))
@[simp] theorem threeCompDLVWaveW_apply (a₁ θ ξ τ : ℝ) :
    threeCompDLVWaveW a₁ θ ξ τ = (a₁ - θ - 2) * (1 - Real.tanh (ξ - θ * τ)) := by rfl

/-- Strict positivity of the three-component DLV traveling wave on `θ + 2 < a₁ < 4(θ + 2)`. -/
theorem threeCompDLVWave_pos {a₁ θ : ℝ} (hlo : θ + 2 < a₁) (hhi : a₁ < 4 * (θ + 2)) (ξ τ : ℝ) :
    0 < threeCompDLVWaveU a₁ θ ξ τ ∧ 0 < threeCompDLVWaveV a₁ θ ξ τ ∧
    0 < threeCompDLVWaveW a₁ θ ξ τ := by
  have h1m : 0 < 1 - Real.tanh (ξ - θ * τ) := sub_pos.mpr (Real.tanh_lt_one _)
  have h1p : 0 < 1 + Real.tanh (ξ - θ * τ) := by linarith [Real.neg_one_lt_tanh (ξ - θ * τ)]
  have ha₁ : 0 < a₁ := by linarith
  exact ⟨mul_pos (by linarith) (sq_pos_of_pos h1m), mul_pos (by positivity) (sq_pos_of_pos h1p),
    mul_pos (by linarith) h1m⟩

/-- Verification that `(threeCompDLVWaveU, threeCompDLVWaveV, threeCompDLVWaveW)` solves the
three-component DLV system under `a₁ ≠ 0`, `8 - a₁ + 4 * θ ≠ 0`, and `2 + θ - a₁ ≠ 0`. -/
theorem isThreeCompDLVSol_threeCompDLVWave {a₁ θ : ℝ}
    (ha₁ : a₁ ≠ 0) (hd1 : 8 - a₁ + 4 * θ ≠ 0) (hd2 : 2 + θ - a₁ ≠ 0) :
    IsThreeCompDLVSol a₁ a₁ a₁
      1 (-((a₁ - 24) / (8 - a₁ + 4 * θ))) (-((a₁ - 4 - 2 * θ) / (8 - a₁ + 4 * θ)))
      (-((4 * θ - a₁ - 16) / a₁)) 1 (-((2 * θ - a₁ - 4) / a₁))
      (-((a₁ - 4 - 2 * θ) / (2 + θ - a₁))) (-((a₁ - 4 + 2 * θ) / (2 + θ - a₁))) 1
      (threeCompDLVWaveU a₁ θ) (threeCompDLVWaveV a₁ θ) (threeCompDLVWaveW a₁ θ) := by
  intro ξ τ
  let α := 2 + θ - a₁ / 4; let β := a₁ / 4; let γ := a₁ - θ - 2; let T := Real.tanh (ξ - θ * τ)
  have hb₂_α : -((a₁ - 24) / (8 - a₁ + 4 * θ)) * α = -(a₁ - 24) / 4 := by
    rw [← neg_div, div_mul_eq_mul_div, div_eq_div_iff hd1 (by norm_num)]; dsimp [α]; ring
  have hb₃_α : -((a₁ - 4 - 2 * θ) / (8 - a₁ + 4 * θ)) * α = -(a₁ - 4 - 2 * θ) / 4 := by
    rw [← neg_div, div_mul_eq_mul_div, div_eq_div_iff hd1 (by norm_num)]; dsimp [α]; ring
  have hc₁_β : -((4 * θ - a₁ - 16) / a₁) * β = -(4 * θ - a₁ - 16) / 4 := by
    rw [← neg_div, div_mul_eq_mul_div, div_eq_div_iff ha₁ (by norm_num)]; dsimp [β]; ring
  have hc₃_β : -((2 * θ - a₁ - 4) / a₁) * β = -(2 * θ - a₁ - 4) / 4 := by
    rw [← neg_div, div_mul_eq_mul_div, div_eq_div_iff ha₁ (by norm_num)]; dsimp [β]; ring
  have he₁_γ : -((a₁ - 4 - 2 * θ) / (2 + θ - a₁)) * γ = a₁ - 4 - 2 * θ := by
    rw [← neg_div, div_mul_eq_mul_div, div_eq_iff hd2]; dsimp [γ]; ring
  have he₂_γ : -((a₁ - 4 + 2 * θ) / (2 + θ - a₁)) * γ = a₁ - 4 + 2 * θ := by
    rw [← neg_div, div_mul_eq_mul_div, div_eq_iff hd2]; dsimp [γ]; ring
  obtain ⟨hux, huxx, hut⟩ := hasDerivAt_one_sub_tanh_sq_lin 1 θ ξ τ
  obtain ⟨hvx, hvxx, hvt⟩ := hasDerivAt_one_add_tanh_sq_lin 1 θ ξ τ
  obtain ⟨hwx, hwxx, hwt⟩ := hasDerivAt_tanh_lin 1 θ 0 ξ τ
  simp only [one_mul, mul_one, one_pow, add_zero] at hux huxx hut hvx hvxx hvt hwx hwxx hwt
  refine ⟨α * (-2 * (1 - T) * (1 - T ^ 2)), α * (2 * (1 - T) ^ 2 * (1 + T) * (1 + 3 * T)),
    β * (2 * (1 + T) * (1 - T ^ 2)), β * (2 * (1 + T) ^ 2 * (1 - T) * (1 - 3 * T)),
    γ * (-(1 - T ^ 2)), -(γ * (-2 * T * (1 - T ^ 2))),
    hux.const_mul α, ?_, ?_, hvx.const_mul β, ?_, ?_, (hwx.const_sub 1).const_mul γ, ?_, ?_⟩
  · exact hasDerivAt_deriv_const_mul (c := α) (fun x ↦ by
      simpa only [one_mul, mul_one] using (hasDerivAt_one_sub_tanh_sq_lin 1 θ x τ).1) huxx
  · refine (hut.const_mul α).congr_deriv ?_
    change α * (2 * θ * (1 - T) ^ 2 * (1 + T)) = α * (2 * (1 - T) ^ 2 * (1 + T) * (1 + 3 * T)) +
      (α * (1 - T) ^ 2) * (a₁ - 1 * (α * (1 - T) ^ 2) - (-((4 * θ - a₁ - 16) / a₁)) *
        (β * (1 + T) ^ 2) - (-((a₁ - 4 - 2 * θ) / (2 + θ - a₁))) * (γ * (1 - T)))
    rw [← mul_assoc (-((4 * θ - a₁ - 16) / a₁)), ← mul_assoc (-((a₁ - 4 - 2 * θ) / (2 + θ - a₁))),
      hc₁_β, he₁_γ]; dsimp [α]; ring
  · exact hasDerivAt_deriv_const_mul (c := β) (fun x ↦ by
      simpa only [one_mul, mul_one] using (hasDerivAt_one_add_tanh_sq_lin 1 θ x τ).1) hvxx
  · refine (hvt.const_mul β).congr_deriv ?_
    change β * (-2 * θ * (1 + T) ^ 2 * (1 - T)) = β * (2 * (1 + T) ^ 2 * (1 - T) * (1 - 3 * T)) +
      (β * (1 + T) ^ 2) * (a₁ - (-((a₁ - 24) / (8 - a₁ + 4 * θ))) * (α * (1 - T) ^ 2) -
        1 * (β * (1 + T) ^ 2) - (-((a₁ - 4 + 2 * θ) / (2 + θ - a₁))) * (γ * (1 - T)))
    rw [← mul_assoc (-((a₁ - 24) / (8 - a₁ + 4 * θ))),
      ← mul_assoc (-((a₁ - 4 + 2 * θ) / (2 + θ - a₁))), hb₂_α, he₂_γ]; dsimp [β]; ring
  · rw [show (fun y ↦ threeCompDLVWaveW a₁ θ y τ) = fun y ↦ γ - γ * Real.tanh (y - θ * τ) from
      funext fun y ↦ by dsimp [threeCompDLVWaveW, γ]; ring]
    exact hasDerivAt_deriv_const_sub_const_mul (b := γ) (c := γ) (fun x ↦ by
      simpa only [one_mul, add_zero] using (hasDerivAt_tanh_lin 1 θ 0 x τ).1) hwxx
  · refine ((hwt.const_sub 1).const_mul γ).congr_deriv ?_
    change γ * (-(-θ * (1 - T ^ 2))) = -(γ * (-2 * T * (1 - T ^ 2))) +
      (γ * (1 - T)) * (a₁ - (-((a₁ - 4 - 2 * θ) / (8 - a₁ + 4 * θ))) * (α * (1 - T) ^ 2) -
        (-((2 * θ - a₁ - 4) / a₁)) * (β * (1 + T) ^ 2) - 1 * (γ * (1 - T)))
    rw [← mul_assoc (-((a₁ - 4 - 2 * θ) / (8 - a₁ + 4 * θ))),
      ← mul_assoc (-((2 * θ - a₁ - 4) / a₁)), hb₃_α, hc₃_β]; dsimp [γ]; ring

/-- On `θ + 2 < a₁ < 4(θ + 2)`, the three-component DLV traveling wave solves the PDE system. -/
theorem isThreeCompDLVSol_threeCompDLVWave_of_pos_bounds {a₁ θ : ℝ}
    (hlo : θ + 2 < a₁) (hhi : a₁ < 4 * (θ + 2)) :
    IsThreeCompDLVSol a₁ a₁ a₁
      1 (-((a₁ - 24) / (8 - a₁ + 4 * θ))) (-((a₁ - 4 - 2 * θ) / (8 - a₁ + 4 * θ)))
      (-((4 * θ - a₁ - 16) / a₁)) 1 (-((2 * θ - a₁ - 4) / a₁))
      (-((a₁ - 4 - 2 * θ) / (2 + θ - a₁))) (-((a₁ - 4 + 2 * θ) / (2 + θ - a₁))) 1
      (threeCompDLVWaveU a₁ θ) (threeCompDLVWaveV a₁ θ) (threeCompDLVWaveW a₁ θ) :=
  isThreeCompDLVSol_threeCompDLVWave (by linarith) (by linarith) (by linarith)

/-! ### 2.3 The Gray-Scott model -/

/-- Classical Gray--Scott reaction-diffusion system on `ℝ × ℝ`. -/
def IsGrayScottSol (b₁ b₂ : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ ξ τ : ℝ, ∃ uξ uξξ vξ vξξ : ℝ,
    HasDerivAt (fun x ↦ u x τ) uξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ u y τ) x) uξξ ξ ∧
    HasDerivAt (fun t ↦ u ξ t) (uξξ - u ξ τ * v ξ τ ^ 2 + b₁ * (1 - u ξ τ)) τ ∧
    HasDerivAt (fun x ↦ v x τ) vξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ v y τ) x) vξξ ξ ∧
    HasDerivAt (fun t ↦ v ξ t) (vξξ + u ξ τ * v ξ τ ^ 2 - b₁ * v ξ τ + b₂) τ
@[simp, grind =] theorem isGrayScottSol_iff {b₁ b₂ : ℝ} {u v : ℝ → ℝ → ℝ} :
    IsGrayScottSol b₁ b₂ u v ↔ ∀ ξ τ : ℝ, ∃ uξ uξξ vξ vξξ : ℝ,
      HasDerivAt (fun x ↦ u x τ) uξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ u y τ) x) uξξ ξ ∧
      HasDerivAt (fun t ↦ u ξ t) (uξξ - u ξ τ * v ξ τ ^ 2 + b₁ * (1 - u ξ τ)) τ ∧
      HasDerivAt (fun x ↦ v x τ) vξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ v y τ) x) vξξ ξ ∧
      HasDerivAt (fun t ↦ v ξ t) (vξξ + u ξ τ * v ξ τ ^ 2 - b₁ * v ξ τ + b₂) τ := by rfl

/-- Wave speed `θ = \sqrt{2}(1 - 3\sqrt{1 - 4b₁}) / 4` for the Gray--Scott traveling wave. -/
def grayScottTheta (b₁ : ℝ) : ℝ := Real.sqrt 2 * (1 - 3 * Real.sqrt (1 - 4 * b₁)) / 4
@[simp] theorem grayScottTheta_apply (b₁ : ℝ) :
    grayScottTheta b₁ = Real.sqrt 2 * (1 - 3 * Real.sqrt (1 - 4 * b₁)) / 4 := by rfl

/-- Explicit Gray--Scott traveling-wave first component `u(ξ, τ)`. -/
def grayScottWaveU (b₁ ξ τ : ℝ) : ℝ :=
  (3 - Real.sqrt (1 - 4 * b₁)) / 4 - (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
    Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) * (ξ - grayScottTheta b₁ * τ))
@[simp] theorem grayScottWaveU_apply (b₁ ξ τ : ℝ) :
    grayScottWaveU b₁ ξ τ = (3 - Real.sqrt (1 - 4 * b₁)) / 4 -
      (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
        Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) *
          (ξ - grayScottTheta b₁ * τ)) := by rfl

/-- Explicit Gray--Scott traveling-wave second component `v(ξ, τ)`. -/
def grayScottWaveV (b₁ ξ τ : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 4 * b₁)) / 4 + (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
    Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) * (ξ - grayScottTheta b₁ * τ))
@[simp] theorem grayScottWaveV_apply (b₁ ξ τ : ℝ) :
    grayScottWaveV b₁ ξ τ = (1 + Real.sqrt (1 - 4 * b₁)) / 4 +
      (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
        Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) *
          (ξ - grayScottTheta b₁ * τ)) := by rfl

/-- `(grayScottWaveU b₁, grayScottWaveV b₁)` solves the Gray--Scott system when `b₁ ≤ 1 / 4`. -/
theorem isGrayScottSol_grayScottWave {b₁ : ℝ} (hb₁ : b₁ ≤ 1 / 4) :
    IsGrayScottSol b₁ 0 (grayScottWaveU b₁) (grayScottWaveV b₁) := by
  intro ξ τ
  let s := Real.sqrt (1 - 4 * b₁)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - 4 * b₁ := Real.sq_sqrt (by linarith)
  have hr1 : Real.sqrt (2 + 2 * s - 4 * b₁) = 1 + s := by
    rw [show 2 + 2 * s - 4 * b₁ = (1 + s) ^ 2 by linarith [hs2], Real.sqrt_sq (by linarith)]
  have hr2 : Real.sqrt (1 + s - 2 * b₁) = (1 + s) / Real.sqrt 2 := by
    rw [show 1 + s - 2 * b₁ = ((1 + s) / Real.sqrt 2) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith [hs2], Real.sqrt_sq (by positivity)]
  let p := (1 + s) / 4; let k := (1 + s) / (4 * Real.sqrt 2)
  let ω := k * grayScottTheta b₁; let T := Real.tanh (k * ξ - ω * τ)
  have hk2 : k ^ 2 = (1 + s) ^ 2 / 32 := by
    dsimp [k]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hω_eq : ω = (1 + s) * (1 - 3 * s) / 16 := by dsimp [ω, k, grayScottTheta]; field_simp; ring
  have harg : ∀ x t, (1 + s) / Real.sqrt 2 / 4 * (x - grayScottTheta b₁ * t) = k * x - ω * t :=
    fun x t ↦ by dsimp [k, ω]; ring
  have hu_eq : ∀ x t, grayScottWaveU b₁ x t = (1 - p) - p * Real.tanh (k * x - ω * t) := by
    intro x t; simp only [grayScottWaveU_apply]; change (3 - s) / 4 -
      Real.sqrt (2 + 2 * s - 4 * b₁) / 4 *
        Real.tanh (Real.sqrt (1 + s - 2 * b₁) / 4 * (x - grayScottTheta b₁ * t)) = _
    rw [hr1, hr2, harg]; dsimp [p]; ring
  have hv_eq : ∀ x t, grayScottWaveV b₁ x t = p + p * Real.tanh (k * x - ω * t) := by
    intro x t; simp only [grayScottWaveV_apply]; change (1 + s) / 4 +
      Real.sqrt (2 + 2 * s - 4 * b₁) / 4 *
        Real.tanh (Real.sqrt (1 + s - 2 * b₁) / 4 * (x - grayScottTheta b₁ * t)) = _
    rw [hr1, hr2, harg]
  obtain ⟨hTx, hTxx, hTt⟩ := hasDerivAt_tanh_lin k ω 0 ξ τ; simp only [add_zero] at hTx hTxx hTt
  have hb1' : b₁ = (1 - s ^ 2) / 4 := by linarith
  refine ⟨-(p * (k * (1 - T ^ 2))), -(p * (-2 * k ^ 2 * T * (1 - T ^ 2))),
    p * (k * (1 - T ^ 2)), p * (-2 * k ^ 2 * T * (1 - T ^ 2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [hu_eq]; exact (hTx.const_mul p).const_sub (1 - p)
  · simp_rw [hu_eq]; exact hasDerivAt_deriv_const_sub_const_mul (b := 1 - p) (c := p)
      (fun x ↦ by simpa only [add_zero] using (hasDerivAt_tanh_lin k ω 0 x τ).1) hTxx
  · simp_rw [hu_eq, hv_eq]; refine ((hTt.const_mul p).const_sub (1 - p)).congr_deriv ?_
    change -(p * (-ω * (1 - T ^ 2))) = -(p * (-2 * k ^ 2 * T * (1 - T ^ 2))) -
      ((1 - p) - p * T) * (p + p * T) ^ 2 + b₁ * (1 - ((1 - p) - p * T))
    rw [hω_eq, hk2, hb1']; dsimp [p]; ring
  · simp_rw [hv_eq]; exact (hTx.const_mul p).const_add p
  · simp_rw [hv_eq]; exact hasDerivAt_deriv_const_add_const_mul (b := p) (c := p)
      (fun x ↦ by simpa only [add_zero] using (hasDerivAt_tanh_lin k ω 0 x τ).1) hTxx
  · simp_rw [hu_eq, hv_eq]; refine ((hTt.const_mul p).const_add p).congr_deriv ?_
    change p * (-ω * (1 - T ^ 2)) = p * (-2 * k ^ 2 * T * (1 - T ^ 2)) +
      ((1 - p) - p * T) * (p + p * T) ^ 2 - b₁ * (p + p * T) + 0
    rw [hω_eq, hk2, hb1']; dsimp [p]; ring

/-! ### 2.4 The coupled Burgers system -/

/-- Constant-coefficient coupled Burgers system on `ℝ × ℝ` with `(u v)_ξ = u_ξ v + u v_ξ`. -/
def IsCoupledBurgersSol (b₁ b₂ c₁ c₂ : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ ξ τ : ℝ, ∃ uξ uξξ vξ vξξ : ℝ,
    HasDerivAt (fun x ↦ u x τ) uξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ u y τ) x) uξξ ξ ∧
    HasDerivAt (fun t ↦ u ξ t) (uξξ - b₁ * u ξ τ * uξ - c₁ * (uξ * v ξ τ + u ξ τ * vξ)) τ ∧
    HasDerivAt (fun x ↦ v x τ) vξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ v y τ) x) vξξ ξ ∧
    HasDerivAt (fun t ↦ v ξ t) (vξξ - b₂ * v ξ τ * vξ - c₂ * (uξ * v ξ τ + u ξ τ * vξ)) τ
@[simp, grind =] theorem isCoupledBurgersSol_iff {b₁ b₂ c₁ c₂ : ℝ} {u v : ℝ → ℝ → ℝ} :
    IsCoupledBurgersSol b₁ b₂ c₁ c₂ u v ↔ ∀ ξ τ : ℝ, ∃ uξ uξξ vξ vξξ : ℝ,
      HasDerivAt (fun x ↦ u x τ) uξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ u y τ) x) uξξ ξ ∧
      HasDerivAt (fun t ↦ u ξ t) (uξξ - b₁ * u ξ τ * uξ - c₁ * (uξ * v ξ τ + u ξ τ * vξ)) τ ∧
      HasDerivAt (fun x ↦ v x τ) vξ ξ ∧ HasDerivAt (fun x ↦ deriv (fun y ↦ v y τ) x) vξξ ξ ∧
      HasDerivAt (fun t ↦ v ξ t)
        (vξξ - b₂ * v ξ τ * vξ - c₂ * (uξ * v ξ τ + u ξ τ * vξ)) τ := by rfl

/-- Coefficient factor `2 c₁ - 1 / (4 c₁ c₂) - 1` in the coupled Burgers traveling wave. -/
def coupledBurgersAlpha (c₁ c₂ : ℝ) : ℝ := 2 * c₁ - 1 / (4 * c₁ * c₂) - 1
@[simp] theorem coupledBurgersAlpha_apply (c₁ c₂ : ℝ) :
    coupledBurgersAlpha c₁ c₂ = 2 * c₁ - 1 / (4 * c₁ * c₂) - 1 := by rfl

/-- Traveling-wave first component `u(ξ, τ)` for the coupled Burgers system. -/
def coupledBurgersWaveU (c₁ c₂ A B ξ τ : ℝ) : ℝ :=
  B - 2 * A * coupledBurgersAlpha c₁ c₂ * Real.tanh (A * (20 * ξ - 10 - 2 * A * τ))
@[simp] theorem coupledBurgersWaveU_apply (c₁ c₂ A B ξ τ : ℝ) :
    coupledBurgersWaveU c₁ c₂ A B ξ τ =
      B - 2 * A * coupledBurgersAlpha c₁ c₂ * Real.tanh (A * (20 * ξ - 10 - 2 * A * τ)) := by rfl

/-- Traveling-wave second component `v(ξ, τ)` for the coupled Burgers system. -/
def coupledBurgersWaveV (c₁ c₂ A B ξ τ : ℝ) : ℝ :=
  B * coupledBurgersAlpha c₁ c₂ * Real.tanh (A * (20 * ξ - 10 - 2 * A * τ))
@[simp] theorem coupledBurgersWaveV_apply (c₁ c₂ A B ξ τ : ℝ) :
    coupledBurgersWaveV c₁ c₂ A B ξ τ =
      B * coupledBurgersAlpha c₁ c₂ * Real.tanh (A * (20 * ξ - 10 - 2 * A * τ)) := by rfl

/-- Verification that `(coupledBurgersWaveU, coupledBurgersWaveV)` solves coupled Burgers under
the four polynomial compatibility conditions between `(A, B)` and `(b₁, b₂, c₁, c₂)`. -/
theorem isCoupledBurgersSol_coupledBurgersWave {b₁ b₂ c₁ c₂ A B : ℝ}
    (hc₁ : A * coupledBurgersAlpha c₁ c₂ * (5 * B * (2 * b₁ * A - c₁ * B) - A ^ 2) = 0)
    (hc₂ : A ^ 2 * coupledBurgersAlpha c₁ c₂ *
      (20 * A - b₁ * A * coupledBurgersAlpha c₁ c₂ + c₁ * B * coupledBurgersAlpha c₁ c₂) = 0)
    (hc₃ : A * B * coupledBurgersAlpha c₁ c₂ * (10 * c₂ * B - A) = 0)
    (hc₄ : A * B * coupledBurgersAlpha c₁ c₂ *
      (40 * A + b₂ * B * coupledBurgersAlpha c₁ c₂ - 4 * c₂ * A * coupledBurgersAlpha c₁ c₂) = 0) :
    IsCoupledBurgersSol b₁ b₂ c₁ c₂
      (coupledBurgersWaveU c₁ c₂ A B) (coupledBurgersWaveV c₁ c₂ A B) := by
  intro ξ τ
  let α := coupledBurgersAlpha c₁ c₂; let k := 20 * A; let ω := 2 * A ^ 2
  let c₀ := -10 * A; let T := Real.tanh (k * ξ - ω * τ + c₀)
  have hu_eq : ∀ x t, coupledBurgersWaveU c₁ c₂ A B x t =
      B - (2 * A * α) * Real.tanh (k * x - ω * t + c₀) :=
    fun x t ↦ by dsimp [coupledBurgersWaveU, α, k, ω, c₀]; ring_nf
  have hv_eq : ∀ x t, coupledBurgersWaveV c₁ c₂ A B x t =
      (B * α) * Real.tanh (k * x - ω * t + c₀) :=
    fun x t ↦ by dsimp [coupledBurgersWaveV, α, k, ω, c₀]; ring_nf
  obtain ⟨hTx, hTxx, hTt⟩ := hasDerivAt_tanh_lin k ω c₀ ξ τ
  refine ⟨-(2 * A * α * (k * (1 - T ^ 2))), -(2 * A * α * (-2 * k ^ 2 * T * (1 - T ^ 2))),
    B * α * (k * (1 - T ^ 2)), B * α * (-2 * k ^ 2 * T * (1 - T ^ 2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [hu_eq]; exact (hTx.const_mul (2 * A * α)).const_sub B
  · simp_rw [hu_eq]; exact hasDerivAt_deriv_const_sub_const_mul (b := B) (c := 2 * A * α)
      (fun x ↦ (hasDerivAt_tanh_lin k ω c₀ x τ).1) hTxx
  · simp_rw [hu_eq, hv_eq]; refine ((hTt.const_mul (2 * A * α)).const_sub B).congr_deriv ?_
    dsimp [k, ω, c₀, T]; rw [← sub_eq_zero]
    refine Eq.trans (b := -(4 * (1 - T ^ 2) * (A * α * (5 * B * (2 * b₁ * A - c₁ * B) - A ^ 2))) -
      80 * T * (1 - T ^ 2) * (A ^ 2 * α * (20 * A - b₁ * A * α + c₁ * B * α))) (by ring) ?_
    dsimp [α]; rw [hc₁, hc₂]; ring
  · simp_rw [hv_eq]; exact hTx.const_mul (B * α)
  · simp_rw [hv_eq]
    exact hasDerivAt_deriv_const_mul (c := B * α) (fun x ↦ (hasDerivAt_tanh_lin k ω c₀ x τ).1) hTxx
  · simp_rw [hu_eq, hv_eq]; refine (hTt.const_mul (B * α)).congr_deriv ?_
    dsimp [k, ω, c₀, T]; rw [← sub_eq_zero]
    refine Eq.trans (b := 2 * (1 - T ^ 2) * (A * B * α * (10 * c₂ * B - A)) +
      20 * T * (1 - T ^ 2) * (A * B * α * (40 * A + b₂ * B * α - 4 * c₂ * A * α))) (by ring) ?_
    dsimp [α]; rw [hc₃, hc₄]; ring

/-- Non-degenerate existence of `(b₁, b₂, c₁, c₂, A, B)` with `A ≠ 0`, `B ≠ 0`, `1 < B`,
`coupledBurgersAlpha c₁ c₂ ≠ 0`, and `A = 4*c₁*c₂ - 1/(4*c₁) - 2` solving coupled Burgers. -/
theorem exists_coupledBurgersWave_params :
    ∃ b₁ b₂ c₁ c₂ A B : ℝ, A ≠ 0 ∧ B ≠ 0 ∧ 1 < B ∧ coupledBurgersAlpha c₁ c₂ ≠ 0 ∧
      A = 4 * c₁ * c₂ - 1 / (4 * c₁) - 2 ∧
      IsCoupledBurgersSol b₁ b₂ c₁ c₂
        (coupledBurgersWaveU c₁ c₂ A B) (coupledBurgersWaveV c₁ c₂ A B) := by
  let g : ℝ → ℝ := fun c₁ ↦ (80 - c₁) * (16 * c₁ ^ 2 - 8 * c₁ - 1) - 6400 * c₁
  have hg_cont : ContinuousOn g (Set.Icc 5 6) :=
    ((((continuous_const.sub continuous_id).mul
      ((((continuous_id.pow 2).const_mul 16).sub (continuous_id.const_mul 8)).sub
        continuous_const)).sub (continuous_id.const_mul 6400))).continuousOn
  obtain ⟨c₁, ⟨hc5, _⟩, hgc₁⟩ := intermediate_value_Icc (by norm_num : (5 : ℝ) ≤ 6) hg_cont
    (by dsimp [g]; norm_num : (0 : ℝ) ∈ Set.Icc (g 5) (g 6))
  have hc₁_ne : c₁ ≠ 0 := by linarith
  let c₂ : ℝ := 2; let α := coupledBurgersAlpha c₁ c₂
  have h80_α : (80 - c₁) * α = 800 := by
    dsimp [α, coupledBurgersAlpha, c₂]; field_simp [hc₁_ne]; dsimp [g] at hgc₁; linarith
  have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h80_α; norm_num at h80_α
  let A : ℝ := 4 * c₁ * c₂ - 1 / (4 * c₁) - 2
  have hinv_le : 1 / (4 * c₁) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hA_ne : A ≠ 0 := (show 0 < A by dsimp [A, c₂]; linarith).ne'
  let B : ℝ := A / 20; let b₁ : ℝ := (80 + c₁) / 40; let b₂ : ℝ := 160 - 800 / α
  refine ⟨b₁, b₂, c₁, c₂, A, B, hA_ne, div_ne_zero hA_ne (by norm_num),
    by dsimp [B, A, c₂]; linarith, hα_ne, rfl,
    isCoupledBurgersSol_coupledBurgersWave (by dsimp [B, b₁]; ring) ?_ (by dsimp [B, c₂]; ring) ?_⟩
  · have h2 : 20 * A - b₁ * A * α + c₁ * B * α = (A / 40) * (800 - (80 - c₁) * α) := by
      dsimp [B, b₁]; ring
    change A ^ 2 * α * (20 * A - b₁ * A * α + c₁ * B * α) = 0; rw [h2, h80_α]; ring
  · change A * B * α * (40 * A + b₂ * B * α - 4 * c₂ * A * α) = 0
    dsimp [B, b₂, c₂]; field_simp [hα_ne]; ring

/-- Counterexample showing that unconstrained parameters (`b₁ = 2, b₂ = 1, c₁ = 2, c₂ = 2, B = 1,
A = 111 / 8`) fail to solve the coupled Burgers system. -/
theorem not_isCoupledBurgersSol_unconstrained :
    ¬ IsCoupledBurgersSol 2 1 2 2
      (coupledBurgersWaveU 2 2 (111 / 8) 1) (coupledBurgersWaveV 2 2 (111 / 8) 1) := by
  intro hsol
  let α := coupledBurgersAlpha 2 2; let k : ℝ := 20 * (111 / 8)
  let ω : ℝ := 2 * (111 / 8) ^ 2; let c₀ : ℝ := -10 * (111 / 8)
  have hu_eq : ∀ x t, coupledBurgersWaveU 2 2 (111 / 8) 1 x t =
      1 - (2 * (111 / 8) * α) * Real.tanh (k * x - ω * t + c₀) :=
    fun x t ↦ by dsimp [coupledBurgersWaveU, α, k, ω, c₀]; ring_nf
  have hv_eq : ∀ x t, coupledBurgersWaveV 2 2 (111 / 8) 1 x t =
      (1 * α) * Real.tanh (k * x - ω * t + c₀) :=
    fun x t ↦ by dsimp [coupledBurgersWaveV, α, k, ω, c₀]; ring_nf
  obtain ⟨uξ, _, vξ, vξξ, hux, _, _, hvx, hvxx, hvt⟩ := hsol (1 / 2) 0
  obtain ⟨hTx, hTxx, hTt⟩ := hasDerivAt_tanh_lin k ω c₀ (1 / 2) 0
  have huξ_eq := hux.unique (by
    simp_rw [hu_eq]; exact (hTx.const_mul (2 * (111 / 8) * α)).const_sub 1)
  have hvξ_eq := hvx.unique (by simp_rw [hv_eq]; exact hTx.const_mul (1 * α))
  have hvξξ_eq := hvxx.unique (by
    simp_rw [hv_eq]
    exact hasDerivAt_deriv_const_mul (c := 1 * α)
      (fun x ↦ (hasDerivAt_tanh_lin k ω c₀ x 0).1) hTxx)
  have hvt_eq := hvt.unique (by simp_rw [hv_eq]; exact hTt.const_mul (1 * α))
  rw [huξ_eq, hvξ_eq, hvξξ_eq] at hvt_eq
  dsimp [coupledBurgersWaveU, coupledBurgersWaveV, α, coupledBurgersAlpha, k, ω, c₀] at hvt_eq
  have hzero : (111 / 8 : ℝ) * (20 * (1 / 2) - 10 - 2 * (111 / 8) * 0) = 0 := by norm_num
  have hzero2 : 20 * (111 / 8 : ℝ) * (1 / 2) - 2 * (111 / 8) ^ 2 * 0 + -10 * (111 / 8) = 0 := by
    norm_num
  rw [hzero, hzero2, Real.tanh_zero] at hvt_eq; norm_num at hvt_eq

end Papers.arxiv_2406_17690
