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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Variable-Coefficient Gray--Scott and Coupled Burgers Examples

This module formalizes Sections 3.3 and 3.4 (Examples 3.3.1, 3.3.2, 3.4.1, and 3.4.2) of Escorcia
and Suazo (`arXiv:2406.17690v1`) under standard Lean axioms, verifying the Riccati and reduced
Riccati solutions, closed-form explicit solutions via the similarity transformations of Section 3,
non-degenerate existence of compatible coupled Burgers waves, and counterexamples documenting
printed source discrepancies.

## Main declarations & source correspondence

- Example 3.3.1 (--, ): `ex331Psi`, `ex331Phi`,
  `isRiccatiSystemOn_ex331`, `isGenGrayScottSolOn_ex331`.
- Example 3.3.2 (--, ): `ex332Psi`, `ex332Phi`,
  `isRiccatiSystemOn_ex332`, `isGenGrayScottSolOn_ex332`, `not_isGenGrayScottSolOn_ex332_printed`.
- Example 3.4.1 (--, ): `ex341Psi`, `ex341Phi`,
  `isReducedRiccatiSystemOn_ex341`, `isGenCoupledBurgersSolOn_ex341`,
  `isGenCoupledBurgersSolOn_ex341_wave`, `exists_isGenCoupledBurgersSolOn_ex341_wave`,
  `not_isGenCoupledBurgersSolOn_ex341_fig7`.
- Example 3.4.2 (--, ): `cos_sin_pos`, `ex342Psi`,
  `ex342Phi`, `isReducedRiccatiSystemOn_ex342`, `isGenCoupledBurgersSolOn_ex342`,
  `isGenCoupledBurgersSolOn_ex342_wave`, `exists_isGenCoupledBurgersSolOn_ex342_wave`,
  `not_isGenCoupledBurgersSolOn_ex342_fig8`, `not_isGenCoupledBurgersSolOn_ex342_printed`.

## Formalization Notes

- Example 3.3.2 (, `Manuscript.tex` line 786): the printed second equation contains
  `+ b₁ sech^9 t exp(-(x - cosh t)^2)` (`M₂ = M₁`, corresponding to `b₂ = b₁`), whereas the
  displayed traveling wave uses `b₂ = 0` ( caption);
  `not_isGenGrayScottSolOn_ex332_printed` proves that the printed `M₂ = M₁` system fails at
  `(cosh 1, 1)` for `b₁ = 1/8`, while `isGenGrayScottSolOn_ex332` proves the repaired `M₂ = 0`
  system.
- Examples 3.4.1 and 3.4.2 (, line 849; , line 866): the illustrated
  parameter tuples `b₁ = 2, b₂ = 1, c₁ = c₂ = 2` with `(A, B) = (-111/8, -1)` and `(111/8, 1)`
  violate the constant-coefficient coupled Burgers wave compatibility equations
  (`not_isGenCoupledBurgersSolOn_ex341_fig7`, `not_isGenCoupledBurgersSolOn_ex342_fig8`), whereas
  compatible parameter tuples exist non-degenerately (`exists_isGenCoupledBurgersSolOn_ex341_wave`,
  `exists_isGenCoupledBurgersSolOn_ex342_wave`).
- Example 3.4.2 (`Manuscript.tex` line 901): the displayed formula for `φ` omits the factor `B`
  present in Section 2.4 and Example 3.4.1 (line 878). Restoring `B` yields
  solutions (`isGenCoupledBurgersSolOn_ex342_wave`), while omitting `B` fails even for compatible
  parameters with `1 < B` (`not_isGenCoupledBurgersSolOn_ex342_printed`).
-/

public section
noncomputable section

namespace Papers.arxiv_2406_17690

/-! ### Private calculus and Burgers-residual helpers -/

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

private theorem hasDerivAt_deriv_const_mul {f f' : ℝ → ℝ} {c f'' ξ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hderiv : HasDerivAt (deriv f) f'' ξ) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ c * f y) x) (c * f'') ξ := by
  rw [show (fun x ↦ deriv (fun y ↦ c * f y) x) = fun x ↦ c * deriv f x from
    funext fun x ↦ by rw [(hf x).deriv, ((hf x).const_mul c).deriv]]; exact hderiv.const_mul c

private theorem hasDerivAt_deriv_const_sub_const_mul {f f' : ℝ → ℝ} {b c f'' ξ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hderiv : HasDerivAt (deriv f) f'' ξ) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ b - c * f y) x) (-(c * f'')) ξ := by
  rw [show (fun x ↦ deriv (fun y ↦ b - c * f y) x) = fun x ↦ -(c * deriv f x) from
    funext fun x ↦ by rw [(hf x).deriv, (((hf x).const_mul c).const_sub b).deriv]]
  exact (hderiv.const_mul c).neg

private theorem hasDerivAt_coupledBurgersWaveU (c₁ c₂ A B ξ τ : ℝ) :
    let α := coupledBurgersAlpha c₁ c₂
    let T := Real.tanh (A * (20 * ξ - 10 - 2 * A * τ))
    HasDerivAt (fun x ↦ coupledBurgersWaveU c₁ c₂ A B x τ)
      (-(2 * A * α * (20 * A * (1 - T ^ 2)))) ξ ∧
    HasDerivAt (fun x ↦ deriv (fun y ↦ coupledBurgersWaveU c₁ c₂ A B y τ) x)
      (-(2 * A * α * (-2 * (20 * A) ^ 2 * T * (1 - T ^ 2)))) ξ ∧
    HasDerivAt (fun t ↦ coupledBurgersWaveU c₁ c₂ A B ξ t)
      (-(2 * A * α * (-(2 * A ^ 2) * (1 - T ^ 2)))) τ := by
  let α := coupledBurgersAlpha c₁ c₂; let k := 20 * A; let ω := 2 * A ^ 2; let c₀ := -10 * A
  have hu_eq : ∀ x t, coupledBurgersWaveU c₁ c₂ A B x t =
      B - (2 * A * α) * Real.tanh (k * x - ω * t + c₀) := fun x t ↦ by
    rw [coupledBurgersWaveU_apply]; exact congrArg (fun z ↦ B - 2 * A * α * Real.tanh z) (by ring)
  have harg : k * ξ - ω * τ + c₀ = A * (20 * ξ - 10 - 2 * A * τ) := by dsimp [k, ω, c₀]; ring
  obtain ⟨hTx, hTxx, hTt⟩ := hasDerivAt_tanh_lin k ω c₀ ξ τ
  rw [harg] at hTx hTxx hTt
  simp_rw [hu_eq]
  exact ⟨(hTx.const_mul (2 * A * α)).const_sub B,
    hasDerivAt_deriv_const_sub_const_mul (b := B) (c := 2 * A * α)
      (fun x ↦ (hasDerivAt_tanh_lin k ω c₀ x τ).1) hTxx,
    (hTt.const_mul (2 * A * α)).const_sub B⟩

private theorem hasDerivAt_coupledBurgersWaveV (c₁ c₂ A B ξ τ : ℝ) :
    let α := coupledBurgersAlpha c₁ c₂
    let T := Real.tanh (A * (20 * ξ - 10 - 2 * A * τ))
    HasDerivAt (fun x ↦ coupledBurgersWaveV c₁ c₂ A B x τ)
      (B * α * (20 * A * (1 - T ^ 2))) ξ ∧
    HasDerivAt (fun x ↦ deriv (fun y ↦ coupledBurgersWaveV c₁ c₂ A B y τ) x)
      (B * α * (-2 * (20 * A) ^ 2 * T * (1 - T ^ 2))) ξ ∧
    HasDerivAt (fun t ↦ coupledBurgersWaveV c₁ c₂ A B ξ t)
      (B * α * (-(2 * A ^ 2) * (1 - T ^ 2))) τ := by
  let α := coupledBurgersAlpha c₁ c₂; let k := 20 * A; let ω := 2 * A ^ 2; let c₀ := -10 * A
  have hv_eq : ∀ x t, coupledBurgersWaveV c₁ c₂ A B x t =
      (B * α) * Real.tanh (k * x - ω * t + c₀) := fun x t ↦ by
    rw [coupledBurgersWaveV_apply]; exact congrArg (fun z ↦ B * α * Real.tanh z) (by ring)
  have harg : k * ξ - ω * τ + c₀ = A * (20 * ξ - 10 - 2 * A * τ) := by dsimp [k, ω, c₀]; ring
  obtain ⟨hTx, hTxx, hTt⟩ := hasDerivAt_tanh_lin k ω c₀ ξ τ
  rw [harg] at hTx hTxx hTt; simp_rw [hv_eq]
  exact ⟨hTx.const_mul (B * α), hasDerivAt_deriv_const_mul (c := B * α)
      (fun x ↦ (hasDerivAt_tanh_lin k ω c₀ x τ).1) hTxx, hTt.const_mul (B * α)⟩

private theorem residual_of_isGenCoupledBurgersSolOn_v
    {a c g β ε γ : ℝ → ℝ} {b₁ b₂ c₁ c₂ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hric : IsReducedRiccatiSystemOn a c g β γ ε Set.univ)
    (hsol : IsGenCoupledBurgersSolOn a c g b₁ b₂ c₁ c₂
      (burgersSimilarityTransform β ε γ u) (burgersSimilarityTransform β ε γ v) Set.univ)
    (hv : Differentiable ℝ (Function.uncurry v)) {x t uξ vξ vξξ vτ : ℝ}
    (huξ : HasDerivAt (fun y ↦ u y (γ t)) uξ (β t * x + ε t))
    (hvξ : HasDerivAt (fun y ↦ v y (γ t)) vξ (β t * x + ε t))
    (hvξξ : HasDerivAt (fun y ↦ deriv (fun z ↦ v z (γ t)) y) vξξ (β t * x + ε t))
    (hvτ : HasDerivAt (fun s ↦ v (β t * x + ε t) s) vτ (γ t)) :
    a t * β t ^ 3 * (vτ - (vξξ - b₂ * v (β t * x + ε t) (γ t) * vξ -
      c₂ * (uξ * v (β t * x + ε t) (γ t) + u (β t * x + ε t) (γ t) * vξ))) = 0 := by
  rw [isGenCoupledBurgersSolOn_iff] at hsol; rw [isReducedRiccatiSystemOn_iff] at hric
  obtain ⟨_, _, _, _, hψx, _, _, hφx, hφxx, hφt⟩ := hsol x t (Set.mem_univ t)
  obtain ⟨hβ, hγ, hε⟩ := hric t (Set.mem_univ t)
  have hv_diff : ∀ y, DifferentiableAt ℝ (fun z ↦ v z (γ t)) y := fun y ↦
    (hv (y, γ t)).comp (f := fun z : ℝ ↦ (z, γ t)) y
      (differentiableAt_id.prodMk (differentiableAt_const (γ t)))
  have hφt' := hasDerivWithinAt_burgersSimilarityTransform_t hβ hε hγ
    (hv (β t * x + ε t, γ t)) hvξ hvτ
  have e4 := (hasDerivWithinAt_univ.mp hφt).unique (hasDerivWithinAt_univ.mp hφt')
  rw [hψx.unique (hasDerivAt_burgersSimilarityTransform_x (ε := ε) huξ),
    hφx.unique (hasDerivAt_burgersSimilarityTransform_x (ε := ε) hvξ),
    hφxx.unique (hasDerivAt_deriv_burgersSimilarityTransform_x (ε := ε) hv_diff hvξξ),
    burgersSimilarityTransform_apply, burgersSimilarityTransform_apply] at e4
  linear_combination -e4

private theorem residual_of_isGenCoupledBurgersSolOn_u
    {a c g β ε γ : ℝ → ℝ} {b₁ b₂ c₁ c₂ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hric : IsReducedRiccatiSystemOn a c g β γ ε Set.univ)
    (hsol : IsGenCoupledBurgersSolOn a c g b₁ b₂ c₁ c₂
      (burgersSimilarityTransform β ε γ u) (burgersSimilarityTransform β ε γ v) Set.univ)
    (hu : Differentiable ℝ (Function.uncurry u)) {x t uξ uξξ uτ vξ : ℝ}
    (huξ : HasDerivAt (fun y ↦ u y (γ t)) uξ (β t * x + ε t))
    (huξξ : HasDerivAt (fun y ↦ deriv (fun z ↦ u z (γ t)) y) uξξ (β t * x + ε t))
    (huτ : HasDerivAt (fun s ↦ u (β t * x + ε t) s) uτ (γ t))
    (hvξ : HasDerivAt (fun y ↦ v y (γ t)) vξ (β t * x + ε t)) :
    a t * β t ^ 3 * (uτ - (uξξ - b₁ * u (β t * x + ε t) (γ t) * uξ -
      c₁ * (uξ * v (β t * x + ε t) (γ t) + u (β t * x + ε t) (γ t) * vξ))) = 0 := by
  rw [isGenCoupledBurgersSolOn_iff] at hsol; rw [isReducedRiccatiSystemOn_iff] at hric
  obtain ⟨_, _, _, _, hψx, hψxx, hψt, hφx, _, _⟩ := hsol x t (Set.mem_univ t)
  obtain ⟨hβ, hγ, hε⟩ := hric t (Set.mem_univ t)
  have hu_diff : ∀ y, DifferentiableAt ℝ (fun z ↦ u z (γ t)) y := fun y ↦
    (hu (y, γ t)).comp (f := fun z : ℝ ↦ (z, γ t)) y
      (differentiableAt_id.prodMk (differentiableAt_const (γ t)))
  have hψt' := hasDerivWithinAt_burgersSimilarityTransform_t hβ hε hγ
    (hu (β t * x + ε t, γ t)) huξ huτ
  have e4 := (hasDerivWithinAt_univ.mp hψt).unique (hasDerivWithinAt_univ.mp hψt')
  rw [hψx.unique (hasDerivAt_burgersSimilarityTransform_x (ε := ε) huξ),
    hψxx.unique (hasDerivAt_deriv_burgersSimilarityTransform_x (ε := ε) hu_diff huξξ),
    hφx.unique (hasDerivAt_burgersSimilarityTransform_x (ε := ε) hvξ),
    burgersSimilarityTransform_apply, burgersSimilarityTransform_apply] at e4
  linear_combination -e4

/-! ### 3.3.1 Constant diffusivity and exponential interaction growth -/

/-- Closed-form first component `ψ(x, t)` for Example 3.3.1. -/
def ex331Psi (b₁ x t : ℝ) : ℝ :=
  Real.exp (-x ^ 2 + Real.cos t) *
    ((3 - Real.sqrt (1 - 4 * b₁)) / 4 -
      (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
        Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) *
          (x - grayScottTheta b₁ * t)))
/-- Pointwise evaluation of `ex331Psi`. -/
@[simp] theorem ex331Psi_apply (b₁ x t : ℝ) :
    ex331Psi b₁ x t = Real.exp (-x ^ 2 + Real.cos t) *
      ((3 - Real.sqrt (1 - 4 * b₁)) / 4 -
        (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
          Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) *
            (x - grayScottTheta b₁ * t))) := by rfl

/-- Closed-form second component `φ(x, t)` for Example 3.3.1. -/
def ex331Phi (b₁ x t : ℝ) : ℝ :=
  Real.exp (-x ^ 2 + Real.cos t) *
    ((1 + Real.sqrt (1 - 4 * b₁)) / 4 +
      (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
        Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) *
          (x - grayScottTheta b₁ * t)))
/-- Pointwise evaluation of `ex331Phi`. -/
@[simp] theorem ex331Phi_apply (b₁ x t : ℝ) :
    ex331Phi b₁ x t = Real.exp (-x ^ 2 + Real.cos t) *
      ((1 + Real.sqrt (1 - 4 * b₁)) / 4 +
        (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
          Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) *
            (x - grayScottTheta b₁ * t))) := by rfl

private theorem inv_sqrt_exp_neg_two_cos (t : ℝ) :
    1 / Real.sqrt (Real.exp (-2 * Real.cos t)) = Real.exp (Real.cos t) := by
  have hsq : Real.exp (-2 * Real.cos t) = Real.exp (-Real.cos t) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq, Real.sqrt_sq (Real.exp_pos _).le, Real.exp_neg, one_div, inv_inv]

/-- Explicit Riccati system solution on `Set.univ` for Example 3.3.1. -/
theorem isRiccatiSystemOn_ex331 :
    IsRiccatiSystemOn (fun _ ↦ 1) (fun _ ↦ -4) (fun _ ↦ 4) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ -1) (fun _ ↦ 1) id (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Set.univ := by
  rw [isRiccatiSystemOn_iff]; intro t _
  have hc (r : ℝ) : HasDerivWithinAt (fun _ : ℝ ↦ r) 0 Set.univ t :=
    hasDerivWithinAt_const t Set.univ r
  exact ⟨(hc (-1)).congr_deriv (by ring), (hc 1).congr_deriv (by ring),
    (hasDerivWithinAt_id t Set.univ).congr_deriv (by ring), (hc 0).congr_deriv (by ring),
    (hc 0).congr_deriv (by ring), (hc 0).congr_deriv (by ring)⟩

/-- For all `b₁ ≤ 1 / 4`, `(ex331Psi b₁, ex331Phi b₁)` solves the generalized Gray--Scott system
of Example 3.3.1 on `ℝ × ℝ`. -/
theorem isGenGrayScottSolOn_ex331 {b₁ : ℝ} (hb₁ : b₁ ≤ 1 / 4) :
    IsGenGrayScottSolOn (fun _ ↦ 1) (fun _ ↦ -4) (fun _ ↦ 4)
      (fun t ↦ 2 - Real.sin t) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ -b₁)
      (fun x t ↦ Real.exp (2 * x ^ 2 - 2 * Real.cos t))
      (fun x t ↦ b₁ * Real.exp (-x ^ 2 + Real.cos t)) (fun _ _ ↦ 0)
      (ex331Psi b₁) (ex331Phi b₁) Set.univ := by
  have hpsi : ex331Psi b₁ = similarityTransform (fun t ↦ Real.exp (-2 * Real.cos t))
      (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) id
      (grayScottWaveU b₁) := by
    ext x t
    rw [ex331Psi_apply, similarityTransform_apply, grayScottWaveU_apply, inv_sqrt_exp_neg_two_cos]
    simp only [one_mul, add_zero, zero_mul, id_eq, ← Real.exp_add]; congr 2; ring
  have hphi : ex331Phi b₁ = similarityTransform (fun t ↦ Real.exp (-2 * Real.cos t))
      (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) id
      (grayScottWaveV b₁) := by
    ext x t
    rw [ex331Phi_apply, similarityTransform_apply, grayScottWaveV_apply, inv_sqrt_exp_neg_two_cos]
    simp only [one_mul, add_zero, zero_mul, id_eq, ← Real.exp_add]; congr 2; ring
  rw [hpsi, hphi]
  refine isGenGrayScottSolOn_similarityTransform (isGrayScottSol_grayScottWave hb₁)
    (differentiable_uncurry_grayScottWaveU b₁) (differentiable_uncurry_grayScottWaveV b₁)
    isRiccatiSystemOn_ex331 (fun t _ ↦ Real.exp_pos _) (fun t _ ↦ ?_)
    (fun x t _ ↦ ?_) (fun t _ ↦ by ring) (fun x t _ ↦ ?_) (fun _ _ _ ↦ by ring)
  · exact ((((Real.hasDerivAt_cos t).const_mul (-2)).exp).congr_deriv
      (by ring)).hasDerivWithinAt (s := Set.univ)
  · simp only [one_mul, one_pow, zero_mul, add_zero, ← Real.exp_add]; ring_nf
  · rw [inv_sqrt_exp_neg_two_cos, mul_one, one_pow, mul_one, mul_assoc, ← Real.exp_add]
    congr 2; ring

/-! ### 3.3.2 `tanh`-type diffusivity and exponential interaction growth -/

/-- Closed-form first component `ψ(x, t)` for Example 3.3.2. -/
def ex332Psi (b₁ x t : ℝ) : ℝ :=
  (Real.cosh t)⁻¹ * Real.exp (-(x - Real.cosh t) ^ 2) *
    ((3 - Real.sqrt (1 - 4 * b₁)) / 4 -
      (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
        Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) *
          ((x * (Real.cosh t)⁻¹ ^ 4 - (1 / 3) * (Real.cosh t)⁻¹ ^ 3) -
            grayScottTheta b₁ * (-(1 / 8) * (Real.cosh t)⁻¹ ^ 8))))
/-- Pointwise evaluation of `ex332Psi`. -/
@[simp] theorem ex332Psi_apply (b₁ x t : ℝ) :
    ex332Psi b₁ x t = (Real.cosh t)⁻¹ * Real.exp (-(x - Real.cosh t) ^ 2) *
      ((3 - Real.sqrt (1 - 4 * b₁)) / 4 -
        (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
          Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) *
            ((x * (Real.cosh t)⁻¹ ^ 4 - (1 / 3) * (Real.cosh t)⁻¹ ^ 3) -
              grayScottTheta b₁ * (-(1 / 8) * (Real.cosh t)⁻¹ ^ 8)))) := by rfl

/-- Closed-form second component `φ(x, t)` for Example 3.3.2. -/
def ex332Phi (b₁ x t : ℝ) : ℝ :=
  (Real.cosh t)⁻¹ * Real.exp (-(x - Real.cosh t) ^ 2) *
    ((1 + Real.sqrt (1 - 4 * b₁)) / 4 +
      (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
        Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) *
          ((x * (Real.cosh t)⁻¹ ^ 4 - (1 / 3) * (Real.cosh t)⁻¹ ^ 3) -
            grayScottTheta b₁ * (-(1 / 8) * (Real.cosh t)⁻¹ ^ 8))))
/-- Pointwise evaluation of `ex332Phi`. -/
@[simp] theorem ex332Phi_apply (b₁ x t : ℝ) :
    ex332Phi b₁ x t = (Real.cosh t)⁻¹ * Real.exp (-(x - Real.cosh t) ^ 2) *
      ((1 + Real.sqrt (1 - 4 * b₁)) / 4 +
        (Real.sqrt (2 + 2 * Real.sqrt (1 - 4 * b₁) - 4 * b₁) / 4) *
          Real.tanh ((Real.sqrt (1 + Real.sqrt (1 - 4 * b₁) - 2 * b₁) / 4) *
            ((x * (Real.cosh t)⁻¹ ^ 4 - (1 / 3) * (Real.cosh t)⁻¹ ^ 3) -
              grayScottTheta b₁ * (-(1 / 8) * (Real.cosh t)⁻¹ ^ 8)))) := by rfl

/-- Explicit Riccati system solution on `Set.univ` for Example 3.3.2. -/
theorem isRiccatiSystemOn_ex332 :
    IsRiccatiSystemOn Real.tanh (fun t ↦ 4 * Real.tanh t) (fun _ ↦ 0)
      (fun t ↦ 4 * Real.sinh t) (fun t ↦ 3 * Real.sinh t)
      (fun _ ↦ -1) (fun t ↦ (Real.cosh t)⁻¹ ^ 4) (fun t ↦ -(1 / 8) * (Real.cosh t)⁻¹ ^ 8)
      (fun t ↦ 2 * Real.cosh t) (fun t ↦ -(1 / 3) * (Real.cosh t)⁻¹ ^ 3)
      (fun t ↦ -(Real.cosh t) ^ 2) Set.univ := by
  rw [isRiccatiSystemOn_iff]
  intro t _
  have hinv := Real.hasDerivAt_inv_cosh t
  have hcosh := Real.hasDerivAt_cosh t
  have hne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  refine ⟨(hasDerivWithinAt_const t Set.univ (-1 : ℝ)).congr_deriv (by ring),
    ((hinv.pow 4).congr_deriv (by simp; ring)).hasDerivWithinAt (s := Set.univ),
    (((hinv.pow 8).const_mul (-(1 / 8))).congr_deriv (by simp; ring)).hasDerivWithinAt
      (s := Set.univ),
    ((hcosh.const_mul 2).congr_deriv (by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hne]; ring)).hasDerivWithinAt (s := Set.univ),
    (((hinv.pow 3).const_mul (-(1 / 3))).congr_deriv (by
      simp only [Nat.add_one_sub_one, Real.tanh_eq_sinh_div_cosh, inv_eq_one_div]
      field_simp [hne]; ring)).hasDerivWithinAt (s := Set.univ),
    (((hcosh.pow 2).neg).congr_deriv (by
      simp only [Nat.add_one_sub_one, pow_one, Real.tanh_eq_sinh_div_cosh]
      field_simp [hne]; ring)).hasDerivWithinAt (s := Set.univ)⟩

/-- For all `b₁ ≤ 1 / 4`, `(ex332Psi b₁, ex332Phi b₁)` solves the repaired generalized Gray--Scott
system of Example 3.3.2 with `M₂ = 0` (`b₂ = 0`) on `ℝ × ℝ`. -/
theorem isGenGrayScottSolOn_ex332 {b₁ : ℝ} (hb₁ : b₁ ≤ 1 / 4) :
    IsGenGrayScottSolOn Real.tanh (fun t ↦ 4 * Real.tanh t) (fun _ ↦ 0) Real.tanh
      (fun t ↦ 4 * Real.sinh t) (fun t ↦ 3 * Real.sinh t)
      (fun t ↦ -b₁ * Real.tanh t * (Real.cosh t)⁻¹ ^ 8)
      (fun x t ↦ Real.tanh t * (Real.cosh t)⁻¹ ^ 6 * Real.exp (2 * (x - Real.cosh t) ^ 2))
      (fun x t ↦ b₁ * Real.tanh t * (Real.cosh t)⁻¹ ^ 9 * Real.exp (-(x - Real.cosh t) ^ 2))
      (fun _ _ ↦ 0) (ex332Psi b₁) (ex332Phi b₁) Set.univ := by
  have h1 (x t : ℝ) : -1 * x ^ 2 + 2 * Real.cosh t * x + -Real.cosh t ^ 2 =
      -(x - Real.cosh t) ^ 2 := by ring
  have h2 (x t : ℝ) : (Real.cosh t)⁻¹ ^ 4 * x + -(1 / 3) * (Real.cosh t)⁻¹ ^ 3 -
      grayScottTheta b₁ * (-(1 / 8) * (Real.cosh t)⁻¹ ^ 8) =
      x * (Real.cosh t)⁻¹ ^ 4 - (1 / 3) * (Real.cosh t)⁻¹ ^ 3 -
      grayScottTheta b₁ * (-(1 / 8) * (Real.cosh t)⁻¹ ^ 8) := by ring
  have hpsi : ex332Psi b₁ = similarityTransform (fun t ↦ Real.cosh t ^ 2)
      (fun _ ↦ -1) (fun t ↦ 2 * Real.cosh t) (fun t ↦ -Real.cosh t ^ 2)
      (fun t ↦ (Real.cosh t)⁻¹ ^ 4) (fun t ↦ -(1 / 3) * (Real.cosh t)⁻¹ ^ 3)
      (fun t ↦ -(1 / 8) * (Real.cosh t)⁻¹ ^ 8) (grayScottWaveU b₁) := by
    ext x t; rw [ex332Psi_apply, similarityTransform_apply, grayScottWaveU_apply,
      Real.sqrt_sq (Real.cosh_pos t).le, one_div (Real.cosh t), h1, h2]
  have hphi : ex332Phi b₁ = similarityTransform (fun t ↦ Real.cosh t ^ 2)
      (fun _ ↦ -1) (fun t ↦ 2 * Real.cosh t) (fun t ↦ -Real.cosh t ^ 2)
      (fun t ↦ (Real.cosh t)⁻¹ ^ 4) (fun t ↦ -(1 / 3) * (Real.cosh t)⁻¹ ^ 3)
      (fun t ↦ -(1 / 8) * (Real.cosh t)⁻¹ ^ 8) (grayScottWaveV b₁) := by
    ext x t; rw [ex332Phi_apply, similarityTransform_apply, grayScottWaveV_apply,
      Real.sqrt_sq (Real.cosh_pos t).le, one_div (Real.cosh t), h1, h2]
  rw [hpsi, hphi]
  refine isGenGrayScottSolOn_similarityTransform (isGrayScottSol_grayScottWave hb₁)
    (differentiable_uncurry_grayScottWaveU b₁) (differentiable_uncurry_grayScottWaveV b₁)
    isRiccatiSystemOn_ex332 (fun t _ ↦ sq_pos_of_pos (Real.cosh_pos t)) (fun t _ ↦ ?_)
    (fun x t _ ↦ ?_) (fun t _ ↦ by ring) (fun x t _ ↦ ?_) (fun _ _ _ ↦ by ring)
  · refine (((Real.hasDerivAt_cosh t).pow 2).congr_deriv ?_).hasDerivWithinAt (s := Set.univ)
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos t).ne']; ring
  · rw [show -2 * (-1 * x ^ 2 + 2 * Real.cosh t * x + -Real.cosh t ^ 2) =
        2 * (x - Real.cosh t) ^ 2 by ring]
    field_simp [(Real.cosh_pos t).ne']
  · rw [Real.sqrt_sq (Real.cosh_pos t).le, one_div, h1]; ring

/-- Counterexample showing that the printed second PDE of Example 3.3.2 with `M₂ = M₁` fails
at `(x, t) = (Real.cosh 1, 1)` for `b₁ = 1 / 8`. -/
theorem not_isGenGrayScottSolOn_ex332_printed :
    ¬ IsGenGrayScottSolOn Real.tanh (fun t ↦ 4 * Real.tanh t) (fun _ ↦ 0) Real.tanh
      (fun t ↦ 4 * Real.sinh t) (fun t ↦ 3 * Real.sinh t)
      (fun t ↦ -(1 / 8 : ℝ) * Real.tanh t * (Real.cosh t)⁻¹ ^ 8)
      (fun x t ↦ Real.tanh t * (Real.cosh t)⁻¹ ^ 6 * Real.exp (2 * (x - Real.cosh t) ^ 2))
      (fun x t ↦ (1 / 8 : ℝ) * Real.tanh t * (Real.cosh t)⁻¹ ^ 9 *
        Real.exp (-(x - Real.cosh t) ^ 2))
      (fun x t ↦ (1 / 8 : ℝ) * Real.tanh t * (Real.cosh t)⁻¹ ^ 9 *
        Real.exp (-(x - Real.cosh t) ^ 2))
      (ex332Psi (1 / 8)) (ex332Phi (1 / 8)) Set.univ := by
  intro hprinted
  have hrep := isGenGrayScottSolOn_ex332 (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
  rw [isGenGrayScottSolOn_iff] at hprinted hrep
  obtain ⟨_, _, φx₁, φxx₁, _, _, _, hφx₁, hφxx₁, hφt₁⟩ := hprinted (Real.cosh 1) 1 (Set.mem_univ 1)
  obtain ⟨_, _, φx₂, φxx₂, _, _, _, hφx₂, hφxx₂, hφt₂⟩ := hrep (Real.cosh 1) 1 (Set.mem_univ 1)
  have hφt_eq := (hasDerivWithinAt_univ.mp hφt₁).unique (hasDerivWithinAt_univ.mp hφt₂)
  rw [hφx₁.unique hφx₂, hφxx₁.unique hφxx₂] at hφt_eq
  have htanh1 : 0 < Real.tanh 1 := by
    rw [← Real.tanh_zero]; exact Real.tanh_lt_tanh_iff.mpr one_pos
  have hpos : 0 < (1 / 8 : ℝ) * Real.tanh 1 * (Real.cosh 1)⁻¹ ^ 9 *
      Real.exp (-(Real.cosh 1 - Real.cosh 1) ^ 2) := by have := Real.cosh_pos 1; positivity
  linarith

/-! ### 3.4.1 Periodic diffusivity and interaction terms -/

/-- Closed-form first component `ψ(x, t)` for Example 3.4.1. -/
def ex341Psi (c₁ c₂ A B β₀ γ₀ ε₀ x t : ℝ) : ℝ :=
  β₀ * Real.exp (Real.sin t) *
    (B - 2 * A * coupledBurgersAlpha c₁ c₂ *
      Real.tanh (A * (20 * (β₀ * Real.exp (Real.sin t) * (x - 1) + β₀ + ε₀) - 10 -
        2 * A * (t + γ₀))))
/-- Pointwise evaluation of `ex341Psi`. -/
@[simp] theorem ex341Psi_apply (c₁ c₂ A B β₀ γ₀ ε₀ x t : ℝ) :
    ex341Psi c₁ c₂ A B β₀ γ₀ ε₀ x t = β₀ * Real.exp (Real.sin t) *
      (B - 2 * A * coupledBurgersAlpha c₁ c₂ *
        Real.tanh (A * (20 * (β₀ * Real.exp (Real.sin t) * (x - 1) + β₀ + ε₀) - 10 -
          2 * A * (t + γ₀)))) := by rfl

/-- Closed-form second component `φ(x, t)` for Example 3.4.1. -/
def ex341Phi (c₁ c₂ A B β₀ γ₀ ε₀ x t : ℝ) : ℝ :=
  β₀ * B * Real.exp (Real.sin t) * coupledBurgersAlpha c₁ c₂ *
    Real.tanh (A * (20 * (β₀ * Real.exp (Real.sin t) * (x - 1) + β₀ + ε₀) - 10 -
      2 * A * (t + γ₀)))
/-- Pointwise evaluation of `ex341Phi`. -/
@[simp] theorem ex341Phi_apply (c₁ c₂ A B β₀ γ₀ ε₀ x t : ℝ) :
    ex341Phi c₁ c₂ A B β₀ γ₀ ε₀ x t =
      β₀ * B * Real.exp (Real.sin t) * coupledBurgersAlpha c₁ c₂ *
        Real.tanh (A * (20 * (β₀ * Real.exp (Real.sin t) * (x - 1) + β₀ + ε₀) - 10 -
          2 * A * (t + γ₀))) := by rfl

private theorem ex341Psi_eq_transform (c₁ c₂ A B β₀ γ₀ ε₀ : ℝ) :
    ex341Psi c₁ c₂ A B β₀ γ₀ ε₀ = burgersSimilarityTransform (fun t ↦ β₀ * Real.exp (Real.sin t))
      (fun t ↦ ε₀ - β₀ * (Real.exp (Real.sin t) - 1)) (fun t ↦ t + γ₀)
      (coupledBurgersWaveU c₁ c₂ A B) := by
  ext x t
  rw [ex341Psi_apply, burgersSimilarityTransform_apply, coupledBurgersWaveU_apply]
  congr 4; ring

private theorem ex341Phi_eq_transform (c₁ c₂ A B β₀ γ₀ ε₀ : ℝ) :
    ex341Phi c₁ c₂ A B β₀ γ₀ ε₀ = burgersSimilarityTransform (fun t ↦ β₀ * Real.exp (Real.sin t))
      (fun t ↦ ε₀ - β₀ * (Real.exp (Real.sin t) - 1)) (fun t ↦ t + γ₀)
      (coupledBurgersWaveV c₁ c₂ A B) := by
  ext x t
  rw [ex341Phi_apply, burgersSimilarityTransform_apply, coupledBurgersWaveV_apply,
    show A * (20 * (β₀ * Real.exp (Real.sin t) * (x - 1) + β₀ + ε₀) - 10 - 2 * A * (t + γ₀)) =
      A * (20 * (β₀ * Real.exp (Real.sin t) * x + (ε₀ - β₀ * (Real.exp (Real.sin t) - 1))) -
        10 - 2 * A * (t + γ₀)) by ring]
  ring

/-- Explicit reduced Riccati system solution on `Set.univ` for Example 3.4.1 (`β₀ ≠ 0`). -/
theorem isReducedRiccatiSystemOn_ex341 {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (γ₀ ε₀ : ℝ) :
    IsReducedRiccatiSystemOn (fun t ↦ β₀⁻¹ ^ 2 * Real.exp (-2 * Real.sin t)) Real.cos Real.cos
      (fun t ↦ β₀ * Real.exp (Real.sin t)) (fun t ↦ t + γ₀)
      (fun t ↦ ε₀ - β₀ * (Real.exp (Real.sin t) - 1)) Set.univ := by
  rw [isReducedRiccatiSystemOn_iff]
  intro t _
  have hexp := (Real.hasDerivAt_sin t).exp
  refine ⟨((hexp.const_mul β₀).congr_deriv (by ring)).hasDerivWithinAt (s := Set.univ),
    (((hasDerivAt_id t).add_const γ₀).congr_deriv ?_).hasDerivWithinAt (s := Set.univ),
    ((((hexp.sub_const 1).const_mul β₀).const_sub ε₀).congr_deriv (by ring)).hasDerivWithinAt
      (s := Set.univ)⟩
  have he : Real.exp (-2 * Real.sin t) * Real.exp (Real.sin t) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add,
      show -2 * Real.sin t + (Real.sin t + Real.sin t) = 0 by ring, Real.exp_zero]
  have hb : β₀⁻¹ ^ 2 * β₀ ^ 2 = 1 := by field_simp [hβ₀]
  have h1 : (1 : ℝ) = (β₀⁻¹ ^ 2 * β₀ ^ 2) *
      (Real.exp (-2 * Real.sin t) * Real.exp (Real.sin t) ^ 2) := by rw [hb, he, mul_one]
  linear_combination h1

/-- Any jointly differentiable solution `(u, v)` of the constant-coefficient coupled Burgers system
transforms into a solution of Example 3.4.1 on `ℝ × ℝ` (`β₀ ≠ 0`). -/
theorem isGenCoupledBurgersSolOn_ex341 {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (γ₀ ε₀ : ℝ)
    {b₁ b₂ c₁ c₂ : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsCoupledBurgersSol b₁ b₂ c₁ c₂ u v)
    (hu : Differentiable ℝ (Function.uncurry u)) (hv : Differentiable ℝ (Function.uncurry v)) :
    IsGenCoupledBurgersSolOn (fun t ↦ β₀⁻¹ ^ 2 * Real.exp (-2 * Real.sin t)) Real.cos Real.cos
      b₁ b₂ c₁ c₂
      (burgersSimilarityTransform (fun t ↦ β₀ * Real.exp (Real.sin t))
        (fun t ↦ ε₀ - β₀ * (Real.exp (Real.sin t) - 1)) (fun t ↦ t + γ₀) u)
      (burgersSimilarityTransform (fun t ↦ β₀ * Real.exp (Real.sin t))
        (fun t ↦ ε₀ - β₀ * (Real.exp (Real.sin t) - 1)) (fun t ↦ t + γ₀) v) Set.univ :=
  isGenCoupledBurgersSolOn_burgersSimilarityTransform hsol hu hv
    (isReducedRiccatiSystemOn_ex341 hβ₀ γ₀ ε₀)

/-- `(ex341Psi, ex341Phi)` solves Example 3.4.1 on `ℝ × ℝ` under `β₀ ≠ 0` and the four
constant-coefficient coupled Burgers compatibility polynomials. -/
theorem isGenCoupledBurgersSolOn_ex341_wave {b₁ b₂ c₁ c₂ A B β₀ : ℝ} (hβ₀ : β₀ ≠ 0)
    (γ₀ ε₀ : ℝ)
    (hc₁ : A * coupledBurgersAlpha c₁ c₂ * (5 * B * (2 * b₁ * A - c₁ * B) - A ^ 2) = 0)
    (hc₂ : A ^ 2 * coupledBurgersAlpha c₁ c₂ *
      (20 * A - b₁ * A * coupledBurgersAlpha c₁ c₂ + c₁ * B * coupledBurgersAlpha c₁ c₂) = 0)
    (hc₃ : A * B * coupledBurgersAlpha c₁ c₂ * (10 * c₂ * B - A) = 0)
    (hc₄ : A * B * coupledBurgersAlpha c₁ c₂ *
      (40 * A + b₂ * B * coupledBurgersAlpha c₁ c₂ - 4 * c₂ * A * coupledBurgersAlpha c₁ c₂) =
        0) :
    IsGenCoupledBurgersSolOn (fun t ↦ β₀⁻¹ ^ 2 * Real.exp (-2 * Real.sin t)) Real.cos Real.cos
      b₁ b₂ c₁ c₂ (ex341Psi c₁ c₂ A B β₀ γ₀ ε₀) (ex341Phi c₁ c₂ A B β₀ γ₀ ε₀) Set.univ := by
  rw [ex341Psi_eq_transform, ex341Phi_eq_transform]
  exact isGenCoupledBurgersSolOn_ex341 hβ₀ γ₀ ε₀
    (isCoupledBurgersSol_coupledBurgersWave hc₁ hc₂ hc₃ hc₄)
    (differentiable_uncurry_coupledBurgersWaveU c₁ c₂ A B)
    (differentiable_uncurry_coupledBurgersWaveV c₁ c₂ A B)

/-- Non-degenerate existence of compatible parameters solving Example 3.4.1 via
`ex341Psi` and `ex341Phi` whenever `β₀ ≠ 0`. -/
theorem exists_isGenCoupledBurgersSolOn_ex341_wave {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (γ₀ ε₀ : ℝ) :
    ∃ b₁ b₂ c₁ c₂ A B : ℝ, A ≠ 0 ∧ B ≠ 0 ∧ 1 < B ∧ coupledBurgersAlpha c₁ c₂ ≠ 0 ∧
      A = 4 * c₁ * c₂ - 1 / (4 * c₁) - 2 ∧
      IsGenCoupledBurgersSolOn (fun t ↦ β₀⁻¹ ^ 2 * Real.exp (-2 * Real.sin t)) Real.cos Real.cos
        b₁ b₂ c₁ c₂ (ex341Psi c₁ c₂ A B β₀ γ₀ ε₀) (ex341Phi c₁ c₂ A B β₀ γ₀ ε₀) Set.univ := by
  obtain ⟨b₁, b₂, c₁, c₂, A, B, hA, hB, hB1, hα, hAeq, hsol⟩ := exists_coupledBurgersWave_params
  refine ⟨b₁, b₂, c₁, c₂, A, B, hA, hB, hB1, hα, hAeq, ?_⟩
  rw [ex341Psi_eq_transform, ex341Phi_eq_transform]
  exact isGenCoupledBurgersSolOn_ex341 hβ₀ γ₀ ε₀ hsol
    (differentiable_uncurry_coupledBurgersWaveU c₁ c₂ A B)
    (differentiable_uncurry_coupledBurgersWaveV c₁ c₂ A B)

/-- Counterexample showing that the Figure 7 parameters (`b₁ = 2, b₂ = 1, c₁ = c₂ = 2,
A = -111 / 8, B = -1, β₀ = 1, γ₀ = 0, ε₀ = 0`) fail Example 3.4.1 at `(x, t) = (1 / 2, 0)`. -/
theorem not_isGenCoupledBurgersSolOn_ex341_fig7 :
    ¬ IsGenCoupledBurgersSolOn (fun t ↦ (1 : ℝ)⁻¹ ^ 2 * Real.exp (-2 * Real.sin t))
      Real.cos Real.cos 2 1 2 2
      (ex341Psi 2 2 (-111 / 8) (-1) 1 0 0) (ex341Phi 2 2 (-111 / 8) (-1) 1 0 0) Set.univ := by
  intro hsol
  rw [ex341Psi_eq_transform, ex341Phi_eq_transform] at hsol
  have hβ0 : (1 : ℝ) * Real.exp (Real.sin 0) * (1 / 2) +
      (0 - 1 * (Real.exp (Real.sin 0) - 1)) = 1 / 2 := by simp
  have hγ0 : (0 : ℝ) + 0 = 0 := by norm_num
  obtain ⟨huξ, _, _⟩ := hasDerivAt_coupledBurgersWaveU 2 2 (-111 / 8) (-1) (1 / 2) 0
  obtain ⟨hvξ, hvξξ, hvτ⟩ := hasDerivAt_coupledBurgersWaveV 2 2 (-111 / 8) (-1) (1 / 2) 0
  have hres := residual_of_isGenCoupledBurgersSolOn_v
    (isReducedRiccatiSystemOn_ex341 one_ne_zero 0 0) hsol
    (differentiable_uncurry_coupledBurgersWaveV 2 2 (-111 / 8) (-1)) (x := 1 / 2) (t := 0)
    (by rw [hβ0, hγ0]; exact huξ) (by rw [hβ0, hγ0]; exact hvξ)
    (by rw [hβ0, hγ0]; exact hvξξ) (by rw [hβ0, hγ0]; exact hvτ)
  rw [hβ0, hγ0, coupledBurgersWaveU_apply, coupledBurgersWaveV_apply, coupledBurgersAlpha_apply,
    Real.sin_zero, Real.exp_zero] at hres
  rw [show (-111 / 8 : ℝ) * (20 * (1 / 2) - 10 - 2 * (-111 / 8) * 0) = 0 by norm_num,
    Real.tanh_zero] at hres
  norm_num at hres

/-! ### 3.4.2 Diffusivity and interaction terms with exponential growth -/

/-- Strict positivity of `cos (sin t)` for all `t : ℝ`. -/
theorem cos_sin_pos (t : ℝ) : 0 < Real.cos (Real.sin t) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · linarith [Real.neg_one_le_sin t, Real.pi_gt_three]
  · linarith [Real.sin_le_one t, Real.pi_gt_three]

/-- Repaired closed-form first component `ψ(x, t)` for Example 3.4.2. -/
def ex342Psi (c₁ c₂ A B β₀ γ₀ ε₀ x t : ℝ) : ℝ :=
  β₀ * Real.cos (Real.sin t) *
    (B - 2 * A * coupledBurgersAlpha c₁ c₂ *
      Real.tanh (A * (20 * (β₀ * Real.cos (Real.sin t) * x + ε₀ * Real.cos t) - 10 -
        2 * A * (γ₀ * Real.exp t))))
/-- Pointwise evaluation of `ex342Psi`. -/
@[simp] theorem ex342Psi_apply (c₁ c₂ A B β₀ γ₀ ε₀ x t : ℝ) :
    ex342Psi c₁ c₂ A B β₀ γ₀ ε₀ x t = β₀ * Real.cos (Real.sin t) *
      (B - 2 * A * coupledBurgersAlpha c₁ c₂ *
        Real.tanh (A * (20 * (β₀ * Real.cos (Real.sin t) * x + ε₀ * Real.cos t) - 10 -
          2 * A * (γ₀ * Real.exp t)))) := by rfl

/-- Repaired closed-form second component `φ(x, t)` for Example 3.4.2 (restoring the factor `B`
omitted on line 901 of the source). -/
def ex342Phi (c₁ c₂ A B β₀ γ₀ ε₀ x t : ℝ) : ℝ :=
  β₀ * B * Real.cos (Real.sin t) * coupledBurgersAlpha c₁ c₂ *
    Real.tanh (A * (20 * (β₀ * Real.cos (Real.sin t) * x + ε₀ * Real.cos t) - 10 -
      2 * A * (γ₀ * Real.exp t)))
/-- Pointwise evaluation of `ex342Phi`. -/
@[simp] theorem ex342Phi_apply (c₁ c₂ A B β₀ γ₀ ε₀ x t : ℝ) :
    ex342Phi c₁ c₂ A B β₀ γ₀ ε₀ x t =
      β₀ * B * Real.cos (Real.sin t) * coupledBurgersAlpha c₁ c₂ *
        Real.tanh (A * (20 * (β₀ * Real.cos (Real.sin t) * x + ε₀ * Real.cos t) - 10 -
          2 * A * (γ₀ * Real.exp t))) := by rfl

private theorem ex342Psi_eq_transform (c₁ c₂ A B β₀ γ₀ ε₀ : ℝ) :
    ex342Psi c₁ c₂ A B β₀ γ₀ ε₀ = burgersSimilarityTransform
      (fun t ↦ β₀ * Real.cos (Real.sin t)) (fun t ↦ ε₀ * Real.cos t) (fun t ↦ γ₀ * Real.exp t)
      (coupledBurgersWaveU c₁ c₂ A B) := by
  ext x t; rw [ex342Psi_apply, burgersSimilarityTransform_apply, coupledBurgersWaveU_apply]

private theorem ex342Phi_eq_transform (c₁ c₂ A B β₀ γ₀ ε₀ : ℝ) :
    ex342Phi c₁ c₂ A B β₀ γ₀ ε₀ = burgersSimilarityTransform
      (fun t ↦ β₀ * Real.cos (Real.sin t)) (fun t ↦ ε₀ * Real.cos t) (fun t ↦ γ₀ * Real.exp t)
      (coupledBurgersWaveV c₁ c₂ A B) := by
  ext x t; rw [ex342Phi_apply, burgersSimilarityTransform_apply, coupledBurgersWaveV_apply]; ring

/-- Explicit reduced Riccati system solution on `Set.univ` for Example 3.4.2 (`β₀ ≠ 0`). -/
theorem isReducedRiccatiSystemOn_ex342 {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (γ₀ ε₀ : ℝ) :
    IsReducedRiccatiSystemOn
      (fun t ↦ γ₀ * Real.exp t / (β₀ ^ 2 * Real.cos (Real.sin t) ^ 2))
      (fun t ↦ -Real.tan (Real.sin t) * Real.cos t)
      (fun t ↦ ε₀ * Real.sin t / (β₀ * Real.cos (Real.sin t)))
      (fun t ↦ β₀ * Real.cos (Real.sin t)) (fun t ↦ γ₀ * Real.exp t)
      (fun t ↦ ε₀ * Real.cos t) Set.univ := by
  rw [isReducedRiccatiSystemOn_iff]
  intro t _
  have hcos_ne : Real.cos (Real.sin t) ≠ 0 := (cos_sin_pos t).ne'
  refine ⟨((((Real.hasDerivAt_cos (Real.sin t)).comp t (Real.hasDerivAt_sin t)).const_mul
      β₀).congr_deriv ?_).hasDerivWithinAt (s := Set.univ),
    (((Real.hasDerivAt_exp t).const_mul γ₀).congr_deriv ?_).hasDerivWithinAt (s := Set.univ),
    (((Real.hasDerivAt_cos t).const_mul ε₀).congr_deriv ?_).hasDerivWithinAt (s := Set.univ)⟩
  · rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_ne]
  · field_simp [hβ₀, hcos_ne]
  · field_simp [hβ₀, hcos_ne]

/-- Any jointly differentiable solution `(u, v)` of the constant-coefficient coupled Burgers system
transforms into a solution of Example 3.4.2 on `ℝ × ℝ` (`β₀ ≠ 0`). -/
theorem isGenCoupledBurgersSolOn_ex342 {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (γ₀ ε₀ : ℝ)
    {b₁ b₂ c₁ c₂ : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsCoupledBurgersSol b₁ b₂ c₁ c₂ u v)
    (hu : Differentiable ℝ (Function.uncurry u)) (hv : Differentiable ℝ (Function.uncurry v)) :
    IsGenCoupledBurgersSolOn
      (fun t ↦ γ₀ * Real.exp t / (β₀ ^ 2 * Real.cos (Real.sin t) ^ 2))
      (fun t ↦ -Real.tan (Real.sin t) * Real.cos t)
      (fun t ↦ ε₀ * Real.sin t / (β₀ * Real.cos (Real.sin t))) b₁ b₂ c₁ c₂
      (burgersSimilarityTransform (fun t ↦ β₀ * Real.cos (Real.sin t))
        (fun t ↦ ε₀ * Real.cos t) (fun t ↦ γ₀ * Real.exp t) u)
      (burgersSimilarityTransform (fun t ↦ β₀ * Real.cos (Real.sin t))
        (fun t ↦ ε₀ * Real.cos t) (fun t ↦ γ₀ * Real.exp t) v) Set.univ :=
  isGenCoupledBurgersSolOn_burgersSimilarityTransform hsol hu hv
    (isReducedRiccatiSystemOn_ex342 hβ₀ γ₀ ε₀)

/-- Repaired `(ex342Psi, ex342Phi)` solves Example 3.4.2 on `ℝ × ℝ` under `β₀ ≠ 0` and the four
constant-coefficient coupled Burgers compatibility polynomials. -/
theorem isGenCoupledBurgersSolOn_ex342_wave {b₁ b₂ c₁ c₂ A B β₀ : ℝ} (hβ₀ : β₀ ≠ 0)
    (γ₀ ε₀ : ℝ)
    (hc₁ : A * coupledBurgersAlpha c₁ c₂ * (5 * B * (2 * b₁ * A - c₁ * B) - A ^ 2) = 0)
    (hc₂ : A ^ 2 * coupledBurgersAlpha c₁ c₂ *
      (20 * A - b₁ * A * coupledBurgersAlpha c₁ c₂ + c₁ * B * coupledBurgersAlpha c₁ c₂) = 0)
    (hc₃ : A * B * coupledBurgersAlpha c₁ c₂ * (10 * c₂ * B - A) = 0)
    (hc₄ : A * B * coupledBurgersAlpha c₁ c₂ *
      (40 * A + b₂ * B * coupledBurgersAlpha c₁ c₂ - 4 * c₂ * A * coupledBurgersAlpha c₁ c₂) =
        0) :
    IsGenCoupledBurgersSolOn
      (fun t ↦ γ₀ * Real.exp t / (β₀ ^ 2 * Real.cos (Real.sin t) ^ 2))
      (fun t ↦ -Real.tan (Real.sin t) * Real.cos t)
      (fun t ↦ ε₀ * Real.sin t / (β₀ * Real.cos (Real.sin t))) b₁ b₂ c₁ c₂
      (ex342Psi c₁ c₂ A B β₀ γ₀ ε₀) (ex342Phi c₁ c₂ A B β₀ γ₀ ε₀) Set.univ := by
  rw [ex342Psi_eq_transform, ex342Phi_eq_transform]
  exact isGenCoupledBurgersSolOn_ex342 hβ₀ γ₀ ε₀
    (isCoupledBurgersSol_coupledBurgersWave hc₁ hc₂ hc₃ hc₄)
    (differentiable_uncurry_coupledBurgersWaveU c₁ c₂ A B)
    (differentiable_uncurry_coupledBurgersWaveV c₁ c₂ A B)

/-- Non-degenerate existence of compatible parameters solving Example 3.4.2 via the repaired
`(ex342Psi, ex342Phi)` whenever `β₀ ≠ 0`. -/
theorem exists_isGenCoupledBurgersSolOn_ex342_wave {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (γ₀ ε₀ : ℝ) :
    ∃ b₁ b₂ c₁ c₂ A B : ℝ, A ≠ 0 ∧ B ≠ 0 ∧ 1 < B ∧ coupledBurgersAlpha c₁ c₂ ≠ 0 ∧
      A = 4 * c₁ * c₂ - 1 / (4 * c₁) - 2 ∧
      IsGenCoupledBurgersSolOn
        (fun t ↦ γ₀ * Real.exp t / (β₀ ^ 2 * Real.cos (Real.sin t) ^ 2))
        (fun t ↦ -Real.tan (Real.sin t) * Real.cos t)
        (fun t ↦ ε₀ * Real.sin t / (β₀ * Real.cos (Real.sin t))) b₁ b₂ c₁ c₂
        (ex342Psi c₁ c₂ A B β₀ γ₀ ε₀) (ex342Phi c₁ c₂ A B β₀ γ₀ ε₀) Set.univ := by
  obtain ⟨b₁, b₂, c₁, c₂, A, B, hA, hB, hB1, hα, hAeq, hsol⟩ := exists_coupledBurgersWave_params
  refine ⟨b₁, b₂, c₁, c₂, A, B, hA, hB, hB1, hα, hAeq, ?_⟩
  rw [ex342Psi_eq_transform, ex342Phi_eq_transform]
  exact isGenCoupledBurgersSolOn_ex342 hβ₀ γ₀ ε₀ hsol
    (differentiable_uncurry_coupledBurgersWaveU c₁ c₂ A B)
    (differentiable_uncurry_coupledBurgersWaveV c₁ c₂ A B)

/-- Counterexample showing that the Figure 8 parameters (`b₁ = 2, b₂ = 1, c₁ = c₂ = 2,
A = 111 / 8, B = 1, β₀ = 1, γ₀ = 1, ε₀ = 1`) fail Example 3.4.2 at `(x, t) = (151 / 80, 0)`. -/
theorem not_isGenCoupledBurgersSolOn_ex342_fig8 :
    ¬ IsGenCoupledBurgersSolOn
      (fun t ↦ 1 * Real.exp t / ((1 : ℝ) ^ 2 * Real.cos (Real.sin t) ^ 2))
      (fun t ↦ -Real.tan (Real.sin t) * Real.cos t)
      (fun t ↦ 1 * Real.sin t / ((1 : ℝ) * Real.cos (Real.sin t)))
      2 1 2 2 (ex342Psi 2 2 (111 / 8) 1 1 1 1) (ex342Phi 2 2 (111 / 8) 1 1 1 1) Set.univ := by
  intro hsol
  rw [ex342Psi_eq_transform, ex342Phi_eq_transform] at hsol
  have hβ0 : (1 : ℝ) * Real.cos (Real.sin 0) * (151 / 80) + 1 * Real.cos 0 = 231 / 80 := by
    simp; norm_num
  have hγ0 : (1 : ℝ) * Real.exp 0 = 1 := by simp
  obtain ⟨huξ, _, _⟩ := hasDerivAt_coupledBurgersWaveU 2 2 (111 / 8) 1 (231 / 80) 1
  obtain ⟨hvξ, hvξξ, hvτ⟩ := hasDerivAt_coupledBurgersWaveV 2 2 (111 / 8) 1 (231 / 80) 1
  have hres := residual_of_isGenCoupledBurgersSolOn_v
    (isReducedRiccatiSystemOn_ex342 one_ne_zero 1 1) hsol
    (differentiable_uncurry_coupledBurgersWaveV 2 2 (111 / 8) 1) (x := 151 / 80) (t := 0)
    (by rw [hβ0, hγ0]; exact huξ) (by rw [hβ0, hγ0]; exact hvξ)
    (by rw [hβ0, hγ0]; exact hvξξ) (by rw [hβ0, hγ0]; exact hvτ)
  rw [hβ0, hγ0, coupledBurgersWaveU_apply, coupledBurgersWaveV_apply, coupledBurgersAlpha_apply,
    Real.sin_zero, Real.cos_zero] at hres
  have harg : (111 / 8 : ℝ) * (20 * (231 / 80) - 10 - 2 * (111 / 8) * 1) = 555 / 2 := by norm_num
  rw [harg] at hres; norm_num at hres
  set T := Real.tanh (555 / 2 : ℝ)
  have hT_pos : 0 < T := by
    dsimp [T]; rw [← Real.tanh_zero]; exact Real.tanh_lt_tanh_iff.mpr (by norm_num)
  have h1mT2 : 0 < 1 - T ^ 2 := by
    dsimp [T]; rw [Real.one_sub_tanh_sq]; positivity
  have hfac : (1 - T ^ 2) * (255633 + 96775350 * T) = 0 := by linear_combination 512 * hres
  nlinarith [mul_pos h1mT2 (show 0 < 255633 + 96775350 * T by linarith)]

/-- Counterexample showing that the printed line-901 formula for `φ` in Example 3.4.2 (omitting
the factor `B`) fails even for compatible parameters from `exists_coupledBurgersWave_params`. -/
theorem not_isGenCoupledBurgersSolOn_ex342_printed :
    ∃ b₁ b₂ c₁ c₂ A B : ℝ, A ≠ 0 ∧ B ≠ 0 ∧ 1 < B ∧ coupledBurgersAlpha c₁ c₂ ≠ 0 ∧
      A = 4 * c₁ * c₂ - 1 / (4 * c₁) - 2 ∧
      IsCoupledBurgersSol b₁ b₂ c₁ c₂
        (coupledBurgersWaveU c₁ c₂ A B) (coupledBurgersWaveV c₁ c₂ A B) ∧
      ¬ IsGenCoupledBurgersSolOn
        (fun t ↦ 1 * Real.exp t / ((1 : ℝ) ^ 2 * Real.cos (Real.sin t) ^ 2))
        (fun t ↦ -Real.tan (Real.sin t) * Real.cos t)
        (fun t ↦ 1 * Real.sin t / ((1 : ℝ) * Real.cos (Real.sin t))) b₁ b₂ c₁ c₂
        (ex342Psi c₁ c₂ A B 1 1 1)
        (fun x t ↦ 1 * Real.cos (Real.sin t) * coupledBurgersAlpha c₁ c₂ *
          Real.tanh (A * (20 * (1 * Real.cos (Real.sin t) * x + 1 * Real.cos t) - 10 -
            2 * A * (1 * Real.exp t))))
        Set.univ := by
  obtain ⟨b₁, b₂, c₁, c₂, A, B, hA, hB, hB1, hα, hAeq, hsol⟩ := exists_coupledBurgersWave_params
  have hc₁_ne : c₁ ≠ 0 := by
    intro hc0; subst hc0; norm_num at hAeq; subst hAeq
    have hα1 : coupledBurgersAlpha 0 c₂ = -1 := by rw [coupledBurgersAlpha_apply]; norm_num
    rw [isCoupledBurgersSol_iff] at hsol
    obtain ⟨_, _, _, _, hu1, hu1', hu1t, _, _, _⟩ := hsol (1 / 2) 0
    obtain ⟨hu1_, hu1'_, hu1t_⟩ := hasDerivAt_coupledBurgersWaveU 0 c₂ (-2) B (1 / 2) 0
    have e1 := hu1t.unique hu1t_; rw [hu1.unique hu1_, hu1'.unique hu1'_] at e1
    simp only [coupledBurgersWaveU_apply, coupledBurgersWaveV_apply, hα1] at e1
    rw [show (-2 : ℝ) * (20 * (1 / 2) - 10 - 2 * (-2) * 0) = 0 by norm_num, Real.tanh_zero] at e1
    have hbB : b₁ * B = -(1 / 5) := by linarith
    obtain ⟨_, _, _, _, hu2, hu2', hu2t, _, _, _⟩ := hsol (19 / 40) 0
    obtain ⟨hu2_, hu2'_, hu2t_⟩ := hasDerivAt_coupledBurgersWaveU 0 c₂ (-2) B (19 / 40) 0
    have e2 := hu2t.unique hu2t_; rw [hu2.unique hu2_, hu2'.unique hu2'_] at e2
    have harg1 : (-2 : ℝ) * (20 * (19 / 40) - 10 - 2 * (-2) * 0) = 1 := by norm_num
    set T1 := Real.tanh 1
    have hT1_ne : T1 ≠ 0 := by
      dsimp [T1]; rw [← Real.tanh_zero]; exact (Real.tanh_lt_tanh_iff.mpr one_pos).ne'
    have h1mT1 : 1 - T1 ^ 2 ≠ 0 := by dsimp [T1]; rw [Real.one_sub_tanh_sq]; positivity
    simp only [coupledBurgersWaveU_apply, coupledBurgersWaveV_apply, hα1, harg1] at e2
    have hb₁_eq : b₁ = -20 := by
      have hmul : 640 * T1 * (1 - T1 ^ 2) * (b₁ + 20) = 0 := by
        linear_combination e2 + 160 * (1 - T1 ^ 2) * hbB
      linarith [(mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hT1_ne) h1mT1)]
    rw [hb₁_eq] at hbB; linarith
  refine ⟨b₁, b₂, c₁, c₂, A, B, hA, hB, hB1, hα, hAeq, hsol, ?_⟩
  intro hprinted
  have hvP_eq : (fun x t ↦ 1 * Real.cos (Real.sin t) * coupledBurgersAlpha c₁ c₂ *
      Real.tanh (A * (20 * (1 * Real.cos (Real.sin t) * x + 1 * Real.cos t) - 10 -
        2 * A * (1 * Real.exp t)))) =
      burgersSimilarityTransform (fun t ↦ 1 * Real.cos (Real.sin t)) (fun t ↦ 1 * Real.cos t)
        (fun t ↦ 1 * Real.exp t) (coupledBurgersWaveV c₁ c₂ A 1) := by
    ext x t; rw [burgersSimilarityTransform_apply, coupledBurgersWaveV_apply]; ring
  rw [ex342Psi_eq_transform, hvP_eq] at hprinted
  let x₀ : ℝ := (10 + 2 * A) / 20 - 1
  have hβ0 : (1 : ℝ) * Real.cos (Real.sin 0) * x₀ + 1 * Real.cos 0 = (10 + 2 * A) / 20 := by
    simp [x₀]
  have hγ0 : (1 : ℝ) * Real.exp 0 = 1 := by simp
  obtain ⟨huξ, huξξ, huτ⟩ := hasDerivAt_coupledBurgersWaveU c₁ c₂ A B ((10 + 2 * A) / 20) 1
  obtain ⟨hvPξ, _, _⟩ := hasDerivAt_coupledBurgersWaveV c₁ c₂ A 1 ((10 + 2 * A) / 20) 1
  have hres := residual_of_isGenCoupledBurgersSolOn_u
    (isReducedRiccatiSystemOn_ex342 one_ne_zero 1 1) hprinted
    (differentiable_uncurry_coupledBurgersWaveU c₁ c₂ A B) (x := x₀) (t := 0)
    (by rw [hβ0, hγ0]; exact huξ) (by rw [hβ0, hγ0]; exact huξξ)
    (by rw [hβ0, hγ0]; exact huτ) (by rw [hβ0, hγ0]; exact hvPξ)
  rw [hβ0, hγ0, Real.sin_zero, Real.cos_zero] at hres
  rw [isCoupledBurgersSol_iff] at hsol
  obtain ⟨uξ, uξξ, vξ, _, hu', hu'', hut, hv', _, _⟩ := hsol ((10 + 2 * A) / 20) 1
  have hut_eq := hut.unique huτ
  rw [hu'.unique huξ, hu''.unique huξξ] at hut_eq
  have hvξ_eq := hv'.unique (hasDerivAt_coupledBurgersWaveV c₁ c₂ A B ((10 + 2 * A) / 20) 1).1
  have hT0 : Real.tanh (A * (20 * ((10 + 2 * A) / 20) - 10 - 2 * A * 1)) = 0 := by
    rw [show 20 * ((10 + 2 * A) / 20) - 10 - 2 * A * 1 = 0 by ring, mul_zero, Real.tanh_zero]
  rw [hvξ_eq] at hut_eq
  rw [coupledBurgersWaveU_apply, coupledBurgersWaveV_apply, hT0] at hut_eq hres
  have hprod : 20 * c₁ * A * B * coupledBurgersAlpha c₁ c₂ * (B - 1) = 0 := by
    linear_combination -(hut_eq + hres)
  exact absurd hprod (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) hc₁_ne) hA) hB) hα) (by linarith))

end Papers.arxiv_2406_17690
