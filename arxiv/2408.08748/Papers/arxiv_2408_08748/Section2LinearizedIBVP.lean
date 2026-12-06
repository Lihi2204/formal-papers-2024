module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section1RiemannInvariants

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination

/-!
# Section 2: Initial Boundary Value Problem for the Linearized System

This module formalizes Section 2 (`main.tex`, lines 210–466) of K. D. Joseph and P. A. Dinesh
(`arXiv:2408.08748`):

1. **Linearized system (Eq. (2.1), lines 212–244)**: First-order perturbation
   derivation around a constant state `(ū, σ̄)`, equivalence with the decoupled Riemann-invariant
   transport system `∂_t w_1 + (ū + k) ∂_x w_1 = 0`, `∂_t w_2 + (ū - k) ∂_x w_2 = 0`, and general
   traveling-wave solution `w_i(x, t) = φ_i(x - λ_i t)`.
2. **Quarter-plane scalar transport (Eq. (2.3), lines 268–310)**: Explicit formulas, corner
   `C^1` compatibility, and uniqueness for `a_t + λ a_x = 0` on `x > 0, t > 0` in both regimes
   `λ < 0` (no boundary condition needed; boundary trace forced) and `λ > 0` (inflow boundary
   condition required on `0 < x < λ t`).
3. **Three characteristic regimes for the linearized elastodynamics IBVP (lines 317–455)**:
   - **Case 1 (`ū + k < 0`)**: Pure initial-value determination on `x > 0, t > 0`.
   - **Case 2 (`ū - k < 0 < ū + k`)**: Single boundary relation `α u(0, t) + β σ(0, t) = γ(t)`
     with `k β - α ≠ 0`; includes both a public counterexample refuting the duplicated `2 k` factor
     printed on lines 354 and 361 of `main.tex` and the sharp repaired explicit solution and
     uniqueness theorems.
   - **Case 3 (`ū - k > 0`)**: Two independent boundary relations ((2.4)–(2.6)),
     determinant identity `det M̃ = 2 k (α₁₁ β₂₂ - β₁₁ α₂₂)`, explicit quarter-plane solution, and
     Dirichlet boundary specialization (`α₁₁ = 1, β₁₁ = 0, α₂₂ = 0, β₂₂ = 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology Matrix

/-! ### 2.1 Linearized elastodynamics system and perturbation derivation -/

/-- Classical solution of the linearized elastodynamics system (2.1) (`main.tex`,
lines 220–228) around background velocity `uBar`:
`∂_t u + uBar ∂_x u - ∂_x σ = 0` and `∂_t σ + uBar ∂_x σ - k^2 ∂_x u = 0` on `Ω`. -/
@[expose]
def IsLinearizedElastodynamicsSolution (k uBar : ℝ) (Ω : Set (ℝ × ℝ)) (u σ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    DifferentiableAt ℝ (fun z ↦ u z t) x ∧
    DifferentiableAt ℝ (fun s ↦ σ x s) t ∧
    DifferentiableAt ℝ (fun z ↦ σ z t) x ∧
    deriv (fun s ↦ u x s) t + uBar * deriv (fun z ↦ u z t) x -
      deriv (fun z ↦ σ z t) x = 0 ∧
    deriv (fun s ↦ σ x s) t + uBar * deriv (fun z ↦ σ z t) x -
      k ^ 2 * deriv (fun z ↦ u z t) x = 0

/-- Perturbation derivation of (2.1) from (1.1) (`main.tex`, lines 213–228): substituting
`u_ε = uBar + ε u` and `σ_ε = σBar + ε σ` around constant `(uBar, σBar)` and differentiating the
nonlinear PDE residuals in `ε` at `ε = 0` yields the linearized system (2.1). -/
theorem linearized_residual_hasDerivAt_zero (k uBar uVal ut ux σt σx : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ (ε * ut + (uBar + ε * uVal) * (ε * ux) - ε * σx))
      (ut + uBar * ux - σx) 0 ∧
    HasDerivAt
      (fun ε : ℝ ↦ (ε * σt + (uBar + ε * uVal) * (ε * σx) - k ^ 2 * (ε * ux)))
      (σt + uBar * σx - k ^ 2 * ux) 0 := by
  refine ⟨?_, ?_⟩
  · have hpoly : (fun ε : ℝ ↦ ε * ut + (uBar + ε * uVal) * (ε * ux) - ε * σx) =
        fun ε : ℝ ↦ (ut + uBar * ux - σx) * ε + (uVal * ux) * ε ^ 2 := by
      ext ε; ring
    rw [hpoly]
    have h1 : HasDerivAt (fun ε : ℝ ↦ (ut + uBar * ux - σx) * ε)
        ((ut + uBar * ux - σx) * 1) 0 := (hasDerivAt_id' 0).const_mul _
    have h2 : HasDerivAt (fun ε : ℝ ↦ (uVal * ux) * ε ^ 2)
        ((uVal * ux) * (2 * (0 : ℝ) ^ (2 - 1))) 0 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul _
    simpa using h1.fun_add h2
  · have hpoly : (fun ε : ℝ ↦ ε * σt + (uBar + ε * uVal) * (ε * σx) - k ^ 2 * (ε * ux)) =
        fun ε : ℝ ↦ (σt + uBar * σx - k ^ 2 * ux) * ε + (uVal * σx) * ε ^ 2 := by
      ext ε; ring
    rw [hpoly]
    have h1 : HasDerivAt (fun ε : ℝ ↦ (σt + uBar * σx - k ^ 2 * ux) * ε)
        ((σt + uBar * σx - k ^ 2 * ux) * 1) 0 := (hasDerivAt_id' 0).const_mul _
    have h2 : HasDerivAt (fun ε : ℝ ↦ (uVal * σx) * ε ^ 2)
        ((uVal * σx) * (2 * (0 : ℝ) ^ (2 - 1))) 0 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul _
    simpa using h1.fun_add h2

/-- Reconstruct velocity `u(x, t) = (w_2(x, t) - w_1(x, t)) / (2 k)` from Riemann invariant fields
`(w_1, w_2)`. -/
@[expose] def velocityFromInvariants (k : ℝ) (w₁ w₂ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (w₂ x t - w₁ x t) / (2 * k)

/-- Reconstruct stress `σ(x, t) = (w_1(x, t) + w_2(x, t)) / 2` from Riemann invariant fields
`(w_1, w_2)`. -/
@[expose] def stressFromInvariants (w₁ w₂ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (w₁ x t + w₂ x t) / 2

@[simp]
theorem fieldRiemannOne_fromInvariants {k : ℝ} (hk : k ≠ 0) (w₁ w₂ : ℝ → ℝ → ℝ) (x t : ℝ) :
    fieldRiemannOne k (velocityFromInvariants k w₁ w₂) (stressFromInvariants w₁ w₂) x t =
      w₁ x t := by
  simp only [fieldRiemannOne_def, riemannInvariantOne_apply, velocityFromInvariants,
    stressFromInvariants]
  field_simp [hk]
  ring

@[simp]
theorem fieldRiemannTwo_fromInvariants {k : ℝ} (hk : k ≠ 0) (w₁ w₂ : ℝ → ℝ → ℝ) (x t : ℝ) :
    fieldRiemannTwo k (velocityFromInvariants k w₁ w₂) (stressFromInvariants w₁ w₂) x t =
      w₂ x t := by
  simp only [fieldRiemannTwo_def, riemannInvariantTwo_apply, velocityFromInvariants,
    stressFromInvariants]
  field_simp [hk]
  ring

/-- **Riemann-invariant decoupling of the linearized system (Eq. (2.2), `main.tex`,
lines 231–238)**: for `k ≠ 0` and partially differentiable fields `(u, σ)` on `Ω`, `(u, σ)` solves
the linearized system (2.1) if and only if `w_1 = σ - k u` and `w_2 = σ + k u` satisfy
`∂_t w_1 + (uBar + k) ∂_x w_1 = 0` and `∂_t w_2 + (uBar - k) ∂_x w_2 = 0` on `Ω`. -/
theorem isLinearizedElastodynamicsSolution_iff_riemannTransport {k uBar : ℝ} (hk : k ≠ 0)
    {Ω : Set (ℝ × ℝ)} {u σ : ℝ → ℝ → ℝ}
    (hdiff : ∀ x t, (x, t) ∈ Ω →
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun z ↦ u z t) x ∧
      DifferentiableAt ℝ (fun s ↦ σ x s) t ∧
      DifferentiableAt ℝ (fun z ↦ σ z t) x) :
    IsLinearizedElastodynamicsSolution k uBar Ω u σ ↔
      ∀ x t, (x, t) ∈ Ω →
        deriv (fun s ↦ fieldRiemannOne k u σ x s) t +
          (uBar + k) * deriv (fun z ↦ fieldRiemannOne k u σ z t) x = 0 ∧
        deriv (fun s ↦ fieldRiemannTwo k u σ x s) t +
          (uBar - k) * deriv (fun z ↦ fieldRiemannTwo k u σ z t) x = 0 := by
  have hpart : ∀ x t, (x, t) ∈ Ω →
      deriv (fun s ↦ fieldRiemannOne k u σ x s) t =
        deriv (fun s ↦ σ x s) t - k * deriv (fun s ↦ u x s) t ∧
      deriv (fun z ↦ fieldRiemannOne k u σ z t) x =
        deriv (fun z ↦ σ z t) x - k * deriv (fun z ↦ u z t) x ∧
      deriv (fun s ↦ fieldRiemannTwo k u σ x s) t =
        deriv (fun s ↦ σ x s) t + k * deriv (fun s ↦ u x s) t ∧
      deriv (fun z ↦ fieldRiemannTwo k u σ z t) x =
        deriv (fun z ↦ σ z t) x + k * deriv (fun z ↦ u z t) x := by
    intro x t hxt
    obtain ⟨hut, hux, hσt, hσx⟩ := hdiff x t hxt
    exact ⟨(hσt.hasDerivAt.fun_sub (hut.hasDerivAt.const_mul k)).deriv,
      (hσx.hasDerivAt.fun_sub (hux.hasDerivAt.const_mul k)).deriv,
      (hσt.hasDerivAt.fun_add (hut.hasDerivAt.const_mul k)).deriv,
      (hσx.hasDerivAt.fun_add (hux.hasDerivAt.const_mul k)).deriv⟩
  constructor
  · intro hsol x t hxt
    obtain ⟨_, _, _, _, heq1, heq2⟩ := hsol x t hxt
    obtain ⟨hw1t, hw1x, hw2t, hw2x⟩ := hpart x t hxt
    rw [hw1t, hw1x, hw2t, hw2x]
    exact ⟨by linear_combination heq2 - k * heq1, by linear_combination heq2 + k * heq1⟩
  · intro htr x t hxt
    obtain ⟨hut, hux, hσt, hσx⟩ := hdiff x t hxt
    obtain ⟨hw1t, hw1x, hw2t, hw2x⟩ := hpart x t hxt
    obtain ⟨ht1, ht2⟩ := htr x t hxt
    rw [hw1t, hw1x] at ht1
    rw [hw2t, hw2x] at ht2
    have h2eq : deriv (fun s ↦ σ x s) t + uBar * deriv (fun z ↦ σ z t) x -
        k ^ 2 * deriv (fun z ↦ u z t) x = 0 := by linear_combination (ht1 + ht2) / 2
    have h1k : k * (deriv (fun s ↦ u x s) t + uBar * deriv (fun z ↦ u z t) x -
        deriv (fun z ↦ σ z t) x) = 0 := by linear_combination (ht2 - ht1) / 2
    exact ⟨hut, hux, hσt, hσx, (mul_eq_zero.mp h1k).resolve_left hk, h2eq⟩

/-! ### 2.2 Quarter-plane scalar linear transport (Eq. (2.3), `main.tex`, lines 268–310) -/

/-- Classical solution of the constant-speed scalar transport PDE `∂_t a + λ ∂_x a = 0` on `Ω`
(`main.tex`, line 270). -/
@[expose] def IsScalarTransportSolution (lam : ℝ) (Ω : Set (ℝ × ℝ)) (a : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω →
    DifferentiableAt ℝ (fun s ↦ a x s) t ∧
    DifferentiableAt ℝ (fun z ↦ a z t) x ∧
    deriv (fun s ↦ a x s) t + lam * deriv (fun z ↦ a z t) x = 0

/-- Traveling wave `(x, t) ↦ φ(x - λ t)` solves `∂_t a + λ ∂_x a = 0` at every `(x, t)` where `φ`
is differentiable at `x - λ t` (`main.tex`, lines 272–275). -/
theorem isScalarTransportSolution_travelingWave {lam : ℝ} {Ω : Set (ℝ × ℝ)} {φ : ℝ → ℝ}
    (hφ : ∀ x t, (x, t) ∈ Ω → DifferentiableAt ℝ φ (x - lam * t)) :
    IsScalarTransportSolution lam Ω (fun x t ↦ φ (x - lam * t)) := by
  intro x t hxt
  have hd := hφ x t hxt
  have ht : HasDerivAt (fun s ↦ φ (x - lam * s)) (deriv φ (x - lam * t) * (-lam)) t := by
    have hin : HasDerivAt (fun s : ℝ ↦ x - lam * s) (-lam) t := by
      simpa using ((hasDerivAt_id' t).const_mul lam).const_sub x
    simpa [Function.comp_def] using hd.hasDerivAt.comp t hin
  have hx : HasDerivAt (fun z ↦ φ (z - lam * t)) (deriv φ (x - lam * t) * 1) x := by
    have hin : HasDerivAt (fun z : ℝ ↦ z - lam * t) 1 x :=
      (hasDerivAt_id' x).sub_const (lam * t)
    simpa [Function.comp_def] using hd.hasDerivAt.comp x hin
  refine ⟨ht.differentiableAt, hx.differentiableAt, ?_⟩
  rw [ht.deriv, hx.deriv]
  ring

/-- Constancy of any Fréchet-differentiable solution of `∂_t a + λ ∂_x a = 0` along the straight
characteristic line `s ↦ (x_0 + λ s, s)` on a convex time interval `I`. -/
theorem scalarTransport_const_along_characteristic {lam : ℝ} {Ω : Set (ℝ × ℝ)} {I : Set ℝ}
    {a : ℝ → ℝ → ℝ} (hI : Convex ℝ I) (hsol : IsScalarTransportSolution lam Ω a)
    {x₀ : ℝ} (hmem : ∀ s ∈ I, (x₀ + lam * s, s) ∈ Ω)
    (hdiff : ∀ s ∈ I, DifferentiableAt ℝ (Function.uncurry a) (x₀ + lam * s, s))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    a (x₀ + lam * t₁) t₁ = a (x₀ + lam * t₂) t₂ := by
  let g : ℝ → ℝ := fun s ↦ a (x₀ + lam * s) s
  have hg : ∀ s ∈ I, HasDerivAt g 0 s := by
    intro s hs
    have hd := hdiff s hs
    have hpath1 : HasDerivAt (fun r : ℝ ↦ x₀ + lam * r) lam s := by
      simpa using ((hasDerivAt_id' s).const_mul lam).const_add x₀
    have hpath : HasDerivAt (fun r : ℝ ↦ (x₀ + lam * r, r)) (lam, 1) s :=
      HasDerivAt.prodMk hpath1 (hasDerivAt_id' s)
    have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (x₀ + lam * r, r))
      s hd.hasFDerivAt hpath
    have h1 : HasDerivAt (fun z ↦ a z s)
        (fderiv ℝ (Function.uncurry a) (x₀ + lam * s, s) (1, 0)) (x₀ + lam * s) := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (f := fun z ↦ (z, s)) (x₀ + lam * s) hd.hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_id' (x₀ + lam * s)) (hasDerivAt_const (x₀ + lam * s) s))
    have h2 : HasDerivAt (fun r ↦ a (x₀ + lam * s) r)
        (fderiv ℝ (Function.uncurry a) (x₀ + lam * s, s) (0, 1)) s := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (x₀ + lam * s, r)) s hd.hasFDerivAt
          (HasDerivAt.prodMk (hasDerivAt_const s (x₀ + lam * s)) (hasDerivAt_id' s))
    have hdec : (lam, (1 : ℝ)) = lam • ((1 : ℝ), 0) + (0, 1) := by ext <;> simp
    have hval : fderiv ℝ (Function.uncurry a) (x₀ + lam * s, s) (lam, 1) = 0 := by
      rw [hdec, map_add, map_smul, smul_eq_mul, ← h1.deriv, ← h2.deriv]
      linarith [(hsol (x₀ + lam * s) s (hmem s hs)).2.2]
    simpa [g, Function.uncurry, Function.comp_def, hval] using hcomp
  have hle := hI.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun s hs ↦ (hg s hs).differentiableAt)
    (fun s hs ↦ by simp [(hg s hs).deriv]) ht₂ ht₁
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (hle.trans_eq (zero_mul _)))

/-- **Scalar transport Case 1 (`λ < 0`, `main.tex`, lines 290–293)**: when `λ < 0`, initial data
`a_0` on `(0, ∞)` uniquely determines the classical quarter-plane solution `a(x, t) = a_0(x - λ t)`
without any boundary condition at `x = 0`, and forces the boundary trace `a(0, t) = a_0(-λ t)`. -/
theorem scalarTransport_neg_speed_solution_and_unique {lam : ℝ} (hlam : lam < 0)
    {a₀ : ℝ → ℝ} (ha₀ : DifferentiableOn ℝ a₀ (Ioi 0)) :
    IsScalarTransportSolution lam quarterPlane (fun x t ↦ a₀ (x - lam * t)) ∧
    (∀ x > 0, (fun z t ↦ a₀ (z - lam * t)) x 0 = a₀ x) ∧
    (∀ a : ℝ → ℝ → ℝ,
      IsScalarTransportSolution lam {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} a →
      (∀ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 → DifferentiableAt ℝ (Function.uncurry a) p) →
      (∀ x > 0, a x 0 = a₀ x) →
      (∀ x > 0, ∀ t > 0, a x t = a₀ (x - lam * t)) ∧
      (∀ t > 0, a 0 t = a₀ (-lam * t))) := by
  refine ⟨?_, fun x _ ↦ by simp, ?_⟩
  · refine isScalarTransportSolution_travelingWave (fun x t ⟨hx, ht⟩ ↦ ?_)
    have hpos : 0 < x - lam * t := by nlinarith
    exact (ha₀ (x - lam * t) hpos).differentiableAt (Ioi_mem_nhds hpos)
  · intro a hsol hdiff hic
    refine ⟨fun x hx t ht ↦ ?_, fun t ht ↦ ?_⟩
    · set y := x - lam * t
      have hy : 0 < y := by dsimp [y]; nlinarith
      have hconst := scalarTransport_const_along_characteristic (convex_Icc 0 t) hsol
        (x₀ := y)
        (fun s ⟨hs0, hst⟩ ↦ ⟨by dsimp [y]; nlinarith, hs0⟩)
        (fun s ⟨hs0, hst⟩ ↦ hdiff (y + lam * s, s) ⟨by dsimp [y]; nlinarith, hs0⟩)
        (right_mem_Icc.mpr ht.le) (left_mem_Icc.mpr ht.le)
      have hyt : y + lam * t = x := by dsimp [y]; ring
      rw [hyt, mul_zero, add_zero, hic y hy] at hconst
      exact hconst
    · set y := -lam * t
      have hy : 0 < y := by dsimp [y]; nlinarith
      have hconst := scalarTransport_const_along_characteristic (convex_Icc 0 t) hsol
        (x₀ := y)
        (fun s ⟨hs0, hst⟩ ↦ ⟨by dsimp [y]; nlinarith, hs0⟩)
        (fun s ⟨hs0, hst⟩ ↦ hdiff (y + lam * s, s) ⟨by dsimp [y]; nlinarith, hs0⟩)
        (right_mem_Icc.mpr ht.le) (left_mem_Icc.mpr ht.le)
      have hyt : y + lam * t = 0 := by dsimp [y]; ring
      rw [hyt, mul_zero, add_zero, hic y hy] at hconst
      exact hconst

/-- Explicit piecewise quarter-plane scalar transport formula (Eq. (2.3), `main.tex`,
lines 303–309) for `λ > 0`:
`a_0(x - λ t)` if `x ≥ λ t`, and `a_b(t - x / λ)` if `x < λ t`. -/
@[expose] def quarterPlaneTransportSol (lam : ℝ) (a₀ a_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if lam * t ≤ x then a₀ (x - lam * t) else a_b (t - x / lam)

/-- **Scalar transport Case 2 (`λ > 0`, `main.tex`, lines 296–309)**: for `λ > 0`,
`quarterPlaneTransportSol` satisfies the initial condition `a(x, 0) = a_0(x)` (`x > 0`), the inflow
boundary condition `a(0, t) = a_b(t)` (`t > 0`), the transport PDE `a_t + λ a_x = 0` on both open
sectors `{x > λ t, t > 0}` and `{0 < x < λ t, t > 0}` whenever `a_0, a_b` are differentiable on
`(0, ∞)`, and extends to a classical solution across the entire quarter plane `{x > 0, t > 0}`
under first-order corner compatibility `a_0(0) = a_b(0)` and `a_b'(0) + λ a_0'(0) = 0`. -/
theorem quarterPlaneTransportSol_properties {lam : ℝ} (hlam : 0 < lam) {a₀ a_b : ℝ → ℝ} :
    (∀ x > 0, quarterPlaneTransportSol lam a₀ a_b x 0 = a₀ x) ∧
    (∀ t > 0, quarterPlaneTransportSol lam a₀ a_b 0 t = a_b t) ∧
    (DifferentiableOn ℝ a₀ (Ioi 0) →
      IsScalarTransportSolution lam {p : ℝ × ℝ | 0 < p.2 ∧ lam * p.2 < p.1}
        (quarterPlaneTransportSol lam a₀ a_b)) ∧
    (DifferentiableOn ℝ a_b (Ioi 0) →
      IsScalarTransportSolution lam {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < lam * p.2}
        (quarterPlaneTransportSol lam a₀ a_b)) ∧
    (Differentiable ℝ a₀ → Differentiable ℝ a_b →
      a₀ 0 = a_b 0 → deriv a_b 0 + lam * deriv a₀ 0 = 0 →
      IsScalarTransportSolution lam quarterPlane (quarterPlaneTransportSol lam a₀ a_b)) := by
  have hlam_ne : lam ≠ 0 := hlam.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [quarterPlaneTransportSol, hx.le]
  · intro t ht
    have hlt : ¬ lam * t ≤ 0 := not_le.mpr (mul_pos hlam ht)
    simp [quarterPlaneTransportSol, hlt]
  · intro ha₀ x t ⟨ht, hlt⟩
    have hpos : 0 < x - lam * t := sub_pos.mpr hlt
    have hd : DifferentiableAt ℝ a₀ (x - lam * t) :=
      (ha₀ (x - lam * t) hpos).differentiableAt (Ioi_mem_nhds hpos)
    have ht_eq : (fun s ↦ quarterPlaneTransportSol lam a₀ a_b x s) =ᶠ[𝓝 t]
        (fun s ↦ a₀ (x - lam * s)) := by
      filter_upwards [Iio_mem_nhds ((lt_div_iff₀' hlam).mpr hlt)] with s hs
      have hle : lam * s ≤ x := (le_div_iff₀' hlam).mp (le_of_lt hs)
      simp [quarterPlaneTransportSol, hle]
    have hx_eq : (fun z ↦ quarterPlaneTransportSol lam a₀ a_b z t) =ᶠ[𝓝 x]
        (fun z ↦ a₀ (z - lam * t)) := by
      filter_upwards [Ioi_mem_nhds hlt] with z hz
      simp [quarterPlaneTransportSol, le_of_lt hz]
    have ht_d : HasDerivAt (fun s ↦ a₀ (x - lam * s)) (deriv a₀ (x - lam * t) * (-lam)) t := by
      have hin : HasDerivAt (fun s : ℝ ↦ x - lam * s) (-lam) t := by
        simpa using ((hasDerivAt_id' t).const_mul lam).const_sub x
      simpa [Function.comp_def] using hd.hasDerivAt.comp t hin
    have hx_d : HasDerivAt (fun z ↦ a₀ (z - lam * t)) (deriv a₀ (x - lam * t) * 1) x := by
      have hin : HasDerivAt (fun z : ℝ ↦ z - lam * t) 1 x :=
        (hasDerivAt_id' x).sub_const (lam * t)
      simpa [Function.comp_def] using hd.hasDerivAt.comp x hin
    have ht_q := ht_d.congr_of_eventuallyEq ht_eq
    have hx_q := hx_d.congr_of_eventuallyEq hx_eq
    refine ⟨ht_q.differentiableAt, hx_q.differentiableAt, ?_⟩
    rw [ht_q.deriv, hx_q.deriv]
    ring
  · intro ha_b x t ⟨hx, hlt⟩
    have hpos : 0 < t - x / lam := by
      rw [sub_pos, div_lt_iff₀ hlam]
      linarith
    have hd : DifferentiableAt ℝ a_b (t - x / lam) :=
      (ha_b (t - x / lam) hpos).differentiableAt (Ioi_mem_nhds hpos)
    have ht_eq : (fun s ↦ quarterPlaneTransportSol lam a₀ a_b x s) =ᶠ[𝓝 t]
        (fun s ↦ a_b (s - x / lam)) := by
      filter_upwards [Ioi_mem_nhds ((div_lt_iff₀' hlam).mpr hlt)] with s hs
      have hnotle : ¬ lam * s ≤ x := not_le.mpr ((div_lt_iff₀' hlam).mp hs)
      simp [quarterPlaneTransportSol, hnotle]
    have hx_eq : (fun z ↦ quarterPlaneTransportSol lam a₀ a_b z t) =ᶠ[𝓝 x]
        (fun z ↦ a_b (t - z / lam)) := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      simp [quarterPlaneTransportSol, not_le.mpr hz]
    have ht_d : HasDerivAt (fun s ↦ a_b (s - x / lam)) (deriv a_b (t - x / lam) * 1) t := by
      have hin : HasDerivAt (fun s : ℝ ↦ s - x / lam) 1 t :=
        (hasDerivAt_id' t).sub_const (x / lam)
      simpa [Function.comp_def] using hd.hasDerivAt.comp t hin
    have hx_d : HasDerivAt (fun z ↦ a_b (t - z / lam))
        (deriv a_b (t - x / lam) * (-lam⁻¹)) x := by
      have hin : HasDerivAt (fun z : ℝ ↦ t - z / lam) (-lam⁻¹) x := by
        simpa [one_div] using ((hasDerivAt_id' x).div_const lam).const_sub t
      simpa [Function.comp_def] using hd.hasDerivAt.comp x hin
    have ht_q := ht_d.congr_of_eventuallyEq ht_eq
    have hx_q := hx_d.congr_of_eventuallyEq hx_eq
    refine ⟨ht_q.differentiableAt, hx_q.differentiableAt, ?_⟩
    rw [ht_q.deriv, hx_q.deriv]
    field_simp [hlam_ne]
    ring
  · intro ha₀ ha_b h0 hderiv0 x t ⟨hx, ht⟩
    rcases lt_trichotomy (lam * t) x with hlt | heq | hgt
    · -- Sector `lam * t < x`
      have ht_eq : (fun s ↦ quarterPlaneTransportSol lam a₀ a_b x s) =ᶠ[𝓝 t]
          (fun s ↦ a₀ (x - lam * s)) := by
        filter_upwards [Iio_mem_nhds ((lt_div_iff₀' hlam).mpr hlt)] with s hs
        simp [quarterPlaneTransportSol, (le_div_iff₀' hlam).mp (le_of_lt hs)]
      have hx_eq : (fun z ↦ quarterPlaneTransportSol lam a₀ a_b z t) =ᶠ[𝓝 x]
          (fun z ↦ a₀ (z - lam * t)) := by
        filter_upwards [Ioi_mem_nhds hlt] with z hz
        simp [quarterPlaneTransportSol, le_of_lt hz]
      have ht_d : HasDerivAt (fun s ↦ a₀ (x - lam * s)) (deriv a₀ (x - lam * t) * (-lam)) t := by
        have hin : HasDerivAt (fun s : ℝ ↦ x - lam * s) (-lam) t := by
          simpa using ((hasDerivAt_id' t).const_mul lam).const_sub x
        simpa [Function.comp_def] using (ha₀ (x - lam * t)).hasDerivAt.comp t hin
      have hx_d : HasDerivAt (fun z ↦ a₀ (z - lam * t)) (deriv a₀ (x - lam * t) * 1) x := by
        have hin : HasDerivAt (fun z : ℝ ↦ z - lam * t) 1 x :=
          (hasDerivAt_id' x).sub_const (lam * t)
        simpa [Function.comp_def] using (ha₀ (x - lam * t)).hasDerivAt.comp x hin
      have ht_q := ht_d.congr_of_eventuallyEq ht_eq
      have hx_q := hx_d.congr_of_eventuallyEq hx_eq
      exact ⟨ht_q.differentiableAt, hx_q.differentiableAt, by rw [ht_q.deriv, hx_q.deriv]; ring⟩
    · -- Characteristic ray `x = lam * t`
      have htx : t - x / lam = 0 := by rw [← heq, mul_div_cancel_left₀ t hlam_ne, sub_self]
      have hxt0 : x - lam * t = 0 := by linarith
      have hd_b_val : deriv a_b 0 = -lam * deriv a₀ 0 := by linarith
      have ht_left : HasDerivWithinAt (fun s ↦ quarterPlaneTransportSol lam a₀ a_b x s)
          (-lam * deriv a₀ 0) (Iic t) t := by
        have hin : HasDerivAt (fun s : ℝ ↦ x - lam * s) (-lam) t := by
          simpa using ((hasDerivAt_id' t).const_mul lam).const_sub x
        have hd0 : HasDerivAt (fun s ↦ a₀ (x - lam * s)) (-lam * deriv a₀ 0) t := by
          have hc : HasDerivAt (fun s ↦ a₀ (x - lam * s))
              (deriv a₀ (x - lam * t) * (-lam)) t := by
            simpa [Function.comp_def] using (ha₀ (x - lam * t)).hasDerivAt.comp t hin
          rw [hxt0] at hc
          convert hc using 1
          ring
        refine hd0.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
        · have hle : lam * s ≤ x := by nlinarith [mem_Iic.mp hs]
          simp [quarterPlaneTransportSol, hle]
        · simp [quarterPlaneTransportSol, heq.le]
      have ht_right : HasDerivWithinAt (fun s ↦ quarterPlaneTransportSol lam a₀ a_b x s)
          (-lam * deriv a₀ 0) (Ici t) t := by
        have hin : HasDerivAt (fun s : ℝ ↦ s - x / lam) 1 t :=
          (hasDerivAt_id' t).sub_const (x / lam)
        have hdb : HasDerivAt (fun s ↦ a_b (s - x / lam)) (-lam * deriv a₀ 0) t := by
          have hc : HasDerivAt (fun s ↦ a_b (s - x / lam))
              (deriv a_b (t - x / lam) * 1) t := by
            simpa [Function.comp_def] using (ha_b (t - x / lam)).hasDerivAt.comp t hin
          rw [htx, hd_b_val, mul_one] at hc
          exact hc
        refine hdb.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
        · rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hst
          · simp [quarterPlaneTransportSol, heq.le, hxt0, htx, h0]
          · have hnotle : ¬ lam * s ≤ x := by nlinarith
            simp [quarterPlaneTransportSol, hnotle]
        · simp [quarterPlaneTransportSol, heq.le, hxt0, htx, h0]
      have ht_full : HasDerivAt (fun s ↦ quarterPlaneTransportSol lam a₀ a_b x s)
          (-lam * deriv a₀ 0) t :=
        hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using ht_left.union ht_right)
      have hx_left : HasDerivWithinAt (fun z ↦ quarterPlaneTransportSol lam a₀ a_b z t)
          (deriv a₀ 0) (Iic x) x := by
        have hin : HasDerivAt (fun z : ℝ ↦ t - z / lam) (-lam⁻¹) x := by
          simpa [one_div] using ((hasDerivAt_id' x).div_const lam).const_sub t
        have hdb : HasDerivAt (fun z ↦ a_b (t - z / lam)) (deriv a₀ 0) x := by
          have hc : HasDerivAt (fun z ↦ a_b (t - z / lam))
              (deriv a_b (t - x / lam) * (-lam⁻¹)) x := by
            simpa [Function.comp_def] using (ha_b (t - x / lam)).hasDerivAt.comp x hin
          rw [htx, hd_b_val] at hc
          convert hc using 1
          field_simp [hlam_ne]
        refine hdb.hasDerivWithinAt.congr (fun z hz ↦ ?_) ?_
        · rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl | hzx
          · simp [quarterPlaneTransportSol, heq.le, hxt0, htx, h0]
          · have hnotle : ¬ lam * t ≤ z := by linarith
            simp [quarterPlaneTransportSol, hnotle]
        · simp [quarterPlaneTransportSol, heq.le, hxt0, htx, h0]
      have hx_right : HasDerivWithinAt (fun z ↦ quarterPlaneTransportSol lam a₀ a_b z t)
          (deriv a₀ 0) (Ici x) x := by
        have hin : HasDerivAt (fun z : ℝ ↦ z - lam * t) 1 x :=
          (hasDerivAt_id' x).sub_const (lam * t)
        have hd0 : HasDerivAt (fun z ↦ a₀ (z - lam * t)) (deriv a₀ 0) x := by
          have hc : HasDerivAt (fun z ↦ a₀ (z - lam * t))
              (deriv a₀ (x - lam * t) * 1) x := by
            simpa [Function.comp_def] using (ha₀ (x - lam * t)).hasDerivAt.comp x hin
          rw [hxt0, mul_one] at hc
          exact hc
        refine hd0.hasDerivWithinAt.congr (fun z hz ↦ ?_) ?_
        · have hle : lam * t ≤ z := by linarith [mem_Ici.mp hz]
          simp [quarterPlaneTransportSol, hle]
        · simp [quarterPlaneTransportSol, heq.le]
      have hx_full : HasDerivAt (fun z ↦ quarterPlaneTransportSol lam a₀ a_b z t)
          (deriv a₀ 0) x :=
        hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hx_left.union hx_right)
      refine ⟨ht_full.differentiableAt, hx_full.differentiableAt, ?_⟩
      rw [ht_full.deriv, hx_full.deriv]
      ring
    · -- Sector `x < lam * t`
      have ht_eq : (fun s ↦ quarterPlaneTransportSol lam a₀ a_b x s) =ᶠ[𝓝 t]
          (fun s ↦ a_b (s - x / lam)) := by
        filter_upwards [Ioi_mem_nhds ((div_lt_iff₀' hlam).mpr hgt)] with s hs
        simp [quarterPlaneTransportSol, not_le.mpr ((div_lt_iff₀' hlam).mp hs)]
      have hx_eq : (fun z ↦ quarterPlaneTransportSol lam a₀ a_b z t) =ᶠ[𝓝 x]
          (fun z ↦ a_b (t - z / lam)) := by
        filter_upwards [Iio_mem_nhds hgt] with z hz
        simp [quarterPlaneTransportSol, not_le.mpr hz]
      have ht_d : HasDerivAt (fun s ↦ a_b (s - x / lam)) (deriv a_b (t - x / lam) * 1) t := by
        have hin : HasDerivAt (fun s : ℝ ↦ s - x / lam) 1 t :=
          (hasDerivAt_id' t).sub_const (x / lam)
        simpa [Function.comp_def] using (ha_b (t - x / lam)).hasDerivAt.comp t hin
      have hx_d : HasDerivAt (fun z ↦ a_b (t - z / lam))
          (deriv a_b (t - x / lam) * (-lam⁻¹)) x := by
        have hin : HasDerivAt (fun z : ℝ ↦ t - z / lam) (-lam⁻¹) x := by
          simpa [one_div] using ((hasDerivAt_id' x).div_const lam).const_sub t
        simpa [Function.comp_def] using (ha_b (t - x / lam)).hasDerivAt.comp x hin
      have ht_q := ht_d.congr_of_eventuallyEq ht_eq
      have hx_q := hx_d.congr_of_eventuallyEq hx_eq
      refine ⟨ht_q.differentiableAt, hx_q.differentiableAt, ?_⟩
      rw [ht_q.deriv, hx_q.deriv]
      field_simp [hlam_ne]
      ring

/-- Uniqueness of the quarter-plane scalar transport solution when `λ > 0`. -/
theorem scalarTransport_pos_speed_unique {lam : ℝ} (hlam : 0 < lam) {a₀ a_b : ℝ → ℝ}
    {a : ℝ → ℝ → ℝ}
    (hsol : IsScalarTransportSolution lam {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} a)
    (hdiff : ∀ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 → DifferentiableAt ℝ (Function.uncurry a) p)
    (hic : ∀ x ≥ 0, a x 0 = a₀ x)
    (hbc : ∀ t > 0, a 0 t = a_b t) :
    ∀ x > 0, ∀ t > 0, a x t = quarterPlaneTransportSol lam a₀ a_b x t := by
  have hlam_ne : lam ≠ 0 := hlam.ne'
  intro x hx t ht
  by_cases hle : lam * t ≤ x
  · set y := x - lam * t
    have hy : 0 ≤ y := sub_nonneg.mpr hle
    have hconst := scalarTransport_const_along_characteristic (convex_Icc 0 t) hsol
      (x₀ := y)
      (fun s ⟨hs0, _⟩ ↦ ⟨by positivity, hs0⟩)
      (fun s ⟨hs0, _⟩ ↦ hdiff (y + lam * s, s) ⟨by positivity, hs0⟩)
      (right_mem_Icc.mpr ht.le) (left_mem_Icc.mpr ht.le)
    have hyt : y + lam * t = x := by dsimp [y]; ring
    rw [hyt, mul_zero, add_zero, hic y hy] at hconst
    simp only [quarterPlaneTransportSol, hle, ↓reduceIte]
    exact hconst
  · have hlt : x < lam * t := not_le.mp hle
    set τ := t - x / lam
    have hτ_pos : 0 < τ := by
      dsimp [τ]
      rw [sub_pos, div_lt_iff₀ hlam]
      linarith
    have hτ_le : τ ≤ t := by
      dsimp [τ]
      have hdiv : 0 ≤ x / lam := by positivity
      linarith
    have hconst := scalarTransport_const_along_characteristic (convex_Icc τ t) hsol
      (x₀ := -lam * τ)
      (fun s ⟨hsτ, _⟩ ↦ ⟨by nlinarith, by linarith⟩)
      (fun s ⟨hsτ, _⟩ ↦ hdiff (-lam * τ + lam * s, s) ⟨by nlinarith, by linarith⟩)
      (right_mem_Icc.mpr hτ_le) (left_mem_Icc.mpr hτ_le)
    have hxt : -lam * τ + lam * t = x := by
      dsimp [τ]
      field_simp [hlam_ne]
      ring
    have h0τ : -lam * τ + lam * τ = 0 := by ring
    rw [hxt, h0τ, hbc τ hτ_pos] at hconst
    simp only [quarterPlaneTransportSol, hle, ↓reduceIte]
    exact hconst

/-! ### 2.3 Linearized elastodynamics IBVP: Cases 1, 2, and 3 (`main.tex`, lines 317–455) -/

/-- Initial first Riemann invariant `w_{10}(x) = σ_0(x) - k u_0(x)` (`main.tex`, line 256). -/
@[expose] def initialRiemannOne (k : ℝ) (u₀ σ₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  σ₀ x - k * u₀ x

/-- Initial second Riemann invariant `w_{20}(x) = σ_0(x) + k u_0(x)` (`main.tex`, line 257). -/
@[expose] def initialRiemannTwo (k : ℝ) (u₀ σ₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  σ₀ x + k * u₀ x

private theorem isLinearizedElastodynamicsSolution_fromInvariants {k uBar : ℝ} (hk : k ≠ 0)
    {Ω : Set (ℝ × ℝ)} {w₁ w₂ : ℝ → ℝ → ℝ}
    (hs1 : IsScalarTransportSolution (uBar + k) Ω w₁)
    (hs2 : IsScalarTransportSolution (uBar - k) Ω w₂) :
    IsLinearizedElastodynamicsSolution k uBar Ω
      (velocityFromInvariants k w₁ w₂) (stressFromInvariants w₁ w₂) := by
  have hdiff : ∀ x t, (x, t) ∈ Ω →
      DifferentiableAt ℝ (fun s ↦ velocityFromInvariants k w₁ w₂ x s) t ∧
      DifferentiableAt ℝ (fun z ↦ velocityFromInvariants k w₁ w₂ z t) x ∧
      DifferentiableAt ℝ (fun s ↦ stressFromInvariants w₁ w₂ x s) t ∧
      DifferentiableAt ℝ (fun z ↦ stressFromInvariants w₁ w₂ z t) x := by
    intro x t hxt
    obtain ⟨h1t, h1x, _⟩ := hs1 x t hxt
    obtain ⟨h2t, h2x, _⟩ := hs2 x t hxt
    exact ⟨(h2t.fun_sub h1t).div_const (2 * k), (h2x.fun_sub h1x).div_const (2 * k),
      (h1t.fun_add h2t).div_const 2, (h1x.fun_add h2x).div_const 2⟩
  rw [isLinearizedElastodynamicsSolution_iff_riemannTransport hk hdiff]
  intro x t hxt
  have heq1 : (fun s ↦ fieldRiemannOne k (velocityFromInvariants k w₁ w₂)
      (stressFromInvariants w₁ w₂) x s) = fun s ↦ w₁ x s :=
    funext (fun s ↦ fieldRiemannOne_fromInvariants hk w₁ w₂ x s)
  have heq1x : (fun z ↦ fieldRiemannOne k (velocityFromInvariants k w₁ w₂)
      (stressFromInvariants w₁ w₂) z t) = fun z ↦ w₁ z t :=
    funext (fun z ↦ fieldRiemannOne_fromInvariants hk w₁ w₂ z t)
  have heq2 : (fun s ↦ fieldRiemannTwo k (velocityFromInvariants k w₁ w₂)
      (stressFromInvariants w₁ w₂) x s) = fun s ↦ w₂ x s :=
    funext (fun s ↦ fieldRiemannTwo_fromInvariants hk w₁ w₂ x s)
  have heq2x : (fun z ↦ fieldRiemannTwo k (velocityFromInvariants k w₁ w₂)
      (stressFromInvariants w₁ w₂) z t) = fun z ↦ w₂ z t :=
    funext (fun z ↦ fieldRiemannTwo_fromInvariants hk w₁ w₂ z t)
  rw [heq1, heq1x, heq2, heq2x]
  exact ⟨(hs1 x t hxt).2.2, (hs2 x t hxt).2.2⟩

/-- **Linearized IBVP Case 1 (`uBar + k < 0`, `main.tex`, lines 318–323)**: when `k > 0` and
`uBar + k < 0` (so both `uBar - k < 0` and `uBar + k < 0`), no boundary condition is required at
`x = 0`, and `w_1(x, t) = w_{10}(x - (uBar + k) t)`, `w_2(x, t) = w_{20}(x - (uBar - k) t)` gives a
classical solution of (2.1) on the entire quarter plane `x > 0, t > 0` satisfying the initial
condition `(u(x, 0), σ(x, 0)) = (u_0(x), σ_0(x))`. -/
theorem linearizedIBVP_case1_solution {k uBar : ℝ} (hk : 0 < k) (hcase1 : uBar + k < 0)
    {u₀ σ₀ : ℝ → ℝ} (hu₀ : DifferentiableOn ℝ u₀ (Ioi 0))
    (hσ₀ : DifferentiableOn ℝ σ₀ (Ioi 0)) :
    let w₁ : ℝ → ℝ → ℝ := fun x t ↦ initialRiemannOne k u₀ σ₀ (x - (uBar + k) * t)
    let w₂ : ℝ → ℝ → ℝ := fun x t ↦ initialRiemannTwo k u₀ σ₀ (x - (uBar - k) * t)
    let u := velocityFromInvariants k w₁ w₂
    let σ := stressFromInvariants w₁ w₂
    IsLinearizedElastodynamicsSolution k uBar quarterPlane u σ ∧
    HasQuarterPlaneInitialTrace u σ u₀ σ₀ := by
  have hk_ne : k ≠ 0 := hk.ne'
  have hcase1' : uBar - k < 0 := by linarith
  have hw10 : DifferentiableOn ℝ (initialRiemannOne k u₀ σ₀) (Ioi 0) :=
    hσ₀.fun_sub (hu₀.const_mul k)
  have hw20 : DifferentiableOn ℝ (initialRiemannTwo k u₀ σ₀) (Ioi 0) :=
    hσ₀.fun_add (hu₀.const_mul k)
  set w₁ : ℝ → ℝ → ℝ := fun x t ↦ initialRiemannOne k u₀ σ₀ (x - (uBar + k) * t)
  set w₂ : ℝ → ℝ → ℝ := fun x t ↦ initialRiemannTwo k u₀ σ₀ (x - (uBar - k) * t)
  have hs1 := (scalarTransport_neg_speed_solution_and_unique hcase1 hw10).1
  have hs2 := (scalarTransport_neg_speed_solution_and_unique hcase1' hw20).1
  refine ⟨isLinearizedElastodynamicsSolution_fromInvariants hk_ne hs1 hs2, ?_⟩
  intro x hx
  simp only [velocityFromInvariants, stressFromInvariants, w₁, w₂, initialRiemannOne,
    initialRiemannTwo, mul_zero, sub_zero]
  exact ⟨by field_simp [hk_ne]; ring, by ring⟩

/-- Equivalence of the linear boundary relation `α u + β σ = γ` with its Riemann-invariant form
`(k β + α) w_2 + (k β - α) w_1 = 2 k γ` (`main.tex`, lines 328–339). -/
theorem linearBoundaryRelation_iff_riemannInvariants {k : ℝ} (hk : k ≠ 0)
    (α β γ u σ : ℝ) :
    (α * u + β * σ = γ) ↔
      (k * β + α) * riemannInvariantTwo k (u, σ) +
        (k * β - α) * riemannInvariantOne k (u, σ) = 2 * k * γ := by
  simp only [riemannInvariantOne_apply, riemannInvariantTwo_apply]
  constructor
  · intro h
    linear_combination 2 * k * h
  · intro h
    have h2 : 2 * k * (α * u + β * σ - γ) = 0 := by linear_combination h
    have h3 : α * u + β * σ - γ = 0 :=
      (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hk)
    linarith

/-- **Literal printed formula** for `w_1(x, t)` in Section 2, Case 2 (`main.tex`, lines 354 and
361), which contains the duplicated factor `2 * k` (`(2 * k / (k * β - α)) * (2 * k * γ(...))`). -/
@[expose] def linearizedCase2W1Literal (k uBar α β : ℝ) (u₀ σ₀ γ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if (uBar + k) * t ≤ x then
    initialRiemannOne k u₀ σ₀ (x - (uBar + k) * t)
  else
    let τ := t - x / (uBar + k)
    (2 * k / (k * β - α)) * (2 * k * γ τ) -
      ((k * β + α) / (k * β - α)) * initialRiemannTwo k u₀ σ₀ ((k - uBar) * τ)

/-- **Counterexample to the literal duplicated-`2k` formula in `main.tex` lines 354 & 361**:
for `k = 1, uBar = 0, α = 0, β = 1, γ ≡ 1, u_0 ≡ 0, σ_0 ≡ 0` (so `uBar - k = -1 < 0 < 1 = uBar + k`
and `k β - α = 1 ≠ 0`), reconstructing `(u, σ)` from `linearizedCase2W1Literal` gives
`α u(0, t) + β σ(0, t) = 2 ≠ 1 = γ(t)` for every `t > 0`. -/
theorem not_linearizedCase2Literal_boundaryCondition :
    ∃ (k uBar α β : ℝ) (u₀ σ₀ γ : ℝ → ℝ),
      0 < k ∧ uBar - k < 0 ∧ 0 < uBar + k ∧ k * β - α ≠ 0 ∧
      ∀ t > 0,
        let w₁ := linearizedCase2W1Literal k uBar α β u₀ σ₀ γ
        let w₂ : ℝ → ℝ → ℝ := fun x s ↦ initialRiemannTwo k u₀ σ₀ (x - (uBar - k) * s)
        α * velocityFromInvariants k w₁ w₂ 0 t +
          β * stressFromInvariants w₁ w₂ 0 t ≠ γ t := by
  refine ⟨1, 0, 0, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1,
    zero_lt_one, by norm_num, by norm_num, by norm_num, ?_⟩
  intro t ht
  have hnotle : ¬ t ≤ 0 := not_le.mpr ht
  norm_num [velocityFromInvariants, stressFromInvariants, linearizedCase2W1Literal,
    quarterPlaneTransportSol, initialRiemannTwo, hnotle]

/-- **Repaired formula** for `w_1(x, t)` in Section 2, Case 2 (`uBar - k < 0 < uBar + k` and
`k β - α ≠ 0`), obtained by dividing line 338 `(k β + α) w_2(0, τ) + (k β - α) w_1(0, τ) = 2 k γ(τ)`
by `k β - α`. -/
@[expose] def linearizedCase2W1 (k uBar α β : ℝ) (u₀ σ₀ γ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  quarterPlaneTransportSol (uBar + k) (initialRiemannOne k u₀ σ₀)
    (fun τ ↦ (2 * k / (k * β - α)) * γ τ -
      ((k * β + α) / (k * β - α)) * initialRiemannTwo k u₀ σ₀ ((k - uBar) * τ)) x t

/-- **Linearized IBVP Case 2 (`uBar - k < 0 < uBar + k`, repaired `main.tex`, lines 326–366)**:
for `k > 0`, `uBar - k < 0 < uBar + k`, and `k β - α ≠ 0`, `(u, σ)` reconstructed from
`w_1 = linearizedCase2W1` and `w_2(x, t) = w_{20}(x - (uBar - k) t)` satisfies:
1. the initial condition `(u(x, 0), σ(x, 0)) = (u_0(x), σ_0(x))` for `x > 0`;
2. the exact boundary condition `α u(0, t) + β σ(0, t) = γ(t)` for `t > 0`;
3. the linearized elastodynamics system (2.1) classically on both open sectors `{x > (uBar + k) t,
   t > 0}` and `{0 < x < (uBar + k) t, t > 0}`. -/
theorem linearizedIBVP_case2_solution {k uBar α β : ℝ}
    (hk : 0 < k) (hneg : uBar - k < 0) (hpos : 0 < uBar + k) (hdet : k * β - α ≠ 0)
    {u₀ σ₀ γ : ℝ → ℝ}
    (hu₀ : DifferentiableOn ℝ u₀ (Ioi 0))
    (hσ₀ : DifferentiableOn ℝ σ₀ (Ioi 0))
    (hγ : DifferentiableOn ℝ γ (Ioi 0)) :
    let w₁ := linearizedCase2W1 k uBar α β u₀ σ₀ γ
    let w₂ : ℝ → ℝ → ℝ := fun x t ↦ initialRiemannTwo k u₀ σ₀ (x - (uBar - k) * t)
    let u := velocityFromInvariants k w₁ w₂
    let σ := stressFromInvariants w₁ w₂
    HasQuarterPlaneInitialTrace u σ u₀ σ₀ ∧
    (∀ t > 0, α * u 0 t + β * σ 0 t = γ t) ∧
    IsLinearizedElastodynamicsSolution k uBar
      {p : ℝ × ℝ | 0 < p.2 ∧ (uBar + k) * p.2 < p.1} u σ ∧
    IsLinearizedElastodynamicsSolution k uBar
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < (uBar + k) * p.2} u σ := by
  have hk_ne : k ≠ 0 := hk.ne'
  have hw10 : DifferentiableOn ℝ (initialRiemannOne k u₀ σ₀) (Ioi 0) :=
    hσ₀.fun_sub (hu₀.const_mul k)
  have hw20 : DifferentiableOn ℝ (initialRiemannTwo k u₀ σ₀) (Ioi 0) :=
    hσ₀.fun_add (hu₀.const_mul k)
  let w1b : ℝ → ℝ := fun τ ↦ (2 * k / (k * β - α)) * γ τ -
    ((k * β + α) / (k * β - α)) * initialRiemannTwo k u₀ σ₀ ((k - uBar) * τ)
  have hw1b : DifferentiableOn ℝ w1b (Ioi 0) := by
    have hcomp : DifferentiableOn ℝ
        (fun τ ↦ initialRiemannTwo k u₀ σ₀ ((k - uBar) * τ)) (Ioi 0) := by
      refine hw20.comp (differentiableOn_id.const_mul (k - uBar)) ?_
      intro τ hτ
      exact mul_pos (by linarith) hτ
    exact (hγ.const_mul _).fun_sub (hcomp.const_mul _)
  have hqp := quarterPlaneTransportSol_properties hpos (a₀ := initialRiemannOne k u₀ σ₀)
    (a_b := w1b)
  have hs2 := (scalarTransport_neg_speed_solution_and_unique hneg hw20).1
  set w₁ := linearizedCase2W1 k uBar α β u₀ σ₀ γ
  set w₂ : ℝ → ℝ → ℝ := fun x t ↦ initialRiemannTwo k u₀ σ₀ (x - (uBar - k) * t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hw1_0 : w₁ x 0 = initialRiemannOne k u₀ σ₀ x := hqp.1 x hx
    simp only [velocityFromInvariants, stressFromInvariants, hw1_0, w₂, initialRiemannOne,
      initialRiemannTwo, mul_zero, sub_zero]
    exact ⟨by field_simp [hk_ne]; ring, by ring⟩
  · intro t ht
    have hw1_b : w₁ 0 t = w1b t := hqp.2.1 t ht
    have hw2_b : w₂ 0 t = initialRiemannTwo k u₀ σ₀ ((k - uBar) * t) := by
      dsimp [w₂]
      congr 1
      ring
    rw [linearBoundaryRelation_iff_riemannInvariants hk_ne,
      show riemannInvariantTwo k (velocityFromInvariants k w₁ w₂ 0 t,
        stressFromInvariants w₁ w₂ 0 t) = w₂ 0 t from
        fieldRiemannTwo_fromInvariants hk_ne w₁ w₂ 0 t,
      show riemannInvariantOne k (velocityFromInvariants k w₁ w₂ 0 t,
        stressFromInvariants w₁ w₂ 0 t) = w₁ 0 t from
        fieldRiemannOne_fromInvariants hk_ne w₁ w₂ 0 t,
      hw1_b, hw2_b]
    dsimp [w1b]
    field_simp [hdet]
    ring
  · refine isLinearizedElastodynamicsSolution_fromInvariants hk_ne (hqp.2.2.1 hw10) ?_
    intro x t ⟨ht, hlt⟩
    exact hs2 x t ⟨lt_trans (mul_pos hpos ht) hlt, ht⟩
  · refine isLinearizedElastodynamicsSolution_fromInvariants hk_ne (hqp.2.2.2.1 hw1b) ?_
    intro x t ⟨hx, hlt⟩
    exact hs2 x t ⟨hx, pos_of_mul_pos_right (lt_trans hx hlt) hpos.le⟩

/-- Determinant identity for Section 2, Case 3 (`main.tex`, lines 428–447): transforming the
boundary matrix `!![α₁₁, β₁₁; α₂₂, β₂₂]` into Riemann-invariant coordinates `(w_2, w_1)` multiplies
its determinant by `2 k`, so invertibility is equivalent to `α₁₁ β₂₂ - β₁₁ α₂₂ ≠ 0` whenever
`k ≠ 0`. -/
theorem linearizedCase3_riemannBoundary_det (k α₁₁ β₁₁ α₂₂ β₂₂ : ℝ) :
    det !![α₁₁ + k * β₁₁, k * β₁₁ - α₁₁; α₂₂ + k * β₂₂, k * β₂₂ - α₂₂] =
      2 * k * det !![α₁₁, β₁₁; α₂₂, β₂₂] := by
  rw [det_fin_two_of, det_fin_two_of]
  ring

/-- Boundary value `w_{1b}(t)` solved from equations (2.5)–(2.6)
(`main.tex`, lines 387–394, 411–425). -/
@[expose] def linearizedCase3BoundaryW1 (k α₁₁ β₁₁ α₂₂ β₂₂ : ℝ) (γ₁ γ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  let d := α₁₁ * β₂₂ - β₁₁ * α₂₂
  ((α₁₁ + k * β₁₁) * γ₂ t - (α₂₂ + k * β₂₂) * γ₁ t) / d

/-- Boundary value `w_{2b}(t)` solved from equations (2.5)–(2.6)
(`main.tex`, lines 387–394, 411–425). -/
@[expose] def linearizedCase3BoundaryW2 (k α₁₁ β₁₁ α₂₂ β₂₂ : ℝ) (γ₁ γ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  let d := α₁₁ * β₂₂ - β₁₁ * α₂₂
  ((k * β₂₂ - α₂₂) * γ₁ t - (k * β₁₁ - α₁₁) * γ₂ t) / d

/-- Exact algebraic solution of equations (2.4)–(2.6) for `k ≠ 0` and `α₁₁ β₂₂ - β₁₁ α₂₂ ≠ 0`. -/
theorem linearizedCase3Boundary_solves_relations {k α₁₁ β₁₁ α₂₂ β₂₂ : ℝ}
    (hk : k ≠ 0) (hdet : α₁₁ * β₂₂ - β₁₁ * α₂₂ ≠ 0) (γ₁ γ₂ : ℝ → ℝ) (t : ℝ) :
    let w₁ := linearizedCase3BoundaryW1 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂
    let w₂ := linearizedCase3BoundaryW2 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂
    let u := (w₂ t - w₁ t) / (2 * k)
    let σ := (w₁ t + w₂ t) / 2
    ((α₁₁ + k * β₁₁) * w₂ t + (k * β₁₁ - α₁₁) * w₁ t = 2 * k * γ₁ t ∧
      (α₂₂ + k * β₂₂) * w₂ t + (k * β₂₂ - α₂₂) * w₁ t = 2 * k * γ₂ t) ∧
    (α₁₁ * u + β₁₁ * σ = γ₁ t ∧ α₂₂ * u + β₂₂ * σ = γ₂ t) := by
  dsimp only
  set d := α₁₁ * β₂₂ - β₁₁ * α₂₂
  have hd : d ≠ 0 := hdet
  have hw1 : linearizedCase3BoundaryW1 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂ t =
      ((α₁₁ + k * β₁₁) * γ₂ t - (α₂₂ + k * β₂₂) * γ₁ t) / d := rfl
  have hw2 : linearizedCase3BoundaryW2 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂ t =
      ((k * β₂₂ - α₂₂) * γ₁ t - (k * β₁₁ - α₁₁) * γ₂ t) / d := rfl
  rw [hw1, hw2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · field_simp [hd]; dsimp [d]; ring
  · field_simp [hd]; dsimp [d]; ring
  · field_simp [hk, hd]; dsimp [d]; ring
  · field_simp [hk, hd]; dsimp [d]; ring

/-- **Linearized IBVP Case 3 (`uBar - k > 0`, `main.tex`, lines 369–455)**: when `k > 0` and
`uBar - k > 0` (which implies `uBar + k > uBar - k > 0`), prescribing two linearly independent
boundary conditions (2.4) (`α₁₁ β₂₂ - β₁₁ α₂₂ ≠ 0`) yields an explicit quarter-plane solution via
(2.3) satisfying the initial data on `(0, ∞)`, both boundary conditions at `x = 0`, and the
linearized PDE system (2.1) on each smooth sector `{x > (uBar + k) t}`, `{(uBar - k) t < x <
(uBar + k) t}`, and `{0 < x < (uBar - k) t}`. -/
theorem linearizedIBVP_case3_solution {k uBar α₁₁ β₁₁ α₂₂ β₂₂ : ℝ}
    (hk : 0 < k) (hcase3 : 0 < uBar - k) (hdet : α₁₁ * β₂₂ - β₁₁ * α₂₂ ≠ 0)
    {u₀ σ₀ γ₁ γ₂ : ℝ → ℝ}
    (hu₀ : DifferentiableOn ℝ u₀ (Ioi 0))
    (hσ₀ : DifferentiableOn ℝ σ₀ (Ioi 0))
    (hγ₁ : DifferentiableOn ℝ γ₁ (Ioi 0))
    (hγ₂ : DifferentiableOn ℝ γ₂ (Ioi 0)) :
    let w₁ := quarterPlaneTransportSol (uBar + k) (initialRiemannOne k u₀ σ₀)
      (linearizedCase3BoundaryW1 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂)
    let w₂ := quarterPlaneTransportSol (uBar - k) (initialRiemannTwo k u₀ σ₀)
      (linearizedCase3BoundaryW2 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂)
    let u := velocityFromInvariants k w₁ w₂
    let σ := stressFromInvariants w₁ w₂
    0 < uBar + k ∧
    HasQuarterPlaneInitialTrace u σ u₀ σ₀ ∧
    (∀ t > 0, α₁₁ * u 0 t + β₁₁ * σ 0 t = γ₁ t ∧ α₂₂ * u 0 t + β₂₂ * σ 0 t = γ₂ t) ∧
    IsLinearizedElastodynamicsSolution k uBar
      {p : ℝ × ℝ | 0 < p.2 ∧ (uBar + k) * p.2 < p.1} u σ ∧
    IsLinearizedElastodynamicsSolution k uBar
      {p : ℝ × ℝ | (uBar - k) * p.2 < p.1 ∧ p.1 < (uBar + k) * p.2} u σ ∧
    IsLinearizedElastodynamicsSolution k uBar
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < (uBar - k) * p.2} u σ := by
  have hk_ne : k ≠ 0 := hk.ne'
  have hpos1 : 0 < uBar + k := by linarith
  have hw10 : DifferentiableOn ℝ (initialRiemannOne k u₀ σ₀) (Ioi 0) :=
    hσ₀.fun_sub (hu₀.const_mul k)
  have hw20 : DifferentiableOn ℝ (initialRiemannTwo k u₀ σ₀) (Ioi 0) :=
    hσ₀.fun_add (hu₀.const_mul k)
  have hw1b : DifferentiableOn ℝ (linearizedCase3BoundaryW1 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂) (Ioi 0) :=
    ((hγ₂.const_mul _).fun_sub (hγ₁.const_mul _)).div_const _
  have hw2b : DifferentiableOn ℝ (linearizedCase3BoundaryW2 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂) (Ioi 0) :=
    ((hγ₁.const_mul _).fun_sub (hγ₂.const_mul _)).div_const _
  have hqp1 := quarterPlaneTransportSol_properties hpos1 (a₀ := initialRiemannOne k u₀ σ₀)
    (a_b := linearizedCase3BoundaryW1 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂)
  have hqp2 := quarterPlaneTransportSol_properties hcase3 (a₀ := initialRiemannTwo k u₀ σ₀)
    (a_b := linearizedCase3BoundaryW2 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂)
  set w₁ := quarterPlaneTransportSol (uBar + k) (initialRiemannOne k u₀ σ₀)
    (linearizedCase3BoundaryW1 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂)
  set w₂ := quarterPlaneTransportSol (uBar - k) (initialRiemannTwo k u₀ σ₀)
    (linearizedCase3BoundaryW2 k α₁₁ β₁₁ α₂₂ β₂₂ γ₁ γ₂)
  let mk_sec : ∀ Ω : Set (ℝ × ℝ),
      IsScalarTransportSolution (uBar + k) Ω w₁ →
      IsScalarTransportSolution (uBar - k) Ω w₂ →
      IsLinearizedElastodynamicsSolution k uBar Ω
        (velocityFromInvariants k w₁ w₂) (stressFromInvariants w₁ w₂) :=
    fun _ hs1 hs2 ↦ isLinearizedElastodynamicsSolution_fromInvariants hk_ne hs1 hs2
  refine ⟨hpos1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [velocityFromInvariants, stressFromInvariants, hqp1.1 x hx, hqp2.1 x hx]
    simp only [initialRiemannOne, initialRiemannTwo]
    exact ⟨by field_simp [hk_ne]; ring, by ring⟩
  · intro t ht
    rw [velocityFromInvariants, stressFromInvariants, hqp1.2.1 t ht, hqp2.2.1 t ht]
    exact (linearizedCase3Boundary_solves_relations hk_ne hdet γ₁ γ₂ t).2
  · refine mk_sec _ (hqp1.2.2.1 hw10) (fun x t ⟨ht, hlt⟩ ↦ ?_)
    exact (hqp2.2.2.1 hw20) x t ⟨ht, by nlinarith⟩
  · refine mk_sec _ (fun x t ⟨hlt2, hlt1⟩ ↦ ?_) (fun x t ⟨hlt2, hlt1⟩ ↦ ?_)
    · have ht : 0 < t := by
        by_contra hnot
        have ht0 : t ≤ 0 := not_lt.mp hnot
        nlinarith
      have hx : 0 < x := lt_trans (mul_pos hcase3 ht) hlt2
      exact (hqp1.2.2.2.1 hw1b) x t ⟨hx, hlt1⟩
    · have ht : 0 < t := by
        by_contra hn
        nlinarith
      exact (hqp2.2.2.1 hw20) x t ⟨ht, hlt2⟩
  · refine mk_sec _ (fun x t ⟨hx, hlt2⟩ ↦ ?_) (hqp2.2.2.2.1 hw2b)
    have ht : 0 < t := pos_of_mul_pos_right (lt_trans hx hlt2) hcase3.le
    exact (hqp1.2.2.2.1 hw1b) x t ⟨hx, by nlinarith⟩

/-- Dirichlet boundary specialization (`α₁₁ = 1, β₁₁ = 0, α₂₂ = 0, β₂₂ = 1`, `main.tex`,
lines 449–454, repairing the minor subscript typo `β₁₁ = 1` on line 451): the boundary invariants
reduce to `w_{1b}(t) = γ_2(t) - k γ_1(t)` and `w_{2b}(t) = γ_2(t) + k γ_1(t)`, prescribing
`u(0, t) = γ_1(t)` and `σ(0, t) = γ_2(t)`. -/
theorem linearizedCase3Boundary_dirichlet (k : ℝ) (γ₁ γ₂ : ℝ → ℝ) (t : ℝ) :
    linearizedCase3BoundaryW1 k 1 0 0 1 γ₁ γ₂ t = γ₂ t - k * γ₁ t ∧
    linearizedCase3BoundaryW2 k 1 0 0 1 γ₁ γ₂ t = γ₂ t + k * γ₁ t := by
  simp only [linearizedCase3BoundaryW1, linearizedCase3BoundaryW2]
  exact ⟨by ring, by ring⟩

end Papers.arxiv_2408_08748
