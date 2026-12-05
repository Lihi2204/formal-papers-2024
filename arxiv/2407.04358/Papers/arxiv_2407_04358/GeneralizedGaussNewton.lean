/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Lin Xiao, "An Adaptive
   Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes", arXiv:2407.04358,
   https://arxiv.org/abs/2407.04358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04358.Deterministic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Gauss-Newton Perspective for NGN

Formalizes Section 3 of Antonio Orvieto and Lin Xiao, "An Adaptive
Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes" (`arXiv:2407.04358`):

* Composite objectives `f(x) = h(c(x))`, chain-rule gradient `∇f(x) = h'(c(x)) • ∇c(x)`, and
  second-order Hessian decomposition separating the `∇²c` curvature term from the rank-one term
  `q(x) • ⟨∇f(x), ·⟩ • ∇f(x)` where `q = h'' / (h')²`.
* The Generalized Gauss-Newton (GGN) quadratic surrogate `ggnApprox`, normal-equation solver
  `ggnNormalEq_solve_iff`, closed-form update `ggnUpdateVec`, and unique global minimizer theorem
  `isMinOn_ggnApprox_iff`.
* Exact reduction of the quadratic (`h(c) = c²`), monomial (`h(c) = (α / p) * c ^ p`), and
  negative-logarithm (`h(y) = -log y`) specializations.

## Source correspondence

Read against `main.tex` (`arXiv:2407.04358`):

* `\label{eq:ggn-hessian}`: `hasFDerivAt_comp_innerSL`, `hasFDerivAt_grad_comp_ggn`.
* `\label{eq:ggn-approx}`, `\label{eq:ggn-update}`: `ggnWeight`,
  `ggnApprox`, `ggnUpdateVec`, `ggnNormalEq_solve_iff`, `ggnApprox_sub_ggnUpdateVec`,
  `isMinOn_ggnApprox_iff`, `existsUnique_isMinOn_ggnApprox`.
* Quadratic, Monomial, and Negative logarithm examples (Section 3): `ggn_quadratic_eq_ngn`,
  `ggnWeight_monomial_eq`, `ggnWeight_negLog_eq_one`, `ggnUpdateVec_negLog_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_04358

open Set
open scoped RealInnerProductSpace

section GGNDefs

/-- Curvature weight `q = h'' / (h')²` appearing in the rank-one Gauss-Newton term. -/
@[expose] def ggnWeight (h' h'' : ℝ) : ℝ := h'' / h' ^ 2

/-- Defining formula for `ggnWeight`. -/
theorem ggnWeight_def (h' h'' : ℝ) : ggnWeight h' h'' = h'' / h' ^ 2 := rfl

section VecDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Generalized Gauss-Newton update vector
`-(σ / (1 + σ * q * ‖g‖²)) • g`. -/
@[expose] def ggnUpdateVec [NormedSpace ℝ H] (σ q : ℝ) (g : H) : H :=
  -(σ / (1 + σ * q * ‖g‖ ^ 2)) • g

/-- Defining formula for `ggnUpdateVec`. -/
theorem ggnUpdateVec_def [NormedSpace ℝ H] (σ q : ℝ) (g : H) :
    ggnUpdateVec σ q g = -(σ / (1 + σ * q * ‖g‖ ^ 2)) • g := rfl

variable [InnerProductSpace ℝ H]

/-- Generalized Gauss-Newton local quadratic model:
`f x + ⟪g, p⟫ + (1 / 2) * ((1 / σ) * ‖p‖² + q * ⟪g, p⟫²)`. -/
@[expose] def ggnApprox (σ q fx : ℝ) (g p : H) : ℝ :=
  fx + ⟪g, p⟫ + (1 / 2 : ℝ) * ((1 / σ) * ‖p‖ ^ 2 + q * ‖⟪g, p⟫‖ ^ 2)

/-- Defining formula for `ggnApprox`. -/
theorem ggnApprox_def (σ q fx : ℝ) (g p : H) :
    ggnApprox σ q fx g p = fx + ⟪g, p⟫ + (1 / 2 : ℝ) * ((1 / σ) * ‖p‖ ^ 2 + q * ⟪g, p⟫ ^ 2) := by
  simp [ggnApprox, Real.norm_eq_abs, sq_abs]

end VecDefs

end GGNDefs

section CompositeCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-order gradient chain rule for `f(x) = h(c(x))`:
`∇f(x) = h'(c(x)) • ∇c(x)`. -/
theorem hasFDerivAt_comp_innerSL {h : ℝ → ℝ} {c : H → ℝ} {gc : H → H} {x : H} {h' : ℝ}
    (hh : HasDerivAt h h' (c x)) (hc : HasFDerivAt c (innerSL ℝ (gc x)) x) :
    HasFDerivAt (fun y ↦ h (c y)) (innerSL ℝ (h' • gc x)) x := by
  have hcomp := hh.hasFDerivAt.comp x hc
  refine hcomp.congr_fderiv ?_
  ext v
  simp [mul_comm]

/-- Second-order Hessian decomposition:
if `c` has gradient field `gc` and second derivative `Hc` at `x`, and `h'` has derivative `h''`
at `c x`, then `y ↦ h'(c y) • gc y` has Fréchet derivative
`v ↦ h'(c x) • Hc v + q • (⟪gf, v⟫ • gf)` whenever `h'(c x) ≠ 0` and `gf = h'(c x) • gc x`. -/
theorem hasFDerivAt_grad_comp_ggn {hDeriv : ℝ → ℝ} {c : H → ℝ} {gc : H → H}
    {Hc : H →L[ℝ] H} {x : H} {h'' : ℝ}
    (hc : HasFDerivAt c (innerSL ℝ (gc x)) x) (hHc : HasFDerivAt gc Hc x)
    (hh' : HasDerivAt hDeriv h'' (c x)) (hh'ne : hDeriv (c x) ≠ 0) :
    let gf : H := hDeriv (c x) • gc x
    HasFDerivAt (fun y ↦ hDeriv (c y) • gc y)
      ((hDeriv (c x)) • Hc +
        (ggnWeight (hDeriv (c x)) h'') • ((innerSL ℝ gf).smulRight gf)) x := by
  intro gf
  have h1 : HasFDerivAt (fun y ↦ hDeriv (c y)) (h'' • innerSL ℝ (gc x)) x := by
    have hcomp := hh'.hasFDerivAt.comp x hc
    refine hcomp.congr_fderiv ?_
    ext v
    simp [mul_comm]
  have hprod := h1.smul hHc
  refine hprod.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul, gf, ggnWeight_def]
  have hin : ⟪hDeriv (c x) • gc x, v⟫ = hDeriv (c x) * ⟪gc x, v⟫ := real_inner_smul_left _ _ _
  rw [hin, smul_smul, smul_smul]
  congr 1
  congr 1
  field_simp [hh'ne]

end CompositeCalculus

section GGNOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact solution to the Generalized Gauss-Newton normal equation:
`g + ((1 / σ) • p + (q * ⟪g, p⟫) • g) = 0 ↔ p = ggnUpdateVec σ q g` whenever `0 < σ` and
`0 < 1 + σ * q * ‖g‖²`. -/
theorem ggnNormalEq_solve_iff {σ q : ℝ} (hσ : 0 < σ) (g p : H)
    (hpos : 0 < 1 + σ * q * ‖g‖ ^ 2) :
    g + ((1 / σ) • p + (q * ⟪g, p⟫) • g) = 0 ↔ p = ggnUpdateVec σ q g := by
  have hpos_ne : 1 + σ * q * ‖g‖ ^ 2 ≠ 0 := hpos.ne'
  constructor
  · intro hp
    have hin := congrArg (fun v ↦ ⟪g, v⟫) hp
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inner_zero_right] at hin
    have hgp : ⟪g, p⟫ = -(σ * ‖g‖ ^ 2 / (1 + σ * q * ‖g‖ ^ 2)) := by
      have hfac : (1 / σ + q * ‖g‖ ^ 2) * ⟪g, p⟫ = -‖g‖ ^ 2 := by linarith
      have hfac_pos : 0 < 1 / σ + q * ‖g‖ ^ 2 := by
        have : 1 / σ + q * ‖g‖ ^ 2 = (1 + σ * q * ‖g‖ ^ 2) / σ := by
          field_simp [hσ.ne']
        rw [this]
        exact div_pos hpos hσ
      apply mul_left_cancel₀ hfac_pos.ne'
      rw [hfac, mul_neg]
      have hmul : (1 / σ + q * ‖g‖ ^ 2) * (σ * ‖g‖ ^ 2) =
          ‖g‖ ^ 2 * (1 + σ * q * ‖g‖ ^ 2) := by
        field_simp [hσ.ne']
      rw [← mul_div_assoc, hmul, mul_div_cancel_right₀ _ hpos_ne]
    have hsm : (1 / σ) • p = -((1 + q * ⟪g, p⟫) • g) := by
      have h1 : (1 / σ) • p = -(g + (q * ⟪g, p⟫) • g) := by
        exact eq_neg_of_add_eq_zero_right (by
          have : g + (q * ⟪g, p⟫) • g + (1 / σ) • p = 0 := by
            rw [← hp]; abel
          exact this)
      rw [h1]
      congr 1
      rw [add_smul, one_smul]
    have hp_eq : p = σ • (-((1 + q * ⟪g, p⟫) • g)) := by
      rw [← hsm, smul_smul, one_div, mul_inv_cancel₀ hσ.ne', one_smul]
    rw [hp_eq, hgp, smul_neg, smul_smul, ggnUpdateVec_def, neg_smul]
    congr 1
    field_simp [hpos_ne]
    ring
  · intro hp
    have hc : 1 - (1 / σ) * (σ / (1 + σ * q * ‖g‖ ^ 2)) -
        q * (σ / (1 + σ * q * ‖g‖ ^ 2) * ‖g‖ ^ 2) = 0 := by
      field_simp [hσ.ne', hpos_ne]
      ring
    calc g + ((1 / σ) • p + (q * ⟪g, p⟫) • g)
        = g + ((1 / σ) • (-(σ / (1 + σ * q * ‖g‖ ^ 2)) • g) +
            (q * ⟪g, -(σ / (1 + σ * q * ‖g‖ ^ 2)) • g⟫) • g) := by
            rw [hp, ggnUpdateVec_def]
      _ = (1 - (1 / σ) * (σ / (1 + σ * q * ‖g‖ ^ 2)) -
            q * (σ / (1 + σ * q * ‖g‖ ^ 2) * ‖g‖ ^ 2)) • g := by
            rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
            module
      _ = 0 := by rw [hc, zero_smul]

/-- Exact quadratic excess of `ggnApprox σ q fx g` around `ggnUpdateVec σ q g`. -/
theorem ggnApprox_sub_ggnUpdateVec {σ q fx : ℝ} (hσ : 0 < σ) (g p : H)
    (hpos : 0 < 1 + σ * q * ‖g‖ ^ 2) :
    ggnApprox σ q fx g p - ggnApprox σ q fx g (ggnUpdateVec σ q g) =
      (1 / 2 : ℝ) * ((1 / σ) * ‖p - ggnUpdateVec σ q g‖ ^ 2 +
        q * ⟪g, p - ggnUpdateVec σ q g⟫ ^ 2) := by
  set pStar := ggnUpdateVec σ q g
  have hnormEq : g + ((1 / σ) • pStar + (q * ⟪g, pStar⟫) • g) = 0 :=
    (ggnNormalEq_solve_iff hσ g pStar hpos).2 rfl
  have horth : ⟪g, p - pStar⟫ + (1 / σ) * ⟪pStar, p - pStar⟫ +
      q * ⟪g, pStar⟫ * ⟪g, p - pStar⟫ = 0 := by
    have hin := congrArg (fun v ↦ ⟪v, p - pStar⟫) hnormEq
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hin
    linarith
  have hexp_norm : ‖p‖ ^ 2 - ‖pStar‖ ^ 2 =
      2 * ⟪pStar, p - pStar⟫ + ‖p - pStar‖ ^ 2 := by
    have h := norm_add_sq_real pStar (p - pStar)
    rw [add_sub_cancel] at h
    linarith
  have hexp_in : ⟪g, p⟫ ^ 2 - ⟪g, pStar⟫ ^ 2 =
      2 * ⟪g, pStar⟫ * ⟪g, p - pStar⟫ + ⟪g, p - pStar⟫ ^ 2 := by
    have hlin : ⟪g, p⟫ = ⟪g, pStar⟫ + ⟪g, p - pStar⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hlin]
    ring
  have hlin_sub : ⟪g, p⟫ - ⟪g, pStar⟫ = ⟪g, p - pStar⟫ := by rw [← inner_sub_right]
  rw [ggnApprox_def, ggnApprox_def]
  calc fx + ⟪g, p⟫ + 1 / 2 * (1 / σ * ‖p‖ ^ 2 + q * ⟪g, p⟫ ^ 2) -
        (fx + ⟪g, pStar⟫ + 1 / 2 * (1 / σ * ‖pStar‖ ^ 2 + q * ⟪g, pStar⟫ ^ 2))
      = ⟪g, p - pStar⟫ + (1 / 2 : ℝ) * ((1 / σ) * (‖p‖ ^ 2 - ‖pStar‖ ^ 2) +
          q * (⟪g, p⟫ ^ 2 - ⟪g, pStar⟫ ^ 2)) := by rw [← hlin_sub]; ring
    _ = ⟪g, p - pStar⟫ + (1 / 2 : ℝ) *
          ((1 / σ) * (2 * ⟪pStar, p - pStar⟫ + ‖p - pStar‖ ^ 2) +
            q * (2 * ⟪g, pStar⟫ * ⟪g, p - pStar⟫ + ⟪g, p - pStar⟫ ^ 2)) := by
          rw [hexp_norm, hexp_in]
    _ = (1 / 2 : ℝ) * ((1 / σ) * ‖p - pStar‖ ^ 2 + q * ⟪g, p - pStar⟫ ^ 2) := by
          linarith

/-- Global minimizer characterization for `ggnApprox` when `0 < σ` and `0 ≤ q`. -/
theorem isMinOn_ggnApprox_iff {σ q fx : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q) (g p : H) :
    IsMinOn (ggnApprox σ q fx g) univ p ↔ p = ggnUpdateVec σ q g := by
  have hpos : 0 < 1 + σ * q * ‖g‖ ^ 2 := by positivity
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := sub_nonpos.2 (hmin (ggnUpdateVec σ q g))
    rw [ggnApprox_sub_ggnUpdateVec hσ g p hpos] at hle
    have hq_nn : 0 ≤ q * ⟪g, p - ggnUpdateVec σ q g⟫ ^ 2 := mul_nonneg hq (sq_nonneg _)
    have hnorm : (1 / σ) * ‖p - ggnUpdateVec σ q g‖ ^ 2 ≤ 0 := by linarith
    have hzero : ‖p - ggnUpdateVec σ q g‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hnorm (by positivity)
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (p - ggnUpdateVec σ q g)]))
  · rintro rfl q'
    have hnn : 0 ≤ ggnApprox σ q fx g q' - ggnApprox σ q fx g (ggnUpdateVec σ q g) := by
      rw [ggnApprox_sub_ggnUpdateVec hσ g q' hpos]
      positivity
    exact sub_nonneg.1 hnn

/-- Existence and uniqueness of the global minimizer of `ggnApprox` for `0 < σ` and `0 ≤ q`. -/
theorem existsUnique_isMinOn_ggnApprox {σ q fx : ℝ} (hσ : 0 < σ) (hq : 0 ≤ q) (g : H) :
    ∃! p : H, IsMinOn (ggnApprox σ q fx g) univ p :=
  ⟨ggnUpdateVec σ q g, (isMinOn_ggnApprox_iff hσ hq g _).2 rfl,
    fun _ hp ↦ (isMinOn_ggnApprox_iff hσ hq g _).1 hp⟩

end GGNOptimality

section Examples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Quadratic example (`h(c) = c²`, `c(x) = √(f x)`):** for `f x > 0`, `q = 1 / (2 * f x)`
and `ggnApprox` / `ggnUpdateVec` reduce identically to `ngnApprox` and `ngnUpdateVec`. -/
theorem ggn_quadratic_eq_ngn {σ : ℝ} {f : H → ℝ} {g : H → H} {x : H} (hfx : 0 < f x) (p : H) :
    let q := ggnWeight (2 * Real.sqrt (f x)) 2
    q = 1 / (2 * f x) ∧
      ggnApprox σ q (f x) (g x) p = ngnApprox σ f g x p ∧
      ggnUpdateVec σ q (g x) = ngnUpdateVec σ f g x := by
  intro q
  have hsq : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfx.le
  have hq : q = 1 / (2 * f x) := by
    dsimp only [q, ggnWeight]
    rw [mul_pow, hsq]
    have hfne : f x ≠ 0 := hfx.ne'
    field_simp
  refine ⟨hq, ?_, ?_⟩
  · rw [hq, ggnApprox_def, ngnApprox_def]
    have hsr : Real.sqrt (f x) ≠ 0 := (Real.sqrt_pos.2 hfx).ne'
    field_simp [hfx.ne', hsr]
    rw [hsq]
    ring
  · rw [hq, ggnUpdateVec_def, ngnUpdateVec_def, ngnStepsize_def]
    congr 1
    ring_nf

/-- **Monomial example (`h(c) = (α / p) * c^p`):** for `p > 1`, `α > 0`, `c > 0`,
`h'(c) = α * c^(p - 1)` and `h''(c) = α * (p - 1) * c^(p - 2)` satisfy
`ggnWeight h' h'' = 1 / ((p / (p - 1)) * ((α / p) * c ^ p))`. -/
theorem ggnWeight_monomial_eq {α p c : ℝ} (hα : 0 < α) (hp : 1 < p) (hc : 0 < c) :
    let h : ℝ → ℝ := fun t ↦ (α / p) * t ^ p
    let h' : ℝ → ℝ := fun t ↦ α * t ^ (p - 1)
    let h'' : ℝ → ℝ := fun t ↦ α * (p - 1) * t ^ (p - 2)
    HasDerivAt h (h' c) c ∧ HasDerivAt h' (h'' c) c ∧
      ggnWeight (h' c) (h'' c) = 1 / ((p / (p - 1)) * h c) := by
  intro h h' h''
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hderiv1 : HasDerivAt h (h' c) c := by
    have hr := (Real.hasDerivAt_rpow_const (Or.inl hc.ne') (p := p)).const_mul (α / p)
    refine hr.congr_deriv ?_
    dsimp only [h']
    field_simp [hp0]
  have hderiv2 : HasDerivAt h' (h'' c) c := by
    have hr := (Real.hasDerivAt_rpow_const (Or.inl hc.ne') (p := p - 1)).const_mul α
    refine hr.congr_deriv ?_
    dsimp only [h'']
    rw [show p - 1 - 1 = p - 2 by ring]
    ring
  refine ⟨hderiv1, hderiv2, ?_⟩
  rw [ggnWeight_def]
  dsimp only [h, h', h'']
  have hpow1 : c ^ (p - 2) / (c ^ (p - 1)) ^ 2 = (c ^ p)⁻¹ := by
    have h1 : (c ^ (p - 1)) ^ 2 = c ^ (2 * (p - 1)) := by
      rw [← Real.rpow_natCast (c ^ (p - 1)) 2, ← Real.rpow_mul hc.le, Nat.cast_ofNat, mul_comm]
    rw [h1, ← Real.rpow_sub hc, show p - 2 - 2 * (p - 1) = -p by ring, Real.rpow_neg hc.le]
  calc (α * (p - 1) * c ^ (p - 2)) / (α * c ^ (p - 1)) ^ 2
      = ((p - 1) / α) * (c ^ (p - 2) / (c ^ (p - 1)) ^ 2) := by
          have hαne : α ≠ 0 := hα.ne'
          have hcne : c ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
          field_simp
    _ = ((p - 1) / α) * (c ^ p)⁻¹ := by rw [hpow1]
    _ = 1 / ((p / (p - 1)) * ((α / p) * c ^ p)) := by
          have hcne : c ^ p ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
          field_simp [hp0, hp1, hα.ne', hcne]

/-- **Negative-logarithm example (`h(y) = -log y`):** for `y > 0`, `h'(y) = -y⁻¹`,
`h''(y) = y⁻²`, and `ggnWeight h' h'' = 1`. -/
theorem ggnWeight_negLog_eq_one {y : ℝ} (hy : 0 < y) :
    let h : ℝ → ℝ := fun t ↦ -Real.log t
    let h' : ℝ → ℝ := fun t ↦ -t⁻¹
    let h'' : ℝ → ℝ := fun t ↦ t ^ (-2 : ℤ)
    HasDerivAt h (h' y) y ∧ HasDerivAt h' (h'' y) y ∧ ggnWeight (h' y) (h'' y) = 1 := by
  intro h h' h''
  have hd1 : HasDerivAt h (h' y) y := (Real.hasDerivAt_log hy.ne').neg
  have hd2 : HasDerivAt h' (h'' y) y := by
    have hinv := (hasDerivAt_inv hy.ne').neg
    refine hinv.congr_deriv ?_
    dsimp only [h'']
    rw [neg_neg, zpow_neg, zpow_two, ← sq]
  refine ⟨hd1, hd2, ?_⟩
  rw [ggnWeight_def]
  dsimp only [h', h'']
  rw [zpow_neg, zpow_two, ← sq, neg_sq, inv_pow, div_self (inv_ne_zero (pow_ne_zero 2 hy.ne'))]

/-- For the negative-logarithm choice `q = 1`, `ggnUpdateVec` equals
`-(σ / (1 + σ * ‖g‖²)) • g` (scalar Levenberg-Marquardt for log-likelihood loss). -/
theorem ggnUpdateVec_negLog_eq (σ : ℝ) (g : H) :
    ggnUpdateVec σ 1 g = -(σ / (1 + σ * ‖g‖ ^ 2)) • g := by
  rw [ggnUpdateVec_def, mul_one]

end Examples

end Papers.arxiv_2407_04358

end
