module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, Arjen Doelman, Peter van
   Heijster, Daniel Levy, Philip Maini, Erin Okey, Paige Yeung, "Deformations of acid-mediated
   invasive tumors in a model with Allee effect", arXiv:2408.16172,
   https://arxiv.org/abs/2408.16172. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16172.LinearStability
public import Papers.arxiv_2408_16172.ReducedAndSingularOrbits
public import TauCeti.MeasureTheory.Integral.Exp.Decay
public import TauCeti.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast and Slow Adjoint Formulations, Leading-Order Fast Adjoint, and Jump Matching

This module formalizes the first half of Section 3.2 (lines 788--908 and 938--941) of
`arXiv:2408.16172` under standard Lean axioms:

- `SatisfiesAdjointFastForm`, `SatisfiesAdjointSlowForm`, `adjointOpLA_zero_iff_fastForm`, and
  `adjointFastForm_iff_slowForm`: fast (`\xi`) and slow (`\zeta = \varepsilon \xi`) formulations
  `\eqref{eq:fastpart}` and `\eqref{eq:slowpart}` of `\eqref{eq:adjointequation}`.
- `uStar`, `diffusivityStar`, `cStar`, `vStar`, `qStar`, `vBarStar`, `fastReducedAdjointLvA`,
  `fastReducedAdjointLvA_vBarStar_eq_zero`, `vBarStar_pos`, `vBarStar_le_exp_neg_abs`,
  `deriv_vBarStar_le_exp_neg_abs`, and `wBar_eq_zero_of_fastReducedAdjoint`: leading-order fast
  profiles, the fast reduced adjoint `\bar{v}_*`, exponential decay, `L^1(\mathbb{R})` bounds,
  and solvability forcing `\bar{w}_* = 0`.
- `uBarStar`, `uBarStarGeneral`, `uBarStar_le_exp_neg_abs`, `uBarStarGeneral_le_exp_neg_abs`,
  `hasDerivAt_uBarStar`, `uBarStar_solves_adjointODE`, `uBarStarGeneral_solves_adjointODE`,
  `integral_deriv_vStar_mul_deriv_vBarStar`, and `integral_uBarStarGeneral`: leading-order fast
  `u`-adjoint `\bar{u}_*`, its ODE, exponential decay, and exact `L^1(\mathbb{R})` identities.
- `fMinus`, `fPlus`, `deriv_fPlus_eq_neg_Gw_div_Gv`, `slowAdjointCoeff`,
  `slowOrbitZero_solves_slow_adjoint`, `wPlusOrbit_solves_slow_adjoint`, `alphaRatio`,
  `slow_adjoint_deriv_jump_at_zero`, and `alphaRatio_jump_matching`: slow-field reduced adjoints
  `\eqref{eq:reduced_adjoint_slow}` and the jump matching ratio `\eqref{eq:alpharatio}`.
- As documented in `Errata.lean`, the `\int_\xi^\infty` representation `uBarStar` converges when
  `0 < c_*`, while `uBarStarGeneral` adapts the integration ray for arbitrary `c_* \neq 0`.
-/

namespace Papers.arxiv_2408_16172

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

/-! ### 1. Fast and Slow Adjoint Formulations -/

section FastAndSlowAdjointFormulations

/-- Fast-coordinate formulation of the homogeneous adjoint system for `C²` `(u, v, w)`. -/
def SatisfiesAdjointFastForm (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 w ∧ ∀ ξ : ℝ,
    c_h * deriv u ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ + deriv v_h ξ * deriv v ξ = 0 ∧
    (1 + κ - u_h ξ) * deriv (deriv v) ξ + c_h * deriv v ξ +
      reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ + δ₃ * w ξ - deriv u_h ξ * deriv v ξ = 0 ∧
    deriv (deriv w) ξ + ε ^ 2 * c_h * deriv w ξ +
      ε ^ 2 * (reactionFw δ₁ (u_h ξ) * u ξ + reactionGw δ₂ (v_h ξ) * v ξ - δ₃ * w ξ) = 0

theorem satisfiesAdjointFastForm_def (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) :
    SatisfiesAdjointFastForm a κ δ₁ δ₂ δ₃ ρ ε c_h = fun u_h v_h w_h u v w ↦
      ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 w ∧ ∀ ξ : ℝ,
        c_h * deriv u ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ + deriv v_h ξ * deriv v ξ = 0 ∧
        (1 + κ - u_h ξ) * deriv (deriv v) ξ + c_h * deriv v ξ +
          reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ + δ₃ * w ξ - deriv u_h ξ * deriv v ξ = 0 ∧
        deriv (deriv w) ξ + ε ^ 2 * c_h * deriv w ξ +
          ε ^ 2 * (reactionFw δ₁ (u_h ξ) * u ξ + reactionGw δ₂ (v_h ξ) * v ξ - δ₃ * w ξ) = 0 :=
  rfl

@[simp, grind =]
theorem satisfiesAdjointFastForm_iff (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ) :
    SatisfiesAdjointFastForm a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ↔
      ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 w ∧ ∀ ξ : ℝ,
        c_h * deriv u ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ + deriv v_h ξ * deriv v ξ = 0 ∧
        (1 + κ - u_h ξ) * deriv (deriv v) ξ + c_h * deriv v ξ +
          reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ + δ₃ * w ξ - deriv u_h ξ * deriv v ξ = 0 ∧
        deriv (deriv w) ξ + ε ^ 2 * c_h * deriv w ξ +
          ε ^ 2 * (reactionFw δ₁ (u_h ξ) * u ξ + reactionGw δ₂ (v_h ξ) * v ξ - δ₃ * w ξ) = 0 :=
  Iff.rfl

/-- Slow-coordinate formulation of the homogeneous adjoint system in `ζ = ε ξ`. -/
def SatisfiesAdjointSlowForm (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 w ∧ ∀ ζ : ℝ,
    ε * c_h * deriv u ζ + reactionFu δ₁ (u_h (ζ / ε)) (w_h (ζ / ε)) * u ζ +
      ε ^ 2 * deriv (fun z ↦ v_h (z / ε)) ζ * deriv v ζ = 0 ∧
    ε ^ 2 * (1 + κ - u_h (ζ / ε)) * deriv (deriv v) ζ + ε * c_h * deriv v ζ +
      reactionGv a δ₂ ρ (v_h (ζ / ε)) (w_h (ζ / ε)) * v ζ + δ₃ * w ζ -
      ε ^ 2 * deriv (fun z ↦ u_h (z / ε)) ζ * deriv v ζ = 0 ∧
    deriv (deriv w) ζ + ε * c_h * deriv w ζ +
      reactionFw δ₁ (u_h (ζ / ε)) * u ζ + reactionGw δ₂ (v_h (ζ / ε)) * v ζ - δ₃ * w ζ = 0

theorem satisfiesAdjointSlowForm_def (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) :
    SatisfiesAdjointSlowForm a κ δ₁ δ₂ δ₃ ρ ε c_h = fun u_h v_h w_h u v w ↦
      ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 w ∧ ∀ ζ : ℝ,
        ε * c_h * deriv u ζ + reactionFu δ₁ (u_h (ζ / ε)) (w_h (ζ / ε)) * u ζ +
          ε ^ 2 * deriv (fun z ↦ v_h (z / ε)) ζ * deriv v ζ = 0 ∧
        ε ^ 2 * (1 + κ - u_h (ζ / ε)) * deriv (deriv v) ζ + ε * c_h * deriv v ζ +
          reactionGv a δ₂ ρ (v_h (ζ / ε)) (w_h (ζ / ε)) * v ζ + δ₃ * w ζ -
          ε ^ 2 * deriv (fun z ↦ u_h (z / ε)) ζ * deriv v ζ = 0 ∧
        deriv (deriv w) ζ + ε * c_h * deriv w ζ +
          reactionFw δ₁ (u_h (ζ / ε)) * u ζ + reactionGw δ₂ (v_h (ζ / ε)) * v ζ - δ₃ * w ζ = 0 :=
  rfl

@[simp, grind =]
theorem satisfiesAdjointSlowForm_iff (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ) :
    SatisfiesAdjointSlowForm a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ↔
      ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ContDiff ℝ 2 w ∧ ∀ ζ : ℝ,
        ε * c_h * deriv u ζ + reactionFu δ₁ (u_h (ζ / ε)) (w_h (ζ / ε)) * u ζ +
          ε ^ 2 * deriv (fun z ↦ v_h (z / ε)) ζ * deriv v ζ = 0 ∧
        ε ^ 2 * (1 + κ - u_h (ζ / ε)) * deriv (deriv v) ζ + ε * c_h * deriv v ζ +
          reactionGv a δ₂ ρ (v_h (ζ / ε)) (w_h (ζ / ε)) * v ζ + δ₃ * w ζ -
          ε ^ 2 * deriv (fun z ↦ u_h (z / ε)) ζ * deriv v ζ = 0 ∧
        deriv (deriv w) ζ + ε * c_h * deriv w ζ +
          reactionFw δ₁ (u_h (ζ / ε)) * u ζ + reactionGw δ₂ (v_h (ζ / ε)) * v ζ - δ₃ * w ζ = 0 :=
  Iff.rfl

/-- Equivalence between `adjointOpLA = 0` and `SatisfiesAdjointFastForm` when `ε ≠ 0`. -/
theorem adjointOpLA_zero_iff_fastForm {a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ} {u_h v_h w_h u v w : ℝ → ℝ}
    (hε : ε ≠ 0) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) :
    (∀ ξ : ℝ, adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w ξ = 0) ↔
      SatisfiesAdjointFastForm a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  rw [satisfiesAdjointFastForm_iff]
  refine ⟨fun h ↦ ⟨hu, hv, hw, fun ξ ↦ ?_⟩, fun ⟨_, _, _, h⟩ ξ ↦ ?_⟩
  · have hξ := h ξ; rw [adjointOpLA_apply, Prod.mk_eq_zero, Prod.mk_eq_zero] at hξ
    rcases hξ with ⟨h1, h2, h3⟩
    have h3' : ε ^ 2 * (reactionFw δ₁ (u_h ξ) * u ξ + reactionGw δ₂ (v_h ξ) * v ξ +
        1 / ε ^ 2 * deriv (deriv w) ξ + c_h * deriv w ξ - δ₃ * w ξ) = 0 := by rw [h3, mul_zero]
    field_simp [hε2] at h3'; exact ⟨h1, by linarith, by linarith⟩
  · obtain ⟨h1, h2, h3⟩ := h ξ; rw [adjointOpLA_apply, Prod.mk_eq_zero, Prod.mk_eq_zero]
    exact ⟨h1, by linarith, by field_simp [hε2]; linarith⟩

private lemma deriv_comp_mul_left {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (ε x : ℝ) :
    deriv (fun t ↦ f (ε * t)) x = ε * deriv f (ε * x) :=
  ((((hf.differentiable (by decide)) (ε * x)).hasDerivAt.comp x
    (by simpa using (hasDerivAt_id x).const_mul ε)).congr_deriv (mul_comm _ _)).deriv

private lemma deriv2_comp_mul_left {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (ε x : ℝ) :
    deriv (deriv (fun t ↦ f (ε * t))) x = ε ^ 2 * deriv (deriv f) (ε * x) := by
  rw [show deriv (fun t ↦ f (ε * t)) = fun t ↦ ε * deriv f (ε * t) from
    funext (deriv_comp_mul_left hf ε)]
  exact ((((((hf.deriv' (n := 1)).differentiable (by decide)) (ε * x)).hasDerivAt.comp x
    (by simpa using (hasDerivAt_id x).const_mul ε)).const_mul ε).congr_deriv (by ring)).deriv

private lemma deriv_comp_div_right {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {ε : ℝ} (hε : ε ≠ 0)
    (ζ : ℝ) :
    deriv (fun z ↦ f (z / ε)) ζ = (1 / ε) * deriv f (ζ / ε) :=
  ((((hf.differentiable (by decide)) (ζ / ε)).hasDerivAt.comp ζ
    (by simpa [div_eq_mul_inv] using (hasDerivAt_id ζ).div_const ε)).congr_deriv
    (by field_simp [hε])).deriv

/-- Equivalence between fast- and slow-coordinate adjoint formulations for `0 < ε`. -/
theorem adjointFastForm_iff_slowForm {a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ} {u_h v_h w_h u v w : ℝ → ℝ}
    (hε : 0 < ε) (huh : ContDiff ℝ 2 u_h) (hvh : ContDiff ℝ 2 v_h) :
    SatisfiesAdjointFastForm a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h
        (fun ξ ↦ u (ε * ξ)) (fun ξ ↦ v (ε * ξ)) (fun ξ ↦ w (ε * ξ)) ↔
      SatisfiesAdjointSlowForm a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w := by
  have hε_ne : ε ≠ 0 := hε.ne'; have hε2_ne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε_ne
  have unscale : ∀ g : ℝ → ℝ, ContDiff ℝ 2 (fun ξ ↦ g (ε * ξ)) → ContDiff ℝ 2 g := fun g hg ↦ by
    rw [show g = fun ζ ↦ (fun ξ ↦ g (ε * ξ)) (ε⁻¹ * ζ) from
      funext fun ζ ↦ by dsimp only; rw [mul_inv_cancel_left₀ hε_ne]]
    exact hg.comp (contDiff_const.mul contDiff_id)
  rw [satisfiesAdjointFastForm_iff, satisfiesAdjointSlowForm_iff]
  constructor
  · rintro ⟨hu_f, hv_f, hw_f, hfast⟩
    have hu := unscale u hu_f; have hv := unscale v hv_f; have hw := unscale w hw_f
    refine ⟨hu, hv, hw, fun ζ ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hfast (ζ / ε); have hmul : ε * (ζ / ε) = ζ := mul_div_cancel₀ ζ hε_ne
    rw [deriv_comp_mul_left hu ε (ζ / ε), deriv_comp_mul_left hv ε (ζ / ε), hmul] at h1
    rw [deriv2_comp_mul_left hv ε (ζ / ε), deriv_comp_mul_left hv ε (ζ / ε), hmul] at h2
    rw [deriv2_comp_mul_left hw ε (ζ / ε), deriv_comp_mul_left hw ε (ζ / ε), hmul] at h3
    rw [deriv_comp_div_right hvh hε_ne ζ, deriv_comp_div_right huh hε_ne ζ]
    exact ⟨by field_simp [hε_ne]; linarith, by field_simp [hε_ne]; linarith,
      mul_left_cancel₀ hε2_ne (by linear_combination h3)⟩
  · rintro ⟨hu, hv, hw, hslow⟩
    refine ⟨hu.comp (contDiff_const.mul contDiff_id), hv.comp (contDiff_const.mul contDiff_id),
      hw.comp (contDiff_const.mul contDiff_id), fun ξ ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hslow (ε * ξ)
    have hdiv : ε * ξ / ε = ξ := mul_div_cancel_left₀ ξ hε_ne
    rw [deriv_comp_div_right hvh hε_ne (ε * ξ), hdiv] at h1
    rw [deriv_comp_div_right huh hε_ne (ε * ξ), hdiv] at h2; rw [hdiv] at h3
    rw [deriv_comp_mul_left hu ε ξ, deriv_comp_mul_left hv ε ξ, deriv2_comp_mul_left hv ε ξ,
      deriv2_comp_mul_left hw ε ξ, deriv_comp_mul_left hw ε ξ]
    exact ⟨by field_simp [hε_ne] at h1; linarith, by field_simp [hε_ne] at h2; linarith,
      by linear_combination ε ^ 2 * h3⟩

end FastAndSlowAdjointFormulations

/-! ### 2. Leading-Order Fast Front Data and Fast Reduced Adjoint -/

section FastReducedAdjoint

/-- Leading-order normal-cell density `u_*(w)` on the active critical manifold. -/
noncomputable def uStar (δ₁ w : ℝ) : ℝ := if δ₁ * w < 1 then 1 - δ₁ * w else 0

theorem uStar_def (δ₁ : ℝ) : uStar δ₁ = fun w ↦ if δ₁ * w < 1 then 1 - δ₁ * w else 0 := rfl

@[simp, grind =]
theorem uStar_apply (δ₁ w : ℝ) : uStar δ₁ w = if δ₁ * w < 1 then 1 - δ₁ * w else 0 := rfl

theorem uStar_of_lt {δ₁ w : ℝ} (h : δ₁ * w < 1) : uStar δ₁ w = 1 - δ₁ * w := by
  rw [uStar_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

theorem uStar_of_ge {δ₁ w : ℝ} (h : 1 ≤ δ₁ * w) : uStar δ₁ w = 0 := by
  rw [uStar_apply, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

theorem uStar_nonneg (δ₁ w : ℝ) : 0 ≤ uStar δ₁ w := by rw [uStar_apply]; split_ifs <;> linarith

/-- Leading-order effective tumor diffusivity `D_* = 1 + κ - u_*(w)` across the fast interface. -/
noncomputable def diffusivityStar (κ δ₁ w : ℝ) : ℝ := 1 + κ - uStar δ₁ w

theorem diffusivityStar_def (κ δ₁ : ℝ) : diffusivityStar κ δ₁ = fun w ↦ 1 + κ - uStar δ₁ w := rfl

@[simp, grind =]
theorem diffusivityStar_apply (κ δ₁ w : ℝ) : diffusivityStar κ δ₁ w = 1 + κ - uStar δ₁ w := rfl

theorem diffusivityStar_of_lt {κ δ₁ w : ℝ} (h : δ₁ * w < 1) :
    diffusivityStar κ δ₁ w = κ + δ₁ * w := by rw [diffusivityStar_apply, uStar_of_lt h]; ring

theorem diffusivityStar_of_ge {κ δ₁ w : ℝ} (h : 1 ≤ δ₁ * w) :
    diffusivityStar κ δ₁ w = 1 + κ := by rw [diffusivityStar_apply, uStar_of_ge h]; ring

theorem diffusivityStar_pos {κ δ₁ w : ℝ} (hκ : 0 < κ) (hw : 0 ≤ δ₁ * w) :
    0 < diffusivityStar κ δ₁ w := by
  rw [diffusivityStar_apply, uStar_apply]; split_ifs <;> linarith

theorem reactionFu_uStar_eq_neg_abs (δ₁ w : ℝ) :
    reactionFu δ₁ (uStar δ₁ w) w = -|1 - δ₁ * w| := by
  rw [reactionFu_apply, uStar_apply]; split_ifs with h
  · rw [abs_of_pos (sub_pos.mpr h)]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h))]; ring

theorem reactionFu_uStar_of_lt {δ₁ w : ℝ} (h : δ₁ * w < 1) :
    reactionFu δ₁ (uStar δ₁ w) w = -uStar δ₁ w := by rw [uStar_of_lt h, reactionFu_apply]; ring

theorem reactionFu_uStar_neg {δ₁ w : ℝ} (hw : δ₁ * w ≠ 1) :
    reactionFu δ₁ (uStar δ₁ w) w < 0 := by
  rw [reactionFu_uStar_eq_neg_abs, neg_lt_zero, abs_pos]; exact sub_ne_zero.mpr hw.symm

/-- Leading-order fast interface wave speed `c_*(w)`. -/
noncomputable def cStar (a κ δ₁ δ₂ ρ w : ℝ) : ℝ :=
  fastFrontSpeed a δ₂ ρ (diffusivityStar κ δ₁ w) w

theorem cStar_def (a κ δ₁ δ₂ ρ : ℝ) :
    cStar a κ δ₁ δ₂ ρ = fun w ↦ fastFrontSpeed a δ₂ ρ (diffusivityStar κ δ₁ w) w := rfl

@[simp, grind =]
theorem cStar_apply (a κ δ₁ δ₂ ρ w : ℝ) :
    cStar a κ δ₁ δ₂ ρ w = fastFrontSpeed a δ₂ ρ (diffusivityStar κ δ₁ w) w := rfl

/-- Leading-order fast tumor-density front profile `v_*(ξ; w)`. -/
noncomputable def vStar (a κ δ₁ δ₂ ρ w ξ : ℝ) : ℝ :=
  fastFrontProfile a δ₂ ρ (diffusivityStar κ δ₁ w) w ξ

theorem vStar_def (a κ δ₁ δ₂ ρ w : ℝ) :
    vStar a κ δ₁ δ₂ ρ w = fastFrontProfile a δ₂ ρ (diffusivityStar κ δ₁ w) w := rfl

@[simp, grind =]
theorem vStar_apply (a κ δ₁ δ₂ ρ w ξ : ℝ) :
    vStar a κ δ₁ δ₂ ρ w ξ = fastFrontProfile a δ₂ ρ (diffusivityStar κ δ₁ w) w ξ := rfl

/-- Leading-order fast flux companion `q_*(ξ; w)`. -/
noncomputable def qStar (a κ δ₁ δ₂ ρ w ξ : ℝ) : ℝ :=
  fastFrontQ a δ₂ ρ (diffusivityStar κ δ₁ w) w ξ

theorem qStar_def (a κ δ₁ δ₂ ρ w : ℝ) :
    qStar a κ δ₁ δ₂ ρ w = fastFrontQ a δ₂ ρ (diffusivityStar κ δ₁ w) w := rfl

@[simp, grind =]
theorem qStar_apply (a κ δ₁ δ₂ ρ w ξ : ℝ) :
    qStar a κ δ₁ δ₂ ρ w ξ = fastFrontQ a δ₂ ρ (diffusivityStar κ δ₁ w) w ξ := rfl

/-- Bounded solution `\bar{v}_*(ξ) = v_{*,ξ}(ξ) e^{-c_* ξ / D_*}` of the fast `v`-adjoint ODE. -/
noncomputable def vBarStar (a κ δ₁ δ₂ ρ w ξ : ℝ) : ℝ :=
  deriv (vStar a κ δ₁ δ₂ ρ w) ξ * Real.exp (-(cStar a κ δ₁ δ₂ ρ w / diffusivityStar κ δ₁ w) * ξ)

theorem vBarStar_def (a κ δ₁ δ₂ ρ w : ℝ) :
    vBarStar a κ δ₁ δ₂ ρ w = fun ξ ↦ deriv (vStar a κ δ₁ δ₂ ρ w) ξ *
      Real.exp (-(cStar a κ δ₁ δ₂ ρ w / diffusivityStar κ δ₁ w) * ξ) := rfl

@[simp, grind =]
theorem vBarStar_apply (a κ δ₁ δ₂ ρ w ξ : ℝ) :
    vBarStar a κ δ₁ δ₂ ρ w ξ = deriv (vStar a κ δ₁ δ₂ ρ w) ξ *
      Real.exp (-(cStar a κ δ₁ δ₂ ρ w / diffusivityStar κ δ₁ w) * ξ) := rfl

/-- Fast reduced `v`-adjoint differential operator `D v_{ξξ} + c v_ξ + G_v(v_*(ξ), w) v`. -/
noncomputable def fastReducedAdjointLvA (a δ₂ ρ D c w : ℝ) (vBar : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  D * deriv (deriv vBar) ξ + c * deriv vBar ξ +
    reactionGv a δ₂ ρ (fastFrontProfile a δ₂ ρ D w ξ) w * vBar ξ

theorem fastReducedAdjointLvA_def (a δ₂ ρ D c w : ℝ) (vBar : ℝ → ℝ) :
    fastReducedAdjointLvA a δ₂ ρ D c w vBar = fun ξ ↦
      D * deriv (deriv vBar) ξ + c * deriv vBar ξ +
        reactionGv a δ₂ ρ (fastFrontProfile a δ₂ ρ D w ξ) w * vBar ξ := rfl

@[simp, grind =]
theorem fastReducedAdjointLvA_apply (a δ₂ ρ D c w : ℝ) (vBar : ℝ → ℝ) (ξ : ℝ) :
    fastReducedAdjointLvA a δ₂ ρ D c w vBar ξ =
      D * deriv (deriv vBar) ξ + c * deriv vBar ξ +
        reactionGv a δ₂ ρ (fastFrontProfile a δ₂ ρ D w ξ) w * vBar ξ := rfl

theorem contDiff_vStar (a κ δ₁ δ₂ ρ w : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (vStar a κ δ₁ δ₂ ρ w) := by
  rw [vStar_def]; exact contDiff_fastFrontProfile a δ₂ ρ (diffusivityStar κ δ₁ w) w

theorem contDiff_vBarStar (a κ δ₁ δ₂ ρ w : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (vBarStar a κ δ₁ δ₂ ρ w) := by
  rw [show vBarStar a κ δ₁ δ₂ ρ w = fun ξ ↦
      Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) * vStar a κ δ₁ δ₂ ρ w ξ *
        (vPlusBranch a δ₂ ρ w - vStar a κ δ₁ δ₂ ρ w ξ) *
        Real.exp (-(cStar a κ δ₁ δ₂ ρ w / diffusivityStar κ δ₁ w) * ξ) from
    funext fun ξ ↦ by rw [vBarStar_apply, vStar_def, deriv_fastFrontProfile]]
  have hv := contDiff_vStar a κ δ₁ δ₂ ρ w (n := n)
  exact ((contDiff_const.mul hv).mul (contDiff_const.sub hv)).mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma cStar_div_diffusivityStar {a κ δ₁ δ₂ ρ w : ℝ} (hρ : 0 < ρ)
    (hD : 0 < diffusivityStar κ δ₁ w) :
    cStar a κ δ₁ δ₂ ρ w / diffusivityStar κ δ₁ w =
      2 * Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) *
        (vPlusBranch a δ₂ ρ w / 2 - vMinusBranch a δ₂ ρ w) := by
  set D := diffusivityStar κ δ₁ w
  have hsq : Real.sqrt (2 * ρ * D) / D = 2 * Real.sqrt (ρ / (2 * D)) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp
      (by rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hD.ne'])
  rw [cStar_apply, fastFrontSpeed_apply, mul_div_right_comm, hsq]

/-- Derivative identity `\bar{v}_*'(ξ) = 2 √(ρ / (2 D_*)) (v⁻(w) - v_*(ξ)) \bar{v}_*(ξ)`. -/
theorem hasDerivAt_vBarStar {a κ δ₁ δ₂ ρ w : ℝ} (hρ : 0 < ρ)
    (hD : 0 < diffusivityStar κ δ₁ w) (ξ : ℝ) :
    HasDerivAt (vBarStar a κ δ₁ δ₂ ρ w)
      (2 * Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) *
        (vMinusBranch a δ₂ ρ w - vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ) ξ := by
  let D := diffusivityStar κ δ₁ w; let V := vPlusBranch a δ₂ ρ w
  let v := vStar a κ δ₁ δ₂ ρ w; let r := Real.sqrt (ρ / (2 * D)); let c := cStar a κ δ₁ δ₂ ρ w
  have hfn : vBarStar a κ δ₁ δ₂ ρ w = fun t ↦ r * v t * (V - v t) * Real.exp (-(c / D) * t) :=
    funext fun t ↦ by rw [vBarStar_apply, vStar_def, deriv_fastFrontProfile]; rfl
  have hv : HasDerivAt v (deriv v ξ) ξ := by
    change HasDerivAt (vStar a κ δ₁ δ₂ ρ w) (deriv (vStar a κ δ₁ δ₂ ρ w) ξ) ξ
    rw [vStar_def, deriv_fastFrontProfile]; exact hasDerivAt_fastFrontProfile a δ₂ ρ D w ξ
  have hp : HasDerivAt (fun t ↦ r * v t * (V - v t)) (r * deriv v ξ * (V - 2 * v ξ)) ξ :=
    ((hv.const_mul r).fun_mul ((hasDerivAt_const ξ V).fun_sub hv)).congr_deriv (by ring)
  have he : HasDerivAt (fun t ↦ Real.exp (-(c / D) * t)) (-(c / D) * Real.exp (-(c / D) * ξ)) ξ :=
    by simpa [mul_comm] using ((hasDerivAt_id ξ).const_mul (-(c / D))).exp
  refine ((hp.fun_mul he).congr_of_eventuallyEq
    (Eventually.of_forall (congrFun hfn))).congr_deriv ?_
  change _ = 2 * r * (vMinusBranch a δ₂ ρ w - v ξ) * (deriv v ξ * Real.exp (-(c / D) * ξ))
  have hdv : deriv v ξ = r * v ξ * (V - v ξ) := by
    change deriv (vStar a κ δ₁ δ₂ ρ w) ξ = _; rw [vStar_def, deriv_fastFrontProfile]; rfl
  rw [hdv, show c / D = _ from cStar_div_diffusivityStar hρ hD]; ring

theorem deriv_vBarStar {a κ δ₁ δ₂ ρ w : ℝ} (hρ : 0 < ρ)
    (hD : 0 < diffusivityStar κ δ₁ w) (ξ : ℝ) :
    deriv (vBarStar a κ δ₁ δ₂ ρ w) ξ =
      2 * Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) *
        (vMinusBranch a δ₂ ρ w - vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ :=
  (hasDerivAt_vBarStar hρ hD ξ).deriv

/-- `\bar{v}_*` lies in the kernel of `fastReducedAdjointLvA`. -/
theorem fastReducedAdjointLvA_vBarStar_eq_zero {a κ δ₁ δ₂ ρ w : ℝ} (hρ : 0 < ρ)
    (hD : 0 < diffusivityStar κ δ₁ w) (hdisc : 0 ≤ layerDisc a δ₂ ρ w) (ξ : ℝ) :
    fastReducedAdjointLvA a δ₂ ρ (diffusivityStar κ δ₁ w) (cStar a κ δ₁ δ₂ ρ w) w
      (vBarStar a κ δ₁ δ₂ ρ w) ξ = 0 := by
  have hv_hd : HasDerivAt (vStar a κ δ₁ δ₂ ρ w)
      (Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) * vStar a κ δ₁ δ₂ ρ w ξ *
        (vPlusBranch a δ₂ ρ w - vStar a κ δ₁ δ₂ ρ w ξ)) ξ := by
    rw [vStar_def]; exact hasDerivAt_fastFrontProfile a δ₂ ρ (diffusivityStar κ δ₁ w) w ξ
  have hvb_hd := hasDerivAt_vBarStar (a := a) (δ₂ := δ₂) hρ hD ξ
  have hvb_fn := funext (deriv_vBarStar (a := a) (δ₂ := δ₂) hρ hD)
  have hcdiv := cStar_div_diffusivityStar (a := a) (κ := κ) (δ₁ := δ₁) (δ₂ := δ₂) (w := w) hρ hD
  rw [fastReducedAdjointLvA_apply, ← vStar_apply]
  set D := diffusivityStar κ δ₁ w; set c := cStar a κ δ₁ δ₂ ρ w
  set V := vPlusBranch a δ₂ ρ w; set Vm := vMinusBranch a δ₂ ρ w
  set r := Real.sqrt (ρ / (2 * D)); set v := vStar a κ δ₁ δ₂ ρ w; set vb := vBarStar a κ δ₁ δ₂ ρ w
  have h2_hd : HasDerivAt (deriv vb)
      ((-(2 * r ^ 2 * v ξ * (V - v ξ)) + 4 * r ^ 2 * (Vm - v ξ) ^ 2) * vb ξ) ξ := by
    rw [hvb_fn]
    exact ((((hasDerivAt_const ξ Vm).fun_sub hv_hd).const_mul (2 * r)).fun_mul hvb_hd).congr_deriv
      (by ring)
  have hDr2 : 2 * D * r ^ 2 = ρ := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hD.ne']
  have hcr : c * (2 * r) = ρ * (V - 2 * Vm) := by
    have hc_eq : c = 2 * r * (V / 2 - Vm) * D := (div_eq_iff hD.ne').mp hcdiv
    rw [hc_eq]; linear_combination 2 * (V / 2 - Vm) * hDr2
  have hGv : reactionGv a δ₂ ρ (v ξ) w = -ρ * (3 * v ξ ^ 2 - 2 * (V + Vm) * v ξ + V * Vm) := by
    rw [reactionGv_apply, ← vPlusBranch_add_vMinusBranch a δ₂ ρ w]
    have hmul' : ρ * (V * Vm) = ρ * a + δ₂ * w := by
      rw [vPlusBranch_mul_vMinusBranch hdisc]; field_simp [hρ.ne']
    linarith
  rw [h2_hd.deriv, hvb_hd.deriv, hGv]
  linear_combination ((-v ξ * (V - v ξ) + 2 * (Vm - v ξ) ^ 2) * hDr2 +
    (Vm - v ξ) * hcr) * vb ξ

/-- Strict positivity of `\bar{v}_*(ξ)` for all `ξ : ℝ`. -/
theorem vBarStar_pos {a κ δ₁ δ₂ ρ w : ℝ} (hρ : 0 < ρ) (hD : 0 < diffusivityStar κ δ₁ w)
    (hV : 0 < vPlusBranch a δ₂ ρ w) (ξ : ℝ) : 0 < vBarStar a κ δ₁ δ₂ ρ w ξ := by
  rw [vBarStar_apply, vStar_def]
  exact mul_pos (deriv_fastFrontProfile_pos hρ hD hV ξ) (Real.exp_pos _)

/-- Two-sided exponential decay rate `β = min(2 r (v⁺(w) - v⁻(w)), 2 r v⁻(w))` of `\bar{v}_*`. -/
noncomputable def vBarDecayRate (a κ δ₁ δ₂ ρ w : ℝ) : ℝ :=
  let r := Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w))
  min (2 * r * (vPlusBranch a δ₂ ρ w - vMinusBranch a δ₂ ρ w)) (2 * r * vMinusBranch a δ₂ ρ w)

theorem vBarDecayRate_def (a κ δ₁ δ₂ ρ : ℝ) :
    vBarDecayRate a κ δ₁ δ₂ ρ = fun w ↦
      let r := Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w))
      min (2 * r * (vPlusBranch a δ₂ ρ w - vMinusBranch a δ₂ ρ w))
        (2 * r * vMinusBranch a δ₂ ρ w) := rfl

@[simp, grind =]
theorem vBarDecayRate_apply (a κ δ₁ δ₂ ρ w : ℝ) :
    vBarDecayRate a κ δ₁ δ₂ ρ w =
      min (2 * Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) *
          (vPlusBranch a δ₂ ρ w - vMinusBranch a δ₂ ρ w))
        (2 * Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) * vMinusBranch a δ₂ ρ w) := rfl

theorem vBarDecayRate_pos {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hδ₂ : 0 ≤ δ₂)
    (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2) (hD : 0 < diffusivityStar κ δ₁ w) :
    0 < vBarDecayRate a κ δ₁ δ₂ ρ w := by
  have hdisc := layerDisc_pos_of_lt hρ hfold
  have hmid := vMinusBranch_lt_mid_lt_vPlusBranch hdisc
  have hr : 0 < Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) := Real.sqrt_pos.mpr (by positivity)
  rw [vBarDecayRate_apply, lt_min_iff]
  exact ⟨mul_pos (mul_pos two_pos hr) (by linarith),
    mul_pos (mul_pos two_pos hr) (vMinusBranch_pos ha hρ hδ₂ hw hdisc.le)⟩

/-- Two-sided exponential decay bound `\bar{v}_*(ξ) ≤ C₁ e^{-β |ξ|}` for all `ξ : ℝ`. -/
theorem vBarStar_le_exp_neg_abs {a κ δ₁ δ₂ ρ w : ℝ} (ha : -1 < a) (hρ : 0 < ρ)
    (hD : 0 < diffusivityStar κ δ₁ w) (ξ : ℝ) :
    vBarStar a κ δ₁ δ₂ ρ w ξ ≤
      Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) * vPlusBranch a δ₂ ρ w ^ 2 *
        Real.exp (-vBarDecayRate a κ δ₁ δ₂ ρ w * |ξ|) := by
  set D := diffusivityStar κ δ₁ w; set V := vPlusBranch a δ₂ ρ w
  set Vm := vMinusBranch a δ₂ ρ w; set r := Real.sqrt (ρ / (2 * D))
  set β := vBarDecayRate a κ δ₁ δ₂ ρ w
  have hV : 0 < V := vPlusBranch_pos ha; have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hm := fastFrontProfile_mem_Ioo (a := a) (δ₂ := δ₂) (ρ := ρ) (D := D) (w := w) hV ξ
  rw [vBarStar_apply, vStar_def, deriv_fastFrontProfile, cStar_div_diffusivityStar hρ hD]
  rcases le_total ξ 0 with hle | hge
  · have hv := fastFrontProfile_le_exp_of_nonpos (a := a) (δ₂ := δ₂) (ρ := ρ) (D := D) (w := w)
      hV.le ξ
    have hβ_r : β ≤ 2 * r * Vm := min_le_right _ _
    have hexp : Real.exp (V * r * ξ) * Real.exp (-(2 * r * (V / 2 - Vm)) * ξ) ≤
        Real.exp (-β * |ξ|) := by
      rw [← Real.exp_add, abs_of_nonpos hle]; apply Real.exp_le_exp.mpr
      have hlin : V * r * ξ + -(2 * r * (V / 2 - Vm)) * ξ = (2 * r * Vm) * ξ := by ring
      linarith [mul_le_mul_of_nonpos_right hβ_r hle]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hv hr)
      (by linarith [hm.1]) (by linarith [hm.2]) (by positivity)) (Real.exp_pos _).le).trans
      ((by ring : r * (V * Real.exp (V * r * ξ)) * V * Real.exp (-(2 * r * (V / 2 - Vm)) * ξ) =
          r * V ^ 2 * (Real.exp (V * r * ξ) * Real.exp (-(2 * r * (V / 2 - Vm)) * ξ))) ▸
        mul_le_mul_of_nonneg_left hexp (by positivity))
  · have hd := vPlusBranch_sub_fastFrontProfile_le_exp_of_nonneg (a := a) (δ₂ := δ₂) (ρ := ρ)
      (D := D) (w := w) hV.le ξ
    have hβ_l : β ≤ 2 * r * (V - Vm) := min_le_left _ _
    have hexp : Real.exp (-(V * r * ξ)) * Real.exp (-(2 * r * (V / 2 - Vm)) * ξ) ≤
        Real.exp (-β * |ξ|) := by
      rw [← Real.exp_add, abs_of_nonneg hge]; apply Real.exp_le_exp.mpr
      have hlin : -(V * r * ξ) + -(2 * r * (V / 2 - Vm)) * ξ = -(2 * r * (V - Vm)) * ξ := by ring
      linarith [mul_le_mul_of_nonneg_right hβ_l hge]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hm.2.le hr) hd
      (by linarith [hm.2]) (by positivity)) (Real.exp_pos _).le).trans
      ((by ring : r * V * (V * Real.exp (-(V * r * ξ))) * Real.exp (-(2 * r * (V / 2 - Vm)) * ξ) =
          r * V ^ 2 * (Real.exp (-(V * r * ξ)) * Real.exp (-(2 * r * (V / 2 - Vm)) * ξ))) ▸
        mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Two-sided exponential decay bound `|\bar{v}_*'(ξ)| ≤ C₂ e^{-β |ξ|}` for all `ξ : ℝ`. -/
theorem deriv_vBarStar_le_exp_neg_abs {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (ξ : ℝ) :
    |deriv (vBarStar a κ δ₁ δ₂ ρ w) ξ| ≤
      (ρ / diffusivityStar κ δ₁ w) * vPlusBranch a δ₂ ρ w ^ 3 *
        Real.exp (-vBarDecayRate a κ δ₁ δ₂ ρ w * |ξ|) := by
  have ha' : -1 < a := by linarith
  have hvb_le := vBarStar_le_exp_neg_abs (a := a) (κ := κ) (δ₁ := δ₁) (δ₂ := δ₂) ha' hρ hD ξ
  set D := diffusivityStar κ δ₁ w; set V := vPlusBranch a δ₂ ρ w
  set Vm := vMinusBranch a δ₂ ρ w; set r := Real.sqrt (ρ / (2 * D))
  have hdisc := layerDisc_pos_of_lt hρ hfold; have hV : 0 < V := vPlusBranch_pos ha'
  have hVm_pos : 0 < Vm := vMinusBranch_pos ha hρ hδ₂ hw hdisc.le
  have hVm_lt : Vm < V := by have hmid := vMinusBranch_lt_mid_lt_vPlusBranch hdisc; linarith
  have hm := fastFrontProfile_mem_Ioo (a := a) (δ₂ := δ₂) (ρ := ρ) (D := D) (w := w) hV ξ
  have hv_abs : |Vm - vStar a κ δ₁ δ₂ ρ w ξ| ≤ V := by
    rw [vStar_apply, abs_le]; exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hvb_pos : 0 < vBarStar a κ δ₁ δ₂ ρ w ξ := vBarStar_pos hρ hD hV ξ
  rw [deriv_vBarStar hρ hD ξ, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r),
    abs_of_pos hvb_pos]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hv_abs (by positivity)) hvb_le hvb_pos.le
    (by positivity)).trans_eq ?_
  have hr_sq : r ^ 2 = ρ / (2 * D) := Real.sq_sqrt (by positivity)
  calc 2 * r * V * (r * V ^ 2 * Real.exp (-vBarDecayRate a κ δ₁ δ₂ ρ w * |ξ|))
    _ = 2 * r ^ 2 * V ^ 3 * Real.exp (-vBarDecayRate a κ δ₁ δ₂ ρ w * |ξ|) := by ring
    _ = (ρ / D) * V ^ 3 * Real.exp (-vBarDecayRate a κ δ₁ δ₂ ρ w * |ξ|) := by
        rw [hr_sq]; field_simp [hD.ne']

private lemma integrable_of_norm_le_exp_abs {f : ℝ → ℝ} (C : ℝ) {β : ℝ} (hcont : Continuous f)
    (hβ : 0 < β) (hb : ∀ ξ : ℝ, ‖f ξ‖ ≤ C * Real.exp (-β * |ξ|)) : Integrable f :=
  ((TauCeti.integrable_exp_neg_mul_abs hβ).const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by simpa [neg_mul] using hb ξ)

private lemma deriv_vStar_le_const {a κ δ₁ δ₂ ρ w : ℝ} (ha : -1 < a) (ξ : ℝ) :
    deriv (vStar a κ δ₁ δ₂ ρ w) ξ ≤
      Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) * vPlusBranch a δ₂ ρ w ^ 2 := by
  have hV : 0 < vPlusBranch a δ₂ ρ w := vPlusBranch_pos ha
  rw [vStar_def]
  exact (deriv_fastFrontProfile_le_exp (D := diffusivityStar κ δ₁ w) hV ξ).trans
    (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

theorem integrable_vBarStar {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hδ₂ : 0 ≤ δ₂)
    (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2) (hD : 0 < diffusivityStar κ δ₁ w) :
    Integrable (vBarStar a κ δ₁ δ₂ ρ w) := by
  have ha' : -1 < a := by linarith
  refine integrable_of_norm_le_exp_abs
    (Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) * vPlusBranch a δ₂ ρ w ^ 2)
    (contDiff_vBarStar a κ δ₁ δ₂ ρ w (n := 0)).continuous
    (vBarDecayRate_pos ha hρ hδ₂ hw hfold hD) fun ξ ↦ ?_
  rw [Real.norm_of_nonneg (vBarStar_pos hρ hD (vPlusBranch_pos ha') ξ).le]
  exact vBarStar_le_exp_neg_abs ha' hρ hD ξ

theorem integrable_vStar_mul_vBarStar {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) :
    Integrable (fun ξ ↦ vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) := by
  have ha' : -1 < a := by linarith
  have hV : 0 < vPlusBranch a δ₂ ρ w := vPlusBranch_pos ha'
  refine integrable_of_norm_le_exp_abs
    (Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) * vPlusBranch a δ₂ ρ w ^ 3)
    ((contDiff_vStar a κ δ₁ δ₂ ρ w (n := 0)).continuous.mul
      (contDiff_vBarStar a κ δ₁ δ₂ ρ w (n := 0)).continuous)
    (vBarDecayRate_pos ha hρ hδ₂ hw hfold hD) fun ξ ↦ ?_
  have hm := fastFrontProfile_mem_Ioo (a := a) (δ₂ := δ₂) (ρ := ρ)
    (D := diffusivityStar κ δ₁ w) (w := w) hV ξ
  have hvb_pos := vBarStar_pos hρ hD hV ξ
  rw [Real.norm_of_nonneg (mul_nonneg (by rw [vStar_apply]; exact hm.1.le) hvb_pos.le)]
  exact (mul_le_mul (by rw [vStar_apply]; exact hm.2.le) (vBarStar_le_exp_neg_abs ha' hρ hD ξ)
    hvb_pos.le hV.le).trans_eq (by ring)

theorem integrable_deriv_vStar_mul_vBarStar {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) :
    Integrable (fun ξ ↦ deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) := by
  have ha' : -1 < a := by linarith
  have hV : 0 < vPlusBranch a δ₂ ρ w := vPlusBranch_pos ha'
  let r := Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w))
  refine integrable_of_norm_le_exp_abs (r ^ 2 * vPlusBranch a δ₂ ρ w ^ 4)
    (((contDiff_vStar a κ δ₁ δ₂ ρ w (n := 1)).deriv' (n := 0)).continuous.mul
      (contDiff_vBarStar a κ δ₁ δ₂ ρ w (n := 0)).continuous)
    (vBarDecayRate_pos ha hρ hδ₂ hw hfold hD) fun ξ ↦ ?_
  have hdv_pos : 0 < deriv (vStar a κ δ₁ δ₂ ρ w) ξ := by
    rw [vStar_def]; exact deriv_fastFrontProfile_pos hρ hD hV ξ
  have hvb_pos := vBarStar_pos hρ hD hV ξ
  rw [Real.norm_of_nonneg (mul_nonneg hdv_pos.le hvb_pos.le)]
  exact (mul_le_mul (deriv_vStar_le_const ha' ξ) (vBarStar_le_exp_neg_abs ha' hρ hD ξ)
    hvb_pos.le (by positivity)).trans_eq (by ring)

private lemma uBarSource_continuous (a κ δ₁ δ₂ ρ w : ℝ) :
    Continuous (fun s ↦ deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s) :=
  ((contDiff_vStar a κ δ₁ δ₂ ρ w (n := 1)).deriv' (n := 0)).continuous.mul
    ((contDiff_vBarStar a κ δ₁ δ₂ ρ w (n := 1)).deriv' (n := 0)).continuous

private lemma uBarSource_bound {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hδ₂ : 0 ≤ δ₂)
    (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2) (hD : 0 < diffusivityStar κ δ₁ w)
    (s : ℝ) :
    |deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s| ≤
      (Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) *
        (ρ / diffusivityStar κ δ₁ w) * vPlusBranch a δ₂ ρ w ^ 5) *
        Real.exp (-vBarDecayRate a κ δ₁ δ₂ ρ w * |s|) := by
  have ha' : -1 < a := by linarith
  have hdv_pos : 0 < deriv (vStar a κ δ₁ δ₂ ρ w) s := by
    rw [vStar_def]; exact deriv_fastFrontProfile_pos hρ hD (vPlusBranch_pos ha') s
  rw [abs_mul, abs_of_pos hdv_pos]
  exact (mul_le_mul (deriv_vStar_le_const ha' s)
    (deriv_vBarStar_le_exp_neg_abs ha hρ hδ₂ hw hfold hD s) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem integrable_deriv_vStar_mul_deriv_vBarStar {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) :
    Integrable (fun ξ ↦ deriv (vStar a κ δ₁ δ₂ ρ w) ξ * deriv (vBarStar a κ δ₁ δ₂ ρ w) ξ) :=
  integrable_of_norm_le_exp_abs
    (Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) *
      (ρ / diffusivityStar κ δ₁ w) * vPlusBranch a δ₂ ρ w ^ 5)
    (uBarSource_continuous a κ δ₁ δ₂ ρ w) (vBarDecayRate_pos ha hρ hδ₂ hw hfold hD) fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact uBarSource_bound ha hρ hδ₂ hw hfold hD ξ

/-- Strict positivity of `\int_{\mathbb{R}} v_{*,ξ}(ξ) \bar{v}_*(ξ) dξ`. -/
theorem integral_deriv_vStar_mul_vBarStar_pos {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) :
    0 < ∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := by
  have hV : 0 < vPlusBranch a δ₂ ρ w := vPlusBranch_pos (by linarith)
  have hpos : ∀ ξ : ℝ, 0 < deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := fun ξ ↦
    mul_pos (by rw [vStar_def]; exact deriv_fastFrontProfile_pos hρ hD hV ξ)
      (vBarStar_pos hρ hD hV ξ)
  have hsupp : Function.support
      (fun ξ ↦ deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) = Set.univ :=
    Set.eq_univ_of_forall fun ξ ↦ (hpos ξ).ne'
  rw [integral_pos_iff_support_of_nonneg (fun ξ ↦ (hpos ξ).le)
    (integrable_deriv_vStar_mul_vBarStar ha hρ hδ₂ hw hfold hD), hsupp]
  simp

theorem integrable_deriv_fastFrontProfile {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hV : 0 < vPlusBranch a δ₂ ρ w) :
    Integrable (deriv (fastFrontProfile a δ₂ ρ D w)) :=
  integrable_of_norm_le_exp_abs (Real.sqrt (ρ / (2 * D)) * vPlusBranch a δ₂ ρ w ^ 2)
    ((contDiff_fastFrontProfile a δ₂ ρ D w (n := 1)).deriv' (n := 0)).continuous
    (mul_pos hV (Real.sqrt_pos.mpr (div_pos hρ (mul_pos two_pos hD)))) fun ξ ↦ by
      rw [Real.norm_of_nonneg (deriv_fastFrontProfile_pos hρ hD hV ξ).le, neg_mul]
      exact deriv_fastFrontProfile_le_exp (D := D) hV ξ

theorem integral_deriv_fastFrontProfile_eq {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hV : 0 < vPlusBranch a δ₂ ρ w) :
    ∫ ξ : ℝ, deriv (fastFrontProfile a δ₂ ρ D w) ξ = vPlusBranch a δ₂ ρ w := by
  linarith [integral_of_hasDerivAt_of_tendsto
    (fun ξ ↦ (hasDerivAt_fastFrontProfile a δ₂ ρ D w ξ).congr_deriv
      (deriv_fastFrontProfile a δ₂ ρ D w ξ).symm)
    (integrable_deriv_fastFrontProfile hρ hD hV)
    (tendsto_fastFrontProfile_atBot hρ hD hV) (tendsto_fastFrontProfile_atTop hρ hD hV)]

/-- Exact integral `\int_{\mathbb{R}} H_v v_{*,ξ}(ξ) dξ = H(v_*^+, w) - H(0, w) = δ₃ v_*^+`. -/
theorem integral_reactionHv_mul_deriv_vStar {a κ δ₁ δ₂ δ₃ ρ w : ℝ} (hρ : 0 < ρ)
    (hD : 0 < diffusivityStar κ δ₁ w) (hV : 0 < vPlusBranch a δ₂ ρ w) :
    (∫ ξ : ℝ, δ₃ * deriv (vStar a κ δ₁ δ₂ ρ w) ξ) =
      reactionH δ₃ (vPlusBranch a δ₂ ρ w) w - reactionH δ₃ 0 w ∧
    reactionH δ₃ (vPlusBranch a δ₂ ρ w) w - reactionH δ₃ 0 w = δ₃ * vPlusBranch a δ₂ ρ w := by
  refine ⟨?_, by simp only [reactionH_apply]; ring⟩
  rw [integral_const_mul, vStar_def, integral_deriv_fastFrontProfile_eq hρ hD hV]
  simp only [reactionH_apply]; ring

/-- Fredholm solvability of `\mathcal{L}_v^A v = -δ₃ \bar{w}_*` forces `\bar{w}_* = 0`. -/
theorem wBar_eq_zero_of_fastReducedAdjoint {a δ₂ δ₃ ρ D w wBar : ℝ} {vBar : ℝ → ℝ}
    (hδ₃ : δ₃ ≠ 0) (hρ : 0 < ρ) (hD : 0 < D) (hdisc : 0 ≤ layerDisc a δ₂ ρ w)
    (hV : 0 < vPlusBranch a δ₂ ρ w) (hvBar : ContDiff ℝ 2 vBar)
    (heq : ∀ ξ : ℝ,
      fastReducedAdjointLvA a δ₂ ρ D (fastFrontSpeed a δ₂ ρ D w) w vBar ξ = -δ₃ * wBar)
    (hint1 : Integrable (fun ξ ↦ deriv (fastFrontProfile a δ₂ ρ D w) ξ * vBar ξ))
    (hint2 : Integrable (fun ξ ↦ deriv (deriv (fastFrontProfile a δ₂ ρ D w)) ξ * vBar ξ))
    (hint3 : Integrable (fun ξ ↦ deriv (fastFrontProfile a δ₂ ρ D w) ξ * deriv vBar ξ)) :
    wBar = 0 := by
  let v := fastFrontProfile a δ₂ ρ D w; let c := fastFrontSpeed a δ₂ ρ D w
  have hv_cd : ContDiff ℝ 3 v := contDiff_fastFrontProfile a δ₂ ρ D w (n := 3)
  have hode_v : ∀ s : ℝ, D * deriv (deriv v) s - c * deriv v s = -reactionG a δ₂ ρ (v s) w := by
    intro s; have hq_d1 := hasDerivAt_fastFrontQ hρ hD hdisc s
    rw [show fastFrontQ a δ₂ ρ D w = fun t ↦ D * deriv v t - c * v t from
      funext (fastFrontQ_apply a δ₂ ρ D w)] at hq_d1
    have hq_d2 := ((((hv_cd.deriv' (n := 2)).differentiable (by decide)) s).hasDerivAt.const_mul
      D).fun_sub ((((hv_cd.differentiable (by decide)) s).hasDerivAt).const_mul c)
    have hu := hq_d2.unique hq_d1; simp only [reactionG_apply]; linarith
  have hker : ∀ ξ : ℝ, D * deriv (deriv (deriv v)) ξ - c * deriv (deriv v) ξ +
      reactionGv a δ₂ ρ (v ξ) w * deriv v ξ = 0 := fun ξ ↦ by
    have hL := ((((hv_cd.deriv' (n := 2)).deriv' (n := 1)).differentiable (by decide)
      ξ).hasDerivAt.const_mul D).fun_sub
      ((((hv_cd.deriv' (n := 2)).differentiable (by decide) ξ).hasDerivAt).const_mul c)
    have hR := ((hasDerivAt_reactionG_left a δ₂ ρ (v ξ) w).comp ξ
      (((hv_cd.differentiable (by decide)) ξ).hasDerivAt)).neg
    rw [funext hode_v] at hL; linarith [hL.unique hR]
  let B : ℝ → ℝ := fun ξ ↦
    D * (deriv v ξ * deriv vBar ξ - deriv (deriv v) ξ * vBar ξ) + c * (deriv v ξ * vBar ξ)
  have hB_deriv : ∀ ξ : ℝ, HasDerivAt B ((-δ₃ * wBar) * deriv v ξ) ξ := fun ξ ↦ by
    have hdv1 := (((hv_cd.deriv' (n := 2)).differentiable (by decide)) ξ).hasDerivAt
    have hdv2 :=
      (((hv_cd.deriv' (n := 2)).deriv' (n := 1)).differentiable (by decide) ξ).hasDerivAt
    have hdvb0 := ((hvBar.differentiable (by decide)) ξ).hasDerivAt
    have hdvb1 := (((hvBar.deriv' (n := 1)).differentiable (by decide)) ξ).hasDerivAt
    refine ((((hdv1.fun_mul hdvb1).fun_sub (hdv2.fun_mul hdvb0)).const_mul D).fun_add
      ((hdv1.fun_mul hdvb0).const_mul c)).congr_deriv ?_
    have hLvA := heq ξ; rw [fastReducedAdjointLvA_apply] at hLvA
    linear_combination deriv v ξ * hLvA - vBar ξ * hker ξ
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hB_deriv
    ((integrable_deriv_fastFrontProfile hρ hD hV).const_mul (-δ₃ * wBar))
    (((hint3.sub hint2).const_mul D).add (hint1.const_mul c))
  rw [integral_const_mul, integral_deriv_fastFrontProfile_eq hρ hD hV] at hz
  exact mul_left_cancel₀ (mul_ne_zero hδ₃ hV.ne') (by linarith)

end FastReducedAdjoint

/-! ### 3. Leading-Order `\bar{u}_*`, Adjoint ODE, Decay, and Exact Integral Identities -/

section FastUAdjoint

/-- Leading-order fast `u`-adjoint profile `\bar{u}_*(ξ)` defined via `(1 / c_*) ∫_ξ^∞`. -/
noncomputable def uBarStar (a κ δ₁ δ₂ ρ w ξ : ℝ) : ℝ :=
  (1 / cStar a κ δ₁ δ₂ ρ w) * ∫ s in Set.Ioi ξ,
    Real.exp (-(reactionFu δ₁ (uStar δ₁ w) w / cStar a κ δ₁ δ₂ ρ w) * (ξ - s)) *
      deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s

theorem uBarStar_def (a κ δ₁ δ₂ ρ w : ℝ) :
    uBarStar a κ δ₁ δ₂ ρ w = fun ξ ↦ (1 / cStar a κ δ₁ δ₂ ρ w) * ∫ s in Set.Ioi ξ,
      Real.exp (-(reactionFu δ₁ (uStar δ₁ w) w / cStar a κ δ₁ δ₂ ρ w) * (ξ - s)) *
        deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s := rfl

@[simp, grind =]
theorem uBarStar_apply (a κ δ₁ δ₂ ρ w ξ : ℝ) :
    uBarStar a κ δ₁ δ₂ ρ w ξ = (1 / cStar a κ δ₁ δ₂ ρ w) * ∫ s in Set.Ioi ξ,
      Real.exp (-(reactionFu δ₁ (uStar δ₁ w) w / cStar a κ δ₁ δ₂ ρ w) * (ξ - s)) *
        deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s := rfl

/-- Sign-adapted leading-order fast `u`-adjoint profile for arbitrary nonzero speed `c_*`. -/
noncomputable def uBarStarGeneral (a κ δ₁ δ₂ ρ w ξ : ℝ) : ℝ :=
  if 0 < cStar a κ δ₁ δ₂ ρ w then uBarStar a κ δ₁ δ₂ ρ w ξ
  else if cStar a κ δ₁ δ₂ ρ w < 0 then
    (-1 / cStar a κ δ₁ δ₂ ρ w) * ∫ s in Set.Iic ξ,
      Real.exp (-(reactionFu δ₁ (uStar δ₁ w) w / cStar a κ δ₁ δ₂ ρ w) * (ξ - s)) *
        deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s
  else 0

theorem uBarStarGeneral_def (a κ δ₁ δ₂ ρ w : ℝ) :
    uBarStarGeneral a κ δ₁ δ₂ ρ w = fun ξ ↦
      if 0 < cStar a κ δ₁ δ₂ ρ w then uBarStar a κ δ₁ δ₂ ρ w ξ
      else if cStar a κ δ₁ δ₂ ρ w < 0 then
        (-1 / cStar a κ δ₁ δ₂ ρ w) * ∫ s in Set.Iic ξ,
          Real.exp (-(reactionFu δ₁ (uStar δ₁ w) w / cStar a κ δ₁ δ₂ ρ w) * (ξ - s)) *
            deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s
      else 0 := rfl

@[simp, grind =]
theorem uBarStarGeneral_apply (a κ δ₁ δ₂ ρ w ξ : ℝ) :
    uBarStarGeneral a κ δ₁ δ₂ ρ w ξ =
      if 0 < cStar a κ δ₁ δ₂ ρ w then uBarStar a κ δ₁ δ₂ ρ w ξ
      else if cStar a κ δ₁ δ₂ ρ w < 0 then
        (-1 / cStar a κ δ₁ δ₂ ρ w) * ∫ s in Set.Iic ξ,
          Real.exp (-(reactionFu δ₁ (uStar δ₁ w) w / cStar a κ δ₁ δ₂ ρ w) * (ξ - s)) *
            deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s
      else 0 := rfl

theorem uBarStarGeneral_of_pos {a κ δ₁ δ₂ ρ w : ℝ} (hc : 0 < cStar a κ δ₁ δ₂ ρ w) (ξ : ℝ) :
    uBarStarGeneral a κ δ₁ δ₂ ρ w ξ = uBarStar a κ δ₁ δ₂ ρ w ξ := by
  rw [uBarStarGeneral_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd hc hnot]

theorem uBarStarGeneral_of_neg {a κ δ₁ δ₂ ρ w : ℝ} (hc : cStar a κ δ₁ δ₂ ρ w < 0) (ξ : ℝ) :
    uBarStarGeneral a κ δ₁ δ₂ ρ w ξ = (-1 / cStar a κ δ₁ δ₂ ρ w) * ∫ s in Set.Iic ξ,
      Real.exp (-(reactionFu δ₁ (uStar δ₁ w) w / cStar a κ δ₁ δ₂ ρ w) * (ξ - s)) *
        deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s := by
  rw [uBarStarGeneral_apply, ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt.mpr hc.le),
    ite_eq_left_iff.mpr fun hnot ↦ absurd hc hnot]

private lemma setIntegral_exp_kernel_norm_le {g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    {M β α γ ξ : ℝ} (hM : 0 < M) (hβ : 0 < β) (hγ : 0 < γ) (hγ_α : γ ≤ α)
    (hγ_β : γ + β / 2 ≤ β) (hg : ∀ s : ℝ, |g s| ≤ M * Real.exp (-β * |s|)) {d : ℝ → ℝ}
    (hd : ∀ s ∈ S, 0 ≤ d s ∧ |ξ| ≤ d s + |s|) :
    ‖∫ s in S, Real.exp (-(α * d s)) * g s‖ ≤ (4 * M / β) * Real.exp (-γ * |ξ|) := by
  have hdom_int : Integrable (fun s : ℝ ↦
      M * Real.exp (-γ * |ξ|) * Real.exp (-((β / 2) * |s|))) :=
    (TauCeti.integrable_exp_neg_mul_abs (half_pos hβ)).const_mul (M * Real.exp (-γ * |ξ|))
  have hdom_val : (∫ s : ℝ, M * Real.exp (-γ * |ξ|) * Real.exp (-((β / 2) * |s|))) =
      (4 * M / β) * Real.exp (-γ * |ξ|) := by
    rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs (half_pos hβ)]
    field_simp [hβ.ne']; ring
  refine (norm_integral_le_of_norm_le hdom_int.integrableOn ?_).trans
    ((setIntegral_le_integral hdom_int (Eventually.of_forall fun _ ↦ by positivity)).trans_eq
      hdom_val)
  filter_upwards [ae_restrict_mem hS] with s hs
  obtain ⟨hd_nn, htri⟩ := hd s hs
  have hexp_le : Real.exp (-(α * d s)) * Real.exp (-β * |s|) ≤
      Real.exp (-γ * |ξ|) * Real.exp (-((β / 2) * |s|)) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left htri hγ.le, mul_le_mul_of_nonneg_right hγ_α hd_nn,
      mul_le_mul_of_nonneg_right hγ_β (abs_nonneg s)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (hg s) (Real.exp_pos _).le).trans
    ((by ring : Real.exp (-(α * d s)) * (M * Real.exp (-β * |s|)) =
        M * (Real.exp (-(α * d s)) * Real.exp (-β * |s|))) ▸
      (mul_le_mul_of_nonneg_left hexp_le hM.le).trans_eq (by ring))

/-- Two-sided exponential decay of `uBarStarGeneral` on `ℝ` whenever `c_* ≠ 0` and `δ₁ w ≠ 1`. -/
theorem uBarStarGeneral_le_exp_neg_abs {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w ≠ 1) (hc : cStar a κ δ₁ δ₂ ρ w ≠ 0) :
    ∃ γ > 0, ∃ C > 0, ∀ ξ : ℝ, |uBarStarGeneral a κ δ₁ δ₂ ρ w ξ| ≤ C * Real.exp (-γ * |ξ|) := by
  let D := diffusivityStar κ δ₁ w; let V := vPlusBranch a δ₂ ρ w
  let r := Real.sqrt (ρ / (2 * D)); let c := cStar a κ δ₁ δ₂ ρ w
  let fu := reactionFu δ₁ (uStar δ₁ w) w; let β := vBarDecayRate a κ δ₁ δ₂ ρ w
  let M := r * (ρ / D) * V ^ 5; let γ := min (-fu / |c|) (β / 2)
  have hV : 0 < V := vPlusBranch_pos (by linarith); have hM : 0 < M := by positivity
  have hβ : 0 < β := vBarDecayRate_pos ha hρ hδ₂ hw hfold hD
  have hγ : 0 < γ := lt_min (div_pos (neg_pos.mpr (reactionFu_uStar_neg hwu)) (abs_pos.mpr hc))
    (half_pos hβ)
  refine ⟨γ, hγ, (4 * M) / (|c| * β),
    div_pos (by positivity) (mul_pos (abs_pos.mpr hc) hβ), fun ξ ↦ ?_⟩
  have hγ_α : γ ≤ -fu / |c| := min_le_left _ _
  have hγ_β : γ + β / 2 ≤ β := by linarith [min_le_right (-fu / |c|) (β / 2)]
  have hg := uBarSource_bound ha hρ hδ₂ hw hfold hD
  rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
  · rw [uBarStarGeneral_of_neg hc_neg ξ, abs_mul,
      abs_of_pos (div_pos_of_neg_of_neg (by norm_num) hc_neg), ← Real.norm_eq_abs]
    have hc_abs : |c| = -c := abs_of_neg hc_neg
    rw [show (∫ s in Set.Iic ξ,
        Real.exp (-(fu / c) * (ξ - s)) * deriv (vStar a κ δ₁ δ₂ ρ w) s *
          deriv (vBarStar a κ δ₁ δ₂ ρ w) s) =
        ∫ s in Set.Iic ξ, Real.exp (-((-fu / |c|) * (ξ - s))) *
          (deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s) from
      setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
        rw [mul_assoc]; congr 1; congr 1; rw [hc_abs]; ring]
    have hle := setIntegral_exp_kernel_norm_le measurableSet_Iic hM hβ hγ hγ_α hγ_β hg
      (d := fun s ↦ ξ - s) fun s hs ↦ ⟨sub_nonneg.mpr (mem_Iic.mp hs), by
        have h1 := abs_add_le (ξ - s) s
        rwa [sub_add_cancel, abs_of_nonneg (sub_nonneg.mpr (mem_Iic.mp hs))] at h1⟩
    exact (mul_le_mul_of_nonneg_left hle
      (div_pos_of_neg_of_neg (by norm_num) hc_neg).le).trans_eq
      (by rw [hc_abs]; field_simp [hc_neg.ne, hβ.ne'])
  · exact absurd hc_zero hc
  · rw [uBarStarGeneral_of_pos hc_pos ξ, uBarStar_apply, abs_mul,
      abs_of_pos (one_div_pos.mpr hc_pos), ← Real.norm_eq_abs]
    have hc_abs : |c| = c := abs_of_pos hc_pos
    rw [show (∫ s in Set.Ioi ξ,
        Real.exp (-(fu / c) * (ξ - s)) * deriv (vStar a κ δ₁ δ₂ ρ w) s *
          deriv (vBarStar a κ δ₁ δ₂ ρ w) s) =
        ∫ s in Set.Ioi ξ, Real.exp (-((-fu / |c|) * (s - ξ))) *
          (deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s) from
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        rw [mul_assoc]; congr 1; congr 1; rw [hc_abs]; ring]
    have hle := setIntegral_exp_kernel_norm_le measurableSet_Ioi hM hβ hγ hγ_α hγ_β hg
      (d := fun s ↦ s - ξ) fun s hs ↦ ⟨sub_nonneg.mpr (mem_Ioi.mp hs).le, by
        have h1 := abs_sub s (s - ξ)
        rwa [sub_sub_cancel, abs_of_nonneg (sub_nonneg.mpr (mem_Ioi.mp hs).le), add_comm] at h1⟩
    exact (mul_le_mul_of_nonneg_left hle (one_div_pos.mpr hc_pos).le).trans_eq
      (by rw [hc_abs]; field_simp [hc_pos.ne', hβ.ne'])

/-- Two-sided exponential decay of `uBarStar` when `0 < c_*` and `δ₁ w ≠ 1`. -/
theorem uBarStar_le_exp_neg_abs {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w ≠ 1) (hc : 0 < cStar a κ δ₁ δ₂ ρ w) :
    ∃ γ > 0, ∃ C > 0, ∀ ξ : ℝ, |uBarStar a κ δ₁ δ₂ ρ w ξ| ≤ C * Real.exp (-γ * |ξ|) := by
  obtain ⟨γ, hγ, C, hC, hb⟩ := uBarStarGeneral_le_exp_neg_abs ha hρ hδ₂ hw hfold hD hwu hc.ne'
  exact ⟨γ, hγ, C, hC, fun ξ ↦ by rw [← uBarStarGeneral_of_pos hc ξ]; exact hb ξ⟩

private lemma uBarAux_norm_le {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hδ₂ : 0 ≤ δ₂)
    (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2) (hD : 0 < diffusivityStar κ δ₁ w)
    (μ s : ℝ) :
    ‖Real.exp (μ * s) * (deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s)‖ ≤
      (Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) *
        (ρ / diffusivityStar κ δ₁ w) * vPlusBranch a δ₂ ρ w ^ 5) * Real.exp (μ * s) := by
  have hV : 0 < vPlusBranch a δ₂ ρ w := vPlusBranch_pos (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right ((uBarSource_bound ha hρ hδ₂ hw hfold hD s).trans
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (vBarDecayRate_pos ha hρ hδ₂ hw hfold hD).le) (abs_nonneg s)))))
    (Real.exp_pos _).le

/-- Derivative of `uBarStar` for `0 < c_*` via `IntegrableOn.hasDerivAt_integral_Ioi`. -/
theorem hasDerivAt_uBarStar {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w ≠ 1) (hc : 0 < cStar a κ δ₁ δ₂ ρ w) (ξ : ℝ) :
    HasDerivAt (uBarStar a κ δ₁ δ₂ ρ w)
      (-(reactionFu δ₁ (uStar δ₁ w) w / cStar a κ δ₁ δ₂ ρ w) * uBarStar a κ δ₁ δ₂ ρ w ξ -
        (1 / cStar a κ δ₁ δ₂ ρ w) * deriv (vStar a κ δ₁ δ₂ ρ w) ξ *
          deriv (vBarStar a κ δ₁ δ₂ ρ w) ξ) ξ := by
  let c := cStar a κ δ₁ δ₂ ρ w; let fu := reactionFu δ₁ (uStar δ₁ w) w; let μ := fu / c
  let g : ℝ → ℝ := fun s ↦ deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s
  let h : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * g s
  have hμ_neg : μ < 0 := div_neg_of_neg_of_pos (reactionFu_uStar_neg hwu) hc
  have hcont_h : Continuous h :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (uBarSource_continuous a κ δ₁ δ₂ ρ w)
  have hint_h : IntegrableOn h (Set.Ioi (ξ - 1)) :=
    (((TauCeti.integrableOn_exp_mul_Ioi_iff (a := μ) (c := ξ - 1)).mpr hμ_neg).const_mul _).mono'
      hcont_h.aestronglyMeasurable
      (Eventually.of_forall (uBarAux_norm_le ha hρ hδ₂ hw hfold hD μ))
  have hI_hd := hint_h.hasDerivAt_integral_Ioi hcont_h.continuousAt (by linarith : ξ - 1 < ξ)
  have hexp_hd : HasDerivAt (fun x ↦ Real.exp (-(μ * x))) (-(μ * Real.exp (-(μ * ξ)))) ξ := by
    simpa [mul_comm] using ((hasDerivAt_id ξ).const_mul (-μ)).exp
  have hfac : ∀ x : ℝ, uBarStar a κ δ₁ δ₂ ρ w x =
      (1 / c) * (Real.exp (-(μ * x)) * ∫ s in Set.Ioi x, h s) := fun x ↦ by
    rw [uBarStar_apply]; congr 1; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp only [h, g, μ, ← mul_assoc, ← Real.exp_add]; congr 2; congr 1; ring
  refine (((hexp_hd.mul hI_hd).const_mul (1 / c)).congr_of_eventuallyEq
    (Eventually.of_forall hfac)).congr_deriv ?_
  have hexp_cancel : Real.exp (-(μ * ξ)) * Real.exp (μ * ξ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hfac ξ]; simp only [h, g]; linear_combination -(1 / c) * g ξ * hexp_cancel

/-- `uBarStar` solves `c_* u' + F_u(u_*, w) u + v_*' \bar{v}_*' = 0` when `0 < c_*`. -/
theorem uBarStar_solves_adjointODE {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w ≠ 1) (hc : 0 < cStar a κ δ₁ δ₂ ρ w) (ξ : ℝ) :
    cStar a κ δ₁ δ₂ ρ w * deriv (uBarStar a κ δ₁ δ₂ ρ w) ξ +
      reactionFu δ₁ (uStar δ₁ w) w * uBarStar a κ δ₁ δ₂ ρ w ξ +
      deriv (vStar a κ δ₁ δ₂ ρ w) ξ * deriv (vBarStar a κ δ₁ δ₂ ρ w) ξ = 0 := by
  rw [(hasDerivAt_uBarStar ha hρ hδ₂ hw hfold hD hwu hc ξ).deriv]; field_simp [hc.ne']; ring

/-- Derivative of `uBarStarGeneral` for any `c_* ≠ 0`. -/
theorem hasDerivAt_uBarStarGeneral {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w ≠ 1) (hc : cStar a κ δ₁ δ₂ ρ w ≠ 0) (ξ : ℝ) :
    HasDerivAt (uBarStarGeneral a κ δ₁ δ₂ ρ w)
      (-(reactionFu δ₁ (uStar δ₁ w) w / cStar a κ δ₁ δ₂ ρ w) * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ -
        (1 / cStar a κ δ₁ δ₂ ρ w) * deriv (vStar a κ δ₁ δ₂ ρ w) ξ *
          deriv (vBarStar a κ δ₁ δ₂ ρ w) ξ) ξ := by
  rcases lt_trichotomy (cStar a κ δ₁ δ₂ ρ w) 0 with hc_neg | h0 | hc_pos
  · let c := cStar a κ δ₁ δ₂ ρ w; let fu := reactionFu δ₁ (uStar δ₁ w) w; let μ := fu / c
    let g : ℝ → ℝ := fun s ↦ deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s
    let h : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * g s
    have hμ_pos : 0 < μ := div_pos_of_neg_of_neg (reactionFu_uStar_neg hwu) hc_neg
    have hcont_h : Continuous h :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (uBarSource_continuous a κ δ₁ δ₂ ρ w)
    have hint_Iic : ∀ x : ℝ, IntegrableOn h (Set.Iic x) := fun x ↦
      (((TauCeti.integrableOn_exp_mul_Iic_iff (a := μ) (c := x)).mpr hμ_pos).const_mul _).mono'
        hcont_h.aestronglyMeasurable
        (Eventually.of_forall (uBarAux_norm_le ha hρ hδ₂ hw hfold hD μ))
    have hH_hd : HasDerivAt (fun x ↦ ∫ s in Set.Iic x, h s) (h ξ) ξ := by
      rw [show (fun x ↦ ∫ s in Set.Iic x, h s) =
          fun x ↦ (∫ s in Set.Iic (0 : ℝ), h s) + ∫ s in (0 : ℝ)..x, h s from funext fun x ↦ by
        linarith [intervalIntegral.integral_Iic_sub_Iic (hint_Iic 0) (hint_Iic x)]]
      exact (intervalIntegral.integral_hasDerivAt_right (hcont_h.intervalIntegrable 0 ξ)
        (hcont_h.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont_h.continuousAt).const_add _
    have hexp_hd : HasDerivAt (fun x ↦ Real.exp (-(μ * x))) (-(μ * Real.exp (-(μ * ξ)))) ξ := by
      simpa [mul_comm] using ((hasDerivAt_id ξ).const_mul (-μ)).exp
    have hfac : ∀ x : ℝ, uBarStarGeneral a κ δ₁ δ₂ ρ w x =
        (-1 / c) * (Real.exp (-(μ * x)) * ∫ s in Set.Iic x, h s) := fun x ↦ by
      rw [uBarStarGeneral_of_neg hc_neg x]; congr 1; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      simp only [h, g, μ, ← mul_assoc, ← Real.exp_add]; congr 2; congr 1; ring
    refine (((hexp_hd.mul hH_hd).const_mul (-1 / c)).congr_of_eventuallyEq
      (Eventually.of_forall hfac)).congr_deriv ?_
    have hexp_cancel : Real.exp (-(μ * ξ)) * Real.exp (μ * ξ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hfac ξ]; simp only [h, g]; linear_combination -(1 / c) * g ξ * hexp_cancel
  · exact absurd h0 hc
  · rw [funext (uBarStarGeneral_of_pos hc_pos)]
    exact hasDerivAt_uBarStar ha hρ hδ₂ hw hfold hD hwu hc_pos ξ

/-- `uBarStarGeneral` solves `c_* u' + F_u(u_*, w) u + v_*' \bar{v}_*' = 0` for all `c_* ≠ 0`. -/
theorem uBarStarGeneral_solves_adjointODE {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w ≠ 1) (hc : cStar a κ δ₁ δ₂ ρ w ≠ 0) (ξ : ℝ) :
    cStar a κ δ₁ δ₂ ρ w * deriv (uBarStarGeneral a κ δ₁ δ₂ ρ w) ξ +
      reactionFu δ₁ (uStar δ₁ w) w * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
      deriv (vStar a κ δ₁ δ₂ ρ w) ξ * deriv (vBarStar a κ δ₁ δ₂ ρ w) ξ = 0 := by
  rw [(hasDerivAt_uBarStarGeneral ha hρ hδ₂ hw hfold hD hwu hc ξ).deriv]; field_simp [hc]; ring

/-- Global `L¹(ℝ)` integrability of `uBarStarGeneral` when `c_* ≠ 0` and `δ₁ w ≠ 1`. -/
theorem integrable_uBarStarGeneral {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w ≠ 1) (hc : cStar a κ δ₁ δ₂ ρ w ≠ 0) :
    Integrable (uBarStarGeneral a κ δ₁ δ₂ ρ w) := by
  obtain ⟨γ, hγ, C, _, hb⟩ := uBarStarGeneral_le_exp_neg_abs ha hρ hδ₂ hw hfold hD hwu hc
  have hdiff : Differentiable ℝ (uBarStarGeneral a κ δ₁ δ₂ ρ w) := fun ξ ↦
    (hasDerivAt_uBarStarGeneral ha hρ hδ₂ hw hfold hD hwu hc ξ).differentiableAt
  exact integrable_of_norm_le_exp_abs C hdiff.continuous hγ fun ξ ↦ by
    rw [Real.norm_eq_abs]; exact hb ξ

/-- Integration-by-parts identity relating `\int v_*' \bar{v}_*'` to `\int v_*' \bar{v}_*`. -/
theorem integral_deriv_vStar_mul_deriv_vBarStar {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) :
    (∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ * deriv (vBarStar a κ δ₁ δ₂ ρ w) ξ) =
      -(cStar a κ δ₁ δ₂ ρ w / (2 * diffusivityStar κ δ₁ w)) *
        ∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := by
  let D := diffusivityStar κ δ₁ w; let c := cStar a κ δ₁ δ₂ ρ w
  let v := vStar a κ δ₁ δ₂ ρ w; let vb := vBarStar a κ δ₁ δ₂ ρ w
  let F : ℝ → ℝ := fun ξ ↦ (1 / 2) * (deriv v ξ * vb ξ)
  let F' : ℝ → ℝ := fun ξ ↦ deriv v ξ * deriv vb ξ + (c / (2 * D)) * (deriv v ξ * vb ξ)
  have hv_cd : ContDiff ℝ 2 v := contDiff_vStar a κ δ₁ δ₂ ρ w (n := 2)
  have hF_hd : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ := fun ξ ↦ by
    have hdv := (((hv_cd.deriv' (n := 1)).differentiable (by decide)) ξ).hasDerivAt
    have he : HasDerivAt (fun t ↦ Real.exp (-(c / D) * t))
        (-(c / D) * Real.exp (-(c / D) * ξ)) ξ := by
      simpa [mul_comm] using ((hasDerivAt_id ξ).const_mul (-(c / D))).exp
    have hvb_prod : HasDerivAt vb
        (deriv (deriv v) ξ * Real.exp (-(c / D) * ξ) - (c / D) * vb ξ) ξ :=
      (hdv.fun_mul he).congr_deriv (by change _ = _ - (c / D) * (deriv v ξ * _); ring)
    have hvb := (((contDiff_vBarStar a κ δ₁ δ₂ ρ w (n := 1)).differentiable (by decide))
      ξ).hasDerivAt
    have hvb_eq : deriv (deriv v) ξ * Real.exp (-(c / D) * ξ) = deriv vb ξ + (c / D) * vb ξ := by
      linarith [hvb.unique hvb_prod]
    have hmul : deriv (deriv v) ξ * vb ξ = deriv v ξ * (deriv vb ξ + (c / D) * vb ξ) := by
      change deriv (deriv v) ξ * (deriv v ξ * Real.exp (-(c / D) * ξ)) = _; rw [← hvb_eq]; ring
    refine ((hdv.fun_mul hvb).const_mul (1 / 2)).congr_deriv ?_
    rw [hmul]; simp only [F']; field_simp [hD.ne']; ring
  have hint1 := integrable_deriv_vStar_mul_vBarStar ha hρ hδ₂ hw hfold hD
  have hint2 := integrable_deriv_vStar_mul_deriv_vBarStar ha hρ hδ₂ hw hfold hD
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hF_hd
    (hint2.add (hint1.const_mul (c / (2 * D)))) (hint1.const_mul (1 / 2))
  rw [integral_add hint2 (hint1.const_mul (c / (2 * D))), integral_const_mul] at hz; linarith

/-- Exact `L¹(ℝ)` integral identity for `uBarStarGeneral` in terms of `\int v_*' \bar{v}_*`. -/
theorem integral_uBarStarGeneral {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w ≠ 1) (hc : cStar a κ δ₁ δ₂ ρ w ≠ 0) :
    (∫ ξ : ℝ, uBarStarGeneral a κ δ₁ δ₂ ρ w ξ) =
      (cStar a κ δ₁ δ₂ ρ w / (2 * diffusivityStar κ δ₁ w * reactionFu δ₁ (uStar δ₁ w) w)) *
        ∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := by
  have hub_int := integrable_uBarStarGeneral ha hρ hδ₂ hw hfold hD hwu hc
  have hsrc_int := integrable_deriv_vStar_mul_deriv_vBarStar ha hρ hδ₂ hw hfold hD
  have hdub_hd := hasDerivAt_uBarStarGeneral ha hρ hδ₂ hw hfold hD hwu hc
  have hode := uBarStarGeneral_solves_adjointODE ha hρ hδ₂ hw hfold hD hwu hc
  have hibp := integral_deriv_vStar_mul_deriv_vBarStar ha hρ hδ₂ hw hfold hD
  have hfu_ne : reactionFu δ₁ (uStar δ₁ w) w ≠ 0 := (reactionFu_uStar_neg hwu).ne
  set D := diffusivityStar κ δ₁ w; set c := cStar a κ δ₁ δ₂ ρ w
  set fu := reactionFu δ₁ (uStar δ₁ w) w; set ub := uBarStarGeneral a κ δ₁ δ₂ ρ w
  have hdub_eq : deriv ub = fun ξ ↦ -(fu / c) * ub ξ -
      (1 / c) * (deriv (vStar a κ δ₁ δ₂ ρ w) ξ * deriv (vBarStar a κ δ₁ δ₂ ρ w) ξ) :=
    funext fun ξ ↦ by rw [(hdub_hd ξ).deriv]; ring
  have hdub_int : Integrable (deriv ub) := by
    rw [hdub_eq]; exact (hub_int.const_mul (-(fu / c))).sub (hsrc_int.const_mul (1 / c))
  have hint_deriv_zero : (∫ ξ : ℝ, deriv ub ξ) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun ξ ↦ (hdub_hd ξ).congr_deriv (hdub_hd ξ).deriv.symm) hdub_int hub_int
  have hpoint : (fun ξ ↦ fu * ub ξ) = fun ξ ↦
      -c * deriv ub ξ - deriv (vStar a κ δ₁ δ₂ ρ w) ξ * deriv (vBarStar a κ δ₁ δ₂ ρ w) ξ :=
    funext fun ξ ↦ by linarith [hode ξ]
  have hint_fu : fu * (∫ ξ : ℝ, ub ξ) =
      (c / (2 * D)) * ∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := by
    rw [← integral_const_mul, hpoint, integral_sub (hdub_int.const_mul (-c)) hsrc_int,
      integral_const_mul, hint_deriv_zero, hibp]; ring
  exact mul_left_cancel₀ hfu_ne (by
    set I := ∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ
    rw [hint_fu]; field_simp [hD.ne', hfu_ne])

/-- No-gap simplification (`δ₁ w < 1`): `u_*(w)` cancels in `δ₁ u_*(w) \int \bar{u}_*`. -/
theorem mul_uStar_integral_uBarStarGeneral_of_lt {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w < 1) (hc : cStar a κ δ₁ δ₂ ρ w ≠ 0) :
    δ₁ * uStar δ₁ w * (∫ ξ : ℝ, uBarStarGeneral a κ δ₁ δ₂ ρ w ξ) =
      -(δ₁ * cStar a κ δ₁ δ₂ ρ w / (2 * diffusivityStar κ δ₁ w)) *
        ∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := by
  have hu_pos : 0 < uStar δ₁ w := by rw [uStar_of_lt hwu]; linarith
  rw [integral_uBarStarGeneral ha hρ hδ₂ hw hfold hD hwu.ne hc, reactionFu_uStar_of_lt hwu]
  set I := ∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ
  field_simp [hD.ne', hu_pos.ne']

end FastUAdjoint

/-! ### 4. Slow Adjoints and Fast/Slow Interface Jump Matching -/

section SlowAdjointsAndJumpMatching

/-- Slow-manifold `v`-branch `f⁻(w) = 0` on `\mathcal{M}^0`. -/
def fMinus (_ : ℝ) : ℝ := 0

theorem fMinus_def : fMinus = fun _ ↦ 0 := rfl

@[simp, grind =]
theorem fMinus_apply (w : ℝ) : fMinus w = 0 := rfl

/-- Slow-manifold `v`-branch `f⁺(w) = v⁺(w)` on `\mathcal{M}^+`. -/
noncomputable def fPlus (a δ₂ ρ w : ℝ) : ℝ := vPlusBranch a δ₂ ρ w

theorem fPlus_def (a δ₂ ρ : ℝ) : fPlus a δ₂ ρ = vPlusBranch a δ₂ ρ := rfl

@[simp, grind =]
theorem fPlus_apply (a δ₂ ρ w : ℝ) : fPlus a δ₂ ρ w = vPlusBranch a δ₂ ρ w := rfl

/-- Implicit-function derivative identity `(f⁻)'(w) = -G_w(0) / G_v(0, w) = 0`. -/
theorem deriv_fMinus_eq_neg_Gw_div_Gv (a δ₂ ρ w : ℝ) :
    deriv fMinus w = -reactionGw δ₂ (fMinus w) / reactionGv a δ₂ ρ (fMinus w) w := by
  rw [fMinus_apply, show deriv fMinus w = 0 by rw [fMinus_def, deriv_const], reactionGw_apply,
    mul_zero, neg_zero, neg_zero, zero_div]

/-- Implicit-function derivative identity `(f⁺)'(w) = -G_w(f⁺(w)) / G_v(f⁺(w), w)`. -/
theorem deriv_fPlus_eq_neg_Gw_div_Gv {a δ₂ ρ w : ℝ} (ha : -1 < a) (hρ : 0 < ρ)
    (hdisc : 0 < layerDisc a δ₂ ρ w) :
    deriv (fPlus a δ₂ ρ) w =
      -reactionGw δ₂ (fPlus a δ₂ ρ w) / reactionGv a δ₂ ρ (fPlus a δ₂ ρ w) w := by
  have hV : 0 < vPlusBranch a δ₂ ρ w := vPlusBranch_pos ha
  have hsq : 0 < Real.sqrt (layerDisc a δ₂ ρ w) := Real.sqrt_pos.mpr hdisc
  have hGv : reactionGv a δ₂ ρ (vPlusBranch a δ₂ ρ w) w =
      -(ρ * vPlusBranch a δ₂ ρ w * Real.sqrt (layerDisc a δ₂ ρ w)) := by
    have hq := vPlusBranch_sq_eq hdisc.le
    have hq' : ρ * vPlusBranch a δ₂ ρ w ^ 2 - ρ * (1 + a) * vPlusBranch a δ₂ ρ w +
        (ρ * a + δ₂ * w) = 0 := by field_simp [hρ.ne'] at hq; linarith
    have h2 : 2 * vPlusBranch a δ₂ ρ w - (1 + a) = Real.sqrt (layerDisc a δ₂ ρ w) := by
      simp only [vPlusBranch_apply]; ring
    simp only [reactionGv_apply]; linear_combination -1 * hq' - ρ * vPlusBranch a δ₂ ρ w * h2
  rw [fPlus_apply, show deriv (fPlus a δ₂ ρ) w = -δ₂ / (ρ * Real.sqrt (layerDisc a δ₂ ρ w)) by
    rw [fPlus_def, deriv_vPlusBranch hρ.ne' hdisc], hGv, reactionGw_apply]
  field_simp [hρ.ne', hV.ne', hsq.ne']

/-- Potential coefficient `H_w + H_v (f^±)'(w) = -δ₃ + δ₃ (f^±)'(w)` of the slow adjoint ODE. -/
noncomputable def slowAdjointCoeff (δ₃ : ℝ) (fBranch : ℝ → ℝ) (w : ℝ) : ℝ :=
  -δ₃ + δ₃ * deriv fBranch w

theorem slowAdjointCoeff_def (δ₃ : ℝ) (fBranch : ℝ → ℝ) :
    slowAdjointCoeff δ₃ fBranch = fun w ↦ -δ₃ + δ₃ * deriv fBranch w := rfl

@[simp, grind =]
theorem slowAdjointCoeff_apply (δ₃ : ℝ) (fBranch : ℝ → ℝ) (w : ℝ) :
    slowAdjointCoeff δ₃ fBranch w = -δ₃ + δ₃ * deriv fBranch w := rfl

theorem slowAdjointCoeff_fMinus (δ₃ w : ℝ) : slowAdjointCoeff δ₃ fMinus w = -δ₃ := by
  rw [slowAdjointCoeff_apply, fMinus_def, deriv_const, mul_zero, add_zero]

/-- Leading-order algebraic elimination in the slow-field adjoint system. -/
theorem slow_leading_adjoint_elimination {a δ₁ δ₂ δ₃ ρ w u v wA wA_zz : ℝ} {fBranch : ℝ → ℝ}
    (hwu : δ₁ * w ≠ 1) (hGv : reactionGv a δ₂ ρ (fBranch w) w ≠ 0)
    (hf' : deriv fBranch w = -reactionGw δ₂ (fBranch w) / reactionGv a δ₂ ρ (fBranch w) w)
    (heq1 : reactionFu δ₁ (uStar δ₁ w) w * u = 0)
    (heq2 : reactionGv a δ₂ ρ (fBranch w) w * v + δ₃ * wA = 0)
    (heq3 : wA_zz + reactionFw δ₁ (uStar δ₁ w) * u + reactionGw δ₂ (fBranch w) * v -
      δ₃ * wA = 0) :
    u = 0 ∧ v = -(δ₃ / reactionGv a δ₂ ρ (fBranch w) w) * wA ∧
      wA_zz + slowAdjointCoeff δ₃ fBranch w * wA = 0 := by
  have hu : u = 0 := (mul_eq_zero.mp heq1).resolve_left (reactionFu_uStar_neg hwu).ne
  have hv : v = -(δ₃ / reactionGv a δ₂ ρ (fBranch w) w) * wA := by field_simp [hGv]; linarith
  refine ⟨hu, hv, ?_⟩
  rw [slowAdjointCoeff_apply, hf']; rw [hu, hv] at heq3; field_simp [hGv] at heq3 ⊢; linarith

/-- On `\mathcal{M}^0`, `(w⁻)'(ζ)` solves `(w_ζ⁻)_{ζζ} + (-δ₃) w_ζ⁻ = 0` for all `ζ : ℝ`. -/
theorem slowOrbitZero_solves_slow_adjoint {w₀ δ₃ : ℝ} (hδ₃ : 0 ≤ δ₃) (ζ : ℝ) :
    deriv (deriv (deriv (slowOrbitZero w₀ δ₃))) ζ +
      slowAdjointCoeff δ₃ fMinus (slowOrbitZero w₀ δ₃ ζ) *
        deriv (slowOrbitZero w₀ δ₃) ζ = 0 := by
  have hd1 : deriv (slowOrbitZero w₀ δ₃) = slowOrbitZeroP w₀ δ₃ :=
    funext fun t ↦ (hasDerivAt_slowOrbitZero w₀ δ₃ t).deriv
  have hd2 : deriv (slowOrbitZeroP w₀ δ₃) = fun t ↦ δ₃ * slowOrbitZero w₀ δ₃ t :=
    funext fun t ↦ (hasDerivAt_slowOrbitZeroP hδ₃ t).deriv
  rw [hd1, hd2, ((hasDerivAt_slowOrbitZero w₀ δ₃ ζ).const_mul δ₃).deriv, slowAdjointCoeff_fMinus]
  ring

/-- On `\mathcal{M}^+`, `(w⁺)'(ζ)` solves `(w_ζ⁺)_{ζζ} + (-δ₃ + δ₃ (f⁺)'(w⁺(ζ))) w_ζ⁺ = 0` with
two-sided derivatives at every `ζ ∈ [0, ∞)` (including at `ζ = 0`). -/
theorem wPlusOrbit_solves_slow_adjoint {a δ₂ δ₃ ρ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃)
    {ζ : ℝ} (hζ : ζ ∈ Set.Ici 0) :
    HasDerivAt (deriv (wPlusOrbitP a δ₂ δ₃ ρ))
        ((δ₃ - δ₃ * deriv (vPlusBranch a δ₂ ρ) (wPlusOrbit a δ₂ δ₃ ρ ζ)) *
          deriv (wPlusOrbit a δ₂ δ₃ ρ) ζ) ζ ∧
      deriv (deriv (deriv (wPlusOrbit a δ₂ δ₃ ρ))) ζ +
        slowAdjointCoeff δ₃ (fPlus a δ₂ ρ) (wPlusOrbit a δ₂ δ₃ ρ ζ) *
          deriv (wPlusOrbit a δ₂ δ₃ ρ) ζ = 0 := by
  obtain ⟨η, hη, hODE, hmem⟩ :=
    exists_neg_nhd_wPlusOrbit_satisfiesReducedMPlusOn ha ha1 hρ hδ₂0 hδ₂ hδ₃
  rw [satisfiesReducedMPlusOn_iff] at hODE; rcases hODE with ⟨_, _, hpODE⟩
  have hζ_in : ζ ∈ Set.Ioi (-η) := lt_of_lt_of_le (neg_lt_zero.mpr hη) hζ
  have hev : deriv (wPlusOrbitP a δ₂ δ₃ ρ) =ᶠ[𝓝 ζ]
      fun t ↦ δ₃ * (wPlusOrbit a δ₂ δ₃ ρ t - vPlusBranch a δ₂ ρ (wPlusOrbit a δ₂ δ₃ ρ t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hζ_in] with t ht; exact (hpODE t ht).2.deriv
  have hw_hd : HasDerivAt (wPlusOrbit a δ₂ δ₃ ρ) (deriv (wPlusOrbit a δ₂ δ₃ ρ) ζ) ζ := by
    rw [← wPlusOrbitP_apply]; exact (hpODE ζ hζ_in).1
  have hdisc_pos := layerDisc_pos_of_le_vEquilPlus ha ha1 hρ hδ₂0 hδ₂ (hmem ζ hζ_in).2.le
  have hv_hd := ((hasDerivAt_vPlusBranch hρ.ne' hdisc_pos).congr_deriv
    (deriv_vPlusBranch hρ.ne' hdisc_pos).symm).comp ζ hw_hd
  have hRHS_hd : HasDerivAt (deriv (wPlusOrbitP a δ₂ δ₃ ρ))
      ((δ₃ - δ₃ * deriv (vPlusBranch a δ₂ ρ) (wPlusOrbit a δ₂ δ₃ ρ ζ)) *
        deriv (wPlusOrbit a δ₂ δ₃ ρ) ζ) ζ :=
    (((hw_hd.fun_sub hv_hd).const_mul δ₃).congr_of_eventuallyEq hev).congr_deriv (by ring)
  refine ⟨hRHS_hd, ?_⟩
  rw [show deriv (wPlusOrbit a δ₂ δ₃ ρ) = wPlusOrbitP a δ₂ δ₃ ρ from
    funext fun t ↦ (wPlusOrbitP_apply a δ₂ δ₃ ρ t).symm]
  rw [hRHS_hd.deriv, slowAdjointCoeff_apply, fPlus_def, wPlusOrbitP_apply]; ring

/-- Continuity of `w^A(ζ) = ε \bar{α}^± w_ζ^±(ζ)` at `ζ = 0` forces `\bar{α}^+ = \bar{α}^-`. -/
theorem slow_adjoint_continuity_at_zero {a δ₂ δ₃ ρ ε αBarPlus αBarMinus : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃) (hε : ε ≠ 0) :
    ε * αBarPlus * wPlusOrbitP a δ₂ δ₃ ρ 0 =
        ε * αBarMinus * slowOrbitZeroP (wStar a δ₂ ρ) δ₃ 0 ↔
      αBarPlus = αBarMinus := by
  rw [wPlusOrbitP_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃, slowOrbitZeroP_zero]
  have hw_pos : 0 < wStar a δ₂ ρ := (wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le).1
  have hfac_ne : ε * (Real.sqrt δ₃ * wStar a δ₂ ρ) ≠ 0 :=
    mul_ne_zero hε (mul_ne_zero (Real.sqrt_pos.mpr hδ₃).ne' hw_pos.ne')
  exact ⟨fun h ↦ mul_left_cancel₀ hfac_ne (by linarith), fun h ↦ by rw [h]⟩

/-- Exact jump `\Delta_s w_ξ` of the slow-field derivative across `ζ = 0`. -/
theorem slow_adjoint_deriv_jump_at_zero {a δ₂ δ₃ ρ ε αBar : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃) :
    ε ^ 2 * αBar *
        (deriv (wPlusOrbitP a δ₂ δ₃ ρ) 0 - deriv (slowOrbitZeroP (wStar a δ₂ ρ) δ₃) 0) =
      -ε ^ 2 * αBar *
        (reactionH δ₃ (vPlusBranch a δ₂ ρ (wStar a δ₂ ρ)) (wStar a δ₂ ρ) -
          reactionH δ₃ 0 (wStar a δ₂ ρ)) ∧
    -ε ^ 2 * αBar *
        (reactionH δ₃ (vPlusBranch a δ₂ ρ (wStar a δ₂ ρ)) (wStar a δ₂ ρ) -
          reactionH δ₃ 0 (wStar a δ₂ ρ)) =
      -ε ^ 2 * αBar * δ₃ * vPlusBranch a δ₂ ρ (wStar a δ₂ ρ) := by
  obtain ⟨η, hη, hODE, _⟩ :=
    exists_neg_nhd_wPlusOrbit_satisfiesReducedMPlusOn ha ha1 hρ hδ₂0 hδ₂ hδ₃
  rw [satisfiesReducedMPlusOn_iff] at hODE
  have hp_plus : deriv (wPlusOrbitP a δ₂ δ₃ ρ) 0 =
      δ₃ * (wStar a δ₂ ρ - vPlusBranch a δ₂ ρ (wStar a δ₂ ρ)) := by
    have hd := (hODE.2.2 0 (neg_lt_zero.mpr hη)).2.deriv
    rwa [wPlusOrbit_zero ha ha1 hρ hδ₂0 hδ₂ hδ₃] at hd
  have hp_minus : deriv (slowOrbitZeroP (wStar a δ₂ ρ) δ₃) 0 = δ₃ * wStar a δ₂ ρ := by
    rw [(hasDerivAt_slowOrbitZeroP hδ₃.le 0).deriv, slowOrbitZero_zero]
  exact ⟨by rw [hp_plus, hp_minus]; simp only [reactionH_apply]; ring,
    by simp only [reactionH_apply]; ring⟩

/-- Change `\Delta_f w_ξ` across the fast layer via the fundamental theorem of calculus. -/
theorem fast_adjoint_deriv_change {a κ δ₁ δ₂ ρ w ε αStar sMinus sPlus : ℝ} {wFast : ℝ → ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w)
    (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2) (hD : 0 < diffusivityStar κ δ₁ w)
    (hwu : δ₁ * w ≠ 1) (hc : cStar a κ δ₁ δ₂ ρ w ≠ 0)
    (hw_deriv : ∀ ξ : ℝ, HasDerivAt (deriv wFast)
      (-ε ^ 2 * αStar *
        (reactionFw δ₁ (uStar δ₁ w) * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
          reactionGw δ₂ (vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ)) ξ)
    (hbot : Tendsto (deriv wFast) atBot (𝓝 sMinus))
    (htop : Tendsto (deriv wFast) atTop (𝓝 sPlus)) :
    sPlus - sMinus =
      -ε ^ 2 * αStar *
        ∫ ξ : ℝ,
          (reactionFw δ₁ (uStar δ₁ w) * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
            reactionGw δ₂ (vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ) := by
  have h2 : Integrable (fun ξ : ℝ ↦
      reactionGw δ₂ (vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ) := by
    rw [show (fun ξ ↦ reactionGw δ₂ (vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ) =
        fun ξ ↦ (-δ₂) * (vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) from
      funext fun ξ ↦ by rw [reactionGw_apply]; ring]
    exact (integrable_vStar_mul_vBarStar ha hρ hδ₂ hw hfold hD).const_mul (-δ₂)
  have hint_inner := ((integrable_uBarStarGeneral ha hρ hδ₂ hw hfold hD hwu hc).const_mul
    (reactionFw δ₁ (uStar δ₁ w))).add h2
  have hftc := integral_of_hasDerivAt_of_tendsto hw_deriv
    (hint_inner.const_mul (-ε ^ 2 * αStar)) hbot htop
  rw [integral_const_mul] at hftc; linarith

/-- Fast-to-slow amplitude ratio `\bar{α} / α_*` determined by interface jump matching. -/
noncomputable def alphaRatio (a κ δ₁ δ₂ δ₃ ρ w : ℝ) : ℝ :=
  (∫ ξ : ℝ,
    (reactionFw δ₁ (uStar δ₁ w) * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
      reactionGw δ₂ (vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ)) /
    (δ₃ * vPlusBranch a δ₂ ρ w)

theorem alphaRatio_def (a κ δ₁ δ₂ δ₃ ρ : ℝ) :
    alphaRatio a κ δ₁ δ₂ δ₃ ρ = fun w ↦
      (∫ ξ : ℝ,
        (reactionFw δ₁ (uStar δ₁ w) * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
          reactionGw δ₂ (vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ)) /
        (δ₃ * vPlusBranch a δ₂ ρ w) := rfl

@[simp, grind =]
theorem alphaRatio_apply (a κ δ₁ δ₂ δ₃ ρ w : ℝ) :
    alphaRatio a κ δ₁ δ₂ δ₃ ρ w =
      (∫ ξ : ℝ,
        (reactionFw δ₁ (uStar δ₁ w) * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
          reactionGw δ₂ (vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ)) /
        (δ₃ * vPlusBranch a δ₂ ρ w) := rfl

/-- Sign-explicit form of `alphaRatio` using `F_w(u_*, w) = -δ₁ u_*` and `G_w(v_*) = -δ₂ v_*`. -/
theorem alphaRatio_eq_neg_integral_div (a κ δ₁ δ₂ δ₃ ρ w : ℝ) :
    alphaRatio a κ δ₁ δ₂ δ₃ ρ w =
      -(∫ ξ : ℝ,
          (δ₁ * uStar δ₁ w * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
             δ₂ * vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ)) /
        (δ₃ * vPlusBranch a δ₂ ρ w) := by
  rw [alphaRatio_apply, show (fun ξ : ℝ ↦
      reactionFw δ₁ (uStar δ₁ w) * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
        reactionGw δ₂ (vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ) =
      fun ξ : ℝ ↦ -(δ₁ * uStar δ₁ w * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
        δ₂ * vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) from
    funext fun ξ ↦ by simp only [reactionFw_apply, reactionGw_apply]; ring, integral_neg]

/-- Equivalence between slow/fast derivative jump matching and `\bar{α} = alphaRatio * α_*`. -/
theorem alphaRatio_jump_matching {a κ δ₁ δ₂ δ₃ ρ w ε αBar αStar : ℝ}
    (hε : ε ≠ 0) (hδ₃ : δ₃ ≠ 0) (hV : vPlusBranch a δ₂ ρ w ≠ 0) :
    -ε ^ 2 * αBar * δ₃ * vPlusBranch a δ₂ ρ w =
      -ε ^ 2 * αStar *
        (∫ ξ : ℝ,
          (reactionFw δ₁ (uStar δ₁ w) * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
            reactionGw δ₂ (vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ)) ↔
      αBar = alphaRatio a κ δ₁ δ₂ δ₃ ρ w * αStar := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  have hden : δ₃ * vPlusBranch a δ₂ ρ w ≠ 0 := mul_ne_zero hδ₃ hV
  rw [alphaRatio_apply]
  set I := ∫ ξ : ℝ,
    (reactionFw δ₁ (uStar δ₁ w) * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
      reactionGw δ₂ (vStar a κ δ₁ δ₂ ρ w ξ) * vBarStar a κ δ₁ δ₂ ρ w ξ)
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : αBar * (δ₃ * vPlusBranch a δ₂ ρ w) = αStar * I :=
      mul_left_cancel₀ (neg_ne_zero.mpr hε2) (by linarith)
    field_simp [hden]; linarith
  · rintro rfl; field_simp [hden]

end SlowAdjointsAndJumpMatching

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness at `(a, κ, δ₁, δ₂, δ₃, ρ, w) = (1/4, 1/10, 1/2, 1/10, 1, 1, 1/2)`
verifying `0 < c_*`, the fast reduced `v`-adjoint kernel identity, the `uBarStar` ODE, and the
slow-orbit adjoint ODE on `\mathcal{M}^+`. -/
theorem fastAdjoint_nonvacuity_witness :
    0 < cStar (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 (1 / 2) ∧
    (∀ ξ : ℝ,
      fastReducedAdjointLvA (1 / 4) (1 / 10) 1
        (diffusivityStar (1 / 10) (1 / 2) (1 / 2))
        (cStar (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 (1 / 2)) (1 / 2)
        (vBarStar (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 (1 / 2)) ξ = 0) ∧
    (∀ ξ : ℝ,
      cStar (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 (1 / 2) *
        deriv (uBarStar (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 (1 / 2)) ξ +
      reactionFu (1 / 2) (uStar (1 / 2) (1 / 2)) (1 / 2) *
        uBarStar (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 (1 / 2) ξ +
      deriv (vStar (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 (1 / 2)) ξ *
        deriv (vBarStar (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 (1 / 2)) ξ = 0) ∧
    (∀ ζ ∈ Set.Ici (0 : ℝ),
      deriv (deriv (deriv (wPlusOrbit (1 / 4) (1 / 10) 1 1))) ζ +
        slowAdjointCoeff 1 (fPlus (1 / 4) (1 / 10) 1)
          (wPlusOrbit (1 / 4) (1 / 10) 1 1 ζ) *
          deriv (wPlusOrbit (1 / 4) (1 / 10) 1 1) ζ = 0) := by
  have hfold : 4 * (1 / 10 : ℝ) * (1 / 2) < 1 * (1 - 1 / 4) ^ 2 := by norm_num
  have hD : 0 < diffusivityStar (1 / 10) (1 / 2) (1 / 2) :=
    diffusivityStar_pos (by norm_num) (by norm_num)
  have hdisc := layerDisc_pos_of_lt (a := 1 / 4) (δ₂ := 1 / 10) (w := 1 / 2) one_pos hfold
  have hc_pos : 0 < cStar (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 (1 / 2) := by
    rw [cStar_apply, fastFrontSpeed_apply]
    have hsq_gt : (3 / 5 : ℝ) < Real.sqrt (layerDisc (1 / 4) (1 / 10) 1 (1 / 2)) :=
      Real.lt_sqrt_of_sq_lt (by rw [layerDisc_apply]; norm_num)
    have hv_diff : 0 < vPlusBranch (1 / 4) (1 / 10) 1 (1 / 2) / 2 -
        vMinusBranch (1 / 4) (1 / 10) 1 (1 / 2) := by
      simp only [vPlusBranch_apply, vMinusBranch_apply]; linarith
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hv_diff
  refine ⟨hc_pos,
    fun ξ ↦ fastReducedAdjointLvA_vBarStar_eq_zero one_pos hD hdisc.le ξ,
    fun ξ ↦ uBarStar_solves_adjointODE (by norm_num) one_pos (by norm_num) (by norm_num) hfold hD
      (by norm_num) hc_pos ξ,
    fun ζ hζ ↦ (wPlusOrbit_solves_slow_adjoint (by norm_num) (by norm_num) one_pos (by norm_num)
      (by norm_num) one_pos hζ).2⟩

end NonVacuity

end

end Papers.arxiv_2408_16172
