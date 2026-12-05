module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ríos-Monje, C. A. Plata, D.
   Guéry-Odelin, A. Prados, "Optimal synchronisation to a limit cycle", arXiv:2407.03435,
   https://arxiv.org/abs/2407.03435v2, DOI: https://doi.org/10.1063/5.0227287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03435.OptimalPath
public import PaperLib.NumericalAnalysis.Interpolation.CubicHermite

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary-Layer Regularization and Delta-Peak Impulse Convergence

Formalization of the boundary-layer velocity-jump regularization and delta-peak impulse limit
from Sections 3.2, 3.5, and 4.1 of `arXiv:2407.03435v2` (`RPGyP24-Chaos-v2.tex`), proved under
standard Lean axioms:
1. Closed-form optimal velocity `optimalVel` and first/second scalar cubic-Hermite derivatives
   `cubicHermiteDeriv` and `cubicHermiteSecondDeriv` (built on `NumericalAnalysis.cubicHermite`).
2. Piecewise-`C¹` boundary-layer regularization `smoothedELPos`, `smoothedELVel`,
   `smoothedELAccel`, `smoothedELTraj`, and `smoothedELForce` matching the prescribed phase-space
   endpoints `(x₁₀, x₂₀)` and `(x₁f, x₂f)`, globally differentiable in position, agreeing with the
   unsmoothed Euler–Lagrange path and force on `(ε, t_f - ε)`, and satisfying
   `IsDrivenLienardTraj` with breakpoint set `{ε, t_f - ε}`.
3. Uniform position convergence `smoothedELPos ε → optimalPos` on `[0, t_f]`, preservation of
   the dissipative domain `|x₁(t)| > b` for small `ε`, and non-conservative work convergence
   `W_nc(x_ε) → μ C₁² t_f`.
4. Convergence of the left and right boundary-layer force integrals to the exact delta-peak
   amplitudes `v_EL(0) - x₂₀` and `x₂f - v_EL(t_f)` (`\eqref{F-opt-func-t-EL-with-deltas}`), and
   convergence of the total and partial driving-force integrals.

## Main declarations

* `Papers.arxiv_2407_03435.optimalVel`, `cubicHermiteDeriv`, `cubicHermiteSecondDeriv`:
  Euler–Lagrange velocity and scalar cubic-Hermite derivative profiles.
* `Papers.arxiv_2407_03435.smoothedELPos`, `smoothedELVel`, `smoothedELAccel`,
  `smoothedELTraj`, `smoothedELForce`: cubic-Hermite boundary-layer trajectory and force.
* `Papers.arxiv_2407_03435.hasDerivAt_smoothedELPos`, `isDrivenLienardTraj_smoothedELTraj`:
  global `C¹` position regularity and piecewise-`C¹` driven Liénard admissibility.
* `Papers.arxiv_2407_03435.tendstoUniformlyOn_smoothedELPos`,
  `tendsto_nonConservativeWork_smoothedELTraj`: uniform trajectory and work limits.
* `Papers.arxiv_2407_03435.tendsto_impulse_left_smoothedELForce`,
  `tendsto_impulse_right_smoothedELForce`, `tendsto_integral_left_smoothedELForce_add`,
  `tendsto_integral_right_smoothedELForce_add`: impulsive delta-peak limits.

## Source correspondence

* `RPGyP24-Chaos-v2.tex` (`arXiv:2407.03435v2`):
  - Section 3.2: velocity jumps at `t = 0⁺` and `t = t_f⁻`
    (lines 303, 347), `\eqref{F-opt-func-t-EL-with-deltas}` (lines 355–360).
  - Section 3.5: constant rest path `x₁₀ = x₁f` and boundary
    velocity jumps (lines 461–463).
  - Section 4.1: general Liénard delta-peak forcing (line 554).

## Formalization Notes

None in the boundary-layer regularization and impulse limits formalized here (using the repaired
driving force `optimalELForce` from `Papers/arxiv_2407_03435/OptimalPath.lean`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2407_03435

/-! ### 1. Optimal Velocity and Cubic-Hermite Scalar Derivatives -/

section VelocityAndHermiteDerivs

private lemma even_eq_abs {h : ℝ → ℝ} (heven : Function.Even h) (x : ℝ) : h x = h |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, heven x]

private lemma branch_le_of_branch_or_eq {b x₁₀ x₁f : ℝ}
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) :
    (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b) := by
  rcases hbranch with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨rfl, h1 | h1⟩
  · exact Or.inl ⟨h1.le, h2.le⟩
  · exact Or.inr ⟨h1.le, h2.le⟩
  · exact Or.inl ⟨h1, h1⟩
  · exact Or.inr ⟨h1, h1⟩

private lemma ite_true {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma abs_le_abs_sub_add {a : ℝ} (b : ℝ) : |a| ≤ |a - b| + |b| := by
  simpa only [sub_add_cancel] using abs_add_le (a - b) b

private lemma h_optimalPos_pos {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ} (hb : 0 < b)
    (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hstrict : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) (htf : 0 < tf)
    (ht : t ∈ Icc 0 tf) : 0 < h (optimalPos h b x₁₀ x₁f tf t) := by
  rw [even_eq_abs heven]
  exact hh_pos _ (optimalPos_abs_gt_of_strict hb hh hh_pos hstrict htf ht)

/-- Velocity along the Euler–Lagrange path, returning `0` on constant paths `x₁₀ = x₁f` and
`C₁ / √(h(x₁(t)))` otherwise. -/
noncomputable def optimalVel (h : ℝ → ℝ) (b x₁₀ x₁f tf t : ℝ) : ℝ :=
  if x₁₀ = x₁f then 0
  else elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t))

theorem optimalVel_def (h : ℝ → ℝ) (b x₁₀ x₁f tf : ℝ) :
    optimalVel h b x₁₀ x₁f tf = fun t ↦
      if x₁₀ = x₁f then 0
      else elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t)) := by
  unfold optimalVel; rfl

@[simp, grind =]
theorem optimalVel_apply (h : ℝ → ℝ) (b x₁₀ x₁f tf t : ℝ) :
    optimalVel h b x₁₀ x₁f tf t =
      if x₁₀ = x₁f then 0
      else elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t)) := by
  unfold optimalVel; rfl

theorem optimalVel_self (h : ℝ → ℝ) (b x₁₀ tf t : ℝ) :
    optimalVel h b x₁₀ x₁₀ tf t = 0 := by rw [optimalVel_apply, ite_true rfl]

theorem optimalVel_eq_div (h : ℝ → ℝ) (b x₁₀ x₁f tf t : ℝ) :
    optimalVel h b x₁₀ x₁f tf t =
      elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t)) := by
  rw [optimalVel_apply]
  split_ifs with h_eq
  · subst h_eq; rw [elConstC1_self, zero_div]
  · rfl

theorem optimalVel_eq_optimalELTraj_one (h : ℝ → ℝ) (b x₁₀ x₁f tf t : ℝ) :
    optimalVel h b x₁₀ x₁f tf t = optimalELTraj h b x₁₀ x₁f tf t 1 := by
  rw [optimalVel_eq_div, optimalELTraj_apply, ODE.vec2_one]

theorem optimalVel_zero_eq_div {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b)) (htf : 0 < tf) :
    optimalVel h b x₁₀ x₁f tf 0 = elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h x₁₀) := by
  rw [optimalVel_eq_div, optimalPos_zero hb hh hh_pos hbranch htf]

theorem optimalVel_tf_eq_div {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b)) (htf : 0 < tf) :
    optimalVel h b x₁₀ x₁f tf tf = elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h x₁f) := by
  rw [optimalVel_eq_div, optimalPos_tf hb hh hh_pos hbranch htf]

theorem hasDerivAt_optimalPos_eq_optimalVel {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b)))
    (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    HasDerivAt (optimalPos h b x₁₀ x₁f tf) (optimalVel h b x₁₀ x₁f tf t) t := by
  rcases hbranch with hstrict | ⟨rfl, hpt⟩
  · simpa only [optimalVel_eq_div] using hasDerivAt_optimalPos hb hh heven hh_pos hstrict htf ht
  · rw [optimalVel_self, show optimalPos h b x₁₀ x₁₀ tf = fun _ ↦ x₁₀ from
      funext fun _ ↦ optimalPos_const_of_eq hb hh hh_pos hpt]
    exact hasDerivAt_const t x₁₀

theorem continuousOn_optimalVel {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) :
    ContinuousOn (optimalVel h b x₁₀ x₁f tf) (Icc 0 tf) := by
  rcases hbranch with hstrict | ⟨rfl, _⟩
  · have hx := continuousOn_optimalPos hb hh hh_pos (branch_le_of_branch_or_eq (Or.inl hstrict)) htf
    rw [show optimalVel h b x₁₀ x₁f tf =
        fun t ↦ elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t)) from
      funext fun t ↦ optimalVel_eq_div h b x₁₀ x₁f tf t]
    exact continuousOn_const.div ((Real.continuous_sqrt.comp hh).comp_continuousOn hx)
      fun t ht ↦ (Real.sqrt_pos.mpr (h_optimalPos_pos hb hh heven hh_pos hstrict htf ht)).ne'
  · rw [show optimalVel h b x₁₀ x₁₀ tf = fun _ ↦ 0 from funext fun t ↦ optimalVel_self h b x₁₀ tf t]
    exact continuousOn_const

theorem hasDerivAt_optimalVel {h : ℝ → ℝ} {b x₁₀ x₁f tf t : ℝ}
    (hb : 0 < b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) (ht : t ∈ Icc 0 tf) :
    HasDerivAt (optimalVel h b x₁₀ x₁f tf)
      (-(elConstC1 h b x₁₀ x₁f tf) ^ 2 * deriv h (optimalPos h b x₁₀ x₁f tf t) /
        (2 * h (optimalPos h b x₁₀ x₁f tf t) ^ 2)) t := by
  rcases hbranch with hstrict | ⟨rfl, _⟩
  · let x₁ := optimalPos h b x₁₀ x₁f tf
    let C₁ := elConstC1 h b x₁₀ x₁f tf
    have hx1_d := hasDerivAt_optimalPos hb hh.continuous heven hh_pos hstrict htf ht
    have hh_x1_pos := h_optimalPos_pos hb hh.continuous heven hh_pos hstrict htf ht
    have hsq_pos : 0 < Real.sqrt (h (x₁ t)) := Real.sqrt_pos.mpr hh_x1_pos
    have hcomp_sq := (((hh.differentiable one_ne_zero (x₁ t)).hasDerivAt.comp t hx1_d).sqrt
      hh_x1_pos.ne').inv hsq_pos.ne'
    rw [show optimalVel h b x₁₀ x₁f tf = fun s ↦ C₁ * (Real.sqrt (h (x₁ s)))⁻¹ from
      funext fun s ↦ by rw [optimalVel_eq_div, div_eq_mul_inv]]
    refine (hcomp_sq.const_mul C₁).congr_deriv ?_
    have hsq : Real.sqrt (h (x₁ t)) ^ 2 = h (x₁ t) := Real.sq_sqrt hh_x1_pos.le
    calc C₁ * (-(deriv h (x₁ t) * (C₁ / Real.sqrt (h (x₁ t))) /
          (2 * Real.sqrt (h (x₁ t)))) / Real.sqrt (h (x₁ t)) ^ 2)
        = -(C₁ ^ 2 * deriv h (x₁ t)) / (2 * (Real.sqrt (h (x₁ t)) ^ 2) ^ 2) := by
          field_simp [hsq_pos.ne']
      _ = -C₁ ^ 2 * deriv h (x₁ t) / (2 * h (x₁ t) ^ 2) := by rw [hsq]; ring
  · rw [elConstC1_self, zero_pow two_ne_zero, neg_zero, zero_mul, zero_div,
      show optimalVel h b x₁₀ x₁₀ tf = fun _ ↦ 0 from funext fun s ↦ optimalVel_self h b x₁₀ tf s]
    exact hasDerivAt_const t 0

theorem continuousOn_optimalELForce {μ : ℝ} {h V : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hV : ContDiff ℝ 1 V)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) :
    ContinuousOn
      (fun t ↦ optimalELForce μ h V (elConstC1 h b x₁₀ x₁f tf) (optimalPos h b x₁₀ x₁f tf t))
      (Icc 0 tf) := by
  have hx1 := continuousOn_optimalPos hb hh.continuous hh_pos
    (branch_le_of_branch_or_eq hbranch) htf
  rcases hbranch with hstrict | ⟨rfl, hpt⟩
  · rw [show (fun t ↦ optimalELForce μ h V (elConstC1 h b x₁₀ x₁f tf)
        (optimalPos h b x₁₀ x₁f tf t)) = fun t ↦
        -(elConstC1 h b x₁₀ x₁f tf) ^ 2 * deriv h (optimalPos h b x₁₀ x₁f tf t) /
          (2 * h (optimalPos h b x₁₀ x₁f tf t) ^ 2) +
        μ * elConstC1 h b x₁₀ x₁f tf * Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t)) +
        deriv V (optimalPos h b x₁₀ x₁f tf t) from funext fun t ↦ optimalELForce_apply _ _ _ _ _]
    exact (((continuousOn_const.mul (hh.continuous_deriv_one.comp_continuousOn hx1)).div
      (continuousOn_const.mul ((hh.continuous.comp_continuousOn hx1).pow 2))
      fun t ht ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2
        (h_optimalPos_pos hb hh.continuous heven hh_pos hstrict htf ht).ne')).add
      (continuousOn_const.mul
        ((Real.continuous_sqrt.comp hh.continuous).comp_continuousOn hx1))).add
      (hV.continuous_deriv_one.comp_continuousOn hx1)
  · rw [show (fun t ↦ optimalELForce μ h V (elConstC1 h b x₁₀ x₁₀ tf)
        (optimalPos h b x₁₀ x₁₀ tf t)) = fun _ ↦ deriv V x₁₀ from funext fun _ ↦ by
      rw [elConstC1_self, optimalELForce_const, optimalPos_const_of_eq hb hh.continuous hh_pos hpt]]
    exact continuousOn_const

/-- Explicit first derivative of the scalar cubic Hermite interpolant on `[t₀, t₀ + w]`. -/
noncomputable def cubicHermiteDeriv (t₀ w x₀ v₀ x₁ v₁ t : ℝ) : ℝ :=
  let τ := (t - t₀) / w
  ((6 * τ ^ 2 - 6 * τ) / w) * x₀ + (3 * τ ^ 2 - 4 * τ + 1) * v₀ +
    ((-6 * τ ^ 2 + 6 * τ) / w) * x₁ + (3 * τ ^ 2 - 2 * τ) * v₁

theorem cubicHermiteDeriv_def (t₀ w x₀ v₀ x₁ v₁ : ℝ) :
    cubicHermiteDeriv t₀ w x₀ v₀ x₁ v₁ = fun t ↦
      let τ := (t - t₀) / w
      ((6 * τ ^ 2 - 6 * τ) / w) * x₀ + (3 * τ ^ 2 - 4 * τ + 1) * v₀ +
        ((-6 * τ ^ 2 + 6 * τ) / w) * x₁ + (3 * τ ^ 2 - 2 * τ) * v₁ := by
  unfold cubicHermiteDeriv; rfl

@[simp, grind =]
theorem cubicHermiteDeriv_apply (t₀ w x₀ v₀ x₁ v₁ t : ℝ) :
    cubicHermiteDeriv t₀ w x₀ v₀ x₁ v₁ t =
      ((6 * ((t - t₀) / w) ^ 2 - 6 * ((t - t₀) / w)) / w) * x₀ +
        (3 * ((t - t₀) / w) ^ 2 - 4 * ((t - t₀) / w) + 1) * v₀ +
        ((-6 * ((t - t₀) / w) ^ 2 + 6 * ((t - t₀) / w)) / w) * x₁ +
        (3 * ((t - t₀) / w) ^ 2 - 2 * ((t - t₀) / w)) * v₁ := by
  unfold cubicHermiteDeriv; rfl

theorem cubicHermiteDeriv_left (t₀ w x₀ v₀ x₁ v₁ : ℝ) :
    cubicHermiteDeriv t₀ w x₀ v₀ x₁ v₁ t₀ = v₀ := by
  rw [cubicHermiteDeriv_apply, sub_self, zero_div]; ring

theorem cubicHermiteDeriv_right {t₀ w : ℝ} (hw : w ≠ 0) (x₀ v₀ x₁ v₁ : ℝ) :
    cubicHermiteDeriv t₀ w x₀ v₀ x₁ v₁ (t₀ + w) = v₁ := by
  rw [cubicHermiteDeriv_apply, add_sub_cancel_left, div_self hw]; ring

theorem continuous_cubicHermiteDeriv (t₀ w x₀ v₀ x₁ v₁ : ℝ) :
    Continuous (cubicHermiteDeriv t₀ w x₀ v₀ x₁ v₁) := by
  rw [cubicHermiteDeriv_def]; fun_prop

theorem hasDerivAt_cubicHermite_scalar {t₀ w : ℝ} (hw : w ≠ 0) (x₀ v₀ x₁ v₁ t : ℝ) :
    HasDerivAt (NumericalAnalysis.cubicHermite t₀ w x₀ v₀ x₁ v₁)
      (cubicHermiteDeriv t₀ w x₀ v₀ x₁ v₁ t) t := by
  refine (NumericalAnalysis.hasDerivAt_cubicHermite hw x₀ v₀ x₁ v₁ t).congr_deriv ?_
  simp only [smul_eq_mul, cubicHermiteDeriv_apply]

/-- Explicit second derivative of the scalar cubic Hermite interpolant on `[t₀, t₀ + w]`. -/
noncomputable def cubicHermiteSecondDeriv (t₀ w x₀ v₀ x₁ v₁ t : ℝ) : ℝ :=
  let τ := (t - t₀) / w
  ((12 * τ - 6) / w ^ 2) * x₀ + ((6 * τ - 4) / w) * v₀ +
    ((-12 * τ + 6) / w ^ 2) * x₁ + ((6 * τ - 2) / w) * v₁

theorem cubicHermiteSecondDeriv_def (t₀ w x₀ v₀ x₁ v₁ : ℝ) :
    cubicHermiteSecondDeriv t₀ w x₀ v₀ x₁ v₁ = fun t ↦
      let τ := (t - t₀) / w
      ((12 * τ - 6) / w ^ 2) * x₀ + ((6 * τ - 4) / w) * v₀ +
        ((-12 * τ + 6) / w ^ 2) * x₁ + ((6 * τ - 2) / w) * v₁ := by
  unfold cubicHermiteSecondDeriv; rfl

@[simp, grind =]
theorem cubicHermiteSecondDeriv_apply (t₀ w x₀ v₀ x₁ v₁ t : ℝ) :
    cubicHermiteSecondDeriv t₀ w x₀ v₀ x₁ v₁ t =
      ((12 * ((t - t₀) / w) - 6) / w ^ 2) * x₀ + ((6 * ((t - t₀) / w) - 4) / w) * v₀ +
        ((-12 * ((t - t₀) / w) + 6) / w ^ 2) * x₁ + ((6 * ((t - t₀) / w) - 2) / w) * v₁ := by
  unfold cubicHermiteSecondDeriv; rfl

theorem continuous_cubicHermiteSecondDeriv (t₀ w x₀ v₀ x₁ v₁ : ℝ) :
    Continuous (cubicHermiteSecondDeriv t₀ w x₀ v₀ x₁ v₁) := by
  rw [cubicHermiteSecondDeriv_def]; fun_prop

theorem hasDerivAt_cubicHermiteDeriv {t₀ w : ℝ} (hw : w ≠ 0) (x₀ v₀ x₁ v₁ t : ℝ) :
    HasDerivAt (cubicHermiteDeriv t₀ w x₀ v₀ x₁ v₁)
      (cubicHermiteSecondDeriv t₀ w x₀ v₀ x₁ v₁ t) t := by
  set τ := (t - t₀) / w
  have hτ : HasDerivAt (fun s : ℝ ↦ (s - t₀) / w) (1 / w) t :=
    ((hasDerivAt_id' t).sub_const t₀).div_const w
  have hτ2 : HasDerivAt (fun s : ℝ ↦ ((s - t₀) / w) ^ 2) (2 * τ * (1 / w)) t :=
    (hτ.pow 2).congr_deriv (by norm_num [τ])
  have hd00 : HasDerivAt (fun s : ℝ ↦ ((6 * ((s - t₀) / w) ^ 2 - 6 * ((s - t₀) / w)) / w) * x₀)
      (((12 * τ - 6) / w ^ 2) * x₀) t :=
    ((((hτ2.const_mul 6).sub (hτ.const_mul 6)).div_const w).mul_const x₀).congr_deriv
      (by field_simp [hw]; ring)
  have hd10 : HasDerivAt (fun s : ℝ ↦ (3 * ((s - t₀) / w) ^ 2 - 4 * ((s - t₀) / w) + 1) * v₀)
      (((6 * τ - 4) / w) * v₀) t :=
    ((((hτ2.const_mul 3).sub (hτ.const_mul 4)).add_const 1).mul_const v₀).congr_deriv
      (by field_simp [hw]; ring)
  have hd01 : HasDerivAt
      (fun s : ℝ ↦ ((-6 * ((s - t₀) / w) ^ 2 + 6 * ((s - t₀) / w)) / w) * x₁)
      (((-12 * τ + 6) / w ^ 2) * x₁) t :=
    ((((hτ2.const_mul (-6)).add (hτ.const_mul 6)).div_const w).mul_const x₁).congr_deriv
      (by field_simp [hw]; ring)
  have hd11 : HasDerivAt (fun s : ℝ ↦ (3 * ((s - t₀) / w) ^ 2 - 2 * ((s - t₀) / w)) * v₁)
      (((6 * τ - 2) / w) * v₁) t :=
    (((hτ2.const_mul 3).sub (hτ.const_mul 2)).mul_const v₁).congr_deriv
      (by field_simp [hw]; ring)
  rw [cubicHermiteDeriv_def, cubicHermiteSecondDeriv_apply]
  exact ((hd00.add hd10).add hd01).add hd11

private lemma abs_cubicHermiteDeriv_le {t₀ w : ℝ} (hw : 0 < w) (x₀ v₀ x₁ v₁ : ℝ)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + w)) :
    |cubicHermiteDeriv t₀ w x₀ v₀ x₁ v₁ t| ≤ (3 / 2) * (|x₁ - x₀| / w) + |v₀| + |v₁| := by
  set τ := (t - t₀) / w
  have hτ : τ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hw.le, (div_le_one hw).mpr (by linarith [ht.2])⟩
  have h00 : |6 * τ ^ 2 - 6 * τ| ≤ 3 / 2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (τ - 1 / 2)], by nlinarith [mul_nonneg hτ.1 (sub_nonneg.mpr hτ.2)]⟩
  have h10 : |3 * τ ^ 2 - 4 * τ + 1| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (3 * τ - 2)],
      by nlinarith [mul_nonneg hτ.1 (by linarith [hτ.2] : 0 ≤ 4 - 3 * τ)]⟩
  have h11 : |3 * τ ^ 2 - 2 * τ| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (3 * τ - 1)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (by linarith [hτ.1] : 0 ≤ 1 + 3 * τ)]⟩
  have hsplit : cubicHermiteDeriv t₀ w x₀ v₀ x₁ v₁ t =
      (6 * τ ^ 2 - 6 * τ) * ((x₀ - x₁) / w) + (3 * τ ^ 2 - 4 * τ + 1) * v₀ +
        (3 * τ ^ 2 - 2 * τ) * v₁ := by rw [cubicHermiteDeriv_apply]; ring
  rw [hsplit]
  have htri : |(6 * τ ^ 2 - 6 * τ) * ((x₀ - x₁) / w) + (3 * τ ^ 2 - 4 * τ + 1) * v₀ +
      (3 * τ ^ 2 - 2 * τ) * v₁| ≤
      |(6 * τ ^ 2 - 6 * τ) * ((x₀ - x₁) / w)| + |(3 * τ ^ 2 - 4 * τ + 1) * v₀| +
        |(3 * τ ^ 2 - 2 * τ) * v₁| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hw, abs_sub_comm x₀ x₁] at htri
  linarith [mul_le_mul_of_nonneg_right h00 (div_nonneg (abs_nonneg (x₁ - x₀)) hw.le),
    mul_le_mul_of_nonneg_right h10 (abs_nonneg v₀), mul_le_mul_of_nonneg_right h11 (abs_nonneg v₁)]

end VelocityAndHermiteDerivs

/-! ### 2. Piecewise `C¹` Boundary-Layer Trajectory and Driving Force -/

section SmoothedTrajectory

/-- Boundary-layer regularized optimal position `x_{1,ε}(t)`, patching `[0, ε]` and
`[t_f - ε, t_f]` to `optimalPos` by `C¹` cubic Hermite interpolants. -/
noncomputable def smoothedELPos (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ) : ℝ :=
  if t ≤ ε then
    NumericalAnalysis.cubicHermite 0 ε x₁₀ x₂₀
      (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t
  else if t < tf - ε then
    optimalPos h b x₁₀ x₁f tf t
  else
    NumericalAnalysis.cubicHermite (tf - ε) ε
      (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t

theorem smoothedELPos_def (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ) :
    smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε = fun t ↦
      if t ≤ ε then
        NumericalAnalysis.cubicHermite 0 ε x₁₀ x₂₀
          (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t
      else if t < tf - ε then
        optimalPos h b x₁₀ x₁f tf t
      else
        NumericalAnalysis.cubicHermite (tf - ε) ε (optimalPos h b x₁₀ x₁f tf (tf - ε))
          (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t := by unfold smoothedELPos; rfl

@[simp, grind =]
theorem smoothedELPos_apply (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ) :
    smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t =
      if t ≤ ε then
        NumericalAnalysis.cubicHermite 0 ε x₁₀ x₂₀
          (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t
      else if t < tf - ε then
        optimalPos h b x₁₀ x₁f tf t
      else
        NumericalAnalysis.cubicHermite (tf - ε) ε (optimalPos h b x₁₀ x₁f tf (tf - ε))
          (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t := by unfold smoothedELPos; rfl

/-- Boundary-layer regularized velocity `x_{2,ε}(t) = x_{1,ε}'(t)`. -/
noncomputable def smoothedELVel (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ) : ℝ :=
  if t ≤ ε then
    cubicHermiteDeriv 0 ε x₁₀ x₂₀
      (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t
  else if t < tf - ε then
    optimalVel h b x₁₀ x₁f tf t
  else
    cubicHermiteDeriv (tf - ε) ε
      (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t

theorem smoothedELVel_def (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ) :
    smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε = fun t ↦
      if t ≤ ε then
        cubicHermiteDeriv 0 ε x₁₀ x₂₀
          (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t
      else if t < tf - ε then
        optimalVel h b x₁₀ x₁f tf t
      else
        cubicHermiteDeriv (tf - ε) ε (optimalPos h b x₁₀ x₁f tf (tf - ε))
          (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t := by unfold smoothedELVel; rfl

@[simp, grind =]
theorem smoothedELVel_apply (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ) :
    smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t =
      if t ≤ ε then
        cubicHermiteDeriv 0 ε x₁₀ x₂₀
          (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t
      else if t < tf - ε then
        optimalVel h b x₁₀ x₁f tf t
      else
        cubicHermiteDeriv (tf - ε) ε (optimalPos h b x₁₀ x₁f tf (tf - ε))
          (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t := by unfold smoothedELVel; rfl

/-- Boundary-layer regularized acceleration `x_{1,ε}''(t)` on `ℝ \ {ε, t_f - ε}`. -/
noncomputable def smoothedELAccel (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ) : ℝ :=
  if t ≤ ε then
    cubicHermiteSecondDeriv 0 ε x₁₀ x₂₀
      (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t
  else if t < tf - ε then
    -(elConstC1 h b x₁₀ x₁f tf) ^ 2 * deriv h (optimalPos h b x₁₀ x₁f tf t) /
      (2 * h (optimalPos h b x₁₀ x₁f tf t) ^ 2)
  else
    cubicHermiteSecondDeriv (tf - ε) ε
      (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t

theorem smoothedELAccel_def (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ) :
    smoothedELAccel h b x₁₀ x₂₀ x₁f x₂f tf ε = fun t ↦
      if t ≤ ε then
        cubicHermiteSecondDeriv 0 ε x₁₀ x₂₀
          (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t
      else if t < tf - ε then
        -(elConstC1 h b x₁₀ x₁f tf) ^ 2 * deriv h (optimalPos h b x₁₀ x₁f tf t) /
          (2 * h (optimalPos h b x₁₀ x₁f tf t) ^ 2)
      else
        cubicHermiteSecondDeriv (tf - ε) ε (optimalPos h b x₁₀ x₁f tf (tf - ε))
          (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t := by unfold smoothedELAccel; rfl

@[simp, grind =]
theorem smoothedELAccel_apply (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ) :
    smoothedELAccel h b x₁₀ x₂₀ x₁f x₂f tf ε t =
      if t ≤ ε then
        cubicHermiteSecondDeriv 0 ε x₁₀ x₂₀
          (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t
      else if t < tf - ε then
        -(elConstC1 h b x₁₀ x₁f tf) ^ 2 * deriv h (optimalPos h b x₁₀ x₁f tf t) /
          (2 * h (optimalPos h b x₁₀ x₁f tf t) ^ 2)
      else
        cubicHermiteSecondDeriv (tf - ε) ε (optimalPos h b x₁₀ x₁f tf (tf - ε))
          (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t := by unfold smoothedELAccel; rfl

/-- Boundary-layer regularized phase-space trajectory `(x_{1,ε}(t), x_{2,ε}(t))`. -/
noncomputable def smoothedELTraj (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ODE.vec2 (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t) (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t)

theorem smoothedELTraj_def (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ) :
    smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε = fun t ↦
      ODE.vec2 (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t)
        (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t) := by unfold smoothedELTraj; rfl

@[simp, grind =]
theorem smoothedELTraj_apply (h : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ) :
    smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε t =
      ODE.vec2 (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t)
        (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t) := by unfold smoothedELTraj; rfl

/-- Boundary-layer regularized driving force
`F_ε(t) = x_{1,ε}'' + μ h(x_{1,ε}) x_{2,ε} + V'(x_{1,ε})`. -/
noncomputable def smoothedELForce (μ : ℝ) (h V : ℝ → ℝ)
    (b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ) : ℝ :=
  smoothedELAccel h b x₁₀ x₂₀ x₁f x₂f tf ε t +
    μ * h (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t) *
      smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t +
    deriv V (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t)

theorem smoothedELForce_def (μ : ℝ) (h V : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ) :
    smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε = fun t ↦
      smoothedELAccel h b x₁₀ x₂₀ x₁f x₂f tf ε t +
        μ * h (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t) *
          smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t +
        deriv V (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t) := by unfold smoothedELForce; rfl

@[simp, grind =]
theorem smoothedELForce_apply (μ : ℝ) (h V : ℝ → ℝ) (b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ) :
    smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t =
      smoothedELAccel h b x₁₀ x₂₀ x₁f x₂f tf ε t +
        μ * h (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t) *
          smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t +
        deriv V (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t) := by unfold smoothedELForce; rfl

theorem smoothedELTraj_zero {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ} (hε : 0 < ε) :
    smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε 0 = ODE.vec2 x₁₀ x₂₀ := by
  rw [smoothedELTraj_apply, smoothedELPos_apply, smoothedELVel_apply,
    ite_true hε.le, ite_true hε.le, NumericalAnalysis.cubicHermite_left, cubicHermiteDeriv_left]

theorem smoothedELTraj_tf {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ}
    (hε : 0 < ε) (hε_half : ε < tf / 2) :
    smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε tf = ODE.vec2 x₁f x₂f := by
  have h1 : ¬ (tf ≤ ε) := not_le.mpr (by linarith)
  have h2 : ¬ (tf < tf - ε) := not_lt.mpr (by linarith)
  rw [smoothedELTraj_apply, smoothedELPos_apply, smoothedELVel_apply,
    ite_false h1, ite_false h2, ite_false h1, ite_false h2]
  have hp := NumericalAnalysis.cubicHermite_right (t₀ := tf - ε) hε.ne'
    (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f
  have hv := cubicHermiteDeriv_right (t₀ := tf - ε) hε.ne'
    (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f
  rw [sub_add_cancel] at hp hv; rw [hp, hv]

private lemma smoothedELPos_eqOn_left {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ} :
    EqOn (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε) (NumericalAnalysis.cubicHermite 0 ε x₁₀ x₂₀
      (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε)) (Iic ε) :=
  fun _ (ht : _ ≤ ε) ↦ by rw [smoothedELPos_apply, ite_true ht]

private lemma smoothedELPos_eqOn_mid {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ} (hε : 0 < ε) :
    EqOn (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε) (optimalPos h b x₁₀ x₁f tf)
      (Ico ε (tf - ε)) := fun _ ht ↦ by
  rw [smoothedELPos_apply]
  rcases eq_or_lt_of_le ht.1 with h_eq | hgt
  · rw [ite_true (by linarith), ← h_eq]
    simpa only [zero_add] using NumericalAnalysis.cubicHermite_right (t₀ := (0 : ℝ)) hε.ne'
      x₁₀ x₂₀ (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε)
  · rw [ite_false hgt.not_ge, ite_true ht.2]

private lemma smoothedELPos_eqOn_right {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ}
    (hε_half : ε < tf / 2) :
    EqOn (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε) (NumericalAnalysis.cubicHermite (tf - ε) ε
      (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f)
      (Ici (tf - ε)) := fun _ (ht : tf - ε ≤ _) ↦ by
  rw [smoothedELPos_apply, ite_false (not_le.mpr (by linarith)), ite_false (not_lt_of_ge ht)]

private lemma smoothedELPos_eqOn_mid_Icc {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ}
    (hε : 0 < ε) (hε_half : ε < tf / 2) :
    EqOn (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε) (optimalPos h b x₁₀ x₁f tf)
      (Icc ε (tf - ε)) := fun _ ht ↦ by
  rcases eq_or_lt_of_le ht.2 with h_eq | hlt
  · rw [h_eq, smoothedELPos_eqOn_right hε_half le_rfl, NumericalAnalysis.cubicHermite_left]
  · exact smoothedELPos_eqOn_mid hε ⟨ht.1, hlt⟩

private lemma smoothedELVel_eqOn_left {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ} :
    EqOn (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε) (cubicHermiteDeriv 0 ε x₁₀ x₂₀
      (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε)) (Iic ε) :=
  fun _ (ht : _ ≤ ε) ↦ by rw [smoothedELVel_apply, ite_true ht]

private lemma smoothedELVel_eqOn_mid {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ} (hε : 0 < ε) :
    EqOn (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε) (optimalVel h b x₁₀ x₁f tf)
      (Icc ε (tf - ε)) := fun _ ht ↦ by
  rw [smoothedELVel_apply]
  rcases eq_or_lt_of_le ht.1 with h_eq | hgt
  · rw [ite_true (by linarith), ← h_eq]
    simpa only [zero_add] using cubicHermiteDeriv_right (t₀ := (0 : ℝ)) hε.ne' x₁₀ x₂₀
      (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε)
  · rw [ite_false hgt.not_ge]
    rcases eq_or_lt_of_le ht.2 with h_eq | hlt
    · rw [ite_false (by linarith), h_eq, cubicHermiteDeriv_left]
    · rw [ite_true hlt]

private lemma smoothedELVel_eqOn_right {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ}
    (hε_half : ε < tf / 2) :
    EqOn (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε) (cubicHermiteDeriv (tf - ε) ε
      (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f)
      (Ici (tf - ε)) := fun _ (ht : tf - ε ≤ _) ↦ by
  rw [smoothedELVel_apply, ite_false (not_le.mpr (by linarith)), ite_false (not_lt_of_ge ht)]

theorem smoothedELTraj_eq_optimalELTraj_of_mem {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ}
    (ht : t ∈ Ioo ε (tf - ε)) :
    smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε t = optimalELTraj h b x₁₀ x₁f tf t := by
  rw [smoothedELTraj_apply, smoothedELPos_apply, smoothedELVel_apply, ite_false ht.1.not_ge,
    ite_true ht.2, ite_false ht.1.not_ge, ite_true ht.2, optimalVel_eq_div, optimalELTraj_apply]

theorem smoothedELForce_eq_optimalELForce_of_mem {μ : ℝ} {h V : ℝ → ℝ}
    {b x₁₀ x₂₀ x₁f x₂f tf ε t : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b)))
    (htf : 0 < tf) (hε : 0 < ε) (ht : t ∈ Ioo ε (tf - ε)) :
    smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t =
      optimalELForce μ h V (elConstC1 h b x₁₀ x₁f tf) (optimalPos h b x₁₀ x₁f tf t) := by
  rw [smoothedELForce_apply, smoothedELAccel_apply, smoothedELPos_apply, smoothedELVel_apply,
    ite_false ht.1.not_ge, ite_true ht.2, ite_false ht.1.not_ge, ite_true ht.2,
    ite_false ht.1.not_ge, ite_true ht.2, optimalELForce_apply, optimalVel_eq_div]
  rcases hbranch with hstrict | ⟨rfl, _⟩
  · have hpos := h_optimalPos_pos hb hh heven hh_pos hstrict htf
      ⟨(hε.trans ht.1).le, (ht.2.trans (by linarith)).le⟩
    rw [show μ * h (optimalPos h b x₁₀ x₁f tf t) *
        (elConstC1 h b x₁₀ x₁f tf / Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t))) =
        μ * elConstC1 h b x₁₀ x₁f tf * Real.sqrt (h (optimalPos h b x₁₀ x₁f tf t)) from by
      field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]; ring]
  · simp only [elConstC1_self, zero_div, mul_zero, zero_mul]

/-- Global `C¹` differentiability `x_{1,ε}'(t) = x_{2,ε}(t)` of `smoothedELPos`. -/
theorem hasDerivAt_smoothedELPos {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b)))
    (htf : 0 < tf) (hε : 0 < ε) (hε_half : ε < tf / 2) (t : ℝ) :
    HasDerivAt (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε)
      (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t) t := by
  have hε_lt : ε < tf - ε := by linarith
  rcases lt_trichotomy t ε with ht_lt | ht_eq | ht_gt
  · have hd := (hasDerivAt_cubicHermite_scalar hε.ne' x₁₀ x₂₀
      (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht_lt) fun _ hs ↦
        smoothedELPos_eqOn_left (x₂f := x₂f) hs.le)
    rwa [smoothedELVel_eqOn_left ht_lt.le]
  · subst t
    have hdL : HasDerivWithinAt (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε)
        (optimalVel h b x₁₀ x₁f tf ε) (Iic ε) ε := by
      have hd := (hasDerivAt_cubicHermite_scalar (t₀ := (0 : ℝ)) hε.ne' x₁₀ x₂₀
        (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) ε).hasDerivWithinAt
        (s := Iic ε)
      refine (hd.congr (smoothedELPos_eqOn_left (x₂f := x₂f))
        (smoothedELPos_eqOn_left le_rfl)).congr_deriv ?_
      simpa only [zero_add] using cubicHermiteDeriv_right (t₀ := (0 : ℝ)) hε.ne' x₁₀ x₂₀
        (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε)
    have hdR : HasDerivWithinAt (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε)
        (optimalVel h b x₁₀ x₁f tf ε) (Ici ε) ε :=
      ((hasDerivAt_optimalPos_eq_optimalVel hb hh heven hh_pos hbranch htf
        ⟨hε.le, by linarith⟩).hasDerivWithinAt (s := Ici ε)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ico_mem_nhdsGE hε_lt) fun _ hs ↦
          smoothedELPos_eqOn_mid hε hs) (smoothedELPos_eqOn_mid hε ⟨le_rfl, hε_lt⟩)
    have hd := hasDerivWithinAt_univ.mp (Iic_union_Ici (a := ε) ▸ hdL.union hdR)
    rwa [smoothedELVel_eqOn_mid hε ⟨le_rfl, hε_lt.le⟩]
  · rcases lt_trichotomy t (tf - ε) with hmid | rfl | hr
    · have hd := (hasDerivAt_optimalPos_eq_optimalVel hb hh heven hh_pos hbranch htf
        ⟨(hε.trans ht_gt).le, (hmid.trans (by linarith)).le⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ht_gt, hmid⟩) fun _ hs ↦
          smoothedELPos_eqOn_mid (x₂₀ := x₂₀) (x₂f := x₂f) hε ⟨hs.1.le, hs.2⟩)
      rwa [smoothedELVel_eqOn_mid hε ⟨ht_gt.le, hmid.le⟩]
    · have hdL : HasDerivWithinAt (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε)
          (optimalVel h b x₁₀ x₁f tf (tf - ε)) (Iic (tf - ε)) (tf - ε) :=
        ((hasDerivAt_optimalPos_eq_optimalVel hb hh heven hh_pos hbranch htf
          ⟨hε_lt.le.trans' hε.le, by linarith⟩).hasDerivWithinAt
          (s := Iic (tf - ε))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioc_mem_nhdsLE hε_lt) fun _ hs ↦
            smoothedELPos_eqOn_mid_Icc hε hε_half ⟨hs.1.le, hs.2⟩)
          (smoothedELPos_eqOn_mid_Icc hε hε_half ⟨hε_lt.le, le_rfl⟩)
      have hdR : HasDerivWithinAt (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε)
          (optimalVel h b x₁₀ x₁f tf (tf - ε)) (Ici (tf - ε)) (tf - ε) := by
        have hd := (hasDerivAt_cubicHermite_scalar (t₀ := tf - ε) hε.ne'
          (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε))
          x₁f x₂f (tf - ε)).hasDerivWithinAt (s := Ici (tf - ε))
        exact (hd.congr (smoothedELPos_eqOn_right (x₂₀ := x₂₀) hε_half)
          (smoothedELPos_eqOn_right hε_half le_rfl)).congr_deriv
          (cubicHermiteDeriv_left _ _ _ _ _ _)
      have hd := hasDerivWithinAt_univ.mp (Iic_union_Ici (a := tf - ε) ▸ hdL.union hdR)
      rwa [smoothedELVel_eqOn_mid hε ⟨hε_lt.le, le_rfl⟩]
    · have hd := (hasDerivAt_cubicHermite_scalar hε.ne'
        (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε))
        x₁f x₂f t).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦
          smoothedELPos_eqOn_right (x₂₀ := x₂₀) hε_half hs.le)
      rwa [smoothedELVel_eqOn_right hε_half hr.le]

private lemma continuous_smoothedELPos {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) (hε : 0 < ε) (hε_half : ε < tf / 2) :
    Continuous (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_smoothedELPos hb hh heven hh_pos hbranch htf hε hε_half t).continuousAt

theorem continuous_smoothedELVel {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) (hε : 0 < ε) (hε_half : ε < tf / 2) :
    Continuous (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε) := by
  have hε_lt : ε < tf - ε := by linarith
  have hL : ContinuousOn (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε) (Iic ε) :=
    (continuous_cubicHermiteDeriv 0 ε x₁₀ x₂₀
      (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε)).continuousOn.congr
      fun _ ht ↦ smoothedELVel_eqOn_left ht
  have hM : ContinuousOn (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε) (Icc ε (tf - ε)) :=
    ((continuousOn_optimalVel hb hh heven hh_pos hbranch htf).mono
      (Icc_subset_Icc hε.le (by linarith))).congr fun _ ht ↦ smoothedELVel_eqOn_mid hε ht
  have hR : ContinuousOn (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε) (Ici (tf - ε)) :=
    (continuous_cubicHermiteDeriv (tf - ε) ε
      (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε))
      x₁f x₂f).continuousOn.congr fun _ ht ↦ smoothedELVel_eqOn_right hε_half ht
  have hLM : ContinuousOn (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε) (Iic (tf - ε)) := by
    have hunion : Iic ε ∪ Icc ε (tf - ε) = Iic (tf - ε) := by
      ext t; simp only [mem_union, mem_Iic, mem_Icc]
      exact ⟨fun h1 ↦ h1.elim (·.trans hε_lt.le) (·.2),
        fun ht ↦ (le_or_gt t ε).imp id fun hgt ↦ ⟨hgt.le, ht⟩⟩
    rw [← hunion]; exact hL.union_of_isClosed hM isClosed_Iic isClosed_Icc
  rw [← continuousOn_univ, ← Iic_union_Ici (a := tf - ε)]
  exact hLM.union_of_isClosed hR isClosed_Iic isClosed_Ici

theorem hasDerivAt_smoothedELVel {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ}
    (hb : 0 < b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b)))
    (htf : 0 < tf) (hε : 0 < ε) (hε_half : ε < tf / 2) {t : ℝ} (hne1 : t ≠ ε)
    (hne2 : t ≠ tf - ε) :
    HasDerivAt (smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε)
      (smoothedELAccel h b x₁₀ x₂₀ x₁f x₂f tf ε t) t := by
  have hε_lt : ε < tf - ε := by linarith
  rcases lt_or_gt_of_ne hne1 with ht_lt | ht_gt
  · have hd := (hasDerivAt_cubicHermiteDeriv hε.ne' x₁₀ x₂₀
      (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht_lt) fun _ hs ↦
        smoothedELVel_eqOn_left (x₂f := x₂f) hs.le)
    rwa [smoothedELAccel_apply, ite_true ht_lt.le]
  · rcases lt_or_gt_of_ne hne2 with ht_mid | ht_right
    · have hd := (hasDerivAt_optimalVel hb hh heven hh_pos hbranch htf
        ⟨(hε.trans ht_gt).le, (ht_mid.trans (by linarith)).le⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ht_gt, ht_mid⟩) fun _ hs ↦
          smoothedELVel_eqOn_mid (x₂₀ := x₂₀) (x₂f := x₂f) hε ⟨hs.1.le, hs.2.le⟩)
      rwa [smoothedELAccel_apply, ite_false ht_gt.not_ge, ite_true ht_mid]
    · have hd := (hasDerivAt_cubicHermiteDeriv hε.ne'
        (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε))
        x₁f x₂f t).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht_right) fun _ hs ↦
          smoothedELVel_eqOn_right (x₂₀ := x₂₀) hε_half hs.le)
      rwa [smoothedELAccel_apply, ite_false (by linarith : ¬ (t ≤ ε)), ite_false ht_right.not_gt]

private lemma intervalIntegrable_smoothedELForce {μ : ℝ} {h V : ℝ → ℝ}
    {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ}
    (hb : 0 < b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hV : ContDiff ℝ 1 V)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) (hε : 0 < ε) (hε_half : ε < tf / 2) :
    IntervalIntegrable (smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε) volume 0 tf := by
  have hε_lt : ε < tf - ε := by linarith
  have hx_cont := continuous_smoothedELPos (x₂₀ := x₂₀) (x₂f := x₂f)
    hb hh.continuous heven hh_pos hbranch htf hε hε_half
  have hv_cont := continuous_smoothedELVel (x₂₀ := x₂₀) (x₂f := x₂f)
    hb hh.continuous heven hh_pos hbranch htf hε hε_half
  have hrest_int : IntervalIntegrable (fun t ↦
      μ * h (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t) *
        smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t +
      deriv V (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t)) volume 0 tf :=
    (((continuous_const.mul (hh.continuous.comp hx_cont)).mul hv_cont).add
      (hV.continuous_deriv_one.comp hx_cont)).intervalIntegrable 0 tf
  have haL : IntervalIntegrable (smoothedELAccel h b x₁₀ x₂₀ x₁f x₂f tf ε) volume 0 ε := by
    refine ((continuous_cubicHermiteSecondDeriv 0 ε x₁₀ x₂₀ (optimalPos h b x₁₀ x₁f tf ε)
      (optimalVel h b x₁₀ x₁f tf ε)).intervalIntegrable 0 ε).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le hε.le] at ht; rw [smoothedELAccel_apply, ite_true ht.2]
  have haR : IntervalIntegrable (smoothedELAccel h b x₁₀ x₂₀ x₁f x₂f tf ε) volume (tf - ε) tf := by
    refine ((continuous_cubicHermiteSecondDeriv (tf - ε) ε
      (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε))
      x₁f x₂f).intervalIntegrable (tf - ε) tf).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le (by linarith)] at ht
    rw [smoothedELAccel_apply, ite_false (by linarith [ht.1]), ite_false (by linarith [ht.1])]
  have haM : IntervalIntegrable (smoothedELAccel h b x₁₀ x₂₀ x₁f x₂f tf ε) volume ε (tf - ε) := by
    let g : ℝ → ℝ := fun t ↦ -(elConstC1 h b x₁₀ x₁f tf) ^ 2 *
      deriv h (optimalPos h b x₁₀ x₁f tf t) / (2 * h (optimalPos h b x₁₀ x₁f tf t) ^ 2)
    have hg_cont : ContinuousOn g (uIcc ε (tf - ε)) := by
      rw [uIcc_of_le hε_lt.le]
      have hx_el' := (continuousOn_optimalPos hb hh.continuous hh_pos
        (branch_le_of_branch_or_eq hbranch) htf).mono
        (Icc_subset_Icc hε.le (by linarith : tf - ε ≤ tf))
      dsimp only [g]
      rcases hbranch with hstrict | ⟨rfl, _⟩
      · exact (continuousOn_const.mul (hh.continuous_deriv_one.comp_continuousOn hx_el')).div
          (continuousOn_const.mul ((hh.continuous.comp_continuousOn hx_el').pow 2))
          fun t ht ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2
            (h_optimalPos_pos hb hh.continuous heven hh_pos hstrict htf
              ⟨hε.le.trans ht.1, ht.2.trans (by linarith)⟩).ne')
      · rw [show (fun t ↦ -(elConstC1 h b x₁₀ x₁₀ tf) ^ 2 *
            deriv h (optimalPos h b x₁₀ x₁₀ tf t) /
            (2 * h (optimalPos h b x₁₀ x₁₀ tf t) ^ 2)) = fun _ ↦ 0 from funext fun _ ↦ by
          simp only [elConstC1_self, zero_pow two_ne_zero, neg_zero, zero_mul, zero_div]]
        exact continuousOn_const
    refine (hg_cont.intervalIntegrable (μ := volume)).congr_ae ?_
    have hne : ∀ᵐ t ∂volume.restrict (uIoc ε (tf - ε)), t ≠ tf - ε :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
    filter_upwards [hne, ae_restrict_mem measurableSet_uIoc] with t ht_ne ht_mem
    rw [uIoc_of_le hε_lt.le] at ht_mem
    rw [smoothedELAccel_apply, ite_false ht_mem.1.not_ge, ite_true (lt_of_le_of_ne ht_mem.2 ht_ne)]
  rw [show smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε = fun t ↦
      smoothedELAccel h b x₁₀ x₂₀ x₁f x₂f tf ε t +
        (μ * h (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t) *
          smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t +
        deriv V (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t)) from
    funext fun t ↦ by rw [smoothedELForce_apply]; ring]
  exact ((haL.trans haM).trans haR).add hrest_int

/-- Piecewise-`C¹` admissibility of `(smoothedELTraj, smoothedELForce)` on `[0, t_f]`. -/
theorem isDrivenLienardTraj_smoothedELTraj {μ : ℝ} {h V : ℝ → ℝ}
    {b x₁₀ x₂₀ x₁f x₂f tf ε : ℝ}
    (hb : 0 < b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hV : ContDiff ℝ 1 V)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) (hε : 0 < ε) (hε_half : ε < tf / 2) :
    IsDrivenLienardTraj μ h V (smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε) tf
      (smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε) := by
  have hx_cont := continuous_smoothedELPos (x₂₀ := x₂₀) (x₂f := x₂f)
    hb hh.continuous heven hh_pos hbranch htf hε hε_half
  have hv_cont := continuous_smoothedELVel (x₂₀ := x₂₀) (x₂f := x₂f)
    hb hh.continuous heven hh_pos hbranch htf hε hε_half
  have htraj_cont : ContinuousOn (smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε) (Icc 0 tf) := by
    rw [ODE.continuousOn_iff_coord]
    exact ⟨hx_cont.continuousOn.congr (fun t _ ↦ by simp),
      hv_cont.continuousOn.congr (fun t _ ↦ by simp)⟩
  have hF_int := intervalIntegrable_smoothedELForce (μ := μ) (x₂₀ := x₂₀) (x₂f := x₂f)
    hb hh heven hh_pos hV hbranch htf hε hε_half
  have hFv_int : IntervalIntegrable (fun t ↦
      smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t *
        smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε t 1) volume 0 tf := by
    rw [show (fun t ↦ smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t *
        smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε t 1) =
        fun t ↦ smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t *
          smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t from
      funext fun t ↦ by rw [smoothedELTraj_apply, ODE.vec2_one, mul_comm]]
    exact hF_int.continuousOn_mul hv_cont.continuousOn
  have hnc_int : IntervalIntegrable (fun t ↦
      h (smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε t 0) *
        smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε t 1 ^ 2) volume 0 tf :=
    (((hh.continuous.comp hx_cont).mul (hv_cont.pow 2)).intervalIntegrable 0 tf).congr_ae
      (ae_of_all _ fun t ↦ by simp)
  rw [isDrivenLienardTraj_iff]
  refine ⟨htf.le, htraj_cont, hFv_int, hnc_int, {ε, tf - ε}, fun t ht ↦ ?_⟩
  have hne1 : t ≠ ε := fun h_eq ↦ ht.2 (by simp [h_eq])
  have hne2 : t ≠ tf - ε := fun h_eq ↦ ht.2 (by simp [h_eq])
  rw [← ODE.vec2_eta (ODE.drivenLienardField μ h V _), ODE.hasDerivAt_iff_coord]
  refine ⟨by simpa only [smoothedELTraj_apply, ODE.vec2_zero, ODE.vec2_one,
      ODE.drivenLienardField_zero_coord] using
      hasDerivAt_smoothedELPos hb hh.continuous heven hh_pos hbranch htf hε hε_half t,
    (hasDerivAt_smoothedELVel hb hh heven hh_pos hbranch htf hε hε_half hne1 hne2).congr_deriv ?_⟩
  simp only [ODE.drivenLienardField_one_coord, smoothedELTraj_apply, ODE.vec2_zero, ODE.vec2_one,
    smoothedELForce_apply]; ring

end SmoothedTrajectory

/-! ### 3. Uniform Convergence, Domain Preservation, and Non-Conservative Work Limit -/

section UniformAndWorkConvergence

private lemma exists_optimalPos_lipschitz_bound {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Icc 0 tf, |optimalVel h b x₁₀ x₁f tf t| ≤ M) ∧
      (∀ s ∈ Icc 0 tf, ∀ t ∈ Icc 0 tf,
        |optimalPos h b x₁₀ x₁f tf s - optimalPos h b x₁₀ x₁f tf t| ≤ M * |s - t|) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_optimalVel hb hh heven hh_pos hbranch htf)
  refine ⟨max C 0, le_max_right _ _,
    fun t ht ↦ by simpa only [Real.norm_eq_abs] using (hC t ht).trans (le_max_left C 0),
    fun s hs t ht ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ (hasDerivAt_optimalPos_eq_optimalVel hb hh heven hh_pos hbranch htf
      hu).hasDerivWithinAt)
    (fun u hu ↦ by simpa only [Real.norm_eq_abs] using (hC u hu).trans (le_max_left C 0))
    (convex_Icc 0 tf) ht hs

private lemma cubicHermite_left_sub_le {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f tf ε t M : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b)) (htf : 0 < tf)
    (hvel_bd : ∀ s ∈ Icc 0 tf, |optimalVel h b x₁₀ x₁f tf s| ≤ M)
    (hpos_lip : ∀ s ∈ Icc 0 tf, ∀ r ∈ Icc 0 tf,
      |optimalPos h b x₁₀ x₁f tf s - optimalPos h b x₁₀ x₁f tf r| ≤ M * |s - r|)
    (hε : 0 < ε) (hε_half : ε < tf / 2) (ht : t ∈ Icc 0 ε) :
    |NumericalAnalysis.cubicHermite 0 ε x₁₀ x₂₀
        (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t - x₁₀| ≤
      (M + max |x₂₀| M / 4) * ε := by
  have hε_mem : ε ∈ Icc 0 tf := ⟨hε.le, by linarith⟩
  have hstab := NumericalAnalysis.norm_cubicHermite_sub_le_max hε x₁₀ x₂₀
    (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) x₁₀ 0 x₁₀ 0
    ⟨ht.1, by linarith [ht.2]⟩
  rw [NumericalAnalysis.cubicHermite_const, sub_self, norm_zero, sub_zero, sub_zero,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    max_eq_right (abs_nonneg _)] at hstab
  have hdiff : |optimalPos h b x₁₀ x₁f tf ε - x₁₀| ≤ M * ε := by
    simpa only [optimalPos_zero hb hh hh_pos hbranch htf, sub_zero, abs_of_pos hε] using
      hpos_lip ε hε_mem 0 ⟨le_rfl, htf.le⟩
  have hvm : max |x₂₀| |optimalVel h b x₁₀ x₁f tf ε| ≤ max |x₂₀| M :=
    max_le_max_left _ (hvel_bd ε hε_mem)
  nlinarith [div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 4)]

private lemma cubicHermite_right_sub_le {h : ℝ → ℝ} {b x₁₀ x₁f x₂f tf ε t M : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b)) (htf : 0 < tf)
    (hvel_bd : ∀ s ∈ Icc 0 tf, |optimalVel h b x₁₀ x₁f tf s| ≤ M)
    (hpos_lip : ∀ s ∈ Icc 0 tf, ∀ r ∈ Icc 0 tf,
      |optimalPos h b x₁₀ x₁f tf s - optimalPos h b x₁₀ x₁f tf r| ≤ M * |s - r|)
    (hε : 0 < ε) (hε_half : ε < tf / 2) (ht : t ∈ Icc (tf - ε) tf) :
    |NumericalAnalysis.cubicHermite (tf - ε) ε
        (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t -
        x₁f| ≤ (M + max M |x₂f| / 4) * ε := by
  have hte_mem : tf - ε ∈ Icc 0 tf := ⟨by linarith, by linarith⟩
  have hstab := NumericalAnalysis.norm_cubicHermite_sub_le_max hε
    (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f
    x₁f 0 x₁f 0 ⟨ht.1, by linarith [ht.2]⟩
  rw [NumericalAnalysis.cubicHermite_const, sub_self, norm_zero, sub_zero, sub_zero,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    max_eq_left (abs_nonneg _)] at hstab
  have hdiff : |optimalPos h b x₁₀ x₁f tf (tf - ε) - x₁f| ≤ M * ε := by
    have heq : |(tf - ε) - tf| = ε := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]
    simpa only [optimalPos_tf hb hh hh_pos hbranch htf, heq] using
      hpos_lip (tf - ε) hte_mem tf ⟨htf.le, le_rfl⟩
  have hvm : max |optimalVel h b x₁₀ x₁f tf (tf - ε)| |x₂f| ≤ max M |x₂f| :=
    max_le_max_right _ (hvel_bd (tf - ε) hte_mem)
  nlinarith [div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 4)]

private lemma smoothedELPos_sub_optimalPos_le {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf ε t M : ℝ}
    (hb : 0 < b) (hh : Continuous h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b ≤ x₁₀ ∧ b ≤ x₁f) ∨ (x₁₀ ≤ -b ∧ x₁f ≤ -b)) (htf : 0 < tf)
    (hM : 0 ≤ M) (hvel_bd : ∀ s ∈ Icc 0 tf, |optimalVel h b x₁₀ x₁f tf s| ≤ M)
    (hpos_lip : ∀ s ∈ Icc 0 tf, ∀ r ∈ Icc 0 tf,
      |optimalPos h b x₁₀ x₁f tf s - optimalPos h b x₁₀ x₁f tf r| ≤ M * |s - r|)
    (hε : 0 < ε) (hε_half : ε < tf / 2) (ht : t ∈ Icc 0 tf) :
    |smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t - optimalPos h b x₁₀ x₁f tf t| ≤
      (2 * M + max |x₂₀| (max |x₂f| M) / 4) * ε := by
  have hx0 := optimalPos_zero hb hh hh_pos hbranch htf
  have hxf := optimalPos_tf hb hh hh_pos hbranch htf
  rcases le_or_gt t ε with ht_L | ht_gtL
  · rw [smoothedELPos_apply, ite_true ht_L]
    have h1 := cubicHermite_left_sub_le (x₂₀ := x₂₀)
      hb hh hh_pos hbranch htf hvel_bd hpos_lip hε hε_half ⟨ht.1, ht_L⟩
    have h2 : |x₁₀ - optimalPos h b x₁₀ x₁f tf t| ≤ M * ε := by
      have hlip := hpos_lip 0 ⟨le_rfl, htf.le⟩ t ht
      rw [hx0, zero_sub, abs_neg, abs_of_nonneg ht.1] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left ht_L hM)
    have hmax : max |x₂₀| M ≤ max |x₂₀| (max |x₂f| M) := max_le_max_left _ (le_max_right _ _)
    exact (abs_sub_le _ x₁₀ _).trans ((add_le_add h1 h2).trans (by nlinarith))
  · rcases lt_or_ge t (tf - ε) with ht_M | ht_R
    · rw [smoothedELPos_apply, ite_false ht_gtL.not_ge, ite_true ht_M, sub_self, abs_zero]
      have := (abs_nonneg x₂₀).trans (le_max_left _ (max |x₂f| M)); positivity
    · rw [smoothedELPos_apply, ite_false ht_gtL.not_ge, ite_false (not_lt_of_ge ht_R)]
      have h1 := cubicHermite_right_sub_le (x₂f := x₂f)
        hb hh hh_pos hbranch htf hvel_bd hpos_lip hε hε_half ⟨ht_R, ht.2⟩
      have h2 : |x₁f - optimalPos h b x₁₀ x₁f tf t| ≤ M * ε := by
        have hlip := hpos_lip tf ⟨htf.le, le_rfl⟩ t ht
        rw [hxf, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
      have hmax : max M |x₂f| ≤ max |x₂₀| (max |x₂f| M) := by
        rw [max_comm M |x₂f|]; exact le_max_right _ _
      exact (abs_sub_le _ x₁f _).trans ((add_le_add h1 h2).trans (by nlinarith))

/-- Uniform convergence `smoothedELPos ε → optimalPos` on `[0, t_f]` as `ε → 0⁺`. -/
theorem tendstoUniformlyOn_smoothedELPos {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) :
    TendstoUniformlyOn (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf)
      (optimalPos h b x₁₀ x₁f tf) (𝓝[>] 0) (Icc 0 tf) := by
  obtain ⟨M, hM, hvel_bd, hpos_lip⟩ :=
    exists_optimalPos_lipschitz_bound hb hh heven hh_pos hbranch htf
  have hbr_le := branch_le_of_branch_or_eq hbranch
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let K : ℝ := 2 * M + max |x₂₀| (max |x₂f| M) / 4 + 1
  have hK : 0 < K := by
    have := (abs_nonneg x₂₀).trans (le_max_left _ (max |x₂f| M)); positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos htf) (div_pos hδ hK))] with ε hε t ht
  rw [dist_comm, Real.dist_eq]
  have hbd := smoothedELPos_sub_optimalPos_le (x₂₀ := x₂₀) (x₂f := x₂f) hb hh hh_pos hbr_le htf
    hM hvel_bd hpos_lip hε.1 (hε.2.trans_le (min_le_left _ _)) ht
  have hKε : (2 * M + max |x₂₀| (max |x₂f| M) / 4) * ε ≤ K * ε :=
    mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hε.1.le
  calc |smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t - optimalPos h b x₁₀ x₁f tf t|
      ≤ K * ε := hbd.trans hKε
    _ < K * (δ / K) := mul_lt_mul_of_pos_left (hε.2.trans_le (min_le_right _ _)) hK
    _ = δ := mul_div_cancel₀ δ hK.ne'

/-- Strict dissipative domain preservation `b < |x_{1,ε}(t)|` on `[0, t_f]` for small `ε > 0`. -/
theorem smoothedELPos_strict_abs_gt {h : ℝ → ℝ} {b x₁₀ x₂₀ x₁f x₂f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) (htf : 0 < tf) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ t ∈ Icc 0 tf, b < |smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t| := by
  have hbr_le := branch_le_of_branch_or_eq (Or.inl hbranch)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr htf.le⟩
    (continuousOn_optimalPos hb hh hh_pos hbr_le htf).abs
  let δ : ℝ := |optimalPos h b x₁₀ x₁f tf t₀| - b
  have hδ : 0 < δ := sub_pos.mpr (optimalPos_abs_gt_of_strict hb hh hh_pos hbranch htf ht₀)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_smoothedELPos
    (x₂₀ := x₂₀) (x₂f := x₂f) hb hh heven hh_pos (Or.inl hbranch) htf) δ hδ] with ε hε t ht
  have hdist : |optimalPos h b x₁₀ x₁f tf t - smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t| < δ := by
    simpa only [Real.dist_eq] using hε t ht
  dsimp only [δ] at hdist
  have hmin_t : |optimalPos h b x₁₀ x₁f tf t₀| ≤ |optimalPos h b x₁₀ x₁f tf t| := hmin ht
  have habs := abs_sub_abs_le_abs_sub
    (optimalPos h b x₁₀ x₁f tf t) (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t)
  linarith [habs, hmin_t]

private lemma tendsto_integral_width_zero_of_bound {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {B r : ℝ}
    (hr : 0 < r)
    (hab : ∀ ε ∈ Ioo 0 r, a ε ≤ b ε ∧ b ε - a ε = ε ∧ ∀ t ∈ Icc (a ε) (b ε), |f ε t| ≤ B) :
    Tendsto (fun ε ↦ ∫ t in (a ε)..(b ε), f ε t) (𝓝[>] 0) (𝓝 0) := by
  have hBε : Tendsto (fun ε : ℝ ↦ B * ε) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ B * ε) (𝓝[>] 0) (𝓝 (B * 0)) :=
      (continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    rwa [mul_zero] at h0
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hBε)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  obtain ⟨hle, hsub, hbd⟩ := hab ε hε
  simpa only [hsub, abs_of_pos hε.1] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := a ε) (b := b ε) (f := f ε)
      (C := B) fun t ht ↦ by
      rw [uIoc_of_le hle] at ht; simpa only [Real.norm_eq_abs] using hbd t ⟨ht.1.le, ht.2⟩

/-- Convergence of non-conservative work `W_nc(smoothedELTraj ε) → μ C₁² t_f` as `ε → 0⁺`. -/
theorem tendsto_nonConservativeWork_smoothedELTraj {μ : ℝ} {h : ℝ → ℝ}
    {b x₁₀ x₂₀ x₁f x₂f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) :
    Tendsto (fun ε ↦ nonConservativeWork μ h tf (smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε))
      (𝓝[>] 0) (𝓝 (μ * elConstC1 h b x₁₀ x₁f tf ^ 2 * tf)) := by
  obtain ⟨M, hM, hvel_bd, hpos_lip⟩ :=
    exists_optimalPos_lipschitz_bound hb hh heven hh_pos hbranch htf
  have hbr_le := branch_le_of_branch_or_eq hbranch
  have hx0 := optimalPos_zero hb hh hh_pos hbr_le htf
  have hxf := optimalPos_tf hb hh hh_pos hbr_le htf
  let K : ℝ := 2 * M + max |x₂₀| (max |x₂f| M) / 4
  have hK : 0 ≤ K := by
    have := (abs_nonneg x₂₀).trans (le_max_left _ (max |x₂f| M)); positivity
  let R_x : ℝ := |x₁₀| + M * tf + K * (tf / 2)
  obtain ⟨C_h, hC_h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuousOn (s := Icc (-R_x) R_x))
  let M_h : ℝ := max C_h 0
  have hM_h : 0 ≤ M_h := le_max_right _ _
  let M_v : ℝ := (5 / 2) * M + max |x₂₀| |x₂f|
  have hM_v : 0 ≤ M_v := by positivity
  let B : ℝ := M_h * M_v ^ 2
  let φ : ℝ → ℝ → ℝ := fun ε t ↦
    h (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t) * smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t ^ 2
  have hbd_h : ∀ ε ∈ Ioo 0 (tf / 2), ∀ t ∈ Icc 0 tf,
      |h (smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t)| ≤ M_h := fun ε hε t ht ↦ by
    have hdiff := smoothedELPos_sub_optimalPos_le (x₂₀ := x₂₀) (x₂f := x₂f)
      hb hh hh_pos hbr_le htf hM hvel_bd hpos_lip hε.1 hε.2 ht
    have hlip := hpos_lip t ht 0 ⟨le_rfl, htf.le⟩
    rw [hx0, sub_zero, abs_of_nonneg ht.1] at hlip
    have hmem : smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t ∈ Icc (-R_x) R_x := abs_le.mp (by
      have := abs_le_abs_sub_add (a := smoothedELPos h b x₁₀ x₂₀ x₁f x₂f tf ε t)
        (optimalPos h b x₁₀ x₁f tf t)
      have := abs_le_abs_sub_add (a := optimalPos h b x₁₀ x₁f tf t) x₁₀
      have := mul_le_mul_of_nonneg_left ht.2 hM
      have := mul_le_mul_of_nonneg_left hε.2.le hK
      dsimp only [K, R_x] at *; linarith)
    simpa only [Real.norm_eq_abs] using (hC_h _ hmem).trans (le_max_left C_h 0)
  have hbd_L : Tendsto (fun ε ↦ ∫ t in (0 : ℝ)..ε, φ ε t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_width_zero_of_bound (half_pos htf)
      fun ε hε ↦ ⟨hε.1.le, sub_zero ε, fun t ht ↦ by
      have hε_mem : ε ∈ Icc 0 tf := ⟨hε.1.le, by linarith [hε.2]⟩
      have hv_le : |smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t| ≤ M_v := by
        rw [smoothedELVel_eqOn_left ht.2]
        have hcd := abs_cubicHermiteDeriv_le (t₀ := (0 : ℝ)) hε.1 x₁₀ x₂₀
          (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) (by simpa using ht)
        have hdiff : |optimalPos h b x₁₀ x₁f tf ε - x₁₀| / ε ≤ M := by
          rw [div_le_iff₀ hε.1]
          simpa only [hx0, sub_zero, abs_of_pos hε.1] using hpos_lip ε hε_mem 0 ⟨le_rfl, htf.le⟩
        have := hvel_bd ε hε_mem; have : |x₂₀| ≤ max |x₂₀| |x₂f| := le_max_left _ _
        dsimp only [M_v]; linarith
      dsimp only [φ, B]; rw [abs_mul, abs_pow, sq_abs]
      exact mul_le_mul (hbd_h ε hε t ⟨ht.1, ht.2.trans (by linarith [hε.2])⟩)
        (sq_le_sq.mpr (hv_le.trans_eq (abs_of_nonneg hM_v).symm)) (sq_nonneg _) hM_h⟩
  have hbd_R : Tendsto (fun ε ↦ ∫ t in (tf - ε)..tf, φ ε t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_width_zero_of_bound (half_pos htf)
      fun ε hε ↦ ⟨by linarith [hε.1], sub_sub_cancel tf ε, fun t ht ↦ by
      have hte_mem : tf - ε ∈ Icc 0 tf := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hv_le : |smoothedELVel h b x₁₀ x₂₀ x₁f x₂f tf ε t| ≤ M_v := by
        rw [smoothedELVel_eqOn_right hε.2 ht.1]
        have hcd := abs_cubicHermiteDeriv_le (t₀ := tf - ε) hε.1
          (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f
          (by simpa only [sub_add_cancel] using ht)
        have hdiff : |x₁f - optimalPos h b x₁₀ x₁f tf (tf - ε)| / ε ≤ M := by
          rw [div_le_iff₀ hε.1, abs_sub_comm]
          simpa only [hxf, sub_sub_cancel_left, abs_neg, abs_of_pos hε.1] using
            hpos_lip (tf - ε) hte_mem tf ⟨htf.le, le_rfl⟩
        have := hvel_bd (tf - ε) hte_mem; have : |x₂f| ≤ max |x₂₀| |x₂f| := le_max_right _ _
        dsimp only [M_v]; linarith
      dsimp only [φ, B]; rw [abs_mul, abs_pow, sq_abs]
      exact mul_le_mul (hbd_h ε hε t ⟨(by linarith [hε.2] : 0 ≤ tf - ε).trans ht.1, ht.2⟩)
        (sq_le_sq.mpr (hv_le.trans_eq (abs_of_nonneg hM_v).symm)) (sq_nonneg _) hM_h⟩
  have hev_eq : ∀ ε ∈ Ioo 0 (tf / 2),
      nonConservativeWork μ h tf (smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε) =
        μ * ((∫ t in (0 : ℝ)..ε, φ ε t) + elConstC1 h b x₁₀ x₁f tf ^ 2 * (tf - 2 * ε) +
          (∫ t in (tf - ε)..tf, φ ε t)) := fun ε hε ↦ by
    have hε_lt : ε < tf - ε := by linarith [hε.2]
    have hφ_cont : Continuous (φ ε) :=
      (hh.comp (continuous_smoothedELPos (x₂₀ := x₂₀) (x₂f := x₂f)
        hb hh heven hh_pos hbranch htf hε.1 hε.2)).mul
        ((continuous_smoothedELVel hb hh heven hh_pos hbranch htf hε.1 hε.2).pow 2)
    have hsplit : ∫ t in (0 : ℝ)..tf, φ ε t = (∫ t in (0 : ℝ)..ε, φ ε t) +
        (∫ t in ε..(tf - ε), φ ε t) + ∫ t in (tf - ε)..tf, φ ε t := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hφ_cont.intervalIntegrable 0 ε) (hφ_cont.intervalIntegrable ε (tf - ε)),
        intervalIntegral.integral_add_adjacent_intervals
          (hφ_cont.intervalIntegrable 0 (tf - ε)) (hφ_cont.intervalIntegrable (tf - ε) tf)]
    have hmid : ∫ t in ε..(tf - ε), φ ε t = elConstC1 h b x₁₀ x₁f tf ^ 2 * (tf - 2 * ε) := by
      have hEqOn : EqOn (φ ε) (fun _ ↦ elConstC1 h b x₁₀ x₁f tf ^ 2) (uIcc ε (tf - ε)) := by
        intro t ht
        rw [uIcc_of_le hε_lt.le] at ht; dsimp only [φ]
        rw [smoothedELPos_eqOn_mid_Icc (x₂₀ := x₂₀) (x₂f := x₂f) hε.1 hε.2 ht,
          smoothedELVel_eqOn_mid (x₂₀ := x₂₀) (x₂f := x₂f) hε.1 ht]
        rcases hbranch with hstrict | ⟨rfl, _⟩
        · have hpos := h_optimalPos_pos hb hh heven hh_pos hstrict htf
            ⟨hε.1.le.trans ht.1, ht.2.trans (sub_le_self tf hε.1.le)⟩
          rw [optimalVel_eq_div, div_pow, Real.sq_sqrt hpos.le, mul_div_cancel₀ _ hpos.ne']
        · rw [optimalVel_self, elConstC1_self, zero_pow two_ne_zero, mul_zero]
      rw [intervalIntegral.integral_congr hEqOn, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [nonConservativeWork_apply, show (fun t ↦ h (smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε t 0) *
        smoothedELTraj h b x₁₀ x₂₀ x₁f x₂f tf ε t 1 ^ 2) = φ ε from
      funext fun t ↦ by simp only [φ, smoothedELTraj_apply, ODE.vec2_zero, ODE.vec2_one]]
    rw [hsplit, hmid]
  have htM : Tendsto (fun ε ↦ elConstC1 h b x₁₀ x₁f tf ^ 2 * (tf - 2 * ε)) (𝓝[>] 0)
      (𝓝 (elConstC1 h b x₁₀ x₁f tf ^ 2 * tf)) := by
    have hcont : Continuous (fun ε : ℝ ↦ elConstC1 h b x₁₀ x₁f tf ^ 2 * (tf - 2 * ε)) := by fun_prop
    simpa only [mul_zero, sub_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [zero_add, add_zero, mul_assoc] using (((hbd_L.add htM).add hbd_R).const_mul μ).congr'
    (by filter_upwards [Ioo_mem_nhdsGT (half_pos htf)] with ε hε; exact (hev_eq ε hε).symm)

end UniformAndWorkConvergence

/-! ### 4. Boundary-Layer Delta-Peak Impulse Convergence -/

section DeltaPeakImpulseConvergence

private lemma uIcc_sub_zero_tf {a b tf : ℝ} (htf : 0 ≤ tf)
    (ha : a ∈ Icc 0 tf) (hb : b ∈ Icc 0 tf) : uIcc a b ⊆ uIcc 0 tf :=
  uIcc_subset_uIcc (by rwa [uIcc_of_le htf]) (by rwa [uIcc_of_le htf])

private lemma integral_cubicHermite_force_eq {μ : ℝ} {h V : ℝ → ℝ}
    (hh : Continuous h) (hV : ContDiff ℝ 1 V)
    {t₀ ε : ℝ} (hε : 0 < ε) (x₀ v₀ x₁ v₁ : ℝ) :
    ∫ t in t₀..(t₀ + ε), (cubicHermiteSecondDeriv t₀ ε x₀ v₀ x₁ v₁ t +
      μ * h (NumericalAnalysis.cubicHermite t₀ ε x₀ v₀ x₁ v₁ t) *
        cubicHermiteDeriv t₀ ε x₀ v₀ x₁ v₁ t +
      deriv V (NumericalAnalysis.cubicHermite t₀ ε x₀ v₀ x₁ v₁ t)) =
      (v₁ - v₀) + (μ * ODE.lienardDampingPrim h x₁ - μ * ODE.lienardDampingPrim h x₀) +
        ∫ t in t₀..(t₀ + ε),
          deriv V (NumericalAnalysis.cubicHermite t₀ ε x₀ v₀ x₁ v₁ t) := by
  let H := NumericalAnalysis.cubicHermite t₀ ε x₀ v₀ x₁ v₁
  let H' := cubicHermiteDeriv t₀ ε x₀ v₀ x₁ v₁
  let H'' := cubicHermiteSecondDeriv t₀ ε x₀ v₀ x₁ v₁
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_cubicHermite_scalar hε.ne' x₀ v₀ x₁ v₁ t).continuousAt
  have hi1 : IntervalIntegrable H'' volume t₀ (t₀ + ε) :=
    (continuous_cubicHermiteSecondDeriv _ _ _ _ _ _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ μ * h (H t) * H' t) volume t₀ (t₀ + ε) :=
    ((continuous_const.mul (hh.comp hH_cont)).mul
      (continuous_cubicHermiteDeriv _ _ _ _ _ _)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun t ↦ deriv V (H t)) volume t₀ (t₀ + ε) :=
    (hV.continuous_deriv_one.comp hH_cont).intervalIntegrable _ _
  have hint1 : ∫ t in t₀..(t₀ + ε), H'' t = v₁ - v₀ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_cubicHermiteDeriv hε.ne' x₀ v₀ x₁ v₁ t) hi1,
      cubicHermiteDeriv_right hε.ne', cubicHermiteDeriv_left]
  have hint2 : ∫ t in t₀..(t₀ + ε), μ * h (H t) * H' t =
      μ * ODE.lienardDampingPrim h x₁ - μ * ODE.lienardDampingPrim h x₀ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun t ↦ μ * h (H t) * H' t)
      (fun t _ ↦ (((ODE.hasDerivAt_lienardDampingPrim hh (H t)).comp t
        (hasDerivAt_cubicHermite_scalar hε.ne' x₀ v₀ x₁ v₁ t)).const_mul μ).congr_deriv
        (by ring)) hi2
    dsimp only [Function.comp_def, H] at hftc
    rw [hftc, NumericalAnalysis.cubicHermite_right hε.ne' x₀ v₀ x₁ v₁,
      NumericalAnalysis.cubicHermite_left t₀ ε x₀ v₀ x₁ v₁]
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    hint1, hint2]

/-- Left boundary-layer force integral converges to the initial velocity jump
`v_EL(0) - x₂₀` (`\eqref{F-opt-func-t-EL-with-deltas}`). -/
theorem tendsto_impulse_left_smoothedELForce {μ : ℝ} {h V : ℝ → ℝ}
    {b x₁₀ x₂₀ x₁f x₂f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hV : ContDiff ℝ 1 V)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) :
    Tendsto (fun ε ↦ ∫ t in (0 : ℝ)..ε, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t)
      (𝓝[>] 0) (𝓝 (optimalVel h b x₁₀ x₁f tf 0 - x₂₀)) := by
  obtain ⟨M, hM, hvel_bd, hpos_lip⟩ :=
    exists_optimalPos_lipschitz_bound hb hh heven hh_pos hbranch htf
  have hbr_le := branch_le_of_branch_or_eq hbranch
  let R_L : ℝ := |x₁₀| + (M + max |x₂₀| M / 4) * (tf / 2)
  obtain ⟨C_V, hC_V⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hV.continuous_deriv_one.continuousOn (s := Icc (-R_L) R_L))
  let remL : ℝ → ℝ → ℝ := fun ε t ↦ deriv V (NumericalAnalysis.cubicHermite 0 ε x₁₀ x₂₀
    (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t)
  have hev_eq : ∀ ε ∈ Ioo 0 (tf / 2),
      ∫ t in (0 : ℝ)..ε, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t =
        (optimalVel h b x₁₀ x₁f tf ε - x₂₀) +
          (μ * ODE.lienardDampingPrim h (optimalPos h b x₁₀ x₁f tf ε) -
            μ * ODE.lienardDampingPrim h x₁₀) + ∫ t in (0 : ℝ)..ε, remL ε t := fun ε hε ↦ by
    have heq : EqOn (smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε) (fun t ↦
        cubicHermiteSecondDeriv 0 ε x₁₀ x₂₀
          (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t +
        μ * h (NumericalAnalysis.cubicHermite 0 ε x₁₀ x₂₀
          (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t) *
          cubicHermiteDeriv 0 ε x₁₀ x₂₀
            (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t +
        remL ε t) (uIcc 0 ε) := fun t ht ↦ by
      rw [uIcc_of_le hε.1.le] at ht
      rw [smoothedELForce_apply, smoothedELAccel_apply, smoothedELPos_apply, smoothedELVel_apply,
        ite_true ht.2, ite_true ht.2, ite_true ht.2]
    rw [intervalIntegral.integral_congr heq]
    simpa only [zero_add] using integral_cubicHermite_force_eq (μ := μ) hh hV (t₀ := (0 : ℝ))
      hε.1 x₁₀ x₂₀ (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε)
  have hV_lim : Tendsto (fun ε ↦ ∫ t in (0 : ℝ)..ε, remL ε t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_width_zero_of_bound (half_pos htf)
      fun ε hε ↦ ⟨hε.1.le, sub_zero ε, fun t ht ↦ by
      have hdiff := cubicHermite_left_sub_le (x₂₀ := x₂₀)
        hb hh hh_pos hbr_le htf hvel_bd hpos_lip hε.1 hε.2 ht
      have hnn : 0 ≤ M + max |x₂₀| M / 4 := by
        have := hM.trans (le_max_right |x₂₀| M); positivity
      have hmem : NumericalAnalysis.cubicHermite 0 ε x₁₀ x₂₀ (optimalPos h b x₁₀ x₁f tf ε)
          (optimalVel h b x₁₀ x₁f tf ε) t ∈ Icc (-R_L) R_L := abs_le.mp (by
        have := abs_le_abs_sub_add (a := NumericalAnalysis.cubicHermite 0 ε x₁₀ x₂₀
          (optimalPos h b x₁₀ x₁f tf ε) (optimalVel h b x₁₀ x₁f tf ε) t) x₁₀
        have := mul_le_mul_of_nonneg_left hε.2.le hnn
        dsimp only [R_L]; linarith)
      simpa only [remL, Real.norm_eq_abs] using (hC_V _ hmem).trans (le_max_left C_V 0)⟩
  have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 tf] 0 :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT htf) Ioo_subset_Icc_self)
  have hv_lim : Tendsto (fun ε ↦ optimalVel h b x₁₀ x₁f tf ε - x₂₀) (𝓝[>] 0)
      (𝓝 (optimalVel h b x₁₀ x₁f tf 0 - x₂₀)) :=
    ((continuousOn_optimalVel hb hh heven hh_pos hbranch htf 0
      (left_mem_Icc.mpr htf.le)).tendsto.mono_left hnhds).sub_const x₂₀
  have hx_lim : Tendsto (optimalPos h b x₁₀ x₁f tf) (𝓝[>] 0) (𝓝 x₁₀) := by
    simpa only [optimalPos_zero hb hh hh_pos hbr_le htf] using
      (continuousOn_optimalPos hb hh hh_pos hbr_le htf 0
        (left_mem_Icc.mpr htf.le)).tendsto.mono_left hnhds
  have hdamp_lim : Tendsto (fun ε ↦ μ * ODE.lienardDampingPrim h (optimalPos h b x₁₀ x₁f tf ε) -
      μ * ODE.lienardDampingPrim h x₁₀) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (((ODE.hasDerivAt_lienardDampingPrim hh x₁₀).continuousAt.tendsto.comp hx_lim).const_mul
        μ).sub_const (μ * ODE.lienardDampingPrim h x₁₀)
  simpa only [add_zero] using ((hv_lim.add hdamp_lim).add hV_lim).congr'
    (by filter_upwards [Ioo_mem_nhdsGT (half_pos htf)] with ε hε; exact (hev_eq ε hε).symm)

/-- Right boundary-layer force integral converges to the final velocity jump
`x₂f - v_EL(t_f)` (`\eqref{F-opt-func-t-EL-with-deltas}`). -/
theorem tendsto_impulse_right_smoothedELForce {μ : ℝ} {h V : ℝ → ℝ}
    {b x₁₀ x₂₀ x₁f x₂f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hV : ContDiff ℝ 1 V)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) :
    Tendsto (fun ε ↦ ∫ t in (tf - ε)..tf, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t)
      (𝓝[>] 0) (𝓝 (x₂f - optimalVel h b x₁₀ x₁f tf tf)) := by
  obtain ⟨M, hM, hvel_bd, hpos_lip⟩ :=
    exists_optimalPos_lipschitz_bound hb hh heven hh_pos hbranch htf
  have hbr_le := branch_le_of_branch_or_eq hbranch
  let R_R : ℝ := |x₁f| + (M + max M |x₂f| / 4) * (tf / 2)
  obtain ⟨C_V, hC_V⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hV.continuous_deriv_one.continuousOn (s := Icc (-R_R) R_R))
  let remR : ℝ → ℝ → ℝ := fun ε t ↦ deriv V (NumericalAnalysis.cubicHermite (tf - ε) ε
    (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t)
  have hev_eq : ∀ ε ∈ Ioo 0 (tf / 2),
      ∫ t in (tf - ε)..tf, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t =
        (x₂f - optimalVel h b x₁₀ x₁f tf (tf - ε)) +
          (μ * ODE.lienardDampingPrim h x₁f -
            μ * ODE.lienardDampingPrim h (optimalPos h b x₁₀ x₁f tf (tf - ε))) +
          ∫ t in (tf - ε)..tf, remR ε t := fun ε hε ↦ by
    have heq : EqOn (smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε) (fun t ↦
        cubicHermiteSecondDeriv (tf - ε) ε
          (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t +
        μ * h (NumericalAnalysis.cubicHermite (tf - ε) ε
          (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t) *
          cubicHermiteDeriv (tf - ε) ε (optimalPos h b x₁₀ x₁f tf (tf - ε))
            (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t + remR ε t)
        (uIcc (tf - ε) tf) := fun t ht ↦ by
      rw [uIcc_of_le (by linarith [hε.1])] at ht
      have h1 : ¬ (t ≤ ε) := not_le.mpr (by linarith [hε.2, ht.1])
      have h2 : ¬ (t < tf - ε) := not_lt_of_ge ht.1
      rw [smoothedELForce_apply, smoothedELAccel_apply, smoothedELPos_apply, smoothedELVel_apply,
        ite_false h1, ite_false h2, ite_false h1, ite_false h2, ite_false h1, ite_false h2]
    rw [intervalIntegral.integral_congr heq]
    simpa only [sub_add_cancel] using integral_cubicHermite_force_eq (μ := μ) hh hV
      (t₀ := tf - ε) hε.1 (optimalPos h b x₁₀ x₁f tf (tf - ε))
      (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f
  have hV_lim : Tendsto (fun ε ↦ ∫ t in (tf - ε)..tf, remR ε t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_width_zero_of_bound (half_pos htf)
      fun ε hε ↦ ⟨by linarith [hε.1], sub_sub_cancel tf ε, fun t ht ↦ by
      have hdiff := cubicHermite_right_sub_le (x₂f := x₂f)
        hb hh hh_pos hbr_le htf hvel_bd hpos_lip hε.1 hε.2 ht
      have hnn : 0 ≤ M + max M |x₂f| / 4 := by
        have := hM.trans (le_max_left M |x₂f|); positivity
      have hmem : NumericalAnalysis.cubicHermite (tf - ε) ε (optimalPos h b x₁₀ x₁f tf (tf - ε))
          (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t ∈ Icc (-R_R) R_R := abs_le.mp (by
        have := abs_le_abs_sub_add (a := NumericalAnalysis.cubicHermite (tf - ε) ε
          (optimalPos h b x₁₀ x₁f tf (tf - ε)) (optimalVel h b x₁₀ x₁f tf (tf - ε)) x₁f x₂f t) x₁f
        have := mul_le_mul_of_nonneg_left hε.2.le hnn
        dsimp only [R_R]; linarith)
      simpa only [remR, Real.norm_eq_abs] using (hC_V _ hmem).trans (le_max_left C_V 0)⟩
  have hnhds : Tendsto (fun ε : ℝ ↦ tf - ε) (𝓝[>] 0) (𝓝[Icc 0 tf] tf) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun ε : ℝ ↦ tf - ε) := by fun_prop
      simpa only [sub_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT htf] with ε hε; exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hv_lim : Tendsto (fun ε ↦ x₂f - optimalVel h b x₁₀ x₁f tf (tf - ε)) (𝓝[>] 0)
      (𝓝 (x₂f - optimalVel h b x₁₀ x₁f tf tf)) :=
    (tendsto_const_nhds (x := x₂f)).sub ((continuousOn_optimalVel hb hh heven hh_pos hbranch
      htf tf (right_mem_Icc.mpr htf.le)).tendsto.comp hnhds)
  have hx_lim : Tendsto (fun ε ↦ optimalPos h b x₁₀ x₁f tf (tf - ε)) (𝓝[>] 0) (𝓝 x₁f) := by
    simpa only [Function.comp_def, optimalPos_tf hb hh hh_pos hbr_le htf] using
      (continuousOn_optimalPos hb hh hh_pos hbr_le htf tf
        (right_mem_Icc.mpr htf.le)).tendsto.comp hnhds
  have hdamp_lim : Tendsto (fun ε ↦ μ * ODE.lienardDampingPrim h x₁f -
      μ * ODE.lienardDampingPrim h (optimalPos h b x₁₀ x₁f tf (tf - ε))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (tendsto_const_nhds
      (x := μ * ODE.lienardDampingPrim h x₁f)).sub
      (((ODE.hasDerivAt_lienardDampingPrim hh x₁f).continuousAt.tendsto.comp hx_lim).const_mul μ)
  simpa only [add_zero] using ((hv_lim.add hdamp_lim).add hV_lim).congr'
    (by filter_upwards [Ioo_mem_nhdsGT (half_pos htf)] with ε hε; exact (hev_eq ε hε).symm)

/-- On `[0, δ]` for any `0 < δ < t_f`, the integral of `F_ε` converges to the initial
delta-peak amplitude `v_EL(0) - x₂₀` plus the integral of `F_EL` on `[0, δ]`. -/
theorem tendsto_integral_left_smoothedELForce_add {μ : ℝ} {h V : ℝ → ℝ}
    {b x₁₀ x₂₀ x₁f x₂f tf δ : ℝ}
    (hb : 0 < b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hV : ContDiff ℝ 1 V)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) (hδ : δ ∈ Ioo 0 tf) :
    Tendsto (fun ε ↦ ∫ t in (0 : ℝ)..δ, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t)
      (𝓝[>] 0)
      (𝓝 ((optimalVel h b x₁₀ x₁f tf 0 - x₂₀) +
        ∫ t in (0 : ℝ)..δ,
          optimalELForce μ h V (elConstC1 h b x₁₀ x₁f tf) (optimalPos h b x₁₀ x₁f tf t))) := by
  let F_EL : ℝ → ℝ := fun t ↦
    optimalELForce μ h V (elConstC1 h b x₁₀ x₁f tf) (optimalPos h b x₁₀ x₁f tf t)
  have hF_cont := continuousOn_optimalELForce (μ := μ) hb hh heven hh_pos hV hbranch htf
  obtain ⟨C_F, hC_F⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  have hF_int : IntervalIntegrable F_EL volume 0 tf := hF_cont.intervalIntegrable_of_Icc htf.le
  let r : ℝ := min (min δ (tf - δ)) (tf / 2)
  have hr : 0 < r := lt_min (lt_min hδ.1 (sub_pos.mpr hδ.2)) (half_pos htf)
  have hev_eq : ∀ ε ∈ Ioo 0 r,
      ∫ t in (0 : ℝ)..δ, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t =
        (∫ t in (0 : ℝ)..ε, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t) +
          ((∫ t in (0 : ℝ)..δ, F_EL t) - ∫ t in (0 : ℝ)..ε, F_EL t) := fun ε hε ↦ by
    have hε_δ : ε < δ := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_half : ε < tf / 2 := hε.2.trans_le (min_le_right _ _)
    have hδ_lt : δ < tf - ε := by
      have : ε < tf - δ := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      linarith
    have hsm_int := intervalIntegrable_smoothedELForce (μ := μ) (x₂₀ := x₂₀) (x₂f := x₂f)
      hb hh heven hh_pos hV hbranch htf hε.1 hε_half
    have hu0tf : uIcc 0 ε ⊆ uIcc 0 tf :=
      uIcc_sub_zero_tf htf.le ⟨le_rfl, htf.le⟩ ⟨hε.1.le, by linarith⟩
    have huεtf : uIcc ε δ ⊆ uIcc 0 tf :=
      uIcc_sub_zero_tf htf.le ⟨hε.1.le, by linarith⟩ ⟨hδ.1.le, hδ.2.le⟩
    have hmid_eq : ∫ t in ε..δ, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t =
        ∫ t in ε..δ, F_EL t := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hε_δ.le] at ht
      exact smoothedELForce_eq_optimalELForce_of_mem hb hh.continuous heven hh_pos hbranch htf
        hε.1 ⟨ht.1, ht.2.trans_lt hδ_lt⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals
        (hsm_int.mono_set hu0tf) (hsm_int.mono_set huεtf),
      intervalIntegral.integral_add_adjacent_intervals
        (hF_int.mono_set hu0tf) (hF_int.mono_set huεtf)]
  have htail : Tendsto (fun ε ↦ ∫ t in (0 : ℝ)..ε, F_EL t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_width_zero_of_bound htf fun ε hε ↦ ⟨hε.1.le, sub_zero ε, fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using
        (hC_F t ⟨ht.1, ht.2.trans hε.2.le⟩).trans (le_max_left C_F 0)⟩
  have hsum := (tendsto_impulse_left_smoothedELForce (μ := μ) (x₂₀ := x₂₀) (x₂f := x₂f)
    hb hh.continuous heven hh_pos hV hbranch htf).add
    ((tendsto_const_nhds (x := ∫ t in (0 : ℝ)..δ, F_EL t)).sub htail)
  rw [sub_zero] at hsum
  exact hsum.congr' (by filter_upwards [Ioo_mem_nhdsGT hr] with ε hε; exact (hev_eq ε hε).symm)

/-- On `[t_f - δ, t_f]` for any `0 < δ < t_f`, the integral of `F_ε` converges to the final
delta-peak amplitude `x₂f - v_EL(t_f)` plus the integral of `F_EL` on `[t_f - δ, t_f]`. -/
theorem tendsto_integral_right_smoothedELForce_add {μ : ℝ} {h V : ℝ → ℝ}
    {b x₁₀ x₂₀ x₁f x₂f tf δ : ℝ}
    (hb : 0 < b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hV : ContDiff ℝ 1 V)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) (hδ : δ ∈ Ioo 0 tf) :
    Tendsto (fun ε ↦ ∫ t in (tf - δ)..tf, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t)
      (𝓝[>] 0)
      (𝓝 ((x₂f - optimalVel h b x₁₀ x₁f tf tf) +
        ∫ t in (tf - δ)..tf,
          optimalELForce μ h V (elConstC1 h b x₁₀ x₁f tf) (optimalPos h b x₁₀ x₁f tf t))) := by
  let F_EL : ℝ → ℝ := fun t ↦
    optimalELForce μ h V (elConstC1 h b x₁₀ x₁f tf) (optimalPos h b x₁₀ x₁f tf t)
  have hF_cont := continuousOn_optimalELForce (μ := μ) hb hh heven hh_pos hV hbranch htf
  obtain ⟨C_F, hC_F⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  have hF_int : IntervalIntegrable F_EL volume 0 tf := hF_cont.intervalIntegrable_of_Icc htf.le
  let r : ℝ := min (min δ (tf - δ)) (tf / 2)
  have hr : 0 < r := lt_min (lt_min hδ.1 (sub_pos.mpr hδ.2)) (half_pos htf)
  have hev_eq : ∀ ε ∈ Ioo 0 r,
      ∫ t in (tf - δ)..tf, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t =
        (∫ t in (tf - ε)..tf, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t) +
          ((∫ t in (tf - δ)..tf, F_EL t) - ∫ t in (tf - ε)..tf, F_EL t) := fun ε hε ↦ by
    have hε_half : ε < tf / 2 := hε.2.trans_le (min_le_right _ _)
    have hε_lt_δ : ε < tf - δ := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hsm_int := intervalIntegrable_smoothedELForce (μ := μ) (x₂₀ := x₂₀) (x₂f := x₂f)
      hb hh heven hh_pos hV hbranch htf hε.1 hε_half
    have huL : uIcc (tf - δ) (tf - ε) ⊆ uIcc 0 tf := uIcc_sub_zero_tf htf.le
      ⟨sub_nonneg.mpr hδ.2.le, sub_le_self tf hδ.1.le⟩
      ⟨sub_nonneg.mpr (by linarith [hε_half, htf]), sub_le_self tf hε.1.le⟩
    have huR : uIcc (tf - ε) tf ⊆ uIcc 0 tf := uIcc_sub_zero_tf htf.le
      ⟨sub_nonneg.mpr (by linarith [hε_half, htf]), sub_le_self tf hε.1.le⟩ ⟨htf.le, le_rfl⟩
    have hmid_eq : ∫ t in (tf - δ)..(tf - ε), smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t =
        ∫ t in (tf - δ)..(tf - ε), F_EL t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (tf - ε))] with t ht_ne ht_mem
      rw [uIoc_of_le (by linarith [hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))])]
        at ht_mem
      exact smoothedELForce_eq_optimalELForce_of_mem hb hh.continuous heven hh_pos hbranch htf
        hε.1 ⟨hε_lt_δ.trans ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals
        (hsm_int.mono_set huL) (hsm_int.mono_set huR),
      intervalIntegral.integral_add_adjacent_intervals
        (hF_int.mono_set huL) (hF_int.mono_set huR)]
  have htail : Tendsto (fun ε ↦ ∫ t in (tf - ε)..tf, F_EL t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_width_zero_of_bound htf
      fun ε hε ↦ ⟨by linarith [hε.1], sub_sub_cancel tf ε, fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using
        (hC_F t ⟨by linarith [ht.1, hε.2], ht.2⟩).trans (le_max_left C_F 0)⟩
  have hsum := (tendsto_impulse_right_smoothedELForce (μ := μ) (x₂₀ := x₂₀) (x₂f := x₂f)
    hb hh.continuous heven hh_pos hV hbranch htf).add
    ((tendsto_const_nhds (x := ∫ t in (tf - δ)..tf, F_EL t)).sub htail)
  rw [sub_zero] at hsum
  exact hsum.congr' (by filter_upwards [Ioo_mem_nhdsGT hr] with ε hε; exact (hev_eq ε hε).symm)

/-- Global force-integral limit on `[0, t_f]`, capturing both boundary delta peaks in
`\eqref{F-opt-func-t-EL-with-deltas}`. -/
theorem tendsto_integral_smoothedELForce {μ : ℝ} {h V : ℝ → ℝ}
    {b x₁₀ x₂₀ x₁f x₂f tf : ℝ}
    (hb : 0 < b) (hh : ContDiff ℝ 1 h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hV : ContDiff ℝ 1 V)
    (hbranch : ((b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) ∨
      (x₁₀ = x₁f ∧ (b ≤ x₁₀ ∨ x₁₀ ≤ -b))) (htf : 0 < tf) :
    Tendsto (fun ε ↦ ∫ t in (0 : ℝ)..tf, smoothedELForce μ h V b x₁₀ x₂₀ x₁f x₂f tf ε t)
      (𝓝[>] 0)
      (𝓝 ((optimalVel h b x₁₀ x₁f tf 0 - x₂₀) + (x₂f - optimalVel h b x₁₀ x₁f tf tf) +
        ∫ t in (0 : ℝ)..tf,
          optimalELForce μ h V (elConstC1 h b x₁₀ x₁f tf) (optimalPos h b x₁₀ x₁f tf t))) := by
  let F_EL : ℝ → ℝ := fun t ↦
    optimalELForce μ h V (elConstC1 h b x₁₀ x₁f tf) (optimalPos h b x₁₀ x₁f tf t)
  have hδ : tf / 2 ∈ Ioo 0 tf := ⟨half_pos htf, half_lt_self htf⟩
  have hF_int : IntervalIntegrable F_EL volume 0 tf :=
    (continuousOn_optimalELForce (μ := μ)
      hb hh heven hh_pos hV hbranch htf).intervalIntegrable_of_Icc htf.le
  have h1 := tendsto_integral_left_smoothedELForce_add (μ := μ) (x₂₀ := x₂₀) (x₂f := x₂f)
    hb hh heven hh_pos hV hbranch htf hδ
  have h2 := tendsto_integral_right_smoothedELForce_add (μ := μ) (x₂₀ := x₂₀) (x₂f := x₂f)
    hb hh heven hh_pos hV hbranch htf hδ
  rw [show tf - tf / 2 = tf / 2 by ring] at h2
  have huL : uIcc 0 (tf / 2) ⊆ uIcc 0 tf :=
    uIcc_sub_zero_tf htf.le ⟨le_rfl, htf.le⟩ ⟨(half_pos htf).le, (half_lt_self htf).le⟩
  have huR : uIcc (tf / 2) tf ⊆ uIcc 0 tf :=
    uIcc_sub_zero_tf htf.le ⟨(half_pos htf).le, (half_lt_self htf).le⟩ ⟨htf.le, le_rfl⟩
  have hsplit_el := intervalIntegral.integral_add_adjacent_intervals
    (hF_int.mono_set huL) (hF_int.mono_set huR)
  have hsum := h1.add h2
  rw [show ((optimalVel h b x₁₀ x₁f tf 0 - x₂₀) + ∫ t in (0 : ℝ)..(tf / 2), F_EL t) +
      ((x₂f - optimalVel h b x₁₀ x₁f tf tf) + ∫ t in (tf / 2)..tf, F_EL t) =
      (optimalVel h b x₁₀ x₁f tf 0 - x₂₀) + (x₂f - optimalVel h b x₁₀ x₁f tf tf) +
        ∫ t in (0 : ℝ)..tf, F_EL t by rw [← hsplit_el]; ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos htf)] with ε hε
  have hsm_int := intervalIntegrable_smoothedELForce (μ := μ) (x₂₀ := x₂₀) (x₂f := x₂f)
    hb hh heven hh_pos hV hbranch htf hε.1 hε.2
  exact intervalIntegral.integral_add_adjacent_intervals (hsm_int.mono_set huL)
    (hsm_int.mono_set huR)

end DeltaPeakImpulseConvergence

end Papers.arxiv_2407_03435
