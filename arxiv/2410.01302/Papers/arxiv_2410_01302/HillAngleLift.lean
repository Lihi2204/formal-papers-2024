module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v1), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01302.VirasoroClassification

import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Smooth Polar Angle Lifts, $\mathrm{SL}(2,\mathbb{R})$ Angle Action, and Hill Winding Numbers

Formalization of Appendix A.5 (`main.tex` lines 5020–5110) of Blau and Youmans
(`arXiv:2410.01302v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Global smooth inverse**: `contDiff_of_strictMono_deriv_pos_inv`.
- **Polar radius and smooth angle lift**: `hillRadius`, `hillAngleLift`,
  `hasDerivAt_hillAngleLift`, `contDiff_hillAngleLift`, `strictMono_hillAngleLift`,
  `hillBasis_ψ₁_eq_radius_mul_cos`, `hillBasis_ψ₂_eq_radius_mul_sin`,
  `hillAngleLift_coadjointPullbackBasis`, `coadjointPullbackBasis_eq_of_hillAngleLift_eq`,
  `virasoroAct_eq_of_hillAngleLift_eq`.
- **Lifted $\mathrm{SL}(2,\mathbb{R})$ action on angles**: `sl2AngleLift`,
  `sl2_cos_sin_eq_norm_mul_cos_sin`, `sl2AngleLift_add_pi`, `sl2AngleLift_add_int_mul_pi`,
  `surjective_sl2AngleLift`, `sl2AngleLift_sub_id_bounded`, `sl2AngleLift_comp`,
  `hillAngleLift_smul`, `hillAngleLift_add_period`, and explicit formulas on the identity,
  `-1`, elliptic, hyperbolic, and parabolic normal-form matrices.
- **Rotation and winding numbers**: `hillRotationNumber`, `hillWindingNumber`,
  `tendsto_hillRotationNumber_of_periodic`, `hillRotationNumber_nonneg_of_periodic`,
  `hillRotationNumber_smul`, `hillWindingNumber_smul`,
  `hillRotationNumber_coadjointPullbackBasis`, `hillWindingNumber_coadjointPullbackBasis`,
  `hillWindingNumber_eq_of_mem_coadjointOrbit`.
- **Pressley–Segal column-angle lemma**: `sl2_column_angle_diff_cos_pos`.

## Source correspondence

- `main.tex` Appendix A.5 (`app:F_winding`, lines 5020–5110).
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Matrix Set
open Matrix.SpecialLinearGroup (ellipticModel hyperbolicModel parabolicLowerModel
  ellipticModel_apply_zero_zero ellipticModel_apply_zero_one
  ellipticModel_apply_one_zero ellipticModel_apply_one_one
  hyperbolicModel_apply_zero_zero hyperbolicModel_apply_zero_one
  hyperbolicModel_apply_one_zero hyperbolicModel_apply_one_one
  parabolicLowerModel_apply_zero_zero parabolicLowerModel_apply_zero_one
  parabolicLowerModel_apply_one_zero parabolicLowerModel_apply_one_one)
open scoped ContDiff MatrixGroups Topology

/-! ### 1. Global Smooth Inverse and Private Polar-Angle Helpers -/

/-- A $C^\infty$ surjection $g : \mathbb{R} \to \mathbb{R}$ with everywhere positive derivative has
a $C^\infty$ inverse whose derivative satisfies $(g^{-1})'(y) = (g'(g^{-1}(y)))^{-1}$. -/
theorem contDiff_of_strictMono_deriv_pos_inv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ x, 0 < deriv g x) (hsurj : Function.Surjective g) :
    let e := (StrictMono.orderIsoOfSurjective g (strictMono_of_deriv_pos hpos) hsurj).toEquiv
    ContDiff ℝ ∞ e.symm ∧ ∀ y, deriv e.symm y = (deriv g (e.symm y))⁻¹ := by
  let o := StrictMono.orderIsoOfSurjective g (strictMono_of_deriv_pos hpos) hsurj
  let h : ℝ ≃ₜ ℝ := o.toHomeomorph
  have hcoe : ⇑h = g := StrictMono.coe_orderIsoOfSurjective g (strictMono_of_deriv_pos hpos) hsurj
  have hcd : ContDiff ℝ ∞ h.symm :=
    h.contDiff_symm_deriv (fun x ↦ (hpos x).ne')
      (fun x ↦ hcoe ▸ (hg.differentiable (by decide) x).hasDerivAt) (hcoe ▸ hg)
  refine ⟨hcd, fun y ↦ ?_⟩
  have hcomp : g ∘ h.symm = id := funext fun z ↦ by
    change g (h.symm z) = z
    rw [← hcoe]
    exact h.apply_symm_apply z
  have hd : deriv (g ∘ h.symm) y = 1 := by rw [hcomp, deriv_id]
  rw [deriv_comp y (hg.differentiable (by decide) _) (hcd.differentiable (by decide) y)] at hd
  exact eq_inv_of_mul_eq_one_right hd

private lemma wronskian_sum_sq_pos {u v : ℝ → ℝ}
    (hw : ∀ t, u t * deriv v t - deriv u t * v t = 1) (t : ℝ) : 0 < u t ^ 2 + v t ^ 2 := by
  by_cases hu : u t = 0
  · have hv : v t ≠ 0 := by
      intro hv; have := hw t; rw [hu, hv] at this; norm_num at this
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)

private lemma hasDerivAt_polarLift {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hw : ∀ t, u t * deriv v t - deriv u t * v t = 1) (t : ℝ) :
    HasDerivAt (fun x ↦ Complex.arg ((u 0 : ℂ) + Complex.I * (v 0 : ℂ)) +
        ∫ s in (0 : ℝ)..x, (u s ^ 2 + v s ^ 2)⁻¹)
      ((u t ^ 2 + v t ^ 2)⁻¹) t := by
  have hcont : Continuous (fun s ↦ (u s ^ 2 + v s ^ 2)⁻¹) :=
    ((hu.continuous.pow 2).add (hv.continuous.pow 2)).inv₀
      fun s ↦ (wronskian_sum_sq_pos hw s).ne'
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  exact ((hasDerivAt_const t _).add hint).congr_deriv (zero_add _)

private lemma contDiff_polarLift {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hw : ∀ t, u t * deriv v t - deriv u t * v t = 1) :
    ContDiff ℝ ∞ (fun x ↦ Complex.arg ((u 0 : ℂ) + Complex.I * (v 0 : ℂ)) +
      ∫ s in (0 : ℝ)..x, (u s ^ 2 + v s ^ 2)⁻¹) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_polarLift hu hv hw t).differentiableAt, ?_⟩
  rw [show deriv (fun x ↦ Complex.arg ((u 0 : ℂ) + Complex.I * (v 0 : ℂ)) +
      ∫ s in (0 : ℝ)..x, (u s ^ 2 + v s ^ 2)⁻¹) = fun t ↦ (u t ^ 2 + v t ^ 2)⁻¹ from
    funext fun t ↦ (hasDerivAt_polarLift hu hv hw t).deriv]
  exact ((hu.pow 2).add (hv.pow 2)).inv fun t ↦ (wronskian_sum_sq_pos hw t).ne'

private lemma polarLift_cos_sin {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hw : ∀ t, u t * deriv v t - deriv u t * v t = 1) (t : ℝ) :
    let θ := fun x ↦ Complex.arg ((u 0 : ℂ) + Complex.I * (v 0 : ℂ)) +
      ∫ s in (0 : ℝ)..x, (u s ^ 2 + v s ^ 2)⁻¹
    let r := fun x ↦ Real.sqrt (u x ^ 2 + v x ^ 2)
    u t = r t * Real.cos (θ t) ∧ v t = r t * Real.sin (θ t) := by
  intro θ r
  have hrpos (x : ℝ) : 0 < r x := Real.sqrt_pos.mpr (wronskian_sum_sq_pos hw x)
  have hrsq (x : ℝ) : r x ^ 2 = u x ^ 2 + v x ^ 2 := Real.sq_sqrt (wronskian_sum_sq_pos hw x).le
  have hdu (x : ℝ) : HasDerivAt u (deriv u x) x := (hu.differentiable (by decide) x).hasDerivAt
  have hdv (x : ℝ) : HasDerivAt v (deriv v x) x := (hv.differentiable (by decide) x).hasDerivAt
  have hdθ (x : ℝ) : HasDerivAt θ ((u x ^ 2 + v x ^ 2)⁻¹) x := hasDerivAt_polarLift hu hv hw x
  have hdr (x : ℝ) : HasDerivAt r ((u x * deriv u x + v x * deriv v x) / r x) x := by
    have hsq : HasDerivAt (fun s ↦ u s ^ 2 + v s ^ 2)
        (2 * u x * deriv u x + 2 * v x * deriv v x) x :=
      (((hdu x).fun_pow 2).congr_deriv (by ring)).fun_add
        (((hdv x).fun_pow 2).congr_deriv (by ring))
    refine (hsq.sqrt (wronskian_sum_sq_pos hw x).ne').congr_deriv ?_
    dsimp only [r]; field_simp [(hrpos x).ne']
  let a := fun x ↦ (u x * Real.cos (θ x) + v x * Real.sin (θ x)) / r x
  let b := fun x ↦ (v x * Real.cos (θ x) - u x * Real.sin (θ x)) / r x
  have hda (x : ℝ) : HasDerivAt a 0 x := by
    have hnum := ((hdu x).fun_mul (hdθ x).cos).fun_add ((hdv x).fun_mul (hdθ x).sin)
    refine (hnum.fun_div (hdr x) (hrpos x).ne').congr_deriv ?_
    rw [div_eq_zero_iff]; left
    have h1 : (deriv u x * Real.cos (θ x) + u x * (-Real.sin (θ x) * (u x ^ 2 + v x ^ 2)⁻¹) +
        (deriv v x * Real.sin (θ x) + v x * (Real.cos (θ x) * (u x ^ 2 + v x ^ 2)⁻¹))) * r x =
        ((deriv u x * Real.cos (θ x) + deriv v x * Real.sin (θ x)) * (u x ^ 2 + v x ^ 2) +
          (v x * Real.cos (θ x) - u x * Real.sin (θ x))) / r x := by
      field_simp [(hrpos x).ne', (wronskian_sum_sq_pos hw x).ne']; rw [hrsq x]; ring
    rw [h1, ← mul_div_assoc, ← sub_div, div_eq_zero_iff]; left
    linear_combination (u x * Real.sin (θ x) - v x * Real.cos (θ x)) * hw x
  have hdb (x : ℝ) : HasDerivAt b 0 x := by
    have hnum := ((hdv x).fun_mul (hdθ x).cos).fun_sub ((hdu x).fun_mul (hdθ x).sin)
    refine (hnum.fun_div (hdr x) (hrpos x).ne').congr_deriv ?_
    rw [div_eq_zero_iff]; left
    have h1 : (deriv v x * Real.cos (θ x) + v x * (-Real.sin (θ x) * (u x ^ 2 + v x ^ 2)⁻¹) -
        (deriv u x * Real.sin (θ x) + u x * (Real.cos (θ x) * (u x ^ 2 + v x ^ 2)⁻¹))) * r x =
        ((deriv v x * Real.cos (θ x) - deriv u x * Real.sin (θ x)) * (u x ^ 2 + v x ^ 2) -
          (u x * Real.cos (θ x) + v x * Real.sin (θ x))) / r x := by
      field_simp [(hrpos x).ne', (wronskian_sum_sq_pos hw x).ne']; rw [hrsq x]; ring
    rw [h1, ← mul_div_assoc, ← sub_div, div_eq_zero_iff]; left
    linear_combination (u x * Real.cos (θ x) + v x * Real.sin (θ x)) * hw x
  have ha_const : a t = a 0 := is_const_of_deriv_eq_zero
    (fun x ↦ (hda x).differentiableAt) (fun x ↦ (hda x).deriv) t 0
  have hb_const : b t = b 0 := is_const_of_deriv_eq_zero
    (fun x ↦ (hdb x).differentiableAt) (fun x ↦ (hdb x).deriv) t 0
  have hz0_norm : ‖(u 0 : ℂ) + Complex.I * (v 0 : ℂ)‖ = r 0 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [r, pow_two]
  have hz0_ne : (u 0 : ℂ) + Complex.I * (v 0 : ℂ) ≠ 0 := by
    intro h; have h0 := congrArg (‖·‖) h; rw [hz0_norm, norm_zero] at h0; linarith [hrpos 0]
  have hθ0 : θ 0 = Complex.arg ((u 0 : ℂ) + Complex.I * (v 0 : ℂ)) := by simp [θ]
  have hcos0 : Real.cos (θ 0) = u 0 / r 0 := by
    rw [hθ0, Complex.cos_arg hz0_ne, hz0_norm]; simp
  have hsin0 : Real.sin (θ 0) = v 0 / r 0 := by
    rw [hθ0, Complex.sin_arg, hz0_norm]; simp
  have ha0 : a 0 = 1 := by
    dsimp [a]; rw [hcos0, hsin0]; field_simp [(hrpos 0).ne']; exact (hrsq 0).symm
  have hb0 : b 0 = 0 := by
    dsimp [b]; rw [hcos0, hsin0]; field_simp [(hrpos 0).ne']; ring
  have ha_t : u t * Real.cos (θ t) + v t * Real.sin (θ t) = r t := by
    rw [ha0] at ha_const; exact (div_eq_one_iff_eq (hrpos t).ne').mp ha_const
  have hb_t : v t * Real.cos (θ t) - u t * Real.sin (θ t) = 0 := by
    rw [hb0] at hb_const; exact (div_eq_zero_iff.mp hb_const).resolve_right (hrpos t).ne'
  constructor
  · linear_combination Real.cos (θ t) * ha_t - Real.sin (θ t) * hb_t
      - u t * Real.cos_sq_add_sin_sq (θ t)
  · linear_combination Real.sin (θ t) * ha_t + Real.cos (θ t) * hb_t
      - v t * Real.cos_sq_add_sin_sq (θ t)

private lemma cos_sin_eq_of_polar_eq {r₁ r₂ a₁ a₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂)
    (hc : r₁ * Real.cos a₁ = r₂ * Real.cos a₂) (hs : r₁ * Real.sin a₁ = r₂ * Real.sin a₂) :
    Real.cos a₁ = Real.cos a₂ ∧ Real.sin a₁ = Real.sin a₂ := by
  have hsq : r₁ ^ 2 = r₂ ^ 2 := by
    linear_combination (r₁ * Real.cos a₁ + r₂ * Real.cos a₂) * hc +
      (r₁ * Real.sin a₁ + r₂ * Real.sin a₂) * hs -
      r₁ ^ 2 * Real.cos_sq_add_sin_sq a₁ + r₂ ^ 2 * Real.cos_sq_add_sin_sq a₂
  have hreq : r₁ = r₂ := by nlinarith
  rw [hreq] at hc hs
  exact ⟨mul_left_cancel₀ h2.ne' hc, mul_left_cancel₀ h2.ne' hs⟩

private lemma exists_int_two_pi_of_cos_sin_eq {a b : ℝ} (hc : Real.cos a = Real.cos b)
    (hs : Real.sin a = Real.sin b) : ∃ k : ℤ, a = b + 2 * Real.pi * k := by
  have hexp : Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_mul_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.one_re, Real.cos_sub, hc, hs]
      simpa [sq] using Real.cos_sq_add_sin_sq b
    · simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
        Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add,
        Complex.one_im, Real.sin_sub, hc, hs]; ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨k, ?_⟩
  have h1 : ((a - b : ℝ) : ℂ) = ((2 * Real.pi * k : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hk]; push_cast; ring
  have h2 : a - b = 2 * Real.pi * k := Complex.ofReal_injective h1
  linarith

private lemma exists_int_two_pi_of_differentiable_cos_sin_eq {θ₁ θ₂ : ℝ → ℝ}
    (h1 : Differentiable ℝ θ₁) (h2 : Differentiable ℝ θ₂)
    (hc : ∀ x, Real.cos (θ₁ x) = Real.cos (θ₂ x))
    (hs : ∀ x, Real.sin (θ₁ x) = Real.sin (θ₂ x)) :
    ∃ k : ℤ, ∀ x, θ₁ x = θ₂ x + 2 * Real.pi * k := by
  have hderiv (x : ℝ) : deriv θ₁ x = deriv θ₂ x := by
    have hdc : -Real.sin (θ₁ x) * deriv θ₁ x = -Real.sin (θ₂ x) * deriv θ₂ x := by
      have hfun : (fun t ↦ Real.cos (θ₁ t)) = fun t ↦ Real.cos (θ₂ t) := funext hc
      have hd1 := ((h1 x).hasDerivAt.cos).deriv
      have hd2 := ((h2 x).hasDerivAt.cos).deriv
      rw [← hd1, ← hd2, hfun]
    have hds : Real.cos (θ₁ x) * deriv θ₁ x = Real.cos (θ₂ x) * deriv θ₂ x := by
      have hfun : (fun t ↦ Real.sin (θ₁ t)) = fun t ↦ Real.sin (θ₂ t) := funext hs
      have hd1 := ((h1 x).hasDerivAt.sin).deriv
      have hd2 := ((h2 x).hasDerivAt.sin).deriv
      rw [← hd1, ← hd2, hfun]
    rw [hc x] at hds; rw [hs x] at hdc
    linear_combination Real.cos (θ₂ x) * hds - Real.sin (θ₂ x) * hdc
      - (deriv θ₁ x - deriv θ₂ x) * Real.cos_sq_add_sin_sq (θ₂ x)
  have hconst (x : ℝ) : θ₁ x - θ₂ x = θ₁ 0 - θ₂ 0 :=
    is_const_of_deriv_eq_zero (h1.sub h2)
      (fun y ↦ by rw [deriv_sub (h1 y) (h2 y), hderiv y, sub_self]) x 0
  obtain ⟨k, hk⟩ := exists_int_two_pi_of_cos_sin_eq (hc 0) (hs 0)
  exact ⟨k, fun x ↦ by linarith [hconst x]⟩

private lemma cos_add_pi_mul_int (θ : ℝ) (k : ℤ) :
    Real.cos (θ + Real.pi * k) = (-1 : ℝ) ^ k * Real.cos θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show θ + Real.pi * ((n : ℝ) + 1) = (θ + Real.pi * n) + Real.pi by ring,
      Real.cos_add_pi, ih, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
  | pred n ih =>
    push_cast at ih ⊢
    rw [show θ + Real.pi * (-(n : ℝ) - 1) = (θ + Real.pi * -(n : ℝ)) - Real.pi by ring,
      Real.cos_sub_pi, ih, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num

private lemma sin_add_pi_mul_int (θ : ℝ) (k : ℤ) :
    Real.sin (θ + Real.pi * k) = (-1 : ℝ) ^ k * Real.sin θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show θ + Real.pi * ((n : ℝ) + 1) = (θ + Real.pi * n) + Real.pi by ring,
      Real.sin_add_pi, ih, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
  | pred n ih =>
    push_cast at ih ⊢
    rw [show θ + Real.pi * (-(n : ℝ) - 1) = (θ + Real.pi * -(n : ℝ)) - Real.pi by ring,
      Real.sin_sub_pi, ih, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num

private lemma neg_one_zpow_sl2_apply (k : ℤ) :
    (((-1 : SL(2, ℝ)) ^ k : SL(2, ℝ)) 0 0 = (-1 : ℝ) ^ k) ∧
    (((-1 : SL(2, ℝ)) ^ k : SL(2, ℝ)) 0 1 = 0) ∧
    (((-1 : SL(2, ℝ)) ^ k : SL(2, ℝ)) 1 0 = 0) ∧
    (((-1 : SL(2, ℝ)) ^ k : SL(2, ℝ)) 1 1 = (-1 : ℝ) ^ k) := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (-1 : SL(2, ℝ)) ^ (m + m) = 1 := by rw [← two_mul, _root_.zpow_mul]; simp
    have h2 : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, _root_.zpow_mul]; norm_num
    rw [h1, h2]; simp
  · have h1 : (-1 : SL(2, ℝ)) ^ (2 * m + 1) = -1 := by
      rw [_root_.zpow_add, _root_.zpow_mul]; simp
    have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), _root_.zpow_mul]; norm_num
    rw [h1, h2]; simp

/-! ### 2. Hill Basis Polar Radius and Smooth Angle Lift -/

/-- Polar radius $r_\Psi(\varphi) = \sqrt{\psi_1(\varphi)^2 + \psi_2(\varphi)^2}$ of a
Wronskian-normalized Hill basis $\Psi$. -/
noncomputable def hillRadius {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) : ℝ :=
  Real.sqrt (Ψ.ψ₁ φ ^ 2 + Ψ.ψ₂ φ ^ 2)

theorem hillRadius_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    hillRadius Ψ = fun φ ↦ Real.sqrt (Ψ.ψ₁ φ ^ 2 + Ψ.ψ₂ φ ^ 2) := by rfl

@[simp, grind =] theorem hillRadius_apply {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    hillRadius Ψ φ = Real.sqrt (Ψ.ψ₁ φ ^ 2 + Ψ.ψ₂ φ ^ 2) := by rfl

theorem hillRadius_pos {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) : 0 < hillRadius Ψ φ :=
  Real.sqrt_pos.mpr (Ψ.sum_sq_pos φ)

theorem hillRadius_sq {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    hillRadius Ψ φ ^ 2 = Ψ.ψ₁ φ ^ 2 + Ψ.ψ₂ φ ^ 2 :=
  Real.sq_sqrt (Ψ.sum_sq_pos φ).le

theorem contDiff_hillRadius {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) : ContDiff ℝ ∞ (hillRadius Ψ) :=
  ((Ψ.contDiff_ψ₁.pow 2).add (Ψ.contDiff_ψ₂.pow 2)).sqrt fun φ ↦ (Ψ.sum_sq_pos φ).ne'

/-- Smooth polar angle lift $\theta_\Psi(\varphi) = \arg(\psi_1(0) + i\psi_2(0)) +
\int_0^\varphi (\psi_1(t)^2 + \psi_2(t)^2)^{-1}\, dt$ of a Wronskian-normalized Hill basis. -/
noncomputable def hillAngleLift {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) : ℝ :=
  Complex.arg ((Ψ.ψ₁ 0 : ℂ) + Complex.I * (Ψ.ψ₂ 0 : ℂ)) +
    ∫ t in (0 : ℝ)..φ, (Ψ.ψ₁ t ^ 2 + Ψ.ψ₂ t ^ 2)⁻¹

theorem hillAngleLift_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    hillAngleLift Ψ = fun φ ↦ Complex.arg ((Ψ.ψ₁ 0 : ℂ) + Complex.I * (Ψ.ψ₂ 0 : ℂ)) +
      ∫ t in (0 : ℝ)..φ, (Ψ.ψ₁ t ^ 2 + Ψ.ψ₂ t ^ 2)⁻¹ := by rfl

theorem hasDerivAt_hillAngleLift {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    HasDerivAt (hillAngleLift Ψ) ((Ψ.ψ₁ φ ^ 2 + Ψ.ψ₂ φ ^ 2)⁻¹) φ :=
  hasDerivAt_polarLift Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₂ Ψ.wronskian_eq_one φ

theorem deriv_hillAngleLift_pos {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    0 < deriv (hillAngleLift Ψ) φ := by
  rw [(hasDerivAt_hillAngleLift Ψ φ).deriv]
  exact inv_pos.mpr (Ψ.sum_sq_pos φ)

theorem contDiff_hillAngleLift {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    ContDiff ℝ ∞ (hillAngleLift Ψ) :=
  contDiff_polarLift Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₂ Ψ.wronskian_eq_one

theorem strictMono_hillAngleLift {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    StrictMono (hillAngleLift Ψ) :=
  strictMono_of_deriv_pos (deriv_hillAngleLift_pos Ψ)

theorem hillBasis_ψ₁_eq_radius_mul_cos {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    Ψ.ψ₁ φ = hillRadius Ψ φ * Real.cos (hillAngleLift Ψ φ) :=
  (polarLift_cos_sin Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₂ Ψ.wronskian_eq_one φ).1

theorem hillBasis_ψ₂_eq_radius_mul_sin {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    Ψ.ψ₂ φ = hillRadius Ψ φ * Real.sin (hillAngleLift Ψ φ) :=
  (polarLift_cos_sin Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₂ Ψ.wronskian_eq_one φ).2

theorem hillAngleLift_coadjointPullbackBasis {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    ∃ k : ℤ, ∀ φ : ℝ,
      hillAngleLift (coadjointPullbackBasis Ψ f) φ = hillAngleLift Ψ (f φ) + 2 * Real.pi * k := by
  let Φ := coadjointPullbackBasis Ψ f
  have hcs (φ : ℝ) : Real.cos (hillAngleLift Φ φ) = Real.cos (hillAngleLift Ψ (f φ)) ∧
      Real.sin (hillAngleLift Φ φ) = Real.sin (hillAngleLift Ψ (f φ)) := by
    refine cos_sin_eq_of_polar_eq (hillRadius_pos Φ φ)
      (div_pos (hillRadius_pos Ψ (f φ)) (Real.sqrt_pos.mpr (f.deriv_pos φ))) ?_ ?_
    · rw [← hillBasis_ψ₁_eq_radius_mul_cos Φ φ, coadjointPullbackBasis_ψ₁,
        hillBasis_ψ₁_eq_radius_mul_cos Ψ (f φ)]; ring
    · rw [← hillBasis_ψ₂_eq_radius_mul_sin Φ φ, coadjointPullbackBasis_ψ₂,
        hillBasis_ψ₂_eq_radius_mul_sin Ψ (f φ)]; ring
  exact exists_int_two_pi_of_differentiable_cos_sin_eq
    ((contDiff_hillAngleLift Φ).differentiable (by decide))
    (((contDiff_hillAngleLift Ψ).comp f.contDiff).differentiable (by decide))
    (fun φ ↦ (hcs φ).1) (fun φ ↦ (hcs φ).2)

/-- Exact angle-conjugacy criterion: if `hillAngleLift Ψ₁ (f φ) = hillAngleLift Ψ₂ φ + π * k` for
all $\varphi$, then the pulled-back Hill basis `coadjointPullbackBasis Ψ₁ f` agrees componentwise
with `((-1 : SL(2, ℝ)) ^ k) • Ψ₂`. -/
theorem coadjointPullbackBasis_eq_of_hillAngleLift_eq {L₁ L₂ : ℝ → ℝ} (Ψ₁ : ODE.HillBasis L₁)
    (Ψ₂ : ODE.HillBasis L₂) (f : Dynamics.CircleDiffLift (2 * Real.pi)) (k : ℤ)
    (h : ∀ φ : ℝ, hillAngleLift Ψ₁ (f φ) = hillAngleLift Ψ₂ φ + Real.pi * k) :
    (coadjointPullbackBasis Ψ₁ f).ψ₁ = (((-1 : SL(2, ℝ)) ^ k) • Ψ₂).ψ₁ ∧
      (coadjointPullbackBasis Ψ₁ f).ψ₂ = (((-1 : SL(2, ℝ)) ^ k) • Ψ₂).ψ₂ := by
  have hrad (φ : ℝ) : hillRadius Ψ₁ (f φ) / Real.sqrt (deriv f φ) = hillRadius Ψ₂ φ := by
    have hdL : HasDerivAt (fun x ↦ hillAngleLift Ψ₁ (f x))
        ((Ψ₁.ψ₁ (f φ) ^ 2 + Ψ₁.ψ₂ (f φ) ^ 2)⁻¹ * deriv f φ) φ :=
      (hasDerivAt_hillAngleLift Ψ₁ (f φ)).comp φ (f.hasDerivAt φ)
    have hdR : HasDerivAt (fun x ↦ hillAngleLift Ψ₂ x + Real.pi * k)
        ((Ψ₂.ψ₁ φ ^ 2 + Ψ₂.ψ₂ φ ^ 2)⁻¹) φ :=
      (hasDerivAt_hillAngleLift Ψ₂ φ).add_const (Real.pi * k)
    have hfun : (fun x ↦ hillAngleLift Ψ₁ (f x)) = fun x ↦ hillAngleLift Ψ₂ x + Real.pi * k :=
      funext h
    have hdeq : (Ψ₁.ψ₁ (f φ) ^ 2 + Ψ₁.ψ₂ (f φ) ^ 2)⁻¹ * deriv f φ =
        (Ψ₂.ψ₁ φ ^ 2 + Ψ₂.ψ₂ φ ^ 2)⁻¹ := by
      rw [← hdL.deriv, hfun, hdR.deriv]
    have hsq : (hillRadius Ψ₁ (f φ) / Real.sqrt (deriv f φ)) ^ 2 = hillRadius Ψ₂ φ ^ 2 := by
      rw [div_pow, hillRadius_sq, hillRadius_sq, Real.sq_sqrt (f.deriv_pos φ).le]
      have h1 := (Ψ₁.sum_sq_pos (f φ)).ne'
      have h2 := (Ψ₂.sum_sq_pos φ).ne'
      have h3 := (f.deriv_pos φ).ne'
      field_simp [h1, h2, h3] at hdeq ⊢
      linarith
    nlinarith [div_pos (hillRadius_pos Ψ₁ (f φ)) (Real.sqrt_pos.mpr (f.deriv_pos φ)),
      hillRadius_pos Ψ₂ φ]
  obtain ⟨h00, h01, h10, h11⟩ := neg_one_zpow_sl2_apply k
  constructor <;> funext φ
  · rw [coadjointPullbackBasis_ψ₁, hillBasis_ψ₁_eq_radius_mul_cos Ψ₁ (f φ), h φ,
      cos_add_pi_mul_int, mul_div_right_comm, hrad φ, ODE.smul_ψ₁, h00, h01, zero_mul, add_zero,
      hillBasis_ψ₁_eq_radius_mul_cos Ψ₂ φ]; ring
  · rw [coadjointPullbackBasis_ψ₂, hillBasis_ψ₂_eq_radius_mul_sin Ψ₁ (f φ), h φ,
      sin_add_pi_mul_int, mul_div_right_comm, hrad φ, ODE.smul_ψ₂, h10, h11, zero_mul, zero_add,
      hillBasis_ψ₂_eq_radius_mul_sin Ψ₂ φ]; ring

/-- If a diffeomorphism $f \in \mathrm{Diff}^+(S^1)$ conjugates the polar angle lifts of $\Psi_1$
and $\Psi_2$ up to an integer multiple of $\pi$, then `virasoroAct f L₁ = L₂`. -/
theorem virasoroAct_eq_of_hillAngleLift_eq {L₁ L₂ : ℝ → ℝ} (Ψ₁ : ODE.HillBasis L₁)
    (Ψ₂ : ODE.HillBasis L₂) (f : Dynamics.CircleDiffLift (2 * Real.pi)) (k : ℤ)
    (h : ∀ φ : ℝ, hillAngleLift Ψ₁ (f φ) = hillAngleLift Ψ₂ φ + Real.pi * k) :
    virasoroAct f L₁ = L₂ := by
  obtain ⟨h1, h2⟩ := coadjointPullbackBasis_eq_of_hillAngleLift_eq Ψ₁ Ψ₂ f k h
  funext φ
  rw [(coadjointPullbackBasis Ψ₁ f).potential_eq φ, h1, h2,
    ← (((-1 : SL(2, ℝ)) ^ k) • Ψ₂).potential_eq φ]

/-! ### 3. Lifted $\mathrm{SL}(2,\mathbb{R})$ Action on Angles $\mathbb{R}$ -/

/-- Smooth lift to $\mathbb{R}$ of the projective action of $S \in \mathrm{SL}(2,\mathbb{R})$ on
polar angles $\theta \in \mathbb{R}$. -/
noncomputable def sl2AngleLift (S : SL(2, ℝ)) (θ : ℝ) : ℝ :=
  let u := fun t : ℝ ↦ S 0 0 * Real.cos t + S 0 1 * Real.sin t
  let v := fun t : ℝ ↦ S 1 0 * Real.cos t + S 1 1 * Real.sin t
  Complex.arg ((u 0 : ℂ) + Complex.I * (v 0 : ℂ)) + ∫ t in (0 : ℝ)..θ, (u t ^ 2 + v t ^ 2)⁻¹

theorem sl2AngleLift_def (S : SL(2, ℝ)) :
    sl2AngleLift S = fun θ ↦
      let u := fun t : ℝ ↦ S 0 0 * Real.cos t + S 0 1 * Real.sin t
      let v := fun t : ℝ ↦ S 1 0 * Real.cos t + S 1 1 * Real.sin t
      Complex.arg ((u 0 : ℂ) + Complex.I * (v 0 : ℂ)) +
        ∫ t in (0 : ℝ)..θ, (u t ^ 2 + v t ^ 2)⁻¹ := by rfl

private lemma sl2_uv_contDiff (S : SL(2, ℝ)) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ S 0 0 * Real.cos t + S 0 1 * Real.sin t) ∧
      ContDiff ℝ ∞ (fun t : ℝ ↦ S 1 0 * Real.cos t + S 1 1 * Real.sin t) :=
  ⟨(contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin),
   (contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin)⟩

private lemma sl2_uv_wronskian (S : SL(2, ℝ)) (t : ℝ) :
    (S 0 0 * Real.cos t + S 0 1 * Real.sin t) *
        deriv (fun s : ℝ ↦ S 1 0 * Real.cos s + S 1 1 * Real.sin s) t -
      deriv (fun s : ℝ ↦ S 0 0 * Real.cos s + S 0 1 * Real.sin s) t *
        (S 1 0 * Real.cos t + S 1 1 * Real.sin t) = 1 := by
  have hdu : HasDerivAt (fun s : ℝ ↦ S 0 0 * Real.cos s + S 0 1 * Real.sin s)
      (S 0 0 * (-Real.sin t) + S 0 1 * Real.cos t) t :=
    ((Real.hasDerivAt_cos t).const_mul (S 0 0)).add ((Real.hasDerivAt_sin t).const_mul (S 0 1))
  have hdv : HasDerivAt (fun s : ℝ ↦ S 1 0 * Real.cos s + S 1 1 * Real.sin s)
      (S 1 0 * (-Real.sin t) + S 1 1 * Real.cos t) t :=
    ((Real.hasDerivAt_cos t).const_mul (S 1 0)).add ((Real.hasDerivAt_sin t).const_mul (S 1 1))
  rw [hdu.deriv, hdv.deriv]
  have hdet : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact Matrix.SpecialLinearGroup.det_coe S
  linear_combination (Real.cos t ^ 2 + Real.sin t ^ 2) * hdet + Real.cos_sq_add_sin_sq t

theorem hasDerivAt_sl2AngleLift (S : SL(2, ℝ)) (θ : ℝ) :
    HasDerivAt (sl2AngleLift S)
      (((S 0 0 * Real.cos θ + S 0 1 * Real.sin θ) ^ 2 +
        (S 1 0 * Real.cos θ + S 1 1 * Real.sin θ) ^ 2)⁻¹) θ :=
  hasDerivAt_polarLift (sl2_uv_contDiff S).1 (sl2_uv_contDiff S).2 (sl2_uv_wronskian S) θ

theorem deriv_sl2AngleLift_pos (S : SL(2, ℝ)) (θ : ℝ) : 0 < deriv (sl2AngleLift S) θ := by
  rw [(hasDerivAt_sl2AngleLift S θ).deriv]
  exact inv_pos.mpr (wronskian_sum_sq_pos (sl2_uv_wronskian S) θ)

theorem contDiff_sl2AngleLift (S : SL(2, ℝ)) : ContDiff ℝ ∞ (sl2AngleLift S) :=
  contDiff_polarLift (sl2_uv_contDiff S).1 (sl2_uv_contDiff S).2 (sl2_uv_wronskian S)

theorem strictMono_sl2AngleLift (S : SL(2, ℝ)) : StrictMono (sl2AngleLift S) :=
  strictMono_of_deriv_pos (deriv_sl2AngleLift_pos S)

theorem sl2_cos_sin_eq_norm_mul_cos_sin (S : SL(2, ℝ)) (θ : ℝ) :
    let u := S 0 0 * Real.cos θ + S 0 1 * Real.sin θ
    let v := S 1 0 * Real.cos θ + S 1 1 * Real.sin θ
    let r := Real.sqrt (u ^ 2 + v ^ 2)
    0 < r ∧ u = r * Real.cos (sl2AngleLift S θ) ∧ v = r * Real.sin (sl2AngleLift S θ) :=
  ⟨Real.sqrt_pos.mpr (wronskian_sum_sq_pos (sl2_uv_wronskian S) θ),
   polarLift_cos_sin (sl2_uv_contDiff S).1 (sl2_uv_contDiff S).2 (sl2_uv_wronskian S) θ⟩

theorem sl2AngleLift_add_pi (S : SL(2, ℝ)) (θ : ℝ) :
    sl2AngleLift S (θ + Real.pi) = sl2AngleLift S θ + Real.pi := by
  have hdet : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact Matrix.SpecialLinearGroup.det_coe S
  have hsin (t : ℝ) :
      Real.sqrt ((S 0 0) ^ 2 + (S 1 0) ^ 2) *
        Real.sqrt ((S 0 0 * Real.cos t + S 0 1 * Real.sin t) ^ 2 +
          (S 1 0 * Real.cos t + S 1 1 * Real.sin t) ^ 2) *
        Real.sin (sl2AngleLift S t - sl2AngleLift S 0) = Real.sin t := by
    obtain ⟨_, hu0, hv0⟩ := sl2_cos_sin_eq_norm_mul_cos_sin S 0
    obtain ⟨_, hut, hvt⟩ := sl2_cos_sin_eq_norm_mul_cos_sin S t
    simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero] at hu0 hv0
    have hprod : (Real.sqrt (S 0 0 ^ 2 + S 1 0 ^ 2) * Real.cos (sl2AngleLift S 0)) *
        (Real.sqrt ((S 0 0 * Real.cos t + S 0 1 * Real.sin t) ^ 2 +
          (S 1 0 * Real.cos t + S 1 1 * Real.sin t) ^ 2) * Real.sin (sl2AngleLift S t)) -
        (Real.sqrt (S 0 0 ^ 2 + S 1 0 ^ 2) * Real.sin (sl2AngleLift S 0)) *
        (Real.sqrt ((S 0 0 * Real.cos t + S 0 1 * Real.sin t) ^ 2 +
          (S 1 0 * Real.cos t + S 1 1 * Real.sin t) ^ 2) * Real.cos (sl2AngleLift S t)) =
        S 0 0 * (S 1 0 * Real.cos t + S 1 1 * Real.sin t) -
          S 1 0 * (S 0 0 * Real.cos t + S 0 1 * Real.sin t) := by
      rw [← hu0, ← hv0, ← hut, ← hvt]
    rw [Real.sin_sub]
    linear_combination hprod + Real.sin t * hdet
  have hrpos (t : ℝ) : 0 < Real.sqrt ((S 0 0 * Real.cos t + S 0 1 * Real.sin t) ^ 2 +
      (S 1 0 * Real.cos t + S 1 1 * Real.sin t) ^ 2) :=
    (sl2_cos_sin_eq_norm_mul_cos_sin S t).1
  have hr0 : 0 < Real.sqrt ((S 0 0) ^ 2 + (S 1 0) ^ 2) := by
    simpa [Real.cos_zero, Real.sin_zero] using hrpos 0
  have hgt0 : 0 < sl2AngleLift S Real.pi - sl2AngleLift S 0 :=
    sub_pos.mpr (strictMono_sl2AngleLift S Real.pi_pos)
  have hle_pi : sl2AngleLift S Real.pi - sl2AngleLift S 0 ≤ Real.pi := by
    by_contra hlt
    push Not at hlt
    have hcont : Continuous (fun t ↦ sl2AngleLift S t - sl2AngleLift S 0) :=
      (contDiff_sl2AngleLift S).continuous.sub continuous_const
    obtain ⟨t, htIcc, ht⟩ := intermediate_value_Icc Real.pi_pos.le hcont.continuousOn
      ⟨by simp [Real.pi_pos.le], hlt.le⟩
    dsimp only at ht
    have ht0 : 0 < t := lt_of_le_of_ne htIcc.1 fun h0 ↦ by
      rw [← h0, sub_self] at ht; linarith [Real.pi_pos]
    have htpi : t < Real.pi := lt_of_le_of_ne htIcc.2 fun hpi ↦ by
      rw [hpi] at ht; linarith
    have hs := hsin t
    rw [ht, Real.sin_pi, mul_zero] at hs
    linarith [Real.sin_pos_of_pos_of_lt_pi ht0 htpi]
  have hpi : sl2AngleLift S Real.pi - sl2AngleLift S 0 = Real.pi := by
    refine le_antisymm hle_pi (le_of_not_gt fun hlt ↦ ?_)
    have hsp : 0 < Real.sin (sl2AngleLift S Real.pi - sl2AngleLift S 0) :=
      Real.sin_pos_of_pos_of_lt_pi hgt0 hlt
    have hprod := mul_pos (mul_pos hr0 (hrpos Real.pi)) hsp
    rw [hsin Real.pi, Real.sin_pi] at hprod
    exact lt_irrefl 0 hprod
  have hd_zero (x : ℝ) : deriv (fun t ↦ sl2AngleLift S (t + Real.pi) - sl2AngleLift S t) x = 0 := by
    have h1 := ((hasDerivAt_sl2AngleLift S (x + Real.pi)).comp x
      ((hasDerivAt_id' x).add_const Real.pi)).fun_sub (hasDerivAt_sl2AngleLift S x)
    have h1' : deriv (fun t ↦ sl2AngleLift S (t + Real.pi) - sl2AngleLift S t) x = _ := h1.deriv
    rw [h1']
    simp only [Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_one]
    ring
  have hconst : (fun t ↦ sl2AngleLift S (t + Real.pi) - sl2AngleLift S t) θ =
      (fun t ↦ sl2AngleLift S (t + Real.pi) - sl2AngleLift S t) 0 :=
    is_const_of_deriv_eq_zero
      (((contDiff_sl2AngleLift S).comp (contDiff_id.add contDiff_const)).differentiable
        (by decide) |>.sub ((contDiff_sl2AngleLift S).differentiable (by decide)))
      hd_zero θ 0
  dsimp only at hconst; rw [zero_add] at hconst; linarith

theorem sl2AngleLift_add_int_mul_pi (S : SL(2, ℝ)) (θ : ℝ) (k : ℤ) :
    sl2AngleLift S (θ + k * Real.pi) = sl2AngleLift S θ + k * Real.pi := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show θ + ((n : ℝ) + 1) * Real.pi = (θ + n * Real.pi) + Real.pi by ring,
      sl2AngleLift_add_pi, ih]; ring
  | pred n ih =>
    push_cast at ih ⊢
    have h := sl2AngleLift_add_pi S (θ + (-(n : ℝ) - 1) * Real.pi)
    rw [show θ + (-(n : ℝ) - 1) * Real.pi + Real.pi = θ + -(n : ℝ) * Real.pi by ring, ih] at h
    linarith

theorem surjective_sl2AngleLift (S : SL(2, ℝ)) : Function.Surjective (sl2AngleLift S) := by
  intro y
  let m : ℤ := ⌊(y - sl2AngleLift S 0) / Real.pi⌋
  let k : ℤ := ⌈(y - sl2AngleLift S 0) / Real.pi⌉
  have hm : (m : ℝ) * Real.pi ≤ y - sl2AngleLift S 0 :=
    (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
  have hk : y - sl2AngleLift S 0 ≤ (k : ℝ) * Real.pi :=
    (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil _)
  have hfa : sl2AngleLift S ((m : ℝ) * Real.pi) ≤ y := by
    have h0 := sl2AngleLift_add_int_mul_pi S 0 m; rw [zero_add] at h0; linarith
  have hfb : y ≤ sl2AngleLift S ((k : ℝ) * Real.pi) := by
    have h0 := sl2AngleLift_add_int_mul_pi S 0 k; rw [zero_add] at h0; linarith
  exact intermediate_value_Icc (hm.trans hk) (contDiff_sl2AngleLift S).continuous.continuousOn
    ⟨hfa, hfb⟩ |>.imp fun _ hx ↦ hx.2

theorem sl2AngleLift_sub_id_bounded (S : SL(2, ℝ)) :
    ∃ C : ℝ, ∀ θ : ℝ, |sl2AngleLift S θ - θ| ≤ C := by
  refine ⟨|sl2AngleLift S 0| + Real.pi, fun θ ↦ ?_⟩
  let k : ℤ := ⌊θ / Real.pi⌋
  let θ' : ℝ := θ - k * Real.pi
  have h0 : 0 ≤ θ' := by
    have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (θ / Real.pi)); linarith
  have hpi : θ' ≤ Real.pi := by
    have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (θ / Real.pi)); linarith
  have hshift : sl2AngleLift S θ - θ = sl2AngleLift S θ' - θ' := by
    have h1 := sl2AngleLift_add_int_mul_pi S θ' k
    rw [show θ' + (k : ℝ) * Real.pi = θ by dsimp [θ']; ring] at h1; linarith
  have hlo : sl2AngleLift S 0 ≤ sl2AngleLift S θ' := (strictMono_sl2AngleLift S).monotone h0
  have hhi : sl2AngleLift S θ' ≤ sl2AngleLift S 0 + Real.pi := by
    rw [← sl2AngleLift_add_pi S 0, zero_add]
    exact (strictMono_sl2AngleLift S).monotone hpi
  rw [hshift, abs_le]
  constructor <;> linarith [neg_abs_le (sl2AngleLift S 0), le_abs_self (sl2AngleLift S 0)]

theorem sl2AngleLift_comp (S₁ S₂ : SL(2, ℝ)) :
    ∃ k : ℤ, ∀ θ : ℝ,
      sl2AngleLift S₁ (sl2AngleLift S₂ θ) = sl2AngleLift (S₁ * S₂) θ + 2 * Real.pi * k := by
  have hcs (θ : ℝ) :
      Real.cos (sl2AngleLift S₁ (sl2AngleLift S₂ θ)) = Real.cos (sl2AngleLift (S₁ * S₂) θ) ∧
      Real.sin (sl2AngleLift S₁ (sl2AngleLift S₂ θ)) = Real.sin (sl2AngleLift (S₁ * S₂) θ) := by
    obtain ⟨hr2, hu2, hv2⟩ := sl2_cos_sin_eq_norm_mul_cos_sin S₂ θ
    obtain ⟨hr1, hu1, hv1⟩ := sl2_cos_sin_eq_norm_mul_cos_sin S₁ (sl2AngleLift S₂ θ)
    obtain ⟨hr12, hu12, hv12⟩ := sl2_cos_sin_eq_norm_mul_cos_sin (S₁ * S₂) θ
    have h0 : (S₁ * S₂) 0 0 * Real.cos θ + (S₁ * S₂) 0 1 * Real.sin θ =
        S₁ 0 0 * (S₂ 0 0 * Real.cos θ + S₂ 0 1 * Real.sin θ) +
          S₁ 0 1 * (S₂ 1 0 * Real.cos θ + S₂ 1 1 * Real.sin θ) := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h1 : (S₁ * S₂) 1 0 * Real.cos θ + (S₁ * S₂) 1 1 * Real.sin θ =
        S₁ 1 0 * (S₂ 0 0 * Real.cos θ + S₂ 0 1 * Real.sin θ) +
          S₁ 1 1 * (S₂ 1 0 * Real.cos θ + S₂ 1 1 * Real.sin θ) := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
    refine cos_sin_eq_of_polar_eq (mul_pos hr2 hr1) hr12 ?_ ?_
    · linear_combination hu12 - h0 - S₁ 0 0 * hu2 - S₁ 0 1 * hv2 -
        Real.sqrt ((S₂ 0 0 * Real.cos θ + S₂ 0 1 * Real.sin θ) ^ 2 +
          (S₂ 1 0 * Real.cos θ + S₂ 1 1 * Real.sin θ) ^ 2) * hu1
    · linear_combination hv12 - h1 - S₁ 1 0 * hu2 - S₁ 1 1 * hv2 -
        Real.sqrt ((S₂ 0 0 * Real.cos θ + S₂ 0 1 * Real.sin θ) ^ 2 +
          (S₂ 1 0 * Real.cos θ + S₂ 1 1 * Real.sin θ) ^ 2) * hv1
  exact exists_int_two_pi_of_differentiable_cos_sin_eq
    (((contDiff_sl2AngleLift S₁).comp (contDiff_sl2AngleLift S₂)).differentiable (by decide))
    ((contDiff_sl2AngleLift (S₁ * S₂)).differentiable (by decide))
    (fun θ ↦ (hcs θ).1) (fun θ ↦ (hcs θ).2)

theorem hillAngleLift_smul {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : ODE.HillBasis L) :
    ∃ k : ℤ, ∀ φ : ℝ,
      hillAngleLift (S • Ψ) φ = sl2AngleLift S (hillAngleLift Ψ φ) + 2 * Real.pi * k := by
  have hcs (φ : ℝ) :
      Real.cos (hillAngleLift (S • Ψ) φ) = Real.cos (sl2AngleLift S (hillAngleLift Ψ φ)) ∧
      Real.sin (hillAngleLift (S • Ψ) φ) = Real.sin (sl2AngleLift S (hillAngleLift Ψ φ)) := by
    obtain ⟨hrS, huS, hvS⟩ := sl2_cos_sin_eq_norm_mul_cos_sin S (hillAngleLift Ψ φ)
    refine cos_sin_eq_of_polar_eq (hillRadius_pos (S • Ψ) φ) (mul_pos (hillRadius_pos Ψ φ) hrS)
      ?_ ?_
    · rw [← hillBasis_ψ₁_eq_radius_mul_cos (S • Ψ) φ, ODE.smul_ψ₁,
        hillBasis_ψ₁_eq_radius_mul_cos Ψ φ, hillBasis_ψ₂_eq_radius_mul_sin Ψ φ]
      linear_combination hillRadius Ψ φ * huS
    · rw [← hillBasis_ψ₂_eq_radius_mul_sin (S • Ψ) φ, ODE.smul_ψ₂,
        hillBasis_ψ₁_eq_radius_mul_cos Ψ φ, hillBasis_ψ₂_eq_radius_mul_sin Ψ φ]
      linear_combination hillRadius Ψ φ * hvS
  exact exists_int_two_pi_of_differentiable_cos_sin_eq
    ((contDiff_hillAngleLift (S • Ψ)).differentiable (by decide))
    (((contDiff_sl2AngleLift S).comp (contDiff_hillAngleLift Ψ)).differentiable (by decide))
    (fun φ ↦ (hcs φ).1) (fun φ ↦ (hcs φ).2)

theorem hillAngleLift_add_period {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    ∃ k : ℤ, ∀ φ : ℝ,
      hillAngleLift Ψ (φ + 2 * Real.pi) =
        sl2AngleLift (Ψ.monodromyMatrix (2 * Real.pi)) (hillAngleLift Ψ φ) + 2 * Real.pi * k := by
  have hshift : ∃ k₁ : ℤ, ∀ φ : ℝ,
      hillAngleLift Ψ (φ + 2 * Real.pi) = hillAngleLift (Ψ.shift hper) φ + 2 * Real.pi * k₁ := by
    have hcs (φ : ℝ) :
        Real.cos (hillAngleLift Ψ (φ + 2 * Real.pi)) = Real.cos (hillAngleLift (Ψ.shift hper) φ) ∧
        Real.sin (hillAngleLift Ψ (φ + 2 * Real.pi)) =
          Real.sin (hillAngleLift (Ψ.shift hper) φ) := by
      refine cos_sin_eq_of_polar_eq (hillRadius_pos Ψ (φ + 2 * Real.pi))
        (hillRadius_pos (Ψ.shift hper) φ) ?_ ?_
      · rw [← hillBasis_ψ₁_eq_radius_mul_cos, ← hillBasis_ψ₁_eq_radius_mul_cos, Ψ.shift_ψ₁]
      · rw [← hillBasis_ψ₂_eq_radius_mul_sin, ← hillBasis_ψ₂_eq_radius_mul_sin, Ψ.shift_ψ₂]
    exact exists_int_two_pi_of_differentiable_cos_sin_eq
      (((contDiff_hillAngleLift Ψ).comp (contDiff_id.add contDiff_const)).differentiable
        (by decide))
      ((contDiff_hillAngleLift (Ψ.shift hper)).differentiable (by decide))
      (fun φ ↦ (hcs φ).1) (fun φ ↦ (hcs φ).2)
  obtain ⟨k₁, hk₁⟩ := hshift
  obtain ⟨k₂, hk₂⟩ := hillAngleLift_smul (Ψ.monodromyMatrix (2 * Real.pi)) Ψ
  rw [← Ψ.shift_eq_monodromyMatrix_smul hper] at hk₂
  exact ⟨k₁ + k₂, fun φ ↦ by push_cast; linarith [hk₁ φ, hk₂ φ]⟩

/-! ### 4. Model Formulas for `sl2AngleLift` -/

theorem sl2AngleLift_one (θ : ℝ) : sl2AngleLift 1 θ = θ := by
  rw [sl2AngleLift_def]
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, one_mul, zero_mul, add_zero, zero_add,
    Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
    Complex.arg_one, Real.cos_sq_add_sin_sq, inv_one, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, mul_one]

theorem sl2AngleLift_neg_one (θ : ℝ) : sl2AngleLift (-1) θ = θ + Real.pi := by
  rw [sl2AngleLift_def]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
    not_false_eq_true, one_ne_zero, neg_zero, neg_one_mul, zero_mul, add_zero, zero_add,
    Real.cos_zero, Real.sin_zero, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero,
    mul_zero, Complex.arg_neg_one, neg_sq, Real.cos_sq_add_sin_sq, inv_one,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  ring

theorem sl2AngleLift_neg (S : SL(2, ℝ)) :
    ∃ k : ℤ, ∀ θ, sl2AngleLift (-S) θ = sl2AngleLift S θ + Real.pi + 2 * Real.pi * k := by
  obtain ⟨k, hk⟩ := sl2AngleLift_comp (-1) S
  refine ⟨-k, fun θ ↦ ?_⟩
  have h := hk θ
  rw [sl2AngleLift_neg_one, neg_one_mul] at h
  push_cast; linarith

theorem sl2AngleLift_ellipticModel (α : ℝ) :
    ∃ k : ℤ, ∀ θ, sl2AngleLift (ellipticModel α) θ = θ + Real.pi * α + 2 * Real.pi * k := by
  have hcs (θ : ℝ) :
      Real.cos (sl2AngleLift (ellipticModel α) θ) = Real.cos (θ + Real.pi * α) ∧
      Real.sin (sl2AngleLift (ellipticModel α) θ) = Real.sin (θ + Real.pi * α) := by
    obtain ⟨_, hu, hv⟩ := sl2_cos_sin_eq_norm_mul_cos_sin (ellipticModel α) θ
    simp only [ellipticModel_apply_zero_zero, ellipticModel_apply_zero_one,
      ellipticModel_apply_one_zero, ellipticModel_apply_one_one] at hu hv
    have hu' : Real.cos (Real.pi * α) * Real.cos θ + -Real.sin (Real.pi * α) * Real.sin θ =
        Real.cos (θ + Real.pi * α) := by rw [Real.cos_add]; ring
    have hv' : Real.sin (Real.pi * α) * Real.cos θ + Real.cos (Real.pi * α) * Real.sin θ =
        Real.sin (θ + Real.pi * α) := by rw [Real.sin_add]; ring
    rw [hu', hv', Real.cos_sq_add_sin_sq, Real.sqrt_one, one_mul] at hu hv
    exact ⟨hu.symm, hv.symm⟩
  exact exists_int_two_pi_of_differentiable_cos_sin_eq
    ((contDiff_sl2AngleLift (ellipticModel α)).differentiable (by decide))
    (differentiable_id.add_const (Real.pi * α)) (fun θ ↦ (hcs θ).1) (fun θ ↦ (hcs θ).2)

private lemma eq_pi_div_two_of_cos_eq_zero {y : ℝ} (hlo : -(Real.pi / 2) < y)
    (hhi : y < 3 * Real.pi / 2) (hcos : Real.cos y = 0) : y = Real.pi / 2 := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
  have hi1 : (-1 : ℤ) < 2 * k + 1 := by
    exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < 2 * k + 1)
  have hi2 : 2 * k + 1 < (3 : ℤ) := by
    exact_mod_cast (by nlinarith [Real.pi_pos] : 2 * (k : ℝ) + 1 < 3)
  have hk0 : k = 0 := by omega
  rw [hk0] at hk; push_cast at hk; linarith

theorem sl2AngleLift_hyperbolicModel_zero (ℓ : ℝ) :
    sl2AngleLift (hyperbolicModel ℓ) 0 = 0 := by
  rw [sl2AngleLift_def]
  simp only [hyperbolicModel_apply_zero_zero, hyperbolicModel_apply_zero_one,
    hyperbolicModel_apply_one_zero, hyperbolicModel_apply_one_one, Real.cos_zero, Real.sin_zero,
    mul_one, mul_zero, add_zero, Complex.ofReal_zero, intervalIntegral.integral_same]
  exact Complex.arg_ofReal_of_nonneg (Real.exp_pos _).le

theorem sl2AngleLift_hyperbolicModel_pi_div_two (ℓ : ℝ) :
    sl2AngleLift (hyperbolicModel ℓ) (Real.pi / 2) = Real.pi / 2 := by
  set y := sl2AngleLift (hyperbolicModel ℓ) (Real.pi / 2)
  have hgt : 0 < y := by
    rw [← sl2AngleLift_hyperbolicModel_zero ℓ]
    exact strictMono_sl2AngleLift _ (by linarith [Real.pi_pos])
  have hlt : y < Real.pi := by
    have hpi : sl2AngleLift (hyperbolicModel ℓ) Real.pi = Real.pi := by
      have := sl2AngleLift_add_pi (hyperbolicModel ℓ) 0
      rw [zero_add, sl2AngleLift_hyperbolicModel_zero, zero_add] at this; exact this
    rw [← hpi]; exact strictMono_sl2AngleLift _ (by linarith [Real.pi_pos])
  obtain ⟨hr, hu, _⟩ := sl2_cos_sin_eq_norm_mul_cos_sin (hyperbolicModel ℓ) (Real.pi / 2)
  simp only [hyperbolicModel_apply_zero_zero, hyperbolicModel_apply_zero_one,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_mul, add_zero] at hr hu
  exact eq_pi_div_two_of_cos_eq_zero (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    ((mul_eq_zero.mp hu.symm).resolve_left hr.ne')

theorem sl2AngleLift_hyperbolicModel_add (ℓ₁ ℓ₂ θ : ℝ) :
    sl2AngleLift (hyperbolicModel (ℓ₁ + ℓ₂)) θ =
      sl2AngleLift (hyperbolicModel ℓ₁) (sl2AngleLift (hyperbolicModel ℓ₂) θ) := by
  obtain ⟨k, hk⟩ := sl2AngleLift_comp (hyperbolicModel ℓ₁) (hyperbolicModel ℓ₂)
  rw [← Matrix.SpecialLinearGroup.hyperbolicModel_add] at hk
  have h0 := hk 0
  rw [sl2AngleLift_hyperbolicModel_zero, sl2AngleLift_hyperbolicModel_zero,
    sl2AngleLift_hyperbolicModel_zero, zero_add] at h0
  have hk0 : (k : ℝ) = 0 := by nlinarith [Real.pi_pos]
  have h := hk θ; rw [hk0, mul_zero, add_zero] at h; exact h.symm

theorem sl2AngleLift_parabolicLowerModel_pi_div_two (s : ℝ) :
    sl2AngleLift (parabolicLowerModel s) (Real.pi / 2) = Real.pi / 2 := by
  set y := sl2AngleLift (parabolicLowerModel s) (Real.pi / 2)
  set y0 := sl2AngleLift (parabolicLowerModel s) 0
  have hy0_eq : y0 = Complex.arg (1 + Complex.I * (s : ℂ)) := by
    dsimp [y0]; rw [sl2AngleLift_def]
    simp [parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_zero_one,
      parabolicLowerModel_apply_one_zero, parabolicLowerModel_apply_one_one]
  have hy0_abs : |y0| < Real.pi / 2 := by
    rw [hy0_eq, Complex.abs_arg_lt_pi_div_two_iff]; left; simp
  have hgt : y0 < y := strictMono_sl2AngleLift _ (by linarith [Real.pi_pos])
  have hlt : y < y0 + Real.pi := by
    rw [← sl2AngleLift_add_pi (parabolicLowerModel s) 0, zero_add]
    exact strictMono_sl2AngleLift _ (by linarith [Real.pi_pos])
  obtain ⟨hr, hu, _⟩ := sl2_cos_sin_eq_norm_mul_cos_sin (parabolicLowerModel s) (Real.pi / 2)
  simp only [parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_zero_one,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_mul, add_zero] at hr hu
  exact eq_pi_div_two_of_cos_eq_zero (by linarith [(abs_lt.mp hy0_abs).1])
    (by linarith [(abs_lt.mp hy0_abs).2]) ((mul_eq_zero.mp hu.symm).resolve_left hr.ne')

theorem sl2AngleLift_parabolicLowerModel_add (s₁ s₂ θ : ℝ) :
    sl2AngleLift (parabolicLowerModel (s₁ + s₂)) θ =
      sl2AngleLift (parabolicLowerModel s₁) (sl2AngleLift (parabolicLowerModel s₂) θ) := by
  obtain ⟨k, hk⟩ := sl2AngleLift_comp (parabolicLowerModel s₁) (parabolicLowerModel s₂)
  rw [← Matrix.SpecialLinearGroup.parabolicLowerModel_add] at hk
  have h0 := hk (Real.pi / 2)
  rw [sl2AngleLift_parabolicLowerModel_pi_div_two, sl2AngleLift_parabolicLowerModel_pi_div_two,
    sl2AngleLift_parabolicLowerModel_pi_div_two] at h0
  have hk0 : (k : ℝ) = 0 := by nlinarith [Real.pi_pos]
  have h := hk θ
  rw [hk0, mul_zero, add_zero] at h
  exact h.symm

/-! ### 5. General Rotation Number and Winding Number of Periodic Hill Bases -/

/-- Projective rotation number
$\rho(\Psi) = \lim_{k \to \infty} \frac{\theta_\Psi(2\pi k) - \theta_\Psi(0)}{k\pi}$
of a Wronskian-normalized Hill basis $\Psi$. -/
noncomputable def hillRotationNumber {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun k : ℕ ↦ (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi))

theorem hillRotationNumber_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    hillRotationNumber Ψ = Filter.limUnder Filter.atTop
      (fun k : ℕ ↦ (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi)) := by
  rfl

/-- Integer winding number $n(\Psi) = \lfloor \rho(\Psi) \rfloor \in \mathbb{N}$ of a
Wronskian-normalized Hill basis $\Psi$ (Appendix A.5). -/
noncomputable def hillWindingNumber {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) : ℕ :=
  Nat.floor (hillRotationNumber Ψ)

theorem hillWindingNumber_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    hillWindingNumber Ψ = Nat.floor (hillRotationNumber Ψ) := by rfl

private lemma tendsto_div_nat_mul_pi_zero (C : ℝ) :
    Tendsto (fun k : ℕ ↦ C / ((k : ℝ) * Real.pi)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (C / Real.pi) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine h1.congr fun k ↦ ?_
  rw [div_div, mul_comm]

private lemma tendsto_of_abs_sub_le_const {a b : ℕ → ℝ} {ρ C : ℝ}
    (ha : Tendsto (fun k : ℕ ↦ a k / ((k : ℝ) * Real.pi)) atTop (𝓝 ρ))
    (hdiff : ∀ k : ℕ, |b k - a k| ≤ C) :
    Tendsto (fun k : ℕ ↦ b k / ((k : ℝ) * Real.pi)) atTop (𝓝 ρ) := by
  have h0 : Tendsto (fun k : ℕ ↦ (b k - a k) / ((k : ℝ) * Real.pi)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k : ℕ ↦ C / ((k : ℝ) * Real.pi)) ?_
      (tendsto_div_nat_mul_pi_zero C)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos : 0 < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hdiff k) hpos.le
  have hsum := ha.add h0
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hne : ((k : ℝ) * Real.pi) ≠ 0 := (mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos).ne'
  field_simp [hne]; ring

private lemma hillAngleLift_iter_period {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    ∃ c : ℤ, ∀ (φ : ℝ) (k : ℕ),
      hillAngleLift Ψ (φ + 2 * Real.pi * k) =
        (fun x ↦ sl2AngleLift (Ψ.monodromyMatrix (2 * Real.pi)) x + 2 * Real.pi * c)^[k]
          (hillAngleLift Ψ φ) := by
  obtain ⟨c, hc⟩ := hillAngleLift_add_period Ψ hper
  refine ⟨c, fun φ k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [show φ + 2 * Real.pi * ((n : ℝ) + 1) = (φ + 2 * Real.pi * n) + 2 * Real.pi by ring,
      hc, ih, Function.iterate_succ_apply']

private lemma iterate_sl2_add_int_mul_pi (M : SL(2, ℝ)) (c : ℤ) (k : ℕ) (x : ℝ) (m : ℤ) :
    (fun t ↦ sl2AngleLift M t + 2 * Real.pi * c)^[k] (x + m * Real.pi) =
      (fun t ↦ sl2AngleLift M t + 2 * Real.pi * c)^[k] x + m * Real.pi := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      sl2AngleLift_add_int_mul_pi]; ring

private lemma iterate_sl2_sub_bounded (M : SL(2, ℝ)) (c : ℤ) (x y : ℝ) :
    ∃ B : ℝ, ∀ k : ℕ,
      |(fun t ↦ sl2AngleLift M t + 2 * Real.pi * c)^[k] y -
        (fun t ↦ sl2AngleLift M t + 2 * Real.pi * c)^[k] x| ≤ B := by
  let T := fun t ↦ sl2AngleLift M t + 2 * Real.pi * c
  have hmono : Monotone T := ((strictMono_sl2AngleLift M).monotone).add_const _
  let n : ℤ := ⌊(y - x) / Real.pi⌋
  have hlo : x + n * Real.pi ≤ y := by
    have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((y - x) / Real.pi)); linarith
  have hhi : y ≤ x + (n + 1 : ℤ) * Real.pi := by
    have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((y - x) / Real.pi))
    push_cast; linarith
  refine ⟨(|(n : ℝ)| + 1) * Real.pi, fun k ↦ ?_⟩
  have h1 : T^[k] x + n * Real.pi ≤ T^[k] y := by
    rw [← iterate_sl2_add_int_mul_pi M c k x n]
    exact (hmono.iterate k) hlo
  have h2 : T^[k] y ≤ T^[k] x + (n + 1 : ℤ) * Real.pi := by
    rw [← iterate_sl2_add_int_mul_pi M c k x (n + 1)]
    exact (hmono.iterate k) hhi
  push_cast at h2
  rw [abs_le]
  constructor <;> nlinarith [Real.pi_pos, neg_abs_le (n : ℝ), le_abs_self (n : ℝ)]

private lemma exists_tendsto_hillRotation_of_shift {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (β : ℝ)
    (hM : ∀ x, sl2AngleLift (Ψ.monodromyMatrix (2 * Real.pi)) x = x + β) :
    ∃ ρ : ℝ, Tendsto (fun k : ℕ ↦
      (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi)) atTop (𝓝 ρ) := by
  obtain ⟨c, hc⟩ := hillAngleLift_iter_period Ψ hper
  refine ⟨(β + 2 * Real.pi * c) / Real.pi, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hiter (n : ℕ) (x : ℝ) :
      (fun t ↦ sl2AngleLift (Ψ.monodromyMatrix (2 * Real.pi)) t + 2 * Real.pi * c)^[n] x =
        x + n * (β + 2 * Real.pi * c) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hM]; push_cast; ring
  have hk_eq := hc 0 k
  rw [zero_add, hiter k (hillAngleLift Ψ 0)] at hk_eq
  rw [hk_eq]
  have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hk0, hpi0]; ring

private lemma exists_tendsto_hillRotation_of_fixed_pi_div_two {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (m : ℤ)
    (hM : sl2AngleLift (Ψ.monodromyMatrix (2 * Real.pi)) (Real.pi / 2) =
      Real.pi / 2 + m * Real.pi) :
    ∃ ρ : ℝ, Tendsto (fun k : ℕ ↦
      (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi)) atTop (𝓝 ρ) := by
  obtain ⟨c, hc⟩ := hillAngleLift_iter_period Ψ hper
  let M := Ψ.monodromyMatrix (2 * Real.pi)
  let T := fun t ↦ sl2AngleLift M t + 2 * Real.pi * c
  have hfix (k : ℕ) : T^[k] (Real.pi / 2) =
    Real.pi / 2 + (k : ℝ) * ((m + 2 * c : ℤ) * Real.pi) := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have h1 : Real.pi / 2 + (n : ℝ) * ((m + 2 * c : ℤ) * Real.pi) =
          Real.pi / 2 + (n * (m + 2 * c) : ℤ) * Real.pi := by push_cast; ring
      dsimp [T]
      rw [h1, sl2AngleLift_add_int_mul_pi, hM]
      push_cast; ring
  obtain ⟨B, hB⟩ := iterate_sl2_sub_bounded M c (Real.pi / 2) (hillAngleLift Ψ 0)
  refine ⟨(m + 2 * c : ℤ), tendsto_of_abs_sub_le_const (a := fun k : ℕ ↦
      (k : ℝ) * ((m + 2 * c : ℤ) * Real.pi)) (C := B + |Real.pi / 2 - hillAngleLift Ψ 0|) ?_ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hne : (k : ℝ) * Real.pi ≠ 0 := (mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos).ne'
    field_simp [hne]
  · intro k
    have hk_eq := hc 0 k; rw [zero_add] at hk_eq; rw [hk_eq]
    have hrewrite : T^[k] (hillAngleLift Ψ 0) - hillAngleLift Ψ 0 -
        (k : ℝ) * ((m + 2 * c : ℤ) * Real.pi) =
        (T^[k] (hillAngleLift Ψ 0) - T^[k] (Real.pi / 2)) +
          (Real.pi / 2 - hillAngleLift Ψ 0) := by rw [hfix k]; ring
    rw [hrewrite]
    exact (abs_add_le _ _).trans (add_le_add (hB k) le_rfl)

private lemma exists_tendsto_hillRotation_of_smul {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : ODE.HillBasis L)
    {ρ : ℝ}
    (h : Tendsto (fun k : ℕ ↦
      (hillAngleLift (S • Ψ) (2 * Real.pi * k) - hillAngleLift (S • Ψ) 0) / (k * Real.pi))
      atTop (𝓝 ρ)) :
    Tendsto (fun k : ℕ ↦
      (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi)) atTop (𝓝 ρ) := by
  obtain ⟨m, hm⟩ := hillAngleLift_smul S Ψ
  obtain ⟨C, hC⟩ := sl2AngleLift_sub_id_bounded S
  refine tendsto_of_abs_sub_le_const h (C := 2 * C) fun k ↦ ?_
  have h1 := hm (2 * Real.pi * k); have h0 := hm 0
  have hrewrite : (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) -
      (hillAngleLift (S • Ψ) (2 * Real.pi * k) - hillAngleLift (S • Ψ) 0) =
      -(sl2AngleLift S (hillAngleLift Ψ (2 * Real.pi * k)) - hillAngleLift Ψ (2 * Real.pi * k)) +
        (sl2AngleLift S (hillAngleLift Ψ 0) - hillAngleLift Ψ 0) := by linarith
  rw [hrewrite]
  calc _ ≤ |-(sl2AngleLift S (hillAngleLift Ψ (2 * Real.pi * k)) -
            hillAngleLift Ψ (2 * Real.pi * k))| +
          |sl2AngleLift S (hillAngleLift Ψ 0) - hillAngleLift Ψ 0| := abs_add_le _ _
    _ = |sl2AngleLift S (hillAngleLift Ψ (2 * Real.pi * k)) - hillAngleLift Ψ (2 * Real.pi * k)| +
          |sl2AngleLift S (hillAngleLift Ψ 0) - hillAngleLift Ψ 0| := by rw [abs_neg]
    _ ≤ C + C := add_le_add (hC _) (hC _)
    _ = 2 * C := by ring

theorem tendsto_hillRotationNumber_of_periodic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    Filter.Tendsto (fun k : ℕ ↦
      (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi))
      Filter.atTop (nhds (hillRotationNumber Ψ)) := by
  suffices h : ∃ ρ : ℝ, Tendsto (fun k : ℕ ↦
      (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi)) atTop (𝓝 ρ) by
    exact tendsto_nhds_limUnder h
  have hconj : ∀ {N : SL(2, ℝ)}, IsConj (Ψ.monodromyMatrix (2 * Real.pi)) N →
      ∃ S : SL(2, ℝ), (S • Ψ).monodromyMatrix (2 * Real.pi) = N := fun {N} hc ↦ by
    obtain ⟨S, hS⟩ := isConj_iff.mp hc
    exact ⟨S, by rw [ODE.HillBasis.monodromyMatrix_smul, hS]⟩
  have hfixed_pos : ∀ {N : SL(2, ℝ)}, IsConj (Ψ.monodromyMatrix (2 * Real.pi)) N →
      sl2AngleLift N (Real.pi / 2) = Real.pi / 2 →
      ∃ ρ : ℝ, Tendsto (fun k : ℕ ↦
        (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi)) atTop (𝓝 ρ) := by
    intro N hc hN
    obtain ⟨S, hS⟩ := hconj hc
    obtain ⟨ρ, hρ⟩ := exists_tendsto_hillRotation_of_fixed_pi_div_two (S • Ψ) hper 0 (by
      rw [hS, hN]; simp)
    exact ⟨ρ, exists_tendsto_hillRotation_of_smul S Ψ hρ⟩
  have hfixed_neg : ∀ {N : SL(2, ℝ)}, IsConj (Ψ.monodromyMatrix (2 * Real.pi)) (-N) →
      sl2AngleLift N (Real.pi / 2) = Real.pi / 2 →
      ∃ ρ : ℝ, Tendsto (fun k : ℕ ↦
        (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi)) atTop (𝓝 ρ) := by
    intro N hc hN
    obtain ⟨S, hS⟩ := hconj hc
    obtain ⟨m, hm⟩ := sl2AngleLift_neg N
    obtain ⟨ρ, hρ⟩ := exists_tendsto_hillRotation_of_fixed_pi_div_two (S • Ψ) hper (1 + 2 * m) (by
      rw [hS, hm, hN]; push_cast; ring)
    exact ⟨ρ, exists_tendsto_hillRotation_of_smul S Ψ hρ⟩
  rcases (sl2_conjugacy_classification (Ψ.monodromyMatrix (2 * Real.pi))).1 with
    (h1 | h1) | ⟨α, _, hc | hc⟩ | ⟨ℓ, _, hc | hc⟩ | (hc | hc | hc | hc)
  · exact exists_tendsto_hillRotation_of_shift Ψ hper 0 fun x ↦ by
      rw [h1, sl2AngleLift_one, add_zero]
  · exact exists_tendsto_hillRotation_of_shift Ψ hper Real.pi fun x ↦ by
      rw [h1, sl2AngleLift_neg_one]
  · obtain ⟨S, hS⟩ := hconj hc; obtain ⟨m, hm⟩ := sl2AngleLift_ellipticModel α
    obtain ⟨ρ, hρ⟩ := exists_tendsto_hillRotation_of_shift (S • Ψ) hper
      (Real.pi * α + 2 * Real.pi * m) fun x ↦ by rw [hS, hm x]; ring
    exact ⟨ρ, exists_tendsto_hillRotation_of_smul S Ψ hρ⟩
  · obtain ⟨S, hS⟩ := hconj hc
    obtain ⟨m₁, hm₁⟩ := sl2AngleLift_neg (ellipticModel α)
    obtain ⟨m₂, hm₂⟩ := sl2AngleLift_ellipticModel α
    obtain ⟨ρ, hρ⟩ := exists_tendsto_hillRotation_of_shift (S • Ψ) hper
      (Real.pi * α + 2 * Real.pi * m₂ + Real.pi + 2 * Real.pi * m₁) fun x ↦ by
        rw [hS, hm₁ x, hm₂ x]; ring
    exact ⟨ρ, exists_tendsto_hillRotation_of_smul S Ψ hρ⟩
  · exact hfixed_pos hc (sl2AngleLift_hyperbolicModel_pi_div_two ℓ)
  · exact hfixed_neg hc (sl2AngleLift_hyperbolicModel_pi_div_two ℓ)
  · exact hfixed_pos hc (sl2AngleLift_parabolicLowerModel_pi_div_two 1)
  · exact hfixed_neg hc (sl2AngleLift_parabolicLowerModel_pi_div_two 1)
  · exact hfixed_pos hc (sl2AngleLift_parabolicLowerModel_pi_div_two (-1))
  · exact hfixed_neg hc (sl2AngleLift_parabolicLowerModel_pi_div_two (-1))

theorem hillRotationNumber_nonneg_of_periodic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) : 0 ≤ hillRotationNumber Ψ := by
  refine ge_of_tendsto' (tendsto_hillRotationNumber_of_periodic Ψ hper) fun k ↦ ?_
  refine div_nonneg (sub_nonneg.mpr ?_) (mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le)
  exact (strictMono_hillAngleLift Ψ).monotone (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg k))

theorem hillRotationNumber_smul {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    hillRotationNumber (S • Ψ) = hillRotationNumber Ψ := by
  have h1 := tendsto_hillRotationNumber_of_periodic (S • Ψ) hper
  exact tendsto_nhds_unique (exists_tendsto_hillRotation_of_smul S Ψ h1)
    (tendsto_hillRotationNumber_of_periodic Ψ hper)

theorem hillWindingNumber_smul {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    hillWindingNumber (S • Ψ) = hillWindingNumber Ψ := by
  simp only [hillWindingNumber_def, hillRotationNumber_smul S Ψ hper]

theorem hillRotationNumber_coadjointPullbackBasis {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    hillRotationNumber (coadjointPullbackBasis Ψ f) = hillRotationNumber Ψ := by
  have hper_f : Function.Periodic (virasoroAct f L) (2 * Real.pi) :=
    virasoroAct_def f L ▸ Dynamics.periodic_virasoroCoadjointAction (1 / 2) f hper
  have h1 := tendsto_hillRotationNumber_of_periodic (coadjointPullbackBasis Ψ f) hper_f
  have h2 := tendsto_hillRotationNumber_of_periodic Ψ hper
  obtain ⟨m, hm⟩ := hillAngleLift_coadjointPullbackBasis Ψ f
  obtain ⟨c, hc⟩ := hillAngleLift_iter_period Ψ hper
  obtain ⟨B, hB⟩ := iterate_sl2_sub_bounded (Ψ.monodromyMatrix (2 * Real.pi)) c
    (hillAngleLift Ψ 0) (hillAngleLift Ψ (f 0))
  have h3 : Tendsto (fun k : ℕ ↦
      (hillAngleLift (coadjointPullbackBasis Ψ f) (2 * Real.pi * k) -
        hillAngleLift (coadjointPullbackBasis Ψ f) 0) / (k * Real.pi))
      atTop (𝓝 (hillRotationNumber Ψ)) := by
    refine tendsto_of_abs_sub_le_const h2 (C := B + |hillAngleLift Ψ (f 0) - hillAngleLift Ψ 0|)
      fun k ↦ ?_
    have hf_k : f (2 * Real.pi * k) = f 0 + 2 * Real.pi * k := by
      have h0 := f.add_int_mul_period 0 (k : ℤ); rw [zero_add] at h0
      rw [show 2 * Real.pi * (k : ℝ) = ((k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, h0]
    let T := fun t ↦ sl2AngleLift (Ψ.monodromyMatrix (2 * Real.pi)) t + 2 * Real.pi * c
    have hdiff : (hillAngleLift (coadjointPullbackBasis Ψ f) (2 * Real.pi * k) -
        hillAngleLift (coadjointPullbackBasis Ψ f) 0) -
        (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) =
        (T^[k] (hillAngleLift Ψ (f 0)) - T^[k] (hillAngleLift Ψ 0)) -
          (hillAngleLift Ψ (f 0) - hillAngleLift Ψ 0) := by
      rw [hm (2 * Real.pi * k), hm 0, hf_k, hc (f 0) k]
      have h0k := hc 0 k; rw [zero_add] at h0k; rw [h0k]; ring
    rw [hdiff]
    exact (abs_sub _ _).trans (add_le_add (hB k) le_rfl)
  exact tendsto_nhds_unique h1 h3

theorem hillWindingNumber_coadjointPullbackBasis {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    hillWindingNumber (coadjointPullbackBasis Ψ f) = hillWindingNumber Ψ := by
  simp only [hillWindingNumber_def, hillRotationNumber_coadjointPullbackBasis Ψ hper f]

theorem hillWindingNumber_eq_of_mem_coadjointOrbit {L L' : ℝ → ℝ}
    (hper : Function.Periodic L (2 * Real.pi)) (horb : L' ∈ coadjointOrbit L)
    (Ψ : ODE.HillBasis L) (Φ : ODE.HillBasis L') :
    hillWindingNumber Φ = hillWindingNumber Ψ := by
  obtain ⟨f, rfl⟩ := mem_coadjointOrbit_iff.mp horb
  have hper_f : Function.Periodic (virasoroAct f L) (2 * Real.pi) :=
    virasoroAct_def f L ▸ Dynamics.periodic_virasoroCoadjointAction (1 / 2) f hper
  obtain ⟨S, rfl, -⟩ := ODE.existsUnique_smul_eq (coadjointPullbackBasis Ψ f) Φ
  rw [hillWindingNumber_smul S (coadjointPullbackBasis Ψ f) hper_f,
    hillWindingNumber_coadjointPullbackBasis Ψ hper f]

/-! ### 6. Pressley–Segal Column-Angle Lemma (Appendix A.5) -/

/-- Pressley–Segal column-angle lemma: if the two columns of $h \in \mathrm{SL}(2,\mathbb{R})$
are written in polar coordinates as $(r_1 \cos\alpha_1, r_1 \sin\alpha_1)^\top$ and
$(-r_2 \sin\alpha_2, r_2 \cos\alpha_2)^\top$ with $r_1, r_2 > 0$, then
$\cos(\alpha_2 - \alpha_1) > 0$. -/
theorem sl2_column_angle_diff_cos_pos (h : SL(2, ℝ)) (r₁ r₂ α₁ α₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h00 : h 0 0 = r₁ * Real.cos α₁) (h10 : h 1 0 = r₁ * Real.sin α₁)
    (h01 : h 0 1 = -r₂ * Real.sin α₂) (h11 : h 1 1 = r₂ * Real.cos α₂) :
    0 < Real.cos (α₂ - α₁) := by
  have hdet := Matrix.SpecialLinearGroup.det_coe h
  rw [Matrix.det_fin_two, h00, h10, h01, h11] at hdet
  have hprod : r₁ * r₂ * Real.cos (α₂ - α₁) = 1 := by
    rw [Real.cos_sub]; linear_combination hdet
  exact pos_of_mul_pos_right (hprod.symm ▸ zero_lt_one) (mul_pos hr₁ hr₂).le

end Papers.arxiv_2410_01302
