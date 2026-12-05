module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Jaćimović and David Kalaj, "Conformal and holomorphic barycenters in hyperbolic balls",
arXiv:2410.02257, https://arxiv.org/abs/2410.02257. Original paper copyright (c) 2024
Vladimir Jaćimović and David Kalaj, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Hyperbolic.MobiusGyrovector
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Poincaré Ball Metric, Möbius Transformations, and Hyperbolic Measure

This module formalizes the Poincaré unit-ball preliminaries of Section 2.1 and Section 2.2.1 of
Vladimir Jaćimović and David Kalaj, *"Conformal and holomorphic barycenters in hyperbolic balls"*
(`arXiv:2410.02257`):

* The Poincaré-Möbius denominator `poincareDenom` (`ρ(x, a)`) and Poincaré distance `poincareDist`
  (`d_h(x, y)`), linked directly to `Metric.PoincareBall`.
* Involutive Möbius reflections `poincareReflection` (`h_a`) and general Möbius ball automorphisms
  `poincareMoebius` (`U ∘ h_a`), with norm-defect, involution, isometric invariance, and the
  orthogonal conjugation law `h_{m(c)} ∘ m = A ∘ h_c`.
* Exact Jacobian determinant `abs_det_fderiv_poincareReflection` and conformal invariance of the
  Poincaré hyperbolic volume measure `poincareMeasure` (for both measurable and null-measurable
  sets).

## Main declarations

* `Papers.arxiv_2410_02257.poincareDenom`, `Papers.arxiv_2410_02257.poincareDist`,
  `Papers.arxiv_2410_02257.poincareReflection`, `Papers.arxiv_2410_02257.poincareMoebius`,
  `Papers.arxiv_2410_02257.poincareMeasure`: Poincaré ball metric, Möbius transformations, and
  hyperbolic volume measure.
* `Papers.arxiv_2410_02257.poincareReflection_involutive`,
  `Papers.arxiv_2410_02257.one_sub_norm_sq_poincareReflection`,
  `Papers.arxiv_2410_02257.poincareDist_poincareReflection`,
  `Papers.arxiv_2410_02257.poincareMoebius_conj_poincareReflection`,
  `Papers.arxiv_2410_02257.abs_det_fderiv_poincareReflection`,
  `Papers.arxiv_2410_02257.poincareReflection_jaco_missing_exponent_counterexample`,
  `Papers.arxiv_2410_02257.poincareMeasure_image_poincareMoebius`,
  `Papers.arxiv_2410_02257.poincareMeasure_image_poincareMoebius_nullMeasurable`,
  `Papers.arxiv_2410_02257.nullMeasurableSet_image_poincareMoebius`,
  `Papers.arxiv_2410_02257.integral_image_poincareMoebius_poincareMeasure`,
  `Papers.arxiv_2410_02257.integral_image_poincareMoebius_poincareMeasure_nullMeasurable`:
  involution, norm-defect, isometric invariance, conjugation, Jacobian, counterexample, and
  measure-invariance theorems for `poincareMoebius`.

## Source correspondence

* `\ref{hyp_meas}` (Section 2.1): `poincareMeasure`.
* `\ref{sub1}`, `\ref{pome}`, `\ref{Mobius_ball}`, `\ref{arbmo}`, `\ref{poMT}`, `\ref{jaka}`,
  `\ref{jaco}` (Section 2.2.1): `poincareDenom`, `poincareDist`, `poincareReflection`,
  `poincareMoebius`, `poincareReflection_involutive`, `poincareMoebius_conj_poincareReflection`,
  `poincareDist_eq_half_log_poincareReflection`, `one_sub_norm_sq_poincareReflection`,
  `abs_det_fderiv_poincareReflection`.

## Formalization notes

* In `\ref{jaco}` (`arXiv:2410.02257`), the numerator of the middle Jacobian expression
  `(1 - |a|^2) / ρ(a, x)^n` omits the exponent `n` on `(1 - |a|^2)` present in the right-hand
  side `(1 - |y|^2)^n / (1 - |x|^2)^n = ((1 - |a|^2) / ρ(a, x))^n`;
  `abs_det_fderiv_poincareReflection` states the exact identity with exponent `n`, and
  `poincareReflection_jaco_missing_exponent_counterexample` exhibits a concrete counterexample
  in `ℝ^2`.
-/

public section

namespace Papers.arxiv_2410_02257

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

private lemma half_log_eq_log_sqrt {u : ℝ} (hu : 0 ≤ u) :
    (1 / 2 : ℝ) * Real.log u = Real.log (Real.sqrt u) := by
  rw [Real.log_sqrt hu]; ring

section PoincareNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- The Poincaré-Möbius denominator `ρ(x, a) = ‖x - a‖ ^ 2 + (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2)`. -/
@[expose] noncomputable def poincareDenom (x a : E) : ℝ :=
  ‖x - a‖ ^ 2 + (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2)

lemma poincareDenom_def (x a : E) :
    poincareDenom x a = ‖x - a‖ ^ 2 + (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) := rfl

@[simp] lemma poincareDenom_zero_left (a : E) : poincareDenom 0 a = 1 := by
  simp [poincareDenom]

@[simp] lemma poincareDenom_zero_right (x : E) : poincareDenom x 0 = 1 := by
  simp [poincareDenom]

/-- Symmetry of `poincareDenom`: `poincareDenom x a = poincareDenom a x`. -/
theorem poincareDenom_comm (x a : E) : poincareDenom x a = poincareDenom a x := by
  rw [poincareDenom_def, poincareDenom_def, norm_sub_rev, mul_comm (1 - ‖a‖ ^ 2)]

/-- The Poincaré hyperbolic distance `d_h(x, y) = (1 / 2) * log ((1 + R) / (1 - R))` with
`R = ‖x - y‖ / √(ρ(x, y))` on the open unit ball. -/
@[expose] noncomputable def poincareDist (x y : E) : ℝ :=
  let r := ‖x - y‖ / Real.sqrt (poincareDenom x y)
  (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))

lemma poincareDist_def (x y : E) :
    poincareDist x y =
      let r := ‖x - y‖ / Real.sqrt (poincareDenom x y)
      (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := rfl

@[simp] theorem poincareDist_self (x : E) : poincareDist x x = 0 := by
  simp [poincareDist]

/-- Rewriting `poincareDist x y` in terms of `Real.artanh` on the open unit ball. -/
theorem poincareDist_eq_artanh_norm_sub_div {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    poincareDist x y = Real.artanh (‖x - y‖ / Real.sqrt (poincareDenom x y)) := by
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hden : 0 < poincareDenom x y := by
    rw [poincareDenom_def]; positivity
  have hr_sq : (‖x - y‖ / Real.sqrt (poincareDenom x y)) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt hden.le, div_lt_one hden, poincareDenom_def]
    nlinarith
  have hr_lt : ‖x - y‖ / Real.sqrt (poincareDenom x y) < 1 := by
    nlinarith [div_nonneg (norm_nonneg (x - y)) (Real.sqrt_nonneg (poincareDenom x y))]
  have hnonneg : 0 ≤ (1 + ‖x - y‖ / Real.sqrt (poincareDenom x y)) /
      (1 - ‖x - y‖ / Real.sqrt (poincareDenom x y)) :=
    div_nonneg (by positivity) (by linarith)
  rw [poincareDist_def, Real.artanh, half_log_eq_log_sqrt hnonneg]

private lemma poincareDist_zero_right_eq_artanh {x : E} (hx : ‖x‖ < 1) :
    poincareDist x 0 = Real.artanh ‖x‖ := by
  rw [poincareDist_eq_artanh_norm_sub_div hx (by norm_num)]
  simp

end PoincareNorm

section PoincareBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Symmetry of `poincareDist`: `poincareDist x y = poincareDist y x`. -/
theorem poincareDist_comm (x y : E) : poincareDist x y = poincareDist y x := by
  simp only [poincareDist_def, norm_sub_rev, poincareDenom_comm]

/-- `poincareDenom x a` coincides with `PaperLib.PoincareBall.mobiusDenom a (-x)`. -/
theorem poincareDenom_eq_mobiusDenom (x a : E) :
    poincareDenom x a = PaperLib.PoincareBall.mobiusDenom a (-x) := by
  rw [poincareDenom_def, PaperLib.PoincareBall.mobiusDenom_def, norm_sub_sq_real, inner_neg_right,
    norm_neg, real_inner_comm]
  ring

/-- Strict positivity of `poincareDenom x a` on the open unit ball. -/
theorem poincareDenom_pos {x a : E} (hx : ‖x‖ < 1) (ha : ‖a‖ < 1) : 0 < poincareDenom x a := by
  rw [poincareDenom_eq_mobiusDenom]
  exact PaperLib.PoincareBall.mobiusDenom_pos ha (by simpa using hx)

/-- Involutive Möbius reflection `h_a(x) = (a ‖x - a‖ ^ 2 + (1 - ‖a‖ ^ 2)(a - x)) / ρ(x, a)`
swapping `0` and `a` on the open unit ball. -/
@[expose] noncomputable def poincareReflection (a x : E) : E :=
  (poincareDenom x a)⁻¹ • ((‖x - a‖ ^ 2) • a + (1 - ‖a‖ ^ 2) • (a - x))

lemma poincareReflection_def (a x : E) :
    poincareReflection a x =
      (poincareDenom x a)⁻¹ • ((‖x - a‖ ^ 2) • a + (1 - ‖a‖ ^ 2) • (a - x)) := rfl

/-- `poincareReflection a x` coincides with `PaperLib.PoincareBall.mobiusAdd a (-x)`. -/
theorem poincareReflection_eq_mobiusAdd (a x : E) :
    poincareReflection a x = PaperLib.PoincareBall.mobiusAdd a (-x) := by
  rw [poincareReflection_def, PaperLib.PoincareBall.mobiusAdd_def, poincareDenom_eq_mobiusDenom]
  congr 1
  rw [norm_sub_sq_real, inner_neg_right, norm_neg, real_inner_comm]
  module

@[simp] theorem poincareReflection_zero_left (x : E) : poincareReflection 0 x = -x := by
  simp [poincareReflection_eq_mobiusAdd]

@[simp] theorem poincareReflection_zero_right (a : E) : poincareReflection a 0 = a := by
  simp [poincareReflection_eq_mobiusAdd]

@[simp] theorem poincareReflection_self (a : E) : poincareReflection a a = 0 := by
  simp [poincareReflection_eq_mobiusAdd]

/-- Exact norm-defect identity `(1 - ‖h_a(x)‖ ^ 2) = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / ρ(x, a)`. -/
theorem one_sub_norm_sq_poincareReflection {a x : E} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) :
    1 - ‖poincareReflection a x‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / poincareDenom x a := by
  rw [poincareReflection_eq_mobiusAdd,
    PaperLib.PoincareBall.one_sub_norm_sq_mobiusAdd ha (by simpa using hx),
    poincareDenom_eq_mobiusDenom, norm_neg]

/-- `poincareReflection a x` lies in the open unit ball whenever `‖a‖ < 1` and `‖x‖ < 1`. -/
theorem norm_poincareReflection_lt_one {a x : E} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) :
    ‖poincareReflection a x‖ < 1 := by
  rw [poincareReflection_eq_mobiusAdd]
  exact PaperLib.PoincareBall.norm_mobiusAdd_lt_one ha (by simpa using hx)

/-- Mapping property `MapsTo (poincareReflection a) (ball 0 1) (ball 0 1)` for `a ∈ ball 0 1`. -/
theorem mapsTo_poincareReflection_ball {a : E} (ha : a ∈ ball (0 : E) 1) :
    MapsTo (poincareReflection a) (ball (0 : E) 1) (ball (0 : E) 1) := by
  intro x hx
  rw [mem_ball_zero_iff] at ha hx ⊢
  exact norm_poincareReflection_lt_one ha hx

/-- Involution property `h_a(h_a(x)) = x` on the open unit ball. -/
theorem poincareReflection_involutive {a x : E} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) :
    poincareReflection a (poincareReflection a x) = x := by
  have hneg_a : ‖-a‖ < 1 := by simpa using ha
  rw [poincareReflection_eq_mobiusAdd, poincareReflection_eq_mobiusAdd,
    PaperLib.PoincareBall.neg_mobiusAdd a (-x), neg_neg]
  simpa using PaperLib.PoincareBall.neg_mobiusAdd_left_cancel hneg_a hx

/-- `poincareDist x y` agrees with the `Metric.PoincareBall` distance on `ball (0 : E) 1`. -/
theorem poincareDist_eq_poincareBall_dist {x y : E} (hx : x ∈ ball (0 : E) 1)
    (hy : y ∈ ball (0 : E) 1) :
    poincareDist x y =
      dist (Metric.PoincareBall.ofBall ⟨x, hx⟩) (Metric.PoincareBall.ofBall ⟨y, hy⟩) := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  rw [poincareDist_eq_artanh_norm_sub_div hx' hy',
    ← PaperLib.PoincareBall.artanh_norm_neg_mobiusAdd_eq_dist,
    Metric.PoincareBall.val_ofBall, Metric.PoincareBall.val_ofBall]
  congr 1
  have hsq :
      (‖x - y‖ / Real.sqrt (poincareDenom x y)) ^ 2 =
        ‖PaperLib.PoincareBall.mobiusAdd (-x) y‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (poincareDenom_pos hx' hy').le,
      PaperLib.PoincareBall.norm_sq_neg_mobiusAdd, poincareDenom_def, norm_sub_sq_real]
    congr 1
    ring
  have h1 : 0 ≤ ‖x - y‖ / Real.sqrt (poincareDenom x y) := by positivity
  have h2 : 0 ≤ ‖PaperLib.PoincareBall.mobiusAdd (-x) y‖ := norm_nonneg _
  nlinarith

/-- Nonnegativity of `poincareDist` on the open unit ball. -/
theorem poincareDist_nonneg {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    0 ≤ poincareDist x y := by
  rw [poincareDist_eq_poincareBall_dist (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy)]
  exact dist_nonneg

/-- Triangle inequality for `poincareDist` on the open unit ball. -/
theorem poincareDist_triangle {x y z : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) :
    poincareDist x z ≤ poincareDist x y + poincareDist y z := by
  rw [poincareDist_eq_poincareBall_dist (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hz),
    poincareDist_eq_poincareBall_dist (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy),
    poincareDist_eq_poincareBall_dist (mem_ball_zero_iff.mpr hy) (mem_ball_zero_iff.mpr hz)]
  exact dist_triangle _ _ _

/-- Definiteness of `poincareDist` on the open unit ball. -/
theorem poincareDist_eq_zero_iff {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    poincareDist x y = 0 ↔ x = y := by
  rw [poincareDist_eq_poincareBall_dist (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy),
    dist_eq_zero, Metric.PoincareBall.ofBall.injective.eq_iff, Subtype.ext_iff]

/-- `artanh` formula `d_h(x, a) = Real.artanh ‖h_a(x)‖`. -/
theorem poincareDist_eq_artanh_poincareReflection {a x : E} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) :
    poincareDist x a = Real.artanh ‖poincareReflection a x‖ := by
  rw [poincareDist_comm,
    poincareDist_eq_poincareBall_dist (mem_ball_zero_iff.mpr ha) (mem_ball_zero_iff.mpr hx),
    ← PaperLib.PoincareBall.artanh_norm_neg_mobiusAdd_eq_dist,
    Metric.PoincareBall.val_ofBall, Metric.PoincareBall.val_ofBall,
    poincareReflection_eq_mobiusAdd,
    ← norm_neg (PaperLib.PoincareBall.mobiusAdd (-a) x),
    PaperLib.PoincareBall.neg_mobiusAdd (-a) x, neg_neg]

/-- Logarithmic formula `d_h(x, a) = (1 / 2) * log ((1 + ‖h_a(x)‖) / (1 - ‖h_a(x)‖))`. -/
theorem poincareDist_eq_half_log_poincareReflection {a x : E} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) :
    poincareDist x a =
      (1 / 2 : ℝ) *
        Real.log ((1 + ‖poincareReflection a x‖) / (1 - ‖poincareReflection a x‖)) := by
  have hm := norm_poincareReflection_lt_one ha hx
  have hnonneg : 0 ≤ (1 + ‖poincareReflection a x‖) / (1 - ‖poincareReflection a x‖) :=
    div_nonneg (by positivity) (by linarith)
  rw [poincareDist_eq_artanh_poincareReflection ha hx, Real.artanh, half_log_eq_log_sqrt hnonneg]

/-- Hyperbolic cosine squared identity
`cosh(d_h(x, y)) ^ 2 = ρ(x, y) / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))`. -/
theorem cosh_sq_poincareDist {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Real.cosh (poincareDist x y) ^ 2 = poincareDenom x y / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
  have hm_lt : ‖poincareReflection y x‖ < 1 := norm_poincareReflection_lt_one hy hx
  have hm_mem : ‖poincareReflection y x‖ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [norm_nonneg (poincareReflection y x)], hm_lt⟩
  have h1m : 0 < 1 - ‖poincareReflection y x‖ ^ 2 := by
    nlinarith [norm_nonneg (poincareReflection y x)]
  have hcosh_mul :
      Real.cosh (poincareDist x y) ^ 2 * (1 - ‖poincareReflection y x‖ ^ 2) = 1 := by
    rw [poincareDist_eq_artanh_poincareReflection hy hx]
    have h1 : Real.cosh (Real.artanh ‖poincareReflection y x‖) ^ 2 -
        Real.sinh (Real.artanh ‖poincareReflection y x‖) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    rw [Real.sinh_artanh hm_mem, div_pow, Real.sq_sqrt h1m.le] at h1
    field_simp [h1m.ne'] at h1 ⊢
    linarith
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hd : 0 < poincareDenom x y := poincareDenom_pos hx hy
  rw [one_sub_norm_sq_poincareReflection hy hx] at hcosh_mul
  field_simp [hx1.ne', hy1.ne', hd.ne'] at hcosh_mul ⊢
  linarith

private lemma cosh_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Real.cosh x = Real.cosh y) : x = y := by
  have hlt : ∀ {a b : ℝ}, 0 ≤ a → a < b → Real.cosh a < Real.cosh b := by
    intro a b ha hab
    have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
    have h2 : Real.exp (-(a + b)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have he1 : Real.exp (-(a + b)) * Real.exp a = Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(a + b)) * Real.exp b = Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.cosh_eq, Real.cosh_eq]
    nlinarith
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact absurd h (hlt hx hxy).ne
  · rfl
  · exact absurd h.symm (hlt hy hyx).ne

/-- Isometric invariance of `poincareDist` under `poincareReflection a`. -/
theorem poincareDist_poincareReflection {a x y : E} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    poincareDist (poincareReflection a x) (poincareReflection a y) = poincareDist x y := by
  have hfx : ‖poincareReflection a x‖ < 1 := norm_poincareReflection_lt_one ha hx
  have hfy : ‖poincareReflection a y‖ < 1 := norm_poincareReflection_lt_one ha hy
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hdx : 0 < poincareDenom x a := poincareDenom_pos hx ha
  have hdy : 0 < poincareDenom y a := poincareDenom_pos hy ha
  have hcosh_eq :
      Real.cosh (poincareDist (poincareReflection a x) (poincareReflection a y)) ^ 2 =
        Real.cosh (poincareDist x y) ^ 2 := by
    rw [cosh_sq_poincareDist hfx hfy, cosh_sq_poincareDist hx hy,
      one_sub_norm_sq_poincareReflection ha hx, one_sub_norm_sq_poincareReflection ha hy]
    have hsub_a (u : E) (hdu : poincareDenom u a ≠ 0) :
        poincareReflection a u - a =
          ((1 - ‖a‖ ^ 2) * (poincareDenom u a)⁻¹) • (‖u‖ ^ 2 • a - u) := by
      rw [poincareReflection_def, mul_comm, mul_smul]
      conv_lhs => rhs; rw [← inv_smul_smul₀ hdu a]
      rw [← smul_sub]
      congr 1
      have hc :
          (‖u - a‖ ^ 2 : ℝ) + (1 - ‖a‖ ^ 2) - poincareDenom u a =
            (1 - ‖a‖ ^ 2) * ‖u‖ ^ 2 := by
        simp only [poincareDenom_def]
        ring
      calc
        ((‖u - a‖ ^ 2 : ℝ) • a + (1 - ‖a‖ ^ 2) • (a - u)) - poincareDenom u a • a
          = ((‖u - a‖ ^ 2 + (1 - ‖a‖ ^ 2) - poincareDenom u a) : ℝ) • a -
              (1 - ‖a‖ ^ 2) • u := by module
        _ = ((1 - ‖a‖ ^ 2) * ‖u‖ ^ 2) • a - (1 - ‖a‖ ^ 2) • u := by rw [hc]
        _ = (1 - ‖a‖ ^ 2) • (‖u‖ ^ 2 • a - u) := by module
    have hnorm_diff_id :
        ‖poincareReflection a x - poincareReflection a y‖ ^ 2 *
          poincareDenom x a * poincareDenom y a =
            (1 - ‖a‖ ^ 2) ^ 2 * ‖x - y‖ ^ 2 := by
      have hdiff :
          poincareReflection a x - poincareReflection a y =
            ((1 - ‖a‖ ^ 2) * (poincareDenom x a)⁻¹) • (‖x‖ ^ 2 • a - x) -
              ((1 - ‖a‖ ^ 2) * (poincareDenom y a)⁻¹) • (‖y‖ ^ 2 • a - y) := by
        rw [← sub_sub_sub_cancel_right (poincareReflection a x) (poincareReflection a y) a,
          hsub_a x hdx.ne', hsub_a y hdy.ne']
      rw [hdiff]
      simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm a x, real_inner_comm y x]
      field_simp [hdx.ne', hdy.ne']
      simp only [poincareDenom_def, norm_sub_sq_real, real_inner_comm a x, real_inner_comm a y]
      ring
    have hden_id :
        poincareDenom (poincareReflection a x) (poincareReflection a y) *
          poincareDenom x a * poincareDenom y a =
            (1 - ‖a‖ ^ 2) ^ 2 * poincareDenom x y := by
      rw [poincareDenom_def, poincareDenom_def x y,
        one_sub_norm_sq_poincareReflection ha hx, one_sub_norm_sq_poincareReflection ha hy]
      have hrem :
          (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / poincareDenom x a *
            ((1 - ‖a‖ ^ 2) * (1 - ‖y‖ ^ 2) / poincareDenom y a) *
              poincareDenom x a * poincareDenom y a =
            (1 - ‖a‖ ^ 2) ^ 2 * ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
        field_simp [hdx.ne', hdy.ne']
      linear_combination hnorm_diff_id + hrem
    have h1fx : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / poincareDenom x a := by positivity
    have h1fy : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖y‖ ^ 2) / poincareDenom y a := by positivity
    field_simp [hdx.ne', hdy.ne', ha1.ne', hx1.ne', hy1.ne']
    linarith [hden_id]
  have h1 : 0 ≤ Real.cosh (poincareDist (poincareReflection a x) (poincareReflection a y)) :=
    (Real.cosh_pos _).le
  have h2 : 0 ≤ Real.cosh (poincareDist x y) := (Real.cosh_pos _).le
  have hcosh :
      Real.cosh (poincareDist (poincareReflection a x) (poincareReflection a y)) =
        Real.cosh (poincareDist x y) := by nlinarith
  exact cosh_eq_of_nonneg (poincareDist_nonneg hfx hfy) (poincareDist_nonneg hx hy) hcosh

/-- General Möbius self-map `m(x) = U (h_a(x))` of the open unit ball, decomposed into an
involutive Möbius reflection `h_a` followed by an orthogonal linear isometry `U`. -/
@[expose] noncomputable def poincareMoebius (U : E ≃ₗᵢ[ℝ] E) (a : E) (x : E) : E :=
  U (poincareReflection a x)

lemma poincareMoebius_def (U : E ≃ₗᵢ[ℝ] E) (a x : E) :
    poincareMoebius U a x = U (poincareReflection a x) := rfl

/-- `poincareMoebius U a` maps `ball (0 : E) 1` into `ball (0 : E) 1` when `a ∈ ball (0 : E) 1`. -/
theorem mapsTo_poincareMoebius_ball (U : E ≃ₗᵢ[ℝ] E) {a : E} (ha : a ∈ ball (0 : E) 1) :
    MapsTo (poincareMoebius U a) (ball (0 : E) 1) (ball (0 : E) 1) := by
  intro x hx
  rw [poincareMoebius_def, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  exact mem_ball_zero_iff.mp (mapsTo_poincareReflection_ball ha hx)

/-- `poincareMoebius U a` is bijective on `ball (0 : E) 1` with inverse
`poincareReflection a ∘ U.symm`. -/
theorem bijOn_poincareMoebius_ball (U : E ≃ₗᵢ[ℝ] E) {a : E} (ha : a ∈ ball (0 : E) 1) :
    BijOn (poincareMoebius U a) (ball (0 : E) 1) (ball (0 : E) 1) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  refine ⟨mapsTo_poincareMoebius_ball U ha, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [mem_ball_zero_iff] at hx hy
    have h1 := U.injective hxy
    rw [← poincareReflection_involutive ha' hx, ← poincareReflection_involutive ha' hy, h1]
  · intro y hy
    rw [mem_ball_zero_iff] at hy
    have huy : ‖U.symm y‖ < 1 := by simpa using hy
    refine ⟨poincareReflection a (U.symm y),
      mem_ball_zero_iff.mpr (norm_poincareReflection_lt_one ha' huy), ?_⟩
    simp [poincareMoebius_def, poincareReflection_involutive ha' huy]

/-- `poincareMoebius U a` is an isometry of `poincareDist` on the open unit ball. -/
theorem poincareDist_poincareMoebius (U : E ≃ₗᵢ[ℝ] E) {a x y : E}
    (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    poincareDist (poincareMoebius U a x) (poincareMoebius U a y) = poincareDist x y := by
  simp only [poincareMoebius_def, poincareDist_def, poincareDenom_def, ← map_sub,
    LinearIsometryEquiv.norm_map]
  exact poincareDist_poincareReflection ha hx hy

private noncomputable def extendBallIsometryReal (f : E → E) (hf0 : f 0 = 0)
    (hmaps : MapsTo f (ball (0 : E) 1) (ball (0 : E) 1))
    (hsurj : SurjOn f (ball (0 : E) 1) (ball (0 : E) 1))
    (hdist : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → poincareDist (f x) (f y) = poincareDist x y) :
    E ≃ₗᵢ[ℝ] E := by
  have hnorm : ∀ x, ‖x‖ < 1 → ‖f x‖ = ‖x‖ := by
    intro x hx
    have hfx : ‖f x‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_zero_iff.mpr hx))
    have hd := hdist x 0 hx (by norm_num)
    rw [hf0, poincareDist_zero_right_eq_artanh hfx, poincareDist_zero_right_eq_artanh hx] at hd
    have h1 : ‖f x‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg (f x)], hfx⟩
    have h2 : ‖x‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg x], hx⟩
    simpa [Real.tanh_artanh h1, Real.tanh_artanh h2] using congrArg Real.tanh hd
  have hinner : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y hx hy
    have hfx : ‖f x‖ < 1 := by rw [hnorm x hx]; exact hx
    have hfy : ‖f y‖ < 1 := by rw [hnorm y hy]; exact hy
    have hx1 : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) ≠ 0 := by
      have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      positivity
    have hc := congrArg (fun t ↦ Real.cosh t ^ 2) (hdist x y hx hy)
    rw [cosh_sq_poincareDist hfx hfy, cosh_sq_poincareDist hx hy, hnorm x hx, hnorm y hy,
      div_left_inj₀ hx1] at hc
    simp only [poincareDenom_def, norm_sub_sq_real, hnorm x hx, hnorm y hy] at hc
    linarith
  have hsmul_ball : ∀ (c : ℝ) (x : E), ‖x‖ < 1 → ‖c • x‖ < 1 → f (c • x) = c • f x := by
    intro c x hx hcx
    have hdiff_sq : ‖f (c • x) - c • f x‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, hnorm _ hcx, hinner (c • x) x hcx hx,
        norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hnorm x hx]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  let g : E → E := fun x ↦
    let r : ℝ := 2 * ‖x‖ + 1
    r • f (r⁻¹ • x)
  have hg_ball : ∀ x, ‖x‖ < 1 → g x = f x := by
    intro x hx
    dsimp [g]
    have hr_pos : 0 < 2 * ‖x‖ + 1 := by positivity
    have hrx : ‖(2 * ‖x‖ + 1)⁻¹ • x‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_lt_iff₀ hr_pos, mul_one]
      linarith
    rw [hsmul_ball _ x hx hrx, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have hg_norm : ∀ x, ‖g x‖ = ‖x‖ := by
    intro x
    dsimp [g]
    have hr_pos : 0 < 2 * ‖x‖ + 1 := by positivity
    have hrx : ‖(2 * ‖x‖ + 1)⁻¹ • x‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_lt_iff₀ hr_pos, mul_one]
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hnorm _ hrx, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hr_pos, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
  have hg_inner : ∀ x y : E, ⟪g x, g y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    dsimp [g]
    have hrx_pos : 0 < 2 * ‖x‖ + 1 := by positivity
    have hry_pos : 0 < 2 * ‖y‖ + 1 := by positivity
    have hrx : ‖(2 * ‖x‖ + 1)⁻¹ • x‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrx_pos, inv_mul_lt_iff₀ hrx_pos,
        mul_one]
      linarith
    have hry : ‖(2 * ‖y‖ + 1)⁻¹ • y‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hry_pos, inv_mul_lt_iff₀ hry_pos,
        mul_one]
      linarith
    rw [real_inner_smul_left, real_inner_smul_right, hinner _ _ hrx hry, real_inner_smul_left,
      real_inner_smul_right]
    have h1 : (2 * ‖x‖ + 1) * ((2 * ‖y‖ + 1) * ((2 * ‖x‖ + 1)⁻¹ * ((2 * ‖y‖ + 1)⁻¹ * ⟪x, y⟫_ℝ))) =
        ⟪x, y⟫_ℝ := by
      field_simp [hrx_pos.ne', hry_pos.ne']
    exact h1
  have hg_add : ∀ x y : E, g (x + y) = g x + g y := by
    intro x y
    have hsq : ‖g (x + y) - (g x + g y)‖ ^ 2 = 0 := by
      simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_add_right,
        hg_norm, hg_inner, real_inner_comm y x, real_inner_self_eq_norm_sq]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hg_smul : ∀ (c : ℝ) (x : E), g (c • x) = c • g x := by
    intro c x
    have hsq : ‖g (c • x) - c • g x‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, hg_norm (c • x), hg_inner (c • x) x,
        norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hg_norm x]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hg_surj : Function.Surjective g := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0; exact ⟨0, by simp [g, hf0]⟩
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy2 : (2 * ‖y‖)⁻¹ • y ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity),
          inv_mul_lt_iff₀ (by positivity), mul_one]
        linarith
      obtain ⟨x, hx, hfx⟩ := hsurj hy2
      refine ⟨(2 * ‖y‖) • x, ?_⟩
      rw [hg_smul, hg_ball x (mem_ball_zero_iff.mp hx), hfx, smul_smul,
        mul_inv_cancel₀ (by positivity), one_smul]
  let lin : E →ₗᵢ[ℝ] E :=
    { toFun := g
      map_add' := hg_add
      map_smul' := hg_smul
      norm_map' := hg_norm }
  exact
    { lin with
      invFun := Function.surjInv hg_surj
      left_inv := fun x ↦ lin.injective (Function.surjInv_eq hg_surj (g x))
      right_inv := Function.surjInv_eq hg_surj }

/-- Orthogonal conjugation law (`\ref{arbmo}`): for any Möbius automorphism
`m = poincareMoebius U₀ a₀` of the unit ball and any `c ∈ ball 0 1`, there exists a linear
isometry `A : E ≃ₗᵢ[ℝ] E` such that `h_{m(c)} (m x) = A (h_c x)` for all `x ∈ ball 0 1`. -/
theorem poincareMoebius_conj_poincareReflection (U₀ : E ≃ₗᵢ[ℝ] E) {a₀ c : E}
    (ha₀ : ‖a₀‖ < 1) (hc : ‖c‖ < 1) :
    ∃ A : E ≃ₗᵢ[ℝ] E, ∀ x ∈ ball (0 : E) 1,
      poincareReflection (poincareMoebius U₀ a₀ c) (poincareMoebius U₀ a₀ x) =
        A (poincareReflection c x) := by
  set m := poincareMoebius U₀ a₀
  have hm_maps : MapsTo m (ball (0 : E) 1) (ball (0 : E) 1) :=
    mapsTo_poincareMoebius_ball U₀ (mem_ball_zero_iff.mpr ha₀)
  have hm_bij : BijOn m (ball (0 : E) 1) (ball (0 : E) 1) :=
    bijOn_poincareMoebius_ball U₀ (mem_ball_zero_iff.mpr ha₀)
  have hmc : ‖m c‖ < 1 := mem_ball_zero_iff.mp (hm_maps (mem_ball_zero_iff.mpr hc))
  let f : E → E := fun y ↦ poincareReflection (m c) (m (poincareReflection c y))
  have hf0 : f 0 = 0 := by simp [f]
  have hf_maps : MapsTo f (ball (0 : E) 1) (ball (0 : E) 1) :=
    (mapsTo_poincareReflection_ball (mem_ball_zero_iff.mpr hmc)).comp
      (hm_maps.comp (mapsTo_poincareReflection_ball (mem_ball_zero_iff.mpr hc)))
  have hf_surj : SurjOn f (ball (0 : E) 1) (ball (0 : E) 1) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have hw1 : poincareReflection (m c) w ∈ ball (0 : E) 1 :=
      mem_ball_zero_iff.mpr (norm_poincareReflection_lt_one hmc hw)
    obtain ⟨u, hu, hmu⟩ := hm_bij.surjOn hw1
    rw [mem_ball_zero_iff] at hu
    refine ⟨poincareReflection c u,
      mem_ball_zero_iff.mpr (norm_poincareReflection_lt_one hc hu), ?_⟩
    simp only [f, poincareReflection_involutive hc hu, hmu, poincareReflection_involutive hmc hw]
  have hf_dist : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → poincareDist (f x) (f y) = poincareDist x y := by
    intro x y hx hy
    have hcx : ‖poincareReflection c x‖ < 1 := norm_poincareReflection_lt_one hc hx
    have hcy : ‖poincareReflection c y‖ < 1 := norm_poincareReflection_lt_one hc hy
    have hmcx : ‖m (poincareReflection c x)‖ < 1 :=
      mem_ball_zero_iff.mp (hm_maps (mem_ball_zero_iff.mpr hcx))
    have hmcy : ‖m (poincareReflection c y)‖ < 1 :=
      mem_ball_zero_iff.mp (hm_maps (mem_ball_zero_iff.mpr hcy))
    dsimp [f]
    rw [poincareDist_poincareReflection hmc hmcx hmcy,
      poincareDist_poincareMoebius U₀ ha₀ hcx hcy,
      poincareDist_poincareReflection hc hx hy]
  let A := extendBallIsometryReal f hf0 hf_maps hf_surj hf_dist
  refine ⟨A, fun x hx ↦ ?_⟩
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hcx_lt : ‖poincareReflection c x‖ < 1 := norm_poincareReflection_lt_one hc hx'
  have hA : A (poincareReflection c x) = f (poincareReflection c x) := by
    dsimp [A, extendBallIsometryReal]
    have hr_pos : 0 < 2 * ‖poincareReflection c x‖ + 1 := by positivity
    have hrx : ‖(2 * ‖poincareReflection c x‖ + 1)⁻¹ • poincareReflection c x‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_lt_iff₀ hr_pos, mul_one]
      linarith
    have hnorm_map : ∀ z, ‖z‖ < 1 → ‖f z‖ = ‖z‖ := by
      intro z hz
      have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hf_maps (mem_ball_zero_iff.mpr hz))
      have hd := hf_dist z 0 hz (by norm_num)
      rw [hf0, poincareDist_zero_right_eq_artanh hfz, poincareDist_zero_right_eq_artanh hz] at hd
      have h1 : ‖f z‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg (f z)], hfz⟩
      have h2 : ‖z‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg z], hz⟩
      simpa [Real.tanh_artanh h1, Real.tanh_artanh h2] using congrArg Real.tanh hd
    have hinner_map : ∀ z w, ‖z‖ < 1 → ‖w‖ < 1 → ⟪f z, f w⟫_ℝ = ⟪z, w⟫_ℝ := by
      intro z w hz hw
      have hfz : ‖f z‖ < 1 := by rw [hnorm_map z hz]; exact hz
      have hfw : ‖f w‖ < 1 := by rw [hnorm_map w hw]; exact hw
      have hz1 : (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) ≠ 0 := by
        have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        have : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
        positivity
      have hc' := congrArg (fun t ↦ Real.cosh t ^ 2) (hf_dist z w hz hw)
      rw [cosh_sq_poincareDist hfz hfw, cosh_sq_poincareDist hz hw, hnorm_map z hz, hnorm_map w hw,
        div_left_inj₀ hz1] at hc'
      simp only [poincareDenom_def, norm_sub_sq_real, hnorm_map z hz, hnorm_map w hw] at hc'
      linarith
    have hdiff_sq :
        ‖f ((2 * ‖poincareReflection c x‖ + 1)⁻¹ • poincareReflection c x) -
          (2 * ‖poincareReflection c x‖ + 1)⁻¹ • f (poincareReflection c x)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right,
        hnorm_map ((2 * ‖poincareReflection c x‖ + 1)⁻¹ • poincareReflection c x) hrx,
        hinner_map ((2 * ‖poincareReflection c x‖ + 1)⁻¹ • poincareReflection c x)
          (poincareReflection c x) hrx hcx_lt,
        norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hnorm_map (poincareReflection c x) hcx_lt]
      ring
    have hsmul : f ((2 * ‖poincareReflection c x‖ + 1)⁻¹ • poincareReflection c x) =
        (2 * ‖poincareReflection c x‖ + 1)⁻¹ • f (poincareReflection c x) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    change (2 * ‖poincareReflection c x‖ + 1) •
      f ((2 * ‖poincareReflection c x‖ + 1)⁻¹ • poincareReflection c x) = f (poincareReflection c x)
    rw [hsmul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  rw [hA]
  simp only [f, poincareReflection_involutive hc hx']

/-- Differentiability of `poincareReflection a` on the open unit ball when `‖a‖ < 1`. -/
theorem differentiableOn_poincareReflection {a : E} (ha : ‖a‖ < 1) :
    DifferentiableOn ℝ (poincareReflection a) (ball (0 : E) 1) := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  have hden_pos : 0 < poincareDenom x a := poincareDenom_pos hx ha
  have hden_diff : DifferentiableAt ℝ (fun y : E ↦ poincareDenom y a) x := by
    have h1 : DifferentiableAt ℝ (fun y : E ↦ ‖y - a‖ ^ 2) x :=
      (((hasFDerivAt_id x).sub_const a).norm_sq).differentiableAt
    have h2 : DifferentiableAt ℝ (fun y : E ↦ (1 - ‖a‖ ^ 2) * (1 - ‖y‖ ^ 2)) x :=
      (((hasFDerivAt_id x).norm_sq.const_sub 1).const_mul (1 - ‖a‖ ^ 2)).differentiableAt
    exact h1.add h2
  have hnum_diff : DifferentiableAt ℝ
      (fun y : E ↦ (‖y - a‖ ^ 2) • a + (1 - ‖a‖ ^ 2) • (a - y)) x := by
    have h1 : DifferentiableAt ℝ (fun y : E ↦ (‖y - a‖ ^ 2) • a) x :=
      ((((hasFDerivAt_id x).sub_const a).norm_sq).smul_const (𝕜 := ℝ) a).differentiableAt
    have h2 : DifferentiableAt ℝ (fun y : E ↦ (1 - ‖a‖ ^ 2) • (a - y)) x :=
      ((differentiableAt_const a).sub differentiableAt_id).const_smul _
    exact h1.add h2
  exact ((hden_diff.inv hden_pos.ne').smul hnum_diff).differentiableWithinAt

/-! ### Poincaré Hyperbolic Volume Measure and Jacobian Determinant -/

end PoincareBall

section PoincareMeasureDef

/-- Hyperbolic volume measure `dΛ(x) = (1 - ‖x‖ ^ 2) ^ (-n) dλ(x)` on the open unit ball
`ball (0 : E) 1`, where `n = Module.finrank ℝ E`. -/
@[expose] noncomputable def poincareMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasureSpace E] : Measure E :=
  (volume.withDensity (fun x : E ↦
    ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ (- (Module.finrank ℝ E : ℝ))))).restrict (ball (0 : E) 1)

lemma poincareMeasure_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] :
    poincareMeasure E =
      (volume.withDensity (fun x : E ↦
        ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ (- (Module.finrank ℝ E : ℝ))))).restrict
        (ball (0 : E) 1) := rfl

end PoincareMeasureDef

section PoincareMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
private lemma hasFDerivAt_poincareReflection_self {a : E} (ha : ‖a‖ < 1) :
    HasFDerivAt (poincareReflection a) (-(1 - ‖a‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E) a := by
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hd_val : poincareDenom a a = (1 - ‖a‖ ^ 2) ^ 2 := by
    simp only [poincareDenom_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    ring
  have hd_pos : 0 < poincareDenom a a := poincareDenom_pos ha ha
  have hd_diff : DifferentiableAt ℝ (fun x : E ↦ poincareDenom x a) a := by
    have h1 : DifferentiableAt ℝ (fun x : E ↦ ‖x - a‖ ^ 2) a :=
      (((hasFDerivAt_id a).sub_const a).norm_sq).differentiableAt
    have h2 : DifferentiableAt ℝ (fun x : E ↦ (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2)) a :=
      (((hasFDerivAt_id a).norm_sq.const_sub 1).const_mul (1 - ‖a‖ ^ 2)).differentiableAt
    exact h1.add h2
  have hdinv : HasFDerivAt (fun x : E ↦ (poincareDenom x a)⁻¹)
      (fderiv ℝ (fun x : E ↦ (poincareDenom x a)⁻¹) a) a :=
    (hd_diff.inv hd_pos.ne').hasFDerivAt
  have hnum : HasFDerivAt (fun x : E ↦ ((‖x - a‖ ^ 2 : ℝ) • a) + (1 - ‖a‖ ^ 2) • (a - x))
      (-(1 - ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ E) a := by
    have h1 : HasFDerivAt (fun x : E ↦ ((‖x - a‖ ^ 2 : ℝ) • a)) (0 : E →L[ℝ] E) a := by
      have hid : HasFDerivAt (fun x : E ↦ x - a) (ContinuousLinearMap.id ℝ E) a :=
        (hasFDerivAt_id (𝕜 := ℝ) a).sub_const a
      have hsq : HasFDerivAt (fun x : E ↦ (‖x - a‖ ^ 2 : ℝ))
          ((fderivInnerCLM ℝ (a - a, a - a)).comp
            ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) a := by
        simpa only [real_inner_self_eq_norm_sq] using hid.inner (𝕜 := ℝ) hid
      have hnsq := hsq.fun_smul (hasFDerivAt_const (𝕜 := ℝ) a a)
      refine hnsq.congr_fderiv ?_
      ext v
      simp
    have h2 : HasFDerivAt (fun x : E ↦ (1 - ‖a‖ ^ 2) • (a - x))
        (-(1 - ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ E) a := by
      have hsub : HasFDerivAt (fun x : E ↦ a - x) (-ContinuousLinearMap.id ℝ E) a :=
        (hasFDerivAt_id (𝕜 := ℝ) a).const_sub a
      have hsm := hsub.const_smul (1 - ‖a‖ ^ 2)
      refine hsm.congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, neg_apply, ContinuousLinearMap.id_apply, Pi.smul_apply]
      module
    have hsum := h1.add h2
    refine hsum.congr_fderiv ?_
    ext v
    simp only [zero_add]
  have hprod := hdinv.smul hnum
  refine hprod.congr_fderiv ?_
  ext v
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_smul, smul_zero, add_zero, add_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, hd_val]
  rw [← smul_assoc, smul_eq_mul, mul_neg]
  congr 1
  field_simp [ha1.ne']

private lemma abs_det_linearIsometryEquiv_real (U : E ≃ₗᵢ[ℝ] E) :
    |U.toContinuousLinearEquiv.toContinuousLinearMap.det| = 1 := by
  have hdet_ne : LinearMap.det U.toLinearEquiv.toLinearMap ≠ 0 := by
    refine left_ne_zero_of_mul_eq_one (b := LinearMap.det U.symm.toLinearEquiv.toLinearMap) ?_
    have hcomp :
        U.toLinearEquiv.toLinearMap.comp U.symm.toLinearEquiv.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hpre : (U.toLinearEquiv.toLinearMap : E → E) ⁻¹' ball (0 : E) 1 = ball (0 : E) 1 := by
    ext x
    simp
  have hmap_ball :
      (Measure.map U.toLinearEquiv.toLinearMap volume) (ball (0 : E) 1) =
        volume (ball (0 : E) 1) := by
    have hmeas : Measurable (U.toLinearEquiv.toLinearMap : E → E) := U.continuous.measurable
    rw [Measure.map_apply hmeas measurableSet_ball, hpre]
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne] at hmap_ball
  have hpos : (0 : ℝ≥0∞) < volume (ball (0 : E) 1) :=
    measure_ball_pos volume (0 : E) zero_lt_one
  have hfin : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  simp only [smul_apply, smul_eq_mul] at hmap_ball
  have hof : ENNReal.ofReal |(LinearMap.det U.toLinearEquiv.toLinearMap)⁻¹| = 1 :=
    (ENNReal.mul_eq_right hpos.ne' hfin).mp hmap_ball
  rw [ENNReal.ofReal_eq_one, abs_inv, inv_eq_one] at hof
  exact hof

/-- Exact Jacobian determinant identity (`\ref{jaco}`):
`|(fderiv ℝ (poincareReflection a) x).det| = ((1 - ‖a‖ ^ 2) / poincareDenom x a) ^ n`. -/
theorem abs_det_fderiv_poincareReflection {a x : E} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) :
    |(fderiv ℝ (poincareReflection a) x).det| =
      ((1 - ‖a‖ ^ 2) / poincareDenom x a) ^ Module.finrank ℝ E := by
  set n := Module.finrank ℝ E
  have hfx_lt : ‖poincareReflection a x‖ < 1 := norm_poincareReflection_lt_one ha hx
  obtain ⟨A, hA⟩ := poincareMoebius_conj_poincareReflection (LinearIsometryEquiv.refl ℝ E) ha hx
  have h_eq_nhds :
      (poincareReflection (poincareReflection a x) ∘ poincareReflection a) =ᶠ[𝓝 x]
        (fun y ↦ A (poincareReflection x y)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    simpa [poincareMoebius_def] using hA y hy
  have hdf_a : HasFDerivAt (poincareReflection a) (fderiv ℝ (poincareReflection a) x) x :=
    ((differentiableOn_poincareReflection ha).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx))).hasFDerivAt
  have hdf_ax : HasFDerivAt (poincareReflection (poincareReflection a x))
      (-(1 - ‖poincareReflection a x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E)
      (poincareReflection a x) :=
    hasFDerivAt_poincareReflection_self hfx_lt
  have hdf_x : HasFDerivAt (poincareReflection x)
      (-(1 - ‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_poincareReflection_self hx
  have hdf_lhs := hdf_ax.comp x hdf_a
  have hdf_rhs := A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hdf_x
  have hfd_eq :
      (-(1 - ‖poincareReflection a x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E).comp
          (fderiv ℝ (poincareReflection a) x) =
        A.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (-(1 - ‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E) :=
    (hdf_lhs.congr_of_eventuallyEq h_eq_nhds.symm).unique hdf_rhs
  have hdet_eq := congrArg (fun L : E →L[ℝ] E ↦ L.det) hfd_eq
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.det_comp, LinearMap.det_smul] at hdet_eq
  have habs := congrArg abs hdet_eq
  have hA_det : |LinearMap.det (A.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap| = 1 :=
    abs_det_linearIsometryEquiv_real A
  have hid_det : |LinearMap.det (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E)| = 1 := by
    change |LinearMap.det (LinearMap.id (R := ℝ) (M := E))| = 1
    rw [LinearMap.det_id, abs_one]
  simp only [abs_mul, abs_pow, abs_neg, abs_inv, hA_det, hid_det, one_mul, mul_one] at habs
  have h1fx : 0 < 1 - ‖poincareReflection a x‖ ^ 2 := by
    nlinarith [norm_nonneg (poincareReflection a x)]
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [abs_of_pos h1fx, abs_of_pos h1x] at habs
  have hdiv :
      |(fderiv ℝ (poincareReflection a) x).det| =
        ((1 - ‖poincareReflection a x‖ ^ 2) / (1 - ‖x‖ ^ 2)) ^ n := by
    have hmul := congrArg (fun t : ℝ ↦ (1 - ‖poincareReflection a x‖ ^ 2) ^ n * t) habs
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h1fx.ne', one_pow, one_mul] at hmul
    dsimp only [ContinuousLinearMap.det]
    rw [hmul, div_pow, div_eq_mul_inv]
    congr 1
    exact inv_pow _ _
  rw [hdiv, one_sub_norm_sq_poincareReflection ha hx]
  congr 1
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hd : 0 < poincareDenom x a := poincareDenom_pos hx ha
  field_simp [h1x.ne', ha1.ne', hd.ne']

/-- Jacobian determinant of a general Möbius transformation `poincareMoebius U a`. -/
theorem abs_det_fderiv_poincareMoebius (U : E ≃ₗᵢ[ℝ] E) {a x : E} (ha : ‖a‖ < 1) (hx : ‖x‖ < 1) :
    |(fderiv ℝ (poincareMoebius U a) x).det| =
      ((1 - ‖a‖ ^ 2) / poincareDenom x a) ^ Module.finrank ℝ E := by
  have hdf : HasFDerivAt (poincareMoebius U a)
      (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (poincareReflection a) x)) x :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      (((differentiableOn_poincareReflection ha).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx))).hasFDerivAt)
  rw [hdf.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, abs_mul, abs_det_linearIsometryEquiv_real U, one_mul,
    abs_det_fderiv_poincareReflection ha hx]

/-- Conformal invariance of `poincareMeasure` under Möbius transformations of `ball (0 : E) 1`. -/
theorem poincareMeasure_image_poincareMoebius (U : E ≃ₗᵢ[ℝ] E) {a : E} (ha : a ∈ ball (0 : E) 1)
    {D : Set E} (hD : MeasurableSet D) (hD_sub : D ⊆ ball (0 : E) 1) :
    poincareMeasure E (poincareMoebius U a '' D) = poincareMeasure E D := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set m := poincareMoebius U a
  have hm_maps : MapsTo m (ball (0 : E) 1) (ball (0 : E) 1) := mapsTo_poincareMoebius_ball U ha
  have hm_bij : BijOn m (ball (0 : E) 1) (ball (0 : E) 1) := bijOn_poincareMoebius_ball U ha
  have hm_diff : DifferentiableOn ℝ m (ball (0 : E) 1) := fun x hx ↦
    (U.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
      ((differentiableOn_poincareReflection ha').differentiableAt
        (isOpen_ball.mem_nhds hx))).differentiableWithinAt
  have hm_fderiv : ∀ x ∈ D, HasFDerivWithinAt m (fderiv ℝ m x) D x := fun x hx ↦
    (hm_diff.differentiableAt (isOpen_ball.mem_nhds (hD_sub hx))).hasFDerivAt.hasFDerivWithinAt
  have himg_meas : MeasurableSet (m '' D) :=
    measurable_image_of_fderivWithin hD hm_fderiv (hm_bij.injOn.mono hD_sub)
  have himg_sub : m '' D ⊆ ball (0 : E) 1 := (image_mono hD_sub).trans hm_maps.image_subset
  rw [poincareMeasure_def, Measure.restrict_apply' measurableSet_ball,
    Measure.restrict_apply' measurableSet_ball, inter_eq_left.mpr himg_sub,
    inter_eq_left.mpr hD_sub, withDensity_apply _ himg_meas, withDensity_apply _ hD,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD hm_fderiv (hm_bij.injOn.mono hD_sub)]
  refine setLIntegral_congr_fun hD fun x hx ↦ ?_
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp (hD_sub hx)
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hd : 0 < poincareDenom x a := poincareDenom_pos hx' ha'
  have h1mx : 1 - ‖m x‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / poincareDenom x a := by
    dsimp [m]
    rw [poincareMoebius_def, LinearIsometryEquiv.norm_map,
      one_sub_norm_sq_poincareReflection ha' hx']
  have h1mx_pos : 0 < 1 - ‖m x‖ ^ 2 := by rw [h1mx]; positivity
  rw [← ENNReal.ofReal_mul (abs_nonneg _),
    show |(fderiv ℝ m x).det| = ((1 - ‖a‖ ^ 2) / poincareDenom x a) ^ Module.finrank ℝ E from
      abs_det_fderiv_poincareMoebius U ha' hx']
  congr 1
  set n := Module.finrank ℝ E
  rw [h1mx, Real.rpow_neg (by positivity), Real.rpow_neg h1x.le, Real.rpow_natCast,
    Real.rpow_natCast]
  simp only [div_pow, mul_pow, inv_div]
  field_simp [h1x.ne', ha1.ne', hd.ne']

/-- Change-of-variables formula for integrals with respect to `poincareMeasure` under Möbius
transformations of `ball (0 : E) 1`. -/
theorem integral_image_poincareMoebius_poincareMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (U : E ≃ₗᵢ[ℝ] E) {a : E} (ha : a ∈ ball (0 : E) 1)
    {D : Set E} (hD : MeasurableSet D) (hD_sub : D ⊆ ball (0 : E) 1) (f : E → F) :
    ∫ y in poincareMoebius U a '' D, f y ∂poincareMeasure E =
      ∫ x in D, f (poincareMoebius U a x) ∂poincareMeasure E := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  set m := poincareMoebius U a
  have hm_maps : MapsTo m (ball (0 : E) 1) (ball (0 : E) 1) := mapsTo_poincareMoebius_ball U ha
  have hm_bij : BijOn m (ball (0 : E) 1) (ball (0 : E) 1) := bijOn_poincareMoebius_ball U ha
  have hm_diff : DifferentiableOn ℝ m (ball (0 : E) 1) := fun x hx ↦
    (U.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
      ((differentiableOn_poincareReflection ha').differentiableAt
        (isOpen_ball.mem_nhds hx))).differentiableWithinAt
  have hm_fderiv : ∀ x ∈ D, HasFDerivWithinAt m (fderiv ℝ m x) D x := fun x hx ↦
    (hm_diff.differentiableAt (isOpen_ball.mem_nhds (hD_sub hx))).hasFDerivAt.hasFDerivWithinAt
  have himg_meas : MeasurableSet (m '' D) :=
    measurable_image_of_fderivWithin hD hm_fderiv (hm_bij.injOn.mono hD_sub)
  have himg_sub : m '' D ⊆ ball (0 : E) 1 := (image_mono hD_sub).trans hm_maps.image_subset
  let w : E → ℝ≥0 := fun x ↦
    if ‖x‖ < 1 then Real.toNNReal ((1 - ‖x‖ ^ 2) ^ (- (Module.finrank ℝ E : ℝ))) else 0
  have hw_meas : Measurable w := by
    refine Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const) ?_
      measurable_const
    exact ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const
      _).real_toNNReal
  have hdens_eq :
      poincareMeasure E = (volume.withDensity (fun x ↦ (w x : ℝ≥0∞))).restrict
        (ball (0 : E) 1) := by
    rw [poincareMeasure_def]
    ext S hS
    rw [Measure.restrict_apply' measurableSet_ball, Measure.restrict_apply' measurableSet_ball,
      withDensity_apply _ (hS.inter measurableSet_ball),
      withDensity_apply _ (hS.inter measurableSet_ball)]
    refine setLIntegral_congr_fun (hS.inter measurableSet_ball) fun x hx ↦ ?_
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx.2
    simp [w, hx', ENNReal.ofReal]
  rw [hdens_eq, Measure.restrict_restrict himg_meas, Measure.restrict_restrict hD,
    inter_eq_left.mpr himg_sub, inter_eq_left.mpr hD_sub,
    setIntegral_withDensity_eq_setIntegral_smul hw_meas f himg_meas,
    setIntegral_withDensity_eq_setIntegral_smul hw_meas (fun x ↦ f (m x)) hD,
    integral_image_eq_integral_abs_det_fderiv_smul volume hD hm_fderiv (hm_bij.injOn.mono hD_sub)]
  refine setIntegral_congr_fun hD fun x hx ↦ ?_
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp (hD_sub hx)
  have hmx' : ‖m x‖ < 1 := mem_ball_zero_iff.mp (himg_sub ⟨x, hx, rfl⟩)
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hd : 0 < poincareDenom x a := poincareDenom_pos hx' ha'
  have h1mx : 1 - ‖m x‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / poincareDenom x a := by
    dsimp [m]
    rw [poincareMoebius_def, LinearIsometryEquiv.norm_map,
      one_sub_norm_sq_poincareReflection ha' hx']
  have h1mx_pos : 0 < 1 - ‖m x‖ ^ 2 := by rw [h1mx]; positivity
  rw [NNReal.smul_def, smul_smul]
  congr 1
  simp only [w, hx', hmx', ↓reduceIte, Real.coe_toNNReal _ (Real.rpow_nonneg h1mx_pos.le _),
    Real.coe_toNNReal _ (Real.rpow_nonneg h1x.le _)]
  rw [show |(fderiv ℝ m x).det| = ((1 - ‖a‖ ^ 2) / poincareDenom x a) ^ Module.finrank ℝ E from
    abs_det_fderiv_poincareMoebius U ha' hx']
  set n := Module.finrank ℝ E
  rw [h1mx, Real.rpow_neg (by positivity), Real.rpow_neg h1x.le, Real.rpow_natCast,
    Real.rpow_natCast]
  simp only [div_pow, mul_pow, inv_div]
  field_simp [h1x.ne', ha1.ne', hd.ne']

omit [(volume : Measure E).IsAddHaarMeasure] in
private lemma measurableSet_image_poincareMoebius (U : E ≃ₗᵢ[ℝ] E) {a : E}
    (ha : a ∈ ball (0 : E) 1) {D : Set E} (hD : MeasurableSet D) (hD_sub : D ⊆ ball (0 : E) 1) :
    MeasurableSet (poincareMoebius U a '' D) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hm_diff : DifferentiableOn ℝ (poincareMoebius U a) (ball (0 : E) 1) := fun x hx ↦
    (U.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
      ((differentiableOn_poincareReflection ha').differentiableAt
        (isOpen_ball.mem_nhds hx))).differentiableWithinAt
  have hm_fderiv :
      ∀ x ∈ D, HasFDerivWithinAt (poincareMoebius U a) (fderiv ℝ (poincareMoebius U a) x) D x :=
    fun x hx ↦
      (hm_diff.differentiableAt (isOpen_ball.mem_nhds (hD_sub hx))).hasFDerivAt.hasFDerivWithinAt
  exact measurable_image_of_fderivWithin hD hm_fderiv
    ((bijOn_poincareMoebius_ball U ha).injOn.mono hD_sub)

private lemma exists_measurable_subset_image_ae_eq_poincareMoebius (U : E ≃ₗᵢ[ℝ] E) {a : E}
    (ha : a ∈ ball (0 : E) 1) {D : Set E} (hD : NullMeasurableSet D (poincareMeasure E))
    (hD_sub : D ⊆ ball (0 : E) 1) :
    ∃ D₀ ⊆ D, MeasurableSet D₀ ∧ MeasurableSet (poincareMoebius U a '' D₀) ∧
      D₀ =ᵐ[poincareMeasure E] D ∧
      poincareMoebius U a '' D₀ =ᵐ[poincareMeasure E] poincareMoebius U a '' D := by
  set μ := poincareMeasure E
  set m := poincareMoebius U a
  obtain ⟨D₀, hD₀_sub, hD₀_meas, hD₀_ae⟩ := hD.exists_measurable_subset_ae_eq
  have himgD₀_meas : MeasurableSet (m '' D₀) :=
    measurableSet_image_poincareMoebius U ha hD₀_meas (hD₀_sub.trans hD_sub)
  set N := D \ D₀
  have hN_zero : μ N = 0 := (ae_eq_set.mp hD₀_ae).2
  set N' := toMeasurable μ N ∩ ball (0 : E) 1
  have hN_sub_N' : N ⊆ N' :=
    subset_inter (subset_toMeasurable μ N) (sdiff_subset.trans hD_sub)
  have hN'_meas : MeasurableSet N' := (measurableSet_toMeasurable μ N).inter measurableSet_ball
  have hN'_zero : μ N' = 0 :=
    measure_mono_null inter_subset_left (by rw [measure_toMeasurable]; exact hN_zero)
  have himgN'_zero : μ (m '' N') = 0 := by
    rw [poincareMeasure_image_poincareMoebius U ha hN'_meas inter_subset_right, hN'_zero]
  have hdiff_sub : m '' D \ m '' D₀ ⊆ m '' N' := by
    rintro _ ⟨⟨x, hxD, rfl⟩, hx_not⟩
    refine ⟨x, hN_sub_N' ⟨hxD, fun hxD₀ ↦ hx_not ⟨x, hxD₀, rfl⟩⟩, rfl⟩
  have hdiff_zero : μ (m '' D \ m '' D₀) = 0 :=
    measure_mono_null hdiff_sub himgN'_zero
  have himg_ae : m '' D₀ =ᵐ[μ] m '' D := by
    rw [ae_eq_set]
    exact ⟨by rw [sdiff_eq_empty.mpr (image_mono hD₀_sub), measure_empty], hdiff_zero⟩
  exact ⟨D₀, hD₀_sub, hD₀_meas, himgD₀_meas, hD₀_ae, himg_ae⟩

/-- Conformal invariance of `poincareMeasure` on null-measurable subsets of `ball (0 : E) 1`. -/
theorem poincareMeasure_image_poincareMoebius_nullMeasurable (U : E ≃ₗᵢ[ℝ] E) {a : E}
    (ha : a ∈ ball (0 : E) 1) {D : Set E} (hD : NullMeasurableSet D (poincareMeasure E))
    (hD_sub : D ⊆ ball (0 : E) 1) :
    poincareMeasure E (poincareMoebius U a '' D) = poincareMeasure E D := by
  obtain ⟨D₀, hD₀_sub, hD₀_meas, _, hD₀_ae, himg_ae⟩ :=
    exists_measurable_subset_image_ae_eq_poincareMoebius U ha hD hD_sub
  rw [← measure_congr himg_ae, ← measure_congr hD₀_ae]
  exact poincareMeasure_image_poincareMoebius U ha hD₀_meas (hD₀_sub.trans hD_sub)

/-- Möbius transformations preserve `NullMeasurableSet` with respect to `poincareMeasure`. -/
theorem nullMeasurableSet_image_poincareMoebius (U : E ≃ₗᵢ[ℝ] E) {a : E}
    (ha : a ∈ ball (0 : E) 1) {D : Set E} (hD : NullMeasurableSet D (poincareMeasure E))
    (hD_sub : D ⊆ ball (0 : E) 1) :
    NullMeasurableSet (poincareMoebius U a '' D) (poincareMeasure E) := by
  obtain ⟨_, _, _, himgD₀_meas, _, himg_ae⟩ :=
    exists_measurable_subset_image_ae_eq_poincareMoebius U ha hD hD_sub
  exact himgD₀_meas.nullMeasurableSet.congr himg_ae

/-- Change-of-variables formula for integrals over null-measurable subsets of `ball (0 : E) 1`
with respect to `poincareMeasure`. -/
theorem integral_image_poincareMoebius_poincareMeasure_nullMeasurable {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : E ≃ₗᵢ[ℝ] E) {a : E} (ha : a ∈ ball (0 : E) 1)
    {D : Set E} (hD : NullMeasurableSet D (poincareMeasure E)) (hD_sub : D ⊆ ball (0 : E) 1)
    (f : E → F) :
    ∫ y in poincareMoebius U a '' D, f y ∂poincareMeasure E =
      ∫ x in D, f (poincareMoebius U a x) ∂poincareMeasure E := by
  obtain ⟨D₀, hD₀_sub, hD₀_meas, _, hD₀_ae, himg_ae⟩ :=
    exists_measurable_subset_image_ae_eq_poincareMoebius U ha hD hD_sub
  rw [← setIntegral_congr_set himg_ae, ← setIntegral_congr_set hD₀_ae]
  exact integral_image_poincareMoebius_poincareMeasure U ha hD₀_meas (hD₀_sub.trans hD_sub) f

end PoincareMeasure

/-- Counterexample showing that omitting the exponent `n` on `(1 - ‖a‖ ^ 2)` in `\eqref{jaco}`
fails in dimension `n = 2` at `a = (1 / 2, 0)` and `x = 0`. -/
theorem poincareReflection_jaco_missing_exponent_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let a : E := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
    let x : E := 0
    ‖a‖ < 1 ∧ ‖x‖ < 1 ∧
      |(fderiv ℝ (poincareReflection a) x).det| = (3 / 4 : ℝ) ^ 2 ∧
      |(fderiv ℝ (poincareReflection a) x).det| ≠
        (1 - ‖a‖ ^ 2) / poincareDenom a x ^ Module.finrank ℝ E := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 2)
  set a : E := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  set x : E := 0
  have ha_norm : ‖a‖ = 1 / 2 := by
    have hsq : ‖a‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [a, Fin.sum_univ_two]
    nlinarith [norm_nonneg a]
  have ha_lt : ‖a‖ < 1 := by linarith
  have hx_lt : ‖x‖ < 1 := by simp [x]
  have hdim : Module.finrank ℝ E = 2 := finrank_euclideanSpace_fin
  have hdet : |(fderiv ℝ (poincareReflection a) x).det| = (3 / 4 : ℝ) ^ 2 := by
    rw [abs_det_fderiv_poincareReflection ha_lt hx_lt, hdim, ha_norm, poincareDenom_zero_left]
    norm_num
  refine ⟨ha_lt, hx_lt, hdet, ?_⟩
  rw [hdet, hdim, ha_norm, poincareDenom_zero_right]
  norm_num

end Papers.arxiv_2410_02257
