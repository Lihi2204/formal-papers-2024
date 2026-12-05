module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Dinkova, R. P. Encheva, A. A. Ali,
   "Focal Curves of Closed Toroidal Curves", arXiv:2410.13476 (v1),
   https://arxiv.org/abs/2410.13476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13476.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Toroidal Epicycloids and Hypocycloids (Cardioid, Nephroid, Deltoid, Astroid)

This module formalizes Sections 5.3 and 5.4 of Dinkova, Encheva, and Ali (`arXiv:2410.13476v1`),
constructing toroidal space curves over epicycloid and hypocycloid base curves and proving their
annular containment, closed-form vertical profiles, and planar cusp/contact loci:

1. **Epicycloids over a torus** (Section 5.3): radial distance identity and annular containment
   $(a - b)^2 \le x(t)^2 + y(t)^2 \le (a + b)^2$ for $R = a - b$ and $R + 2r \le a + b$,
   specialized to the **toroidal cardioid** ($R = r$, cases $b = \tfrac{3}{4}a$ and
   $b = \tfrac{1}{2}a$) and **toroidal nephroid** ($R = 2r$, cases $b = \tfrac{2}{3}a$ and
   $b = \tfrac{1}{3}a$).
2. **Hypocycloids over a torus** (Section 5.4): radial distance identity
   $x(t)^2 + y(t)^2 = (R - r)^2 + 2r(R - r)\cos t + r^2$ and annular containment for
   $|2r - R| \ge a - b$ and $R \le a + b$, specialized to the **toroidal deltoid** ($2R = 3r$,
   cases $b = \tfrac{2}{3}a$ and $b = \tfrac{1}{2}a$) and **toroidal astroid** ($R = 4r$,
   cases $b = \tfrac{1}{2}a$ and $b = \tfrac{1}{3}a$).

## Main declarations

- `Papers.arxiv_2410_13476.epicycloid`,
  `Papers.arxiv_2410_13476.epicycloid_norm_sq`,
  `Papers.arxiv_2410_13476.epicycloid_in_torus_annulus`: general epicycloid and annular bounds.
- `Papers.arxiv_2410_13476.toroidalCardioid`,
  `Papers.arxiv_2410_13476.toroidalCardioid_case_three_quarters`,
  `Papers.arxiv_2410_13476.toroidalCardioid_case_half`: toroidal cardioid and cusp doubling.
- `Papers.arxiv_2410_13476.toroidalNephroid`,
  `Papers.arxiv_2410_13476.toroidalNephroid_case_two_thirds`,
  `Papers.arxiv_2410_13476.toroidalNephroid_case_one_third`: toroidal nephroid and cusp doubling.
- `Papers.arxiv_2410_13476.hypocycloid`,
  `Papers.arxiv_2410_13476.hypocycloid_norm_sq`,
  `Papers.arxiv_2410_13476.hypocycloid_in_torus_annulus`: general hypocycloid and annular bounds.
- `Papers.arxiv_2410_13476.toroidalDeltoid`,
  `Papers.arxiv_2410_13476.toroidalDeltoid_case_two_thirds`,
  `Papers.arxiv_2410_13476.toroidalDeltoid_case_half`: toroidal deltoid and cusp doubling.
- `Papers.arxiv_2410_13476.toroidalAstroid`,
  `Papers.arxiv_2410_13476.toroidalAstroid_case_half`,
  `Papers.arxiv_2410_13476.toroidalAstroid_case_one_third`: toroidal astroid and cusp doubling.

## Source correspondence

- Section 5.3 (`Epicycloids over torus`): `epicycloid`, `epicycloid_norm_sq`,
  `epicycloid_in_torus_annulus`, `toroidalCardioid`, `toroidalCardioid_eq_cylindricalCurve`,
  `toroidalCardioid_case_three_quarters`, `toroidalCardioid_case_three_quarters_z_eq_zero_iff`,
  `toroidalCardioid_case_half`, `toroidalCardioid_case_half_z_eq_zero_iff`,
  `toroidalNephroid`, `toroidalNephroid_eq_cylindricalCurve`,
  `toroidalNephroid_case_two_thirds`, `toroidalNephroid_case_two_thirds_z_eq_zero_iff`,
  `toroidalNephroid_case_one_third`, `toroidalNephroid_case_one_third_z_eq_zero_iff`.
- Section 5.4 (`Hypocycloids over torus`): `hypocycloid`, `hypocycloid_norm_sq`,
  `hypocycloid_in_torus_annulus`, `toroidalDeltoid`, `toroidalDeltoid_eq_cylindricalCurve`,
  `toroidalDeltoid_case_two_thirds`, `toroidalDeltoid_case_two_thirds_z_eq_zero_iff`,
  `toroidalDeltoid_case_half`, `toroidalDeltoid_case_half_z_eq_zero_iff`,
  `toroidalAstroid`, `toroidalAstroid_eq_cylindricalCurve`,
  `toroidalAstroid_case_half`, `toroidalAstroid_case_half_z_eq_zero_iff`,
  `toroidalAstroid_case_one_third`, `toroidalAstroid_case_one_third_z_eq_zero_iff`.
-/

public section

open WithLp

namespace Papers.arxiv_2410_13476

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_nine : Real.sqrt 9 = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_sixteen : Real.sqrt 16 = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_sub_sq_eq_zero_iff {B U : ℝ} (hU : U ^ 2 ≤ B ^ 2) :
    Real.sqrt (B ^ 2 - U ^ 2) = 0 ↔ U = B ∨ U = -B := by
  have hnonneg : 0 ≤ B ^ 2 - U ^ 2 := sub_nonneg.mpr hU
  rw [Real.sqrt_eq_zero hnonneg, sub_eq_zero, eq_comm, sq_eq_sq_iff_eq_or_eq_neg]

/-! ### Section 5.3: Epicycloids over Torus -/

/-- Planar epicycloid traced by a circle of radius `r` rolling externally around a fixed circle
of radius `R` centered at the origin. -/
noncomputable def epicycloid (R r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![(r + R) * Real.cos (r * t / R) - r * Real.cos (t * (r + R) / R),
    (r + R) * Real.sin (r * t / R) - r * Real.sin (t * (r + R) / R)]

/-- Definitional unfolding of `epicycloid`. -/
lemma epicycloid_def (R r t : ℝ) :
    epicycloid R r t =
      toLp 2 ![(r + R) * Real.cos (r * t / R) - r * Real.cos (t * (r + R) / R),
        (r + R) * Real.sin (r * t / R) - r * Real.sin (t * (r + R) / R)] := by
  rfl

@[simp, grind =]
lemma epicycloid_apply_zero (R r t : ℝ) :
    epicycloid R r t 0 =
      (r + R) * Real.cos (r * t / R) - r * Real.cos (t * (r + R) / R) := by
  simp [epicycloid_def]

@[simp, grind =]
lemma epicycloid_apply_one (R r t : ℝ) :
    epicycloid R r t 1 =
      (r + R) * Real.sin (r * t / R) - r * Real.sin (t * (r + R) / R) := by
  simp [epicycloid_def]

/-- Squared Euclidean distance from the origin to `epicycloid R r t` for `R ≠ 0`:
`x(t)^2 + y(t)^2 = (r + R)^2 + r^2 - 2 r (r + R) cos t`. -/
theorem epicycloid_norm_sq {R : ℝ} (hR : R ≠ 0) (r t : ℝ) :
    epicycloid R r t 0 ^ 2 + epicycloid R r t 1 ^ 2 =
      (r + R) ^ 2 + r ^ 2 - 2 * r * (r + R) * Real.cos t := by
  have hdiff : t * (r + R) / R - r * t / R = t := by
    field_simp [hR]
    ring
  have hcos : Real.cos (r * t / R) * Real.cos (t * (r + R) / R) +
      Real.sin (r * t / R) * Real.sin (t * (r + R) / R) = Real.cos t := by
    rw [mul_comm (Real.cos (r * t / R)), mul_comm (Real.sin (r * t / R)),
      ← Real.cos_sub, hdiff]
  have hcs1 : Real.cos (r * t / R) ^ 2 + Real.sin (r * t / R) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcs2 : Real.cos (t * (r + R) / R) ^ 2 + Real.sin (t * (r + R) / R) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  simp only [epicycloid_apply_zero, epicycloid_apply_one]
  linear_combination (r + R) ^ 2 * hcs1 + r ^ 2 * hcs2 - 2 * r * (r + R) * hcos

/-- Annular containment of an epicycloid: when `R = a - b`, `0 < r`, `0 < b`, `b < a`, and
`R + 2 * r ≤ a + b`, every point of `epicycloid R r t` lies in the closed torus annulus
`(a - b)^2 ≤ x(t)^2 + y(t)^2 ≤ (a + b)^2`. -/
theorem epicycloid_in_torus_annulus {a b R r : ℝ} (hb : 0 < b) (hab : b < a) (hr : 0 < r)
    (hR : R = a - b) (hbound : R + 2 * r ≤ a + b) (t : ℝ) :
    (a - b) ^ 2 ≤ epicycloid R r t 0 ^ 2 + epicycloid R r t 1 ^ 2 ∧
      epicycloid R r t 0 ^ 2 + epicycloid R r t 1 ^ 2 ≤ (a + b) ^ 2 := by
  have hR0 : R ≠ 0 := by linarith
  rw [epicycloid_norm_sq hR0]
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hrR : 0 < r * (r + R) := by nlinarith
  refine ⟨?_, ?_⟩
  · nlinarith [show (r + R) ^ 2 + r ^ 2 - 2 * r * (r + R) = (a - b) ^ 2 by rw [hR]; ring]
  · have h1 : (r + R) ^ 2 + r ^ 2 - 2 * r * (r + R) * Real.cos t ≤ (R + 2 * r) ^ 2 := by
      nlinarith [show (r + R) ^ 2 + r ^ 2 - 2 * r * (r + R) * (-1) = (R + 2 * r) ^ 2 by ring]
    have h2 : (R + 2 * r) ^ 2 ≤ (a + b) ^ 2 := by nlinarith
    linarith

/-- Toroidal cardioid (`R = r`) over a torus with major radius `a` and minor radius `b = a - r`. -/
noncomputable def toroidalCardioid (a r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![r * (2 * Real.cos t - Real.cos (2 * t)),
    r * (2 * Real.sin t - Real.sin (2 * t)),
    Real.sqrt ((a - r) ^ 2 - (a - r * Real.sqrt (5 - 4 * Real.cos t)) ^ 2)]

/-- Definitional unfolding of `toroidalCardioid`. -/
lemma toroidalCardioid_def (a r t : ℝ) :
    toroidalCardioid a r t =
      toLp 2 ![r * (2 * Real.cos t - Real.cos (2 * t)),
        r * (2 * Real.sin t - Real.sin (2 * t)),
        Real.sqrt ((a - r) ^ 2 - (a - r * Real.sqrt (5 - 4 * Real.cos t)) ^ 2)] := by
  rfl

@[simp, grind =]
lemma toroidalCardioid_apply_zero (a r t : ℝ) :
    toroidalCardioid a r t 0 = r * (2 * Real.cos t - Real.cos (2 * t)) := by
  simp [toroidalCardioid_def]

@[simp, grind =]
lemma toroidalCardioid_apply_one (a r t : ℝ) :
    toroidalCardioid a r t 1 = r * (2 * Real.sin t - Real.sin (2 * t)) := by
  simp [toroidalCardioid_def]

@[simp, grind =]
lemma toroidalCardioid_apply_two (a r t : ℝ) :
    toroidalCardioid a r t 2 =
      Real.sqrt ((a - r) ^ 2 - (a - r * Real.sqrt (5 - 4 * Real.cos t)) ^ 2) := by
  simp [toroidalCardioid_def]

/-- Agreement of `toroidalCardioid a r` with the cylindrical torus curve over `epicycloid r r`
when `0 < r` and `b = a - r`. -/
theorem toroidalCardioid_eq_cylindricalCurve {a r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalCardioid a r t =
      cylindricalCurve (epicycloid r r)
        (fun s ↦ Real.sqrt ((a - r) ^ 2 -
          (a - Real.sqrt (epicycloid r r s 0 ^ 2 + epicycloid r r s 1 ^ 2)) ^ 2)) t := by
  have hnorm : epicycloid r r t 0 ^ 2 + epicycloid r r t 1 ^ 2 =
      r ^ 2 * (5 - 4 * Real.cos t) := by
    rw [epicycloid_norm_sq hr.ne']; ring
  have hsqrt : Real.sqrt (epicycloid r r t 0 ^ 2 + epicycloid r r t 1 ^ 2) =
      r * Real.sqrt (5 - 4 * Real.cos t) := by
    rw [hnorm, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have ha1 : r * t / r = t := by field_simp [hr.ne']
  have ha2 : t * (r + r) / r = 2 * t := by field_simp [hr.ne']; ring
  have hx : epicycloid r r t 0 = r * (2 * Real.cos t - Real.cos (2 * t)) := by
    simp only [epicycloid_apply_zero, ha1, ha2]; ring
  have hy : epicycloid r r t 1 = r * (2 * Real.sin t - Real.sin (2 * t)) := by
    simp only [epicycloid_apply_one, ha1, ha2]; ring
  ext i
  fin_cases i
  · change toroidalCardioid a r t 0 = cylindricalCurve (epicycloid r r) _ t 0
    simp [hx]
  · change toroidalCardioid a r t 1 = cylindricalCurve (epicycloid r r) _ t 1
    simp [hy]
  · change toroidalCardioid a r t 2 = cylindricalCurve (epicycloid r r) _ t 2
    simp only [toroidalCardioid_apply_two, cylindricalCurve_apply_two, hsqrt]

/-- Toroidal cardioid vertical coordinate in the generic interior case `b = 3a/4` (`a = 4r`). -/
theorem toroidalCardioid_case_three_quarters {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalCardioid (4 * r) r t 2 =
      r * Real.sqrt (9 - (4 - Real.sqrt (5 - 4 * Real.cos t)) ^ 2) := by
  have hrad : (4 * r - r) ^ 2 - (4 * r - r * Real.sqrt (5 - 4 * Real.cos t)) ^ 2 =
      r ^ 2 * (9 - (4 - Real.sqrt (5 - 4 * Real.cos t)) ^ 2) := by ring
  rw [toroidalCardioid_apply_two, hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- In the case `b = 3a/4` (`a = 4r`), the toroidal cardioid meets the plane `z = 0` precisely
where `cos t = 1` (at `t = 0, 2π` on `[0, 2π]`), and is strictly non-planar elsewhere. -/
theorem toroidalCardioid_case_three_quarters_z_eq_zero_iff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalCardioid (4 * r) r t 2 = 0 ↔ Real.cos t = 1 := by
  rw [toroidalCardioid_case_three_quarters hr, mul_eq_zero, or_iff_right hr.ne']
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hrad_ge : 1 ≤ Real.sqrt (5 - 4 * Real.cos t) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hrad_le : Real.sqrt (5 - 4 * Real.cos t) ≤ 3 := by
    rw [← sqrt_nine]; exact Real.sqrt_le_sqrt (by linarith)
  have hU : (4 - Real.sqrt (5 - 4 * Real.cos t)) ^ 2 ≤ 3 ^ 2 := by nlinarith
  have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
  rw [h9, sqrt_sub_sq_eq_zero_iff hU]
  constructor
  · rintro (h | h)
    · have hs : Real.sqrt (5 - 4 * Real.cos t) = 1 := by linarith
      have hsq : 5 - 4 * Real.cos t = 1 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
    · exfalso; linarith
  · intro hc
    left
    rw [hc]
    norm_num

/-- Toroidal cardioid vertical coordinate in the boundary tangent case `a = 2b = 2r`. -/
theorem toroidalCardioid_case_half {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalCardioid (2 * r) r t 2 =
      r * Real.sqrt (1 - (2 - Real.sqrt (5 - 4 * Real.cos t)) ^ 2) := by
  have hrad : (2 * r - r) ^ 2 - (2 * r - r * Real.sqrt (5 - 4 * Real.cos t)) ^ 2 =
      r ^ 2 * (1 - (2 - Real.sqrt (5 - 4 * Real.cos t)) ^ 2) := by ring
  rw [toroidalCardioid_apply_two, hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- In the boundary case `a = 2b = 2r`, the toroidal cardioid meets the plane `z = 0` precisely
where `cos t = 1` or `cos t = -1` (doubling the planar points to `t = 0, π, 2π` on `[0, 2π]`). -/
theorem toroidalCardioid_case_half_z_eq_zero_iff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalCardioid (2 * r) r t 2 = 0 ↔ Real.cos t = 1 ∨ Real.cos t = -1 := by
  rw [toroidalCardioid_case_half hr, mul_eq_zero, or_iff_right hr.ne']
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hrad_ge : 1 ≤ Real.sqrt (5 - 4 * Real.cos t) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hrad_le : Real.sqrt (5 - 4 * Real.cos t) ≤ 3 := by
    rw [← sqrt_nine]; exact Real.sqrt_le_sqrt (by linarith)
  have hU : (2 - Real.sqrt (5 - 4 * Real.cos t)) ^ 2 ≤ 1 ^ 2 := by nlinarith
  have hiff : Real.sqrt (1 ^ 2 - (2 - Real.sqrt (5 - 4 * Real.cos t)) ^ 2) = 0 ↔
      2 - Real.sqrt (5 - 4 * Real.cos t) = 1 ∨ 2 - Real.sqrt (5 - 4 * Real.cos t) = -1 :=
    sqrt_sub_sq_eq_zero_iff hU
  rw [one_pow] at hiff
  rw [hiff]
  constructor
  · rintro (h | h)
    · left
      have hs : Real.sqrt (5 - 4 * Real.cos t) = 1 := by linarith
      have hsq : 5 - 4 * Real.cos t = 1 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
    · right
      have hs : Real.sqrt (5 - 4 * Real.cos t) = 3 := by linarith
      have hsq : 5 - 4 * Real.cos t = 9 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
  · rintro (hc | hc)
    · left; rw [hc]; norm_num
    · right; rw [hc, show 5 - 4 * (-1 : ℝ) = 9 by norm_num, sqrt_nine]; norm_num

/-- Toroidal nephroid (`R = 2r`) over a torus with major radius `a` and minor radius
`b = a - 2r`. -/
noncomputable def toroidalNephroid (a r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![r * (3 * Real.cos (t / 2) - Real.cos (3 * t / 2)),
    r * (3 * Real.sin (t / 2) - Real.sin (3 * t / 2)),
    Real.sqrt ((a - 2 * r) ^ 2 - (a - r * Real.sqrt (10 - 6 * Real.cos t)) ^ 2)]

/-- Definitional unfolding of `toroidalNephroid`. -/
lemma toroidalNephroid_def (a r t : ℝ) :
    toroidalNephroid a r t =
      toLp 2 ![r * (3 * Real.cos (t / 2) - Real.cos (3 * t / 2)),
        r * (3 * Real.sin (t / 2) - Real.sin (3 * t / 2)),
        Real.sqrt ((a - 2 * r) ^ 2 - (a - r * Real.sqrt (10 - 6 * Real.cos t)) ^ 2)] := by
  rfl

@[simp, grind =]
lemma toroidalNephroid_apply_zero (a r t : ℝ) :
    toroidalNephroid a r t 0 = r * (3 * Real.cos (t / 2) - Real.cos (3 * t / 2)) := by
  simp [toroidalNephroid_def]

@[simp, grind =]
lemma toroidalNephroid_apply_one (a r t : ℝ) :
    toroidalNephroid a r t 1 = r * (3 * Real.sin (t / 2) - Real.sin (3 * t / 2)) := by
  simp [toroidalNephroid_def]

@[simp, grind =]
lemma toroidalNephroid_apply_two (a r t : ℝ) :
    toroidalNephroid a r t 2 =
      Real.sqrt ((a - 2 * r) ^ 2 - (a - r * Real.sqrt (10 - 6 * Real.cos t)) ^ 2) := by
  simp [toroidalNephroid_def]

/-- Agreement of `toroidalNephroid a r` with the cylindrical torus curve over `epicycloid (2*r) r`
when `0 < r` and `b = a - 2 * r`. -/
theorem toroidalNephroid_eq_cylindricalCurve {a r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalNephroid a r t =
      cylindricalCurve (epicycloid (2 * r) r)
        (fun s ↦ Real.sqrt ((a - 2 * r) ^ 2 -
          (a - Real.sqrt (epicycloid (2 * r) r s 0 ^ 2 +
            epicycloid (2 * r) r s 1 ^ 2)) ^ 2)) t := by
  have h2r : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr.ne'
  have hnorm : epicycloid (2 * r) r t 0 ^ 2 + epicycloid (2 * r) r t 1 ^ 2 =
      r ^ 2 * (10 - 6 * Real.cos t) := by
    rw [epicycloid_norm_sq h2r]; ring
  have hsqrt : Real.sqrt (epicycloid (2 * r) r t 0 ^ 2 + epicycloid (2 * r) r t 1 ^ 2) =
      r * Real.sqrt (10 - 6 * Real.cos t) := by
    rw [hnorm, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have ha1 : r * t / (2 * r) = t / 2 := by field_simp [hr.ne']
  have ha2 : t * (r + 2 * r) / (2 * r) = 3 * t / 2 := by field_simp [hr.ne']; ring
  have hx : epicycloid (2 * r) r t 0 = r * (3 * Real.cos (t / 2) - Real.cos (3 * t / 2)) := by
    simp only [epicycloid_apply_zero, ha1, ha2]; ring
  have hy : epicycloid (2 * r) r t 1 = r * (3 * Real.sin (t / 2) - Real.sin (3 * t / 2)) := by
    simp only [epicycloid_apply_one, ha1, ha2]; ring
  ext i
  fin_cases i
  · change toroidalNephroid a r t 0 = cylindricalCurve (epicycloid (2 * r) r) _ t 0
    simp [hx]
  · change toroidalNephroid a r t 1 = cylindricalCurve (epicycloid (2 * r) r) _ t 1
    simp [hy]
  · change toroidalNephroid a r t 2 = cylindricalCurve (epicycloid (2 * r) r) _ t 2
    simp only [toroidalNephroid_apply_two, cylindricalCurve_apply_two, hsqrt]

/-- Toroidal nephroid vertical coordinate in the generic interior case `b = 2a/3` (`a = 6r`). -/
theorem toroidalNephroid_case_two_thirds {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalNephroid (6 * r) r t 2 =
      r * Real.sqrt (16 - (6 - Real.sqrt (10 - 6 * Real.cos t)) ^ 2) := by
  have hrad : (6 * r - 2 * r) ^ 2 - (6 * r - r * Real.sqrt (10 - 6 * Real.cos t)) ^ 2 =
      r ^ 2 * (16 - (6 - Real.sqrt (10 - 6 * Real.cos t)) ^ 2) := by ring
  rw [toroidalNephroid_apply_two, hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- In the case `b = 2a/3` (`a = 6r`), the toroidal nephroid meets `z = 0` precisely where
`cos t = 1` (at `t = 0, 2π, 4π` on `[0, 4π]`). -/
theorem toroidalNephroid_case_two_thirds_z_eq_zero_iff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalNephroid (6 * r) r t 2 = 0 ↔ Real.cos t = 1 := by
  rw [toroidalNephroid_case_two_thirds hr, mul_eq_zero, or_iff_right hr.ne']
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hrad_ge : 2 ≤ Real.sqrt (10 - 6 * Real.cos t) := by
    rw [← sqrt_four]; exact Real.sqrt_le_sqrt (by linarith)
  have hrad_le : Real.sqrt (10 - 6 * Real.cos t) ≤ 4 := by
    rw [← sqrt_sixteen]; exact Real.sqrt_le_sqrt (by linarith)
  have hU : (6 - Real.sqrt (10 - 6 * Real.cos t)) ^ 2 ≤ 4 ^ 2 := by nlinarith
  have h16 : (16 : ℝ) = 4 ^ 2 := by norm_num
  rw [h16, sqrt_sub_sq_eq_zero_iff hU]
  constructor
  · rintro (h | h)
    · have hs : Real.sqrt (10 - 6 * Real.cos t) = 2 := by linarith
      have hsq : 10 - 6 * Real.cos t = 4 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
    · exfalso; linarith
  · intro hc
    left
    rw [hc, show 10 - 6 * (1 : ℝ) = 4 by norm_num, sqrt_four]
    norm_num

/-- Toroidal nephroid vertical coordinate in the boundary tangent case `a = 3b = 3r`. -/
theorem toroidalNephroid_case_one_third {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalNephroid (3 * r) r t 2 =
      r * Real.sqrt (1 - (3 - Real.sqrt (10 - 6 * Real.cos t)) ^ 2) := by
  have hrad : (3 * r - 2 * r) ^ 2 - (3 * r - r * Real.sqrt (10 - 6 * Real.cos t)) ^ 2 =
      r ^ 2 * (1 - (3 - Real.sqrt (10 - 6 * Real.cos t)) ^ 2) := by ring
  rw [toroidalNephroid_apply_two, hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- In the boundary case `a = 3b = 3r`, the toroidal nephroid meets `z = 0` precisely where
`cos t = 1` or `cos t = -1` (doubling the planar points to `t = 0, π, 2π, 3π, 4π` on `[0, 4π]`). -/
theorem toroidalNephroid_case_one_third_z_eq_zero_iff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalNephroid (3 * r) r t 2 = 0 ↔ Real.cos t = 1 ∨ Real.cos t = -1 := by
  rw [toroidalNephroid_case_one_third hr, mul_eq_zero, or_iff_right hr.ne']
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hrad_ge : 2 ≤ Real.sqrt (10 - 6 * Real.cos t) := by
    rw [← sqrt_four]; exact Real.sqrt_le_sqrt (by linarith)
  have hrad_le : Real.sqrt (10 - 6 * Real.cos t) ≤ 4 := by
    rw [← sqrt_sixteen]; exact Real.sqrt_le_sqrt (by linarith)
  have hU : (3 - Real.sqrt (10 - 6 * Real.cos t)) ^ 2 ≤ 1 ^ 2 := by nlinarith
  have hiff : Real.sqrt (1 ^ 2 - (3 - Real.sqrt (10 - 6 * Real.cos t)) ^ 2) = 0 ↔
      3 - Real.sqrt (10 - 6 * Real.cos t) = 1 ∨ 3 - Real.sqrt (10 - 6 * Real.cos t) = -1 :=
    sqrt_sub_sq_eq_zero_iff hU
  rw [one_pow] at hiff
  rw [hiff]
  constructor
  · rintro (h | h)
    · left
      have hs : Real.sqrt (10 - 6 * Real.cos t) = 2 := by linarith
      have hsq : 10 - 6 * Real.cos t = 4 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
    · right
      have hs : Real.sqrt (10 - 6 * Real.cos t) = 4 := by linarith
      have hsq : 10 - 6 * Real.cos t = 16 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
  · rintro (hc | hc)
    · left; rw [hc, show 10 - 6 * (1 : ℝ) = 4 by norm_num, sqrt_four]; norm_num
    · right; rw [hc, show 10 - 6 * (-1 : ℝ) = 16 by norm_num, sqrt_sixteen]; norm_num

/-! ### Section 5.4: Hypocycloids over Torus -/

/-- Planar hypocycloid traced by a circle of radius `r` rolling internally inside a fixed circle
of radius `R` centered at the origin. -/
noncomputable def hypocycloid (R r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![r * Real.cos (t * (R - r) / R) + (R - r) * Real.cos (r * t / R),
    (R - r) * Real.sin (r * t / R) - r * Real.sin (t * (R - r) / R)]

/-- Definitional unfolding of `hypocycloid`. -/
lemma hypocycloid_def (R r t : ℝ) :
    hypocycloid R r t =
      toLp 2 ![r * Real.cos (t * (R - r) / R) + (R - r) * Real.cos (r * t / R),
        (R - r) * Real.sin (r * t / R) - r * Real.sin (t * (R - r) / R)] := by
  rfl

@[simp, grind =]
lemma hypocycloid_apply_zero (R r t : ℝ) :
    hypocycloid R r t 0 =
      r * Real.cos (t * (R - r) / R) + (R - r) * Real.cos (r * t / R) := by
  simp [hypocycloid_def]

@[simp, grind =]
lemma hypocycloid_apply_one (R r t : ℝ) :
    hypocycloid R r t 1 =
      (R - r) * Real.sin (r * t / R) - r * Real.sin (t * (R - r) / R) := by
  simp [hypocycloid_def]

/-- Squared Euclidean distance from the origin to `hypocycloid R r t` for `R ≠ 0`:
`x(t)^2 + y(t)^2 = (R - r)^2 + 2 r (R - r) cos t + r^2`. -/
theorem hypocycloid_norm_sq {R : ℝ} (hR : R ≠ 0) (r t : ℝ) :
    hypocycloid R r t 0 ^ 2 + hypocycloid R r t 1 ^ 2 =
      (R - r) ^ 2 + 2 * r * (R - r) * Real.cos t + r ^ 2 := by
  have hsum : t * (R - r) / R + r * t / R = t := by
    field_simp [hR]
    ring
  have hcos : Real.cos (t * (R - r) / R) * Real.cos (r * t / R) -
      Real.sin (t * (R - r) / R) * Real.sin (r * t / R) = Real.cos t := by
    rw [← Real.cos_add, hsum]
  have hcs1 : Real.cos (t * (R - r) / R) ^ 2 + Real.sin (t * (R - r) / R) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcs2 : Real.cos (r * t / R) ^ 2 + Real.sin (r * t / R) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  simp only [hypocycloid_apply_zero, hypocycloid_apply_one]
  linear_combination r ^ 2 * hcs1 + (R - r) ^ 2 * hcs2 + 2 * r * (R - r) * hcos

/-- Annular containment of a hypocycloid: when `0 < r`, `r < R`, `0 < b`, `b < a`,
`|2 * r - R| ≥ a - b`, and `R ≤ a + b`, every point of `hypocycloid R r t` lies in the closed
torus annulus `(a - b)^2 ≤ x(t)^2 + y(t)^2 ≤ (a + b)^2`. -/
theorem hypocycloid_in_torus_annulus {a b R r : ℝ} (hb : 0 < b) (hab : b < a) (hr : 0 < r)
    (hrR : r < R) (hinner : a - b ≤ |2 * r - R|) (houter : R ≤ a + b) (t : ℝ) :
    (a - b) ^ 2 ≤ hypocycloid R r t 0 ^ 2 + hypocycloid R r t 1 ^ 2 ∧
      hypocycloid R r t 0 ^ 2 + hypocycloid R r t 1 ^ 2 ≤ (a + b) ^ 2 := by
  have hR0 : R ≠ 0 := by linarith
  rw [hypocycloid_norm_sq hR0]
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hprod : 0 < r * (R - r) := by nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : (2 * r - R) ^ 2 ≤ (R - r) ^ 2 + 2 * r * (R - r) * Real.cos t + r ^ 2 := by
      nlinarith [show (R - r) ^ 2 + 2 * r * (R - r) * (-1) + r ^ 2 = (2 * r - R) ^ 2 by ring]
    have h2 : (a - b) ^ 2 ≤ (2 * r - R) ^ 2 := by
      rw [← sq_abs (2 * r - R)]
      nlinarith [abs_nonneg (2 * r - R)]
    linarith
  · have h1 : (R - r) ^ 2 + 2 * r * (R - r) * Real.cos t + r ^ 2 ≤ R ^ 2 := by
      nlinarith [show (R - r) ^ 2 + 2 * r * (R - r) * 1 + r ^ 2 = R ^ 2 by ring]
    have h2 : R ^ 2 ≤ (a + b) ^ 2 := by nlinarith
    linarith

/-- Toroidal deltoid (`2R = 3r`) over a torus with major radius `a` and minor radius
`b = 3r/2 - a`. -/
noncomputable def toroidalDeltoid (a r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![(r / 2) * (Real.cos (2 * t / 3) + 2 * Real.cos (t / 3)),
    (r / 2) * (Real.sin (2 * t / 3) - 2 * Real.sin (t / 3)),
    Real.sqrt ((3 * r / 2 - a) ^ 2 - (a - (r / 2) * Real.sqrt (5 + 4 * Real.cos t)) ^ 2)]

/-- Definitional unfolding of `toroidalDeltoid`. -/
lemma toroidalDeltoid_def (a r t : ℝ) :
    toroidalDeltoid a r t =
      toLp 2 ![(r / 2) * (Real.cos (2 * t / 3) + 2 * Real.cos (t / 3)),
        (r / 2) * (Real.sin (2 * t / 3) - 2 * Real.sin (t / 3)),
        Real.sqrt ((3 * r / 2 - a) ^ 2 - (a - (r / 2) * Real.sqrt (5 + 4 * Real.cos t)) ^ 2)] := by
  rfl

@[simp, grind =]
lemma toroidalDeltoid_apply_zero (a r t : ℝ) :
    toroidalDeltoid a r t 0 = (r / 2) * (Real.cos (2 * t / 3) + 2 * Real.cos (t / 3)) := by
  simp [toroidalDeltoid_def]

@[simp, grind =]
lemma toroidalDeltoid_apply_one (a r t : ℝ) :
    toroidalDeltoid a r t 1 = (r / 2) * (Real.sin (2 * t / 3) - 2 * Real.sin (t / 3)) := by
  simp [toroidalDeltoid_def]

@[simp, grind =]
lemma toroidalDeltoid_apply_two (a r t : ℝ) :
    toroidalDeltoid a r t 2 =
      Real.sqrt ((3 * r / 2 - a) ^ 2 - (a - (r / 2) * Real.sqrt (5 + 4 * Real.cos t)) ^ 2) := by
  simp [toroidalDeltoid_def]

/-- Agreement of `toroidalDeltoid a r` with the cylindrical torus curve over
`hypocycloid (3 * r / 2) r` when `0 < r` and `b = 3 * r / 2 - a`. -/
theorem toroidalDeltoid_eq_cylindricalCurve {a r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalDeltoid a r t =
      cylindricalCurve (hypocycloid (3 * r / 2) r)
        (fun s ↦ Real.sqrt ((3 * r / 2 - a) ^ 2 -
          (a - Real.sqrt (hypocycloid (3 * r / 2) r s 0 ^ 2 +
            hypocycloid (3 * r / 2) r s 1 ^ 2)) ^ 2)) t := by
  have hR0 : 3 * r / 2 ≠ 0 := by linarith
  have hnorm : hypocycloid (3 * r / 2) r t 0 ^ 2 + hypocycloid (3 * r / 2) r t 1 ^ 2 =
      (r / 2) ^ 2 * (5 + 4 * Real.cos t) := by
    rw [hypocycloid_norm_sq hR0]; ring
  have hsqrt : Real.sqrt (hypocycloid (3 * r / 2) r t 0 ^ 2 +
      hypocycloid (3 * r / 2) r t 1 ^ 2) = (r / 2) * Real.sqrt (5 + 4 * Real.cos t) := by
    rw [hnorm, Real.sqrt_mul (sq_nonneg (r / 2)), Real.sqrt_sq (by linarith)]
  have ha1 : t * (3 * r / 2 - r) / (3 * r / 2) = t / 3 := by field_simp [hr.ne']; ring
  have ha2 : r * t / (3 * r / 2) = 2 * t / 3 := by field_simp [hr.ne']
  have hx : hypocycloid (3 * r / 2) r t 0 =
      (r / 2) * (Real.cos (2 * t / 3) + 2 * Real.cos (t / 3)) := by
    simp only [hypocycloid_apply_zero, ha1, ha2]; ring
  have hy : hypocycloid (3 * r / 2) r t 1 =
      (r / 2) * (Real.sin (2 * t / 3) - 2 * Real.sin (t / 3)) := by
    simp only [hypocycloid_apply_one, ha1, ha2]; ring
  ext i
  fin_cases i
  · change toroidalDeltoid a r t 0 = cylindricalCurve (hypocycloid (3 * r / 2) r) _ t 0
    simp [hx]
  · change toroidalDeltoid a r t 1 = cylindricalCurve (hypocycloid (3 * r / 2) r) _ t 1
    simp [hy]
  · change toroidalDeltoid a r t 2 = cylindricalCurve (hypocycloid (3 * r / 2) r) _ t 2
    simp only [toroidalDeltoid_apply_two, cylindricalCurve_apply_two, hsqrt]

/-- Toroidal deltoid vertical coordinate in the generic interior case `b = 2a/3`
(`a = 9r/10`, `b = 6r/10`). -/
theorem toroidalDeltoid_case_two_thirds {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalDeltoid (9 * r / 10) r t 2 =
      (r / 10) * Real.sqrt (36 - (9 - 5 * Real.sqrt (5 + 4 * Real.cos t)) ^ 2) := by
  have hrad : (3 * r / 2 - 9 * r / 10) ^ 2 -
      (9 * r / 10 - (r / 2) * Real.sqrt (5 + 4 * Real.cos t)) ^ 2 =
      (r / 10) ^ 2 * (36 - (9 - 5 * Real.sqrt (5 + 4 * Real.cos t)) ^ 2) := by ring
  rw [toroidalDeltoid_apply_two, hrad, Real.sqrt_mul (sq_nonneg (r / 10)),
    Real.sqrt_sq (by linarith)]

/-- In the case `b = 2a/3` (`a = 9r/10`), the toroidal deltoid meets `z = 0` precisely where
`cos t = 1` (at `t = 0, 2π, 4π, 6π` on `[0, 6π]`). -/
theorem toroidalDeltoid_case_two_thirds_z_eq_zero_iff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalDeltoid (9 * r / 10) r t 2 = 0 ↔ Real.cos t = 1 := by
  rw [toroidalDeltoid_case_two_thirds hr, mul_eq_zero, or_iff_right (by linarith)]
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hrad_ge : 1 ≤ Real.sqrt (5 + 4 * Real.cos t) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hrad_le : Real.sqrt (5 + 4 * Real.cos t) ≤ 3 := by
    rw [← sqrt_nine]; exact Real.sqrt_le_sqrt (by linarith)
  have hU : (9 - 5 * Real.sqrt (5 + 4 * Real.cos t)) ^ 2 ≤ 6 ^ 2 := by nlinarith
  have h36 : (36 : ℝ) = 6 ^ 2 := by norm_num
  rw [h36, sqrt_sub_sq_eq_zero_iff hU]
  constructor
  · rintro (h | h)
    · exfalso; linarith
    · have hs : Real.sqrt (5 + 4 * Real.cos t) = 3 := by linarith
      have hsq : 5 + 4 * Real.cos t = 9 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
  · intro hc
    right
    rw [hc, show 5 + 4 * (1 : ℝ) = 9 by norm_num, sqrt_nine]
    norm_num

/-- Toroidal deltoid vertical coordinate in the boundary tangent case `b = a/2 = r/2` (`a = r`). -/
theorem toroidalDeltoid_case_half {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalDeltoid r r t 2 =
      (r / 2) * Real.sqrt (1 - (2 - Real.sqrt (5 + 4 * Real.cos t)) ^ 2) := by
  have hrad : (3 * r / 2 - r) ^ 2 - (r - (r / 2) * Real.sqrt (5 + 4 * Real.cos t)) ^ 2 =
      (r / 2) ^ 2 * (1 - (2 - Real.sqrt (5 + 4 * Real.cos t)) ^ 2) := by ring
  rw [toroidalDeltoid_apply_two, hrad, Real.sqrt_mul (sq_nonneg (r / 2)),
    Real.sqrt_sq (by linarith)]

/-- In the boundary case `b = a/2 = r/2`, the toroidal deltoid meets `z = 0` precisely where
`cos t = 1` or `cos t = -1` (doubling the planar points to `t = 0, π, 2π, 3π, 4π, 5π, 6π` on
`[0, 6π]`). -/
theorem toroidalDeltoid_case_half_z_eq_zero_iff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalDeltoid r r t 2 = 0 ↔ Real.cos t = 1 ∨ Real.cos t = -1 := by
  rw [toroidalDeltoid_case_half hr, mul_eq_zero, or_iff_right (by linarith)]
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hrad_ge : 1 ≤ Real.sqrt (5 + 4 * Real.cos t) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hrad_le : Real.sqrt (5 + 4 * Real.cos t) ≤ 3 := by
    rw [← sqrt_nine]; exact Real.sqrt_le_sqrt (by linarith)
  have hU : (2 - Real.sqrt (5 + 4 * Real.cos t)) ^ 2 ≤ 1 ^ 2 := by nlinarith
  have hiff : Real.sqrt (1 ^ 2 - (2 - Real.sqrt (5 + 4 * Real.cos t)) ^ 2) = 0 ↔
      2 - Real.sqrt (5 + 4 * Real.cos t) = 1 ∨ 2 - Real.sqrt (5 + 4 * Real.cos t) = -1 :=
    sqrt_sub_sq_eq_zero_iff hU
  rw [one_pow] at hiff
  rw [hiff]
  constructor
  · rintro (h | h)
    · right
      have hs : Real.sqrt (5 + 4 * Real.cos t) = 1 := by linarith
      have hsq : 5 + 4 * Real.cos t = 1 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
    · left
      have hs : Real.sqrt (5 + 4 * Real.cos t) = 3 := by linarith
      have hsq : 5 + 4 * Real.cos t = 9 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
  · rintro (hc | hc)
    · right; rw [hc, show 5 + 4 * (1 : ℝ) = 9 by norm_num, sqrt_nine]; norm_num
    · left; rw [hc]; norm_num

/-- Toroidal astroid (`R = 4r`) over a torus with major radius `a` and minor radius
`b = 4r - a`. -/
noncomputable def toroidalAstroid (a r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![r * (3 * Real.cos (t / 4) + Real.cos (3 * t / 4)),
    r * (3 * Real.sin (t / 4) - Real.sin (3 * t / 4)),
    Real.sqrt ((4 * r - a) ^ 2 - (a - r * Real.sqrt (10 + 6 * Real.cos t)) ^ 2)]

/-- Definitional unfolding of `toroidalAstroid`. -/
lemma toroidalAstroid_def (a r t : ℝ) :
    toroidalAstroid a r t =
      toLp 2 ![r * (3 * Real.cos (t / 4) + Real.cos (3 * t / 4)),
        r * (3 * Real.sin (t / 4) - Real.sin (3 * t / 4)),
        Real.sqrt ((4 * r - a) ^ 2 - (a - r * Real.sqrt (10 + 6 * Real.cos t)) ^ 2)] := by
  rfl

@[simp, grind =]
lemma toroidalAstroid_apply_zero (a r t : ℝ) :
    toroidalAstroid a r t 0 = r * (3 * Real.cos (t / 4) + Real.cos (3 * t / 4)) := by
  simp [toroidalAstroid_def]

@[simp, grind =]
lemma toroidalAstroid_apply_one (a r t : ℝ) :
    toroidalAstroid a r t 1 = r * (3 * Real.sin (t / 4) - Real.sin (3 * t / 4)) := by
  simp [toroidalAstroid_def]

@[simp, grind =]
lemma toroidalAstroid_apply_two (a r t : ℝ) :
    toroidalAstroid a r t 2 =
      Real.sqrt ((4 * r - a) ^ 2 - (a - r * Real.sqrt (10 + 6 * Real.cos t)) ^ 2) := by
  simp [toroidalAstroid_def]

/-- Agreement of `toroidalAstroid a r` with the cylindrical torus curve over
`hypocycloid (4 * r) r` when `0 < r` and `b = 4 * r - a`. -/
theorem toroidalAstroid_eq_cylindricalCurve {a r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalAstroid a r t =
      cylindricalCurve (hypocycloid (4 * r) r)
        (fun s ↦ Real.sqrt ((4 * r - a) ^ 2 -
          (a - Real.sqrt (hypocycloid (4 * r) r s 0 ^ 2 +
            hypocycloid (4 * r) r s 1 ^ 2)) ^ 2)) t := by
  have h4r : 4 * r ≠ 0 := mul_ne_zero (by norm_num) hr.ne'
  have hnorm : hypocycloid (4 * r) r t 0 ^ 2 + hypocycloid (4 * r) r t 1 ^ 2 =
      r ^ 2 * (10 + 6 * Real.cos t) := by
    rw [hypocycloid_norm_sq h4r]; ring
  have hsqrt : Real.sqrt (hypocycloid (4 * r) r t 0 ^ 2 + hypocycloid (4 * r) r t 1 ^ 2) =
      r * Real.sqrt (10 + 6 * Real.cos t) := by
    rw [hnorm, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have ha1 : t * (4 * r - r) / (4 * r) = 3 * t / 4 := by field_simp [hr.ne']; ring
  have ha2 : r * t / (4 * r) = t / 4 := by field_simp [hr.ne']
  have hx : hypocycloid (4 * r) r t 0 =
      r * (3 * Real.cos (t / 4) + Real.cos (3 * t / 4)) := by
    simp only [hypocycloid_apply_zero, ha1, ha2]; ring
  have hy : hypocycloid (4 * r) r t 1 =
      r * (3 * Real.sin (t / 4) - Real.sin (3 * t / 4)) := by
    simp only [hypocycloid_apply_one, ha1, ha2]; ring
  ext i
  fin_cases i
  · change toroidalAstroid a r t 0 = cylindricalCurve (hypocycloid (4 * r) r) _ t 0
    simp [hx]
  · change toroidalAstroid a r t 1 = cylindricalCurve (hypocycloid (4 * r) r) _ t 1
    simp [hy]
  · change toroidalAstroid a r t 2 = cylindricalCurve (hypocycloid (4 * r) r) _ t 2
    simp only [toroidalAstroid_apply_two, cylindricalCurve_apply_two, hsqrt]

/-- Toroidal astroid closed form in the generic interior case `b = a/2` (`a = 8r/3`, `b = 4r/3`):
`γ(t) = (4r cos^3(t/4), 4r sin^3(t/4), (r/3) √(16 - (8 - 3√(10 + 6 cos t))^2))`. -/
theorem toroidalAstroid_case_half {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalAstroid (8 * r / 3) r t =
      toLp 2 ![4 * r * Real.cos (t / 4) ^ 3,
        4 * r * Real.sin (t / 4) ^ 3,
        (r / 3) * Real.sqrt (16 - (8 - 3 * Real.sqrt (10 + 6 * Real.cos t)) ^ 2)] := by
  have h3t : 3 * t / 4 = 3 * (t / 4) := by ring
  have hcos3 : Real.cos (3 * (t / 4)) = 4 * Real.cos (t / 4) ^ 3 - 3 * Real.cos (t / 4) :=
    Real.cos_three_mul (t / 4)
  have hsin3 : Real.sin (3 * (t / 4)) = 3 * Real.sin (t / 4) - 4 * Real.sin (t / 4) ^ 3 :=
    Real.sin_three_mul (t / 4)
  have hrad : (4 * r - 8 * r / 3) ^ 2 -
      (8 * r / 3 - r * Real.sqrt (10 + 6 * Real.cos t)) ^ 2 =
      (r / 3) ^ 2 * (16 - (8 - 3 * Real.sqrt (10 + 6 * Real.cos t)) ^ 2) := by ring
  have hr3 : 0 ≤ r / 3 := by linarith
  ext i
  fin_cases i
  · simp [toroidalAstroid_def, h3t, hcos3]; ring
  · simp [toroidalAstroid_def, h3t, hsin3]; ring
  · simp [toroidalAstroid_def, hrad, Real.sqrt_mul (sq_nonneg (r / 3)),
      Real.sqrt_sq hr3]

/-- In the case `b = a/2` (`a = 8r/3`), the toroidal astroid meets `z = 0` precisely where
`cos t = 1` (at `t = 0, 2π, 4π, 6π, 8π` on `[0, 8π]`). -/
theorem toroidalAstroid_case_half_z_eq_zero_iff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalAstroid (8 * r / 3) r t 2 = 0 ↔ Real.cos t = 1 := by
  have hval : toroidalAstroid (8 * r / 3) r t 2 =
      (r / 3) * Real.sqrt (16 - (8 - 3 * Real.sqrt (10 + 6 * Real.cos t)) ^ 2) := by
    rw [toroidalAstroid_case_half hr]
    simp
  rw [hval, mul_eq_zero, or_iff_right (by linarith)]
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hrad_ge : 2 ≤ Real.sqrt (10 + 6 * Real.cos t) := by
    rw [← sqrt_four]; exact Real.sqrt_le_sqrt (by linarith)
  have hrad_le : Real.sqrt (10 + 6 * Real.cos t) ≤ 4 := by
    rw [← sqrt_sixteen]; exact Real.sqrt_le_sqrt (by linarith)
  have hU : (8 - 3 * Real.sqrt (10 + 6 * Real.cos t)) ^ 2 ≤ 4 ^ 2 := by nlinarith
  have h16 : (16 : ℝ) = 4 ^ 2 := by norm_num
  rw [h16, sqrt_sub_sq_eq_zero_iff hU]
  constructor
  · rintro (h | h)
    · exfalso; linarith
    · have hs : Real.sqrt (10 + 6 * Real.cos t) = 4 := by linarith
      have hsq : 10 + 6 * Real.cos t = 16 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
  · intro hc
    right
    rw [hc, show 10 + 6 * (1 : ℝ) = 16 by norm_num, sqrt_sixteen]
    norm_num

/-- Toroidal astroid vertical coordinate in the boundary tangent case `b = r = a/3` (`a = 3r`). -/
theorem toroidalAstroid_case_one_third {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalAstroid (3 * r) r t 2 =
      r * Real.sqrt (1 - (3 - Real.sqrt (10 + 6 * Real.cos t)) ^ 2) := by
  have hrad : (4 * r - 3 * r) ^ 2 - (3 * r - r * Real.sqrt (10 + 6 * Real.cos t)) ^ 2 =
      r ^ 2 * (1 - (3 - Real.sqrt (10 + 6 * Real.cos t)) ^ 2) := by ring
  rw [toroidalAstroid_apply_two, hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- In the boundary case `b = r = a/3`, the toroidal astroid meets `z = 0` precisely where
`cos t = 1` or `cos t = -1` (doubling the planar points to
`t = 0, π, 2π, 3π, 4π, 5π, 6π, 7π, 8π` on `[0, 8π]`). -/
theorem toroidalAstroid_case_one_third_z_eq_zero_iff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    toroidalAstroid (3 * r) r t 2 = 0 ↔ Real.cos t = 1 ∨ Real.cos t = -1 := by
  rw [toroidalAstroid_case_one_third hr, mul_eq_zero, or_iff_right hr.ne']
  have hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcos_ge : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hrad_ge : 2 ≤ Real.sqrt (10 + 6 * Real.cos t) := by
    rw [← sqrt_four]; exact Real.sqrt_le_sqrt (by linarith)
  have hrad_le : Real.sqrt (10 + 6 * Real.cos t) ≤ 4 := by
    rw [← sqrt_sixteen]; exact Real.sqrt_le_sqrt (by linarith)
  have hU : (3 - Real.sqrt (10 + 6 * Real.cos t)) ^ 2 ≤ 1 ^ 2 := by nlinarith
  have hiff : Real.sqrt (1 ^ 2 - (3 - Real.sqrt (10 + 6 * Real.cos t)) ^ 2) = 0 ↔
      3 - Real.sqrt (10 + 6 * Real.cos t) = 1 ∨ 3 - Real.sqrt (10 + 6 * Real.cos t) = -1 :=
    sqrt_sub_sq_eq_zero_iff hU
  rw [one_pow] at hiff
  rw [hiff]
  constructor
  · rintro (h | h)
    · right
      have hs : Real.sqrt (10 + 6 * Real.cos t) = 2 := by linarith
      have hsq : 10 + 6 * Real.cos t = 4 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
    · left
      have hs : Real.sqrt (10 + 6 * Real.cos t) = 4 := by linarith
      have hsq : 10 + 6 * Real.cos t = 16 := by
        have := congrArg (· ^ 2) hs; rw [Real.sq_sqrt (by linarith)] at this; linarith
      linarith
  · rintro (hc | hc)
    · right; rw [hc, show 10 + 6 * (1 : ℝ) = 16 by norm_num, sqrt_sixteen]; norm_num
    · left; rw [hc, show 10 + 6 * (-1 : ℝ) = 4 by norm_num, sqrt_four]; norm_num

end Papers.arxiv_2410_13476
