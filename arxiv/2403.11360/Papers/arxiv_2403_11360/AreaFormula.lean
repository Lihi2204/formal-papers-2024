/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Sagmeister, "On the area of ordinary
   hyperbolic reduced polygons", arXiv:2403.11360 (v1), https://arxiv.org/abs/2403.11360v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11360.ButterflyCongruence
import PaperLib.Geometry.Hyperbolic.LambertTrigonometry

/-!
# Area Formula for Ordinary Hyperbolic Reduced Polygons

Formalizes Section 4 (Theorem 4.1) of Ádám Sagmeister, *On the area of ordinary hyperbolic
reduced polygons* (`arXiv:2403.11360v1`), expressing the hyperbolic area of an ordinary reduced
`n`-gon `R` of thickness `w` in terms of the butterfly angles `φ_i` and the area-angle function
`F_w(φ_i) = f_w(g_w(φ_i))`:
1. Hyperbolic trigonometric and inverse-function identities for `g_w`, `f_w`, and `F_w`.
2. Acute angle bounds and right-triangle trigonometric identities for the butterfly angles
   `φ_i = butterflyAnglePhi P h i` and `α_i = butterflyAngleAlpha P h i`.
3. Proof that `α_i = F_w(φ_i)` and the Gauss–Bonnet area formula
   `area(R) = (n - 2) π - 2 ∑_{i=1}^n F_w(φ_i)`, together with `∑_{i=1}^n φ_i ≤ π`.

## Main declarations

* `Papers.arxiv_2403_11360.tanh_sub_eq`: hyperbolic tangent subtraction formula.
* `Papers.arxiv_2403_11360.sinh_artanh_eq`: identity `sinh (artanh x) = x / √(1 - x²)`.
* `Papers.arxiv_2403_11360.funcG_eq_tanh_of_cos_eq`: unique root `tanh b = g_w(φ)` in
  `(0, tanh w)`.
* `Papers.arxiv_2403_11360.funcF_funcG_eq_arcsin_ratio`: expression of `F_w(φ)` via `sinh` and
  `artanh`.
* `Papers.arxiv_2403_11360.butterflyAnglePhi_mem_Ioo`,
  `Papers.arxiv_2403_11360.butterflyAngleAlpha_mem_Ioo`: strict acuteness `0 < φ_i, α_i < π / 2`.
* `Papers.arxiv_2403_11360.cos_butterflyAnglePhi_eq`,
  `Papers.arxiv_2403_11360.sin_butterflyAngleAlpha_eq`: hyperbolic right-triangle laws for `φ_i`
  and `α_i`.
* `Papers.arxiv_2403_11360.butterflyAngleAlpha_eq_areaAngleFn`: equality `α_i = F_w(φ_i)`.
* `Papers.arxiv_2403_11360.area_eq_sub_two_mul_sum`: Theorem 4.1, area
  formula for ordinary reduced hyperbolic `n`-gons.
* `Papers.arxiv_2403_11360.sum_butterflyAnglePhi_le_pi`: upper bound `∑_{i=1}^n φ_i ≤ π`.

## Source correspondence

* `main.tex` (v1), Section 4, Theorem 4.1 (`\label{thm:area}`,
  lines 226–282), Equations `\eqref{eq:cosphi}`, `\eqref{eq:tanhbi}`, `\eqref{eq:sinhci}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti (pslS)
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.CompactConvexPolygon
open scoped MatrixGroups Real Pointwise

namespace Papers.arxiv_2403_11360

/-! ### Analytic & Hyperbolic-Trigonometric Identities for `funcG`, `funcF`, `areaAngleFn` -/

/-- Hyperbolic tangent subtraction formula:
`tanh (w - b) = (tanh w - tanh b) / (1 - tanh w * tanh b)`. -/
theorem tanh_sub_eq (w b : ℝ) :
    Real.tanh (w - b) = (Real.tanh w - Real.tanh b) / (1 - Real.tanh w * Real.tanh b) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_sub, Real.cosh_sub]
  have hcw : Real.cosh w ≠ 0 := (Real.cosh_pos w).ne'
  have hcb : Real.cosh b ≠ 0 := (Real.cosh_pos b).ne'
  field_simp

/-- Composition identity `sinh (artanh x) = x / √(1 - x²)` for `|x| < 1`. -/
theorem sinh_artanh_eq {x : ℝ} (hx : |x| < 1) :
    Real.sinh (Real.artanh x) = x / Real.sqrt (1 - x ^ 2) := by
  have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  have htanh : Real.tanh (Real.artanh x) = x := Real.tanh_artanh hx_mem
  have hcosh_pos : 0 < Real.cosh (Real.artanh x) := Real.cosh_pos _
  have hsinh : Real.sinh (Real.artanh x) = x * Real.cosh (Real.artanh x) := by
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff hcosh_pos.ne'] at htanh
    exact htanh
  have h1x2_pos : 0 < 1 - x ^ 2 := by
    nlinarith [hx_mem.1, hx_mem.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 h1x2_pos
  have hprod_sq : (Real.cosh (Real.artanh x) * Real.sqrt (1 - x ^ 2)) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt h1x2_pos.le]
    have hcs : Real.cosh (Real.artanh x) ^ 2 - Real.sinh (Real.artanh x) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    rw [hsinh] at hcs
    linear_combination hcs
  have hprod : Real.cosh (Real.artanh x) * Real.sqrt (1 - x ^ 2) = 1 := by
    nlinarith [mul_pos hcosh_pos hsqrt_pos]
  rw [hsinh, eq_div_iff hsqrt_pos.ne', mul_assoc, hprod, mul_one]

/-- Solving `cos φ = tanh b / tanh (w - b)` with `0 < b < w` yields `tanh b = g_w(φ)`, since the
larger quadratic root exceeds `tanh w`. -/
theorem funcG_eq_tanh_of_cos_eq {w b φ : ℝ} (hw : 0 < w) (hb : 0 < b) (hbw : b < w)
    (hcos : Real.cos φ = Real.tanh b / Real.tanh (w - b)) :
    Real.tanh b = funcG w φ := by
  set t := Real.tanh w
  set u := Real.tanh b
  have ht_pos : 0 < t := tanh_pos hw
  have ht_lt : t < 1 := tanh_lt_one w
  have hu_pos : 0 < u := tanh_pos hb
  have hu_lt1 : u < 1 := tanh_lt_one b
  have hwb_pos : 0 < w - b := sub_pos.mpr hbw
  have htwb_pos : 0 < Real.tanh (w - b) := tanh_pos hwb_pos
  have hcos_pos : 0 < Real.cos φ := by
    rw [hcos]
    exact div_pos hu_pos htwb_pos
  have hden_pos : 0 < 1 - t * u := by nlinarith
  have htwb_eq : Real.tanh (w - b) = (t - u) / (1 - t * u) := tanh_sub_eq w b
  have hu_lt_t : u < t := by
    rw [htwb_eq, div_pos_iff] at htwb_pos
    rcases htwb_pos with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  have hquad_u : t * u ^ 2 - (1 + Real.cos φ) * u + t * Real.cos φ = 0 := by
    have h1 : Real.cos φ * ((t - u) / (1 - t * u)) = u := by
      rw [← htwb_eq, hcos, div_mul_cancel₀ _ htwb_pos.ne']
    have h2 : Real.cos φ * (t - u) = u * (1 - t * u) := by
      rw [mul_div_assoc', div_eq_iff hden_pos.ne'] at h1
      linarith
    linarith
  have hquad_g : t * funcG w φ ^ 2 - (1 + Real.cos φ) * funcG w φ + t * Real.cos φ = 0 :=
    funcG_quadratic_eq hw hcos_pos.le
  have hfact : (u - funcG w φ) * (t * (u + funcG w φ) - (1 + Real.cos φ)) = 0 := by
    linear_combination hquad_u - hquad_g
  rcases mul_eq_zero.mp hfact with hsub0 | hsum0
  · exact sub_eq_zero.mp hsub0
  · exfalso
    have hsum_eq : 2 * t * u = 1 + Real.cos φ + funcR w φ := by
      have hg2 : 2 * t * funcG w φ = 1 + Real.cos φ - funcR w φ := by
        rw [funcG_def, show Real.tanh w = t from rfl, mul_div_cancel₀ _ (by positivity)]
      linarith
    have hr_pos : 0 < funcR w φ := funcR_pos hw hcos_pos.le
    have hr_sq : funcR w φ ^ 2 = (1 + Real.cos φ) ^ 2 - 4 * t ^ 2 * Real.cos φ := by
      rw [funcR_def, show Real.tanh w = t from rfl,
        Real.sq_sqrt (discriminant_pos hw hcos_pos.le).le]
    have h_low : 2 * t ^ 2 - (1 + Real.cos φ) < funcR w φ := by
      rcases le_or_gt (2 * t ^ 2 - (1 + Real.cos φ)) 0 with hle | hgt
      · linarith
      · have hsq : (2 * t ^ 2 - (1 + Real.cos φ)) ^ 2 < funcR w φ ^ 2 := by
          rw [hr_sq]
          have h1 : 0 < 4 * t ^ 2 * (1 - t ^ 2) := by
            have : t ^ 2 < 1 := by nlinarith
            nlinarith [sq_pos_of_pos ht_pos]
          linarith [show (1 + Real.cos φ) ^ 2 - 4 * t ^ 2 * Real.cos φ -
              (2 * t ^ 2 - (1 + Real.cos φ)) ^ 2 = 4 * t ^ 2 * (1 - t ^ 2) by ring]
        nlinarith
    have : 2 * t * t < 2 * t * u := by nlinarith
    nlinarith

/-- Expressing `F_w(φ) = f_w(g_w(φ))` as
`arcsin (sinh (artanh (g_w(φ))) / sinh (w - artanh (g_w(φ))))` for `0 < w` and `0 < cos φ`. -/
theorem funcF_funcG_eq_arcsin_ratio {w φ : ℝ} (hw : 0 < w) (hcos : 0 < Real.cos φ) :
    funcF w (funcG w φ) =
      Real.arcsin (Real.sinh (Real.artanh (funcG w φ)) /
        Real.sinh (w - Real.artanh (funcG w φ))) := by
  set t := Real.tanh w
  set g := funcG w φ
  have ht_pos : 0 < t := tanh_pos hw
  have ht_lt : t < 1 := tanh_lt_one w
  have hg_mem : g ∈ Set.Ioo 0 t := funcG_mem_Ioo hw hcos
  have hg_pos : 0 < g := hg_mem.1
  have hg_lt_t : g < t := hg_mem.2
  have hg_lt1 : g < 1 := lt_trans hg_lt_t ht_lt
  have hg_abs : |g| < 1 := abs_lt.mpr ⟨by linarith, hg_lt1⟩
  have hsinh_b : Real.sinh (Real.artanh g) = g / Real.sqrt (1 - g ^ 2) :=
    sinh_artanh_eq hg_abs
  set b := Real.artanh g
  have htb : Real.tanh b = g := Real.tanh_artanh (abs_lt.mp hg_abs)
  set y := (t - g) / (1 - t * g)
  have hden_pos : 0 < 1 - t * g := by nlinarith
  have hy_pos : 0 < y := div_pos (sub_pos.mpr hg_lt_t) hden_pos
  have hy_lt1 : y < 1 := by
    rw [div_lt_one hden_pos]
    nlinarith
  have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith, hy_lt1⟩
  have htwb : Real.tanh (w - b) = y := by
    rw [tanh_sub_eq w b, htb]
  have hwb_eq : w - b = Real.artanh y := by
    rw [← htwb, Real.artanh_tanh]
  have h1y2 : 1 - y ^ 2 = (1 - t ^ 2) * (1 - g ^ 2) / (1 - t * g) ^ 2 := by
    dsimp only [y]
    field_simp
    ring
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have h1g2_pos : 0 < 1 - g ^ 2 := by nlinarith
  have hsqrt_1y2 : Real.sqrt (1 - y ^ 2) =
      Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - g ^ 2) / (1 - t * g) := by
    rw [h1y2, Real.sqrt_div (by positivity), Real.sqrt_mul h1t2_pos.le,
      Real.sqrt_sq hden_pos.le]
  have hsinh_c : Real.sinh (w - b) =
      (t - g) / (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - g ^ 2)) := by
    rw [hwb_eq, sinh_artanh_eq hy_abs, hsqrt_1y2]
    dsimp only [y]
    have hst : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1t2_pos).ne'
    have hsg : Real.sqrt (1 - g ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1g2_pos).ne'
    field_simp
  rw [funcF_def, show Real.tanh w = t from rfl, hsinh_b, hsinh_c]
  congr 1
  have hst : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1t2_pos).ne'
  have hsg : Real.sqrt (1 - g ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1g2_pos).ne'
  have htg : t - g ≠ 0 := (sub_pos.mpr hg_lt_t).ne'
  field_simp

/-! ### Hyperbolic Right-Triangle Trigonometry & Butterfly Angle Laws -/

/-- General hyperbolic right-triangle trigonometry on `ℍ`: if `interiorAngle A B C = π / 2` with
distinct vertices `A, B, C`, then the angle at `B` lies in `(0, π / 2)`,
`cos (interiorAngle B A C) = tanh (dist A B) / tanh (dist B C)`, and
`sin (interiorAngle B A C) = sinh (dist A C) / sinh (dist B C)`. -/
private lemma rightTriangle_trig {A B C : ℍ} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (h90 : UpperHalfPlane.interiorAngle A B C = Real.pi / 2) :
    (0 < UpperHalfPlane.interiorAngle B A C ∧ UpperHalfPlane.interiorAngle B A C < Real.pi / 2) ∧
      Real.cos (UpperHalfPlane.interiorAngle B A C) =
        Real.tanh (dist A B) / Real.tanh (dist B C) ∧
      Real.sin (UpperHalfPlane.interiorAngle B A C) =
        Real.sinh (dist A C) / Real.sinh (dist B C) := by
  set a := dist A B
  set b := dist A C
  set c := dist B C
  set θ := UpperHalfPlane.interiorAngle B A C
  have ha : 0 < a := dist_pos.2 hAB
  have hb : 0 < b := dist_pos.2 hAC
  have hc : 0 < c := dist_pos.2 hBC
  have hpyth : Real.cosh c = Real.cosh a * Real.cosh b :=
    (interiorAngle_eq_pi_div_two_iff_cosh_eq hAB hAC).1 h90
  have hlaw : Real.cosh b = Real.cosh a * Real.cosh c - Real.sinh a * Real.sinh c * Real.cos θ := by
    have h := cosh_dist_eq_cosh_mul_cosh_sub hAB.symm hBC
    rwa [dist_comm B A] at h
  have hsa_pos : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha
  have hsb_pos : 0 < Real.sinh b := Real.sinh_pos_iff.2 hb
  have hsc_pos : 0 < Real.sinh c := Real.sinh_pos_iff.2 hc
  have hca_pos : 0 < Real.cosh a := Real.cosh_pos a
  have hcb_pos : 0 < Real.cosh b := Real.cosh_pos b
  have hcc_pos : 0 < Real.cosh c := Real.cosh_pos c
  have hcos_rel : Real.sinh a * Real.cosh c = Real.cosh a * Real.sinh c * Real.cos θ := by
    have h1 : Real.cosh c * (Real.cosh a ^ 2 - 1) =
        Real.sinh a * Real.cosh a * Real.sinh c * Real.cos θ := by
      have hlaw' : Real.cosh a * Real.cosh c =
          Real.cosh b + Real.sinh a * Real.sinh c * Real.cos θ := by linarith
      calc Real.cosh c * (Real.cosh a ^ 2 - 1)
          = Real.cosh a * (Real.cosh a * Real.cosh c) - Real.cosh c := by ring
        _ = Real.cosh a * (Real.cosh b + Real.sinh a * Real.sinh c * Real.cos θ) -
              Real.cosh c := by rw [hlaw']
        _ = Real.cosh a * Real.cosh b - Real.cosh c +
              Real.sinh a * Real.cosh a * Real.sinh c * Real.cos θ := by ring
        _ = Real.sinh a * Real.cosh a * Real.sinh c * Real.cos θ := by rw [← hpyth]; ring
    have h2 : Real.sinh a * (Real.sinh a * Real.cosh c) =
        Real.sinh a * (Real.cosh a * Real.sinh c * Real.cos θ) := by
      have hcs : Real.cosh a ^ 2 - 1 = Real.sinh a ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq a]
      rw [hcs] at h1
      linarith
    exact mul_left_cancel₀ hsa_pos.ne' h2
  have hcos_eq : Real.cos θ = Real.tanh a / Real.tanh c := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_div_div_eq, eq_div_iff (mul_pos hca_pos hsc_pos).ne']
    linarith
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (interiorAngle_nonneg B A C) (interiorAngle_le_pi B A C)
  have hsin_sq : Real.sin θ ^ 2 = (Real.sinh b / Real.sinh c) ^ 2 := by
    have hcos_val : Real.cos θ = Real.sinh a * Real.cosh c / (Real.cosh a * Real.sinh c) := by
      rw [eq_div_iff (mul_pos hca_pos hsc_pos).ne']
      linarith
    rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ], hcos_val]
    have hcs_a : Real.cosh a ^ 2 - Real.sinh a ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq a
    have hcs_b : Real.cosh b ^ 2 - Real.sinh b ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq b
    have hcs_c : Real.cosh c ^ 2 - Real.sinh c ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq c
    field_simp [hca_pos.ne', hsc_pos.ne']
    nlinarith [sq_nonneg (Real.cosh c - Real.cosh a * Real.cosh b)]
  have hsin_eq : Real.sin θ = Real.sinh b / Real.sinh c := by
    have hsb_div_pos : 0 < Real.sinh b / Real.sinh c := div_pos hsb_pos hsc_pos
    nlinarith
  have hcos_pos : 0 < Real.cos θ := by
    rw [hcos_eq]
    exact div_pos (tanh_pos ha) (tanh_pos hc)
  have hsin_pos : 0 < Real.sin θ := by
    rw [hsin_eq]
    exact div_pos hsb_pos hsc_pos
  have hθ_pos : 0 < θ := by
    rcases eq_or_lt_of_le (interiorAngle_nonneg B A C) with h0 | hpos
    · exfalso
      have : Real.sin θ = 0 := by
        change Real.sin (UpperHalfPlane.interiorAngle B A C) = 0
        rw [← h0, Real.sin_zero]
      linarith
    · exact hpos
  have hθ_lt : θ < Real.pi / 2 := by
    by_contra! hge
    have hcos_le : Real.cos θ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge
        ((interiorAngle_le_pi B A C).trans (by linarith [Real.pi_pos]))
    linarith
  exact ⟨⟨hθ_pos, hθ_lt⟩, hcos_eq, hsin_eq⟩

/-- If `p` lies on `geodesicSegment x y` with `p ≠ y`, the geodesic ray from `y` to `p` equals
the geodesic ray from `y` to `x`. -/
private lemma geodesicBetween_right_eq_of_mem_segment {x y p : ℍ}
    (hp : p ∈ geodesicSegment x y) (hpy : p ≠ y) :
    geodesicBetween y p = geodesicBetween y x := by
  rw [mem_geodesicSegment_iff] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  set g := geodesicBetween x y
  set d := dist x y
  have ht_lt : t < d := by
    refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    exact hpy (geodesicLine_geodesicBetween_dist x y)
  have hxy : x ≠ y := by
    intro h0
    have hd0 : d = 0 := by simp [d, h0]
    linarith [ht.1]
  have hdist_py : dist (geodesicLine g t) y = d - t := by
    rw [← geodesicLine_geodesicBetween_dist x y, dist_geodesicLine, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 ht_lt.le)]
  rw [geodesicBetween_swap hpy, geodesicBetween_swap hxy, hdist_py]
  conv_lhs => rw [← geodesicLine_geodesicBetween_dist x y]
  rw [geodesicBetween_geodesicLine_of_lt g ht_lt, mul_assoc g,
    ← QuotientGroup.mk_mul, ← dilation_add, add_sub_cancel]

/-- If `p` lies on `geodesicSegment x y` with `p ≠ x`, the geodesic ray from `x` to `p` equals
the geodesic ray from `x` to `y`. -/
private lemma geodesicBetween_left_eq_of_mem_segment {x y p : ℍ}
    (hp : p ∈ geodesicSegment x y) (hpx : p ≠ x) :
    geodesicBetween x p = geodesicBetween x y := by
  rw [mem_geodesicSegment_iff] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  set g := geodesicBetween x y
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    exact hpx (geodesicLine_geodesicBetween_zero x y)
  rw [← geodesicLine_geodesicBetween_zero x y, geodesicBetween_geodesicLine_of_lt g ht_pos,
    dilation_zero]
  simp

/-- If `p` lies strictly between `x` and `y`, then
`geodesicBetween p y = geodesicBetween p x * pslS`. -/
private lemma geodesicBetween_interior_swap {x y p : ℍ}
    (hp : p ∈ geodesicSegment x y) (hpx : p ≠ x) (hpy : p ≠ y) :
    geodesicBetween p y = geodesicBetween p x * pslS := by
  have h1 : geodesicBetween p y = geodesicBetween y p * ↑(dilation (dist y p)) * pslS :=
    geodesicBetween_swap hpy.symm
  rw [geodesicBetween_right_eq_of_mem_segment hp hpy] at h1
  have hpx_eq : geodesicBetween p x = geodesicBetween x y * ↑(dilation (dist x p)) * pslS := by
    rw [geodesicBetween_swap hpx.symm, geodesicBetween_left_eq_of_mem_segment hp hpx]
  calc geodesicBetween p y
      = geodesicBetween y x * ↑(dilation (dist y p)) * pslS := h1
    _ = (geodesicBetween x y * ↑(dilation (dist x y)) * pslS) * ↑(dilation (dist y p)) * pslS := by
          have hxy : x ≠ y := fun h0 ↦ hpx (by
            rw [mem_geodesicSegment_iff] at hp
            obtain ⟨t, ht, rfl⟩ := hp
            have hd0 : dist x y = 0 := by simp [h0]
            have ht0 : t = 0 := le_antisymm (hd0 ▸ ht.2) ht.1
            rw [ht0, geodesicLine_geodesicBetween_zero])
          rw [geodesicBetween_swap hxy]
    _ = geodesicBetween x y * ↑(dilation (dist x y)) *
          (pslS * ↑(dilation (dist y p)) * pslS) := by
          simp only [mul_assoc]
    _ = geodesicBetween x y * ↑(dilation (dist x y)) * ↑(dilation (-dist y p)) := by
          rw [pslS_mul_dilation_mul_pslS]
    _ = geodesicBetween x y * ↑(dilation (dist x y - dist y p)) := by
          rw [mul_assoc, ← QuotientGroup.mk_mul, ← dilation_add, sub_eq_add_neg]
    _ = geodesicBetween x y * ↑(dilation (dist x p)) := by
          rw [mem_geodesicSegment_iff] at hp
          obtain ⟨t, ht, rfl⟩ := hp
          have hdxp : dist x (geodesicLine (geodesicBetween x y) t) = t := by
            conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero x y]
            rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg ht.1]
          have hdyp : dist y (geodesicLine (geodesicBetween x y) t) = dist x y - t := by
            conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_dist x y]
            rw [dist_geodesicLine, abs_of_nonneg (sub_nonneg.2 ht.2)]
          rw [hdxp, hdyp, sub_sub_cancel]
    _ = geodesicBetween x y * ↑(dilation (dist x p)) * (pslS * pslS) := by
          rw [TauCeti.pslS_mul_self, mul_one]
    _ = geodesicBetween p x * pslS := by
          rw [hpx_eq]
          simp only [mul_assoc]

/-- Vertical angles formed by two intersecting geodesic segments are equal. -/
private lemma interiorAngle_vertical_eq {x₁ y₁ x₂ y₂ p : ℍ}
    (hp₁ : p ∈ geodesicSegment x₁ y₁) (hpx₁ : p ≠ x₁) (hpy₁ : p ≠ y₁)
    (hp₂ : p ∈ geodesicSegment x₂ y₂) (hpx₂ : p ≠ x₂) (hpy₂ : p ≠ y₂) :
    UpperHalfPlane.interiorAngle p y₁ x₂ = UpperHalfPlane.interiorAngle p x₁ y₂ := by
  rw [UpperHalfPlane.interiorAngle_def, UpperHalfPlane.interiorAngle_def,
    geodesicBetween_interior_swap hp₁ hpx₁ hpy₁,
    geodesicBetween_interior_swap hp₂ hpx₂ hpy₂,
    geodesicAngle_mul_pslS_left,
    geodesicAngle_comm (geodesicBetween p x₁) (geodesicBetween p x₂ * pslS),
    geodesicAngle_mul_pslS_left, geodesicAngle_comm]

/-- The right triangle `[oppProj P h i, diagInter P h i, P.vertex (oppSideIdx n i + 1)]` has a
right angle at `oppProj P h i`, angle `φ_i = butterflyAnglePhi P h i` at `diagInter P h i`, and
angle `α_i = butterflyAngleAlpha P h i` at `P.vertex (oppSideIdx n i + 1)`. -/
private lemma butterfly_rightTriangle_data {n : ℕ} [NeZero n] (P : CompactConvexPolygon n)
    {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    oppProj P h i ≠ diagInter P h i ∧
    oppProj P h i ≠ P.vertex (oppSideIdx n i + 1) ∧
    diagInter P h i ≠ P.vertex (oppSideIdx n i + 1) ∧
    UpperHalfPlane.interiorAngle (oppProj P h i) (diagInter P h i)
      (P.vertex (oppSideIdx n i + 1)) = Real.pi / 2 ∧
    UpperHalfPlane.interiorAngle (diagInter P h i) (oppProj P h i)
      (P.vertex (oppSideIdx n i + 1)) = butterflyAnglePhi P h i ∧
    UpperHalfPlane.interiorAngle (P.vertex (oppSideIdx n i + 1)) (oppProj P h i)
      (diagInter P h i) = butterflyAngleAlpha P h i := by
  have hne := diagInter_ne_endpoints P h i
  refine ⟨hne.2.1.symm, oppProj_ne_right P h i, hne.2.2.1, ?_, ?_, ?_⟩
  · rw [UpperHalfPlane.interiorAngle_def,
      geodesicBetween_right_eq_of_mem_segment (diagInter_mem_leftSeg P h i) hne.2.1,
      ← UpperHalfPlane.interiorAngle_def]
    exact interiorAngle_oppProj_right P h i
  · rw [butterflyAnglePhi_def]
    exact interiorAngle_vertical_eq (diagInter_mem_leftSeg P h i) hne.1 hne.2.1
      (diagInter_mem_rightSeg P h i) hne.2.2.1 hne.2.2.2
  · rw [butterflyAngleAlpha_def]

/-- The butterfly angle `φ_i` satisfies `0 < φ_i < π / 2`. -/
theorem butterflyAnglePhi_mem_Ioo {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    0 < butterflyAnglePhi P h i ∧ butterflyAnglePhi P h i < Real.pi / 2 := by
  obtain ⟨h1, h2, h3, h90, hphi, _⟩ := butterfly_rightTriangle_data P h i
  rw [← hphi]
  exact (rightTriangle_trig h1 h2 h3 h90).1

/-- The butterfly angle `α_i` satisfies `0 < α_i < π / 2`. -/
theorem butterflyAngleAlpha_mem_Ioo {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    0 < butterflyAngleAlpha P h i ∧ butterflyAngleAlpha P h i < Real.pi / 2 := by
  obtain ⟨h1, h2, h3, h90, _, halpha⟩ := butterfly_rightTriangle_data P h i
  rw [← halpha]
  have h90' : UpperHalfPlane.interiorAngle (oppProj P h i) (P.vertex (oppSideIdx n i + 1))
      (diagInter P h i) = Real.pi / 2 := by
    rw [UpperHalfPlane.interiorAngle_comm]
    exact h90
  exact (rightTriangle_trig h2 h1 h3.symm h90').1

/-- Right-triangle hyperbolic cosine relation for `φ_i`:
`cos φ_i = tanh d(p_i, t_i) / tanh d(p_i, v_{i + (n+1)/2})`. -/
theorem cos_butterflyAnglePhi_eq {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    Real.cos (butterflyAnglePhi P h i) =
      Real.tanh (dist (diagInter P h i) (oppProj P h i)) /
        Real.tanh (dist (diagInter P h i) (P.vertex (oppSideIdx n i + 1))) := by
  obtain ⟨h1, h2, h3, h90, hphi, _⟩ := butterfly_rightTriangle_data P h i
  rw [← hphi, (rightTriangle_trig h1 h2 h3 h90).2.1, dist_comm (oppProj P h i) (diagInter P h i)]

/-- Right-triangle hyperbolic sine relation for `α_i`:
`sin α_i = sinh d(p_i, t_i) / sinh d(p_i, v_{i + (n+1)/2})`. -/
theorem sin_butterflyAngleAlpha_eq {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) (i : Fin n) :
    Real.sin (butterflyAngleAlpha P h i) =
      Real.sinh (dist (diagInter P h i) (oppProj P h i)) /
        Real.sinh (dist (diagInter P h i) (P.vertex (oppSideIdx n i + 1))) := by
  obtain ⟨h1, h2, h3, h90, _, halpha⟩ := butterfly_rightTriangle_data P h i
  rw [← halpha]
  have h90' : UpperHalfPlane.interiorAngle (oppProj P h i) (P.vertex (oppSideIdx n i + 1))
      (diagInter P h i) = Real.pi / 2 := by
    rw [UpperHalfPlane.interiorAngle_comm]
    exact h90
  rw [(rightTriangle_trig h2 h1 h3.symm h90').2.2, dist_comm (oppProj P h i) (diagInter P h i),
    dist_comm (P.vertex (oppSideIdx n i + 1)) (diagInter P h i)]

/-! ### Theorem 4.1: Area Formula for Ordinary Reduced Hyperbolic Polygons -/

/-- The butterfly angle `α_i` equals `F_w(φ_i) = areaAngleFn w (butterflyAnglePhi P h i)`
(`main.tex`, Theorem 4.1, line 280). -/
theorem butterflyAngleAlpha_eq_areaAngleFn {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) (i : Fin n) :
    butterflyAngleAlpha P h i = areaAngleFn w (butterflyAnglePhi P h i) := by
  set b := dist (diagInter P h i) (oppProj P h i)
  set c := dist (diagInter P h i) (P.vertex (oppSideIdx n i + 1))
  have hne := diagInter_ne_endpoints P h i
  have hb_pos : 0 < b := dist_pos.2 hne.2.1
  have hc_pos : 0 < c := dist_pos.2 hne.2.2.1
  have hc_eq : c = w - b := by
    have hsum := dist_oppVertex_diagInter_add_diagInter_oppProj_next P h i
    rw [dist_diagInter_oppProj_eq P h i,
      dist_comm (P.vertex (oppSideIdx n i + 1)) (diagInter P h i)] at hsum
    change c + b = w at hsum
    linarith
  have hbw : b < w := by linarith
  have hcos : Real.cos (butterflyAnglePhi P h i) = Real.tanh b / Real.tanh (w - b) := by
    rw [cos_butterflyAnglePhi_eq P h i, ← hc_eq]
  have htb_eq : Real.tanh b = funcG w (butterflyAnglePhi P h i) :=
    funcG_eq_tanh_of_cos_eq h.pos_width hb_pos hbw hcos
  have hb_artanh : b = Real.artanh (funcG w (butterflyAnglePhi P h i)) := by
    rw [← htb_eq, Real.artanh_tanh]
  have hc_artanh : c = w - Real.artanh (funcG w (butterflyAnglePhi P h i)) := by
    rw [hc_eq, hb_artanh]
  have hsin_eq : Real.sin (butterflyAngleAlpha P h i) =
      Real.sinh (Real.artanh (funcG w (butterflyAnglePhi P h i))) /
        Real.sinh (w - Real.artanh (funcG w (butterflyAnglePhi P h i))) := by
    rw [sin_butterflyAngleAlpha_eq P h i,
      show dist (diagInter P h i) (oppProj P h i) = b from rfl,
      show dist (diagInter P h i) (P.vertex (oppSideIdx n i + 1)) = c from rfl,
      hb_artanh, hc_artanh]
  have halpha_mem := butterflyAngleAlpha_mem_Ioo P h i
  have hphi_mem := butterflyAnglePhi_mem_Ioo P h i
  have hcos_pos : 0 < Real.cos (butterflyAnglePhi P h i) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hphi_mem.2⟩
  rw [areaAngleFn_def, funcF_funcG_eq_arcsin_ratio h.pos_width hcos_pos, ← hsin_eq,
    Real.arcsin_sin (by linarith [Real.pi_pos]) halpha_mem.2.le]

/-- **Theorem 4.1**: for an ordinary reduced hyperbolic `n`-gon `P` of
thickness `w`, its hyperbolic area is
`area(P) = (n - 2) π - 2 ∑_{i=1}^n F_w(φ_i)`. -/
theorem area_eq_sub_two_mul_sum {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (h : P.IsOrdinaryReduced w) :
    (MeasureTheory.volume P.carrier).toReal =
      (n - 2 : ℝ) * Real.pi - 2 * ∑ i : Fin n, areaAngleFn w (butterflyAnglePhi P h i) := by
  have hnonneg : 0 ≤ (n - 2 : ℝ) * Real.pi - ∑ j : Fin n, P.interiorAngle j :=
    sub_nonneg.2 P.sum_interiorAngle_le
  rw [P.volume_carrier, ENNReal.toReal_ofReal hnonneg, sum_interiorAngle_eq_two_mul_sum_alpha P h]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ butterflyAngleAlpha_eq_areaAngleFn P h i

/-- Since `P.carrier = ⋃ i, B_i` has area `(n - 2)π - 2 ∑ α_i`, subadditivity yields
`∑_{i=1}^n φ_i ≤ π` (`main.tex`, lines 242–245). -/
theorem sum_butterflyAnglePhi_le_pi {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : P.IsOrdinaryReduced w) :
    ∑ i : Fin n, butterflyAnglePhi P h i ≤ Real.pi := by
  have hsub : MeasureTheory.volume P.carrier ≤
      ∑ i : Fin n, MeasureTheory.volume (butterfly P h i) := by
    rw [carrier_eq_iUnion_butterfly P h]
    exact MeasureTheory.measure_iUnion_fintype_le
      (μ := MeasureTheory.volume) (fun i ↦ butterfly P h i)
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      MeasureTheory.volume (butterfly P h i) ≠ ⊤ := fun i _ ↦
    ((MeasureTheory.measure_mono (butterfly_subset_carrier P h i)).trans_lt
      P.isCompact_carrier.measure_lt_top).ne
  have hreal_le : (MeasureTheory.volume P.carrier).toReal ≤
      ∑ i : Fin n, (MeasureTheory.volume (butterfly P h i)).toReal := by
    rw [← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hsub
  have harea : (MeasureTheory.volume P.carrier).toReal =
      (n - 2 : ℝ) * Real.pi - 2 * ∑ i : Fin n, butterflyAngleAlpha P h i := by
    have hnonneg : 0 ≤ (n - 2 : ℝ) * Real.pi - ∑ j : Fin n, P.interiorAngle j :=
      sub_nonneg.2 P.sum_interiorAngle_le
    rw [P.volume_carrier, ENNReal.toReal_ofReal hnonneg, sum_interiorAngle_eq_two_mul_sum_alpha P h]
  simp_rw [volume_butterfly P h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hreal_le
  linarith

end Papers.arxiv_2403_11360
