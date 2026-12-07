/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Sagmeister, "On the area of ordinary
   hyperbolic reduced polygons", arXiv:2403.11360 (v2), https://arxiv.org/abs/2403.11360v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import PaperLib.Geometry.Hyperbolic.LambertTrigonometry

/-!
# Hyperbolic Triangle Trigonometry on the Upper Half-Plane

Proves the hyperbolic right-triangle laws, the hyperbolic law of sines, and Napier's half-angle
analogy on the upper half-plane `ℍ`, used in Lemma 3.3 of Ádám Sagmeister, *On the area of
ordinary hyperbolic reduced polygons* (`arXiv:2403.11360v2`, lines 199–215).

## Main declarations

* `Papers.arxiv_2403_11360.rightTriangle_cosh_hypotenuse`: hyperbolic Pythagorean theorem
  `cosh (dist B C) = cosh (dist A B) * cosh (dist A C)` for a right angle at `A`.
* `Papers.arxiv_2403_11360.rightTriangle_cos_angle`: hyperbolic right-triangle cosine law
  `cos (interiorAngle B A C) = tanh (dist A B) / tanh (dist B C)`.
* `Papers.arxiv_2403_11360.rightTriangle_sin_angle`: hyperbolic right-triangle sine law
  `sin (interiorAngle B A C) = sinh (dist A C) / sinh (dist B C)`.
* `Papers.arxiv_2403_11360.hyperbolic_law_of_sines`: hyperbolic law of sines
  `sin (interiorAngle A B C) / sinh (dist B C) = sin (interiorAngle B C A) / sinh (dist C A)`.
* `Papers.arxiv_2403_11360.napier_analogy_cot_half`: Napier's analogy
  `cot (γ / 2) = tan ((α + β) / 2) * cosh ((a + b) / 2) / cosh ((a - b) / 2)`.

## Source correspondence

* `main.tex` (v1), Section 3, Lemma 3.3 (`\label{lemma:congruence}`,
  lines 199–215).

## Formalization Notes

None.
-/

public section

noncomputable section

open UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped Real

namespace Papers.arxiv_2403_11360

private lemma rightTriangle_hyp_pos {A B C : ℍ} (hAB : A ≠ B) (hAC : A ≠ C)
    (h90 : UpperHalfPlane.interiorAngle A B C = Real.pi / 2) : 0 < dist B C := by
  have hpyth := (TauCeti.UpperHalfPlane.interiorAngle_eq_pi_div_two_iff_cosh_eq hAB hAC).1 h90
  rw [dist_pos]; intro hBC
  have hc1 : 1 < Real.cosh (dist A B) := Real.one_lt_cosh.2 (dist_pos.2 hAB).ne'
  have hb1 : 1 < Real.cosh (dist A C) := Real.one_lt_cosh.2 (dist_pos.2 hAC).ne'
  rw [hBC, dist_self, Real.cosh_zero] at hpyth
  nlinarith

/-- **Hyperbolic Pythagorean theorem**: in a right triangle `△ A B C` on `ℍ` with right angle at
`A`, `cosh (dist B C) = cosh (dist A B) * cosh (dist A C)`. -/
theorem rightTriangle_cosh_hypotenuse {A B C : ℍ} (hAB : A ≠ B) (hAC : A ≠ C)
    (h90 : UpperHalfPlane.interiorAngle A B C = Real.pi / 2) :
    Real.cosh (dist B C) = Real.cosh (dist A B) * Real.cosh (dist A C) :=
  (TauCeti.UpperHalfPlane.interiorAngle_eq_pi_div_two_iff_cosh_eq hAB hAC).1 h90

/-- **Hyperbolic right-triangle cosine rule**: in a right triangle `△ A B C` on `ℍ` with right
angle at `A`, `cos (interiorAngle B A C) = tanh (dist A B) / tanh (dist B C)`. -/
theorem rightTriangle_cos_angle {A B C : ℍ} (hAB : A ≠ B) (hAC : A ≠ C)
    (h90 : UpperHalfPlane.interiorAngle A B C = Real.pi / 2) :
    Real.cos (UpperHalfPlane.interiorAngle B A C) =
      Real.tanh (dist A B) / Real.tanh (dist B C) := by
  have hpyth := rightTriangle_cosh_hypotenuse hAB hAC h90
  have ha_pos := rightTriangle_hyp_pos hAB hAC h90
  have hlaw := cosh_dist_eq_cosh_mul_cosh_sub hAB.symm (dist_pos.1 ha_pos)
  rw [dist_comm B A] at hlaw
  have hsc_ne : Real.sinh (dist A B) ≠ 0 := (Real.sinh_pos_iff.2 (dist_pos.2 hAB)).ne'
  have hsa_ne : Real.sinh (dist B C) ≠ 0 := (Real.sinh_pos_iff.2 ha_pos).ne'
  have hcc_ne : Real.cosh (dist A B) ≠ 0 := (Real.cosh_pos _).ne'
  have hca_ne : Real.cosh (dist B C) ≠ 0 := (Real.cosh_pos _).ne'
  have hmul : Real.sinh (dist A B) * Real.sinh (dist B C) *
      Real.cos (UpperHalfPlane.interiorAngle B A C) * Real.cosh (dist A B) =
      Real.cosh (dist B C) * Real.sinh (dist A B) ^ 2 := by
    have h1 : Real.sinh (dist A B) * Real.sinh (dist B C) *
        Real.cos (UpperHalfPlane.interiorAngle B A C) =
        Real.cosh (dist A B) * Real.cosh (dist B C) - Real.cosh (dist A C) := by linarith
    have hsq : Real.cosh (dist A B) ^ 2 - 1 = Real.sinh (dist A B) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (dist A B)]
    calc Real.sinh (dist A B) * Real.sinh (dist B C) *
          Real.cos (UpperHalfPlane.interiorAngle B A C) * Real.cosh (dist A B)
        = Real.cosh (dist A B) ^ 2 * Real.cosh (dist B C) -
            Real.cosh (dist A B) * Real.cosh (dist A C) := by
          linear_combination Real.cosh (dist A B) * h1
      _ = Real.cosh (dist B C) * Real.sinh (dist A B) ^ 2 := by
          rw [hpyth, ← hsq]
          ring
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp
  apply mul_left_cancel₀ hsc_ne
  linear_combination hmul

/-- **Hyperbolic right-triangle sine rule**: in a right triangle `△ A B C` on `ℍ` with right angle
at `A`, `sin (interiorAngle B A C) = sinh (dist A C) / sinh (dist B C)`. -/
theorem rightTriangle_sin_angle {A B C : ℍ} (hAB : A ≠ B) (hAC : A ≠ C)
    (h90 : UpperHalfPlane.interiorAngle A B C = Real.pi / 2) :
    Real.sin (UpperHalfPlane.interiorAngle B A C) =
      Real.sinh (dist A C) / Real.sinh (dist B C) := by
  have hpyth := rightTriangle_cosh_hypotenuse hAB hAC h90
  have hcos := rightTriangle_cos_angle hAB hAC h90
  have ha_pos := rightTriangle_hyp_pos hAB hAC h90
  have hsin_nonneg : 0 ≤ Real.sin (UpperHalfPlane.interiorAngle B A C) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (UpperHalfPlane.interiorAngle_nonneg B A C) (UpperHalfPlane.interiorAngle_le_pi B A C)
  have hrhs_nonneg : 0 ≤ Real.sinh (dist A C) / Real.sinh (dist B C) :=
    div_nonneg (Real.sinh_pos_iff.2 (dist_pos.2 hAC)).le (Real.sinh_pos_iff.2 ha_pos).le
  refine (sq_eq_sq₀ hsin_nonneg hrhs_nonneg).1 ?_
  have hsin_sq : Real.sin (UpperHalfPlane.interiorAngle B A C) ^ 2 =
      1 - Real.cos (UpperHalfPlane.interiorAngle B A C) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (UpperHalfPlane.interiorAngle B A C)]
  have hcc_ne : Real.cosh (dist A B) ≠ 0 := (Real.cosh_pos _).ne'
  have hsa_ne : Real.sinh (dist B C) ≠ 0 := (Real.sinh_pos_iff.2 ha_pos).ne'
  have hca_ne : Real.cosh (dist B C) ≠ 0 := (Real.cosh_pos _).ne'
  rw [hsin_sq, hcos, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp
  have hid_c : Real.sinh (dist A B) ^ 2 = Real.cosh (dist A B) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (dist A B)]
  have hid_b : Real.sinh (dist A C) ^ 2 = Real.cosh (dist A C) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (dist A C)]
  have hid_a : Real.sinh (dist B C) ^ 2 = Real.cosh (dist B C) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (dist B C)]
  rw [hid_a, hid_c, hid_b, hpyth]
  ring

private lemma sin_div_sinh_sq_eq {A B C : ℍ} (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A) :
    (Real.sin (UpperHalfPlane.interiorAngle A B C) / Real.sinh (dist B C)) ^ 2 =
      (1 + 2 * Real.cosh (dist B C) * Real.cosh (dist C A) * Real.cosh (dist A B) -
        Real.cosh (dist B C) ^ 2 - Real.cosh (dist C A) ^ 2 - Real.cosh (dist A B) ^ 2) /
        (Real.sinh (dist B C) * Real.sinh (dist C A) * Real.sinh (dist A B)) ^ 2 := by
  have hlaw := cosh_dist_eq_cosh_mul_cosh_sub hAB hCA.symm
  rw [dist_comm A C] at hlaw
  have hsa : Real.sinh (dist B C) ≠ 0 := (Real.sinh_pos_iff.2 (dist_pos.2 hBC)).ne'
  have hsb : Real.sinh (dist C A) ≠ 0 := (Real.sinh_pos_iff.2 (dist_pos.2 hCA)).ne'
  have hsc : Real.sinh (dist A B) ≠ 0 := (Real.sinh_pos_iff.2 (dist_pos.2 hAB)).ne'
  have hsin_sq : Real.sin (UpperHalfPlane.interiorAngle A B C) ^ 2 =
      1 - Real.cos (UpperHalfPlane.interiorAngle A B C) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (UpperHalfPlane.interiorAngle A B C)]
  have hid_b : Real.sinh (dist C A) ^ 2 = Real.cosh (dist C A) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (dist C A)]
  have hid_c : Real.sinh (dist A B) ^ 2 = Real.cosh (dist A B) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (dist A B)]
  have hcos_mul : Real.sinh (dist A B) * Real.sinh (dist C A) *
      Real.cos (UpperHalfPlane.interiorAngle A B C) =
      Real.cosh (dist A B) * Real.cosh (dist C A) - Real.cosh (dist B C) := by linarith
  rw [div_pow, hsin_sq, div_eq_div_iff (pow_ne_zero 2 hsa)
    (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hsa hsb) hsc))]
  calc (1 - Real.cos (UpperHalfPlane.interiorAngle A B C) ^ 2) *
        (Real.sinh (dist B C) * Real.sinh (dist C A) * Real.sinh (dist A B)) ^ 2
      = ((Real.sinh (dist A B) * Real.sinh (dist C A)) ^ 2 -
          (Real.sinh (dist A B) * Real.sinh (dist C A) *
            Real.cos (UpperHalfPlane.interiorAngle A B C)) ^ 2) * Real.sinh (dist B C) ^ 2 := by
        ring
    _ = ((Real.cosh (dist A B) ^ 2 - 1) * (Real.cosh (dist C A) ^ 2 - 1) -
          (Real.cosh (dist A B) * Real.cosh (dist C A) - Real.cosh (dist B C)) ^ 2) *
          Real.sinh (dist B C) ^ 2 := by rw [mul_pow, hid_c, hid_b, hcos_mul]
    _ = (1 + 2 * Real.cosh (dist B C) * Real.cosh (dist C A) * Real.cosh (dist A B) -
          Real.cosh (dist B C) ^ 2 - Real.cosh (dist C A) ^ 2 - Real.cosh (dist A B) ^ 2) *
          Real.sinh (dist B C) ^ 2 := by ring

/-- **Hyperbolic law of sines** on `ℍ`: for any three distinct points `A, B, C : ℍ`,
`sin (interiorAngle A B C) / sinh (dist B C) = sin (interiorAngle B C A) / sinh (dist C A)`. -/
theorem hyperbolic_law_of_sines {A B C : ℍ} (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A) :
    Real.sin (UpperHalfPlane.interiorAngle A B C) / Real.sinh (dist B C) =
      Real.sin (UpperHalfPlane.interiorAngle B C A) / Real.sinh (dist C A) := by
  have h1 : 0 ≤ Real.sin (UpperHalfPlane.interiorAngle A B C) / Real.sinh (dist B C) :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (UpperHalfPlane.interiorAngle_nonneg A B C) (UpperHalfPlane.interiorAngle_le_pi A B C))
      (Real.sinh_pos_iff.2 (dist_pos.2 hBC)).le
  have h2 : 0 ≤ Real.sin (UpperHalfPlane.interiorAngle B C A) / Real.sinh (dist C A) :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (UpperHalfPlane.interiorAngle_nonneg B C A) (UpperHalfPlane.interiorAngle_le_pi B C A))
      (Real.sinh_pos_iff.2 (dist_pos.2 hCA)).le
  refine (sq_eq_sq₀ h1 h2).1 ?_
  rw [sin_div_sinh_sq_eq hAB hBC hCA, sin_div_sinh_sq_eq hBC hCA hAB]; ring

/-- **Napier's analogy** (`main.tex`, line 213): for any non-collinear hyperbolic triangle
`△ A B C` with side lengths `a = dist B C`, `b = dist C A`, `c = dist A B` and opposite angles
`α = interiorAngle A B C`, `β = interiorAngle B C A`, `γ = interiorAngle C A B`,
`cot (γ / 2) = tan ((α + β) / 2) * cosh ((a + b) / 2) / cosh ((a - b) / 2)`. -/
theorem napier_analogy_cot_half {A B C : ℍ} (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A)
    (hC : C ∉ Set.range (geodesicLine (geodesicBetween A B))) :
    Real.cot (UpperHalfPlane.interiorAngle C A B / 2) =
      Real.tan ((UpperHalfPlane.interiorAngle A B C + UpperHalfPlane.interiorAngle B C A) / 2) *
        (Real.cosh ((dist B C + dist C A) / 2) / Real.cosh ((dist B C - dist C A) / 2)) := by
  set a := dist B C; set b := dist C A; set c := dist A B
  set α := UpperHalfPlane.interiorAngle A B C
  set β := UpperHalfPlane.interiorAngle B C A
  set γ := UpperHalfPlane.interiorAngle C A B
  have hA_not : A ∉ Set.range (geodesicLine (geodesicBetween B C)) := fun hA ↦
    hC (range_geodesicLine_eq_of_mem hAB (mem_range_geodesicLine_geodesicBetween_left A B)
      (mem_range_geodesicLine_geodesicBetween_right A B) hA
      (mem_range_geodesicLine_geodesicBetween_left B C) ▸
      mem_range_geodesicLine_geodesicBetween_right B C)
  have hB_not : B ∉ Set.range (geodesicLine (geodesicBetween C A)) := fun hB ↦
    hC (range_geodesicLine_eq_of_mem hAB (mem_range_geodesicLine_geodesicBetween_left A B)
      (mem_range_geodesicLine_geodesicBetween_right A B)
      (mem_range_geodesicLine_geodesicBetween_right C A) hB ▸
      mem_range_geodesicLine_geodesicBetween_left C A)
  have hα_pos : 0 < α := TauCeti.UpperHalfPlane.interiorAngle_pos hC
  have hβ_pos : 0 < β := TauCeti.UpperHalfPlane.interiorAngle_pos hA_not
  have hγ_pos : 0 < γ := TauCeti.UpperHalfPlane.interiorAngle_pos hB_not
  have hsum_le : α + β + γ ≤ Real.pi := TauCeti.UpperHalfPlane.interiorAngle_add_add_le_pi hAB hC
  have hsin_γ : 0 < Real.sin (γ / 2) := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_αβ : 0 < Real.cos ((α + β) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_mul_div_comm,
    div_eq_div_iff hsin_γ.ne' (mul_pos hcos_αβ (Real.cosh_pos _)).ne']
  have hch_add : Real.cosh ((a + b) / 2) =
      Real.cosh (a / 2) * Real.cosh (b / 2) + Real.sinh (a / 2) * Real.sinh (b / 2) := by
    rw [add_div, Real.cosh_add]
  have hch_sub : Real.cosh ((a - b) / 2) =
      Real.cosh (a / 2) * Real.cosh (b / 2) - Real.sinh (a / 2) * Real.sinh (b / 2) := by
    rw [sub_div, Real.cosh_sub]
  have hcos_sum : Real.cos ((α + β + γ) / 2) =
      Real.cos ((α + β) / 2) * Real.cos (γ / 2) - Real.sin ((α + β) / 2) * Real.sin (γ / 2) := by
    rw [add_div, Real.cos_add]
  have hcos_diff : Real.cos ((α + β - γ) / 2) =
      Real.cos ((α + β) / 2) * Real.cos (γ / 2) + Real.sin ((α + β) / 2) * Real.sin (γ / 2) := by
    rw [sub_div, Real.cos_sub]
  suffices hhalf :
      Real.cos ((α + β + γ) / 2) * Real.cosh (a / 2) * Real.cosh (b / 2) =
        Real.cos ((α + β - γ) / 2) * Real.sinh (a / 2) * Real.sinh (b / 2) by
    rw [hch_add, hch_sub]
    rw [hcos_sum, hcos_diff] at hhalf
    linear_combination hhalf
  refine (sq_eq_sq₀
    (mul_nonneg (mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)
      (Real.cosh_pos _).le) (Real.cosh_pos _).le)
    (mul_nonneg (mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)
      (Real.sinh_pos_iff.2 (half_pos (dist_pos.2 hBC))).le)
      (Real.sinh_pos_iff.2 (half_pos (dist_pos.2 hCA))).le)).1 ?_
  have hcos_sq_sum : Real.cos ((α + β + γ) / 2) ^ 2 = (1 + Real.cos (α + β + γ)) / 2 := by
    have h2 := Real.cos_two_mul ((α + β + γ) / 2); rw [two_mul, add_halves] at h2; linarith
  have hcos_sq_diff : Real.cos ((α + β - γ) / 2) ^ 2 = (1 + Real.cos (α + β - γ)) / 2 := by
    have h2 := Real.cos_two_mul ((α + β - γ) / 2); rw [two_mul, add_halves] at h2; linarith
  have hch_sq_a : Real.cosh (a / 2) ^ 2 = (Real.cosh a + 1) / 2 := by
    have h2 := Real.cosh_two_mul (a / 2); rw [two_mul, add_halves] at h2
    linarith [Real.cosh_sq_sub_sinh_sq (a / 2)]
  have hch_sq_b : Real.cosh (b / 2) ^ 2 = (Real.cosh b + 1) / 2 := by
    have h2 := Real.cosh_two_mul (b / 2); rw [two_mul, add_halves] at h2
    linarith [Real.cosh_sq_sub_sinh_sq (b / 2)]
  have hsh_sq_a : Real.sinh (a / 2) ^ 2 = (Real.cosh a - 1) / 2 := by
    linarith [hch_sq_a, Real.cosh_sq_sub_sinh_sq (a / 2)]
  have hsh_sq_b : Real.sinh (b / 2) ^ 2 = (Real.cosh b - 1) / 2 := by
    linarith [hch_sq_b, Real.cosh_sq_sub_sinh_sq (b / 2)]
  rw [mul_pow, mul_pow, mul_pow, mul_pow,
    hcos_sq_sum, hcos_sq_diff, hch_sq_a, hch_sq_b, hsh_sq_a, hsh_sq_b]
  have hca_exp : Real.cos (α + β + γ) =
      Real.cos α * Real.cos β * Real.cos γ - (Real.sin α * Real.sin β) * Real.cos γ -
        (Real.sin α * Real.sin γ) * Real.cos β - (Real.sin β * Real.sin γ) * Real.cos α := by
    rw [Real.cos_add, Real.cos_add, Real.sin_add]; ring
  have hcd_exp : Real.cos (α + β - γ) =
      Real.cos α * Real.cos β * Real.cos γ - (Real.sin α * Real.sin β) * Real.cos γ +
        (Real.sin α * Real.sin γ) * Real.cos β + (Real.sin β * Real.sin γ) * Real.cos α := by
    rw [Real.cos_sub, Real.cos_add, Real.sin_add]; ring
  rw [hca_exp, hcd_exp]
  have hlaw_α : Real.sinh b * Real.sinh c * Real.cos α =
      Real.cosh b * Real.cosh c - Real.cosh a := by
    have h := cosh_dist_eq_cosh_mul_cosh_sub hAB hCA.symm; rw [dist_comm A C] at h; linarith
  have hlaw_β : Real.sinh c * Real.sinh a * Real.cos β =
      Real.cosh c * Real.cosh a - Real.cosh b := by
    have h := cosh_dist_eq_cosh_mul_cosh_sub hBC hAB.symm; rw [dist_comm B A] at h; linarith
  have hlaw_γ : Real.sinh a * Real.sinh b * Real.cos γ =
      Real.cosh a * Real.cosh b - Real.cosh c := by
    have h := cosh_dist_eq_cosh_mul_cosh_sub hCA hBC.symm; rw [dist_comm C B] at h; linarith
  have hs_ab := hyperbolic_law_of_sines hAB hBC hCA
  have hs_ac := hs_ab.trans (hyperbolic_law_of_sines hBC hCA hAB)
  have hsa_ne : Real.sinh a ≠ 0 := (Real.sinh_pos_iff.2 (dist_pos.2 hBC)).ne'
  have hsb_ne : Real.sinh b ≠ 0 := (Real.sinh_pos_iff.2 (dist_pos.2 hCA)).ne'
  have hsc_ne : Real.sinh c ≠ 0 := (Real.sinh_pos_iff.2 (dist_pos.2 hAB)).ne'
  have hsin_ab : Real.sin α * Real.sin β =
      (Real.sin α / Real.sinh a) ^ 2 * (Real.sinh a * Real.sinh b) := by
    have h1 := (div_eq_div_iff hsa_ne hsb_ne).1 hs_ab
    field_simp; linear_combination -Real.sin α * h1
  have hsin_ac : Real.sin α * Real.sin γ =
      (Real.sin α / Real.sinh a) ^ 2 * (Real.sinh a * Real.sinh c) := by
    have h1 := (div_eq_div_iff hsa_ne hsc_ne).1 hs_ac
    field_simp; linear_combination -Real.sin α * h1
  have hsin_bc : Real.sin β * Real.sin γ =
      (Real.sin α / Real.sinh a) ^ 2 * (Real.sinh b * Real.sinh c) := by
    have h1 := ((div_eq_div_iff hsa_ne hsb_ne).1 hs_ab).symm
    have h2 := ((div_eq_div_iff hsa_ne hsc_ne).1 hs_ac).symm
    field_simp; linear_combination Real.sin γ * Real.sinh a * h1 + Real.sin α * Real.sinh b * h2
  have hcos_α : Real.cos α =
      (Real.cosh b * Real.cosh c - Real.cosh a) / (Real.sinh b * Real.sinh c) :=
    eq_div_of_mul_eq (mul_ne_zero hsb_ne hsc_ne) (by linarith [hlaw_α])
  have hcos_β : Real.cos β =
      (Real.cosh c * Real.cosh a - Real.cosh b) / (Real.sinh c * Real.sinh a) :=
    eq_div_of_mul_eq (mul_ne_zero hsc_ne hsa_ne) (by linarith [hlaw_β])
  have hcos_γ : Real.cos γ =
      (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) :=
    eq_div_of_mul_eq (mul_ne_zero hsa_ne hsb_ne) (by linarith [hlaw_γ])
  rw [hsin_ab, hsin_ac, hsin_bc, sin_div_sinh_sq_eq hAB hBC hCA, hcos_α, hcos_β, hcos_γ]
  dsimp only [a, b, c] at hsa_ne hsb_ne hsc_ne ⊢
  set ca := Real.cosh (dist B C); set cb := Real.cosh (dist C A); set cc := Real.cosh (dist A B)
  set sa := Real.sinh (dist B C); set sb := Real.sinh (dist C A); set sc := Real.sinh (dist A B)
  have hid_a : sa ^ 2 = ca ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (dist B C)]
  have hid_b : sb ^ 2 = cb ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (dist C A)]
  have hid_c : sc ^ 2 = cc ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (dist A B)]
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0)
    (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hsa_ne hsb_ne) hsc_ne)))
  apply sub_eq_zero.1
  field_simp
  simp only [hid_a, hid_b, hid_c]
  ring

end Papers.arxiv_2403_11360
