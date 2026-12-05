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

public import Papers.arxiv_2403_11360.RegularPolygonCongruence
import PaperLib.Geometry.Hyperbolic.GeodesicReflection
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Congruence and Existence of Regular Odd Hyperbolic Polygons

Proves the rigidity and existence results for regular odd hyperbolic `n`-gons `\widetilde{R}`
used in Section 4 (Theorem 4.2, and Corollary 4.3) of Ádám Sagmeister,
*On the area of ordinary hyperbolic reduced polygons* (`arXiv:2403.11360v1`):
1. `congruent_of_butterflyAnglePhi_eq_pi_div`: any two ordinary reduced `n`-gons of thickness `w`
   whose butterfly angles all equal `π / n` are hyperbolically congruent (`∃ g : PSL(2, ℝ),
   P₂ = g • P₁`).
2. `exists_isRegularOddPolygon`: explicit construction of a regular odd `n`-gon of thickness `w`
   for every odd `n ≥ 3` and `w > 0`.

## Main declarations

* `Papers.arxiv_2403_11360.congruent_of_butterflyAnglePhi_eq_pi_div`
* `Papers.arxiv_2403_11360.exists_isRegularOddPolygon`

## Source correspondence

* `main.tex` (v1), Section 4, Theorem 4.2 (`\label{thm:extremum}`,
  lines 286–302 and 347–353) and Corollary 4.3 (lines 356–373).

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti (pslS pslS_mul_self)
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.CompactConvexPolygon
open scoped MatrixGroups Real Pointwise

namespace Papers.arxiv_2403_11360

/-! ### SAS Uniqueness and Side-Length Rigidity when `φ_i = π / n` -/

private def idxMod (n : ℕ) [NeZero n] (m : ℕ) : Fin n :=
  ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩

private lemma idxMod_zero (n : ℕ) [NeZero n] : idxMod n 0 = 0 :=
  Fin.ext (Nat.zero_mod n)

private lemma idxMod_succ (n : ℕ) [NeZero n] (m : ℕ) :
    idxMod n (m + 1) = idxMod n m + 1 := by
  ext; simp [idxMod, Fin.val_add, Nat.add_mod]

private lemma idxMod_val {n : ℕ} [NeZero n] (i : Fin n) : idxMod n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma eq_of_dist_I_eq_of_angle_eq_of_re_pos' {T₁ T₂ : ℍ} {d : ℝ} (hd : 0 < d)
    (hdist : dist UpperHalfPlane.I T₁ = dist UpperHalfPlane.I T₂)
    (hang : UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 d) T₁ =
      UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 d) T₂)
    (hre₁ : 0 < T₁.re) (hre₂ : 0 < T₂.re) : T₁ = T₂ := by
  have hT₁_ne : UpperHalfPlane.I ≠ T₁ := fun h ↦ by
    rw [← h, UpperHalfPlane.I_re] at hre₁; exact lt_irrefl 0 hre₁
  have hT₂_ne : UpperHalfPlane.I ≠ T₂ := fun h ↦ by
    rw [← h, UpperHalfPlane.I_re] at hre₂; exact lt_irrefl 0 hre₂
  obtain ⟨θ₁, hθ₁_le, hθ₁⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I
    (by rw [← geodesicLine_zero, geodesicLine_geodesicBetween_zero] :
      (geodesicBetween UpperHalfPlane.I T₁) • UpperHalfPlane.I = UpperHalfPlane.I)
  obtain ⟨θ₂, hθ₂_le, hθ₂⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I
    (by rw [← geodesicLine_zero, geodesicLine_geodesicBetween_zero] :
      (geodesicBetween UpperHalfPlane.I T₂) • UpperHalfPlane.I = UpperHalfPlane.I)
  have hgb1 := geodesicBetween_I_geodesicLine_one hd
  have hang₁ : UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 d) T₁ = 2 * |θ₁| := by
    rw [UpperHalfPlane.interiorAngle_def, hgb1, hθ₁, geodesicAngle_one_rotation hθ₁_le]
  have hang₂ : UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 d) T₂ = 2 * |θ₂| := by
    rw [UpperHalfPlane.interiorAngle_def, hgb1, hθ₂, geodesicAngle_one_rotation hθ₂_le]
  have habs_eq : |θ₁| = |θ₂| := by linarith
  have hre_neg : ∀ {T : ℍ} {θ : ℝ}, 0 < dist UpperHalfPlane.I T →
      geodesicBetween UpperHalfPlane.I T = ↑(rotation θ) → |θ| ≤ Real.pi / 2 → 0 ≤ θ →
      T.re ≤ 0 := by
    intro T θ hdT hθ hθ_le hθ0
    have hT_eq : T = rotation θ • UpperHalfPlane.mk ⟨0, Real.exp (dist UpperHalfPlane.I T)⟩
        (Real.exp_pos _) := by
      have hc := geodesicLine_geodesicBetween_dist UpperHalfPlane.I T
      rw [hθ, geodesicLine_def, UpperHalfPlane.pslMk_smul] at hc; exact hc.symm
    set y := Real.exp (dist UpperHalfPlane.I T)
    have hy1 : 1 < y := Real.one_lt_exp_iff.2 hdT
    have hy0 : 0 < y := Real.exp_pos _
    have hD : 0 < Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
      rcases eq_or_ne (Real.sin θ) 0 with hs | hs
      · have hc : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [hc, hs]; norm_num
      · nlinarith [sq_pos_of_ne_zero hs, sq_pos_of_pos hy0, sq_nonneg (Real.cos θ)]
    have hcoe : (T : ℂ) = ((Real.sin θ : ℂ) + Complex.I * y * Real.cos θ) /
        ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) := by
      rw [hT_eq, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Algebra.algebraMap_self_apply, Complex.ofReal_neg]
      rw [show (⟨0, y⟩ : ℂ) = Complex.I * y by simp [Complex.ext_iff]]; congr 1 <;> ring
    have hden : Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) =
        Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have hre_formula : T.re = Real.sin θ * Real.cos θ * (1 - y ^ 2) /
        (Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2) := by
      rw [← UpperHalfPlane.coe_re, hcoe, Complex.div_re, hden, ← add_div]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre_formula]
    have hlo : -(Real.pi / 2) ≤ θ := (abs_le.1 hθ_le).1
    have hhi : θ ≤ Real.pi / 2 := (abs_le.1 hθ_le).2
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0
      (by linarith [Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h1y : 1 - y ^ 2 ≤ 0 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsin_nn hcos_nn) h1y) hD.le
  have hθ₁_neg : θ₁ < 0 := by
    by_contra! h0; linarith [hre_neg (dist_pos.2 hT₁_ne) hθ₁ hθ₁_le h0]
  have hθ₂_neg : θ₂ < 0 := by
    by_contra! h0; linarith [hre_neg (dist_pos.2 hT₂_ne) hθ₂ hθ₂_le h0]
  rw [abs_of_neg hθ₁_neg, abs_of_neg hθ₂_neg] at habs_eq
  calc T₁ = geodesicLine (geodesicBetween UpperHalfPlane.I T₁) (dist UpperHalfPlane.I T₁) :=
        (geodesicLine_geodesicBetween_dist _ _).symm
    _ = geodesicLine (↑(rotation θ₂)) (dist UpperHalfPlane.I T₂) := by
        rw [hθ₁, show θ₁ = θ₂ by linarith, hdist]
    _ = T₂ := by rw [← hθ₂, geodesicLine_geodesicBetween_dist]

private lemma eq_of_dist_eq_of_interiorAngle_eq_of_mem_leftHalfPlane' {A B C₁ C₂ : ℍ}
    (hAB : A ≠ B) (hBC₁ : B ≠ C₁) (hBC₂ : B ≠ C₂)
    (hdist : dist B C₁ = dist B C₂)
    (hang : UpperHalfPlane.interiorAngle B A C₁ = UpperHalfPlane.interiorAngle B A C₂)
    (hL₁ : C₁ ∈ leftHalfPlane (geodesicBetween A B))
    (hL₂ : C₂ ∈ leftHalfPlane (geodesicBetween A B)) : C₁ = C₂ := by
  let g := (geodesicBetween B A)⁻¹
  have hgB : g • B = UpperHalfPlane.I := inv_geodesicBetween_smul_left B A
  have hgA : g • A = geodesicLine 1 (dist B A) := inv_geodesicBetween_smul_right B A
  have hR₁ : C₁ ∈ rightHalfPlane (geodesicBetween B A) := by
    rwa [← leftHalfPlane_geodesicBetween_swap hAB.symm]
  have hR₂ : C₂ ∈ rightHalfPlane (geodesicBetween B A) := by
    rwa [← leftHalfPlane_geodesicBetween_swap hAB.symm]
  have hre₁ : 0 < (g • C₁).re := (mem_rightHalfPlane_iff (geodesicBetween B A) C₁).1 hR₁
  have hre₂ : 0 < (g • C₂).re := (mem_rightHalfPlane_iff (geodesicBetween B A) C₂).1 hR₂
  have hdist' : dist UpperHalfPlane.I (g • C₁) = dist UpperHalfPlane.I (g • C₂) := by
    rw [← hgB, (isometry_smul ℍ g).dist_eq, (isometry_smul ℍ g).dist_eq, hdist]
  have hang' : UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 (dist B A))
      (g • C₁) =
      UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 (dist B A)) (g • C₂) := by
    rw [← hgB, ← hgA, TauCeti.UpperHalfPlane.interiorAngle_smul g hAB.symm hBC₁,
      TauCeti.UpperHalfPlane.interiorAngle_smul g hAB.symm hBC₂, hang]
  exact MulAction.injective g
    (eq_of_dist_I_eq_of_angle_eq_of_re_pos' (dist_pos.2 hAB.symm) hdist' hang' hre₁ hre₂)

private lemma side_length_of_butterflyAnglePhi_eq {n : ℕ} [NeZero n]
    (P : CompactConvexPolygon n) {w : ℝ} (hord : P.IsOrdinaryReduced w)
    (hφ : ∀ i : Fin n, butterflyAnglePhi P hord i = Real.pi / n) (i : Fin n) :
    Real.tanh (dist (P.vertex i) (P.vertex (i + 1)) / 2) =
      Real.sinh (Real.artanh (funcG w (Real.pi / n))) * Real.tan (Real.pi / n) ∧
      dist (P.vertex i) (oppProj P hord (oppSideIdx n i + 1)) =
        dist (oppProj P hord (oppSideIdx n i + 1)) (P.vertex (i + 1)) := by
  let j := oppSideIdx n i + 1
  have hj_opp : oppSideIdx n j = i := oppSideIdx_oppSideIdx_add_one hord.odd i
  let O₁ := diagInter P hord i
  let O₂ := diagInter P hord j
  have htj_ne_left : oppProj P hord j ≠ P.vertex i := by
    have hne := oppProj_ne_left P hord j; dsimp only [j] at hne ⊢; rwa [hj_opp] at hne
  have htj_ne_right : oppProj P hord j ≠ P.vertex (i + 1) := by
    have hne := oppProj_ne_right P hord j; dsimp only [j] at hne ⊢; rwa [hj_opp] at hne
  have h90_left :
      UpperHalfPlane.interiorAngle (oppProj P hord j) O₁ (P.vertex i) = Real.pi / 2 := by
    have h90 := interiorAngle_oppProj_left P hord j
    dsimp only [O₁, j] at h90 ⊢
    rw [hj_opp] at h90
    rw [UpperHalfPlane.interiorAngle_def, geodesicBetween_oppProj_next_diagInter_eq,
      ← UpperHalfPlane.interiorAngle_def]
    exact h90
  have h90_right : UpperHalfPlane.interiorAngle (oppProj P hord j) O₂ (P.vertex (i + 1)) =
      Real.pi / 2 := by
    have h90 := interiorAngle_oppProj_right P hord j
    dsimp only [O₂]
    rw [UpperHalfPlane.interiorAngle_def, geodesicBetween_oppProj_diagInter_eq,
      ← UpperHalfPlane.interiorAngle_def]
    dsimp only [j] at h90 ⊢
    rwa [hj_opp] at h90
  have hφ_left : UpperHalfPlane.interiorAngle O₁ (oppProj P hord j) (P.vertex i) = Real.pi / n := by
    rw [UpperHalfPlane.interiorAngle_comm]
    dsimp only [O₁, j]
    exact (butterflyAnglePhi_def P hord i).symm.trans (hφ i)
  have hφ_right : UpperHalfPlane.interiorAngle O₂ (oppProj P hord j) (P.vertex (i + 1)) =
      Real.pi / n := by
    have hr := butterflyAnglePhi_eq_right P hord j
    dsimp only [O₂, j] at hr ⊢
    rw [hj_opp] at hr
    exact hr.symm.trans (hφ j)
  have hb₁_tanh : Real.tanh (dist O₁ (oppProj P hord j)) = funcG w (Real.pi / n) := by
    have hcos := cos_butterflyAnglePhi_eq P hord i
    rw [hφ i] at hcos
    have hb_lt : dist (diagInter P hord i) (oppProj P hord i) < w := by
      have hsum := dist_vertex_diagInter_add_diagInter_oppProj P hord i
      have hpos : 0 < dist (P.vertex i) (diagInter P hord i) :=
        dist_pos.2 (diagInter_ne_endpoints P hord i).1.symm
      linarith
    have hc_eq : dist (diagInter P hord i) (P.vertex (oppSideIdx n i + 1)) =
        w - dist (diagInter P hord i) (oppProj P hord i) := by
      have hsum := dist_oppVertex_diagInter_add_diagInter_oppProj_next P hord i
      rw [dist_diagInter_oppProj_eq P hord i,
        dist_comm (P.vertex (oppSideIdx n i + 1)) (diagInter P hord i)] at hsum
      linarith
    rw [hc_eq] at hcos
    have hres := funcG_eq_tanh_of_cos_eq hord.pos_width
      (dist_pos.2 (diagInter_ne_endpoints P hord i).2.1) hb_lt hcos
    dsimp only [O₁, j]
    rw [dist_diagInter_oppProj_eq P hord i]
    exact hres
  have hb₂_tanh : Real.tanh (dist O₂ (oppProj P hord j)) = funcG w (Real.pi / n) := by
    have hcos := cos_butterflyAnglePhi_eq P hord j
    rw [hφ j] at hcos
    have hb_lt : dist (diagInter P hord j) (oppProj P hord j) < w := by
      have hsum := dist_vertex_diagInter_add_diagInter_oppProj P hord j
      have hpos : 0 < dist (P.vertex j) (diagInter P hord j) :=
        dist_pos.2 (diagInter_ne_endpoints P hord j).1.symm
      linarith
    have hc_eq : dist (diagInter P hord j) (P.vertex (oppSideIdx n j + 1)) =
        w - dist (diagInter P hord j) (oppProj P hord j) := by
      have hsum := dist_oppVertex_diagInter_add_diagInter_oppProj_next P hord j
      rw [dist_diagInter_oppProj_eq P hord j,
        dist_comm (P.vertex (oppSideIdx n j + 1)) (diagInter P hord j)] at hsum
      linarith
    rw [hc_eq] at hcos
    dsimp only [O₂]
    exact funcG_eq_tanh_of_cos_eq hord.pos_width
      (dist_pos.2 (diagInter_ne_endpoints P hord j).2.1) hb_lt hcos
  have hb₁_eq : dist O₁ (oppProj P hord j) = Real.artanh (funcG w (Real.pi / n)) := by
    rw [← hb₁_tanh, Real.artanh_tanh]
  have hb₂_eq : dist O₂ (oppProj P hord j) = Real.artanh (funcG w (Real.pi / n)) := by
    rw [← hb₂_tanh, Real.artanh_tanh]
  have hφ_mem : Real.pi / n ∈ Set.Ioo 0 (Real.pi / 2) := by
    rw [← hφ i]; exact butterflyAnglePhi_mem_Ioo P hord i
  have hcosφ_pos : 0 < Real.cos (Real.pi / n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ_mem.1, Real.pi_pos], hφ_mem.2⟩
  have h_leg : ∀ {O' V : ℍ} (hO' : oppProj P hord j ≠ O') (hV : oppProj P hord j ≠ V)
      (hO'V : O' ≠ V)
      (hb' : dist O' (oppProj P hord j) = Real.artanh (funcG w (Real.pi / n)))
      (h90 : UpperHalfPlane.interiorAngle (oppProj P hord j) O' V = Real.pi / 2)
      (hφV : UpperHalfPlane.interiorAngle O' (oppProj P hord j) V = Real.pi / n),
      Real.tanh (dist (oppProj P hord j) V) =
        Real.sinh (Real.artanh (funcG w (Real.pi / n))) * Real.tan (Real.pi / n) := by
    intro O' V hO' hV hO'V hb' h90 hφV
    have hcos := rightTriangle_cos_angle hO' hV h90
    have hsin := rightTriangle_sin_angle hO' hV h90
    have hpyth := rightTriangle_cosh_hypotenuse hO' hV h90
    rw [hφV] at hcos hsin
    set b := dist (oppProj P hord j) O'
    set x := dist (oppProj P hord j) V
    set c := dist O' V
    have hc_pos : 0 < Real.sinh c := Real.sinh_pos_iff.2 (dist_pos.2 hO'V)
    have hcosh_x : 0 < Real.cosh x := Real.cosh_pos x
    have hb_comm : b = Real.artanh (funcG w (Real.pi / n)) := by
      dsimp only [b]; rw [dist_comm]; exact hb'
    have h1 : Real.cos (Real.pi / n) * Real.sinh c = Real.sinh b * Real.cosh x := by
      rw [hcos, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, hpyth] at *
      have hcb : 0 < Real.cosh b := Real.cosh_pos b
      have hsc_ne : Real.sinh c ≠ 0 := hc_pos.ne'
      have hcc_ne : Real.cosh c ≠ 0 := (Real.cosh_pos c).ne'
      have hcb_ne : Real.cosh b ≠ 0 := hcb.ne'
      field_simp at hcos ⊢
    have h2 : Real.sin (Real.pi / n) * Real.sinh c = Real.sinh x := by
      rw [hsin, div_mul_cancel₀ _ hc_pos.ne']
    rw [Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos, ← hb_comm, ← mul_div_assoc,
      div_eq_div_iff hcosh_x.ne' hcosφ_pos.ne']
    calc Real.sinh x * Real.cos (Real.pi / n)
        = (Real.sin (Real.pi / n) * Real.sinh c) * Real.cos (Real.pi / n) := by rw [← h2]
      _ = Real.sin (Real.pi / n) * (Real.cos (Real.pi / n) * Real.sinh c) := by ring
      _ = Real.sinh b * Real.sin (Real.pi / n) * Real.cosh x := by rw [h1]; ring
  have hO₂_ne_vi1 : O₂ ≠ P.vertex (i + 1) := by
    have hne := (diagInter_ne_endpoints P hord j).2.2.1
    dsimp only [O₂, j] at hne ⊢
    rwa [hj_opp] at hne
  have h_left := h_leg (diagInter_ne_endpoints P hord i).2.2.2.symm htj_ne_left
    (diagInter_ne_endpoints P hord i).1 hb₁_eq h90_left hφ_left
  have h_right := h_leg (diagInter_ne_endpoints P hord j).2.1.symm htj_ne_right
    hO₂_ne_vi1 hb₂_eq h90_right hφ_right
  have hd_eq_lr : dist (P.vertex i) (oppProj P hord j) =
      dist (oppProj P hord j) (P.vertex (i + 1)) := by
    rw [dist_comm]
    have hsub : Real.tanh (dist (oppProj P hord j) (P.vertex i) -
        dist (oppProj P hord j) (P.vertex (i + 1))) = 0 := by
      rw [tanh_sub_eq, h_left, h_right, sub_self, zero_div]
    have h0 := Real.artanh_tanh (dist (oppProj P hord j) (P.vertex i) -
      dist (oppProj P hord j) (P.vertex (i + 1)))
    rw [hsub, Real.artanh_zero] at h0
    linarith
  have hseg : oppProj P hord j ∈ geodesicSegment (P.vertex i) (P.vertex (i + 1)) := by
    have hs := oppProj_mem_side P hord j
    rw [P.side_def, hj_opp] at hs
    exact hs
  obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 hseg
  have hsum_d : dist (P.vertex i) (oppProj P hord j) +
      dist (oppProj P hord j) (P.vertex (i + 1)) = dist (P.vertex i) (P.vertex (i + 1)) := by
    have hd1 : dist (P.vertex i) (oppProj P hord j) = s := by
      rw [← geodesicLine_geodesicBetween_zero (P.vertex i) (P.vertex (i + 1)), ← hline,
        dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs.1]
    have hd2 : dist (oppProj P hord j) (P.vertex (i + 1)) =
        dist (P.vertex i) (P.vertex (i + 1)) - s := by
      calc dist (oppProj P hord j) (P.vertex (i + 1))
          = dist (geodesicLine (geodesicBetween (P.vertex i) (P.vertex (i + 1))) s)
              (geodesicLine (geodesicBetween (P.vertex i) (P.vertex (i + 1)))
                (dist (P.vertex i) (P.vertex (i + 1)))) := by
            rw [hline, geodesicLine_geodesicBetween_dist]
        _ = dist (P.vertex i) (P.vertex (i + 1)) - s := by
            rw [dist_geodesicLine, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)]
    linarith
  have hhalf : dist (P.vertex i) (P.vertex (i + 1)) / 2 =
      dist (oppProj P hord j) (P.vertex (i + 1)) := by linarith
  refine ⟨?_, hd_eq_lr⟩
  rw [hhalf]
  exact h_right

/-- **Congruence characterization of regular odd reduced polygons** (`main.tex`, Theorem 4.2,
lines 286–302 and 347–353): any two ordinary reduced `n`-gons of thickness `w` whose butterfly
angles all equal `π / n` are congruent under an orientation-preserving hyperbolic isometry. -/
theorem congruent_of_butterflyAnglePhi_eq_pi_div {n : ℕ} [NeZero n]
    {P₁ P₂ : CompactConvexPolygon n} {w : ℝ}
    (hord₁ : P₁.IsOrdinaryReduced w) (hord₂ : P₂.IsOrdinaryReduced w)
    (hφ₁ : ∀ i : Fin n, butterflyAnglePhi P₁ hord₁ i = Real.pi / n)
    (hφ₂ : ∀ i : Fin n, butterflyAnglePhi P₂ hord₂ i = Real.pi / n) :
    ∃ g : PSL(2, ℝ), P₂ = g • P₁ := by
  have hside_eq : ∀ i : Fin n,
      dist (P₁.vertex i) (P₁.vertex (i + 1)) = dist (P₂.vertex i) (P₂.vertex (i + 1)) := by
    intro i
    have h1 := (side_length_of_butterflyAnglePhi_eq P₁ hord₁ hφ₁ i).1
    have h2 := (side_length_of_butterflyAnglePhi_eq P₂ hord₂ hφ₂ i).1
    have htanh : Real.tanh (dist (P₁.vertex i) (P₁.vertex (i + 1)) / 2) =
        Real.tanh (dist (P₂.vertex i) (P₂.vertex (i + 1)) / 2) := h1.trans h2.symm
    have h0 := Real.artanh_tanh (dist (P₁.vertex i) (P₁.vertex (i + 1)) / 2)
    rw [htanh, Real.artanh_tanh] at h0
    linarith
  have hang_eq_all : ∀ i : Fin n, P₁.interiorAngle i = P₂.interiorAngle i := by
    intro i
    rw [interiorAngle_eq_alpha_add_alpha_opp P₁ hord₁ i,
      interiorAngle_eq_alpha_add_alpha_opp P₂ hord₂ i,
      butterflyAngleAlpha_eq_areaAngleFn P₁ hord₁ i,
      butterflyAngleAlpha_eq_areaAngleFn P₁ hord₁ (oppSideIdx n i),
      butterflyAngleAlpha_eq_areaAngleFn P₂ hord₂ i,
      butterflyAngleAlpha_eq_areaAngleFn P₂ hord₂ (oppSideIdx n i),
      hφ₁ i, hφ₁ (oppSideIdx n i), hφ₂ i, hφ₂ (oppSideIdx n i)]
  have h3 := P₁.three_le
  have h1_eq : (1 : Fin n) = idxMod n 1 := by
    ext; simp [idxMod, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h2_eq : (2 : Fin n) = idxMod n 2 := by
    ext; simp [idxMod, Nat.mod_eq_of_lt (by omega : 2 < n)]
  have h12 : (1 : Fin n) + 1 = 2 := by
    calc (1 : Fin n) + 1 = idxMod n 1 + 1 := by rw [h1_eq]
      _ = idxMod n 2 := (idxMod_succ n 1).symm
      _ = 2 := h2_eq.symm
  let g₁ := geodesicBetween (P₁.vertex 0) (P₁.vertex 1)
  let g₂ := geodesicBetween (P₂.vertex 0) (P₂.vertex 1)
  let g : PSL(2, ℝ) := g₂ * g₁⁻¹
  have hg0 : g • P₁.vertex 0 = P₂.vertex 0 := by
    rw [mul_smul, inv_geodesicBetween_smul_left, ← geodesicLine_zero,
      geodesicLine_geodesicBetween_zero]
  have hs0 : dist (P₁.vertex 0) (P₁.vertex 1) = dist (P₂.vertex 0) (P₂.vertex 1) := by
    simpa using hside_eq 0
  have hg1 : g • P₁.vertex 1 = P₂.vertex 1 := by
    rw [mul_smul, inv_geodesicBetween_smul_right, hs0, smul_geodesicLine, mul_one,
      geodesicLine_geodesicBetween_dist]
  have hstep : ∀ k : Fin n, g • P₁.vertex (k - 1) = P₂.vertex (k - 1) →
      g • P₁.vertex k = P₂.vertex k → g • P₁.vertex (k + 1) = P₂.vertex (k + 1) := by
    intro k hk_prev hk_curr
    have hd_eq : dist (P₂.vertex k) (g • P₁.vertex (k + 1)) =
        dist (P₂.vertex k) (P₂.vertex (k + 1)) := by
      calc dist (P₂.vertex k) (g • P₁.vertex (k + 1))
          = dist (g • P₁.vertex k) (g • P₁.vertex (k + 1)) := by rw [hk_curr]
        _ = dist (P₁.vertex k) (P₁.vertex (k + 1)) := (isometry_smul ℍ g).dist_eq _ _
        _ = dist (P₂.vertex k) (P₂.vertex (k + 1)) := hside_eq k
    have hang_eq : UpperHalfPlane.interiorAngle (P₂.vertex k) (P₂.vertex (k - 1))
        (g • P₁.vertex (k + 1)) =
        UpperHalfPlane.interiorAngle (P₂.vertex k) (P₂.vertex (k - 1)) (P₂.vertex (k + 1)) := by
      conv_lhs => arg 1; rw [← hk_curr]
      conv_lhs => arg 2; rw [← hk_prev]
      rw [TauCeti.UpperHalfPlane.interiorAngle_smul g (P₁.vertex_ne_vertex_sub_one k)
        (P₁.vertex_ne_vertex_add_one k), ← P₁.interiorAngle_def k, hang_eq_all k,
        P₂.interiorAngle_def k]
    have hne_k1_k : k + 1 ≠ k := fun heq ↦
      (P₂.vertex_ne_vertex_add_one k) (congrArg P₂.vertex heq).symm
    have hne_k1_sub : k + 1 ≠ k - 1 := by
      intro heq
      have h : k + 1 + 1 = k - 1 + 1 := congrArg (· + 1) heq
      rw [sub_add_cancel, add_assoc, h12] at h
      have h2 : (2 : Fin n) = 0 := by simpa using congrArg (· - k) h
      have hv := congrArg Fin.val h2
      rw [h2_eq] at hv
      simp [idxMod, Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
    have hL₁ : g • P₁.vertex (k + 1) ∈
        leftHalfPlane (geodesicBetween (P₂.vertex (k - 1)) (P₂.vertex k)) := by
      have hmem := P₁.vertex_mem_leftHalfPlane (k - 1) (k + 1) hne_k1_sub
        (by rw [sub_add_cancel]; exact hne_k1_k)
      rw [sub_add_cancel] at hmem
      have hsmul : g • P₁.vertex (k + 1) ∈
          leftHalfPlane (g * geodesicBetween (P₁.vertex (k - 1)) (P₁.vertex k)) := by
        rw [mem_leftHalfPlane_iff, mul_inv_rev, mul_smul, inv_smul_smul]
        exact (mem_leftHalfPlane_iff _ _).1 hmem
      rwa [← geodesicBetween_smul g (P₁.vertex_ne_vertex_sub_one k).symm, hk_prev, hk_curr] at hsmul
    have hL₂ : P₂.vertex (k + 1) ∈
        leftHalfPlane (geodesicBetween (P₂.vertex (k - 1)) (P₂.vertex k)) := by
      have hmem := P₂.vertex_mem_leftHalfPlane (k - 1) (k + 1) hne_k1_sub
        (by rw [sub_add_cancel]; exact hne_k1_k)
      rwa [sub_add_cancel] at hmem
    refine eq_of_dist_eq_of_interiorAngle_eq_of_mem_leftHalfPlane'
      (P₂.vertex_ne_vertex_sub_one k).symm ?_ (P₂.vertex_ne_vertex_add_one k) hd_eq hang_eq hL₁ hL₂
    conv_lhs => rw [← hk_curr]
    exact (MulAction.injective g).ne (P₁.vertex_ne_vertex_add_one k)
  have hnat : ∀ m : ℕ, g • P₁.vertex (idxMod n m) = P₂.vertex (idxMod n m) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | _ | m'
      · rw [idxMod_zero]; exact hg0
      · rw [idxMod_succ, idxMod_zero, zero_add]; exact hg1
      · have hm0 : idxMod n (m' + 1) - 1 = idxMod n m' := by
          rw [idxMod_succ, add_sub_cancel_right]
        rw [idxMod_succ n (m' + 1)]
        refine hstep (idxMod n (m' + 1)) ?_ (ih (m' + 1) (by omega))
        rw [hm0]; exact ih m' (by omega)
  refine ⟨g, ?_⟩
  have hv : ∀ i : Fin n, (g • P₁).vertex i = P₂.vertex i := by
    intro i
    rw [vertex_smul]
    have hi := hnat i.val
    rwa [idxMod_val] at hi
  cases P₁
  cases P₂
  congr 1
  funext i
  exact (hv i).symm

/-! ### Explicit Existence of Regular Odd Reduced Polygons -/

private noncomputable def rotPSL (α : ℝ) : PSL(2, ℝ) := ↑(rotation α)

private lemma rotPSL_zero : rotPSL 0 = 1 := by
  have h : rotation (0 : ℝ) = 1 := by
    apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
  simp [rotPSL, h, QuotientGroup.mk_one]

private lemma rotPSL_add (α β : ℝ) : rotPSL (α + β) = rotPSL α * rotPSL β := by
  simp only [rotPSL, rotation_add, QuotientGroup.mk_mul]

private lemma rotPSL_neg (α : ℝ) : rotPSL (-α) = (rotPSL α)⁻¹ := by
  simp only [rotPSL, ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv]

private lemma rotPSL_pi : rotPSL Real.pi = 1 := by
  have hneg : rotation Real.pi = -1 := by
    apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [rotPSL, hneg, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
  intro M; simp

private lemma rotPSL_nsmul_pi (k : ℕ) : rotPSL ((k : ℝ) * Real.pi) = 1 := by
  induction k with
  | zero => simp [rotPSL_zero]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, rotPSL_add, ih, rotPSL_pi, mul_one]

private lemma rotPSL_smul_eq (α : ℝ) (z : ℍ) : rotPSL α • z = rotation α • z := rfl

private lemma rotPSL_mk_im (α y : ℝ) (hy : 0 < y) :
    (rotPSL α • UpperHalfPlane.mk ⟨0, y⟩ hy).im =
      y / (Real.cos α ^ 2 + y ^ 2 * Real.sin α ^ 2) := by
  rw [rotPSL_smul_eq, ← UpperHalfPlane.coe_im, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.algebraMap_self_apply, Complex.ofReal_neg]
  have h : (⟨0, y⟩ : ℂ) = Complex.I * y := by simp [Complex.ext_iff]
  rw [h]
  have hden : Complex.normSq (-(Real.sin α : ℂ) * (Complex.I * y) + Real.cos α) =
      Real.cos α ^ 2 + y ^ 2 * Real.sin α ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  rw [Complex.div_im, hden, ← sub_div]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination y * Real.sin_sq_add_cos_sq α

private lemma rotPSL_mk_re (α y : ℝ) (hy : 0 < y) :
    (rotPSL α • UpperHalfPlane.mk ⟨0, y⟩ hy).re =
      Real.sin α * Real.cos α * (1 - y ^ 2) /
        (Real.cos α ^ 2 + y ^ 2 * Real.sin α ^ 2) := by
  rw [rotPSL_smul_eq, TauCeti.UpperHalfPlane.re_rotation_smul_mk]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma rotPSL_mk_normSq (α y : ℝ) (hy : 0 < y) :
    Complex.normSq ((rotPSL α • UpperHalfPlane.mk ⟨0, y⟩ hy : ℍ) : ℂ) =
      (Real.sin α ^ 2 + y ^ 2 * Real.cos α ^ 2) /
        (Real.cos α ^ 2 + y ^ 2 * Real.sin α ^ 2) := by
  rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    rotPSL_mk_re α y hy, rotPSL_mk_im α y hy]
  have hD : Real.cos α ^ 2 + y ^ 2 * Real.sin α ^ 2 ≠ 0 := by
    rcases eq_or_ne (Real.sin α) 0 with hs | hs
    · have hc : Real.cos α ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq α]
      rw [hc, hs]; norm_num
    · nlinarith [sq_pos_of_ne_zero hs, sq_pos_of_pos hy, sq_nonneg (Real.cos α)]
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_div_iff (mul_ne_zero hD hD) hD]
  have hid : (Real.sin α * Real.cos α * (1 - y ^ 2) * (Real.sin α * Real.cos α * (1 - y ^ 2)) +
      y * y) =
      (Real.sin α ^ 2 * Real.cos α ^ 2 * (1 - y ^ 2) ^ 2 + y ^ 2) := by ring
  rw [hid]
  have hid2 : Real.sin α ^ 2 * Real.cos α ^ 2 * (1 - y ^ 2) ^ 2 + y ^ 2 =
      (Real.sin α ^ 2 + y ^ 2 * Real.cos α ^ 2) *
        (Real.cos α ^ 2 + y ^ 2 * Real.sin α ^ 2) := by
    linear_combination -(y ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2 + 1)) * Real.sin_sq_add_cos_sq α
  rw [hid2]
  ring

private lemma rotPSL_mk_normSq_lt {y α₁ α₂ : ℝ} (hy : 1 < y) (h0 : 0 ≤ α₁)
    (hlt : α₁ < α₂) (hpi : α₂ ≤ Real.pi / 2) :
    Complex.normSq ((rotPSL α₂ • UpperHalfPlane.mk ⟨0, y⟩ (by linarith) : ℍ) : ℂ) <
      Complex.normSq ((rotPSL α₁ • UpperHalfPlane.mk ⟨0, y⟩ (by linarith) : ℍ) : ℂ) := by
  have hy0 : 0 < y := by linarith
  rw [rotPSL_mk_normSq α₂ y hy0, rotPSL_mk_normSq α₁ y hy0]
  have hD : ∀ α : ℝ, 0 < Real.cos α ^ 2 + y ^ 2 * Real.sin α ^ 2 := by
    intro α
    rcases eq_or_ne (Real.sin α) 0 with hs | hs
    · have hc : Real.cos α ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq α]
      rw [hc, hs]; norm_num
    · nlinarith [sq_pos_of_ne_zero hs, sq_pos_of_pos hy0, sq_nonneg (Real.cos α)]
  rw [div_lt_div_iff₀ (hD α₂) (hD α₁)]
  have hsin_lt : Real.sin α₁ < Real.sin α₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi hlt
  have hsin_nn : 0 ≤ Real.sin α₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsin_sq : Real.sin α₁ ^ 2 < Real.sin α₂ ^ 2 := by nlinarith
  have hcos₁ : Real.cos α₁ ^ 2 = 1 - Real.sin α₁ ^ 2 := by linarith [Real.sin_sq_add_cos_sq α₁]
  have hcos₂ : Real.cos α₂ ^ 2 = 1 - Real.sin α₂ ^ 2 := by linarith [Real.sin_sq_add_cos_sq α₂]
  rw [hcos₁, hcos₂]
  have hy2 : 1 < y ^ 2 := by nlinarith
  have hy4 : 0 < y ^ 4 - 1 := by
    have : 1 < (y ^ 2) ^ 2 := by nlinarith
    linarith
  nlinarith

private lemma tanh_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Real.tanh (Real.artanh x) = x := by
  rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hx), Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, Real.cosh_eq]
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have hpos : 0 < (1 + x) / (1 - x) := div_pos h1px h1x
  have hneg : -(1 / 2 * Real.log ((1 + x) / (1 - x))) =
      1 / 2 * Real.log (((1 + x) / (1 - x))⁻¹) := by
    rw [Real.log_inv]; ring
  rw [hneg]
  set u := Real.exp (1 / 2 * Real.log ((1 + x) / (1 - x)))
  set v := Real.exp (1 / 2 * Real.log (((1 + x) / (1 - x))⁻¹))
  have hu_pos : 0 < u := Real.exp_pos _
  have hv_pos : 0 < v := Real.exp_pos _
  have hu_sq : u ^ 2 = (1 + x) / (1 - x) := by
    rw [sq, ← Real.exp_add, show 1 / 2 * Real.log ((1 + x) / (1 - x)) +
      1 / 2 * Real.log ((1 + x) / (1 - x)) = Real.log ((1 + x) / (1 - x)) by ring,
      Real.exp_log hpos]
  have hv_sq : v ^ 2 = (1 - x) / (1 + x) := by
    rw [sq, ← Real.exp_add, show 1 / 2 * Real.log (((1 + x) / (1 - x))⁻¹) +
      1 / 2 * Real.log (((1 + x) / (1 - x))⁻¹) = Real.log (((1 + x) / (1 - x))⁻¹) by ring,
      Real.exp_log (inv_pos.2 hpos), inv_div]
  have huv : u * v = 1 := by
    have hsq : (u * v) ^ 2 = 1 := by
      rw [mul_pow, hu_sq, hv_sq]
      field_simp
    have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
    nlinarith
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_iff (by linarith : u + v ≠ 0)]
  have h1 : (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring
  have h2 : u ^ 2 - v ^ 2 = x * (u ^ 2 + v ^ 2 + 2 * (u * v)) := by
    rw [hu_sq, hv_sq, huv]
    field_simp
    ring
  nlinarith

private lemma exists_radius_of_width (m : ℕ) (hm1 : 1 ≤ m) {w : ℝ} (hw : 0 < w) :
    ∃ r a : ℝ, 0 < r ∧ 0 < a ∧ r + a = w ∧
      Real.tanh a = Real.tanh r * Real.cos (Real.pi / (2 * m + 1 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (2 * m + 1 : ℝ) := by positivity
  let θ := Real.pi / (2 * m + 1 : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hN_pos
  have h3 : (3 : ℝ) ≤ 2 * m + 1 := by exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
  have hθ_le : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
  have hθ_lt : θ < Real.pi / 2 := by dsimp only [θ] at hθ_le ⊢; linarith [Real.pi_pos]
  have hcosθ_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hsinθ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcosθ_lt : Real.cos θ < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsinθ_pos]
  let f : ℝ → ℝ := fun r ↦ r + Real.artanh (Real.tanh r * Real.cos θ)
  have hf_cont : ContinuousOn f (Set.Icc 0 w) := by
    have heq : Set.EqOn f (fun r ↦ r + 1 / 2 *
        Real.log ((1 + Real.tanh r * Real.cos θ) / (1 - Real.tanh r * Real.cos θ)))
        (Set.Icc 0 w) := by
      intro r hr
      have htr0 : 0 ≤ Real.tanh r := Real.tanh_nonneg hr.1
      have htr1 : Real.tanh r < 1 := Real.tanh_lt_one r
      dsimp only [f]
      rw [Real.artanh_eq_half_log
        (⟨by nlinarith, by nlinarith⟩ : Real.tanh r * Real.cos θ ∈ Set.Icc (-1) 1)]
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_id.add (continuousOn_const.mul (Real.continuousOn_log.comp ?_ ?_))
    · refine ContinuousOn.div (continuousOn_const.add (Real.continuous_tanh.continuousOn.mul
        continuousOn_const)) (continuousOn_const.sub (Real.continuous_tanh.continuousOn.mul
        continuousOn_const)) ?_
      intro r hr
      have htr0 : 0 ≤ Real.tanh r := Real.tanh_nonneg hr.1
      have htr1 : Real.tanh r < 1 := Real.tanh_lt_one r
      nlinarith
    · intro r hr
      have htr0 : 0 ≤ Real.tanh r := Real.tanh_nonneg hr.1
      have htr1 : Real.tanh r < 1 := Real.tanh_lt_one r
      exact (div_pos (by nlinarith) (by nlinarith)).ne'
  have hf0 : f 0 = 0 := by simp [f, Real.artanh_zero]
  have hfw : w < f w := by
    have htw_pos : 0 < Real.tanh w := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 hw) (Real.cosh_pos w)
    have htw1 : Real.tanh w < 1 := Real.tanh_lt_one w
    have ha_pos : 0 < Real.artanh (Real.tanh w * Real.cos θ) :=
      Real.artanh_pos ⟨mul_pos htw_pos hcosθ_pos, by nlinarith⟩
    dsimp only [f]; linarith
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc hw.le hf_cont ⟨by linarith [hf0, hw], hfw.le⟩
  refine ⟨r, Real.artanh (Real.tanh r * Real.cos θ), ?_, ?_, hfr, ?_⟩
  · rcases eq_or_lt_of_le hr_mem.1 with h0 | hpos
    · rw [← h0, hf0] at hfr; linarith
    · exact hpos
  · have hr_pos : 0 < r := by
      rcases eq_or_lt_of_le hr_mem.1 with h0 | hpos
      · rw [← h0, hf0] at hfr; linarith
      · exact hpos
    have htr_pos : 0 < Real.tanh r := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 hr_pos) (Real.cosh_pos r)
    have htr1 : Real.tanh r < 1 := Real.tanh_lt_one r
    exact Real.artanh_pos ⟨mul_pos htr_pos hcosθ_pos, by nlinarith⟩
  · have hr_pos : 0 < r := by
      rcases eq_or_lt_of_le hr_mem.1 with h0 | hpos
      · rw [← h0, hf0] at hfr; linarith
      · exact hpos
    have htr_pos : 0 < Real.tanh r := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 hr_pos) (Real.cosh_pos r)
    have htr1 : Real.tanh r < 1 := Real.tanh_lt_one r
    exact tanh_artanh_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

private lemma regularOddVertex_convex (m : ℕ) (hm1 : 1 ≤ m) {r : ℝ} (hr_pos : 0 < r) :
    let N := 2 * m + 1
    let θ := Real.pi / (N : ℝ)
    let p₀ : ℍ := UpperHalfPlane.mk ⟨0, Real.exp r⟩ (Real.exp_pos r)
    let v : Fin N → ℍ := fun i ↦ rotPSL ((i.val : ℝ) * θ) • p₀
    ∀ i k : Fin N, k ≠ i → k ≠ i + 1 →
      v k ∈ leftHalfPlane (geodesicBetween (v i) (v (i + 1))) := by
  intro N θ p₀ v i k hki hki1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by dsimp only [N]; omega)
  have hNθ : (N : ℝ) * θ = Real.pi := mul_div_cancel₀ Real.pi hN_pos.ne'
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hN_pos
  have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp only [N]; omega : 3 ≤ N)
  have hθ_le : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
  have hθ_lt : θ < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcosθ_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hsinθ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hrot_mod : ∀ a : ℕ, rotPSL (((a % N : ℕ) : ℝ) * θ) = rotPSL ((a : ℝ) * θ) := by
    intro a
    have ha : a = (a / N) * N + a % N := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod a N).symm
    conv_rhs => rw [ha, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, hNθ,
      rotPSL_add, rotPSL_nsmul_pi, one_mul]
  let g : Fin N → PSL(2, ℝ) := fun a ↦ rotPSL ((a.val : ℝ) * θ)
  have hg_add : ∀ a b : Fin N, g (a + b) = g a * g b := by
    intro a b
    simp only [g, Fin.val_add, hrot_mod, Nat.cast_add, add_mul, rotPSL_add]
  have hv_shift : ∀ a b : Fin N, v (a + b) = g a • v b := by
    intro a b; change g (a + b) • p₀ = g a • (g b • p₀); rw [hg_add, mul_smul]
  let k' := k - i
  have hk'_ne0 : k' ≠ 0 := sub_ne_zero.2 hki
  have hk'_ne1 : k' ≠ 1 := by
    intro h1; apply hki1
    have h2 := congrArg (· + i) h1
    dsimp only [k'] at h2
    rw [sub_add_cancel, add_comm] at h2
    exact h2
  have h1_val : (1 : Fin N).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by dsimp only [N]; omega : 1 < N)]
  have hk'_gt1 : 1 < k'.val := by
    have h0 : k'.val ≠ 0 := fun h0 ↦ hk'_ne0 (Fin.ext h0)
    have h1 : k'.val ≠ 1 := fun h1 ↦ hk'_ne1 (Fin.ext (h1.trans h1_val.symm))
    omega
  let y := Real.exp r
  have hy_gt : 1 < y := Real.one_lt_exp_iff.2 hr_pos
  have hy_pos : 0 < y := Real.exp_pos r
  have hv0_re : (v 0).re = 0 := by
    change (rotPSL ((0 : Fin N).val * θ) • p₀).re = 0
    simp [rotPSL_zero, p₀]
  have hv1_re : (v 1).re < 0 := by
    change (rotPSL ((1 : Fin N).val * θ) • p₀).re < 0
    rw [h1_val, Nat.cast_one, one_mul]
    dsimp only [p₀]; rw [rotPSL_mk_re θ y hy_pos]
    have hy1 : 1 - y ^ 2 < 0 := by nlinarith
    have hD : 0 < Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by nlinarith [sq_pos_of_pos hsinθ_pos]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hsinθ_pos hcosθ_pos) hy1) hD
  have hne01 : v 0 ≠ v 1 := fun h01 ↦ by
    have hre := congrArg UpperHalfPlane.re h01; linarith
  have hshift : v k ∈ leftHalfPlane (geodesicBetween (v i) (v (i + 1))) ↔
      v k' ∈ leftHalfPlane (geodesicBetween (v 0) (v 1)) := by
    have hvi : v i = g i • v 0 := by rw [← hv_shift, add_zero]
    have hvi1 : v (i + 1) = g i • v 1 := hv_shift i 1
    have hvk : v k = g i • v k' := by rw [← hv_shift, add_sub_cancel]
    rw [hvi, hvi1, hvk, geodesicBetween_smul (g i) hne01, mem_leftHalfPlane_iff,
      mul_inv_rev, mul_smul, inv_smul_smul]
    exact (mem_leftHalfPlane_iff _ _).symm
  rw [hshift]
  let ψ := θ / 2
  have hψ_pos : 0 < ψ := half_pos hθ_pos
  have hψ_lt : ψ < Real.pi / 2 := by dsimp only [ψ]; linarith
  let q := rotPSL (-ψ)
  have hq_v0 : q • v 0 = rotPSL (-ψ) • p₀ := by
    change q • (rotPSL ((0 : Fin N).val * θ) • p₀) = _
    simp [rotPSL_zero, q]
  have hq_v1 : q • v 1 = rotPSL ψ • p₀ := by
    change q • (rotPSL ((1 : Fin N).val * θ) • p₀) = _
    rw [h1_val, Nat.cast_one, one_mul]
    dsimp only [q]; rw [← mul_smul, ← rotPSL_add]
    congr 2; dsimp only [ψ]; ring
  let α := ((k'.val : ℝ) - 1 / 2) * θ
  have hq_vk' : q • v k' = rotPSL α • p₀ := by
    change q • (rotPSL ((k'.val : ℝ) * θ) • p₀) = _
    dsimp only [q]; rw [← mul_smul, ← rotPSL_add]
    congr 2; dsimp only [ψ, α]; ring
  set A := rotPSL (-ψ) • p₀
  set B := rotPSL ψ • p₀
  set C := rotPSL α • p₀
  have hB_re_neg : B.re < 0 := by
    dsimp only [B, p₀]; rw [rotPSL_mk_re ψ y hy_pos]
    have hcos_p := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ_lt⟩
    have hsin_p := Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [Real.pi_pos])
    have hy1 : 1 - y ^ 2 < 0 := by nlinarith
    have hD : 0 < Real.cos ψ ^ 2 + y ^ 2 * Real.sin ψ ^ 2 := by nlinarith [sq_pos_of_pos hsin_p]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hsin_p hcos_p) hy1) hD
  have hA_re_eq : A.re = -B.re := by
    dsimp only [A, B, p₀]
    rw [rotPSL_mk_re (-ψ) y hy_pos, rotPSL_mk_re ψ y hy_pos, Real.sin_neg, Real.cos_neg]
    ring
  have hA_im_eq : A.im = B.im := by
    dsimp only [A, B, p₀]
    rw [rotPSL_mk_im (-ψ) y hy_pos, rotPSL_mk_im ψ y hy_pos, Real.sin_neg, Real.cos_neg]
    ring
  have hAB_re : A.re ≠ B.re := by linarith
  have hq_mem : v k' ∈ leftHalfPlane (geodesicBetween (v 0) (v 1)) ↔
      C ∈ leftHalfPlane (geodesicBetween A B) := by
    rw [← hq_v0, ← hq_v1, ← hq_vk', geodesicBetween_smul q hne01,
      mem_leftHalfPlane_iff, mem_leftHalfPlane_iff, mul_inv_rev, mul_smul, inv_smul_smul]
  rw [hq_mem, TauCeti.UpperHalfPlane.mem_leftHalfPlane_geodesicBetween_iff_of_re_ne hAB_re]
  have hcc : UpperHalfPlane.circleCenter A B = 0 := by
    rw [UpperHalfPlane.circleCenter_def]
    have hnsq : Complex.normSq (B : ℂ) = Complex.normSq (A : ℂ) := by
      simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
        hA_re_eq, hA_im_eq]; ring
    rw [hnsq, sub_self, zero_div]
  rw [hcc, Complex.ofReal_zero, sub_zero, sub_zero]
  refine mul_neg_of_pos_of_neg (by linarith : 0 < A.re - B.re) (sub_neg.2 ?_)
  have hA_nsq : Complex.normSq (A : ℂ) = Complex.normSq (B : ℂ) := by
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      hA_re_eq, hA_im_eq]; ring
  rw [hA_nsq]
  have hk'_ge2 : (2 : ℝ) ≤ (k'.val : ℝ) := by exact_mod_cast hk'_gt1
  have hk'_le_nat : k'.val ≤ N - 1 := by have := k'.isLt; omega
  have hk'_le : (k'.val : ℝ) ≤ (N : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'_le_nat
    rw [Nat.cast_sub (by dsimp only [N]; omega : 1 ≤ N), Nat.cast_one] at h
    exact h
  have hα_gt : ψ < α := by dsimp only [α, ψ]; nlinarith
  have hα_lt : α < Real.pi - ψ := by
    dsimp only [α, ψ]
    have : ((k'.val : ℝ) - 1 / 2) * θ ≤ ((N : ℝ) - 3 / 2) * θ := by nlinarith
    linarith [hNθ]
  rcases le_or_gt α (Real.pi / 2) with hα_le | hα_gt_half
  · exact rotPSL_mk_normSq_lt hy_gt hψ_pos.le hα_gt hα_le
  · have hβ_lt : Real.pi - α < Real.pi / 2 := by linarith
    have hψ_lt_β : ψ < Real.pi - α := by linarith
    have hC_eq : Complex.normSq (C : ℂ) =
        Complex.normSq ((rotPSL (Real.pi - α) • p₀ : ℍ) : ℂ) := by
      dsimp only [C, p₀]
      rw [rotPSL_mk_normSq α y hy_pos, rotPSL_mk_normSq (Real.pi - α) y hy_pos,
        Real.sin_pi_sub, Real.cos_pi_sub]
      ring
    rw [hC_eq]
    exact rotPSL_mk_normSq_lt hy_gt hψ_pos.le hψ_lt_β hβ_lt.le

private lemma dilation_smul_eq (a : ℝ) (z : ℍ) :
    ((↑(dilation a) : PSL(2, ℝ)) • z : ℍ) =
      UpperHalfPlane.mk ⟨Real.exp a * z.re, Real.exp a * z.im⟩
        (mul_pos (Real.exp_pos a) z.im_pos) := by
  apply UpperHalfPlane.coe_injective
  simp only [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply,
    Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.algebraMap_self_apply]
  have he2 : Real.exp (a / 2) = Real.exp a * Real.exp (-(a / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he_pos : 0 < Real.exp (-(a / 2)) := Real.exp_pos _
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      zero_mul, sub_zero, zero_add, mul_zero, Complex.div_re, Complex.normSq_apply]
    field_simp
    rw [he2]; ring
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      zero_mul, sub_zero, zero_add, mul_zero, Complex.div_im, Complex.normSq_apply]
    field_simp
    rw [he2]; ring

private lemma geodesicBetween_I_of_re_neg_normSq_one {z : ℍ} (hz_re : z.re < 0)
    (hz_nsq : Complex.normSq (z : ℂ) = 1) :
    geodesicBetween UpperHalfPlane.I z = rotPSL (Real.pi / 4) := by
  set w' := (rotPSL (Real.pi / 4))⁻¹ • z
  have hw'_re : w'.re = 0 := by
    dsimp only [w', rotPSL]
    rw [TauCeti.UpperHalfPlane.re_rotation_inv_smul, hz_nsq, sub_self, mul_zero, zero_add]
    have hcs : Real.cos (Real.pi / 4) ^ 2 - Real.sin (Real.pi / 4) ^ 2 = 0 := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
    rw [hcs, zero_mul, zero_div]
  have hnsq' : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 := hz_nsq
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, ← sq, ← sq] at h1
    exact h1
  have hz_im_pos : 0 < z.im := z.im_pos
  have h1pz_pos : 0 < 1 + z.re := by
    have hre_sq : z.re ^ 2 < 1 := by nlinarith only [hnsq', sq_pos_of_pos hz_im_pos]
    nlinarith only [hre_sq]
  have h1pz_lt_im : 1 + z.re < z.im := by
    have hdiff : z.im ^ 2 - (1 + z.re) ^ 2 = -(2 * z.re) * (1 + z.re) := by
      linear_combination hnsq'
    have hprod : 0 < -(2 * z.re) * (1 + z.re) := mul_pos (by linarith only [hz_re]) h1pz_pos
    nlinarith only [hdiff, hprod, hz_im_pos, h1pz_pos]
  have hw'_im_gt : 1 < w'.im := by
    have hw'_rot : w' = rotation (-(Real.pi / 4)) • z := by
      simp only [w', rotPSL, ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv,
        UpperHalfPlane.pslMk_smul]
    rw [hw'_rot, ← UpperHalfPlane.coe_im, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.algebraMap_self_apply, Real.cos_neg, Real.sin_neg, neg_neg, Complex.ofReal_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hden : Complex.normSq (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (z : ℂ) +
        ((Real.sqrt 2 / 2 : ℝ) : ℂ)) = 1 + z.re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      linear_combination ((z.re + 1) ^ 2 + z.im ^ 2) / 4 * hs2 + (1 / 2) * hnsq'
    rw [Complex.div_im, hden, ← sub_div]
    have hnum : (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (z : ℂ) +
        -((Real.sqrt 2 / 2 : ℝ) : ℂ)).im *
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (z : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ)).re -
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (z : ℂ) +
        -((Real.sqrt 2 / 2 : ℝ) : ℂ)).re *
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (z : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ)).im = z.im := by
      simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      linear_combination (z.im / 2) * hs2
    rw [hnum, one_lt_div h1pz_pos]
    exact h1pz_lt_im
  have hz_line : z = geodesicLine (rotPSL (Real.pi / 4)) (Real.log w'.im) := by
    have hlog : Real.exp (Real.log w'.im) = w'.im := Real.exp_log w'.im_pos
    have h1 : rotPSL (Real.pi / 4) • w' = z := smul_inv_smul _ z
    have harg : UpperHalfPlane.mk ⟨0, Real.exp (Real.log w'.im)⟩ (Real.exp_pos _) = w' := by
      apply UpperHalfPlane.coe_injective
      apply Complex.ext
      · simp [hw'_re]
      · exact hlog
    rw [geodesicLine_def, harg, h1]
  rw [hz_line]
  exact geodesicBetween_I_geodesicLine_rotation (Real.log_pos hw'_im_gt) (Real.pi / 4)

private def regularOddPolygonAux (m : ℕ) (hm1 : 1 ≤ m) {r : ℝ} (hr_pos : 0 < r) :
    CompactConvexPolygon (2 * m + 1) :=
  ⟨fun i ↦ rotPSL ((i.val : ℝ) * (Real.pi / ((2 * m + 1 : ℕ) : ℝ))) •
      UpperHalfPlane.mk ⟨0, Real.exp r⟩ (Real.exp_pos r),
    by omega,
    regularOddVertex_convex m hm1 hr_pos⟩

private lemma regularOddPolygon_isOrdinaryReduced (m : ℕ) (hm1 : 1 ≤ m) {w r a : ℝ}
    (hw : 0 < w) (hr_pos : 0 < r) (ha_pos : 0 < a) (hra : r + a = w)
    (htanha : Real.tanh a = Real.tanh r * Real.cos (Real.pi / (2 * m + 1 : ℝ))) :
    IsRegularOddPolygon (regularOddPolygonAux m hm1 hr_pos) w := by
  set N := 2 * m + 1
  set θ := Real.pi / (N : ℝ)
  set p₀ : ℍ := UpperHalfPlane.mk ⟨0, Real.exp r⟩ (Real.exp_pos r)
  set P := regularOddPolygonAux m hm1 hr_pos
  have hv_def : ∀ i : Fin N, P.vertex i = rotPSL ((i.val : ℝ) * θ) • p₀ := fun _ ↦ rfl
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by dsimp only [N]; omega)
  have hNθ : (N : ℝ) * θ = Real.pi := mul_div_cancel₀ Real.pi hN_pos.ne'
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hN_pos
  have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp only [N]; omega : 3 ≤ N)
  have hθ_le : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
  have hθ_lt : θ < Real.pi / 2 := by linarith only [hθ_le, Real.pi_pos]
  have hrot_mod : ∀ k : ℕ, rotPSL (((k % N : ℕ) : ℝ) * θ) = rotPSL ((k : ℝ) * θ) := by
    intro k
    have hk : k = (k / N) * N + k % N := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod k N).symm
    conv_rhs => rw [hk, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, hNθ,
      rotPSL_add, rotPSL_nsmul_pi, one_mul]
  let g : Fin N → PSL(2, ℝ) := fun i ↦ rotPSL ((i.val : ℝ) * θ)
  have hg_add : ∀ i j : Fin N, g (i + j) = g i * g j := by
    intro i j
    simp only [g, Fin.val_add, hrot_mod, Nat.cast_add, add_mul, rotPSL_add]
  have hv_shift : ∀ i j : Fin N, P.vertex (i + j) = g i • P.vertex j := by
    intro i j
    rw [hv_def, hv_def]
    change g (i + j) • p₀ = g i • (g j • p₀)
    rw [hg_add, mul_smul]
  have hside_eq : ∀ i : Fin N,
      dist (P.vertex i) (P.vertex (i + 1)) = dist (P.vertex 0) (P.vertex 1) := by
    intro i
    have hvi : P.vertex i = g i • P.vertex 0 := by rw [← hv_shift, add_zero]
    have hvi1 : P.vertex (i + 1) = g i • P.vertex 1 := hv_shift i 1
    rw [hvi, hvi1, (isometry_smul ℍ (g i)).dist_eq]
  have hang_eq : ∀ i : Fin N, P.interiorAngle i = P.interiorAngle 0 := by
    intro i
    have hv_0 : P.vertex i = g i • P.vertex 0 := by simpa using hv_shift i 0
    have hv_1 : P.vertex (i + 1) = g i • P.vertex 1 := hv_shift i 1
    have hv_m1 : P.vertex (i - 1) = g i • P.vertex (0 - 1) := by
      have hsub : i - 1 = i + (0 - 1) := by abel
      rw [hsub]; exact hv_shift i (0 - 1)
    rw [P.interiorAngle_def, P.interiorAngle_def, zero_add, hv_0, hv_1, hv_m1]
    have h01 : P.vertex 0 ≠ P.vertex 1 := by
      simpa using P.vertex_ne_vertex_add_one 0
    exact TauCeti.UpperHalfPlane.interiorAngle_smul (g i) (P.vertex_ne_vertex_sub_one 0) h01
  set y := Real.exp r
  have hy_pos : 0 < y := Real.exp_pos r
  have hy_gt : 1 < y := Real.one_lt_exp_iff.2 hr_pos
  have hdiv : N / 2 = m := by dsimp only [N]; omega
  have hopp_val : (oppSideIdx N 0).val = m := by
    simp [oppSideIdx_def, hdiv]
  have hopp1_val : (oppSideIdx N 0 + 1).val = m + 1 := by
    simp [oppSideIdx_def, hdiv, Fin.val_add,
      Nat.mod_eq_of_lt (by dsimp only [N]; omega : m + 1 < N)]
  set ψ₀ := Real.pi / 2 - θ / 2
  have hψ₀_pos : 0 < ψ₀ := by dsimp only [ψ₀]; linarith only [hθ_lt, Real.pi_pos]
  have hψ₀_lt : ψ₀ < Real.pi / 2 := by dsimp only [ψ₀]; linarith only [hθ_pos]
  have hmθ : (m : ℝ) * θ = ψ₀ := by
    have hN_cast : (N : ℝ) = 2 * (m : ℝ) + 1 := by dsimp only [N]; push_cast; ring
    have : (2 * (m : ℝ) + 1) * θ = Real.pi := by rw [← hN_cast]; exact hNθ
    dsimp only [ψ₀]; linarith only [this]
  have hm1θ : ((m + 1 : ℕ) : ℝ) * θ = Real.pi - ψ₀ := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hmθ]
    dsimp only [ψ₀]; ring
  have hvm : P.vertex (oppSideIdx N 0) = rotPSL ψ₀ • p₀ := by
    rw [hv_def, hopp_val, hmθ]
  have hvm1 : P.vertex (oppSideIdx N 0 + 1) = rotPSL (-ψ₀) • p₀ := by
    rw [hv_def, hopp1_val, hm1θ, sub_eq_add_neg, rotPSL_add, rotPSL_pi, one_mul]
  have hvm_re_neg : (P.vertex (oppSideIdx N 0)).re < 0 := by
    rw [hvm]; dsimp only [p₀]; rw [rotPSL_mk_re ψ₀ y hy_pos]
    have hcos_p := Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hψ₀_pos], hψ₀_lt⟩
    have hsin_p := Real.sin_pos_of_pos_of_lt_pi hψ₀_pos (by linarith only [hψ₀_lt, Real.pi_pos])
    have hy1 : 1 - y ^ 2 < 0 := by nlinarith only [hy_gt]
    have hD : 0 < Real.cos ψ₀ ^ 2 + y ^ 2 * Real.sin ψ₀ ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hsin_p hcos_p) hy1) hD
  have hvm1_re_eq : (P.vertex (oppSideIdx N 0 + 1)).re = -(P.vertex (oppSideIdx N 0)).re := by
    rw [hvm, hvm1]; dsimp only [p₀]
    rw [rotPSL_mk_re (-ψ₀) y hy_pos, rotPSL_mk_re ψ₀ y hy_pos, Real.sin_neg, Real.cos_neg]
    ring
  have hvm1_im_eq : (P.vertex (oppSideIdx N 0 + 1)).im = (P.vertex (oppSideIdx N 0)).im := by
    rw [hvm, hvm1]; dsimp only [p₀]
    rw [rotPSL_mk_im (-ψ₀) y hy_pos, rotPSL_mk_im ψ₀ y hy_pos, Real.sin_neg, Real.cos_neg]
    ring
  have hvm_re_ne : (P.vertex (oppSideIdx N 0)).re ≠ (P.vertex (oppSideIdx N 0 + 1)).re := by
    linarith only [hvm_re_neg, hvm1_re_eq]
  have hcc_opp : UpperHalfPlane.circleCenter (P.vertex (oppSideIdx N 0))
      (P.vertex (oppSideIdx N 0 + 1)) = 0 := by
    rw [UpperHalfPlane.circleCenter_def]
    have hnsq : Complex.normSq ((P.vertex (oppSideIdx N 0 + 1) : ℂ)) =
        Complex.normSq ((P.vertex (oppSideIdx N 0) : ℂ)) := by
      simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
        hvm1_re_eq, hvm1_im_eq]; ring
    rw [hnsq, sub_self, zero_div]
  set t₀ : ℍ := UpperHalfPlane.mk ⟨0, Real.exp (-a)⟩ (Real.exp_pos (-a))
  have ht₀_nsq : Complex.normSq (t₀ : ℂ) =
      Complex.normSq ((P.vertex (oppSideIdx N 0) : ℂ)) := by
    have ht₀_lhs : Complex.normSq (t₀ : ℂ) = Real.exp (-a) ^ 2 := by
      simp [t₀, Complex.normSq_apply, sq]
    have hvm_rhs : Complex.normSq ((P.vertex (oppSideIdx N 0) : ℂ)) =
        (Real.sin ψ₀ ^ 2 + y ^ 2 * Real.cos ψ₀ ^ 2) /
          (Real.cos ψ₀ ^ 2 + y ^ 2 * Real.sin ψ₀ ^ 2) := by
      rw [hvm]; exact rotPSL_mk_normSq ψ₀ y hy_pos
    rw [ht₀_lhs, hvm_rhs]
    have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      exact h
    have hsc_half : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (θ / 2)
    have hsin_ψ₀ : Real.sin ψ₀ ^ 2 = (1 + Real.cos θ) / 2 := by
      dsimp only [ψ₀]; rw [Real.sin_pi_div_two_sub]; linarith only [hcos2]
    have hcos_ψ₀ : Real.cos ψ₀ ^ 2 = (1 - Real.cos θ) / 2 := by
      dsimp only [ψ₀]; rw [Real.cos_pi_div_two_sub]; linarith only [hcos2, hsc_half]
    have htheta_eq : Real.pi / (2 * (m : ℝ) + 1) = θ := by
      dsimp only [θ, N]; push_cast; ring
    have htanha_theta : Real.tanh a = Real.tanh r * Real.cos θ := by
      rw [← htheta_eq]; exact htanha
    have hden_a : Real.exp a + Real.exp (-a) ≠ 0 :=
      (add_pos (Real.exp_pos a) (Real.exp_pos (-a))).ne'
    have hden_y : y + y⁻¹ ≠ 0 := (add_pos hy_pos (inv_pos.2 hy_pos)).ne'
    have htanha_eq : (Real.exp a - Real.exp (-a)) / (Real.exp a + Real.exp (-a)) =
        ((y - y⁻¹) / (y + y⁻¹)) * Real.cos θ := by
      have ha_t : Real.tanh a = (Real.exp a - Real.exp (-a)) / (Real.exp a + Real.exp (-a)) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀
          (by norm_num : (2 : ℝ) ≠ 0)]
      have hr_t : Real.tanh r = (y - y⁻¹) / (y + y⁻¹) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀
          (by norm_num : (2 : ℝ) ≠ 0)]
        dsimp only [y]; rw [Real.exp_neg]
      rw [← ha_t, ← hr_t]; exact htanha_theta
    have hea_mul : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hθ_pos], hθ_lt⟩
    have hcos_lt : Real.cos θ < 1 := by
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith only [hθ_lt, Real.pi_pos])
      nlinarith only [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin_pos]
    have hD_ψ₀ : Real.cos ψ₀ ^ 2 + y ^ 2 * Real.sin ψ₀ ^ 2 ≠ 0 := by
      rw [hsin_ψ₀, hcos_ψ₀]
      have h1m : 0 < 1 - Real.cos θ := by linarith only [hcos_lt]
      have h1p : 0 < 1 + Real.cos θ := by linarith only [hcos_pos]
      have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy_pos
      positivity
    rw [hsin_ψ₀, hcos_ψ₀] at hD_ψ₀ ⊢
    rw [eq_div_iff hD_ψ₀]
    field_simp [hden_a, hden_y] at htanha_eq
    have htanha_sq : (1 - Real.exp (-a) ^ 2) * (y ^ 2 + 1) =
        (1 + Real.exp (-a) ^ 2) * (y ^ 2 - 1) * Real.cos θ := by
      linear_combination Real.exp (-a) * htanha_eq -
        ((y ^ 2 + 1) - (y ^ 2 - 1) * Real.cos θ) * hea_mul
    linear_combination (-1 / 2 : ℝ) * htanha_sq
  have ht₀_seg : t₀ ∈ geodesicSegment (P.vertex (oppSideIdx N 0))
      (P.vertex (oppSideIdx N 0 + 1)) := by
    set vL := P.vertex (oppSideIdx N 0)
    set vR := P.vertex (oppSideIdx N 0 + 1)
    set gOpp := geodesicBetween vL vR
    set d := dist vL vR
    obtain ⟨s, hs⟩ :=
      (TauCeti.UpperHalfPlane.mem_range_geodesicLine_geodesicBetween_iff_of_re_ne hvm_re_ne t₀).2
        (by rw [hcc_opp, Complex.ofReal_zero, sub_zero, sub_zero]; exact ht₀_nsq)
    have hd_pos : 0 < d := dist_pos.2 fun h ↦ hvm_re_ne (congrArg UpperHalfPlane.re h)
    have hdist_eq : dist vL t₀ = dist vR t₀ := by
      have hcosh : Real.cosh (dist vL t₀) = Real.cosh (dist vR t₀) := by
        rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
        have hvR_re : vR.re = -vL.re := hvm1_re_eq
        have hvR_im : vR.im = vL.im := hvm1_im_eq
        have ht0_re : t₀.re = 0 := rfl
        rw [hvR_re, hvR_im, ht0_re]
        ring
      have habs : |dist vL t₀| = |dist vR t₀| := Real.cosh_le_cosh.1 hcosh.le |>.antisymm
        (Real.cosh_le_cosh.1 hcosh.symm.le)
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at habs
    have hs_abs1 : dist vL t₀ = |s| := by
      conv_lhs => rw [← hs]
      conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero vL vR]
      rw [dist_geodesicLine, zero_sub, abs_neg]
    have hs_abs2 : dist vR t₀ = |d - s| := by
      conv_lhs => rw [← hs]
      conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_dist vL vR]
      rw [dist_geodesicLine]
    have habs_s : |s| = |d - s| := by linarith only [hdist_eq, hs_abs1, hs_abs2]
    have hs_half : s = d / 2 := by
      rcases abs_cases s with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (d - s) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith only [h1, h3, habs_s, hd_pos]
    rw [mem_geodesicSegment_iff]
    exact ⟨s, ⟨by linarith only [hs_half, hd_pos], by linarith only [hs_half, hd_pos]⟩, hs⟩
  have ht₀_ne_left : t₀ ≠ P.vertex (oppSideIdx N 0) := fun h ↦ by
    have hre := congrArg UpperHalfPlane.re h
    rw [show t₀.re = 0 from rfl] at hre; linarith only [hre, hvm_re_neg]
  have ht₀_ne_right : t₀ ≠ P.vertex (oppSideIdx N 0 + 1) := fun h ↦ by
    have hre := congrArg UpperHalfPlane.re h
    rw [show t₀.re = 0 from rfl] at hre; linarith only [hre, hvm_re_neg, hvm1_re_eq]
  have hv0_eq : P.vertex 0 = UpperHalfPlane.mk ⟨0, Real.exp r⟩ (Real.exp_pos r) := by
    rw [hv_def]; simp [rotPSL_zero, p₀]
  have hdist0 : dist (P.vertex 0) t₀ = w := by
    have hv0_line : P.vertex 0 = geodesicLine 1 r := by
      rw [hv0_eq]; apply UpperHalfPlane.coe_injective; rw [geodesicLine_one_apply]
    have ht0_line : t₀ = geodesicLine 1 (-a) := by
      dsimp only [t₀]; apply UpperHalfPlane.coe_injective; rw [geodesicLine_one_apply]
    rw [hv0_line, ht0_line, dist_geodesicLine,
      abs_of_pos (by linarith only [hr_pos, ha_pos] : 0 < r - -a)]
    linarith only [hra]
  have h90_0 : UpperHalfPlane.interiorAngle t₀ (P.vertex 0) (P.vertex (oppSideIdx N 0)) =
      Real.pi / 2 := by
    set d_dil : PSL(2, ℝ) := ↑(dilation a)
    have hd_t₀ : d_dil • t₀ = UpperHalfPlane.I := by
      apply UpperHalfPlane.coe_injective
      dsimp only [d_dil]; rw [dilation_smul_eq]
      apply Complex.ext <;> simp [t₀, ← Real.exp_add]
    have hd_v0 : d_dil • P.vertex 0 = geodesicLine 1 w := by
      apply UpperHalfPlane.coe_injective
      dsimp only [d_dil]; rw [dilation_smul_eq, hv0_eq, geodesicLine_one_apply]
      apply Complex.ext <;> simp [← Real.exp_add, add_comm a r, hra]
    set z' := d_dil • P.vertex (oppSideIdx N 0)
    have hz'_eq : z' = UpperHalfPlane.mk
        ⟨Real.exp a * (P.vertex (oppSideIdx N 0)).re,
         Real.exp a * (P.vertex (oppSideIdx N 0)).im⟩
        (mul_pos (Real.exp_pos a) (P.vertex (oppSideIdx N 0)).im_pos) :=
      dilation_smul_eq a _
    have hz'_re_neg : z'.re < 0 := by
      rw [hz'_eq]; exact mul_neg_of_pos_of_neg (Real.exp_pos a) hvm_re_neg
    have hz'_nsq : Complex.normSq (z' : ℂ) = 1 := by
      rw [hz'_eq, Complex.normSq_apply, UpperHalfPlane.coe_mk]
      have hvm_nsq : (P.vertex (oppSideIdx N 0)).re ^ 2 +
          (P.vertex (oppSideIdx N 0)).im ^ 2 = Real.exp (-a) ^ 2 := by
        have h1 := ht₀_nsq.symm
        simpa [t₀, Complex.normSq_apply, sq] using h1
      have hea : Real.exp a * Real.exp (-a) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (Real.exp a * (P.vertex (oppSideIdx N 0)).re) *
            (Real.exp a * (P.vertex (oppSideIdx N 0)).re) +
            (Real.exp a * (P.vertex (oppSideIdx N 0)).im) *
            (Real.exp a * (P.vertex (oppSideIdx N 0)).im)
          = Real.exp a ^ 2 * ((P.vertex (oppSideIdx N 0)).re ^ 2 +
              (P.vertex (oppSideIdx N 0)).im ^ 2) := by ring
        _ = (Real.exp a * Real.exp (-a)) ^ 2 := by rw [hvm_nsq]; ring
        _ = 1 := by rw [hea, one_pow]
    have hgb_z' : geodesicBetween UpperHalfPlane.I z' = rotPSL (Real.pi / 4) :=
      geodesicBetween_I_of_re_neg_normSq_one hz'_re_neg hz'_nsq
    have ht₀_ne_v0 : t₀ ≠ P.vertex 0 := fun h ↦ by
      have hd0 : dist (P.vertex 0) t₀ = 0 := by rw [h, dist_self]
      linarith only [hw, hdist0, hd0]
    have habs_pi : |(Real.pi / 4)| ≤ Real.pi / 2 := by
      rw [abs_of_pos (by positivity)]; linarith only [Real.pi_pos]
    rw [← TauCeti.UpperHalfPlane.interiorAngle_smul d_dil ht₀_ne_v0 ht₀_ne_left,
      hd_t₀, hd_v0, UpperHalfPlane.interiorAngle_def,
      geodesicBetween_I_geodesicLine_one hw, hgb_z']
    dsimp only [rotPSL]
    rw [geodesicAngle_one_rotation habs_pi, abs_of_pos (by positivity)]
    ring
  have hord : P.IsOrdinaryReduced w := by
    rw [isOrdinaryReduced_iff]
    refine ⟨hw, ⟨m, rfl⟩, fun i ↦ ?_⟩
    have ht₀_ne_v0 : t₀ ≠ P.vertex 0 := fun h ↦ hw.ne' (by rw [← hdist0, h, dist_self])
    have hopp : oppSideIdx N i = i + oppSideIdx N 0 := by simp [oppSideIdx_def, zero_add]
    have hv_i : ∀ j : Fin N, P.vertex (i + j) = g i • P.vertex j := fun j ↦ hv_shift i j
    have hvi0 : P.vertex i = g i • P.vertex 0 := by simpa using hv_i 0
    refine ⟨g i • t₀, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hopp, P.side_def, hv_i, add_assoc, hv_i, ← smul_geodesicSegment]
      exact Set.smul_mem_smul_set ht₀_seg
    · rw [hopp, hv_i]
      exact (MulAction.injective (g i)).ne ht₀_ne_left
    · rw [hopp, add_assoc, hv_i]
      exact (MulAction.injective (g i)).ne ht₀_ne_right
    · rw [hvi0, hopp, hv_i,
        TauCeti.UpperHalfPlane.interiorAngle_smul (g i) ht₀_ne_v0 ht₀_ne_left]
      exact h90_0
    · rw [hvi0, (isometry_smul ℍ (g i)).dist_eq]
      exact hdist0
  rw [isRegularOddPolygon_iff]
  exact ⟨hord, hside_eq, hang_eq⟩

/-- **Existence of regular odd hyperbolic polygons of thickness `w`** (`main.tex`, Theorem 4.2,
lines 286–302, and Corollary 4.3, lines 356–373): for every odd `n ≥ 3` and every `w > 0`, there
exists a regular odd compact convex hyperbolic `n`-gon of thickness `w`. -/
theorem exists_isRegularOddPolygon {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn3 : 3 ≤ n)
    {w : ℝ} (hw : 0 < w) :
    ∃ P : CompactConvexPolygon n, IsRegularOddPolygon P w := by
  obtain ⟨m, rfl⟩ := hn_odd
  have hm1 : 1 ≤ m := by omega
  obtain ⟨r, a, hr_pos, ha_pos, hra, htanha⟩ := exists_radius_of_width m hm1 hw
  exact ⟨_, regularOddPolygon_isOrdinaryReduced m hm1 hw hr_pos ha_pos hra htanha⟩

end Papers.arxiv_2403_11360
