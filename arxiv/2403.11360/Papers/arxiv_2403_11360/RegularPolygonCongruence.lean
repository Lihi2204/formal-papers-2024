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

public import Papers.arxiv_2403_11360.RegularPolygon
import PaperLib.Geometry.Hyperbolic.GeodesicReflection
import Mathlib.Topology.Order.IntermediateValue

/-!
# Butterfly Angles and Area of Regular Odd Hyperbolic Polygons

Proves the butterfly angle and area formulas for regular odd hyperbolic `n`-gons `\widetilde{R}`
needed in Section 4 (Theorem 4.2, and Corollary 4.3) of Ádám Sagmeister,
*On the area of ordinary hyperbolic reduced polygons* (`arXiv:2403.11360v2`):
1. `IsRegularOddPolygon.butterflyAnglePhi_eq`: every butterfly angle `φ_i` of a regular odd `n`-gon
   equals `π / n`.
2. `IsRegularOddPolygon.area_eq`: explicit area formula
   `area(P) = (n - 2) π - 2 n F_w(π / n)` for a regular odd `n`-gon of thickness `w`.

## Main declarations

* `Papers.arxiv_2403_11360.IsRegularOddPolygon.butterflyAnglePhi_eq`
* `Papers.arxiv_2403_11360.IsRegularOddPolygon.area_eq`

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

/-! ### Modular Index & Segment Helpers -/

private lemma halfPlane_trichotomy (g : PSL(2, ℝ)) (z : ℍ) :
    z ∈ leftHalfPlane g ∨ z ∈ Set.range (geodesicLine g) ∨ z ∈ rightHalfPlane g := by
  rcases lt_trichotomy (g⁻¹ • z).re 0 with hlt | heq | hgt
  · exact Or.inl ((mem_leftHalfPlane_iff g z).2 hlt)
  · exact Or.inr (Or.inl ((mem_range_geodesicLine_iff g z).2 heq))
  · exact Or.inr (Or.inr ((mem_rightHalfPlane_iff g z).2 hgt))

private def modIdx (n : ℕ) [NeZero n] (m : ℕ) : Fin n :=
  ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩

private lemma modIdx_zero (n : ℕ) [NeZero n] : modIdx n 0 = 0 :=
  Fin.ext (Nat.zero_mod n)

private lemma modIdx_succ (n : ℕ) [NeZero n] (m : ℕ) :
    modIdx n (m + 1) = modIdx n m + 1 := by
  ext; simp [modIdx, Fin.val_add, Nat.add_mod]

private lemma modIdx_val {n : ℕ} [NeZero n] (i : Fin n) : modIdx n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma modIdx_self (n : ℕ) [NeZero n] : modIdx n n = 0 :=
  Fin.ext (Nat.mod_self n)

private lemma eq_of_mem_geodesicSegment_of_dist_left_eq {A B X Y : ℍ}
    (hX : X ∈ geodesicSegment A B) (hY : Y ∈ geodesicSegment A B)
    (hd : dist A X = dist A Y) : X = Y := by
  rw [mem_geodesicSegment_iff] at hX hY
  obtain ⟨s₁, hs₁, rfl⟩ := hX
  obtain ⟨s₂, hs₂, rfl⟩ := hY
  have hd₁ : dist A (geodesicLine (geodesicBetween A B) s₁) = s₁ := by
    conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero A B]
    rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs₁.1]
  have hd₂ : dist A (geodesicLine (geodesicBetween A B) s₂) = s₂ := by
    conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero A B]
    rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs₂.1]
  rw [hd₁, hd₂] at hd
  rw [hd]

private lemma coe_rotation_smul_mk (θ y : ℝ) (hy0 : 0 < y) :
    (((rotation θ : SL(2, ℝ)) • UpperHalfPlane.mk ⟨0, y⟩ hy0 : ℍ) : ℂ) =
      ((Real.sin θ : ℂ) + Complex.I * y * Real.cos θ) /
        ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.algebraMap_self_apply, Complex.ofReal_neg]
  rw [show (⟨0, y⟩ : ℂ) = Complex.I * y by simp [Complex.ext_iff]]; congr 1 <;> ring

private lemma normSq_rotation_den (θ y : ℝ) :
    Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) =
      Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma rotation_smul_exp_re_zero_iff {θ y : ℝ} (hy1 : 1 < y) (hy0 : 0 < y) :
    ((rotation θ : SL(2, ℝ)) • UpperHalfPlane.mk ⟨0, y⟩ hy0).re = 0 ↔
      Real.sin θ * Real.cos θ = 0 := by
  have hD : 0 < Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
    rcases eq_or_ne (Real.sin θ) 0 with hs | hs
    · have hc : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [hc, hs]; norm_num
    · nlinarith [sq_pos_of_ne_zero hs, sq_pos_of_pos hy0, sq_nonneg (Real.cos θ)]
  rw [← UpperHalfPlane.coe_re, coe_rotation_smul_mk, Complex.div_re, normSq_rotation_den,
    ← add_div]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, mul_zero, zero_add, add_zero, sub_zero]
  rw [div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by linear_combination (1 - y ^ 2) * h)⟩
  have hnum0 : Real.sin θ * Real.cos θ * (1 - y ^ 2) = 0 := by
    have h1 := h.resolve_right hD.ne'; linarith
  rcases mul_eq_zero.1 hnum0 with hsc | hy_eq
  · exact hsc
  · nlinarith

private lemma psl_eq_one_of_fix_two {q : PSL(2, ℝ)} {A B : ℍ} (hAB : A ≠ B)
    (hA : q • A = A) (hB : q • B = B) : q = 1 := by
  let g := geodesicBetween A B
  let h : PSL(2, ℝ) := g⁻¹ * q * g
  have hgI : g⁻¹ • A = UpperHalfPlane.I := inv_geodesicBetween_smul_left A B
  have hgB : g⁻¹ • B = geodesicLine 1 (dist A B) := inv_geodesicBetween_smul_right A B
  have hhI : h • UpperHalfPlane.I = UpperHalfPlane.I := by
    simp only [h, mul_smul]
    rw [← geodesicLine_zero, geodesicLine_geodesicBetween_zero, hA, hgI]
  have hhB : h • geodesicLine 1 (dist A B) = geodesicLine 1 (dist A B) := by
    have hqB : q • (g • geodesicLine 1 (dist A B)) = g • geodesicLine 1 (dist A B) := by
      rw [smul_geodesicLine, mul_one, geodesicLine_geodesicBetween_dist]; exact hB
    simp only [h, mul_smul]
    rw [hqB, inv_smul_smul]
  obtain ⟨θ, hθ_le, hθ⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I hhI
  have hy_gt : 1 < Real.exp (dist A B) := Real.one_lt_exp_iff.2 (dist_pos.2 hAB)
  have hrot_fix : (rotation θ : SL(2, ℝ)) •
      UpperHalfPlane.mk ⟨0, Real.exp (dist A B)⟩ (Real.exp_pos _) =
      UpperHalfPlane.mk ⟨0, Real.exp (dist A B)⟩ (Real.exp_pos _) := by
    have h1 := hhB
    rw [hθ, geodesicLine_def, UpperHalfPlane.pslMk_smul, one_smul] at h1
    exact h1
  have hre0 : ((rotation θ : SL(2, ℝ)) •
      UpperHalfPlane.mk ⟨0, Real.exp (dist A B)⟩ (Real.exp_pos _)).re = 0 := by
    rw [hrot_fix]; rfl
  have hsc0 := (rotation_smul_exp_re_zero_iff hy_gt (Real.exp_pos _)).1 hre0
  have hsin0 : Real.sin θ = 0 := by
    rcases mul_eq_zero.1 hsc0 with hs | hc
    · exact hs
    · exfalso
      set y := Real.exp (dist A B)
      have hcos_sq : Real.cos θ ^ 2 = 0 := by rw [hc]; ring
      have hsin_sq : Real.sin θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      have hD : 0 < Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
        rw [hcos_sq, hsin_sq]; nlinarith [Real.exp_pos (dist A B)]
      have hrot_im : ((rotation θ : SL(2, ℝ)) •
          UpperHalfPlane.mk ⟨0, y⟩ (Real.exp_pos _)).im = y := by
        rw [hrot_fix]; rfl
      rw [← UpperHalfPlane.coe_im, coe_rotation_smul_mk, Complex.div_im, normSq_rotation_den,
        ← sub_div] at hrot_im
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hrot_im
      have hmul := (div_eq_iff hD.ne').1 hrot_im
      nlinarith [hy_gt]
  have hθ0 : θ = 0 := by
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · have := Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [Real.pi_pos, (abs_le.1 hθ_le).1])
      linarith
    · have := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos, (abs_le.1 hθ_le).2])
      linarith
  have hrot0 : rotation (0 : ℝ) = 1 := by
    apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
  have hh1 : h = 1 := by
    rw [hθ, hθ0, hrot0]; norm_cast
  calc q = g * h * g⁻¹ := by simp [h, mul_assoc]
    _ = 1 := by rw [hh1, mul_one, mul_inv_cancel]

private lemma orthogonal_projection_unique {A B X T₁ T₂ : ℍ}
    (hT₁ : T₁ ∈ geodesicSegment A B) (hT₂ : T₂ ∈ geodesicSegment A B)
    (hXT₁ : X ≠ T₁) (hXT₂ : X ≠ T₂) (hT₁B : T₁ ≠ B) (hT₂B : T₂ ≠ B)
    (h90₁ : UpperHalfPlane.interiorAngle T₁ X B = Real.pi / 2)
    (h90₂ : UpperHalfPlane.interiorAngle T₂ X B = Real.pi / 2) : T₁ = T₂ := by
  by_contra hne
  rw [mem_geodesicSegment_iff] at hT₁ hT₂
  obtain ⟨s₁, hs₁, rfl⟩ := hT₁
  obtain ⟨s₂, hs₂, rfl⟩ := hT₂
  set g := geodesicBetween A B
  set d := dist A B
  have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg (geodesicLine g) h)
  have h_order : ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → u₁ < u₂ → u₂ < d →
      X ≠ geodesicLine g u₁ → X ≠ geodesicLine g u₂ →
      UpperHalfPlane.interiorAngle (geodesicLine g u₁) X B = Real.pi / 2 →
      UpperHalfPlane.interiorAngle (geodesicLine g u₂) X B = Real.pi / 2 →
      False := by
    intro u₁ u₂ hu₁0 hlt hu₂d hXu₁ hXu₂ ha1 ha2
    have hgb₁ : geodesicBetween (geodesicLine g u₁) B =
        geodesicBetween (geodesicLine g u₁) (geodesicLine g u₂) := by
      conv_lhs => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [geodesicBetween_geodesicLine_of_lt g (lt_trans hlt hu₂d),
        geodesicBetween_geodesicLine_of_lt g hlt]
    have ha12 : UpperHalfPlane.interiorAngle (geodesicLine g u₁) X (geodesicLine g u₂) =
        Real.pi / 2 := by
      rw [UpperHalfPlane.interiorAngle_def, ← hgb₁, ← UpperHalfPlane.interiorAngle_def]; exact ha1
    have hu_ne : geodesicLine g u₁ ≠ geodesicLine g u₂ := fun h ↦ by
      have hd0 : dist (geodesicLine g u₁) (geodesicLine g u₂) = 0 := by rw [h, dist_self]
      rw [dist_geodesicLine] at hd0; linarith [abs_eq_zero.1 hd0]
    have hu₁B : geodesicLine g u₁ ≠ B := fun h ↦ by
      have hd0 : dist (geodesicLine g u₁) B = 0 := by rw [h, dist_self]
      conv_lhs at hd0 => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [dist_geodesicLine] at hd0; linarith [abs_eq_zero.1 hd0]
    have hu₂B : geodesicLine g u₂ ≠ B := fun h ↦ by
      have hd0 : dist (geodesicLine g u₂) B = 0 := by rw [h, dist_self]
      conv_lhs at hd0 => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [dist_geodesicLine] at hd0; linarith [abs_eq_zero.1 hd0]
    have hc1 := rightTriangle_cosh_hypotenuse hXu₁.symm hu_ne ha12
    have hc2 := rightTriangle_cosh_hypotenuse hXu₂.symm hu₂B ha2
    have hc1B := rightTriangle_cosh_hypotenuse hXu₁.symm hu₁B ha1
    have hd12 : dist (geodesicLine g u₁) (geodesicLine g u₂) = u₂ - u₁ := by
      rw [dist_geodesicLine, abs_of_neg (sub_neg.2 hlt), neg_sub]
    have hd2B : dist (geodesicLine g u₂) B = d - u₂ := by
      conv_lhs => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [dist_geodesicLine, abs_of_neg (sub_neg.2 hu₂d), neg_sub]
    have hd1B : dist (geodesicLine g u₁) B = (u₂ - u₁) + (d - u₂) := by
      conv_lhs => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [dist_geodesicLine, abs_of_neg (sub_neg.2 (lt_trans hlt hu₂d)), neg_sub]; ring
    rw [dist_comm (geodesicLine g u₂) X, hc1, hd12, hd2B] at hc2
    rw [hc2, hd1B, Real.cosh_add] at hc1B
    have hsinh1 : 0 < Real.sinh (u₂ - u₁) := Real.sinh_pos_iff.2 (sub_pos.2 hlt)
    have hsinh2 : 0 < Real.sinh (d - u₂) := Real.sinh_pos_iff.2 (sub_pos.2 hu₂d)
    have hcoshX : 0 < Real.cosh (dist (geodesicLine g u₁) X) := Real.cosh_pos _
    nlinarith [mul_pos hsinh1 hsinh2]
  have hs₁_lt : s₁ < d := lt_of_le_of_ne hs₁.2 fun htop ↦
    hT₁B (htop ▸ geodesicLine_geodesicBetween_dist A B)
  have hs₂_lt : s₂ < d := lt_of_le_of_ne hs₂.2 fun htop ↦
    hT₂B (htop ▸ geodesicLine_geodesicBetween_dist A B)
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · exact h_order hs₁.1 hlt hs₂_lt hXT₁ hXT₂ h90₁ h90₂
  · exact h_order hs₂.1 hgt hs₁_lt hXT₂ hXT₁ h90₂ h90₁

private lemma cyclicShift_oppProj_and_diagInter {n : ℕ} [NeZero n]
    {P : CompactConvexPolygon n} {w : ℝ} (hord : P.IsOrdinaryReduced w)
    {g : PSL(2, ℝ)} (hg : ∀ i : Fin n, g • P.vertex i = P.vertex (i + 1)) :
    (∀ (r : ℕ) (i : Fin n), (g ^ r) • oppProj P hord i = oppProj P hord (i + modIdx n r)) ∧
    (∀ (r : ℕ) (i : Fin n),
      (g ^ r) • diagInter P hord i = diagInter P hord (i + modIdx n r)) := by
  have hopp_step : ∀ k : Fin n, g • oppProj P hord k = oppProj P hord (k + 1) := by
    intro k
    have hopp_idx : oppSideIdx n (k + 1) = oppSideIdx n k + 1 := by
      simp only [oppSideIdx_def]; abel_nf
    have hseg := oppProj_mem_side P hord k; rw [P.side_def] at hseg
    have hseg' := oppProj_mem_side P hord (k + 1); rw [P.side_def] at hseg'
    have h90 : UpperHalfPlane.interiorAngle (g • oppProj P hord k)
        (P.vertex (k + 1)) (P.vertex (oppSideIdx n (k + 1) + 1)) = Real.pi / 2 := by
      rw [hopp_idx, ← hg k, ← hg (oppSideIdx n k + 1),
        TauCeti.UpperHalfPlane.interiorAngle_smul g (oppProj_ne_vertex P hord k)
          (oppProj_ne_right P hord k)]
      exact interiorAngle_oppProj_right P hord k
    refine orthogonal_projection_unique
      (by rw [hopp_idx, ← hg (oppSideIdx n k), ← hg (oppSideIdx n k + 1), ← smul_geodesicSegment]
          exact Set.smul_mem_smul_set hseg) hseg'
      (by rw [← hg k]; exact (MulAction.injective g).ne (oppProj_ne_vertex P hord k).symm)
      (oppProj_ne_vertex P hord (k + 1)).symm
      (by rw [hopp_idx, ← hg (oppSideIdx n k + 1)]
          exact (MulAction.injective g).ne (oppProj_ne_right P hord k))
      (oppProj_ne_right P hord (k + 1))
      h90 (interiorAngle_oppProj_right P hord (k + 1))
  have hdiag_step : ∀ k : Fin n, g • diagInter P hord k = diagInter P hord (k + 1) := by
    intro k
    refine (existsUnique_diagInter P hord (k + 1)).unique ⟨?_, ?_⟩
      ⟨diagInter_mem_leftSeg P hord (k + 1), diagInter_mem_rightSeg P hord (k + 1)⟩
    · rw [← hg k, ← hopp_step k, ← smul_geodesicSegment]
      exact Set.smul_mem_smul_set (diagInter_mem_leftSeg P hord k)
    · have hopp_idx : oppSideIdx n (k + 1) + 1 = oppSideIdx n k + 1 + 1 := by
        simp only [oppSideIdx_def]; abel_nf
      rw [hopp_idx, ← hg (oppSideIdx n k + 1), ← hopp_step (oppSideIdx n k + 1),
        ← smul_geodesicSegment]
      exact Set.smul_mem_smul_set (diagInter_mem_rightSeg P hord k)
  refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
  · induction r with
    | zero => intro i; simp [modIdx_zero]
    | succ r ih => intro i; rw [pow_succ', mul_smul, ih, hopp_step, modIdx_succ, add_assoc]
  · induction r with
    | zero => intro i; simp [modIdx_zero]
    | succ r ih => intro i; rw [pow_succ', mul_smul, ih, hdiag_step, modIdx_succ, add_assoc]

/-! ### Butterfly Angles and Area of Regular Odd Polygons -/

/-- Every butterfly angle `φ_i` of a regular odd hyperbolic `n`-gon equals `π / n`
(`main.tex`, Theorem 4.2, lines 298–302). -/
theorem IsRegularOddPolygon.butterflyAnglePhi_eq {n : ℕ} [NeZero n]
    {P : CompactConvexPolygon n} {w : ℝ} (hreg : IsRegularOddPolygon P w) (i : Fin n) :
    butterflyAnglePhi P ((isRegularOddPolygon_iff P w).1 hreg).1 i = Real.pi / n := by
  have hord : P.IsOrdinaryReduced w := ((isRegularOddPolygon_iff P w).1 hreg).1
  rw [hreg.butterflyAnglePhi_const i]
  set φ₀ := butterflyAnglePhi P hord 0
  have hφ_pos : 0 < φ₀ := (butterflyAnglePhi_mem_Ioo P hord 0).1
  have hφ_upper : (n : ℝ) * φ₀ ≤ Real.pi := by
    have hsum := sum_butterflyAnglePhi_le_pi P hord
    simp_rw [hreg.butterflyAnglePhi_const] at hsum
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  obtain ⟨g, hg⟩ := hreg.exists_cyclicShift_psl
  obtain ⟨hopp_pow, hdiag_pow⟩ := cyclicShift_oppProj_and_diagInter hord hg
  have hg_pow : ∀ (r : ℕ) (k : Fin n), (g ^ r) • P.vertex k = P.vertex (k + modIdx n r) := by
    intro r
    induction r with
    | zero => intro k; simp [modIdx_zero]
    | succ r ih => intro k; rw [pow_succ', mul_smul, ih, hg, modIdx_succ, add_assoc]
  have hgn : g ^ n = 1 := by
    refine psl_eq_one_of_fix_two (P.vertex_ne_vertex_add_one 0) ?_ ?_
    · rw [hg_pow, modIdx_self, add_zero]
    · rw [hg_pow, modIdx_self, add_zero]
  obtain ⟨m, hn_eq⟩ := hord.odd
  have hm : 1 ≤ m := by have := P.three_le; omega
  let k₀ := oppSideIdx n 0
  have hk₀_val : k₀ = modIdx n m := by
    ext; simp [k₀, oppSideIdx_def, modIdx, hn_eq, show (2 * m + 1) / 2 = m by omega,
      Nat.mod_eq_of_lt (by omega : m < 2 * m + 1)]
  have hk₀_opp : oppSideIdx n k₀ + 1 = 0 := by
    have hopp_idx : oppSideIdx n k₀ + 1 = oppSideIdx n (k₀ + 1) := by
      simp only [oppSideIdx_def]; abel_nf
    rw [hopp_idx]
    exact oppSideIdx_oppSideIdx_add_one hord.odd 0
  have hgm_0 : (g ^ m) • P.vertex 0 = P.vertex k₀ := by
    rw [hg_pow, zero_add, ← hk₀_val]
  have hgm_O : (g ^ m) • diagInter P hord 0 = diagInter P hord k₀ := by
    rw [hdiag_pow, zero_add, ← hk₀_val]
  have hO_eq : diagInter P hord k₀ = diagInter P hord 0 := by
    have hmem_r : diagInter P hord k₀ ∈
        geodesicSegment (P.vertex 0) (oppProj P hord 0) := by
      have h := diagInter_mem_rightSeg P hord k₀
      rwa [hk₀_opp] at h
    have hd_eq : dist (P.vertex 0) (diagInter P hord k₀) =
        dist (P.vertex 0) (diagInter P hord 0) := by
      calc dist (P.vertex 0) (diagInter P hord k₀)
          = dist (P.vertex (oppSideIdx n k₀ + 1)) (diagInter P hord k₀) := by rw [hk₀_opp]
        _ = dist (P.vertex k₀) (diagInter P hord k₀) := (dist_vertex_diagInter_eq P hord k₀).symm
        _ = dist ((g ^ m) • P.vertex 0) ((g ^ m) • diagInter P hord 0) := by rw [hgm_0, hgm_O]
        _ = dist (P.vertex 0) (diagInter P hord 0) := (isometry_smul ℍ (g ^ m)).dist_eq _ _
    exact eq_of_mem_geodesicSegment_of_dist_left_eq hmem_r (diagInter_mem_leftSeg P hord 0) hd_eq
  set O := diagInter P hord 0
  have hgm_fix : (g ^ m) • O = O := hgm_O.trans hO_eq
  have hgn_fix : (g ^ n) • O = O := by rw [hgn, one_smul]
  have hg_fix : g • O = O := by
    have h2m1 : g ^ n = g * (g ^ m * g ^ m) := by
      rw [← pow_add, ← pow_succ', hn_eq]
      congr 1; omega
    have h1 := hgn_fix
    rw [h2m1, mul_smul, mul_smul, hgm_fix, hgm_fix] at h1
    exact h1
  let j := k₀ + 1
  have hj_opp : oppSideIdx n j = 0 := oppSideIdx_oppSideIdx_add_one hord.odd 0
  have hO_ne_v0 : O ≠ P.vertex 0 := (diagInter_ne_endpoints P hord 0).1
  have hO_ne_vj : O ≠ P.vertex j := (diagInter_ne_endpoints P hord 0).2.2.1
  have hO_ne_tj : O ≠ oppProj P hord j := (diagInter_ne_endpoints P hord 0).2.2.2
  have hgm1_0 : (g ^ (m + 1)) • P.vertex 0 = P.vertex j := by
    rw [hg_pow, zero_add, modIdx_succ, ← hk₀_val]
  have hgm1_j : (g ^ (m + 1)) • P.vertex j = P.vertex 1 := by
    have hmod_add : ∀ a b : ℕ, modIdx n a + modIdx n b = modIdx n (a + b) :=
      fun a b ↦ Fin.ext (Nat.add_mod a b n).symm
    have h1_mod : modIdx n 1 = 1 := by
      ext; simp [modIdx, Nat.mod_eq_of_lt (by have := P.three_le; omega : 1 < n)]
    dsimp only [j]
    rw [hg_pow, hk₀_val, ← modIdx_succ, hmod_add,
      show m + 1 + (m + 1) = n + 1 by omega, modIdx_succ, modIdx_self, zero_add]
  have hgm1_t0 : (g ^ (m + 1)) • oppProj P hord 0 = oppProj P hord j := by
    rw [hopp_pow, zero_add, modIdx_succ, ← hk₀_val]
  have hseg_side0 : oppProj P hord j ∈ geodesicSegment (P.vertex 0) (P.vertex 1) := by
    have hs := oppProj_mem_side P hord j
    rw [P.side_def, hj_opp, zero_add] at hs
    exact hs
  have hO_angle_split : UpperHalfPlane.interiorAngle O (P.vertex 0) (P.vertex 1) =
      UpperHalfPlane.interiorAngle O (P.vertex 0) (oppProj P hord j) +
      UpperHalfPlane.interiorAngle O (oppProj P hord j) (P.vertex 1) := by
    obtain ⟨s₀, hs₀, hline₀⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_leftSeg P hord 0)
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h0 ↦
      hO_ne_v0 ((geodesicLine_geodesicBetween_zero _ _).symm.trans (h0 ▸ hline₀)).symm
    have hgb_O_v0 : geodesicBetween O (P.vertex 0) =
        geodesicBetween (P.vertex 0) (oppProj P hord 0) * ↑(dilation s₀) * pslS := by
      set g₀ := geodesicBetween (P.vertex 0) (oppProj P hord 0)
      have hO_eq_s0 : O = geodesicLine g₀ s₀ := hline₀.symm
      have hv0_eq_0 : P.vertex 0 = geodesicLine g₀ 0 :=
        (geodesicLine_geodesicBetween_zero _ _).symm
      have hne_0s0 : geodesicLine g₀ 0 ≠ geodesicLine g₀ s₀ := by
        rw [← hv0_eq_0, ← hO_eq_s0]; exact hO_ne_v0.symm
      rw [hO_eq_s0, hv0_eq_0, geodesicBetween_swap hne_0s0,
        geodesicBetween_geodesicLine_of_lt g₀ hs₀_pos, dilation_zero]
      norm_cast
      simp [dist_geodesicLine, abs_of_nonneg hs₀.1]
    have hleft_gO : leftHalfPlane (geodesicBetween O (P.vertex 0)) =
        rightHalfPlane (geodesicBetween (P.vertex 0) (oppProj P hord 0)) := by
      rw [hgb_O_v0, leftHalfPlane_mul_pslS]
      have h1 : rightHalfPlane (geodesicBetween (P.vertex 0) (oppProj P hord 0) * ↑(dilation s₀)) =
          rightHalfPlane (geodesicBetween
            (geodesicLine (geodesicBetween (P.vertex 0) (oppProj P hord 0)) s₀)
            (geodesicLine (geodesicBetween (P.vertex 0) (oppProj P hord 0)) (s₀ + 1))) := by
        rw [geodesicBetween_geodesicLine_of_lt _ (lt_add_of_pos_right s₀ zero_lt_one)]
      rw [h1,
        rightHalfPlane_geodesicBetween_geodesicLine_of_lt _ (lt_add_of_pos_right s₀ zero_lt_one)]
    have h_tj_left : oppProj P hord j ∈ leftHalfPlane (geodesicBetween O (P.vertex 0)) := by
      rw [hleft_gO]
      exact oppProj_next_mem_rightHalfPlane_projLine P hord 0
    have h_v1_left : P.vertex 1 ∈ leftHalfPlane (geodesicBetween O (P.vertex 0)) := by
      rw [hleft_gO]
      have h_ne1 : oppProj P hord j ≠ P.vertex 1 := by
        have hne := oppProj_ne_right P hord j
        dsimp only [j] at hne ⊢
        rwa [hj_opp, zero_add] at hne
      obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 hseg_side0
      have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦ by
        have hne := oppProj_ne_left P hord j; dsimp only [j] at hne ⊢; rw [hj_opp] at hne
        exact hne ((geodesicLine_geodesicBetween_zero _ _).symm.trans (h0 ▸ hline)).symm
      have hs_lt : s < dist (P.vertex 0) (P.vertex 1) := lt_of_le_of_ne hs.2 fun htop ↦
        h_ne1 ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
      have h_on_r : geodesicLine (geodesicBetween (P.vertex 0) (P.vertex 1)) s ∈
          rightHalfPlane (geodesicBetween (P.vertex 0) (oppProj P hord 0)) := by
        rw [hline]; exact oppProj_next_mem_rightHalfPlane_projLine P hord 0
      by_contra hnotR
      have hcl_L : P.vertex 1 ∈
          closure (leftHalfPlane (geodesicBetween (P.vertex 0) (oppProj P hord 0))) := by
        rcases halfPlane_trichotomy (geodesicBetween (P.vertex 0) (oppProj P hord 0))
            (P.vertex 1) with hl | hrg | hr
        · exact subset_closure hl
        · rw [closure_leftHalfPlane]; exact Or.inr hrg
        · exact absurd hr hnotR
      have h0_cl : geodesicLine (geodesicBetween (P.vertex 0) (P.vertex 1)) 0 ∈
          closure (leftHalfPlane (geodesicBetween (P.vertex 0) (oppProj P hord 0))) := by
        rw [geodesicLine_geodesicBetween_zero, closure_leftHalfPlane]
        exact Or.inr (mem_range_geodesicLine_geodesicBetween_left _ _)
      have hd_cl : geodesicLine (geodesicBetween (P.vertex 0) (P.vertex 1))
          (dist (P.vertex 0) (P.vertex 1)) ∈
          closure (leftHalfPlane (geodesicBetween (P.vertex 0) (oppProj P hord 0))) := by
        rw [geodesicLine_geodesicBetween_dist]; exact hcl_L
      have h_not_line : Set.range (geodesicLine (geodesicBetween (P.vertex 0) (P.vertex 1))) ≠
          Set.range (geodesicLine (geodesicBetween (P.vertex 0) (oppProj P hord 0))) := fun hreq ↦
        notMem_range_geodesicLine_of_mem_leftHalfPlane
          (by rw [leftHalfPlane_mul_pslS]; exact oppProj_next_mem_rightHalfPlane_projLine P hord 0)
          (by rw [range_geodesicLine_mul_pslS, ← hreq]
              exact geodesicSegment_subset_range_geodesicLine _ _ hseg_side0)
      have h_in_L :=
        geodesicLine_mem_leftHalfPlane_of_mem_closure hs_pos hs_lt h0_cl hd_cl h_not_line
      have hre_lt := (mem_leftHalfPlane_iff _ _).1 h_in_L
      have hre_gt := (mem_rightHalfPlane_iff _ _).1 h_on_r
      linarith
    have h_v1_left_C : P.vertex 1 ∈ leftHalfPlane (geodesicBetween O (oppProj P hord j)) := by
      have h1 : P.vertex 1 ∈ leftHalfPlane (geodesicBetween (P.vertex j) (oppProj P hord j)) := by
        have hl := oppVertex_next_mem_leftHalfPlane_projLine P hord j
        rw [hj_opp, zero_add] at hl; exact hl
      obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_rightSeg P hord 0)
      have hs_lt : s < dist (P.vertex j) (oppProj P hord j) := lt_of_le_of_ne hs.2 fun htop ↦
        hO_ne_tj ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
      have hO_eq_s : O = geodesicLine (geodesicBetween (P.vertex j) (oppProj P hord j)) s :=
        hline.symm
      have hleft_eq : leftHalfPlane (geodesicBetween O (oppProj P hord j)) =
          leftHalfPlane (geodesicBetween (P.vertex j) (oppProj P hord j)) := by
        rw [hO_eq_s]
        conv_lhs =>
          arg 1; arg 2; rw [← geodesicLine_geodesicBetween_dist (P.vertex j) (oppProj P hord j)]
        exact leftHalfPlane_geodesicBetween_geodesicLine_of_lt _ hs_lt
      rwa [hleft_eq]
    exact TauCeti.UpperHalfPlane.interiorAngle_add h_tj_left h_v1_left h_v1_left_C
  have h_ang_right : UpperHalfPlane.interiorAngle O (oppProj P hord j) (P.vertex 1) = φ₀ := by
    have hd_legs : dist (oppProj P hord j) (P.vertex 0) = dist (oppProj P hord j) (P.vertex 1) := by
      calc dist (oppProj P hord j) (P.vertex 0)
          = dist (oppProj P hord 0) (P.vertex j) := (dist_oppProj_oppVertex_eq P hord 0).symm
        _ = dist ((g ^ (m + 1)) • oppProj P hord 0) ((g ^ (m + 1)) • P.vertex j) :=
            ((isometry_smul ℍ (g ^ (m + 1))).dist_eq _ _).symm
        _ = dist (oppProj P hord j) (P.vertex 1) := by rw [hgm1_t0, hgm1_j]
    have hgb_O_vj : geodesicBetween (oppProj P hord j) O =
        geodesicBetween (oppProj P hord j) (P.vertex j) := by
      obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_rightSeg P hord 0)
      have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦
        hO_ne_vj ((geodesicLine_geodesicBetween_zero _ _).symm.trans (h0 ▸ hline)).symm
      have hs_lt : s < dist (P.vertex j) (oppProj P hord j) := lt_of_le_of_ne hs.2 fun htop ↦
        hO_ne_tj ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
      set g' := geodesicBetween (P.vertex j) (oppProj P hord j)
      set d' := dist (P.vertex j) (oppProj P hord j)
      have hO_eq_s : O = geodesicLine g' s := hline.symm
      have htj_eq_d : oppProj P hord j = geodesicLine g' d' :=
        (geodesicLine_geodesicBetween_dist _ _).symm
      have hvj_eq_0 : P.vertex j = geodesicLine g' 0 :=
        (geodesicLine_geodesicBetween_zero _ _).symm
      have hne_sd : geodesicLine g' s ≠ geodesicLine g' d' := by
        rw [← hO_eq_s, ← htj_eq_d]; exact hO_ne_tj
      have hne_0d : geodesicLine g' 0 ≠ geodesicLine g' d' := by
        rw [← hvj_eq_0, ← htj_eq_d]; exact (oppProj_ne_vertex P hord j).symm
      rw [hO_eq_s, htj_eq_d, hvj_eq_0]
      conv_lhs => rw [geodesicBetween_swap hne_sd]
      conv_rhs => rw [geodesicBetween_swap hne_0d]
      rw [geodesicBetween_geodesicLine_of_lt g' hs_lt,
        geodesicBetween_geodesicLine_of_lt g' (lt_trans hs_pos hs_lt),
        dist_geodesicLine, dist_geodesicLine,
        abs_of_neg (sub_neg.2 hs_lt), neg_sub,
        abs_of_neg (sub_neg.2 (lt_trans hs_pos hs_lt)), neg_sub, sub_zero,
        dilation_zero, QuotientGroup.mk_one, mul_one, mul_assoc g', ← QuotientGroup.mk_mul,
        ← dilation_add, add_sub_cancel]
    have h90_0 : UpperHalfPlane.interiorAngle (oppProj P hord j) O (P.vertex 0) = Real.pi / 2 := by
      have h90' := interiorAngle_oppProj_left P hord j
      dsimp only [j] at h90' ⊢; rw [hj_opp] at h90'
      rw [UpperHalfPlane.interiorAngle_def, hgb_O_vj, ← UpperHalfPlane.interiorAngle_def]
      exact h90'
    have h90_1 : UpperHalfPlane.interiorAngle (oppProj P hord j) O (P.vertex 1) = Real.pi / 2 := by
      have h90' := interiorAngle_oppProj_right P hord j
      dsimp only [j] at h90' ⊢; rw [hj_opp, zero_add] at h90'
      rw [UpperHalfPlane.interiorAngle_def, hgb_O_vj, ← UpperHalfPlane.interiorAngle_def]
      exact h90'
    have h_ne0 : oppProj P hord j ≠ P.vertex 0 := by
      have hne := oppProj_ne_left P hord j; dsimp only [j] at hne ⊢; rwa [hj_opp] at hne
    have h_ne1 : oppProj P hord j ≠ P.vertex 1 := by
      have hne := oppProj_ne_right P hord j; dsimp only [j] at hne ⊢; rwa [hj_opp, zero_add] at hne
    have hpyth0 := rightTriangle_cosh_hypotenuse hO_ne_tj.symm h_ne0 h90_0
    have hpyth1 := rightTriangle_cosh_hypotenuse hO_ne_tj.symm h_ne1 h90_1
    have hd_hyp : dist O (P.vertex 0) = dist O (P.vertex 1) := by
      have hcosh : Real.cosh (dist O (P.vertex 0)) = Real.cosh (dist O (P.vertex 1)) := by
        rw [hpyth0, hpyth1, hd_legs]
      have h1 := Real.cosh_le_cosh.1 hcosh.le
      have h2 := Real.cosh_le_cosh.1 hcosh.ge
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h1 h2
      exact le_antisymm h1 h2
    have hO_ne_v1 : O ≠ P.vertex 1 := fun h ↦ hO_ne_v0 (by
      rw [← dist_eq_zero, ← hd_hyp, dist_eq_zero] at h; exact h)
    have hcos0 := rightTriangle_cos_angle hO_ne_tj.symm h_ne0 h90_0
    have hcos1 := rightTriangle_cos_angle hO_ne_tj.symm h_ne1 h90_1
    have hcos_eq : Real.cos (UpperHalfPlane.interiorAngle O (oppProj P hord j) (P.vertex 1)) =
        Real.cos (UpperHalfPlane.interiorAngle O (oppProj P hord j) (P.vertex 0)) := by
      rw [hcos0, hcos1, hd_hyp]
    have hang_eq := Real.injOn_cos
      ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩
      ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩
      hcos_eq
    rw [hang_eq, UpperHalfPlane.interiorAngle_comm, ← butterflyAnglePhi_def]
  have hO_angle : UpperHalfPlane.interiorAngle O (P.vertex 0) (P.vertex 1) = 2 * φ₀ := by
    rw [hO_angle_split]
    dsimp only [j, k₀, O]
    rw [← butterflyAnglePhi_def, h_ang_right]
    ring
  let q := geodesicBetween O (P.vertex 0)
  let h : PSL(2, ℝ) := q⁻¹ * g * q
  have hqI : q⁻¹ • O = UpperHalfPlane.I := inv_geodesicBetween_smul_left O (P.vertex 0)
  have hqv0 : q⁻¹ • P.vertex 0 = geodesicLine 1 (dist O (P.vertex 0)) :=
    inv_geodesicBetween_smul_right O (P.vertex 0)
  have hhI : h • UpperHalfPlane.I = UpperHalfPlane.I := by
    simp only [h, mul_smul]
    rw [← geodesicLine_zero, geodesicLine_geodesicBetween_zero, hg_fix, hqI]
  obtain ⟨θ, hθ_le, hθ⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I hhI
  have h_ang_rot : UpperHalfPlane.interiorAngle UpperHalfPlane.I
      (geodesicLine 1 (dist O (P.vertex 0))) (h • geodesicLine 1 (dist O (P.vertex 0))) =
      2 * |θ| := by
    have h1 : h • geodesicLine 1 (dist O (P.vertex 0)) =
        geodesicLine (↑(rotation θ)) (dist O (P.vertex 0)) := by
      rw [hθ, geodesicLine_def, one_smul]
      exact (geodesicLine_def (↑(rotation θ)) (dist O (P.vertex 0))).symm
    rw [h1, UpperHalfPlane.interiorAngle_def,
      geodesicBetween_I_geodesicLine_one (dist_pos.2 hO_ne_v0),
      geodesicBetween_I_geodesicLine_rotation (dist_pos.2 hO_ne_v0) θ,
      geodesicAngle_one_rotation hθ_le]
  have hO_ne_v1 : O ≠ P.vertex 1 := by
    intro h01
    have hv1_on : P.vertex 1 ∈
        Set.range (geodesicLine (geodesicBetween (P.vertex j) (oppProj P hord j))) :=
      h01 ▸ geodesicSegment_subset_range_geodesicLine _ _ (diagInter_mem_rightSeg P hord 0)
    have h_line_eq := range_geodesicLine_eq_of_mem
      (by have hne := oppProj_ne_right P hord j; dsimp only [j] at hne ⊢
          rw [hj_opp, zero_add] at hne; exact hne.symm)
      hv1_on (mem_range_geodesicLine_geodesicBetween_right _ _)
      (mem_range_geodesicLine_geodesicBetween_right _ _)
      (geodesicSegment_subset_range_geodesicLine _ _ hseg_side0)
    have hj_val : j.val = m + 1 := by
      have hj_mod : j = modIdx n (m + 1) := by dsimp only [j]; rw [hk₀_val, modIdx_succ]
      rw [hj_mod]; simp [modIdx, hn_eq, Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m + 1)]
    have hj_ne0 : j ≠ 0 := fun h0 ↦ by have := congrArg Fin.val h0; simp [hj_val] at this
    have hj_ne1 : j ≠ 0 + 1 := fun h1 ↦ by
      have := congrArg Fin.val h1
      simp [hj_val, hn_eq, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)] at this
      omega
    have hnot := P.vertex_notMem_range_geodesicLine hj_ne0 hj_ne1
    rw [zero_add, ← h_line_eq] at hnot
    exact hnot (mem_range_geodesicLine_geodesicBetween_left _ _)
  have h_ang_conj : UpperHalfPlane.interiorAngle UpperHalfPlane.I
      (geodesicLine 1 (dist O (P.vertex 0))) (h • geodesicLine 1 (dist O (P.vertex 0))) =
      2 * φ₀ := by
    have hh_v0 : h • q⁻¹ • P.vertex 0 = q⁻¹ • P.vertex 1 := by
      simp only [h, mul_smul]
      rw [smul_inv_smul, hg 0, zero_add]
    rw [← hqI, ← hqv0, hh_v0,
      TauCeti.UpperHalfPlane.interiorAngle_smul q⁻¹ hO_ne_v0 hO_ne_v1,
      hO_angle]
  have habs_θ : |θ| = φ₀ := by linarith
  have hhn : h ^ n = 1 := by
    have hconj : ∀ r : ℕ, h ^ r = q⁻¹ * (g ^ r) * q := by
      intro r
      induction r with
      | zero => simp [h]
      | succ k ihk =>
        rw [pow_succ, ihk, pow_succ]
        simp only [h, mul_assoc, mul_inv_cancel_left]
    rw [hconj n, hgn, mul_one, inv_mul_cancel]
  have hrot_n : (rotation ((n : ℝ) * θ) : SL(2, ℝ)) •
      UpperHalfPlane.mk ⟨0, Real.exp (dist O (P.vertex 0))⟩ (Real.exp_pos _) =
      UpperHalfPlane.mk ⟨0, Real.exp (dist O (P.vertex 0))⟩ (Real.exp_pos _) := by
    have hpow_rot : h ^ n = ↑(rotation ((n : ℝ) * θ)) := by
      rw [hθ]
      have hrot_0 : rotation (0 : ℝ) = 1 := by
        apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
      have hrot_r : ∀ r : ℕ, (rotation θ : SL(2, ℝ)) ^ r = rotation ((r : ℝ) * θ) := by
        intro r
        induction r with
        | zero => simp [hrot_0]
        | succ k ihk =>
          rw [pow_succ, ihk, Nat.cast_add, Nat.cast_one, add_mul, one_mul, rotation_add]
      rw [← hrot_r n]
      norm_cast
    have h1 : (h ^ n) • geodesicLine 1 (dist O (P.vertex 0)) =
        geodesicLine 1 (dist O (P.vertex 0)) := by rw [hhn, one_smul]
    rw [hpow_rot, geodesicLine_def, UpperHalfPlane.pslMk_smul, one_smul] at h1
    exact h1
  set y := Real.exp (dist O (P.vertex 0))
  have hy_gt : 1 < y := Real.one_lt_exp_iff.2 (dist_pos.2 hO_ne_v0)
  have hre0 : ((rotation ((n : ℝ) * θ) : SL(2, ℝ)) •
      UpperHalfPlane.mk ⟨0, y⟩ (Real.exp_pos _)).re = 0 := by
    rw [hrot_n]; rfl
  have hsc0 := (rotation_smul_exp_re_zero_iff hy_gt (Real.exp_pos _)).1 hre0
  have hsin_nφ : Real.sin ((n : ℝ) * φ₀) = 0 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have h_eq_abs : (n : ℝ) * φ₀ = |(n : ℝ) * θ| := by
      rw [abs_mul, Nat.abs_cast, habs_θ]
    have hsc_abs : Real.sin ((n : ℝ) * φ₀) * Real.cos ((n : ℝ) * φ₀) = 0 := by
      rw [h_eq_abs]
      rcases le_or_gt 0 ((n : ℝ) * θ) with hnn | hneg
      · rw [abs_of_nonneg hnn]; exact hsc0
      · rw [abs_of_neg hneg, Real.sin_neg, Real.cos_neg]; linarith
    have hnφ_pos : 0 < (n : ℝ) * φ₀ := mul_pos hn_pos hφ_pos
    rcases mul_eq_zero.1 hsc_abs with hs | hc
    · exact hs
    · have hnφ_eq : (n : ℝ) * φ₀ = Real.pi / 2 := by
        have h1 : Real.cos ((n : ℝ) * φ₀) = Real.cos (Real.pi / 2) := by
          rw [hc, Real.cos_pi_div_two]
        exact Real.injOn_cos ⟨hnφ_pos.le, hφ_upper⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
      have hrot_im : ((rotation ((n : ℝ) * θ) : SL(2, ℝ)) •
          UpperHalfPlane.mk ⟨0, y⟩ (Real.exp_pos _)).im = y := by
        rw [hrot_n]; rfl
      have hsin_sq1 : Real.sin ((n : ℝ) * θ) ^ 2 = 1 := by
        have h1 : Real.sin ((n : ℝ) * φ₀) ^ 2 = 1 := by
          rw [hnφ_eq, Real.sin_pi_div_two]; norm_num
        rw [h_eq_abs] at h1
        rcases le_or_gt 0 ((n : ℝ) * θ) with hnn | hneg
        · rwa [abs_of_nonneg hnn] at h1
        · rw [abs_of_neg hneg, Real.sin_neg, neg_sq] at h1; exact h1
      have hcos_sq0 : Real.cos ((n : ℝ) * θ) ^ 2 = 0 := by
        nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) * θ)]
      have hD : 0 < Real.cos ((n : ℝ) * θ) ^ 2 + y ^ 2 * Real.sin ((n : ℝ) * θ) ^ 2 := by
        rw [hcos_sq0, hsin_sq1]; nlinarith
      rw [← UpperHalfPlane.coe_im, coe_rotation_smul_mk, Complex.div_im, normSq_rotation_den,
        ← sub_div] at hrot_im
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hrot_im
      have hmul := (div_eq_iff hD.ne').1 hrot_im
      nlinarith [hy_gt]
  have hnφ_pos : 0 < (n : ℝ) * φ₀ := mul_pos (Nat.cast_pos.2 (NeZero.pos n)) hφ_pos
  have hnφ_pi : (n : ℝ) * φ₀ = Real.pi := by
    by_contra hlt_pi
    have hlt : (n : ℝ) * φ₀ < Real.pi := lt_of_le_of_ne hφ_upper hlt_pi
    exact (Real.sin_pos_of_pos_of_lt_pi hnφ_pos hlt).ne' hsin_nφ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  exact eq_div_of_mul_eq hn_ne (by linarith)

/-- **Regular odd `n`-gon area formula** (`main.tex`, Theorem 4.2, line 300): for a regular odd
hyperbolic `n`-gon `P` of thickness `w`,
`area(P) = (n - 2) π - 2 n F_w(π / n)`. -/
theorem IsRegularOddPolygon.area_eq {n : ℕ} [NeZero n]
    {P : CompactConvexPolygon n} {w : ℝ} (hreg : IsRegularOddPolygon P w) :
    (MeasureTheory.volume P.carrier).toReal =
      (n - 2 : ℝ) * Real.pi - 2 * n * areaAngleFn w (Real.pi / n) := by
  have hord : P.IsOrdinaryReduced w := ((isRegularOddPolygon_iff P w).1 hreg).1
  rw [area_eq_sub_two_mul_sum P hord]
  simp_rw [hreg.butterflyAnglePhi_eq]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end Papers.arxiv_2403_11360
