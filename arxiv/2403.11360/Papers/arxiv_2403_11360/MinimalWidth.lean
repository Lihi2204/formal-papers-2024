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

public import Papers.arxiv_2403_11360.WidthInvariance
import PaperLib.Geometry.Hyperbolic.GeodesicReflection
import PaperLib.Geometry.Hyperbolic.LambertTrigonometry
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Minimal Width of Regular Odd Hyperbolic Polygons

Proves that every regular odd hyperbolic `n`-gon of thickness `w > 0` has minimal width equal to
`w` (`IsRegularOddPolygon.minimalWidth_eq`), bridging the geometric opposite-side orthogonal
projection condition `IsOrdinaryReduced` with the Lassak thickness `UpperHalfPlane.minimalWidth`.

## Main declarations

* `Papers.arxiv_2403_11360.exists_cyclicShift_fix_diagInter`: cyclic isometry fixing `diagInter`.
* `Papers.arxiv_2403_11360.IsRegularOddPolygon.minimalWidth_le`: upper bound
  `UpperHalfPlane.minimalWidth P.carrier ≤ w`.
* `Papers.arxiv_2403_11360.IsRegularOddPolygon.minimalWidth_eq`: exact equality
  `UpperHalfPlane.minimalWidth P.carrier = w`.

## Source correspondence

* `main.tex` (v1), Section 2 (lines 134–137), Section 3
  (line 142), and Section 4 (lines 286–302).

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

/-! ### Cyclic Symmetry Fixing `diagInter` -/

private lemma psl_eq_one_of_fix_two' {A B : ℍ} (hAB : A ≠ B) {q : PSL(2, ℝ)}
    (hA : q • A = A) (hB : q • B = B) : q = 1 := by
  let g := geodesicBetween A B
  let h : PSL(2, ℝ) := g⁻¹ * q * g
  have hhI : h • UpperHalfPlane.I = UpperHalfPlane.I := by
    simp only [h, mul_smul]
    rw [← geodesicLine_zero, geodesicLine_geodesicBetween_zero, hA, inv_geodesicBetween_smul_left]
  have hhB : h • geodesicLine 1 (dist A B) = geodesicLine 1 (dist A B) := by
    simp only [h, mul_smul]
    rw [← inv_geodesicBetween_smul_right A B]
    rw [smul_inv_smul, hB]
  obtain ⟨θ, hθ_le, hθ⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I hhI
  set y := Real.exp (dist A B)
  have hy_gt : 1 < y := Real.one_lt_exp_iff.2 (dist_pos.2 hAB)
  have hy_pos : 0 < y := Real.exp_pos _
  have him_eq : ((rotation θ : SL(2, ℝ)) • UpperHalfPlane.mk ⟨0, y⟩ hy_pos).im = y := by
    have h1 := hhB
    rw [hθ, geodesicLine_one_apply, UpperHalfPlane.pslMk_smul] at h1
    exact congrArg UpperHalfPlane.im h1
  have him_formula : ((rotation θ : SL(2, ℝ)) • UpperHalfPlane.mk ⟨0, y⟩ hy_pos).im =
      y / (Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2) := by
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.algebraMap_self_apply, Complex.ofReal_neg]
    have hI : (⟨0, y⟩ : ℂ) = Complex.I * y := by simp [Complex.ext_iff]
    rw [hI]
    have hden : Complex.normSq (-(Real.sin θ : ℂ) * (Complex.I * y) + Real.cos θ) =
        Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [Complex.div_im, hden, ← sub_div]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination y * Real.sin_sq_add_cos_sq θ
  rw [him_formula] at him_eq
  have hD : 0 < Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
    rcases eq_or_ne (Real.sin θ) 0 with hs | hs
    · have hc : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [hc, hs]; norm_num
    · nlinarith [sq_pos_of_ne_zero hs, sq_pos_of_pos hy_pos, sq_nonneg (Real.cos θ)]
  have hD_one : Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 = 1 := by
    have h1 := (div_eq_iff hD.ne').1 him_eq
    nlinarith [hy_pos]
  have hsin_sq0 : (y ^ 2 - 1) * Real.sin θ ^ 2 = 0 := by
    linear_combination hD_one - Real.sin_sq_add_cos_sq θ
  have hsin0 : Real.sin θ = 0 := by
    rcases mul_eq_zero.1 hsin_sq0 with hy1 | hs2
    · exfalso; nlinarith [hy_gt]
    · exact sq_eq_zero_iff.1 hs2
  have hθ0 : θ = 0 := by
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · linarith [Real.sin_neg_of_neg_of_neg_pi_lt hneg
        (by linarith [Real.pi_pos, (abs_le.1 hθ_le).1])]
    · linarith [Real.sin_pos_of_pos_of_lt_pi hpos
        (by linarith [Real.pi_pos, (abs_le.1 hθ_le).2])]
  have hrot0 : rotation (0 : ℝ) = 1 := by
    apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
  have hh1 : h = 1 := by rw [hθ, hθ0, hrot0]; norm_cast
  calc q = g * h * g⁻¹ := by simp [h, mul_assoc]
    _ = 1 := by rw [hh1, mul_one, mul_inv_cancel]

private def idxFin (n : ℕ) [NeZero n] (m : ℕ) : Fin n :=
  ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩

private lemma idxFin_zero (n : ℕ) [NeZero n] : idxFin n 0 = 0 := Fin.ext (Nat.zero_mod n)

private lemma idxFin_succ (n : ℕ) [NeZero n] (m : ℕ) :
    idxFin n (m + 1) = idxFin n m + 1 := by
  ext; simp [idxFin, Fin.val_add, Nat.add_mod]

private lemma idxFin_val {n : ℕ} [NeZero n] (i : Fin n) : idxFin n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma idxFin_self (n : ℕ) [NeZero n] : idxFin n n = 0 := Fin.ext (Nat.mod_self n)

private lemma orthogonal_projection_unique' {A B X T₁ T₂ : ℍ}
    (hT₁ : T₁ ∈ geodesicSegment A B) (hT₂ : T₂ ∈ geodesicSegment A B)
    (hXT₁ : X ≠ T₁) (hXT₂ : X ≠ T₂) (hT₁B : T₁ ≠ B) (hT₂B : T₂ ≠ B)
    (ha1 : UpperHalfPlane.interiorAngle T₁ X B = Real.pi / 2)
    (ha2 : UpperHalfPlane.interiorAngle T₂ X B = Real.pi / 2) : T₁ = T₂ := by
  by_contra hne
  rw [mem_geodesicSegment_iff] at hT₁ hT₂
  obtain ⟨s₁, hs₁, rfl⟩ := hT₁
  obtain ⟨s₂, hs₂, rfl⟩ := hT₂
  set gb := geodesicBetween A B
  set d := dist A B
  have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg (geodesicLine gb) h)
  have h_order : ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → u₁ < u₂ → u₂ < d →
      X ≠ geodesicLine gb u₁ → X ≠ geodesicLine gb u₂ →
      UpperHalfPlane.interiorAngle (geodesicLine gb u₁) X B = Real.pi / 2 →
      UpperHalfPlane.interiorAngle (geodesicLine gb u₂) X B = Real.pi / 2 → False := by
    intro u₁ u₂ _ hlt hu₂d hXu₁ hXu₂ ha1' ha2'
    have hgb₁ : geodesicBetween (geodesicLine gb u₁) B =
        geodesicBetween (geodesicLine gb u₁) (geodesicLine gb u₂) := by
      conv_lhs => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [geodesicBetween_geodesicLine_of_lt gb (lt_trans hlt hu₂d),
        geodesicBetween_geodesicLine_of_lt gb hlt]
    have ha12 : UpperHalfPlane.interiorAngle (geodesicLine gb u₁) X (geodesicLine gb u₂) =
        Real.pi / 2 := by
      rw [UpperHalfPlane.interiorAngle_def, ← hgb₁, ← UpperHalfPlane.interiorAngle_def]
      exact ha1'
    have hu_ne : geodesicLine gb u₁ ≠ geodesicLine gb u₂ := fun h ↦ by
      have hd0 : dist (geodesicLine gb u₁) (geodesicLine gb u₂) = 0 := by rw [h, dist_self]
      rw [dist_geodesicLine] at hd0; linarith [abs_eq_zero.1 hd0]
    have hu₁B : geodesicLine gb u₁ ≠ B := fun h ↦ by
      have hd0 : dist (geodesicLine gb u₁) B = 0 := by rw [h, dist_self]
      conv_lhs at hd0 => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [dist_geodesicLine] at hd0; linarith [abs_eq_zero.1 hd0]
    have hu₂B : geodesicLine gb u₂ ≠ B := fun h ↦ by
      have hd0 : dist (geodesicLine gb u₂) B = 0 := by rw [h, dist_self]
      conv_lhs at hd0 => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [dist_geodesicLine] at hd0; linarith [abs_eq_zero.1 hd0]
    have hc1 := rightTriangle_cosh_hypotenuse hXu₁.symm hu_ne ha12
    have hc2 := rightTriangle_cosh_hypotenuse hXu₂.symm hu₂B ha2'
    have hc1B := rightTriangle_cosh_hypotenuse hXu₁.symm hu₁B ha1'
    have hd12 : dist (geodesicLine gb u₁) (geodesicLine gb u₂) = u₂ - u₁ := by
      rw [dist_geodesicLine, abs_of_neg (sub_neg.2 hlt), neg_sub]
    have hd2B : dist (geodesicLine gb u₂) B = d - u₂ := by
      conv_lhs => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [dist_geodesicLine, abs_of_neg (sub_neg.2 hu₂d), neg_sub]
    have hd1B : dist (geodesicLine gb u₁) B = (u₂ - u₁) + (d - u₂) := by
      conv_lhs => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [dist_geodesicLine, abs_of_neg (sub_neg.2 (lt_trans hlt hu₂d)), neg_sub]; ring
    rw [dist_comm (geodesicLine gb u₂) X, hc1, hd12, hd2B] at hc2
    rw [hc2, hd1B, Real.cosh_add] at hc1B
    have hsinh1 : 0 < Real.sinh (u₂ - u₁) := Real.sinh_pos_iff.2 (sub_pos.2 hlt)
    have hsinh2 : 0 < Real.sinh (d - u₂) := Real.sinh_pos_iff.2 (sub_pos.2 hu₂d)
    have hcoshX : 0 < Real.cosh (dist (geodesicLine gb u₁) X) := Real.cosh_pos _
    nlinarith [mul_pos hsinh1 hsinh2]
  have hs₁_lt : s₁ < d := lt_of_le_of_ne hs₁.2 fun htop ↦
    hT₁B (htop ▸ geodesicLine_geodesicBetween_dist A B)
  have hs₂_lt : s₂ < d := lt_of_le_of_ne hs₂.2 fun htop ↦
    hT₂B (htop ▸ geodesicLine_geodesicBetween_dist A B)
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · exact h_order hs₁.1 hlt hs₂_lt hXT₁ hXT₂ ha1 ha2
  · exact h_order hs₂.1 hgt hs₁_lt hXT₂ hXT₁ ha2 ha1

private lemma cyclicShift_oppProj_step {n : ℕ} [NeZero n] {P : CompactConvexPolygon n} {w : ℝ}
    (hord : P.IsOrdinaryReduced w) {g : PSL(2, ℝ)}
    (hg : ∀ i : Fin n, g • P.vertex i = P.vertex (i + 1)) (k : Fin n) :
    g • oppProj P hord k = oppProj P hord (k + 1) := by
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
  refine orthogonal_projection_unique'
    (by rw [hopp_idx, ← hg (oppSideIdx n k), ← hg (oppSideIdx n k + 1), ← smul_geodesicSegment]
        exact Set.smul_mem_smul_set hseg) hseg'
    (by rw [← hg k]; exact (MulAction.injective g).ne (oppProj_ne_vertex P hord k).symm)
    (oppProj_ne_vertex P hord (k + 1)).symm
    (by rw [hopp_idx, ← hg (oppSideIdx n k + 1)]
        exact (MulAction.injective g).ne (oppProj_ne_right P hord k))
    (oppProj_ne_right P hord (k + 1))
    h90 (interiorAngle_oppProj_right P hord (k + 1))

/-- A regular odd hyperbolic polygon admits a cyclic vertex-shift isometry fixing `diagInter`. -/
lemma exists_cyclicShift_fix_diagInter {n : ℕ} [NeZero n]
    {P : CompactConvexPolygon n} {w : ℝ} (hreg : IsRegularOddPolygon P w) :
    ∃ g : PSL(2, ℝ), (∀ i : Fin n, g • P.vertex i = P.vertex (i + 1)) ∧
      g • diagInter P ((isRegularOddPolygon_iff P w).1 hreg).1 0 =
        diagInter P ((isRegularOddPolygon_iff P w).1 hreg).1 0 := by
  have hord : P.IsOrdinaryReduced w := ((isRegularOddPolygon_iff P w).1 hreg).1
  obtain ⟨g, hg⟩ := hreg.exists_cyclicShift_psl
  have hopp_step : ∀ k : Fin n, g • oppProj P hord k = oppProj P hord (k + 1) :=
    cyclicShift_oppProj_step hord hg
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
  have hg_pow : ∀ (r : ℕ) (k : Fin n), (g ^ r) • P.vertex k = P.vertex (k + idxFin n r) := by
    intro r; induction r with
    | zero => intro k; simp [idxFin_zero]
    | succ r ih => intro k; rw [pow_succ', mul_smul, ih, hg, idxFin_succ, add_assoc]
  have hdiag_pow : ∀ (r : ℕ) (k : Fin n),
      (g ^ r) • diagInter P hord k = diagInter P hord (k + idxFin n r) := by
    intro r; induction r with
    | zero => intro k; simp [idxFin_zero]
    | succ r ih => intro k; rw [pow_succ', mul_smul, ih, hdiag_step, idxFin_succ, add_assoc]
  have hgn : g ^ n = 1 := by
    refine psl_eq_one_of_fix_two' (P.vertex_ne_vertex_add_one 0) ?_ ?_
    · rw [hg_pow, idxFin_self, add_zero]
    · rw [hg_pow, idxFin_self, add_zero]
  obtain ⟨m, hn_eq⟩ := hord.odd
  let k₀ := oppSideIdx n 0
  have hk₀_val : k₀ = idxFin n m := by
    have hm : 1 ≤ m := by have := P.three_le; omega
    ext; simp [k₀, oppSideIdx_def, idxFin, hn_eq, show (2 * m + 1) / 2 = m by omega,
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
    have hmem_r : diagInter P hord k₀ ∈ geodesicSegment (P.vertex 0) (oppProj P hord 0) := by
      have h := diagInter_mem_rightSeg P hord k₀
      rwa [hk₀_opp] at h
    have hd_eq : dist (P.vertex 0) (diagInter P hord k₀) =
        dist (P.vertex 0) (diagInter P hord 0) := by
      calc dist (P.vertex 0) (diagInter P hord k₀)
          = dist (P.vertex (oppSideIdx n k₀ + 1)) (diagInter P hord k₀) := by rw [hk₀_opp]
        _ = dist (P.vertex k₀) (diagInter P hord k₀) := (dist_vertex_diagInter_eq P hord k₀).symm
        _ = dist ((g ^ m) • P.vertex 0) ((g ^ m) • diagInter P hord 0) := by rw [hgm_0, hgm_O]
        _ = dist (P.vertex 0) (diagInter P hord 0) := (isometry_smul ℍ (g ^ m)).dist_eq _ _
    have h1 := diagInter_mem_leftSeg P hord 0
    rw [mem_geodesicSegment_iff] at hmem_r h1
    obtain ⟨s₁, hs₁, hs₁_eq⟩ := hmem_r
    obtain ⟨s₂, hs₂, hs₂_eq⟩ := h1
    have hds1 : dist (P.vertex 0) (diagInter P hord k₀) = s₁ := by
      conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero (P.vertex 0) (oppProj P hord 0)]
      rw [← hs₁_eq, dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs₁.1]
    have hds2 : dist (P.vertex 0) (diagInter P hord 0) = s₂ := by
      conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero (P.vertex 0) (oppProj P hord 0)]
      rw [← hs₂_eq, dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs₂.1]
    rw [← hs₁_eq, ← hs₂_eq, show s₁ = s₂ by linarith]
  set O := diagInter P hord 0
  have hgm_fix : (g ^ m) • O = O := hgm_O.trans hO_eq
  have hgn_fix : (g ^ n) • O = O := by rw [hgn, one_smul]
  have hg_fix : g • O = O := by
    have h2m1 : g ^ n = g * (g ^ m * g ^ m) := by
      rw [← pow_add, ← pow_succ', hn_eq]
      congr 1; omega
    have h1 := hgn_fix
    rwa [h2m1, mul_smul, mul_smul, hgm_fix, hgm_fix] at h1
  exact ⟨g, hg, hg_fix⟩

/-! ### Upper Bound on Minimal Width -/

/-- Upper bound on minimal width: every regular odd hyperbolic `n`-gon of thickness `w` has
`UpperHalfPlane.minimalWidth P.carrier ≤ w`. -/
lemma IsRegularOddPolygon.minimalWidth_le {n : ℕ} [NeZero n]
    {P : CompactConvexPolygon n} {w : ℝ} (hreg : IsRegularOddPolygon P w) :
    UpperHalfPlane.minimalWidth P.carrier ≤ w := by
  have hord : P.IsOrdinaryReduced w := ((isRegularOddPolygon_iff P w).1 hreg).1
  have hw : 0 < w := hord.pos_width
  obtain ⟨g_cyc, hg_cyc, hg_fix⟩ := exists_cyclicShift_fix_diagInter hreg
  have hdist_O : ∀ k : Fin n,
      dist (P.vertex k) (diagInter P hord 0) = dist (P.vertex 0) (diagInter P hord 0) := by
    intro k
    have hg_pow : ∀ (r : ℕ) (i : Fin n), (g_cyc ^ r) • P.vertex i = P.vertex (i + idxFin n r) := by
      intro r; induction r with
      | zero => intro i; simp [idxFin_zero]
      | succ r ih => intro i; rw [pow_succ', mul_smul, ih, hg_cyc, idxFin_succ, add_assoc]
    have hg_pow_fix : ∀ r : ℕ, (g_cyc ^ r) • diagInter P hord 0 = diagInter P hord 0 := by
      intro r; induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', mul_smul, ih, hg_fix]
    have hvk : P.vertex k = (g_cyc ^ k.val) • P.vertex 0 := by
      rw [hg_pow, zero_add, idxFin_val]
    conv_lhs => rw [hvk, ← hg_pow_fix k.val, (isometry_smul ℍ (g_cyc ^ k.val)).dist_eq]
  have hdist_t0 : ∀ k : Fin n, dist (P.vertex k) (oppProj P hord 0) ≤ w := by
    intro k
    calc dist (P.vertex k) (oppProj P hord 0)
        ≤ dist (P.vertex k) (diagInter P hord 0) +
            dist (diagInter P hord 0) (oppProj P hord 0) := dist_triangle _ _ _
      _ = dist (P.vertex 0) (diagInter P hord 0) +
            dist (diagInter P hord 0) (oppProj P hord 0) := by rw [hdist_O k]
      _ = w := dist_vertex_diagInter_add_diagInter_oppProj P hord 0
  let gSide := geodesicBetween (P.vertex (oppSideIdx n 0)) (P.vertex (oppSideIdx n 0 + 1))
  have hgSide_supp : UpperHalfPlane.IsSupportingLine gSide P.carrier :=
    side_isSupportingLine P (oppSideIdx n 0)
  refine (minimalWidth_le_widthAlong gSide hgSide_supp).trans ?_
  obtain ⟨s, _, hs_eq⟩ := exists_param_oppProj P hord 0
  let q : PSL(2, ℝ) := (gSide * ↑(dilation s))⁻¹
  have hqg : q * gSide = ↑(dilation (-s)) := by
    dsimp only [q]
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, ← QuotientGroup.mk_inv]
    congr 1
    exact inv_eq_of_mul_eq_one_right (by rw [← dilation_add, add_neg_cancel, dilation_zero])
  have hq_t0 : q • oppProj P hord 0 = UpperHalfPlane.I := by
    conv_lhs =>
      arg 2
      rw [← hs_eq, ← add_zero s, ← geodesicLine_mul_dilation gSide s 0, geodesicLine_zero]
    exact inv_smul_smul (gSide * ↑(dilation s)) UpperHalfPlane.I
  have hw_eq : UpperHalfPlane.widthAlong P.carrier gSide =
      UpperHalfPlane.widthAlong (q • P.carrier) 1 := by
    rw [← widthAlong_smul q gSide P.carrier, hqg, ← one_mul (↑(dilation (-s)) : PSL(2, ℝ)),
      widthAlong_mul_dilation]
  rw [hw_eq]
  have hP'_cone : ∀ z ∈ q • P.carrier, z.re ≤ 0 ∧ -z.re ≤ z.im * Real.sinh w := by
    have hverts_left : ∀ k : Fin n, q • P.vertex k ∈ closure (leftHalfPlane (1 : PSL(2, ℝ))) := by
      intro k
      have hk := P.vertex_mem_closure_leftHalfPlane (oppSideIdx n 0) k
      have hk' : q • P.vertex k ∈ q • closure (leftHalfPlane gSide) := Set.smul_mem_smul_set hk
      rwa [← closure_smul, smul_leftHalfPlane, hqg, ← one_mul (↑(dilation (-s)) : PSL(2, ℝ)),
        leftHalfPlane_mul_dilation] at hk'
    have hverts_cone : ∀ k : Fin n, -(q • P.vertex k).re ≤ (q • P.vertex k).im * Real.sinh w := by
      intro k
      refine neg_re_le_im_sinh_of_dist_I_le hw.le ?_ ?_
      · have hkL := hverts_left k
        rwa [mem_closure_leftHalfPlane_iff, inv_one, one_smul] at hkL
      · rw [← hq_t0, (isometry_smul ℍ q).dist_eq]
        exact hdist_t0 k
    have hP'_left : q • P.carrier ⊆ closure (leftHalfPlane (1 : PSL(2, ℝ))) := by
      rw [← P.carrier_smul q]
      exact (q • P).carrier_subset_closure_leftHalfPlane fun k ↦ by
        rw [P.vertex_smul]; exact hverts_left k
    have hP'_perp : ∀ t : ℝ, 0 < t → q • P.carrier ⊆ closure (rightHalfPlane
        (perpSemicircle (t * Real.cosh w / Real.sinh w) (t / Real.sinh w))) := by
      intro t ht
      rw [← P.carrier_smul q, ← leftHalfPlane_mul_pslS]
      refine (q • P).carrier_subset_closure_leftHalfPlane fun k ↦ ?_
      rw [P.vertex_smul, leftHalfPlane_mul_pslS]
      refine mem_closure_rightHalfPlane_perpSemicircle_of_cone hw ht ?_ (hverts_cone k)
      have hkL := hverts_left k
      rwa [mem_closure_leftHalfPlane_iff, inv_one, one_smul] at hkL
    intro z hz
    have hz_re : z.re ≤ 0 := by
      have h1 := hP'_left hz
      rwa [mem_closure_leftHalfPlane_iff, inv_one, one_smul] at h1
    exact ⟨hz_re, mem_cone_of_forall_perpSemicircle hw hz_re fun t ht ↦ hP'_perp t ht hz⟩
  rw [UpperHalfPlane.widthAlong_def]
  have h1_supp : UpperHalfPlane.IsSupportingLine (1 : PSL(2, ℝ)) (q • P.carrier) := by
    rw [← isSupportingLine_mul_dilation (s := -s), one_mul, ← hqg, isSupportingLine_smul_iff]
    exact hgSide_supp
  refine csSup_le ⟨UpperHalfPlane.lineDist 1 1, ⟨1, h1_supp, rfl⟩⟩ ?_
  rintro _ ⟨g', hg', rfl⟩
  rw [UpperHalfPlane.isSupportingLine_iff] at hg'
  obtain ⟨z₀, hz₀P, hz₀g⟩ := hg'.1
  obtain ⟨hz₀_re, hz₀_cone⟩ := hP'_cone z₀ hz₀P
  have hdist_nv : dist (nearestVertical z₀) z₀ ≤ w := by
    rw [dist_comm]
    exact (dist_nearestVertical_le_iff hw.le hz₀_re).2 hz₀_cone
  exact (lineDist_le_dist_of_mem (nearestVertical_mem_range z₀) hz₀g).trans hdist_nv

/-! ### Lower Bound and Equality for Minimal Width -/

private lemma supporting_hits_vertex {n : ℕ} [NeZero n] (P : CompactConvexPolygon n)
    {g : PSL(2, ℝ)} (hg : UpperHalfPlane.IsSupportingLine g P.carrier)
    (hL : P.carrier ⊆ closure (leftHalfPlane g)) :
    ∃ i : Fin n, P.vertex i ∈ Set.range (geodesicLine g) := by
  by_contra! hnot
  have hv_lt : ∀ i : Fin n, (g⁻¹ • P.vertex i).re < 0 := by
    intro i
    have hmem : P.vertex i ∈ closure (leftHalfPlane g) := hL (P.vertex_mem_carrier i)
    rw [closure_leftHalfPlane, Set.mem_union] at hmem
    rcases hmem with hl | hr
    · exact (mem_leftHalfPlane_iff g _).1 hl
    · exact absurd hr (hnot i)
  set a : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ (g⁻¹ • P.vertex i).re)
  have ha_neg : a < 0 := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ ↦ hv_lt i
  have htrans_inv : ∀ x : ℝ, (upperRightHom x)⁻¹ = upperRightHom (-x) := fun x ↦ by
    refine inv_eq_of_mul_eq_one_right ?_
    refine eq_of_smul_eq_smul (α := ℍ) fun w ↦ ?_
    rw [mul_smul, upperRightHom_smul, upperRightHom_smul, vadd_neg_vadd, one_smul]
  have hP_sub : P.carrier ⊆ closure (leftHalfPlane (g * upperRightHom a)) := by
    refine P.carrier_subset_closure_leftHalfPlane fun i ↦ ?_
    rw [mem_closure_leftHalfPlane_iff, mul_inv_rev, htrans_inv, mul_smul, upperRightHom_smul,
      UpperHalfPlane.vadd_re]
    have hle : (g⁻¹ • P.vertex i).re ≤ a := Finset.le_sup' (fun j : Fin n ↦ (g⁻¹ • P.vertex j).re)
      (Finset.mem_univ i)
    linarith
  obtain ⟨z₀, hz₀P, hz₀g⟩ := (UpperHalfPlane.isSupportingLine_iff.1 hg).1
  rw [TauCeti.UpperHalfPlane.mem_range_geodesicLine_iff] at hz₀g
  have hz₀_le := (mem_closure_leftHalfPlane_iff _ _).1 (hP_sub hz₀P)
  rw [mul_inv_rev, htrans_inv, mul_smul, upperRightHom_smul, UpperHalfPlane.vadd_re] at hz₀_le
  linarith

private lemma exists_rotation_Icc_of_re_nonpos {z : ℍ} (hzI : z ≠ UpperHalfPlane.I)
    (hzre : z.re ≤ 0) :
    ∃ θ ∈ Set.Icc 0 (Real.pi / 2), geodesicBetween UpperHalfPlane.I z = ↑(rotation θ) := by
  obtain ⟨θ₀, hθ₀⟩ := exists_geodesicBetween_I_eq_rotation z
  have hrot_add_pi (t : ℝ) : (↑(rotation (t + Real.pi)) : PSL(2, ℝ)) = ↑(rotation t) := by
    have hneg : rotation (t + Real.pi) = -rotation t := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_add_pi, Real.sin_add_pi]
    have hinv : (-rotation t)⁻¹ * rotation t = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel]
    rw [hneg, QuotientGroup.eq, hinv, Subgroup.mem_center_iff]
    intro M; simp
  have hrot_sub_pi (t : ℝ) : (↑(rotation (t - Real.pi)) : PSL(2, ℝ)) = ↑(rotation t) := by
    rw [← hrot_add_pi (t - Real.pi), sub_add_cancel]
  have hpi : 0 < Real.pi := Real.pi_pos
  let k : ℤ := ⌊θ₀ / Real.pi⌋
  have hk_le : (k : ℝ) ≤ θ₀ / Real.pi := Int.floor_le _
  have hlt_k : θ₀ / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  set θ := θ₀ - (k : ℝ) * Real.pi
  have hθ_Ico : 0 ≤ θ ∧ θ < Real.pi := by
    rw [le_div_iff₀ hpi] at hk_le
    rw [div_lt_iff₀ hpi] at hlt_k
    exact ⟨by linarith, by linarith⟩
  have hθ_eq : geodesicBetween UpperHalfPlane.I z = ↑(rotation θ) := by
    rw [hθ₀]
    dsimp only [θ]
    clear hθ₀ hk_le hlt_k hθ_Ico
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at ih ⊢
      rw [show θ₀ - ((n : ℝ) + 1) * Real.pi = (θ₀ - (n : ℝ) * Real.pi) - Real.pi by ring,
        hrot_sub_pi, ih]
    | pred n ih =>
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at ih ⊢
      rw [show θ₀ - (-(n : ℝ) - 1) * Real.pi = (θ₀ - -(n : ℝ) * Real.pi) + Real.pi by ring,
        hrot_add_pi, ih]
  set y := Real.exp (dist UpperHalfPlane.I z)
  have hy_gt : 1 < y := Real.one_lt_exp_iff.2 (dist_pos.2 hzI.symm)
  have hy_pos : 0 < y := Real.exp_pos _
  have hz_eq : z = rotation θ • UpperHalfPlane.mk ⟨0, y⟩ hy_pos := by
    have hc := geodesicLine_geodesicBetween_dist UpperHalfPlane.I z
    rw [hθ_eq, geodesicLine_def, UpperHalfPlane.pslMk_smul] at hc
    exact hc.symm
  have hz_re_eq : z.re = Real.sin θ * Real.cos θ * (1 - y ^ 2) /
      Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) := by
    rw [hz_eq]
    exact TauCeti.UpperHalfPlane.re_rotation_smul_mk θ y hy_pos
  have hden_pos : 0 < Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) := by
    have hD : 0 < Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
      rcases eq_or_ne (Real.sin θ) 0 with hs | hs
      · have hc : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [hc, hs]; norm_num
      · nlinarith [sq_pos_of_ne_zero hs, sq_pos_of_pos hy_pos, sq_nonneg (Real.cos θ)]
    have hns : Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) =
        Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    linarith
  have hsc_nn : 0 ≤ Real.sin θ * Real.cos θ := by
    rw [hz_re_eq] at hzre
    have h1y_neg : 1 - y ^ 2 < 0 := by nlinarith
    by_contra! hsc_neg
    have hpos : 0 < Real.sin θ * Real.cos θ * (1 - y ^ 2) /
        Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) :=
      div_pos (mul_pos_of_neg_of_neg hsc_neg h1y_neg) hden_pos
    linarith
  have hθ_le : θ ≤ Real.pi / 2 := by
    by_contra! hgt
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (lt_trans (by linarith) hgt) hθ_Ico.2
    have hcos_neg : Real.cos θ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hθ_Ico.2])
    linarith [mul_neg_of_pos_of_neg hsin_pos hcos_neg]
  exact ⟨θ, ⟨hθ_Ico.1, hθ_le⟩, hθ_eq⟩

private lemma neg_re_div_im_eq_sin_two_mul_sinh {z : ℍ} {θ : ℝ} (_hzI : z ≠ UpperHalfPlane.I)
    (hθ : geodesicBetween UpperHalfPlane.I z = ↑(rotation θ)) :
    -z.re / z.im = Real.sin (2 * θ) * Real.sinh (dist UpperHalfPlane.I z) := by
  set y := Real.exp (dist UpperHalfPlane.I z)
  have hy_pos : 0 < y := Real.exp_pos _
  have hz_eq : z = rotation θ • UpperHalfPlane.mk ⟨0, y⟩ hy_pos := by
    have hc := geodesicLine_geodesicBetween_dist UpperHalfPlane.I z
    rw [hθ, geodesicLine_def, UpperHalfPlane.pslMk_smul] at hc
    exact hc.symm
  have hD : 0 < Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
    rcases eq_or_ne (Real.sin θ) 0 with hs | hs
    · have hc : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [hc, hs]; norm_num
    · nlinarith [sq_pos_of_ne_zero hs, sq_pos_of_pos hy_pos, sq_nonneg (Real.cos θ)]
  have hcoe : (z : ℂ) = ((Real.sin θ : ℂ) + Complex.I * y * Real.cos θ) /
      ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) := by
    rw [hz_eq, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.algebraMap_self_apply, Complex.ofReal_neg]
    rw [show (⟨0, y⟩ : ℂ) = Complex.I * y by simp [Complex.ext_iff]]
    congr 1 <;> ring
  have hden : Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y * Real.sin θ) =
      Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hz_re : z.re = Real.sin θ * Real.cos θ * (1 - y ^ 2) /
      (Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2) := by
    rw [← UpperHalfPlane.coe_re, hcoe, Complex.div_re, hden, ← add_div]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hz_im : z.im = y / (Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2) := by
    rw [← UpperHalfPlane.coe_im, hcoe, Complex.div_im, hden, ← sub_div]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination y * Real.sin_sq_add_cos_sq θ
  have hD0 : Real.cos θ ^ 2 + y ^ 2 * Real.sin θ ^ 2 ≠ 0 := hD.ne'
  have hy0 : y ≠ 0 := hy_pos.ne'
  rw [hz_re, hz_im, neg_div, div_div_div_cancel_right₀ hD0, Real.sin_two_mul, Real.sinh_eq,
    Real.exp_neg]
  field_simp [hy0]
  ring

private lemma isosceles_base_angles_eq {O A B : ℍ} (hOA : O ≠ A) (hOB : O ≠ B) (hAB : A ≠ B)
    (hd : dist O A = dist O B) :
    UpperHalfPlane.interiorAngle A O B = UpperHalfPlane.interiorAngle B O A := by
  have hc1 := cosh_dist_eq_cosh_mul_cosh_sub hOA.symm hAB
  have hc2 := cosh_dist_eq_cosh_mul_cosh_sub hOB.symm hAB.symm
  have hs_ne : Real.sinh (dist O A) * Real.sinh (dist A B) ≠ 0 :=
    mul_ne_zero (Real.sinh_pos_iff.2 (dist_pos.2 hOA)).ne'
      (Real.sinh_pos_iff.2 (dist_pos.2 hAB)).ne'
  have hcos : Real.cos (UpperHalfPlane.interiorAngle A O B) =
      Real.cos (UpperHalfPlane.interiorAngle B O A) := by
    have h1 : Real.sinh (dist O A) * Real.sinh (dist A B) *
        Real.cos (UpperHalfPlane.interiorAngle A O B) =
        Real.sinh (dist O A) * Real.sinh (dist A B) *
          Real.cos (UpperHalfPlane.interiorAngle B O A) := by
      have hc1' : Real.cosh (dist O B) = Real.cosh (dist O A) * Real.cosh (dist A B) -
          Real.sinh (dist O A) * Real.sinh (dist A B) *
            Real.cos (UpperHalfPlane.interiorAngle A O B) := by
        rwa [dist_comm A O] at hc1
      have hc2' : Real.cosh (dist O A) = Real.cosh (dist O A) * Real.cosh (dist A B) -
          Real.sinh (dist O A) * Real.sinh (dist A B) *
            Real.cos (UpperHalfPlane.interiorAngle B O A) := by
        rwa [dist_comm B O, dist_comm B A, ← hd] at hc2
      linarith [congrArg Real.cosh hd]
    exact mul_left_cancel₀ hs_ne h1
  exact Real.injOn_cos
    ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩
    ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩ hcos

private lemma sin_le_sin_of_mem_symm_Icc {ψ x : ℝ} (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ Real.pi / 2)
    (hx1 : ψ ≤ x) (hx2 : x ≤ Real.pi - ψ) : Real.sin ψ ≤ Real.sin x := by
  have hIcc1 : ψ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], hψ⟩
  rcases le_or_gt x (Real.pi / 2) with hle | hgt
  · exact Real.strictMonoOn_sin.monotoneOn hIcc1 ⟨by linarith [Real.pi_pos], hle⟩ hx1
  · rw [← Real.sin_pi_sub x]
    exact Real.strictMonoOn_sin.monotoneOn hIcc1
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)

private lemma interiorAngle_segment_suppl {A B O C : ℍ}
    (hO : O ∈ geodesicSegment A B) (hOA : O ≠ A) (hOB : O ≠ B) :
    UpperHalfPlane.interiorAngle O A C = Real.pi - UpperHalfPlane.interiorAngle O B C := by
  obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 hO
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦
    hOA ((geodesicLine_geodesicBetween_zero A B).symm.trans (h0 ▸ hline)).symm
  have hs_lt : s < dist A B := lt_of_le_of_ne hs.2 fun htop ↦
    hOB ((geodesicLine_geodesicBetween_dist A B).symm.trans (htop ▸ hline)).symm
  set g₀ := geodesicBetween A B
  have hO_eq : O = geodesicLine g₀ s := hline.symm
  have hA_eq : A = geodesicLine g₀ 0 := (geodesicLine_geodesicBetween_zero A B).symm
  have hB_eq : B = geodesicLine g₀ (dist A B) := (geodesicLine_geodesicBetween_dist A B).symm
  have hne_s0 : geodesicLine g₀ s ≠ geodesicLine g₀ 0 := hO_eq ▸ hA_eq ▸ hOA
  have hgb_OA : geodesicBetween O A = (g₀ * ↑(dilation s)) * pslS := by
    rw [hO_eq, hA_eq, geodesicBetween_swap hne_s0.symm,
      geodesicBetween_geodesicLine_of_lt g₀ hs_pos, dilation_zero, QuotientGroup.mk_one,
      mul_one, dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs.1]
  have hgb_OB : geodesicBetween O B = g₀ * ↑(dilation s) := by
    rw [hO_eq, hB_eq, geodesicBetween_geodesicLine_of_lt g₀ hs_lt]
  rw [UpperHalfPlane.interiorAngle_def, UpperHalfPlane.interiorAngle_def, hgb_OA, hgb_OB,
    geodesicAngle_mul_pslS_left]

private lemma mem_range_perpSemicircle_of_dist_nearestVertical {z : ℍ} {M : ℝ}
    (hM : 0 < M) (hz_re : z.re < 0) (hd : dist z (nearestVertical z) = M) :
    z ∈ Set.range (geodesicLine (perpSemicircle
      ((-z.re * Real.cosh M / Real.sinh M) * Real.cosh M / Real.sinh M)
      ((-z.re * Real.cosh M / Real.sinh M) / Real.sinh M))) := by
  have hsM : 0 < Real.sinh M := Real.sinh_pos_iff.2 hM
  have hcM : 0 < Real.cosh M := Real.cosh_pos M
  have ht : 0 < -z.re * Real.cosh M / Real.sinh M :=
    div_pos (mul_pos (neg_pos.2 hz_re) hcM) hsM
  rw [mem_range_perpSemicircle_iff _ (div_pos ht hsM)]
  have hcosh_sq : Real.cosh M ^ 2 = 1 + (z.re / z.im) ^ 2 := by
    rw [← hd, cosh_dist_nearestVertical, Real.sq_sqrt (by positivity)]
  have hid : Real.cosh M ^ 2 = 1 + Real.sinh M ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq M]
  have hy0 : z.im ≠ 0 := z.im_pos.ne'
  have hs0 : Real.sinh M ≠ 0 := hsM.ne'
  have hrat : (z.re / z.im) ^ 2 = Real.sinh M ^ 2 := by linarith
  have hz_im_sq : z.im ^ 2 = z.re ^ 2 / Real.sinh M ^ 2 := by
    have h1 : z.im ^ 2 * Real.sinh M ^ 2 = z.re ^ 2 := by
      calc z.im ^ 2 * Real.sinh M ^ 2 = z.im ^ 2 * (z.re / z.im) ^ 2 := by rw [hrat]
        _ = z.re ^ 2 := by field_simp
    exact eq_div_of_mul_eq (pow_ne_zero 2 hs0) h1
  have hsub : z.re + (-z.re * Real.cosh M / Real.sinh M) * Real.cosh M / Real.sinh M =
      -z.re / Real.sinh M ^ 2 := by
    field_simp
    linear_combination (-z.re) * Real.cosh_sq_sub_sinh_sq M
  rw [hsub, hz_im_sq]
  field_simp
  linear_combination -z.re ^ 2 * Real.cosh_sq_sub_sinh_sq M

/-- Equality of minimal width and thickness: every regular odd hyperbolic `n`-gon of thickness
`w > 0` has `UpperHalfPlane.minimalWidth P.carrier = w`. -/
theorem IsRegularOddPolygon.minimalWidth_eq {n : ℕ} [NeZero n]
    {P : CompactConvexPolygon n} {w : ℝ} (hreg : IsRegularOddPolygon P w) :
    UpperHalfPlane.minimalWidth P.carrier = w := by
  refine le_antisymm hreg.minimalWidth_le ?_
  have hord : P.IsOrdinaryReduced w := ((isRegularOddPolygon_iff P w).1 hreg).1
  have hw : 0 < w := hord.pos_width
  obtain ⟨m, hn_eq⟩ := hord.odd
  have hn3 : 3 ≤ n := P.three_le
  have hm : 1 ≤ m := by omega
  let k₀ : Fin n := oppSideIdx n 0
  let j : Fin n := k₀ + 1
  let t₀ : ℍ := oppProj P hord 0
  let tj : ℍ := oppProj P hord j
  let O : ℍ := diagInter P hord 0
  have hk₀_val : k₀ = idxFin n m := by
    ext; simp [k₀, oppSideIdx_def, idxFin, hn_eq, show (2 * m + 1) / 2 = m by omega,
      Nat.mod_eq_of_lt (by omega : m < 2 * m + 1)]
  have hj_val : j = idxFin n (m + 1) := by
    dsimp only [j]; rw [hk₀_val, idxFin_succ]
  have hk₀_ne0 : k₀ ≠ 0 := fun h0 ↦ by
    have := congrArg Fin.val h0
    simp [hk₀_val, idxFin, hn_eq, Nat.mod_eq_of_lt (by omega : m < 2 * m + 1)] at this
    omega
  have hj_ne0 : j ≠ 0 := fun h0 ↦ by
    have := congrArg Fin.val h0
    simp [hj_val, idxFin, hn_eq, Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m + 1)] at this
  have hj_ne1 : j ≠ 1 := fun h1 ↦ by
    have := congrArg Fin.val h1
    simp [hj_val, idxFin, hn_eq, Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m + 1),
      Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)] at this
    omega
  have hk₀_ne_j : k₀ ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [hk₀_val, hj_val, idxFin, hn_eq,
      Nat.mod_eq_of_lt (by omega : m < 2 * m + 1),
      Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m + 1)] at hv
  have hneg1_ne0 : (-1 : Fin n) ≠ 0 := fun h ↦ by
    have h1 : (0 : Fin n) = 1 := calc
      (0 : Fin n) = -1 + 1 := (neg_add_cancel 1).symm
      _ = 0 + 1 := congrArg (· + 1) h
      _ = 1 := zero_add 1
    have hv := congrArg Fin.val h1
    simp [hn_eq, Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)] at hv
  have hneg1_ne1 : (-1 : Fin n) ≠ 1 := fun h ↦ by
    have h2 : (0 : Fin n) = (1 : Fin n) + 1 := calc
      (0 : Fin n) = -1 + 1 := (neg_add_cancel 1).symm
      _ = 1 + 1 := congrArg (· + 1) h
    have h1v : (1 : Fin n).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hv := congrArg Fin.val h2
    rw [Fin.val_zero, Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hv
    omega
  have hneg1_ne_k₀ : (-1 : Fin n) ≠ k₀ := fun h ↦ by
    have h1 : (-1 : Fin n) + 1 = k₀ + 1 := congrArg (· + 1) h
    rw [neg_add_cancel] at h1
    exact hj_ne0 h1.symm
  have hv01 : P.vertex 0 ≠ P.vertex 1 := by
    simpa only [zero_add] using P.vertex_ne_vertex_add_one 0
  have hv0n1 : P.vertex 0 ≠ P.vertex (-1) := by
    simpa only [zero_sub] using P.vertex_ne_vertex_sub_one 0
  have hj_opp : oppSideIdx n j = 0 := oppSideIdx_oppSideIdx_add_one hord.odd 0
  obtain ⟨g_cyc, hg_cyc, hg_fix⟩ := exists_cyclicShift_fix_diagInter hreg
  have hg_pow : ∀ (r : ℕ) (i : Fin n), (g_cyc ^ r) • P.vertex i = P.vertex (i + idxFin n r) := by
    intro r; induction r with
    | zero => intro i; simp [idxFin_zero]
    | succ r ih => intro i; rw [pow_succ', mul_smul, ih, hg_cyc, idxFin_succ, add_assoc]
  have hdist_O : ∀ i : Fin n, dist (P.vertex i) O = dist (P.vertex 0) O := by
    intro i
    have hg_pow_fix : ∀ r : ℕ, (g_cyc ^ r) • O = O := by
      intro r; induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', mul_smul, ih, hg_fix]
    have hvi : P.vertex i = (g_cyc ^ i.val) • P.vertex 0 := by rw [hg_pow, zero_add, idxFin_val]
    conv_lhs => rw [hvi, ← hg_pow_fix i.val, (isometry_smul ℍ (g_cyc ^ i.val)).dist_eq]
  have hd_km_j : dist (P.vertex 0) (P.vertex k₀) = dist (P.vertex 0) (P.vertex j) := by
    have hgj : (g_cyc ^ m) • P.vertex j = P.vertex 0 := by
      rw [hg_pow, hj_val, show idxFin n (m + 1) + idxFin n m = idxFin n n from by
        ext
        simp [idxFin, hn_eq, Fin.val_add,
          Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m + 1),
          Nat.mod_eq_of_lt (by omega : m < 2 * m + 1),
          show m + 1 + m = 2 * m + 1 by omega],
        idxFin_self]
    have hg0 : (g_cyc ^ m) • P.vertex 0 = P.vertex k₀ := by rw [hg_pow, zero_add, hk₀_val]
    calc dist (P.vertex 0) (P.vertex k₀)
        = dist ((g_cyc ^ m) • P.vertex j) ((g_cyc ^ m) • P.vertex 0) := by rw [hgj, hg0]
      _ = dist (P.vertex j) (P.vertex 0) := (isometry_smul ℍ (g_cyc ^ m)).dist_eq _ _
      _ = dist (P.vertex 0) (P.vertex j) := dist_comm _ _
  let L : ℝ := dist (P.vertex 0) (P.vertex j)
  have hL_pos : 0 < L := dist_pos.2 (P.vertex_injective.ne hj_ne0.symm)
  have ht₀_ne0 : t₀ ≠ P.vertex 0 := oppProj_ne_vertex P hord 0
  have ht₀_nek₀ : t₀ ≠ P.vertex k₀ := oppProj_ne_left P hord 0
  have ht₀_nej : t₀ ≠ P.vertex j := oppProj_ne_right P hord 0
  have hO_ne0 : O ≠ P.vertex 0 := (diagInter_ne_endpoints P hord 0).1
  have hO_net₀ : O ≠ t₀ := (diagInter_ne_endpoints P hord 0).2.1
  have hO_nej : O ≠ P.vertex j := (diagInter_ne_endpoints P hord 0).2.2.1
  have hO_netj : O ≠ tj := (diagInter_ne_endpoints P hord 0).2.2.2
  have hO_nek₀ : O ≠ P.vertex k₀ := fun h ↦ by
    have h0 := dist_pos.2 hO_ne0
    rw [dist_comm O, ← hdist_O k₀, ← h, dist_self] at h0
    exact lt_irrefl 0 h0
  let β : ℝ := UpperHalfPlane.interiorAngle (P.vertex 0) t₀ (P.vertex k₀)
  have hβ_right : UpperHalfPlane.interiorAngle (P.vertex 0) t₀ (P.vertex j) = β := by
    have hc1 := rightTriangle_cos_angle ht₀_ne0 ht₀_nek₀ (interiorAngle_oppProj_left P hord 0)
    have hc2 := rightTriangle_cos_angle ht₀_ne0 ht₀_nej (interiorAngle_oppProj_right P hord 0)
    rw [← hd_km_j] at hc2
    have hcos : Real.cos (UpperHalfPlane.interiorAngle (P.vertex 0) t₀ (P.vertex j)) =
        Real.cos β := by
      rw [hc2, ← hc1]
    exact Real.injOn_cos
      ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩
      ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩ hcos
  have ht₀_mem_side0 : t₀ ∈ leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex 1)) := by
    simpa only [zero_add] using oppProj_mem_leftHalfPlane_side P hord (i := 0) (k := 0) hk₀_ne0.symm
  have ht₀_mem_side_neg1 : t₀ ∈ leftHalfPlane (geodesicBetween (P.vertex (-1)) (P.vertex 0)) := by
    have h := oppProj_mem_leftHalfPlane_side P hord (i := 0) (k := -1) hneg1_ne_k₀
    simpa only [neg_add_cancel] using h
  have ht₀_mem_diag_k₀ : t₀ ∈ leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex k₀)) := by
    obtain ⟨s, hs, hline⟩ := exists_param_oppProj P hord 0
    have h0_cl : geodesicLine (geodesicBetween (P.vertex k₀) (P.vertex j)) 0 ∈
        closure (leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex k₀))) := by
      rw [geodesicLine_geodesicBetween_zero, closure_leftHalfPlane]
      exact Or.inr (mem_range_geodesicLine_geodesicBetween_right _ _)
    have hd_cl : geodesicLine (geodesicBetween (P.vertex k₀) (P.vertex j))
        (dist (P.vertex k₀) (P.vertex j)) ∈
        closure (leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex k₀))) := by
      rw [geodesicLine_geodesicBetween_dist]
      exact subset_closure (P.vertex_add_one_mem_leftHalfPlane hk₀_ne0.symm hj_ne0.symm)
    have hne_range : Set.range (geodesicLine (geodesicBetween (P.vertex k₀) (P.vertex j))) ≠
        Set.range (geodesicLine (geodesicBetween (P.vertex 0) (P.vertex k₀))) := fun hr ↦
      vertex_notMem_oppSideLine P hord 0 (hr ▸ mem_range_geodesicLine_geodesicBetween_left _ _)
    change oppProj P hord 0 ∈ leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex k₀))
    rw [← hline]
    exact geodesicLine_mem_leftHalfPlane_of_mem_closure hs.1 hs.2 h0_cl hd_cl hne_range
  have hvj_mem_k₀ : P.vertex j ∈ leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex k₀)) :=
    P.vertex_add_one_mem_leftHalfPlane hk₀_ne0.symm hj_ne0.symm
  have hvj_mem_t₀ : P.vertex j ∈ leftHalfPlane (geodesicBetween (P.vertex 0) t₀) :=
    oppVertex_next_mem_leftHalfPlane_projLine P hord 0
  have hv_neg1_mem_t₀ : P.vertex (-1) ∈ leftHalfPlane (geodesicBetween (P.vertex 0) t₀) :=
    mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane (P.vertex_ne_vertex_sub_one 0).symm
      ht₀_mem_side_neg1
  have hvk₀_notMem_t₀ :
      P.vertex k₀ ∉ Set.range (geodesicLine (geodesicBetween (P.vertex 0) t₀)) := by
    intro hr
    have ht₀_seg : t₀ ∈ geodesicSegment (P.vertex k₀) (P.vertex j) := by
      have hs := oppProj_mem_side P hord 0
      rwa [P.side_def] at hs
    have hline_eq := range_geodesicLine_eq_of_mem ht₀_nek₀.symm
      hr (mem_range_geodesicLine_geodesicBetween_right _ _)
      (mem_range_geodesicLine_geodesicBetween_left _ _)
      (geodesicSegment_subset_range_geodesicLine _ _ ht₀_seg)
    exact notMem_range_geodesicLine_of_mem_leftHalfPlane hvj_mem_t₀
      (hline_eq ▸ mem_range_geodesicLine_geodesicBetween_right _ _)
  have hβ_pos : 0 < β := TauCeti.UpperHalfPlane.interiorAngle_pos hvk₀_notMem_t₀
  have h2β : UpperHalfPlane.interiorAngle (P.vertex 0) (P.vertex k₀) (P.vertex j) = 2 * β := by
    rw [TauCeti.UpperHalfPlane.interiorAngle_add ht₀_mem_diag_k₀ hvj_mem_k₀ hvj_mem_t₀,
      UpperHalfPlane.interiorAngle_comm (P.vertex 0) t₀ (P.vertex k₀), hβ_right]
    ring
  have hgb_0t : geodesicBetween (P.vertex 0) t₀ = geodesicBetween (P.vertex 0) O := by
    obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_leftSeg P hord 0)
    have hd_O : dist (P.vertex 0) O = s := by
      rw [show O = diagInter P hord 0 from rfl, ← hline]
      conv_lhs =>
        arg 1; rw [← geodesicLine_geodesicBetween_zero (P.vertex 0) (oppProj P hord 0)]
      rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs.1]
    refine eq_geodesicBetween_of_geodesicLine_eq hO_ne0.symm
      (geodesicLine_geodesicBetween_zero (P.vertex 0) (oppProj P hord 0)) ?_
    rw [hd_O]
    exact hline
  let γ : ℝ := P.interiorAngle 0
  have hγ_split : γ = UpperHalfPlane.interiorAngle (P.vertex 0) (P.vertex 1) t₀ +
      UpperHalfPlane.interiorAngle (P.vertex 0) t₀ (P.vertex (-1)) := by
    have hv_neg1_side0 : P.vertex (-1) ∈
        leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex 1)) := by
      simpa only [zero_add] using P.vertex_mem_leftHalfPlane 0 (-1) hneg1_ne0
        (by simpa only [zero_add] using hneg1_ne1)
    have hγ_def : γ = UpperHalfPlane.interiorAngle (P.vertex 0) (P.vertex (-1)) (P.vertex 1) := by
      dsimp only [γ]; rw [P.interiorAngle_def 0, zero_sub, zero_add]
    rw [← TauCeti.UpperHalfPlane.interiorAngle_add ht₀_mem_side0 hv_neg1_side0 hv_neg1_mem_t₀,
      UpperHalfPlane.interiorAngle_comm (P.vertex 0) (P.vertex (-1)) (P.vertex 1), ← hγ_def]
  have hO_ne1 : O ≠ P.vertex 1 := fun h ↦ by
    have h0 := dist_pos.2 hO_ne0
    rw [dist_comm O, ← hdist_O 1, ← h, dist_self] at h0
    exact lt_irrefl 0 h0
  have hO_base_eq : UpperHalfPlane.interiorAngle (P.vertex 0) (P.vertex 1) t₀ =
      UpperHalfPlane.interiorAngle (P.vertex 0) t₀ (P.vertex (-1)) := by
    have h1 : UpperHalfPlane.interiorAngle (P.vertex 0) (P.vertex 1) t₀ =
        UpperHalfPlane.interiorAngle (P.vertex 0) O (P.vertex 1) := by
      rw [UpperHalfPlane.interiorAngle_def, hgb_0t, ← UpperHalfPlane.interiorAngle_def,
        UpperHalfPlane.interiorAngle_comm (P.vertex 0) O (P.vertex 1)]
    have h2 : UpperHalfPlane.interiorAngle (P.vertex 0) t₀ (P.vertex (-1)) =
        UpperHalfPlane.interiorAngle (P.vertex 0) O (P.vertex (-1)) := by
      rw [UpperHalfPlane.interiorAngle_def, hgb_0t, ← UpperHalfPlane.interiorAngle_def]
    have hO_base_cyc : UpperHalfPlane.interiorAngle (P.vertex 0) O (P.vertex (-1)) =
        UpperHalfPlane.interiorAngle (P.vertex 1) O (P.vertex 0) := by
      have hg_0 : g_cyc • P.vertex 0 = P.vertex 1 := by simpa only [zero_add] using hg_cyc 0
      have hg_neg1 : g_cyc • P.vertex (-1) = P.vertex 0 := by
        simpa only [neg_add_cancel] using hg_cyc (-1)
      have hg_fix' : g_cyc • O = O := hg_fix
      calc UpperHalfPlane.interiorAngle (P.vertex 0) O (P.vertex (-1))
          = UpperHalfPlane.interiorAngle (g_cyc • P.vertex 0) (g_cyc • O)
              (g_cyc • P.vertex (-1)) :=
            (TauCeti.UpperHalfPlane.interiorAngle_smul g_cyc hO_ne0.symm
              (by simpa only [zero_sub] using P.vertex_ne_vertex_sub_one 0)).symm
        _ = UpperHalfPlane.interiorAngle (P.vertex 1) O (P.vertex 0) := by
            rw [hg_0, hg_fix', hg_neg1]
    rw [h1, h2, hO_base_cyc]
    exact (isosceles_base_angles_eq hO_ne1 hO_ne0 hv01.symm
      (by rw [dist_comm O, dist_comm O, hdist_O 1])).symm
  have hγ_half_1 : UpperHalfPlane.interiorAngle (P.vertex 0) (P.vertex 1) t₀ = γ / 2 := by
    linarith
  have hγ_half_2 : UpperHalfPlane.interiorAngle (P.vertex 0) t₀ (P.vertex (-1)) = γ / 2 := by
    linarith
  have hO_mem_side0 : O ∈ leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex 1)) := by
    have h_v1_not_0O :
        P.vertex 1 ∉ Set.range (geodesicLine (geodesicBetween (P.vertex 0) t₀)) := by
      intro hr
      have hline_eq := range_geodesicLine_eq_of_mem hv01
        (mem_range_geodesicLine_geodesicBetween_left _ _) hr
        (mem_range_geodesicLine_geodesicBetween_left _ _)
        (mem_range_geodesicLine_geodesicBetween_right _ _)
      exact notMem_range_geodesicLine_of_mem_leftHalfPlane ht₀_mem_side0
        (hline_eq ▸ mem_range_geodesicLine_geodesicBetween_right _ _)
    obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_leftSeg P hord 0)
    have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦
      hO_ne0 ((geodesicLine_geodesicBetween_zero _ _).symm.trans (h0 ▸ hline)).symm
    have hs_lt : s < dist (P.vertex 0) t₀ := lt_of_le_of_ne hs.2 fun htop ↦
      hO_net₀ ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
    have h0_cl : geodesicLine (geodesicBetween (P.vertex 0) t₀) 0 ∈
        closure (leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex 1))) := by
      rw [geodesicLine_geodesicBetween_zero, closure_leftHalfPlane]
      exact Or.inr (mem_range_geodesicLine_geodesicBetween_left _ _)
    have hd_cl : geodesicLine (geodesicBetween (P.vertex 0) t₀) (dist (P.vertex 0) t₀) ∈
        closure (leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex 1))) := by
      rw [geodesicLine_geodesicBetween_dist]
      exact subset_closure ht₀_mem_side0
    have hne_range : Set.range (geodesicLine (geodesicBetween (P.vertex 0) t₀)) ≠
        Set.range (geodesicLine (geodesicBetween (P.vertex 0) (P.vertex 1))) := fun hr ↦
      notMem_range_geodesicLine_of_mem_leftHalfPlane ht₀_mem_side0
        (hr ▸ mem_range_geodesicLine_geodesicBetween_right _ _)
    rw [show O = diagInter P hord 0 from rfl, ← hline]
    exact geodesicLine_mem_leftHalfPlane_of_mem_closure hs_pos hs_lt h0_cl hd_cl hne_range
  have hO_cent_angle : UpperHalfPlane.interiorAngle O (P.vertex 0) (P.vertex 1) =
      2 * Real.pi / n := by
    have ht_j_seg : tj ∈ geodesicSegment (P.vertex 0) (P.vertex 1) := by
      have hs := oppProj_mem_side P hord j
      rwa [P.side_def, hj_opp, zero_add] at hs
    have ht_j_ne0 : tj ≠ P.vertex 0 := by simpa [hj_opp] using oppProj_ne_left P hord j
    have ht_j_ne1 : tj ≠ P.vertex 1 := by simpa [hj_opp, zero_add] using oppProj_ne_right P hord j
    have hgb_Oj : geodesicBetween O tj = geodesicBetween (P.vertex j) tj *
        ↑(dilation (dist (P.vertex j) O)) := by
      obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_rightSeg P hord 0)
      have hs_lt : s < dist (P.vertex j) tj := lt_of_le_of_ne hs.2 fun htop ↦
        hO_netj ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
      have hd_jO : dist (P.vertex j) O = s := by
        rw [show O = diagInter P hord 0 from rfl,
          ← geodesicLine_geodesicBetween_zero (P.vertex j) tj, ← hline, dist_geodesicLine,
          zero_sub, abs_neg, abs_of_nonneg hs.1]
      rw [hd_jO, show O = diagInter P hord 0 from rfl, ← hline]
      conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_dist (P.vertex j) tj]
      exact geodesicBetween_geodesicLine_of_lt _ hs_lt
    have hgb_O_tj_swap : geodesicBetween tj O = geodesicBetween tj (P.vertex j) := by
      obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 (diagInter_mem_rightSeg P hord 0)
      have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦
        hO_nej ((geodesicLine_geodesicBetween_zero _ _).symm.trans (h0 ▸ hline)).symm
      have hs_lt : s < dist (P.vertex j) tj := lt_of_le_of_ne hs.2 fun htop ↦
        hO_netj ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
      set g' := geodesicBetween (P.vertex j) tj
      set d' := dist (P.vertex j) tj
      have hO_eq_s : O = geodesicLine g' s := hline.symm
      have htj_eq_d : tj = geodesicLine g' d' := (geodesicLine_geodesicBetween_dist _ _).symm
      have hvj_eq_0 : P.vertex j = geodesicLine g' 0 :=
        (geodesicLine_geodesicBetween_zero _ _).symm
      have hne_sd : geodesicLine g' s ≠ geodesicLine g' d' := by
        rw [← hO_eq_s, ← htj_eq_d]; exact hO_netj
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
    have h90_0 : UpperHalfPlane.interiorAngle tj O (P.vertex 0) = Real.pi / 2 := by
      have h := interiorAngle_oppProj_left P hord j
      rw [hj_opp] at h
      rw [UpperHalfPlane.interiorAngle_def, hgb_O_tj_swap, ← UpperHalfPlane.interiorAngle_def]
      exact h
    have h90_1 : UpperHalfPlane.interiorAngle tj O (P.vertex 1) = Real.pi / 2 := by
      have h := interiorAngle_oppProj_right P hord j
      rw [hj_opp, zero_add] at h
      rw [UpperHalfPlane.interiorAngle_def, hgb_O_tj_swap, ← UpperHalfPlane.interiorAngle_def]
      exact h
    have hc_dist0 := rightTriangle_cosh_hypotenuse hO_netj.symm ht_j_ne0 h90_0
    have hc_dist1 := rightTriangle_cosh_hypotenuse hO_netj.symm ht_j_ne1 h90_1
    have hdist_tj01 : dist tj (P.vertex 0) = dist tj (P.vertex 1) := by
      have hcO : Real.cosh (dist tj O) ≠ 0 := (Real.cosh_pos _).ne'
      have hcosh : Real.cosh (dist tj (P.vertex 0)) = Real.cosh (dist tj (P.vertex 1)) := by
        have hd_eq : dist O (P.vertex 0) = dist O (P.vertex 1) := by
          rw [dist_comm O, dist_comm O, hdist_O 1]
        have h1 : Real.cosh (dist tj O) * Real.cosh (dist tj (P.vertex 0)) =
            Real.cosh (dist tj O) * Real.cosh (dist tj (P.vertex 1)) := by
          rw [← hc_dist0, ← hc_dist1, hd_eq]
        exact mul_left_cancel₀ hcO h1
      have h1 := Real.cosh_le_cosh.1 hcosh.le
      have h2 := Real.cosh_le_cosh.1 hcosh.ge
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h1 h2
      exact le_antisymm h1 h2
    have hphi_0 : UpperHalfPlane.interiorAngle O (P.vertex 0) tj = Real.pi / n := by
      have h := hreg.butterflyAnglePhi_eq 0
      rw [butterflyAnglePhi_def] at h
      exact h
    have hphi_1 : UpperHalfPlane.interiorAngle O tj (P.vertex 1) = Real.pi / n := by
      have hcos0 := rightTriangle_cos_angle hO_netj.symm ht_j_ne0 h90_0
      have hcos1 := rightTriangle_cos_angle hO_netj.symm ht_j_ne1 h90_1
      have hd_eq : dist O (P.vertex 0) = dist O (P.vertex 1) := by
        rw [dist_comm O, dist_comm O, hdist_O 1]
      have hcos_eq : Real.cos (UpperHalfPlane.interiorAngle O tj (P.vertex 1)) =
          Real.cos (UpperHalfPlane.interiorAngle O (P.vertex 0) tj) := by
        rw [UpperHalfPlane.interiorAngle_comm O tj (P.vertex 0), hcos0, hcos1, hd_eq]
      have hang := Real.injOn_cos
        ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩
        ⟨UpperHalfPlane.interiorAngle_nonneg _ _ _, UpperHalfPlane.interiorAngle_le_pi _ _ _⟩
        hcos_eq
      rw [hang, hphi_0]
    have hv1_left_O0 : P.vertex 1 ∈ leftHalfPlane (geodesicBetween O (P.vertex 0)) := by
      have h := mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hv01 hO_mem_side0
      exact mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hO_ne1.symm h
    have htj_left_O0 : tj ∈ leftHalfPlane (geodesicBetween O (P.vertex 0)) := by
      obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 ht_j_seg
      have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦
        ht_j_ne0 ((geodesicLine_geodesicBetween_zero _ _).symm.trans (h0 ▸ hline)).symm
      have hs_lt : s < dist (P.vertex 0) (P.vertex 1) := lt_of_le_of_ne hs.2 fun htop ↦
        ht_j_ne1 ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
      have h0_cl : geodesicLine (geodesicBetween (P.vertex 0) (P.vertex 1)) 0 ∈
          closure (leftHalfPlane (geodesicBetween O (P.vertex 0))) := by
        rw [geodesicLine_geodesicBetween_zero, closure_leftHalfPlane]
        exact Or.inr (mem_range_geodesicLine_geodesicBetween_right _ _)
      have hd_cl : geodesicLine (geodesicBetween (P.vertex 0) (P.vertex 1))
          (dist (P.vertex 0) (P.vertex 1)) ∈
          closure (leftHalfPlane (geodesicBetween O (P.vertex 0))) := by
        rw [geodesicLine_geodesicBetween_dist]
        exact subset_closure hv1_left_O0
      have hne_range : Set.range (geodesicLine (geodesicBetween (P.vertex 0) (P.vertex 1))) ≠
          Set.range (geodesicLine (geodesicBetween O (P.vertex 0))) := fun hr ↦
        notMem_range_geodesicLine_of_mem_leftHalfPlane hv1_left_O0
          (hr ▸ mem_range_geodesicLine_geodesicBetween_right _ _)
      rw [← hline]
      exact geodesicLine_mem_leftHalfPlane_of_mem_closure hs_pos hs_lt h0_cl hd_cl hne_range
    have hv1_left_Otj : P.vertex 1 ∈ leftHalfPlane (geodesicBetween O tj) := by
      have hO_side_tj1 : O ∈ leftHalfPlane (geodesicBetween tj (P.vertex 1)) := by
        obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 ht_j_seg
        have hs_lt : s < dist (P.vertex 0) (P.vertex 1) := lt_of_le_of_ne hs.2 fun htop ↦
          ht_j_ne1 ((geodesicLine_geodesicBetween_dist _ _).symm.trans (htop ▸ hline)).symm
        have hL := leftHalfPlane_geodesicBetween_geodesicLine_of_lt
          (geodesicBetween (P.vertex 0) (P.vertex 1)) hs_lt
        rw [geodesicLine_geodesicBetween_dist, hline] at hL
        rw [hL]
        exact hO_mem_side0
      exact mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hO_ne1.symm
        (mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane ht_j_ne1 hO_side_tj1)
    rw [TauCeti.UpperHalfPlane.interiorAngle_add htj_left_O0 hv1_left_O0 hv1_left_Otj,
      hphi_0, hphi_1]
    ring
  have hγ_bound : γ + 2 * Real.pi / n ≤ Real.pi := by
    have hnot_line : P.vertex 1 ∉ Set.range (geodesicLine (geodesicBetween O (P.vertex 0))) := by
      have h := mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hv01 hO_mem_side0
      have hv1 := mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hO_ne1.symm h
      exact notMem_range_geodesicLine_of_mem_leftHalfPlane hv1
    have hsum := TauCeti.UpperHalfPlane.interiorAngle_add_add_le_pi hO_ne0 hnot_line
    have h1 : UpperHalfPlane.interiorAngle (P.vertex 0) (P.vertex 1) O = γ / 2 := by
      rw [UpperHalfPlane.interiorAngle_def, ← hgb_0t, ← UpperHalfPlane.interiorAngle_def,
        hγ_half_1]
    have h2 : UpperHalfPlane.interiorAngle (P.vertex 1) O (P.vertex 0) = γ / 2 := by
      rw [← isosceles_base_angles_eq hO_ne0 hO_ne1 hv01
          (by rw [dist_comm O, dist_comm O, hdist_O 1]),
        UpperHalfPlane.interiorAngle_comm, h1]
    linarith [hO_cent_angle]
  have hβ_bound : 2 * β ≤ Real.pi / n := by
    have hnot_line : P.vertex k₀ ∉ Set.range (geodesicLine (geodesicBetween O (P.vertex 0))) := by
      have hgb_0O : Set.range (geodesicLine (geodesicBetween O (P.vertex 0))) =
          Set.range (geodesicLine (geodesicBetween (P.vertex 0) t₀)) := by
        rw [range_geodesicLine_geodesicBetween_swap (P.vertex 0) O, ← hgb_0t]
      rw [hgb_0O]
      exact hvk₀_notMem_t₀
    have hsum := TauCeti.UpperHalfPlane.interiorAngle_add_add_le_pi hO_ne0 hnot_line
    have h_iso : UpperHalfPlane.interiorAngle (P.vertex k₀) O (P.vertex 0) = β := by
      have hb1 : UpperHalfPlane.interiorAngle (P.vertex 0) O (P.vertex k₀) = β := by
        rw [UpperHalfPlane.interiorAngle_def, ← hgb_0t, ← UpperHalfPlane.interiorAngle_def]
      rw [← isosceles_base_angles_eq hO_ne0 hO_nek₀
        (P.vertex_injective.ne hk₀_ne0.symm) (by rw [dist_comm O, dist_comm O, hdist_O k₀]), hb1]
    have h_cent_k₀ : UpperHalfPlane.interiorAngle O t₀ (P.vertex k₀) = Real.pi / n := by
      have hgm_tj : (g_cyc ^ m) • tj = t₀ := by
        have hopp_step : ∀ k : Fin n, g_cyc • oppProj P hord k = oppProj P hord (k + 1) :=
          cyclicShift_oppProj_step hord hg_cyc
        have hopp_pow : ∀ (r : ℕ) (k : Fin n),
            (g_cyc ^ r) • oppProj P hord k = oppProj P hord (k + idxFin n r) := by
          intro r; induction r with
          | zero => intro k; simp [idxFin_zero]
          | succ r ih => intro k; rw [pow_succ', mul_smul, ih, hopp_step, idxFin_succ, add_assoc]
        rw [show (tj : ℍ) = oppProj P hord j from rfl, hopp_pow, hj_val,
          show idxFin n (m + 1) + idxFin n m = 0 from by
            ext
            simp [idxFin, hn_eq, Fin.val_add,
              Nat.mod_eq_of_lt (by omega : m + 1 < 2 * m + 1),
              Nat.mod_eq_of_lt (by omega : m < 2 * m + 1),
              show m + 1 + m = 2 * m + 1 by omega]]
      have hgm_fix : (g_cyc ^ m) • O = O := by
        have h : ∀ r : ℕ, (g_cyc ^ r) • O = O := by
          intro r; induction r with
          | zero => simp
          | succ r ih => rw [pow_succ', mul_smul, ih, hg_fix]
        exact h m
      have hgm_v0 : (g_cyc ^ m) • P.vertex 0 = P.vertex k₀ := by
        rw [hg_pow, zero_add, hk₀_val]
      have h_eq : UpperHalfPlane.interiorAngle O tj (P.vertex 0) =
          UpperHalfPlane.interiorAngle O t₀ (P.vertex k₀) := by
        conv_rhs =>
          rw [← hgm_fix, ← hgm_tj, ← hgm_v0,
            TauCeti.UpperHalfPlane.interiorAngle_smul (g_cyc ^ m) hO_netj hO_ne0]
      have hphi := hreg.butterflyAnglePhi_eq 0
      rw [butterflyAnglePhi_def] at hphi
      dsimp only [O, tj] at h_eq
      rw [← h_eq, UpperHalfPlane.interiorAngle_comm]
      exact hphi
    have h_supp_ang : UpperHalfPlane.interiorAngle O (P.vertex 0) (P.vertex k₀) =
        Real.pi - UpperHalfPlane.interiorAngle O t₀ (P.vertex k₀) :=
      interiorAngle_segment_suppl (diagInter_mem_leftSeg P hord 0) hO_ne0 hO_net₀
    have h_iso1 : UpperHalfPlane.interiorAngle (P.vertex 0) (P.vertex k₀) O = β := by
      rw [UpperHalfPlane.interiorAngle_def, ← hgb_0t, ← UpperHalfPlane.interiorAngle_def,
        UpperHalfPlane.interiorAngle_comm]
    linarith
  have hγ4β : γ + 4 * β ≤ Real.pi := by
    have hmul : 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / n) := mul_div_assoc _ _ _
    linarith
  let ψ : ℝ := UpperHalfPlane.interiorAngle (P.vertex 0) (P.vertex 1) (P.vertex j)
  have hψ_eq : ψ = γ / 2 + β := by
    dsimp only [ψ]
    have hvj_side0 : P.vertex j ∈ leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex 1)) := by
      simpa only [zero_add] using P.vertex_mem_leftHalfPlane 0 j hj_ne0
        (by simpa only [zero_add] using hj_ne1)
    rw [TauCeti.UpperHalfPlane.interiorAngle_add ht₀_mem_side0 hvj_side0 hvj_mem_t₀, hγ_half_1,
      hβ_right]
  have ht_j_seg : tj ∈ geodesicSegment (P.vertex 0) (P.vertex 1) := by
    have hs := oppProj_mem_side P hord j
    rwa [P.side_def, hj_opp, zero_add] at hs
  have ht_j_ne0 : tj ≠ P.vertex 0 := by simpa [hj_opp] using oppProj_ne_left P hord j
  have ht_j_nej : tj ≠ P.vertex j := oppProj_ne_vertex P hord j
  have hgb_0_tj : geodesicBetween (P.vertex 0) (P.vertex 1) = geodesicBetween (P.vertex 0) tj := by
    obtain ⟨s, hs, hline⟩ := (mem_geodesicSegment_iff _ _ _).1 ht_j_seg
    have hd_tj : dist (P.vertex 0) tj = s := by
      rw [← hline]
      conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero (P.vertex 0) (P.vertex 1)]
      rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs.1]
    refine eq_geodesicBetween_of_geodesicLine_eq ht_j_ne0.symm
      (geodesicLine_geodesicBetween_zero (P.vertex 0) (P.vertex 1)) ?_
    rw [hd_tj]
    exact hline
  have hψ_lt_pi2 : ψ < Real.pi / 2 := by
    have hvj_not_side0 : P.vertex j ∉
        Set.range (geodesicLine (geodesicBetween (P.vertex 0) (P.vertex 1))) := by
      simpa only [zero_add] using P.vertex_notMem_range_geodesicLine hj_ne0
        (by simpa only [zero_add] using hj_ne1)
    have hvj_not_0tj : P.vertex j ∉
        Set.range (geodesicLine (geodesicBetween (P.vertex 0) tj)) := by
      rwa [← hgb_0_tj]
    have hsum := TauCeti.UpperHalfPlane.interiorAngle_add_add_le_pi ht_j_ne0.symm hvj_not_0tj
    have h90 : UpperHalfPlane.interiorAngle tj (P.vertex j) (P.vertex 0) = Real.pi / 2 := by
      have h := interiorAngle_oppProj_left P hord j
      rw [hj_opp] at h
      exact h
    have hang_j_pos : 0 < UpperHalfPlane.interiorAngle (P.vertex j) (P.vertex 0) tj := by
      refine TauCeti.UpperHalfPlane.interiorAngle_pos fun hr ↦ ?_
      have hline_eq := range_geodesicLine_eq_of_mem ht_j_ne0.symm
        (mem_range_geodesicLine_geodesicBetween_right _ _) hr
        (mem_range_geodesicLine_geodesicBetween_left _ _)
        (mem_range_geodesicLine_geodesicBetween_right _ _)
      exact hvj_not_0tj (hline_eq ▸ mem_range_geodesicLine_geodesicBetween_left _ _)
    have hψ_tj : ψ = UpperHalfPlane.interiorAngle (P.vertex 0) tj (P.vertex j) := by
      dsimp only [ψ]
      rw [UpperHalfPlane.interiorAngle_def, hgb_0_tj, ← UpperHalfPlane.interiorAngle_def]
    linarith
  have hψ_pos : 0 < ψ := by
    dsimp only [ψ]
    refine TauCeti.UpperHalfPlane.interiorAngle_pos ?_
    simpa only [zero_add] using P.vertex_notMem_range_geodesicLine hj_ne0
      (by simpa only [zero_add] using hj_ne1)
  have hsin_ψ : Real.sin ψ = Real.sinh w / Real.sinh L := by
    have h90 : UpperHalfPlane.interiorAngle tj (P.vertex 0) (P.vertex j) = Real.pi / 2 := by
      have h := interiorAngle_oppProj_left P hord j
      rw [hj_opp, UpperHalfPlane.interiorAngle_comm] at h
      exact h
    have hsin := rightTriangle_sin_angle ht_j_ne0 ht_j_nej h90
    have hψ_tj : ψ = UpperHalfPlane.interiorAngle (P.vertex 0) tj (P.vertex j) := by
      dsimp only [ψ]
      rw [UpperHalfPlane.interiorAngle_def, hgb_0_tj, ← UpperHalfPlane.interiorAngle_def]
    rw [← hψ_tj, dist_comm tj (P.vertex j), dist_vertex_oppProj P hord j] at hsin
    exact hsin
  refine le_minimalWidth_of_forall P fun g hg ↦ ?_
  have hg_orient : ∃ g₁ : PSL(2, ℝ), UpperHalfPlane.IsSupportingLine g₁ P.carrier ∧
      P.carrier ⊆ closure (leftHalfPlane g₁) ∧
      UpperHalfPlane.widthAlong P.carrier g₁ = UpperHalfPlane.widthAlong P.carrier g := by
    rcases (UpperHalfPlane.isSupportingLine_iff.1 hg).2 with hL | hR
    · exact ⟨g, hg, hL, rfl⟩
    · refine ⟨g * pslS, isSupportingLine_mul_pslS.2 hg, ?_, widthAlong_mul_pslS g P.carrier⟩
      rwa [leftHalfPlane_mul_pslS]
  obtain ⟨g₁, hg₁_supp, hg₁_L, hg₁_w⟩ := hg_orient
  obtain ⟨i, hi_mem⟩ := supporting_hits_vertex P hg₁_supp hg₁_L
  let r_shift := n - i.val
  let h_rot : PSL(2, ℝ) := g_cyc ^ r_shift
  have h_rot_v : h_rot • P.vertex i = P.vertex 0 := by
    dsimp only [h_rot]
    rw [hg_pow]
    congr 1
    ext
    simp [idxFin, Fin.val_add, r_shift, show i.val + (n - i.val) = n by
      have := i.isLt; omega]
  let g₂ := h_rot * g₁
  have h_rot_carrier : h_rot • P.carrier = P.carrier := by
    have hstep_P : g_cyc • P.carrier = P.carrier := by
      rw [← P.carrier_smul g_cyc]
      ext z
      rw [(g_cyc • P).mem_carrier_iff, P.mem_carrier_iff]
      constructor
      · intro hz k
        simpa only [P.vertex_smul, hg_cyc, sub_add_cancel] using hz (k - 1)
      · intro hz k
        simpa only [P.vertex_smul, hg_cyc] using hz (k + 1)
    have hpow_P : ∀ r : ℕ, (g_cyc ^ r) • P.carrier = P.carrier := by
      intro r; induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', mul_smul, ih, hstep_P]
    exact hpow_P r_shift
  have hg₂_supp : UpperHalfPlane.IsSupportingLine g₂ P.carrier := by
    have hs := (isSupportingLine_smul_iff h_rot g₁ P.carrier).2 hg₁_supp
    rwa [h_rot_carrier] at hs
  have hg₂_L : P.carrier ⊆ closure (leftHalfPlane g₂) := by
    have hL := Set.smul_set_mono (a := h_rot) hg₁_L
    rwa [h_rot_carrier, ← closure_smul, smul_leftHalfPlane] at hL
  have hg₂_w : UpperHalfPlane.widthAlong P.carrier g₂ = UpperHalfPlane.widthAlong P.carrier g := by
    rw [← hg₁_w, ← widthAlong_smul h_rot g₁ P.carrier, h_rot_carrier]
  have hv0_mem_g₂ : P.vertex 0 ∈ Set.range (geodesicLine g₂) := by
    rw [← h_rot_v, show g₂ = h_rot * g₁ from rfl, ← smul_range_geodesicLine]
    exact Set.smul_mem_smul_set hi_mem
  obtain ⟨s₀, hs₀_eq⟩ := hv0_mem_g₂
  let q : PSL(2, ℝ) := (g₂ * ↑(dilation s₀))⁻¹
  have hqg₂ : q * g₂ = ↑(dilation (-s₀)) := by
    dsimp only [q]
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, ← QuotientGroup.mk_inv]
    congr 1
    exact inv_eq_of_mul_eq_one_right (by rw [← dilation_add, add_neg_cancel, dilation_zero])
  have hq_v0 : q • P.vertex 0 = UpperHalfPlane.I := by
    conv_lhs =>
      arg 2
      rw [← hs₀_eq, ← add_zero s₀, ← geodesicLine_mul_dilation g₂ s₀ 0, geodesicLine_zero]
    exact inv_smul_smul (g₂ * ↑(dilation s₀)) UpperHalfPlane.I
  have hq_L : q • P.carrier ⊆ closure (leftHalfPlane (1 : PSL(2, ℝ))) := by
    have hL := Set.smul_set_mono (a := q) hg₂_L
    rwa [← closure_smul, smul_leftHalfPlane, hqg₂, ← one_mul (↑(dilation (-s₀)) : PSL(2, ℝ)),
      leftHalfPlane_mul_dilation] at hL
  have hq_w :
      UpperHalfPlane.widthAlong (q • P.carrier) 1 = UpperHalfPlane.widthAlong P.carrier g := by
    rw [← hg₂_w, ← widthAlong_smul q g₂ P.carrier, hqg₂,
      ← one_mul (↑(dilation (-s₀)) : PSL(2, ℝ)), widthAlong_mul_dilation]
  have hq_supp : UpperHalfPlane.IsSupportingLine (1 : PSL(2, ℝ)) (q • P.carrier) := by
    rw [← isSupportingLine_mul_dilation (s := -s₀), one_mul, ← hqg₂, isSupportingLine_smul_iff]
    exact hg₂_supp
  have hre_nonpos : ∀ z ∈ q • P.carrier, z.re ≤ 0 := fun z hz ↦ by
    have h1 := hq_L hz
    rwa [mem_closure_leftHalfPlane_iff, inv_one, one_smul] at h1
  have hq_v1_ne : q • P.vertex 1 ≠ UpperHalfPlane.I := by
    rw [← hq_v0]; exact (MulAction.injective q).ne hv01.symm
  have hq_vn1_ne : q • P.vertex (-1) ≠ UpperHalfPlane.I := by
    rw [← hq_v0]; exact (MulAction.injective q).ne hv0n1.symm
  have hq_t0_ne : q • t₀ ≠ UpperHalfPlane.I := by
    rw [← hq_v0]; exact (MulAction.injective q).ne ht₀_ne0
  have hq_vk_ne : q • P.vertex k₀ ≠ UpperHalfPlane.I := by
    rw [← hq_v0]; exact (MulAction.injective q).ne (P.vertex_injective.ne hk₀_ne0)
  have hq_vj_ne : q • P.vertex j ≠ UpperHalfPlane.I := by
    rw [← hq_v0]; exact (MulAction.injective q).ne (P.vertex_injective.ne hj_ne0)
  obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ := exists_rotation_Icc_of_re_nonpos hq_v1_ne
    (hre_nonpos _ (Set.smul_mem_smul_set (P.vertex_mem_carrier 1)))
  obtain ⟨θ₂, hθ₂_mem, hθ₂_eq⟩ := exists_rotation_Icc_of_re_nonpos hq_vn1_ne
    (hre_nonpos _ (Set.smul_mem_smul_set (P.vertex_mem_carrier (-1))))
  obtain ⟨θt, hθt_mem, hθt_eq⟩ := exists_rotation_Icc_of_re_nonpos hq_t0_ne
    (hre_nonpos _ (Set.smul_mem_smul_set (oppProj_mem_carrier P hord 0)))
  obtain ⟨θm, hθm_mem, hθm_eq⟩ := exists_rotation_Icc_of_re_nonpos hq_vk_ne
    (hre_nonpos _ (Set.smul_mem_smul_set (P.vertex_mem_carrier k₀)))
  obtain ⟨θj, hθj_mem, hθj_eq⟩ := exists_rotation_Icc_of_re_nonpos hq_vj_ne
    (hre_nonpos _ (Set.smul_mem_smul_set (P.vertex_mem_carrier j)))
  have hrot_ang : ∀ {A B : ℍ} {θA θB : ℝ},
      θA ∈ Set.Icc 0 (Real.pi / 2) → θB ∈ Set.Icc 0 (Real.pi / 2) →
      geodesicBetween UpperHalfPlane.I A = ↑(rotation θA) →
      geodesicBetween UpperHalfPlane.I B = ↑(rotation θB) →
      UpperHalfPlane.interiorAngle UpperHalfPlane.I A B = 2 * |θA - θB| := by
    intro A B θA θB hA hB hAe hBe
    rw [UpperHalfPlane.interiorAngle_def, hAe, hBe]
    exact geodesicAngle_rotation_rotation (abs_le.2 ⟨by linarith [hA.1, hB.2],
      by linarith [hA.2, hB.1]⟩)
  have e12 : 2 * |θ₁ - θ₂| = γ := by
    have hγ_def : γ = UpperHalfPlane.interiorAngle (P.vertex 0) (P.vertex (-1)) (P.vertex 1) := by
      dsimp only [γ]; rw [P.interiorAngle_def 0, zero_sub, zero_add]
    rw [← hrot_ang hθ₁_mem hθ₂_mem hθ₁_eq hθ₂_eq, ← hq_v0,
      TauCeti.UpperHalfPlane.interiorAngle_smul q hv01 hv0n1,
      UpperHalfPlane.interiorAngle_comm, ← hγ_def]
  have et1 : 2 * |θt - θ₁| = γ / 2 := by
    rw [← hrot_ang hθt_mem hθ₁_mem hθt_eq hθ₁_eq, ← hq_v0,
      TauCeti.UpperHalfPlane.interiorAngle_smul q ht₀_ne0.symm hv01,
      UpperHalfPlane.interiorAngle_comm, hγ_half_1]
  have et2 : 2 * |θt - θ₂| = γ / 2 := by
    rw [← hrot_ang hθt_mem hθ₂_mem hθt_eq hθ₂_eq, ← hq_v0,
      TauCeti.UpperHalfPlane.interiorAngle_smul q ht₀_ne0.symm hv0n1, hγ_half_2]
  have etm : 2 * |θt - θm| = β := by
    rw [← hrot_ang hθt_mem hθm_mem hθt_eq hθm_eq, ← hq_v0,
      TauCeti.UpperHalfPlane.interiorAngle_smul q ht₀_ne0.symm (P.vertex_injective.ne hk₀_ne0.symm)]
  have etj : 2 * |θt - θj| = β := by
    rw [← hrot_ang hθt_mem hθj_mem hθt_eq hθj_eq, ← hq_v0,
      TauCeti.UpperHalfPlane.interiorAngle_smul q ht₀_ne0.symm (P.vertex_injective.ne hj_ne0.symm),
      hβ_right]
  have emj : 2 * |θm - θj| = 2 * β := by
    rw [← hrot_ang hθm_mem hθj_mem hθm_eq hθj_eq, ← hq_v0,
      TauCeti.UpperHalfPlane.interiorAngle_smul q (P.vertex_injective.ne hk₀_ne0.symm)
        (P.vertex_injective.ne hj_ne0.symm), h2β]
  have hγ_pos : 0 < γ := P.interiorAngle_pos 0
  have h2θ_pair : (ψ ≤ 2 * θm ∧ 2 * θm ≤ Real.pi - ψ) ∨
      (ψ ≤ 2 * θj ∧ 2 * θj ≤ Real.pi - ψ) := by
    have ht_mid : 2 * θt = θ₁ + θ₂ := by
      rcases le_total θt θ₁ with h1 | h1 <;> rcases le_total θt θ₂ with h2 | h2
      · rw [abs_of_nonpos (sub_nonpos.2 h1)] at et1
        rw [abs_of_nonpos (sub_nonpos.2 h2)] at et2
        have heq : θ₁ = θ₂ := by linarith
        rw [heq, sub_self, abs_zero, mul_zero] at e12
        linarith
      · rw [abs_of_nonpos (sub_nonpos.2 h1)] at et1
        rw [abs_of_nonneg (sub_nonneg.2 h2)] at et2
        linarith
      · rw [abs_of_nonneg (sub_nonneg.2 h1)] at et1
        rw [abs_of_nonpos (sub_nonpos.2 h2)] at et2
        linarith
      · rw [abs_of_nonneg (sub_nonneg.2 h1)] at et1
        rw [abs_of_nonneg (sub_nonneg.2 h2)] at et2
        have heq : θ₁ = θ₂ := by linarith
        rw [heq, sub_self, abs_zero, mul_zero] at e12
        linarith
    have hmj_cases : (2 * θm = 2 * θt - β ∧ 2 * θj = 2 * θt + β) ∨
        (2 * θm = 2 * θt + β ∧ 2 * θj = 2 * θt - β) := by
      rcases le_total θt θm with h1 | h1 <;> rcases le_total θt θj with h2 | h2
      · rw [abs_of_nonpos (sub_nonpos.2 h1)] at etm
        rw [abs_of_nonpos (sub_nonpos.2 h2)] at etj
        have heq : θm = θj := by linarith
        rw [heq, sub_self, abs_zero, mul_zero] at emj
        linarith
      · rw [abs_of_nonpos (sub_nonpos.2 h1)] at etm
        rw [abs_of_nonneg (sub_nonneg.2 h2)] at etj
        right; constructor <;> linarith
      · rw [abs_of_nonneg (sub_nonneg.2 h1)] at etm
        rw [abs_of_nonpos (sub_nonpos.2 h2)] at etj
        left; constructor <;> linarith
      · rw [abs_of_nonneg (sub_nonneg.2 h1)] at etm
        rw [abs_of_nonneg (sub_nonneg.2 h2)] at etj
        have heq : θm = θj := by linarith
        rw [heq, sub_self, abs_zero, mul_zero] at emj
        linarith
    let A := min (2 * θ₁) (2 * θ₂)
    let B := max (2 * θ₁) (2 * θ₂)
    have hAB_diff : B - A = γ := by
      dsimp only [A, B]
      rcases le_total (2 * θ₁) (2 * θ₂) with h | h
      · rw [min_eq_left h, max_eq_right h]
        rw [abs_of_nonpos (by linarith)] at e12
        linarith
      · rw [min_eq_right h, max_eq_left h]
        rw [abs_of_nonneg (by linarith)] at e12
        linarith
    have hA0 : 0 ≤ A := le_min (by linarith [hθ₁_mem.1]) (by linarith [hθ₂_mem.1])
    have hBpi : B ≤ Real.pi := max_le (by linarith [hθ₁_mem.2]) (by linarith [hθ₂_mem.2])
    have h2θt_mid : 2 * θt = (A + B) / 2 := by
      dsimp only [A, B]
      rcases le_total (2 * θ₁) (2 * θ₂) with h | h <;>
        [rw [min_eq_left h, max_eq_right h]; rw [min_eq_right h, max_eq_left h]] <;> linarith
    have h_either : (ψ ≤ 2 * θt + β ∧ 2 * θt + β ≤ Real.pi - ψ) ∨
        (ψ ≤ 2 * θt - β ∧ 2 * θt - β ≤ Real.pi - ψ) := by
      have hplus : 2 * θt + β = A + ψ := by linarith
      have hminus : 2 * θt - β = B - ψ := by linarith
      rw [hplus, hminus]
      rcases le_or_gt A (Real.pi - γ - 2 * β) with hle | hgt
      · left; exact ⟨by linarith, by linarith⟩
      · right; exact ⟨by linarith, by linarith⟩
    rcases hmj_cases with ⟨hm_eq, hj_eq⟩ | ⟨hm_eq, hj_eq⟩
    · rcases h_either with h | h
      · right; rwa [hj_eq]
      · left; rwa [hm_eq]
    · rcases h_either with h | h
      · left; rwa [hm_eq]
      · right; rwa [hj_eq]
  have hex_vertex_ge : ∃ v ∈ q • P.carrier, w ≤ dist v (nearestVertical v) := by
    rcases h2θ_pair with ⟨hm1, hm2⟩ | ⟨hj1, hj2⟩
    · refine ⟨q • P.vertex k₀, Set.smul_mem_smul_set (P.vertex_mem_carrier k₀), ?_⟩
      rw [le_dist_nearestVertical_iff hw.le (hre_nonpos _ (Set.smul_mem_smul_set
        (P.vertex_mem_carrier k₀)))]
      have hsin_le := sin_le_sin_of_mem_symm_Icc hψ_pos.le hψ_lt_pi2.le hm1 hm2
      have hdiv := neg_re_div_im_eq_sin_two_mul_sinh hq_vk_ne hθm_eq
      have hdist_eq : dist UpperHalfPlane.I (q • P.vertex k₀) = L := by
        rw [← hq_v0, (isometry_smul ℍ q).dist_eq, hd_km_j]
      rw [hdist_eq] at hdiv
      have hsinh_w : Real.sinh w = Real.sin ψ * Real.sinh L := by
        rw [hsin_ψ, div_mul_cancel₀ _ (Real.sinh_pos_iff.2 hL_pos).ne']
      have him_pos : 0 < (q • P.vertex k₀).im := (q • P.vertex k₀).im_pos
      have hdiv_le : Real.sinh w ≤ -(q • P.vertex k₀).re / (q • P.vertex k₀).im := by
        rw [hdiv, hsinh_w]
        exact mul_le_mul_of_nonneg_right hsin_le (Real.sinh_pos_iff.2 hL_pos).le
      rwa [le_div_iff₀ him_pos, mul_comm] at hdiv_le
    · refine ⟨q • P.vertex j, Set.smul_mem_smul_set (P.vertex_mem_carrier j), ?_⟩
      rw [le_dist_nearestVertical_iff hw.le (hre_nonpos _ (Set.smul_mem_smul_set
        (P.vertex_mem_carrier j)))]
      have hsin_le := sin_le_sin_of_mem_symm_Icc hψ_pos.le hψ_lt_pi2.le hj1 hj2
      have hdiv := neg_re_div_im_eq_sin_two_mul_sinh hq_vj_ne hθj_eq
      have hdist_eq : dist UpperHalfPlane.I (q • P.vertex j) = L := by
        rw [← hq_v0, (isometry_smul ℍ q).dist_eq]
      rw [hdist_eq] at hdiv
      have hsinh_w : Real.sinh w = Real.sin ψ * Real.sinh L := by
        rw [hsin_ψ, div_mul_cancel₀ _ (Real.sinh_pos_iff.2 hL_pos).ne']
      have him_pos : 0 < (q • P.vertex j).im := (q • P.vertex j).im_pos
      have hdiv_le : Real.sinh w ≤ -(q • P.vertex j).re / (q • P.vertex j).im := by
        rw [hdiv, hsinh_w]
        exact mul_le_mul_of_nonneg_right hsin_le (Real.sinh_pos_iff.2 hL_pos).le
      rwa [le_div_iff₀ him_pos, mul_comm] at hdiv_le
  have hqP_compact : IsCompact (q • P.carrier) := by
    rw [← P.carrier_smul q]; exact (q • P).isCompact_carrier
  have hqP_ne : (q • P.carrier).Nonempty :=
    ⟨UpperHalfPlane.I, hq_v0 ▸ Set.smul_mem_smul_set (P.vertex_mem_carrier 0)⟩
  obtain ⟨z_max, hz_max_mem, hz_max_isMax⟩ :=
    hqP_compact.exists_isMaxOn hqP_ne continuous_dist_nearestVertical.continuousOn
  set M := dist z_max (nearestVertical z_max)
  have hM_ge : w ≤ M := by
    obtain ⟨v, hv_mem, hv_ge⟩ := hex_vertex_ge
    exact hv_ge.trans (isMaxOn_iff.1 hz_max_isMax v hv_mem)
  have hM_pos : 0 < M := lt_of_lt_of_le hw hM_ge
  have hz_max_re_neg : z_max.re < 0 := by
    refine lt_of_le_of_ne (hre_nonpos z_max hz_max_mem) fun hz0 ↦ ?_
    have hcosh : Real.cosh M = 1 := by
      rw [cosh_dist_nearestVertical, hz0, zero_div, zero_pow two_ne_zero, add_zero, Real.sqrt_one]
    linarith [Real.one_lt_cosh.2 hM_pos.ne']
  have hsM_pos : 0 < Real.sinh M := Real.sinh_pos_iff.2 hM_pos
  have hcM_pos : 0 < Real.cosh M := Real.cosh_pos M
  set t_sup := -z_max.re * Real.cosh M / Real.sinh M
  have ht_sup_pos : 0 < t_sup := div_pos (mul_pos (neg_pos.2 hz_max_re_neg) hcM_pos) hsM_pos
  set g_sup := perpSemicircle (t_sup * Real.cosh M / Real.sinh M) (t_sup / Real.sinh M)
  have hz_max_on_sup : z_max ∈ Set.range (geodesicLine g_sup) :=
    mem_range_perpSemicircle_of_dist_nearestVertical hM_pos hz_max_re_neg rfl
  have hqP_right_sup : q • P.carrier ⊆ closure (rightHalfPlane g_sup) := by
    intro z hz
    have hz_re := hre_nonpos z hz
    have hz_leM : dist z (nearestVertical z) ≤ M := isMaxOn_iff.1 hz_max_isMax z hz
    have hz_cone := (dist_nearestVertical_le_iff hM_pos.le hz_re).1 hz_leM
    exact mem_closure_rightHalfPlane_perpSemicircle_of_cone hM_pos ht_sup_pos hz_re hz_cone
  have hg_sup_supp : UpperHalfPlane.IsSupportingLine g_sup (q • P.carrier) := by
    rw [UpperHalfPlane.isSupportingLine_iff]
    exact ⟨⟨z_max, hz_max_mem, hz_max_on_sup⟩, Or.inr hqP_right_sup⟩
  have hdist_M : M ≤ UpperHalfPlane.lineDist 1 g_sup :=
    lineDist_one_perpSemicircle_ge hM_pos ht_sup_pos
  have hle_width :
      UpperHalfPlane.lineDist 1 g_sup ≤ UpperHalfPlane.widthAlong (q • P.carrier) 1 := by
    rw [UpperHalfPlane.widthAlong_def]
    exact le_csSup (widthAlong_bddAbove hqP_compact 1 hq_supp) ⟨g_sup, hg_sup_supp, rfl⟩
  linarith [hM_ge, hdist_M, hle_width, hq_w]

end Papers.arxiv_2403_11360
