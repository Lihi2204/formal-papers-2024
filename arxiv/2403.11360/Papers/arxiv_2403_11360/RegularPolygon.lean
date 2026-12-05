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

public import Papers.arxiv_2403_11360.AreaFormula
import PaperLib.Geometry.Hyperbolic.GeodesicReflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle

/-!
# Regular Odd Hyperbolic Polygons of Thickness `w`

Formalizes the regular odd hyperbolic `n`-gons `\widetilde{R}` appearing in Section 4 (Theorem
4.2, and Corollary 4.3) of Ádám Sagmeister, *On the area of ordinary hyperbolic
reduced polygons* (`arXiv:2403.11360v1`):
1. Definition `IsRegularOddPolygon P w` of a regular odd hyperbolic `n`-gon of thickness `w`.
2. Cyclic rotational symmetry (`IsRegularOddPolygon.exists_cyclicShift_psl`) and constancy of all
   butterfly angles `φ_i` (`IsRegularOddPolygon.butterflyAnglePhi_const`).

## Main declarations

* `Papers.arxiv_2403_11360.IsRegularOddPolygon`: predicate characterizing a regular odd
  hyperbolic `n`-gon of thickness `w`.
* `Papers.arxiv_2403_11360.IsRegularOddPolygon.exists_cyclicShift_psl`: cyclic rotational
  isometry shifting vertices by one step.
* `Papers.arxiv_2403_11360.IsRegularOddPolygon.butterflyAnglePhi_const`: constancy of the
  butterfly angles `φ_i` across all indices.

## Source correspondence

* `main.tex` (v1), Section 4, Theorem 4.2 (`\label{thm:extremum}`,
  lines 286–302) and Corollary 4.3 (lines 356–373).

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

/-! ### Definition of Regular Odd Hyperbolic Polygons -/

/-- A compact convex `n`-gon `P` in `ℍ` is a *regular odd polygon of thickness `w`* if it is
ordinary reduced of thickness `w` (forcing `n` odd and `n ≥ 3`), all side lengths are equal,
and all interior angles are equal. -/
def IsRegularOddPolygon {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) (w : ℝ) : Prop :=
  P.IsOrdinaryReduced w ∧
    (∀ i : Fin n, dist (P.vertex i) (P.vertex (i + 1)) = dist (P.vertex 0) (P.vertex 1)) ∧
    (∀ i : Fin n, P.interiorAngle i = P.interiorAngle 0)

/-- Unfolded definition of `IsRegularOddPolygon`. -/
theorem isRegularOddPolygon_def {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) (w : ℝ) :
    IsRegularOddPolygon P w =
      (P.IsOrdinaryReduced w ∧
        (∀ i : Fin n, dist (P.vertex i) (P.vertex (i + 1)) = dist (P.vertex 0) (P.vertex 1)) ∧
        (∀ i : Fin n, P.interiorAngle i = P.interiorAngle 0)) := by
  rfl

/-- Equivalence characterization of `IsRegularOddPolygon`. -/
@[simp]
theorem isRegularOddPolygon_iff {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) (w : ℝ) :
    IsRegularOddPolygon P w ↔
      P.IsOrdinaryReduced w ∧
        (∀ i : Fin n, dist (P.vertex i) (P.vertex (i + 1)) = dist (P.vertex 0) (P.vertex 1)) ∧
        (∀ i : Fin n, P.interiorAngle i = P.interiorAngle 0) :=
  Iff.rfl

/-! ### Hyperbolic SAS Uniqueness and Rotational Symmetry -/

private lemma eq_of_dist_I_eq_of_angle_eq_of_re_pos {T₁ T₂ : ℍ} {d : ℝ} (hd : 0 < d)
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
  have hang₁ : UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 d) T₁ =
      2 * |θ₁| := by
    rw [UpperHalfPlane.interiorAngle_def, hgb1, hθ₁, geodesicAngle_one_rotation hθ₁_le]
  have hang₂ : UpperHalfPlane.interiorAngle UpperHalfPlane.I (geodesicLine 1 d) T₂ =
      2 * |θ₂| := by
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
      rw [← UpperHalfPlane.coe_re, hcoe, Complex.div_re, hden]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre_formula]
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0
      ((abs_le.1 hθ_le).2.trans (by linarith [Real.pi_pos]))
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(abs_le.1 hθ_le).1], (abs_le.1 hθ_le).2⟩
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

private lemma eq_of_dist_eq_of_interiorAngle_eq_of_mem_leftHalfPlane {A B C₁ C₂ : ℍ}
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
    (eq_of_dist_I_eq_of_angle_eq_of_re_pos (dist_pos.2 hAB.symm) hdist' hang' hre₁ hre₂)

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
      rw [dist_geodesicLine] at hd0
      linarith [abs_eq_zero.1 hd0]
    have hu₁B : geodesicLine g u₁ ≠ B := fun h ↦ by
      have hd0 : dist (geodesicLine g u₁) B = 0 := by rw [h, dist_self]
      conv_lhs at hd0 => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [dist_geodesicLine] at hd0
      linarith [abs_eq_zero.1 hd0]
    have hu₂B : geodesicLine g u₂ ≠ B := fun h ↦ by
      have hd0 : dist (geodesicLine g u₂) B = 0 := by rw [h, dist_self]
      conv_lhs at hd0 => rw [← geodesicLine_geodesicBetween_dist A B]
      rw [dist_geodesicLine] at hd0
      linarith [abs_eq_zero.1 hd0]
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
      rw [dist_geodesicLine, abs_of_neg (sub_neg.2 (lt_trans hlt hu₂d)), neg_sub]
      ring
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

private def finOfNat (n : ℕ) [NeZero n] (m : ℕ) : Fin n :=
  ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩

private lemma finOfNat_zero (n : ℕ) [NeZero n] : finOfNat n 0 = 0 :=
  Fin.ext (Nat.zero_mod n)

private lemma finOfNat_succ (n : ℕ) [NeZero n] (m : ℕ) :
    finOfNat n (m + 1) = finOfNat n m + 1 := by
  ext
  simp [finOfNat, Fin.val_add, Nat.add_mod]

private lemma finOfNat_val {n : ℕ} [NeZero n] (i : Fin n) : finOfNat n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- Cyclic rotational symmetry of a regular odd hyperbolic `n`-gon: there exists `g : PSL(2, ℝ)`
shifting `P.vertex i` to `P.vertex (i + 1)` for every `i : Fin n`. -/
theorem IsRegularOddPolygon.exists_cyclicShift_psl {n : ℕ} [NeZero n]
    {P : CompactConvexPolygon n} {w : ℝ} (hreg : IsRegularOddPolygon P w) :
    ∃ g : PSL(2, ℝ), ∀ i : Fin n, g • P.vertex i = P.vertex (i + 1) := by
  obtain ⟨_, hside_eq, hang_eq_all⟩ := (isRegularOddPolygon_iff P w).1 hreg
  have h3 := P.three_le
  have h1_eq : (1 : Fin n) = finOfNat n 1 := by
    ext; simp [finOfNat, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h2_eq : (2 : Fin n) = finOfNat n 2 := by
    ext; simp [finOfNat, Nat.mod_eq_of_lt (by omega : 2 < n)]
  have h12 : (1 : Fin n) + 1 = 2 := by
    calc (1 : Fin n) + 1 = finOfNat n 1 + 1 := by rw [h1_eq]
      _ = finOfNat n 2 := (finOfNat_succ n 1).symm
      _ = 2 := h2_eq.symm
  let g₁ := geodesicBetween (P.vertex 0) (P.vertex 1)
  let g₂ := geodesicBetween (P.vertex 1) (P.vertex 2)
  let g : PSL(2, ℝ) := g₂ * g₁⁻¹
  have hg0 : g • P.vertex 0 = P.vertex 1 := by
    rw [mul_smul, inv_geodesicBetween_smul_left, ← geodesicLine_zero,
      geodesicLine_geodesicBetween_zero]
  have hg1 : g • P.vertex 1 = P.vertex 2 := by
    have hv12 : P.vertex 2 = P.vertex (1 + 1) := congrArg P.vertex h12.symm
    rw [mul_smul, inv_geodesicBetween_smul_right]
    calc g₂ • geodesicLine 1 (dist (P.vertex 0) (P.vertex 1))
        = g₂ • geodesicLine 1 (dist (P.vertex 1) (P.vertex (1 + 1))) := by
            rw [hside_eq 1, ← hside_eq 0]
      _ = g₂ • geodesicLine 1 (dist (P.vertex 1) (P.vertex 2)) := by rw [← hv12]
      _ = P.vertex 2 := by
          rw [smul_geodesicLine, mul_one]; exact geodesicLine_geodesicBetween_dist _ _
  have hstep : ∀ k : Fin n, g • P.vertex (k - 1) = P.vertex k →
      g • P.vertex k = P.vertex (k + 1) → g • P.vertex (k + 1) = P.vertex (k + 2) := by
    intro k hk_prev hk_curr
    have hk12 : k + 1 + 1 = k + 2 := by rw [add_assoc, h12]
    have hd_eq : dist (P.vertex (k + 1)) (g • P.vertex (k + 1)) =
        dist (P.vertex (k + 1)) (P.vertex (k + 2)) := by
      calc dist (P.vertex (k + 1)) (g • P.vertex (k + 1))
          = dist (g • P.vertex k) (g • P.vertex (k + 1)) := by rw [hk_curr]
        _ = dist (P.vertex k) (P.vertex (k + 1)) := (isometry_smul ℍ g).dist_eq _ _
        _ = dist (P.vertex 0) (P.vertex 1) := hside_eq k
        _ = dist (P.vertex (k + 1)) (P.vertex (k + 1 + 1)) := (hside_eq (k + 1)).symm
        _ = dist (P.vertex (k + 1)) (P.vertex (k + 2)) := by rw [hk12]
    have hang_eq : UpperHalfPlane.interiorAngle (P.vertex (k + 1)) (P.vertex k)
        (g • P.vertex (k + 1)) =
        UpperHalfPlane.interiorAngle (P.vertex (k + 1)) (P.vertex k) (P.vertex (k + 2)) := by
      conv_lhs =>
        arg 1; rw [← hk_curr]
      conv_lhs =>
        arg 2; rw [← hk_prev]
      rw [TauCeti.UpperHalfPlane.interiorAngle_smul g (P.vertex_ne_vertex_sub_one k)
        (P.vertex_ne_vertex_add_one k), ← P.interiorAngle_def k, hang_eq_all k,
        ← hang_eq_all (k + 1), P.interiorAngle_def (k + 1), add_sub_cancel_right, hk12]
    have hne_k2_k1 : k + 2 ≠ k + 1 := by
      rw [← hk12]
      exact fun heq ↦ (P.vertex_ne_vertex_add_one (k + 1)) (congrArg P.vertex heq).symm
    have hne_k2_k : k + 2 ≠ k := by
      intro heq
      have h2 : (2 : Fin n) = 0 := by simpa using congrArg (· - k) heq
      have hv := congrArg Fin.val h2
      rw [h2_eq] at hv
      simp [finOfNat, Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
    have hne_sub_add : k - 1 ≠ k + 1 := fun heq ↦ by
      have h : k - 1 + 1 = k + 1 + 1 := congrArg (· + 1) heq
      rw [sub_add_cancel, hk12] at h
      exact hne_k2_k h.symm
    have hL₁ : g • P.vertex (k + 1) ∈
        leftHalfPlane (geodesicBetween (P.vertex k) (P.vertex (k + 1))) := by
      have hmem := P.vertex_mem_leftHalfPlane (k - 1) (k + 1) hne_sub_add.symm
        (by
          rw [sub_add_cancel]
          exact fun h ↦ (P.vertex_ne_vertex_add_one k) (congrArg P.vertex h.symm))
      rw [sub_add_cancel] at hmem
      have hsmul : g • P.vertex (k + 1) ∈
          leftHalfPlane (g * geodesicBetween (P.vertex (k - 1)) (P.vertex k)) := by
        rw [mem_leftHalfPlane_iff, mul_inv_rev, mul_smul, inv_smul_smul]
        exact (mem_leftHalfPlane_iff _ _).1 hmem
      rwa [← geodesicBetween_smul g (P.vertex_ne_vertex_sub_one k).symm, hk_prev, hk_curr] at hsmul
    have hL₂ : P.vertex (k + 2) ∈
        leftHalfPlane (geodesicBetween (P.vertex k) (P.vertex (k + 1))) :=
      P.vertex_mem_leftHalfPlane k (k + 2) hne_k2_k hne_k2_k1
    refine eq_of_dist_eq_of_interiorAngle_eq_of_mem_leftHalfPlane
      (P.vertex_ne_vertex_add_one k) ?_ ?_ hd_eq hang_eq hL₁ hL₂
    · conv_lhs => rw [← hk_curr]
      exact (MulAction.injective g).ne (P.vertex_ne_vertex_add_one k)
    · rw [← hk12]; exact P.vertex_ne_vertex_add_one (k + 1)
  have hnat : ∀ m : ℕ, g • P.vertex (finOfNat n m) = P.vertex (finOfNat n m + 1) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | _ | m'
      · rw [finOfNat_zero, zero_add]; exact hg0
      · rw [finOfNat_succ, finOfNat_zero, zero_add, h12]; exact hg1
      · have hm0 : finOfNat n (m' + 1) - 1 = finOfNat n m' := by
          rw [finOfNat_succ, add_sub_cancel_right]
        have hk12' : finOfNat n (m' + 1) + 1 + 1 = finOfNat n (m' + 1) + 2 := by
          rw [add_assoc, h12]
        rw [finOfNat_succ n (m' + 1), hk12']
        refine hstep (finOfNat n (m' + 1)) ?_ (ih (m' + 1) (by omega))
        rw [hm0, finOfNat_succ]; exact ih m' (by omega)
  refine ⟨g, fun i ↦ ?_⟩
  have hi := hnat i.val
  rwa [finOfNat_val] at hi

/-- All butterfly angles `φ_i` of a regular odd `n`-gon are equal. -/
theorem IsRegularOddPolygon.butterflyAnglePhi_const {n : ℕ} [NeZero n]
    {P : CompactConvexPolygon n} {w : ℝ} (hreg : IsRegularOddPolygon P w) (i : Fin n) :
    butterflyAnglePhi P ((isRegularOddPolygon_iff P w).1 hreg).1 i =
      butterflyAnglePhi P ((isRegularOddPolygon_iff P w).1 hreg).1 0 := by
  have hord : P.IsOrdinaryReduced w := ((isRegularOddPolygon_iff P w).1 hreg).1
  obtain ⟨g, hg⟩ := hreg.exists_cyclicShift_psl
  have hopp_step : ∀ k : Fin n, g • oppProj P hord k = oppProj P hord (k + 1) := by
    intro k
    have hopp_idx : oppSideIdx n (k + 1) = oppSideIdx n k + 1 := by
      simp only [oppSideIdx_def]; abel_nf
    have hmem_seg : g • oppProj P hord k ∈
        geodesicSegment (P.vertex (oppSideIdx n (k + 1)))
          (P.vertex (oppSideIdx n (k + 1) + 1)) := by
      rw [hopp_idx, ← hg (oppSideIdx n k), ← hg (oppSideIdx n k + 1), ← smul_geodesicSegment]
      have hs := oppProj_mem_side P hord k
      rw [P.side_def] at hs
      exact Set.smul_mem_smul_set hs
    have h90 : UpperHalfPlane.interiorAngle (g • oppProj P hord k)
        (P.vertex (k + 1)) (P.vertex (oppSideIdx n (k + 1) + 1)) = Real.pi / 2 := by
      rw [hopp_idx, ← hg k, ← hg (oppSideIdx n k + 1),
        TauCeti.UpperHalfPlane.interiorAngle_smul g (oppProj_ne_vertex P hord k)
          (oppProj_ne_right P hord k)]
      exact interiorAngle_oppProj_right P hord k
    have hmem_k1 := oppProj_mem_side P hord (k + 1)
    rw [P.side_def] at hmem_k1
    refine orthogonal_projection_unique hmem_seg hmem_k1
      (?_) (oppProj_ne_vertex P hord (k + 1)).symm
      (?_) (oppProj_ne_right P hord (k + 1))
      h90 (interiorAngle_oppProj_right P hord (k + 1))
    · rw [← hg k]; exact (MulAction.injective g).ne (oppProj_ne_vertex P hord k).symm
    · rw [hopp_idx, ← hg (oppSideIdx n k + 1)]
      exact (MulAction.injective g).ne (oppProj_ne_right P hord k)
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
  have hphi_step : ∀ k : Fin n,
      butterflyAnglePhi P hord (k + 1) = butterflyAnglePhi P hord k := by
    intro k
    have hopp_idx : oppSideIdx n (k + 1) + 1 = oppSideIdx n k + 1 + 1 := by
      simp only [oppSideIdx_def]; abel_nf
    rw [butterflyAnglePhi_def, butterflyAnglePhi_def, ← hdiag_step k, ← hg k, hopp_idx,
      ← hopp_step (oppSideIdx n k + 1),
      TauCeti.UpperHalfPlane.interiorAngle_smul g (diagInter_ne_endpoints P hord k).1
        (diagInter_ne_endpoints P hord k).2.2.2]
  have hnat : ∀ m : ℕ, butterflyAnglePhi P hord (finOfNat n m) = butterflyAnglePhi P hord 0 := by
    intro m
    induction m with
    | zero => rw [finOfNat_zero]
    | succ m ih =>
      rw [finOfNat_succ, hphi_step, ih]
  have hi := hnat i.val
  rwa [finOfNat_val] at hi

end Papers.arxiv_2403_11360
