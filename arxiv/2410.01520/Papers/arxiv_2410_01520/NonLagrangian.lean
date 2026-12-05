module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Ana-Maria Radu,
   "Lagrangian extensions and left symmetric structures on the four-dimensional real Lie
   superalgebras", arXiv:2410.01520, https://arxiv.org/abs/2410.01520. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01520.BackhouseCore
public import Papers.arxiv_2410_01520.BackhouseTable12
public import PaperLib.Algebra.LieSuperalgebra.BilinearForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Non-Existence of Lagrangian Ideals (Section 4)

This module formalizes the non-Lagrangian proofs from Section 4 of Bouarroudj–Radu
(`arXiv:2410.01520`) for the four-dimensional quasi-Frobenius real Lie superalgebras of
superdimension `2|2` that admit no Lagrangian ideal (with respect to any quasi-Frobenius
bilinear form, whether homogeneous or nonhomogeneous):

- `(D^7_{1/2,1/2})^1` (`no_lagrangian_ideal_D7Half1`, `not_isLagrangianIdeal_D7Half1`),
- `(D^9_{1/2,p})` for all `p : ℝ` (`no_lagrangian_ideal_D9Half`, `not_isLagrangianIdeal_D9Half`),
- `(C^1_{1/2}+A)` (`no_lagrangian_ideal_C1HalfPlusA`, `not_isLagrangianIdeal_C1HalfPlusA`),
- `D^9_{0,q}` for `q ≠ 0` (`no_lagrangian_ideal_D9Zero`, `not_isLagrangianIdeal_D9Zero`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra LieSuperalgebra

/-! ### Shared helpers for super-skew nondegenerate forms on `grading22` -/

private lemma bilin_eq_zero_of_basis {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)} {v : Fin 4 → ℝ}
    (h1 : ω v e1 = 0) (h2 : ω v e2 = 0) (h3 : ω v e3 = 0) (h4 : ω v e4 = 0)
    (y : Fin 4 → ℝ) : ω v y = 0 := by
  rw [vec4_eq_sum_e y]
  simp only [map_add, map_smul, smul_eq_mul, h1, h2, h3, h4, mul_zero, add_zero]

private lemma skew_e2_e2 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hsk : IsSuperSkewBilinForm grading22 ω) : ω e2 e2 = 0 := by
  have h := hsk.swap e2_mem_grading22 e2_mem_grading22
  rw [koszulSign_zero_left, one_smul] at h
  linarith

private lemma skew_e2_e1 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hsk : IsSuperSkewBilinForm grading22 ω) : ω e2 e1 = -ω e1 e2 := by
  have h := hsk.swap e2_mem_grading22 e1_mem_grading22
  rwa [koszulSign_zero_left, one_smul] at h

private lemma skew_e3_e2 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hsk : IsSuperSkewBilinForm grading22 ω) : ω e3 e2 = -ω e2 e3 := by
  have h := hsk.swap e3_mem_grading22 e2_mem_grading22
  rwa [koszulSign_zero_right, one_smul] at h

private lemma skew_e4_e2 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hsk : IsSuperSkewBilinForm grading22 ω) : ω e4 e2 = -ω e2 e4 := by
  have h := hsk.swap e4_mem_grading22 e2_mem_grading22
  rwa [koszulSign_zero_right, one_smul] at h

private lemma skew_e4_e3 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hsk : IsSuperSkewBilinForm grading22 ω) : ω e4 e3 = ω e3 e4 := by
  have h := hsk.swap e4_mem_grading22 e3_mem_grading22
  rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg] at h
  exact h

private lemma bilin_self_of_x0_eq_zero {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (h22 : ω e2 e2 = 0) (h23 : ω e2 e3 = 0) (h32 : ω e3 e2 = 0)
    (h24 : ω e2 e4 = 0) (h42 : ω e4 e2 = 0) (h34 : ω e3 e4 = 0) (h43 : ω e4 e3 = 0)
    {x : Fin 4 → ℝ} (hx0 : x 0 = 0) :
    ω x x = x 2 * x 2 * ω e3 e3 + x 3 * x 3 * ω e4 e4 := by
  have hx : x = x 1 • e2 + x 2 • e3 + x 3 • e4 := by
    conv_lhs => rw [vec4_eq_sum_e x]
    rw [hx0, zero_smul, zero_add]
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h22, h23, h32, h24, h42, h34, h43]
  ring

private lemma bilin_self_of_x0_x2_eq_zero {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (h22 : ω e2 e2 = 0) (h24 : ω e2 e4 = 0) (h42 : ω e4 e2 = 0)
    {x : Fin 4 → ℝ} (hx0 : x 0 = 0) (hx2 : x 2 = 0) :
    ω x x = x 3 * x 3 * ω e4 e4 := by
  have hx : x = x 1 • e2 + x 3 • e4 := by
    conv_lhs => rw [vec4_eq_sum_e x]
    rw [hx0, hx2, zero_smul, zero_add, zero_smul, add_zero]
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h22, h24, h42]
  ring

private lemma sq_add_sq_eq_zero_iff {a b : ℝ} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha : 0 ≤ a * a := mul_self_nonneg a
  have hb : 0 ≤ b * b := mul_self_nonneg b
  have ha0 : a * a = 0 := by linarith
  have hb0 : b * b = 0 := by linarith
  exact ⟨mul_self_eq_zero.mp ha0, mul_self_eq_zero.mp hb0⟩

private lemma contradiction_of_le_span_e2 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    {A : Submodule ℝ (Fin 4 → ℝ)} (hA : superOrtho ω A = A)
    (h32 : ω e3 e2 = 0)
    (hcoord : ∀ x ∈ A, x 0 = 0 ∧ x 2 = 0 ∧ x 3 = 0) : False := by
  have he3_ortho : e3 ∈ superOrtho ω A := by
    rw [mem_superOrtho_iff]
    intro x hx
    obtain ⟨hx0, hx2, hx3⟩ := hcoord x hx
    have hxe2 : x = x 1 • e2 := by
      conv_lhs => rw [vec4_eq_sum_e x]
      rw [hx0, hx2, hx3]
      simp only [zero_smul, zero_add, add_zero]
    rw [hxe2, map_smul, h32, smul_zero]
  rw [hA] at he3_ortho
  have h2 := (hcoord e3 he3_ortho).2.1
  rw [e3_apply] at h2
  norm_num at h2

private lemma contradiction_of_x0_zero_equal_diag {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    {A : Submodule ℝ (Fin 4 → ℝ)} (hA : superOrtho ω A = A)
    (hsk : IsSuperSkewBilinForm grading22 ω)
    (hw23 : ω e2 e3 = 0) (hw24 : ω e2 e4 = 0) (hw34 : ω e3 e4 = 0)
    (hw44 : ω e4 e4 = ω e3 e3) (h33ne : ω e3 e3 ≠ 0)
    (hx0 : ∀ x ∈ A, x 0 = 0) : False := by
  have hw32 : ω e3 e2 = 0 := by rw [skew_e3_e2 hsk, hw23, neg_zero]
  have hw42 : ω e4 e2 = 0 := by rw [skew_e4_e2 hsk, hw24, neg_zero]
  have hw43 : ω e4 e3 = 0 := by rw [skew_e4_e3 hsk, hw34]
  have hcoord : ∀ x ∈ A, x 0 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
    intro x hx
    have h0 := hx0 x hx
    have hxx : ω x x = 0 := mem_superOrtho_iff.mp (hA.symm ▸ hx) x hx
    rw [bilin_self_of_x0_eq_zero (skew_e2_e2 hsk) hw23 hw32 hw24 hw42 hw34 hw43 h0,
      hw44, ← add_mul] at hxx
    exact ⟨h0, sq_add_sq_eq_zero_iff ((mul_eq_zero.mp hxx).resolve_right h33ne)⟩
  exact contradiction_of_le_span_e2 hA hw32 hcoord

private lemma e1_e2_ne_zero_of_rad_e2 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hsk : IsSuperSkewBilinForm grading22 ω) (hnd : ω.Nondegenerate)
    (h23 : ω e2 e3 = 0) (h24 : ω e2 e4 = 0) : ω e1 e2 ≠ 0 := by
  intro h12
  have h21 : ω e2 e1 = 0 := by rw [skew_e2_e1 hsk, h12, neg_zero]
  have he2 : e2 = 0 := hnd.1 e2 (bilin_eq_zero_of_basis h21 (skew_e2_e2 hsk) h23 h24)
  have h1 := congrFun he2 1
  rw [e2_apply, zero4_apply] at h1
  norm_num at h1

private lemma mem_of_smul_mem {A : Submodule ℝ (Fin 4 → ℝ)} {c : ℝ} {v : Fin 4 → ℝ}
    (hc : c ≠ 0) (hv : c • v ∈ A) : v ∈ A := by
  have h := A.smul_mem c⁻¹ hv
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h

/-! ### 1. Non-existence of Lagrangian ideals on `(D^7_{1/2,1/2})^1` (Section 4, item 11) -/

private lemma qf_relations_D7Half1 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hQF : let _ := lsaD7Half1; IsQuasiFrobenius grading22 ω) :
    ω e2 e3 = 0 ∧ ω e2 e4 = 0 ∧ ω e3 e4 = 0 ∧
      ω e3 e3 = ω e1 e2 ∧ ω e4 e4 = ω e1 e2 ∧ ω e3 e3 ≠ 0 := by
  let _ := lsaD7Half1
  have hcl := (isClosedSuperForm_iff_bracket_left hQF.isSuperSkew).mp hQF.isClosed
  have h12 : lsaD7Half1.bracket e1 e2 = e2 := by
    funext k; rw [lsaD7Half1_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [e1_apply, e2_apply]
  have h13 : lsaD7Half1.bracket e1 e3 = (1 / 2 : ℝ) • e3 := by
    funext k; rw [lsaD7Half1_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [smul4_apply, e1_apply, e3_apply]
  have h14 : lsaD7Half1.bracket e1 e4 = (1 / 2 : ℝ) • e4 := by
    funext k; rw [lsaD7Half1_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [smul4_apply, e1_apply, e4_apply]
  have h23b : lsaD7Half1.bracket e2 e3 = 0 := by
    funext k; rw [lsaD7Half1_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e2_apply, e3_apply]
  have h24b : lsaD7Half1.bracket e2 e4 = 0 := by
    funext k; rw [lsaD7Half1_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e2_apply, e4_apply]
  have h33b : lsaD7Half1.bracket e3 e3 = e2 := by
    funext k; rw [lsaD7Half1_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [e2_apply, e3_apply]
  have h34b : lsaD7Half1.bracket e3 e4 = 0 := by
    funext k; rw [lsaD7Half1_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e3_apply, e4_apply]
  have h44b : lsaD7Half1.bracket e4 e4 = e2 := by
    funext k; rw [lsaD7Half1_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [e2_apply, e4_apply]
  have hw23 : ω e2 e3 = 0 := by
    have h := hcl e1_mem_grading22 e2_mem_grading22 e3_mem_grading22
    change ω (lsaD7Half1.bracket e1 e2) e3 =
      ω e1 (lsaD7Half1.bracket e2 e3) -
        koszulSign 0 0 • ω e2 (lsaD7Half1.bracket e1 e3) at h
    rw [h12, h23b, h13, koszulSign_zero_left, one_smul, map_zero, map_smul, smul_eq_mul] at h
    linarith
  have hw24 : ω e2 e4 = 0 := by
    have h := hcl e1_mem_grading22 e2_mem_grading22 e4_mem_grading22
    change ω (lsaD7Half1.bracket e1 e2) e4 =
      ω e1 (lsaD7Half1.bracket e2 e4) -
        koszulSign 0 0 • ω e2 (lsaD7Half1.bracket e1 e4) at h
    rw [h12, h24b, h14, koszulSign_zero_left, one_smul, map_zero, map_smul, smul_eq_mul] at h
    linarith
  have hw34 : ω e3 e4 = 0 := by
    have h := hcl e1_mem_grading22 e3_mem_grading22 e4_mem_grading22
    change ω (lsaD7Half1.bracket e1 e3) e4 =
      ω e1 (lsaD7Half1.bracket e3 e4) -
        koszulSign 0 1 • ω e3 (lsaD7Half1.bracket e1 e4) at h
    simp only [h13, h34b, h14, koszulSign_zero_left, one_smul, map_zero, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at h
    linarith
  have hw33 : ω e3 e3 = ω e1 e2 := by
    have h := hcl e1_mem_grading22 e3_mem_grading22 e3_mem_grading22
    change ω (lsaD7Half1.bracket e1 e3) e3 =
      ω e1 (lsaD7Half1.bracket e3 e3) -
        koszulSign 0 1 • ω e3 (lsaD7Half1.bracket e1 e3) at h
    simp only [h13, h33b, koszulSign_zero_left, one_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at h
    linarith
  have hw44 : ω e4 e4 = ω e1 e2 := by
    have h := hcl e1_mem_grading22 e4_mem_grading22 e4_mem_grading22
    change ω (lsaD7Half1.bracket e1 e4) e4 =
      ω e1 (lsaD7Half1.bracket e4 e4) -
        koszulSign 0 1 • ω e4 (lsaD7Half1.bracket e1 e4) at h
    simp only [h14, h44b, koszulSign_zero_left, one_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at h
    linarith
  have hne : ω e3 e3 ≠ 0 := by
    rw [hw33]; exact e1_e2_ne_zero_of_rad_e2 hQF.isSuperSkew hQF.nondegenerate hw23 hw24
  exact ⟨hw23, hw24, hw34, hw33, hw44, hne⟩

/-- The Lie superalgebra `(D^7_{1/2,1/2})^1` admits no ideal `A` satisfying `superOrtho ω A = A`
for any quasi-Frobenius bilinear form `ω` (Section 4, item 11). -/
theorem no_lagrangian_ideal_D7Half1 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hQF : let _ := lsaD7Half1; IsQuasiFrobenius grading22 ω)
    (A : Submodule ℝ (Fin 4 → ℝ))
    (hI : ∀ x ∈ A, ∀ y : Fin 4 → ℝ, lsaD7Half1.bracket y x ∈ A) :
    superOrtho ω A ≠ A := by
  let _ := lsaD7Half1
  intro hA
  obtain ⟨hw23, hw24, hw34, hw33, hw44, h33ne⟩ := qf_relations_D7Half1 hQF
  refine contradiction_of_x0_zero_equal_diag hA hQF.isSuperSkew hw23 hw24 hw34
    (hw44.trans hw33.symm) h33ne fun x hx ↦ ?_
  by_contra hx0ne
  have hbr2 : lsaD7Half1.bracket e2 x = (-x 0) • e2 := by
    funext k; rw [lsaD7Half1_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [smul4_apply, e2_apply]
  have he2 : e2 ∈ A := mem_of_smul_mem (neg_ne_zero.mpr hx0ne) (hbr2 ▸ hI x hx e2)
  have hbr3 : lsaD7Half1.bracket e3 x = x 2 • e2 + (-(1 / 2 : ℝ) * x 0) • e3 := by
    funext k; rw [lsaD7Half1_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply, e2_apply, e3_apply]
  have he3 : e3 ∈ A := by
    have hsub := A.sub_mem (hbr3 ▸ hI x hx e3) (A.smul_mem (x 2) he2)
    rw [add_sub_cancel_left] at hsub
    exact mem_of_smul_mem (mul_ne_zero (by norm_num) hx0ne) hsub
  exact h33ne (mem_superOrtho_iff.mp (hA.symm ▸ he3) e3 he3)

/-- `(D^7_{1/2,1/2})^1` admits no Lagrangian ideal with respect to any quasi-Frobenius form. -/
theorem not_isLagrangianIdeal_D7Half1 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hQF : let _ := lsaD7Half1; IsQuasiFrobenius grading22 ω)
    (A : Submodule ℝ (Fin 4 → ℝ)) :
    ¬ (let _ := lsaD7Half1; IsLagrangianIdeal grading22 ω A) := by
  let _ := lsaD7Half1
  intro hL
  exact no_lagrangian_ideal_D7Half1 ω hQF A
    (fun _ hx y ↦ hL.isGradedIdeal.bracket_mem_of_mem_right y hx)
    (isLagrangianSubmodule_iff.mp hL.isLagrangianSubmodule)

/-! ### 2. Non-existence of Lagrangian ideals on `(D^9_{1/2,p})` (Section 4, item 16) -/

private lemma qf_relations_D9Half (p : ℝ) {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hQF : let _ := lsaD9Half p; IsQuasiFrobenius grading22 ω) :
    ω e2 e3 = 0 ∧ ω e2 e4 = 0 ∧ ω e3 e4 = 0 ∧
      ω e3 e3 = ω e1 e2 ∧ ω e4 e4 = ω e1 e2 ∧ ω e3 e3 ≠ 0 := by
  let _ := lsaD9Half p
  have hsk := hQF.isSuperSkew
  have hcl := (isClosedSuperForm_iff_bracket_left hsk).mp hQF.isClosed
  have h12 : (lsaD9Half p).bracket e1 e2 = e2 := by
    funext k; rw [lsaD9Half_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [e1_apply, e2_apply]
  have h13 : (lsaD9Half p).bracket e1 e3 = (1 / 2 : ℝ) • e3 - p • e4 := by
    funext k; rw [lsaD9Half_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [sub4_apply, smul4_apply, e1_apply, e3_apply, e4_apply]
  have h14 : (lsaD9Half p).bracket e1 e4 = p • e3 + (1 / 2 : ℝ) • e4 := by
    funext k; rw [lsaD9Half_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply, e1_apply, e3_apply, e4_apply]
  have h23b : (lsaD9Half p).bracket e2 e3 = 0 := by
    funext k; rw [lsaD9Half_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e2_apply, e3_apply]
  have h24b : (lsaD9Half p).bracket e2 e4 = 0 := by
    funext k; rw [lsaD9Half_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e2_apply, e4_apply]
  have h33b : (lsaD9Half p).bracket e3 e3 = e2 := by
    funext k; rw [lsaD9Half_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [e2_apply, e3_apply]
  have h34b : (lsaD9Half p).bracket e3 e4 = 0 := by
    funext k; rw [lsaD9Half_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e3_apply, e4_apply]
  have h44b : (lsaD9Half p).bracket e4 e4 = e2 := by
    funext k; rw [lsaD9Half_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [e2_apply, e4_apply]
  have heq1 : (3 / 2 : ℝ) * ω e2 e3 - p * ω e2 e4 = 0 := by
    have h := hcl e1_mem_grading22 e2_mem_grading22 e3_mem_grading22
    change ω ((lsaD9Half p).bracket e1 e2) e3 =
      ω e1 ((lsaD9Half p).bracket e2 e3) -
        koszulSign 0 0 • ω e2 ((lsaD9Half p).bracket e1 e3) at h
    rw [h12, h23b, h13, koszulSign_zero_left, one_smul, map_zero, map_sub, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at h
    linarith
  have heq2 : p * ω e2 e3 + (3 / 2 : ℝ) * ω e2 e4 = 0 := by
    have h := hcl e1_mem_grading22 e2_mem_grading22 e4_mem_grading22
    change ω ((lsaD9Half p).bracket e1 e2) e4 =
      ω e1 ((lsaD9Half p).bracket e2 e4) -
        koszulSign 0 0 • ω e2 ((lsaD9Half p).bracket e1 e4) at h
    rw [h12, h24b, h14, koszulSign_zero_left, one_smul, map_zero, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at h
    linarith
  have hp94 : (9 / 4 : ℝ) + p * p ≠ 0 := by nlinarith [mul_self_nonneg p]
  have hw23 : ω e2 e3 = 0 := by
    have hmul : ((9 / 4 : ℝ) + p * p) * ω e2 e3 = 0 := by
      linear_combination (3 / 2 : ℝ) * heq1 + p * heq2
    exact (mul_eq_zero.mp hmul).resolve_left hp94
  have hw24 : ω e2 e4 = 0 := by
    have hmul : ((9 / 4 : ℝ) + p * p) * ω e2 e4 = 0 := by
      linear_combination -p * heq1 + (3 / 2 : ℝ) * heq2
    exact (mul_eq_zero.mp hmul).resolve_left hp94
  have h43 : ω e4 e3 = ω e3 e4 := skew_e4_e3 hsk
  have h33eq : ω e3 e3 - 2 * p * ω e3 e4 = ω e1 e2 := by
    have h := hcl e1_mem_grading22 e3_mem_grading22 e3_mem_grading22
    change ω ((lsaD9Half p).bracket e1 e3) e3 =
      ω e1 ((lsaD9Half p).bracket e3 e3) -
        koszulSign 0 1 • ω e3 ((lsaD9Half p).bracket e1 e3) at h
    simp only [h13, h33b, koszulSign_zero_left, one_smul, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h43] at h
    linarith
  have h44eq : ω e4 e4 + 2 * p * ω e3 e4 = ω e1 e2 := by
    have h := hcl e1_mem_grading22 e4_mem_grading22 e4_mem_grading22
    change ω ((lsaD9Half p).bracket e1 e4) e4 =
      ω e1 ((lsaD9Half p).bracket e4 e4) -
        koszulSign 0 1 • ω e4 ((lsaD9Half p).bracket e1 e4) at h
    simp only [h14, h44b, koszulSign_zero_left, one_smul, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h43] at h
    linarith
  have h34eq : ω e3 e4 + p * (ω e3 e3 - ω e4 e4) = 0 := by
    have h := hcl e1_mem_grading22 e3_mem_grading22 e4_mem_grading22
    change ω ((lsaD9Half p).bracket e1 e3) e4 =
      ω e1 ((lsaD9Half p).bracket e3 e4) -
        koszulSign 0 1 • ω e3 ((lsaD9Half p).bracket e1 e4) at h
    simp only [h13, h34b, h14, koszulSign_zero_left, one_smul, map_zero, map_sub, map_add,
      map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
    linarith
  have hp4 : (1 : ℝ) + 4 * p * p ≠ 0 := by nlinarith [mul_self_nonneg p]
  have hw34 : ω e3 e4 = 0 := by
    have hmul : ((1 : ℝ) + 4 * p * p) * ω e3 e4 = 0 := by
      linear_combination h34eq - p * (h33eq - h44eq)
    exact (mul_eq_zero.mp hmul).resolve_left hp4
  have hw33 : ω e3 e3 = ω e1 e2 := by rw [hw34] at h33eq; linarith
  have hw44 : ω e4 e4 = ω e1 e2 := by rw [hw34] at h44eq; linarith
  have hne : ω e3 e3 ≠ 0 := by
    rw [hw33]; exact e1_e2_ne_zero_of_rad_e2 hsk hQF.nondegenerate hw23 hw24
  exact ⟨hw23, hw24, hw34, hw33, hw44, hne⟩

/-- For every `p : ℝ`, `(D^9_{1/2,p})` admits no ideal `A` satisfying `superOrtho ω A = A`
for any quasi-Frobenius bilinear form `ω` (Section 4, item 16). -/
theorem no_lagrangian_ideal_D9Half (p : ℝ) (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hQF : let _ := lsaD9Half p; IsQuasiFrobenius grading22 ω)
    (A : Submodule ℝ (Fin 4 → ℝ))
    (hI : ∀ x ∈ A, ∀ y : Fin 4 → ℝ, (lsaD9Half p).bracket y x ∈ A) :
    superOrtho ω A ≠ A := by
  let _ := lsaD9Half p
  intro hA
  obtain ⟨hw23, hw24, hw34, hw33, hw44, h33ne⟩ := qf_relations_D9Half p hQF
  have hw43 : ω e4 e3 = 0 := by rw [skew_e4_e3 hQF.isSuperSkew, hw34]
  refine contradiction_of_x0_zero_equal_diag hA hQF.isSuperSkew hw23 hw24 hw34
    (hw44.trans hw33.symm) h33ne fun x hx ↦ ?_
  by_contra hx0ne
  have hbr2 : (lsaD9Half p).bracket e2 x = (-x 0) • e2 := by
    funext k; rw [lsaD9Half_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [smul4_apply, e2_apply]
  have he2 : e2 ∈ A := mem_of_smul_mem (neg_ne_zero.mpr hx0ne) (hbr2 ▸ hI x hx e2)
  let v : Fin 4 → ℝ := (-(1 / 2 : ℝ)) • e3 + p • e4
  have hbr3 : (lsaD9Half p).bracket e3 x = x 2 • e2 + x 0 • v := by
    funext k; rw [lsaD9Half_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [v, vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply, e2_apply, e3_apply, e4_apply]
  have hv : v ∈ A := by
    have hsub := A.sub_mem (hbr3 ▸ hI x hx e3) (A.smul_mem (x 2) he2)
    rw [add_sub_cancel_left] at hsub
    exact mem_of_smul_mem hx0ne hsub
  have hvv : ω v v = 0 := mem_superOrtho_iff.mp (hA.symm ▸ hv) v hv
  have hvcalc : ω v v = ((1 / 4 : ℝ) + p * p) * ω e3 e3 := by
    simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hw34, hw43, hw44, ← hw33]
    ring
  rw [hvcalc] at hvv
  have hp14 : (1 / 4 : ℝ) + p * p ≠ 0 := by nlinarith [mul_self_nonneg p]
  exact h33ne ((mul_eq_zero.mp hvv).resolve_left hp14)

/-- For every `p : ℝ`, `(D^9_{1/2,p})` admits no Lagrangian ideal with respect to any
quasi-Frobenius form. -/
theorem not_isLagrangianIdeal_D9Half (p : ℝ) (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hQF : let _ := lsaD9Half p; IsQuasiFrobenius grading22 ω)
    (A : Submodule ℝ (Fin 4 → ℝ)) :
    ¬ (let _ := lsaD9Half p; IsLagrangianIdeal grading22 ω A) := by
  let _ := lsaD9Half p
  intro hL
  exact no_lagrangian_ideal_D9Half p ω hQF A
    (fun _ hx y ↦ hL.isGradedIdeal.bracket_mem_of_mem_right y hx)
    (isLagrangianSubmodule_iff.mp hL.isLagrangianSubmodule)

/-! ### 3. Non-existence of Lagrangian ideals on `(C^1_{1/2}+A)` (Section 4, item 24) -/

private lemma qf_relations_C1HalfPlusA {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hQF : let _ := lsaC1HalfPlusA; IsQuasiFrobenius grading22 ω) :
    ω e2 e3 = 0 ∧ ω e2 e4 = 0 ∧ ω e3 e4 = 0 ∧
      ω e3 e3 = ω e1 e2 ∧ ω e3 e3 ≠ 0 ∧ ω e4 e4 ≠ 0 := by
  let _ := lsaC1HalfPlusA
  have hsk := hQF.isSuperSkew
  have hcl := (isClosedSuperForm_iff_bracket_left hsk).mp hQF.isClosed
  have h12 : lsaC1HalfPlusA.bracket e1 e2 = e2 := by
    funext k; rw [lsaC1HalfPlusA_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [e1_apply, e2_apply]
  have h13 : lsaC1HalfPlusA.bracket e1 e3 = (1 / 2 : ℝ) • e3 := by
    funext k; rw [lsaC1HalfPlusA_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [smul4_apply, e1_apply, e3_apply]
  have h14 : lsaC1HalfPlusA.bracket e1 e4 = 0 := by
    funext k; rw [lsaC1HalfPlusA_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e1_apply, e4_apply]
  have h23b : lsaC1HalfPlusA.bracket e2 e3 = 0 := by
    funext k; rw [lsaC1HalfPlusA_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e2_apply, e3_apply]
  have h24b : lsaC1HalfPlusA.bracket e2 e4 = 0 := by
    funext k; rw [lsaC1HalfPlusA_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e2_apply, e4_apply]
  have h33b : lsaC1HalfPlusA.bracket e3 e3 = e2 := by
    funext k; rw [lsaC1HalfPlusA_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [e2_apply, e3_apply]
  have h34b : lsaC1HalfPlusA.bracket e3 e4 = 0 := by
    funext k; rw [lsaC1HalfPlusA_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e3_apply, e4_apply]
  have hw23 : ω e2 e3 = 0 := by
    have h := hcl e1_mem_grading22 e2_mem_grading22 e3_mem_grading22
    change ω (lsaC1HalfPlusA.bracket e1 e2) e3 =
      ω e1 (lsaC1HalfPlusA.bracket e2 e3) -
        koszulSign 0 0 • ω e2 (lsaC1HalfPlusA.bracket e1 e3) at h
    rw [h12, h23b, h13, koszulSign_zero_left, one_smul, map_zero, map_smul, smul_eq_mul] at h
    linarith
  have hw24 : ω e2 e4 = 0 := by
    have h := hcl e1_mem_grading22 e2_mem_grading22 e4_mem_grading22
    change ω (lsaC1HalfPlusA.bracket e1 e2) e4 =
      ω e1 (lsaC1HalfPlusA.bracket e2 e4) -
        koszulSign 0 0 • ω e2 (lsaC1HalfPlusA.bracket e1 e4) at h
    rw [h12, h24b, h14, koszulSign_zero_left, one_smul, map_zero, map_zero, sub_zero] at h
    exact h
  have hw34 : ω e3 e4 = 0 := by
    have h := hcl e1_mem_grading22 e3_mem_grading22 e4_mem_grading22
    change ω (lsaC1HalfPlusA.bracket e1 e3) e4 =
      ω e1 (lsaC1HalfPlusA.bracket e3 e4) -
        koszulSign 0 1 • ω e3 (lsaC1HalfPlusA.bracket e1 e4) at h
    simp only [h13, h34b, h14, koszulSign_zero_left, one_smul, map_zero, map_smul,
      LinearMap.smul_apply, smul_eq_mul, sub_zero] at h
    linarith
  have hw33 : ω e3 e3 = ω e1 e2 := by
    have h := hcl e1_mem_grading22 e3_mem_grading22 e3_mem_grading22
    change ω (lsaC1HalfPlusA.bracket e1 e3) e3 =
      ω e1 (lsaC1HalfPlusA.bracket e3 e3) -
        koszulSign 0 1 • ω e3 (lsaC1HalfPlusA.bracket e1 e3) at h
    simp only [h13, h33b, koszulSign_zero_left, one_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at h
    linarith
  have h12ne : ω e1 e2 ≠ 0 := e1_e2_ne_zero_of_rad_e2 hsk hQF.nondegenerate hw23 hw24
  have h33ne : ω e3 e3 ≠ 0 := hw33 ▸ h12ne
  have h44ne : ω e4 e4 ≠ 0 := by
    intro h44
    have hw42 : ω e4 e2 = 0 := by rw [skew_e4_e2 hsk, hw24, neg_zero]
    have hw43 : ω e4 e3 = 0 := by rw [skew_e4_e3 hsk, hw34]
    let v : Fin 4 → ℝ := ω e4 e1 • e2 - ω e2 e1 • e4
    have hv0 : v = 0 := hQF.nondegenerate.1 v (bilin_eq_zero_of_basis
      (by simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul]; ring)
      (by simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul, skew_e2_e2 hsk, hw42]; ring)
      (by simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul, hw23, hw43]; ring)
      (by simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul, hw24, h44]; ring))
    have h3 := congrFun hv0 3
    simp only [v, sub4_apply, smul4_apply, e2_apply, e4_apply, zero4_apply] at h3
    norm_num at h3
    rw [skew_e2_e1 hsk] at h3
    exact h12ne (neg_eq_zero.mp h3)
  exact ⟨hw23, hw24, hw34, hw33, h33ne, h44ne⟩

/-- The Lie superalgebra `(C^1_{1/2}+A)` admits no ideal `A` satisfying `superOrtho ω A = A`
for any quasi-Frobenius bilinear form `ω` (Section 4, item 24). -/
theorem no_lagrangian_ideal_C1HalfPlusA (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hQF : let _ := lsaC1HalfPlusA; IsQuasiFrobenius grading22 ω)
    (A : Submodule ℝ (Fin 4 → ℝ))
    (hI : ∀ x ∈ A, ∀ y : Fin 4 → ℝ, lsaC1HalfPlusA.bracket y x ∈ A) :
    superOrtho ω A ≠ A := by
  let _ := lsaC1HalfPlusA
  intro hA
  obtain ⟨hw23, hw24, _, _, h33ne, h44ne⟩ := qf_relations_C1HalfPlusA hQF
  have hsk := hQF.isSuperSkew
  have hw32 : ω e3 e2 = 0 := by rw [skew_e3_e2 hsk, hw23, neg_zero]
  have hw42 : ω e4 e2 = 0 := by rw [skew_e4_e2 hsk, hw24, neg_zero]
  have hx0 : ∀ x ∈ A, x 0 = 0 := by
    intro x hx
    by_contra hx0ne
    have hbr2 : lsaC1HalfPlusA.bracket e2 x = (-x 0) • e2 := by
      funext k; rw [lsaC1HalfPlusA_bracket_apply]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [smul4_apply, e2_apply]
    have he2 : e2 ∈ A := mem_of_smul_mem (neg_ne_zero.mpr hx0ne) (hbr2 ▸ hI x hx e2)
    have hbr3 : lsaC1HalfPlusA.bracket e3 x = x 2 • e2 + (-(1 / 2 : ℝ) * x 0) • e3 := by
      funext k; rw [lsaC1HalfPlusA_bracket_apply]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [add4_apply, smul4_apply, e2_apply, e3_apply]
    have he3 : e3 ∈ A := by
      have hsub := A.sub_mem (hbr3 ▸ hI x hx e3) (A.smul_mem (x 2) he2)
      rw [add_sub_cancel_left] at hsub
      exact mem_of_smul_mem (mul_ne_zero (by norm_num) hx0ne) hsub
    exact h33ne (mem_superOrtho_iff.mp (hA.symm ▸ he3) e3 he3)
  have hx2 : ∀ x ∈ A, x 2 = 0 := by
    intro x hx
    have h0 := hx0 x hx
    by_contra hx2ne
    have hbr3 : lsaC1HalfPlusA.bracket e3 x = x 2 • e2 := by
      funext k; rw [lsaC1HalfPlusA_bracket_apply]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [smul4_apply, e2_apply, e3_apply]
    have he2 : e2 ∈ A := by
      have hm := hI x hx e3
      rw [hbr3] at hm
      have hsc := A.smul_mem (x 2)⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hx2ne, one_smul] at hsc
    have hbr1 : lsaC1HalfPlusA.bracket e1 x = x 1 • e2 + ((1 / 2 : ℝ) * x 2) • e3 := by
      funext k; rw [lsaC1HalfPlusA_bracket_apply]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [add4_apply, smul4_apply, e1_apply, e2_apply, e3_apply]
    have he3 : e3 ∈ A := by
      have hm := hI x hx e1
      rw [hbr1] at hm
      have hsub := A.sub_mem hm (A.smul_mem (x 1) he2)
      rw [add_sub_cancel_left] at hsub
      have hne : (1 / 2 : ℝ) * x 2 ≠ 0 := mul_ne_zero (by norm_num) hx2ne
      have hsc := A.smul_mem ((1 / 2 : ℝ) * x 2)⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsc
    exact h33ne (mem_superOrtho_iff.mp (hA.symm ▸ he3) e3 he3)
  have hcoord : ∀ x ∈ A, x 0 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
    intro x hx
    have h0 := hx0 x hx
    have h2 := hx2 x hx
    have hxx : ω x x = 0 := mem_superOrtho_iff.mp (hA.symm ▸ hx) x hx
    rw [bilin_self_of_x0_x2_eq_zero (skew_e2_e2 hsk) hw24 hw42 h0 h2] at hxx
    have h3 : x 3 = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp hxx).resolve_right h44ne)
    exact ⟨h0, h2, h3⟩
  exact contradiction_of_le_span_e2 hA hw32 hcoord

/-- `(C^1_{1/2}+A)` admits no Lagrangian ideal with respect to any quasi-Frobenius form. -/
theorem not_isLagrangianIdeal_C1HalfPlusA (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hQF : let _ := lsaC1HalfPlusA; IsQuasiFrobenius grading22 ω)
    (A : Submodule ℝ (Fin 4 → ℝ)) :
    ¬ (let _ := lsaC1HalfPlusA; IsLagrangianIdeal grading22 ω A) := by
  let _ := lsaC1HalfPlusA
  intro hL
  exact no_lagrangian_ideal_C1HalfPlusA ω hQF A
    (fun _ hx y ↦ hL.isGradedIdeal.bracket_mem_of_mem_right y hx)
    (isLagrangianSubmodule_iff.mp hL.isLagrangianSubmodule)

/-! ### 4. Non-existence of Lagrangian ideals on `D^9_{0,q}` (`q ≠ 0`) -/

private lemma qf_relations_D9Zero {q : ℝ} (hq : q ≠ 0)
    {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hQF : let _ := lsaD9 0 q; IsQuasiFrobenius grading22 ω) :
    ω e2 e3 = 0 ∧ ω e2 e4 = 0 ∧ ω e3 e4 = 0 ∧
      ω e4 e4 = ω e3 e3 ∧ ω e3 e3 ≠ 0 := by
  let _ := lsaD9 0 q
  have hsk := hQF.isSuperSkew
  have hcl := (isClosedSuperForm_iff_bracket_left hsk).mp hQF.isClosed
  have h12 : (lsaD9 0 q).bracket e1 e2 = e2 := by
    funext k; rw [lsaD9_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [e1_apply, e2_apply]
  have h13 : (lsaD9 0 q).bracket e1 e3 = (-q) • e4 := by
    funext k; rw [lsaD9_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [smul4_apply, e1_apply, e3_apply, e4_apply]
  have h14 : (lsaD9 0 q).bracket e1 e4 = q • e3 := by
    funext k; rw [lsaD9_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [smul4_apply, e1_apply, e3_apply, e4_apply]
  have h23b : (lsaD9 0 q).bracket e2 e3 = 0 := by
    funext k; rw [lsaD9_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e2_apply, e3_apply]
  have h24b : (lsaD9 0 q).bracket e2 e4 = 0 := by
    funext k; rw [lsaD9_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e2_apply, e4_apply]
  have h33b : (lsaD9 0 q).bracket e3 e3 = 0 := by
    funext k; rw [lsaD9_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e3_apply]
  have h34b : (lsaD9 0 q).bracket e3 e4 = 0 := by
    funext k; rw [lsaD9_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [zero4_apply, e3_apply, e4_apply]
  have heq1 : ω e2 e3 - q * ω e2 e4 = 0 := by
    have h := hcl e1_mem_grading22 e2_mem_grading22 e3_mem_grading22
    change ω ((lsaD9 0 q).bracket e1 e2) e3 =
      ω e1 ((lsaD9 0 q).bracket e2 e3) -
        koszulSign 0 0 • ω e2 ((lsaD9 0 q).bracket e1 e3) at h
    rw [h12, h23b, h13, koszulSign_zero_left, one_smul, map_zero, map_smul, smul_eq_mul] at h
    linarith
  have heq2 : q * ω e2 e3 + ω e2 e4 = 0 := by
    have h := hcl e1_mem_grading22 e2_mem_grading22 e4_mem_grading22
    change ω ((lsaD9 0 q).bracket e1 e2) e4 =
      ω e1 ((lsaD9 0 q).bracket e2 e4) -
        koszulSign 0 0 • ω e2 ((lsaD9 0 q).bracket e1 e4) at h
    rw [h12, h24b, h14, koszulSign_zero_left, one_smul, map_zero, map_smul, smul_eq_mul] at h
    linarith
  have hq1 : (1 : ℝ) + q * q ≠ 0 := by nlinarith [mul_self_nonneg q]
  have hw23 : ω e2 e3 = 0 := by
    have hmul : ((1 : ℝ) + q * q) * ω e2 e3 = 0 := by linear_combination heq1 + q * heq2
    exact (mul_eq_zero.mp hmul).resolve_left hq1
  have hw24 : ω e2 e4 = 0 := by
    have hmul : ((1 : ℝ) + q * q) * ω e2 e4 = 0 := by linear_combination -q * heq1 + heq2
    exact (mul_eq_zero.mp hmul).resolve_left hq1
  have h43 : ω e4 e3 = ω e3 e4 := skew_e4_e3 hsk
  have hw34 : ω e3 e4 = 0 := by
    have h := hcl e1_mem_grading22 e3_mem_grading22 e3_mem_grading22
    change ω ((lsaD9 0 q).bracket e1 e3) e3 =
      ω e1 ((lsaD9 0 q).bracket e3 e3) -
        koszulSign 0 1 • ω e3 ((lsaD9 0 q).bracket e1 e3) at h
    simp only [h13, h33b, koszulSign_zero_left, one_smul, map_zero, map_smul, LinearMap.smul_apply,
      smul_eq_mul, h43] at h
    have hmul : (2 * q) * ω e3 e4 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hq)
  have hw44 : ω e4 e4 = ω e3 e3 := by
    have h := hcl e1_mem_grading22 e3_mem_grading22 e4_mem_grading22
    change ω ((lsaD9 0 q).bracket e1 e3) e4 =
      ω e1 ((lsaD9 0 q).bracket e3 e4) -
        koszulSign 0 1 • ω e3 ((lsaD9 0 q).bracket e1 e4) at h
    simp only [h13, h34b, h14, koszulSign_zero_left, one_smul, map_zero, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at h
    have hmul : q * (ω e4 e4 - ω e3 e3) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hq)
  have h33ne : ω e3 e3 ≠ 0 := by
    intro h33
    have h44 : ω e4 e4 = 0 := hw44.trans h33
    have hw32 : ω e3 e2 = 0 := by rw [skew_e3_e2 hsk, hw23, neg_zero]
    have hw42 : ω e4 e2 = 0 := by rw [skew_e4_e2 hsk, hw24, neg_zero]
    have hw43 : ω e4 e3 = 0 := h43.trans hw34
    let v : Fin 4 → ℝ := ω e4 e1 • e3 - ω e3 e1 • e4
    have hv0 : v = 0 := hQF.nondegenerate.1 v (bilin_eq_zero_of_basis
      (by simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul]; ring)
      (by simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul, hw32, hw42]; ring)
      (by simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul, h33, hw43]; ring)
      (by simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            smul_eq_mul, hw34, h44]; ring))
    have h31 : ω e3 e1 = 0 := by
      have hc := congrFun hv0 3
      simp only [v, sub4_apply, smul4_apply, e3_apply, e4_apply, zero4_apply] at hc
      norm_num at hc
      exact hc
    have he3 : e3 = 0 := hQF.nondegenerate.1 e3 (bilin_eq_zero_of_basis h31 hw32 h33 hw34)
    have hc := congrFun he3 2
    rw [e3_apply, zero4_apply] at hc
    norm_num at hc
  exact ⟨hw23, hw24, hw34, hw44, h33ne⟩

/-- For every `q ≠ 0`, the Lie superalgebra `D^9_{0,q}` admits no ideal `A` satisfying
`superOrtho ω A = A` for any quasi-Frobenius bilinear form `ω`. -/
theorem no_lagrangian_ideal_D9Zero {q : ℝ} (hq : q ≠ 0)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hQF : let _ := lsaD9 0 q; IsQuasiFrobenius grading22 ω)
    (A : Submodule ℝ (Fin 4 → ℝ))
    (hI : ∀ x ∈ A, ∀ y : Fin 4 → ℝ, (lsaD9 0 q).bracket y x ∈ A) :
    superOrtho ω A ≠ A := by
  let _ := lsaD9 0 q
  intro hA
  obtain ⟨hw23, hw24, hw34, hw44, h33ne⟩ := qf_relations_D9Zero hq hQF
  refine contradiction_of_x0_zero_equal_diag hA hQF.isSuperSkew hw23 hw24 hw34 hw44 h33ne
    fun x hx ↦ ?_
  by_contra hx0ne
  have hbr3 : (lsaD9 0 q).bracket e3 x = (q * x 0) • e4 := by
    funext k; rw [lsaD9_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [smul4_apply, e3_apply, e4_apply]
  have he4 : e4 ∈ A := by
    have hm := hI x hx e3
    rw [hbr3] at hm
    have hsc := A.smul_mem (q * x 0)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hq hx0ne), one_smul] at hsc
  have h44 : ω e4 e4 = 0 := mem_superOrtho_iff.mp (hA.symm ▸ he4) e4 he4
  exact h33ne (hw44.symm.trans h44)

/-- For every `q ≠ 0`, `D^9_{0,q}` admits no Lagrangian ideal with respect to any
quasi-Frobenius form. -/
theorem not_isLagrangianIdeal_D9Zero {q : ℝ} (hq : q ≠ 0)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hQF : let _ := lsaD9 0 q; IsQuasiFrobenius grading22 ω)
    (A : Submodule ℝ (Fin 4 → ℝ)) :
    ¬ (let _ := lsaD9 0 q; IsLagrangianIdeal grading22 ω A) := by
  let _ := lsaD9 0 q
  intro hL
  exact no_lagrangian_ideal_D9Zero hq ω hQF A
    (fun _ hx y ↦ hL.isGradedIdeal.bracket_mem_of_mem_right y hx)
    (isLagrangianSubmodule_iff.mp hL.isLagrangianSubmodule)

end Papers.arxiv_2410_01520
