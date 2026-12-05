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

public import PaperLib.Algebra.LieSuperalgebra.BilinearForm
public import Papers.arxiv_2410_01520.BackhouseTable12
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-Frobenius Classification for Superdimension `2|2` (Tables 1 and 2)

This module gives the complete quasi-Frobenius classification for all 23 families of
four-dimensional real Lie superalgebras of superdimension `2|2` in Tables 1 and 2 of
Bouarroudj–Radu (`arXiv:2410.01520`). Every positive case is realized by an explicit
`LieSuperalgebra.superWedge` bilinear form (`IsOrthosymplecticQuasiFrobenius` or
`IsPeriplecticQuasiFrobenius`), and every non-admissible family is proved to admit no
quasi-Frobenius form (`¬ IsQuasiFrobenius`). All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### Private `2|2` super-wedge and verification helpers -/

private theorem koszulSign_zsmul_real22 (i j : ZMod 2) (r : ℝ) :
    (koszulSign i j • r : ℝ) = ((koszulSign i j : ℤ) : ℝ) * r := by
  rw [koszulSign_smul_eq_ite, coe_koszulSign]; split_ifs <;> simp

private theorem isHomogeneousDual_proj22 (i : Fin 4) :
    LieSuperalgebra.IsHomogeneousDual grading22 (par22 i)
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) :=
  LieSuperalgebra.isHomogeneousDual_iff.mpr fun _ _ hx hne ↦
    (mem_coordGrading_iff.mp hx) i hne.symm

private def w22 (i j : Fin 4) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  LieSuperalgebra.superWedge grading22 (par22 i) (par22 j)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j)

private theorem w22_apply (i j : Fin 4) (x y : Fin 4 → ℝ) :
    w22 i j x y = ((koszulSign (par22 i) (par22 j) : ℤ) : ℝ) * (x i * y j) - x j * y i := by
  rw [w22, LieSuperalgebra.superWedge_apply_of_isHomogeneousDual _
    (isHomogeneousDual_proj22 i) (isHomogeneousDual_proj22 j),
    LinearMap.proj_apply, LinearMap.proj_apply, LinearMap.proj_apply, LinearMap.proj_apply,
    koszulSign_zsmul_real22]

private theorem w22_skew (i j : Fin 4) :
    LieSuperalgebra.IsSuperSkewBilinForm grading22 (w22 i j) :=
  LieSuperalgebra.isSuperSkewBilinForm_superWedge grading22 (par22 i) (par22 j) _ _

private theorem w22_hom (i j : Fin 4) {γ : ZMod 2}
    (hγ : (![0, 0, 1, 1] : Fin 4 → ZMod 2) i + (![0, 0, 1, 1] : Fin 4 → ZMod 2) j = γ := by
      decide) :
    LieSuperalgebra.IsHomogeneousBilinForm grading22 γ (w22 i j) := by
  have h : par22 i + par22 j = γ := by rw [par22_def]; exact hγ
  rw [← h]
  exact LieSuperalgebra.isHomogeneousBilinForm_superWedge grading22 (par22 i) (par22 j) _ _

private theorem nondegenerate_of_basis22 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hL : ∀ x : Fin 4 → ℝ, ω x e1 = 0 → ω x e2 = 0 → ω x e3 = 0 → ω x e4 = 0 →
      x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0)
    (hR : ∀ y : Fin 4 → ℝ, ω e1 y = 0 → ω e2 y = 0 → ω e3 y = 0 → ω e4 y = 0 →
      y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0) :
    ω.Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hL x (hx e1) (hx e2) (hx e3) (hx e4)
    funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> assumption
  · obtain ⟨h0, h1, h2, h3⟩ := hR y (hy e1) (hy e2) (hy e3) (hy e4)
    funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> assumption

private theorem eq_vec4_even22 {x : Fin 4 → ℝ} (hx : x ∈ grading22 0) :
    x = vec4 (x 0) (x 1) 0 0 := by
  obtain ⟨h2, h3⟩ := mem_grading22_zero_iff.mp hx
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, h2, h3]

private theorem eq_vec4_odd22 {x : Fin 4 → ℝ} (hx : x ∈ grading22 1) :
    x = vec4 0 0 (x 2) (x 3) := by
  obtain ⟨h0, h1⟩ := mem_grading22_one_iff.mp hx
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, h0, h1]

private theorem isClosed22_of_four (L : LieSuperalgebra ℝ grading22)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (h000 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
      ω (vec4 a₁ a₂ 0 0) (L.bracket (vec4 b₁ b₂ 0 0) (vec4 c₁ c₂ 0 0)) +
        ω (vec4 c₁ c₂ 0 0) (L.bracket (vec4 a₁ a₂ 0 0) (vec4 b₁ b₂ 0 0)) +
        ω (vec4 b₁ b₂ 0 0) (L.bracket (vec4 c₁ c₂ 0 0) (vec4 a₁ a₂ 0 0)) = 0)
    (h001 : ∀ a₁ a₂ b₁ b₂ c₃ c₄ : ℝ,
      ω (vec4 a₁ a₂ 0 0) (L.bracket (vec4 b₁ b₂ 0 0) (vec4 0 0 c₃ c₄)) +
        ω (vec4 0 0 c₃ c₄) (L.bracket (vec4 a₁ a₂ 0 0) (vec4 b₁ b₂ 0 0)) +
        ω (vec4 b₁ b₂ 0 0) (L.bracket (vec4 0 0 c₃ c₄) (vec4 a₁ a₂ 0 0)) = 0)
    (h011 : ∀ a₁ a₂ b₃ b₄ c₃ c₄ : ℝ,
      ω (vec4 a₁ a₂ 0 0) (L.bracket (vec4 0 0 b₃ b₄) (vec4 0 0 c₃ c₄)) -
        ω (vec4 0 0 c₃ c₄) (L.bracket (vec4 a₁ a₂ 0 0) (vec4 0 0 b₃ b₄)) +
        ω (vec4 0 0 b₃ b₄) (L.bracket (vec4 0 0 c₃ c₄) (vec4 a₁ a₂ 0 0)) = 0)
    (h111 : ∀ a₃ a₄ b₃ b₄ c₃ c₄ : ℝ,
      ω (vec4 0 0 a₃ a₄) (L.bracket (vec4 0 0 b₃ b₄) (vec4 0 0 c₃ c₄)) +
        ω (vec4 0 0 c₃ c₄) (L.bracket (vec4 0 0 a₃ a₄) (vec4 0 0 b₃ b₄)) +
        ω (vec4 0 0 b₃ b₄) (L.bracket (vec4 0 0 c₃ c₄) (vec4 0 0 a₃ a₄)) = 0) :
    let _ := L; LieSuperalgebra.IsClosedSuperForm grading22 ω := by
  let _ := L
  rw [LieSuperalgebra.isClosedSuperForm_iff]
  intro i j k x y z hx hy hz
  simp only [koszulSign_zsmul_real22]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [eq_vec4_even22 hx, eq_vec4_even22 hy, eq_vec4_even22 hz]
    simp only [coe_koszulSign]; norm_num; exact h000 ..
  · rw [eq_vec4_even22 hx, eq_vec4_even22 hy, eq_vec4_odd22 hz]
    simp only [coe_koszulSign]; norm_num; exact h001 ..
  · rw [eq_vec4_even22 hx, eq_vec4_odd22 hy, eq_vec4_even22 hz]
    simp only [coe_koszulSign]; norm_num
    have := h001 (z 0) (z 1) (x 0) (x 1) (y 2) (y 3); linarith
  · rw [eq_vec4_even22 hx, eq_vec4_odd22 hy, eq_vec4_odd22 hz]
    simp only [coe_koszulSign]; norm_num
    have := h011 (x 0) (x 1) (y 2) (y 3) (z 2) (z 3); linarith
  · rw [eq_vec4_odd22 hx, eq_vec4_even22 hy, eq_vec4_even22 hz]
    simp only [coe_koszulSign]; norm_num
    have := h001 (y 0) (y 1) (z 0) (z 1) (x 2) (x 3); linarith
  · rw [eq_vec4_odd22 hx, eq_vec4_even22 hy, eq_vec4_odd22 hz]
    simp only [coe_koszulSign]; norm_num
    have := h011 (y 0) (y 1) (z 2) (z 3) (x 2) (x 3); linarith
  · rw [eq_vec4_odd22 hx, eq_vec4_odd22 hy, eq_vec4_even22 hz]
    simp only [coe_koszulSign]; norm_num
    have := h011 (z 0) (z 1) (x 2) (x 3) (y 2) (y 3); linarith
  · rw [eq_vec4_odd22 hx, eq_vec4_odd22 hy, eq_vec4_odd22 hz]
    simp only [coe_koszulSign]; norm_num
    have := h111 (x 2) (x 3) (y 2) (y 3) (z 2) (z 3); linarith

private theorem mk_orthosymplecticQF22 (L : LieSuperalgebra ℝ grading22)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hhom : LieSuperalgebra.IsHomogeneousBilinForm grading22 0 ω)
    (hskew : LieSuperalgebra.IsSuperSkewBilinForm grading22 ω)
    (hnd : ω.Nondegenerate)
    (hcl : let _ := L; LieSuperalgebra.IsClosedSuperForm grading22 ω) :
    let _ := L; LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 ω := by
  let _ := L
  rw [LieSuperalgebra.isOrthosymplecticQuasiFrobenius_iff,
    LieSuperalgebra.isOrthosymplecticForm_iff]
  exact ⟨⟨hhom, hskew, hnd⟩, hcl⟩

private theorem mk_periplecticQF22 (L : LieSuperalgebra ℝ grading22)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hhom : LieSuperalgebra.IsHomogeneousBilinForm grading22 1 ω)
    (hskew : LieSuperalgebra.IsSuperSkewBilinForm grading22 ω)
    (hnd : ω.Nondegenerate)
    (hcl : let _ := L; LieSuperalgebra.IsClosedSuperForm grading22 ω) :
    let _ := L; LieSuperalgebra.IsPeriplecticQuasiFrobenius grading22 ω := by
  let _ := L
  rw [LieSuperalgebra.isPeriplecticQuasiFrobenius_iff, LieSuperalgebra.isPeriplecticForm_iff]
  exact ⟨⟨hhom, hskew, hnd⟩, hcl⟩

private theorem vec4_eq_lincomb22 (a b c d : ℝ) :
    vec4 a b c d = a • e1 + b • e2 + c • e3 + d • e4 := by
  simpa only [vec4_zero, vec4_one, vec4_two, vec4_three] using vec4_eq_sum_e (vec4 a b c d)

private theorem stdBasis4_ne_zero22 (i : Fin 4) : stdBasis4 i ≠ 0 := fun h ↦ by
  have hi := congrFun h i
  simp at hi

private theorem not_nondegenerate_of_radical22 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (v : Fin 4 → ℝ) (hv : v ≠ 0)
    (h0 : ω v e1 = 0) (h1 : ω v e2 = 0) (h2 : ω v e3 = 0) (h3 : ω v e4 = 0) :
    ¬ ω.Nondegenerate := fun hnd ↦ hv <| hnd.1 v fun y ↦ by
  rw [vec4_eq_sum_e y]
  simp only [map_add, map_smul, smul_eq_mul, h0, h1, h2, h3, mul_zero, add_zero]

private theorem not_nondegenerate_of_row_zero22 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (a : Fin 4)
    (h0 : ω (stdBasis4 a) e1 = 0) (h1 : ω (stdBasis4 a) e2 = 0)
    (h2 : ω (stdBasis4 a) e3 = 0) (h3 : ω (stdBasis4 a) e4 = 0) :
    ¬ ω.Nondegenerate :=
  not_nondegenerate_of_radical22 (stdBasis4 a) (stdBasis4_ne_zero22 a) h0 h1 h2 h3

private theorem not_nondegenerate_of_dep_col0_22 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    {a b : Fin 4} (hab : a ≠ b)
    (ha1 : ω (stdBasis4 a) e2 = 0) (ha2 : ω (stdBasis4 a) e3 = 0) (ha3 : ω (stdBasis4 a) e4 = 0)
    (hb1 : ω (stdBasis4 b) e2 = 0) (hb2 : ω (stdBasis4 b) e3 = 0) (hb3 : ω (stdBasis4 b) e4 = 0) :
    ¬ ω.Nondegenerate := by
  by_cases ha0 : ω (stdBasis4 a) e1 = 0
  · exact not_nondegenerate_of_row_zero22 a ha0 ha1 ha2 ha3
  · let v : Fin 4 → ℝ := ω (stdBasis4 b) e1 • stdBasis4 a - ω (stdBasis4 a) e1 • stdBasis4 b
    have hv : v ≠ 0 := fun h ↦ by
      have hvb := congrFun h b
      simp [v, stdBasis4_apply, hab.symm] at hvb
      exact ha0 (by linarith)
    refine not_nondegenerate_of_radical22 v hv ?_ ?_ ?_ ?_
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ha1, hb1]; ring
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ha2, hb2]; ring
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ha3, hb3]; ring

private theorem skew_basis22 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hskew : LieSuperalgebra.IsSuperSkewBilinForm grading22 ω) (a b : Fin 4) :
    ω (stdBasis4 a) (stdBasis4 b) =
      -(((koszulSign (par22 a) (par22 b) : ℤ) : ℝ) * ω (stdBasis4 b) (stdBasis4 a)) := by
  have h := hskew.swap (stdBasis4_mem_coordGrading par22 a) (stdBasis4_mem_coordGrading par22 b)
  rwa [koszulSign_zsmul_real22] at h

private theorem skew_lower22 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hskew : LieSuperalgebra.IsSuperSkewBilinForm grading22 ω) :
    ω e2 e2 = 0 ∧ ω e3 e2 = -ω e2 e3 ∧ ω e4 e2 = -ω e2 e4 ∧ ω e4 e3 = ω e3 e4 := by
  have hs11 := skew_basis22 hskew 1 1
  have hs21 := skew_basis22 hskew 2 1
  have hs31 := skew_basis22 hskew 3 1
  have hs32 := skew_basis22 hskew 3 2
  simp only [stdBasis4_one, stdBasis4_two, stdBasis4_three, par22_one, par22_two, par22_three,
    coe_koszulSign] at hs11 hs21 hs31 hs32
  norm_num at hs11 hs21 hs31 hs32
  exact ⟨by linarith, hs21, hs31, hs32⟩

private theorem skew_row0_22 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hskew : LieSuperalgebra.IsSuperSkewBilinForm grading22 ω) :
    ω e1 e1 = 0 ∧ ω e1 e3 = -ω e3 e1 ∧ ω e1 e4 = -ω e4 e1 := by
  have hs00 := skew_basis22 hskew 0 0
  have hs02 := skew_basis22 hskew 0 2
  have hs03 := skew_basis22 hskew 0 3
  simp only [stdBasis4_zero, stdBasis4_two, stdBasis4_three, par22_zero, par22_two, par22_three,
    coe_koszulSign] at hs00 hs02 hs03
  norm_num at hs00 hs02 hs03
  exact ⟨by linarith, hs02, hs03⟩

private theorem closed_basis22 {L : LieSuperalgebra ℝ grading22}
    {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hcl : let _ := L; LieSuperalgebra.IsClosedSuperForm grading22 ω) (a b c : Fin 4) :
    ((koszulSign (par22 a) (par22 c) : ℤ) : ℝ) *
        ω (stdBasis4 a) (L.bracket (stdBasis4 b) (stdBasis4 c)) +
      ((koszulSign (par22 c) (par22 b) : ℤ) : ℝ) *
        ω (stdBasis4 c) (L.bracket (stdBasis4 a) (stdBasis4 b)) +
      ((koszulSign (par22 b) (par22 a) : ℤ) : ℝ) *
        ω (stdBasis4 b) (L.bracket (stdBasis4 c) (stdBasis4 a)) = 0 := by
  let _ := L
  rw [LieSuperalgebra.isClosedSuperForm_iff] at hcl
  have h := hcl _ _ _ _ _ _ (stdBasis4_mem_coordGrading par22 a)
    (stdBasis4_mem_coordGrading par22 b) (stdBasis4_mem_coordGrading par22 c)
  simpa only [koszulSign_zsmul_real22] using h

private theorem closed_0123_22 {L : LieSuperalgebra ℝ grading22}
    {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hcl : let _ := L; LieSuperalgebra.IsClosedSuperForm grading22 ω) :
    (ω e1 (L.bracket e2 e3) + ω e3 (L.bracket e1 e2) + ω e2 (L.bracket e3 e1) = 0) ∧
    (ω e1 (L.bracket e2 e4) + ω e4 (L.bracket e1 e2) + ω e2 (L.bracket e4 e1) = 0) ∧
    (ω e1 (L.bracket e3 e3) - ω e3 (L.bracket e1 e3) + ω e3 (L.bracket e3 e1) = 0) ∧
    (ω e1 (L.bracket e3 e4) - ω e4 (L.bracket e1 e3) + ω e3 (L.bracket e4 e1) = 0) := by
  have h1 := closed_basis22 hcl 0 1 2
  have h2 := closed_basis22 hcl 0 1 3
  have h3 := closed_basis22 hcl 0 2 2
  have h4 := closed_basis22 hcl 0 2 3
  simp only [stdBasis4_zero, stdBasis4_one, stdBasis4_two, stdBasis4_three, par22_zero, par22_one,
    par22_two, par22_three, coe_koszulSign] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem not_nondegenerate_of_dep12_col0_22 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (h11 : ω e2 e2 = 0) (h12 : ω e2 e3 = 0) (h13 : ω e2 e4 = 0)
    (h21 : ω e3 e2 = 0) (h22 : ω e3 e3 = 0) (h23 : ω e3 e4 = 0) :
    ¬ ω.Nondegenerate :=
  not_nondegenerate_of_dep_col0_22 (a := 1) (b := 2) (by decide)
    (by simpa only [stdBasis4_one] using h11) (by simpa only [stdBasis4_one] using h12)
    (by simpa only [stdBasis4_one] using h13) (by simpa only [stdBasis4_two] using h21)
    (by simpa only [stdBasis4_two] using h22) (by simpa only [stdBasis4_two] using h23)

/-! ### Table 1: Trivial Lie superalgebras of superdimension `2|2` -/

/-- Periplectic symplectic form `e₃* ∧ e₁* + e₄* ∧ e₂*` for `D^5` (Table 1). -/
def omegaD5 : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w22 2 0 + w22 3 1

/-- Evaluation of `omegaD5`. -/
@[simp] theorem omegaD5_apply (x y : Fin 4 → ℝ) :
    omegaD5 x y = (x 2 * y 0 - x 0 * y 2) + (x 3 * y 1 - x 1 * y 3) := by
  simp only [omegaD5, LinearMap.add_apply, w22_apply, par22_zero, par22_one, par22_two,
    par22_three, coe_koszulSign]
  norm_num

private theorem nondegenerate_omegaD5 : omegaD5.Nondegenerate :=
  nondegenerate_of_basis22 omegaD5
    (fun x h1 h2 h3 h4 ↦ by
      simp only [omegaD5_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind)
    (fun y h1 h2 h3 h4 ↦ by
      simp only [omegaD5_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind)

/-- `D^5` admits the periplectic quasi-Frobenius form `omegaD5` (Table 1). -/
theorem isPeriplecticQF_D5 :
    let _ := lsaD5; LieSuperalgebra.IsPeriplecticQuasiFrobenius grading22 omegaD5 :=
  mk_periplecticQF22 lsaD5 omegaD5 ((w22_hom 2 0).add (w22_hom 3 1))
    ((w22_skew 2 0).add (w22_skew 3 1)) nondegenerate_omegaD5 <|
    isClosed22_of_four lsaD5 omegaD5
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD5_apply, lsaD5_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
        ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD5_apply, lsaD5_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
        ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD5_apply, lsaD5_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
        ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD5_apply, lsaD5_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
        ring)

/-- Periplectic symplectic form `e₃* ∧ e₁* + e₄* ∧ e₂*` for `D^6` (Table 1). -/
def omegaD6 : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w22 2 0 + w22 3 1

/-- Evaluation of `omegaD6`. -/
@[simp] theorem omegaD6_apply (x y : Fin 4 → ℝ) :
    omegaD6 x y = (x 2 * y 0 - x 0 * y 2) + (x 3 * y 1 - x 1 * y 3) :=
  omegaD5_apply x y

/-- `D^6` admits the periplectic quasi-Frobenius form `omegaD6` (Table 1). -/
theorem isPeriplecticQF_D6 :
    let _ := lsaD6; LieSuperalgebra.IsPeriplecticQuasiFrobenius grading22 omegaD6 :=
  mk_periplecticQF22 lsaD6 omegaD6 ((w22_hom 2 0).add (w22_hom 3 1))
    ((w22_skew 2 0).add (w22_skew 3 1)) nondegenerate_omegaD5 <|
    isClosed22_of_four lsaD6 omegaD6
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD6_apply, lsaD6_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
        ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD6_apply, lsaD6_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
        ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD6_apply, lsaD6_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
        ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD6_apply, lsaD6_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
        ring)

/-- Periplectic symplectic form `e₄* ∧ e₁* + e₃* ∧ e₂*` for `D^7_{-1, q}` (Table 1). -/
def omegaD7Neg1Left : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w22 3 0 + w22 2 1

/-- Evaluation of `omegaD7Neg1Left`. -/
@[simp] theorem omegaD7Neg1Left_apply (x y : Fin 4 → ℝ) :
    omegaD7Neg1Left x y = (x 3 * y 0 - x 0 * y 3) + (x 2 * y 1 - x 1 * y 2) := by
  simp only [omegaD7Neg1Left, LinearMap.add_apply, w22_apply, par22_zero, par22_one, par22_two,
    par22_three, coe_koszulSign]
  norm_num

/-- `D^7_{-1, q}` admits the periplectic quasi-Frobenius form `omegaD7Neg1Left` for all `q`
(Table 1). -/
theorem isPeriplecticQF_D7_neg1_left (q : ℝ) :
    let _ := lsaD7 (-1) q
    LieSuperalgebra.IsPeriplecticQuasiFrobenius grading22 omegaD7Neg1Left :=
  mk_periplecticQF22 (lsaD7 (-1) q) omegaD7Neg1Left ((w22_hom 3 0).add (w22_hom 2 1))
    ((w22_skew 3 0).add (w22_skew 2 1))
    (nondegenerate_of_basis22 omegaD7Neg1Left
      (fun x h1 h2 h3 h4 ↦ by
        simp only [omegaD7Neg1Left_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)
      (fun y h1 h2 h3 h4 ↦ by
        simp only [omegaD7Neg1Left_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)) <|
    isClosed22_of_four (lsaD7 (-1) q) omegaD7Neg1Left
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Neg1Left_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Neg1Left_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Neg1Left_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Neg1Left_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- Periplectic symplectic form `e₃* ∧ e₁* + e₄* ∧ e₂*` for `D^7_{p, -1}` (Table 1). -/
def omegaD7Neg1Right : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w22 2 0 + w22 3 1

/-- Evaluation of `omegaD7Neg1Right`. -/
@[simp] theorem omegaD7Neg1Right_apply (x y : Fin 4 → ℝ) :
    omegaD7Neg1Right x y = (x 2 * y 0 - x 0 * y 2) + (x 3 * y 1 - x 1 * y 3) :=
  omegaD5_apply x y

/-- `D^7_{p, -1}` admits the periplectic quasi-Frobenius form `omegaD7Neg1Right` for all `p`
(Table 1, including `D^7_{1, -1}` and the locus `p > -1`). -/
theorem isPeriplecticQF_D7_neg1_right (p : ℝ) :
    let _ := lsaD7 p (-1)
    LieSuperalgebra.IsPeriplecticQuasiFrobenius grading22 omegaD7Neg1Right :=
  mk_periplecticQF22 (lsaD7 p (-1)) omegaD7Neg1Right ((w22_hom 2 0).add (w22_hom 3 1))
    ((w22_skew 2 0).add (w22_skew 3 1)) nondegenerate_omegaD5 <|
    isClosed22_of_four (lsaD7 p (-1)) omegaD7Neg1Right
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Neg1Right_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Neg1Right_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Neg1Right_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Neg1Right_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- Orthosymplectic symplectic form `e₂* ∧ e₁* - e₃* ∧ e₄*` for `D^7_{p, -p}` (Table 1). -/
def omegaD7Opposite : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w22 1 0 - w22 2 3

/-- Evaluation of `omegaD7Opposite`. -/
@[simp] theorem omegaD7Opposite_apply (x y : Fin 4 → ℝ) :
    omegaD7Opposite x y = (x 1 * y 0 - x 0 * y 1) + (x 2 * y 3 + x 3 * y 2) := by
  simp only [omegaD7Opposite, LinearMap.sub_apply, w22_apply, par22_zero, par22_one, par22_two,
    par22_three, coe_koszulSign]
  norm_num; ring

/-- `D^7_{p, -p}` admits the orthosymplectic quasi-Frobenius form `omegaD7Opposite` for all `p`
(Table 1). -/
theorem isOrthosymplecticQF_D7_opposite (p : ℝ) :
    let _ := lsaD7 p (-p)
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaD7Opposite :=
  mk_orthosymplecticQF22 (lsaD7 p (-p)) omegaD7Opposite ((w22_hom 1 0).sub (w22_hom 2 3))
    ((w22_skew 1 0).sub (w22_skew 2 3))
    (nondegenerate_of_basis22 omegaD7Opposite
      (fun x h1 h2 h3 h4 ↦ by
        simp only [omegaD7Opposite_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)
      (fun y h1 h2 h3 h4 ↦ by
        simp only [omegaD7Opposite_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)) <|
    isClosed22_of_four (lsaD7 p (-p)) omegaD7Opposite
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Opposite_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Opposite_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Opposite_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Opposite_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- `D^7_{p, q}` admits no quasi-Frobenius form when `p ≠ 0`, `p ≠ -1`, `q ≠ -1`, and
`p + q ≠ 0` (Table 1). -/
theorem not_isQuasiFrobenius_D7 {p q : ℝ} (hp : p ≠ 0)
    (hp1 : p ≠ -1) (hq1 : q ≠ -1) (hpq : p + q ≠ 0) :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD7 p q; LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsaD7 p q
  intro ω hω
  obtain ⟨hs11, hs21, hs31, hs32⟩ := skew_lower22 hω.isSuperSkew
  obtain ⟨hc012, hc013, hc022, hc023⟩ := closed_0123_22 hω.isClosed
  simp only [lsaD7_bracket_apply, e1_apply, e2_apply, e3_apply, e4_apply, vec4_eq_lincomb22,
    map_add, map_smul, smul_eq_mul] at hc012 hc013 hc022 hc023
  norm_num at hc012 hc013 hc022 hc023
  exact not_nondegenerate_of_dep12_col0_22 hs11 (by grind) (by grind) (by grind) (by grind)
    (by grind) hω.nondegenerate

/-- Periplectic symplectic form `e₃* ∧ e₁* + e₄* ∧ e₂*` for `D^8_{-1}` (Table 1). -/
def omegaD8Neg1 : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w22 2 0 + w22 3 1

/-- Evaluation of `omegaD8Neg1`. -/
@[simp] theorem omegaD8Neg1_apply (x y : Fin 4 → ℝ) :
    omegaD8Neg1 x y = (x 2 * y 0 - x 0 * y 2) + (x 3 * y 1 - x 1 * y 3) :=
  omegaD5_apply x y

/-- `D^8_{-1}` admits the periplectic quasi-Frobenius form `omegaD8Neg1` (Table 1). -/
theorem isPeriplecticQF_D8_neg1 :
    let _ := lsaD8 (-1)
    LieSuperalgebra.IsPeriplecticQuasiFrobenius grading22 omegaD8Neg1 :=
  mk_periplecticQF22 (lsaD8 (-1)) omegaD8Neg1 ((w22_hom 2 0).add (w22_hom 3 1))
    ((w22_skew 2 0).add (w22_skew 3 1)) nondegenerate_omegaD5 <|
    isClosed22_of_four (lsaD8 (-1)) omegaD8Neg1
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD8Neg1_apply, lsaD8_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD8Neg1_apply, lsaD8_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD8Neg1_apply, lsaD8_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD8Neg1_apply, lsaD8_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- `D^8_p` admits no quasi-Frobenius form for `p ≠ 0` and `p ≠ -1` (Table 1). -/
theorem not_isQuasiFrobenius_D8 {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ -1) :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD8 p; LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsaD8 p
  intro ω hω
  obtain ⟨hs11, hs21, hs31, hs32⟩ := skew_lower22 hω.isSuperSkew
  obtain ⟨hc012, hc013, hc022, hc023⟩ := closed_0123_22 hω.isClosed
  simp only [lsaD8_bracket_apply, e1_apply, e2_apply, e3_apply, e4_apply, vec4_eq_lincomb22,
    map_add, map_smul, smul_eq_mul] at hc012 hc013 hc022 hc023
  norm_num at hc012 hc013 hc022 hc023
  exact not_nondegenerate_of_dep12_col0_22 hs11 (by grind) (by grind) (by grind) (by grind)
    (by grind) hω.nondegenerate

/-- Orthosymplectic symplectic form `e₁* ∧ e₂* + e₃* ∧ e₃* + e₄* ∧ e₄*` for `D^9_{0, q}`
(Table 1, repaired `p = 0` locus). -/
def omegaD9Zero : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w22 0 1 + w22 2 2 + w22 3 3

/-- Evaluation of `omegaD9Zero`. -/
@[simp] theorem omegaD9Zero_apply (x y : Fin 4 → ℝ) :
    omegaD9Zero x y = (x 0 * y 1 - x 1 * y 0) - 2 * (x 2 * y 2) - 2 * (x 3 * y 3) := by
  simp only [omegaD9Zero, LinearMap.add_apply, w22_apply, par22_zero, par22_one, par22_two,
    par22_three, coe_koszulSign]
  norm_num; ring

/-- `D^9_{0, q}` admits the orthosymplectic quasi-Frobenius form `omegaD9Zero` for all `q`
(Table 1, repaired `p = 0` locus). -/
theorem isOrthosymplecticQF_D9_zero (q : ℝ) :
    let _ := lsaD9 0 q
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaD9Zero :=
  mk_orthosymplecticQF22 (lsaD9 0 q) omegaD9Zero
    (((w22_hom 0 1).add (w22_hom 2 2)).add (w22_hom 3 3))
    (((w22_skew 0 1).add (w22_skew 2 2)).add (w22_skew 3 3))
    (nondegenerate_of_basis22 omegaD9Zero
      (fun x h1 h2 h3 h4 ↦ by
        simp only [omegaD9Zero_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind)
      (fun y h1 h2 h3 h4 ↦ by
        simp only [omegaD9Zero_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)) <|
    isClosed22_of_four (lsaD9 0 q) omegaD9Zero
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD9Zero_apply, lsaD9_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD9Zero_apply, lsaD9_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD9Zero_apply, lsaD9_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD9Zero_apply, lsaD9_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- `D^9_{p, q}` admits no quasi-Frobenius form when `p ≠ 0` and `0 < q` (Table 1). -/
theorem not_isQuasiFrobenius_D9 {p q : ℝ} (hp : p ≠ 0) (hq : 0 < q) :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD9 p q; LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsaD9 p q
  intro ω hω
  obtain ⟨hs11, hs21, hs31, hs32⟩ := skew_lower22 hω.isSuperSkew
  obtain ⟨hc012, hc013, hc022, hc023⟩ := closed_0123_22 hω.isClosed
  have hc033 := closed_basis22 hω.isClosed 0 3 3
  simp only [lsaD9_bracket_apply, stdBasis4_zero, stdBasis4_three, par22_zero, par22_three,
    coe_koszulSign, e1_apply, e2_apply, e3_apply, e4_apply, vec4_eq_lincomb22, map_add, map_smul,
    smul_eq_mul] at hc012 hc013 hc022 hc023 hc033
  norm_num at hc012 hc013 hc022 hc023 hc033
  have hq2 : (p + 1) ^ 2 + q ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  have hpq2 : p ^ 2 + q ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  exact not_nondegenerate_of_dep12_col0_22 hs11 (by grind) (by grind) (by grind) (by grind)
    (by grind) hω.nondegenerate

/-- Periplectic symplectic form `(1 + q) e₁* ∧ e₃* + e₂* ∧ e₄*` for `D^{10}_q` (Table 1). -/
def omegaD10 (q : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := (1 + q) • w22 0 2 + w22 1 3

/-- Evaluation of `omegaD10 q`. -/
@[simp] theorem omegaD10_apply (q : ℝ) (x y : Fin 4 → ℝ) :
    omegaD10 q x y = (1 + q) * (x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1) := by
  simp only [omegaD10, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, w22_apply,
    par22_zero, par22_one, par22_two, par22_three, coe_koszulSign]
  norm_num

/-- `D^{10}_q` admits the periplectic quasi-Frobenius form `omegaD10 q` for all `q ≠ -1`
(Table 1). -/
theorem isPeriplecticQF_D10 {q : ℝ} (hq : q ≠ -1) :
    let _ := lsaD10 q
    LieSuperalgebra.IsPeriplecticQuasiFrobenius grading22 (omegaD10 q) :=
  mk_periplecticQF22 (lsaD10 q) (omegaD10 q)
    (((w22_hom 0 2).smul (1 + q)).add (w22_hom 1 3))
    (((w22_skew 0 2).smul (1 + q)).add (w22_skew 1 3))
    (nondegenerate_of_basis22 (omegaD10 q)
      (fun x h1 h2 h3 h4 ↦ by
        simp only [omegaD10_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind)
      (fun y h1 h2 h3 h4 ↦ by
        simp only [omegaD10_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)) <|
    isClosed22_of_four (lsaD10 q) (omegaD10 q)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10_apply, lsaD10_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10_apply, lsaD10_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10_apply, lsaD10_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10_apply, lsaD10_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- `D^{10}_{-1}` admits no quasi-Frobenius form (Table 1). -/
theorem not_isQuasiFrobenius_D10_neg1 :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD10 (-1); LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsaD10 (-1)
  intro ω hω
  have hs20 := skew_basis22 hω.isSuperSkew 2 0
  have hs31 := skew_basis22 hω.isSuperSkew 3 1
  have hc012 := closed_basis22 hω.isClosed 0 1 2
  have hc013 := closed_basis22 hω.isClosed 0 1 3
  have hc023 := closed_basis22 hω.isClosed 0 2 3
  have hc123 := closed_basis22 hω.isClosed 1 2 3
  simp only [lsaD10_bracket_apply, stdBasis4_zero, stdBasis4_one, stdBasis4_two, stdBasis4_three,
    par22_zero, par22_one, par22_two, par22_three, coe_koszulSign, e1_apply, e2_apply, e3_apply,
    e4_apply, vec4_eq_lincomb22, map_add, map_smul, smul_eq_mul]
    at hs20 hs31 hc012 hc013 hc023 hc123
  norm_num at hs20 hs31 hc012 hc013 hc023 hc123
  exact not_nondegenerate_of_row_zero22 (a := 2)
    (by simpa only [stdBasis4_two] using (by linarith : ω e3 e1 = 0))
    (by simpa only [stdBasis4_two] using (by linarith : ω e3 e2 = 0))
    (by simpa only [stdBasis4_two] using (by linarith : ω e3 e3 = 0))
    (by simpa only [stdBasis4_two] using (by linarith : ω e3 e4 = 0)) hω.nondegenerate

/-! ### Table 2: Nontrivial Lie superalgebras of superdimension `2|2` -/

/-- Orthosymplectic symplectic form `e₁* ∧ e₂* - (1/2) e₃* ∧ e₃* - (1/2) e₄* ∧ e₄*` for
`(D^7_{1/2, 1/2})^1` (Table 2). -/
def omegaD7Half1 : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  w22 0 1 - (1 / 2 : ℝ) • w22 2 2 - (1 / 2 : ℝ) • w22 3 3

/-- Evaluation of `omegaD7Half1`. -/
@[simp] theorem omegaD7Half1_apply (x y : Fin 4 → ℝ) :
    omegaD7Half1 x y = (x 0 * y 1 - x 1 * y 0) + x 2 * y 2 + x 3 * y 3 := by
  simp only [omegaD7Half1, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, w22_apply,
    par22_zero, par22_one, par22_two, par22_three, coe_koszulSign]
  norm_num; ring

private theorem nondegenerate_omegaD7Half1 : omegaD7Half1.Nondegenerate :=
  nondegenerate_of_basis22 omegaD7Half1
    (fun x h1 h2 h3 h4 ↦ by
      simp only [omegaD7Half1_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind)
    (fun y h1 h2 h3 h4 ↦ by
      simp only [omegaD7Half1_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind)

/-- `(D^7_{1/2, 1/2})^1` admits the orthosymplectic quasi-Frobenius form `omegaD7Half1`
(Table 2). -/
theorem isOrthosymplecticQF_D7Half1 :
    let _ := lsaD7Half1
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaD7Half1 :=
  mk_orthosymplecticQF22 lsaD7Half1 omegaD7Half1
    (((w22_hom 0 1).sub ((w22_hom 2 2).smul _)).sub ((w22_hom 3 3).smul _))
    (((w22_skew 0 1).sub ((w22_skew 2 2).smul _)).sub ((w22_skew 3 3).smul _))
    nondegenerate_omegaD7Half1 <|
    isClosed22_of_four lsaD7Half1 omegaD7Half1
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Half1_apply, lsaD7Half1_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Half1_apply, lsaD7Half1_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Half1_apply, lsaD7Half1_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Half1_apply, lsaD7Half1_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- Orthosymplectic symplectic form `-e₁* ∧ e₂* + (1/2) e₃* ∧ e₃* - (1/2) e₄* ∧ e₄*` for
`(D^7_{1/2, 1/2})^2` (Table 2). -/
def omegaD7Half2 : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  -w22 0 1 + (1 / 2 : ℝ) • w22 2 2 - (1 / 2 : ℝ) • w22 3 3

/-- Evaluation of `omegaD7Half2`. -/
@[simp] theorem omegaD7Half2_apply (x y : Fin 4 → ℝ) :
    omegaD7Half2 x y = -(x 0 * y 1 - x 1 * y 0) - x 2 * y 2 + x 3 * y 3 := by
  simp only [omegaD7Half2, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul, w22_apply, par22_zero, par22_one, par22_two, par22_three,
    coe_koszulSign]
  norm_num; ring

/-- `(D^7_{1/2, 1/2})^2` admits the orthosymplectic quasi-Frobenius form `omegaD7Half2`
(Table 2). -/
theorem isOrthosymplecticQF_D7Half2 :
    let _ := lsaD7Half2
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaD7Half2 :=
  mk_orthosymplecticQF22 lsaD7Half2 omegaD7Half2
    (((w22_hom 0 1).neg.add ((w22_hom 2 2).smul _)).sub ((w22_hom 3 3).smul _))
    (((w22_skew 0 1).neg.add ((w22_skew 2 2).smul _)).sub ((w22_skew 3 3).smul _))
    (nondegenerate_of_basis22 omegaD7Half2
      (fun x h1 h2 h3 h4 ↦ by
        simp only [omegaD7Half2_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)
      (fun y h1 h2 h3 h4 ↦ by
        simp only [omegaD7Half2_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)) <|
    isClosed22_of_four lsaD7Half2 omegaD7Half2
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Half2_apply, lsaD7Half2_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Half2_apply, lsaD7Half2_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Half2_apply, lsaD7Half2_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7Half2_apply, lsaD7Half2_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- `(D^7_{1/2, 1/2})^3` admits no quasi-Frobenius form (Table 2). -/
theorem not_isQuasiFrobenius_D7Half3 :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD7Half3; LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsaD7Half3
  intro ω hω
  obtain ⟨hs11, hs21, hs31, hs32⟩ := skew_lower22 hω.isSuperSkew
  have hc012 := closed_basis22 hω.isClosed 0 1 2
  have hc013 := closed_basis22 hω.isClosed 0 1 3
  have hc023 := closed_basis22 hω.isClosed 0 2 3
  have hc033 := closed_basis22 hω.isClosed 0 3 3
  simp only [lsaD7Half3_bracket_apply, stdBasis4_zero, stdBasis4_one, stdBasis4_two,
    stdBasis4_three, par22_zero, par22_one, par22_two, par22_three, coe_koszulSign, e1_apply,
    e2_apply, e3_apply, e4_apply, vec4_eq_lincomb22, map_add, map_smul, smul_eq_mul]
    at hc012 hc013 hc023 hc033
  norm_num at hc012 hc013 hc023 hc033
  exact not_nondegenerate_of_dep_col0_22 (a := 1) (b := 3) (by decide)
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e2 = 0))
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e3 = 0))
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e4 = 0))
    (by simpa only [stdBasis4_three] using (by linarith : ω e4 e2 = 0))
    (by simpa only [stdBasis4_three] using (by linarith : ω e4 e3 = 0))
    (by simpa only [stdBasis4_three] using (by linarith : ω e4 e4 = 0)) hω.nondegenerate

/-- Orthosymplectic symplectic form `e₁* ∧ e₂* - e₃* ∧ e₄*` for `(D^7_{1-p, p})` (Table 2). -/
def omegaD7OneMinusP : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w22 0 1 - w22 2 3

/-- Evaluation of `omegaD7OneMinusP`. -/
@[simp] theorem omegaD7OneMinusP_apply (x y : Fin 4 → ℝ) :
    omegaD7OneMinusP x y = (x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 + x 3 * y 2) := by
  simp only [omegaD7OneMinusP, LinearMap.sub_apply, w22_apply, par22_zero, par22_one, par22_two,
    par22_three, coe_koszulSign]
  norm_num; ring

/-- `(D^7_{1-p, p})` admits the orthosymplectic quasi-Frobenius form `omegaD7OneMinusP` for all
`p` (Table 2). -/
theorem isOrthosymplecticQF_D7OneMinusP (p : ℝ) :
    let _ := lsaD7OneMinusP p
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaD7OneMinusP :=
  mk_orthosymplecticQF22 (lsaD7OneMinusP p) omegaD7OneMinusP ((w22_hom 0 1).sub (w22_hom 2 3))
    ((w22_skew 0 1).sub (w22_skew 2 3))
    (nondegenerate_of_basis22 omegaD7OneMinusP
      (fun x h1 h2 h3 h4 ↦ by
        simp only [omegaD7OneMinusP_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)
      (fun y h1 h2 h3 h4 ↦ by
        simp only [omegaD7OneMinusP_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)) <|
    isClosed22_of_four (lsaD7OneMinusP p) omegaD7OneMinusP
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7OneMinusP_apply, lsaD7OneMinusP_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7OneMinusP_apply, lsaD7OneMinusP_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7OneMinusP_apply, lsaD7OneMinusP_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD7OneMinusP_apply, lsaD7OneMinusP_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)

/-- `(D^8_{1/2})` admits no quasi-Frobenius form (Table 2). -/
theorem not_isQuasiFrobenius_D8Half :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD8Half; LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsaD8Half
  intro ω hω
  have hs11 := skew_basis22 hω.isSuperSkew 1 1
  have hs21 := skew_basis22 hω.isSuperSkew 2 1
  have hs31 := skew_basis22 hω.isSuperSkew 3 1
  have hs32 := skew_basis22 hω.isSuperSkew 3 2
  have hc012 := closed_basis22 hω.isClosed 0 1 2
  have hc013 := closed_basis22 hω.isClosed 0 1 3
  have hc022 := closed_basis22 hω.isClosed 0 2 2
  have hc023 := closed_basis22 hω.isClosed 0 2 3
  simp only [lsaD8Half_bracket_apply, stdBasis4_zero, stdBasis4_one, stdBasis4_two,
    stdBasis4_three, par22_zero, par22_one, par22_two, par22_three, coe_koszulSign, e1_apply,
    e2_apply, e3_apply, e4_apply, vec4_eq_lincomb22, map_add, map_smul, smul_eq_mul]
    at hs11 hs21 hs31 hs32 hc012 hc013 hc022 hc023
  norm_num at hs11 hs21 hs31 hs32 hc012 hc013 hc022 hc023
  exact not_nondegenerate_of_dep_col0_22 (a := 1) (b := 2) (by decide)
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e2 = 0))
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e3 = 0))
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e4 = 0))
    (by simpa only [stdBasis4_two] using (by linarith : ω e3 e2 = 0))
    (by simpa only [stdBasis4_two] using (by linarith : ω e3 e3 = 0))
    (by simpa only [stdBasis4_two] using (by linarith : ω e3 e4 = 0)) hω.nondegenerate

/-- Orthosymplectic symplectic form `e₁* ∧ e₂* - (1/2) e₃* ∧ e₃* - (1/2) e₄* ∧ e₄*` for
`(D^9_{1/2, p})` (Table 2). -/
def omegaD9Half : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  w22 0 1 - (1 / 2 : ℝ) • w22 2 2 - (1 / 2 : ℝ) • w22 3 3

/-- Evaluation of `omegaD9Half`. -/
@[simp] theorem omegaD9Half_apply (x y : Fin 4 → ℝ) :
    omegaD9Half x y = (x 0 * y 1 - x 1 * y 0) + x 2 * y 2 + x 3 * y 3 :=
  omegaD7Half1_apply x y

/-- `(D^9_{1/2, p})` admits the orthosymplectic quasi-Frobenius form `omegaD9Half` for all `p`
(Table 2). -/
theorem isOrthosymplecticQF_D9Half (p : ℝ) :
    let _ := lsaD9Half p
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaD9Half :=
  mk_orthosymplecticQF22 (lsaD9Half p) omegaD9Half
    (((w22_hom 0 1).sub ((w22_hom 2 2).smul _)).sub ((w22_hom 3 3).smul _))
    (((w22_skew 0 1).sub ((w22_skew 2 2).smul _)).sub ((w22_skew 3 3).smul _))
    nondegenerate_omegaD7Half1 <|
    isClosed22_of_four (lsaD9Half p) omegaD9Half
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD9Half_apply, lsaD9Half_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD9Half_apply, lsaD9Half_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD9Half_apply, lsaD9Half_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD9Half_apply, lsaD9Half_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- Orthosymplectic symplectic form `2 e₂* ∧ e₁* - e₃* ∧ e₄*` for `(D^{10}_0)^1` (Table 2). -/
def omegaD10Zero1Even : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := (2 : ℝ) • w22 1 0 - w22 2 3

/-- Evaluation of `omegaD10Zero1Even`. -/
@[simp] theorem omegaD10Zero1Even_apply (x y : Fin 4 → ℝ) :
    omegaD10Zero1Even x y = 2 * (x 1 * y 0 - x 0 * y 1) + (x 2 * y 3 + x 3 * y 2) := by
  simp only [omegaD10Zero1Even, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, w22_apply,
    par22_zero, par22_one, par22_two, par22_three, coe_koszulSign]
  norm_num; ring

/-- `(D^{10}_0)^1` admits the orthosymplectic quasi-Frobenius form `omegaD10Zero1Even`
(Table 2). -/
theorem isOrthosymplecticQF_D10Zero1 :
    let _ := lsaD10Zero1
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaD10Zero1Even :=
  mk_orthosymplecticQF22 lsaD10Zero1 omegaD10Zero1Even
    (((w22_hom 1 0).smul 2).sub (w22_hom 2 3))
    (((w22_skew 1 0).smul 2).sub (w22_skew 2 3))
    (nondegenerate_of_basis22 omegaD10Zero1Even
      (fun x h1 h2 h3 h4 ↦ by
        simp only [omegaD10Zero1Even_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)
      (fun y h1 h2 h3 h4 ↦ by
        simp only [omegaD10Zero1Even_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)) <|
    isClosed22_of_four lsaD10Zero1 omegaD10Zero1Even
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero1Even_apply, lsaD10Zero1_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero1Even_apply, lsaD10Zero1_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero1Even_apply, lsaD10Zero1_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero1Even_apply, lsaD10Zero1_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)

/-- Periplectic symplectic form `e₁* ∧ e₃* + e₂* ∧ e₄*` for `(D^{10}_0)^1` (Table 2). -/
def omegaD10Zero1Odd : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w22 0 2 + w22 1 3

/-- Evaluation of `omegaD10Zero1Odd`. -/
@[simp] theorem omegaD10Zero1Odd_apply (x y : Fin 4 → ℝ) :
    omegaD10Zero1Odd x y = (x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1) := by
  simp only [omegaD10Zero1Odd, LinearMap.add_apply, w22_apply, par22_zero, par22_one, par22_two,
    par22_three, coe_koszulSign]
  norm_num

private theorem nondegenerate_omegaD10Zero1Odd : omegaD10Zero1Odd.Nondegenerate :=
  nondegenerate_of_basis22 omegaD10Zero1Odd
    (fun x h1 h2 h3 h4 ↦ by
      simp only [omegaD10Zero1Odd_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      grind)
    (fun y h1 h2 h3 h4 ↦ by
      simp only [omegaD10Zero1Odd_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      grind)

/-- `(D^{10}_0)^1` admits the periplectic quasi-Frobenius form `omegaD10Zero1Odd` (Table 2). -/
theorem isPeriplecticQF_D10Zero1 :
    let _ := lsaD10Zero1
    LieSuperalgebra.IsPeriplecticQuasiFrobenius grading22 omegaD10Zero1Odd :=
  mk_periplecticQF22 lsaD10Zero1 omegaD10Zero1Odd ((w22_hom 0 2).add (w22_hom 1 3))
    ((w22_skew 0 2).add (w22_skew 1 3)) nondegenerate_omegaD10Zero1Odd <|
    isClosed22_of_four lsaD10Zero1 omegaD10Zero1Odd
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero1Odd_apply, lsaD10Zero1_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero1Odd_apply, lsaD10Zero1_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero1Odd_apply, lsaD10Zero1_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero1Odd_apply, lsaD10Zero1_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)

/-- Orthosymplectic symplectic form `2 e₁* ∧ e₂* - e₃* ∧ e₄*` for `(D^{10}_0)^2` (Table 2,
repaired sign on `e₁* ∧ e₂*`). -/
def omegaD10Zero2Even : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := (2 : ℝ) • w22 0 1 - w22 2 3

/-- Evaluation of `omegaD10Zero2Even`. -/
@[simp] theorem omegaD10Zero2Even_apply (x y : Fin 4 → ℝ) :
    omegaD10Zero2Even x y = 2 * (x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 + x 3 * y 2) := by
  simp only [omegaD10Zero2Even, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, w22_apply,
    par22_zero, par22_one, par22_two, par22_three, coe_koszulSign]
  norm_num; ring

private theorem nondegenerate_omegaD10Zero2Even : omegaD10Zero2Even.Nondegenerate :=
  nondegenerate_of_basis22 omegaD10Zero2Even
    (fun x h1 h2 h3 h4 ↦ by
      simp only [omegaD10Zero2Even_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      grind)
    (fun y h1 h2 h3 h4 ↦ by
      simp only [omegaD10Zero2Even_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      grind)

/-- `(D^{10}_0)^2` admits the orthosymplectic quasi-Frobenius form `omegaD10Zero2Even`
(Table 2, repaired sign). -/
theorem isOrthosymplecticQF_D10Zero2 :
    let _ := lsaD10Zero2
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaD10Zero2Even :=
  mk_orthosymplecticQF22 lsaD10Zero2 omegaD10Zero2Even
    (((w22_hom 0 1).smul 2).sub (w22_hom 2 3))
    (((w22_skew 0 1).smul 2).sub (w22_skew 2 3)) nondegenerate_omegaD10Zero2Even <|
    isClosed22_of_four lsaD10Zero2 omegaD10Zero2Even
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero2Even_apply, lsaD10Zero2_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero2Even_apply, lsaD10Zero2_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero2Even_apply, lsaD10Zero2_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero2Even_apply, lsaD10Zero2_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)

/-- Periplectic symplectic form `e₁* ∧ e₃* + e₂* ∧ e₄*` for `(D^{10}_0)^2` (Table 2). -/
def omegaD10Zero2Odd : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w22 0 2 + w22 1 3

/-- Evaluation of `omegaD10Zero2Odd`. -/
@[simp] theorem omegaD10Zero2Odd_apply (x y : Fin 4 → ℝ) :
    omegaD10Zero2Odd x y = (x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1) :=
  omegaD10Zero1Odd_apply x y

/-- `(D^{10}_0)^2` admits the periplectic quasi-Frobenius form `omegaD10Zero2Odd` (Table 2). -/
theorem isPeriplecticQF_D10Zero2 :
    let _ := lsaD10Zero2
    LieSuperalgebra.IsPeriplecticQuasiFrobenius grading22 omegaD10Zero2Odd :=
  mk_periplecticQF22 lsaD10Zero2 omegaD10Zero2Odd ((w22_hom 0 2).add (w22_hom 1 3))
    ((w22_skew 0 2).add (w22_skew 1 3)) nondegenerate_omegaD10Zero1Odd <|
    isClosed22_of_four lsaD10Zero2 omegaD10Zero2Odd
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero2Odd_apply, lsaD10Zero2_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero2Odd_apply, lsaD10Zero2_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero2Odd_apply, lsaD10Zero2_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaD10Zero2Odd_apply, lsaD10Zero2_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)

/-- `(2A_{1,1} + 2A)^1` admits no quasi-Frobenius form (Table 2). -/
theorem not_isQuasiFrobenius_2A11Plus2A1 :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsa2A11Plus2A1; LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsa2A11Plus2A1
  intro ω hω
  obtain ⟨hs00, hs02, hs03⟩ := skew_row0_22 hω.isSuperSkew
  have hc033 := closed_basis22 hω.isClosed 0 3 3
  have hc222 := closed_basis22 hω.isClosed 2 2 2
  have hc223 := closed_basis22 hω.isClosed 2 2 3
  simp only [lsa2A11Plus2A1_bracket_apply, stdBasis4_zero, stdBasis4_two, stdBasis4_three,
    par22_zero, par22_two, par22_three, coe_koszulSign, e1_apply, e3_apply, e4_apply,
    vec4_eq_lincomb22, map_add, map_smul, smul_eq_mul] at hc033 hc222 hc223
  norm_num at hc033 hc222 hc223
  exact not_nondegenerate_of_row_zero22 (a := 0) (by simpa only [stdBasis4_zero] using hs00)
    (by simpa only [stdBasis4_zero] using (by linarith : ω e1 e2 = 0))
    (by simpa only [stdBasis4_zero] using (by linarith : ω e1 e3 = 0))
    (by simpa only [stdBasis4_zero] using (by linarith : ω e1 e4 = 0)) hω.nondegenerate

/-- `(2A_{1,1} + 2A)^2` admits no quasi-Frobenius form (Table 2). -/
theorem not_isQuasiFrobenius_2A11Plus2A2 :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsa2A11Plus2A2; LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsa2A11Plus2A2
  intro ω hω
  obtain ⟨hs00, hs02, hs03⟩ := skew_row0_22 hω.isSuperSkew
  have hc033 := closed_basis22 hω.isClosed 0 3 3
  have hc222 := closed_basis22 hω.isClosed 2 2 2
  have hc223 := closed_basis22 hω.isClosed 2 2 3
  simp only [lsa2A11Plus2A2_bracket_apply, stdBasis4_zero, stdBasis4_two, stdBasis4_three,
    par22_zero, par22_two, par22_three, coe_koszulSign, e1_apply, e3_apply, e4_apply,
    vec4_eq_lincomb22, map_add, map_smul, smul_eq_mul] at hc033 hc222 hc223
  norm_num at hc033 hc222 hc223
  exact not_nondegenerate_of_row_zero22 (a := 0) (by simpa only [stdBasis4_zero] using hs00)
    (by simpa only [stdBasis4_zero] using (by linarith : ω e1 e2 = 0))
    (by simpa only [stdBasis4_zero] using (by linarith : ω e1 e3 = 0))
    (by simpa only [stdBasis4_zero] using (by linarith : ω e1 e4 = 0)) hω.nondegenerate

/-- Periplectic symplectic form `e₂* ∧ e₃* - e₁* ∧ e₄*` for `(2A_{1,1} + 2A)^3_{1/2}`
(Table 2). -/
def omega2A11Plus2A3Half : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w22 1 2 - w22 0 3

/-- Evaluation of `omega2A11Plus2A3Half`. -/
@[simp] theorem omega2A11Plus2A3Half_apply (x y : Fin 4 → ℝ) :
    omega2A11Plus2A3Half x y = (x 1 * y 2 - x 2 * y 1) - (x 0 * y 3 - x 3 * y 0) := by
  simp only [omega2A11Plus2A3Half, LinearMap.sub_apply, w22_apply, par22_zero, par22_one,
    par22_two, par22_three, coe_koszulSign]
  norm_num

/-- `(2A_{1,1} + 2A)^3_{1/2}` admits the periplectic quasi-Frobenius form `omega2A11Plus2A3Half`
(Table 2). -/
theorem isPeriplecticQF_2A11Plus2A3_half :
    let _ := lsa2A11Plus2A3 (1 / 2)
    LieSuperalgebra.IsPeriplecticQuasiFrobenius grading22 omega2A11Plus2A3Half :=
  mk_periplecticQF22 (lsa2A11Plus2A3 (1 / 2)) omega2A11Plus2A3Half
    ((w22_hom 1 2).sub (w22_hom 0 3)) ((w22_skew 1 2).sub (w22_skew 0 3))
    (nondegenerate_of_basis22 omega2A11Plus2A3Half
      (fun x h1 h2 h3 h4 ↦ by
        simp only [omega2A11Plus2A3Half_apply, e1_apply, e2_apply, e3_apply, e4_apply]
          at h1 h2 h3 h4
        grind)
      (fun y h1 h2 h3 h4 ↦ by
        simp only [omega2A11Plus2A3Half_apply, e1_apply, e2_apply, e3_apply, e4_apply]
          at h1 h2 h3 h4
        grind)) <|
    isClosed22_of_four (lsa2A11Plus2A3 (1 / 2)) omega2A11Plus2A3Half
      (fun _ _ _ _ _ _ ↦ by
        simp only [omega2A11Plus2A3Half_apply, lsa2A11Plus2A3_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omega2A11Plus2A3Half_apply, lsa2A11Plus2A3_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omega2A11Plus2A3Half_apply, lsa2A11Plus2A3_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omega2A11Plus2A3Half_apply, lsa2A11Plus2A3_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)

/-- `(2A_{1,1} + 2A)^3_p` admits no quasi-Frobenius form when `0 < p` and `p ≠ 1 / 2`
(Table 2). -/
theorem not_isQuasiFrobenius_2A11Plus2A3 {p : ℝ} (hp : 0 < p) (hp' : p ≠ 1 / 2) :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsa2A11Plus2A3 p; LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsa2A11Plus2A3 p
  intro ω hω
  obtain ⟨hs00, hs02, hs03⟩ := skew_row0_22 hω.isSuperSkew
  have hc033 := closed_basis22 hω.isClosed 0 3 3
  have hc222 := closed_basis22 hω.isClosed 2 2 2
  have hc333 := closed_basis22 hω.isClosed 3 3 3
  have hc223 := closed_basis22 hω.isClosed 2 2 3
  have hc233 := closed_basis22 hω.isClosed 2 3 3
  simp only [lsa2A11Plus2A3_bracket_apply, stdBasis4_zero, stdBasis4_two, stdBasis4_three,
    par22_zero, par22_two, par22_three, coe_koszulSign, e1_apply, e3_apply, e4_apply,
    vec4_eq_lincomb22, map_add, map_smul, smul_eq_mul] at hc033 hc222 hc333 hc223 hc233
  norm_num at hc033 hc222 hc333 hc223 hc233
  have h14p : 1 - 4 * p ^ 2 ≠ 0 := by
    intro heq
    have hfac : (1 - 2 * p) * (1 + 2 * p) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hp' (by linarith)
    · linarith
  exact not_nondegenerate_of_row_zero22 (a := 0) (by simpa only [stdBasis4_zero] using hs00)
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e2 = 0))
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e3 = 0))
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e4 = 0)) hω.nondegenerate

/-- `(2A_{1,1} + 2A)^4_p` admits no quasi-Frobenius form for any `p : ℝ` (Table 2). -/
theorem not_isQuasiFrobenius_2A11Plus2A4 (p : ℝ) :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsa2A11Plus2A4 p; LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsa2A11Plus2A4 p
  intro ω hω
  obtain ⟨hs00, hs02, hs03⟩ := skew_row0_22 hω.isSuperSkew
  have hc033 := closed_basis22 hω.isClosed 0 3 3
  have hc222 := closed_basis22 hω.isClosed 2 2 2
  have hc333 := closed_basis22 hω.isClosed 3 3 3
  have hc223 := closed_basis22 hω.isClosed 2 2 3
  have hc233 := closed_basis22 hω.isClosed 2 3 3
  simp only [lsa2A11Plus2A4_bracket_apply, stdBasis4_zero, stdBasis4_two, stdBasis4_three,
    par22_zero, par22_two, par22_three, coe_koszulSign, e1_apply, e3_apply, e4_apply,
    vec4_eq_lincomb22, map_add, map_smul, smul_eq_mul] at hc033 hc222 hc333 hc223 hc233
  norm_num at hc033 hc222 hc333 hc223 hc233
  have h14p : 1 + 4 * p ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  exact not_nondegenerate_of_row_zero22 (a := 0) (by simpa only [stdBasis4_zero] using hs00)
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e2 = 0))
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e3 = 0))
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e4 = 0)) hω.nondegenerate

/-- Orthosymplectic symplectic form `(1/2) e₂* ∧ e₁* + (1/2) e₃* ∧ e₄* + (1/4) e₄* ∧ e₄*` for
`(C^1_1 + A)` (Table 2). -/
def omegaC1OnePlusA : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  (1 / 2 : ℝ) • w22 1 0 + (1 / 2 : ℝ) • w22 2 3 + (1 / 4 : ℝ) • w22 3 3

/-- Evaluation of `omegaC1OnePlusA`. -/
@[simp] theorem omegaC1OnePlusA_apply (x y : Fin 4 → ℝ) :
    omegaC1OnePlusA x y =
      (1 / 2) * (x 1 * y 0 - x 0 * y 1) - (1 / 2) * (x 2 * y 3 + x 3 * y 2) -
        (1 / 2) * (x 3 * y 3) := by
  simp only [omegaC1OnePlusA, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, w22_apply,
    par22_zero, par22_one, par22_two, par22_three, coe_koszulSign]
  norm_num; ring

/-- `(C^1_1 + A)` admits the orthosymplectic quasi-Frobenius form `omegaC1OnePlusA` (Table 2). -/
theorem isOrthosymplecticQF_C1OnePlusA :
    let _ := lsaC1OnePlusA
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaC1OnePlusA :=
  mk_orthosymplecticQF22 lsaC1OnePlusA omegaC1OnePlusA
    ((((w22_hom 1 0).smul _).add ((w22_hom 2 3).smul _)).add ((w22_hom 3 3).smul _))
    ((((w22_skew 1 0).smul _).add ((w22_skew 2 3).smul _)).add ((w22_skew 3 3).smul _))
    (nondegenerate_of_basis22 omegaC1OnePlusA
      (fun x h1 h2 h3 h4 ↦ by
        simp only [omegaC1OnePlusA_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)
      (fun y h1 h2 h3 h4 ↦ by
        simp only [omegaC1OnePlusA_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)) <|
    isClosed22_of_four lsaC1OnePlusA omegaC1OnePlusA
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC1OnePlusA_apply, lsaC1OnePlusA_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC1OnePlusA_apply, lsaC1OnePlusA_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC1OnePlusA_apply, lsaC1OnePlusA_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC1OnePlusA_apply, lsaC1OnePlusA_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)

/-- Orthosymplectic symplectic form `λ e₁* ∧ e₂* - (λ/2) e₃* ∧ e₃* - (μ/2) e₄* ∧ e₄*` for
`(C^1_{1/2} + A)` (Table 2). -/
def omegaC1HalfPlusA (lam μ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  lam • w22 0 1 - (lam / 2) • w22 2 2 - (μ / 2) • w22 3 3

/-- Evaluation of `omegaC1HalfPlusA lam μ`. -/
@[simp] theorem omegaC1HalfPlusA_apply (lam μ : ℝ) (x y : Fin 4 → ℝ) :
    omegaC1HalfPlusA lam μ x y =
      lam * (x 0 * y 1 - x 1 * y 0) + lam * (x 2 * y 2) + μ * (x 3 * y 3) := by
  simp only [omegaC1HalfPlusA, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, w22_apply,
    par22_zero, par22_one, par22_two, par22_three, coe_koszulSign]
  norm_num; ring

/-- `(C^1_{1/2} + A)` admits the orthosymplectic quasi-Frobenius form `omegaC1HalfPlusA lam μ`
whenever `lam * μ ≠ 0` (Table 2). -/
theorem isOrthosymplecticQF_C1HalfPlusA {lam μ : ℝ} (h : lam * μ ≠ 0) :
    let _ := lsaC1HalfPlusA
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 (omegaC1HalfPlusA lam μ) :=
  mk_orthosymplecticQF22 lsaC1HalfPlusA (omegaC1HalfPlusA lam μ)
    ((((w22_hom 0 1).smul _).sub ((w22_hom 2 2).smul _)).sub ((w22_hom 3 3).smul _))
    ((((w22_skew 0 1).smul _).sub ((w22_skew 2 2).smul _)).sub ((w22_skew 3 3).smul _))
    (nondegenerate_of_basis22 (omegaC1HalfPlusA lam μ)
      (fun x h1 h2 h3 h4 ↦ by
        have hlam : lam ≠ 0 := left_ne_zero_of_mul h
        have hμ : μ ≠ 0 := right_ne_zero_of_mul h
        simp only [omegaC1HalfPlusA_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)
      (fun y h1 h2 h3 h4 ↦ by
        have hlam : lam ≠ 0 := left_ne_zero_of_mul h
        have hμ : μ ≠ 0 := right_ne_zero_of_mul h
        simp only [omegaC1HalfPlusA_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
        grind)) <|
    isClosed22_of_four lsaC1HalfPlusA (omegaC1HalfPlusA lam μ)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC1HalfPlusA_apply, lsaC1HalfPlusA_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC1HalfPlusA_apply, lsaC1HalfPlusA_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC1HalfPlusA_apply, lsaC1HalfPlusA_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC1HalfPlusA_apply, lsaC1HalfPlusA_bracket_apply, vec4_zero, vec4_one,
          vec4_two, vec4_three]; ring)

/-- `(C^2_{-1} + A)` admits no quasi-Frobenius form (Table 2). -/
theorem not_isQuasiFrobenius_C2Neg1PlusA :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaC2Neg1PlusA; LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsaC2Neg1PlusA
  intro ω hω
  have hs10 := skew_basis22 hω.isSuperSkew 1 0
  have hs11 := skew_basis22 hω.isSuperSkew 1 1
  have hs32 := skew_basis22 hω.isSuperSkew 3 2
  have hc012 := closed_basis22 hω.isClosed 0 1 2
  have hc013 := closed_basis22 hω.isClosed 0 1 3
  have hc023 := closed_basis22 hω.isClosed 0 2 3
  simp only [lsaC2Neg1PlusA_bracket_apply, stdBasis4_zero, stdBasis4_one, stdBasis4_two,
    stdBasis4_three, par22_zero, par22_one, par22_two, par22_three, coe_koszulSign, e1_apply,
    e2_apply, e3_apply, e4_apply, vec4_eq_lincomb22, map_add, map_smul, smul_eq_mul]
    at hs10 hs11 hs32 hc012 hc013 hc023
  norm_num at hs10 hs11 hs32 hc012 hc013 hc023
  exact not_nondegenerate_of_row_zero22 (a := 1)
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e1 = 0))
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e2 = 0))
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e3 = 0))
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e4 = 0)) hω.nondegenerate

/-- Orthosymplectic symplectic form `2 e₁* ∧ e₂* - e₃* ∧ e₄*` for `(C^3 + A)` (Table 2). -/
def omegaC3PlusA : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := (2 : ℝ) • w22 0 1 - w22 2 3

/-- Evaluation of `omegaC3PlusA`. -/
@[simp] theorem omegaC3PlusA_apply (x y : Fin 4 → ℝ) :
    omegaC3PlusA x y = 2 * (x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 + x 3 * y 2) :=
  omegaD10Zero2Even_apply x y

/-- `(C^3 + A)` admits the orthosymplectic quasi-Frobenius form `omegaC3PlusA` (Table 2). -/
theorem isOrthosymplecticQF_C3PlusA :
    let _ := lsaC3PlusA
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaC3PlusA :=
  mk_orthosymplecticQF22 lsaC3PlusA omegaC3PlusA
    (((w22_hom 0 1).smul 2).sub (w22_hom 2 3))
    (((w22_skew 0 1).smul 2).sub (w22_skew 2 3)) nondegenerate_omegaD10Zero2Even <|
    isClosed22_of_four lsaC3PlusA omegaC3PlusA
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC3PlusA_apply, lsaC3PlusA_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC3PlusA_apply, lsaC3PlusA_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC3PlusA_apply, lsaC3PlusA_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [omegaC3PlusA_apply, lsaC3PlusA_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- `(C^5_0 + A)` admits no quasi-Frobenius form (Table 2). -/
theorem not_isQuasiFrobenius_C5ZeroPlusA :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaC5ZeroPlusA; LieSuperalgebra.IsQuasiFrobenius grading22 ω) := by
  let _ := lsaC5ZeroPlusA
  intro ω hω
  have hs10 := skew_basis22 hω.isSuperSkew 1 0
  have hs11 := skew_basis22 hω.isSuperSkew 1 1
  have hs32 := skew_basis22 hω.isSuperSkew 3 2
  have hc012 := closed_basis22 hω.isClosed 0 1 2
  have hc013 := closed_basis22 hω.isClosed 0 1 3
  have hc022 := closed_basis22 hω.isClosed 0 2 2
  have hc033 := closed_basis22 hω.isClosed 0 3 3
  simp only [lsaC5ZeroPlusA_bracket_apply, stdBasis4_zero, stdBasis4_one, stdBasis4_two,
    stdBasis4_three, par22_zero, par22_one, par22_two, par22_three, coe_koszulSign, e1_apply,
    e2_apply, e3_apply, e4_apply, vec4_eq_lincomb22, map_add, map_smul, smul_eq_mul]
    at hs10 hs11 hs32 hc012 hc013 hc022 hc033
  norm_num at hs10 hs11 hs32 hc012 hc013 hc022 hc033
  exact not_nondegenerate_of_row_zero22 (a := 1)
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e1 = 0))
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e2 = 0))
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e3 = 0))
    (by simpa only [stdBasis4_one] using (by linarith : ω e2 e4 = 0)) hω.nondegenerate

end Papers.arxiv_2410_01520
