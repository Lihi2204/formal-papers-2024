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
public import Papers.arxiv_2410_01520.BackhouseTable36
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-Frobenius Classification for Superdimensions `3|1` and `1|3` (Tables 3–6)

This module proves the general superdimension obstructions forbidding homogeneous (orthosymplectic
or periplectic) quasi-Frobenius forms in superdimensions `3|1` and `1|3`, and gives the complete
quasi-Frobenius classification for all 15 families of four-dimensional real Lie superalgebras of
superdimensions `3|1` and `1|3` in Tables 3–6 of Bouarroudj–Radu (`arXiv:2410.01520`). Every
positive family is realized by an explicit non-homogeneous `LieSuperalgebra.superWedge` form, and
every non-admissible family is proved to admit no quasi-Frobenius form. All results are proved
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### Superdimension obstructions for homogeneous quasi-Frobenius forms -/

/-- No Lie superalgebra of superdimension `3|1` admits an orthosymplectic or periplectic
quasi-Frobenius form, since `dim 𝔤₀ = 3` is odd and `3 ≠ 1`. -/
theorem no_homogeneous_qf_grading31 (L : LieSuperalgebra ℝ grading31)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := L
    ¬ LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading31 ω ∧
      ¬ LieSuperalgebra.IsPeriplecticQuasiFrobenius grading31 ω := by
  let _ := L
  have : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hev := LieSuperalgebra.even_finrank_zero_of_orthosymplectic h.isOrthosymplectic
    rw [finrank_grading31_zero] at hev
    exact absurd hev (by decide)
  · have heq := LieSuperalgebra.finrank_zero_eq_finrank_one_of_periplectic h.isPeriplectic
    rw [finrank_grading31_zero, finrank_grading31_one] at heq
    exact absurd heq (by decide)

/-- Every quasi-Frobenius form on a Lie superalgebra of superdimension `3|1` is non-homogeneous. -/
theorem not_isHomogeneous_of_isQuasiFrobenius_grading31 {L : LieSuperalgebra ℝ grading31}
    {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hω : let _ := L; LieSuperalgebra.IsQuasiFrobenius grading31 ω) :
    ¬ LieSuperalgebra.IsHomogeneousBilinForm grading31 0 ω ∧
      ¬ LieSuperalgebra.IsHomogeneousBilinForm grading31 1 ω := by
  let _ := L
  obtain ⟨h0, h1⟩ := no_homogeneous_qf_grading31 L ω
  refine ⟨fun h ↦ h0 ?_, fun h ↦ h1 ?_⟩
  · rw [LieSuperalgebra.isOrthosymplecticQuasiFrobenius_iff,
      LieSuperalgebra.isOrthosymplecticForm_iff]
    exact ⟨⟨h, hω.isSuperSkew, hω.nondegenerate⟩, hω.isClosed⟩
  · rw [LieSuperalgebra.isPeriplecticQuasiFrobenius_iff, LieSuperalgebra.isPeriplecticForm_iff]
    exact ⟨⟨h, hω.isSuperSkew, hω.nondegenerate⟩, hω.isClosed⟩

/-- No Lie superalgebra of superdimension `1|3` admits an orthosymplectic or periplectic
quasi-Frobenius form, since `dim 𝔤₀ = 1` is odd and `1 ≠ 3`. -/
theorem no_homogeneous_qf_grading13 (L : LieSuperalgebra ℝ grading13)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := L
    ¬ LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading13 ω ∧
      ¬ LieSuperalgebra.IsPeriplecticQuasiFrobenius grading13 ω := by
  let _ := L
  have : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hev := LieSuperalgebra.even_finrank_zero_of_orthosymplectic h.isOrthosymplectic
    rw [finrank_grading13_zero] at hev
    exact absurd hev (by decide)
  · have heq := LieSuperalgebra.finrank_zero_eq_finrank_one_of_periplectic h.isPeriplectic
    rw [finrank_grading13_zero, finrank_grading13_one] at heq
    exact absurd heq (by decide)

/-- Every quasi-Frobenius form on a Lie superalgebra of superdimension `1|3` is non-homogeneous. -/
theorem not_isHomogeneous_of_isQuasiFrobenius_grading13 {L : LieSuperalgebra ℝ grading13}
    {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hω : let _ := L; LieSuperalgebra.IsQuasiFrobenius grading13 ω) :
    ¬ LieSuperalgebra.IsHomogeneousBilinForm grading13 0 ω ∧
      ¬ LieSuperalgebra.IsHomogeneousBilinForm grading13 1 ω := by
  let _ := L
  obtain ⟨h0, h1⟩ := no_homogeneous_qf_grading13 L ω
  refine ⟨fun h ↦ h0 ?_, fun h ↦ h1 ?_⟩
  · rw [LieSuperalgebra.isOrthosymplecticQuasiFrobenius_iff,
      LieSuperalgebra.isOrthosymplecticForm_iff]
    exact ⟨⟨h, hω.isSuperSkew, hω.nondegenerate⟩, hω.isClosed⟩
  · rw [LieSuperalgebra.isPeriplecticQuasiFrobenius_iff, LieSuperalgebra.isPeriplecticForm_iff]
    exact ⟨⟨h, hω.isSuperSkew, hω.nondegenerate⟩, hω.isClosed⟩

/-! ### Private super-wedge and verification helpers for `3|1` and `1|3` -/

private theorem koszulSign_zsmul_real3113 (i j : ZMod 2) (r : ℝ) :
    (koszulSign i j • r : ℝ) = ((koszulSign i j : ℤ) : ℝ) * r := by
  rw [koszulSign_smul_eq_ite, coe_koszulSign]; split_ifs <;> simp

private theorem isHomogeneousDual_proj (p : Fin 4 → ZMod 2) (i : Fin 4) :
    LieSuperalgebra.IsHomogeneousDual (coordGrading p) (p i)
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) :=
  LieSuperalgebra.isHomogeneousDual_iff.mpr fun _ _ hx hne ↦
    (mem_coordGrading_iff.mp hx) i hne.symm

private def w31 (i j : Fin 4) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  LieSuperalgebra.superWedge grading31 (par31 i) (par31 j)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j)

private def w13 (i j : Fin 4) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  LieSuperalgebra.superWedge grading13 (par13 i) (par13 j)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j)

private theorem w31_apply (i j : Fin 4) (x y : Fin 4 → ℝ) :
    w31 i j x y = ((koszulSign (par31 i) (par31 j) : ℤ) : ℝ) * (x i * y j) - x j * y i := by
  rw [w31, LieSuperalgebra.superWedge_apply_of_isHomogeneousDual _
    (isHomogeneousDual_proj par31 i) (isHomogeneousDual_proj par31 j),
    LinearMap.proj_apply, LinearMap.proj_apply, LinearMap.proj_apply, LinearMap.proj_apply,
    koszulSign_zsmul_real3113]

private theorem w13_apply (i j : Fin 4) (x y : Fin 4 → ℝ) :
    w13 i j x y = ((koszulSign (par13 i) (par13 j) : ℤ) : ℝ) * (x i * y j) - x j * y i := by
  rw [w13, LieSuperalgebra.superWedge_apply_of_isHomogeneousDual _
    (isHomogeneousDual_proj par13 i) (isHomogeneousDual_proj par13 j),
    LinearMap.proj_apply, LinearMap.proj_apply, LinearMap.proj_apply, LinearMap.proj_apply,
    koszulSign_zsmul_real3113]

private theorem w31_skew (i j : Fin 4) :
    LieSuperalgebra.IsSuperSkewBilinForm grading31 (w31 i j) :=
  LieSuperalgebra.isSuperSkewBilinForm_superWedge grading31 (par31 i) (par31 j) _ _

private theorem w13_skew (i j : Fin 4) :
    LieSuperalgebra.IsSuperSkewBilinForm grading13 (w13 i j) :=
  LieSuperalgebra.isSuperSkewBilinForm_superWedge grading13 (par13 i) (par13 j) _ _

private theorem nondegenerate_of_basis3113 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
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

private theorem isClosedSuperForm_of_coord (p : Fin 4 → ZMod 2)
    (L : LieSuperalgebra ℝ (coordGrading p)) (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (h : ∀ i j k : ZMod 2, ∀ x y z : Fin 4 → ℝ,
      x ∈ coordGrading p i → y ∈ coordGrading p j → z ∈ coordGrading p k →
      ((koszulSign i k : ℤ) : ℝ) * ω x (L.bracket y z) +
        ((koszulSign k j : ℤ) : ℝ) * ω z (L.bracket x y) +
        ((koszulSign j i : ℤ) : ℝ) * ω y (L.bracket z x) = 0) :
    let _ := L; LieSuperalgebra.IsClosedSuperForm (coordGrading p) ω := by
  let _ := L
  rw [LieSuperalgebra.isClosedSuperForm_iff]
  intro i j k x y z hx hy hz
  simpa only [koszulSign_zsmul_real3113] using h i j k x y z hx hy hz

private theorem eq_vec4_even13 {x : Fin 4 → ℝ} (hx : x ∈ grading13 0) :
    x = vec4 (x 0) 0 0 0 := by
  rw [mem_grading13_zero_iff] at hx
  funext k
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp [vec4_zero, vec4_one, vec4_two, vec4_three, hx]

private theorem eq_vec4_odd13 {x : Fin 4 → ℝ} (hx : x ∈ grading13 1) :
    x = vec4 0 (x 1) (x 2) (x 3) := by
  rw [mem_grading13_one_iff] at hx
  funext k
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp [vec4_zero, vec4_one, vec4_two, vec4_three, hx]

private theorem isClosed13_of_four (L : LieSuperalgebra ℝ grading13)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (h000 : ∀ a b c : ℝ,
      ω (vec4 a 0 0 0) (L.bracket (vec4 b 0 0 0) (vec4 c 0 0 0)) +
      ω (vec4 c 0 0 0) (L.bracket (vec4 a 0 0 0) (vec4 b 0 0 0)) +
      ω (vec4 b 0 0 0) (L.bracket (vec4 c 0 0 0) (vec4 a 0 0 0)) = 0)
    (h001 : ∀ a b c1 c2 c3 : ℝ,
      ω (vec4 a 0 0 0) (L.bracket (vec4 b 0 0 0) (vec4 0 c1 c2 c3)) +
      ω (vec4 0 c1 c2 c3) (L.bracket (vec4 a 0 0 0) (vec4 b 0 0 0)) +
      ω (vec4 b 0 0 0) (L.bracket (vec4 0 c1 c2 c3) (vec4 a 0 0 0)) = 0)
    (h011 : ∀ a b1 b2 b3 c1 c2 c3 : ℝ,
      ω (vec4 a 0 0 0) (L.bracket (vec4 0 b1 b2 b3) (vec4 0 c1 c2 c3)) -
      ω (vec4 0 c1 c2 c3) (L.bracket (vec4 a 0 0 0) (vec4 0 b1 b2 b3)) +
      ω (vec4 0 b1 b2 b3) (L.bracket (vec4 0 c1 c2 c3) (vec4 a 0 0 0)) = 0)
    (h111 : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ,
      ω (vec4 0 a1 a2 a3) (L.bracket (vec4 0 b1 b2 b3) (vec4 0 c1 c2 c3)) +
      ω (vec4 0 c1 c2 c3) (L.bracket (vec4 0 a1 a2 a3) (vec4 0 b1 b2 b3)) +
      ω (vec4 0 b1 b2 b3) (L.bracket (vec4 0 c1 c2 c3) (vec4 0 a1 a2 a3)) = 0) :
    let _ := L; LieSuperalgebra.IsClosedSuperForm grading13 ω := by
  refine isClosedSuperForm_of_coord par13 L ω fun i j k x y z hx hy hz ↦ ?_
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [eq_vec4_even13 hx, eq_vec4_even13 hy, eq_vec4_even13 hz]
    simp only [coe_koszulSign]; norm_num; exact h000 ..
  · rw [eq_vec4_even13 hx, eq_vec4_even13 hy, eq_vec4_odd13 hz]
    simp only [coe_koszulSign]; norm_num; exact h001 ..
  · rw [eq_vec4_even13 hx, eq_vec4_odd13 hy, eq_vec4_even13 hz]
    simp only [coe_koszulSign]; norm_num
    have := h001 (z 0) (x 0) (y 1) (y 2) (y 3); linarith
  · rw [eq_vec4_even13 hx, eq_vec4_odd13 hy, eq_vec4_odd13 hz]
    simp only [coe_koszulSign]; norm_num
    have := h011 (x 0) (y 1) (y 2) (y 3) (z 1) (z 2) (z 3); linarith
  · rw [eq_vec4_odd13 hx, eq_vec4_even13 hy, eq_vec4_even13 hz]
    simp only [coe_koszulSign]; norm_num
    have := h001 (y 0) (z 0) (x 1) (x 2) (x 3); linarith
  · rw [eq_vec4_odd13 hx, eq_vec4_even13 hy, eq_vec4_odd13 hz]
    simp only [coe_koszulSign]; norm_num
    have := h011 (y 0) (z 1) (z 2) (z 3) (x 1) (x 2) (x 3); linarith
  · rw [eq_vec4_odd13 hx, eq_vec4_odd13 hy, eq_vec4_even13 hz]
    simp only [coe_koszulSign]; norm_num
    have := h011 (z 0) (x 1) (x 2) (x 3) (y 1) (y 2) (y 3); linarith
  · rw [eq_vec4_odd13 hx, eq_vec4_odd13 hy, eq_vec4_odd13 hz]
    simp only [coe_koszulSign]; norm_num
    have := h111 (x 1) (x 2) (x 3) (y 1) (y 2) (y 3) (z 1) (z 2) (z 3); linarith

private theorem mk_quasiFrobenius (p : Fin 4 → ZMod 2)
    (L : LieSuperalgebra ℝ (coordGrading p)) (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hskew : LieSuperalgebra.IsSuperSkewBilinForm (coordGrading p) ω)
    (hnd : ω.Nondegenerate)
    (hcl : let _ := L; LieSuperalgebra.IsClosedSuperForm (coordGrading p) ω) :
    let _ := L; LieSuperalgebra.IsQuasiFrobenius (coordGrading p) ω := by
  let _ := L
  rw [LieSuperalgebra.isQuasiFrobenius_iff]
  exact ⟨hskew, hnd, hcl⟩

private theorem vec4_eq_lincomb3113 (a b c d : ℝ) :
    vec4 a b c d = a • e1 + b • e2 + c • e3 + d • e4 := by
  simpa only [vec4_zero, vec4_one, vec4_two, vec4_three] using vec4_eq_sum_e (vec4 a b c d)

private theorem stdBasis4_ne_zero3113 (i : Fin 4) : stdBasis4 i ≠ 0 := fun h ↦ by
  have hi := congrFun h i
  simp at hi

private theorem not_nondegenerate_of_radical3113 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (v : Fin 4 → ℝ) (hv : v ≠ 0)
    (h0 : ω v e1 = 0) (h1 : ω v e2 = 0) (h2 : ω v e3 = 0) (h3 : ω v e4 = 0) :
    ¬ ω.Nondegenerate := fun hnd ↦ hv <| hnd.1 v fun y ↦ by
  rw [vec4_eq_sum_e y]
  simp only [map_add, map_smul, smul_eq_mul, h0, h1, h2, h3, mul_zero, add_zero]

private theorem not_nondegenerate_of_row_zero3113 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (a : Fin 4)
    (h0 : ω (stdBasis4 a) e1 = 0) (h1 : ω (stdBasis4 a) e2 = 0)
    (h2 : ω (stdBasis4 a) e3 = 0) (h3 : ω (stdBasis4 a) e4 = 0) :
    ¬ ω.Nondegenerate :=
  not_nondegenerate_of_radical3113 (stdBasis4 a) (stdBasis4_ne_zero3113 a) h0 h1 h2 h3

private theorem not_nondegenerate_of_dep_col0 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    {a b : Fin 4} (hab : a ≠ b)
    (ha1 : ω (stdBasis4 a) e2 = 0) (ha2 : ω (stdBasis4 a) e3 = 0) (ha3 : ω (stdBasis4 a) e4 = 0)
    (hb1 : ω (stdBasis4 b) e2 = 0) (hb2 : ω (stdBasis4 b) e3 = 0) (hb3 : ω (stdBasis4 b) e4 = 0) :
    ¬ ω.Nondegenerate := by
  by_cases ha0 : ω (stdBasis4 a) e1 = 0
  · exact not_nondegenerate_of_row_zero3113 a ha0 ha1 ha2 ha3
  · let v : Fin 4 → ℝ := ω (stdBasis4 b) e1 • stdBasis4 a - ω (stdBasis4 a) e1 • stdBasis4 b
    have hv : v ≠ 0 := fun h ↦ by
      have hvb := congrFun h b
      simp [v, stdBasis4_apply, hab.symm] at hvb
      exact ha0 (by linarith)
    refine not_nondegenerate_of_radical3113 v hv ?_ ?_ ?_ ?_
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ha1, hb1]; ring
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ha2, hb2]; ring
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ha3, hb3]; ring

private theorem not_nondegenerate_of_dep_col2 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    {a b : Fin 4} (hab : a ≠ b)
    (ha0 : ω (stdBasis4 a) e1 = 0) (ha1 : ω (stdBasis4 a) e2 = 0) (ha3 : ω (stdBasis4 a) e4 = 0)
    (hb0 : ω (stdBasis4 b) e1 = 0) (hb1 : ω (stdBasis4 b) e2 = 0) (hb3 : ω (stdBasis4 b) e4 = 0) :
    ¬ ω.Nondegenerate := by
  by_cases ha2 : ω (stdBasis4 a) e3 = 0
  · exact not_nondegenerate_of_row_zero3113 a ha0 ha1 ha2 ha3
  · let v : Fin 4 → ℝ := ω (stdBasis4 b) e3 • stdBasis4 a - ω (stdBasis4 a) e3 • stdBasis4 b
    have hv : v ≠ 0 := fun h ↦ by
      have hvb := congrFun h b
      simp [v, stdBasis4_apply, hab.symm] at hvb
      exact ha2 (by linarith)
    refine not_nondegenerate_of_radical3113 v hv ?_ ?_ ?_ ?_
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ha0, hb0]; ring
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ha1, hb1]; ring
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    · simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ha3, hb3]; ring

private theorem skew_basis (p : Fin 4 → ZMod 2) {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hskew : LieSuperalgebra.IsSuperSkewBilinForm (coordGrading p) ω) (a b : Fin 4) :
    ω (stdBasis4 a) (stdBasis4 b) =
      -(((koszulSign (p a) (p b) : ℤ) : ℝ) * ω (stdBasis4 b) (stdBasis4 a)) := by
  have h := hskew.swap (stdBasis4_mem_coordGrading p a) (stdBasis4_mem_coordGrading p b)
  rwa [koszulSign_zsmul_real3113] at h

private theorem closed_basis (p : Fin 4 → ZMod 2) {L : LieSuperalgebra ℝ (coordGrading p)}
    {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hcl : let _ := L; LieSuperalgebra.IsClosedSuperForm (coordGrading p) ω) (a b c : Fin 4) :
    ((koszulSign (p a) (p c) : ℤ) : ℝ) *
        ω (stdBasis4 a) (L.bracket (stdBasis4 b) (stdBasis4 c)) +
      ((koszulSign (p c) (p b) : ℤ) : ℝ) *
        ω (stdBasis4 c) (L.bracket (stdBasis4 a) (stdBasis4 b)) +
      ((koszulSign (p b) (p a) : ℤ) : ℝ) *
        ω (stdBasis4 b) (L.bracket (stdBasis4 c) (stdBasis4 a)) = 0 := by
  let _ := L
  rw [LieSuperalgebra.isClosedSuperForm_iff] at hcl
  have h := hcl _ _ _ _ _ _ (stdBasis4_mem_coordGrading p a)
    (stdBasis4_mem_coordGrading p b) (stdBasis4_mem_coordGrading p c)
  simpa only [koszulSign_zsmul_real3113] using h

private theorem odd_symm13 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hskew : LieSuperalgebra.IsSuperSkewBilinForm grading13 ω) :
    ω e3 e2 = ω e2 e3 ∧ ω e4 e2 = ω e2 e4 ∧ ω e4 e3 = ω e3 e4 := by
  have hs21 := skew_basis par13 hskew 2 1
  have hs31 := skew_basis par13 hskew 3 1
  have hs32 := skew_basis par13 hskew 3 2
  simp only [stdBasis4_one, stdBasis4_two, stdBasis4_three, par13_one, par13_two, par13_three,
    coe_koszulSign] at hs21 hs31 hs32
  norm_num at hs21 hs31 hs32
  exact ⟨hs21, hs31, hs32⟩

private theorem closed_odd5_13 {L : LieSuperalgebra ℝ grading13}
    {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hcl : let _ := L; LieSuperalgebra.IsClosedSuperForm grading13 ω) :
    (ω e1 (L.bracket e2 e2) - ω e2 (L.bracket e1 e2) + ω e2 (L.bracket e2 e1) = 0) ∧
    (ω e1 (L.bracket e2 e3) - ω e3 (L.bracket e1 e2) + ω e2 (L.bracket e3 e1) = 0) ∧
    (ω e1 (L.bracket e2 e4) - ω e4 (L.bracket e1 e2) + ω e2 (L.bracket e4 e1) = 0) ∧
    (ω e1 (L.bracket e3 e3) - ω e3 (L.bracket e1 e3) + ω e3 (L.bracket e3 e1) = 0) ∧
    (ω e1 (L.bracket e3 e4) - ω e4 (L.bracket e1 e3) + ω e3 (L.bracket e4 e1) = 0) := by
  have h1 := closed_basis par13 hcl 0 1 1
  have h2 := closed_basis par13 hcl 0 1 2
  have h3 := closed_basis par13 hcl 0 1 3
  have h4 := closed_basis par13 hcl 0 2 2
  have h5 := closed_basis par13 hcl 0 2 3
  simp only [stdBasis4_zero, stdBasis4_one, stdBasis4_two, stdBasis4_three, par13_zero, par13_one,
    par13_two, par13_three, coe_koszulSign] at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem skew_lower31 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hskew : LieSuperalgebra.IsSuperSkewBilinForm grading31 ω) :
    ω e2 e2 = 0 ∧ ω e3 e2 = -ω e2 e3 ∧ ω e3 e3 = 0 ∧
      ω e4 e2 = -ω e2 e4 ∧ ω e4 e3 = -ω e3 e4 := by
  have hs11 := skew_basis par31 hskew 1 1
  have hs21 := skew_basis par31 hskew 2 1
  have hs22 := skew_basis par31 hskew 2 2
  have hs31 := skew_basis par31 hskew 3 1
  have hs32 := skew_basis par31 hskew 3 2
  simp only [stdBasis4_one, stdBasis4_two, stdBasis4_three, par31_one, par31_two, par31_three,
    coe_koszulSign] at hs11 hs21 hs22 hs31 hs32
  norm_num at hs11 hs21 hs22 hs31 hs32
  exact ⟨by linarith, hs21, by linarith, hs31, hs32⟩

private theorem not_nondegenerate_of_dep12_col0 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (h11 : ω e2 e2 = 0) (h12 : ω e2 e3 = 0) (h13 : ω e2 e4 = 0)
    (h21 : ω e3 e2 = 0) (h22 : ω e3 e3 = 0) (h23 : ω e3 e4 = 0) :
    ¬ ω.Nondegenerate :=
  not_nondegenerate_of_dep_col0 (a := 1) (b := 2) (by decide)
    (by simpa only [stdBasis4_one] using h11) (by simpa only [stdBasis4_one] using h12)
    (by simpa only [stdBasis4_one] using h13) (by simpa only [stdBasis4_two] using h21)
    (by simpa only [stdBasis4_two] using h22) (by simpa only [stdBasis4_two] using h23)

private theorem not_nondegenerate_of_row0_zero3113 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (h0 : ω e1 e1 = 0) (h1 : ω e1 e2 = 0) (h2 : ω e1 e3 = 0) (h3 : ω e1 e4 = 0) :
    ¬ ω.Nondegenerate :=
  not_nondegenerate_of_row_zero3113 (a := 0)
    (by simpa only [stdBasis4_zero] using h0) (by simpa only [stdBasis4_zero] using h1)
    (by simpa only [stdBasis4_zero] using h2) (by simpa only [stdBasis4_zero] using h3)

/-! ### Table 3: Trivial Lie superalgebras of superdimension `3|1` -/

/-- Non-homogeneous symplectic form `λ e₁* ∧ e₃* + μ e₂* ∧ e₄* + ν e₁* ∧ e₂* + γ e₂* ∧ e₃*` for
`D^1` (Table 3). -/
def omegaD1 (lam μ ν γ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  lam • w31 0 2 + μ • w31 1 3 + ν • w31 0 1 + γ • w31 1 2

/-- Evaluation of `omegaD1 lam μ ν γ`. -/
@[simp] theorem omegaD1_apply (lam μ ν γ : ℝ) (x y : Fin 4 → ℝ) :
    omegaD1 lam μ ν γ x y =
      lam * (x 0 * y 2 - x 2 * y 0) + μ * (x 1 * y 3 - x 3 * y 1) +
        ν * (x 0 * y 1 - x 1 * y 0) + γ * (x 1 * y 2 - x 2 * y 1) := by
  simp only [omegaD1, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, w31_apply,
    par31_zero, par31_one, par31_two, par31_three, coe_koszulSign]
  norm_num

/-- `D^1` admits the non-homogeneous quasi-Frobenius form `omegaD1 lam μ ν γ` whenever
`lam * μ ≠ 0` (Table 3). -/
theorem isQuasiFrobenius_D1 {lam μ ν γ : ℝ} (h : lam * μ ≠ 0) :
    let _ := lsaD1; LieSuperalgebra.IsQuasiFrobenius grading31 (omegaD1 lam μ ν γ) := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul h
  have hμ : μ ≠ 0 := right_ne_zero_of_mul h
  refine mk_quasiFrobenius par31 lsaD1 (omegaD1 lam μ ν γ)
    ((((w31_skew 0 2).smul _).add ((w31_skew 1 3).smul _)).add
      ((w31_skew 0 1).smul _) |>.add ((w31_skew 1 2).smul _)) ?_ ?_
  · refine nondegenerate_of_basis3113 (omegaD1 lam μ ν γ)
      (fun x h1 h2 h3 h4 ↦ ?_) (fun y h1 h2 h3 h4 ↦ ?_)
    · simp only [omegaD1_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind
    · simp only [omegaD1_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind
  · refine isClosedSuperForm_of_coord par31 lsaD1 (omegaD1 lam μ ν γ)
      fun i j k x y z hx hy hz ↦ ?_
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;>
      simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy hz <;>
      simp only [omegaD1_apply, lsaD1_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        coe_koszulSign] <;> grind

/-- Non-homogeneous symplectic form `λ e₁* ∧ e₃* + μ e₂* ∧ e₃* + ν e₂* ∧ e₄* + γ e₃* ∧ e₄*` for
`D^2_1` (Table 3, repaired parameter `q = 1`). -/
def omegaD2One (lam μ ν γ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  lam • w31 0 2 + μ • w31 1 2 + ν • w31 1 3 + γ • w31 2 3

/-- Evaluation of `omegaD2One lam μ ν γ`. -/
@[simp] theorem omegaD2One_apply (lam μ ν γ : ℝ) (x y : Fin 4 → ℝ) :
    omegaD2One lam μ ν γ x y =
      lam * (x 0 * y 2 - x 2 * y 0) + μ * (x 1 * y 2 - x 2 * y 1) +
        ν * (x 1 * y 3 - x 3 * y 1) + γ * (x 2 * y 3 - x 3 * y 2) := by
  simp only [omegaD2One, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, w31_apply,
    par31_zero, par31_one, par31_two, par31_three, coe_koszulSign]
  norm_num

/-- `D^2_1` admits the non-homogeneous quasi-Frobenius form `omegaD2One lam μ ν γ` whenever
`lam * ν ≠ 0` (Table 3, repaired parameter `q = 1`). -/
theorem isQuasiFrobenius_D2_one {lam μ ν γ : ℝ} (h : lam * ν ≠ 0) :
    let _ := lsaD2 1; LieSuperalgebra.IsQuasiFrobenius grading31 (omegaD2One lam μ ν γ) := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul h
  have hν : ν ≠ 0 := right_ne_zero_of_mul h
  refine mk_quasiFrobenius par31 (lsaD2 1) (omegaD2One lam μ ν γ)
    (((((w31_skew 0 2).smul _).add ((w31_skew 1 2).smul _)).add
      ((w31_skew 1 3).smul _)).add ((w31_skew 2 3).smul _)) ?_ ?_
  · refine nondegenerate_of_basis3113 (omegaD2One lam μ ν γ)
      (fun x h1 h2 h3 h4 ↦ ?_) (fun y h1 h2 h3 h4 ↦ ?_)
    · simp only [omegaD2One_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind
    · simp only [omegaD2One_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind
  · refine isClosedSuperForm_of_coord par31 (lsaD2 1) (omegaD2One lam μ ν γ)
      fun i j k x y z hx hy hz ↦ ?_
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;>
      simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy hz <;>
      simp only [omegaD2One_apply, lsaD2_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        coe_koszulSign] <;> grind

/-- `D^2_q` admits no quasi-Frobenius form whenever `q ≠ 1` (Table 3, including `q = -1`). -/
theorem not_isQuasiFrobenius_D2 {q : ℝ} (hq : q ≠ 1) :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD2 q; LieSuperalgebra.IsQuasiFrobenius grading31 ω) := by
  let _ := lsaD2 q
  intro ω hω
  have hs00 := skew_basis par31 hω.isSuperSkew 0 0
  have hs10 := skew_basis par31 hω.isSuperSkew 1 0
  have hs11 := skew_basis par31 hω.isSuperSkew 1 1
  have hs30 := skew_basis par31 hω.isSuperSkew 3 0
  have hs31 := skew_basis par31 hω.isSuperSkew 3 1
  have hc012 := closed_basis par31 hω.isClosed 0 1 2
  have hc023 := closed_basis par31 hω.isClosed 0 2 3
  have hc123 := closed_basis par31 hω.isClosed 1 2 3
  simp only [lsaD2_bracket_apply, stdBasis4_zero, stdBasis4_one, stdBasis4_two, stdBasis4_three,
    par31_zero, par31_one, par31_two, par31_three, coe_koszulSign, e1_apply, e2_apply, e3_apply,
    e4_apply, vec4_eq_lincomb3113, map_add, map_smul, smul_eq_mul]
    at hs00 hs10 hs11 hs30 hs31 hc012 hc023 hc123
  norm_num at hs00 hs10 hs11 hs30 hs31 hc012 hc023 hc123
  exact not_nondegenerate_of_dep_col2 (a := 0) (b := 1) (by decide)
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e1 = 0))
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e2 = 0))
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e4 = 0))
    (by simpa only [stdBasis4_one] using (by grind : ω e2 e1 = 0))
    (by simpa only [stdBasis4_one] using (by grind : ω e2 e2 = 0))
    (by simpa only [stdBasis4_one] using (by grind : ω e2 e4 = 0)) hω.nondegenerate

/-- `D^3_{p, q}` admits no quasi-Frobenius form whenever `p ≠ 0` (Table 3). -/
theorem not_isQuasiFrobenius_D3 {p q : ℝ} (hp : p ≠ 0) :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD3 p q; LieSuperalgebra.IsQuasiFrobenius grading31 ω) := by
  let _ := lsaD3 p q
  intro ω hω
  have hs00 := skew_basis par31 hω.isSuperSkew 0 0
  have hs10 := skew_basis par31 hω.isSuperSkew 1 0
  have hs11 := skew_basis par31 hω.isSuperSkew 1 1
  have hs30 := skew_basis par31 hω.isSuperSkew 3 0
  have hs31 := skew_basis par31 hω.isSuperSkew 3 1
  have hc012 := closed_basis par31 hω.isClosed 0 1 2
  have hc023 := closed_basis par31 hω.isClosed 0 2 3
  have hc123 := closed_basis par31 hω.isClosed 1 2 3
  simp only [lsaD3_bracket_apply, stdBasis4_zero, stdBasis4_one, stdBasis4_two, stdBasis4_three,
    par31_zero, par31_one, par31_two, par31_three, coe_koszulSign, e1_apply, e2_apply, e3_apply,
    e4_apply, vec4_eq_lincomb3113, map_add, map_smul, smul_eq_mul]
    at hs00 hs10 hs11 hs30 hs31 hc012 hc023 hc123
  norm_num at hs00 hs10 hs11 hs30 hs31 hc012 hc023 hc123
  have hpos : (q - p) ^ 2 + 1 ≠ 0 := ne_of_gt (by nlinarith)
  exact not_nondegenerate_of_dep_col2 (a := 0) (b := 1) (by decide)
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e1 = 0))
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e2 = 0))
    (by simpa only [stdBasis4_zero] using (by grind : ω e1 e4 = 0))
    (by simpa only [stdBasis4_one] using (by grind : ω e2 e1 = 0))
    (by simpa only [stdBasis4_one] using (by grind : ω e2 e2 = 0))
    (by simpa only [stdBasis4_one] using (by grind : ω e2 e4 = 0)) hω.nondegenerate

/-! ### Table 4: Trivial Lie superalgebras of superdimension `1|3` -/

/-- Non-homogeneous symplectic form
`λ e₁* ∧ e₂* + μ e₁* ∧ e₃* + ν e₁* ∧ e₄* + γ e₂* ∧ e₃* + δ e₂* ∧ e₄*` for `D^{11}_{-1, -1}`
(Table 4). -/
def omegaD11Neg1Neg1 (lam μ ν γ δ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  lam • w13 0 1 + μ • w13 0 2 + ν • w13 0 3 + γ • w13 1 2 + δ • w13 1 3

/-- Evaluation of `omegaD11Neg1Neg1 lam μ ν γ δ`. -/
@[simp] theorem omegaD11Neg1Neg1_apply (lam μ ν γ δ : ℝ) (x y : Fin 4 → ℝ) :
    omegaD11Neg1Neg1 lam μ ν γ δ x y =
      lam * (x 0 * y 1 - x 1 * y 0) + μ * (x 0 * y 2 - x 2 * y 0) +
        ν * (x 0 * y 3 - x 3 * y 0) - γ * (x 1 * y 2 + x 2 * y 1) -
        δ * (x 1 * y 3 + x 3 * y 1) := by
  simp only [omegaD11Neg1Neg1, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, w13_apply,
    par13_zero, par13_one, par13_two, par13_three, coe_koszulSign]
  norm_num; ring

/-- `D^{11}_{-1, -1}` admits the non-homogeneous quasi-Frobenius form
`omegaD11Neg1Neg1 lam μ ν γ δ` whenever `ν * γ - μ * δ ≠ 0` (Table 4). -/
theorem isQuasiFrobenius_D11_neg1_neg1 {lam μ ν γ δ : ℝ} (h : ν * γ - μ * δ ≠ 0) :
    let _ := lsaD11 (-1) (-1)
    LieSuperalgebra.IsQuasiFrobenius grading13 (omegaD11Neg1Neg1 lam μ ν γ δ) := by
  refine mk_quasiFrobenius par13 (lsaD11 (-1) (-1)) (omegaD11Neg1Neg1 lam μ ν γ δ)
    ((((((w13_skew 0 1).smul _).add ((w13_skew 0 2).smul _)).add
      ((w13_skew 0 3).smul _)).add ((w13_skew 1 2).smul _)).add ((w13_skew 1 3).smul _)) ?_ ?_
  · refine nondegenerate_of_basis3113 (omegaD11Neg1Neg1 lam μ ν γ δ)
      (fun x h1 h2 h3 h4 ↦ ?_) (fun y h1 h2 h3 h4 ↦ ?_)
    · simp only [omegaD11Neg1Neg1_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      norm_num at h1 h2 h3 h4
      have hx0 : x 0 = 0 := by grind
      have hx1 : x 1 = 0 := by grind
      have hx2 : x 2 = 0 := by grind
      have hx3 : x 3 = 0 := by grind
      exact ⟨hx0, hx1, hx2, hx3⟩
    · simp only [omegaD11Neg1Neg1_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      norm_num at h1 h2 h3 h4
      have hy0 : y 0 = 0 := by grind
      have hy1 : y 1 = 0 := by grind
      have hy2 : y 2 = 0 := by grind
      have hy3 : y 3 = 0 := by grind
      exact ⟨hy0, hy1, hy2, hy3⟩
  · refine isClosedSuperForm_of_coord par13 (lsaD11 (-1) (-1)) (omegaD11Neg1Neg1 lam μ ν γ δ)
      fun i j k x y z hx hy hz ↦ ?_
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;>
      simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy hz <;>
      simp only [omegaD11Neg1Neg1_apply, lsaD11_bracket_apply, vec4_zero, vec4_one, vec4_two,
        vec4_three, coe_koszulSign] <;> grind

/-- Non-homogeneous symplectic form `λ e₁* ∧ e₂* + μ e₁* ∧ e₃* + ν e₁* ∧ e₄* + γ e₃* ∧ e₄*` for
`D^{11}_{p, -p}` (Table 4). -/
def omegaD11Opposite (lam μ ν γ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  lam • w13 0 1 + μ • w13 0 2 + ν • w13 0 3 + γ • w13 2 3

/-- Evaluation of `omegaD11Opposite lam μ ν γ`. -/
@[simp] theorem omegaD11Opposite_apply (lam μ ν γ : ℝ) (x y : Fin 4 → ℝ) :
    omegaD11Opposite lam μ ν γ x y =
      lam * (x 0 * y 1 - x 1 * y 0) + μ * (x 0 * y 2 - x 2 * y 0) +
        ν * (x 0 * y 3 - x 3 * y 0) - γ * (x 2 * y 3 + x 3 * y 2) := by
  simp only [omegaD11Opposite, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, w13_apply,
    par13_zero, par13_one, par13_two, par13_three, coe_koszulSign]
  norm_num; ring

/-- `D^{11}_{p, -p}` admits the non-homogeneous quasi-Frobenius form
`omegaD11Opposite lam μ ν γ` for all `p` whenever `lam * γ ≠ 0` (Table 4). -/
theorem isQuasiFrobenius_D11_opposite (p : ℝ) {lam μ ν γ : ℝ} (h : lam * γ ≠ 0) :
    let _ := lsaD11 p (-p)
    LieSuperalgebra.IsQuasiFrobenius grading13 (omegaD11Opposite lam μ ν γ) := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul h
  have hγ : γ ≠ 0 := right_ne_zero_of_mul h
  refine mk_quasiFrobenius par13 (lsaD11 p (-p)) (omegaD11Opposite lam μ ν γ)
    (((((w13_skew 0 1).smul _).add ((w13_skew 0 2).smul _)).add
      ((w13_skew 0 3).smul _)).add ((w13_skew 2 3).smul _)) ?_ ?_
  · refine nondegenerate_of_basis3113 (omegaD11Opposite lam μ ν γ)
      (fun x h1 h2 h3 h4 ↦ ?_) (fun y h1 h2 h3 h4 ↦ ?_)
    · simp only [omegaD11Opposite_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      grind
    · simp only [omegaD11Opposite_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      grind
  · refine isClosed13_of_four (lsaD11 p (-p)) (omegaD11Opposite lam μ ν γ)
      (fun _ _ _ ↦ by
        simp only [omegaD11Opposite_apply, lsaD11_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ ↦ by
        simp only [omegaD11Opposite_apply, lsaD11_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ _ ↦ by
        simp only [omegaD11Opposite_apply, lsaD11_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [omegaD11Opposite_apply, lsaD11_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- Non-homogeneous symplectic form `λ e₁* ∧ e₂* + μ e₁* ∧ e₃* + ν e₁* ∧ e₄* + γ e₂* ∧ e₄*` for
`D^{11}_{p, -1}` (Table 4). -/
def omegaD11Neg1Right (lam μ ν γ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  lam • w13 0 1 + μ • w13 0 2 + ν • w13 0 3 + γ • w13 1 3

/-- Evaluation of `omegaD11Neg1Right lam μ ν γ`. -/
@[simp] theorem omegaD11Neg1Right_apply (lam μ ν γ : ℝ) (x y : Fin 4 → ℝ) :
    omegaD11Neg1Right lam μ ν γ x y =
      lam * (x 0 * y 1 - x 1 * y 0) + μ * (x 0 * y 2 - x 2 * y 0) +
        ν * (x 0 * y 3 - x 3 * y 0) - γ * (x 1 * y 3 + x 3 * y 1) := by
  simp only [omegaD11Neg1Right, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, w13_apply,
    par13_zero, par13_one, par13_two, par13_three, coe_koszulSign]
  norm_num; ring

/-- `D^{11}_{p, -1}` admits the non-homogeneous quasi-Frobenius form
`omegaD11Neg1Right lam μ ν γ` for all `p` whenever `μ * γ ≠ 0` (Table 4). -/
theorem isQuasiFrobenius_D11_neg1_right (p : ℝ) {lam μ ν γ : ℝ} (h : μ * γ ≠ 0) :
    let _ := lsaD11 p (-1)
    LieSuperalgebra.IsQuasiFrobenius grading13 (omegaD11Neg1Right lam μ ν γ) := by
  have hμ : μ ≠ 0 := left_ne_zero_of_mul h
  have hγ : γ ≠ 0 := right_ne_zero_of_mul h
  refine mk_quasiFrobenius par13 (lsaD11 p (-1)) (omegaD11Neg1Right lam μ ν γ)
    (((((w13_skew 0 1).smul _).add ((w13_skew 0 2).smul _)).add
      ((w13_skew 0 3).smul _)).add ((w13_skew 1 3).smul _)) ?_ ?_
  · refine nondegenerate_of_basis3113 (omegaD11Neg1Right lam μ ν γ)
      (fun x h1 h2 h3 h4 ↦ ?_) (fun y h1 h2 h3 h4 ↦ ?_)
    · simp only [omegaD11Neg1Right_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      grind
    · simp only [omegaD11Neg1Right_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      grind
  · refine isClosed13_of_four (lsaD11 p (-1)) (omegaD11Neg1Right lam μ ν γ)
      (fun _ _ _ ↦ by
        simp only [omegaD11Neg1Right_apply, lsaD11_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ ↦ by
        simp only [omegaD11Neg1Right_apply, lsaD11_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ _ ↦ by
        simp only [omegaD11Neg1Right_apply, lsaD11_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [omegaD11Neg1Right_apply, lsaD11_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- `D^{11}_{p, q}` admits no quasi-Frobenius form when `p ≠ 0`, `p ≠ -1`, `q ≠ -1`, and
`p + q ≠ 0` (Table 4). -/
theorem not_isQuasiFrobenius_D11 {p q : ℝ} (hp : p ≠ 0) (hp1 : p ≠ -1) (hq1 : q ≠ -1)
    (hpq : p + q ≠ 0) :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD11 p q; LieSuperalgebra.IsQuasiFrobenius grading13 ω) := by
  let _ := lsaD11 p q
  intro ω hω
  obtain ⟨hs21, hs31, hs32⟩ := odd_symm13 hω.isSuperSkew
  obtain ⟨hc011, hc012, hc013, hc022, hc023⟩ := closed_odd5_13 hω.isClosed
  simp only [lsaD11_bracket_apply, e1_apply, e2_apply, e3_apply, e4_apply, vec4_eq_lincomb3113,
    map_add, map_smul, smul_eq_mul] at hc011 hc012 hc013 hc022 hc023
  norm_num at hc011 hc012 hc013 hc022 hc023
  exact not_nondegenerate_of_dep12_col0 (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) hω.nondegenerate

/-- `D^{12}` admits no quasi-Frobenius form (Table 4). -/
theorem not_isQuasiFrobenius_D12 :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD12; LieSuperalgebra.IsQuasiFrobenius grading13 ω) := by
  let _ := lsaD12
  intro ω hω
  obtain ⟨hs21, hs31, hs32⟩ := odd_symm13 hω.isSuperSkew
  have hc011 := closed_basis par13 hω.isClosed 0 1 1
  have hc012 := closed_basis par13 hω.isClosed 0 1 2
  have hc013 := closed_basis par13 hω.isClosed 0 1 3
  have hc023 := closed_basis par13 hω.isClosed 0 2 3
  have hc033 := closed_basis par13 hω.isClosed 0 3 3
  simp only [lsaD12_bracket_apply, stdBasis4_zero, stdBasis4_one, stdBasis4_two, stdBasis4_three,
    par13_zero, par13_one, par13_two, par13_three, coe_koszulSign, e1_apply, e2_apply, e3_apply,
    e4_apply, vec4_eq_lincomb3113, map_add, map_smul, smul_eq_mul]
    at hc011 hc012 hc013 hc023 hc033
  norm_num at hc011 hc012 hc013 hc023 hc033
  exact not_nondegenerate_of_dep12_col0 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hω.nondegenerate

/-- Non-homogeneous symplectic form `λ e₁* ∧ e₂* + μ e₁* ∧ e₃* + γ e₁* ∧ e₄* + ν e₂* ∧ e₄*` for
`D^{13}_{-1}` (Table 4). -/
def omegaD13Neg1 (lam μ γ ν : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  lam • w13 0 1 + μ • w13 0 2 + γ • w13 0 3 + ν • w13 1 3

/-- Evaluation of `omegaD13Neg1 lam μ γ ν`. -/
@[simp] theorem omegaD13Neg1_apply (lam μ γ ν : ℝ) (x y : Fin 4 → ℝ) :
    omegaD13Neg1 lam μ γ ν x y =
      lam * (x 0 * y 1 - x 1 * y 0) + μ * (x 0 * y 2 - x 2 * y 0) +
        γ * (x 0 * y 3 - x 3 * y 0) - ν * (x 1 * y 3 + x 3 * y 1) :=
  omegaD11Neg1Right_apply lam μ γ ν x y

/-- `D^{13}_{-1}` admits the non-homogeneous quasi-Frobenius form `omegaD13Neg1 lam μ γ ν`
whenever `μ * ν ≠ 0` (Table 4). -/
theorem isQuasiFrobenius_D13_neg1 {lam μ γ ν : ℝ} (h : μ * ν ≠ 0) :
    let _ := lsaD13 (-1)
    LieSuperalgebra.IsQuasiFrobenius grading13 (omegaD13Neg1 lam μ γ ν) := by
  have hμ : μ ≠ 0 := left_ne_zero_of_mul h
  have hν : ν ≠ 0 := right_ne_zero_of_mul h
  refine mk_quasiFrobenius par13 (lsaD13 (-1)) (omegaD13Neg1 lam μ γ ν)
    (((((w13_skew 0 1).smul _).add ((w13_skew 0 2).smul _)).add
      ((w13_skew 0 3).smul _)).add ((w13_skew 1 3).smul _)) ?_ ?_
  · refine nondegenerate_of_basis3113 (omegaD13Neg1 lam μ γ ν)
      (fun x h1 h2 h3 h4 ↦ ?_) (fun y h1 h2 h3 h4 ↦ ?_)
    · simp only [omegaD13Neg1_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind
    · simp only [omegaD13Neg1_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind
  · refine isClosed13_of_four (lsaD13 (-1)) (omegaD13Neg1 lam μ γ ν)
      (fun _ _ _ ↦ by
        simp only [omegaD13Neg1_apply, lsaD13_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ ↦ by
        simp only [omegaD13Neg1_apply, lsaD13_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ _ ↦ by
        simp only [omegaD13Neg1_apply, lsaD13_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [omegaD13Neg1_apply, lsaD13_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- `D^{13}_p` admits no quasi-Frobenius form when `p ≠ 0` and `p ≠ -1` (Table 4). -/
theorem not_isQuasiFrobenius_D13 {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ -1) :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD13 p; LieSuperalgebra.IsQuasiFrobenius grading13 ω) := by
  let _ := lsaD13 p
  intro ω hω
  obtain ⟨hs21, hs31, hs32⟩ := odd_symm13 hω.isSuperSkew
  obtain ⟨hc011, hc012, hc013, hc022, hc023⟩ := closed_odd5_13 hω.isClosed
  simp only [lsaD13_bracket_apply, e1_apply, e2_apply, e3_apply, e4_apply, vec4_eq_lincomb3113,
    map_add, map_smul, smul_eq_mul] at hc011 hc012 hc013 hc022 hc023
  norm_num at hc011 hc012 hc013 hc022 hc023
  exact not_nondegenerate_of_dep12_col0 (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) hω.nondegenerate

/-- Non-homogeneous symplectic form `e₁* ∧ e₂* + e₃* ∧ e₃* + e₄* ∧ e₄*` for `D^{14}_{p, 0}`
(Table 4, repaired `q = 0` locus). -/
def omegaD14Zero : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := w13 0 1 + w13 2 2 + w13 3 3

/-- Evaluation of `omegaD14Zero`. -/
@[simp] theorem omegaD14Zero_apply (x y : Fin 4 → ℝ) :
    omegaD14Zero x y = (x 0 * y 1 - x 1 * y 0) - 2 * (x 2 * y 2) - 2 * (x 3 * y 3) := by
  simp only [omegaD14Zero, LinearMap.add_apply, w13_apply, par13_zero, par13_one, par13_two,
    par13_three, coe_koszulSign]
  norm_num; ring

/-- `D^{14}_{p, 0}` admits the non-homogeneous quasi-Frobenius form `omegaD14Zero` for all `p`
(Table 4, repaired `q = 0` locus). -/
theorem isQuasiFrobenius_D14_zero (p : ℝ) :
    let _ := lsaD14 p 0
    LieSuperalgebra.IsQuasiFrobenius grading13 omegaD14Zero := by
  refine mk_quasiFrobenius par13 (lsaD14 p 0) omegaD14Zero
    (((w13_skew 0 1).add (w13_skew 2 2)).add (w13_skew 3 3)) ?_ ?_
  · refine nondegenerate_of_basis3113 omegaD14Zero
      (fun x h1 h2 h3 h4 ↦ ?_) (fun y h1 h2 h3 h4 ↦ ?_)
    · simp only [omegaD14Zero_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind
    · simp only [omegaD14Zero_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind
  · refine isClosed13_of_four (lsaD14 p 0) omegaD14Zero
      (fun _ _ _ ↦ by
        simp only [omegaD14Zero_apply, lsaD14_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ ↦ by
        simp only [omegaD14Zero_apply, lsaD14_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ _ ↦ by
        simp only [omegaD14Zero_apply, lsaD14_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [omegaD14Zero_apply, lsaD14_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- `D^{14}_{p, q}` admits no quasi-Frobenius form when `p ≠ 0` and `0 < q` (Table 4). -/
theorem not_isQuasiFrobenius_D14 {p q : ℝ} (hp : p ≠ 0) (hq : 0 < q) :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD14 p q; LieSuperalgebra.IsQuasiFrobenius grading13 ω) := by
  let _ := lsaD14 p q
  intro ω hω
  obtain ⟨hs21, hs31, hs32⟩ := odd_symm13 hω.isSuperSkew
  obtain ⟨hc011, hc012, hc013, hc022, hc023⟩ := closed_odd5_13 hω.isClosed
  have hc033 := closed_basis par13 hω.isClosed 0 3 3
  simp only [lsaD14_bracket_apply, stdBasis4_zero, stdBasis4_three, par13_zero, par13_three,
    coe_koszulSign, e1_apply, e2_apply, e3_apply, e4_apply, vec4_eq_lincomb3113, map_add,
    map_smul, smul_eq_mul] at hc011 hc012 hc013 hc022 hc023 hc033
  norm_num at hc011 hc012 hc013 hc022 hc023 hc033
  have hpq1 : (p + q) ^ 2 + 1 ≠ 0 := ne_of_gt (by nlinarith)
  have hq1 : q ^ 2 + 1 ≠ 0 := ne_of_gt (by nlinarith)
  exact not_nondegenerate_of_dep12_col0 (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) hω.nondegenerate

/-- Non-homogeneous symplectic form
`λ e₁* ∧ e₂* + μ e₁* ∧ e₃* + ν e₁* ∧ e₄* + δ e₂* ∧ e₄* - (δ/2) e₃* ∧ e₃*` for `D^{15}`
(Table 4). -/
def omegaD15 (lam μ ν δ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  lam • w13 0 1 + μ • w13 0 2 + ν • w13 0 3 + δ • w13 1 3 - (δ / 2) • w13 2 2

/-- Evaluation of `omegaD15 lam μ ν δ`. -/
@[simp] theorem omegaD15_apply (lam μ ν δ : ℝ) (x y : Fin 4 → ℝ) :
    omegaD15 lam μ ν δ x y =
      lam * (x 0 * y 1 - x 1 * y 0) + μ * (x 0 * y 2 - x 2 * y 0) +
        ν * (x 0 * y 3 - x 3 * y 0) - δ * (x 1 * y 3 + x 3 * y 1) + δ * (x 2 * y 2) := by
  simp only [omegaD15, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, w13_apply, par13_zero, par13_one, par13_two, par13_three, coe_koszulSign]
  norm_num; ring

/-- `D^{15}` admits the non-homogeneous quasi-Frobenius form `omegaD15 lam μ ν δ` whenever
`δ^2 * (μ^2 - 2 * lam * ν) ≠ 0` (Table 4). -/
theorem isQuasiFrobenius_D15 {lam μ ν δ : ℝ} (h : δ ^ 2 * (μ ^ 2 - 2 * lam * ν) ≠ 0) :
    let _ := lsaD15; LieSuperalgebra.IsQuasiFrobenius grading13 (omegaD15 lam μ ν δ) := by
  have hδ2 : δ ^ 2 ≠ 0 := left_ne_zero_of_mul h
  have hδ : δ ≠ 0 := fun h0 ↦ hδ2 (by simp [h0])
  have hdet : μ ^ 2 - 2 * lam * ν ≠ 0 := right_ne_zero_of_mul h
  refine mk_quasiFrobenius par13 lsaD15 (omegaD15 lam μ ν δ)
    (((((w13_skew 0 1).smul _).add ((w13_skew 0 2).smul _)).add
      ((w13_skew 0 3).smul _)).add ((w13_skew 1 3).smul _) |>.sub ((w13_skew 2 2).smul _)) ?_ ?_
  · refine nondegenerate_of_basis3113 (omegaD15 lam μ ν δ)
      (fun x h1 h2 h3 h4 ↦ ?_) (fun y h1 h2 h3 h4 ↦ ?_)
    · simp only [omegaD15_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      norm_num at h1 h2 h3 h4
      have hx0 : x 0 = 0 := by grind
      have hx1 : x 1 = 0 := by grind
      have hx2 : x 2 = 0 := by grind
      have hx3 : x 3 = 0 := by grind
      exact ⟨hx0, hx1, hx2, hx3⟩
    · simp only [omegaD15_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4
      norm_num at h1 h2 h3 h4
      have hy0 : y 0 = 0 := by grind
      have hy1 : y 1 = 0 := by grind
      have hy2 : y 2 = 0 := by grind
      have hy3 : y 3 = 0 := by grind
      exact ⟨hy0, hy1, hy2, hy3⟩
  · refine isClosed13_of_four lsaD15 (omegaD15 lam μ ν δ)
      (fun _ _ _ ↦ by
        simp only [omegaD15_apply, lsaD15_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ ↦ by
        simp only [omegaD15_apply, lsaD15_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ _ ↦ by
        simp only [omegaD15_apply, lsaD15_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)
      (fun _ _ _ _ _ _ _ _ _ ↦ by
        simp only [omegaD15_apply, lsaD15_bracket_apply, vec4_zero, vec4_one, vec4_two,
          vec4_three]; ring)

/-- `D^{16}` admits no quasi-Frobenius form (Table 4). -/
theorem not_isQuasiFrobenius_D16 :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD16; LieSuperalgebra.IsQuasiFrobenius grading13 ω) := by
  let _ := lsaD16
  intro ω hω
  obtain ⟨hs21, hs31, hs32⟩ := odd_symm13 hω.isSuperSkew
  obtain ⟨hc011, hc012, hc013, hc022, hc023⟩ := closed_odd5_13 hω.isClosed
  simp only [lsaD16_bracket_apply, e1_apply, e2_apply, e3_apply, e4_apply, vec4_eq_lincomb3113,
    map_add, map_smul, smul_eq_mul] at hc011 hc012 hc013 hc022 hc023
  norm_num at hc011 hc012 hc013 hc022 hc023
  exact not_nondegenerate_of_dep12_col0 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hω.nondegenerate

/-! ### Table 5: Nontrivial Lie superalgebras of superdimension `3|1` -/

/-- `(A_{3,1} + A)` admits no quasi-Frobenius form (Table 5). -/
theorem not_isQuasiFrobenius_A31PlusA :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaA31PlusA; LieSuperalgebra.IsQuasiFrobenius grading31 ω) := by
  let _ := lsaA31PlusA
  intro ω hω
  have hs00 := skew_basis par31 hω.isSuperSkew 0 0
  have hs01 := skew_basis par31 hω.isSuperSkew 0 1
  have hs02 := skew_basis par31 hω.isSuperSkew 0 2
  have hs03 := skew_basis par31 hω.isSuperSkew 0 3
  have hc133 := closed_basis par31 hω.isClosed 1 3 3
  have hc233 := closed_basis par31 hω.isClosed 2 3 3
  have hc333 := closed_basis par31 hω.isClosed 3 3 3
  simp only [lsaA31PlusA_bracket_apply, stdBasis4_zero, stdBasis4_one, stdBasis4_two,
    stdBasis4_three, par31_zero, par31_one, par31_two, par31_three, coe_koszulSign,
    e2_apply, e3_apply, e4_apply, vec4_eq_lincomb3113, map_add, map_smul, smul_eq_mul]
    at hs00 hs01 hs02 hs03 hc133 hc233 hc333
  norm_num at hs00 hs01 hs02 hs03 hc133 hc233 hc333
  exact not_nondegenerate_of_row0_zero3113 (by linarith) (by linarith) (by linarith) (by linarith)
    hω.nondegenerate

/-- Non-homogeneous symplectic form
`(λ/2) e₁* ∧ e₂* + μ e₁* ∧ e₃* + ν e₁* ∧ e₄* + γ e₃* ∧ e₄* - (λ/4) e₄* ∧ e₄*` for
`(D^3_{-1/2, -1/2})` (Table 5, repaired `e₄* ∧ e₄*` coefficient). -/
def omegaD3NegHalf (lam μ ν γ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  (lam / 2) • w31 0 1 + μ • w31 0 2 + ν • w31 0 3 + γ • w31 2 3 - (lam / 4) • w31 3 3

/-- Evaluation of `omegaD3NegHalf lam μ ν γ`. -/
@[simp] theorem omegaD3NegHalf_apply (lam μ ν γ : ℝ) (x y : Fin 4 → ℝ) :
    omegaD3NegHalf lam μ ν γ x y =
      (lam / 2) * (x 0 * y 1 - x 1 * y 0) + μ * (x 0 * y 2 - x 2 * y 0) +
        ν * (x 0 * y 3 - x 3 * y 0) + γ * (x 2 * y 3 - x 3 * y 2) +
        (lam / 2) * (x 3 * y 3) := by
  simp only [omegaD3NegHalf, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, w31_apply, par31_zero, par31_one, par31_two, par31_three, coe_koszulSign]
  norm_num; ring

/-- `(D^3_{-1/2, -1/2})` admits the non-homogeneous quasi-Frobenius form
`omegaD3NegHalf lam μ ν γ` whenever `γ * lam ≠ 0` (Table 5, repaired `e₄* ∧ e₄*` term). -/
theorem isQuasiFrobenius_D3NegHalf {lam μ ν γ : ℝ} (h : γ * lam ≠ 0) :
    let _ := lsaD3PMinusHalf (-(1 / 2))
    LieSuperalgebra.IsQuasiFrobenius grading31 (omegaD3NegHalf lam μ ν γ) := by
  have hγ : γ ≠ 0 := left_ne_zero_of_mul h
  have hlam : lam ≠ 0 := right_ne_zero_of_mul h
  refine mk_quasiFrobenius par31 (lsaD3PMinusHalf (-(1 / 2))) (omegaD3NegHalf lam μ ν γ)
    (((((w31_skew 0 1).smul _).add ((w31_skew 0 2).smul _)).add
      ((w31_skew 0 3).smul _)).add ((w31_skew 2 3).smul _) |>.sub ((w31_skew 3 3).smul _)) ?_ ?_
  · refine nondegenerate_of_basis3113 (omegaD3NegHalf lam μ ν γ)
      (fun x h1 h2 h3 h4 ↦ ?_) (fun y h1 h2 h3 h4 ↦ ?_)
    · simp only [omegaD3NegHalf_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind
    · simp only [omegaD3NegHalf_apply, e1_apply, e2_apply, e3_apply, e4_apply] at h1 h2 h3 h4; grind
  · refine isClosedSuperForm_of_coord par31 (lsaD3PMinusHalf (-(1 / 2)))
      (omegaD3NegHalf lam μ ν γ) fun i j k x y z hx hy hz ↦ ?_
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;>
      simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy hz <;>
      simp only [omegaD3NegHalf_apply, lsaD3PMinusHalf_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, coe_koszulSign] <;> grind

/-- `(D^3_{p, -1/2})` admits no quasi-Frobenius form whenever `p ≠ -(1 / 2)` (Table 5). -/
theorem not_isQuasiFrobenius_D3PMinusHalf {p : ℝ} (hp : p ≠ -(1 / 2)) :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD3PMinusHalf p; LieSuperalgebra.IsQuasiFrobenius grading31 ω) := by
  let _ := lsaD3PMinusHalf p
  intro ω hω
  obtain ⟨hs11, hs21, hs22, hs31, hs32⟩ := skew_lower31 hω.isSuperSkew
  have hc233 := closed_basis par31 hω.isClosed 2 3 3
  have hc333 := closed_basis par31 hω.isClosed 3 3 3
  have hc023 := closed_basis par31 hω.isClosed 0 2 3
  simp only [lsaD3PMinusHalf_bracket_apply, stdBasis4_zero, stdBasis4_two, stdBasis4_three,
    par31_zero, par31_two, par31_three, coe_koszulSign, e1_apply, e3_apply, e4_apply,
    vec4_eq_lincomb3113, map_add, map_smul, smul_eq_mul] at hc233 hc333 hc023
  norm_num at hc233 hc333 hc023
  exact not_nondegenerate_of_dep12_col0 hs11 (by grind) (by grind) (by grind) hs22 (by grind)
    hω.nondegenerate

/-- `(D^2_{-1/2})^1` admits no quasi-Frobenius form (Table 5). -/
theorem not_isQuasiFrobenius_D2MinusHalf1 :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD2MinusHalf1; LieSuperalgebra.IsQuasiFrobenius grading31 ω) := by
  let _ := lsaD2MinusHalf1
  intro ω hω
  obtain ⟨hs11, hs21, hs22, hs31, hs32⟩ := skew_lower31 hω.isSuperSkew
  have hc233 := closed_basis par31 hω.isClosed 2 3 3
  have hc333 := closed_basis par31 hω.isClosed 3 3 3
  have hc023 := closed_basis par31 hω.isClosed 0 2 3
  simp only [lsaD2MinusHalf1_bracket_apply, stdBasis4_zero, stdBasis4_two, stdBasis4_three,
    par31_zero, par31_two, par31_three, coe_koszulSign, e1_apply, e3_apply, e4_apply,
    vec4_eq_lincomb3113, map_add, map_smul, smul_eq_mul] at hc233 hc333 hc023
  norm_num at hc233 hc333 hc023
  exact not_nondegenerate_of_dep12_col0 hs11 (by linarith) (by linarith) (by linarith) hs22
    (by linarith) hω.nondegenerate

/-- `(D^2_{-1/2})^2` admits no quasi-Frobenius form (Table 5). -/
theorem not_isQuasiFrobenius_D2MinusHalf2 :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD2MinusHalf2; LieSuperalgebra.IsQuasiFrobenius grading31 ω) := by
  let _ := lsaD2MinusHalf2
  intro ω hω
  obtain ⟨hs11, hs21, hs22, hs31, hs32⟩ := skew_lower31 hω.isSuperSkew
  have hc233 := closed_basis par31 hω.isClosed 2 3 3
  have hc333 := closed_basis par31 hω.isClosed 3 3 3
  have hc023 := closed_basis par31 hω.isClosed 0 2 3
  simp only [lsaD2MinusHalf2_bracket_apply, stdBasis4_zero, stdBasis4_two, stdBasis4_three,
    par31_zero, par31_two, par31_three, coe_koszulSign, e1_apply, e3_apply, e4_apply,
    vec4_eq_lincomb3113, map_add, map_smul, smul_eq_mul] at hc233 hc333 hc023
  norm_num at hc233 hc333 hc023
  exact not_nondegenerate_of_dep12_col0 hs11 (by linarith) (by linarith) (by linarith) hs22
    (by linarith) hω.nondegenerate

/-! ### Table 6: Nontrivial Lie superalgebras of superdimension `1|3` -/

/-- `(A_{1,1} + 3A)^1` admits no quasi-Frobenius form (Table 6). -/
theorem not_isQuasiFrobenius_A11Plus3A1 :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaA11Plus3A1; LieSuperalgebra.IsQuasiFrobenius grading13 ω) := by
  let _ := lsaA11Plus3A1
  intro ω hω
  have hs00 := skew_basis par13 hω.isSuperSkew 0 0
  have hs01 := skew_basis par13 hω.isSuperSkew 0 1
  have hs02 := skew_basis par13 hω.isSuperSkew 0 2
  have hs03 := skew_basis par13 hω.isSuperSkew 0 3
  have hc111 := closed_basis par13 hω.isClosed 1 1 1
  have hc222 := closed_basis par13 hω.isClosed 2 2 2
  have hc333 := closed_basis par13 hω.isClosed 3 3 3
  simp only [lsaA11Plus3A1_bracket_apply, stdBasis4_zero, stdBasis4_one, stdBasis4_two,
    stdBasis4_three, par13_zero, par13_one, par13_two, par13_three, coe_koszulSign,
    e2_apply, e3_apply, e4_apply, vec4_eq_lincomb3113, map_add, map_smul, smul_eq_mul]
    at hs00 hs01 hs02 hs03 hc111 hc222 hc333
  norm_num at hs00 hs01 hs02 hs03 hc111 hc222 hc333
  exact not_nondegenerate_of_row0_zero3113 (by linarith) (by linarith) (by linarith) (by linarith)
    hω.nondegenerate

/-- `(A_{1,1} + 3A)^2` admits no quasi-Frobenius form (Table 6). -/
theorem not_isQuasiFrobenius_A11Plus3A2 :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaA11Plus3A2; LieSuperalgebra.IsQuasiFrobenius grading13 ω) := by
  let _ := lsaA11Plus3A2
  intro ω hω
  have hs00 := skew_basis par13 hω.isSuperSkew 0 0
  have hs01 := skew_basis par13 hω.isSuperSkew 0 1
  have hs02 := skew_basis par13 hω.isSuperSkew 0 2
  have hs03 := skew_basis par13 hω.isSuperSkew 0 3
  have hc111 := closed_basis par13 hω.isClosed 1 1 1
  have hc222 := closed_basis par13 hω.isClosed 2 2 2
  have hc333 := closed_basis par13 hω.isClosed 3 3 3
  simp only [lsaA11Plus3A2_bracket_apply, stdBasis4_zero, stdBasis4_one, stdBasis4_two,
    stdBasis4_three, par13_zero, par13_one, par13_two, par13_three, coe_koszulSign,
    e2_apply, e3_apply, e4_apply, vec4_eq_lincomb3113, map_add, map_smul, smul_eq_mul]
    at hs00 hs01 hs02 hs03 hc111 hc222 hc333
  norm_num at hs00 hs01 hs02 hs03 hc111 hc222 hc333
  exact not_nondegenerate_of_row0_zero3113 (by linarith) (by linarith) (by linarith) (by linarith)
    hω.nondegenerate

end Papers.arxiv_2410_01520
