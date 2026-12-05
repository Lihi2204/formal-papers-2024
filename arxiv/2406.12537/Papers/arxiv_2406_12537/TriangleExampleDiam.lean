module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.TriangleExample

/-!
# Example 17: Refined Width and Diameter Lipschitz Constants of a Planar Triangle

Completes Example 17 (`main.tex`, Section 4.3,
lines 751–770) of Mushkarov, Nikolov, and Thomas (`arXiv:2406.12537`) on top of
`Papers.arxiv_2406_12537.TriangleExample`, establishing the exact formulas for
$\delta_K, \omega_K, M_K, N_K, \hat{M}_K, \hat{N}_K$, the projective Lipschitz suprema of
$\Delta w_K$ and $\Delta d_K$, the geodesic limits along the arc joining $\hat{u}$ and $\hat{v}$,
and the equality criterion $(\hat{M}_K = M_K \wedge \hat{N}_K = N_K) \iff b = c$.

## Main declarations

* `Papers.arxiv_2406_12537.triangle_example`: Example 17.

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 4.3, lines 751–770):
  `triangle_example`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

section TriangleExampleMain

private lemma fin_two_norm_sq' (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma fin_two_inner' (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma mem_triangleBody_iff' (A B C x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ triangleBody A B C ↔ x ∈ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← SetLike.mem_coe, coe_triangleBody]

private lemma triangleArea2_perm' (A B C : EuclideanSpace ℝ (Fin 2)) :
    triangleArea2 A B C = triangleArea2 B A C ∧
    triangleArea2 A B C = triangleArea2 A C B ∧
    triangleArea2 A B C = triangleArea2 B C A ∧
    triangleArea2 A B C = triangleArea2 C A B ∧
    triangleArea2 A B C = triangleArea2 C B A := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [triangleArea2_def] <;>
    first | (congr 1; ring; done) | (rw [← abs_neg]; congr 1; ring)

private lemma triangle_sq_sub_height_sq_le' {Δ b c : ℝ} (hΔ_pos : 0 < Δ)
    (hb_pos : 0 < b) (hbc : b ≤ c) (hΔ_lt : Δ < b * c) :
    b ^ 2 - (Δ / c) ^ 2 ≤ c ^ 2 - (Δ / b) ^ 2 := by
  have hc_pos : 0 < c := hb_pos.trans_le hbc
  have h1 : (c ^ 2 - (Δ / b) ^ 2) - (b ^ 2 - (Δ / c) ^ 2) =
      (c ^ 2 - b ^ 2) * (b ^ 2 * c ^ 2 - Δ ^ 2) / (b ^ 2 * c ^ 2) := by
    field_simp [hb_pos.ne', hc_pos.ne']
  have hnum : 0 ≤ (c ^ 2 - b ^ 2) * (b ^ 2 * c ^ 2 - Δ ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith [mul_pos hb_pos hc_pos])
  have hdiv : 0 ≤ (c ^ 2 - (Δ / b) ^ 2) - (b ^ 2 - (Δ / c) ^ 2) := by
    rw [h1]; exact div_nonneg hnum (by positivity)
  linarith

private lemma triangle_inner_proj_bound {e₁ e₂ v : EuclideanSpace ℝ (Fin 2)} {b : ℝ}
    (hb : 0 ≤ b) (he₁ : ‖e₁‖ ≤ b) (he₂ : ‖e₂‖ ≤ b)
    (hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (h1 : 0 ≤ inner ℝ e₁ v) (h2 : 0 ≤ inner ℝ e₂ v) :
    |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0| ≤ b * (inner ℝ e₁ v + inner ℝ e₂ v) := by
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h := (mem_sphere_zero_iff_norm.mp hv : ‖v‖ = 1)
    have h' : ‖v‖ ^ 2 = 1 := by rw [h, one_pow]
    rwa [fin_two_norm_sq'] at h'
  have hid : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) =
      (e₂ 0 ^ 2 + e₂ 1 ^ 2) * (e₁ 0 * v 0 + e₁ 1 * v 1) ^ 2 -
        2 * (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) * (e₁ 0 * v 0 + e₁ 1 * v 1) *
          (e₂ 0 * v 0 + e₂ 1 * v 1) +
        (e₁ 0 ^ 2 + e₁ 1 ^ 2) * (e₂ 0 * v 0 + e₂ 1 * v 1) ^ 2 := by ring
  rw [hv_sq, mul_one, ← fin_two_norm_sq', ← fin_two_norm_sq', ← fin_two_inner', ← fin_two_inner',
    ← fin_two_inner'] at hid
  have he₁_sq : ‖e₁‖ ^ 2 ≤ b ^ 2 := (sq_le_sq₀ (norm_nonneg e₁) hb).mpr he₁
  have he₂_sq : ‖e₂‖ ^ 2 ≤ b ^ 2 := (sq_le_sq₀ (norm_nonneg e₂) hb).mpr he₂
  have hneg_inner : -(inner ℝ e₁ e₂) ≤ b ^ 2 :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul he₁ he₂ (norm_nonneg _) hb
      |>.trans_eq (sq b).symm))
  have hsq_le : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 ≤ (b * (inner ℝ e₁ v + inner ℝ e₂ v)) ^ 2 := by
    rw [hid]
    have ht1 : ‖e₂‖ ^ 2 * (inner ℝ e₁ v) ^ 2 ≤ b ^ 2 * (inner ℝ e₁ v) ^ 2 :=
      mul_le_mul_of_nonneg_right he₂_sq (sq_nonneg _)
    have ht2 : -(2 * inner ℝ e₁ e₂ * inner ℝ e₁ v * inner ℝ e₂ v) ≤
        2 * b ^ 2 * inner ℝ e₁ v * inner ℝ e₂ v := by
      have hmul : -(inner ℝ e₁ e₂) * (2 * inner ℝ e₁ v * inner ℝ e₂ v) ≤
          b ^ 2 * (2 * inner ℝ e₁ v * inner ℝ e₂ v) :=
        mul_le_mul_of_nonneg_right hneg_inner (by positivity)
      linarith only [hmul]
    have ht3 : ‖e₁‖ ^ 2 * (inner ℝ e₂ v) ^ 2 ≤ b ^ 2 * (inner ℝ e₂ v) ^ 2 :=
      mul_le_mul_of_nonneg_right he₁_sq (sq_nonneg _)
    have hsum : b ^ 2 * (inner ℝ e₁ v) ^ 2 + 2 * b ^ 2 * inner ℝ e₁ v * inner ℝ e₂ v +
        b ^ 2 * (inner ℝ e₂ v) ^ 2 = (b * (inner ℝ e₁ v + inner ℝ e₂ v)) ^ 2 := by ring
    linarith only [ht1, ht2, ht3, hsum]
  rw [← sq_abs] at hsq_le
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hb (add_nonneg h1 h2))).mp hsq_le

private lemma triangle_diamSlabDist_ge_of_dirDiam_gt {A B C w : EuclideanSpace ℝ (Fin 2)}
    (hAff : AffineIndependent ℝ ![A, B, C])
    {a b c : ℝ} (ha_eq : a = ‖B - C‖) (hb_eq : b = ‖A - C‖) (hc_eq : c = ‖A - B‖)
    (hab : a ≤ b)
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hd_gt : b < dirDiam (triangleBody A B C) w) :
    triangleHeight A B C b ≤ diamSlabDist (triangleBody A B C) w := by
  let K := triangleBody A B C
  have hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    triangleBody_nonempty_interior hAff
  have hΔ_pos : 0 < triangleArea2 A B C := triangleArea2_pos_of_affineIndependent hAff
  have ha_pos : 0 < a := by
    rw [ha_eq]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hAff.injective.ne (by decide : (1 : Fin 3) ≠ 2)))
  have hb_pos : 0 < b := ha_pos.trans_le hab
  obtain ⟨v, hv, X, Y, hXK, hYK, _, hnorm_YX, _, hvY, hvX, hw_eq⟩ :=
    exists_witness_dirWidth_eq_diamSlabDist hK_int hw
  rw [← hw_eq]
  obtain ⟨P₁, P₂, P₃, hset, h12, h23, harea, hside⟩ := exists_perm_ordered_inner A B C v
  have hK_perm : K = triangleBody P₁ P₂ P₃ := triangleBody_perm hset.symm
  have hwidth_v : dirWidth K v = inner ℝ (P₃ - P₁) v := by
    rw [hK_perm, triangleBody_dirWidth]
    have h13 : inner ℝ P₁ v ≤ inner ℝ P₃ v := h12.trans h23
    rw [show inner ℝ (P₁ - P₂) v = -inner ℝ (P₂ - P₁) v by rw [← inner_neg_left]; congr 1; abel,
      abs_neg, abs_of_nonneg (by rw [inner_sub_left]; linarith),
      show inner ℝ (P₂ - P₃) v = -inner ℝ (P₃ - P₂) v by rw [← inner_neg_left]; congr 1; abel,
      abs_neg, abs_of_nonneg (by rw [inner_sub_left]; linarith),
      show inner ℝ (P₁ - P₃) v = -inner ℝ (P₃ - P₁) v by rw [← inner_neg_left]; congr 1; abel,
      abs_neg, abs_of_nonneg (by rw [inner_sub_left]; linarith),
      max_eq_right (le_max_of_le_right (by rw [inner_sub_left, inner_sub_left]; linarith)),
      max_eq_right (by rw [inner_sub_left, inner_sub_left]; linarith)]
  have hwidth_pos : 0 < dirWidth K v := by
    rw [hw_eq]; exact (thickness_pos hK_int).trans_le (thickness_le_diamSlabDist hK_int hw)
  have h13_lt : inner ℝ P₁ v < inner ℝ P₃ v := by
    rw [hwidth_v, inner_sub_left] at hwidth_pos; linarith only [hwidth_pos]
  rw [← ha_eq, ← hb_eq, ← hc_eq] at hside
  have hYX_gt : b < ‖Y - X‖ := hnorm_YX.symm ▸ hd_gt
  by_cases h23_lt : inner ℝ P₂ v < inner ℝ P₃ v
  · by_cases h12_lt : inner ℝ P₁ v < inner ℝ P₂ v
    · have hY_sf : Y ∈ Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) v :=
        (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun _ v Y).mpr
          ⟨hK_perm ▸ hYK, hK_perm ▸ hvY⟩
      have hX_sf : X ∈ Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) (-v) :=
        (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun _ (-v) X).mpr
          ⟨hK_perm ▸ hXK, hK_perm ▸ hvX⟩
      have hY_eq : Y = P₃ := by
        have hsing := triangleBody_supportFaceSet_singleton (A := P₃) (B := P₁) (C := P₂)
          h13_lt h23_lt
        rw [triangleBody_perm (show ({P₃, P₁, P₂} : Set _) = {P₁, P₂, P₃} by ext z; simp; tauto)]
          at hsing
        exact mem_singleton_iff.mp (hsing ▸ hY_sf)
      have hX_eq : X = P₁ := by
        have hsing : Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) (-v) = {P₁} :=
          triangleBody_supportFaceSet_singleton
            (by simp only [inner_neg_right]; linarith only [h12_lt])
            (by simp only [inner_neg_right]; linarith only [h13_lt])
        exact mem_singleton_iff.mp (hsing ▸ hX_sf)
      rw [hY_eq, hX_eq, norm_sub_rev] at hYX_gt
      have h12_le : ‖P₂ - P₁‖ ≤ b := by
        rw [norm_sub_rev]
        rcases hside with ⟨h1', _, h3'⟩ | ⟨h1', _, h3'⟩ | ⟨h1', _, h3'⟩ |
            ⟨h1', _, h3'⟩ | ⟨h1', _, h3'⟩ | ⟨h1', _, h3'⟩
        · rw [h1']; exact hab
        · linarith only [h3', hYX_gt]
        · rw [h1']
        · linarith only [h3', hYX_gt, hab]
        · linarith only [h3', hYX_gt]
        · linarith only [h3', hYX_gt, hab]
      have h32_le : ‖P₃ - P₂‖ ≤ b := by
        rw [norm_sub_rev]
        rcases hside with ⟨_, h2', h3'⟩ | ⟨_, h2', h3'⟩ | ⟨_, h2', h3'⟩ |
            ⟨_, h2', h3'⟩ | ⟨_, h2', h3'⟩ | ⟨_, h2', h3'⟩
        · rw [h2']
        · linarith only [h3', hYX_gt]
        · rw [h2']; exact hab
        · linarith only [h3', hYX_gt, hab]
        · linarith only [h3', hYX_gt]
        · linarith only [h3', hYX_gt, hab]
      have hproj := triangle_inner_proj_bound (e₁ := P₃ - P₂) (e₂ := P₂ - P₁) hb_pos.le
        h32_le h12_le hv
        (by rw [inner_sub_left]; linarith only [h23_lt])
        (by rw [inner_sub_left]; linarith only [h12_lt])
      have hdet_eq : |(P₃ - P₂) 0 * (P₂ - P₁) 1 - (P₃ - P₂) 1 * (P₂ - P₁) 0| =
          triangleArea2 P₁ P₂ P₃ := by
        rw [triangleArea2_def]; simp only [PiLp.sub_apply]; rw [← abs_neg]; congr 1; ring
      have hsum_inner : inner ℝ (P₃ - P₂) v + inner ℝ (P₂ - P₁) v = dirWidth K v := by
        rw [hwidth_v, inner_sub_left, inner_sub_left, inner_sub_left]; ring
      rw [hdet_eq, harea, hsum_inner] at hproj
      rw [triangleHeight_def]; rwa [div_le_iff₀ hb_pos, mul_comm]
    · have h12_eq : inner ℝ P₁ v = inner ℝ P₂ v := le_antisymm h12 (not_lt.mp h12_lt)
      have hY_sf : Y ∈ Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) v :=
        (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun _ v Y).mpr
          ⟨hK_perm ▸ hYK, hK_perm ▸ hvY⟩
      have hX_sf : X ∈ Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) (-v) :=
        (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun _ (-v) X).mpr
          ⟨hK_perm ▸ hXK, hK_perm ▸ hvX⟩
      have hY_eq : Y = P₃ := by
        have hsing := triangleBody_supportFaceSet_singleton (A := P₃) (B := P₁) (C := P₂)
          h13_lt h23_lt
        rw [triangleBody_perm (show ({P₃, P₁, P₂} : Set _) = {P₁, P₂, P₃} by ext z; simp; tauto)]
          at hsing
        exact mem_singleton_iff.mp (hsing ▸ hY_sf)
      have hX_seg : X ∈ convexHull ℝ ({P₁, P₂} : Set _) :=
        triangleBody_supportFaceSet_subset_seg
          (by simp only [inner_neg_right]; linarith only [h13_lt])
          (by simp only [inner_neg_right]; linarith only [h23_lt]) hX_sf
      have hYX_le : ‖Y - X‖ ≤ max ‖P₁ - P₃‖ ‖P₂ - P₃‖ := by
        rw [hY_eq, norm_sub_rev]; exact convexHull_pair_dist_le hX_seg
      have h12_le_b : ‖P₁ - P₂‖ ≤ b := by
        rcases hside with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ |
            ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
        · rw [h1']; exact hab
        · rw [h1']; exact hab
        · exact h1'.le
        · exact h1'.le
        · have : max ‖P₁ - P₃‖ ‖P₂ - P₃‖ ≤ b := max_le (h3' ▸ le_rfl) (h2' ▸ hab)
          linarith only [hYX_gt, hYX_le, this]
        · have : max ‖P₁ - P₃‖ ‖P₂ - P₃‖ ≤ b := max_le (h3' ▸ hab) (h2' ▸ le_rfl)
          linarith only [hYX_gt, hYX_le, this]
      have h12_pos : 0 < ‖P₁ - P₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ by
        rw [triangleArea2_def, heq] at harea; ring_nf at harea; rw [abs_zero] at harea
        linarith only [hΔ_pos, harea])
      have hperp := triangle_width_eq_height_of_perp hv h12_eq h13_lt.le h12_pos rfl
      rw [harea] at hperp
      rw [triangleHeight_def, hwidth_v, ← hperp]
      exact div_le_div_of_nonneg_left hΔ_pos.le h12_pos h12_le_b
  · have h23_eq : inner ℝ P₂ v = inner ℝ P₃ v := le_antisymm h23 (not_lt.mp h23_lt)
    have h12_lt : inner ℝ P₁ v < inner ℝ P₂ v := h23_eq ▸ h13_lt
    have hY_sf : Y ∈ Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) v :=
      (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun _ v Y).mpr
        ⟨hK_perm ▸ hYK, hK_perm ▸ hvY⟩
    have hX_sf : X ∈ Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) (-v) :=
      (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun _ (-v) X).mpr
        ⟨hK_perm ▸ hXK, hK_perm ▸ hvX⟩
    have hX_eq : X = P₁ := by
      have hsing : Convex.supportFaceSet (triangleBody P₁ P₂ P₃ : Set _) (-v) = {P₁} :=
        triangleBody_supportFaceSet_singleton
          (by simp only [inner_neg_right]; linarith only [h12_lt])
          (by simp only [inner_neg_right]; linarith only [h13_lt])
      exact mem_singleton_iff.mp (hsing ▸ hX_sf)
    have hY_seg : Y ∈ convexHull ℝ ({P₂, P₃} : Set _) := by
      have hsub := triangleBody_supportFaceSet_subset_seg (A := P₂) (B := P₃) (C := P₁) (w := v)
        h12_lt h13_lt
      rw [triangleBody_perm (show ({P₂, P₃, P₁} : Set _) = {P₁, P₂, P₃} by ext z; simp; tauto)]
        at hsub
      exact hsub hY_sf
    have hYX_le : ‖Y - X‖ ≤ max ‖P₁ - P₂‖ ‖P₁ - P₃‖ := by
      rw [hX_eq, norm_sub_rev P₁ P₂, norm_sub_rev P₁ P₃]; exact convexHull_pair_dist_le hY_seg
    have h23_le_b : ‖P₂ - P₃‖ ≤ b := by
      rcases hside with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ |
          ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
      · exact h2'.le
      · have : max ‖P₁ - P₂‖ ‖P₁ - P₃‖ ≤ b := max_le (h1' ▸ hab) (h3' ▸ le_rfl)
        linarith only [hYX_gt, hYX_le, this]
      · rw [h2']; exact hab
      · have : max ‖P₁ - P₂‖ ‖P₁ - P₃‖ ≤ b := max_le (h1' ▸ le_rfl) (h3' ▸ hab)
        linarith only [hYX_gt, hYX_le, this]
      · rw [h2']; exact hab
      · exact h2'.le
    have h23_pos : 0 < ‖P₂ - P₃‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ by
      rw [triangleArea2_def, heq] at harea; ring_nf at harea; rw [abs_zero] at harea
      linarith only [hΔ_pos, harea])
    obtain ⟨_, _, hperm3, _, _⟩ := triangleArea2_perm' P₁ P₂ P₃
    have hperp := triangle_width_eq_height_of_perp (w := -v) (by simpa using hv)
      (by simp only [inner_neg_right, h23_eq])
      (by simp only [inner_neg_right, neg_le_neg_iff]; exact h12_lt.le) h23_pos rfl
    rw [← hperm3, harea, inner_neg_right, inner_sub_left] at hperp
    have hperp' : triangleArea2 A B C / ‖P₂ - P₃‖ = inner ℝ (P₃ - P₁) v := by
      rw [hperp, inner_sub_left]; linarith only [h23_eq]
    rw [triangleHeight_def, hwidth_v, ← hperp']
    exact div_le_div_of_nonneg_left hΔ_pos.le h23_pos h23_le_b

private lemma triangle_example_refinedWidthLipConst {A B C u_hat : EuclideanSpace ℝ (Fin 2)}
    {b c h_b : ℝ} (hab : ‖B - C‖ ≤ b) (hbc : b ≤ c) (hb_eq : b = ‖A - C‖) (hc_eq : c = ‖A - B‖)
    (hhb_eq : h_b = triangleArea2 A B C / b)
    (hΔ_pos : 0 < triangleArea2 A B C) (hΔ_le_bc : triangleArea2 A B C < b * c)
    (hhb_pos : 0 < h_b) (hhc_pos : 0 < triangleArea2 A B C / c)
    (hu : u_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hu_orth_AC : inner ℝ (A - C) u_hat = 0)
    (hAB_u_eq : inner ℝ (A - B) u_hat = h_b)
    (hBC_uhat : |inner ℝ (B - C) u_hat| = h_b)
    (hδ_eq : maxDiam (triangleBody A B C) = c)
    (hω_eq : thickness (triangleBody A B C) = triangleArea2 A B C / c) :
    refinedWidthLipConst (triangleBody A B C) = Real.sqrt (c ^ 2 - h_b ^ 2) := by
  let K := triangleBody A B C
  have hu_w : dirWidth K u_hat = h_b := by
    rw [triangleBody_dirWidth, hAB_u_eq, abs_of_pos hhb_pos, hBC_uhat, hu_orth_AC, abs_zero,
      max_eq_left hhb_pos.le, max_self]
  have hdiam_c : Metric.diam (K : Set (EuclideanSpace ℝ (Fin 2))) = c :=
    (maxDiam_def K).symm.trans hδ_eq
  have hu_s : supportSlabDiam K u_hat = c := by
    refine le_antisymm ?_ ?_
    · rw [supportSlabDiam_def]
      refine csSup_le (let ⟨x₁, hx₁⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty u_hat
        let ⟨x₂, hx₂⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty (-u_hat)
        ⟨‖x₁ - x₂‖, x₁, hx₁, x₂, hx₂, rfl⟩) ?_
      rintro r ⟨A', hA', B', hB', rfl⟩
      calc ‖A' - B'‖ = dist A' B' := (dist_eq_norm A' B').symm
        _ ≤ Metric.diam (K : Set (EuclideanSpace ℝ (Fin 2))) :=
            Metric.dist_le_diam_of_mem K.isBounded hA'.1 hB'.1
        _ = c := hdiam_c
    · have hAC_eq : inner ℝ C u_hat = inner ℝ A u_hat := by
        have := hu_orth_AC; rw [inner_sub_left] at this; linarith only [this]
      have hBA_lt : inner ℝ B u_hat < inner ℝ A u_hat := by
        have := hAB_u_eq; rw [inner_sub_left] at this; linarith only [this, hhb_pos]
      have hA_sf : A ∈ Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) u_hat :=
        (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K u_hat A).mpr
          ⟨(mem_triangleBody_iff' A B C A).mpr (subset_convexHull ℝ _ (by simp)),
            by rw [triangleBody_innerSupportFun, hAC_eq, max_eq_right hBA_lt.le, max_self]⟩
      have hB_sf : B ∈ Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) (-u_hat) :=
        (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K (-u_hat) B).mpr
          ⟨(mem_triangleBody_iff' A B C B).mpr (subset_convexHull ℝ _ (by simp)),
            by
              rw [triangleBody_innerSupportFun]; simp only [inner_neg_right]
              rw [hAC_eq, max_eq_left (neg_le_neg hBA_lt.le),
                max_eq_right (neg_le_neg hBA_lt.le)]⟩
      have hbdd : BddAbove {r : ℝ | ∃ A' ∈ Convex.supportFaceSet
          (K : Set (EuclideanSpace ℝ (Fin 2))) u_hat,
          ∃ B' ∈ Convex.supportFaceSet (K : Set (EuclideanSpace ℝ (Fin 2))) (-u_hat),
            r = ‖A' - B'‖} :=
        ⟨c, by rintro r ⟨A', hA', B', hB', rfl⟩
               exact (Metric.dist_le_diam_of_mem K.isBounded hA'.1 hB'.1).trans_eq hdiam_c⟩
      rw [supportSlabDiam_def, hc_eq]; exact le_csSup hbdd ⟨A, hA_sf, B, hB_sf, rfl⟩
  have hlow : Real.sqrt (c ^ 2 - h_b ^ 2) ≤ refinedWidthLipConst K := by
    rw [← (show localWidthLip K u_hat = Real.sqrt (c ^ 2 - h_b ^ 2) by
      rw [localWidthLip_def, hu_s, hu_w]), refinedWidthLipConst_def]
    exact le_csSup ⟨widthLipConst K,
      by rintro _ ⟨w, hw, rfl⟩; exact localWidthLip_le_widthLipConst K hw⟩ ⟨u_hat, hu, rfl⟩
  refine le_antisymm ?_ hlow
  rw [refinedWidthLipConst_def]; refine csSup_le (Set.Nonempty.image _ ⟨u_hat, hu⟩) ?_
  rintro _ ⟨w, hw, rfl⟩; rw [localWidthLip_def]; refine Real.sqrt_le_sqrt ?_
  have hwidth_pos : 0 < dirWidth K w := hhc_pos.trans_le (hω_eq ▸ thickness_le_dirWidth K hw)
  obtain ⟨P₁, P₂, P₃, hset, h12, h23, harea, hside⟩ := exists_perm_ordered_inner A B C w
  have h13 : inner ℝ P₁ w < inner ℝ P₃ w := by
    by_contra h0; push Not at h0
    have heq1 : inner ℝ P₁ w = inner ℝ P₃ w := le_antisymm (h12.trans h23) h0
    have heq2 : inner ℝ P₁ w = inner ℝ P₂ w := le_antisymm h12 (by linarith only [h23, heq1])
    dsimp [K] at hwidth_pos
    rw [triangleBody_perm hset.symm, triangleBody_dirWidth] at hwidth_pos
    simp [inner_sub_left, ← heq1, ← heq2] at hwidth_pos
  rw [← hb_eq, ← hc_eq, ← triangleSidePerm_def] at hside
  have hbound := triangle_ordered_sq_bound hw h12 h23 h13 (harea ▸ hΔ_pos) hab hbc
    (harea ▸ hΔ_le_bc) hside
  rwa [triangleBody_perm hset, harea, ← hhb_eq] at hbound

private lemma localDiamLip_le_div_mul_sqrt {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2)} {r_low d_high : ℝ}
    (hr_pos : 0 < r_low) (hr_le : r_low ≤ diamSlabDist K w)
    (hd_le : dirDiam K w ≤ d_high) (hr_le_d : r_low ≤ d_high) :
    localDiamLip K w ≤ (d_high / r_low) * Real.sqrt (d_high ^ 2 - r_low ^ 2) := by
  have hd_nn : 0 ≤ dirDiam K w := dirDiam_nonneg K w
  have hd_high_nn : 0 ≤ d_high := hd_nn.trans hd_le
  rw [localDiamLip_eq_div_mul_sqrt (hr_pos.trans_le hr_le)]
  have hdiv : dirDiam K w / diamSlabDist K w ≤ d_high / r_low := by
    rw [div_le_div_iff₀ (hr_pos.trans_le hr_le) hr_pos]
    nlinarith
  have hsqrt : Real.sqrt (dirDiam K w ^ 2 - diamSlabDist K w ^ 2) ≤
      Real.sqrt (d_high ^ 2 - r_low ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  exact mul_le_mul hdiv hsqrt (Real.sqrt_nonneg _) (div_nonneg hd_high_nn hr_pos.le)

private lemma triangle_example_refinedDiamLipConst_and_sSup
    {A B C u_hat v_hat : EuclideanSpace ℝ (Fin 2)}
    (hAff : AffineIndependent ℝ ![A, B, C])
    {a b c h_b θ : ℝ} (ha_eq : a = ‖B - C‖) (hb_eq : b = ‖A - C‖) (hc_eq : c = ‖A - B‖)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hb_pos : 0 < b) (hc_pos : 0 < c) (hhb_pos : 0 < h_b) (hhc_pos : 0 < triangleArea2 A B C / c)
    (hhb_eq : h_b = triangleArea2 A B C / b)
    (hΔ_pos : 0 < triangleArea2 A B C) (hΔ_le_bc : triangleArea2 A B C < b * c)
    (hv_eq : v_hat = c⁻¹ • (A - B))
    (hu : u_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hv : v_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hu_orth_AC : inner ℝ (A - C) u_hat = 0) (hAC_vhat_pos : 0 < inner ℝ (A - C) v_hat)
    (hAB_uhat : inner ℝ (A - B) u_hat = h_b)
    (huv_inner_eq : inner ℝ u_hat v_hat = h_b / c)
    (hus_ne_vs : (⟨u_hat, hu⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⟨v_hat, hv⟩)
    (hus_ne_neg_vs : (⟨u_hat, hu⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ -⟨v_hat, hv⟩)
    (hθ_eq : θ = Real.arccos (inner ℝ u_hat v_hat))
    (hθ_pos : 0 < θ) (hθ_lt_pi : θ < Real.pi) (hsinθ_pos : 0 < Real.sin θ)
    (hcosθ : Real.cos θ = h_b / c)
    (hsinθ_eq : Real.sin θ = Real.sqrt (c ^ 2 - h_b ^ 2) / c)
    (hδ_eq : maxDiam (triangleBody A B C) = c)
    (hω_eq : thickness (triangleBody A B C) = triangleArea2 A B C / c) :
    refinedDiamLipConst (triangleBody A B C) = (c / h_b) * Real.sqrt (c ^ 2 - h_b ^ 2) ∧
      sSup {r : ℝ | ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, u ≠ v ∧ u ≠ -v ∧
        r = deltaDiam (triangleBody A B C) u v} = (c / h_b) * Real.sqrt (c ^ 2 - h_b ^ 2) := by
  let K := triangleBody A B C
  let L : ℝ := (c / h_b) * Real.sqrt (c ^ 2 - h_b ^ 2)
  let S_diam : Set ℝ := {r : ℝ | ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, u ≠ v ∧ u ≠ -v ∧ r = deltaDiam K u v}
  have hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    triangleBody_nonempty_interior hAff
  have hupper_hatN : refinedDiamLipConst K ≤ L := by
    rw [refinedDiamLipConst_def]
    refine csSup_le (Set.Nonempty.image _ ⟨u_hat, hu⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    by_cases hd_le_b : dirDiam K w ≤ b
    · have hr_ge : triangleArea2 A B C / c ≤ diamSlabDist K w :=
        hω_eq ▸ thickness_le_diamSlabDist hK_int hw
      have hhc_le_b : triangleArea2 A B C / c ≤ b := by
        rw [div_le_iff₀ hc_pos]; linarith only [hΔ_le_bc]
      have hbound := localDiamLip_le_div_mul_sqrt hhc_pos hr_ge hd_le_b hhc_le_b
      have hratio_eq : b / (triangleArea2 A B C / c) = c / h_b := by
        rw [hhb_eq]; field_simp [hΔ_pos.ne', hb_pos.ne', hc_pos.ne']
      have hdiff_le : b ^ 2 - (triangleArea2 A B C / c) ^ 2 ≤ c ^ 2 - h_b ^ 2 := by
        rw [hhb_eq]; exact triangle_sq_sub_height_sq_le' hΔ_pos hb_pos hbc hΔ_le_bc
      refine hbound.trans ?_
      rw [hratio_eq]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiff_le)
        (div_nonneg hc_pos.le hhb_pos.le)
    · push Not at hd_le_b
      have hr_ge : h_b ≤ diamSlabDist K w := by
        rw [hhb_eq, ← triangleHeight_def]
        exact triangle_diamSlabDist_ge_of_dirDiam_gt hAff ha_eq hb_eq hc_eq hab hw hd_le_b
      have hd_le_c : dirDiam K w ≤ c := hδ_eq ▸ (maxDiam_def K ▸ dirDiam_le_diam K hw)
      have hhb_le_c : h_b ≤ c := by
        rw [hhb_eq, div_le_iff₀ hb_pos, mul_comm]; exact hΔ_le_bc.le
      exact localDiamLip_le_div_mul_sqrt hhb_pos hr_ge hd_le_c hhb_le_c
  have hbdd_S : BddAbove S_diam := ⟨refinedDiamLipConst K, by
    rintro _ ⟨u, hu', v, hv', huv1, huv2, rfl⟩
    exact deltaDiam_le_refinedDiamLipConst hK_int hu' hv' huv1 huv2⟩
  have hsSup_le_hatN : sSup S_diam ≤ refinedDiamLipConst K := by
    refine csSup_le ⟨deltaDiam K u_hat v_hat, u_hat, hu, v_hat, hv,
      fun h ↦ hus_ne_vs (Subtype.ext h),
      fun h ↦ hus_ne_neg_vs (Subtype.ext h), rfl⟩ ?_
    rintro _ ⟨u, hu', v, hv', huv1, huv2, rfl⟩
    exact deltaDiam_le_refinedDiamLipConst hK_int hu' hv' huv1 huv2
  have hlim := triangle_example_diam_limit hAff ha_eq hb_eq hc_eq hb_pos hc_pos hhb_pos hv_eq
    hu hv hu_orth_AC hAC_vhat_pos hAB_uhat huv_inner_eq hus_ne_vs hus_ne_neg_vs hθ_eq
    hθ_pos hθ_lt_pi hsinθ_pos hcosθ hsinθ_eq
  let us : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨u_hat, hu⟩
  let vs : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨v_hat, hv⟩
  have hvu_nn : 0 ≤ inner ℝ v_hat u_hat := by
    rw [real_inner_comm, huv_inner_eq]; exact div_nonneg hhb_pos.le hc_pos.le
  have hvs_ne_us : vs ≠ us := hus_ne_vs.symm
  have hvs_ne_neg_us : vs ≠ -us := fun h ↦
    hus_ne_neg_vs (by have h' := congrArg Neg.neg h; simpa [us, vs] using h'.symm)
  have hdist_pos : 0 < Metric.projSphereDist v_hat u_hat := by
    rw [Metric.projSphereDist_of_inner_nonneg hvu_nn]
    exact lt_of_le_of_ne (Real.arccos_nonneg _)
      (Ne.symm (mt (Metric.arccos_inner_eq_zero_iff vs us).1 hvs_ne_us))
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2}
  let seq : ℕ → ℝ × ℝ := fun n ↦ (1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 3))
  have hseq_tendsto : Tendsto seq atTop (nhdsWithin ((0 : ℝ), (0 : ℝ)) D) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ?_ ?_
    · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact h1.prodMk_nhds h2
    · refine Eventually.of_forall fun n ↦ ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      · rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      · apply ne_of_gt
        exact div_lt_div_of_pos_left zero_lt_one (by positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hL_le_sSup : L ≤ sSup S_diam := by
    refine le_of_tendsto (hlim.comp hseq_tendsto) ?_
    refine Eventually.of_forall fun n ↦ ?_
    have hp : seq n ∈ D := by
      refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      · rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      · apply ne_of_gt
        exact div_lt_div_of_pos_left zero_lt_one (by positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let p := seq n
    let u' : EuclideanSpace ℝ (Fin 2) := (Metric.slerp vs us p.1 : EuclideanSpace ℝ (Fin 2))
    let v' : EuclideanSpace ℝ (Fin 2) := (Metric.slerp vs us p.2 : EuclideanSpace ℝ (Fin 2))
    have hu' : u' ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := (Metric.slerp vs us p.1).2
    have hv' : v' ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := (Metric.slerp vs us p.2).2
    have hd_pos : 0 < Metric.projSphereDist u' v' := by
      dsimp [u', v']
      rw [Metric.projSphereDist_slerp hvu_nn ⟨hp.1.1.le, hp.1.2.le⟩ ⟨hp.2.1.1.le, hp.2.1.2.le⟩]
      exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hp.2.2)) hdist_pos
    have huv'_ne : u' ≠ v' := fun heq ↦ by
      have hd0 : Metric.projSphereDist u' v' = 0 := by
        rw [heq, Metric.projSphereDist_self hv']
      linarith only [hd0, hd_pos]
    have huv'_ne_neg : u' ≠ -v' := fun heq ↦ by
      have hd0 : Metric.projSphereDist u' v' = 0 := by
        rw [heq, Metric.projSphereDist_neg_left, Metric.projSphereDist_self hv']
      linarith only [hd0, hd_pos]
    exact le_csSup hbdd_S ⟨u', hu', v', hv', huv'_ne, huv'_ne_neg, rfl⟩
  have hhatN_eq : refinedDiamLipConst K = L :=
    le_antisymm hupper_hatN (hL_le_sSup.trans hsSup_le_hatN)
  have hsSup_eq : sSup S_diam = L :=
    le_antisymm (hsSup_le_hatN.trans_eq hhatN_eq) hL_le_sSup
  exact ⟨hhatN_eq, hsSup_eq⟩

private lemma triangle_area_lt_mul_sides {A B C : EuclideanSpace ℝ (Fin 2)}
    {a b c : ℝ} (ha : a = ‖B - C‖) (hb : b = ‖A - C‖) (hc : c = ‖A - B‖)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c) (hab : a ≤ b)
    (hΔ_pos : 0 < triangleArea2 A B C) : triangleArea2 A B C < b * c := by
  have hid : triangleArea2 A B C = |inner ℝ (A - B) (rot90 (A - C))| := by
    rw [fin_two_inner', triangleArea2_def, rot90_def]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← abs_neg]; congr 1; ring
  rw [hid]
  have hle : |inner ℝ (A - B) (rot90 (A - C))| ≤ c * b :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_rot90, ← hc, ← hb])
  rw [mul_comm] at hle; refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hAB_r : inner ℝ (A - B) (rot90 (A - C)) ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hid; linarith only [hΔ_pos, hid]
  have horth_colin : inner ℝ (A - B) (A - C) = 0 := by
    have hid2 : (inner ℝ (A - B) (A - C)) ^ 2 + (inner ℝ (A - B) (rot90 (A - C))) ^ 2 =
        (c * b) ^ 2 := by
      rw [hb, hc, mul_pow, fin_two_inner', fin_two_inner', fin_two_norm_sq', fin_two_norm_sq',
        rot90_def]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hsq1 : (inner ℝ (A - B) (rot90 (A - C))) ^ 2 = (b * c) ^ 2 := by rw [← sq_abs, heq]
    nlinarith [sq_nonneg (inner ℝ (A - B) (A - C))]
  have hpyth : a ^ 2 = b ^ 2 + c ^ 2 := by
    rw [ha, hb, hc, show B - C = (A - C) - (A - B) by abel,
      norm_sub_sq_real, real_inner_comm, horth_colin]; ring
  have hab_sq : a ^ 2 ≤ b ^ 2 := by nlinarith [ha_pos, hb_pos]
  linarith only [hpyth, hab_sq, sq_pos_of_pos hc_pos]

private lemma triangle_refined_eq_iff {Δ b c : ℝ} (hΔ : 0 < Δ) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≤ c) (hΔ_bc : Δ < b * c) :
    (Real.sqrt (c ^ 2 - (Δ / b) ^ 2) = Real.sqrt (c ^ 2 - (Δ / c) ^ 2) ∧
      (c / (Δ / b)) * Real.sqrt (c ^ 2 - (Δ / b) ^ 2) =
        (c / (Δ / c)) * Real.sqrt (c ^ 2 - (Δ / c) ^ 2)) ↔ b = c := by
  constructor
  · rintro ⟨hMw, _⟩
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hMw
    have hhb_lt : Δ / b < c := (div_lt_iff₀ hb).mpr (mul_comm b c ▸ hΔ_bc)
    have hhc_lt : Δ / c < c :=
      (div_lt_iff₀ hc).mpr (hΔ_bc.trans_le (mul_le_mul_of_nonneg_right hbc hc.le))
    rw [Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr
        (by rw [abs_of_pos (div_pos hΔ hb), abs_of_pos hc]; exact hhb_lt.le))),
      Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr
        (by rw [abs_of_pos (div_pos hΔ hc), abs_of_pos hc]; exact hhc_lt.le)))] at hsq
    have hdiv_eq : Δ / b = Δ / c :=
      (sq_eq_sq₀ (div_pos hΔ hb).le (div_pos hΔ hc).le).mp (by linarith only [hsq])
    rwa [div_eq_inv_mul, div_eq_inv_mul, mul_left_inj' hΔ.ne', inv_inj] at hdiv_eq
  · intro h; subst h; exact ⟨rfl, rfl⟩

private lemma triangle_maxDiam_eq {A B C : EuclideanSpace ℝ (Fin 2)}
    (hab : ‖B - C‖ ≤ ‖A - C‖) (hbc : ‖A - C‖ ≤ ‖A - B‖) (hc_pos : 0 < ‖A - B‖) :
    maxDiam (triangleBody A B C) = ‖A - B‖ := by
  let K := triangleBody A B C
  let v_hat : EuclideanSpace ℝ (Fin 2) := ‖A - B‖⁻¹ • (A - B)
  have hv : v_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      inv_mul_cancel₀ hc_pos.ne']
  have hw_le_c : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, dirWidth K w ≤ ‖A - B‖ := by
    intro w hw; have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    rw [triangleBody_dirWidth]
    refine max_le ((abs_real_inner_le_norm _ _).trans (by rw [hw_norm, mul_one])) (max_le
      ((abs_real_inner_le_norm _ _).trans (by rw [hw_norm, mul_one]; exact hab.trans hbc))
      ((abs_real_inner_le_norm _ _).trans (by rw [hw_norm, mul_one]; exact hbc)))
  rw [maxDiam_eq_sSup_dirWidth]
  refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨v_hat, hv⟩)
    (by rintro _ ⟨w, hw, rfl⟩; exact hw_le_c w hw)) ?_
  have hv_w : dirWidth K v_hat = ‖A - B‖ := by
    rw [triangleBody_dirWidth]
    have hAB_v : |inner ℝ (A - B) v_hat| = ‖A - B‖ := by
      dsimp [v_hat]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
        abs_of_pos (mul_pos (inv_pos.mpr hc_pos) (sq_pos_of_pos hc_pos))]
      field_simp [hc_pos.ne']
    rw [hAB_v]; refine le_antisymm (max_le le_rfl (max_le
      ((abs_real_inner_le_norm _ _).trans
        (by rw [mem_sphere_zero_iff_norm.mp hv, mul_one]; exact hab.trans hbc))
      ((abs_real_inner_le_norm _ _).trans
        (by rw [mem_sphere_zero_iff_norm.mp hv, mul_one]; exact hbc)))) (le_max_left _ _)
  rw [← hv_w]
  exact le_csSup ⟨‖A - B‖, by rintro _ ⟨w, hw, rfl⟩; exact hw_le_c w hw⟩ ⟨v_hat, hv, rfl⟩

private lemma triangle_thickness_eq {A B C : EuclideanSpace ℝ (Fin 2)}
    (hab : ‖B - C‖ ≤ ‖A - C‖) (hbc : ‖A - C‖ ≤ ‖A - B‖)
    (hc_pos : 0 < ‖A - B‖) (hΔ_pos : 0 < triangleArea2 A B C) :
    thickness (triangleBody A B C) = triangleHeight A B C ‖A - B‖ := by
  let K := triangleBody A B C
  let n_c : EuclideanSpace ℝ (Fin 2) := ‖A - B‖⁻¹ • rot90 (A - B)
  have hnc : n_c ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      norm_rot90, inv_mul_cancel₀ hc_pos.ne']
  have hnc_w : dirWidth K n_c = triangleHeight A B C ‖A - B‖ := by
    rw [triangleBody_dirWidth]
    have hBC_AB : inner ℝ (B - C) (rot90 (A - B)) = inner ℝ (B - C) (rot90 (A - C)) := by
      rw [fin_two_inner', fin_two_inner', rot90_def, rot90_def]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hAC_AB : inner ℝ (A - C) (rot90 (A - B)) = inner ℝ (B - C) (rot90 (A - C)) := by
      rw [fin_two_inner', fin_two_inner', rot90_def, rot90_def]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    dsimp [n_c]; rw [triangleHeight_def]
    rw [real_inner_smul_right, inner_rot90_self, mul_zero, abs_zero, real_inner_smul_right,
      abs_mul, abs_of_pos (inv_pos.mpr hc_pos), hBC_AB, abs_inner_rot90_eq_area2, div_eq_inv_mul,
      real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hc_pos), hAC_AB,
      abs_inner_rot90_eq_area2, max_self]
    exact max_eq_right (mul_nonneg (inv_nonneg.mpr hc_pos.le) hΔ_pos.le)
  refine le_antisymm ((thickness_le_dirWidth K hnc).trans_eq hnc_w) ?_
  rw [thickness_def]; refine le_csInf (Set.Nonempty.image _ ⟨n_c, hnc⟩) ?_; rintro _ ⟨w, hw, rfl⟩
  obtain ⟨P₁, P₂, P₃, hset, h12, h23, harea, hside⟩ := exists_perm_ordered_inner A B C w
  have h12_le : ‖P₁ - P₂‖ ≤ ‖A - B‖ := by
    rcases hside with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
      rw [h] <;> linarith only [hab, hbc]
  have h32_le : ‖P₃ - P₂‖ ≤ ‖A - B‖ := by
    rw [norm_sub_rev]
    rcases hside with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
      rw [h] <;> linarith only [hab, hbc]
  have hle := triangle_width_ge_height_of_ordered hw h12 h23 hc_pos h12_le h32_le
  rw [harea] at hle; rw [triangleHeight_def]; refine hle.trans ?_
  change inner ℝ (P₃ - P₁) w ≤ dirWidth (triangleBody A B C) w
  rw [triangleBody_perm hset.symm, triangleBody_dirWidth, inner_sub_left]
  rw [show inner ℝ P₃ w - inner ℝ P₁ w = |inner ℝ (P₁ - P₃) w| by
    rw [inner_sub_left, abs_sub_comm, abs_of_nonneg (by linarith only [h12, h23])]]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Example 17** (`arXiv:2406.12537`, Section 4.3, Example `\label{triangle}`, lines 751–770):
for a non-degenerate planar triangle $K = \triangle ABC$ with side lengths
$a = \|B - C\| \le b = \|A - C\| \le c = \|A - B\|$ and heights $h_a, h_b, h_c$,
* $\delta_K = c$, $\omega_K = h_c$, $M_K = \sqrt{c^2 - h_c^2}$,
  $N_K = \frac{c}{h_c}\sqrt{c^2 - h_c^2}$;
* $\hat{M}_K = \sqrt{c^2 - h_b^2}$, $\hat{N}_K = \frac{c}{h_b}\sqrt{c^2 - h_b^2}$;
* $\sup_{u \ne \pm v \in S^1} \Delta w_K(u, v) = \hat{M}_K$ and
  $\sup_{u \ne \pm v \in S^1} \Delta d_K(u, v) = \hat{N}_K$;
* along the geodesic arc $\gamma$ joining $\hat{u}$ (unit normal to side $AC$) and
  $\hat{v}$ (unit tangent to side $AB$) with $\langle \hat{u}, \hat{v}\rangle \ge 0$,
  $$\lim_{\gamma \ni u', u'' \to \hat{u}} \Delta w_K(u', u'') = \hat{M}_K, \qquad
    \lim_{\gamma \ni v', v'' \to \hat{v}} \Delta d_K(v', v'') = \hat{N}_K;$$
* $(\hat{M}_K = M_K \wedge \hat{N}_K = N_K) \iff b = c$. -/
theorem triangle_example {A B C : EuclideanSpace ℝ (Fin 2)}
    (hAff : AffineIndependent ℝ ![A, B, C])
    (hab : ‖B - C‖ ≤ ‖A - C‖) (hbc : ‖A - C‖ ≤ ‖A - B‖) :
    let K := triangleBody A B C
    let b := ‖A - C‖; let c := ‖A - B‖
    let h_b := triangleHeight A B C b; let h_c := triangleHeight A B C c
    let v_hat : EuclideanSpace ℝ (Fin 2) := c⁻¹ • (A - B)
    let n_b : EuclideanSpace ℝ (Fin 2) := b⁻¹ • rot90 (A - C)
    let u_hat : EuclideanSpace ℝ (Fin 2) := if 0 ≤ inner ℝ n_b v_hat then n_b else -n_b
    ∃ (hu : u_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (hv : v_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      inner ℝ (A - C) u_hat = 0 ∧ 0 ≤ inner ℝ u_hat v_hat ∧ maxDiam K = c ∧ thickness K = h_c ∧
      widthLipConst K = Real.sqrt (c ^ 2 - h_c ^ 2) ∧
      diamLipConst K = (c / h_c) * Real.sqrt (c ^ 2 - h_c ^ 2) ∧
      refinedWidthLipConst K = Real.sqrt (c ^ 2 - h_b ^ 2) ∧
      refinedDiamLipConst K = (c / h_b) * Real.sqrt (c ^ 2 - h_b ^ 2) ∧
      sSup {r : ℝ | ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, u ≠ v ∧ u ≠ -v ∧
        r = deltaWidth K u v} = Real.sqrt (c ^ 2 - h_b ^ 2) ∧
      sSup {r : ℝ | ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, u ≠ v ∧ u ≠ -v ∧
        r = deltaDiam K u v} = (c / h_b) * Real.sqrt (c ^ 2 - h_b ^ 2) ∧
      Tendsto (fun p : ℝ × ℝ ↦
          deltaWidth K (Metric.slerp ⟨u_hat, hu⟩ ⟨v_hat, hv⟩ p.1 : EuclideanSpace ℝ (Fin 2))
            (Metric.slerp ⟨u_hat, hu⟩ ⟨v_hat, hv⟩ p.2 : EuclideanSpace ℝ (Fin 2)))
        (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
        (nhds (Real.sqrt (c ^ 2 - h_b ^ 2))) ∧
      Tendsto (fun p : ℝ × ℝ ↦
          deltaDiam K (Metric.slerp ⟨v_hat, hv⟩ ⟨u_hat, hu⟩ p.1 : EuclideanSpace ℝ (Fin 2))
            (Metric.slerp ⟨v_hat, hv⟩ ⟨u_hat, hu⟩ p.2 : EuclideanSpace ℝ (Fin 2)))
        (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2})
        (nhds ((c / h_b) * Real.sqrt (c ^ 2 - h_b ^ 2))) ∧
      ((refinedWidthLipConst K = widthLipConst K ∧
        refinedDiamLipConst K = diamLipConst K) ↔ b = c) := by
  intro K b c h_b h_c v_hat n_b u_hat
  let a := ‖B - C‖
  have hΔ_pos : 0 < triangleArea2 A B C := triangleArea2_pos_of_affineIndependent hAff
  have ha_pos : 0 < a :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hAff.injective.ne (by decide : (1 : Fin 3) ≠ 2)))
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have hc_pos : 0 < c := hb_pos.trans_le hbc
  have hv : v_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      inv_mul_cancel₀ hc_pos.ne']
  have hnb : n_b ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
      norm_rot90, inv_mul_cancel₀ hb_pos.ne']
  have hu : u_hat ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    dsimp [u_hat]; split_ifs
    · exact hnb
    · simpa [mem_sphere_zero_iff_norm] using hnb
  have hu_orth_AC : inner ℝ (A - C) u_hat = 0 := by
    dsimp [u_hat, n_b]; split_ifs
    · rw [real_inner_smul_right, inner_rot90_self, mul_zero]
    · rw [inner_neg_right, real_inner_smul_right, inner_rot90_self, mul_zero, neg_zero]
  have huv_nn : 0 ≤ inner ℝ u_hat v_hat := by
    dsimp [u_hat]; split_ifs with h
    · exact h
    · push Not at h; rw [inner_neg_left]; linarith only [h]
  have hδ_eq : maxDiam K = c := triangle_maxDiam_eq hab hbc hc_pos
  have hω_eq : thickness K = h_c := triangle_thickness_eq hab hbc hc_pos hΔ_pos
  have hM_eq : widthLipConst K = Real.sqrt (c ^ 2 - h_c ^ 2) := by
    rw [widthLipConst_def, hδ_eq, hω_eq]
  have hN_eq : diamLipConst K = (c / h_c) * Real.sqrt (c ^ 2 - h_c ^ 2) := by
    rw [diamLipConst_def, hδ_eq, hω_eq]
  have hΔ_le_bc : triangleArea2 A B C < b * c :=
    triangle_area_lt_mul_sides rfl rfl rfl ha_pos hb_pos hc_pos hab hΔ_pos
  have hhb_lt_c : h_b < c := by
    dsimp [h_b]; rw [triangleHeight_def, div_lt_iff₀ hb_pos]; linarith only [hΔ_le_bc]
  have hhb_pos : 0 < h_b := by dsimp [h_b]; rw [triangleHeight_def]; exact div_pos hΔ_pos hb_pos
  have hhc_pos : 0 < triangleArea2 A B C / c := div_pos hΔ_pos hc_pos
  have hhb_eq : h_b = triangleArea2 A B C / b := triangleHeight_def A B C b
  have hω_eq' : thickness K = triangleArea2 A B C / c :=
    hω_eq.trans (triangleHeight_def A B C c)
  have hBC_uhat : |inner ℝ (B - C) u_hat| = h_b := by
    dsimp [u_hat, n_b, h_b]; rw [triangleHeight_def]
    split_ifs <;> simp only [inner_neg_right, abs_neg,
      real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hb_pos),
      abs_inner_rot90_eq_area2, div_eq_inv_mul]
  have hAB_uhat : |inner ℝ (A - B) u_hat| = h_b := by
    rw [show A - B = (A - C) - (B - C) by abel, inner_sub_left, hu_orth_AC,
      zero_sub (inner ℝ (B - C) u_hat), abs_neg, hBC_uhat]
  have hAB_u_eq : inner ℝ (A - B) u_hat = h_b := by
    have h1 : 0 ≤ c⁻¹ * inner ℝ (A - B) u_hat := by
      rw [← real_inner_smul_left, real_inner_comm]; exact huv_nn
    rw [← abs_of_nonneg (nonneg_of_mul_nonneg_right h1 (inv_pos.mpr hc_pos)), hAB_uhat]
  have huv_inner_eq : inner ℝ u_hat v_hat = h_b / c := by
    rw [real_inner_comm]; dsimp [v_hat]; rw [real_inner_smul_left, hAB_u_eq, div_eq_inv_mul]
  have huv_pos : 0 < inner ℝ u_hat v_hat := by rw [huv_inner_eq]; exact div_pos hhb_pos hc_pos
  have huv_lt1 : inner ℝ u_hat v_hat < 1 := by rw [huv_inner_eq, div_lt_one hc_pos]; exact hhb_lt_c
  let us : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨u_hat, hu⟩
  let vs : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨v_hat, hv⟩
  have hus_ne_vs : us ≠ vs := fun h ↦ by
    have h2 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      inner ℝ (z : EuclideanSpace ℝ (Fin 2)) v_hat) h
    dsimp only [us, vs] at h2
    rw [(real_inner_self_eq_norm_sq v_hat).trans
      (by rw [mem_sphere_zero_iff_norm.mp hv, one_pow])] at h2; linarith only [huv_lt1, h2]
  have hus_ne_neg_vs : us ≠ -vs := fun h ↦ by
    have h1 := (Metric.inner_unitSphere_eq_neg_one_iff us vs).2 h
    change inner ℝ u_hat v_hat = -1 at h1; linarith only [huv_pos, h1]
  set θ : ℝ := Real.arccos (inner ℝ u_hat v_hat)
  have hθ_pos : 0 < θ := lt_of_le_of_ne (Real.arccos_nonneg _)
    (Ne.symm (mt (Metric.arccos_inner_eq_zero_iff us vs).1 hus_ne_vs))
  have hθ_lt_pi : θ < Real.pi := Real.arccos_lt_pi.mpr (by linarith only [huv_pos, Real.pi_pos])
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hcosθ : Real.cos θ = h_b / c := by
    rw [Real.cos_arccos (by linarith only [huv_pos]) (by linarith only [huv_lt1]), huv_inner_eq]
  have hsinθ_eq : Real.sin θ = Real.sqrt (c ^ 2 - h_b ^ 2) / c := by
    have h1 := Real.sin_sq_add_cos_sq θ; rw [hcosθ] at h1
    have hsq : Real.sin θ ^ 2 = (Real.sqrt (c ^ 2 - h_b ^ 2) / c) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by nlinarith)]; field_simp [hc_pos.ne'] at h1 ⊢; linarith only [h1]
    nlinarith [hsinθ_pos, div_nonneg (Real.sqrt_nonneg (c ^ 2 - h_b ^ 2)) hc_pos.le]
  have hhatM_eq : refinedWidthLipConst K = Real.sqrt (c ^ 2 - h_b ^ 2) :=
    triangle_example_refinedWidthLipConst hab hbc rfl rfl hhb_eq hΔ_pos hΔ_le_bc hhb_pos hhc_pos hu
      hu_orth_AC hAB_u_eq hBC_uhat hδ_eq hω_eq'
  have hsSup_w : sSup {r : ℝ | ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, u ≠ v ∧ u ≠ -v ∧
      r = deltaWidth K u v} = Real.sqrt (c ^ 2 - h_b ^ 2) := by
    rw [sSup_deltaWidth_eq_regWidthLipConst (triangleBody_isPolytope A B C),
      regWidthLipConst_eq_refinedWidthLipConst (triangleBody_isPolytope A B C), hhatM_eq]
  have hAC_vhat_pos : 0 < inner ℝ (A - C) v_hat := by
    have hpyth : a ^ 2 = b ^ 2 + c ^ 2 - 2 * inner ℝ (A - C) (A - B) := by
      dsimp [a, b, c]
      rw [show B - C = (A - C) - (A - B) by abel, norm_sub_sq_real, real_inner_comm]; ring
    have hab_sq : a ^ 2 ≤ b ^ 2 := by dsimp [a, b]; nlinarith [ha_pos]
    dsimp [v_hat]; rw [real_inner_smul_right]; exact mul_pos (inv_pos.mpr hc_pos)
      (by linarith only [hpyth, sub_nonneg.mpr hab_sq, sq_pos_of_pos hc_pos])
  have hCB_uhat_pos : 0 < inner ℝ (C - B) u_hat := by
    rw [show C - B = (A - B) - (A - C) by abel, inner_sub_left, hu_orth_AC, sub_zero, hAB_u_eq]
    exact hhb_pos
  obtain ⟨hhatN_eq, hsSup_d⟩ := triangle_example_refinedDiamLipConst_and_sSup hAff rfl rfl rfl
    hab hbc hb_pos hc_pos hhb_pos hhc_pos hhb_eq hΔ_pos hΔ_le_bc rfl hu hv hu_orth_AC
    hAC_vhat_pos hAB_u_eq huv_inner_eq hus_ne_vs hus_ne_neg_vs rfl hθ_pos hθ_lt_pi
    hsinθ_pos hcosθ hsinθ_eq hδ_eq hω_eq'
  exact ⟨hu, hv, hu_orth_AC, huv_nn, hδ_eq, hω_eq, hM_eq, hN_eq, hhatM_eq, hhatN_eq, hsSup_w,
    hsSup_d,
    triangle_example_width_limit hc_pos rfl hu hv hu_orth_AC hAC_vhat_pos (hAB_u_eq ▸ hhb_pos)
      hCB_uhat_pos huv_pos hus_ne_vs hus_ne_neg_vs rfl hθ_pos hθ_lt_pi hsinθ_pos hsinθ_eq,
    triangle_example_diam_limit hAff rfl rfl rfl hb_pos hc_pos hhb_pos rfl hu hv hu_orth_AC
      hAC_vhat_pos hAB_u_eq huv_inner_eq hus_ne_vs hus_ne_neg_vs rfl hθ_pos hθ_lt_pi
      hsinθ_pos hcosθ hsinθ_eq,
    by
      rw [hhatM_eq, hhatN_eq, hM_eq, hN_eq, hhb_eq]
      dsimp [h_c]; rw [triangleHeight_def]
      exact triangle_refined_eq_iff hΔ_pos hb_pos hc_pos hbc hΔ_le_bc⟩

end TriangleExampleMain

end Papers.arxiv_2406_12537
