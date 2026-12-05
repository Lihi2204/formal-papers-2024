module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2407_17210.PlanarFamilies

/-!
# Small Configurations, Triangle-to-Line Maps, and Convex Position

Formalization of Section 2 small-configuration geometry, triangle-interior vs. square and collinear
triple comparison, dimension non-invariance, and convex-position equivalence with regular polygons
from Carles Cardó, *Convex hull lattices point generated* (`arXiv:2407.17210v1`).

## Main declarations

* `stdI02`, `stdSquare`, `stdTetrahedron`: canonical 4-point realizations ($I_{0,2}$, unit square,
  and 3D tetrahedron).
* `not_configEquiv_triangle_interior_convex`, `example_triangle_interior_not_equiv_square`,
  `no_surjective_configHom_triangle_to_collinear`, `triToColWeakHom`,
  `example_triangle_to_collinear_weakConfigHom`, `example_triangle_to_collinear_not_configHom`:
  Section 2 triangle-with-interior-point non-equivalence and weak vs. strict morphism analysis.
* `rchOperator_eq_self_of_inConvexPosition`, `relExtremePoints_eq_self_of_inConvexPosition`,
  `configEquiv_of_inConvexPosition`, `tetrahedron_equiv_convex_quadrilateral`,
  `regularPolygonVertices`, `configEquiv_regularPolygon_of_inConvexPosition`: convex-position
  equivalence and dimension non-invariance.

## Source correspondence

* Section 2 (L133–145): `example_triangle_interior_not_equiv_square`,
  `no_surjective_configHom_triangle_to_collinear`, `example_triangle_to_collinear_weakConfigHom`,
  `tetrahedron_equiv_convex_quadrilateral`, `configEquiv_regularPolygon_of_inConvexPosition`.

## Formalization Notes

See `README.md#formalization-notes` for the distinction between `WeakConfigHom` and strict
`ConfigHom` on the map from a triangle with an interior point onto three collinear points.
-/

public section

namespace Papers.arxiv_2407_17210

open Set

section Helpers

private def coordCL (d : ℕ) (i : Fin d) : EuclideanSpaceDim d →ₗ[ℝ] ℝ :=
  { toFun := (· i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private lemma coordCL_apply (d : ℕ) (i : Fin d) (v : EuclideanSpaceDim d) :
    coordCL d i v = v i :=
  rfl

private def det2Plane (a b c : EuclideanPlane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma collinear_triple_iff_det2_eq_zero {a b c : EuclideanPlane} :
    Collinear ℝ ({a, b, c} : Set EuclideanPlane) ↔ det2Plane a b c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, hv⟩ := (collinear_iff_of_mem (mem_insert _ _)).mp h
    obtain ⟨r₁, hr₁⟩ := hv b (by simp)
    obtain ⟨r₂, hr₂⟩ := hv c (by simp)
    have h1 := congrArg (fun u : EuclideanPlane ↦ (u 0, u 1)) hr₁
    have h2 := congrArg (fun u : EuclideanPlane ↦ (u 0, u 1)) hr₂
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Prod.mk.injEq] at h1 h2
    simp only [det2Plane, h1.1, h1.2, h2.1, h2.2]
    ring
  · rw [collinear_iff_of_mem (mem_insert a _)]
    by_cases hab : a = b
    · refine ⟨c -ᵥ a, ?_⟩
      rintro z (rfl | rfl | hzc)
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hab]⟩
      · exact ⟨1, by rw [mem_singleton_iff] at hzc; simp [hzc]⟩
    · refine ⟨b -ᵥ a, ?_⟩
      have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by_contra fun h0 ↦ hab (PiLp.ext fun k ↦ by
        push Not at h0
        fin_cases k <;> exact (sub_eq_zero.mp (by tauto)).symm)
      have hd : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := h
      rintro z (rfl | rfl | hzc)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · rw [mem_singleton_iff] at hzc
        rw [hzc]
        rcases hne with h0 | h1
        · exact ⟨(c 0 - a 0) / (b 0 - a 0), PiLp.ext fun k ↦ by
            fin_cases k <;> simp [vadd_eq_add] <;> field_simp <;> linarith [hd]⟩
        · exact ⟨(c 1 - a 1) / (b 1 - a 1), PiLp.ext fun k ↦ by
            fin_cases k <;> simp [vadd_eq_add] <;> field_simp <;> linarith [hd]⟩

private lemma notMem_convexHull_of_linear_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) {S : Set E} {p : E} {c : ℝ} (hS : ∀ q ∈ S, ℓ q ≤ c) (hp : c < ℓ p) :
    p ∉ convexHull ℝ S := fun h ↦
  hp.not_ge (convexHull_min (fun q hq ↦ hS q hq) ((convex_Iic c).linear_preimage ℓ) h)

private lemma inConvexPosition_of_sep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (v : Fin n → E) (ℓ : Fin n → E →ₗ[ℝ] ℝ) (c : Fin n → ℝ)
    (hsep : ∀ i j : Fin n, i ≠ j → ℓ i (v j) ≤ c i) (hlt : ∀ i, c i < ℓ i (v i)) :
    InConvexPosition (Set.range v) := inConvexPosition_iff.mpr (by
  rintro _ ⟨i, rfl⟩
  exact notMem_convexHull_of_linear_lt (ℓ i)
    (fun _ ⟨⟨j, hj⟩, hne⟩ ↦ hj ▸ hsep i j fun h ↦ hne (hj ▸ congrArg v h.symm)) (hlt i))

private lemma sbtw_plane012 : Sbtw ℝ (planePt 0 0) (planePt 1 0) (planePt 2 0) :=
  ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
    PiLp.ext fun k ↦ by fin_cases k <;> simp [AffineMap.lineMap_apply_module]⟩,
    by simp [planePt_ext_iff], by simp [planePt_ext_iff]⟩

private lemma range_fin3 {E : Type*} (v : Fin 3 → E) : Set.range v = {v 0, v 1, v 2} := by
  ext z
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
    by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

private lemma range_fin4 {E : Type*} (v : Fin 4 → E) :
    Set.range v = {v 0, v 1, v 2, v 3} := by
  ext z
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
    by rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]⟩

private lemma exists_weights_fin_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (v : Fin n → E) {S : Set E} (hS : S ⊆ Set.range v) {x : E}
    (hx : x ∈ convexHull ℝ S) : ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ i, v i ∉ S → w i = 0) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  obtain ⟨ι, _, w₀, z₀, hw₀, hsum₀, hz₀, hcomb₀⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let idx : ι → Fin n := fun k ↦ Classical.choose (hS (hz₀ k))
  have hidx : ∀ k, v (idx k) = z₀ k := fun k ↦ Classical.choose_spec (hS (hz₀ k))
  refine ⟨fun i ↦ ∑ k with idx k = i, w₀ k, fun _ ↦ Finset.sum_nonneg fun k _ ↦ hw₀ k,
    fun i hi ↦ Finset.sum_eq_zero fun k hk ↦
      absurd ((Finset.mem_filter.mp hk).2 ▸ hidx k ▸ hz₀ k) hi,
    by rw [Finset.sum_fiberwise, hsum₀], ?_⟩
  simp_rw [Finset.sum_smul]
  have hc (i : Fin n) :
      ∑ k with idx k = i, w₀ k • v i = ∑ k with idx k = i, w₀ k • z₀ k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [← (Finset.mem_filter.mp hk).2, hidx k]
  simp_rw [hc]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), hcomb₀]

private lemma eq_of_affineIndependent_fin3 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : Fin 3 → E} (hnc : ¬ Collinear ℝ (Set.range v)) {w₁ w₂ : Fin 3 → ℝ}
    (hsum : ∑ i, w₁ i = ∑ i, w₂ i) (heq : ∑ i, w₁ i • v i = ∑ i, w₂ i • v i) : w₁ = w₂ := by
  rw [range_fin3] at hnc
  have hind : AffineIndependent ℝ v :=
    (show v = ![v 0, v 1, v 2] from by ext i; fin_cases i <;> rfl) ▸
      affineIndependent_iff_not_collinear_set.mpr hnc
  exact funext fun i ↦ hind.eq_of_sum_eq_sum hsum heq i (Finset.mem_univ i)

private lemma rchOperator_pair_eq_of_inGeneralPosition {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX : InGeneralPosition X) (p q : X) :
    rchOperator X ({p, q} : Set X) = {p, q} := by
  refine Subset.antisymm (fun r hr ↦ ?_) ((rchOperator X).le_closure _)
  rw [mem_rchOperator_iff, image_pair, convexHull_pair] at hr
  by_contra hrpq
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hrpq
  rcases eq_or_ne p q with rfl | hpq
  · rw [segment_same] at hr; exact hrpq.1 (Subtype.ext hr)
  · rw [inGeneralPosition_iff_forall_triple] at hX
    exact hX p.2 q.2 r.2 (Subtype.coe_injective.ne hpq)
      (Subtype.coe_injective.ne (Ne.symm hrpq.2)) (Subtype.coe_injective.ne (Ne.symm hrpq.1))
      ((mem_segment_iff_wbtw.mp hr).collinear.subset (by rintro _ (rfl | rfl | rfl) <;> simp))

private lemma rchOperator_insert_triangle_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : Fin 3 → E} (hnc : ¬ Collinear ℝ (Set.range v)) {d : E} {w : Fin 3 → ℝ}
    (hwpos : ∀ i, 0 < w i) (hwsum : ∑ i, w i = 1) (hwd : ∑ i, w i • v i = d)
    (X : Set E) (hX : X = insert d (Set.range v)) (A : Set X) (p : X) :
    p ∈ rchOperator X A ↔ p ∈ A ∨ (p.1 = d ∧ ∀ i : Fin 3, v i ∈ Subtype.val '' A) := by
  classical
  refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun ha ↦ (rchOperator X).le_closure A ha)
    fun ⟨hpd, hmem⟩ ↦ mem_rchOperator_iff.mpr (hpd.symm ▸ hwd ▸
      mem_convexHull_of_exists_fintype w v (fun i ↦ (hwpos i).le) hwsum hmem rfl)⟩
  by_cases hpA : p ∈ A
  · exact Or.inl hpA
  right
  rw [mem_rchOperator_iff] at hp
  let v4 : Fin 4 → E := Fin.cases d v
  have hrange : Subtype.val '' A ⊆ Set.range v4 := fun _ ⟨q, _, hq⟩ ↦ hq ▸ by
    rcases (hX ▸ q.2 : q.1 ∈ insert d (Set.range v)) with hqd | ⟨i, hi⟩
    exacts [⟨0, hqd.symm⟩, ⟨i.succ, hi⟩]
  obtain ⟨w', hw'0, hw'_out, hw'sum, hw'p⟩ := exists_weights_fin_of_mem_convexHull v4 hrange hp
  let u : Fin 3 → ℝ := fun i ↦ w' i.succ + w' 0 * w i
  rw [Fin.sum_univ_succ] at hw'sum hw'p
  have hu_sum : ∑ i, u i = 1 := by
    simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, hwsum, mul_one]; linarith
  have hup : ∑ i, u i • v i = p.1 := by
    simp only [u, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hwd]
    simpa [v4, add_comm] using hw'p
  have hpd : p.1 = d := by
    rcases (hX ▸ p.2 : p.1 ∈ insert d (Set.range v)) with h | ⟨j, hj⟩
    · exact h
    exfalso
    have hwj : w' j.succ = 0 :=
      hw'_out j.succ fun ⟨q, hqA, hqv⟩ ↦ hpA (Subtype.ext (hqv.trans hj) ▸ hqA)
    have heq := eq_of_affineIndependent_fin3 hnc
      (by simp [hu_sum, Finset.sum_ite_eq'] : ∑ i, u i = ∑ i : Fin 3, if i = j then 1 else 0)
      (hup.trans (by rw [← hj]; simp))
    have hj1 : w' 0 * w j = 1 := by simpa [u, hwj] using congrFun heq j
    have hi0 := congrFun heq (j + 1)
    have hne : j + 1 ≠ j := by fin_cases j <;> decide
    simp only [u, hne, ↓reduceIte] at hi0
    have hw0pos : 0 < w' 0 := lt_of_le_of_ne (hw'0 0) fun h0 ↦ by simp [← h0] at hj1
    linarith [hw'0 (j + 1).succ, mul_pos hw0pos (hwpos (j + 1))]
  have hw0' : w' 0 = 0 :=
    hw'_out 0 fun ⟨q, hqA, hqd⟩ ↦ hpA (Subtype.ext (hqd.trans hpd.symm) ▸ hqA)
  have heq := eq_of_affineIndependent_fin3 hnc (hu_sum.trans hwsum.symm)
    (hup.trans (hpd.trans hwd.symm))
  refine ⟨hpd, fun i ↦ by_contra fun hmiss ↦ (hwpos i).ne' ?_⟩
  simpa [u, hw'_out i.succ (by simpa [v4] using hmiss), hw0'] using (congrFun heq i).symm

private lemma seg_inter_singleton {z₀ z₂ s s' m : EuclideanPlane} {t u : ℝ} (hu : u ∈ Ioo 0 1)
    (hm1 : m = (1 - t) • z₀ + t • z₂) (hm2 : m = (1 - u) • s + u • s')
    (ht1 : m ∈ segment ℝ z₀ z₂) (hns : ¬ Collinear ℝ ({z₀, z₂, s} : Set EuclideanPlane)) :
    segment ℝ s s' ∩ segment ℝ z₀ z₂ = {m} := by
  ext q
  simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨u, ⟨hu.1.le, hu.2.le⟩, hm2.symm⟩,
    by simpa [segment_eq_image] using ht1⟩⟩
  rintro ⟨⟨β, _, hqβ⟩, ⟨α, _, hqα⟩⟩
  have hA : (β * (1 - t)) • z₀ + (β * t) • z₂ + (-β * (1 - u)) • s = (β * u) • s' := by
    have h := congrArg (β • ·) (hm1.symm.trans hm2)
    simp only [smul_add, smul_smul] at h
    rw [h, neg_mul, neg_smul]; abel
  have hB : (u * (1 - α)) • z₀ + (u * α) • z₂ + (-u * (1 - β)) • s = (β * u) • s' := by
    have h := congrArg (u • ·) (hqα.trans hqβ.symm)
    simp only [smul_add, smul_smul] at h
    rw [h, neg_mul, neg_smul, mul_comm u β]; abel
  have h2 := congrFun (eq_of_affineIndependent_fin3 (v := ![z₀, z₂, s])
    (w₁ := ![β * (1 - t), β * t, -β * (1 - u)]) (w₂ := ![u * (1 - α), u * α, -u * (1 - β)])
    (by rwa [range_fin3]) (by simp [Fin.sum_univ_three]; ring)
    (by simpa [Fin.sum_univ_three] using hA.trans hB.symm)) 2
  change -β * (1 - u) = -u * (1 - β) at h2
  rw [← hqβ, show β = u by linarith]
  exact hm2.symm

private lemma strictChain3_of_mem_Ioo {z₀ m z₂ : EuclideanPlane} (hzne : z₀ ≠ z₂)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hm : m = (1 - t) • z₀ + t • z₂) :
    IsStrictCollinearChain ![z₀, m, z₂] := (isStrictCollinearChain_iff _).mpr
  ⟨z₀, z₂ - z₀, ![0, t, 1], sub_ne_zero.mpr hzne.symm,
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith [ht.1, ht.2],
    fun i ↦ by fin_cases i; exacts [by simp, by simp [hm]; module, by simp]⟩

end Helpers

section CanonicalFourPointConfigs

private lemma isSubdiamond_zero_two_of_interior {a b c d : EuclideanPlane}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set EuclideanPlane)) {w₀ w₁ w₂ : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hwsum : w₀ + w₁ + w₂ = 1)
    (hwd : w₀ • a + w₁ • b + w₂ • c = d) :
    IsSubdiamondConfig 0 2 ({a, b, c, d} : Set EuclideanPlane) := by
  have hdet : det2Plane a b c ≠ 0 := mt collinear_triple_iff_det2_eq_zero.mpr hnc
  have hS01 : 0 < w₀ + w₁ := add_pos hw₀ hw₁
  let c₀ : EuclideanPlane := (w₀ / (w₀ + w₁)) • a + (w₁ / (w₀ + w₁)) • b
  have hda : det2Plane c₀ c a ≠ 0 := mul_ne_zero (div_pos hw₁ hS01).ne' hdet |> fun h ↦ by
    rwa [show det2Plane c₀ c a = (w₁ / (w₀ + w₁)) * det2Plane a b c by
      simp [det2Plane, c₀]; field_simp [hS01.ne']; ring]
  have hdb : det2Plane c₀ c b ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_pos hw₀ hS01).ne') hdet |> fun h ↦ by
      rwa [show det2Plane c₀ c b = -(w₀ / (w₀ + w₁)) * det2Plane a b c by
        simp [det2Plane, c₀]; field_simp [hS01.ne']; ring]
  have hdd : det2Plane a b d ≠ 0 := mul_ne_zero hw₂.ne' hdet |> fun h ↦ by
    rwa [show det2Plane a b d = w₂ * det2Plane a b c by
      rw [← hwd, show w₀ = 1 - w₁ - w₂ by linarith]; simp [det2Plane]; ring]
  have hdc₀ : det2Plane a b c₀ = 0 := by simp [det2Plane, c₀]; field_simp [hS01.ne']; ring
  have hc₀_not : c₀ ∉ ({a, b, c, d} : Set EuclideanPlane) := by
    rintro (h | h | h | h)
    exacts [hda (by rw [← h]; simp [det2Plane]), hdb (by rw [← h]; simp [det2Plane]),
      hda (by rw [← h]; simp [det2Plane]), hdd (by rw [← h]; exact hdc₀)]
  have hnc_a := mt collinear_triple_iff_det2_eq_zero.mp hda
  have hnc_b := mt collinear_triple_iff_det2_eq_zero.mp hdb
  have hm1 : d = (1 - w₂) • c₀ + w₂ • c := by
    rw [show 1 - w₂ = w₀ + w₁ by linarith]
    dsimp [c₀]; simp only [smul_add, smul_smul]
    rw [mul_div_cancel₀ _ hS01.ne', mul_div_cancel₀ _ hS01.ne', hwd]
  let z : Fin 3 → EuclideanPlane := ![c₀, d, c]
  have hm2_c₀ : c₀ = (1 - w₁ / (w₀ + w₁)) • a + (w₁ / (w₀ + w₁)) • b := by
    have hcoeff : 1 - w₁ / (w₀ + w₁) = w₀ / (w₀ + w₁) := by field_simp [hS01.ne']; ring
    rw [hcoeff]
  have hinter := seg_inter_singleton ⟨div_pos hw₁ hS01, by rw [div_lt_one hS01]; linarith⟩
    (t := 0) (by simp) hm2_c₀ (left_mem_segment _ _ _) hnc_a
  rw [isSubdiamondConfig_iff]
  refine ⟨insert c₀ {a, b, c, d}, c₀, isDiamondConfigWithCenter_iff.mpr
    ⟨by simp, z, a, b, strictChain3_of_mem_Ioo (fun h ↦ hc₀_not (Or.inr (Or.inr (Or.inl h))))
      ⟨hw₂, by linarith⟩ hm1, rfl, fun h ↦ hnc_a (h.subset (by
        rintro _ (rfl | rfl | rfl)
        exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨2, by simp [z]⟩, Or.inl rfl])),
      fun h ↦ hnc_b (h.subset (by
        rintro _ (rfl | rfl | rfl)
        exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨2, by simp [z]⟩, Or.inl rfl])),
      by simpa [z] using hinter, by rw [range_fin3 z]; ext q; simp [z]; tauto⟩,
    (insert_sdiff_self_of_notMem hc₀_not).symm⟩

/-- Canonical 4-point subdiamond configuration $I_{0,2}$: `{(0,0), (1,0), (0,1), (1/4, 1/4)}`. -/
noncomputable def stdI02 : Set EuclideanPlane :=
  {planePt 0 0, planePt 1 0, planePt 0 1, planePt (1 / 4) (1 / 4)}

lemma stdI02_def :
    stdI02 = {planePt 0 0, planePt 1 0, planePt 0 1, planePt (1 / 4) (1 / 4)} := by
  rw [stdI02]

lemma stdI02_finite : stdI02.Finite := by
  rw [stdI02_def]; simp

lemma stdI02_ncard : stdI02.ncard = 4 := by
  rw [stdI02_def, ncard_eq_four]
  refine ⟨planePt 0 0, planePt 1 0, planePt 0 1, planePt (1 / 4) (1 / 4),
    ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> simp [planePt_ext_iff]

lemma isSubdiamondConfig_stdI02 : IsSubdiamondConfig 0 2 stdI02 :=
  stdI02_def ▸ isSubdiamond_zero_two_of_interior
    (mt collinear_triple_iff_det2_eq_zero.mp (by simp [det2Plane]))
    (w₀ := 1 / 2) (w₁ := 1 / 4) (w₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (PiLp.ext fun k ↦ by fin_cases k <;> simp)

/-- Standard unit square `{(0,0), (1,0), (0,1), (1,1)}` in `EuclideanPlane`. -/
def stdSquare : Set EuclideanPlane :=
  {planePt 0 0, planePt 1 0, planePt 0 1, planePt 1 1}

lemma stdSquare_def : stdSquare = {planePt 0 0, planePt 1 0, planePt 0 1, planePt 1 1} := by
  rw [stdSquare]

lemma stdSquare_finite : stdSquare.Finite := by
  rw [stdSquare_def]; simp

lemma stdSquare_ncard : stdSquare.ncard = 4 := by
  rw [stdSquare_def, ncard_eq_four]
  refine ⟨planePt 0 0, planePt 1 0, planePt 0 1, planePt 1 1, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [planePt_ext_iff]

lemma inConvexPosition_stdSquare : InConvexPosition stdSquare := by
  have hr : Set.range ![planePt 0 0, planePt 1 0, planePt 0 1, planePt 1 1] = stdSquare := by
    rw [range_fin4, stdSquare_def]; rfl
  rw [← hr]
  exact inConvexPosition_of_sep _ ![-(coordCL 2 0 + coordCL 2 1), coordCL 2 0 - coordCL 2 1,
    coordCL 2 1 - coordCL 2 0, coordCL 2 0 + coordCL 2 1] ![-1, 0, 0, 1]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (fun i ↦ by fin_cases i <;> simp)

lemma isConfigOfDim_stdSquare : IsConfigOfDim 2 stdSquare := by
  rw [isConfigOfDim_iff, eq_top_iff]
  intro v _
  have h0 : planePt 0 0 ∈ affineSpan ℝ stdSquare :=
    subset_affineSpan ℝ _ (by rw [stdSquare_def]; simp)
  have hv : v = v 0 • (planePt 1 0 -ᵥ planePt 0 0) + v 1 • (planePt 0 1 -ᵥ planePt 0 0) :=
    PiLp.ext fun k ↦ by fin_cases k <;> simp
  rw [show v = v +ᵥ planePt 0 0 from PiLp.ext fun k ↦ by fin_cases k <;> simp]
  exact (affineSpan ℝ stdSquare).vadd_mem_of_mem_direction (hv ▸ Submodule.add_mem _
    (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ (by rw [stdSquare_def]; simp)) h0))
    (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ (by rw [stdSquare_def]; simp)) h0))) h0

/-- Standard 3D tetrahedron `{(0,0,0), (1,0,0), (0,1,0), (0,0,1)}` in `EuclideanSpaceDim 3`. -/
def stdTetrahedron : Set (EuclideanSpaceDim 3) :=
  {0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]}

lemma stdTetrahedron_def : stdTetrahedron = {0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]} := by
  rw [stdTetrahedron]

lemma stdTetrahedron_finite : stdTetrahedron.Finite := by
  rw [stdTetrahedron_def]; simp

lemma stdTetrahedron_ncard : stdTetrahedron.ncard = 4 := by
  rw [stdTetrahedron_def, ncard_eq_four]
  refine ⟨0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    intro h <;> have h' := congrArg (fun u : EuclideanSpaceDim 3 ↦ (u 0, u 1, u 2)) h <;> simp at h'

lemma inConvexPosition_stdTetrahedron : InConvexPosition stdTetrahedron := by
  have hr : Set.range ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] = stdTetrahedron := by
    rw [range_fin4, stdTetrahedron_def]; rfl
  rw [← hr]
  let c := coordCL 3
  exact inConvexPosition_of_sep _ ![-(c 0 + c 1 + c 2), c 0, c 1, c 2] ![-1, 0, 0, 0]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢)
    (fun i ↦ by fin_cases i <;> simp [c])

lemma isConfigOfDim_stdTetrahedron : IsConfigOfDim 3 stdTetrahedron := by
  rw [isConfigOfDim_iff, eq_top_iff]
  intro v _
  have h0 : (0 : EuclideanSpaceDim 3) ∈ affineSpan ℝ stdTetrahedron :=
    subset_affineSpan ℝ _ (by rw [stdTetrahedron_def]; simp)
  let e : Fin 3 → EuclideanSpaceDim 3 := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]
  have he (i : Fin 3) : e i -ᵥ 0 ∈ (affineSpan ℝ stdTetrahedron).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by
      fin_cases i <;> rw [stdTetrahedron_def] <;> simp [e])) h0
  have hv : v = ∑ i : Fin 3, v i • (e i -ᵥ (0 : EuclideanSpaceDim 3)) :=
    PiLp.ext fun k ↦ by fin_cases k <;> simp [Fin.sum_univ_three, e]
  rw [show v = v +ᵥ (0 : EuclideanSpaceDim 3) by simp]
  exact (affineSpan ℝ stdTetrahedron).vadd_mem_of_mem_direction
    (hv ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (he i)) h0

end CanonicalFourPointConfigs

section TriangleInteriorComparison

private lemma not_collinear_of_mem_interior_triangle {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u v w d : E}
    (hnc : ¬ Collinear ℝ ({u, v, w} : Set E))
    (hd : d ∈ interior (convexHull ℝ ({u, v, w} : Set E))) :
    ¬ Collinear ℝ ({u, v, d} : Set E) := fun hcol ↦ by
  have huv : u ≠ v := fun h ↦
    hnc ((collinear_pair ℝ u w).subset (by rintro _ (rfl | rfl | rfl) <;> simp [h]))
  obtain ⟨_, hv⟩ := (collinear_iff_of_mem (mem_insert u _)).mp hcol
  obtain ⟨r₁, hr₁⟩ := hv v (by simp)
  obtain ⟨r₂, hr₂⟩ := hv d (by simp)
  have hr₁0 : r₁ ≠ 0 := fun h ↦ huv (by simpa [h] using hr₁.symm)
  let s := r₂ / r₁
  have hduv : d = (1 - s) • u + s • v := by
    simp only [hr₂, hr₁, vadd_eq_add, smul_add, smul_smul, sub_smul, one_smul]
    rw [div_mul_cancel₀ _ hr₁0]; module
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hd)
  let δ := ε / (2 * (‖u - w‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hmem : d + δ • (u - w) ∈ convexHull ℝ ({u, v, w} : Set E) :=
    hball (Metric.mem_ball.mpr (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      calc δ * ‖u - w‖ < δ * (2 * (‖u - w‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg (u - w)]) hδ
        _ = ε := div_mul_cancel₀ ε (by positivity)))
  obtain ⟨α, hα0, _, hαsum, hαp⟩ := exists_weights_fin_of_mem_convexHull ![u, v, w]
    (by rintro _ (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]) hmem
  have heq : ∑ i, ![1 - s + δ, s, -δ] i • ![u, v, w] i = ∑ i, α i • ![u, v, w] i := by
    rw [hαp, Fin.sum_univ_three]; simp [hduv, smul_sub]; module
  have h2 := congrFun (eq_of_affineIndependent_fin3 (by rwa [range_fin3])
    (by simp [Fin.sum_univ_three, hαsum]; ring) heq) 2
  change -δ = α 2 at h2
  linarith [hα0 2]

private lemma inGeneralPosition_of_mem_interior_triangle {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c d : E}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set E))
    (hd : d ∈ interior (convexHull ℝ ({a, b, c} : Set E))) :
    d ∉ ({a, b, c} : Set E) ∧ InGeneralPosition ({a, b, c, d} : Set E) := by
  have hdab := not_collinear_of_mem_interior_triangle hnc hd
  have h1 : ({a, b, c} : Set E) = {a, c, b} := by ext; simp; tauto
  have h2 : ({a, b, c} : Set E) = {b, c, a} := by ext; simp; tauto
  have hdac := not_collinear_of_mem_interior_triangle (h1 ▸ hnc) (h1 ▸ hd)
  have hdbc := not_collinear_of_mem_interior_triangle (h2 ▸ hnc) (h2 ▸ hd)
  have hsub {u v : E} (hu : u ∈ ({a, b, c} : Set E)) (hv : v ∈ ({a, b, c} : Set E))
      (huv : u ≠ v) : ¬ Collinear ℝ ({u, v, d} : Set E) := fun hcol ↦ by
    have sw {x y z : E} (h : Collinear ℝ ({x, y, z} : Set E)) :
        Collinear ℝ ({y, x, z} : Set E) := h.subset (by rintro _ (rfl | rfl | rfl) <;> simp)
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    exacts [huv rfl, hdab hcol, hdac hcol, hdab (sw hcol), huv rfl, hdbc hcol,
      hdac (sw hcol), hdbc (sw hcol), huv rfl]
  have hmem3 {w : E} (hw : w ∈ ({a, b, c, d} : Set E)) (hwd : w ≠ d) :
      w ∈ ({a, b, c} : Set E) := by
    rcases hw with rfl | rfl | rfl | rfl <;> simp_all
  have hd_not : d ∉ ({a, b, c} : Set E) := by
    rintro (rfl | rfl | rfl)
    · exact hdab ((collinear_pair ℝ d b).subset (by rintro _ (rfl | rfl | rfl) <;> simp))
    · exact hdab ((collinear_pair ℝ a d).subset (by rintro _ (rfl | rfl | rfl) <;> simp))
    · exact hdac ((collinear_pair ℝ a d).subset (by rintro _ (rfl | rfl | rfl) <;> simp))
  refine ⟨hd_not, ?_⟩
  rw [inGeneralPosition_iff_forall_triple]
  intro x y z hx hy hz hxy hyz hxz hcol
  rcases eq_or_ne x d with rfl | hxd
  · exact hsub (hmem3 hy hxy.symm) (hmem3 hz hxz.symm) hyz
      (hcol.subset (by rintro _ (rfl | rfl | rfl) <;> simp))
  rcases eq_or_ne y d with rfl | hyd
  · exact hsub (hmem3 hx hxy) (hmem3 hz hyz.symm) hxz
      (hcol.subset (by rintro _ (rfl | rfl | rfl) <;> simp))
  rcases eq_or_ne z d with rfl | hzd
  · exact hsub (hmem3 hx hxz) (hmem3 hy hyz) hxy hcol
  have hsub3 : ({x, y, z} : Set E) ⊆ {a, b, c} := by
    rintro w (rfl | rfl | rfl)
    exacts [hmem3 hx hxd, hmem3 hy hyd, hmem3 hz hzd]
  have h3_eq : ({x, y, z} : Set E) = {a, b, c} := by
    refine eq_of_subset_of_ncard_le hsub3 ?_ (by simp)
    have hcard_abc : ({a, b, c} : Set E).ncard ≤ 3 :=
      (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans (by simp)))
    have hcard_xyz : ({x, y, z} : Set E).ncard = 3 := by
      rw [ncard_insert_of_notMem (by simp [hxy, hxz]), ncard_pair hyz]
    omega
  exact hnc (h3_eq ▸ hcol)

/-- A triangle with an interior point is not equivalent to any configuration in convex position. -/
theorem not_configEquiv_triangle_interior_convex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    {a b c d : E} (hnc : ¬ Collinear ℝ ({a, b, c} : Set E))
    (hd : d ∈ interior (convexHull ℝ ({a, b, c} : Set E)))
    {S : Set F} (hS : InConvexPosition S) : ¬ ConfigEquiv ({a, b, c, d} : Set E) S := by
  intro heq
  rw [configEquiv_def] at heq
  obtain ⟨f⟩ := heq
  have hc : InConvexPosition ({a, b, c, d} : Set E) := f.inConvexPosition_iff.mp hS
  have hd_not := (inGeneralPosition_of_mem_interior_triangle hnc hd).1
  have hsub : ({a, b, c} : Set E) ⊆ {a, b, c, d} \ {d} := by
    rintro w (rfl | rfl | rfl) <;> refine ⟨by simp, fun h ↦ hd_not (h ▸ by simp)⟩
  exact inConvexPosition_iff.mp hc d (by simp) (convexHull_mono hsub (interior_subset hd))

lemma interior_stdTriangle : planePt (1 / 4) (1 / 4) ∈
    interior (convexHull ℝ ({planePt 0 0, planePt 1 0, planePt 0 1} : Set EuclideanPlane)) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 8, by norm_num, fun p hp ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hp
  have hp0 := (PiLp.norm_apply_le (p - planePt (1 / 4) (1 / 4)) 0).trans_lt hp
  have hp1 := (PiLp.norm_apply_le (p - planePt (1 / 4) (1 / 4)) 1).trans_lt hp
  simp only [PiLp.sub_apply, planePt_apply_zero, planePt_apply_one, Real.norm_eq_abs,
    abs_sub_lt_iff] at hp0 hp1
  exact mem_convexHull_of_exists_fintype ![1 - p 0 - p 1, p 0, p 1]
    ![planePt 0 0, planePt 1 0, planePt 0 1]
    (fun i ↦ by fin_cases i <;> dsimp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
    (fun i ↦ by fin_cases i <;> simp)
    (PiLp.ext fun k ↦ by fin_cases k <;> simp [Fin.sum_univ_three])

lemma inGeneralPosition_stdI02 : InGeneralPosition stdI02 :=
  stdI02_def ▸ (inGeneralPosition_of_mem_interior_triangle
    (mt collinear_triple_iff_det2_eq_zero.mp (by simp [det2Plane])) interior_stdTriangle).2

/-- The configuration `stdI02` is not equivalent to the square `stdSquare`. -/
theorem example_triangle_interior_not_equiv_square : ¬ ConfigEquiv stdI02 stdSquare :=
  stdI02_def ▸ not_configEquiv_triangle_interior_convex
    (mt collinear_triple_iff_det2_eq_zero.mp (by simp [det2Plane])) interior_stdTriangle
    inConvexPosition_stdSquare

private lemma no_surjective_configHom_of_inGeneralPosition_to_collinear {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {T : Set E} (hT : InGeneralPosition T) {C : Set F} {x y z : F}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hbtw : Sbtw ℝ x y z) :
    ¬ ∃ f : ConfigHom T C, Function.Surjective f := by
  rintro ⟨f, hsurj⟩
  obtain ⟨p, hp⟩ := hsurj ⟨x, hx⟩
  obtain ⟨q, hq⟩ := hsurj ⟨z, hz⟩
  have heq := f.map_rchOperator {p, q}
  rw [rchOperator_pair_eq_of_inGeneralPosition hT p q, image_pair, hp, hq] at heq
  have hmem : (⟨y, hy⟩ : C) ∈ rchOperator C ({⟨x, hx⟩, ⟨z, hz⟩}) := by
    rw [mem_rchOperator_iff, image_pair, convexHull_pair]; exact hbtw.wbtw.mem_segment
  rw [← heq] at hmem
  rcases hmem with h | h
  exacts [hbtw.ne_left (congrArg Subtype.val h), hbtw.ne_right (congrArg Subtype.val h)]

/-- No surjective `ConfigHom` exists from a triangle with an interior point onto a collinear
triple $x{-}y{-}z$. -/
theorem no_surjective_configHom_triangle_to_collinear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    {a b c d : E} (hnc : ¬ Collinear ℝ ({a, b, c} : Set E))
    (hd : d ∈ interior (convexHull ℝ ({a, b, c} : Set E))) {x y z : F} (hbtw : Sbtw ℝ x y z) :
    ¬ ∃ f : ConfigHom ({a, b, c, d} : Set E) ({x, y, z} : Set F), Function.Surjective f :=
  no_surjective_configHom_of_inGeneralPosition_to_collinear
    (inGeneralPosition_of_mem_interior_triangle hnc hd).2
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbtw

private noncomputable def triToColMap (x : EuclideanPlane) : EuclideanPlane :=
  if x = planePt 0 0 then planePt 0 0
  else if x = planePt (1 / 4) (1 / 4) then planePt 1 0 else planePt 2 0

private lemma triToColMap_mem (x : EuclideanPlane) : triToColMap x ∈ stdLinear 3 := by
  dsimp only [triToColMap]
  split_ifs
  exacts [mem_stdLinear_iff.mpr ⟨0, by simp⟩, mem_stdLinear_iff.mpr ⟨1, by simp⟩,
    mem_stdLinear_iff.mpr ⟨2, by simp⟩]

private lemma rchOperator_stdI02 (A : Set stdI02) (p : stdI02) :
    p ∈ rchOperator stdI02 A ↔ p ∈ A ∨ (p.1 = planePt (1 / 4) (1 / 4) ∧
      ∀ i : Fin 3, ![planePt 0 0, planePt 1 0, planePt 0 1] i ∈ Subtype.val '' A) := by
  let v : Fin 3 → EuclideanPlane := ![planePt 0 0, planePt 1 0, planePt 0 1]
  exact rchOperator_insert_triangle_iff (by
      rw [range_fin3 v]
      exact mt collinear_triple_iff_det2_eq_zero.mp (by simp [v, det2Plane]))
    (w := ![1 / 2, 1 / 4, 1 / 4]) (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)
    (PiLp.ext fun k ↦ by fin_cases k <;> simp [Fin.sum_univ_three])
    stdI02 (by rw [stdI02_def, range_fin3 v]; ext q; simp [v]; tauto) A p

/-- Explicit surjective `WeakConfigHom` from `stdI02` onto `stdLinear 3` collapsing two outer
vertices and mapping the interior point to the middle collinear vertex. -/
noncomputable def triToColWeakHom : WeakConfigHom stdI02 (stdLinear 3) where
  toFun p := ⟨triToColMap p.1, triToColMap_mem p.1⟩
  image_rchOperator_subset' A := by
    rintro y ⟨p, hp, rfl⟩
    rcases (rchOperator_stdI02 A p).mp hp with hpA | ⟨hpd, hmem⟩
    · exact (rchOperator (stdLinear 3)).le_closure _ ⟨p, hpA, rfl⟩
    · obtain ⟨p₀, hp₀A, hp₀⟩ := hmem 0
      obtain ⟨p₁, hp₁A, hp₁⟩ := hmem 1
      have hfp : triToColMap p.1 = planePt 1 0 := by simp [triToColMap, hpd, planePt_ext_iff]
      have hf0 : triToColMap p₀.1 = planePt 0 0 := by simp [triToColMap, hp₀]
      have hf1 : triToColMap p₁.1 = planePt 2 0 := by simp [triToColMap, hp₁, planePt_ext_iff]
      rw [mem_rchOperator_iff]; dsimp; rw [hfp]
      refine convexHull_mono (fun _ h ↦ ?_)
        (by rw [convexHull_pair]; exact sbtw_plane012.wbtw.mem_segment)
      rcases h with rfl | rfl
      exacts [⟨_, ⟨p₀, hp₀A, rfl⟩, hf0⟩, ⟨_, ⟨p₁, hp₁A, rfl⟩, hf1⟩]

@[simp]
lemma triToColWeakHom_apply (p : stdI02) :
    (triToColWeakHom p : EuclideanPlane) =
      if p.1 = planePt 0 0 then planePt 0 0
      else if p.1 = planePt (1 / 4) (1 / 4) then planePt 1 0 else planePt 2 0 := by
  change (triToColWeakHom.toFun p : EuclideanPlane) = _
  rw [triToColWeakHom]; rfl

/-- The map `triToColWeakHom` is surjective onto `stdLinear 3`. -/
theorem example_triangle_to_collinear_weakConfigHom : Function.Surjective triToColWeakHom := by
  rintro ⟨q, hq⟩
  obtain ⟨i, rfl⟩ := mem_stdLinear_iff.mp hq
  fin_cases i
  · exact ⟨⟨planePt 0 0, by rw [stdI02_def]; simp⟩, Subtype.ext (by simp)⟩
  · exact ⟨⟨planePt (1 / 4) (1 / 4), by rw [stdI02_def]; simp⟩,
      Subtype.ext (by simp [planePt_ext_iff])⟩
  · exact ⟨⟨planePt 1 0, by rw [stdI02_def]; simp⟩, Subtype.ext (by simp [planePt_ext_iff])⟩

/-- The map `triToColWeakHom` is not a strict `ConfigHom`. -/
theorem example_triangle_to_collinear_not_configHom :
    ¬ ∃ f : ConfigHom stdI02 (stdLinear 3), (f : stdI02 → stdLinear 3) = triToColWeakHom := by
  rintro ⟨f, hf⟩
  exact no_surjective_configHom_of_inGeneralPosition_to_collinear
    inGeneralPosition_stdI02
    (mem_stdLinear_iff.mpr ⟨0, by simp⟩) (mem_stdLinear_iff.mpr ⟨1, by simp⟩)
    (mem_stdLinear_iff.mpr ⟨2, by simp⟩) sbtw_plane012
    ⟨f, by rw [hf]; exact example_triangle_to_collinear_weakConfigHom⟩

end TriangleInteriorComparison

section ConvexPosition

/-- In convex position, the relative convex hull closure operator is the identity. -/
theorem rchOperator_eq_self_of_inConvexPosition {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX : InConvexPosition X) (A : Set X) : rchOperator X A = A := by
  refine Subset.antisymm (fun x hx ↦ by_contra fun hxA ↦ ?_) ((rchOperator X).le_closure A)
  have hsub : Subtype.val '' A ⊆ X \ {x.1} := fun _ ⟨y, hy, hyx⟩ ↦
    ⟨hyx ▸ y.2, fun h ↦ hxA (Subtype.ext (hyx.trans h) ▸ hy)⟩
  exact inConvexPosition_iff.mp hX x.1 x.2 (convexHull_mono hsub (mem_rchOperator_iff.mp hx))

/-- In convex position, every point is a relative extreme point: $\mathrm{Rext}(X) = X$. -/
theorem relExtremePoints_eq_self_of_inConvexPosition {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX : InConvexPosition X) : relExtremePoints X = X := by
  rw [inConvexPosition_iff] at hX
  ext x
  simp only [mem_relExtremePoints_iff, isRelConvex_iff, rch_def]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, Subset.antisymm (fun z ⟨hz, hzX⟩ ↦
    ⟨hzX, fun hzx ↦ hX x hx (hzx ▸ hz)⟩) fun z hz ↦ ⟨subset_convexHull ℝ _ hz, hz.1⟩⟩⟩

/-- Any two finite configurations in convex position of the same cardinality are equivalent. -/
theorem configEquiv_of_inConvexPosition {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {X : Set E} {Y : Set F} (hX : InConvexPosition X) (hY : InConvexPosition Y)
    (hfinX : X.Finite) (hfinY : Y.Finite) (hcard : X.ncard = Y.ncard) : ConfigEquiv X Y := by
  have eX : X ≃ Fin X.ncard := @Finite.equivFinOfCardEq X hfinX _ (Set.ncard_def X).symm
  have eY : Y ≃ Fin X.ncard :=
    @Finite.equivFinOfCardEq Y hfinY _ ((Set.ncard_def Y).symm.trans hcard.symm)
  rw [configEquiv_def]
  refine ⟨{ toEquiv := eX.trans eY.symm, map_rchOperator' := fun A ↦ ?_ }⟩
  rw [rchOperator_eq_self_of_inConvexPosition hX, rchOperator_eq_self_of_inConvexPosition hY]

/-- Dimension non-invariance: the 3D regular tetrahedron is equivalent to the 2D square. -/
theorem tetrahedron_equiv_convex_quadrilateral :
    IsConfigOfDim 3 stdTetrahedron ∧ IsConfigOfDim 2 stdSquare ∧
      ConfigEquiv stdTetrahedron stdSquare :=
  ⟨isConfigOfDim_stdTetrahedron, isConfigOfDim_stdSquare,
    configEquiv_of_inConvexPosition inConvexPosition_stdTetrahedron inConvexPosition_stdSquare
      stdTetrahedron_finite stdSquare_finite (stdTetrahedron_ncard.trans stdSquare_ncard.symm)⟩

/-- Vertices of the regular `n`-gon on the unit circle in `EuclideanPlane`. -/
noncomputable def regularPolygonVertices (n : ℕ) : Set EuclideanPlane :=
  Set.range fun k : Fin n ↦
    planePt (Real.cos (2 * Real.pi * k / n)) (Real.sin (2 * Real.pi * k / n))

lemma regularPolygonVertices_def (n : ℕ) : regularPolygonVertices n = Set.range fun k : Fin n ↦
    planePt (Real.cos (2 * Real.pi * k / n)) (Real.sin (2 * Real.pi * k / n)) := by
  rw [regularPolygonVertices]

lemma regularPolygonVertices_finite (n : ℕ) : (regularPolygonVertices n).Finite := by
  rw [regularPolygonVertices_def]; exact Set.finite_range _

private lemma cos_sub_angle_lt_one {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    Real.cos (2 * Real.pi * j / n - 2 * Real.pi * k / n) < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one _) fun heq ↦ ?_
  rw [Real.cos_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos j)
  have hmul : (n : ℝ) * (2 * Real.pi * j / n - 2 * Real.pi * k / n) =
      2 * Real.pi * ((j : ℝ) - k) := by field_simp [hn0.ne']
  have hpi : 0 < 2 * Real.pi := by positivity
  have heq' : (n : ℝ) * m * (2 * Real.pi) = ((j : ℝ) - k) * (2 * Real.pi) := by
    nlinarith [hm, hmul]
  have heq'' : (n : ℤ) * m = (j : ℤ) - k := by exact_mod_cast mul_right_cancel₀ hpi.ne' heq'
  have hjl : (j : ℤ) < n := Int.ofNat_lt.mpr j.2
  have hkl : (k : ℤ) < n := Int.ofNat_lt.mpr k.2
  have hm0 : m = 0 := by nlinarith
  rw [hm0, mul_zero] at heq''
  exact hjk (Fin.ext (by omega))

lemma regularPolygonVertices_ncard (n : ℕ) : (regularPolygonVertices n).ncard = n := by
  rw [regularPolygonVertices_def, Set.ncard_range_of_injective ?_, Nat.card_fin]
  intro j k h
  by_contra hjk
  have hp := planePt_ext_iff.mp h
  exact (cos_sub_angle_lt_one hjk).ne
    (by rw [Real.cos_sub, hp.1, hp.2, ← sq, ← sq, Real.cos_sq_add_sin_sq])

lemma inConvexPosition_regularPolygonVertices (n : ℕ) :
    InConvexPosition (regularPolygonVertices n) := by
  let θ : Fin n → ℝ := fun i ↦ 2 * Real.pi * i / n
  let v : Fin n → EuclideanPlane := fun i ↦ planePt (Real.cos (θ i)) (Real.sin (θ i))
  rw [inConvexPosition_iff, regularPolygonVertices_def]
  change ∀ x ∈ Set.range v, x ∉ convexHull ℝ (Set.range v \ {x})
  rintro _ ⟨k, rfl⟩ hmem
  obtain ⟨w, hw0, hwk, hwsum, hwk_eq⟩ := exists_weights_fin_of_mem_convexHull v sdiff_subset hmem
  have hwk0 : w k = 0 := hwk k (by simp)
  let ℓ := Real.cos (θ k) • coordCL 2 0 + Real.sin (θ k) • coordCL 2 1
  have hℓv (i : Fin n) : ℓ (v i) = Real.cos (θ i - θ k) := by simp [ℓ, v, Real.cos_sub]; ring
  have hsum_eq : ∑ i : Fin n, w i * Real.cos (θ i - θ k) = 1 := by
    calc ∑ i, w i * Real.cos (θ i - θ k) = ∑ i, w i * ℓ (v i) := by simp_rw [hℓv]
      _ = ℓ (∑ i, w i • v i) := by simp [map_sum, map_smul, smul_eq_mul]
      _ = ℓ (v k) := congrArg ℓ hwk_eq
      _ = 1 := by rw [hℓv k, sub_self, Real.cos_zero]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, 0 < w j₀ := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin n, w i = 0 :=
      Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ le_antisymm (h i) (hw0 i)
    linarith
  have hlt : ∑ i : Fin n, w i * Real.cos (θ i - θ k) < ∑ i : Fin n, w i :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_of_le_one_right (hw0 i) (Real.cos_le_one _))
      ⟨j₀, Finset.mem_univ _,
        mul_lt_of_lt_one_right hj₀ (cos_sub_angle_lt_one fun h ↦ hj₀.ne' (h ▸ hwk0))⟩
  linarith

/-- Any finite configuration in convex position is equivalent to the regular `n`-gon. -/
theorem configEquiv_regularPolygon_of_inConvexPosition {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX : InConvexPosition X) (hfin : X.Finite) :
    ConfigEquiv X (regularPolygonVertices X.ncard) :=
  configEquiv_of_inConvexPosition hX (inConvexPosition_regularPolygonVertices X.ncard)
    hfin (regularPolygonVertices_finite X.ncard) (regularPolygonVertices_ncard X.ncard).symm

end ConvexPosition

end Papers.arxiv_2407_17210
