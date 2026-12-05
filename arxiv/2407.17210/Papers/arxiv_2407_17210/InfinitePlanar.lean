module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.LatticeEquivalence
public import Papers.arxiv_2407_17210.PlanarNonEquiv

/-!
# Planar Infinite Convex Hull Lattice Criteria

Formalization of the Section 4 infinite convex hull lattice criteria from Carles Cardó,
*Convex hull lattices point generated* (`arXiv:2407.17210v1`):

* Half-plane determinant characterizations `mem_openHalfPlane_iff_perpLin` and
  `mem_oppOpenHalfPlane_iff_perpLin`.
* Infiniteness of $\mathscr{K}^2(V_5)$ (`infinite_chLattice_of_isV5Config`).
* Infiniteness of $\mathscr{K}^2(X)$ for any planar configuration in B position
  (`isBPosition_iff_verbatim`, `exists_v5_subset_configCompletion_of_isBPosition`,
  `infinite_chLattice_of_isBPosition`).
-/

public section

namespace Papers.arxiv_2407_17210

open Set Filter Topology

/-! ### Half-plane algebraic characterizations and planar basis helpers -/

section HalfPlaneAndBasis

/-- In `EuclideanPlane`, for `a ≠ c`, `e` lies in the open half-plane `openHalfPlane a c d` iff
`perpLin (c - a) (d - a)` and `perpLin (c - a) (e - a)` have strictly positive product. -/
lemma mem_openHalfPlane_iff_perpLin {a c d e : EuclideanPlane} (hac : a ≠ c) :
    e ∈ openHalfPlane a c d ↔ 0 < perpLin (c - a) (d - a) * perpLin (c - a) (e - a) := by
  let s := affineSpan ℝ ({a, c} : Set EuclideanPlane)
  have ha_s : a ∈ s := subset_affineSpan ℝ _ (mem_insert a _)
  rw [mem_openHalfPlane_iff]
  constructor
  · intro hss
    obtain ⟨hd_not, he_not, p₂, hp₂, hray⟩ := (AffineSubspace.sSameSide_iff_exists_left ha_s).mp hss
    have hld : perpLin (c - a) (d - a) ≠ 0 := mt (mem_affineSpan_pair_iff_perpLin hac).mpr hd_not
    have hp₂_0 : perpLin (c - a) (p₂ - a) = 0 := (mem_affineSpan_pair_iff_perpLin hac).mp hp₂
    have he_p₂ : perpLin (c - a) (e - p₂) = perpLin (c - a) (e - a) := by
      have hsub : e - p₂ = (e - a) - (p₂ - a) := by abel
      rw [hsub, map_sub, hp₂_0, sub_zero]
    rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hr⟩
    · exact absurd (vsub_eq_zero_iff_eq.mp h0 ▸ ha_s) hd_not
    · exact absurd (vsub_eq_zero_iff_eq.mp h0 ▸ hp₂) he_not
    · have hlin := congrArg (perpLin (c - a)) hr
      simp only [vsub_eq_sub, map_smul, smul_eq_mul, he_p₂] at hlin
      have hle : perpLin (c - a) (e - a) = (r₁ / r₂) * perpLin (c - a) (d - a) := by
        field_simp [hr₂.ne']; linarith
      rw [hle]
      nlinarith [div_pos hr₁ hr₂, sq_pos_of_ne_zero hld]
  · intro hpos
    have hld : perpLin (c - a) (d - a) ≠ 0 := left_ne_zero_of_mul hpos.ne'
    have hle : perpLin (c - a) (e - a) ≠ 0 := right_ne_zero_of_mul hpos.ne'
    have hd_not : d ∉ s := fun hm ↦ hld ((mem_affineSpan_pair_iff_perpLin hac).mp hm)
    have he_not : e ∉ s := fun hm ↦ hle ((mem_affineSpan_pair_iff_perpLin hac).mp hm)
    let t := perpLin (c - a) (e - a) / perpLin (c - a) (d - a)
    have ht_pos : 0 < t := div_pos_iff.mpr (mul_pos_iff.mp hpos |> Or.imp
      (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩))
    let p₂ := e - t • (d - a)
    have hp₂_s : p₂ ∈ s := (mem_affineSpan_pair_iff_perpLin hac).mpr <| by
      have hsub : p₂ - a = (e - a) - t • (d - a) := by dsimp [p₂]; abel
      rw [hsub, map_sub, map_smul, smul_eq_mul]
      dsimp [t]; field_simp [hld]; ring
    exact AffineSubspace.sSameSide_of_vsub_eq_smul (m := d - a) (c₁ := 1) (c₂ := t)
      ha_s hp₂_s (by simp) (by dsimp [p₂]; simp)
      (by linarith) hd_not he_not

/-- In `EuclideanPlane`, for `a ≠ c`, `e` lies in the opposite open half-plane
`oppOpenHalfPlane a c d` iff `perpLin (c - a) (d - a) * perpLin (c - a) (e - a) < 0`. -/
lemma mem_oppOpenHalfPlane_iff_perpLin {a c d e : EuclideanPlane} (hac : a ≠ c) :
    e ∈ oppOpenHalfPlane a c d ↔ perpLin (c - a) (d - a) * perpLin (c - a) (e - a) < 0 := by
  let s := affineSpan ℝ ({a, c} : Set EuclideanPlane)
  have ha_s : a ∈ s := subset_affineSpan ℝ _ (mem_insert a _)
  rw [mem_oppOpenHalfPlane_iff]
  constructor
  · intro hopp
    obtain ⟨hd_not, he_not, p₂, hp₂, hray⟩ := (AffineSubspace.sOppSide_iff_exists_left ha_s).mp hopp
    have hld : perpLin (c - a) (d - a) ≠ 0 := mt (mem_affineSpan_pair_iff_perpLin hac).mpr hd_not
    have hp₂_0 : perpLin (c - a) (p₂ - a) = 0 := (mem_affineSpan_pair_iff_perpLin hac).mp hp₂
    have hp₂_e : perpLin (c - a) (p₂ - e) = -perpLin (c - a) (e - a) := by
      have hsub : p₂ - e = (p₂ - a) - (e - a) := by abel
      rw [hsub, map_sub, hp₂_0, zero_sub]
    rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hr⟩
    · exact absurd (vsub_eq_zero_iff_eq.mp h0 ▸ ha_s) hd_not
    · exact absurd (vsub_eq_zero_iff_eq.mp h0 ▸ hp₂) he_not
    · have hlin := congrArg (perpLin (c - a)) hr
      simp only [vsub_eq_sub, map_smul, smul_eq_mul, hp₂_e] at hlin
      have hle : perpLin (c - a) (e - a) = -(r₁ / r₂) * perpLin (c - a) (d - a) := by
        field_simp [hr₂.ne']; linarith
      rw [hle]
      nlinarith [div_pos hr₁ hr₂, sq_pos_of_ne_zero hld]
  · intro hneg
    have hld : perpLin (c - a) (d - a) ≠ 0 := left_ne_zero_of_mul hneg.ne
    have hle : perpLin (c - a) (e - a) ≠ 0 := right_ne_zero_of_mul hneg.ne
    have hd_not : d ∉ s := fun hm ↦ hld ((mem_affineSpan_pair_iff_perpLin hac).mp hm)
    have he_not : e ∉ s := fun hm ↦ hle ((mem_affineSpan_pair_iff_perpLin hac).mp hm)
    let t := perpLin (c - a) (e - a) / perpLin (c - a) (d - a)
    have ht_neg : t < 0 := by
      rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_neg_of_neg_of_pos h2 h1
      · exact div_neg_of_pos_of_neg h2 h1
    let p₂ := e - t • (d - a)
    have hp₂_s : p₂ ∈ s := (mem_affineSpan_pair_iff_perpLin hac).mpr <| by
      have hsub : p₂ - a = (e - a) - t • (d - a) := by dsimp [p₂]; abel
      rw [hsub, map_sub, map_smul, smul_eq_mul]
      dsimp [t]; field_simp [hld]; ring
    exact AffineSubspace.sOppSide_of_vsub_eq_smul (m := d - a) (c₁ := 1) (c₂ := t)
      ha_s hp₂_s (by simp) (by dsimp [p₂]; simp)
      (by linarith) hd_not he_not

/-- If two segments between points of `configCompletion X` meet at `{w}`, then
`w ∈ configCompletion X`. -/
lemma mem_configCompletion_of_segment_inter_eq_singleton {E : Type*} [AddCommGroup E]
    [Module ℝ E] {X : Set E} {p₁ q₁ p₂ q₂ w : E}
    (hp₁ : p₁ ∈ configCompletion X) (hq₁ : q₁ ∈ configCompletion X)
    (hp₂ : p₂ ∈ configCompletion X) (hq₂ : q₂ ∈ configCompletion X)
    (hinter : segment ℝ p₁ q₁ ∩ segment ℝ p₂ q₂ = {w}) :
    w ∈ configCompletion X := by
  rw [mem_configCompletion_iff] at hp₁ hq₁ hp₂ hq₂ ⊢
  have h1 := (chLattice X).sup_mem hp₁ hq₁
  have h2 := (chLattice X).sup_mem hp₂ hq₂
  have hm := (chLattice X).inf_mem h1 h2
  have heq : (singletonConvex p₁ ⊔ singletonConvex q₁) ⊓
      (singletonConvex p₂ ⊔ singletonConvex q₂) = singletonConvex w := by
    apply SetLike.coe_injective
    rw [coe_inf_convex, coe_sup_convex, coe_sup_convex, coe_singletonConvex, coe_singletonConvex,
      coe_singletonConvex, coe_singletonConvex, coe_singletonConvex, singleton_union,
      singleton_union, convexHull_pair, convexHull_pair, hinter]
  rwa [heq] at hm

/-- If `(configCompletion X).Infinite`, then `chLattice X` is infinite. -/
lemma infinite_chLattice_of_infinite_configCompletion {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hinf : (configCompletion X).Infinite) : Infinite (chLattice X) := by
  let _ : Infinite (configCompletion X) := hinf.to_subtype
  exact Infinite.of_injective
    (fun x : configCompletion X ↦ ⟨singletonConvex x.1, mem_configCompletion_iff.mp x.2⟩)
    fun x y h ↦ Subtype.ext (singletonConvex_injective (Subtype.mk.inj h))

lemma basis2_coords_unique {u v : EuclideanPlane} (hΔ : perpLin u v ≠ 0)
    {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ • u + y₁ • v = x₂ • u + y₂ • v) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hdiff : (x₁ - x₂) • u + (y₁ - y₂) • v = 0 := by
    calc (x₁ - x₂) • u + (y₁ - y₂) • v
        = (x₁ • u + y₁ • v) - (x₂ • u + y₂ • v) := by module
      _ = 0 := sub_eq_zero.mpr h
  have h1 := congrArg (perpLin u) hdiff
  have h2 := congrArg (perpLin v) hdiff
  have hvu : perpLin v u = -perpLin u v := by simp [perpLin_apply]; ring
  simp only [map_add, map_smul, perpLin_self, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero,
    hvu] at h1 h2
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr hΔ)),
    sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hΔ)⟩

lemma basis2_decomp {u v : EuclideanPlane} (hΔ : perpLin u v ≠ 0) (w : EuclideanPlane) :
    ∃ x y : ℝ, w = x • u + y • v := by
  let Δ := perpLin u v
  let x := -(perpLin v w / Δ)
  let y := perpLin u w / Δ
  refine ⟨x, y, ?_⟩
  let r := w - (x • u + y • v)
  have hvu : perpLin v u = -Δ := by simp [Δ, perpLin_apply]; ring
  have hru : perpLin u r = 0 := by
    dsimp [r, y, Δ]; rw [map_sub, map_add, map_smul, map_smul, perpLin_self]
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hΔ]; ring
  have hrv : perpLin v r = 0 := by
    dsimp [r, x, Δ]; rw [map_sub, map_add, map_smul, map_smul, perpLin_self, hvu]
    simp only [smul_eq_mul, mul_zero, add_zero]; dsimp [Δ]; field_simp [hΔ]; ring
  have hr0 : r 0 = 0 ∧ r 1 = 0 := by
    simp only [perpLin_apply] at hru hrv
    have hd : u 0 * v 1 - u 1 * v 0 ≠ 0 := by simpa [perpLin_apply] using hΔ
    have hx0 : (u 0 * v 1 - u 1 * v 0) * r 0 = 0 := by linear_combination v 0 * hru - u 0 * hrv
    have hx1 : (u 0 * v 1 - u 1 * v 0) * r 1 = 0 := by linear_combination v 1 * hru - u 1 * hrv
    exact ⟨(mul_eq_zero.mp hx0).resolve_left hd, (mul_eq_zero.mp hx1).resolve_left hd⟩
  have hr_eq : r = 0 := PiLp.ext fun k ↦ by fin_cases k <;> [exact hr0.1; exact hr0.2]
  exact sub_eq_zero.mp hr_eq

lemma sbtw_basis2_of_Ioo {p₀ w : EuclideanPlane} (hw : w ≠ 0) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) : Sbtw ℝ p₀ (p₀ + t • w) (p₀ + w) :=
  sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨t, ⟨ht0, ht1⟩, by
    rw [AffineMap.lineMap_apply_module]; module⟩,
    fun h ↦ hw (add_left_cancel (a := p₀) (by simpa using h.symm))⟩

lemma exists_Ioo_of_sbtw {a b c : EuclideanPlane} (hs : Sbtw ℝ a b c) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ b = a + t • (c - a) := by
  obtain ⟨t, ⟨ht0, ht1⟩, htb⟩ := Sbtw.mem_image_Ioo hs
  refine ⟨t, ht0, ht1, ?_⟩
  rw [← htb, AffineMap.lineMap_apply_module]; module

lemma mem_interior_triangle_iff_coords {a c d e : EuclideanPlane}
    (hnc : ¬ Collinear ℝ ({a, c, d} : Set EuclideanPlane)) :
    e ∈ interior (convexHull ℝ ({a, c, d} : Set EuclideanPlane)) ↔
      ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y < 1 ∧ e = a + x • (c - a) + y • (d - a) := by
  have hac : a ≠ c := fun h ↦ hnc (by subst h; simpa using collinear_pair ℝ a d)
  have hΔ : perpLin (c - a) (d - a) ≠ 0 := mt (collinear_insert_pair_iff hac).mpr hnc
  let Δ := perpLin (c - a) (d - a)
  have hvu : perpLin (d - a) (c - a) = -Δ := by simp [Δ, perpLin_apply]; ring
  let ξ (q : EuclideanPlane) : ℝ := -(perpLin (d - a) (q - a) / Δ)
  let η (q : EuclideanPlane) : ℝ := perpLin (c - a) (q - a) / Δ
  have hdecomp (q : EuclideanPlane) : q = a + ξ q • (c - a) + η q • (d - a) := by
    obtain ⟨x, y, hq⟩ := basis2_decomp hΔ (q - a)
    have hxq : ξ q = x := by
      dsimp [ξ]; rw [hq, map_add, map_smul, map_smul, perpLin_self, hvu]
      simp only [smul_eq_mul, mul_zero, add_zero]; dsimp [Δ]; field_simp [hΔ]
    have hyq : η q = y := by
      dsimp [η]; rw [hq, map_add, map_smul, map_smul, perpLin_self]
      simp only [smul_eq_mul, mul_zero, zero_add]; dsimp [Δ]; field_simp [hΔ]
    rw [hxq, hyq, add_assoc, ← hq]; abel
  have hξη_eval (x y : ℝ) :
      ξ (a + x • (c - a) + y • (d - a)) = x ∧ η (a + x • (c - a) + y • (d - a)) = y := by
    have hsub : a + x • (c - a) + y • (d - a) - a = x • (c - a) + y • (d - a) := by abel
    refine ⟨?_, ?_⟩
    · dsimp [ξ]; rw [hsub, map_add, map_smul, map_smul, perpLin_self, hvu]
      simp only [smul_eq_mul, mul_zero, add_zero]; dsimp [Δ]; field_simp [hΔ]
    · dsimp [η]; rw [hsub, map_add, map_smul, map_smul, perpLin_self]
      simp only [smul_eq_mul, mul_zero, zero_add]; dsimp [Δ]; field_simp [hΔ]
  have hch_iff (q : EuclideanPlane) :
      q ∈ convexHull ℝ ({a, c, d} : Set EuclideanPlane) ↔
        0 ≤ ξ q ∧ 0 ≤ η q ∧ ξ q + η q ≤ 1 := by
    constructor
    · intro hq
      obtain ⟨w, hw0, _, hwsum, hwcomb⟩ := exists_weights_fin ![a, c, d]
        (by rintro _ (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]) hq
      rw [Fin.sum_univ_three] at hwsum hwcomb
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hwcomb
      have hq_eq : q = a + w 1 • (c - a) + w 2 • (d - a) := by
        have hw0_eq : w 0 = 1 - w 1 - w 2 := by linarith
        rw [← hwcomb, hw0_eq]; module
      rw [hq_eq, (hξη_eval (w 1) (w 2)).1, (hξη_eval (w 1) (w 2)).2]
      exact ⟨hw0 1, hw0 2, by linarith [hw0 0]⟩
    · rintro ⟨h1, h2, h3⟩
      rw [hdecomp q]
      exact mem_convexHull_of_exists_fintype ![1 - ξ q - η q, ξ q, η q] ![a, c, d]
        (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
        (by simp [Fin.sum_univ_three]; ring)
        (fun i ↦ by fin_cases i <;> simp)
        (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; module)
  constructor
  · intro he
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp isOpen_interior e he
    have hca_pos : 0 < ‖c - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hac.symm)
    have hda_ne : d - a ≠ 0 := fun h0 ↦ hΔ (by rw [h0, map_zero])
    have hda_pos : 0 < ‖d - a‖ := norm_pos_iff.mpr hda_ne
    let δ := min (r / (2 * ‖c - a‖)) (r / (2 * ‖d - a‖))
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hd1 : dist (e - δ • (c - a)) e < r := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ0.le]
      calc δ * ‖c - a‖ ≤ (r / (2 * ‖c - a‖)) * ‖c - a‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hca_pos.le
        _ = r / 2 := by field_simp [hca_pos.ne']
        _ < r := by linarith
    have hd2 : dist (e - δ • (d - a)) e < r := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ0.le]
      calc δ * ‖d - a‖ ≤ (r / (2 * ‖d - a‖)) * ‖d - a‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hda_pos.le
        _ = r / 2 := by field_simp [hda_pos.ne']
        _ < r := by linarith
    have hd3 : dist (e + δ • (c - a)) e < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
      calc δ * ‖c - a‖ ≤ (r / (2 * ‖c - a‖)) * ‖c - a‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hca_pos.le
        _ = r / 2 := by field_simp [hca_pos.ne']
        _ < r := by linarith
    have hb1 := (hch_iff _).mp (interior_subset (hball hd1))
    have hb2 := (hch_iff _).mp (interior_subset (hball hd2))
    have hb3 := (hch_iff _).mp (interior_subset (hball hd3))
    have he1 : e - δ • (c - a) = a + (ξ e - δ) • (c - a) + η e • (d - a) := by
      conv_lhs => rw [hdecomp e]
      module
    have he2 : e - δ • (d - a) = a + ξ e • (c - a) + (η e - δ) • (d - a) := by
      conv_lhs => rw [hdecomp e]
      module
    have he3 : e + δ • (c - a) = a + (ξ e + δ) • (c - a) + η e • (d - a) := by
      conv_lhs => rw [hdecomp e]
      module
    rw [he1, (hξη_eval _ _).1] at hb1
    rw [he2, (hξη_eval _ _).2] at hb2
    rw [he3, (hξη_eval _ _).1, (hξη_eval _ _).2] at hb3
    exact ⟨ξ e, η e, by linarith [hb1.1], by linarith [hb2.2.1], by linarith [hb3.2.2], hdecomp e⟩
  · rintro ⟨x, y, hx0, hy0, hxy1, rfl⟩
    let U : Set EuclideanPlane := {q | 0 < ξ q ∧ 0 < η q ∧ ξ q + η q < 1}
    have hU_sub : U ⊆ convexHull ℝ ({a, c, d} : Set EuclideanPlane) :=
      fun q ⟨h1, h2, h3⟩ ↦ (hch_iff q).mpr ⟨h1.le, h2.le, h3.le⟩
    have hc_perp (u : EuclideanPlane) :
        Continuous (fun q : EuclideanPlane ↦ perpLin u (q - a)) := by
      have h0 : Continuous (fun q : EuclideanPlane ↦ q 0) := PiLp.continuous_apply 2 _ 0
      have h1 : Continuous (fun q : EuclideanPlane ↦ q 1) := PiLp.continuous_apply 2 _ 1
      have heq : (fun q : EuclideanPlane ↦ perpLin u (q - a)) =
          fun q ↦ u 0 * (q 1 - a 1) - u 1 * (q 0 - a 0) := by ext q; simp [perpLin_apply]
      rw [heq]
      exact (continuous_const.mul (h1.sub continuous_const)).sub
        (continuous_const.mul (h0.sub continuous_const))
    have hc_ξ : Continuous ξ := ((hc_perp (d - a)).div_const Δ).neg
    have hc_η : Continuous η := (hc_perp (c - a)).div_const Δ
    have hU_open : IsOpen U := (isOpen_lt continuous_const hc_ξ).inter
      ((isOpen_lt continuous_const hc_η).inter (isOpen_lt (hc_ξ.add hc_η) continuous_const))
    refine interior_maximal hU_sub hU_open ?_
    simp only [U, Set.mem_ofPred_eq, (hξη_eval x y).1, (hξη_eval x y).2]
    exact ⟨hx0, hy0, hxy1⟩

end HalfPlaneAndBasis

/-! ### Infiniteness of $\mathscr{K}^2(V_5)$ -/

section V5Infiniteness

/-- For every planar $V_5$ configuration `X`, its point-generated convex hull lattice
$\mathscr{K}^2(X)$ is infinite. -/
theorem infinite_chLattice_of_isV5Config {X : Set EuclideanPlane} (hX : IsV5Config X) :
    Infinite (chLattice X) := by
  rw [isV5Config_iff] at hX
  rcases hX with ⟨a, b, c, d, e, rfl, hs_abc, hs_ade, hnc⟩
  have hac : a ≠ c := hs_abc.left_ne_right
  obtain ⟨α, hα0, hα1, hb_eq⟩ := exists_Ioo_of_sbtw hs_abc
  obtain ⟨β, hβ0, hβ1, hd_eq⟩ := exists_Ioo_of_sbtw hs_ade
  let u := c - a
  let v := e - a
  have hΔ : perpLin u v ≠ 0 := fun h0 ↦ hnc <|
    (collinear_affineSpan_pair a c).subset <| by
      have ha_s : a ∈ affineSpan ℝ ({a, c} : Set EuclideanPlane) := subset_affineSpan ℝ _ (by simp)
      have hc_s : c ∈ affineSpan ℝ ({a, c} : Set EuclideanPlane) := subset_affineSpan ℝ _ (by simp)
      have he_s : e ∈ affineSpan ℝ ({a, c} : Set EuclideanPlane) :=
        (mem_affineSpan_pair_iff_perpLin hac).mpr h0
      have hb_s : b ∈ affineSpan ℝ ({a, c} : Set EuclideanPlane) := by
        have hlm := AffineMap.lineMap_mem α ha_s hc_s
        have heq : AffineMap.lineMap a c α = b := by
          rw [hb_eq, AffineMap.lineMap_apply_module]; module
        rwa [heq] at hlm
      have hd_s : d ∈ affineSpan ℝ ({a, c} : Set EuclideanPlane) := by
        have hlm := AffineMap.lineMap_mem β ha_s he_s
        have heq : AffineMap.lineMap a e β = d := by
          rw [hd_eq, AffineMap.lineMap_apply_module]; module
        rwa [heq] at hlm
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> assumption
  let P (x y : ℝ) : EuclideanPlane := a + (x • u + y • v)
  have hP_inj {x₁ y₁ x₂ y₂ : ℝ} (h : P x₁ y₁ = P x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
    basis2_coords_unique hΔ (add_left_cancel h)
  let V : Set EuclideanPlane := {a, b, c, d, e}
  have haV : a ∈ configCompletion V := subset_configCompletion V (by simp [V])
  have hbV : b ∈ configCompletion V := subset_configCompletion V (by simp [V])
  have hcV : c ∈ configCompletion V := subset_configCompletion V (by simp [V])
  have hdV : d ∈ configCompletion V := subset_configCompletion V (by simp [V])
  have heV : e ∈ configCompletion V := subset_configCompletion V (by simp [V])
  let qPt (s : ℝ) : EuclideanPlane := P (s * α) (1 - s)
  let stepS (s : ℝ) : ℝ :=
    1 - (1 - α) * β * (1 - s) / ((1 - s) * (1 - β) + (1 - α) * β)
  have hstep {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hq : qPt s ∈ configCompletion V) :
      s < stepS s ∧ stepS s < 1 ∧ qPt (stepS s) ∈ configCompletion V := by
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    let D₁ := 1 - s + s * β
    have hD₁_pos : 0 < D₁ := by dsimp [D₁]; nlinarith
    let xp := s * α * β / D₁
    let yp := (1 - s) * β / D₁
    let pPt := P xp yp
    -- First intersection: `segment a (qPt s) ∩ segment b d = {pPt}`
    have hp_mem : pPt ∈ configCompletion V := by
      refine mem_configCompletion_of_segment_inter_eq_singleton haV hq hbV hdV ?_
      ext w; simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨τ, ⟨hτ0, hτ1⟩, rfl⟩, ⟨μ, ⟨hμ0, hμ1⟩, hw⟩⟩
        have hL : (1 - τ) • a + τ • qPt s = P (τ * s * α) (τ * (1 - s)) := by
          dsimp [qPt, P]; module
        have hR : (1 - μ) • b + μ • d = P ((1 - μ) * α) (μ * β) := by
          rw [hb_eq, hd_eq]; dsimp [P, u, v]; module
        rw [hL] at hw ⊢
        obtain ⟨hx_eq, hy_eq⟩ := hP_inj (hR.symm.trans hw)
        have hμ_eq : μ = (1 - s) / D₁ := by
          have hlin : μ * D₁ = 1 - s := by
            have h1 : α * (μ * D₁) = α * (1 - s) := by
              dsimp [D₁]; linear_combination (s * α) * hy_eq - (1 - s) * hx_eq
            exact mul_left_cancel₀ hα0.ne' h1
          field_simp [hD₁_pos.ne']; linarith
        have hτ_eq : τ = β / D₁ := by
          have hlin : τ * (1 - s) = (1 - s) * β / D₁ := by rw [← hy_eq, hμ_eq]; ring
          field_simp [h1s.ne', hD₁_pos.ne'] at hlin ⊢; linarith
        dsimp [pPt, xp, yp, P]; rw [hτ_eq]; congr 1; congr 1 <;> (congr 1; ring)
      · rintro rfl
        have hβ_le : β ≤ D₁ := by
          have : D₁ - β = (1 - s) * (1 - β) := by dsimp [D₁]; ring
          linarith [mul_pos h1s h1β]
        refine ⟨⟨β / D₁, ⟨div_nonneg hβ0.le hD₁_pos.le, div_le_one_of_le₀ hβ_le hD₁_pos.le⟩, ?_⟩,
          ⟨(1 - s) / D₁, ⟨div_nonneg h1s.le hD₁_pos.le,
            div_le_one_of_le₀ (by dsimp [D₁]; nlinarith) hD₁_pos.le⟩, ?_⟩⟩
        · dsimp [qPt, pPt, xp, yp, P]
          have c1 : β / D₁ * (s * α) = s * α * β / D₁ := by ring
          have c2 : β / D₁ * (1 - s) = (1 - s) * β / D₁ := by ring
          calc (1 - β / D₁) • a + (β / D₁) • (a + ((s * α) • u + (1 - s) • v))
              = a + ((β / D₁ * (s * α)) • u + (β / D₁ * (1 - s)) • v) := by module
            _ = a + ((s * α * β / D₁) • u + ((1 - s) * β / D₁) • v) := by rw [c1, c2]
        · rw [hb_eq, hd_eq]; dsimp [pPt, xp, yp, P, u, v]
          have c1 : (1 - (1 - s) / D₁) * α = s * α * β / D₁ := by
            dsimp [D₁]; field_simp [hD₁_pos.ne']; ring
          have c2 : (1 - s) / D₁ * β = (1 - s) * β / D₁ := by ring
          calc (1 - (1 - s) / D₁) • (a + α • (c - a)) + ((1 - s) / D₁) • (a + β • (e - a))
              = a + (((1 - (1 - s) / D₁) * α) • (c - a) +
                  ((1 - s) / D₁ * β) • (e - a)) := by module
            _ = a + ((s * α * β / D₁) • (c - a) + ((1 - s) * β / D₁) • (e - a)) := by
                rw [c1, c2]
    -- Second intersection: `segment c pPt ∩ segment e b = {qPt (stepS s)}`
    let E := (1 - s) * (1 - β) + (1 - α) * β
    have hE_pos : 0 < E := by dsimp [E]; positivity
    have hD_sub : D₁ - α * β = E := by dsimp [D₁, E]; ring
    have hs_lt : s < stepS s := by
      have hdiff : stepS s - s = (1 - s) * ((1 - s) * (1 - β) / E) := by
        dsimp [stepS, E]; field_simp [hE_pos.ne']; ring
      rw [← sub_pos, hdiff]; positivity
    have hlt_1 : stepS s < 1 := by
      dsimp [stepS]
      have : 0 < (1 - α) * β * (1 - s) / E := by positivity
      linarith
    refine ⟨hs_lt, hlt_1, ?_⟩
    refine mem_configCompletion_of_segment_inter_eq_singleton hcV hp_mem heV hbV ?_
    ext w; simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨σ, ⟨hσ0, hσ1⟩, rfl⟩, ⟨t, ⟨ht0, ht1⟩, hw⟩⟩
      have hL : (1 - σ) • c + σ • pPt = P (1 - σ * (1 - xp)) (σ * yp) := by
        have hcP : c = a + u := by dsimp [u]; abel
        dsimp [pPt, P]; rw [hcP]; module
      have hR : (1 - t) • e + t • b = P (t * α) (1 - t) := by
        have heP : e = a + v := by dsimp [v]; abel
        rw [heP, hb_eq]; dsimp [P, u, v]; module
      rw [hL] at hw ⊢
      obtain ⟨hx_eq, hy_eq⟩ := hP_inj (hR.symm.trans hw)
      have hxpyp : xp + α * yp = α * β / D₁ := by
        dsimp [xp, yp]; field_simp [hD₁_pos.ne']; ring
      have hσ_eq : σ = (1 - α) * D₁ / E := by
        have hlin : σ * (1 - (xp + α * yp)) = 1 - α := by linear_combination hx_eq + α * hy_eq
        rw [hxpyp] at hlin
        have hden : 1 - α * β / D₁ = E / D₁ := by
          rw [← hD_sub]; field_simp [hD₁_pos.ne']
        rw [hden] at hlin
        field_simp [hD₁_pos.ne', hE_pos.ne'] at hlin ⊢
        linarith
      have ht_eq : t = stepS s := by
        have h1t : 1 - t = (1 - α) * β * (1 - s) / E := by
          rw [hy_eq, hσ_eq]; dsimp [yp]; field_simp [hD₁_pos.ne', hE_pos.ne']
        dsimp [stepS]; linarith
      rw [← hw, hR, ht_eq]
    · rintro rfl
      let σ₀ := (1 - α) * D₁ / E
      have hσ₀_le : (1 - α) * D₁ ≤ E := by
        have : E - (1 - α) * D₁ = α * (1 - s) * (1 - β) := by dsimp [D₁, E]; ring
        linarith [mul_pos (mul_pos hα0 h1s) h1β]
      refine ⟨⟨σ₀, ⟨div_nonneg (mul_pos h1α hD₁_pos).le hE_pos.le,
          div_le_one_of_le₀ hσ₀_le hE_pos.le⟩, ?_⟩,
        ⟨stepS s, ⟨le_trans hs0 hs_lt.le, hlt_1.le⟩, ?_⟩⟩
      · have hcP : c = a + u := by dsimp [u]; abel
        dsimp [pPt, qPt, P]; rw [hcP]
        have cx : 1 - σ₀ + σ₀ * xp = stepS s * α := by
          dsimp [σ₀, xp, stepS, D₁, E]; field_simp [hE_pos.ne', hD₁_pos.ne']; ring
        have cy : σ₀ * yp = 1 - stepS s := by
          dsimp [σ₀, yp, stepS, D₁, E]; field_simp [hE_pos.ne', hD₁_pos.ne']; ring
        calc (1 - σ₀) • (a + u) + σ₀ • (a + (xp • u + yp • v))
            = a + ((1 - σ₀ + σ₀ * xp) • u + (σ₀ * yp) • v) := by module
          _ = a + ((stepS s * α) • u + (1 - stepS s) • v) := by rw [cx, cy]
      · have heP : e = a + v := by dsimp [v]; abel
        rw [heP, hb_eq]; dsimp [qPt, P, u, v]; module
  -- Iterate `stepS` from `s₀ = 0`, where `qPt 0 = e ∈ configCompletion V`
  let sSeq : ℕ → ℝ := fun n ↦ stepS^[n] 0
  have hq0 : qPt 0 = e := by dsimp [qPt, P, v]; simp
  have hseq_prop : ∀ n, 0 ≤ sSeq n ∧ sSeq n < 1 ∧ qPt (sSeq n) ∈ configCompletion V ∧
      sSeq n < sSeq (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h0 := hstep le_rfl zero_lt_one (hq0 ▸ heV)
      exact ⟨le_rfl, zero_lt_one, hq0 ▸ heV, by simpa [sSeq] using h0.1⟩
    | succ n ih =>
      have hsn1 : sSeq (n + 1) = stepS (sSeq n) := Function.iterate_succ_apply' stepS n 0
      have hn := hstep ih.1 ih.2.1 ih.2.2.1
      have hn1 := hstep (le_trans ih.1 hn.1.le) hn.2.1 (hsn1 ▸ hn.2.2)
      have hsn2 : sSeq (n + 2) = stepS (sSeq (n + 1)) :=
        Function.iterate_succ_apply' stepS (n + 1) 0
      exact ⟨by rw [hsn1]; exact le_trans ih.1 hn.1.le, by rw [hsn1]; exact hn.2.1,
        by rw [hsn1]; exact hn.2.2, by rw [hsn2, hsn1]; exact hn1.1⟩
  have hmono : StrictMono sSeq := strictMono_nat_of_lt_succ fun n ↦ (hseq_prop n).2.2.2
  have hinf : (configCompletion V).Infinite :=
    Set.infinite_of_injective_forall_mem
      (f := fun n ↦ qPt (sSeq n))
      (fun m n hmn ↦ hmono.injective <| by
        have := (hP_inj hmn).2; linarith)
      (fun n ↦ (hseq_prop n).2.2.1)
  exact infinite_chLattice_of_infinite_configCompletion hinf

/-- No planar $V_5$ configuration is finitely completable. -/
theorem not_isFinitelyCompletable_of_isV5Config {X : Set EuclideanPlane} (hX : IsV5Config X) :
    ¬ IsFinitelyCompletable X := by
  intro hfin
  rw [isFinitelyCompletable_iff] at hfin
  have hcomp := isCompleteConfig_configCompletion X
  let iso := chLatticeOrderIsoRchLattice hfin hcomp
  have _ : Finite (RchLattice (configCompletion X)) := by
    let _ : Finite (configCompletion X) := hfin.to_subtype
    exact Finite.of_injective (SetLike.coe : RchLattice (configCompletion X) → _)
      SetLike.coe_injective
  have hfin_lat : Finite (chLattice X) := by
    rw [← chLattice_configCompletion X]
    exact Finite.of_equiv _ iso.symm.toEquiv
  exact not_infinite_iff_finite.mpr hfin_lat (infinite_chLattice_of_isV5Config hX)

end V5Infiniteness

/-! ### Five-point B-position characterization and B-position infiniteness -/

section BPosition

/-- `d ≠ e` in the definition of `IsBPosition` is automatic from `¬ Collinear ℝ {d, e, b}`. -/
theorem isBPosition_iff_verbatim {X : Set EuclideanPlane} :
    IsBPosition X ↔
      ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ∃ d ∈ X, ∃ e ∈ X,
        Sbtw ℝ a b c ∧ e ∈ openHalfPlane a c d ∧
          ¬ Collinear ℝ ({d, e, b} : Set EuclideanPlane) := by
  rw [isBPosition_iff]
  refine ⟨fun ⟨a, ha, b, hb, c, hc, d, hd, e, he, _, h1, h2, h3⟩ ↦
      ⟨a, ha, b, hb, c, hc, d, hd, e, he, h1, h2, h3⟩,
    fun ⟨a, ha, b, hb, c, hc, d, hd, e, he, h1, h2, h3⟩ ↦
      ⟨a, ha, b, hb, c, hc, d, hd, e, he,
        fun hde ↦ h3 (by subst hde; simpa using collinear_pair ℝ d b), h1, h2, h3⟩⟩

private lemma exists_v5_of_bPosition_interior {X : Set EuclideanPlane}
    {a b c d e : EuclideanPlane} (ha : a ∈ configCompletion X) (hb : b ∈ configCompletion X)
    (hc : c ∈ configCompletion X) (hd : d ∈ configCompletion X) (he : e ∈ configCompletion X)
    (hs_abc : Sbtw ℝ a b c) (hnc_acd : ¬ Collinear ℝ ({a, c, d} : Set EuclideanPlane))
    (hnc_deb : ¬ Collinear ℝ ({d, e, b} : Set EuclideanPlane))
    {xe ye : ℝ} (hxe : 0 < xe) (hye : 0 < ye) (hxy : xe + ye < 1)
    (he_eq : e = a + (xe • (c - a) + ye • (d - a))) :
    ∃ V ⊆ configCompletion X, IsV5Config V := by
  have hac : a ≠ c := hs_abc.left_ne_right
  have hΔ : perpLin (c - a) (d - a) ≠ 0 := mt (collinear_insert_pair_iff hac).mpr hnc_acd
  obtain ⟨α, hα0, hα1, hb_eq⟩ := exists_Ioo_of_sbtw hs_abc
  let P (x y : ℝ) : EuclideanPlane := a + (x • (c - a) + y • (d - a))
  have hP_inj {x₁ y₁ x₂ y₂ : ℝ} (h : P x₁ y₁ = P x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
    basis2_coords_unique hΔ (add_left_cancel h)
  have hnot_line : xe + α * ye ≠ α := fun hlin ↦ hnc_deb <| by
    have hd_ne_b : d ≠ b := fun hdb ↦ hΔ <| by
      have : d - a = α • (c - a) := by rw [hdb, hb_eq]; abel
      rw [this, map_smul, perpLin_self, smul_zero]
    refine (collinear_affineSpan_pair d b).subset ?_
    have he_b : e = (1 - ye) • b + ye • d := by
      rw [he_eq, hb_eq]
      have hx : xe = (1 - ye) * α := by linarith
      rw [hx]; module
    rintro z (hzd | hze | hzb)
    · rw [hzd]; exact subset_affineSpan ℝ _ (by simp)
    · rw [hze]
      have hlm := AffineMap.lineMap_mem ye
        (subset_affineSpan ℝ _ (mem_insert_of_mem d (mem_singleton b)))
        (subset_affineSpan ℝ _ (mem_insert d _))
      have he_lm : AffineMap.lineMap b d ye = e := by
        rw [AffineMap.lineMap_apply_module, he_b]
      rwa [he_lm] at hlm
    · rw [hzb]; exact subset_affineSpan ℝ _ (by simp)
  rcases lt_or_gt_of_ne hnot_line with hlt | hgt
  · -- `xe + α * ye < α`: `segment c e` crosses `segment b d`
    let D := 1 - xe - α * ye
    have hD_pos : 0 < D := by dsimp [D]; linarith
    let t := (1 - α) / D
    have ht0 : 0 < t := div_pos (sub_pos.mpr hα1) hD_pos
    have ht1 : t < 1 := (div_lt_one hD_pos).mpr (by dsimp [D]; linarith)
    let w := (1 - t) • c + t • e
    have hw_inter : segment ℝ c e ∩ segment ℝ b d = {w} := by
      ext z; simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨σ, ⟨hσ0, hσ1⟩, rfl⟩, ⟨μ, ⟨hμ0, hμ1⟩, hz⟩⟩
        have hL : (1 - σ) • c + σ • e = P (1 - σ * (1 - xe)) (σ * ye) := by
          rw [he_eq]; dsimp [P]; module
        have hR : (1 - μ) • b + μ • d = P ((1 - μ) * α) μ := by
          rw [hb_eq]; dsimp [P]; module
        obtain ⟨hx_eq, hy_eq⟩ := hP_inj (hR.symm.trans (hz.trans hL))
        have hσ_eq : σ = t := by
          have : σ * D = 1 - α := by dsimp [D]; linear_combination hx_eq + α * hy_eq
          dsimp [t]; field_simp [hD_pos.ne']; linarith
        rw [hσ_eq]
      · rintro rfl
        refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩, ⟨t * ye, ⟨by positivity, ?_⟩, ?_⟩⟩
        · have : 1 - t * ye = ((1 - t) + t * xe) / α := by
            dsimp [t]; field_simp [hα0.ne', hD_pos.ne']; dsimp [D]; ring
          have hpos : 0 < ((1 - t) + t * xe) / α := div_pos (by nlinarith) hα0
          linarith
        · dsimp [w]; rw [hb_eq, he_eq]
          have cx : (1 - t * ye) * α = 1 - t + t * xe := by
            dsimp [t]; field_simp [hD_pos.ne']; dsimp [D]; ring
          calc (1 - t * ye) • (a + α • (c - a)) + (t * ye) • d
              = a + (((1 - t * ye) * α) • (c - a) + (t * ye) • (d - a)) := by module
            _ = (1 - t) • c + t • (a + (xe • (c - a) + ye • (d - a))) := by rw [cx]; module
    have hw_comp : w ∈ configCompletion X :=
      mem_configCompletion_of_segment_inter_eq_singleton hc he hb hd hw_inter
    have hce : c ≠ e := fun h ↦ by
      have : P 1 0 = P xe ye := by dsimp [P]; rw [← he_eq, ← h]; module
      have h1 := hP_inj this; linarith [h1.2]
    have hs_cwe : Sbtw ℝ c w e :=
      sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨t, ⟨ht0, ht1⟩, by
        dsimp [w]; rw [AffineMap.lineMap_apply_module]⟩, hce⟩
    refine ⟨{c, b, a, w, e}, ?_, isV5Config_iff.mpr ⟨c, b, a, w, e, rfl, hs_abc.symm, hs_cwe, ?_⟩⟩
    · rintro z (rfl | rfl | rfl | rfl | rfl) <;> assumption
    · intro hcol
      have he_sp : e ∈ affineSpan ℝ ({a, c} : Set EuclideanPlane) :=
        hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hac
      have h0 := (mem_affineSpan_pair_iff_perpLin hac).mp he_sp
      rw [he_eq] at h0
      have : ye * perpLin (c - a) (d - a) = 0 := by
        have hsub : a + (xe • (c - a) + ye • (d - a)) - a = xe • (c - a) + ye • (d - a) := by abel
        rw [hsub, map_add, map_smul, map_smul, perpLin_self] at h0
        simpa using h0
      exact (mul_eq_zero.mp this).elim hye.ne' hΔ
  · -- `α < xe + α * ye`: `segment a e` crosses `segment b d`
    let D := xe + α * ye
    have hD_pos : 0 < D := by dsimp [D]; positivity
    let t := α / D
    have ht0 : 0 < t := div_pos hα0 hD_pos
    have ht1 : t < 1 := (div_lt_one hD_pos).mpr hgt
    let w := (1 - t) • a + t • e
    have hw_inter : segment ℝ a e ∩ segment ℝ b d = {w} := by
      ext z; simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨σ, ⟨hσ0, hσ1⟩, rfl⟩, ⟨μ, ⟨hμ0, hμ1⟩, hz⟩⟩
        have hL : (1 - σ) • a + σ • e = P (σ * xe) (σ * ye) := by
          rw [he_eq]; dsimp [P]; module
        have hR : (1 - μ) • b + μ • d = P ((1 - μ) * α) μ := by
          rw [hb_eq]; dsimp [P]; module
        obtain ⟨hx_eq, hy_eq⟩ := hP_inj (hR.symm.trans (hz.trans hL))
        have hσ_eq : σ = t := by
          have : σ * D = α := by dsimp [D]; linear_combination -hx_eq - α * hy_eq
          dsimp [t]; field_simp [hD_pos.ne']; linarith
        rw [hσ_eq]
      · rintro rfl
        refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩, ⟨t * ye, ⟨by positivity, ?_⟩, ?_⟩⟩
        · have : 1 - t * ye = xe / D := by dsimp [t]; field_simp [hD_pos.ne']; dsimp [D]; ring
          have hpos : 0 < xe / D := div_pos hxe hD_pos
          linarith
        · dsimp [w]; rw [hb_eq, he_eq]
          have cx : (1 - t * ye) * α = t * xe := by
            dsimp [t]; field_simp [hD_pos.ne']; dsimp [D]; ring
          calc (1 - t * ye) • (a + α • (c - a)) + (t * ye) • d
              = a + (((1 - t * ye) * α) • (c - a) + (t * ye) • (d - a)) := by module
            _ = (1 - t) • a + t • (a + (xe • (c - a) + ye • (d - a))) := by rw [cx]; module
    have hw_comp : w ∈ configCompletion X :=
      mem_configCompletion_of_segment_inter_eq_singleton ha he hb hd hw_inter
    have hae : a ≠ e := fun h ↦ by
      have : P 0 0 = P xe ye := by dsimp [P]; rw [← he_eq, ← h]; simp
      have h1 := hP_inj this; linarith [h1.2]
    have hs_awe : Sbtw ℝ a w e :=
      sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨t, ⟨ht0, ht1⟩, by
        dsimp [w]; rw [AffineMap.lineMap_apply_module]⟩, hae⟩
    refine ⟨{a, b, c, w, e}, ?_, isV5Config_iff.mpr ⟨a, b, c, w, e, rfl, hs_abc, hs_awe, ?_⟩⟩
    · rintro z (rfl | rfl | rfl | rfl | rfl) <;> assumption
    · intro hcol
      have he_sp : e ∈ affineSpan ℝ ({a, c} : Set EuclideanPlane) :=
        hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hac
      have h0 := (mem_affineSpan_pair_iff_perpLin hac).mp he_sp
      rw [he_eq] at h0
      have : ye * perpLin (c - a) (d - a) = 0 := by
        have hsub : a + (xe • (c - a) + ye • (d - a)) - a = xe • (c - a) + ye • (d - a) := by abel
        rw [hsub, map_add, map_smul, map_smul, perpLin_self] at h0
        simpa using h0
      exact (mul_eq_zero.mp this).elim hye.ne' hΔ

/-- If a planar configuration `X` is in B position, then `configCompletion X` contains a $V_5$
subconfiguration. -/
lemma exists_v5_subset_configCompletion_of_isBPosition {X : Set EuclideanPlane}
    (hB : IsBPosition X) : ∃ V ⊆ configCompletion X, IsV5Config V := by
  rw [isBPosition_iff] at hB
  rcases hB with ⟨a, haX, b, hbX, c, hcX, d, hdX, e, heX, hde, hs_abc, he_hp, hnc_deb⟩
  have ha := subset_configCompletion X haX
  have hb := subset_configCompletion X hbX
  have hc := subset_configCompletion X hcX
  have hd := subset_configCompletion X hdX
  have he := subset_configCompletion X heX
  have hac : a ≠ c := hs_abc.left_ne_right
  have hprod := (mem_openHalfPlane_iff_perpLin hac).mp he_hp
  have hΔ : perpLin (c - a) (d - a) ≠ 0 := left_ne_zero_of_mul hprod.ne'
  have hnc_acd : ¬ Collinear ℝ ({a, c, d} : Set EuclideanPlane) :=
    fun hc_col ↦ hΔ ((collinear_insert_pair_iff hac).mp hc_col)
  obtain ⟨xe, ye, he_sub⟩ := basis2_decomp hΔ (e - a)
  have he_eq : e = a + (xe • (c - a) + ye • (d - a)) := by rw [← he_sub]; abel
  have hye_pos : 0 < ye := by
    have hpe : perpLin (c - a) (e - a) = ye * perpLin (c - a) (d - a) := by
      rw [he_sub, map_add, map_smul, map_smul, perpLin_self]
      simp [smul_eq_mul]
    rw [hpe] at hprod
    nlinarith [sq_pos_of_ne_zero hΔ]
  let P (x y : ℝ) : EuclideanPlane := a + (x • (c - a) + y • (d - a))
  have hP_inj {x₁ y₁ x₂ y₂ : ℝ} (h : P x₁ y₁ = P x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
    basis2_coords_unique hΔ (add_left_cancel h)
  have hnc_v5_d {w : EuclideanPlane} : ¬ Collinear ℝ ({a, b, c, w, d} : Set EuclideanPlane) :=
    fun hcol ↦ hnc_acd (hcol.subset (by rintro z (rfl | rfl | rfl) <;> simp))
  have hnc_v5_d' {w : EuclideanPlane} : ¬ Collinear ℝ ({c, b, a, w, d} : Set EuclideanPlane) :=
    fun hcol ↦ hnc_acd (hcol.subset (by rintro z (rfl | rfl | rfl) <;> simp))
  have hnc_ace : ¬ Collinear ℝ ({a, c, e} : Set EuclideanPlane) := fun hcol ↦ by
    have h0 := (collinear_insert_pair_iff hac).mp hcol
    rw [he_sub, map_add, map_smul, map_smul, perpLin_self] at h0
    simp only [smul_eq_mul, mul_zero, zero_add] at h0
    exact (mul_eq_zero.mp h0).elim hye_pos.ne' hΔ
  rcases lt_trichotomy xe 0 with hxe_neg | rfl | hxe_pos
  · -- `xe < 0`: compare `xe + ye` with `1`
    rcases lt_trichotomy (xe + ye) 1 with hlt1 | heq1 | hgt1
    · -- `segment c e` crosses `segment a d` at `w = P 0 (ye / (1 - xe))`
      have h1x : 0 < 1 - xe := by linarith
      let t := 1 / (1 - xe)
      have ht0 : 0 < t := div_pos zero_lt_one h1x
      have ht1 : t < 1 := (div_lt_one h1x).mpr (by linarith)
      let y0 := ye / (1 - xe)
      have hy0_0 : 0 < y0 := div_pos hye_pos h1x
      have hy0_1 : y0 < 1 := (div_lt_one h1x).mpr (by linarith)
      let w := a + y0 • (d - a)
      have hw_inter : segment ℝ c e ∩ segment ℝ a d = {w} := by
        ext z; simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨σ, ⟨_, _⟩, rfl⟩, ⟨μ, ⟨_, _⟩, hz⟩⟩
          have hL : (1 - σ) • c + σ • e = P (1 - σ * (1 - xe)) (σ * ye) := by
            rw [he_eq]; dsimp [P]; module
          have hR : (1 - μ) • a + μ • d = P 0 μ := by dsimp [P]; module
          obtain ⟨hx_eq, hy_eq⟩ := hP_inj (hR.symm.trans (hz.trans hL))
          have hσ : σ = t := by dsimp [t]; field_simp [h1x.ne']; linarith
          have hμ : μ = y0 := by rw [hy_eq, hσ]; dsimp [t, y0]; ring
          rw [← hz, hR, hμ]; dsimp [P, w]; simp
        · rintro rfl
          refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, ?_⟩, ⟨y0, ⟨hy0_0.le, hy0_1.le⟩, by dsimp [w]; module⟩⟩
          rw [he_eq]; dsimp [w, y0]
          have cx : 1 - t + t * xe = 0 := by dsimp [t]; field_simp [h1x.ne']; ring
          have cy : t * ye = ye / (1 - xe) := by dsimp [t]; ring
          calc (1 - t) • c + t • (a + (xe • (c - a) + ye • (d - a)))
              = a + ((1 - t + t * xe) • (c - a) + (t * ye) • (d - a)) := by module
            _ = a + (ye / (1 - xe)) • (d - a) := by rw [cx, cy, zero_smul, zero_add]
      have hw_comp := mem_configCompletion_of_segment_inter_eq_singleton hc he ha hd hw_inter
      have had : d - a ≠ 0 := fun h0 ↦ hΔ (by rw [h0, map_zero])
      have hs_awd : Sbtw ℝ a w d := by
        have h := sbtw_basis2_of_Ioo (p₀ := a) had hy0_0 hy0_1
        rwa [add_sub_cancel] at h
      refine ⟨{a, b, c, w, d}, ?_, isV5Config_iff.mpr ⟨a, b, c, w, d, rfl, hs_abc,
        hs_awd, hnc_v5_d⟩⟩
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> assumption
    · -- `xe + ye = 1` (`ye = 1 - xe > 1`): `Sbtw ℝ c d e`, so `{c, b, a, d, e}` is `V_5`
      have h1x : 1 < 1 - xe := by linarith
      have hd_ce : d = c + (1 / (1 - xe)) • (e - c) := by
        have hpos : 1 - xe ≠ 0 := by linarith
        have hmul : (1 - xe) • (d - c) = e - c := by
          have hye_eq : ye = 1 - xe := by linarith
          rw [he_eq, hye_eq]; module
        rw [← hmul, smul_smul, one_div_mul_cancel hpos, one_smul]; abel
      have hce : e - c ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have := hP_inj (show P xe ye = P 1 0 by dsimp [P]; rw [← he_eq, h]; module)
        linarith [this.1]
      have hs_cde : Sbtw ℝ c d e := by
        have h := sbtw_basis2_of_Ioo (p₀ := c) hce (t := 1 / (1 - xe))
          (by positivity) ((div_lt_one (by linarith)).mpr h1x)
        rwa [add_sub_cancel, ← hd_ce] at h
      refine ⟨{c, b, a, d, e}, ?_, isV5Config_iff.mpr ⟨c, b, a, d, e, rfl, hs_abc.symm, hs_cde,
        fun hcol ↦ hnc_acd (hcol.subset (by rintro z (rfl | rfl | rfl) <;> simp))⟩⟩
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> assumption
    · -- `xe + ye > 1` with `xe < 0`: `d` lies strictly inside `△ a c e`, swap `d ↔ e`!
      have hye1 : 1 < ye := by linarith
      have hd_in_ace : d = a + ((-xe / ye) • (c - a) + (1 / ye) • (e - a)) := by
        rw [he_eq]
        have c1 : -xe / ye + (1 / ye) * xe = 0 := by field_simp [hye_pos.ne']; ring
        have c2 : (1 / ye) * ye = 1 := one_div_mul_cancel hye_pos.ne'
        calc d = a + ((0 : ℝ) • (c - a) + (1 : ℝ) • (d - a)) := by module
          _ = a + ((-xe / ye + (1 / ye) * xe) • (c - a) + ((1 / ye) * ye) • (d - a)) := by
              rw [c1, c2]
          _ = a + ((-xe / ye) • (c - a) +
                (1 / ye) • (a + (xe • (c - a) + ye • (d - a)) - a)) := by module
      exact exists_v5_of_bPosition_interior ha hb hc he hd hs_abc hnc_ace
        (fun hc_col ↦ hnc_deb (hc_col.subset (by rintro z (rfl | rfl | rfl) <;> simp)))
        (div_pos (neg_pos.mpr hxe_neg) hye_pos) (div_pos zero_lt_one hye_pos)
        (by
          have : -xe / ye + 1 / ye = (1 - xe) / ye := by ring
          rw [this]
          exact (div_lt_one hye_pos).mpr (by linarith))
        hd_in_ace
  · -- `xe = 0`: `e = a + ye • (d - a)` with `ye > 0` and `ye ≠ 1` (since `d ≠ e`)
    have hye_ne1 : ye ≠ 1 := fun h1 ↦ hde (by rw [he_eq, h1, zero_smul, zero_add, one_smul]; abel)
    have had : d - a ≠ 0 := fun h0 ↦ hΔ (by rw [h0, map_zero])
    rcases lt_or_gt_of_ne hye_ne1 with hlt1 | hgt1
    · have hs_aed : Sbtw ℝ a e d := by
        have h := sbtw_basis2_of_Ioo (p₀ := a) had hye_pos hlt1
        have he0 : e = a + ye • (d - a) := by rw [he_eq, zero_smul, zero_add]
        rwa [add_sub_cancel, ← he0] at h
      refine ⟨{a, b, c, e, d}, ?_, isV5Config_iff.mpr ⟨a, b, c, e, d, rfl, hs_abc, hs_aed,
        hnc_v5_d⟩⟩
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> assumption
    · have hae : e - a ≠ 0 := by
        rw [he_sub, zero_smul, zero_add]
        exact smul_ne_zero hye_pos.ne' had
      have hd_ae : d = a + (1 / ye) • (e - a) := by
        rw [he_sub, zero_smul, zero_add, smul_smul, one_div_mul_cancel hye_pos.ne', one_smul]; abel
      have hs_ade : Sbtw ℝ a d e := by
        have h := sbtw_basis2_of_Ioo (p₀ := a) hae (div_pos zero_lt_one hye_pos)
          ((div_lt_one hye_pos).mpr hgt1)
        rwa [add_sub_cancel, ← hd_ae] at h
      refine ⟨{a, b, c, d, e}, ?_, isV5Config_iff.mpr ⟨a, b, c, d, e, rfl, hs_abc, hs_ade,
        fun hcol ↦ hnc_acd (hcol.subset (by rintro z (rfl | rfl | rfl) <;> simp))⟩⟩
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> assumption
  · -- `0 < xe`: compare `xe + ye` with `1`
    rcases lt_trichotomy (xe + ye) 1 with hlt1 | heq1 | hgt1
    · exact exists_v5_of_bPosition_interior ha hb hc hd he hs_abc hnc_acd hnc_deb
        hxe_pos hye_pos hlt1 he_eq
    · -- `xe + ye = 1` with `0 < xe, 0 < ye`: `Sbtw ℝ c e d`, so `{c, b, a, e, d}` is `V_5`
      have hcd : d - c ≠ 0 := sub_ne_zero.mpr fun h ↦ hnc_acd (by subst h; simp [collinear_pair])
      have he_cd : e = c + ye • (d - c) := by
        rw [he_eq]
        have hxe_eq : xe = 1 - ye := by linarith
        rw [hxe_eq]; module
      have hs_ced : Sbtw ℝ c e d := by
        have h := sbtw_basis2_of_Ioo (p₀ := c) hcd hye_pos (by linarith)
        rwa [add_sub_cancel, ← he_cd] at h
      refine ⟨{c, b, a, e, d}, ?_, isV5Config_iff.mpr ⟨c, b, a, e, d, rfl, hs_abc.symm, hs_ced,
        hnc_v5_d'⟩⟩
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> assumption
    · -- `xe + ye > 1` with `0 < xe, 0 < ye`: `segment a e` crosses `segment c d`
      have hsum_pos : 0 < xe + ye := by positivity
      let t := 1 / (xe + ye)
      have ht0 : 0 < t := div_pos zero_lt_one hsum_pos
      have ht1 : t < 1 := (div_lt_one hsum_pos).mpr hgt1
      let w := (1 - t) • a + t • e
      have hw_inter : segment ℝ a e ∩ segment ℝ c d = {w} := by
        ext z; simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨σ, ⟨_, _⟩, rfl⟩, ⟨μ, ⟨_, _⟩, hz⟩⟩
          have hL : (1 - σ) • a + σ • e = P (σ * xe) (σ * ye) := by
            rw [he_eq]; dsimp [P]; module
          have hR : (1 - μ) • c + μ • d = P (1 - μ) μ := by dsimp [P]; module
          obtain ⟨hx_eq, hy_eq⟩ := hP_inj (hR.symm.trans (hz.trans hL))
          have hσ : σ = t := by
            have : σ * (xe + ye) = 1 := by linarith
            dsimp [t]; field_simp [hsum_pos.ne']; linarith
          rw [hσ]
        · rintro rfl
          refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩,
            ⟨t * ye, ⟨by positivity, ?_⟩, ?_⟩⟩
          · have : 1 - t * ye = xe / (xe + ye) := by dsimp [t]; field_simp [hsum_pos.ne']; ring
            have hpos : 0 < xe / (xe + ye) := div_pos hxe_pos hsum_pos
            linarith
          · dsimp [w]; rw [he_eq]
            have cx : 1 - t * ye = t * xe := by dsimp [t]; field_simp [hsum_pos.ne']; ring
            calc (1 - t * ye) • c + (t * ye) • d
                = a + ((1 - t * ye) • (c - a) + (t * ye) • (d - a)) := by module
              _ = (1 - t) • a + t • (a + (xe • (c - a) + ye • (d - a))) := by rw [cx]; module
      have hw_comp := mem_configCompletion_of_segment_inter_eq_singleton ha he hc hd hw_inter
      have hae : a ≠ e := fun h ↦ by
        have := hP_inj (show P 0 0 = P xe ye by dsimp [P]; rw [← he_eq, ← h]; simp)
        linarith [this.2]
      have hs_awe : Sbtw ℝ a w e :=
        sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨t, ⟨ht0, ht1⟩, by
          dsimp [w]; rw [AffineMap.lineMap_apply_module]⟩, hae⟩
      refine ⟨{a, b, c, w, e}, ?_, isV5Config_iff.mpr ⟨a, b, c, w, e, rfl, hs_abc, hs_awe,
        fun hcol ↦ hnc_ace (hcol.subset (by rintro z (rfl | rfl | rfl) <;> simp))⟩⟩
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> assumption

/-- For any planar configuration `X` in B position, its point-generated convex hull lattice
$\mathscr{K}^2(X)$ is infinite. -/
theorem infinite_chLattice_of_isBPosition {X : Set EuclideanPlane} (hB : IsBPosition X) :
    Infinite (chLattice X) := by
  obtain ⟨V, hV_sub, hV5⟩ := exists_v5_subset_configCompletion_of_isBPosition hB
  let _ : Infinite (chLattice V) := infinite_chLattice_of_isV5Config hV5
  rw [← chLattice_configCompletion X]
  exact Infinite.of_injective (Sublattice.inclusion (chLattice_mono hV_sub))
    (Sublattice.inclusion_injective _)

end BPosition

end Papers.arxiv_2407_17210
