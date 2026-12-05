module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.InfinitePlanar

import PaperLib.Analysis.PolyhedralBanach.Polytope

/-!
# Five-Point Planar Configurations in B Position and General Position

Formalization of the five-point B-position characterization (`isBPosition_five_iff`,
`isBPosition_five_iff_configEquiv`), the five-point Erdős–Szekeres convex quadrilateral theorem
(`exists_convex_quad_of_five_generalPosition`), and infiniteness of $\mathscr{K}^2(X)$ for five
planar points in general position (`infinite_chLattice_of_five_generalPosition`) from Section 4 of
Carles Cardó, *Convex hull lattices point generated* (`arXiv:2407.17210v1`).
-/

public section

namespace Papers.arxiv_2407_17210

open Set

section BPosition

/-- Every planar $V_5$ configuration is in B position. -/
lemma IsV5Config.isBPosition {X : Set EuclideanPlane} (hX : IsV5Config X) : IsBPosition X := by
  rw [isV5Config_iff] at hX
  rcases hX with ⟨a, b, c, d, e, rfl, hs_abc, hs_ade, hnc⟩
  have hac : a ≠ c := hs_abc.left_ne_right
  obtain ⟨α, hα0, _, hb_eq⟩ := exists_Ioo_of_sbtw hs_abc
  obtain ⟨β, hβ0, hβ1, hd_eq⟩ := exists_Ioo_of_sbtw hs_ade
  have hΔ : perpLin (c - a) (e - a) ≠ 0 := fun h0 ↦ hnc <|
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
  rw [isBPosition_iff_verbatim]
  refine ⟨a, by simp, b, by simp, c, by simp, d, by simp, e, by simp, hs_abc, ?_, ?_⟩
  · rw [mem_openHalfPlane_iff_perpLin hac]
    have hd_sub : d - a = β • (e - a) := by rw [hd_eq]; abel
    rw [hd_sub, map_smul, smul_eq_mul]
    nlinarith [sq_pos_of_ne_zero hΔ]
  · intro hcol_deb
    have hde : d ≠ e := hs_ade.ne_right
    have hsp_de : affineSpan ℝ ({d, e} : Set EuclideanPlane) = affineSpan ℝ {a, e} := by
      have hcol_ade := hs_ade.wbtw.collinear
      exact (hcol_ade.affineSpan_eq_of_ne (by simp) (by simp) hde).trans
        (hcol_ade.affineSpan_eq_of_ne (by simp) (by simp) hs_ade.left_ne_right).symm
    have hb_ae : b ∈ affineSpan ℝ ({a, e} : Set EuclideanPlane) :=
      hsp_de ▸ hcol_deb.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hde
    have hp := (mem_affineSpan_pair_iff_perpLin hs_ade.left_ne_right).mp hb_ae
    have hb_sub : b - a = α • (c - a) := by rw [hb_eq]; abel
    rw [hb_sub, map_smul, smul_eq_mul] at hp
    have hanti : perpLin (e - a) (c - a) = -perpLin (c - a) (e - a) := by
      simp [perpLin_apply]; ring
    rw [hanti] at hp
    exact hΔ (neg_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hα0.ne'))

/-- Every planar $R$ configuration is in B position. -/
lemma IsRConfig.isBPosition {X : Set EuclideanPlane} (hX : IsRConfig X) : IsBPosition X := by
  rw [isRConfig_iff] at hX
  rcases hX with ⟨a, b, c, d, e, rfl, hs_abc, hnc_acd, he_int, hnc_deb⟩
  obtain ⟨x, y, hx0, hy0, _, he_eq⟩ := (mem_interior_triangle_iff_coords hnc_acd).mp he_int
  have hac : a ≠ c := hs_abc.left_ne_right
  have hΔ : perpLin (c - a) (d - a) ≠ 0 := mt (collinear_insert_pair_iff hac).mpr hnc_acd
  rw [isBPosition_iff_verbatim]
  refine ⟨a, by simp, b, by simp, c, by simp, d, by simp, e, by simp, hs_abc, ?_, hnc_deb⟩
  rw [mem_openHalfPlane_iff_perpLin hac]
  have he_sub : e - a = x • (c - a) + y • (d - a) := by rw [he_eq]; abel
  rw [he_sub, map_add, map_smul, map_smul, perpLin_self]
  simp only [smul_eq_mul, mul_zero, zero_add]
  nlinarith [sq_pos_of_ne_zero hΔ]

/-- Every planar $R'$ configuration is in B position. -/
lemma IsRPrimeConfig.isBPosition {X : Set EuclideanPlane} (hX : IsRPrimeConfig X) :
    IsBPosition X := by
  rw [isRPrimeConfig_iff] at hX
  rcases hX with ⟨a, b, c, d, e, rfl, hde, hs_abc, he_hp, _, hnc_deb⟩
  exact isBPosition_iff.mpr
    ⟨a, by simp, b, by simp, c, by simp, d, by simp, e, by simp, hde, hs_abc, he_hp, hnc_deb⟩

/-- Direct five-point B-position classification: a planar configuration `X` of cardinality `5` is
in B position iff `IsV5Config X ∨ IsRConfig X ∨ IsRPrimeConfig X`. -/
theorem isBPosition_five_iff {X : Set EuclideanPlane} (hfin : X.Finite) (hcard : X.ncard = 5) :
    IsBPosition X ↔ IsV5Config X ∨ IsRConfig X ∨ IsRPrimeConfig X := by
  refine ⟨fun hB ↦ ?_, fun h ↦ h.elim IsV5Config.isBPosition
    (fun h' ↦ h'.elim IsRConfig.isBPosition IsRPrimeConfig.isBPosition)⟩
  rw [isBPosition_iff] at hB
  rcases hB with ⟨a, ha, b, hb, c, hc, d, hd, e, he, hde, hs_abc, he_hp, hnc_deb⟩
  have hac : a ≠ c := hs_abc.left_ne_right
  have hprod := (mem_openHalfPlane_iff_perpLin hac).mp he_hp
  have hΔ : perpLin (c - a) (d - a) ≠ 0 := left_ne_zero_of_mul hprod.ne'
  have hnc_acd : ¬ Collinear ℝ ({a, c, d} : Set EuclideanPlane) :=
    fun hc_col ↦ hΔ ((collinear_insert_pair_iff hac).mp hc_col)
  obtain ⟨xe, ye, he_sub⟩ := basis2_decomp hΔ (e - a)
  have he_eq : e = a + xe • (c - a) + ye • (d - a) := by
    rw [add_assoc, ← he_sub]; abel
  have hye_pos : 0 < ye := by
    have hpe : perpLin (c - a) (e - a) = ye * perpLin (c - a) (d - a) := by
      rw [he_sub, map_add, map_smul, map_smul, perpLin_self]; simp [smul_eq_mul]
    rw [hpe] at hprod; nlinarith [sq_pos_of_ne_zero hΔ]
  -- All 5 points `{a, b, c, d, e}` are distinct, so `X = {a, b, c, d, e}`!
  have hd_not_ac : d ∉ affineSpan ℝ ({a, c} : Set EuclideanPlane) :=
    mt (mem_affineSpan_pair_iff_perpLin hac).mp hΔ
  have he_not_ac : e ∉ affineSpan ℝ ({a, c} : Set EuclideanPlane) :=
    mt (mem_affineSpan_pair_iff_perpLin hac).mp (right_ne_zero_of_mul hprod.ne')
  have hb_ac : b ∈ affineSpan ℝ ({a, c} : Set EuclideanPlane) := by
    obtain ⟨t, _, _, hbt⟩ := exists_Ioo_of_sbtw hs_abc
    have hlm := AffineMap.lineMap_mem t (subset_affineSpan ℝ _ (mem_insert a _))
      (subset_affineSpan ℝ _ (mem_insert_of_mem a (mem_singleton c)))
    have heq : AffineMap.lineMap a c t = b := by
      rw [hbt, AffineMap.lineMap_apply_module]; module
    rwa [heq] at hlm
  have hX_eq : X = {a, b, c, d, e} := by
    refine (Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl | rfl | rfl | rfl) <;> assumption)
      ?_ hfin).symm
    have h5 : ({a, b, c, d, e} : Set EuclideanPlane).ncard = 5 := by
      rw [ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_insert_of_notMem,
        ncard_pair hde]
      · simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨fun h ↦ hd_not_ac (h ▸ subset_affineSpan ℝ _ (by simp)),
          fun h ↦ he_not_ac (h ▸ subset_affineSpan ℝ _ (by simp))⟩
      · simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hs_abc.ne_right, fun h ↦ hd_not_ac (h ▸ hb_ac), fun h ↦ he_not_ac (h ▸ hb_ac)⟩
      · simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hs_abc.left_ne, hs_abc.left_ne_right,
          fun h ↦ hd_not_ac (h ▸ subset_affineSpan ℝ _ (by simp)),
          fun h ↦ he_not_ac (h ▸ subset_affineSpan ℝ _ (by simp))⟩
    omega
  subst hX_eq
  -- Check boundary cases `xe = 0` (`a, d, e` collinear) and `xe + ye = 1` (`c, d, e` collinear)
  by_cases hxe0 : xe = 0
  · left
    subst hxe0
    have hye_ne1 : ye ≠ 1 := fun h1 ↦ hde (by rw [he_eq, h1, zero_smul, add_zero, one_smul]; abel)
    have had : d - a ≠ 0 := fun h0 ↦ hΔ (by rw [h0, map_zero])
    rcases lt_or_gt_of_ne hye_ne1 with hlt1 | hgt1
    · have hs_aed : Sbtw ℝ a e d := by
        have h := sbtw_basis2_of_Ioo (p₀ := a) had hye_pos hlt1
        have he0 : e = a + ye • (d - a) := by rw [he_eq, zero_smul, add_zero]
        rwa [add_sub_cancel, ← he0] at h
      exact isV5Config_iff.mpr ⟨a, b, c, e, d,
        by ext z; simp; tauto, hs_abc, hs_aed,
        fun hc_col ↦ hnc_acd (hc_col.subset (by rintro z (rfl | rfl | rfl) <;> simp))⟩
    · have hae : e - a ≠ 0 := by
        rw [he_sub, zero_smul, zero_add]; exact smul_ne_zero hye_pos.ne' had
      have hd_ae : d = a + (1 / ye) • (e - a) := by
        rw [he_sub, zero_smul, zero_add, smul_smul, one_div_mul_cancel hye_pos.ne', one_smul]; abel
      have hs_ade : Sbtw ℝ a d e := by
        have h := sbtw_basis2_of_Ioo (p₀ := a) hae (div_pos zero_lt_one hye_pos)
          ((div_lt_one hye_pos).mpr hgt1)
        rwa [add_sub_cancel, ← hd_ae] at h
      exact isV5Config_iff.mpr ⟨a, b, c, d, e, rfl, hs_abc, hs_ade,
        fun hc_col ↦ hnc_acd (hc_col.subset (by rintro z (rfl | rfl | rfl) <;> simp))⟩
  by_cases hsum1 : xe + ye = 1
  · left
    have hcd : d - c ≠ 0 := sub_ne_zero.mpr fun h ↦ hnc_acd (by subst h; simp [collinear_pair])
    have he_cd : e = c + ye • (d - c) := by
      rw [he_eq]; have : xe = 1 - ye := by linarith
      rw [this]; module
    rcases lt_or_gt_of_ne (fun h1 : ye = 1 ↦ hxe0 (by linarith)) with hlt1 | hgt1
    · have hs_ced : Sbtw ℝ c e d := by
        have h := sbtw_basis2_of_Ioo (p₀ := c) hcd hye_pos hlt1
        rwa [add_sub_cancel, ← he_cd] at h
      exact isV5Config_iff.mpr ⟨c, b, a, e, d,
        by ext z; simp; tauto, hs_abc.symm, hs_ced,
        fun hc_col ↦ hnc_acd (hc_col.subset (by rintro z (rfl | rfl | rfl) <;> simp))⟩
    · have hce : e - c ≠ 0 := by
        have : e - c = ye • (d - c) := by rw [he_cd]; abel
        rw [this]; exact smul_ne_zero hye_pos.ne' hcd
      have hd_ce : d = c + (1 / ye) • (e - c) := by
        have : e - c = ye • (d - c) := by rw [he_cd]; abel
        rw [this, smul_smul, one_div_mul_cancel hye_pos.ne', one_smul]; abel
      have hs_cde : Sbtw ℝ c d e := by
        have h := sbtw_basis2_of_Ioo (p₀ := c) hce (div_pos zero_lt_one hye_pos)
          ((div_lt_one hye_pos).mpr hgt1)
        rwa [add_sub_cancel, ← hd_ce] at h
      exact isV5Config_iff.mpr ⟨c, b, a, d, e,
        by ext z; simp; tauto, hs_abc.symm, hs_cde,
        fun hc_col ↦ hnc_acd (hc_col.subset (by rintro z (rfl | rfl | rfl) <;> simp))⟩
  -- General position of `{a, c, d, e}`: `xe ≠ 0`, `ye > 0`, `xe + ye ≠ 1`
  right
  -- Radon sign cases on `(1 - xe - ye, xe, ye)`!
  rcases lt_or_gt_of_ne hxe0 with hxe_neg | hxe_pos
  · rcases lt_or_gt_of_ne hsum1 with hsum_lt | hsum_gt
    · -- `xe < 0`, `ye > 0`, `1 - xe - ye > 0`: `(2, 2)` Radon split `{c, e}` vs `{a, d}` -> `R'`!
      right
      refine isRPrimeConfig_iff.mpr ⟨a, b, c, d, e, rfl, hde, hs_abc, he_hp, ?_, hnc_deb⟩
      -- Separate each of `a, c, d, e` from the convex hull of the other three!
      rw [inConvexPosition_iff]
      have hP (x y : ℝ) :
          perpLin (c - a) (a + x • (c - a) + y • (d - a) - a) = y * perpLin (c - a) (d - a) ∧
          perpLin (d - a) (a + x • (c - a) + y • (d - a) - a) = -x * perpLin (c - a) (d - a) := by
        have hsub : a + x • (c - a) + y • (d - a) - a = x • (c - a) + y • (d - a) := by abel
        have hanti : perpLin (d - a) (c - a) = -perpLin (c - a) (d - a) := by
          simp [perpLin_apply]; ring
        rw [hsub]
        exact ⟨by rw [map_add, map_smul, map_smul, perpLin_self, smul_zero, zero_add, smul_eq_mul],
          by rw [map_add, map_smul, map_smul, perpLin_self, hanti, smul_zero, add_zero,
               smul_eq_mul, mul_neg, neg_mul]⟩
      let Δ := perpLin (c - a) (d - a)
      let ξ : EuclideanPlane →ₗ[ℝ] ℝ := (Δ⁻¹) • (-perpLin (d - a))
      let η : EuclideanPlane →ₗ[ℝ] ℝ := (Δ⁻¹) • perpLin (c - a)
      have hξη (q : EuclideanPlane) (x y : ℝ) (hq : q = a + x • (c - a) + y • (d - a)) :
          ξ (q - a) = x ∧ η (q - a) = y := by
        subst hq
        obtain ⟨h1, h2⟩ := hP x y
        exact ⟨by simp only [ξ, LinearMap.smul_apply, LinearMap.neg_apply, h2, smul_eq_mul];
                  dsimp [Δ] at hΔ ⊢; field_simp [hΔ],
          by simp only [η, LinearMap.smul_apply, h1, smul_eq_mul];
             dsimp [Δ] at hΔ ⊢; field_simp [hΔ]⟩
      have ha_c := hξη a 0 0 (by simp)
      have hc_c := hξη c 1 0 (by simp)
      have hd_c := hξη d 0 1 (by simp)
      have he_c := hξη e xe ye he_eq
      rintro z (hza | hzc | hzd | hze) hz_hull
      · -- `z = a`: separate via `-(ye • ξ + (1 - xe) • η)`
        subst hza
        let ℓ := -(ye • ξ + (1 - xe) • η)
        refine notMem_convexHull_of_linear_lt (S := {z, c, d, e} \ {z}) ℓ
          (c := ℓ z - min ye (1 - xe)) (fun q ⟨hq, hqa⟩ ↦ ?_)
          (by have : 0 < min ye (1 - xe) := lt_min hye_pos (by linarith); linarith) hz_hull
        have hge : min ye (1 - xe) ≤ (ye • ξ + (1 - xe) • η) (q - z) := by
          rcases hq with hqz | hqc | hqd | hqe
          · exact absurd hqz hqa
          · rw [hqc]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hc_c.1, hc_c.2, mul_one, mul_zero, add_zero]; exact min_le_left _ _
          · rw [hqd]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hd_c.1, hd_c.2, mul_zero, mul_one, zero_add]; exact min_le_right _ _
          · rw [hqe]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              he_c.1, he_c.2]
            have : ye * xe + (1 - xe) * ye = ye := by ring
            rw [this]; exact min_le_left _ _
        simp only [ℓ, LinearMap.neg_apply]; rw [map_sub] at hge; linarith
      · -- `z = c`: `ξ` is `1` at `c` and `≤ 0` on `{a, d, e}`
        subst hzc
        refine notMem_convexHull_of_linear_lt (S := {a, z, d, e} \ {z}) ξ (c := ξ a)
          (fun q ⟨hq, hqc⟩ ↦ ?_)
          (by have := hc_c.1; rw [map_sub] at this; linarith) hz_hull
        have hle : ξ (q - a) ≤ 0 := by
          rcases hq with hqa | hqz | hqd | hqe
          · rw [hqa]; linarith [ha_c.1]
          · exact absurd hqz hqc
          · rw [hqd]; linarith [hd_c.1]
          · rw [hqe]; linarith [he_c.1]
        rw [map_sub] at hle; linarith
      · -- `z = d`: separate via `ye • ξ + (1 - xe) • η`
        subst hzd
        let ℓ := ye • ξ + (1 - xe) • η
        refine notMem_convexHull_of_linear_lt (S := {a, c, z, e} \ {z}) ℓ (c := ℓ a + ye)
          (fun q ⟨hq, hqd⟩ ↦ ?_)
          (by
            have : ℓ (z - a) = 1 - xe := by
              simp only [ℓ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hd_c.1, hd_c.2]
              ring
            rw [map_sub] at this; linarith) hz_hull
        have hle : ℓ (q - a) ≤ ye := by
          rcases hq with hqa | hqc | hqz | hqe
          · rw [hqa]
            simp only [ℓ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ha_c.1, ha_c.2]
            linarith
          · rw [hqc]
            simp only [ℓ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hc_c.1, hc_c.2]
            linarith
          · exact absurd hqz hqd
          · rw [hqe]
            simp only [ℓ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he_c.1, he_c.2]
            linarith [show ye * xe + (1 - xe) * ye = ye by ring]
        rw [map_sub] at hle; linarith
      · -- `z = e`: `-ξ` is `-xe > 0` at `e` and `≤ 0` on `{a, c, d}`!
        subst hze
        refine notMem_convexHull_of_linear_lt (S := {a, c, d, z} \ {z}) (-ξ) (c := -ξ a)
          (fun q ⟨hq, hqe⟩ ↦ ?_)
          (by have := he_c.1; simp only [LinearMap.neg_apply]; rw [map_sub] at this; linarith)
          hz_hull
        have hge : 0 ≤ ξ (q - a) := by
          rcases hq with hqa | hqc | hqd | hqz
          · rw [hqa]; linarith [ha_c.1]
          · rw [hqc]; linarith [hc_c.1]
          · rw [hqd]; linarith [hd_c.1]
          · exact absurd hqz hqe
        simp only [LinearMap.neg_apply]; rw [map_sub] at hge; linarith
    · -- `xe < 0`, `ye > 0`, `xe + ye > 1`: `d` is strictly inside `△ a c e`, so `IsRConfig`!
      left
      have hnc_ace : ¬ Collinear ℝ ({a, c, e} : Set EuclideanPlane) := fun hcol ↦ by
        have h0 := (collinear_insert_pair_iff hac).mp hcol
        rw [he_sub, map_add, map_smul, map_smul, perpLin_self] at h0
        simp only [smul_eq_mul, mul_zero, zero_add] at h0
        exact (mul_eq_zero.mp h0).elim hye_pos.ne' hΔ
      refine isRConfig_iff.mpr ⟨a, b, c, e, d, by ext z; simp; tauto, hs_abc, hnc_ace, ?_,
        fun hc_col ↦ hnc_deb (hc_col.subset (by rintro z (rfl | rfl | rfl) <;> simp))⟩
      rw [mem_interior_triangle_iff_coords hnc_ace]
      refine ⟨-xe / ye, 1 / ye, div_pos (neg_pos.mpr hxe_neg) hye_pos,
        div_pos zero_lt_one hye_pos, ?_, ?_⟩
      · have : -xe / ye + 1 / ye = (1 - xe) / ye := by ring
        rw [this]; exact (div_lt_one hye_pos).mpr (by linarith)
      · rw [he_eq]
        have c1 : -xe / ye + (1 / ye) * xe = 0 := by field_simp [hye_pos.ne']; ring
        have c2 : (1 / ye) * ye = 1 := one_div_mul_cancel hye_pos.ne'
        calc d = a + (0 : ℝ) • (c - a) + (1 : ℝ) • (d - a) := by module
          _ = a + (-xe / ye + (1 / ye) * xe) • (c - a) + ((1 / ye) * ye) • (d - a) := by
              rw [c1, c2]
          _ = a + (-xe / ye) • (c - a) +
                (1 / ye) • (a + xe • (c - a) + ye • (d - a) - a) := by module
  · rcases lt_or_gt_of_ne hsum1 with hsum_lt | hsum_gt
    · -- `0 < xe`, `0 < ye`, `xe + ye < 1`: `e` is strictly inside `△ a c d`, so `IsRConfig`!
      left
      exact isRConfig_iff.mpr ⟨a, b, c, d, e, rfl, hs_abc, hnc_acd,
        (mem_interior_triangle_iff_coords hnc_acd).mpr ⟨xe, ye, hxe_pos, hye_pos, hsum_lt, he_eq⟩,
        hnc_deb⟩
    · -- `0 < xe`, `0 < ye`, `xe + ye > 1`: `(2, 2)` Radon split `{a, e}` vs `{c, d}` -> `R'`!
      right
      refine isRPrimeConfig_iff.mpr ⟨a, b, c, d, e, rfl, hde, hs_abc, he_hp, ?_, hnc_deb⟩
      rw [inConvexPosition_iff]
      let Δ := perpLin (c - a) (d - a)
      let ξ : EuclideanPlane →ₗ[ℝ] ℝ := (Δ⁻¹) • (-perpLin (d - a))
      let η : EuclideanPlane →ₗ[ℝ] ℝ := (Δ⁻¹) • perpLin (c - a)
      have hξη (q : EuclideanPlane) (x y : ℝ) (hq : q = a + x • (c - a) + y • (d - a)) :
          ξ (q - a) = x ∧ η (q - a) = y := by
        subst hq
        have hsub : a + x • (c - a) + y • (d - a) - a = x • (c - a) + y • (d - a) := by abel
        have hanti : perpLin (d - a) (c - a) = -Δ := by simp [Δ, perpLin_apply]; ring
        have h1 : perpLin (c - a) (x • (c - a) + y • (d - a)) = y * Δ := by
          rw [map_add, map_smul, map_smul, perpLin_self, smul_zero, zero_add, smul_eq_mul]
        have h2 : perpLin (d - a) (x • (c - a) + y • (d - a)) = -x * Δ := by
          rw [map_add, map_smul, map_smul, perpLin_self, hanti, smul_zero, add_zero,
            smul_eq_mul, mul_neg, neg_mul]
        rw [hsub]
        exact ⟨by simp only [ξ, LinearMap.smul_apply, LinearMap.neg_apply, h2, smul_eq_mul];
                  dsimp [Δ] at hΔ ⊢; field_simp [hΔ],
          by simp only [η, LinearMap.smul_apply, h1, smul_eq_mul];
             dsimp [Δ] at hΔ ⊢; field_simp [hΔ]⟩
      have ha_c := hξη a 0 0 (by simp)
      have hc_c := hξη c 1 0 (by simp)
      have hd_c := hξη d 0 1 (by simp)
      have he_c := hξη e xe ye he_eq
      rintro z (hza | hzc | hzd | hze) hz_hull
      · -- `z = a`: `-(ξ + η)` is `0` at `a` and `≤ -1 < 0` on `{c, d, e}`
        subst hza
        let ℓ := -(ξ + η)
        refine notMem_convexHull_of_linear_lt (S := {z, c, d, e} \ {z}) ℓ (c := ℓ z - 1)
          (fun q ⟨hq, hqa⟩ ↦ ?_) (by linarith) hz_hull
        have hge : 1 ≤ (ξ + η) (q - z) := by
          rcases hq with hqz | hqc | hqd | hqe
          · exact absurd hqz hqa
          · rw [hqc]; simp only [LinearMap.add_apply, hc_c.1, hc_c.2]; norm_num
          · rw [hqd]; simp only [LinearMap.add_apply, hd_c.1, hd_c.2]; norm_num
          · rw [hqe]; simp only [LinearMap.add_apply, he_c.1, he_c.2]; linarith
        simp only [ℓ, LinearMap.neg_apply]; rw [map_sub] at hge; linarith
      · -- `z = c`: `ye • ξ - xe • η` is `ye > 0` at `c` and `≤ 0` on `{a, d, e}`!
        subst hzc
        let ℓ := ye • ξ - xe • η
        refine notMem_convexHull_of_linear_lt (S := {a, z, d, e} \ {z}) ℓ (c := ℓ a)
          (fun q ⟨hq, hqc⟩ ↦ ?_)
          (by
            have : ℓ (z - a) = ye := by
              simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hc_c.1, hc_c.2]
              ring
            rw [map_sub] at this; linarith) hz_hull
        have hle : ℓ (q - a) ≤ 0 := by
          rcases hq with hqa | hqz | hqd | hqe
          · rw [hqa]
            simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ha_c.1, ha_c.2]
            linarith
          · exact absurd hqz hqc
          · rw [hqd]
            simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hd_c.1, hd_c.2]
            linarith
          · rw [hqe]
            simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, he_c.1, he_c.2]
            linarith
        rw [map_sub] at hle; linarith
      · -- `z = d`: `xe • η - ye • ξ` is `xe > 0` at `d` and `≤ 0` on `{a, c, e}`!
        subst hzd
        let ℓ := xe • η - ye • ξ
        refine notMem_convexHull_of_linear_lt (S := {a, c, z, e} \ {z}) ℓ (c := ℓ a)
          (fun q ⟨hq, hqd⟩ ↦ ?_)
          (by
            have : ℓ (z - a) = xe := by
              simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hd_c.1, hd_c.2]
              ring
            rw [map_sub] at this; linarith) hz_hull
        have hle : ℓ (q - a) ≤ 0 := by
          rcases hq with hqa | hqc | hqz | hqe
          · rw [hqa]
            simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ha_c.1, ha_c.2]
            linarith
          · rw [hqc]
            simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hc_c.1, hc_c.2]
            linarith
          · exact absurd hqz hqd
          · rw [hqe]
            simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, he_c.1, he_c.2]
            linarith
        rw [map_sub] at hle; linarith
      · -- `z = e`: `ξ + η` is `xe + ye > 1` at `e` and `≤ 1` on `{a, c, d}`!
        subst hze
        let ℓ := ξ + η
        refine notMem_convexHull_of_linear_lt (S := {a, c, d, z} \ {z}) ℓ (c := ℓ a + 1)
          (fun q ⟨hq, hqe⟩ ↦ ?_)
          (by
            have : ℓ (z - a) = xe + ye := by
              simp only [ℓ, LinearMap.add_apply, he_c.1, he_c.2]
            rw [map_sub] at this; linarith) hz_hull
        have hle : ℓ (q - a) ≤ 1 := by
          rcases hq with hqa | hqc | hqd | hqz
          · rw [hqa]; simp only [ℓ, LinearMap.add_apply, ha_c.1, ha_c.2]; norm_num
          · rw [hqc]; simp only [ℓ, LinearMap.add_apply, hc_c.1, hc_c.2]; norm_num
          · rw [hqd]; simp only [ℓ, LinearMap.add_apply, hd_c.1, hd_c.2]; norm_num
          · exact absurd hqz hqe
        rw [map_sub] at hle; linarith

/-- Configuration-equivalence invariance of five-point B position: a planar configuration `X` of
cardinality `5` is in B position iff `X` is equivalent to a $V_5$, $R$, or $R'$ configuration. -/
theorem isBPosition_five_iff_configEquiv {X : Set EuclideanPlane} (hfin : X.Finite)
    (hcard : X.ncard = 5) :
    IsBPosition X ↔
      (∃ Y, IsV5Config Y ∧ ConfigEquiv X Y) ∨
      (∃ Y, IsRConfig Y ∧ ConfigEquiv X Y) ∨
      (∃ Y, IsRPrimeConfig Y ∧ ConfigEquiv X Y) := by
  refine ⟨fun hB ↦ ?_, ?_⟩
  · rcases (isBPosition_five_iff hfin hcard).mp hB with hV | hR | hR'
    · exact Or.inl ⟨X, hV, ConfigEquiv.refl X⟩
    · exact Or.inr (Or.inl ⟨X, hR, ConfigEquiv.refl X⟩)
    · exact Or.inr (Or.inr ⟨X, hR', ConfigEquiv.refl X⟩)
  · -- Conversely, transfer `Sbtw`, non-collinearity, and same-side via `ConfigIso`!
    have transfer_bpos {Y : Set EuclideanPlane} (hBY : IsBPosition Y)
        (hYfin : Y.Finite) (hY5 : Y.ncard = 5) (heq : ConfigEquiv X Y) : IsBPosition X := by
      obtain ⟨f⟩ := configEquiv_def.mp heq.symm
      rw [isBPosition_iff] at hBY
      rcases hBY with ⟨a, ha, b, hb, c, hc, d, hd, e, he, hde, hs_abc, he_hp, hnc_deb⟩
      let a' := (f ⟨a, ha⟩).1; let b' := (f ⟨b, hb⟩).1; let c' := (f ⟨c, hc⟩).1
      let d' := (f ⟨d, hd⟩).1; let e' := (f ⟨e, he⟩).1
      have hs' : Sbtw ℝ a' b' c' := f.sbtw_iff.mpr hs_abc
      have hde' : d' ≠ e' :=
        Subtype.coe_injective.ne ((EquivLike.injective f).ne (Subtype.coe_injective.ne_iff.mp hde))
      have hnc_deb' : ¬ Collinear ℝ ({d', e', b'} : Set EuclideanPlane) := by
        simpa [d', e', b', image_insert_eq, image_singleton] using
          (f.collinear_iff ({⟨d, hd⟩, ⟨e, he⟩, ⟨b, hb⟩} : Set Y)).not.mpr
            (by simpa [image_insert_eq, image_singleton] using hnc_deb)
      have hac : a ≠ c := hs_abc.left_ne_right
      have hprod := (mem_openHalfPlane_iff_perpLin hac).mp he_hp
      have hnc_acd : ¬ Collinear ℝ ({a, c, d} : Set EuclideanPlane) :=
        mt (collinear_insert_pair_iff hac).mp (left_ne_zero_of_mul hprod.ne')
      have hnc_ace : ¬ Collinear ℝ ({a, c, e} : Set EuclideanPlane) :=
        mt (collinear_insert_pair_iff hac).mp (right_ne_zero_of_mul hprod.ne')
      have hnc_acd' : ¬ Collinear ℝ ({a', c', d'} : Set EuclideanPlane) := by
        simpa [a', c', d', image_insert_eq, image_singleton] using
          (f.collinear_iff ({⟨a, ha⟩, ⟨c, hc⟩, ⟨d, hd⟩} : Set Y)).not.mpr
            (by simpa [image_insert_eq, image_singleton] using hnc_acd)
      have hnc_ace' : ¬ Collinear ℝ ({a', c', e'} : Set EuclideanPlane) := by
        simpa [a', c', e', image_insert_eq, image_singleton] using
          (f.collinear_iff ({⟨a, ha⟩, ⟨c, hc⟩, ⟨e, he⟩} : Set Y)).not.mpr
            (by simpa [image_insert_eq, image_singleton] using hnc_ace)
      have hac' : a' ≠ c' := hs'.left_ne_right
      have hld' : perpLin (c' - a') (d' - a') ≠ 0 :=
        mt (collinear_insert_pair_iff hac').mpr hnc_acd'
      have hle' : perpLin (c' - a') (e' - a') ≠ 0 :=
        mt (collinear_insert_pair_iff hac').mpr hnc_ace'
      -- Show `d'` and `e'` lie on the SAME side of `a'c'`: if opposite, `segment d' e'` crosses
      -- `line(a', c')` at `p`, forcing a `rchOperator` relation absent in `Y`!
      have hsame_sign : 0 < perpLin (c' - a') (d' - a') * perpLin (c' - a') (e' - a') := by
        by_contra hnot_pos
        have hneg : perpLin (c' - a') (d' - a') * perpLin (c' - a') (e' - a') < 0 :=
          lt_of_le_of_ne (not_lt.mp hnot_pos) (mul_ne_zero hld' hle')
        -- In `Y`, `d` and `e` have strictly positive `φ(x) = perpLin (c - a) (x - a)` (up to sign),
        -- so NO point of `{a, b, c}` lies in `convexHull {u, d, e}` for a single `u ∈ {a, c}`
        -- except `u` itself!
        have hY_no_cross (u v : Y) (hu : u.1 ∈ ({a, c} : Set EuclideanPlane))
            (hv : v.1 ∈ ({a, b, c} : Set EuclideanPlane)) (huv : v ≠ u) :
            v ∉ rchOperator Y ({u, ⟨d, hd⟩, ⟨e, he⟩} : Set Y) := by
          rw [mem_rchOperator_iff]
          simp only [image_insert_eq, image_singleton]
          intro hvhull
          obtain ⟨w, hw0, _, hwsum, hwcomb⟩ := exists_weights_fin ![u.1, d, e]
            (by rintro _ (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]) hvhull
          rw [Fin.sum_univ_three] at hwsum hwcomb
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hwcomb
          have hv_ac : v.1 ∈ affineSpan ℝ ({a, c} : Set EuclideanPlane) := by
            rcases hv with hv1 | hv1 | hv1
            · rw [hv1]; exact subset_affineSpan ℝ _ (by simp)
            · rw [hv1]
              obtain ⟨t, _, _, hbt⟩ := exists_Ioo_of_sbtw hs_abc
              have hlm := AffineMap.lineMap_mem t (subset_affineSpan ℝ _ (mem_insert a _))
                (subset_affineSpan ℝ _ (mem_insert_of_mem a (mem_singleton c)))
              have heq : AffineMap.lineMap a c t = b := by
                rw [hbt, AffineMap.lineMap_apply_module]; module
              rwa [heq] at hlm
            · rw [hv1]; exact subset_affineSpan ℝ _ (by simp)
          have hu_ac : u.1 ∈ affineSpan ℝ ({a, c} : Set EuclideanPlane) :=
            subset_affineSpan ℝ _ hu
          have hφv := (mem_affineSpan_pair_iff_perpLin hac).mp hv_ac
          have hφu := (mem_affineSpan_pair_iff_perpLin hac).mp hu_ac
          have hsub : w 0 • (u.1 - a) + w 1 • (d - a) + w 2 • (e - a) = v.1 - a := by
            calc w 0 • (u.1 - a) + w 1 • (d - a) + w 2 • (e - a)
                = (w 0 • u.1 + w 1 • d + w 2 • e) - (w 0 + w 1 + w 2) • a := by module
              _ = v.1 - a := by rw [hwcomb, hwsum, one_smul]
          have hlin := congrArg (perpLin (c - a)) hsub
          simp only [map_add, map_smul, smul_eq_mul, hφu, hφv, mul_zero, zero_add] at hlin
          have hw12 : w 1 = 0 ∧ w 2 = 0 := by
            by_contra hnot0
            rcases eq_or_lt_of_le (hw0 1) with hw1_0 | hw1_pos
            · have hw2_pos : 0 < w 2 := lt_of_le_of_ne (hw0 2) fun h2 ↦ hnot0 ⟨hw1_0.symm, h2.symm⟩
              rw [← hw1_0, zero_mul, zero_add] at hlin
              exact (mul_eq_zero.mp hlin).elim hw2_pos.ne' (right_ne_zero_of_mul hprod.ne')
            · rcases mul_pos_iff.mp hprod with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;> nlinarith [hw0 2]
          have hw0_1 : w 0 = 1 := by linarith
          have hvu : v.1 = u.1 := by rw [← hwcomb, hw12.1, hw12.2, hw0_1]; simp
          exact huv (Subtype.ext hvu)
        -- Now compute the crossing point `p ∈ openSegment d' e' ∩ affineSpan {a', c'}` in `X`!
        let ld := perpLin (c' - a') (d' - a')
        let le := perpLin (c' - a') (e' - a')
        have hdiff_ne : ld - le ≠ 0 := fun h0 ↦ by
          have hneg' : ld * le < 0 := hneg
          rw [sub_eq_zero.mp h0] at hneg'
          nlinarith
        let μ := ld / (ld - le)
        have hμ0 : 0 < μ := by
          rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact div_pos h1 (by dsimp [ld, le]; linarith)
          · exact div_pos_of_neg_of_neg h1 (by dsimp [ld, le]; linarith)
        have hμ1 : μ < 1 := by
          have : 1 - μ = -le / (ld - le) := by dsimp [μ]; field_simp [hdiff_ne]; ring
          have hpos : 0 < -le / (ld - le) := by
            rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact div_pos (by dsimp [le]; linarith) (by dsimp [ld, le]; linarith)
            · exact div_pos_of_neg_of_neg (by dsimp [le]; linarith) (by dsimp [ld, le]; linarith)
          linarith
        let p := (1 - μ) • d' + μ • e'
        have hp_seg : p ∈ segment ℝ d' e' := ⟨1 - μ, μ, (sub_pos.mpr hμ1).le, hμ0.le, by ring, rfl⟩
        have hp_line : p ∈ affineSpan ℝ ({a', c'} : Set EuclideanPlane) :=
          (mem_affineSpan_pair_iff_perpLin hac').mpr <| by
            have hsub : p - a' = (1 - μ) • (d' - a') + μ • (e' - a') := by dsimp [p]; module
            rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            change (1 - μ) * ld + μ * le = 0
            dsimp [μ]; field_simp [hdiff_ne]; ring
        obtain ⟨s, hs_p⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp_line
        obtain ⟨α', hα'0, hα'1, hb'_eq⟩ := exists_Ioo_of_sbtw hs'
        have hp_eq : p = a' + s • (c' - a') := by
          rw [← hs_p, AffineMap.lineMap_apply_module]; module
        -- Case split on `s` vs `α'`:
        have mem_ch_ude {u₀ v₀ : EuclideanPlane} (hq_seg : v₀ ∈ segment ℝ u₀ p) :
            v₀ ∈ convexHull ℝ ({u₀, d', e'} : Set EuclideanPlane) :=
          (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
            ((convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hp_seg)
            hq_seg
        have contra_rch (u v : Y) (hu : u.1 ∈ ({a, c} : Set EuclideanPlane))
            (hv : v.1 ∈ ({a, b, c} : Set EuclideanPlane)) (huv : v ≠ u)
            (hch : (f v).1 ∈ convexHull ℝ ({(f u).1, d', e'} : Set EuclideanPlane)) : False := by
          have hfv : f v ∈ rchOperator X (f '' ({u, ⟨d, hd⟩, ⟨e, he⟩} : Set Y)) := by
            rw [mem_rchOperator_iff]
            simpa [d', e', image_insert_eq, image_singleton] using hch
          rw [← f.map_rchOperator] at hfv
          obtain ⟨w, hw, hfw⟩ := hfv
          exact hY_no_cross u v hu hv huv (EquivLike.injective f hfw ▸ hw)
        rcases lt_trichotomy s α' with hs_lt | rfl | hs_gt
        · -- `s < α'`: `b'` lies on `segment c' p`!
          have h1s : 0 < 1 - s := by linarith
          let τ := (1 - α') / (1 - s)
          have hτ0 : 0 ≤ τ := div_nonneg (sub_pos.mpr hα'1).le h1s.le
          have hτ1 : τ ≤ 1 := div_le_one_of_le₀ (by linarith) h1s.le
          have hb_seg : b' ∈ segment ℝ c' p := ⟨1 - τ, τ, sub_nonneg.mpr hτ1, hτ0, by ring, by
            rw [hp_eq, hb'_eq]
            have cx : (1 - τ) + τ * s = α' := by dsimp [τ]; field_simp [h1s.ne']; ring
            calc (1 - τ) • c' + τ • (a' + s • (c' - a'))
                = a' + ((1 - τ) + τ * s) • (c' - a') := by module
              _ = a' + α' • (c' - a') := by rw [cx]⟩
          exact contra_rch ⟨c, hc⟩ ⟨b, hb⟩ (by simp) (by simp)
            (fun h ↦ hs_abc.ne_right (congrArg Subtype.val h)) (mem_ch_ude hb_seg)
        · -- `s = α'`: `p = b'`, contradicting `¬ Collinear ℝ {d', e', b'}`
          have hpb : p = b' := by rw [hp_eq, hb'_eq]
          have hb_sp : b' ∈ affineSpan ℝ ({d', e'} : Set EuclideanPlane) := by
            obtain ⟨u, v, _, _, huv, hb_uv⟩ := hpb ▸ hp_seg
            have hlm := AffineMap.lineMap_mem v (subset_affineSpan ℝ _ (mem_insert d' _))
              (subset_affineSpan ℝ _ (mem_insert_of_mem d' (mem_singleton e')))
            have heq : AffineMap.lineMap d' e' v = b' := by
              have hu : u = 1 - v := by linarith
              rw [AffineMap.lineMap_apply_module, ← hb_uv, hu]
            rwa [heq] at hlm
          exact hnc_deb' ((collinear_affineSpan_pair d' e').subset (by
            rintro z (rfl | rfl | rfl)
            exacts [subset_affineSpan ℝ _ (by simp), subset_affineSpan ℝ _ (by simp), hb_sp]))
        · -- `α' < s`: `b'` lies on `segment a' p`!
          have hs_pos : 0 < s := by linarith
          let τ := α' / s
          have hτ0 : 0 ≤ τ := div_nonneg hα'0.le hs_pos.le
          have hτ1 : τ ≤ 1 := div_le_one_of_le₀ hs_gt.le hs_pos.le
          have hb_seg : b' ∈ segment ℝ a' p := ⟨1 - τ, τ, sub_nonneg.mpr hτ1, hτ0, by ring, by
            rw [hp_eq, hb'_eq]
            have cx : τ * s = α' := div_mul_cancel₀ α' hs_pos.ne'
            calc (1 - τ) • a' + τ • (a' + s • (c' - a'))
                = a' + (τ * s) • (c' - a') := by module
              _ = a' + α' • (c' - a') := by rw [cx]⟩
          exact contra_rch ⟨a, ha⟩ ⟨b, hb⟩ (by simp) (by simp)
            (fun h ↦ hs_abc.left_ne.symm (congrArg Subtype.val h)) (mem_ch_ude hb_seg)
      exact isBPosition_iff.mpr ⟨a', (f _).2, b', (f _).2, c', (f _).2, d', (f _).2, e', (f _).2,
        hde', hs', (mem_openHalfPlane_iff_perpLin hac').mpr hsame_sign, hnc_deb'⟩
    rintro (⟨Y, hV, heq⟩ | ⟨Y, hR, heq⟩ | ⟨Y, hR', heq⟩)
    · have hY5 : Y.ncard = 5 := heq.symm.ncard_eq.trans hcard
      have hYfin : Y.Finite := by
        rw [isV5Config_iff] at hV; rcases hV with ⟨_, _, _, _, _, rfl, _⟩; exact Set.toFinite _
      exact transfer_bpos hV.isBPosition hYfin hY5 heq
    · have hY5 : Y.ncard = 5 := heq.symm.ncard_eq.trans hcard
      have hYfin : Y.Finite := by
        rw [isRConfig_iff] at hR; rcases hR with ⟨_, _, _, _, _, rfl, _⟩; exact Set.toFinite _
      exact transfer_bpos hR.isBPosition hYfin hY5 heq
    · have hY5 : Y.ncard = 5 := heq.symm.ncard_eq.trans hcard
      have hYfin : Y.Finite := by
        rw [isRPrimeConfig_iff] at hR'
        rcases hR' with ⟨_, _, _, _, _, rfl, _⟩; exact Set.toFinite _
      exact transfer_bpos hR'.isBPosition hYfin hY5 heq

end BPosition

/-! ### Five points in general position: convex quadrilateral and infinite ch-lattice -/

section FiveGeneralPosition

/-- Every planar five-point set `X` in general position contains a four-point subset `Q ⊆ X` in
convex position (the five-point Erdős–Szekeres theorem). -/
theorem exists_convex_quad_of_five_generalPosition {X : Set EuclideanPlane}
    (hfin : X.Finite) (hcard : X.ncard = 5) (hgp : InGeneralPosition X) :
    ∃ Q ⊆ X, Q.ncard = 4 ∧ InConvexPosition Q := by
  let H := convexHull ℝ X
  have hpoly : Convex.IsPolytope H :=
    Convex.isPolytope_iff.mpr ⟨hfin.toFinset, by simp [H]⟩
  let E := H.extremePoints ℝ
  have hEX : E ⊆ X := extremePoints_convexHull_subset
  have hE_fin : E.Finite := hfin.subset hEX
  have hH_eq : convexHull ℝ E = H := hpoly.convexHull_extremePoints.symm
  have hext_not_hull {S : Set EuclideanPlane} (hSX : S ⊆ X) {v : EuclideanPlane} (hvE : v ∈ E) :
      v ∉ convexHull ℝ (S \ {v}) := by
    have hconv_sdiff : Convex ℝ (H \ {v}) :=
      ((convex_convexHull ℝ X).mem_extremePoints_iff_convex_sdiff.mp hvE).2
    have hsub : S \ {v} ⊆ H \ {v} :=
      fun z hz ↦ ⟨subset_convexHull ℝ X (hSX hz.1), hz.2⟩
    exact fun hm ↦ (convexHull_min hsub hconv_sdiff hm).2 rfl
  -- `|E| ≥ 3`, otherwise `E` (hence `X ⊆ convexHull ℝ E`) would be collinear!
  have hE_ge3 : 3 ≤ E.ncard := by
    by_contra hlt3
    have hcolH : Collinear ℝ (convexHull ℝ E) := by
      rcases (by omega : E.ncard = 0 ∨ E.ncard = 1 ∨ E.ncard = 2) with h0 | h1 | h2
      · rw [Set.ncard_eq_zero (hs := hE_fin).mp h0, convexHull_empty]; exact collinear_empty ℝ _
      · obtain ⟨a, haE⟩ := Set.ncard_eq_one.mp h1; rw [haE, convexHull_singleton]
        exact collinear_singleton ℝ a
      · obtain ⟨a, b, _, habE⟩ := Set.ncard_eq_two.mp h2; rw [habE, convexHull_pair]
        refine (collinear_affineSpan_pair a b).subset fun q hq ↦ ?_
        obtain ⟨u, v, _, _, huv, rfl⟩ := hq
        have hu : u = 1 - v := by linarith
        rw [hu, ← AffineMap.lineMap_apply_module]
        exact AffineMap.lineMap_mem v (subset_affineSpan ℝ _ (mem_insert a _))
          (subset_affineSpan ℝ _ (mem_insert_of_mem a (mem_singleton b)))
    obtain ⟨T, hTX, hT3⟩ := Set.exists_subset_card_eq (s := X) (n := 3) (by omega)
    obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, rfl⟩ := Set.ncard_eq_three.mp hT3
    exact (inGeneralPosition_iff_forall_triple.mp hgp)
      (hTX (by simp)) (hTX (by simp)) (hTX (by simp)) hx01 hx12 hx02 <|
      hcolH.subset (hH_eq ▸ hTX.trans (subset_convexHull ℝ X))
  by_cases hE_ge4 : 4 ≤ E.ncard
  · obtain ⟨Q, hQE, hQ4⟩ := Set.exists_subset_card_eq hE_ge4
    exact ⟨Q, hQE.trans hEX, hQ4, inConvexPosition_iff.mpr fun v hvQ ↦
      hext_not_hull (hQE.trans hEX) (hQE hvQ)⟩
  · have hE3 : E.ncard = 3 := by omega
    have hdiff2 : (X \ E).ncard = 2 := by
      have h := Set.ncard_sdiff hEX hE_fin; omega
    obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, hE_eq⟩ := Set.ncard_eq_three.mp hE3
    obtain ⟨p, q, hpq, hXE_eq⟩ := Set.ncard_eq_two.mp hdiff2
    have hp_diff : p ∈ X \ E := hXE_eq.symm ▸ mem_insert p _
    have hq_diff : q ∈ X \ E := hXE_eq.symm ▸ mem_insert_of_mem p (mem_singleton q)
    have hpX : p ∈ X := hp_diff.1
    have hqX : q ∈ X := hq_diff.1
    have hp_notE : p ∉ E := hp_diff.2
    have hq_notE : q ∉ E := hq_diff.2
    have hv_nz (w : EuclideanPlane) (hwE : w ∈ E) : perpLin (q - p) (w - p) ≠ 0 := fun h0 ↦ by
      have hwX : w ∈ X := hEX hwE
      have hwp : w ≠ p := fun h ↦ hp_notE (h ▸ hwE)
      have hwq : w ≠ q := fun h ↦ hq_notE (h ▸ hwE)
      exact (inGeneralPosition_iff_forall_triple.mp hgp) hpX hqX hwX hpq hwq.symm hwp.symm
        ((collinear_insert_pair_iff hpq).mpr h0)
    have build_quad {u₁ u₂ : EuclideanPlane} (hu₁ : u₁ ∈ E) (hu₂ : u₂ ∈ E) (hu12 : u₁ ≠ u₂)
        (hsame : 0 < perpLin (q - p) (u₁ - p) * perpLin (q - p) (u₂ - p)) :
        ∃ Q ⊆ X, Q.ncard = 4 ∧ InConvexPosition Q := by
      let Q : Set EuclideanPlane := {u₁, u₂, p, q}
      have hQX : Q ⊆ X := by
        rintro z (hz1 | hz2 | hz3 | hz4)
        exacts [hz1 ▸ hEX hu₁, hz2 ▸ hEX hu₂, hz3 ▸ hpX, hz4 ▸ hqX]
      have hQ4 : Q.ncard = 4 := by
        rw [ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair hpq]
        · simp only [mem_insert_iff, mem_singleton_iff, not_or]
          exact ⟨fun h ↦ hp_notE (h ▸ hu₂), fun h ↦ hq_notE (h ▸ hu₂)⟩
        · simp only [mem_insert_iff, mem_singleton_iff, not_or]
          exact ⟨hu12, fun h ↦ hp_notE (h ▸ hu₁), fun h ↦ hq_notE (h ▸ hu₁)⟩
      refine ⟨Q, hQX, hQ4, inConvexPosition_iff.mpr fun z hzQ hz_hull ↦ ?_⟩
      rcases hzQ with hz1 | hz2 | hz3 | hz4
      · subst hz1; exact hext_not_hull hQX hu₁ hz_hull
      · subst hz2; exact hext_not_hull hQX hu₂ hz_hull
      · -- `z = p`: `perpLin (q - p) (· - p)` vanishes at `p, q` and has one sign on `u₁, u₂`
        subst hz3
        obtain ⟨w, hw0, _, hwsum, hwcomb⟩ := exists_weights_fin ![u₁, u₂, q]
          (by
            rintro x ⟨hxQ, hxp⟩
            rcases hxQ with hx1 | hx2 | hx3 | hx4
            exacts [⟨0, hx1.symm⟩, ⟨1, hx2.symm⟩, absurd hx3 hxp, ⟨2, hx4.symm⟩]) hz_hull
        rw [Fin.sum_univ_three] at hwsum hwcomb
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hwcomb
        have hsub : w 0 • (u₁ - z) + w 1 • (u₂ - z) + w 2 • (q - z) = 0 := by
          calc w 0 • (u₁ - z) + w 1 • (u₂ - z) + w 2 • (q - z)
              = (w 0 • u₁ + w 1 • u₂ + w 2 • q) - (w 0 + w 1 + w 2) • z := by module
            _ = 0 := by rw [hwcomb, hwsum, one_smul, sub_self]
        have hlin := congrArg (perpLin (q - z)) hsub
        simp only [map_add, map_smul, perpLin_self, smul_eq_mul, mul_zero, add_zero, map_zero]
          at hlin
        have hw01 : w 0 = 0 ∧ w 1 = 0 := by
          by_contra hnot
          rcases eq_or_lt_of_le (hw0 0) with h00 | h0pos
          · have h1pos : 0 < w 1 := lt_of_le_of_ne (hw0 1) fun h1 ↦ hnot ⟨h00.symm, h1.symm⟩
            rw [← h00, zero_mul, zero_add] at hlin
            exact (mul_eq_zero.mp hlin).elim h1pos.ne' (right_ne_zero_of_mul hsame.ne')
          · rcases mul_pos_iff.mp hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith [hw0 1]
        have hw2 : w 2 = 1 := by linarith
        have hqp : q = z := by rw [← hwcomb, hw01.1, hw01.2, hw2]; simp
        exact hpq hqp.symm
      · -- `z = q`: symmetric argument with `perpLin (q - p) (· - p)`
        subst hz4
        obtain ⟨w, hw0, _, hwsum, hwcomb⟩ := exists_weights_fin ![u₁, u₂, p]
          (by
            rintro x ⟨hxQ, hxq⟩
            rcases hxQ with hx1 | hx2 | hx3 | hx4
            exacts [⟨0, hx1.symm⟩, ⟨1, hx2.symm⟩, ⟨2, hx3.symm⟩, absurd hx4 hxq]) hz_hull
        rw [Fin.sum_univ_three] at hwsum hwcomb
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hwcomb
        have hsub : w 0 • (u₁ - p) + w 1 • (u₂ - p) + w 2 • (p - p) = z - p := by
          calc w 0 • (u₁ - p) + w 1 • (u₂ - p) + w 2 • (p - p)
              = (w 0 • u₁ + w 1 • u₂ + w 2 • p) - (w 0 + w 1 + w 2) • p := by module
            _ = z - p := by rw [hwcomb, hwsum, one_smul]
        have hlin := congrArg (perpLin (z - p)) hsub
        simp only [sub_self, map_add, map_smul, perpLin_self, smul_eq_mul, mul_zero, add_zero,
          map_zero] at hlin
        have hw01 : w 0 = 0 ∧ w 1 = 0 := by
          by_contra hnot
          rcases eq_or_lt_of_le (hw0 0) with h00 | h0pos
          · have h1pos : 0 < w 1 := lt_of_le_of_ne (hw0 1) fun h1 ↦ hnot ⟨h00.symm, h1.symm⟩
            rw [← h00, zero_mul, zero_add] at hlin
            exact (mul_eq_zero.mp hlin).elim h1pos.ne' (right_ne_zero_of_mul hsame.ne')
          · rcases mul_pos_iff.mp hsame with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith [hw0 1]
        have hw2 : w 2 = 1 := by linarith
        have hpq' : p = z := by rw [← hwcomb, hw01.1, hw01.2, hw2]; simp
        exact hpq hpq'
    -- Pigeonhole on the 3 nonzero signs `s₀, s₁, s₂`
    have hs0 := hv_nz v₀ (hE_eq ▸ by simp)
    have hs1 := hv_nz v₁ (hE_eq ▸ by simp)
    have hs2 := hv_nz v₂ (hE_eq ▸ by simp)
    by_cases h01 : 0 < perpLin (q - p) (v₀ - p) * perpLin (q - p) (v₁ - p)
    · exact build_quad (hE_eq ▸ by simp) (hE_eq ▸ by simp) hv01 h01
    by_cases h02 : 0 < perpLin (q - p) (v₀ - p) * perpLin (q - p) (v₂ - p)
    · exact build_quad (hE_eq ▸ by simp) (hE_eq ▸ by simp) hv02 h02
    · have h12 : 0 < perpLin (q - p) (v₁ - p) * perpLin (q - p) (v₂ - p) := by
        have n01 : perpLin (q - p) (v₀ - p) * perpLin (q - p) (v₁ - p) < 0 :=
          lt_of_le_of_ne (not_lt.mp h01) (mul_ne_zero hs0 hs1)
        have n02 : perpLin (q - p) (v₀ - p) * perpLin (q - p) (v₂ - p) < 0 :=
          lt_of_le_of_ne (not_lt.mp h02) (mul_ne_zero hs0 hs2)
        rcases mul_neg_iff.mp n01 with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases mul_neg_iff.mp n02 with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
      exact build_quad (hE_eq ▸ by simp) (hE_eq ▸ by simp) hv12 h12

/-- Diagonal intersection for four points in convex position in `EuclideanPlane`: any `Q` with
`Q.ncard = 4` and `InConvexPosition Q` can be ordered as `{q₀, q₁, q₂, q₃}` with a unique diagonal
intersection `x` satisfying `Sbtw ℝ q₀ x q₂`, `Sbtw ℝ q₁ x q₃`, and
`segment ℝ q₀ q₂ ∩ segment ℝ q₁ q₃ = {x}`. -/
private lemma exists_diagonal_inter_of_four_inConvexPosition {Q : Set EuclideanPlane}
    (hQ4 : Q.ncard = 4) (hconv : InConvexPosition Q) :
    ∃ q₀ q₁ q₂ q₃ x : EuclideanPlane,
      Q = {q₀, q₁, q₂, q₃} ∧ Sbtw ℝ q₀ x q₂ ∧ Sbtw ℝ q₁ x q₃ ∧
        segment ℝ q₀ q₂ ∩ segment ℝ q₁ q₃ = {x} := by
  -- Reuse `configEquiv_of_inConvexPosition` onto `stdI11`? Even faster: `IsSubdiamondConfig 1 1 Q`!
  -- By `CountingInvariants`, `Q` in convex position of size 4 is `ConfigEquiv Q stdI11`, hence
  -- `IsSubdiamondConfig 1 1 Q`, whose center `c` is literally the diagonal intersection!
  have hQfin : Q.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have heq : ConfigEquiv Q stdI11 :=
    configEquiv_of_inConvexPosition hconv inConvexPosition_stdI11 hQfin
      (Set.finite_of_ncard_ne_zero (by rw [stdI11_ncard]; omega))
      (by rw [hQ4, stdI11_ncard])
  have hI11 : IsSubdiamondConfig 1 1 Q :=
    heq.symm.isSubdiamondConfig isSubdiamondConfig_stdI11
  rw [isSubdiamondConfig_iff] at hI11
  rcases hI11 with ⟨D, x, hD, hQ_eq⟩
  rw [isDiamondConfigWithCenter_iff] at hD
  rcases hD with ⟨_, z, s, s', hz, rfl, hs, hs', hinter, hD_eq⟩
  let q₀ := z 0
  let q₂ := z 2
  let q₁ := s
  let q₃ := s'
  have hz_ne01 : z 0 ≠ z 1 := fun h ↦ absurd (Fin.mk.inj (hz.injective h)) (by decide)
  have hz_ne12 : z 1 ≠ z 2 := fun h ↦ absurd (Fin.mk.inj (hz.injective h)) (by decide)
  have hz_ne02 : z 0 ≠ z 2 := fun h ↦ absurd (Fin.mk.inj (hz.injective h)) (by decide)
  have hs_not_z : s ∉ range z := fun hm ↦
    hs (hz.collinear_range.subset (by rintro u (rfl | hu) <;> assumption))
  have hs'_not_z : s' ∉ range z := fun hm ↦
    hs' (hz.collinear_range.subset (by rintro u (rfl | hu) <;> assumption))
  have hQ_set : Q = {q₀, q₁, q₂, q₃} := by
    rw [hQ_eq, hD_eq]
    ext w; simp only [mem_sdiff, mem_insert_iff, mem_range, mem_singleton_iff, q₀, q₁, q₂, q₃]
    constructor
    · rintro ⟨rfl | rfl | ⟨i, rfl⟩, hne⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · fin_cases i
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inr ⟨0, rfl⟩), hz_ne01⟩
      · exact ⟨Or.inl rfl, fun h ↦ hs_not_z ⟨1, h.symm⟩⟩
      · exact ⟨Or.inr (Or.inr ⟨2, rfl⟩), hz_ne12.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), fun h ↦ hs'_not_z ⟨1, h.symm⟩⟩
  have hs_012 : Sbtw ℝ q₀ (z 1) q₂ := by
    obtain ⟨p₀, v₀, tf, hv₀, htf, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
    dsimp only [q₀, q₂]
    rw [hz_eq 0, hz_eq 1, hz_eq 2]
    exact sbtw_of_strictMono_line hv₀ htf (by decide) (by decide)
  have hs_1x3 : Sbtw ℝ q₁ (z 1) q₃ :=
    ⟨mem_segment_iff_wbtw.mp (hinter.symm ▸ mem_singleton _).1,
      fun h ↦ hs_not_z ⟨1, h⟩, fun h ↦ hs'_not_z ⟨1, h⟩⟩
  refine ⟨q₀, q₁, q₂, q₃, z 1, hQ_set, hs_012, hs_1x3, ?_⟩
  rw [inter_comm]; exact hinter

/-- For any five-point planar configuration `X` in general position, its point-generated convex
hull lattice $\mathscr{K}^2(X)$ is infinite. -/
theorem infinite_chLattice_of_five_generalPosition {X : Set EuclideanPlane}
    (hfin : X.Finite) (hcard : X.ncard = 5) (hgp : InGeneralPosition X) :
    Infinite (chLattice X) := by
  obtain ⟨Q, hQX, hQ4, hconvQ⟩ := exists_convex_quad_of_five_generalPosition hfin hcard hgp
  have hdiff1 : (X \ Q).ncard = 1 := by
    have h := Set.ncard_sdiff hQX (hfin.subset hQX); omega
  obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp hdiff1
  have heX : e ∈ X := (he_eq ▸ mem_singleton e).1
  have he_notQ : e ∉ Q := (he_eq ▸ mem_singleton e).2
  obtain ⟨a, b, c, d, x, hQ_eq, hs_axc, hs_bxd, hinter⟩ :=
    exists_diagonal_inter_of_four_inConvexPosition hQ4 hconvQ
  have haX : a ∈ X := hQX (hQ_eq ▸ by simp)
  have hbX : b ∈ X := hQX (hQ_eq ▸ by simp)
  have hcX : c ∈ X := hQX (hQ_eq ▸ by simp)
  have hdX : d ∈ X := hQX (hQ_eq ▸ by simp)
  have hx_comp : x ∈ configCompletion X :=
    mem_configCompletion_of_segment_inter_eq_singleton
      (subset_configCompletion X haX) (subset_configCompletion X hcX)
      (subset_configCompletion X hbX) (subset_configCompletion X hdX) hinter
  -- Show `configCompletion X` is in B position via `{a, x, c, u, e}` for `u ∈ {b, d}` on `e`'s side
  have hac : a ≠ c := hs_axc.left_ne_right
  have hbd : b ≠ d := hs_bxd.left_ne_right
  have hab : a ≠ b := fun h ↦ by
    subst h
    have : a ∈ segment ℝ a c ∩ segment ℝ a d := ⟨left_mem_segment ℝ a c, left_mem_segment ℝ a d⟩
    rw [hinter, mem_singleton_iff] at this
    exact hs_axc.left_ne this
  have hbc : b ≠ c := fun h ↦ by
    subst h
    have : b ∈ segment ℝ a b ∩ segment ℝ b d := ⟨right_mem_segment ℝ a b, left_mem_segment ℝ b d⟩
    rw [hinter, mem_singleton_iff] at this
    exact hs_axc.ne_right this.symm
  have had : a ≠ d := fun h ↦ by
    subst h
    have : a ∈ segment ℝ a c ∩ segment ℝ b a := ⟨left_mem_segment ℝ a c, right_mem_segment ℝ b a⟩
    rw [hinter, mem_singleton_iff] at this
    exact hs_axc.left_ne this
  have hcd : c ≠ d := fun h ↦ by
    subst h
    have : c ∈ segment ℝ a c ∩ segment ℝ b c := ⟨right_mem_segment ℝ a c, right_mem_segment ℝ b c⟩
    rw [hinter, mem_singleton_iff] at this
    exact hs_axc.ne_right this.symm
  have hnc_acb : ¬ Collinear ℝ ({a, c, b} : Set EuclideanPlane) :=
    (inGeneralPosition_iff_forall_triple.mp hgp) haX hcX hbX hac hbc.symm hab
  have hnc_acd : ¬ Collinear ℝ ({a, c, d} : Set EuclideanPlane) :=
    (inGeneralPosition_iff_forall_triple.mp hgp) haX hcX hdX hac hcd had
  have hnc_ace : ¬ Collinear ℝ ({a, c, e} : Set EuclideanPlane) :=
    (inGeneralPosition_iff_forall_triple.mp hgp) haX hcX heX hac
      (fun hce ↦ he_notQ (hce ▸ hQ_eq ▸ by simp))
      (fun hae ↦ he_notQ (hae ▸ hQ_eq ▸ by simp))
  have hlb : perpLin (c - a) (b - a) ≠ 0 := mt (collinear_insert_pair_iff hac).mpr hnc_acb
  have hld : perpLin (c - a) (d - a) ≠ 0 := mt (collinear_insert_pair_iff hac).mpr hnc_acd
  have hle : perpLin (c - a) (e - a) ≠ 0 := mt (collinear_insert_pair_iff hac).mpr hnc_ace
  -- Since `x ∈ openSegment b d ∩ segment a c`, `perpLin (c - a)` has opposite signs at `b, d`
  have hopp_bd : perpLin (c - a) (b - a) * perpLin (c - a) (d - a) < 0 := by
    obtain ⟨t, ht0, ht1, hx_bd⟩ := exists_Ioo_of_sbtw hs_bxd
    obtain ⟨s, _, _, hx_ac⟩ := exists_Ioo_of_sbtw hs_axc
    have hpx0 : perpLin (c - a) (x - a) = 0 := by
      have : x - a = s • (c - a) := by rw [hx_ac]; abel
      rw [this, map_smul, perpLin_self, smul_zero]
    have hsub : x - a = (1 - t) • (b - a) + t • (d - a) := by rw [hx_bd]; module
    have hlin := congrArg (perpLin (c - a)) hsub
    rw [hpx0, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlin
    have hd_eq : perpLin (c - a) (d - a) = -((1 - t) / t) * perpLin (c - a) (b - a) := by
      field_simp [ht0.ne']; linarith
    rw [hd_eq]
    nlinarith [div_pos (sub_pos.mpr ht1) ht0, sq_pos_of_ne_zero hlb]
  have hnc_bde : ¬ Collinear ℝ ({b, d, e} : Set EuclideanPlane) :=
    (inGeneralPosition_iff_forall_triple.mp hgp) hbX hdX heX hbd
      (fun hde ↦ he_notQ (hde ▸ hQ_eq ▸ by simp))
      (fun hbe ↦ he_notQ (hbe ▸ hQ_eq ▸ by simp))
  have hB_comp : IsBPosition (configCompletion X) := by
    rw [isBPosition_iff_verbatim]
    by_cases hbe_pos : 0 < perpLin (c - a) (b - a) * perpLin (c - a) (e - a)
    · refine ⟨a, subset_configCompletion X haX, x, hx_comp, c, subset_configCompletion X hcX,
        b, subset_configCompletion X hbX, e, subset_configCompletion X heX, hs_axc,
        (mem_openHalfPlane_iff_perpLin hac).mpr hbe_pos, fun hcol_bex ↦ hnc_bde ?_⟩
      have hsp : affineSpan ℝ ({b, x} : Set EuclideanPlane) = affineSpan ℝ {b, d} := by
        have hc_bxd := hs_bxd.wbtw.collinear
        exact (hc_bxd.affineSpan_eq_of_ne (by simp) (by simp) hs_bxd.left_ne).trans
          (hc_bxd.affineSpan_eq_of_ne (by simp) (by simp) hbd).symm
      have he_bd : e ∈ affineSpan ℝ ({b, d} : Set EuclideanPlane) :=
        hsp ▸ hcol_bex.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hs_bxd.left_ne
      exact (collinear_affineSpan_pair b d).subset (by
        rintro z (rfl | rfl | rfl)
        exacts [subset_affineSpan ℝ _ (by simp), subset_affineSpan ℝ _ (by simp), he_bd])
    · have hde_pos : 0 < perpLin (c - a) (d - a) * perpLin (c - a) (e - a) := by
        have hbe_neg : perpLin (c - a) (b - a) * perpLin (c - a) (e - a) < 0 :=
          lt_of_le_of_ne (not_lt.mp hbe_pos) (mul_ne_zero hlb hle)
        rcases mul_neg_iff.mp hopp_bd with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases mul_neg_iff.mp hbe_neg with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
      refine ⟨a, subset_configCompletion X haX, x, hx_comp, c, subset_configCompletion X hcX,
        d, subset_configCompletion X hdX, e, subset_configCompletion X heX, hs_axc,
        (mem_openHalfPlane_iff_perpLin hac).mpr hde_pos, fun hcol_dex ↦ hnc_bde ?_⟩
      have hsp : affineSpan ℝ ({d, x} : Set EuclideanPlane) = affineSpan ℝ {b, d} := by
        have hc_bxd := hs_bxd.wbtw.collinear
        exact (hc_bxd.affineSpan_eq_of_ne (by simp) (by simp) hs_bxd.right_ne).trans
          (hc_bxd.affineSpan_eq_of_ne (by simp) (by simp) hbd).symm
      have he_bd : e ∈ affineSpan ℝ ({b, d} : Set EuclideanPlane) :=
        hsp ▸ hcol_dex.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hs_bxd.right_ne
      exact (collinear_affineSpan_pair b d).subset (by
        rintro z (rfl | rfl | rfl)
        exacts [subset_affineSpan ℝ _ (by simp), subset_affineSpan ℝ _ (by simp), he_bd])
  rw [← chLattice_configCompletion X]
  exact infinite_chLattice_of_isBPosition hB_comp

end FiveGeneralPosition

end Papers.arxiv_2407_17210
