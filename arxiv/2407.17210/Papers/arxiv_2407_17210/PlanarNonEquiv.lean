module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.PlanarRealizations

/-!
# Parameter Classification and Cross-Family Non-Equivalence of Planar Families

Formalization of parameter uniqueness (`linear_configEquiv_iff`, `triangular_configEquiv_iff`,
`diamond_configEquiv_iff`, `subdiamond_configEquiv_iff`) and pairwise cross-family non-equivalence
for $L_n$, $T_n$, $D_{p,q}$, $I_{p,q}$, and $S_6$ from Section 4 of Carles Cardó, *Convex hull
lattices point generated* (`arXiv:2407.17210v1`).
-/

public section

namespace Papers.arxiv_2407_17210

open Set

section ClassificationAndNonEquivalence

/-- Two linear configurations $L_m$ and $L_n$ are equivalent iff $m = n$. -/
theorem linear_configEquiv_iff {m n : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsLinearConfig m X) (hY : IsLinearConfig n Y) :
    ConfigEquiv X Y ↔ m = n :=
  ⟨fun h ↦ hX.ncard_eq.symm.trans (h.ncard_eq.trans hY.ncard_eq),
    by rintro rfl; exact hX.configEquiv_stdLinear.trans hY.configEquiv_stdLinear.symm⟩

/-- Two triangular configurations $T_m$ and $T_n$ are equivalent iff $m = n$. -/
theorem triangular_configEquiv_iff {m n : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsTriangularConfig m X) (hY : IsTriangularConfig n Y) :
    ConfigEquiv X Y ↔ m = n :=
  ⟨fun h ↦ Nat.add_right_cancel (hX.ncard_eq.symm.trans (h.ncard_eq.trans hY.ncard_eq)),
    by rintro rfl; exact hX.configEquiv_stdTriangular.trans hY.configEquiv_stdTriangular.symm⟩

lemma stdSubdiamond_star_not_in_collinear_triple {p q : ℕ}
    {y : ℝ} (hy : y = 1 ∨ y = -1) {S : Set EuclideanPlane}
    (hS : S ⊆ stdSubdiamond p q) (hmem : planePt 0 y ∈ S) (hcard : 3 ≤ S.ncard) :
    ¬ Collinear ℝ S := by
  intro hcol
  have hy_nz : y ≠ 0 := by rcases hy with rfl | rfl <;> norm_num
  have hfin : S.Finite := (stdSubdiamond_finite p q).subset hS
  have hcard' : 2 ≤ (S \ {planePt 0 y}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hmem]; omega
  obtain ⟨u, v, hu, hv, huv⟩ :=
    (Set.one_lt_ncard_iff (s := S \ {planePt 0 y}) hfin.sdiff).mp (by omega)
  have huS := hS hu.1; have hvS := hS hv.1
  rw [mem_stdSubdiamond_iff, mem_stdDiamond_iff] at huS hvS
  have hcol3 : Collinear ℝ ({planePt 0 y, u, v} : Set EuclideanPlane) :=
    hcol.subset (by rintro z (rfl | rfl | rfl); exacts [hmem, hu.1, hv.1])
  have check_axis {a b : EuclideanPlane} (ha : a 1 = 0) (hb : b 1 = 0) (hab : a ≠ b)
      (hc : Collinear ℝ ({planePt 0 y, a, b} : Set EuclideanPlane)) : False := by
    have h0 : a 0 ≠ b 0 := fun h0 ↦ hab (PiLp.ext fun k ↦ by
      fin_cases k <;> [exact h0; exact ha.trans hb.symm])
    have hp := (collinear_insert_pair_iff (x := planePt 0 y) hab).mp
      (hc.subset (by rintro z (rfl | rfl | rfl) <;> simp))
    simp only [perpLin_apply, PiLp.sub_apply, ha, hb, planePt_apply_zero, planePt_apply_one,
      sub_zero, zero_sub] at hp
    exact hy_nz ((mul_eq_zero.mp (by linarith : (b 0 - a 0) * y = 0)).resolve_left
      (sub_ne_zero.mpr h0.symm))
  have check_opp {a : EuclideanPlane} (ha0 : a ≠ planePt 0 0) (ha1 : a 1 = 0)
      (hc : Collinear ℝ ({planePt 0 1, planePt 0 (-1), a} : Set EuclideanPlane)) : False := by
    have hp := (collinear_insert_pair_iff (by simp [planePt_ext_iff]; norm_num)).mp hc
    simp only [perpLin_apply, PiLp.sub_apply, planePt_apply_zero, planePt_apply_one, ha1] at hp
    have ha0' : a 0 = 0 := by linarith
    exact ha0 (PiLp.ext fun k ↦ by fin_cases k <;> simp [ha0', ha1])
  rcases huS.1 with rfl | rfl | ⟨iu, rfl⟩ <;> rcases hvS.1 with rfl | rfl | ⟨iv, rfl⟩
  · exact huv rfl
  · rcases hy with rfl | rfl
    · exact hu.2 rfl
    · exact hv.2 rfl
  · rcases hy with rfl | rfl
    · exact hu.2 rfl
    · exact check_opp hvS.2 (by simp)
        (hcol3.subset (by rintro z (rfl | rfl | rfl) <;> simp))
  · rcases hy with rfl | rfl
    · exact hv.2 rfl
    · exact hu.2 rfl
  · exact huv rfl
  · rcases hy with rfl | rfl
    · exact check_opp hvS.2 (by simp)
        (hcol3.subset (by rintro z (rfl | rfl | rfl) <;> simp))
    · exact hu.2 rfl
  · rcases hy with rfl | rfl
    · exact hv.2 rfl
    · exact check_opp huS.2 (by simp)
        (hcol3.subset (by rintro z (rfl | rfl | rfl) <;> simp))
  · rcases hy with rfl | rfl
    · exact check_opp huS.2 (by simp)
        (hcol3.subset (by rintro z (rfl | rfl | rfl) <;> simp))
    · exact hv.2 rfl
  · exact check_axis (by simp) (by simp) huv hcol3

private lemma diamond_params_eq_of_stdDiamond {p q p' q' : ℕ}
    (h : IsDiamondConfig p q (stdDiamond p' q')) :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  have hsum : p + q = p' + q' := by
    have hc := h.ncard_eq.symm.trans (stdDiamond_ncard p' q'); omega
  rw [isDiamondConfig_iff] at h
  obtain ⟨c, hD⟩ := h
  rw [isDiamondConfigWithCenter_iff] at hD
  rcases hD with ⟨hpq, z, s, s', hz, rfl, hs, hs', hinter, hset⟩
  have hpq2 : 2 ≤ p + q := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
  by_cases h2 : p + q = 2
  · have hp'q'2 : p' + q' = 2 := hsum ▸ h2
    have hp'q'_ne : (p', q') ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or]; omega
    have hnot_11_02 : ¬ IsDiamondConfig 1 1 (stdDiamond 0 2) := by
      intro hc11
      have heq := hc11.configEquiv_stdDiamond.relExtremePoints
      rw [stdDiamond_one_one_eq_stdD11] at heq
      -- `stdD11` has 4 relative extreme points whereas `stdDiamond 0 2` has at most 3
      have h0_not : planePt 0 0 ∉ relExtremePoints (stdDiamond 0 2) := by
        rw [mem_relExtremePoints_iff, isRelConvex_iff, rch_def]
        rintro ⟨h0m, hr⟩
        let S0 : Set EuclideanPlane := stdDiamond 0 2 \ {planePt 0 0}
        have hm : planePt 0 0 ∈ convexHull ℝ S0 ∩ stdDiamond 0 2 :=
          ⟨(convex_convexHull ℝ S0).segment_subset
            (subset_convexHull ℝ S0 ⟨by rw [mem_stdDiamond_iff]; simp, by simp [planePt_ext_iff]⟩)
            (subset_convexHull ℝ S0 ⟨by rw [mem_stdDiamond_iff]; simp, by simp [planePt_ext_iff]⟩)
            (x := planePt 0 1) (y := planePt 0 (-1))
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
              PiLp.ext fun k ↦ by fin_cases k <;> simp⟩, h0m⟩
        exact (hr.subset hm).2 rfl
      have h1_not : planePt 1 0 ∉ relExtremePoints (stdDiamond 0 2) := by
        rw [mem_relExtremePoints_iff, isRelConvex_iff, rch_def]
        rintro ⟨h1m, hr⟩
        let S1 : Set EuclideanPlane := stdDiamond 0 2 \ {planePt 1 0}
        have hm : planePt 1 0 ∈ convexHull ℝ S1 ∩ stdDiamond 0 2 :=
          ⟨(convex_convexHull ℝ S1).segment_subset
            (subset_convexHull ℝ S1
              ⟨by rw [mem_stdDiamond_iff]; exact Or.inr (Or.inr ⟨0, by simp⟩),
                by simp [planePt_ext_iff]⟩)
            (subset_convexHull ℝ S1
              ⟨by rw [mem_stdDiamond_iff]; exact Or.inr (Or.inr ⟨2, by simp⟩),
                by simp [planePt_ext_iff]⟩)
            (x := planePt 0 0) (y := planePt 2 0)
            ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
              PiLp.ext fun k ↦ by fin_cases k <;> simp⟩, h1m⟩
        exact (hr.subset hm).2 rfl
      have hle3 : (relExtremePoints (stdDiamond 0 2)).ncard ≤ 3 := by
        calc (relExtremePoints (stdDiamond 0 2)).ncard
            ≤ ({planePt 0 1, planePt 0 (-1), planePt 2 0} : Set EuclideanPlane).ncard :=
              Set.ncard_le_ncard (fun x hx ↦ by
                have hxD := (mem_relExtremePoints_iff.mp hx).1
                rw [mem_stdDiamond_iff] at hxD
                rcases hxD with rfl | rfl | ⟨i, rfl⟩
                · simp
                · simp
                · fin_cases i
                  · exact absurd hx (by simpa using h0_not)
                  · exact absurd hx (by simpa using h1_not)
                  · simp) (Set.toFinite _)
          _ ≤ 3 := (ncard_insert_le _ _).trans (Nat.add_le_add_right
              ((ncard_insert_le _ _).trans (by simp)) 1)
      have hge4 : 4 ≤ (relExtremePoints stdD11).ncard := by
        have hsub : stdI11 ⊆ relExtremePoints stdD11 := by
          intro x hxI
          rw [mem_relExtremePoints_iff, isRelConvex_iff, rch_def]
          have hxD : x ∈ stdD11 := by rw [stdI11_eq_stdD11_sdiff] at hxI; exact hxI.1
          refine ⟨hxD, Subset.antisymm (fun y ⟨hyc, hyD⟩ ↦ ⟨hyD, fun hyx ↦ ?_⟩)
            fun _ hy ↦ ⟨subset_convexHull ℝ _ hy, hy.1⟩⟩
          subst hyx
          -- Separate each of the 4 outer vertices of `stdD11` by `±x₀ ± x₁`
          let l0 : EuclideanPlane →ₗ[ℝ] ℝ :=
            { toFun := fun p ↦ p 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          let l1 : EuclideanPlane →ₗ[ℝ] ℝ :=
            { toFun := fun p ↦ p 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          have hl0 (p : EuclideanPlane) : l0 p = p 0 := rfl
          have hl1 (p : EuclideanPlane) : l1 p = p 1 := rfl
          rw [stdI11_def] at hxI
          rcases hxI with rfl | rfl | rfl | rfl
          · exact notMem_convexHull_of_linear_lt (S := stdD11 \ {planePt (-1) 0}) (-l0) (c := 0)
              (fun q ⟨hq, hqne⟩ ↦ by
                rw [stdD11_def] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [hl0] at hqne ⊢)
              (by simp [hl0]) hyc
          · exact notMem_convexHull_of_linear_lt (S := stdD11 \ {planePt 1 0}) l0 (c := 0)
              (fun q ⟨hq, hqne⟩ ↦ by
                rw [stdD11_def] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [hl0] at hqne ⊢)
              (by simp [hl0]) hyc
          · exact notMem_convexHull_of_linear_lt (S := stdD11 \ {planePt 0 1}) l1 (c := 0)
              (fun q ⟨hq, hqne⟩ ↦ by
                rw [stdD11_def] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [hl1] at hqne ⊢)
              (by simp [hl1]) hyc
          · exact notMem_convexHull_of_linear_lt (S := stdD11 \ {planePt 0 (-1)}) (-l1) (c := 0)
              (fun q ⟨hq, hqne⟩ ↦ by
                rw [stdD11_def] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [hl1] at hqne ⊢)
              (by simp [hl1]) hyc
        calc 4 = stdI11.ncard := stdI11_ncard.symm
          _ ≤ (relExtremePoints stdD11).ncard :=
            Set.ncard_le_ncard hsub ((stdDiamond_one_one_eq_stdD11 ▸ stdDiamond_finite 1 1).subset
              fun _ h ↦ (mem_relExtremePoints_iff.mp h).1)
      have hcard_eq := heq.ncard_eq
      omega
    have hcases : (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) := by omega
    have hcases' : (p' = 0 ∧ q' = 2) ∨ (p' = 2 ∧ q' = 0) ∨ (p' = 1 ∧ q' = 1) := by omega
    have h11 : IsDiamondConfig p q (stdDiamond p' q') :=
      isDiamondConfig_iff.mpr ⟨z ⟨p, by omega⟩, isDiamondConfigWithCenter_iff.mpr
        ⟨hpq, z, s, s', hz, rfl, hs, hs', hinter, hset⟩⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd (h11.configEquiv_stdDiamond.isDiamondConfig
        (isDiamondConfig_stdDiamond (p := 1) (q := 1) (by simp))) hnot_11_02
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd (h11.symm.configEquiv_stdDiamond.isDiamondConfig
        (isDiamondConfig_stdDiamond (p := 1) (q := 1) (by simp))) hnot_11_02
    · exact absurd h11 hnot_11_02
    · exact absurd ((isDiamondConfig_stdDiamond (p := 0) (q := 2)
        (by simp)).symm.configEquiv_stdDiamond.symm.isDiamondConfig h11) hnot_11_02
    · exact Or.inl ⟨rfl, rfl⟩
  · have hpq3 : 3 ≤ p + q := by omega
    let ax' : Set EuclideanPlane :=
      range fun i : Fin (p' + q' + 1) ↦ planePt ((i : ℝ) - p') 0
    have hsub_D : range z ⊆ stdDiamond p' q' := by
      rw [hset]; exact (subset_insert _ _).trans (subset_insert _ _)
    -- Since `|range z| = p + q + 1 ≥ 4` and only `(0,1), (0,-1)` lie off `ax'`, at least 2 points
    -- of `range z` lie on `ax'`, forcing all of `range z` to have `y = 0` (`range z ⊆ ax'`).
    have hz_y0 : ∀ i, z i 1 = 0 := by
      have hcard_z : (range z).ncard = p + q + 1 := by
        rw [Set.ncard_range_of_injective hz.injective, Nat.card_fin]
      have hcard_inter : 2 ≤ (range z \ {planePt 0 1, planePt 0 (-1)}).ncard := by
        have hle := Set.ncard_inter_add_ncard_sdiff_eq_ncard
          (range z) {planePt 0 1, planePt 0 (-1)} (Set.finite_range z)
        have hinter_le : (range z ∩ {planePt 0 1, planePt 0 (-1)}).ncard ≤ 2 :=
          (Set.ncard_le_ncard inter_subset_right (Set.toFinite _)).trans
            ((ncard_insert_le _ _).trans (by simp))
        omega
      obtain ⟨u, v, hu, hv, huv⟩ :=
        (Set.one_lt_ncard_iff (s := range z \ {planePt 0 1, planePt 0 (-1)})
          (Set.finite_range z).sdiff).mp (by omega)
      have hu0 : u 1 = 0 := by
        rcases (mem_stdDiamond_iff.mp (hsub_D hu.1)) with rfl | rfl | ⟨_, rfl⟩
        exacts [absurd (Or.inl rfl) hu.2, absurd (Or.inr rfl) hu.2, by simp]
      have hv0 : v 1 = 0 := by
        rcases (mem_stdDiamond_iff.mp (hsub_D hv.1)) with rfl | rfl | ⟨_, rfl⟩
        exacts [absurd (Or.inl rfl) hv.2, absurd (Or.inr rfl) hv.2, by simp]
      have huv0 : u 0 ≠ v 0 := fun h0 ↦ huv (PiLp.ext fun k ↦ by
        fin_cases k <;> [exact h0; exact hu0.trans hv0.symm])
      intro i
      have hp := (collinear_insert_pair_iff huv).mp
        (hz.collinear_range.subset (by rintro w (rfl | rfl | rfl); exacts [hu.1, hv.1, ⟨i, rfl⟩]))
      simp only [perpLin_apply, PiLp.sub_apply, hu0, hv0] at hp
      exact (mul_eq_zero.mp (by linarith : (v 0 - u 0) * z i 1 = 0)).resolve_left
        (sub_ne_zero.mpr huv0.symm)
    have hrange_eq : range z = ax' := by
      refine Set.eq_of_subset_of_ncard_le (fun w ⟨i, hi⟩ ↦ ?_) ?_ (Set.finite_range _)
      · subst hi
        rcases mem_stdDiamond_iff.mp (hsub_D ⟨i, rfl⟩) with h1 | h1 | ⟨j, hj⟩
        · have := hz_y0 i; rw [h1] at this; simp at this
        · have := hz_y0 i; rw [h1] at this; simp at this
        · exact ⟨j, hj.symm⟩
      · rw [Set.ncard_range_of_injective hz.injective, Nat.card_fin,
          Set.ncard_range_of_injective (fun a b hab ↦ by
            have h0 := congrArg (fun u : EuclideanPlane ↦ u 0) hab
            simp only [planePt_apply_zero] at h0
            exact Fin.ext (Nat.cast_injective (by linarith : (a : ℝ) = b))), Nat.card_fin, hsum]
    have hstars : ({s, s'} : Set EuclideanPlane) = {planePt 0 1, planePt 0 (-1)} := by
      have hs_not : s ∉ ax' := fun hm ↦
        hs (hz.collinear_range.subset (by rintro w (rfl | hw); exacts [hrange_eq ▸ hm, hw]))
      have hs'_not : s' ∉ ax' := fun hm ↦
        hs' (hz.collinear_range.subset (by rintro w (rfl | hw); exacts [hrange_eq ▸ hm, hw]))
      ext w; simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (hws | hws')
        · rw [hws]
          have hs_mem : s ∈ stdDiamond p' q' := by rw [hset]; exact mem_insert s _
          rcases mem_stdDiamond_iff.mp hs_mem with h | h | ⟨j, hj⟩
          exacts [Or.inl h, Or.inr h, absurd ⟨j, hj.symm⟩ hs_not]
        · rw [hws']
          have hs'_mem : s' ∈ stdDiamond p' q' := by
            rw [hset]; exact Or.inr (mem_insert s' _)
          rcases mem_stdDiamond_iff.mp hs'_mem with h | h | ⟨j, hj⟩
          exacts [Or.inl h, Or.inr h, absurd ⟨j, hj.symm⟩ hs'_not]
      · rintro (rfl | rfl)
        · rcases (hset ▸ (by rw [mem_stdDiamond_iff]; simp : planePt 0 1 ∈ stdDiamond p' q')) with
            h | h | hw
          exacts [Or.inl h, Or.inr h, absurd (hrange_eq ▸ hw) (by
            rintro ⟨j, hj⟩; have := congrArg (· 1) hj; simp at this)]
        · rcases (hset ▸ (by rw [mem_stdDiamond_iff]; simp : planePt 0 (-1) ∈ stdDiamond p' q'))
            with h | h | hw
          exacts [Or.inl h, Or.inr h, absurd (hrange_eq ▸ hw) (by
            rintro ⟨j, hj⟩; have := congrArg (· 1) hj; simp at this)]
    have hc0 : z ⟨p, by omega⟩ = planePt 0 0 := by
      have hseg_eq : segment ℝ s s' = segment ℝ (planePt 0 1) (planePt 0 (-1)) := by
        rw [← convexHull_pair, ← convexHull_pair, hstars]
      have hm : z ⟨p, by omega⟩ ∈ segment ℝ (planePt 0 1) (planePt 0 (-1)) :=
        hseg_eq ▸ (hinter.symm ▸ mem_singleton _).1
      obtain ⟨t, _, htz⟩ := (segment_eq_image ℝ (planePt 0 1) (planePt 0 (-1))).subset hm
      have h0 := congrArg (fun u : EuclideanPlane ↦ u 0) htz
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_zero] at h0
      exact PiLp.ext fun k ↦ by
        fin_cases k <;> [exact h0.symm.trans (by simp); exact (hz_y0 _).trans (by simp)]
    -- Order on `z i 0`: either strictly increasing or strictly decreasing on `-(p') .. q'`
    obtain ⟨p₀, v₀, tf, hv₀, htf, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
    have hv₀_1 : v₀ 1 = 0 := by
      have h0 := hz_y0 ⟨0, by omega⟩; have h1 := hz_y0 ⟨1, by omega⟩
      rw [hz_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
      have hne : tf ⟨1, by omega⟩ - tf ⟨0, by omega⟩ ≠ 0 :=
        sub_ne_zero.mpr (htf (Fin.mk_lt_mk.mpr (by omega))).ne'
      exact (mul_eq_zero.mp
        (by linarith : (tf ⟨1, by omega⟩ - tf ⟨0, by omega⟩) * v₀ 1 = 0)).resolve_left hne
    have hv₀_0 : v₀ 0 ≠ 0 := fun h0 ↦ hv₀ (PiLp.ext fun k ↦ by
      fin_cases k <;> [exact h0; exact hv₀_1])
    let idxOf : Fin (p + q + 1) → Fin (p' + q' + 1) := fun i ↦
      (hrange_eq ▸ mem_range_self i).choose
    have hidx_spec (i) : planePt ((idxOf i : ℝ) - p') 0 = z i :=
      (hrange_eq ▸ mem_range_self i).choose_spec
    let eIdx : Fin (p + q + 1) ≃ Fin (p' + q' + 1) :=
      Equiv.ofBijective idxOf ⟨fun i j hij ↦ hz.injective <| by
        rw [← hidx_spec i, ← hidx_spec j, hij], fun j ↦ by
          have hmem_j : planePt ((j : ℝ) - p') 0 ∈ range z := hrange_eq.symm ▸ ⟨j, rfl⟩
          obtain ⟨i, hi⟩ := hmem_j
          refine ⟨i, Fin.ext ?_⟩
          have h0 := congrArg (fun u : EuclideanPlane ↦ u 0) ((hidx_spec i).trans hi)
          simp only [planePt_apply_zero] at h0
          exact Nat.cast_injective (by linarith : ((idxOf i : ℕ) : ℝ) = j)⟩
    have hidx_p : (eIdx ⟨p, by omega⟩).1 = p' := by
      have h0 := congrArg (fun u : EuclideanPlane ↦ u 0)
        ((hidx_spec ⟨p, by omega⟩).trans hc0)
      simp only [planePt_apply_zero] at h0
      exact Nat.cast_injective (by linarith : ((idxOf ⟨p, by omega⟩ : ℕ) : ℝ) = p')
    have strictMono_equiv_id {N : ℕ} (g : Fin N ≃ Fin N) (hg : StrictMono g) (i : Fin N) :
        g i = i := by
      have hg_symm : StrictMono g.symm := fun a b hab ↦
        by_contra fun hge ↦ not_le.mpr hab (by simpa using hg.monotone (not_lt.mp hge))
      exact le_antisymm (by simpa using hg_symm.id_le (g i)) (hg.id_le i)
    rcases lt_or_gt_of_ne hv₀_0 with hv_neg | hv_pos
    · right
      have hanti : StrictAnti eIdx := fun a b hab ↦ by
        have ha := congrArg (· 0) (hidx_spec a); have hb := congrArg (· 0) (hidx_spec b)
        simp only [planePt_apply_zero, hz_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb
        have hlt : ((idxOf b : ℕ) : ℝ) < (idxOf a : ℕ) := by nlinarith [htf hab]
        exact Fin.mk_lt_mk.mpr (Nat.cast_lt.mp hlt)
      let revEq : Fin (p' + q' + 1) ≃ Fin (p + q + 1) :=
        ⟨fun k ↦ ⟨p' + q' - k.1, by omega⟩, fun k ↦ ⟨p + q - k.1, by omega⟩,
          fun k ↦ Fin.ext (by dsimp; omega), fun k ↦ Fin.ext (by dsimp; omega)⟩
      have hmono : StrictMono (eIdx.trans revEq) := fun a b hab ↦ by
        have hlt := Fin.lt_def.mp (hanti hab)
        exact Fin.mk_lt_mk.mpr (by omega)
      have hp_eq := Fin.ext_iff.mp (strictMono_equiv_id (eIdx.trans revEq) hmono ⟨p, by omega⟩)
      dsimp [revEq] at hp_eq
      rw [hidx_p] at hp_eq
      exact ⟨by omega, by omega⟩
    · left
      let castEq : Fin (p' + q' + 1) ≃ Fin (p + q + 1) := finCongr (by omega)
      have hmono : StrictMono (eIdx.trans castEq) := fun a b hab ↦ by
        have ha := congrArg (· 0) (hidx_spec a); have hb := congrArg (· 0) (hidx_spec b)
        simp only [planePt_apply_zero, hz_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb
        have hlt : ((idxOf a : ℕ) : ℝ) < (idxOf b : ℕ) := by nlinarith [htf hab]
        exact Fin.mk_lt_mk.mpr (Nat.cast_lt.mp hlt)
      have hp_eq := Fin.ext_iff.mp (strictMono_equiv_id (eIdx.trans castEq) hmono ⟨p, by omega⟩)
      dsimp [castEq] at hp_eq
      rw [hidx_p] at hp_eq
      exact ⟨by omega, by omega⟩

/-- Two diamond configurations $D_{p,q}$ and $D_{p',q'}$ are equivalent iff $\{p, q\} = \{p', q'\}$
as multisets, i.e., $(p = p' \wedge q = q') \vee (p = q' \wedge q = p')$. -/
theorem diamond_configEquiv_iff {p q p' q' : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsDiamondConfig p q X) (hY : IsDiamondConfig p' q' Y) :
    ConfigEquiv X Y ↔ (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  refine ⟨fun h ↦ diamond_params_eq_of_stdDiamond
    ((h.trans hY.configEquiv_stdDiamond).isDiamondConfig hX), ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact hX.configEquiv_stdDiamond.trans hY.configEquiv_stdDiamond.symm
  · exact hX.symm.configEquiv_stdDiamond.trans hY.configEquiv_stdDiamond.symm

/-- Two subdiamond configurations $I_{p,q}$ and $I_{p',q'}$ are equivalent iff
$(p = p' \wedge q = q') \vee (p = q' \wedge q = p')$. -/
theorem subdiamond_configEquiv_iff {p q p' q' : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsSubdiamondConfig p q X) (hY : IsSubdiamondConfig p' q' Y) :
    ConfigEquiv X Y ↔ (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hstd : IsSubdiamondConfig p q (stdSubdiamond p' q') :=
      (h.trans hY.configEquiv_stdSubdiamond).isSubdiamondConfig hX
    have hsum : p + q = p' + q' := by
      have hc := hstd.ncard_eq.symm.trans (stdSubdiamond_ncard p' q'); omega
    rw [isSubdiamondConfig_iff] at hstd
    rcases hstd with ⟨D, c, hD, hdiff⟩
    have hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
      rw [isDiamondConfigWithCenter_iff] at hD; exact hD.1
    have hpq2 : 2 ≤ p + q := by
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
    by_cases h2 : p + q = 2
    · have hcases : (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) := by omega
      have hcases' : (p' = 0 ∧ q' = 2) ∨ (p' = 2 ∧ q' = 0) ∨ (p' = 1 ∧ q' = 1) := by
        have hp'q' : (p', q') ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
          rw [isSubdiamondConfig_iff] at hY; rcases hY with ⟨_, _, hDY, _⟩
          rw [isDiamondConfigWithCenter_iff] at hDY; exact hDY.1
        simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hp'q'; omega
      have hnot_11_02 : ¬ IsSubdiamondConfig 1 1 (stdSubdiamond 0 2) := by
        intro hc11
        have hconv := (inConvexPosition_of_isSubdiamondConfig_one_one hc11).1
        refine (inConvexPosition_iff.mp hconv) (planePt 1 0)
          (mem_stdSubdiamond_iff.mpr ⟨mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨1, by simp⟩)),
            by simp [planePt_ext_iff]⟩) ?_
        exact mem_convexHull_of_exists_fintype ![1 / 4, 1 / 4, 1 / 2]
          ![planePt 0 1, planePt 0 (-1), planePt 2 0]
          (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
          (fun i ↦ by
            fin_cases i
            · exact ⟨mem_stdSubdiamond_iff.mpr ⟨by rw [mem_stdDiamond_iff]; simp,
                by simp [planePt_ext_iff]⟩, by simp [planePt_ext_iff]⟩
            · exact ⟨mem_stdSubdiamond_iff.mpr ⟨by rw [mem_stdDiamond_iff]; simp,
                by simp [planePt_ext_iff]⟩, by simp [planePt_ext_iff]⟩
            · exact ⟨mem_stdSubdiamond_iff.mpr ⟨mem_stdDiamond_iff.mpr
                (Or.inr (Or.inr ⟨2, by simp⟩)), by simp [planePt_ext_iff]⟩,
                by simp [planePt_ext_iff]⟩)
          (PiLp.ext fun k ↦ by fin_cases k <;> simp [Fin.sum_univ_three])
      have hstd' : IsSubdiamondConfig p q (stdSubdiamond p' q') :=
        isSubdiamondConfig_iff.mpr ⟨D, c, hD, hdiff⟩
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hcases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd (hstd'.configEquiv_stdSubdiamond.isSubdiamondConfig
          (isSubdiamondConfig_stdSubdiamond (p := 1) (q := 1) (by simp))) hnot_11_02
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd (hstd'.symm.configEquiv_stdSubdiamond.isSubdiamondConfig
          (isSubdiamondConfig_stdSubdiamond (p := 1) (q := 1) (by simp))) hnot_11_02
      · exact absurd hstd' hnot_11_02
      · exact absurd ((isSubdiamondConfig_stdSubdiamond (p := 0) (q := 2)
          (by simp)).symm.configEquiv_stdSubdiamond.symm.isSubdiamondConfig hstd') hnot_11_02
      · exact Or.inl ⟨rfl, rfl⟩
    · -- `p + q ≥ 3`: punctured axis has size `p + q ≥ 3` and avoids `(0,1), (0,-1)`
      have hpq3 : 3 ≤ p + q := by omega
      have hD_save := hD
      rw [isDiamondConfigWithCenter_iff] at hD
      rcases hD with ⟨_, z, s, s', hz, hc_eq, hs, hs', hinter, hD_eq⟩
      let pax : Set EuclideanPlane := range z \ {c}
      have hpax_sub : pax ⊆ stdSubdiamond p' q' := by
        rw [hdiff, hD_eq]
        exact sdiff_le_sdiff_right ((subset_insert _ _).trans (subset_insert _ _))
      have hpax_card : pax.ncard = p + q := by
        have hc_mem : c ∈ range z := hc_eq ▸ ⟨⟨p, by omega⟩, rfl⟩
        rw [Set.ncard_sdiff_singleton_of_mem hc_mem,
          Set.ncard_range_of_injective hz.injective, Nat.card_fin]; omega
      have hpax_col : Collinear ℝ pax := hz.collinear_range.subset sdiff_subset
      have hp1_not : planePt 0 1 ∉ pax := fun hm ↦
        stdSubdiamond_star_not_in_collinear_triple (Or.inl rfl) hpax_sub hm
          (by omega) hpax_col
      have hm1_not : planePt 0 (-1) ∉ pax := fun hm ↦
        stdSubdiamond_star_not_in_collinear_triple (Or.inr rfl) hpax_sub hm
          (by omega) hpax_col
      have hpax_y0 : ∀ w ∈ pax, w 1 = 0 := fun w hw ↦ by
        rcases (mem_stdSubdiamond_iff.mp (hpax_sub hw)).1 |> mem_stdDiamond_iff.mp with
          rfl | rfl | ⟨j, rfl⟩
        exacts [absurd hw hp1_not, absurd hw hm1_not, by simp]
      let pax' : Set EuclideanPlane :=
        stdSubdiamond p' q' \ {planePt 0 1, planePt 0 (-1)}
      have hpax_eq : pax = pax' := by
        refine Set.eq_of_subset_of_ncard_le (fun w hw ↦ ⟨hpax_sub hw, ?_⟩) ?_
          ((stdSubdiamond_finite p' q').subset sdiff_subset)
        · rintro (rfl | rfl); exacts [hp1_not hw, hm1_not hw]
        · have hsub2 : ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane) ⊆
              stdSubdiamond p' q' := by
            rintro _ (rfl | rfl) <;>
              exact mem_stdSubdiamond_iff.mpr ⟨by rw [mem_stdDiamond_iff]; simp,
                by simp [planePt_ext_iff]⟩
          rw [Set.ncard_sdiff' hsub2 (stdSubdiamond_finite p' q'), stdSubdiamond_ncard,
            ncard_pair (by simp [planePt_ext_iff]; norm_num), hpax_card, hsum]; omega
      -- Both `s` and `s'` are in `stdSubdiamond p' q' \ pax = {(0,1), (0,-1)}`
      have hs_not_z : s ∉ range z := fun hm ↦
        hs (hz.collinear_range.subset (by rintro u (rfl | hu) <;> assumption))
      have hs'_not_z : s' ∉ range z := fun hm ↦
        hs' (hz.collinear_range.subset (by rintro u (rfl | hu) <;> assumption))
      have hs_sub : s ∈ stdSubdiamond p' q' := by
        rw [hdiff, hD_eq]; exact ⟨mem_insert _ _, fun h ↦ hs_not_z (h ▸ hc_eq ▸ ⟨_, rfl⟩)⟩
      have hs'_sub : s' ∈ stdSubdiamond p' q' := by
        rw [hdiff, hD_eq]
        exact ⟨Or.inr (mem_insert _ _), fun h ↦ hs'_not_z (h ▸ hc_eq ▸ ⟨_, rfl⟩)⟩
      have hss' : s ≠ s' := by
        rintro rfl
        have hm := (hinter.symm ▸ mem_singleton c).1; rw [segment_same] at hm
        exact hs_not_z (hm ▸ hc_eq ▸ ⟨_, rfl⟩)
      have hstars : ({s, s'} : Set EuclideanPlane) = {planePt 0 1, planePt 0 (-1)} := by
        refine Set.eq_of_subset_of_ncard_le ?_ (by
          rw [ncard_pair hss', ncard_pair (by simp [planePt_ext_iff]; norm_num)]) (Set.toFinite _)
        rintro w (hw | hw)
        · by_contra hnw
          have : s ∈ pax := hpax_eq.symm ▸ ⟨hs_sub, hw ▸ hnw⟩
          exact hs_not_z this.1
        · by_contra hnw
          have : s' ∈ pax := hpax_eq.symm ▸ ⟨hs'_sub, hw ▸ hnw⟩
          exact hs'_not_z this.1
      have hc0 : c = planePt 0 0 := by
        obtain ⟨u, v, hu, hv, huv⟩ :=
          (Set.one_lt_ncard_iff (s := pax) (Set.finite_range z).sdiff).mp (by omega)
        have huv0 : u 0 ≠ v 0 := fun h0 ↦ huv (PiLp.ext fun k ↦ by
          fin_cases k <;> [exact h0; exact (hpax_y0 u hu).trans (hpax_y0 v hv).symm])
        have hc_y0 : c 1 = 0 := by
          have hp := (collinear_insert_pair_iff (x := c) huv).mp
            (hz.collinear_range.subset (by
              rintro w (rfl | rfl | rfl)
              exacts [hu.1, hv.1, ⟨⟨p, by omega⟩, hc_eq.symm⟩]))
          simp only [perpLin_apply, PiLp.sub_apply, hpax_y0 u hu, hpax_y0 v hv] at hp
          exact (mul_eq_zero.mp (by linarith : (v 0 - u 0) * c 1 = 0)).resolve_left
            (sub_ne_zero.mpr huv0.symm)
        have hseg_eq : segment ℝ s s' = segment ℝ (planePt 0 1) (planePt 0 (-1)) := by
          rw [← convexHull_pair, ← convexHull_pair, hstars]
        obtain ⟨t, _, htc⟩ := (segment_eq_image ℝ (planePt 0 1) (planePt 0 (-1))).subset
          (hseg_eq ▸ (hinter.symm ▸ mem_singleton c).1)
        have hc_x0 := congrArg (· 0) htc
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_zero] at hc_x0
        exact PiLp.ext fun k ↦ by
          fin_cases k <;> [exact hc_x0.symm.trans (by simp); exact hc_y0.trans (by simp)]
      have hD_std : D = stdDiamond p' q' := by
        have hcD : c ∈ D := hD_eq ▸ hc_eq ▸ Or.inr (Or.inr ⟨⟨p, by omega⟩, rfl⟩)
        have h0_std : planePt 0 0 ∈ stdDiamond p' q' :=
          mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨p', by omega⟩, by simp⟩))
        calc D = insert c (D \ {c}) := (insert_sdiff_self_of_mem hcD).symm
          _ = insert (planePt 0 0) (stdDiamond p' q' \ {planePt 0 0}) := by
            rw [← hdiff, hc0, stdSubdiamond_def]
          _ = stdDiamond p' q' := insert_sdiff_self_of_mem h0_std
      exact diamond_params_eq_of_stdDiamond (isDiamondConfig_iff.mpr ⟨c, hD_std ▸ hD_save⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hX.configEquiv_stdSubdiamond.trans hY.configEquiv_stdSubdiamond.symm
    · exact hX.symm.configEquiv_stdSubdiamond.trans hY.configEquiv_stdSubdiamond.symm

/-- A linear configuration $L_m$ is never equivalent to a triangular configuration $T_n$. -/
theorem not_configEquiv_linear_triangular {m n : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsLinearConfig m X) (hY : IsTriangularConfig n Y) : ¬ ConfigEquiv X Y := by
  intro h
  obtain ⟨f⟩ := configEquiv_def.mp h
  rw [isLinearConfig_iff] at hX
  rw [isTriangularConfig_iff] at hY
  rcases hY with ⟨_, _, _, _, hnc, rfl⟩
  exact hnc (f.collinear_iff_univ.mpr hX.2.2.2)

/-- A linear configuration $L_m$ is never equivalent to a diamond configuration $D_{p,q}$. -/
theorem not_configEquiv_linear_diamond {m p q : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsLinearConfig m X) (hY : IsDiamondConfig p q Y) : ¬ ConfigEquiv X Y := by
  intro h
  obtain ⟨f⟩ := configEquiv_def.mp h
  rw [isLinearConfig_iff] at hX
  rw [isDiamondConfig_iff] at hY; obtain ⟨_, hD⟩ := hY
  rw [isDiamondConfigWithCenter_iff] at hD; rcases hD with ⟨_, z, s, _, _, _, hs, _, _, rfl⟩
  exact hs ((f.collinear_iff_univ.mpr hX.2.2.2).subset fun u hu ↦ by
    rcases hu with rfl | hu; exacts [mem_insert _ _, Or.inr (Or.inr hu)])

/-- A linear configuration $L_m$ is never equivalent to a subdiamond configuration $I_{p,q}$. -/
theorem not_configEquiv_linear_subdiamond {m p q : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsLinearConfig m X) (hY : IsSubdiamondConfig p q Y) : ¬ ConfigEquiv X Y := by
  intro h
  have hcol : Collinear ℝ (stdSubdiamond p q) := by
    obtain ⟨f⟩ := configEquiv_def.mp (h.trans hY.configEquiv_stdSubdiamond)
    rw [isLinearConfig_iff] at hX
    exact f.collinear_iff_univ.mpr hX.2.2.2
  have hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
    rw [isSubdiamondConfig_iff] at hY; rcases hY with ⟨_, _, hD, _⟩
    rw [isDiamondConfigWithCenter_iff] at hD; exact hD.1
  have hpq2 : 2 ≤ p + q := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
  exact stdSubdiamond_star_not_in_collinear_triple (Or.inl rfl) Subset.rfl
    (mem_stdSubdiamond_iff.mpr ⟨by rw [mem_stdDiamond_iff]; simp, by simp [planePt_ext_iff]⟩)
    (by rw [stdSubdiamond_ncard]; omega) hcol

/-- A linear configuration $L_m$ is never equivalent to the sporadic configuration $S_6$. -/
theorem not_configEquiv_linear_sporadic {m : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsLinearConfig m X) (hY : IsSporadicConfig Y) : ¬ ConfigEquiv X Y := by
  intro h
  obtain ⟨f⟩ := configEquiv_def.mp (h.trans hY.configEquiv_stdSporadic)
  rw [isLinearConfig_iff] at hX
  exact not_collinear_of_det_ne_zero (a := planePt 0 0) (b := planePt 7 0) (c := planePt 0 7)
    (by simp) ((f.collinear_iff_univ.mpr hX.2.2.2).subset fun z hz ↦ by
      rw [stdSporadic_def]; rcases hz with rfl | rfl | rfl <;> simp)

/-- A triangular configuration $T_n$ is never equivalent to a diamond configuration $D_{p,q}$. -/
theorem not_configEquiv_triangular_diamond {n p q : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsTriangularConfig n X) (hY : IsDiamondConfig p q Y) : ¬ ConfigEquiv X Y := by
  intro h
  have hT : IsTriangularConfig n (stdDiamond p q) :=
    (h.trans hY.configEquiv_stdDiamond).isTriangularConfig hX
  have hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
    rw [isDiamondConfig_iff] at hY; obtain ⟨_, hD⟩ := hY
    rw [isDiamondConfigWithCenter_iff] at hD; exact hD.1
  have hpq2 : 2 ≤ p + q := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
  rw [isTriangularConfig_iff] at hT
  rcases hT with ⟨_, a, s₀, ha, _, hstd_eq⟩
  -- At least 2 of the 3 axis points `j = 0, 1, 2` lie in `range a`, forcing `range a` onto `y = 0`
  let ax3 : Set EuclideanPlane :=
    {planePt (-(p : ℝ)) 0, planePt (1 - (p : ℝ)) 0, planePt (2 - (p : ℝ)) 0}
  have hax3_sub : ax3 ⊆ stdDiamond p q := by
    rintro _ (rfl | rfl | rfl)
    · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, by simp⟩))
    · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨1, by omega⟩, by simp⟩))
    · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨2, by omega⟩, by simp⟩))
  have hcard3 : ax3.ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [planePt_ext_iff]; constructor <;> linarith),
      ncard_pair (by simp [planePt_ext_iff])]
  have hge2 : 2 ≤ (ax3 \ {s₀}).ncard := by
    have hle := Set.ncard_inter_add_ncard_sdiff_eq_ncard ax3 {s₀} (Set.toFinite _)
    have hi : (ax3 ∩ {s₀}).ncard ≤ 1 :=
      (Set.ncard_le_ncard inter_subset_right (Set.toFinite _)).trans (by simp)
    omega
  obtain ⟨u, v, hu, hv, huv⟩ :=
    (Set.one_lt_ncard_iff (s := ax3 \ {s₀}) (Set.toFinite _)).mp (by omega)
  have hu_a : u ∈ range a := by
    rcases (hstd_eq ▸ hax3_sub hu.1 : u ∈ insert s₀ (range a)) with rfl | hm
    exacts [absurd rfl hu.2, hm]
  have hv_a : v ∈ range a := by
    rcases (hstd_eq ▸ hax3_sub hv.1 : v ∈ insert s₀ (range a)) with rfl | hm
    exacts [absurd rfl hv.2, hm]
  have hy0 : ∀ w ∈ ax3, w 1 = 0 := by rintro _ (rfl | rfl | rfl) <;> simp
  have huv0 : u 0 ≠ v 0 := fun h0 ↦ huv (PiLp.ext fun k ↦ by
    fin_cases k <;> [exact h0; exact (hy0 u hu.1).trans (hy0 v hv.1).symm])
  have hnot_a {y : ℝ} (hy : y ≠ 0) : planePt 0 y ∉ range a := fun hm ↦ by
    have hp := (collinear_insert_pair_iff huv).mp
      (ha.collinear_range.subset (by rintro w (rfl | rfl | rfl); exacts [hu_a, hv_a, hm]))
    simp only [perpLin_apply, PiLp.sub_apply, hy0 u hu.1, hy0 v hv.1,
      planePt_apply_zero, planePt_apply_one, sub_zero] at hp
    exact hy ((mul_eq_zero.mp (by linarith : (v 0 - u 0) * y = 0)).resolve_left
      (sub_ne_zero.mpr huv0.symm))
  have hs1 : planePt 0 1 = s₀ := by
    rcases (hstd_eq ▸ (by rw [mem_stdDiamond_iff]; simp : planePt 0 1 ∈ stdDiamond p q)) with
      h | hm
    exacts [h, absurd hm (hnot_a one_ne_zero)]
  have hsm1 : planePt 0 (-1) = s₀ := by
    rcases (hstd_eq ▸ (by rw [mem_stdDiamond_iff]; simp : planePt 0 (-1) ∈ stdDiamond p q)) with
      h | hm
    exacts [h, absurd hm (hnot_a (by norm_num))]
  have := hs1.trans hsm1.symm
  simp [planePt_ext_iff] at this
  norm_num at this

/-- A triangular configuration $T_n$ is never equivalent to a subdiamond configuration $I_{p,q}$. -/
theorem not_configEquiv_triangular_subdiamond {n p q : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsTriangularConfig n X) (hY : IsSubdiamondConfig p q Y) : ¬ ConfigEquiv X Y := by
  intro h
  have hT : IsTriangularConfig n (stdSubdiamond p q) :=
    (h.trans hY.configEquiv_stdSubdiamond).isTriangularConfig hX
  have hn_eq : n = p + q + 1 := by
    have hc := hT.ncard_eq.symm.trans (stdSubdiamond_ncard p q); omega
  have hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
    rw [isSubdiamondConfig_iff] at hY; rcases hY with ⟨_, _, hD, _⟩
    rw [isDiamondConfigWithCenter_iff] at hD; exact hD.1
  have hpq2 : 2 ≤ p + q := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
  rw [isTriangularConfig_iff] at hT
  rcases hT with ⟨_, a, s₀, ha, _, hstd_eq⟩
  have hcard_a : (range a).ncard = p + q + 1 := by
    rw [Set.ncard_range_of_injective ha.injective, Nat.card_fin, hn_eq]
  -- At least one of `(0,1), (0,-1)` lies in `range a` since `stdSubdiamond = insert s₀ (range a)`
  have hstar_in : planePt 0 1 ∈ range a ∨ planePt 0 (-1) ∈ range a := by
    have hp1 : planePt 0 1 ∈ insert s₀ (range a) :=
      hstd_eq ▸ mem_stdSubdiamond_iff.mpr ⟨by rw [mem_stdDiamond_iff]; simp,
        by simp [planePt_ext_iff]⟩
    have hm1 : planePt 0 (-1) ∈ insert s₀ (range a) :=
      hstd_eq ▸ mem_stdSubdiamond_iff.mpr ⟨by rw [mem_stdDiamond_iff]; simp,
        by simp [planePt_ext_iff]⟩
    rcases hp1 with rfl | h1
    · rcases hm1 with h2 | h2
      · simp [planePt_ext_iff] at h2; norm_num at h2
      · exact Or.inr h2
    · exact Or.inl h1
  have ha_sub : range a ⊆ stdSubdiamond p q := hstd_eq ▸ subset_insert _ _
  rcases hstar_in with h1 | h1
  · exact stdSubdiamond_star_not_in_collinear_triple (Or.inl rfl) ha_sub h1
      (by omega) ha.collinear_range
  · exact stdSubdiamond_star_not_in_collinear_triple (Or.inr rfl) ha_sub h1
      (by omega) ha.collinear_range

/-- A triangular configuration $T_n$ is never equivalent to the sporadic configuration $S_6$. -/
theorem not_configEquiv_triangular_sporadic {n : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsTriangularConfig n X) (hY : IsSporadicConfig Y) : ¬ ConfigEquiv X Y := by
  intro h
  have hT : IsTriangularConfig n stdSporadic :=
    (h.trans hY.configEquiv_stdSporadic).isTriangularConfig hX
  have hn5 : n = 5 := by
    have hc := hT.ncard_eq.symm.trans stdSporadic_ncard; omega
  subst hn5
  rw [isTriangularConfig_iff] at hT
  rcases hT with ⟨_, a, s₀, ha, _, hstd_eq⟩
  have hcard5 : (range a).ncard = 5 := by
    rw [Set.ncard_range_of_injective ha.injective, Nat.card_fin]
  have henc5 : (3 : ENat) ≤ (range a).encard := by
    have : 3 ≤ (range a).ncard := by omega
    rw [(Set.finite_range a).encard_eq_coe_toFinset_card,
      ← Set.ncard_eq_toFinset_card _ (Set.finite_range a)]
    exact_mod_cast this
  have hle3 : ∀ T ⊆ stdSporadic, 3 ≤ T.encard → Collinear ℝ T → T.ncard ≤ 3 := by
    have hs := isSporadicConfig_stdSporadic
    rw [isSporadicConfig_iff] at hs
    rcases hs with ⟨x₁, x₂, x₃, y₁, y₂, y₃, _, hseq, _, _, _, hc_sp⟩
    intro T hTS hcT hcolT
    rcases hc_sp T (hseq ▸ hTS) hcT hcolT with rfl | rfl | rfl <;>
      exact (ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((ncard_insert_le _ _).trans (by simp)) 1)
  have := hle3 (range a) (hstd_eq ▸ subset_insert _ _) henc5 ha.collinear_range
  omega

/-- A diamond configuration $D_{p,q}$ is never equivalent to a subdiamond configuration
$I_{p',q'}$. -/
theorem not_configEquiv_diamond_subdiamond {p q p' q' : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsDiamondConfig p q X) (hY : IsSubdiamondConfig p' q' Y) : ¬ ConfigEquiv X Y := by
  intro h
  obtain ⟨f⟩ := configEquiv_def.mp
    (hX.configEquiv_stdDiamond.symm.trans (h.trans hY.configEquiv_stdSubdiamond))
  -- Every point of `stdDiamond p q` belongs to a 3-point collinear subset, whereas `(0, 1)` in
  -- `stdSubdiamond p' q'` does not.
  have hp1 : planePt 0 1 ∈ stdSubdiamond p' q' :=
    mem_stdSubdiamond_iff.mpr ⟨by rw [mem_stdDiamond_iff]; simp, by simp [planePt_ext_iff]⟩
  obtain ⟨x₀, hx₀⟩ := EquivLike.surjective f ⟨planePt 0 1, hp1⟩
  have hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
    rw [isDiamondConfig_iff] at hX; obtain ⟨_, hD⟩ := hX
    rw [isDiamondConfigWithCenter_iff] at hD; exact hD.1
  have hpq2 : 2 ≤ p + q := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
  have hex_col : ∃ S ⊆ stdDiamond p q, x₀.1 ∈ S ∧ S.ncard = 3 ∧ Collinear ℝ S := by
    rcases mem_stdDiamond_iff.mp x₀.2 with h1 | h1 | ⟨i, hi⟩
    · refine ⟨{planePt 0 1, planePt 0 0, planePt 0 (-1)}, ?_, h1 ▸ mem_insert _ _, ?_, ?_⟩
      · rintro _ (rfl | rfl | rfl)
        · rw [mem_stdDiamond_iff]; simp
        · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨p, by omega⟩, by simp⟩))
        · rw [mem_stdDiamond_iff]; simp
      · rw [ncard_insert_of_notMem (by simp [planePt_ext_iff]; norm_num),
          ncard_pair (by simp [planePt_ext_iff])]
      · exact (collinear_insert_pair_iff (by simp [planePt_ext_iff])).mpr (by simp [perpLin_apply])
    · refine ⟨{planePt 0 1, planePt 0 0, planePt 0 (-1)}, ?_,
        h1 ▸ Or.inr (Or.inr (mem_singleton _)), ?_, ?_⟩
      · rintro _ (rfl | rfl | rfl)
        · rw [mem_stdDiamond_iff]; simp
        · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨p, by omega⟩, by simp⟩))
        · rw [mem_stdDiamond_iff]; simp
      · rw [ncard_insert_of_notMem (by simp [planePt_ext_iff]; norm_num),
          ncard_pair (by simp [planePt_ext_iff])]
      · exact (collinear_insert_pair_iff (by simp [planePt_ext_iff])).mpr (by simp [perpLin_apply])
    · -- Pick `{0, 1, 2}` on axis if `i.1 ≤ 2`, else `{0, 1, i}`
      by_cases hi2 : i.1 ≤ 2
      · refine ⟨{planePt (-(p : ℝ)) 0, planePt (1 - (p : ℝ)) 0, planePt (2 - (p : ℝ)) 0},
          ?_, ?_, ?_, ?_⟩
        · rintro _ (rfl | rfl | rfl)
          · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, by simp⟩))
          · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨1, by omega⟩, by simp⟩))
          · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨2, by omega⟩, by simp⟩))
        · rw [hi]
          rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h0 | h0 | h0 <;> simp [h0]
        · rw [ncard_insert_of_notMem (by simp [planePt_ext_iff]; constructor <;> linarith),
            ncard_pair (by simp [planePt_ext_iff])]
        · exact (collinear_insert_pair_iff (by simp [planePt_ext_iff]; linarith)).mpr
            (by simp [perpLin_apply])
      · refine ⟨{planePt (-(p : ℝ)) 0, planePt (1 - (p : ℝ)) 0, planePt ((i : ℝ) - p) 0},
          ?_, hi ▸ Or.inr (Or.inr (mem_singleton _)), ?_, ?_⟩
        · rintro _ (rfl | rfl | rfl)
          · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, by simp⟩))
          · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨1, by omega⟩, by simp⟩))
          · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩))
        · have hi_gt : (1 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 1 < i.1)
          rw [ncard_insert_of_notMem (by simp [planePt_ext_iff]; constructor <;> linarith),
            ncard_pair (by simp [planePt_ext_iff]; linarith)]
        · exact (collinear_insert_pair_iff (by simp [planePt_ext_iff]; linarith)).mpr
            (by simp [perpLin_apply])
  obtain ⟨S, hS, hxS, hScard, hScol⟩ := hex_col
  let A : Set (stdDiamond p q) := Subtype.val ⁻¹' S
  have hA_val : Subtype.val '' A = S := by
    ext z; exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, hS hz⟩, hz, rfl⟩⟩
  let T : Set EuclideanPlane := Subtype.val '' (f '' A)
  have hT_col : Collinear ℝ T := (f.collinear_iff A).mpr (hA_val ▸ hScol)
  have hT_card : T.ncard = 3 := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ (EquivLike.injective f),
      ← Set.ncard_image_of_injective A Subtype.val_injective, hA_val, hScard]
  have hp1_T : planePt 0 1 ∈ T :=
    ⟨f x₀, ⟨x₀, hxS, rfl⟩, Subtype.ext_iff.mp hx₀⟩
  exact stdSubdiamond_star_not_in_collinear_triple (Or.inl rfl)
    (Subtype.coe_image_subset _ _) hp1_T (by rw [hT_card]) hT_col

private lemma stdSporadic_no_four_collinear {T : Set EuclideanPlane}
    (hT : T ⊆ stdSporadic) (hcard : 4 ≤ T.ncard) : ¬ Collinear ℝ T := by
  intro hcol
  have hs := isSporadicConfig_stdSporadic
  rw [isSporadicConfig_iff] at hs
  rcases hs with ⟨x₁, x₂, x₃, y₁, y₂, y₃, _, hseq, _, _, _, hc_sp⟩
  have hfin : T.Finite := stdSporadic_finite.subset hT
  have henc : (3 : ENat) ≤ T.encard := by
    rw [hfin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card T hfin]
    exact_mod_cast (by omega : 3 ≤ T.ncard)
  have h3 (a b c : EuclideanPlane) : ({a, b, c} : Set EuclideanPlane).ncard ≤ 3 :=
    (ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((ncard_insert_le _ _).trans (by simp)) 1)
  rcases hc_sp T (hseq ▸ hT) henc hcol with hTeq | hTeq | hTeq
  · rw [hTeq] at hcard; linarith [h3 x₁ y₁ y₃]
  · rw [hTeq] at hcard; linarith [h3 x₂ y₂ y₁]
  · rw [hTeq] at hcard; linarith [h3 x₃ y₃ y₂]

/-- A diamond configuration $D_{p,q}$ is never equivalent to the sporadic configuration $S_6$. -/
theorem not_configEquiv_diamond_sporadic {p q : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsDiamondConfig p q X) (hY : IsSporadicConfig Y) : ¬ ConfigEquiv X Y := by
  intro h
  have hsum : p + q = 3 := by
    have hc := hX.ncard_eq.symm.trans (h.ncard_eq.trans hY.ncard_eq); omega
  obtain ⟨f⟩ := configEquiv_def.mp
    (hX.configEquiv_stdDiamond.symm.trans (h.trans hY.configEquiv_stdSporadic))
  let ax : Set EuclideanPlane := range fun i : Fin (p + q + 1) ↦ planePt ((i : ℝ) - p) 0
  have hax_sub : ax ⊆ stdDiamond p q := by
    rintro _ ⟨i, rfl⟩; exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩))
  have hax_val : Subtype.val '' (Subtype.val ⁻¹' ax : Set (stdDiamond p q)) = ax := by
    ext z; exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, hax_sub hz⟩, hz, rfl⟩⟩
  let T := Subtype.val '' (f '' (Subtype.val ⁻¹' ax))
  have hT_card : T.ncard = 4 := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ (EquivLike.injective f),
      ← Set.ncard_image_of_injective _ Subtype.val_injective, hax_val,
      Set.ncard_range_of_injective (fun i j hij ↦ by
        have h0 := congrArg (· 0) hij; simp only [planePt_apply_zero] at h0
        exact Fin.ext (Nat.cast_injective (by linarith : (i : ℝ) = j))),
      Nat.card_fin, hsum]
  have hax_col : Collinear ℝ ax := (isStrictCollinearChain_stdAxis (p + q + 1) p).collinear_range
  exact stdSporadic_no_four_collinear (Subtype.coe_image_subset _ _) (by rw [hT_card])
    ((f.collinear_iff _).mpr (hax_val ▸ hax_col))

/-- A subdiamond configuration $I_{p,q}$ is never equivalent to the sporadic configuration $S_6$. -/
theorem not_configEquiv_subdiamond_sporadic {p q : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsSubdiamondConfig p q X) (hY : IsSporadicConfig Y) : ¬ ConfigEquiv X Y := by
  intro h
  have hsum : p + q = 4 := by
    have hc := hX.ncard_eq.symm.trans (h.ncard_eq.trans hY.ncard_eq); omega
  obtain ⟨f⟩ := configEquiv_def.mp
    (hX.configEquiv_stdSubdiamond.symm.trans (h.trans hY.configEquiv_stdSporadic))
  let pax : Set EuclideanPlane := stdSubdiamond p q \ {planePt 0 1, planePt 0 (-1)}
  have hpax_sub : pax ⊆ stdSubdiamond p q := sdiff_subset
  have hpax_val : Subtype.val '' (Subtype.val ⁻¹' pax : Set (stdSubdiamond p q)) = pax := by
    ext z; exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, hpax_sub hz⟩, hz, rfl⟩⟩
  have hpax_card : pax.ncard = 4 := by
    have hsub2 : ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane) ⊆ stdSubdiamond p q := by
      rintro _ (rfl | rfl) <;>
        exact mem_stdSubdiamond_iff.mpr ⟨by rw [mem_stdDiamond_iff]; simp,
          by simp [planePt_ext_iff]⟩
    rw [Set.ncard_sdiff' hsub2 (stdSubdiamond_finite p q), stdSubdiamond_ncard,
      ncard_pair (by simp [planePt_ext_iff]; norm_num), hsum]
  have hpax_col : Collinear ℝ pax :=
    (isStrictCollinearChain_stdAxis (p + q + 1) p).collinear_range.subset fun z hz ↦ by
      rcases (mem_stdSubdiamond_iff.mp hz.1).1 |> mem_stdDiamond_iff.mp with rfl | rfl | ⟨i, rfl⟩
      exacts [absurd (Or.inl rfl) hz.2, absurd (Or.inr rfl) hz.2, ⟨i, rfl⟩]
  let T := Subtype.val '' (f '' (Subtype.val ⁻¹' pax))
  have hT_card : T.ncard = 4 := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ (EquivLike.injective f),
      ← Set.ncard_image_of_injective _ Subtype.val_injective, hpax_val, hpax_card]
  exact stdSporadic_no_four_collinear (Subtype.coe_image_subset _ _) (by rw [hT_card])
    ((f.collinear_iff _).mpr (hpax_val ▸ hpax_col))

end ClassificationAndNonEquivalence

end Papers.arxiv_2407_17210
