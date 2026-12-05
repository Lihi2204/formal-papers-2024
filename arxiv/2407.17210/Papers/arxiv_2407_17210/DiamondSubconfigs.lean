module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.CountingInvariants
public import Papers.arxiv_2407_17210.PlanarSymmetries
public import Papers.arxiv_2407_17210.FivePointConfigs

/-!
# Diamond Subconfigurations, Infinite Collinear Sets, and Forbidden Subconfigurations

Formalization of Remark 4.8 and Theorem 4.11 of
Carles Cardó, *Convex hull lattices point generated* (`arXiv:2407.17210v1`):

* Classification of all nonempty subconfigurations of a diamond configuration $D_{p,q}$ into the
  four families $L_n$, $T_n$, $I_{p',q'}$, and $D_{p',q'}$, and non-embeddability of $S_6$ in
  $D_{p,q}$.
* Extraction of an $L_\infty$ (`infLinearConfig`) subconfiguration from any infinite collinear
  planar set.
* Forbidden-subconfiguration characterization of complete planar configurations with finite convex
  hull lattices (excluding $V_5$ and $L_\infty$).
-/

public section

namespace Papers.arxiv_2407_17210

open Set

/-! ### Invariance of $V_5$ and finiteness of planar family convex hull lattices -/

section BasicInvarianceAndFiniteness

/-- Configuration equivalence preserves the five-point $V_5$ property. -/
theorem ConfigEquiv.isV5Config {X Y : Set EuclideanPlane}
    (hXY : ConfigEquiv X Y) (hX : IsV5Config X) : IsV5Config Y := by
  obtain ⟨f⟩ := configEquiv_def.mp hXY
  rw [isV5Config_iff] at hX ⊢
  rcases hX with ⟨a, b, c, d, e, rfl, hs1, hs2, hnc⟩
  let S : Set EuclideanPlane := {a, b, c, d, e}
  let pa : S := ⟨a, by simp [S]⟩
  let pb : S := ⟨b, by simp [S]⟩
  let pc : S := ⟨c, by simp [S]⟩
  let pd : S := ⟨d, by simp [S]⟩
  let pe : S := ⟨e, by simp [S]⟩
  have hY_eq : Y = {(f pa).1, (f pb).1, (f pc).1, (f pd).1, (f pe).1} := by
    ext y
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := f.toEquiv.surjective ⟨y, hy⟩
      have hxy : (f x).1 = y := congrArg Subtype.val hx
      rcases x with ⟨x, rfl | rfl | rfl | rfl | rfl⟩
      exacts [Or.inl hxy.symm, Or.inr (Or.inl hxy.symm),
        Or.inr (Or.inr (Or.inl hxy.symm)), Or.inr (Or.inr (Or.inr (Or.inl hxy.symm))),
        Or.inr (Or.inr (Or.inr (Or.inr hxy.symm)))]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [(f pa).2, (f pb).2, (f pc).2, (f pd).2, (f pe).2]
  refine ⟨(f pa).1, (f pb).1, (f pc).1, (f pd).1, (f pe).1, hY_eq,
    f.sbtw_iff.mpr hs1, f.sbtw_iff.mpr hs2, ?_⟩
  rw [← hY_eq]
  intro hcolY
  have himg : Subtype.val '' (f '' (univ : Set S)) = Y := by
    ext y; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨z, _, hzy⟩ ↦ hzy ▸ z.2,
      fun hy ↦ ⟨⟨y, hy⟩, ⟨f.symm ⟨y, hy⟩, f.apply_symm_apply _⟩, rfl⟩⟩
  have hcolX : Collinear ℝ S := by
    have h1 : Collinear ℝ (Subtype.val '' (univ : Set S)) :=
      (f.collinear_iff univ).mp (himg.symm ▸ hcolY)
    exact h1.subset fun z hz ↦ Set.mem_image_of_mem Subtype.val (mem_univ (⟨z, hz⟩ : S))
  exact hnc hcolX

lemma exists_subset_isV5Config_iff {K : Set EuclideanPlane} :
    (∃ V : Set EuclideanPlane, IsV5Config V ∧ IsSubconfig V K) ↔
      ∃ S ⊆ K, IsV5Config S := by
  constructor
  · rintro ⟨V, hV, hsub⟩
    rw [isSubconfig_iff] at hsub
    obtain ⟨S, hSK, hVS⟩ := hsub
    exact ⟨S, hSK, hVS.isV5Config hV⟩
  · rintro ⟨S, hSK, hS⟩
    exact ⟨S, hS, isSubconfig_iff.mpr ⟨S, hSK, ConfigEquiv.refl S⟩⟩

lemma IsLinearConfig.finite_chLattice {n : ℕ} {X : Set EuclideanPlane}
    (h : IsLinearConfig n X) : (chLattice X : Set (ConvexLattice EuclideanPlane)).Finite :=
  (chLattice_finite_iff_isFinitelyCompletable X).mpr
    (isFinitelyCompletable_of_finite_complete h.finite h.isCompleteConfig)

lemma IsTriangularConfig.finite_chLattice {n : ℕ} {X : Set EuclideanPlane}
    (h : IsTriangularConfig n X) : (chLattice X : Set (ConvexLattice EuclideanPlane)).Finite :=
  (chLattice_finite_iff_isFinitelyCompletable X).mpr
    (isFinitelyCompletable_of_finite_complete h.finite h.isCompleteConfig)

lemma IsDiamondConfig.finite_chLattice {p q : ℕ} {X : Set EuclideanPlane}
    (h : IsDiamondConfig p q X) : (chLattice X : Set (ConvexLattice EuclideanPlane)).Finite :=
  (chLattice_finite_iff_isFinitelyCompletable X).mpr
    (isFinitelyCompletable_of_finite_complete h.finite h.isCompleteConfig)

lemma IsSubdiamondConfig.finite_chLattice {p q : ℕ} {X : Set EuclideanPlane}
    (h : IsSubdiamondConfig p q X) : (chLattice X : Set (ConvexLattice EuclideanPlane)).Finite := by
  rw [isSubdiamondConfig_iff] at h
  rcases h with ⟨D, c, hD, rfl⟩
  have hD' : IsDiamondConfig p q D := isDiamondConfig_iff.mpr ⟨c, hD⟩
  exact hD'.finite_chLattice.subset (chLattice_mono sdiff_subset)

lemma IsSporadicConfig.finite_chLattice {X : Set EuclideanPlane}
    (h : IsSporadicConfig X) : (chLattice X : Set (ConvexLattice EuclideanPlane)).Finite :=
  (chLattice_finite_iff_isFinitelyCompletable X).mpr
    (isFinitelyCompletable_of_finite_complete h.finite h.isCompleteConfig)

end BasicInvarianceAndFiniteness

/-! ### Subconfigurations of the diamond configuration -/

section DiamondSubconfigurations

/-- Removing both star points of $D_{p,q}$ yields a linear configuration $L_{p+q+1}$. -/
theorem stdDiamond_sdiff_stars_equiv_stdLinear {p q : ℕ} :
    ConfigEquiv (stdDiamond p q \ {planePt 0 1, planePt 0 (-1)}) (stdLinear (p + q + 1)) := by
  have hlin : IsLinearConfig (p + q + 1) (stdDiamond p q \ {planePt 0 1, planePt 0 (-1)}) := by
    have heq : stdDiamond p q \ {planePt 0 1, planePt 0 (-1)} =
        range fun i : Fin (p + q + 1) ↦ planePt ((i : ℝ) - p) 0 := by
      ext z
      simp only [mem_sdiff, mem_stdDiamond_iff, mem_insert_iff, mem_singleton_iff, mem_range,
        not_or]
      constructor
      · rintro ⟨rfl | rfl | ⟨i, rfl⟩, hne1, hnem1⟩
        · exact absurd rfl hne1
        · exact absurd rfl hnem1
        · exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨Or.inr (Or.inr ⟨i, rfl⟩), ?_, ?_⟩ <;> simp [planePt_ext_iff]
    rw [heq, isLinearConfig_iff]
    refine ⟨by omega, Set.finite_range _, ?_,
      (isStrictCollinearChain_stdAxis (p + q + 1) p).collinear_range⟩
    rw [Set.ncard_range_of_injective
      (isStrictCollinearChain_stdAxis (p + q + 1) p).injective, Nat.card_fin]
  exact hlin.configEquiv_stdLinear

/-- Removing one star point of $D_{p,q}$ (`2 ≤ p + q`) yields $T_{p+q+1}$. -/
theorem stdDiamond_sdiff_star_equiv_stdTriangular {p q : ℕ} (hpq : 2 ≤ p + q) :
    ConfigEquiv (stdDiamond p q \ {planePt 0 (-1)}) (stdTriangular (p + q + 1)) := by
  have htri : IsTriangularConfig (p + q + 1) (stdDiamond p q \ {planePt 0 (-1)}) := by
    have heq : stdDiamond p q \ {planePt 0 (-1)} =
        insert (planePt 0 1) (range fun i : Fin (p + q + 1) ↦ planePt ((i : ℝ) - p) 0) := by
      ext z
      simp only [mem_sdiff, mem_stdDiamond_iff, mem_singleton_iff, mem_insert_iff, mem_range]
      constructor
      · rintro ⟨rfl | rfl | ⟨i, rfl⟩, hne⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨Or.inl rfl, by simp [planePt_ext_iff]; norm_num⟩
        · exact ⟨Or.inr (Or.inr ⟨i, rfl⟩), by simp [planePt_ext_iff]⟩
    rw [heq, isTriangularConfig_iff]
    refine ⟨by omega, fun i : Fin (p + q + 1) ↦ planePt ((i : ℝ) - p) 0, planePt 0 1,
      isStrictCollinearChain_stdAxis (p + q + 1) p, fun hcol ↦ ?_, rfl⟩
    exact not_collinear_of_det_ne_zero (a := planePt (-(p : ℝ)) 0)
      (b := planePt (1 - (p : ℝ)) 0) (c := planePt 0 1) (by simp)
      (hcol.subset (by
        rintro w (rfl | rfl | rfl)
        · exact Or.inr ⟨⟨0, by omega⟩, by simp⟩
        · exact Or.inr ⟨⟨1, by omega⟩, by simp⟩
        · exact Or.inl rfl))
  exact htri.configEquiv_stdTriangular

/-- Removing the center of $D_{p,q}$ gives $I_{p,q}$ as an immediate subconfiguration. -/
theorem subdiamond_isSubconfig_diamond {p q : ℕ} {X Y : Set EuclideanPlane}
    (hX : IsSubdiamondConfig p q X) (hY : IsDiamondConfig p q Y) : IsSubconfig X Y := by
  have h1 : IsSubconfig X (stdDiamond p q) :=
    isSubconfig_iff.mpr ⟨stdSubdiamond p q, fun _ h ↦ (mem_stdSubdiamond_iff.mp h).1,
      hX.configEquiv_stdSubdiamond⟩
  have h2 : IsSubconfig (stdDiamond p q) Y :=
    isSubconfig_iff.mpr ⟨Y, Subset.rfl, hY.configEquiv_stdDiamond.symm⟩
  exact h1.trans h2

/-- Every linear configuration $L_n$ embeds as a subconfiguration of a diamond configuration. -/
theorem exists_diamond_of_isLinearConfig {n : ℕ} {X : Set EuclideanPlane}
    (hX : IsLinearConfig n X) :
    ∃ p q : ℕ, (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) ∧
      IsSubconfig X (stdDiamond p q) := by
  have hn : 0 < n := (isLinearConfig_iff.mp hX).1
  refine ⟨0, max 2 n, by simp; omega, ?_⟩
  rw [isSubconfig_iff]
  let S : Set EuclideanPlane := range fun i : Fin n ↦ planePt (i : ℝ) 0
  have hS_sub : S ⊆ stdDiamond 0 (max 2 n) := by
    rintro _ ⟨i, rfl⟩
    exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨i.1, by omega⟩, by simp⟩))
  have hS_eq : S = stdLinear n := by rw [stdLinear_def]
  exact ⟨S, hS_sub, hS_eq ▸ hX.configEquiv_stdLinear⟩

/-- Every triangular configuration $T_n$ embeds as a subconfiguration of $D_{0,n}$. -/
theorem exists_diamond_of_isTriangularConfig {n : ℕ} {X : Set EuclideanPlane}
    (hX : IsTriangularConfig n X) :
    ∃ p q : ℕ, (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) ∧
      IsSubconfig X (stdDiamond p q) := by
  have hn : 1 < n := (isTriangularConfig_iff.mp hX).1
  refine ⟨0, n, by simp; omega, ?_⟩
  rw [isSubconfig_iff]
  have hsub : stdTriangular n ⊆ stdDiamond 0 n := by
    intro w hw
    rcases mem_stdTriangular_iff.mp hw with rfl | ⟨k, rfl⟩
    · exact mem_stdDiamond_iff.mpr (Or.inl rfl)
    · exact mem_stdDiamond_iff.mpr (Or.inr (Or.inr ⟨⟨k.1, by omega⟩, by simp⟩))
  exact ⟨stdTriangular n, hsub, hX.configEquiv_stdTriangular⟩

/-- Every subdiamond configuration $I_{p,q}$ embeds as a subconfiguration of $D_{p,q}$. -/
theorem exists_diamond_of_isSubdiamondConfig {p q : ℕ} {X : Set EuclideanPlane}
    (hX : IsSubdiamondConfig p q X) :
    ∃ p' q' : ℕ, (p', q') ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) ∧
      IsSubconfig X (stdDiamond p' q') := by
  have hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
    rw [isSubdiamondConfig_iff] at hX
    rcases hX with ⟨D, c, hD, _⟩
    exact (isDiamondConfigWithCenter_iff.mp hD).1
  exact ⟨p, q, hpq, isSubconfig_iff.mpr ⟨stdSubdiamond p q,
    fun _ h ↦ (mem_stdSubdiamond_iff.mp h).1, hX.configEquiv_stdSubdiamond⟩⟩

private lemma subset_stdDiamond_classification {p q : ℕ} {S : Set EuclideanPlane}
    (hS : S ⊆ stdDiamond p q) (hne : S.Nonempty) :
    (∃ n, IsLinearConfig n S) ∨ (∃ n, IsTriangularConfig n S) ∨
      (∃ p' q', IsSubdiamondConfig p' q' S) ∨ (∃ p' q', IsDiamondConfig p' q' S) := by
  have hSfin : S.Finite := (stdDiamond_finite p q).subset hS
  let ax : Set EuclideanPlane := {w ∈ S | w 1 = 0}
  have hax_fin : ax.Finite := hSfin.subset (fun _ h ↦ h.1)
  have hax_col : Collinear ℝ ax := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨0, planePt 1 0, fun w hw ↦ ?_⟩
    exact ⟨w 0, PiLp.ext fun k ↦ by fin_cases k <;> simp [hw.2]⟩
  have hS_split : ∀ w ∈ S, w = planePt 0 1 ∨ w = planePt 0 (-1) ∨ w ∈ ax := by
    intro w hw
    rcases mem_stdDiamond_iff.mp (hS hw) with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hw, by simp⟩)
  by_cases hs1 : planePt 0 1 ∈ S <;> by_cases hs2 : planePt 0 (-1) ∈ S
  · -- Both star points `(0, 1)` and `(0, -1)` belong to `S`
    let negAx : Set EuclideanPlane := {w ∈ ax | w 0 < 0}
    let posAx : Set EuclideanPlane := {w ∈ ax | 0 < w 0}
    have hneg_fin : negAx.Finite := hax_fin.subset (fun _ h ↦ h.1)
    have hpos_fin : posAx.Finite := hax_fin.subset (fun _ h ↦ h.1)
    let p' := negAx.ncard
    let q' := posAx.ncard
    by_cases hpq2 : 2 ≤ p' + q'
    · -- At least 2 nonzero axis points: `S` is `D_{p',q'}` or `I_{p',q'}`
      have hpq_valid : (p', q') ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
        simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or]; omega
      let ax0 : Set EuclideanPlane := insert (planePt 0 0) ax
      have h0_not_neg : planePt 0 0 ∉ negAx := by intro h; have := h.2; simp at this
      have h0_not_pos : planePt 0 0 ∉ posAx := by intro h; have := h.2; simp at this
      have hdisj_np : Disjoint negAx posAx :=
        Set.disjoint_left.mpr fun w hw1 hw2 ↦ (hw1.2.trans hw2.2).ne rfl
      have hax0_eq : ax0 = insert (planePt 0 0) (negAx ∪ posAx) := by
        ext w
        simp only [ax0, negAx, posAx, ax, mem_insert_iff, mem_union, mem_sep_iff]
        constructor
        · rintro (rfl | ⟨hwS, hw1⟩)
          · exact Or.inl rfl
          · rcases lt_trichotomy (w 0) 0 with hlt | h0 | hgt
            · exact Or.inr (Or.inl ⟨⟨hwS, hw1⟩, hlt⟩)
            · exact Or.inl (PiLp.ext fun k ↦ by fin_cases k <;> simp [h0, hw1])
            · exact Or.inr (Or.inr ⟨⟨hwS, hw1⟩, hgt⟩)
        · rintro (rfl | ⟨⟨hwS, hw1⟩, _⟩ | ⟨⟨hwS, hw1⟩, _⟩)
          exacts [Or.inl rfl, Or.inr ⟨hwS, hw1⟩, Or.inr ⟨hwS, hw1⟩]
      have hax0_fin : ax0.Finite := hax_fin.insert _
      have h0_not_union : planePt 0 0 ∉ negAx ∪ posAx := by
        rintro (h | h) <;> [exact h0_not_neg h; exact h0_not_pos h]
      have hax0_card : ax0.ncard = p' + q' + 1 := by
        rw [hax0_eq, ncard_insert_of_notMem h0_not_union (hneg_fin.union hpos_fin),
          ncard_union_eq hdisj_np hneg_fin hpos_fin]
      have hax0_col : Collinear ℝ ax0 := by
        refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨0, planePt 1 0, fun w hw ↦ ?_⟩
        rcases hw with rfl | hw
        · exact ⟨0, PiLp.ext fun k ↦ by fin_cases k <;> simp⟩
        · exact ⟨w 0, PiLp.ext fun k ↦ by fin_cases k <;> simp [hw.2]⟩
      have hax0_lin : IsLinearConfig (p' + q' + 1) ax0 :=
        isLinearConfig_iff.mpr ⟨by omega, hax0_fin, hax0_card, hax0_col⟩
      obtain ⟨z0, hz0_st, hz0_eq⟩ := exists_strictCollinearChain_of_isLinearConfig hax0_lin
      -- Ensure x-coordinates of the chain increase from negative to positive
      obtain ⟨z, hz_st, hz_eq, hz_mono⟩ :
          ∃ z : Fin (p' + q' + 1) → EuclideanPlane,
            IsStrictCollinearChain z ∧ ax0 = range z ∧ StrictMono (fun i ↦ z i 0) := by
        obtain ⟨p₀, v, t, hv, ht, hz0_form⟩ := (isStrictCollinearChain_iff z0).mp hz0_st
        have hv1 : v 1 = 0 := by
          have h0 : z0 ⟨0, by omega⟩ ∈ ax0 := (Set.ext_iff.mp hz0_eq _).mpr (mem_range_self _)
          have h1 : z0 ⟨1, by omega⟩ ∈ ax0 := (Set.ext_iff.mp hz0_eq _).mpr (mem_range_self _)
          have hy0 : z0 ⟨0, by omega⟩ 1 = 0 := by
            rcases h0 with h | h
            · rw [h, planePt_apply_one]
            · exact h.2
          have hy1 : z0 ⟨1, by omega⟩ 1 = 0 := by
            rcases h1 with h | h
            · rw [h, planePt_apply_one]
            · exact h.2
          have hsub : (t ⟨1, by omega⟩ - t ⟨0, by omega⟩) * v 1 = 0 := by
            calc (t ⟨1, by omega⟩ - t ⟨0, by omega⟩) * v 1
                = z0 ⟨1, by omega⟩ 1 - z0 ⟨0, by omega⟩ 1 := by
                  rw [hz0_form ⟨1, by omega⟩, hz0_form ⟨0, by omega⟩]
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
              _ = 0 := by rw [hy0, hy1, sub_self]
          exact (mul_eq_zero.mp hsub).resolve_left
            (sub_ne_zero.mpr (ht (Fin.mk_lt_mk.mpr (by norm_num))).ne')
        have hv0_nz : v 0 ≠ 0 := fun h0 ↦ hv (PiLp.ext fun k ↦ by fin_cases k <;> simp [h0, hv1])
        rcases lt_or_gt_of_ne hv0_nz with hv_neg | hv_pos
        · let z' : Fin (p' + q' + 1) → EuclideanPlane := fun i ↦ z0 ⟨p' + q' - i.1, by omega⟩
          have hr : range z' = range z0 := by
            ext w; constructor
            · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
            · rintro ⟨j, rfl⟩
              exact ⟨⟨p' + q' - j.1, by omega⟩,
                by simp [z', Nat.sub_sub_self (by omega : j.1 ≤ p' + q')]⟩
          refine ⟨z', (isStrictCollinearChain_iff z').mpr ⟨p₀, -v,
            fun i ↦ -t ⟨p' + q' - i.1, by omega⟩, neg_ne_zero.mpr hv,
            fun i j hij ↦ neg_lt_neg (ht (Fin.mk_lt_mk.mpr (by omega))),
            fun i ↦ by simp [z', hz0_form]⟩, hz0_eq.trans hr.symm, fun i j hij ↦ ?_⟩
          have hlt : t ⟨p' + q' - j.1, by omega⟩ < t ⟨p' + q' - i.1, by omega⟩ :=
            ht (Fin.mk_lt_mk.mpr (by omega))
          simp only [z', hz0_form, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          nlinarith
        · refine ⟨z0, hz0_st, hz0_eq, fun i j hij ↦ ?_⟩
          have hlt := ht hij
          simp only [hz0_form, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          nlinarith
      -- Identify the index of `(0, 0)` as `⟨p', _⟩` by counting `negAx`
      obtain ⟨idx0, hidx0⟩ : ∃ idx0 : Fin (p' + q' + 1), z idx0 = planePt 0 0 := by
        have hm : planePt 0 0 ∈ ax0 := mem_insert _ _
        rw [hz_eq] at hm; exact hm
      have hneg_img : negAx = z '' {i : Fin (p' + q' + 1) | i < idx0} := by
        ext w; constructor
        · intro hw
          have hw_ax0 : w ∈ ax0 := Or.inr hw.1
          rw [hz_eq] at hw_ax0
          obtain ⟨i, rfl⟩ := hw_ax0
          refine ⟨i, ?_, rfl⟩
          by_contra hge
          have hle : z idx0 0 ≤ z i 0 := hz_mono.monotone (not_lt.mp hge)
          rw [hidx0, planePt_apply_zero] at hle
          exact hw.2.not_ge hle
        · rintro ⟨i, hi, rfl⟩
          have hlt : z i 0 < 0 := by
            simpa [hidx0] using hz_mono (show i < idx0 from hi)
          have hmem : z i ∈ ax0 := (Set.ext_iff.mp hz_eq _).mpr (mem_range_self i)
          rcases hmem with h0 | hax
          · rw [h0, planePt_apply_zero] at hlt; exact absurd hlt (lt_irrefl 0)
          · exact ⟨hax, hlt⟩
      have hp'_eq : idx0.1 = p' := by
        have hcard_lt : ({i : Fin (p' + q' + 1) | i < idx0} : Set _).ncard = idx0.1 := by
          let f1 : Fin idx0.1 → Fin (p' + q' + 1) := fun k ↦ ⟨k.1, k.2.trans idx0.2⟩
          have hf1_inj : Function.Injective f1 := fun a b h ↦
            Fin.ext (congrArg (Fin.val : Fin (p' + q' + 1) → ℕ) h)
          have hf1 : f1 '' univ = {i : Fin (p' + q' + 1) | i < idx0} := by
            ext i; simp only [mem_image, mem_univ, true_and, Set.mem_ofPred_eq, Fin.lt_def, f1]
            exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.2, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
          rw [← hf1, Set.ncard_image_of_injective _ hf1_inj, ncard_univ, Nat.card_fin]
        have hinj : negAx.ncard = ({i : Fin (p' + q' + 1) | i < idx0} : Set _).ncard := by
          rw [hneg_img, Set.ncard_image_of_injective _ hz_st.injective]
        exact hcard_lt.symm.trans hinj.symm
      have hc_eq : planePt 0 0 = z ⟨p', by omega⟩ := by
        rw [← hidx0]; congr 1; exact Fin.ext (by dsimp; exact hp'_eq)
      let D' : Set EuclideanPlane := insert (planePt 0 1) (insert (planePt 0 (-1)) (range z))
      have hD'_center : IsDiamondConfigWithCenter p' q' D' (planePt 0 0) := by
        rw [isDiamondConfigWithCenter_iff]
        have hx0_le : z ⟨0, by omega⟩ 0 ≤ 0 := by
          rw [show (0 : ℝ) = planePt 0 0 0 by simp, hc_eq]
          exact hz_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le p'))
        have hxm_ge : 0 ≤ z ⟨p' + q', by omega⟩ 0 := by
          rw [show (0 : ℝ) = planePt 0 0 0 by simp, hc_eq]
          exact hz_mono.monotone (Fin.mk_le_mk.mpr (by omega))
        have hx_span : 0 < z ⟨p' + q', by omega⟩ 0 - z ⟨0, by omega⟩ 0 :=
          sub_pos.mpr (hz_mono (Fin.mk_lt_mk.mpr (by omega)))
        have hy_z (i : Fin (p' + q' + 1)) : z i 1 = 0 := by
          have hm : z i ∈ ax0 := (Set.ext_iff.mp hz_eq _).mpr (mem_range_self i)
          rcases hm with h | h
          · rw [h, planePt_apply_one]
          · exact h.2
        have hnc_star (y : ℝ) (hy : y ≠ 0) :
            ¬ Collinear ℝ (insert (planePt 0 y) (range z)) := fun hcol ↦
          not_collinear_of_det_ne_zero (a := z ⟨0, by omega⟩)
            (b := z ⟨p' + q', by omega⟩) (c := planePt 0 y)
            (by rw [hy_z, hy_z, planePt_apply_zero, planePt_apply_one]; intro h;
                exact (mul_eq_zero.mp (by linarith :
                  (z ⟨p' + q', by omega⟩ 0 - z ⟨0, by omega⟩ 0) * y = 0)).elim hx_span.ne' hy)
            (hcol.subset (by
              rintro w (rfl | rfl | rfl)
              exacts [Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl rfl]))
        refine ⟨hpq_valid, z, planePt 0 1, planePt 0 (-1), hz_st, hc_eq,
          hnc_star 1 one_ne_zero, hnc_star (-1) (by norm_num), ?_, rfl⟩
        ext w
        simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨t, _, rfl⟩, ⟨s, _, hws⟩⟩
          have h1 := congrArg (· 1) hws
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_one,
            hy_z] at h1
          have ht : t = 1 / 2 := by linarith
          exact PiLp.ext fun k ↦ by fin_cases k <;> simp [ht]; norm_num
        · rintro rfl
          let den := z ⟨p' + q', by omega⟩ 0 - z ⟨0, by omega⟩ 0
          have hlin_comb :
              (1 - (-z ⟨0, by omega⟩ 0) / den) * z ⟨0, by omega⟩ 0 +
                ((-z ⟨0, by omega⟩ 0) / den) * z ⟨p' + q', by omega⟩ 0 = 0 := by
            have hden_ne : den ≠ 0 := hx_span.ne'
            field_simp [hden_ne]
            dsimp [den]; ring
          refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
            PiLp.ext fun k ↦ by fin_cases k <;> simp; norm_num⟩,
            ⟨(-z ⟨0, by omega⟩ 0) / den,
              ⟨div_nonneg (by linarith) hx_span.le,
                (div_le_one hx_span).mpr (by dsimp [den]; linarith)⟩,
              PiLp.ext fun k ↦ by
                fin_cases k
                · simpa using hlin_comb
                · simp [hy_z]⟩⟩
      by_cases h0S : planePt 0 0 ∈ S
      · -- `S = D'` is `D_{p',q'}`
        have hSD' : S = D' := by
          ext w; simp only [D', ← hz_eq, ax0, mem_insert_iff]
          exact ⟨fun hw ↦ by
            rcases hS_split w hw with rfl | rfl | hwax
            exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr hwax))],
            by rintro (rfl | rfl | rfl | hwax); exacts [hs1, hs2, h0S, hwax.1]⟩
        exact Or.inr (Or.inr (Or.inr ⟨p', q', hSD' ▸ isDiamondConfig_iff.mpr ⟨_, hD'_center⟩⟩))
      · -- `S = D' \ {(0,0)}` is `I_{p',q'}`
        have hSD' : S = D' \ {planePt 0 0} := by
          ext w; simp only [D', ← hz_eq, ax0, mem_sdiff, mem_insert_iff, mem_singleton_iff]
          constructor
          · intro hw
            refine ⟨?_, fun h0 ↦ h0S (h0 ▸ hw)⟩
            rcases hS_split w hw with rfl | rfl | hwax
            exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr hwax))]
          · rintro ⟨rfl | rfl | rfl | hwax, hne0⟩
            exacts [hs1, hs2, absurd rfl hne0, hwax.1]
        exact Or.inr (Or.inr (Or.inl ⟨p', q', isSubdiamondConfig_iff.mpr ⟨D', _, hD'_center,
          hSD'⟩⟩))
    · -- `p' + q' ≤ 1`, so `S.ncard ≤ 4`: classify directly by `S.ncard`
      have hcard_le4 : S.ncard ≤ 4 := by
        have hsub4 : S ⊆ insert (planePt 0 1)
            (insert (planePt 0 (-1)) (insert (planePt 0 0) (negAx ∪ posAx))) := by
          intro w hw
          rcases hS_split w hw with rfl | rfl | ⟨hwS, hw1⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rcases lt_trichotomy (w 0) 0 with hlt | h0 | hgt
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hwS, hw1⟩, hlt⟩)))
            · exact Or.inr (Or.inr (Or.inl (PiLp.ext fun k ↦ by fin_cases k <;> simp [h0, hw1])))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hwS, hw1⟩, hgt⟩)))
        have hfin_u : (insert (planePt 0 1)
            (insert (planePt 0 (-1)) (insert (planePt 0 0) (negAx ∪ posAx)))).Finite :=
          (((hneg_fin.union hpos_fin).insert _).insert _).insert _
        have hle := (Set.ncard_le_ncard hsub4 hfin_u).trans
          ((ncard_insert_le _ _).trans (Nat.add_le_add_right
            ((ncard_insert_le _ _).trans (Nat.add_le_add_right
              ((ncard_insert_le _ _).trans (Nat.add_le_add_right
                (ncard_union_le negAx posAx) 1)) 1)) 1))
        -- Wait: `1 + 1 + 1 + (p' + q') ≤ 4`!
        omega
      have hge2 : 2 ≤ S.ncard := by
        have hpair : ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane) ⊆ S := by
          rintro w (rfl | rfl) <;> assumption
        have h2 : ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane).ncard = 2 :=
          ncard_pair (by simp [planePt_ext_iff]; norm_num)
        linarith [Set.ncard_le_ncard hpair hSfin]
      rcases (by omega : S.ncard = 2 ∨ S.ncard = 3 ∨ S.ncard = 4) with hc2 | hc3 | hc4
      · obtain ⟨u, v, huv, rfl⟩ := ncard_eq_two.mp hc2
        exact Or.inl ⟨2, isLinearConfig_iff.mpr ⟨by norm_num, by simp, hc2, collinear_pair ℝ u v⟩⟩
      · rcases classification_ncard_eq_three hc3 with h | h
        · exact Or.inl ⟨3, h⟩
        · exact Or.inr (Or.inl ⟨2, h⟩)
      · rcases classification_ncard_eq_four hc4 with h | h | h | h
        · exact Or.inl ⟨4, h⟩
        · exact Or.inr (Or.inl ⟨3, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨0, 2, h⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨1, 1, h⟩))
  · -- `(0, 1) ∈ S` and `(0, -1) ∉ S`
    have hS_eq : S = insert (planePt 0 1) ax := by
      ext w; simp only [mem_insert_iff]
      exact ⟨fun hw ↦ by
        rcases hS_split w hw with rfl | rfl | hwax
        exacts [Or.inl rfl, absurd hw hs2, Or.inr hwax],
        by rintro (rfl | hwax); exacts [hs1, hwax.1]⟩
    by_cases hax2 : 2 ≤ ax.ncard
    · have hax_lin : IsLinearConfig ax.ncard ax :=
        isLinearConfig_iff.mpr ⟨by omega, hax_fin, rfl, hax_col⟩
      obtain ⟨a, ha, hax_rg⟩ := exists_strictCollinearChain_of_isLinearConfig hax_lin
      have hnc : ¬ Collinear ℝ (insert (planePt 0 1) (range a)) := by
        intro hcol
        have ha0 : a ⟨0, by omega⟩ ∈ ax := (Set.ext_iff.mp hax_rg _).mpr (mem_range_self _)
        have ha1 : a ⟨1, by omega⟩ ∈ ax := (Set.ext_iff.mp hax_rg _).mpr (mem_range_self _)
        have hne01 : a ⟨0, by omega⟩ 0 ≠ a ⟨1, by omega⟩ 0 := fun h0 ↦ by
          have heq : a ⟨0, by omega⟩ = a ⟨1, by omega⟩ := PiLp.ext fun k ↦ by
            fin_cases k
            · simpa using h0
            · simpa using ha0.2.trans ha1.2.symm
          have hfin := congrArg Fin.val (ha.injective heq)
          dsimp at hfin; omega
        exact not_collinear_of_det_ne_zero (a := a ⟨0, by omega⟩) (b := a ⟨1, by omega⟩)
          (c := planePt 0 1)
          (by rw [ha0.2, ha1.2, planePt_apply_zero, planePt_apply_one]; intro h
              exact hne01 (by linarith))
          (hcol.subset (by
            rintro w (rfl | rfl | rfl)
            exacts [Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl rfl]))
      exact Or.inr (Or.inl ⟨ax.ncard, isTriangularConfig_iff.mpr
        ⟨by omega, a, planePt 0 1, ha, hnc, hS_eq.trans (by rw [← hax_rg])⟩⟩)
    · have hle2 : S.ncard ≤ 2 := by
        rw [hS_eq]; linarith [ncard_insert_le (planePt 0 1) ax]
      have hpos : 0 < S.ncard := Set.ncard_pos hSfin |>.mpr hne
      rcases (by omega : S.ncard = 1 ∨ S.ncard = 2) with hc1 | hc2
      · obtain ⟨u, rfl⟩ := ncard_eq_one.mp hc1
        exact Or.inl ⟨1, isLinearConfig_iff.mpr ⟨by norm_num, by simp, hc1,
          collinear_singleton ℝ u⟩⟩
      · obtain ⟨u, v, _, rfl⟩ := ncard_eq_two.mp hc2
        exact Or.inl ⟨2, isLinearConfig_iff.mpr ⟨by norm_num, by simp, hc2, collinear_pair ℝ u v⟩⟩
  · -- `(0, 1) ∉ S` and `(0, -1) ∈ S`
    have hS_eq : S = insert (planePt 0 (-1)) ax := by
      ext w; simp only [mem_insert_iff]
      exact ⟨fun hw ↦ by
        rcases hS_split w hw with rfl | rfl | hwax
        exacts [absurd hw hs1, Or.inl rfl, Or.inr hwax],
        by rintro (rfl | hwax); exacts [hs2, hwax.1]⟩
    by_cases hax2 : 2 ≤ ax.ncard
    · have hax_lin : IsLinearConfig ax.ncard ax :=
        isLinearConfig_iff.mpr ⟨by omega, hax_fin, rfl, hax_col⟩
      obtain ⟨a, ha, hax_rg⟩ := exists_strictCollinearChain_of_isLinearConfig hax_lin
      have hnc : ¬ Collinear ℝ (insert (planePt 0 (-1)) (range a)) := by
        intro hcol
        have ha0 : a ⟨0, by omega⟩ ∈ ax := (Set.ext_iff.mp hax_rg _).mpr (mem_range_self _)
        have ha1 : a ⟨1, by omega⟩ ∈ ax := (Set.ext_iff.mp hax_rg _).mpr (mem_range_self _)
        have hne01 : a ⟨0, by omega⟩ 0 ≠ a ⟨1, by omega⟩ 0 := fun h0 ↦ by
          have heq : a ⟨0, by omega⟩ = a ⟨1, by omega⟩ := PiLp.ext fun k ↦ by
            fin_cases k
            · simpa using h0
            · simpa using ha0.2.trans ha1.2.symm
          have hfin := congrArg Fin.val (ha.injective heq)
          dsimp at hfin; omega
        exact not_collinear_of_det_ne_zero (a := a ⟨0, by omega⟩) (b := a ⟨1, by omega⟩)
          (c := planePt 0 (-1))
          (by rw [ha0.2, ha1.2, planePt_apply_zero, planePt_apply_one]; intro h
              exact hne01 (by linarith))
          (hcol.subset (by
            rintro w (rfl | rfl | rfl)
            exacts [Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl rfl]))
      exact Or.inr (Or.inl ⟨ax.ncard, isTriangularConfig_iff.mpr
        ⟨by omega, a, planePt 0 (-1), ha, hnc, hS_eq.trans (by rw [← hax_rg])⟩⟩)
    · have hle2 : S.ncard ≤ 2 := by
        rw [hS_eq]; linarith [ncard_insert_le (planePt 0 (-1)) ax]
      have hpos : 0 < S.ncard := Set.ncard_pos hSfin |>.mpr hne
      rcases (by omega : S.ncard = 1 ∨ S.ncard = 2) with hc1 | hc2
      · obtain ⟨u, rfl⟩ := ncard_eq_one.mp hc1
        exact Or.inl ⟨1, isLinearConfig_iff.mpr ⟨by norm_num, by simp, hc1,
          collinear_singleton ℝ u⟩⟩
      · obtain ⟨u, v, _, rfl⟩ := ncard_eq_two.mp hc2
        exact Or.inl ⟨2, isLinearConfig_iff.mpr ⟨by norm_num, by simp, hc2, collinear_pair ℝ u v⟩⟩
  · -- Neither star point belongs to `S`: `S = ax` is collinear
    have hS_eq : S = ax := Subset.antisymm
      (fun w hw ↦ by
        rcases hS_split w hw with rfl | rfl | hwax
        exacts [absurd hw hs1, absurd hw hs2, hwax])
      (fun _ h ↦ h.1)
    have hpos : 0 < S.ncard := (Set.ncard_pos hSfin).mpr hne
    exact Or.inl ⟨S.ncard, isLinearConfig_iff.mpr ⟨hpos, hSfin, rfl, hS_eq ▸ hax_col⟩⟩

/-- Any nonempty subconfiguration of a diamond configuration $D_{p,q}$ belongs to one (and, by the
cross-family non-equivalence theorems, only one) of the four families $L_n$, $T_n$, $I_{p',q'}$,
or $D_{p',q'}$. -/
theorem subconfig_of_diamond_classification {p q : ℕ} {X D : Set EuclideanPlane}
    (hD : IsDiamondConfig p q D) (hX : X.Nonempty) (hsub : IsSubconfig X D) :
    (∃ n, IsLinearConfig n X) ∨ (∃ n, IsTriangularConfig n X) ∨
      (∃ p' q', IsSubdiamondConfig p' q' X) ∨ (∃ p' q', IsDiamondConfig p' q' X) := by
  have hsub_std : IsSubconfig X (stdDiamond p q) :=
    hsub.trans (isSubconfig_iff.mpr ⟨stdDiamond p q, Subset.rfl, hD.configEquiv_stdDiamond⟩)
  rw [isSubconfig_iff] at hsub_std
  obtain ⟨S, hS, hXS⟩ := hsub_std
  have hSne : S.Nonempty := by
    obtain ⟨f⟩ := configEquiv_def.mp hXS
    obtain ⟨x₀, hx₀⟩ := hX
    exact ⟨(f ⟨x₀, hx₀⟩).1, (f ⟨x₀, hx₀⟩).2⟩
  rcases subset_stdDiamond_classification hS hSne with
    ⟨n, hn⟩ | ⟨n, hn⟩ | ⟨p', q', hpq⟩ | ⟨p', q', hpq⟩
  · exact Or.inl ⟨n, hXS.symm.isLinearConfig hn⟩
  · exact Or.inr (Or.inl ⟨n, hXS.symm.isTriangularConfig hn⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p', q', hXS.symm.isSubdiamondConfig hpq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p', q', hXS.symm.isDiamondConfig hpq⟩))

/-- The sporadic configuration $S_6$ is not a subconfiguration of any diamond configuration
$D_{p,q}$. -/
theorem not_isSubconfig_sporadic_diamond {p q : ℕ} {X D : Set EuclideanPlane}
    (hX : IsSporadicConfig X) (hD : IsDiamondConfig p q D) : ¬ IsSubconfig X D := by
  intro hsub
  have hne : X.Nonempty := by
    have := hX.ncard_eq
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  rcases subconfig_of_diamond_classification hD hne hsub with
    ⟨n, hn⟩ | ⟨n, hn⟩ | ⟨p', q', hpq⟩ | ⟨p', q', hpq⟩
  · exact not_configEquiv_linear_sporadic hn hX (ConfigEquiv.refl X)
  · exact not_configEquiv_triangular_sporadic hn hX (ConfigEquiv.refl X)
  · exact not_configEquiv_subdiamond_sporadic hpq hX (ConfigEquiv.refl X)
  · exact not_configEquiv_diamond_sporadic hpq hX (ConfigEquiv.refl X)

lemma isSubconfig_stdDiamond_finite_chLattice {p q : ℕ} {X : Set EuclideanPlane}
    (hsub : IsSubconfig X (stdDiamond p q)) :
    (chLattice X : Set (ConvexLattice EuclideanPlane)).Finite := by
  by_cases hX : X.Nonempty
  · rw [isSubconfig_iff] at hsub
    obtain ⟨S, hS, hXS⟩ := hsub
    have hSne : S.Nonempty := by
      obtain ⟨f⟩ := configEquiv_def.mp hXS
      obtain ⟨x₀, hx₀⟩ := hX
      exact ⟨(f ⟨x₀, hx₀⟩).1, (f ⟨x₀, hx₀⟩).2⟩
    rcases subset_stdDiamond_classification hS hSne with
      ⟨n, hn⟩ | ⟨n, hn⟩ | ⟨p', q', hpq⟩ | ⟨p', q', hpq⟩
    · exact (hXS.symm.isLinearConfig hn).finite_chLattice
    · exact (hXS.symm.isTriangularConfig hn).finite_chLattice
    · exact (hXS.symm.isSubdiamondConfig hpq).finite_chLattice
    · exact (hXS.symm.isDiamondConfig hpq).finite_chLattice
  · rw [Set.not_nonempty_iff_eq_empty.mp hX]
    refine (Set.finite_singleton (⊥ : ConvexLattice EuclideanPlane)).subset fun A hA ↦
      mem_singleton_iff.mpr <| chLattice_induction (P := fun B ↦ B = ⊥)
        rfl (fun _ hx ↦ False.elim hx)
        (fun _ _ _ _ h1 h2 ↦ by rw [h1, h2, sup_idem])
        (fun _ _ _ _ h1 h2 ↦ by rw [h1, h2, inf_idem]) hA

end DiamondSubconfigurations

/-! ### Infinite collinear sets and $L_\infty$ (`infLinearConfig`) -/

section InfiniteCollinear

private lemma exists_strictMono_or_strictAnti_of_infinite {T : Set ℝ} (hT : T.Infinite) :
    (∃ f : ℕ → ℝ, StrictMono f ∧ range f ⊆ T) ∨ (∃ f : ℕ → ℝ, StrictAnti f ∧ range f ⊆ T) := by
  classical
  by_cases hex : ∃ M : Set ℝ, M ⊆ T ∧ M.Infinite ∧ ∀ x ∈ M, ∃ y ∈ M, x < y
  · left
    obtain ⟨M, hMT, hMinf, hstep⟩ := hex
    obtain ⟨m₀, hm₀⟩ := hMinf.nonempty
    let g : ℕ → M := fun n ↦
      Nat.rec ⟨m₀, hm₀⟩ (fun _ cur ↦ ⟨(hstep cur.1 cur.2).choose,
        (hstep cur.1 cur.2).choose_spec.1⟩) n
    refine ⟨fun n ↦ (g n).1, strictMono_nat_of_lt_succ fun n ↦ ?_, ?_⟩
    · exact (hstep (g n).1 (g n).2).choose_spec.2
    · rintro _ ⟨n, rfl⟩; exact hMT (g n).2
  · right
    have hmax : ∀ M : Set ℝ, M ⊆ T → M.Infinite → ∃ x ∈ M, ∀ y ∈ M, y ≤ x := by
      intro M hMT hMinf
      by_contra hno
      push Not at hno
      exact hex ⟨M, hMT, hMinf, hno⟩
    let S : ℕ → {M : Set ℝ // M ⊆ T ∧ M.Infinite} := fun n ↦
      Nat.rec ⟨T, Subset.rfl, hT⟩
        (fun _ cur ↦
          let m := (hmax cur.1 cur.2.1 cur.2.2).choose
          ⟨cur.1 \ {m}, sdiff_subset.trans cur.2.1, cur.2.2.sdiff (finite_singleton m)⟩) n
    let f : ℕ → ℝ := fun n ↦ (hmax (S n).1 (S n).2.1 (S n).2.2).choose
    refine ⟨f, strictAnti_nat_of_succ_lt fun n ↦ ?_, ?_⟩
    · have hmem : f (n + 1) ∈ (S n).1 \ {f n} :=
        (hmax (S (n + 1)).1 (S (n + 1)).2.1 (S (n + 1)).2.2).choose_spec.1
      have hle : f (n + 1) ≤ f n :=
        (hmax (S n).1 (S n).2.1 (S n).2.2).choose_spec.2 (f (n + 1)) hmem.1
      exact lt_of_le_of_ne hle hmem.2
    · rintro _ ⟨n, rfl⟩
      exact (S n).2.1 (hmax (S n).1 (S n).2.1 (S n).2.2).choose_spec.1

private lemma mem_convexHull_strictMono_nat_iff {p₀ v : EuclideanPlane} (hv : v ≠ 0)
    {t : ℕ → ℝ} (ht : StrictMono t) (A : Set ℕ) (k : ℕ) :
    p₀ + t k • v ∈ convexHull ℝ ((fun n : ℕ ↦ p₀ + t n • v) '' A) ↔
      (∃ i ∈ A, i ≤ k) ∧ (∃ j ∈ A, k ≤ j) := by
  let w : ℕ → EuclideanPlane := fun n ↦ p₀ + t n • v
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hv (PiLp.ext fun r ↦ by fin_cases r <;> simp [h0.1, h0.2])
  let φ : EuclideanPlane →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ if v 0 ≠ 0 then q 0 / v 0 else q 1 / v 1
      map_add' := fun q₁ q₂ ↦ by
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c q ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hφ_eval (r : ℝ) : φ (p₀ + r • v) = φ p₀ + r := by
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs with h0
    · field_simp [h0]
    · have h1 : v 1 ≠ 0 := hv01.resolve_left h0
      field_simp [h1]
  constructor
  · intro hmem
    refine ⟨?_, ?_⟩
    · by_contra hno_le
      push Not at hno_le
      refine notMem_convexHull_of_linear_lt (-φ) (c := -(φ p₀ + t (k + 1))) (fun q hq ↦ ?_)
        (by simp only [LinearMap.neg_apply, hφ_eval]; linarith [ht (Nat.lt_succ_self k)]) hmem
      obtain ⟨i, hiA, rfl⟩ := hq
      have hki : k + 1 ≤ i := hno_le i hiA
      dsimp only
      simp only [LinearMap.neg_apply, hφ_eval]
      linarith [ht.monotone hki]
    · by_contra hno_ge
      push Not at hno_ge
      rcases k with _ | m
      · have hA_emp : A = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj ↦
          (Nat.not_lt_zero j) (hno_ge j hj)
        rw [hA_emp, image_empty, convexHull_empty] at hmem
        exact hmem
      · refine notMem_convexHull_of_linear_lt φ (c := φ p₀ + t m) (fun q hq ↦ ?_)
          (by rw [hφ_eval]; linarith [ht (Nat.lt_succ_self m)]) hmem
        obtain ⟨j, hjA, rfl⟩ := hq
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (hno_ge j hjA)
        dsimp only
        simp only [hφ_eval]
        linarith [ht.monotone hjm]
  · rintro ⟨⟨i, hiA, hik⟩, ⟨j, hjA, hkj⟩⟩
    by_cases hij : i = j
    · have hki : k = i := le_antisymm (hij ▸ hkj) hik
      rw [hki]
      exact subset_convexHull ℝ (w '' A) ⟨i, hiA, rfl⟩
    · have hij_lt : i < j := lt_of_le_of_ne (hik.trans hkj) hij
      have hden : 0 < t j - t i := sub_pos.mpr (ht hij_lt)
      let α := (t j - t k) / (t j - t i)
      let β := (t k - t i) / (t j - t i)
      have hseg : w k ∈ segment ℝ (w i) (w j) := by
        refine ⟨α, β, div_nonneg (sub_nonneg.mpr (ht.monotone hkj)) hden.le,
          div_nonneg (sub_nonneg.mpr (ht.monotone hik)) hden.le,
          by dsimp [α, β]; field_simp [hden.ne']; ring, ?_⟩
        dsimp only [w]
        have hcomb : α * t i + β * t j = t k := by dsimp [α, β]; field_simp [hden.ne']; ring
        have hsum : α + β = 1 := by dsimp [α, β]; field_simp [hden.ne']; ring
        calc α • (p₀ + t i • v) + β • (p₀ + t j • v)
            = (α + β) • p₀ + (α * t i + β * t j) • v := by module
          _ = p₀ + t k • v := by rw [hsum, hcomb, one_smul]
      exact (convex_convexHull ℝ (w '' A)).segment_subset
        (subset_convexHull ℝ (w '' A) ⟨i, hiA, rfl⟩)
        (subset_convexHull ℝ (w '' A) ⟨j, hjA, rfl⟩) hseg

private lemma configEquiv_infLinear_of_strictMono_line {p₀ v : EuclideanPlane} (hv : v ≠ 0)
    {t : ℕ → ℝ} (ht : StrictMono t) :
    ConfigEquiv infLinearConfig (range fun n : ℕ ↦ p₀ + t n • v) := by
  let u : ℕ → EuclideanPlane := fun n ↦ 0 + (n : ℝ) • planePt 1 0
  let w : ℕ → EuclideanPlane := fun n ↦ p₀ + t n • v
  have hu_pt (n : ℕ) : u n = planePt (n : ℝ) 0 := PiLp.ext fun k ↦ by fin_cases k <;> simp [u]
  have hu_eq : range u = infLinearConfig := by
    rw [infLinearConfig_def]; ext q; simp [hu_pt]
  have hv0 : planePt 1 0 ≠ 0 := fun h ↦ by have := congrArg (· 0) h; simp at this
  have ht0 : StrictMono (fun n : ℕ ↦ (n : ℝ)) := Nat.strictMono_cast
  have hu_inj : Function.Injective u := fun i j hij ↦ ht0.injective (line_coord_unique hv0 hij)
  have hw_inj : Function.Injective w := fun i j hij ↦ ht.injective (line_coord_unique hv hij)
  let e₁ : ℕ ≃ infLinearConfig :=
    Equiv.ofBijective (fun n ↦ ⟨u n, hu_eq ▸ mem_range_self n⟩)
      ⟨fun i j h ↦ hu_inj (congrArg Subtype.val h),
       fun ⟨q, hq⟩ ↦ by rw [← hu_eq] at hq; obtain ⟨n, hn⟩ := hq; exact ⟨n, Subtype.ext hn⟩⟩
  let e₂ : ℕ ≃ range w :=
    Equiv.ofBijective (fun n ↦ ⟨w n, mem_range_self n⟩)
      ⟨fun i j h ↦ hw_inj (congrArg Subtype.val h),
       fun ⟨q, hq⟩ ↦ by obtain ⟨n, hn⟩ := hq; exact ⟨n, Subtype.ext hn⟩⟩
  let e : infLinearConfig ≃ range w := e₁.symm.trans e₂
  have he₁_val (n : ℕ) : (e₁ n).1 = u n := rfl
  have he₂_val (n : ℕ) : (e₂ n).1 = w n := rfl
  rw [configEquiv_def]
  refine ⟨{ toEquiv := e, map_rchOperator' := fun A ↦ ?_ }⟩
  have hA1 : Subtype.val '' A = u '' (e₁ ⁻¹' A) := by
    ext q; simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e₁.symm x, by simpa using hx, congrArg Subtype.val (e₁.apply_symm_apply x)⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨e₁ n, hn, rfl⟩
  have hA2 : Subtype.val '' (e '' A) = w '' (e₁ ⁻¹' A) := by
    ext q; simp only [mem_image, mem_preimage, e, Equiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e₁.symm x, by simpa using hx, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨e₂ n, ⟨e₁ n, hn, by simp⟩, rfl⟩
  ext y
  obtain ⟨k, rfl⟩ := e₂.surjective y
  have hL : e₂ k ∈ e '' rchOperator infLinearConfig A ↔
      e₁ k ∈ rchOperator infLinearConfig A := by
    simp only [mem_image, e, Equiv.trans_apply, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro ⟨x, hx, hxk⟩
      have hxe : x = e₁ k := by simpa using congrArg e₁ hxk
      rwa [← hxe]
    · intro hk
      exact ⟨e₁ k, hk, by simp⟩
  rw [hL, mem_rchOperator_iff, mem_rchOperator_iff, he₁_val, he₂_val, hA1, hA2]
  exact (mem_convexHull_strictMono_nat_iff hv0 ht0 (e₁ ⁻¹' A) k).trans
    (mem_convexHull_strictMono_nat_iff hv ht (e₁ ⁻¹' A) k).symm

/-- Every planar set containing an infinite collinear subset contains $L_\infty$ (`infLinearConfig`)
as a subconfiguration. -/
theorem isSubconfig_infLinearConfig_of_infinite_collinear {L K : Set EuclideanPlane}
    (hLK : L ⊆ K) (hinf : L.Infinite) (hcol : Collinear ℝ L) :
    IsSubconfig infLinearConfig K := by
  classical
  obtain ⟨p₀, hp₀, p₁, hp₁, hp₀₁⟩ := hinf.nontrivial
  let v : EuclideanPlane := p₁ - p₀
  have hv : v ≠ 0 := sub_ne_zero.mpr hp₀₁.symm
  have hspan (x : EuclideanPlane) (hx : x ∈ L) : ∃ r : ℝ, x = p₀ + r • v := by
    have hm : x ∈ affineSpan ℝ ({p₀, p₁} : Set EuclideanPlane) :=
      hcol.mem_affineSpan_of_mem_of_ne hp₀ hp₁ hx hp₀₁
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
    exact ⟨r, by rw [AffineMap.lineMap_apply_module, sub_smul, one_smul, smul_sub]; abel⟩
  let coord : L → ℝ := fun x ↦ (hspan x.1 x.2).choose
  have hcoord (x : L) : x.1 = p₀ + coord x • v := (hspan x.1 x.2).choose_spec
  have hcoord_inj : Function.Injective coord := fun x y hxy ↦
    Subtype.ext ((hcoord x).trans (by rw [hxy, ← hcoord y]))
  let _ : Infinite L := hinf.to_subtype
  have hT_inf : (range coord).Infinite := Set.infinite_range_of_injective hcoord_inj
  rcases exists_strictMono_or_strictAnti_of_infinite hT_inf with ⟨t, ht, ht_sub⟩ | ⟨t, ht, ht_sub⟩
  · have hsub : range (fun n : ℕ ↦ p₀ + t n • v) ⊆ K := by
      rintro _ ⟨n, rfl⟩
      obtain ⟨x, hx⟩ := ht_sub (mem_range_self n)
      dsimp only
      rw [← hx, ← hcoord x]
      exact hLK x.2
    exact isSubconfig_iff.mpr ⟨_, hsub, configEquiv_infLinear_of_strictMono_line hv ht⟩
  · have ht' : StrictMono (fun n : ℕ ↦ -t n) := fun i j hij ↦ neg_lt_neg (ht hij)
    have hsub : range (fun n : ℕ ↦ p₀ + (-t n) • (-v)) ⊆ K := by
      rintro _ ⟨n, rfl⟩
      obtain ⟨x, hx⟩ := ht_sub (mem_range_self n)
      dsimp only
      rw [neg_smul, smul_neg, neg_neg, ← hx, ← hcoord x]
      exact hLK x.2
    exact isSubconfig_iff.mpr ⟨_, hsub,
      configEquiv_infLinear_of_strictMono_line (neg_ne_zero.mpr hv) ht'⟩

lemma infLinearConfig_infinite : infLinearConfig.Infinite := by
  rw [infLinearConfig_def]
  exact Set.infinite_range_of_injective fun i j hij ↦ by
    have h0 := congrArg (· 0) hij
    simp only [planePt_apply_zero, Nat.cast_inj] at h0
    exact h0

end InfiniteCollinear

/-! ### Forbidden-subconfiguration theorem -/

section ForbiddenSubconfigurations

lemma exists_sbtw_of_complete_ncard_ge_five {K : Set EuclideanPlane}
    (hK : IsCompleteConfig K) {S : Set EuclideanPlane} (hSK : S ⊆ K)
    (hSfin : S.Finite) (hS5 : S.ncard = 5) :
    ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, Sbtw ℝ a b c := by
  by_cases hgp : InGeneralPosition S
  · obtain ⟨Q, hQS, hQ4, hQconv⟩ := exists_convex_quad_of_five_generalPosition hSfin hS5 hgp
    have hI11 : IsSubdiamondConfig 1 1 Q :=
      isSubdiamondConfig_one_one_of_inConvexPosition hQconv hQ4
    rw [isSubdiamondConfig_iff] at hI11
    rcases hI11 with ⟨D, c, hD, hQ_eq⟩
    have hDK : D ⊆ K := by
      have hcomp := configCompletion_subdiamond_eq_diamond (by norm_num) (by norm_num) hD
      rw [← hQ_eq] at hcomp
      rw [← isCompleteConfig_iff.mp hK, ← hcomp]
      exact configCompletion_mono (hQS.trans hSK)
    rw [isDiamondConfigWithCenter_iff] at hD
    rcases hD with ⟨_, z, s, s', hz, _, _, _, _, rfl⟩
    obtain ⟨p₀, v, t, hv, ht, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
    refine ⟨z 0, hDK (Or.inr (Or.inr ⟨0, rfl⟩)),
      z 1, hDK (Or.inr (Or.inr ⟨1, rfl⟩)),
      z 2, hDK (Or.inr (Or.inr ⟨2, rfl⟩)), ?_⟩
    rw [hz_eq 0, hz_eq 1, hz_eq 2]
    exact sbtw_of_strictMono_line hv ht (by decide) (by decide)
  · rw [inGeneralPosition_iff_forall_triple] at hgp
    push Not at hgp
    rcases hgp with ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz, hcol⟩
    have h3 : ({x, y, z} : Set EuclideanPlane).ncard = 3 := by
      rw [ncard_insert_of_notMem (by simp [hxy, hxz]), ncard_pair hyz]
    have hlin : IsLinearConfig 3 {x, y, z} :=
      isLinearConfig_iff.mpr ⟨by norm_num, by simp, h3, hcol⟩
    obtain ⟨w, hw, hw_eq⟩ := exists_strictCollinearChain_of_isLinearConfig hlin
    have hwK (i : Fin 3) : w i ∈ K := by
      have hm : w i ∈ ({x, y, z} : Set EuclideanPlane) := by rw [hw_eq]; exact mem_range_self i
      rcases hm with rfl | rfl | rfl <;> exact hSK ‹_›
    obtain ⟨p₀, v, t, hv, ht, hw_form⟩ := (isStrictCollinearChain_iff w).mp hw
    refine ⟨w 0, hwK 0, w 1, hwK 1, w 2, hwK 2, ?_⟩
    rw [hw_form 0, hw_form 1, hw_form 2]
    exact sbtw_of_strictMono_line hv ht (by decide) (by decide)

/-- A complete planar configuration has a finite convex hull lattice if and only if it contains
neither $V_5$ nor $L_\infty$ (`infLinearConfig`) as a subconfiguration. -/
theorem finite_chLattice_complete_planar_iff {K : Set EuclideanPlane}
    (hK : IsCompleteConfig K) :
    (chLattice K : Set (ConvexLattice EuclideanPlane)).Finite ↔
      (¬ ∃ V : Set EuclideanPlane, IsV5Config V ∧ IsSubconfig V K) ∧
        ¬ IsSubconfig infLinearConfig K := by
  constructor
  · intro hfin
    refine ⟨?_, ?_⟩
    · rintro ⟨V, hV, hsub⟩
      obtain ⟨S, hSK, hSV⟩ := exists_subset_isV5Config_iff.mp ⟨V, hV, hsub⟩
      exact (Set.infinite_coe_iff.mp (infinite_chLattice_of_isV5Config hSV))
        (hfin.subset (chLattice_mono hSK))
    · intro hsub
      rw [isSubconfig_iff] at hsub
      obtain ⟨S, hSK, hS_eq⟩ := hsub
      obtain ⟨f⟩ := configEquiv_def.mp hS_eq
      have hS_inf : S.Infinite := by
        rw [← Set.infinite_coe_iff]
        let _ : Infinite infLinearConfig := infLinearConfig_infinite.to_subtype
        exact Infinite.of_injective f (EquivLike.injective f)
      have himg_inf : (singletonConvex '' S).Infinite :=
        hS_inf.image fun _ _ _ _ h ↦ singletonConvex_injective h
      exact himg_inf (hfin.subset (by
        rintro _ ⟨x, hxS, rfl⟩
        exact singleton_mem_chLattice (hSK hxS)))
  · rintro ⟨hnoV5, hnoInf⟩
    suffices hKfin : K.Finite from
      (chLattice_finite_iff_isFinitelyCompletable K).mpr
        (isFinitelyCompletable_of_finite_complete hKfin hK)
    by_contra hKinf
    have hKinf' : K.Infinite := hKinf
    obtain ⟨S_fin, hSK_sub, hScard5⟩ := hKinf'.exists_subset_card_eq 5
    have hS5 : (S_fin : Set EuclideanPlane).ncard = 5 := by
      rw [Set.ncard_coe_finset, hScard5]
    obtain ⟨a, haK, b, hbK, c, hcK, hs_abc⟩ :=
      exists_sbtw_of_complete_ncard_ge_five hK hSK_sub S_fin.finite_toSet hS5
    have hac : a ≠ c := hs_abc.left_ne_right
    let ℓ : Set EuclideanPlane := (affineSpan ℝ ({a, c} : Set EuclideanPlane) : Set EuclideanPlane)
    have hKℓ_fin : (K ∩ ℓ).Finite := by
      by_contra hinf_ℓ
      exact hnoInf (isSubconfig_infLinearConfig_of_infinite_collinear inter_subset_left hinf_ℓ
        ((collinear_affineSpan_pair a c).subset inter_subset_right))
    have hdiff_inf : (K \ ℓ).Infinite :=
      fun hf ↦ hKinf' (by simpa [sdiff_union_inter] using hf.union hKℓ_fin)
    obtain ⟨d₀, hd₀K, hd₀_not⟩ := hdiff_inf.nonempty
    have hcov : K \ ℓ ⊆ (K ∩ openHalfPlane a c d₀) ∪ (K ∩ oppOpenHalfPlane a c d₀) := by
      intro x ⟨hxK, hx_not⟩
      have hp0 : perpLin (c - a) (d₀ - a) ≠ 0 :=
        mt (mem_affineSpan_pair_iff_perpLin hac).mpr hd₀_not
      have hpx : perpLin (c - a) (x - a) ≠ 0 :=
        mt (mem_affineSpan_pair_iff_perpLin hac).mpr hx_not
      rcases lt_or_gt_of_ne (mul_ne_zero hp0 hpx) with hneg | hpos
      · exact Or.inr ⟨hxK, (mem_oppOpenHalfPlane_iff_perpLin hac).mpr hneg⟩
      · exact Or.inl ⟨hxK, (mem_openHalfPlane_iff_perpLin hac).mpr hpos⟩
    have hunion_inf : ((K ∩ openHalfPlane a c d₀) ∪ (K ∩ oppOpenHalfPlane a c d₀)).Infinite :=
      Set.Infinite.mono hcov hdiff_inf
    have hex_half : ∃ d ∈ K, d ∉ ℓ ∧ (K ∩ openHalfPlane a c d).Infinite := by
      by_cases h1 : (K ∩ openHalfPlane a c d₀).Infinite
      · exact ⟨d₀, hd₀K, hd₀_not, h1⟩
      · have h2 : (K ∩ oppOpenHalfPlane a c d₀).Infinite :=
          fun hf ↦ hunion_inf (Set.Finite.union (Set.not_infinite.mp h1) hf)
        obtain ⟨d₁, hd₁K, hd₁_opp⟩ := h2.nonempty
        have hd₁_neg : perpLin (c - a) (d₀ - a) * perpLin (c - a) (d₁ - a) < 0 :=
          (mem_oppOpenHalfPlane_iff_perpLin hac).mp hd₁_opp
        have hd₁_not : d₁ ∉ ℓ := fun hm ↦ by
          rw [(mem_affineSpan_pair_iff_perpLin hac).mp hm, mul_zero] at hd₁_neg
          exact lt_irrefl 0 hd₁_neg
        have hsub_opp : K ∩ oppOpenHalfPlane a c d₀ ⊆ K ∩ openHalfPlane a c d₁ := by
          intro x hx
          refine ⟨hx.1, (mem_openHalfPlane_iff_perpLin hac).mpr ?_⟩
          have hx_neg : perpLin (c - a) (d₀ - a) * perpLin (c - a) (x - a) < 0 :=
            (mem_oppOpenHalfPlane_iff_perpLin hac).mp hx.2
          rcases mul_neg_iff.mp hd₁_neg with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases mul_neg_iff.mp hx_neg with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
        exact ⟨d₁, hd₁K, hd₁_not, Set.Infinite.mono hsub_opp h2⟩
    obtain ⟨d, hdK, hd_not, hH_inf⟩ := hex_half
    have hb_ℓ : b ∈ ℓ := hs_abc.wbtw.collinear.mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hac
    have hdb : d ≠ b := fun h ↦ hd_not (h ▸ hb_ℓ)
    let ℓ' : Set EuclideanPlane := (affineSpan ℝ ({d, b} : Set EuclideanPlane) : Set EuclideanPlane)
    have hKℓ'_fin : (K ∩ ℓ').Finite := by
      by_contra hinf_ℓ'
      exact hnoInf (isSubconfig_infLinearConfig_of_infinite_collinear inter_subset_left hinf_ℓ'
        ((collinear_affineSpan_pair d b).subset inter_subset_right))
    have hH'_inf : ((K ∩ openHalfPlane a c d) \ ℓ').Infinite := fun hf ↦ hH_inf <| by
      have hfin_inter : ((K ∩ openHalfPlane a c d) ∩ ℓ').Finite :=
        hKℓ'_fin.subset fun x hx ↦ ⟨hx.1.1, hx.2⟩
      simpa [sdiff_union_inter] using hf.union hfin_inter
    obtain ⟨e, ⟨⟨heK, he_hp⟩, he_not_ℓ'⟩⟩ := hH'_inf.nonempty
    have hB : IsBPosition K := isBPosition_iff_verbatim.mpr
      ⟨a, haK, b, hbK, c, hcK, d, hdK, e, heK, hs_abc, he_hp, fun hcol_deb ↦
        he_not_ℓ' (hcol_deb.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hdb)⟩
    obtain ⟨V, hVK, hV5⟩ := exists_v5_subset_configCompletion_of_isBPosition hB
    rw [isCompleteConfig_iff.mp hK] at hVK
    exact hnoV5 (exists_subset_isV5Config_iff.mpr ⟨V, hVK, hV5⟩)

end ForbiddenSubconfigurations

end Papers.arxiv_2407_17210
