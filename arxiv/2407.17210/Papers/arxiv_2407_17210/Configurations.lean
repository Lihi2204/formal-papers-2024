module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.Defs
public import PaperLib.Geometry.Convex.Zonotope

import PaperLib.Analysis.PolyhedralBanach.Polytope

/-!
# Configurations, Morphisms, Invariants, and Closed Subconfigurations

Formalization of Section 1 (polytope and $\Theta$-region properties) and Section 2 (configuration
morphisms, equivalence, invariants $\mathrm{Rext}(X)$ and $\#_Z(X)$, and closed
subconfigurations) from Carles Cardó, *Convex hull lattices point generated* (`arXiv:2407.17210v1`).

## Main declarations

* Section 1: `mem_chLattice_isPolytope`, `mem_chLattice_isBounded`,
  `thetaRegion_segment_inter_nonempty`, `thetaRegion_singletonConvex_inf_ne_bot`.
* Section 2 (morphisms and invariants): `ConfigHom.id`, `ConfigHom.comp`,
  `ConfigHom.image_rch`, `ConfigHom.image_rch_subset`, `ConfigIso.image_rch`,
  `ConfigEquiv.encard_eq`, `ConfigEquiv.ncard_eq`, `ConfigHom.wbtw_of_wbtw`, `ConfigIso.wbtw_iff`,
  `ConfigIso.sbtw_iff`, `ConfigIso.collinear_iff`, `ConfigIso.inGeneralPosition_iff`,
  `ConfigIso.image_relExtremePoints`, `ConfigEquiv.relExtremePoints`,
  `ConfigEquiv.subconfigCount_eq`, `ConfigIso.remove_point`, `ConfigEquiv.remove_point`,
  `IsClosedSubconfig.isSubconfig`, `isClosedSubconfig_iff_exists_relConvex`, `stdD11`, `stdI11`,
  `isDiamondConfig_stdD11`, `isSubdiamondConfig_stdI11`, `inConvexPosition_stdI11`,
  `subconfig_not_closedSubconfig_example`.
-/

public section

namespace Papers.arxiv_2407_17210

open Set

/-! ### Section 1: Bounded polytopes in `chLattice` and `thetaRegion` intersection -/

section Section1

private lemma isPolytope_sup_convexLattice {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : ConvexLattice E} (hA : Convex.IsPolytope (A : Set E))
    (hB : Convex.IsPolytope (B : Set E)) :
    Convex.IsPolytope ((A ⊔ B : ConvexLattice E) : Set E) := by
  classical
  rw [Convex.isPolytope_iff] at hA hB ⊢
  obtain ⟨S, hS⟩ := hA
  obtain ⟨T, hT⟩ := hB
  refine ⟨S ∪ T, ?_⟩
  rw [coe_sup_convex, ← hS, ← hT, convexHull_convexHull_union_left,
    convexHull_convexHull_union_right, Finset.coe_union]

private lemma isPolytope_inf_convexLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : ConvexLattice E} (hA : Convex.IsPolytope (A : Set E))
    (hB : Convex.IsPolytope (B : Set E)) :
    Convex.IsPolytope ((A ⊓ B : ConvexLattice E) : Set E) := by
  rw [coe_inf_convex]
  rcases ((A : Set E) ∩ (B : Set E)).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    exact Convex.isPolytope_empty
  · have hAne : (A : Set E).Nonempty := ⟨hne.some, hne.some_mem.1⟩
    have hBne : (B : Set E).Nonempty := ⟨hne.some, hne.some_mem.2⟩
    have hAc : Convex.IsCompactPolyhedron (A : Set E) :=
      Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hAne, hA⟩
    have hBc : Convex.IsCompactPolyhedron (B : Set E) :=
      Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hBne, hB⟩
    have hinter : Convex.IsCompactPolyhedron ((A : Set E) ∩ (B : Set E)) :=
      ⟨hne, hA.isCompact.inter hB.isCompact, hAc.isConvexPolyhedron.inter hBc.isConvexPolyhedron⟩
    exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hinter).2

/-- Every element of `chLattice X` in a finite-dimensional real normed space (in particular, in
$\mathbb{R}^d$) is a convex polytope. -/
theorem mem_chLattice_isPolytope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {A : ConvexLattice E} (hA : A ∈ chLattice X) :
    Convex.IsPolytope (A : Set E) := by
  refine chLattice_induction (P := fun B ↦ Convex.IsPolytope (B : Set E)) ?_ ?_ ?_ ?_ hA
  · rw [coe_bot_convex]
    exact Convex.isPolytope_empty
  · intro x _
    rw [coe_singletonConvex]
    exact Convex.isPolytope_singleton x
  · intro B₁ B₂ _ _ ih₁ ih₂
    exact isPolytope_sup_convexLattice ih₁ ih₂
  · intro B₁ B₂ _ _ ih₁ ih₂
    exact isPolytope_inf_convexLattice ih₁ ih₂

/-- Every element of `chLattice X` in a finite-dimensional real normed space (in particular, in
$\mathbb{R}^d$) is bounded. -/
theorem mem_chLattice_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {A : ConvexLattice E} (hA : A ∈ chLattice X) :
    Bornology.IsBounded (A : Set E) :=
  (mem_chLattice_isPolytope hA).isBounded

private lemma mem_affineSpan_triple_of_sSameSide {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c d : E} (h : (affineSpan ℝ ({a, b} : Set E)).SSameSide c d) :
    d ∈ affineSpan ℝ ({a, b, c} : Set E) := by
  have ha_ab : a ∈ affineSpan ℝ ({a, b} : Set E) := subset_affineSpan ℝ _ (by simp)
  rw [AffineSubspace.sSameSide_iff_exists_left ha_ab] at h
  rcases h with ⟨hc, hd, p₂, hp₂, hca0 | hdp0 | ⟨r₁, r₂, _, hr₂, hr⟩⟩
  · exact absurd (vsub_eq_zero_iff_eq.mp hca0) fun hca ↦ hc (hca ▸ ha_ab)
  · exact absurd (vsub_eq_zero_iff_eq.mp hdp0) fun hdp ↦ hd (hdp ▸ hp₂)
  · have h1 : (r₁ / r₂) • (c -ᵥ a) = d -ᵥ p₂ := by
      rw [div_eq_mul_inv, mul_comm, mul_smul, hr, inv_smul_smul₀ hr₂.ne']
    have hdeq : d = (r₁ / r₂) • (c -ᵥ a) +ᵥ p₂ := by rw [h1, vsub_vadd]
    have hle : affineSpan ℝ ({a, b} : Set E) ≤ affineSpan ℝ ({a, b, c} : Set E) :=
      affineSpan_mono ℝ (by rintro x (rfl | rfl) <;> simp)
    rw [hdeq]
    exact (affineSpan ℝ ({a, b, c} : Set E)).smul_vsub_vadd_mem (r₁ / r₂)
      (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)) (hle hp₂)

/-- If `a, b, c` are not collinear and `d ∈ thetaRegion a b c`, then the segments `ad` and `bc`
intersect. -/
theorem thetaRegion_segment_inter_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c d : E} (hnc : ¬ Collinear ℝ ({a, b, c} : Set E)) (hd : d ∈ thetaRegion a b c) :
    (segment ℝ a d ∩ segment ℝ b c).Nonempty := by
  rw [mem_thetaRegion_iff, mem_openHalfPlane_iff, mem_openHalfPlane_iff,
    mem_oppOpenHalfPlane_iff] at hd
  rcases hd with ⟨hab_c, hac_b, hbc_a⟩
  let T : Affine.Triangle ℝ E := ⟨![a, b, c], affineIndependent_iff_not_collinear_set.mpr hnc⟩
  have hrange : Set.range T.points = ({a, b, c} : Set E) := by
    ext x
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all [T], ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hd_span : d ∈ affineSpan ℝ (Set.range T.points) := by
    rw [hrange]
    exact mem_affineSpan_triple_of_sSameSide hab_c
  obtain ⟨w, hw, hwd⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hd_span
  have hface0 : Set.range (T.faceOpposite 0).points = ({b, c} : Set E) := by
    rw [T.range_faceOpposite_points]
    ext x; simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
    refine ⟨fun ⟨i, _, hix⟩ ↦ by fin_cases i <;> simp_all [T], ?_⟩
    rintro (rfl | rfl)
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  have hface1 : Set.range (T.faceOpposite 1).points = ({a, c} : Set E) := by
    rw [T.range_faceOpposite_points]
    ext x; simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
    refine ⟨fun ⟨i, _, hix⟩ ↦ by fin_cases i <;> simp_all [T], ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  have hface2 : Set.range (T.faceOpposite 2).points = ({a, b} : Set E) := by
    rw [T.range_faceOpposite_points]
    ext x; simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
    refine ⟨fun ⟨i, _, hix⟩ ↦ by fin_cases i <;> simp_all [T], ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  have hw0 : w 0 < 0 := by
    rw [← T.sOppSide_affineSpan_faceOpposite_point_left_iff hw (i := 0), hface0, ← hwd]
    exact hbc_a
  have hw1 : 0 < w 1 := by
    rw [← T.sSameSide_affineSpan_faceOpposite_point_left_iff hw (i := 1), hface1, ← hwd]
    exact hac_b
  have hw2 : 0 < w 2 := by
    rw [← T.sSameSide_affineSpan_faceOpposite_point_left_iff hw (i := 2), hface2, ← hwd]
    exact hab_c
  have hwsum : w 0 + w 1 + w 2 = 1 := by
    have h := hw; rw [Fin.sum_univ_three] at h; linarith
  have hcomb : d = w 0 • a + w 1 • b + w 2 • c := by
    rw [hwd, Finset.univ.affineCombination_eq_linear_combination T.points w hw, Fin.sum_univ_three]
    simp [T, add_assoc]
  have hs_pos : 0 < 1 - w 0 := by linarith
  have hbc_pos : 0 < w 1 + w 2 := by linarith
  let p : E := (-w 0 / (1 - w 0)) • a + (1 / (1 - w 0)) • d
  refine ⟨p, ⟨-w 0 / (1 - w 0), 1 / (1 - w 0), div_nonneg (by linarith) hs_pos.le,
    div_nonneg zero_le_one hs_pos.le, ?_, rfl⟩,
    ⟨w 1 / (w 1 + w 2), w 2 / (w 1 + w 2), div_nonneg hw1.le hbc_pos.le,
    div_nonneg hw2.le hbc_pos.le, ?_, ?_⟩⟩
  · field_simp [hs_pos.ne']; ring
  · field_simp [hbc_pos.ne']
  · have hden : 1 - w 0 = w 1 + w 2 := by linarith
    have ha0 : -w 0 / (1 - w 0) + 1 / (1 - w 0) * w 0 = 0 := by
      field_simp [hs_pos.ne']; ring
    have hb1 : w 1 / (1 - w 0) = 1 / (1 - w 0) * w 1 := by ring
    have hc2 : w 2 / (1 - w 0) = 1 / (1 - w 0) * w 2 := by ring
    rw [← hden, hb1, hc2]
    dsimp only [p]
    rw [hcomb, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    calc (1 / (1 - w 0) * w 1) • b + (1 / (1 - w 0) * w 2) • c
        = (-w 0 / (1 - w 0) + 1 / (1 - w 0) * w 0) • a +
            (1 / (1 - w 0) * w 1) • b + (1 / (1 - w 0) * w 2) • c := by
          rw [ha0, zero_smul, zero_add]
      _ = (-w 0 / (1 - w 0)) • a +
            ((1 / (1 - w 0) * w 0) • a + (1 / (1 - w 0) * w 1) • b +
            (1 / (1 - w 0) * w 2) • c) := by
          rw [add_smul]; abel

/-- Lattice-theoretic counterpart of `thetaRegion_segment_inter_nonempty`: in `ConvexLattice E`,
the meet `(a ⊔ d) ⊓ (b ⊔ c)` is nontrivial (`≠ ⊥`) when `d ∈ thetaRegion a b c`. -/
theorem thetaRegion_singletonConvex_inf_ne_bot {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c d : E} (hnc : ¬ Collinear ℝ ({a, b, c} : Set E)) (hd : d ∈ thetaRegion a b c) :
    (singletonConvex a ⊔ singletonConvex d) ⊓ (singletonConvex b ⊔ singletonConvex c) ≠
      (⊥ : ConvexLattice E) := by
  obtain ⟨p, hp⟩ := thetaRegion_segment_inter_nonempty hnc hd
  intro hbot
  have hmem : p ∈ (((singletonConvex a ⊔ singletonConvex d) ⊓
      (singletonConvex b ⊔ singletonConvex c) : ConvexLattice E) : Set E) := by
    rw [coe_inf_convex, coe_sup_convex, coe_sup_convex]
    simp only [coe_singletonConvex, singleton_union, convexHull_pair, mem_inter_iff]
    exact hp
  rw [hbot, coe_bot_convex] at hmem
  exact hmem

end Section1

/-! ### Section 2: Morphisms, equivalence, and invariants -/

section MorphismAPI

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- Identity morphism on a configuration `X`. -/
def ConfigHom.id (X : Set E) : ConfigHom X X where
  toFun := _root_.id
  map_rchOperator' A := by simp

@[simp]
lemma ConfigHom.id_apply (X : Set E) (x : X) : ConfigHom.id X x = x := by
  change (ConfigHom.id X).toFun x = x
  rw [ConfigHom.id]; rfl

/-- Composition of configuration morphisms. -/
def ConfigHom.comp {X : Set E} {Y : Set F} {Z : Set G}
    (g : ConfigHom Y Z) (f : ConfigHom X Y) : ConfigHom X Z where
  toFun := g ∘ f
  map_rchOperator' A := by
    rw [image_comp, f.map_rchOperator, g.map_rchOperator, image_comp]

@[simp]
lemma ConfigHom.comp_apply {X : Set E} {Y : Set F} {Z : Set G}
    (g : ConfigHom Y Z) (f : ConfigHom X Y) (x : X) :
    (g.comp f) x = g (f x) := by
  change (g.comp f).toFun x = g (f x)
  rw [ConfigHom.comp]; rfl

/-- Forgetful map from `ConfigHom` to `WeakConfigHom`. -/
def ConfigHom.toWeakConfigHom {X : Set E} {Y : Set F} (f : ConfigHom X Y) :
    WeakConfigHom X Y where
  toFun := f
  image_rchOperator_subset' A := (f.map_rchOperator A).subset

@[simp]
lemma ConfigHom.toWeakConfigHom_apply {X : Set E} {Y : Set F}
    (f : ConfigHom X Y) (x : X) : f.toWeakConfigHom x = f x := by
  change f.toWeakConfigHom.toFun x = f x
  rw [ConfigHom.toWeakConfigHom]

omit [AddCommGroup E] [Module ℝ E] in
private lemma image_val_preimage {X S : Set E} (hS : S ⊆ X) :
    Subtype.val '' (Subtype.val ⁻¹' S : Set X) = S := by
  ext z; exact ⟨fun ⟨_, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, hS hz⟩, hz, rfl⟩⟩

omit [AddCommGroup E] [Module ℝ E] in
private lemma image_val_compl_singleton {X : Set E} (x : X) :
    Subtype.val '' ({x}ᶜ : Set X) = X \ {x.1} := by
  ext u
  simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_sdiff]
  exact ⟨fun ⟨v, hv, hvu⟩ ↦ ⟨hvu ▸ v.2, fun h ↦ hv (Subtype.ext (hvu.trans h))⟩,
    fun ⟨hu, hux⟩ ↦ ⟨⟨u, hu⟩, fun h ↦ hux (congrArg Subtype.val h), rfl⟩⟩

private lemma image_compl_singleton_iso {X : Set E} {Y : Set F} (f : ConfigIso X Y) (x : X) :
    f '' ({x}ᶜ : Set X) = {f x}ᶜ := by
  ext y
  simp only [mem_image, mem_compl_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hx', hxy⟩ h ↦ hx' (EquivLike.injective f (hxy.trans h)), fun hy ↦ ?_⟩
  obtain ⟨x', hx'⟩ := EquivLike.surjective f y
  exact ⟨x', fun h ↦ hy (hx' ▸ congrArg f h), hx'⟩

private lemma preimage_val_rch {X S : Set E} (hS : S ⊆ X) :
    (Subtype.val ⁻¹' rch X S : Set X) = rchOperator X (Subtype.val ⁻¹' S) := by
  ext x
  simp only [mem_preimage, mem_rch_iff, mem_rchOperator_iff, image_val_preimage hS]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.2⟩⟩

lemma ConfigHom.image_rch {X : Set E} {Y : Set F} (f : ConfigHom X Y)
    {S : Set E} (hS : S ⊆ X) :
    Subtype.val '' (f '' (Subtype.val ⁻¹' rch X S)) =
      rch Y (Subtype.val '' (f '' (Subtype.val ⁻¹' S))) := by
  rw [preimage_val_rch hS, f.map_rchOperator, image_val_rchOperator]

lemma ConfigHom.image_rch_subset {X : Set E} {Y : Set F} (f : ConfigHom X Y)
    {S : Set E} (hS : S ⊆ X) :
    Subtype.val '' (f '' (Subtype.val ⁻¹' rch X S)) ⊆
      rch Y (Subtype.val '' (f '' (Subtype.val ⁻¹' S))) :=
  (f.image_rch hS).subset

lemma ConfigIso.image_rch {X : Set E} {Y : Set F} (f : ConfigIso X Y)
    {S : Set E} (hS : S ⊆ X) :
    Subtype.val '' (f '' (Subtype.val ⁻¹' rch X S)) =
      rch Y (Subtype.val '' (f '' (Subtype.val ⁻¹' S))) := by
  rw [preimage_val_rch hS, f.map_rchOperator, image_val_rchOperator]

lemma ConfigEquiv.encard_eq {X : Set E} {Y : Set F} (h : ConfigEquiv X Y) :
    X.encard = Y.encard := by
  rw [configEquiv_def] at h
  obtain ⟨f⟩ := h
  rw [Set.encard, Set.encard, ENat.card_congr (EquivLike.toEquiv f)]

lemma ConfigEquiv.ncard_eq {X : Set E} {Y : Set F} (h : ConfigEquiv X Y) :
    X.ncard = Y.ncard := by
  rw [Set.ncard_def, Set.ncard_def, h.encard_eq]

lemma ConfigHom.wbtw_of_wbtw {X : Set E} {Y : Set F} (f : ConfigHom X Y) {a b c : X}
    (h : Wbtw ℝ (a : E) (b : E) (c : E)) :
    Wbtw ℝ ((f a : Y) : F) ((f b : Y) : F) ((f c : Y) : F) := by
  have hb : b ∈ rchOperator X ({a, c} : Set X) := by
    rw [mem_rchOperator_iff, image_pair, convexHull_pair]; exact h.mem_segment
  have hfb : f b ∈ rchOperator Y (f '' ({a, c} : Set X)) := by
    rw [← f.map_rchOperator]; exact ⟨b, hb, rfl⟩
  rw [mem_rchOperator_iff, image_pair, image_pair, convexHull_pair] at hfb
  exact mem_segment_iff_wbtw.mp hfb

lemma ConfigIso.wbtw_iff {X : Set E} {Y : Set F} (f : ConfigIso X Y) {a b c : X} :
    Wbtw ℝ ((f a : Y) : F) ((f b : Y) : F) ((f c : Y) : F) ↔
      Wbtw ℝ (a : E) (b : E) (c : E) := by
  constructor
  · intro h
    have hfb : f b ∈ f '' rchOperator X ({a, c} : Set X) := by
      rw [f.map_rchOperator, mem_rchOperator_iff, image_pair, image_pair, convexHull_pair]
      exact h.mem_segment
    obtain ⟨b', hb', hbb'⟩ := hfb
    rw [EquivLike.injective f hbb', mem_rchOperator_iff, image_pair, convexHull_pair] at hb'
    exact mem_segment_iff_wbtw.mp hb'
  · intro h
    have hb : b ∈ rchOperator X ({a, c} : Set X) := by
      rw [mem_rchOperator_iff, image_pair, convexHull_pair]; exact h.mem_segment
    have hfb : f b ∈ rchOperator Y (f '' ({a, c} : Set X)) := by
      rw [← f.map_rchOperator]; exact ⟨b, hb, rfl⟩
    rw [mem_rchOperator_iff, image_pair, image_pair, convexHull_pair] at hfb
    exact mem_segment_iff_wbtw.mp hfb

lemma ConfigIso.sbtw_iff {X : Set E} {Y : Set F} (f : ConfigIso X Y) {a b c : X} :
    Sbtw ℝ ((f a : Y) : F) ((f b : Y) : F) ((f c : Y) : F) ↔
      Sbtw ℝ (a : E) (b : E) (c : E) := by
  simp only [Sbtw, f.wbtw_iff, Subtype.coe_injective.ne_iff, (EquivLike.injective f).ne_iff]

private lemma collinear_iff_forall_wbtw {S : Set E} :
    Collinear ℝ S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      Wbtw ℝ a b c ∨ Wbtw ℝ b c a ∨ Wbtw ℝ c a b := by
  constructor
  · intro h a ha b hb c hc
    exact (h.subset (by
      rintro z (rfl | rfl | rfl) <;> assumption)).wbtw_or_wbtw_or_wbtw
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact collinear_empty ℝ E
    rcases eq_or_ne S {a} with rfl | hne
    · exact collinear_singleton ℝ a
    have hex : ∃ b ∈ S, b ≠ a := by
      by_contra hall; push Not at hall
      exact hne ((singleton_subset_iff.mpr ha).antisymm' fun z hz ↦ hall z hz)
    obtain ⟨b, hb, hba⟩ := hex
    have hsub : S ⊆ (affineSpan ℝ ({a, b} : Set E) : Set E) := by
      intro c hc
      have hcol : Collinear ℝ ({a, b, c} : Set E) := by
        rcases h a ha b hb c hc with h1 | h2 | h3
        · exact h1.collinear
        · exact h2.collinear.subset (by rintro z (rfl | rfl | rfl) <;> simp)
        · exact h3.collinear.subset (by rintro z (rfl | rfl | rfl) <;> simp)
      exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hba.symm
    have hle : vectorSpan ℝ S ≤ vectorSpan ℝ ({a, b} : Set E) := by
      rw [← direction_affineSpan, ← direction_affineSpan]
      exact AffineSubspace.direction_le (affineSpan_le.mpr hsub)
    rw [collinear_iff_rank_le_one]
    exact (Submodule.rank_mono hle).trans (collinear_pair ℝ a b)

lemma ConfigIso.collinear_iff {X : Set E} {Y : Set F} (f : ConfigIso X Y) (A : Set X) :
    Collinear ℝ (Subtype.val '' (f '' A)) ↔ Collinear ℝ (Subtype.val '' A) := by
  rw [collinear_iff_forall_wbtw, collinear_iff_forall_wbtw]
  simp only [mem_image, forall_exists_index, and_imp]
  constructor
  · rintro h _ a ha rfl _ b hb rfl _ c hc rfl
    simpa only [f.wbtw_iff] using h _ _ a ha rfl rfl _ _ b hb rfl rfl _ _ c hc rfl rfl
  · rintro h _ _ a ha rfl rfl _ _ b hb rfl rfl _ _ c hc rfl rfl
    simpa only [f.wbtw_iff] using h _ a ha rfl _ b hb rfl _ c hc rfl

lemma ConfigIso.collinear_iff_univ {X : Set E} {Y : Set F} (f : ConfigIso X Y) :
    Collinear ℝ Y ↔ Collinear ℝ X := by
  have h := f.collinear_iff univ
  have himgY : Subtype.val '' (f '' (univ : Set X)) = Y := by
    ext y
    refine ⟨fun ⟨w, _, hw⟩ ↦ hw ▸ w.2, fun hy ↦ ?_⟩
    obtain ⟨x, hx⟩ := EquivLike.surjective f ⟨y, hy⟩
    exact ⟨f x, ⟨x, mem_univ x, rfl⟩, Subtype.ext_iff.mp hx⟩
  have himgX : Subtype.val '' (univ : Set X) = X := by
    ext x; exact ⟨fun ⟨w, _, hw⟩ ↦ hw ▸ w.2, fun hx ↦ ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩
  rwa [himgY, himgX] at h

lemma ConfigIso.inGeneralPosition_iff {X : Set E} {Y : Set F} (f : ConfigIso X Y) :
    InGeneralPosition Y ↔ InGeneralPosition X := by
  rw [inGeneralPosition_def, inGeneralPosition_def]
  constructor
  · intro h S hSX hcard hcol
    let A : Set X := Subtype.val ⁻¹' S
    have hA : Subtype.val '' A = S := image_val_preimage hSX
    have hcard' : (Subtype.val '' (f '' A)).encard = 3 := by
      rw [Subtype.val_injective.injOn.encard_image, (EquivLike.injective f).injOn.encard_image,
        ← Subtype.val_injective.injOn.encard_image (s := A), hA, hcard]
    exact h _ (Subtype.coe_image_subset Y _) hcard' ((f.collinear_iff A).mpr (hA ▸ hcol))
  · intro h T hTY hcard hcol
    let B : Set Y := Subtype.val ⁻¹' T
    let A : Set X := EquivLike.inv f '' B
    have hfA : f '' A = B := by
      ext y; simp only [A, mem_image]
      exact ⟨fun ⟨_, ⟨y', hy', h1⟩, h2⟩ ↦ by rwa [← h2, ← h1, EquivLike.apply_inv_apply],
        fun hy ↦ ⟨EquivLike.inv f y, ⟨y, hy, rfl⟩, EquivLike.apply_inv_apply f y⟩⟩
    have hB : Subtype.val '' B = T := image_val_preimage hTY
    have hcard' : (Subtype.val '' A).encard = 3 := by
      rw [Subtype.val_injective.injOn.encard_image, ← (EquivLike.injective f).injOn.encard_image,
        hfA, ← Subtype.val_injective.injOn.encard_image (s := B), hB, hcard]
    exact h _ (Subtype.coe_image_subset X _) hcard' ((f.collinear_iff A).mp (by rwa [hfA, hB]))

private lemma isRelConvex_image_val_iff {X : Set E} (A : Set X) :
    IsRelConvex X (Subtype.val '' A) ↔ rchOperator X A = A := by
  rw [isRelConvex_iff, ← image_val_rchOperator]
  exact Subtype.val_injective.image_injective.eq_iff

lemma ConfigHom.isRelConvex_image {X : Set E} {Y : Set F} (f : ConfigHom X Y) {A : Set X}
    (hA : IsRelConvex X (Subtype.val '' A)) : IsRelConvex Y (Subtype.val '' (f '' A)) := by
  rw [isRelConvex_image_val_iff] at hA ⊢
  rw [← f.map_rchOperator, hA]

lemma ConfigHom.isRelConvex_preimage {X : Set E} {Y : Set F} (f : ConfigHom X Y) {B : Set Y}
    (hB : IsRelConvex Y (Subtype.val '' B)) : IsRelConvex X (Subtype.val '' (f ⁻¹' B)) := by
  rw [isRelConvex_image_val_iff] at hB ⊢
  apply Subset.antisymm _ ((rchOperator X).le_closure _)
  intro x hx
  have hfx : f x ∈ rchOperator Y (f '' (f ⁻¹' B)) := by rw [← f.map_rchOperator]; exact ⟨x, hx, rfl⟩
  have hle : rchOperator Y (f '' (f ⁻¹' B)) ⊆ rchOperator Y B :=
    (rchOperator Y).monotone (image_preimage_subset f B)
  rw [hB] at hle
  exact hle hfx

lemma ConfigIso.isRelConvex_image_iff {X : Set E} {Y : Set F} (f : ConfigIso X Y) (A : Set X) :
    IsRelConvex Y (Subtype.val '' (f '' A)) ↔ IsRelConvex X (Subtype.val '' A) := by
  rw [isRelConvex_image_val_iff, isRelConvex_image_val_iff, ← f.map_rchOperator]
  exact (EquivLike.injective f).image_injective.eq_iff

private lemma inConvexPosition_iff_notMem_rchOperator {H : Type*} [AddCommGroup H] [Module ℝ H]
    (Z : Set H) : InConvexPosition Z ↔ ∀ z : Z, z ∉ rchOperator Z ({z}ᶜ) := by
  rw [inConvexPosition_iff]
  refine ⟨fun h z hz ↦ ?_, fun h w hw hmem ↦ h ⟨w, hw⟩ ?_⟩
  · rw [mem_rchOperator_iff, image_val_compl_singleton] at hz; exact h z.1 z.2 hz
  · rw [mem_rchOperator_iff, image_val_compl_singleton]; exact hmem

lemma ConfigIso.inConvexPosition_iff {X : Set E} {Y : Set F} (f : ConfigIso X Y) :
    InConvexPosition Y ↔ InConvexPosition X := by
  rw [inConvexPosition_iff_notMem_rchOperator, inConvexPosition_iff_notMem_rchOperator]
  constructor
  · intro h x hx
    have hfx : f x ∈ rchOperator Y (f '' ({x}ᶜ : Set X)) := by
      rw [← f.map_rchOperator]; exact ⟨x, hx, rfl⟩
    rw [image_compl_singleton_iso] at hfx
    exact h (f x) hfx
  · intro h y hy
    obtain ⟨x, rfl⟩ := EquivLike.surjective f y
    rw [← image_compl_singleton_iso f x, ← f.map_rchOperator] at hy
    obtain ⟨x', hx', heq⟩ := hy
    exact h x (EquivLike.injective f heq ▸ hx')

/-- Restrict a `ConfigIso X Y` to subsets `S ⊆ X` and `T ⊆ Y` that correspond under `f`. -/
def ConfigIso.restrict {X : Set E} {Y : Set F} (f : ConfigIso X Y) {S : Set E} {T : Set F}
    (hSX : S ⊆ X) (hTY : T ⊆ Y) (hbij : ∀ x : X, x.1 ∈ S ↔ (f x).1 ∈ T) :
    ConfigIso S T :=
  let toFun : S → T := fun s ↦ ⟨(f ⟨s.1, hSX s.2⟩).1, (hbij ⟨s.1, hSX s.2⟩).mp s.2⟩
  let invFun : T → S := fun t ↦
    ⟨(EquivLike.inv f ⟨t.1, hTY t.2⟩).1,
      (hbij _).mpr (by simp [EquivLike.apply_inv_apply, t.2])⟩
  let e : S ≃ T :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun s ↦ Subtype.ext <| by
        have h : (⟨(f ⟨s.1, hSX s.2⟩).1, hTY ((hbij ⟨s.1, hSX s.2⟩).mp s.2)⟩ : Y) =
            f ⟨s.1, hSX s.2⟩ := Subtype.ext rfl
        change (EquivLike.inv f ⟨(f ⟨s.1, hSX s.2⟩).1, _⟩).1 = s.1
        rw [h, EquivLike.inv_apply_apply]
      right_inv := fun t ↦ Subtype.ext <| by
        have htS : (EquivLike.inv f ⟨t.1, hTY t.2⟩).1 ∈ S :=
          (hbij _).mpr (by simp [EquivLike.apply_inv_apply, t.2])
        have h : (⟨(EquivLike.inv f ⟨t.1, hTY t.2⟩).1, hSX htS⟩ : X) =
            EquivLike.inv f ⟨t.1, hTY t.2⟩ := Subtype.ext rfl
        change (f ⟨(EquivLike.inv f ⟨t.1, hTY t.2⟩).1, hSX htS⟩).1 = t.1
        rw [h, EquivLike.apply_inv_apply] }
  { toEquiv := e
    map_rchOperator' := fun U ↦ by
      let U_X : Set X := {x : X | x.1 ∈ Subtype.val '' U}
      have hU_X : Subtype.val '' U_X = Subtype.val '' U := by
        ext z
        simp only [mem_image, mem_ofPred_eq, U_X]
        exact ⟨fun ⟨_, ⟨s, hs, hsx⟩, hxz⟩ ↦ ⟨s, hs, hsx.trans hxz⟩,
          fun ⟨s, hs, hsz⟩ ↦ ⟨⟨s.1, hSX s.2⟩, ⟨s, hs, rfl⟩, hsz⟩⟩
      have hU_Y : Subtype.val '' (f '' U_X) = Subtype.val '' (e '' U) := by
        ext z; simp only [mem_image, U_X]
        constructor
        · rintro ⟨_, ⟨x, ⟨s, hs, hsx⟩, rfl⟩, rfl⟩
          exact ⟨e s, ⟨s, hs, rfl⟩,
            congrArg (Subtype.val : Y → F) (congrArg f (Subtype.ext hsx))⟩
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          exact ⟨f ⟨s.1, hSX s.2⟩, ⟨⟨s.1, hSX s.2⟩, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        rw [mem_rchOperator_iff, ← hU_Y]
        have hsX : (⟨s.1, hSX s.2⟩ : X) ∈ rchOperator X U_X := by
          rw [mem_rchOperator_iff, hU_X]; exact mem_rchOperator_iff.mp hs
        have hfs : f ⟨s.1, hSX s.2⟩ ∈ rchOperator Y (f '' U_X) := by
          rw [← f.map_rchOperator]; exact ⟨_, hsX, rfl⟩
        exact mem_rchOperator_iff.mp hfs
      · intro ht
        have htY : (⟨t.1, hTY t.2⟩ : Y) ∈ rchOperator Y (f '' U_X) := by
          rw [mem_rchOperator_iff, hU_Y]; exact mem_rchOperator_iff.mp ht
        rw [← f.map_rchOperator] at htY
        obtain ⟨x, hx, hfx⟩ := htY
        have hval : (f x : F) = t.1 := Subtype.ext_iff.mp hfx
        have hxS : x.1 ∈ S := (hbij x).mpr (hval ▸ t.2)
        refine ⟨⟨x.1, hxS⟩, ?_, Subtype.ext ?_⟩
        · rw [mem_rchOperator_iff, ← hU_X]; exact mem_rchOperator_iff.mp hx
        · change (f ⟨x.1, hSX hxS⟩ : F) = t.1
          exact hval }

@[simp]
lemma ConfigIso.restrict_apply {X : Set E} {Y : Set F} (f : ConfigIso X Y) {S : Set E}
    {T : Set F} (hSX : S ⊆ X) (hTY : T ⊆ Y) (hbij : ∀ x : X, x.1 ∈ S ↔ (f x).1 ∈ T)
    (s : S) : (f.restrict hSX hTY hbij s).1 = (f ⟨s.1, hSX s.2⟩).1 := by
  delta ConfigIso.restrict
  rw [ConfigIso.mk_apply]
  rfl

private lemma ConfigIso.image_subset_equiv {X : Set E} {Y : Set F} (f : ConfigIso X Y)
    {S : Set E} (hSX : S ⊆ X) :
    ConfigEquiv S (Subtype.val '' (f '' (Subtype.val ⁻¹' S))) := by
  rw [configEquiv_def]
  refine ⟨f.restrict hSX (Subtype.coe_image_subset Y _) fun x ↦ ?_⟩
  simp only [mem_image, mem_preimage]
  exact ⟨fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, rfl⟩,
    fun ⟨_, ⟨x', hx', hy⟩, hval⟩ ↦ EquivLike.injective f (hy.trans (Subtype.ext hval)) ▸ hx'⟩

lemma ConfigIso.image_relExtremePoints {X : Set E} {Y : Set F} (f : ConfigIso X Y) :
    Subtype.val '' (f '' (Subtype.val ⁻¹' relExtremePoints X)) = relExtremePoints Y := by
  ext z
  simp only [mem_image, mem_preimage, mem_relExtremePoints_iff]
  constructor
  · rintro ⟨_, ⟨x, ⟨_, hrel⟩, rfl⟩, rfl⟩
    refine ⟨(f x).2, ?_⟩
    rw [← image_val_compl_singleton] at hrel
    have h1 := (f.isRelConvex_image_iff ({x}ᶜ : Set X)).mpr hrel
    rwa [image_compl_singleton_iso, image_val_compl_singleton] at h1
  · rintro ⟨hzY, hrel⟩
    obtain ⟨x, hx⟩ := EquivLike.surjective f ⟨z, hzY⟩
    have hzx : (f x).1 = z := Subtype.ext_iff.mp hx
    refine ⟨f x, ⟨x, ⟨x.2, ?_⟩, rfl⟩, hzx⟩
    rw [← hzx, ← image_val_compl_singleton, ← image_compl_singleton_iso f x] at hrel
    rwa [← image_val_compl_singleton, ← f.isRelConvex_image_iff]

/-- Equivalent configurations have equivalent sets of relative extreme points:
$X \equiv Y \implies \mathrm{Rext}(X) \equiv \mathrm{Rext}(Y)$. -/
theorem ConfigEquiv.relExtremePoints {X : Set E} {Y : Set F} (h : ConfigEquiv X Y) :
    ConfigEquiv (relExtremePoints X) (relExtremePoints Y) := by
  rw [configEquiv_def] at h ⊢
  obtain ⟨f⟩ := h
  refine ⟨f.restrict (fun _ hx ↦ (mem_relExtremePoints_iff.mp hx).1)
    (fun _ hy ↦ (mem_relExtremePoints_iff.mp hy).1) fun x ↦ ?_⟩
  have himg := f.image_relExtremePoints
  constructor
  · intro hx; rw [← himg]; exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  · intro hfx; rw [← himg] at hfx
    obtain ⟨_, ⟨x', hx', hy⟩, hval⟩ := hfx
    exact EquivLike.injective f (hy.trans (Subtype.ext hval)) ▸ hx'

/-- Equivalent configurations have the same count `#_Z` of subconfigurations equivalent to `Z`. -/
theorem ConfigEquiv.subconfigCount_eq {Z : Set E} {X : Set F} {Y : Set G}
    (h : ConfigEquiv X Y) : subconfigCount Z X = subconfigCount Z Y := by
  rw [subconfigCount_def, subconfigCount_def]
  rw [configEquiv_def] at h
  obtain ⟨f⟩ := h
  let φ : Set F → Set G := fun S ↦ Subtype.val '' (f '' (Subtype.val ⁻¹' S))
  refine Set.ncard_congr (fun S _ ↦ φ S) ?_ ?_ ?_
  · rintro S ⟨hSX, hSZ⟩
    exact ⟨Subtype.coe_image_subset Y _, (f.image_subset_equiv hSX).symm.trans hSZ⟩
  · rintro A B ⟨hAX, _⟩ ⟨hBX, _⟩ hAB
    have himg (S : Set F) (hSX : S ⊆ X) :
        Subtype.val '' (EquivLike.inv f '' (Subtype.val ⁻¹' φ S)) = S := by
      ext z; simp only [φ, mem_image, mem_preimage]
      constructor
      · rintro ⟨_, ⟨y, ⟨_, ⟨_, hx', hy'⟩, hval⟩, h1⟩, h2⟩
        rw [← h2, ← h1, ← Subtype.ext hval, ← hy', EquivLike.inv_apply_apply]; exact hx'
      · intro hz
        exact ⟨⟨z, hSX hz⟩, ⟨f ⟨z, hSX hz⟩, ⟨f ⟨z, hSX hz⟩, ⟨⟨z, hSX hz⟩, hz, rfl⟩, rfl⟩,
          EquivLike.inv_apply_apply f _⟩, rfl⟩
    rw [← himg A hAX, ← himg B hBX, hAB]
  · rintro T ⟨hTY, hTZ⟩
    let S : Set F := Subtype.val '' (EquivLike.inv f '' (Subtype.val ⁻¹' T))
    have hSX : S ⊆ X := Subtype.coe_image_subset X _
    have hφS : φ S = T := by
      ext w; simp only [φ, S, mem_image, mem_preimage]
      constructor
      · rintro ⟨_, ⟨x, ⟨_, ⟨_, hy', hx'⟩, hval⟩, h1⟩, h2⟩
        rw [← h2, ← h1, ← Subtype.ext hval, ← hx', EquivLike.apply_inv_apply]; exact hy'
      · intro hw
        exact ⟨⟨w, hTY hw⟩, ⟨EquivLike.inv f ⟨w, hTY hw⟩,
          ⟨EquivLike.inv f ⟨w, hTY hw⟩, ⟨⟨w, hTY hw⟩, hw, rfl⟩, rfl⟩,
          EquivLike.apply_inv_apply f _⟩, rfl⟩
    have hsub : ConfigEquiv S (φ S) := f.image_subset_equiv hSX
    rw [hφS] at hsub
    exact ⟨S, ⟨hSX, hsub.trans hTZ⟩, hφS⟩

/-- Equivalent target configurations have the same count `#_Z(X)`. -/
lemma subconfigCount_congr_left {Z₁ : Set E} {Z₂ : Set F} {X : Set G} (h : ConfigEquiv Z₁ Z₂) :
    subconfigCount Z₁ X = subconfigCount Z₂ X := by
  rw [subconfigCount_def, subconfigCount_def]
  congr 1; ext S
  exact and_congr_right fun _ ↦ ⟨fun hS ↦ hS.trans h, fun hS ↦ hS.trans h.symm⟩

/-- Point removal along a configuration isomorphism: $X \setminus \{x\} \cong Y \setminus \{f(x)\}$.
-/
def ConfigIso.remove_point {X : Set E} {Y : Set F} (f : ConfigIso X Y) (x : X) :
    ConfigIso (X \ {x.1}) (Y \ {(f x).1}) :=
  f.restrict sdiff_subset sdiff_subset fun z ↦ by
    simp only [mem_sdiff, mem_singleton_iff]
    exact and_congr (iff_of_true z.2 (f z).2) (not_congr
      ⟨fun hz ↦ by rw [Subtype.ext hz],
       fun hfz ↦ congrArg Subtype.val (EquivLike.injective f (Subtype.ext hfz))⟩)

/-- Point removal equivalence: if `f : ConfigIso X Y` and `x : X`, then
$X \setminus \{x\} \equiv Y \setminus \{f(x)\}$. -/
theorem ConfigEquiv.remove_point {X : Set E} {Y : Set F} (f : ConfigIso X Y) (x : X) :
    ConfigEquiv (X \ {x.1}) (Y \ {(f x).1}) := by
  rw [configEquiv_def]
  exact ⟨f.remove_point x⟩

end MorphismAPI

/-! ### Subconfigurations vs closed subconfigurations -/

section Subconfigurations

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

lemma IsSubconfig.refl (X : Set E) : IsSubconfig X X := by
  rw [isSubconfig_iff]
  exact ⟨X, Subset.rfl, ConfigEquiv.refl X⟩

lemma IsSubconfig.trans {X : Set E} {Y : Set F} {Z : Set G}
    (hXY : IsSubconfig X Y) (hYZ : IsSubconfig Y Z) : IsSubconfig X Z := by
  rw [isSubconfig_iff] at hXY hYZ ⊢
  obtain ⟨S, hSY, hXS⟩ := hXY
  obtain ⟨T, hTZ, hYT⟩ := hYZ
  rw [configEquiv_def] at hYT
  obtain ⟨f⟩ := hYT
  exact ⟨_, (Subtype.coe_image_subset T _).trans hTZ,
    hXS.trans (f.image_subset_equiv hSY)⟩

/-- `X` admits an injective `ConfigHom` into `Y` (`IsClosedSubconfig X Y`) iff `X ≡ S` for some
relatively convex subset `S ⊆ Y`. -/
theorem isClosedSubconfig_iff_exists_relConvex {X : Set E} {Y : Set F} :
    IsClosedSubconfig X Y ↔ ∃ S ⊆ Y, IsRelConvex Y S ∧ ConfigEquiv X S := by
  rw [isClosedSubconfig_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨Subtype.val '' range f, Subtype.coe_image_subset Y _, ?_, ?_⟩
    · rw [← image_univ]
      apply f.isRelConvex_image
      rw [isRelConvex_image_val_iff]
      exact (rchOperator X).closure_top
    · rw [configEquiv_def]
      let toFun : X → Subtype.val '' range f := fun x ↦ ⟨(f x).1, ⟨f x, mem_range_self x, rfl⟩⟩
      have hsurj : Function.Surjective toFun := by
        rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩⟩; exact ⟨x, rfl⟩
      have hinj : Function.Injective toFun := fun _ _ h ↦
        hf (Subtype.ext (congrArg (Subtype.val : Subtype.val '' range f → F) h))
      let e := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
      refine ⟨{ toEquiv := e, map_rchOperator' := fun A ↦ ?_ }⟩
      have himg_A : Subtype.val '' (e '' A) = Subtype.val '' (f '' A) := by
        ext z; simp only [mem_image]
        exact ⟨fun ⟨_, ⟨x, hx, h1⟩, h2⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, (congrArg Subtype.val h1).trans h2⟩,
          fun ⟨_, ⟨x, hx, h1⟩, h2⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, (congrArg Subtype.val h1).trans h2⟩⟩
      ext s
      constructor
      · rintro ⟨x, hx, hxs⟩
        have hfx : f x ∈ rchOperator Y (f '' A) := by rw [← f.map_rchOperator]; exact ⟨x, hx, rfl⟩
        rw [mem_rchOperator_iff, himg_A, ← congrArg Subtype.val hxs]
        exact mem_rchOperator_iff.mp hfx
      · intro hs
        rw [mem_rchOperator_iff, himg_A] at hs
        obtain ⟨x, rfl⟩ := hsurj s
        have hfx : f x ∈ rchOperator Y (f '' A) := by rw [mem_rchOperator_iff]; exact hs
        rw [← f.map_rchOperator] at hfx
        obtain ⟨x', hx', hfx'⟩ := hfx
        exact ⟨x', hx', Subtype.ext (congrArg (Subtype.val : Y → F) hfx')⟩
  · rintro ⟨S, hSY, hrel, hXS⟩
    rw [configEquiv_def] at hXS
    obtain ⟨g⟩ := hXS
    let fFun : X → Y := fun x ↦ ⟨(g x).1, hSY (g x).2⟩
    have hfFun_inj : Function.Injective fFun := fun _ _ h ↦
      EquivLike.injective g (Subtype.ext (congrArg (Subtype.val : Y → F) h))
    refine ⟨{ toFun := fFun, map_rchOperator' := fun A ↦ ?_ }, hfFun_inj⟩
    have himg_eq (B : Set X) : Subtype.val '' (fFun '' B) = Subtype.val '' (g '' B) := by
      ext z; simp only [mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, h1⟩, h2⟩ ↦ ⟨g x, ⟨x, hx, rfl⟩, (congrArg Subtype.val h1).trans h2⟩,
        fun ⟨_, ⟨x, hx, h1⟩, h2⟩ ↦ ⟨fFun x, ⟨x, hx, rfl⟩, (congrArg Subtype.val h1).trans h2⟩⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hgx : g x ∈ rchOperator S (g '' A) := by rw [← g.map_rchOperator]; exact ⟨x, hx, rfl⟩
      rw [mem_rchOperator_iff, himg_eq A]
      exact mem_rchOperator_iff.mp hgx
    · intro hy
      rw [mem_rchOperator_iff, himg_eq A] at hy
      have hyS : (y : F) ∈ S := by
        rw [isRelConvex_iff, rch_def] at hrel
        rw [← hrel]
        exact ⟨convexHull_mono (Subtype.coe_image_subset S _) hy, y.2⟩
      have hy_rch : (⟨y.1, hyS⟩ : S) ∈ rchOperator S (g '' A) := by
        rw [mem_rchOperator_iff]; exact hy
      rw [← g.map_rchOperator] at hy_rch
      obtain ⟨x, hx, hgx⟩ := hy_rch
      exact ⟨x, hx, Subtype.ext (congrArg (Subtype.val : S → F) hgx)⟩

/-- Every closed subconfiguration is a subconfiguration. -/
theorem IsClosedSubconfig.isSubconfig {X : Set E} {Y : Set F}
    (h : IsClosedSubconfig X Y) : IsSubconfig X Y := by
  rw [Papers.arxiv_2407_17210.isSubconfig_iff]
  obtain ⟨S, hSY, _, hXS⟩ := isClosedSubconfig_iff_exists_relConvex.mp h
  exact ⟨S, hSY, hXS⟩

private lemma not_collinear_of_det_ne_zero {a b c : EuclideanPlane}
    (h : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set EuclideanPlane) := by
  intro hcol
  rw [collinear_iff_of_mem (mem_insert _ _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv b (by simp)
  obtain ⟨r₂, hr₂⟩ := hv c (by simp)
  have h10 := congrArg (fun u : EuclideanPlane ↦ u 0) hr₁
  have h11 := congrArg (fun u : EuclideanPlane ↦ u 1) hr₁
  have h20 := congrArg (fun u : EuclideanPlane ↦ u 0) hr₂
  have h21 := congrArg (fun u : EuclideanPlane ↦ u 1) hr₂
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h10 h11 h20 h21
  apply h
  rw [h10, h11, h20, h21]
  ring

private lemma notMem_convexHull_of_linear_lt {H : Type*} [AddCommGroup H] [Module ℝ H]
    (ℓ : H →ₗ[ℝ] ℝ) {S : Set H} {p : H} {c : ℝ}
    (hS : ∀ q ∈ S, ℓ q ≤ c) (hp : c < ℓ p) : p ∉ convexHull ℝ S := by
  intro hmem
  have hle : ℓ p ≤ c :=
    convexHull_min (fun q hq ↦ hS q hq) ((convex_Iic c).linear_preimage ℓ) hmem
  exact hp.not_ge hle

/-- Explicit coordinates for the diamond configuration $D_{1,1}$ in `EuclideanPlane`. -/
def stdD11 : Set EuclideanPlane :=
  {planePt (-1) 0, planePt 0 0, planePt 1 0, planePt 0 1, planePt 0 (-1)}

lemma stdD11_def :
    stdD11 = {planePt (-1) 0, planePt 0 0, planePt 1 0, planePt 0 1, planePt 0 (-1)} := by
  rw [stdD11]

/-- Explicit coordinates for the subdiamond configuration $I_{1,1} = D_{1,1} \setminus \{0\}$
in `EuclideanPlane`. -/
def stdI11 : Set EuclideanPlane :=
  {planePt (-1) 0, planePt 1 0, planePt 0 1, planePt 0 (-1)}

lemma stdI11_def :
    stdI11 = {planePt (-1) 0, planePt 1 0, planePt 0 1, planePt 0 (-1)} := by
  rw [stdI11]

lemma stdI11_eq_stdD11_sdiff : stdI11 = stdD11 \ {planePt 0 0} := by
  rw [stdI11_def, stdD11_def]
  ext p
  simp only [mem_insert_iff, mem_singleton_iff, mem_sdiff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨by simp, by simp [planePt_ext_iff]⟩
    · refine ⟨by simp, by simp [planePt_ext_iff]⟩
    · refine ⟨by simp, by simp [planePt_ext_iff]⟩
    · refine ⟨by simp, by simp [planePt_ext_iff]⟩
  · rintro ⟨(rfl | rfl | rfl | rfl | rfl), hp⟩ <;> simp_all

lemma isDiamondConfigWithCenter_stdD11 :
    IsDiamondConfigWithCenter 1 1 stdD11 (planePt 0 0) := by
  rw [isDiamondConfigWithCenter_iff]
  refine ⟨by simp, ![planePt (-1) 0, planePt 0 0, planePt 1 0], planePt 0 1, planePt 0 (-1),
    ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [isStrictCollinearChain_iff]
    refine ⟨0, planePt 1 0, ![(-1 : ℝ), 0, 1], ?_, ?_, fun i ↦ ?_⟩
    · intro h0
      have h1 := congrArg (fun v : EuclideanPlane ↦ v 0) h0
      simp only [planePt_apply_zero, PiLp.zero_apply] at h1
      norm_num at h1
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · fin_cases i <;>
        · apply PiLp.ext; intro k; fin_cases k <;> simp
  · intro hcol
    exact not_collinear_of_det_ne_zero (a := planePt (-1) 0) (b := planePt 1 0)
      (c := planePt 0 1) (by simp)
      (hcol.subset (by
        rintro _ (rfl | rfl | rfl)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inr ⟨2, rfl⟩
        · exact Or.inl rfl))
  · intro hcol
    exact not_collinear_of_det_ne_zero (a := planePt (-1) 0) (b := planePt 1 0)
      (c := planePt 0 (-1)) (by simp)
      (hcol.subset (by
        rintro _ (rfl | rfl | rfl)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inr ⟨2, rfl⟩
        · exact Or.inl rfl))
  · ext p
    simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, _, rfl⟩, ⟨s, _, hs⟩⟩
      have h0 : (![planePt (-1) 0, planePt 0 0, planePt 1 0] : Fin 3 → EuclideanPlane)
          ⟨0, by omega⟩ = planePt (-1) 0 := rfl
      have h2 : (![planePt (-1) 0, planePt 0 0, planePt 1 0] : Fin 3 → EuclideanPlane)
          ⟨1 + 1, by omega⟩ = planePt 1 0 := rfl
      rw [h0, h2] at hs
      have hy := congrArg (fun u : EuclideanPlane ↦ u 1) hs
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_one] at hy
      have ht : t = 1 / 2 := by linarith
      apply PiLp.ext; intro k; fin_cases k <;> simp [ht]; norm_num
    · rintro rfl
      refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩,
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
      · apply PiLp.ext; intro k; fin_cases k <;> simp; norm_num
      · apply PiLp.ext; intro k; fin_cases k <;> simp; norm_num
  · rw [stdD11_def]
    ext p; simp only [mem_insert_iff, mem_singleton_iff, mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr ⟨0, rfl⟩)
      · exact Or.inr (Or.inr ⟨1, rfl⟩)
      · exact Or.inr (Or.inr ⟨2, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | ⟨i, rfl⟩)
      · simp
      · simp
      · fin_cases i <;> simp

lemma isDiamondConfig_stdD11 : IsDiamondConfig 1 1 stdD11 := by
  rw [isDiamondConfig_iff]
  exact ⟨planePt 0 0, isDiamondConfigWithCenter_stdD11⟩

lemma isSubdiamondConfig_stdI11 : IsSubdiamondConfig 1 1 stdI11 := by
  rw [isSubdiamondConfig_iff]
  exact ⟨stdD11, planePt 0 0, isDiamondConfigWithCenter_stdD11, stdI11_eq_stdD11_sdiff⟩

lemma inConvexPosition_stdI11 : InConvexPosition stdI11 := by
  rw [inConvexPosition_iff, stdI11_def]
  let xC : EuclideanPlane →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let yC : EuclideanPlane →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hx (a b : ℝ) : xC (planePt a b) = a := planePt_apply_zero a b
  have hy (a b : ℝ) : yC (planePt a b) = b := planePt_apply_one a b
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine notMem_convexHull_of_linear_lt (-xC) (c := 0) ?_ (by simp [hx])
    rintro q ⟨hq, hqp⟩
    rcases hq with rfl | rfl | rfl | rfl
    · exact absurd rfl hqp
    · simp [hx]
    · simp [hx]
    · simp [hx]
  · refine notMem_convexHull_of_linear_lt xC (c := 0) ?_ (by simp [hx])
    rintro q ⟨hq, hqp⟩
    rcases hq with rfl | rfl | rfl | rfl
    · simp [hx]
    · exact absurd rfl hqp
    · simp [hx]
    · simp [hx]
  · refine notMem_convexHull_of_linear_lt yC (c := 0) ?_ (by simp [hy])
    rintro q ⟨hq, hqp⟩
    rcases hq with rfl | rfl | rfl | rfl
    · simp [hy]
    · simp [hy]
    · exact absurd rfl hqp
    · simp [hy]
  · refine notMem_convexHull_of_linear_lt (-yC) (c := 0) ?_ (by simp [hy])
    rintro q ⟨hq, hqp⟩
    rcases hq with rfl | rfl | rfl | rfl
    · simp [hy]
    · simp [hy]
    · simp [hy]
    · exact absurd rfl hqp

lemma stdI11_ncard : stdI11.ncard = 4 := by
  rw [stdI11_def, ncard_eq_four]
  refine ⟨planePt (-1) 0, planePt 1 0, planePt 0 1, planePt 0 (-1), ?_⟩
  simp [planePt_ext_iff]; norm_num

lemma stdD11_ncard : stdD11.ncard = 5 := by
  have hnot : planePt 0 0 ∉ stdI11 := by
    rw [stdI11_def]; simp [planePt_ext_iff]
  have h1 : insert (planePt 0 0) stdI11 = stdD11 := by
    rw [stdI11_def, stdD11_def]
    ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have hfin : stdI11.Finite := by rw [stdI11_def]; simp
  rw [← h1, ncard_insert_of_notMem hnot hfin, stdI11_ncard]

/-- Counterexample distinguishing `IsSubconfig` from `IsClosedSubconfig`: $I_{1,1}$ is a
subconfiguration of $D_{1,1}$ (as a subset), yet there exists no injective configuration morphism
`ConfigHom stdI11 stdD11`. -/
theorem subconfig_not_closedSubconfig_example :
    IsSubconfig stdI11 stdD11 ∧ ¬ IsClosedSubconfig stdI11 stdD11 := by
  rw [isSubconfig_iff]
  refine ⟨⟨stdI11, ?_, ConfigEquiv.refl stdI11⟩, ?_⟩
  · rw [stdI11_eq_stdD11_sdiff]; exact sdiff_subset
  · intro hclosed
    obtain ⟨S, hSD, hrel, hSf⟩ := isClosedSubconfig_iff_exists_relConvex.mp hclosed
    have hScard : S.ncard = 4 := (ConfigEquiv.ncard_eq hSf).symm.trans stdI11_ncard
    rw [configEquiv_def] at hSf
    obtain ⟨f⟩ := hSf
    by_cases h0 : planePt 0 0 ∈ S
    · have hsub : (S \ {planePt 0 0}) ⊆ stdI11 := fun p ⟨hpS, hp0⟩ ↦ by
        rw [stdI11_eq_stdD11_sdiff]; exact ⟨hSD hpS, hp0⟩
      have hcard3 : (S \ {planePt 0 0}).ncard = 3 := by
        rw [ncard_sdiff_singleton_of_mem h0, hScard]
      have hpair : (planePt (-1) 0 ∈ S ∧ planePt 1 0 ∈ S) ∨
          (planePt 0 1 ∈ S ∧ planePt 0 (-1) ∈ S) := by
        by_contra hnone
        rw [not_or] at hnone
        have ha : ∃ a ∈ ({planePt (-1) 0, planePt 1 0} : Set EuclideanPlane), a ∉ S := by
          by_contra h; push Not at h
          exact hnone.1 ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
        have hb : ∃ b ∈ ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane), b ∉ S := by
          by_contra h; push Not at h
          exact hnone.2 ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
        obtain ⟨a, haA, haS⟩ := ha
        obtain ⟨b, hbB, hbS⟩ := hb
        have hcov : S \ {planePt 0 0} ⊆ ({planePt (-1) 0, planePt 1 0} \ {a}) ∪
            ({planePt 0 1, planePt 0 (-1)} \ {b}) := by
          intro q hq
          have hqI := hsub hq; rw [stdI11_def] at hqI
          rcases hqI with rfl | rfl | rfl | rfl
          · exact Or.inl ⟨Or.inl rfl, fun h ↦ haS (h ▸ hq.1)⟩
          · exact Or.inl ⟨Or.inr rfl, fun h ↦ haS (h ▸ hq.1)⟩
          · exact Or.inr ⟨Or.inl rfl, fun h ↦ hbS (h ▸ hq.1)⟩
          · exact Or.inr ⟨Or.inr rfl, fun h ↦ hbS (h ▸ hq.1)⟩
        have h1 : ({planePt (-1) 0, planePt 1 0} \ {a} : Set EuclideanPlane).ncard ≤ 1 := by
          rw [ncard_sdiff_singleton_of_mem haA]
          have h2le : ({planePt (-1) 0, planePt 1 0} : Set EuclideanPlane).ncard ≤ 2 :=
            (ncard_insert_le _ _).trans (by simp)
          omega
        have h2 : ({planePt 0 1, planePt 0 (-1)} \ {b} : Set EuclideanPlane).ncard ≤ 1 := by
          rw [ncard_sdiff_singleton_of_mem hbB]
          have h2le : ({planePt 0 1, planePt 0 (-1)} : Set EuclideanPlane).ncard ≤ 2 :=
            (ncard_insert_le _ _).trans (by simp)
          omega
        have hle := (ncard_le_ncard hcov (Set.toFinite _)).trans (ncard_union_le _ _)
        omega
      have hgen : InGeneralPosition S :=
        f.inGeneralPosition_iff.mpr inConvexPosition_stdI11.inGeneralPosition
      rw [inGeneralPosition_iff_forall_triple] at hgen
      rcases hpair with ⟨hm1, hp1⟩ | ⟨hp1y, hm1y⟩
      · refine hgen hm1 h0 hp1 (by simp [planePt_ext_iff]) (by simp [planePt_ext_iff])
          (by simp [planePt_ext_iff]; norm_num)
          (Wbtw.collinear ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩)
        apply PiLp.ext; intro k
        fin_cases k <;> simp [AffineMap.lineMap_apply_module]; norm_num
      · refine hgen hp1y h0 hm1y (by simp [planePt_ext_iff]) (by simp [planePt_ext_iff])
          (by simp [planePt_ext_iff]; norm_num)
          (Wbtw.collinear ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩)
        apply PiLp.ext; intro k
        fin_cases k <;> simp [AffineMap.lineMap_apply_module]; norm_num
    · have hSI : S ⊆ stdI11 := fun p hp ↦ by
        rw [stdI11_eq_stdD11_sdiff]; exact ⟨hSD hp, fun hpeq ↦ h0 (hpeq ▸ hp)⟩
      have hI11fin : stdI11.Finite := by rw [stdI11_def]; simp
      have hSeq : S = stdI11 :=
        eq_of_subset_of_ncard_le hSI (by rw [hScard, stdI11_ncard]) hI11fin
      rw [hSeq, isRelConvex_iff, rch_def] at hrel
      have h0seg : planePt 0 0 ∈ segment ℝ (planePt (-1) 0) (planePt 1 0) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        apply PiLp.ext; intro k; fin_cases k <;> simp
      rw [← convexHull_pair] at h0seg
      have h0mem : planePt 0 0 ∈ convexHull ℝ stdI11 ∩ stdD11 :=
        ⟨convexHull_mono (by rintro z (rfl | rfl) <;> rw [stdI11_def] <;> simp) h0seg,
          by rw [stdD11_def]; simp⟩
      rw [hrel, stdI11_def] at h0mem
      simp [planePt_ext_iff] at h0mem

end Subconfigurations

end Papers.arxiv_2407_17210
