module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.Configurations

import PaperLib.Analysis.PolyhedralBanach.Polytope

/-!
# Complete Configurations and Relative Convex Hull Isomorphisms

Formalization of the first half of Section 3 of Carles Cardó, *Convex hull lattices point
generated* (`arXiv:2407.17210v1`): elementary finite-completability properties, extreme-point
containment, planar line-intersection completeness and Example 3.2, and the
lattice isomorphism with finitely generated and full relative convex hull lattices.

## Main declarations

* `isFinitelyCompletable_of_finite_complete`, `isFinitelyCompletable_mono`: elementary
  properties of finite completability.
* `extremePoints_subset_of_mem_chLattice`: extreme-point containment via
  `mem_chLattice_isPolytope` and `Convex.minimalFace`.
* `lineSubspace`, `coe_lineSubspace`, `mem_lineSubspace_iff`, `affineSpan_pair_eq_lineSubspace`,
  `affineSpan_pair_eq_lineSubspace'`, `isCompleteConfig_of_line_inter_subset`: planar affine-line
  criterion for completeness.
* `example_convex_quad_completion`: completion of the unit square vertex configuration (`D_{1,1}`).
* `rchFinSublattice_induction`, `bot_mem_rchFinSublattice`, `singletonRch_mem_rchFinSublattice`,
  `chLatticeOrderIsoRchFin`, `rchFinSublattice_eq_top_of_finite`, `chLatticeOrderIsoRchLattice`:
  lattice isomorphism with `rchFinSublattice` (and `RchLattice` when finite).
-/

public section

namespace Papers.arxiv_2407_17210

open Set Filter Topology

/-! ### Elementary completion properties -/

section Elementary

/-- Any finite complete configuration is finitely completable. -/
theorem isFinitelyCompletable_of_finite_complete {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hfin : X.Finite) (hcomp : IsCompleteConfig X) : IsFinitelyCompletable X := by
  rw [isFinitelyCompletable_iff, isCompleteConfig_iff.mp hcomp]
  exact hfin

/-- Finite completability is downward monotone under subset inclusion. -/
theorem isFinitelyCompletable_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X Y : Set E} (hXY : X ⊆ Y) (hY : IsFinitelyCompletable Y) : IsFinitelyCompletable X := by
  rw [isFinitelyCompletable_iff] at hY ⊢
  exact hY.subset (configCompletion_mono hXY)

end Elementary

/-! ### Polytopes and extreme points in `chLattice` -/

section ExtremePoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma extremePoints_sup_subset_union (A B : ConvexLattice E) :
    ((A ⊔ B : ConvexLattice E) : Set E).extremePoints ℝ ⊆
      (A : Set E).extremePoints ℝ ∪ (B : Set E).extremePoints ℝ := by
  intro x hx
  rw [coe_sup_convex] at hx
  rcases extremePoints_convexHull_subset hx with hxA | hxB
  · exact Or.inl (inter_extremePoints_subset_extremePoints_of_subset
      (coe_le_coe.mpr (le_sup_left : A ≤ A ⊔ B)) ⟨hxA, by simpa [coe_sup_convex] using hx⟩)
  · exact Or.inr (inter_extremePoints_subset_extremePoints_of_subset
      (coe_le_coe.mpr (le_sup_right : B ≤ A ⊔ B)) ⟨hxB, by simpa [coe_sup_convex] using hx⟩)

omit [FiniteDimensional ℝ E] in
private lemma eventually_ray_mem_of_mem_intrinsicInterior
    {G : Set E} {x v : E} (hxG : x ∈ intrinsicInterior ℝ G)
    (hray : ∀ t : ℝ, x + t • v ∈ affineSpan ℝ G) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ G := by
  let γ : ℝ → affineSpan ℝ G := fun t ↦ ⟨x + t • v, hray t⟩
  have hcont : Continuous γ :=
    (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk hray
  obtain ⟨x', hx'_int, hx'_eq⟩ := mem_intrinsicInterior.mp hxG
  have hγ0 : γ 0 = x' := Subtype.ext (by simpa [γ, zero_smul, add_zero] using hx'_eq.symm)
  exact hcont.continuousAt.eventually (hγ0 ▸ mem_interior_iff_mem_nhds.mp hx'_int)

omit [FiniteDimensional ℝ E] in
private lemma eq_of_mem_convex_of_mem_affineSpan_of_inter_eq_singleton
    {F G : Set E} {x y : E} (hF : Convex ℝ F) (hxF : x ∈ F) (hyF : y ∈ F)
    (hxG : x ∈ intrinsicInterior ℝ G) (hFG : F ∩ G = {x}) (hySpan : y ∈ affineSpan ℝ G) :
    y = x := by
  by_contra hyx
  have hray : ∀ t : ℝ, x + t • (y - x) ∈ affineSpan ℝ G := fun t ↦ by
    have hline : x + t • (y - x) = AffineMap.lineMap x y t := by
      simp [AffineMap.lineMap_apply_module, smul_sub, sub_smul]; abel
    rw [hline]
    exact AffineMap.lineMap_mem t (subset_affineSpan ℝ G (intrinsicInterior_subset hxG)) hySpan
  have hev := eventually_ray_mem_of_mem_intrinsicInterior hxG hray
  obtain ⟨t, ht0, htG, ht1⟩ :=
    ((Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      ((hev.and (eventually_lt_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds))).exists
  have ht0' : (0 : ℝ) < t := ht0
  have htF : x + t • (y - x) ∈ F := by
    have hconv : (1 - t) • x + t • y ∈ F :=
      hF hxF hyF (sub_nonneg.mpr ht1.le) ht0'.le (sub_add_cancel 1 t)
    have heq : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rwa [← heq]
  have hmem : x + t • (y - x) ∈ F ∩ G := ⟨htF, htG⟩
  rw [hFG, mem_singleton_iff] at hmem
  have hsmul : t • (y - x) = 0 := by
    have := sub_eq_zero.mpr hmem
    rwa [add_sub_cancel_left] at this
  rcases smul_eq_zero.mp hsmul with rfl | hy0
  · exact lt_irrefl (0 : ℝ) ht0'
  · exact hyx (sub_eq_zero.mp hy0)

omit [FiniteDimensional ℝ E] in
private lemma ray_opp_mem_affineSpan {F : Set E} {x y : E}
    (hx : x ∈ F) (hy : y ∈ F) (s : ℝ) : x + s • (x - y) ∈ affineSpan ℝ F := by
  have hline : x + s • (x - y) = AffineMap.lineMap x y (-s) := by
    rw [AffineMap.lineMap_apply_module, sub_neg_eq_add, add_smul, one_smul, neg_smul, smul_sub]
    abel
  rw [hline]
  exact AffineMap.lineMap_mem (-s) (subset_affineSpan ℝ F hx) (subset_affineSpan ℝ F hy)

private lemma minimalFace_inter_eq_singleton_of_mem_extremePoints
    {P Q : Set E} {x : E} (hP : Convex.IsPolytope P) (hQ : Convex.IsPolytope Q)
    (hx : x ∈ (P ∩ Q).extremePoints ℝ) :
    Convex.minimalFace P x ∩ Convex.minimalFace Q x = {x} := by
  have hxP : x ∈ P := hx.1.1
  have hxQ : x ∈ Q := hx.1.2
  refine Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨Convex.mem_minimalFace P x, Convex.mem_minimalFace Q x⟩)
  intro y ⟨hyF, hyG⟩
  by_contra hyx
  have hevF := eventually_ray_mem_of_mem_intrinsicInterior
    (Convex.mem_intrinsicInterior_minimalFace hP hxP)
    (ray_opp_mem_affineSpan (Convex.mem_minimalFace P x) hyF)
  have hevG := eventually_ray_mem_of_mem_intrinsicInterior
    (Convex.mem_intrinsicInterior_minimalFace hQ hxQ)
    (ray_opp_mem_affineSpan (Convex.mem_minimalFace Q x) hyG)
  obtain ⟨s, hspos, hsF, hsG⟩ :=
    ((Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      ((hevF.and hevG).filter_mono nhdsWithin_le_nhds))).exists
  have hs0 : (0 : ℝ) < s := hspos
  let w : E := x + s • (x - y)
  have hwPQ : w ∈ P ∩ Q :=
    ⟨Convex.minimalFace_subset_self hxP hsF, Convex.minimalFace_subset_self hxQ hsG⟩
  have hx_open : x ∈ openSegment ℝ y w := by
    have h1 : (1 + s) ≠ 0 := by linarith
    refine ⟨s / (1 + s), 1 / (1 + s), div_pos hs0 (by linarith),
      div_pos zero_lt_one (by linarith), by rw [← add_div, add_comm, div_self h1], ?_⟩
    dsimp [w]
    rw [smul_add, smul_smul, smul_sub]
    match_scalars <;> field_simp [h1]
    ring
  exact hyx (hx.2 ⟨Convex.minimalFace_subset_self hxP hyF,
    Convex.minimalFace_subset_self hxQ hyG⟩ hwPQ hx_open)

omit [FiniteDimensional ℝ E] in
private lemma mkConvex_face_mem_chLattice_of_extremePoints {X : Set E}
    {A : ConvexLattice E} {F : Set E} (hPA : Convex.IsPolytope (A : Set E))
    (hFA : Convex.IsFace (A : Set E) F) (ihA : (A : Set E).extremePoints ℝ ⊆ X) :
    mkConvex F (hFA.convex (convex_coe A)) ∈ chLattice X := by
  have hFeq : F = convexHull ℝ ((A : Set E).extremePoints ℝ ∩ F) :=
    Convex.IsFace.eq_convexHull_extremePoints hPA hFA
  have hSFfin : ((A : Set E).extremePoints ℝ ∩ F).Finite :=
    hPA.extremePoints_finite.subset inter_subset_left
  have heq : mkConvex F (hFA.convex (convex_coe A)) =
      mkConvex (convexHull ℝ (hSFfin.toFinset : Set E)) (convex_convexHull ℝ _) := by
    apply SetLike.coe_injective
    rw [coe_mkConvex, coe_mkConvex, hSFfin.coe_toFinset, ← hFeq]
  rw [heq]
  exact mkConvex_convexHull_finset_mem_chLattice (fun y hy ↦ ihA (hSFfin.mem_toFinset.mp hy).1)

/-- Every extreme point of a polytope in `chLattice X` belongs to `X` when `X` is complete. -/
theorem extremePoints_subset_of_mem_chLattice {X : Set E} (hX : IsCompleteConfig X)
    {A : ConvexLattice E} (hA : A ∈ chLattice X) :
    (A : Set E).extremePoints ℝ ⊆ X := by
  refine chLattice_induction (P := fun B ↦ (B : Set E).extremePoints ℝ ⊆ X) ?_ ?_ ?_ ?_ hA
  · rw [coe_bot_convex, extremePoints_empty]
    exact empty_subset X
  · intro x hx
    rw [coe_singletonConvex, extremePoints_singleton, singleton_subset_iff]
    exact hx
  · intro A B _ _ ihA ihB x hx
    rcases extremePoints_sup_subset_union A B hx with hxA | hxB
    · exact ihA hxA
    · exact ihB hxB
  · intro A B hAmem hBmem ihA ihB x hx
    rw [coe_inf_convex] at hx
    have hPA : Convex.IsPolytope (A : Set E) := mem_chLattice_isPolytope hAmem
    have hPB : Convex.IsPolytope (B : Set E) := mem_chLattice_isPolytope hBmem
    let F := Convex.minimalFace (A : Set E) x
    let G := Convex.minimalFace (B : Set E) x
    have hFA : Convex.IsFace (A : Set E) F := Convex.isFace_minimalFace hPA hx.1.1
    have hGB : Convex.IsFace (B : Set E) G := Convex.isFace_minimalFace hPB hx.1.2
    have hFmem := mkConvex_face_mem_chLattice_of_extremePoints hPA hFA ihA
    have hGmem := mkConvex_face_mem_chLattice_of_extremePoints hPB hGB ihB
    have hsx : singletonConvex x ∈ chLattice X := by
      have hmin : mkConvex F (hFA.convex (convex_coe A)) ⊓
          mkConvex G (hGB.convex (convex_coe B)) = singletonConvex x := by
        apply SetLike.coe_injective
        rw [coe_inf_convex, coe_mkConvex, coe_mkConvex, coe_singletonConvex]
        exact minimalFace_inter_eq_singleton_of_mem_extremePoints hPA hPB hx
      rw [← hmin]
      exact inf_mem_chLattice hFmem hGmem
    rw [← isCompleteConfig_iff.mp hX, mem_configCompletion_iff]
    exact hsx

end ExtremePoints

/-! ### Plane line-intersection completeness and Example 3.2 -/

section PlaneCompleteness

private lemma affineSpan_eq_top_of_not_collinear_plane {F : Set EuclideanPlane}
    (hFne : F.Nonempty) (hncol : ¬ Collinear ℝ F) : affineSpan ℝ F = ⊤ := by
  have hgt : 1 < Module.finrank ℝ (vectorSpan ℝ F) := by
    rw [collinear_iff_finrank_le_one] at hncol
    exact Nat.lt_of_not_ge hncol
  have h2 : Module.finrank ℝ EuclideanPlane = 2 := finrank_euclideanSpace_fin
  have hle : Module.finrank ℝ (vectorSpan ℝ F) ≤ 2 :=
    (Submodule.finrank_le (vectorSpan ℝ F)).trans h2.le
  have hvtop : vectorSpan ℝ F = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  rw [eq_top_iff]
  intro p _
  obtain ⟨x₀, hx₀⟩ := hFne
  have hdir : (p -ᵥ x₀) ∈ (affineSpan ℝ F).direction := by
    rw [direction_affineSpan, hvtop]; trivial
  simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ F hx₀)

private lemma mem_of_minimalFace_extremePoints_subsingleton
    {A : ConvexLattice EuclideanPlane} {X : Set EuclideanPlane} {x : EuclideanPlane}
    (hPA : Convex.IsPolytope (A : Set EuclideanPlane)) (hxA : x ∈ (A : Set EuclideanPlane))
    (ihA : (A : Set EuclideanPlane).extremePoints ℝ ⊆ X)
    (hsub : ((A : Set EuclideanPlane).extremePoints ℝ ∩
      Convex.minimalFace (A : Set EuclideanPlane) x).Subsingleton) : x ∈ X := by
  have hFeq : Convex.minimalFace (A : Set EuclideanPlane) x =
      convexHull ℝ ((A : Set EuclideanPlane).extremePoints ℝ ∩
        Convex.minimalFace (A : Set EuclideanPlane) x) :=
    Convex.IsFace.eq_convexHull_extremePoints hPA (Convex.isFace_minimalFace hPA hxA)
  have hxF : x ∈ convexHull ℝ ((A : Set EuclideanPlane).extremePoints ℝ ∩
      Convex.minimalFace (A : Set EuclideanPlane) x) :=
    hFeq ▸ Convex.mem_minimalFace _ x
  have hne : ((A : Set EuclideanPlane).extremePoints ℝ ∩
      Convex.minimalFace (A : Set EuclideanPlane) x).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, convexHull_empty] at hxF
    exact hxF
  obtain ⟨u, hu⟩ := hne
  have hsing : ((A : Set EuclideanPlane).extremePoints ℝ ∩
      Convex.minimalFace (A : Set EuclideanPlane) x) = {u} := hsub.eq_singleton_of_mem hu
  rw [hsing, convexHull_singleton, mem_singleton_iff] at hxF
  exact hxF ▸ ihA hu.1

private lemma collinear_minimalFace_of_inter_eq_singleton
    {F G : Set EuclideanPlane} {x v₁ v₂ : EuclideanPlane}
    (hGconv : Convex ℝ G) (hxG : x ∈ G) (hv₁ : v₁ ∈ G) (hv₂ : v₂ ∈ G) (hv₁₂ : v₁ ≠ v₂)
    (hFne : F.Nonempty) (hxintF : x ∈ intrinsicInterior ℝ F) (hFG : F ∩ G = {x}) :
    Collinear ℝ F := by
  by_contra hncol
  have hatop : affineSpan ℝ F = ⊤ := affineSpan_eq_top_of_not_collinear_plane hFne hncol
  have hv₁_eq : v₁ = x := eq_of_mem_convex_of_mem_affineSpan_of_inter_eq_singleton
    hGconv hxG hv₁ hxintF (by rwa [inter_comm]) (hatop ▸ AffineSubspace.mem_top ℝ _ v₁)
  have hv₂_eq : v₂ = x := eq_of_mem_convex_of_mem_affineSpan_of_inter_eq_singleton
    hGconv hxG hv₂ hxintF (by rwa [inter_comm]) (hatop ▸ AffineSubspace.mem_top ℝ _ v₂)
  exact hv₁₂ (hv₁_eq.trans hv₂_eq.symm)

/-- A planar configuration `X ⊆ ℝ²` is complete if it contains the intersection point of
every pair of distinct lines each determined by two distinct points of `X`. -/
theorem isCompleteConfig_of_line_inter_subset {X : Set EuclideanPlane}
    (hlines : ∀ ⦃u₁ u₂ v₁ v₂ x : EuclideanPlane⦄,
      u₁ ∈ X → u₂ ∈ X → v₁ ∈ X → v₂ ∈ X → u₁ ≠ u₂ → v₁ ≠ v₂ →
      affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane) ≠
        affineSpan ℝ ({v₁, v₂} : Set EuclideanPlane) →
      x ∈ affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane) →
      x ∈ affineSpan ℝ ({v₁, v₂} : Set EuclideanPlane) → x ∈ X) :
    IsCompleteConfig X := by
  have hind : ∀ A : ConvexLattice EuclideanPlane, A ∈ chLattice X →
      (A : Set EuclideanPlane).extremePoints ℝ ⊆ X := by
    intro A hA
    refine chLattice_induction
      (P := fun B ↦ (B : Set EuclideanPlane).extremePoints ℝ ⊆ X) ?_ ?_ ?_ ?_ hA
    · rw [coe_bot_convex, extremePoints_empty]; exact empty_subset X
    · intro x hx; rw [coe_singletonConvex, extremePoints_singleton, singleton_subset_iff]; exact hx
    · intro A B _ _ ihA ihB x hx
      rcases extremePoints_sup_subset_union A B hx with hxA | hxB <;> [exact ihA hxA; exact ihB hxB]
    · intro A B hAmem hBmem ihA ihB x hx
      rw [coe_inf_convex] at hx
      have hPA : Convex.IsPolytope (A : Set EuclideanPlane) := mem_chLattice_isPolytope hAmem
      have hPB : Convex.IsPolytope (B : Set EuclideanPlane) := mem_chLattice_isPolytope hBmem
      let F := Convex.minimalFace (A : Set EuclideanPlane) x
      let G := Convex.minimalFace (B : Set EuclideanPlane) x
      have hFA : Convex.IsFace (A : Set EuclideanPlane) F := Convex.isFace_minimalFace hPA hx.1.1
      have hGB : Convex.IsFace (B : Set EuclideanPlane) G := Convex.isFace_minimalFace hPB hx.1.2
      have hFG : F ∩ G = {x} := minimalFace_inter_eq_singleton_of_mem_extremePoints hPA hPB hx
      by_cases hVFsub : ((A : Set EuclideanPlane).extremePoints ℝ ∩ F).Subsingleton
      · exact mem_of_minimalFace_extremePoints_subsingleton hPA hx.1.1 ihA hVFsub
      by_cases hVGsub : ((B : Set EuclideanPlane).extremePoints ℝ ∩ G).Subsingleton
      · exact mem_of_minimalFace_extremePoints_subsingleton hPB hx.1.2 ihB hVGsub
      rw [Set.not_subsingleton_iff] at hVFsub hVGsub
      obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := hVFsub
      obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := hVGsub
      have hFconv : Convex ℝ F := hFA.convex (convex_coe A)
      have hGconv : Convex ℝ G := hGB.convex (convex_coe B)
      have hxintF := Convex.mem_intrinsicInterior_minimalFace hPA hx.1.1
      have hxintG := Convex.mem_intrinsicInterior_minimalFace hPB hx.1.2
      have hFcol : Collinear ℝ F := collinear_minimalFace_of_inter_eq_singleton
        hGconv (Convex.mem_minimalFace _ x) hv₁.2 hv₂.2 hv₁₂
        (Convex.minimalFace_nonempty _ x) hxintF hFG
      have hGcol : Collinear ℝ G := collinear_minimalFace_of_inter_eq_singleton
        hFconv (Convex.mem_minimalFace _ x) hu₁.2 hu₂.2 hu₁₂
        (Convex.minimalFace_nonempty _ x) hxintG (by rwa [inter_comm])
      have hspanF : affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane) = affineSpan ℝ F :=
        hFcol.affineSpan_eq_of_ne hu₁.2 hu₂.2 hu₁₂
      have hspanG : affineSpan ℝ ({v₁, v₂} : Set EuclideanPlane) = affineSpan ℝ G :=
        hGcol.affineSpan_eq_of_ne hv₁.2 hv₂.2 hv₁₂
      have hne_span : affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane) ≠
          affineSpan ℝ ({v₁, v₂} : Set EuclideanPlane) := by
        intro heq
        have hu₁_eq : u₁ = x := eq_of_mem_convex_of_mem_affineSpan_of_inter_eq_singleton
          hFconv (Convex.mem_minimalFace _ x) hu₁.2 hxintG hFG
          (hspanG ▸ heq ▸ subset_affineSpan ℝ _ (mem_insert u₁ _))
        have hu₂_eq : u₂ = x := eq_of_mem_convex_of_mem_affineSpan_of_inter_eq_singleton
          hFconv (Convex.mem_minimalFace _ x) hu₂.2 hxintG hFG
          (hspanG ▸ heq ▸ subset_affineSpan ℝ _ (mem_insert_of_mem u₁ (mem_singleton u₂)))
        exact hu₁₂ (hu₁_eq.trans hu₂_eq.symm)
      exact hlines (ihA hu₁.1) (ihA hu₂.1) (ihB hv₁.1) (ihB hv₂.1) hu₁₂ hv₁₂ hne_span
        (hspanF ▸ subset_affineSpan ℝ F (Convex.mem_minimalFace _ x))
        (hspanG ▸ subset_affineSpan ℝ G (Convex.mem_minimalFace _ x))
  rw [isCompleteConfig_iff]
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_configCompletion X)
  rw [mem_configCompletion_iff] at hx
  simpa [coe_singletonConvex, extremePoints_singleton] using hind (singletonConvex x) hx

/-- Affine line `{(x, y) ∈ ℝ² | a * x + b * y = c}` in `EuclideanPlane`. -/
def lineSubspace (a b c : ℝ) : AffineSubspace ℝ EuclideanPlane where
  carrier := {p : EuclideanPlane | a * p 0 + b * p 1 = c}
  smul_vsub_vadd_mem' := fun k {p₁ p₂ p₃} hp₁ hp₂ hp₃ ↦ by
    change a * (k • (p₁ -ᵥ p₂) +ᵥ p₃) 0 + b * (k • (p₁ -ᵥ p₂) +ᵥ p₃) 1 = c
    change a * p₁ 0 + b * p₁ 1 = c at hp₁
    change a * p₂ 0 + b * p₂ 1 = c at hp₂
    change a * p₃ 0 + b * p₃ 1 = c at hp₃
    simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    calc a * (k * (p₁ 0 - p₂ 0) + p₃ 0) + b * (k * (p₁ 1 - p₂ 1) + p₃ 1)
        = k * ((a * p₁ 0 + b * p₁ 1) - (a * p₂ 0 + b * p₂ 1)) + (a * p₃ 0 + b * p₃ 1) := by ring
      _ = k * (c - c) + c := by rw [hp₁, hp₂, hp₃]
      _ = c := by ring

/-- Underlying carrier of `lineSubspace a b c`. -/
lemma coe_lineSubspace (a b c : ℝ) :
    (lineSubspace a b c : Set EuclideanPlane) = {p : EuclideanPlane | a * p 0 + b * p 1 = c} := by
  rw [lineSubspace]; rfl

/-- Membership characterization for `lineSubspace a b c`. -/
@[simp]
lemma mem_lineSubspace_iff (a b c : ℝ) (p : EuclideanPlane) :
    p ∈ lineSubspace a b c ↔ a * p 0 + b * p 1 = c := by
  rw [← AffineSubspace.mem_coe, coe_lineSubspace]; rfl

/-- Two distinct points `u₁, u₂` on `lineSubspace a b c` span `lineSubspace a b c` provided some
point `q` lies off the line. -/
lemma affineSpan_pair_eq_lineSubspace {a b c : ℝ} {q u₁ u₂ : EuclideanPlane}
    (hq : q ∉ lineSubspace a b c) (hu₁ : u₁ ∈ lineSubspace a b c)
    (hu₂ : u₂ ∈ lineSubspace a b c) (hne : u₁ ≠ u₂) :
    affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane) = lineSubspace a b c := by
  have hle : affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane) ≤ lineSubspace a b c :=
    affineSpan_le.mpr (insert_subset_iff.mpr ⟨hu₁, singleton_subset_iff.mpr hu₂⟩)
  have hdir_ne_top : (lineSubspace a b c).direction ≠ ⊤ := by
    intro htop
    apply hq
    have hdir : (q -ᵥ u₁) ∈ (lineSubspace a b c).direction := htop ▸ Submodule.mem_top
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir hu₁
  have hfin_le : Module.finrank ℝ (lineSubspace a b c).direction ≤ 1 := by
    have hlt := Submodule.finrank_lt hdir_ne_top
    have h2 : Module.finrank ℝ EuclideanPlane = 2 := finrank_euclideanSpace_fin
    omega
  have hfin_ge : 1 ≤ Module.finrank ℝ (affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane)).direction := by
    rw [direction_affineSpan]
    refine Nat.pos_of_ne_zero fun h0 ↦ hne ?_
    rw [Submodule.finrank_eq_zero] at h0
    have hmem : u₁ -ᵥ u₂ ∈ vectorSpan ℝ ({u₁, u₂} : Set EuclideanPlane) :=
      vsub_mem_vectorSpan ℝ (mem_insert u₁ _) (mem_insert_of_mem u₁ (mem_singleton u₂))
    rw [h0, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
    exact hmem
  have hdir_eq : (affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane)).direction =
      (lineSubspace a b c).direction :=
    Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle) (by omega)
  exact AffineSubspace.ext_of_direction_eq hdir_eq
    ⟨u₁, subset_affineSpan ℝ _ (mem_insert u₁ _), hu₁⟩

private lemma not_collinear_plane_triple (a b c : EuclideanPlane)
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set EuclideanPlane) := by
  intro hcol
  rw [collinear_iff_of_mem (mem_insert a _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv b (mem_insert_of_mem a (mem_insert b _))
  obtain ⟨r₂, hr₂⟩ := hv c (mem_insert_of_mem a (mem_insert_of_mem b (mem_singleton c)))
  have h10 := congr_arg (fun u : EuclideanPlane ↦ u 0) hr₁
  have h11 := congr_arg (fun u : EuclideanPlane ↦ u 1) hr₁
  have h20 := congr_arg (fun u : EuclideanPlane ↦ u 0) hr₂
  have h21 := congr_arg (fun u : EuclideanPlane ↦ u 1) hr₂
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h10 h11 h20 h21
  apply hdet
  rw [show b 0 - a 0 = r₁ * v 0 by linarith, show b 1 - a 1 = r₁ * v 1 by linarith,
    show c 0 - a 0 = r₂ * v 0 by linarith, show c 1 - a 1 = r₂ * v 1 by linarith]
  ring

/-- Two distinct points `u₁, u₂` satisfying `a * x + b * y = c` with `(a, b) ≠ (0, 0)` span
`lineSubspace a b c`. -/
lemma affineSpan_pair_eq_lineSubspace' {a b c : ℝ} {u₁ u₂ : EuclideanPlane}
    (hab : a ≠ 0 ∨ b ≠ 0) (hu₁ : a * u₁ 0 + b * u₁ 1 = c) (hu₂ : a * u₂ 0 + b * u₂ 1 = c)
    (hne : u₁ ≠ u₂) : affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane) = lineSubspace a b c := by
  refine affineSpan_pair_eq_lineSubspace (q := planePt (u₁ 0 + a) (u₁ 1 + b)) ?_ hu₁ hu₂ hne
  rw [mem_lineSubspace_iff, planePt_apply_zero, planePt_apply_one]
  intro heq
  have hsq : a * a + b * b = 0 := by linarith
  have hpos : 0 < a * a + b * b := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr ha) (mul_self_nonneg b)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg a) (mul_self_pos.mpr hb)
  linarith

private def quadTriple : Fin 6 → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0)
  | 1 => (1, 0, 1)
  | 2 => (0, 1, 0)
  | 3 => (0, 1, 1)
  | 4 => (1, -1, 0)
  | 5 => (1, 1, 1)

private lemma quadSixSubspace_of_pair {u₁ u₂ : EuclideanPlane}
    (hu₁ : u₁ ∈ ({planePt 0 0, planePt 1 0, planePt 0 1, planePt 1 1,
      planePt (1 / 2) (1 / 2)} : Set EuclideanPlane))
    (hu₂ : u₂ ∈ ({planePt 0 0, planePt 1 0, planePt 0 1, planePt 1 1,
      planePt (1 / 2) (1 / 2)} : Set EuclideanPlane))
    (hne : u₁ ≠ u₂) :
    ∃ i : Fin 6, affineSpan ℝ ({u₁, u₂} : Set EuclideanPlane) =
      lineSubspace (quadTriple i).1 (quadTriple i).2.1 (quadTriple i).2.2 := by
  have hpair : ∃ i : Fin 6,
      (quadTriple i).1 * u₁ 0 + (quadTriple i).2.1 * u₁ 1 = (quadTriple i).2.2 ∧
      (quadTriple i).1 * u₂ 0 + (quadTriple i).2.1 * u₂ 1 = (quadTriple i).2.2 := by
    rcases hu₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases hu₂ with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (refine ⟨0, ?_⟩; simp only [quadTriple, planePt_apply_zero, planePt_apply_one];
          constructor <;> linarith)
      | (refine ⟨1, ?_⟩; simp only [quadTriple, planePt_apply_zero, planePt_apply_one];
          constructor <;> linarith)
      | (refine ⟨2, ?_⟩; simp only [quadTriple, planePt_apply_zero, planePt_apply_one];
          constructor <;> linarith)
      | (refine ⟨3, ?_⟩; simp only [quadTriple, planePt_apply_zero, planePt_apply_one];
          constructor <;> linarith)
      | (refine ⟨4, ?_⟩; simp only [quadTriple, planePt_apply_zero, planePt_apply_one];
          constructor <;> linarith)
      | (refine ⟨5, ?_⟩; simp only [quadTriple, planePt_apply_zero, planePt_apply_one];
          constructor <;> linarith)
  obtain ⟨i, hi₁, hi₂⟩ := hpair
  refine ⟨i, affineSpan_pair_eq_lineSubspace' ?_ hi₁ hi₂ hne⟩
  fin_cases i <;> (simp only [quadTriple]; norm_num)

private lemma mem_quadD_of_two_lines {i j : Fin 6} {x : EuclideanPlane} (hij : i ≠ j)
    (hx1 : x ∈ lineSubspace (quadTriple i).1 (quadTriple i).2.1 (quadTriple i).2.2)
    (hx2 : x ∈ lineSubspace (quadTriple j).1 (quadTriple j).2.1 (quadTriple j).2.2) :
    x ∈ ({planePt 0 0, planePt 1 0, planePt 0 1, planePt 1 1,
      planePt (1 / 2) (1 / 2)} : Set EuclideanPlane) := by
  have heq_pt : ∀ a b : ℝ, x 0 = a → x 1 = b → x = planePt a b := fun a b h0 h1 ↦ by
    ext k; fin_cases k <;> simp [h0, h1]
  fin_cases i <;> fin_cases j <;> simp only [quadTriple, mem_lineSubspace_iff] at hx1 hx2
  all_goals first
    | exact absurd rfl hij
    | (exfalso; linarith)
    | (refine Or.inl (heq_pt 0 0 ?_ ?_) <;> linarith)
    | (refine Or.inr (Or.inl (heq_pt 1 0 ?_ ?_)) <;> linarith)
    | (refine Or.inr (Or.inr (Or.inl (heq_pt 0 1 ?_ ?_))) <;> linarith)
    | (refine Or.inr (Or.inr (Or.inr (Or.inl (heq_pt 1 1 ?_ ?_)))) <;> linarith)
    | (refine Or.inr (Or.inr (Or.inr (Or.inr (heq_pt (1 / 2) (1 / 2) ?_ ?_)))) <;> linarith)

/-- Completion of the four-vertex unit square yields the five-point diamond configuration
$D_{1,1}$, which is not equivalent to the square, generates the same convex hull lattice,
and shows that the square is finitely completable. -/
theorem example_convex_quad_completion :
    let Q : Set EuclideanPlane := {planePt 0 0, planePt 1 0, planePt 0 1, planePt 1 1}
    configCompletion Q = insert (planePt (1 / 2) (1 / 2)) Q ∧
      IsDiamondConfig 1 1 (configCompletion Q) ∧
      ¬ ConfigEquiv Q (configCompletion Q) ∧
      chLattice Q = chLattice (configCompletion Q) ∧
      IsFinitelyCompletable Q := by
  intro Q
  let c : EuclideanPlane := planePt (1 / 2) (1 / 2)
  let D : Set EuclideanPlane := insert c Q
  have hD_eq : D = {planePt 0 0, planePt 1 0, planePt 0 1, planePt 1 1, c} := by
    ext p; simp [D, Q, or_comm, or_left_comm]
  have hc_mem_seg1 : c ∈ segment ℝ (planePt 0 0) (planePt 1 1) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> simp [c]
  have hc_mem_seg2 : c ∈ segment ℝ (planePt 1 0) (planePt 0 1) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> simp [c]
  have hseg_inter :
      segment ℝ (planePt 0 0) (planePt 1 1) ∩ segment ℝ (planePt 1 0) (planePt 0 1) = {c} := by
    apply Subset.antisymm
    · rintro p ⟨⟨a₁, b₁, ha₁, hb₁, hab₁, hp₁⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩⟩
      have hx1 : p 0 = b₁ := by simpa using congr_arg (fun v : EuclideanPlane ↦ v 0) hp₁.symm
      have hy1 : p 1 = b₁ := by simpa using congr_arg (fun v : EuclideanPlane ↦ v 1) hp₁.symm
      have hx2 : p 0 = a₂ := by simpa using congr_arg (fun v : EuclideanPlane ↦ v 0) hp₂.symm
      have hy2 : p 1 = b₂ := by simpa using congr_arg (fun v : EuclideanPlane ↦ v 1) hp₂.symm
      rw [mem_singleton_iff]
      ext i; fin_cases i <;> simp [c] <;> linarith
    · exact singleton_subset_iff.mpr ⟨hc_mem_seg1, hc_mem_seg2⟩
  have hc_mem_comp : c ∈ configCompletion Q := by
    rw [mem_configCompletion_iff]
    have hdiag1 : singletonConvex (planePt 0 0) ⊔ singletonConvex (planePt 1 1) ∈ chLattice Q :=
      sup_mem_chLattice (singleton_mem_chLattice (by simp [Q]))
        (singleton_mem_chLattice (by simp [Q]))
    have hdiag2 : singletonConvex (planePt 1 0) ⊔ singletonConvex (planePt 0 1) ∈ chLattice Q :=
      sup_mem_chLattice (singleton_mem_chLattice (by simp [Q]))
        (singleton_mem_chLattice (by simp [Q]))
    have hinf_eq : (singletonConvex (planePt 0 0) ⊔ singletonConvex (planePt 1 1)) ⊓
        (singletonConvex (planePt 1 0) ⊔ singletonConvex (planePt 0 1)) = singletonConvex c := by
      apply SetLike.coe_injective
      rw [coe_inf_convex, coe_sup_convex, coe_sup_convex, coe_singletonConvex,
        coe_singletonConvex, coe_singletonConvex, coe_singletonConvex, coe_singletonConvex,
        Set.singleton_union, Set.singleton_union, convexHull_pair, convexHull_pair]
      exact hseg_inter
    rw [← hinf_eq]
    exact inf_mem_chLattice hdiag1 hdiag2
  have hD_comp : IsCompleteConfig D := by
    apply isCompleteConfig_of_line_inter_subset
    intro u₁ u₂ v₁ v₂ x hu₁ hu₂ hv₁ hv₂ hu₁₂ hv₁₂ hne_span hx1 hx2
    rw [hD_eq] at hu₁ hu₂ hv₁ hv₂ ⊢
    obtain ⟨i, hi⟩ := quadSixSubspace_of_pair hu₁ hu₂ hu₁₂
    obtain ⟨j, hj⟩ := quadSixSubspace_of_pair hv₁ hv₂ hv₁₂
    have hij : i ≠ j := by rintro rfl; exact hne_span (hi.trans hj.symm)
    exact mem_quadD_of_two_lines hij (hi ▸ hx1) (hj ▸ hx2)
  have hcomp_eq : configCompletion Q = D := by
    apply Subset.antisymm
    · rw [← isCompleteConfig_iff.mp hD_comp]
      exact configCompletion_mono (subset_insert c Q)
    · exact insert_subset hc_mem_comp (subset_configCompletion Q)
  refine ⟨hcomp_eq, ?_, ?_, (chLattice_configCompletion Q).symm, ?_⟩
  · rw [hcomp_eq, isDiamondConfig_iff]
    refine ⟨c, ?_⟩
    rw [isDiamondConfigWithCenter_iff]
    refine ⟨by simp, ![planePt 0 0, c, planePt 1 1], planePt 1 0, planePt 0 1, ?_, rfl,
      ?_, ?_, ?_, ?_⟩
    · rw [isStrictCollinearChain_iff]
      refine ⟨planePt 0 0, planePt 1 1, ![0, 1 / 2, 1], ?_, ?_, ?_⟩
      · intro h0; have := congr_arg (fun v : EuclideanPlane ↦ v 0) h0; simp at this
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
      · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [c]
    · intro hcol
      refine not_collinear_plane_triple (planePt 1 0) (planePt 0 0) (planePt 1 1)
        (by simp) (hcol.subset ?_)
      rintro p (rfl | rfl | rfl)
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨0, rfl⟩
      · exact mem_insert_of_mem _ ⟨2, rfl⟩
    · intro hcol
      refine not_collinear_plane_triple (planePt 0 1) (planePt 0 0) (planePt 1 1)
        (by simp) (hcol.subset ?_)
      rintro p (rfl | rfl | rfl)
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨0, rfl⟩
      · exact mem_insert_of_mem _ ⟨2, rfl⟩
    · rw [inter_comm]; exact hseg_inter
    · ext p; simp [D, Q, Matrix.range_cons, Matrix.range_empty, or_comm, or_left_comm]
  · intro heq
    rw [configEquiv_def] at heq
    obtain ⟨f⟩ := heq
    rw [hcomp_eq] at f
    have hc_not : c ∉ Q := by
      simp only [Q, mem_insert_iff, mem_singleton_iff, planePt_ext_iff, c]; norm_num
    have hQfin : Q.Finite := by simp [Q]
    have hcard_eq : Q.ncard = D.ncard := Set.ncard_congr (fun x hx ↦ (f ⟨x, hx⟩).1)
      (fun _ hx ↦ (f ⟨_, hx⟩).2) (fun _ _ _ _ h ↦
        congr_arg Subtype.val (f.toEquiv.injective (Subtype.ext h)))
      (fun y hy ↦ ⟨(f.toEquiv.symm ⟨y, hy⟩).1, (f.toEquiv.symm ⟨y, hy⟩).2,
        congr_arg Subtype.val (f.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩)
    rw [show D = insert c Q from rfl, Set.ncard_insert_of_notMem hc_not hQfin] at hcard_eq
    omega
  · rw [isFinitelyCompletable_iff, hcomp_eq]
    exact ((Set.finite_singleton _).insert _ |>.insert _ |>.insert _).insert _

end PlaneCompleteness

/-! ### Isomorphism with relative convex hull lattices -/

section RelativeLatticeIso

private def toRch {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E)
    (A : ConvexLattice E) : RchLattice X where
  carrier := Subtype.val ⁻¹' (A : Set E)
  isClosed' := by
    rw [(rchOperator X).isClosed_iff]
    ext x
    change x ∈ rchOperator X (Subtype.val ⁻¹' (A : Set E)) ↔ (x : E) ∈ (A : Set E)
    rw [mem_rchOperator_iff]
    refine ⟨fun hx ↦ convexHull_min ?_ (convex_coe A) hx,
      fun hx ↦ subset_convexHull ℝ _ ⟨x, hx, rfl⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hy

private lemma coe_toRch {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E)
    (A : ConvexLattice E) : (toRch X A : Set X) = Subtype.val ⁻¹' (A : Set E) :=
  rfl

private lemma toRch_bot {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E) :
    toRch X (⊥ : ConvexLattice E) = ⊥ := by
  apply SetLike.coe_injective
  rw [coe_toRch, coe_bot_convex, coe_bot_rch, preimage_empty]

private lemma toRch_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} (x : X) :
    toRch X (singletonConvex x.1) = singletonRch x := by
  apply SetLike.coe_injective
  ext y
  simp [coe_toRch, coe_singletonConvex, coe_singletonRch, Subtype.ext_iff]

private lemma toRch_inf {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E)
    (A B : ConvexLattice E) : toRch X (A ⊓ B) = toRch X A ⊓ toRch X B := by
  apply SetLike.coe_injective
  rw [coe_toRch, coe_inf_convex, coe_inf_rch, coe_toRch, coe_toRch, preimage_inter]

private lemma toRch_mono {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E) :
    Monotone (toRch X) := by
  intro A B hAB
  change (toRch X A : Set X) ⊆ (toRch X B : Set X)
  rw [coe_toRch, coe_toRch]
  exact preimage_mono hAB

/-- Structural induction principle for `rchFinSublattice X`. -/
theorem rchFinSublattice_induction {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    {P : RchLattice X → Prop}
    (hbot : P ⊥)
    (hpt : ∀ x : X, P (singletonRch x))
    (hsup : ∀ A B, A ∈ rchFinSublattice X → B ∈ rchFinSublattice X → P A → P B → P (A ⊔ B))
    (hinf : ∀ A B, A ∈ rchFinSublattice X → B ∈ rchFinSublattice X → P A → P B → P (A ⊓ B))
    {A : RchLattice X} (hA : A ∈ rchFinSublattice X) : P A := by
  let L : Sublattice (RchLattice X) :=
    { carrier := {B | B ∈ rchFinSublattice X ∧ P B}
      supClosed' := fun B₁ hB₁ B₂ hB₂ ↦
        ⟨(rchFinSublattice X).sup_mem hB₁.1 hB₂.1, hsup B₁ B₂ hB₁.1 hB₂.1 hB₁.2 hB₂.2⟩
      infClosed' := fun B₁ hB₁ B₂ hB₂ ↦
        ⟨(rchFinSublattice X).inf_mem hB₁.1 hB₂.1, hinf B₁ B₂ hB₁.1 hB₂.1 hB₁.2 hB₂.2⟩ }
  have hle : rchFinSublattice X ≤ L := by
    rw [rchFinSublattice_def]
    refine sInf_le ⟨⟨?_, hbot⟩, fun x ↦ ⟨?_, hpt x⟩⟩
    · rw [rchFinSublattice_def, Sublattice.mem_sInf]; exact fun _ hL ↦ hL.1
    · rw [rchFinSublattice_def, Sublattice.mem_sInf]; exact fun _ hL ↦ hL.2 x
  exact (hle hA).2

/-- The bottom element `⊥` belongs to `rchFinSublattice X`. -/
@[simp]
lemma bot_mem_rchFinSublattice {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E) :
    (⊥ : RchLattice X) ∈ rchFinSublattice X := by
  rw [rchFinSublattice_def, Sublattice.mem_sInf]
  exact fun _ hL ↦ hL.1

/-- Every point singleton `singletonRch x` belongs to `rchFinSublattice X`. -/
lemma singletonRch_mem_rchFinSublattice {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (x : X) : singletonRch x ∈ rchFinSublattice X := by
  rw [rchFinSublattice_def, Sublattice.mem_sInf]
  exact fun _ hL ↦ hL.2 x

section CompleteIso

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma convexHull_image_toRch_eq {X : Set E} (hX : IsCompleteConfig X)
    {A : ConvexLattice E} (hA : A ∈ chLattice X) :
    convexHull ℝ (Subtype.val '' (toRch X A : Set X)) = (A : Set E) := by
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_coe A)
    rw [coe_toRch]
    exact image_preimage_subset _ _
  · have hPA : Convex.IsPolytope (A : Set E) := mem_chLattice_isPolytope hA
    conv_lhs => rw [hPA.convexHull_extremePoints]
    refine convexHull_mono fun x hx ↦ ?_
    exact ⟨⟨x, extremePoints_subset_of_mem_chLattice hX hA hx⟩, hx.1, rfl⟩

private lemma toRch_sup {X : Set E} (hX : IsCompleteConfig X)
    {A B : ConvexLattice E} (hA : A ∈ chLattice X) (hB : B ∈ chLattice X) :
    toRch X (A ⊔ B) = toRch X A ⊔ toRch X B := by
  apply SetLike.coe_injective
  ext x
  rw [coe_toRch, coe_sup_convex, coe_sup_rch, mem_preimage, mem_rchOperator_iff, image_union]
  conv_rhs =>
    rw [← convexHull_convexHull_union_left, ← convexHull_convexHull_union_right,
      convexHull_image_toRch_eq hX hA, convexHull_image_toRch_eq hX hB]

private lemma toRch_mem_rchFinSublattice {X : Set E} (hX : IsCompleteConfig X)
    {A : ConvexLattice E} (hA : A ∈ chLattice X) :
    toRch X A ∈ rchFinSublattice X := by
  refine chLattice_induction (P := fun B ↦ toRch X B ∈ rchFinSublattice X) ?_ ?_ ?_ ?_ hA
  · rw [toRch_bot]; exact bot_mem_rchFinSublattice X
  · intro x hx
    rw [show singletonConvex x = singletonConvex (⟨x, hx⟩ : X).1 from rfl, toRch_singleton]
    exact singletonRch_mem_rchFinSublattice ⟨x, hx⟩
  · intro A B hAmem hBmem ihA ihB
    rw [toRch_sup hX hAmem hBmem]; exact (rchFinSublattice X).sup_mem ihA ihB
  · intro A B _ _ ihA ihB
    rw [toRch_inf]; exact (rchFinSublattice X).inf_mem ihA ihB

private lemma exists_mem_chLattice_toRch_eq {X : Set E} (hX : IsCompleteConfig X)
    {B : RchLattice X} (hB : B ∈ rchFinSublattice X) :
    ∃ A ∈ chLattice X, toRch X A = B := by
  refine rchFinSublattice_induction
    (P := fun C ↦ ∃ A ∈ chLattice X, toRch X A = C) ?_ ?_ ?_ ?_ hB
  · exact ⟨⊥, bot_mem_chLattice X, toRch_bot X⟩
  · intro x; exact ⟨singletonConvex x.1, singleton_mem_chLattice x.2, toRch_singleton x⟩
  · rintro B₁ B₂ _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
    exact ⟨A₁ ⊔ A₂, sup_mem_chLattice hA₁ hA₂, toRch_sup hX hA₁ hA₂⟩
  · rintro B₁ B₂ _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
    exact ⟨A₁ ⊓ A₂, inf_mem_chLattice hA₁ hA₂, toRch_inf X A₁ A₂⟩

private lemma toRch_le_toRch_iff {X : Set E} (hX : IsCompleteConfig X)
    {A₁ A₂ : ConvexLattice E} (hA₁ : A₁ ∈ chLattice X) (hA₂ : A₂ ∈ chLattice X) :
    toRch X A₁ ≤ toRch X A₂ ↔ A₁ ≤ A₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ toRch_mono X h⟩
  change (A₁ : Set E) ⊆ (A₂ : Set E)
  rw [← convexHull_image_toRch_eq hX hA₁, ← convexHull_image_toRch_eq hX hA₂]
  exact convexHull_mono (image_mono h)

private lemma mkConvex_convexHull_image_eq_of_toRch {X : Set E} (hX : IsCompleteConfig X)
    {B : RchLattice X} (hB : B ∈ rchFinSublattice X) :
    ∃ A ∈ chLattice X,
      mkConvex (convexHull ℝ (Subtype.val '' (B : Set X))) (convex_convexHull ℝ _) = A ∧
        toRch X A = B := by
  obtain ⟨A, hA, hAB⟩ := exists_mem_chLattice_toRch_eq hX hB
  refine ⟨A, hA, ?_, hAB⟩
  apply SetLike.coe_injective
  rw [coe_mkConvex, ← hAB, convexHull_image_toRch_eq hX hA]

/-- For any complete configuration `X` in a finite-dimensional real normed space,
`chLattice X` is order-isomorphic (hence lattice-isomorphic) to `rchFinSublattice X`. -/
noncomputable def chLatticeOrderIsoRchFin {X : Set E} (hX : IsCompleteConfig X) :
    chLattice X ≃o rchFinSublattice X where
  toFun A := ⟨toRch X A.1, toRch_mem_rchFinSublattice hX A.2⟩
  invFun B := ⟨mkConvex (convexHull ℝ (Subtype.val '' ((B : RchLattice X) : Set X)))
    (convex_convexHull ℝ _), by
      obtain ⟨A, hA, heq, _⟩ := mkConvex_convexHull_image_eq_of_toRch hX B.2
      rwa [heq]⟩
  left_inv A := by
    apply Subtype.ext
    apply SetLike.coe_injective
    dsimp only
    rw [coe_mkConvex]
    exact convexHull_image_toRch_eq hX A.2
  right_inv B := by
    obtain ⟨_, _, heq, hAB⟩ := mkConvex_convexHull_image_eq_of_toRch hX B.2
    apply Subtype.ext
    dsimp only
    rwa [heq]
  map_rel_iff' {A₁ A₂} := toRch_le_toRch_iff hX A₁.2 A₂.2

@[simp]
lemma chLatticeOrderIsoRchFin_apply_coe {X : Set E} (hX : IsCompleteConfig X)
    (A : chLattice X) :
    (((chLatticeOrderIsoRchFin hX A : rchFinSublattice X) : RchLattice X) : Set X) =
      Subtype.val ⁻¹' ((A : ConvexLattice E) : Set E) := by
  simp [chLatticeOrderIsoRchFin, coe_toRch]

@[simp]
lemma chLatticeOrderIsoRchFin_symm_apply_coe {X : Set E} (hX : IsCompleteConfig X)
    (B : rchFinSublattice X) :
    (((chLatticeOrderIsoRchFin hX).symm B : ConvexLattice E) : Set E) =
      convexHull ℝ (Subtype.val '' (((B : rchFinSublattice X) : RchLattice X) : Set X)) := by
  simp [chLatticeOrderIsoRchFin]

end CompleteIso

/-- When `X` is finite, every element of `RchLattice X` lies in `rchFinSublattice X`. -/
theorem rchFinSublattice_eq_top_of_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hfin : X.Finite) : rchFinSublattice X = ⊤ := by
  classical
  apply le_antisymm le_top
  intro B _
  have hBfin : (B : Set X).Finite := by
    have : Finite X := hfin.to_subtype
    exact Set.toFinite (B : Set X)
  let S : Finset X := hBfin.toFinset
  have hS_sup_mem : S.sup singletonRch ∈ rchFinSublattice X := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      exact (rchFinSublattice X).sup_mem (singletonRch_mem_rchFinSublattice a) ih
  have hS_eq : S.sup singletonRch = B := by
    apply le_antisymm
    · refine Finset.sup_le fun x hx ↦ ?_
      change (singletonRch x : Set X) ⊆ (B : Set X)
      rw [coe_singletonRch, singleton_subset_iff]
      exact hBfin.mem_toFinset.mp hx
    · intro x hx
      have hle : singletonRch x ≤ S.sup singletonRch := Finset.le_sup (hBfin.mem_toFinset.mpr hx)
      exact hle (by change x ∈ (singletonRch x : Set X); rw [coe_singletonRch]; rfl)
  rwa [← hS_eq]

/-- For any finite complete configuration `X`, `chLattice X` is order-isomorphic to
`RchLattice X`. -/
noncomputable def chLatticeOrderIsoRchLattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hfin : X.Finite) (hX : IsCompleteConfig X) :
    chLattice X ≃o RchLattice X :=
  (chLatticeOrderIsoRchFin hX).trans
    { toFun := Subtype.val
      invFun := fun B ↦ ⟨B, (rchFinSublattice_eq_top_of_finite hfin).symm ▸ trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

@[simp]
lemma chLatticeOrderIsoRchLattice_apply_coe {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hfin : X.Finite) (hX : IsCompleteConfig X) (A : chLattice X) :
    ((chLatticeOrderIsoRchLattice hfin hX A : RchLattice X) : Set X) =
      Subtype.val ⁻¹' ((A : ConvexLattice E) : Set E) := by
  simp [chLatticeOrderIsoRchLattice]

@[simp]
lemma chLatticeOrderIsoRchLattice_symm_apply_coe {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hfin : X.Finite) (hX : IsCompleteConfig X) (B : RchLattice X) :
    (((chLatticeOrderIsoRchLattice hfin hX).symm B : ConvexLattice E) : Set E) =
      convexHull ℝ (Subtype.val '' (B : Set X)) := by
  simp [chLatticeOrderIsoRchLattice]

end RelativeLatticeIso

end Papers.arxiv_2407_17210
