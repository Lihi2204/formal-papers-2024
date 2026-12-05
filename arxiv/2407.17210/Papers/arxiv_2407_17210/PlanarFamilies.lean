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
# Planar Configuration Families, Completeness, and Symmetries

Formalization of Section 4 (`\label{DefClasses}` and surrounding discussion) of Carles Cardó,
*Convex hull lattices point generated* (`arXiv:2407.17210v1`): completeness criterion for planar
configurations via `Convex.minimalFace`, canonical models and cardinalities for the five planar
classes $L_n$, $T_n$, $D_{p,q}$, $I_{p,q}$, and $S_6$, parameter symmetries, and
completeness/incompleteness results. (Configuration-equivalence invariance, classification, and
automorphism groups are in `PlanarAut.lean`.)

## Main declarations

* `isCompleteConfig_of_openSegment_inter`, `isCompleteConfig_of_finite_openSegment_inter`:
  open-segment intersection criterion for completeness in `EuclideanPlane`.
* `stdLinear`, `stdTriangular`, `stdDiamond`, `stdSubdiamond`, `stdSporadic`: canonical
  realizations in `EuclideanPlane`, with `stdDiamond 1 1 = stdD11` and `stdSubdiamond 1 1 = stdI11`.
* `IsLinearConfig.finite`, `IsLinearConfig.ncard_eq`, `IsTriangularConfig.finite`,
  `IsTriangularConfig.ncard_eq`, `IsDiamondConfig.finite`, `IsDiamondConfig.ncard_eq`,
  `IsSubdiamondConfig.finite`, `IsSubdiamondConfig.ncard_eq`, `IsSporadicConfig.finite`,
  `IsSporadicConfig.ncard_eq`.
* `IsDiamondConfig.symm`, `IsSubdiamondConfig.symm`: parameter symmetry in `(p, q)`.
* `IsLinearConfig.isCompleteConfig`, `IsTriangularConfig.isCompleteConfig`,
  `IsDiamondConfig.isCompleteConfig`, `IsSporadicConfig.isCompleteConfig`,
  `IsSubdiamondConfig.isCompleteConfig_of_zero`, `IsSubdiamondConfig.not_isCompleteConfig_of_pos`:
  completeness and incompleteness of the planar families.
-/

public section

namespace Papers.arxiv_2407_17210

open Set Filter Topology

/-! ### Open-segment intersection criterion for completeness in the plane -/

section PlaneCompleteness

private lemma extremePoints_sup_subset_union {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : ConvexLattice E) :
    ((A ⊔ B : ConvexLattice E) : Set E).extremePoints ℝ ⊆
      (A : Set E).extremePoints ℝ ∪ (B : Set E).extremePoints ℝ := by
  intro x hx
  rw [coe_sup_convex] at hx
  rcases extremePoints_convexHull_subset hx with hxA | hxB
  · exact Or.inl (inter_extremePoints_subset_extremePoints_of_subset
      (coe_le_coe.mpr (le_sup_left : A ≤ A ⊔ B)) ⟨hxA, by simpa [coe_sup_convex] using hx⟩)
  · exact Or.inr (inter_extremePoints_subset_extremePoints_of_subset
      (coe_le_coe.mpr (le_sup_right : B ≤ A ⊔ B)) ⟨hxB, by simpa [coe_sup_convex] using hx⟩)

private lemma eventually_ray_mem_of_mem_intrinsicInterior
    {G : Set EuclideanPlane} {x v : EuclideanPlane} (hxG : x ∈ intrinsicInterior ℝ G)
    (hray : ∀ t : ℝ, x + t • v ∈ affineSpan ℝ G) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ G := by
  let γ : ℝ → affineSpan ℝ G := fun t ↦ ⟨x + t • v, hray t⟩
  have hcont : Continuous γ :=
    (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk hray
  obtain ⟨x', hx'_int, hx'_eq⟩ := mem_intrinsicInterior.mp hxG
  have hγ0 : γ 0 = x' := Subtype.ext (by simpa [γ, zero_smul, add_zero] using hx'_eq.symm)
  exact hcont.continuousAt.eventually (hγ0 ▸ mem_interior_iff_mem_nhds.mp hx'_int)

private lemma eq_of_mem_convex_of_mem_affineSpan_of_inter_eq_singleton
    {F G : Set EuclideanPlane} {x y : EuclideanPlane} (hF : Convex ℝ F) (hxF : x ∈ F)
    (hyF : y ∈ F) (hxG : x ∈ intrinsicInterior ℝ G) (hFG : F ∩ G = {x})
    (hySpan : y ∈ affineSpan ℝ G) : y = x := by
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

private lemma ray_opp_mem_affineSpan {F : Set EuclideanPlane} {x y : EuclideanPlane}
    (hx : x ∈ F) (hy : y ∈ F) (s : ℝ) : x + s • (x - y) ∈ affineSpan ℝ F := by
  have hline : x + s • (x - y) = AffineMap.lineMap x y (-s) := by
    rw [AffineMap.lineMap_apply_module, sub_neg_eq_add, add_smul, one_smul, neg_smul, smul_sub]
    abel
  rw [hline]
  exact AffineMap.lineMap_mem (-s) (subset_affineSpan ℝ F hx) (subset_affineSpan ℝ F hy)

private lemma minimalFace_inter_eq_singleton_of_mem_extremePoints
    {P Q : Set EuclideanPlane} {x : EuclideanPlane}
    (hP : Convex.IsPolytope P) (hQ : Convex.IsPolytope Q)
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
  let w : EuclideanPlane := x + s • (x - y)
  have hwPQ : w ∈ P ∩ Q :=
    ⟨Convex.minimalFace_subset_self hxP hsF, Convex.minimalFace_subset_self hxQ hsG⟩
  have hx_open : x ∈ openSegment ℝ y w := by
    have h1 : (1 + s) ≠ 0 := by linarith
    refine ⟨s / (1 + s), 1 / (1 + s), div_pos hs0 (by linarith), div_pos zero_lt_one (by linarith),
      by rw [← add_div, add_comm, div_self h1], ?_⟩
    have hc1 : s / (1 + s) - 1 / (1 + s) * s = 0 := by field_simp [h1]; ring
    have hc2 : 1 / (1 + s) + 1 / (1 + s) * s = 1 := by field_simp [h1]
    dsimp [w]; rw [smul_add, smul_smul, smul_sub]
    rw [show (s / (1 + s)) • y + ((1 / (1 + s)) • x +
          ((1 / (1 + s) * s) • x - (1 / (1 + s) * s) • y)) =
        (s / (1 + s) - 1 / (1 + s) * s) • y + (1 / (1 + s) + 1 / (1 + s) * s) • x by
      rw [sub_smul, add_smul]; abel, hc1, hc2, zero_smul, zero_add, one_smul]
  exact hyx (hx.2 ⟨Convex.minimalFace_subset_self hxP hyF,
    Convex.minimalFace_subset_self hxQ hyG⟩ hwPQ hx_open)

private lemma affineSpan_eq_top_of_not_collinear_plane {F : Set EuclideanPlane}
    (hFne : F.Nonempty) (hncol : ¬ Collinear ℝ F) : affineSpan ℝ F = ⊤ := by
  have hgt : 1 < Module.finrank ℝ (vectorSpan ℝ F) :=
    Nat.lt_of_not_ge fun hle ↦ hncol (collinear_iff_finrank_le_one.mpr hle)
  have hle : Module.finrank ℝ (vectorSpan ℝ F) ≤ 2 := by
    simpa using Submodule.finrank_le (vectorSpan ℝ F)
  have h2 : Module.finrank ℝ EuclideanPlane = 2 := by simp
  have hvtop : vectorSpan ℝ F = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  rw [eq_top_iff]; intro p _; obtain ⟨x₀, hx₀⟩ := hFne
  have hdir : (p -ᵥ x₀) ∈ (affineSpan ℝ F).direction := by rw [direction_affineSpan, hvtop]; trivial
  simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ F hx₀)

private lemma mem_of_minimalFace_extremePoints_subsingleton
    {A : ConvexLattice EuclideanPlane} {X : Set EuclideanPlane} {x : EuclideanPlane}
    (hPA : Convex.IsPolytope (A : Set EuclideanPlane)) (hxA : x ∈ (A : Set EuclideanPlane))
    (ihA : (A : Set EuclideanPlane).extremePoints ℝ ⊆ X)
    (hsub : ((A : Set EuclideanPlane).extremePoints ℝ ∩
      Convex.minimalFace (A : Set EuclideanPlane) x).Subsingleton) : x ∈ X := by
  have hFeq := Convex.IsFace.eq_convexHull_extremePoints hPA (Convex.isFace_minimalFace hPA hxA)
  have hxF : x ∈ convexHull ℝ ((A : Set EuclideanPlane).extremePoints ℝ ∩
      Convex.minimalFace (A : Set EuclideanPlane) x) := hFeq ▸ Convex.mem_minimalFace _ x
  have hne : ((A : Set EuclideanPlane).extremePoints ℝ ∩
      Convex.minimalFace (A : Set EuclideanPlane) x).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; rw [hemp, convexHull_empty] at hxF
    exact hxF
  obtain ⟨u, hu⟩ := hne
  rw [hsub.eq_singleton_of_mem hu, convexHull_singleton, mem_singleton_iff] at hxF
  exact hxF ▸ ihA hu.1

private lemma collinear_minimalFace_of_inter_eq_singleton
    {F G : Set EuclideanPlane} {x v₁ v₂ : EuclideanPlane}
    (hGconv : Convex ℝ G) (hxG : x ∈ G) (hv₁ : v₁ ∈ G) (hv₂ : v₂ ∈ G) (hv₁₂ : v₁ ≠ v₂)
    (hFne : F.Nonempty) (hxintF : x ∈ intrinsicInterior ℝ F) (hFG : F ∩ G = {x}) :
    Collinear ℝ F := by
  by_contra hncol
  have hatop : affineSpan ℝ F = ⊤ := affineSpan_eq_top_of_not_collinear_plane hFne hncol
  have h1 := eq_of_mem_convex_of_mem_affineSpan_of_inter_eq_singleton
    hGconv hxG hv₁ hxintF (by rwa [inter_comm]) (hatop ▸ AffineSubspace.mem_top ℝ _ v₁)
  have h2 := eq_of_mem_convex_of_mem_affineSpan_of_inter_eq_singleton
    hGconv hxG hv₂ hxintF (by rwa [inter_comm]) (hatop ▸ AffineSubspace.mem_top ℝ _ v₂)
  exact hv₁₂ (h1.trans h2.symm)

private lemma collinear_minimalFace_openSegment
    {A : Set EuclideanPlane} {x u₁ u₂ : EuclideanPlane}
    (hPA : Convex.IsPolytope A) (hxA : x ∈ A)
    (hu₁ : u₁ ∈ A.extremePoints ℝ ∩ Convex.minimalFace A x)
    (hu₂ : u₂ ∈ A.extremePoints ℝ ∩ Convex.minimalFace A x)
    (hu₁₂ : u₁ ≠ u₂) (hcol : Collinear ℝ (Convex.minimalFace A x)) :
    ∃ p q, p ∈ A.extremePoints ℝ ∧ q ∈ A.extremePoints ℝ ∧ p ≠ q ∧
      Convex.minimalFace A x = segment ℝ p q ∧ x ∈ openSegment ℝ p q := by
  classical
  set F := Convex.minimalFace A x
  have hFA := Convex.isFace_minimalFace hPA hxA
  have hFP : Convex.IsPolytope F := hPA.of_isFace hFA
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  have hv0 : v ≠ 0 := fun h0 ↦ hu₁₂ <| by
    obtain ⟨r₁, hr₁⟩ := hv u₁ hu₁.2; obtain ⟨r₂, hr₂⟩ := hv u₂ hu₂.2
    rw [hr₁, hr₂, h0, smul_zero, smul_zero]
  let getT : EuclideanPlane → ℝ := fun y ↦ if hy : y ∈ F then (hv y hy).choose else 0
  have hgetT {y : EuclideanPlane} (hy : y ∈ F) : y = getT y • v +ᵥ p₀ := by
    dsimp [getT]; split_ifs; exact (hv y hy).choose_spec
  let S : Finset EuclideanPlane := hFP.extremePoints_finite.toFinset
  have hSu₁ : u₁ ∈ S := hFP.extremePoints_finite.mem_toFinset.mpr (hFA.extremePoints_eq ▸ hu₁)
  have hSu₂ : u₂ ∈ S := hFP.extremePoints_finite.mem_toFinset.mpr (hFA.extremePoints_eq ▸ hu₂)
  obtain ⟨p, hpS, hpmin⟩ := S.exists_min_image getT ⟨u₁, hSu₁⟩
  obtain ⟨q, hqS, hqmax⟩ := S.exists_max_image getT ⟨u₁, hSu₁⟩
  have hpF : p ∈ F.extremePoints ℝ := hFP.extremePoints_finite.mem_toFinset.mp hpS
  have hqF : q ∈ F.extremePoints ℝ := hFP.extremePoints_finite.mem_toFinset.mp hqS
  have hmin_lt_max : getT p < getT q := by
    have hne : getT u₁ ≠ getT u₂ := fun h ↦
      hu₁₂ ((hgetT hu₁.2).trans (by rw [h, ← hgetT hu₂.2]))
    rcases lt_or_gt_of_ne hne with hlt | hgt <;>
      linarith [hpmin u₁ hSu₁, hqmax u₁ hSu₁, hpmin u₂ hSu₂, hqmax u₂ hSu₂]
  have hpq : p ≠ q := fun h ↦ hmin_lt_max.ne (by rw [h])
  have hF_eq : F = segment ℝ p q := by
    refine Subset.antisymm ?_
      ((hFA.convex hPA.convex).segment_subset (extremePoints_subset hpF) (extremePoints_subset hqF))
    rw [hFP.convexHull_extremePoints]
    refine convexHull_min (fun y hy ↦ ?_) (convex_segment p q)
    have hyS : y ∈ S := hFP.extremePoints_finite.mem_toFinset.mpr hy
    have hden : 0 < getT q - getT p := sub_pos.mpr hmin_lt_max
    let α := (getT q - getT y) / (getT q - getT p)
    let β := (getT y - getT p) / (getT q - getT p)
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hden.ne']; ring
    have hcomb : α * getT p + β * getT q = getT y := by
      dsimp [α, β]; field_simp [hden.ne']; ring
    refine ⟨α, β, div_nonneg (sub_nonneg.mpr (hqmax y hyS)) hden.le,
      div_nonneg (sub_nonneg.mpr (hpmin y hyS)) hden.le, hαβ, ?_⟩
    nth_rw 1 [hgetT (extremePoints_subset hpF)]
    nth_rw 1 [hgetT (extremePoints_subset hqF)]
    conv_rhs => rw [hgetT (extremePoints_subset hy)]
    simp only [vadd_eq_add]
    calc α • (getT p • v + p₀) + β • (getT q • v + p₀)
        = (α * getT p + β * getT q) • v + (α + β) • p₀ := by
          rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]; abel
      _ = getT y • v + p₀ := by rw [hcomb, hαβ, one_smul]
  have hne_end {r₁ r₂ : EuclideanPlane} (hr₁ : r₁ ∈ F.extremePoints ℝ)
      (hr₂ : r₂ ∈ F.extremePoints ℝ) (hne : r₁ ≠ r₂) : x ≠ r₁ := fun hxr ↦ hne <| by
    have h1 := (Convex.minimalFace_eq_singleton_iff hPA
      (extremePoints_subset (hFA.extremePoints_eq ▸ hr₁).1)).mpr (hFA.extremePoints_eq ▸ hr₁).1
    have hF1 : F = {r₁} := by change Convex.minimalFace A x = {r₁}; rw [hxr, h1]
    exact (mem_singleton_iff.mp (hF1 ▸ extremePoints_subset hr₂)).symm
  refine ⟨p, q, (hFA.extremePoints_eq ▸ hpF).1, (hFA.extremePoints_eq ▸ hqF).1, hpq, hF_eq, ?_⟩
  rw [openSegment_eq_image_lineMap]
  exact Sbtw.mem_image_Ioo ⟨mem_segment_iff_wbtw.mp (hF_eq ▸ Convex.mem_minimalFace A x),
    hne_end hpF hqF hpq, hne_end hqF hpF hpq.symm⟩

/-- Open-segment intersection completeness criterion in `EuclideanPlane`: if whenever
`p₁, q₁, p₂, q₂ ∈ X` (`p₁ ≠ q₁`, `p₂ ≠ q₂`, `¬ Collinear ℝ {p₁, q₁, p₂, q₂}`) any intersection
point `w ∈ openSegment ℝ p₁ q₁ ∩ openSegment ℝ p₂ q₂` belongs to `X`, then `IsCompleteConfig X`. -/
theorem isCompleteConfig_of_openSegment_inter {X : Set EuclideanPlane}
    (hinter : ∀ ⦃p₁ q₁ p₂ q₂ w : EuclideanPlane⦄,
      p₁ ∈ X → q₁ ∈ X → p₂ ∈ X → q₂ ∈ X → p₁ ≠ q₁ → p₂ ≠ q₂ →
      ¬ Collinear ℝ ({p₁, q₁, p₂, q₂} : Set EuclideanPlane) →
      w ∈ openSegment ℝ p₁ q₁ → w ∈ openSegment ℝ p₂ q₂ → w ∈ X) :
    IsCompleteConfig X := by
  have hind : ∀ A : ConvexLattice EuclideanPlane, A ∈ chLattice X →
      (A : Set EuclideanPlane).extremePoints ℝ ⊆ X := by
    intro A hA
    refine chLattice_induction
      (P := fun B ↦ (B : Set EuclideanPlane).extremePoints ℝ ⊆ X) ?_ ?_ ?_ ?_ hA
    · rw [coe_bot_convex, extremePoints_empty]; exact empty_subset X
    · intro x hx
      rw [coe_singletonConvex, extremePoints_singleton, singleton_subset_iff]; exact hx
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
      obtain ⟨p₁, q₁, hp₁A, hq₁A, hpq₁, hFseg, hxF_open⟩ :=
        collinear_minimalFace_openSegment hPA hx.1.1 hu₁ hu₂ hu₁₂ hFcol
      obtain ⟨p₂, q₂, hp₂B, hq₂B, hpq₂, hGseg, hxG_open⟩ :=
        collinear_minimalFace_openSegment hPB hx.1.2 hv₁ hv₂ hv₁₂ hGcol
      have hncol4 : ¬ Collinear ℝ ({p₁, q₁, p₂, q₂} : Set EuclideanPlane) := by
        intro hcol4
        have hFsub : ({p₁, q₁} : Set EuclideanPlane) ⊆ F := by
          dsimp only [F]; rw [hFseg]; rintro z (rfl | rfl) <;>
            [exact left_mem_segment ℝ _ _; exact right_mem_segment ℝ _ _]
        have hGsub : ({p₂, q₂} : Set EuclideanPlane) ⊆ G := by
          dsimp only [G]; rw [hGseg]; rintro z (rfl | rfl) <;>
            [exact left_mem_segment ℝ _ _; exact right_mem_segment ℝ _ _]
        have hspanG := hGcol.affineSpan_eq_of_ne (hGsub (by simp)) (hGsub (by simp)) hpq₂
        have hspan12 := (hcol4.affineSpan_eq_of_ne (by simp) (by simp) hpq₁).trans
          (hcol4.affineSpan_eq_of_ne (by simp) (by simp) hpq₂).symm
        have heq (r : EuclideanPlane) (hr : r ∈ ({p₁, q₁} : Set EuclideanPlane)) : r = x :=
          eq_of_mem_convex_of_mem_affineSpan_of_inter_eq_singleton hFconv
            (Convex.mem_minimalFace _ x) (hFsub hr) hxintG hFG
            (hspanG ▸ hspan12 ▸ subset_affineSpan ℝ _ hr)
        exact hpq₁ ((heq p₁ (by simp)).trans (heq q₁ (by simp)).symm)
      exact hinter (ihA hp₁A) (ihA hq₁A) (ihB hp₂B) (ihB hq₂B) hpq₁ hpq₂ hncol4 hxF_open hxG_open
  rw [isCompleteConfig_iff]
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_configCompletion X)
  rw [mem_configCompletion_iff] at hx
  simpa [coe_singletonConvex, extremePoints_singleton] using hind (singletonConvex x) hx

/-- Finite planar specialization of `isCompleteConfig_of_openSegment_inter`. -/
theorem isCompleteConfig_of_finite_openSegment_inter {X : Set EuclideanPlane}
    (_hfin : X.Finite)
    (hinter : ∀ ⦃p₁ q₁ p₂ q₂ w : EuclideanPlane⦄,
      p₁ ∈ X → q₁ ∈ X → p₂ ∈ X → q₂ ∈ X → p₁ ≠ q₁ → p₂ ≠ q₂ →
      ¬ Collinear ℝ ({p₁, q₁, p₂, q₂} : Set EuclideanPlane) →
      w ∈ openSegment ℝ p₁ q₁ → w ∈ openSegment ℝ p₂ q₂ → w ∈ X) :
    IsCompleteConfig X :=
  isCompleteConfig_of_openSegment_inter hinter

end PlaneCompleteness

/-! ### Canonical models and cardinalities for Section 4 planar families -/

section CanonicalModels

private lemma not_collinear_of_det_ne_zero {a b c : EuclideanPlane}
    (h : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set EuclideanPlane) := by
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (mem_insert _ _)).mp hcol
  obtain ⟨r₁, hr₁⟩ := hv b (by simp); obtain ⟨r₂, hr₂⟩ := hv c (by simp)
  have h10 := congrArg (fun u : EuclideanPlane ↦ u 0) hr₁
  have h11 := congrArg (fun u : EuclideanPlane ↦ u 1) hr₁
  have h20 := congrArg (fun u : EuclideanPlane ↦ u 0) hr₂
  have h21 := congrArg (fun u : EuclideanPlane ↦ u 1) hr₂
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h10 h11 h20 h21
  apply h; rw [h10, h11, h20, h21]; ring

private lemma isStrictCollinearChain_stdAxis (n : ℕ) (offset : ℝ) :
    IsStrictCollinearChain (fun k : Fin n ↦ planePt ((k : ℝ) - offset) 0) := by
  rw [isStrictCollinearChain_iff]
  refine ⟨planePt (-offset) 0, planePt 1 0, fun k ↦ (k : ℝ), ?_,
    fun _ _ h ↦ Nat.cast_lt.mpr h, fun k ↦ PiLp.ext fun m ↦ by
      fin_cases m <;> simp [sub_eq_add_neg, add_comm]⟩
  intro h0
  have h := congrArg (fun u : EuclideanPlane ↦ u 0) h0
  simp only [planePt_apply_zero, PiLp.zero_apply] at h; norm_num at h

/-- Canonical realization of the linear configuration $L_n$: `{(k, 0) | k : Fin n}`. -/
def stdLinear (n : ℕ) : Set EuclideanPlane :=
  range fun k : Fin n ↦ planePt (k : ℝ) 0

lemma stdLinear_def (n : ℕ) :
    stdLinear n = range fun k : Fin n ↦ planePt (k : ℝ) 0 := by rw [stdLinear]

@[simp]
lemma mem_stdLinear_iff {n : ℕ} {p : EuclideanPlane} :
    p ∈ stdLinear n ↔ ∃ k : Fin n, p = planePt (k : ℝ) 0 := by
  rw [stdLinear_def, mem_range]; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

lemma stdLinear_finite (n : ℕ) : (stdLinear n).Finite := by
  rw [stdLinear_def]; exact Set.finite_range _

lemma stdLinear_ncard (n : ℕ) : (stdLinear n).ncard = n := by
  rw [stdLinear_def, Set.ncard_range_of_injective]
  · simp
  · intro i j hij
    have h0 := congrArg (fun u : EuclideanPlane ↦ u 0) hij
    simp only [planePt_apply_zero, Nat.cast_inj] at h0; exact Fin.ext h0

theorem isLinearConfig_stdLinear {n : ℕ} (hn : 0 < n) : IsLinearConfig n (stdLinear n) := by
  rw [isLinearConfig_iff]; refine ⟨hn, stdLinear_finite n, stdLinear_ncard n, ?_⟩
  rw [stdLinear_def]
  exact (by simpa using isStrictCollinearChain_stdAxis n 0 :
    IsStrictCollinearChain fun k : Fin n ↦ planePt (k : ℝ) 0).collinear_range

/-- Canonical realization of the triangular configuration $T_n$: `insert (0, 1) (stdLinear n)`. -/
def stdTriangular (n : ℕ) : Set EuclideanPlane :=
  insert (planePt 0 1) (stdLinear n)

lemma stdTriangular_def (n : ℕ) :
    stdTriangular n = insert (planePt 0 1) (stdLinear n) := by rw [stdTriangular]

@[simp]
lemma mem_stdTriangular_iff {n : ℕ} {p : EuclideanPlane} :
    p ∈ stdTriangular n ↔ p = planePt 0 1 ∨ ∃ k : Fin n, p = planePt (k : ℝ) 0 := by
  rw [stdTriangular_def, mem_insert_iff, mem_stdLinear_iff]

lemma stdTriangular_finite (n : ℕ) : (stdTriangular n).Finite := by
  rw [stdTriangular_def]; exact (stdLinear_finite n).insert _

lemma stdTriangular_ncard (n : ℕ) : (stdTriangular n).ncard = n + 1 := by
  have hnot : planePt 0 1 ∉ stdLinear n := by
    rw [mem_stdLinear_iff]; rintro ⟨k, hk⟩
    have h1 := congrArg (fun u : EuclideanPlane ↦ u 1) hk
    simp only [planePt_apply_one] at h1; norm_num at h1
  rw [stdTriangular_def, Set.ncard_insert_of_notMem hnot (stdLinear_finite n), stdLinear_ncard]

theorem isTriangularConfig_stdTriangular {n : ℕ} (hn : 1 < n) :
    IsTriangularConfig n (stdTriangular n) := by
  rw [isTriangularConfig_iff]
  refine ⟨hn, fun k : Fin n ↦ planePt (k : ℝ) 0, planePt 0 1,
    by simpa using isStrictCollinearChain_stdAxis n 0, fun hcol ↦ ?_, rfl⟩
  exact not_collinear_of_det_ne_zero (a := planePt 0 0) (b := planePt 1 0) (c := planePt 0 1)
    (by simp) (hcol.subset (by
      rintro p (rfl | rfl | rfl)
      · exact Or.inr ⟨⟨0, by omega⟩, by simp⟩
      · exact Or.inr ⟨⟨1, by omega⟩, by simp⟩
      · exact Or.inl rfl))

/-- Canonical realization of the diamond configuration $D_{p,q}$: axis `(i - p, 0)` for
`i : Fin (p + q + 1)` together with star points `(0, 1)` and `(0, -1)`. -/
def stdDiamond (p q : ℕ) : Set EuclideanPlane :=
  insert (planePt 0 1)
    (insert (planePt 0 (-1)) (range fun i : Fin (p + q + 1) ↦ planePt ((i : ℝ) - p) 0))

lemma stdDiamond_def (p q : ℕ) :
    stdDiamond p q =
      insert (planePt 0 1)
        (insert (planePt 0 (-1)) (range fun i : Fin (p + q + 1) ↦ planePt ((i : ℝ) - p) 0)) := by
  rw [stdDiamond]

@[simp]
lemma mem_stdDiamond_iff {p q : ℕ} {x : EuclideanPlane} :
    x ∈ stdDiamond p q ↔
      x = planePt 0 1 ∨ x = planePt 0 (-1) ∨
        ∃ i : Fin (p + q + 1), x = planePt ((i : ℝ) - p) 0 := by
  rw [stdDiamond_def, mem_insert_iff, mem_insert_iff, mem_range]; simp only [eq_comm (b := x)]

lemma stdDiamond_one_one_eq_stdD11 : stdDiamond 1 1 = stdD11 := by
  rw [stdDiamond_def, stdD11_def]; ext x; simp only [mem_insert_iff, mem_singleton_iff, mem_range]
  constructor
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · fin_cases i <;> [exact Or.inl (by simp); exact Or.inr (Or.inl (by simp));
        exact Or.inr (Or.inr (Or.inl (by simp; norm_num)))]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr ⟨0, by simp⟩)
    · exact Or.inr (Or.inr ⟨1, by simp⟩)
    · exact Or.inr (Or.inr ⟨2, by simp; norm_num⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

lemma stdDiamond_finite (p q : ℕ) : (stdDiamond p q).Finite := by
  rw [stdDiamond_def]; exact ((Set.finite_range _).insert _).insert _

lemma stdDiamond_ncard (p q : ℕ) : (stdDiamond p q).ncard = p + q + 3 := by
  let axis : Set EuclideanPlane := range fun i : Fin (p + q + 1) ↦ planePt ((i : ℝ) - p) 0
  have haxis_card : axis.ncard = p + q + 1 := by
    rw [Set.ncard_range_of_injective (fun i j hij ↦ by
      have h0 := congrArg (fun u : EuclideanPlane ↦ u 0) hij
      simp only [planePt_apply_zero] at h0
      exact Fin.ext (Nat.cast_injective (by linarith : (i : ℝ) = j))), Nat.card_fin]
  have hy_not (y : ℝ) (hy : y ≠ 0) : planePt 0 y ∉ axis := by
    rintro ⟨i, hi⟩
    have h1 := congrArg (fun u : EuclideanPlane ↦ u 1) hi
    simp only [planePt_apply_one] at h1; exact hy h1.symm
  have hp1_not : planePt 0 1 ∉ insert (planePt 0 (-1)) axis := by
    rintro (h | h)
    · have h1 := congrArg (fun u : EuclideanPlane ↦ u 1) h
      simp only [planePt_apply_one] at h1; norm_num at h1
    · exact hy_not 1 one_ne_zero h
  rw [stdDiamond_def, Set.ncard_insert_of_notMem hp1_not ((Set.finite_range _).insert _),
    Set.ncard_insert_of_notMem (hy_not (-1) (by norm_num)) (Set.finite_range _), haxis_card]

theorem isDiamondConfigWithCenter_stdDiamond {p q : ℕ}
    (hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ))) :
    IsDiamondConfigWithCenter p q (stdDiamond p q) (planePt 0 0) := by
  have hpq2 : 2 ≤ p + q := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
  have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : 0 < p + q)
  have hnc (y : ℝ) (hy : y ≠ 0) :
      ¬ Collinear ℝ (insert (planePt 0 y)
        (range fun i : Fin (p + q + 1) ↦ planePt ((i : ℝ) - p) 0)) := fun hcol ↦
    not_collinear_of_det_ne_zero (a := planePt (-(p : ℝ)) 0)
      (b := planePt (q : ℝ) 0) (c := planePt 0 y)
      (by simp only [planePt_apply_zero, planePt_apply_one]; intro h
          exact (mul_eq_zero.mp (by linarith : ((p : ℝ) + q) * y = 0)).elim hpq_pos.ne' hy)
      (hcol.subset <| by
        rintro x (rfl | rfl | rfl)
        · exact Or.inr ⟨⟨0, by omega⟩, by simp⟩
        · exact Or.inr ⟨⟨p + q, by omega⟩, by simp [Nat.cast_add]⟩
        · exact Or.inl rfl)
  rw [isDiamondConfigWithCenter_iff]
  refine ⟨hpq, fun i : Fin (p + q + 1) ↦ planePt ((i : ℝ) - p) 0, planePt 0 1,
    planePt 0 (-1), isStrictCollinearChain_stdAxis (p + q + 1) p, by simp, hnc 1 one_ne_zero,
    hnc (-1) (by norm_num), ?_, rfl⟩
  ext w; simp only [mem_inter_iff, segment_eq_image, mem_image, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, _, rfl⟩, ⟨s, _, hws⟩⟩
    have h1 := congrArg (fun u : EuclideanPlane ↦ u 1) hws
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_one] at h1
    have ht : t = 1 / 2 := by linarith
    apply PiLp.ext; intro k; fin_cases k <;> simp [ht]; norm_num
  · rintro rfl
    refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      PiLp.ext fun k ↦ by fin_cases k <;> simp; norm_num⟩,
      ⟨(p : ℝ) / ((p : ℝ) + (q : ℝ)), ⟨div_nonneg (Nat.cast_nonneg p) hpq_pos.le,
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) hpq_pos.le⟩,
      PiLp.ext fun k ↦ by
        fin_cases k
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
            planePt_apply_zero, Nat.cast_zero, Nat.cast_add, zero_sub, add_sub_cancel_left]
          field_simp [hpq_pos.ne']; ring
        · simp⟩⟩

theorem isDiamondConfig_stdDiamond {p q : ℕ}
    (hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ))) :
    IsDiamondConfig p q (stdDiamond p q) := by
  rw [isDiamondConfig_iff]; exact ⟨planePt 0 0, isDiamondConfigWithCenter_stdDiamond hpq⟩

/-- Canonical realization of the subdiamond configuration $I_{p,q} = D_{p,q} \setminus \{(0, 0)\}$.
-/
def stdSubdiamond (p q : ℕ) : Set EuclideanPlane := stdDiamond p q \ {planePt 0 0}

lemma stdSubdiamond_def (p q : ℕ) :
    stdSubdiamond p q = stdDiamond p q \ {planePt 0 0} := by rw [stdSubdiamond]

@[simp]
lemma mem_stdSubdiamond_iff {p q : ℕ} {x : EuclideanPlane} :
    x ∈ stdSubdiamond p q ↔ x ∈ stdDiamond p q ∧ x ≠ planePt 0 0 := by
  rw [stdSubdiamond_def, Set.mem_sdiff, mem_singleton_iff]

lemma stdSubdiamond_one_one_eq_stdI11 : stdSubdiamond 1 1 = stdI11 := by
  rw [stdSubdiamond_def, stdDiamond_one_one_eq_stdD11, stdI11_eq_stdD11_sdiff]

lemma stdSubdiamond_finite (p q : ℕ) : (stdSubdiamond p q).Finite :=
  (stdDiamond_finite p q).subset sdiff_subset

lemma stdSubdiamond_ncard (p q : ℕ) : (stdSubdiamond p q).ncard = p + q + 2 := by
  have h0 : planePt 0 0 ∈ stdDiamond p q := by
    rw [mem_stdDiamond_iff]; exact Or.inr (Or.inr ⟨⟨p, by omega⟩, by simp⟩)
  rw [stdSubdiamond_def, Set.ncard_sdiff_singleton_of_mem h0, stdDiamond_ncard]; omega

theorem isSubdiamondConfig_stdSubdiamond {p q : ℕ}
    (hpq : (p, q) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ))) :
    IsSubdiamondConfig p q (stdSubdiamond p q) := by
  rw [isSubdiamondConfig_iff]
  exact ⟨stdDiamond p q, planePt 0 0, isDiamondConfigWithCenter_stdDiamond hpq, rfl⟩

/-- Canonical integer-coordinate realization of the sporadic six-point configuration $S_6$:
`{(0,0), (7,0), (0,7), (1,2), (4,1), (2,4)}`. -/
def stdSporadic : Set EuclideanPlane :=
  {planePt 0 0, planePt 7 0, planePt 0 7, planePt 1 2, planePt 4 1, planePt 2 4}

lemma stdSporadic_def :
    stdSporadic =
      {planePt 0 0, planePt 7 0, planePt 0 7, planePt 1 2, planePt 4 1, planePt 2 4} := by
  rw [stdSporadic]

private def stdSporadicPt : Fin 6 → EuclideanPlane
  | 0 => planePt 0 0 | 1 => planePt 7 0 | 2 => planePt 0 7
  | 3 => planePt 1 2 | 4 => planePt 4 1 | 5 => planePt 2 4

private def stdSporadicZ : Fin 6 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (7, 0) | 2 => (0, 7)
  | 3 => (1, 2) | 4 => (4, 1) | 5 => (2, 4)

private lemma stdSporadicZ_col_finset :
    ∀ T ∈ (Finset.univ : Finset (Fin 6)).powerset, 3 ≤ T.card →
      (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ j → j ≠ k → i ≠ k →
        ((stdSporadicZ j).1 - (stdSporadicZ i).1) * ((stdSporadicZ k).2 - (stdSporadicZ i).2) -
          ((stdSporadicZ j).2 - (stdSporadicZ i).2) *
            ((stdSporadicZ k).1 - (stdSporadicZ i).1) = 0) →
      T = {0, 3, 5} ∨ T = {1, 4, 3} ∨ T = {2, 5, 4} := by decide

private lemma stdSporadicPt_coords (i : Fin 6) :
    stdSporadicPt i 0 = ((stdSporadicZ i).1 : ℝ) ∧
      stdSporadicPt i 1 = ((stdSporadicZ i).2 : ℝ) := by
  fin_cases i <;> simp [stdSporadicPt, stdSporadicZ]

private lemma stdSporadicPt_inj : Function.Injective stdSporadicPt := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [stdSporadicPt, planePt_ext_iff] at hij ⊢

private lemma stdSporadic_range_eq : range stdSporadicPt = stdSporadic := by
  rw [stdSporadic_def]; ext p; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [stdSporadicPt] at hi <;> simp [hi], ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
            exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩

lemma stdSporadic_finite : stdSporadic.Finite := by rw [stdSporadic_def]; simp

lemma stdSporadic_ncard : stdSporadic.ncard = 6 := by
  rw [← stdSporadic_range_eq, Set.ncard_range_of_injective stdSporadicPt_inj, Nat.card_fin]

theorem isSporadicConfig_stdSporadic : IsSporadicConfig stdSporadic := by
  classical
  have hmid {u v w : EuclideanPlane} (hne : u ≠ w)
      (h : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w = v) : Sbtw ℝ u v w :=
    sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
      rw [AffineMap.lineMap_apply_module, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]; exact h⟩,
      hne⟩
  rw [isSporadicConfig_iff]
  refine ⟨planePt 0 0, planePt 7 0, planePt 0 7, planePt 1 2, planePt 4 1, planePt 2 4,
    by simp [planePt_ext_iff], stdSporadic_def, ?_, ?_, ?_, ?_⟩
  · exact hmid (by simp [planePt_ext_iff])
      (PiLp.ext fun k ↦ by fin_cases k <;> simp; norm_num)
  · exact hmid (by simp [planePt_ext_iff])
      (PiLp.ext fun k ↦ by fin_cases k <;> simp; norm_num)
  · exact hmid (by simp [planePt_ext_iff])
      (PiLp.ext fun k ↦ by fin_cases k <;> simp; all_goals norm_num)
  · intro S hSX hcard hcol
    let T : Finset (Fin 6) := Finset.univ.filter fun i ↦ stdSporadicPt i ∈ S
    have hS_img : S = stdSporadicPt '' (T : Set (Fin 6)) := by
      ext p; simp only [mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T]
      exact ⟨fun hp ↦ by obtain ⟨i, rfl⟩ := stdSporadic_range_eq ▸ hSX hp; exact ⟨i, hp, rfl⟩,
        fun ⟨i, hi, hip⟩ ↦ hip ▸ hi⟩
    have hTcard : 3 ≤ T.card := by
      rw [hS_img, stdSporadicPt_inj.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard] at hcard
      exact_mod_cast hcard
    have hdet : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i ≠ j → j ≠ k → i ≠ k →
        ((stdSporadicZ j).1 - (stdSporadicZ i).1) * ((stdSporadicZ k).2 - (stdSporadicZ i).2) -
          ((stdSporadicZ j).2 - (stdSporadicZ i).2) *
            ((stdSporadicZ k).1 - (stdSporadicZ i).1) = 0 := by
      intro i hi j hj k hk _ _ _
      have hiS := (Finset.mem_filter.mp hi).2; have hjS := (Finset.mem_filter.mp hj).2
      have hkS := (Finset.mem_filter.mp hk).2
      apply Int.cast_injective (α := ℝ); push_cast
      rw [← (stdSporadicPt_coords i).1, ← (stdSporadicPt_coords i).2,
        ← (stdSporadicPt_coords j).1, ← (stdSporadicPt_coords j).2,
        ← (stdSporadicPt_coords k).1, ← (stdSporadicPt_coords k).2]
      by_contra hne
      exact not_collinear_of_det_ne_zero hne
        (hcol.subset (by rintro w (rfl | rfl | rfl) <;> assumption))
    rcases stdSporadicZ_col_finset T (Finset.mem_powerset.mpr (Finset.subset_univ T))
      hTcard hdet with hT | hT | hT <;> rw [hT] at hS_img
    · left; simpa [stdSporadicPt, image_insert_eq] using hS_img
    · right; left; simpa [stdSporadicPt, image_insert_eq] using hS_img
    · right; right; simpa [stdSporadicPt, image_insert_eq] using hS_img

lemma IsLinearConfig.finite {n : ℕ} {X : Set EuclideanPlane} (h : IsLinearConfig n X) :
    X.Finite := by rw [isLinearConfig_iff] at h; exact h.2.1

lemma IsLinearConfig.ncard_eq {n : ℕ} {X : Set EuclideanPlane} (h : IsLinearConfig n X) :
    X.ncard = n := by rw [isLinearConfig_iff] at h; exact h.2.2.1

lemma IsTriangularConfig.finite {n : ℕ} {X : Set EuclideanPlane} (h : IsTriangularConfig n X) :
    X.Finite := by
  rw [isTriangularConfig_iff] at h; rcases h with ⟨_, a, s, _, _, rfl⟩
  exact (Set.finite_range a).insert s

lemma IsTriangularConfig.ncard_eq {n : ℕ} {X : Set EuclideanPlane} (h : IsTriangularConfig n X) :
    X.ncard = n + 1 := by
  rw [isTriangularConfig_iff] at h; rcases h with ⟨_, a, s, ha, hncol, rfl⟩
  have hs_not : s ∉ range a := fun hs ↦ hncol (ha.collinear_range.subset (by
    rintro p (rfl | hp) <;> assumption))
  rw [Set.ncard_insert_of_notMem hs_not (Set.finite_range a),
    Set.ncard_range_of_injective ha.injective, Nat.card_fin]

lemma IsDiamondConfigWithCenter.finite {p q : ℕ} {X : Set EuclideanPlane} {c : EuclideanPlane}
    (h : IsDiamondConfigWithCenter p q X c) : X.Finite := by
  rw [isDiamondConfigWithCenter_iff] at h; rcases h with ⟨_, z, s, s', _, _, _, _, _, rfl⟩
  exact ((Set.finite_range z).insert s').insert s

lemma IsDiamondConfig.finite {p q : ℕ} {X : Set EuclideanPlane} (h : IsDiamondConfig p q X) :
    X.Finite := by rw [isDiamondConfig_iff] at h; exact h.choose_spec.finite

lemma IsDiamondConfigWithCenter.ncard_eq {p q : ℕ} {X : Set EuclideanPlane} {c : EuclideanPlane}
    (h : IsDiamondConfigWithCenter p q X c) : X.ncard = p + q + 3 := by
  rw [isDiamondConfigWithCenter_iff] at h
  rcases h with ⟨hpq, z, s, s', hz, hc, hs, hs', hinter, rfl⟩
  have hpq2 : 2 ≤ p + q := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
  have hs_not : s ∉ range z := fun hm ↦
    hs (hz.collinear_range.subset (by rintro u (rfl | hu) <;> assumption))
  have hs'_not : s' ∉ range z := fun hm ↦
    hs' (hz.collinear_range.subset (by rintro u (rfl | hu) <;> assumption))
  have hss' : s ≠ s' := by
    rintro rfl; have hc_mem := hinter.symm ▸ mem_singleton c
    rw [segment_same, mem_inter_iff, mem_singleton_iff] at hc_mem
    exact hs_not (hc_mem.1 ▸ hc ▸ ⟨⟨p, by omega⟩, rfl⟩)
  have hs_not' : s ∉ insert s' (range z) := by
    rintro (rfl | hm) <;> [exact hss' rfl; exact hs_not hm]
  rw [Set.ncard_insert_of_notMem hs_not' ((Set.finite_range z).insert s'),
    Set.ncard_insert_of_notMem hs'_not (Set.finite_range z),
    Set.ncard_range_of_injective hz.injective, Nat.card_fin]

lemma IsDiamondConfig.ncard_eq {p q : ℕ} {X : Set EuclideanPlane} (h : IsDiamondConfig p q X) :
    X.ncard = p + q + 3 := by rw [isDiamondConfig_iff] at h; exact h.choose_spec.ncard_eq

lemma IsSubdiamondConfig.finite {p q : ℕ} {X : Set EuclideanPlane}
    (h : IsSubdiamondConfig p q X) : X.Finite := by
  rw [isSubdiamondConfig_iff] at h; rcases h with ⟨D, c, hD, rfl⟩
  exact hD.finite.subset sdiff_subset

lemma IsSubdiamondConfig.ncard_eq {p q : ℕ} {X : Set EuclideanPlane}
    (h : IsSubdiamondConfig p q X) : X.ncard = p + q + 2 := by
  rw [isSubdiamondConfig_iff] at h; rcases h with ⟨D, c, hD, rfl⟩
  have hcD : c ∈ D := by
    rw [isDiamondConfigWithCenter_iff] at hD; rcases hD with ⟨_, z, s, s', _, rfl, _, _, _, rfl⟩
    exact Or.inr (Or.inr ⟨⟨p, by omega⟩, rfl⟩)
  rw [Set.ncard_sdiff_singleton_of_mem hcD, hD.ncard_eq]; omega

lemma IsSporadicConfig.finite {X : Set EuclideanPlane} (h : IsSporadicConfig X) : X.Finite := by
  rw [isSporadicConfig_iff] at h; rcases h with ⟨a, b, c, a', b', c', _, rfl, _⟩; simp

lemma IsSporadicConfig.ncard_eq {X : Set EuclideanPlane} (h : IsSporadicConfig X) :
    X.ncard = 6 := by
  rw [isSporadicConfig_iff] at h; rcases h with ⟨a, b, c, a', b', c', hnodup, rfl, _⟩
  have heq : ({a, b, c, a', b', c'} : Set EuclideanPlane) =
      ([a, b, c, a', b', c'].toFinset : Set EuclideanPlane) := by ext x; simp
  rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]; rfl

end CanonicalModels

/-! ### Shared planar geometry and strict-chain helpers -/

section PlaneGeometryHelpers

/-- 2D cross-product linear functional `u ↦ v₀ u₁ - v₁ u₀`. -/
def perpLin (v : EuclideanPlane) : EuclideanPlane →ₗ[ℝ] ℝ where
  toFun u := v 0 * u 1 - v 1 * u 0
  map_add' u₁ u₂ := by simp only [PiLp.add_apply]; ring
  map_smul' r u := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma perpLin_def (v : EuclideanPlane) :
    perpLin v =
      { toFun := fun u ↦ v 0 * u 1 - v 1 * u 0
        map_add' := fun u₁ u₂ ↦ by simp only [PiLp.add_apply]; ring
        map_smul' := fun r u ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } := by
  rw [perpLin]

@[simp]
lemma perpLin_apply (v u : EuclideanPlane) : perpLin v u = v 0 * u 1 - v 1 * u 0 := by
  rw [perpLin_def]; rfl

lemma perpLin_self (v : EuclideanPlane) : perpLin v v = 0 := by
  rw [perpLin_apply]; ring

lemma perpLin_eq_zero_iff {v u : EuclideanPlane} (hv : v ≠ 0) :
    perpLin v u = 0 ↔ ∃ r : ℝ, u = r • v := by
  constructor
  · intro h; rw [perpLin_apply] at h
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hv (PiLp.ext fun k ↦ by fin_cases k <;> simp [Fin.isValue, h0.1, h0.2])
    rcases hv01 with hv0 | hv1
    · refine ⟨u 0 / v 0, PiLp.ext fun k ↦ ?_⟩
      fin_cases k <;> [change u 0 = (u 0 / v 0) * v 0; change u 1 = (u 0 / v 0) * v 1] <;>
        [field_simp [hv0]; (field_simp [hv0]; linarith)]
    · refine ⟨u 1 / v 1, PiLp.ext fun k ↦ ?_⟩
      fin_cases k <;> [change u 0 = (u 1 / v 1) * v 0; change u 1 = (u 1 / v 1) * v 1] <;>
        [(field_simp [hv1]; linarith); field_simp [hv1]]
  · rintro ⟨r, rfl⟩; rw [map_smul, perpLin_self, smul_zero]

lemma mem_affineSpan_pair_iff_perpLin {p q x : EuclideanPlane} (hpq : p ≠ q) :
    x ∈ affineSpan ℝ ({p, q} : Set EuclideanPlane) ↔ perpLin (q - p) (x - p) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    have hsub : AffineMap.lineMap p q r - p = r • (q - p) := by
      rw [AffineMap.lineMap_apply_module, sub_smul, one_smul, smul_sub]; abel
    rw [hsub, map_smul, perpLin_self, smul_zero]
  · intro h; obtain ⟨r, hr⟩ := (perpLin_eq_zero_iff (sub_ne_zero.mpr hpq.symm)).mp h
    refine ⟨r, ?_⟩; rw [AffineMap.lineMap_apply_module]
    have h1 : (1 - r) • p + r • q = p + r • (q - p) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [h1, ← hr, add_sub_cancel]

lemma collinear_insert_pair_iff {p q x : EuclideanPlane} (hpq : p ≠ q) :
    Collinear ℝ ({p, q, x} : Set EuclideanPlane) ↔ perpLin (q - p) (x - p) = 0 := by
  rw [← mem_affineSpan_pair_iff_perpLin hpq]
  exact ⟨fun h ↦ h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq,
    fun h ↦ (collinear_insert_of_mem_affineSpan_pair h).subset
      (by rintro z (rfl | rfl | rfl) <;> simp)⟩

lemma line_coord_unique {E : Type*} [AddCommGroup E] [Module ℝ E] [NoZeroSMulDivisors ℝ E]
    {p₀ v : E} (hv : v ≠ 0) {t₁ t₂ : ℝ} (h : p₀ + t₁ • v = p₀ + t₂ • v) : t₁ = t₂ := by
  have hsub : (t₁ - t₂) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel h
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)

lemma sbtw_line_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [NoZeroSMulDivisors ℝ E]
    {p₀ v : E} (hv : v ≠ 0) {a b c : ℝ} :
    Sbtw ℝ (p₀ + a • v) (p₀ + b • v) (p₀ + c • v) ↔ (a < b ∧ b < c) ∨ (c < b ∧ b < a) := by
  have hlin (s : ℝ) : (1 - s) • (p₀ + a • v) + s • (p₀ + c • v) =
      p₀ + ((1 - s) * a + s * c) • v := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul,
      sub_add_cancel, one_smul]
  rw [sbtw_iff_mem_image_Ioo_and_ne]
  constructor
  · rintro ⟨⟨s, ⟨hs0, hs1⟩, hs⟩, hne⟩
    have hac : a ≠ c := fun h ↦ hne (by rw [h])
    rw [AffineMap.lineMap_apply_module, hlin s] at hs
    have hb := line_coord_unique hv hs
    rcases lt_or_gt_of_ne hac with hlt | hgt <;>
      [exact Or.inl ⟨by nlinarith, by nlinarith⟩; exact Or.inr ⟨by nlinarith, by nlinarith⟩]
  · intro h; have hne : a ≠ c := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    refine ⟨⟨(b - a) / (c - a), ⟨?_, ?_⟩, ?_⟩, fun heq ↦ hne (line_coord_unique hv heq)⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact div_pos (sub_pos.mpr h1) (sub_pos.mpr (h1.trans h2));
         exact div_pos_of_neg_of_neg (sub_neg.mpr h2) (sub_neg.mpr (h1.trans h2))]
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact (div_lt_one (by linarith)).mpr (by linarith);
         (rw [← neg_div_neg_eq]; exact (div_lt_one (by linarith)).mpr (by linarith))]
    · rw [AffineMap.lineMap_apply_module, hlin]; congr 2
      field_simp [sub_ne_zero.mpr hne.symm]; ring

lemma sbtw_of_strictMono_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    [NoZeroSMulDivisors ℝ E] {n : ℕ} {p₀ v : E} (hv : v ≠ 0) {t : Fin n → ℝ}
    (ht : StrictMono t) {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    Sbtw ℝ (p₀ + t i • v) (p₀ + t j • v) (p₀ + t k • v) :=
  (sbtw_line_iff hv).mpr (Or.inl ⟨ht hij, ht hjk⟩)

lemma collinear_of_mem_openSegment_inter_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b d w : E} (hw₁ : w ∈ openSegment ℝ a b) (hw₂ : w ∈ openSegment ℝ a d) :
    Collinear ℝ ({a, b, d} : Set E) := by
  rw [openSegment_eq_image'] at hw₁ hw₂
  obtain ⟨t₁, ⟨_, _⟩, ht₁⟩ := hw₁; obtain ⟨t₂, ⟨ht₂0, _⟩, ht₂⟩ := hw₂
  have hsmul : t₁ • (b - a) = t₂ • (d - a) := add_left_cancel (ht₁.trans ht₂.symm)
  have hd : d = a + (t₁ / t₂) • (b - a) := by
    have h1 : d - a = (t₁ / t₂) • (b - a) := by
      rw [div_eq_mul_inv, mul_comm, mul_smul, hsmul, inv_smul_smul₀ ht₂0.ne']
    rw [← h1]; abel
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨a, b - a, fun x hx ↦ ?_⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · exact ⟨t₁ / t₂, by simpa [vadd_eq_add, add_comm] using hd⟩

lemma collinear_affineSpan_pair {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    Collinear ℝ (affineSpan ℝ ({a, b} : Set E) : Set E) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨a, b - a, fun u hu ↦ ?_⟩
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hu
  exact ⟨r, by rw [AffineMap.lineMap_apply_module, vadd_eq_add, sub_smul, one_smul, smul_sub]; abel⟩

end PlaneGeometryHelpers

/-! ### Parameter symmetries (Section 4) -/

section Symmetries

lemma IsDiamondConfigWithCenter.symm {p q : ℕ} {X : Set EuclideanPlane} {c : EuclideanPlane}
    (h : IsDiamondConfigWithCenter p q X c) : IsDiamondConfigWithCenter q p X c := by
  rw [isDiamondConfigWithCenter_iff] at h ⊢
  rcases h with ⟨hpq, z, s, s', hz, hc, hs, hs', hinter, rfl⟩
  have hpq' : (q, p) ∉ ({(0, 0), (1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq ⊢
    exact ⟨fun ⟨h1, h2⟩ ↦ hpq.1 ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ hpq.2.2 ⟨h2, h1⟩,
      fun ⟨h1, h2⟩ ↦ hpq.2.1 ⟨h2, h1⟩⟩
  let z' : Fin (q + p + 1) → EuclideanPlane := fun i ↦ z ⟨p + q - i.1, by omega⟩
  have hz'_range : range z' = range z := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨p + q - j.1, by omega⟩, by simp [z', Nat.sub_sub_self (by omega : j.1 ≤ p + q)]⟩
  refine ⟨hpq', z', s, s', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isStrictCollinearChain_iff] at hz ⊢; obtain ⟨p₀, v, t, hv, ht, hz_eq⟩ := hz
    refine ⟨p₀, -v, fun i ↦ -t ⟨p + q - i.1, by omega⟩, neg_ne_zero.mpr hv,
      fun _ _ hij ↦ neg_lt_neg (ht (Fin.mk_lt_mk.mpr (by omega))), fun i ↦ ?_⟩
    simp only [z', smul_neg, neg_smul, neg_neg]; exact hz_eq _
  · simpa [z', Nat.add_sub_cancel] using hc
  · rwa [hz'_range]
  · rwa [hz'_range]
  · have h0 : z' ⟨0, by omega⟩ = z ⟨p + q, by omega⟩ := by simp [z']
    have h1 : z' ⟨q + p, by omega⟩ = z ⟨0, by omega⟩ := by
      simp [z', Nat.sub_eq_zero_of_le (by omega : p + q ≤ q + p)]
    rw [h0, h1, segment_symm ℝ (z _) (z _)]; exact hinter
  · rw [hz'_range]

lemma IsDiamondConfig.symm {p q : ℕ} {X : Set EuclideanPlane} (h : IsDiamondConfig p q X) :
    IsDiamondConfig q p X := by
  rw [isDiamondConfig_iff] at h ⊢; exact let ⟨c, hc⟩ := h; ⟨c, hc.symm⟩

lemma IsSubdiamondConfig.symm {p q : ℕ} {X : Set EuclideanPlane} (h : IsSubdiamondConfig p q X) :
    IsSubdiamondConfig q p X := by
  rw [isSubdiamondConfig_iff] at h ⊢; rcases h with ⟨D, c, hD, rfl⟩; exact ⟨D, c, hD.symm, rfl⟩

end Symmetries

/-! ### Completeness and incompleteness results (Section 4) -/

section CompletenessResults

private lemma linear_openSegment_eval {φ : EuclideanPlane →ₗ[ℝ] ℝ} {x₀ a b y : EuclideanPlane}
    (hy : y ∈ openSegment ℝ a b) :
    ∃ t ∈ Ioo (0 : ℝ) 1, φ (y - x₀) = (1 - t) * φ (a - x₀) + t * φ (b - x₀) := by
  obtain ⟨t, ht, rfl⟩ := (openSegment_eq_image ℝ a b).subset hy
  refine ⟨t, ht, ?_⟩
  have hsub : (1 - t) • a + t • b - x₀ = (1 - t) • (a - x₀) + t • (b - x₀) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, sub_add_cancel, one_smul]
  simp only [hsub, map_add, map_smul, smul_eq_mul]

private lemma not_collinear_four_of_share_endpoint {p₁ q₁ p₂ q₂ w u : EuclideanPlane}
    (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂)
    (hncol4 : ¬ Collinear ℝ ({p₁, q₁, p₂, q₂} : Set EuclideanPlane))
    (hw₁ : w ∈ openSegment ℝ p₁ q₁) (hw₂ : w ∈ openSegment ℝ p₂ q₂)
    (h1 : p₁ = u ∨ q₁ = u) (h2 : p₂ = u ∨ q₂ = u) : False := by
  have hw1' : w ∈ openSegment ℝ u (if p₁ = u then q₁ else p₁) := by
    rcases h1 with rfl | rfl
    · simpa using hw₁
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq₁]; rwa [openSegment_symm]
  have hw2' : w ∈ openSegment ℝ u (if p₂ = u then q₂ else p₂) := by
    rcases h2 with rfl | rfl
    · simpa using hw₂
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq₂]; rwa [openSegment_symm]
  refine hncol4 ((collinear_of_mem_openSegment_inter_left hw1' hw2').subset ?_)
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    · rintro x (rfl | rfl | rfl | rfl) <;> simp [hpq₁, hpq₁.symm, hpq₂, hpq₂.symm]

theorem IsLinearConfig.isCompleteConfig {n : ℕ} {X : Set EuclideanPlane}
    (h : IsLinearConfig n X) : IsCompleteConfig X := by
  refine isCompleteConfig_of_finite_openSegment_inter h.finite ?_
  intro p₁ q₁ p₂ q₂ _ hp₁ hq₁ hp₂ hq₂ _ _ hncol _ _
  rw [isLinearConfig_iff] at h
  exact absurd (h.2.2.2.subset (by rintro z (rfl | rfl | rfl | rfl) <;> assumption)) hncol

theorem IsTriangularConfig.isCompleteConfig {n : ℕ} {X : Set EuclideanPlane}
    (h : IsTriangularConfig n X) : IsCompleteConfig X := by
  refine isCompleteConfig_of_finite_openSegment_inter h.finite ?_
  rw [isTriangularConfig_iff] at h; rcases h with ⟨hn, a, s, ha, hncol, rfl⟩
  let a₀ := a ⟨0, by omega⟩; let a₁ := a ⟨1, by omega⟩
  let ℓ := perpLin (a₁ - a₀); let φ : EuclideanPlane → ℝ := fun u ↦ ℓ (u - a₀)
  have ha01 : a₀ ≠ a₁ := fun heq ↦ absurd (ha.injective heq) (by simp)
  have hsp := (ha.collinear_range.affineSpan_eq_of_ne ⟨⟨0, by omega⟩, rfl⟩
    ⟨⟨1, by omega⟩, rfl⟩ ha01).symm
  have hφ_axis : ∀ u ∈ range a, φ u = 0 := fun u hu ↦
    (mem_affineSpan_pair_iff_perpLin ha01).mp (hsp ▸ subset_affineSpan ℝ _ hu)
  have hφ_s : φ s ≠ 0 := fun h0 ↦ hncol <|
    (collinear_affineSpan_pair a₀ a₁).subset fun u hu ↦ by
      rcases hu with rfl | hu
      · exact (mem_affineSpan_pair_iff_perpLin ha01).mpr h0
      · exact hsp ▸ subset_affineSpan ℝ _ hu
  intro p₁ q₁ p₂ q₂ w hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hncol4 hw₁ hw₂
  have hstar {p q : EuclideanPlane} (hp : p ∈ insert s (range a)) (hq : q ∈ insert s (range a))
      (hpq : p ≠ q) (hw : w ∈ openSegment ℝ p q) :
      (p ∈ range a ∧ q ∈ range a ∧ φ w = 0) ∨
        (∃ r ∈ range a, (p = s ∧ q = r ∨ p = r ∧ q = s) ∧ φ w ≠ 0) := by
    obtain ⟨t, ⟨ht0, ht1⟩, hφw⟩ := linear_openSegment_eval (φ := ℓ) (x₀ := a₀) hw
    change φ w = (1 - t) * φ p + t * φ q at hφw
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · exact absurd rfl hpq
    · exact Or.inr ⟨q, hq, Or.inl ⟨rfl, rfl⟩, by
        rw [hφw, hφ_axis q hq, mul_zero, add_zero]
        exact mul_ne_zero (sub_ne_zero.mpr ht1.ne') hφ_s⟩
    · exact Or.inr ⟨p, hp, Or.inr ⟨rfl, rfl⟩, by
        rw [hφw, hφ_axis p hp, mul_zero, zero_add]; exact mul_ne_zero ht0.ne' hφ_s⟩
    · exact Or.inl ⟨hp, hq, by rw [hφw, hφ_axis p hp, hφ_axis q hq, mul_zero, mul_zero, add_zero]⟩
  rcases hstar hp₁ hq₁ hpq₁ hw₁ with ⟨_, _, h0⟩ | ⟨r₁, _, hr₁, hne⟩
  · rcases hstar hp₂ hq₂ hpq₂ hw₂ with ⟨_, _, _⟩ | ⟨_, _, _, hne⟩
    · exact absurd (ha.collinear_range.subset (by
        rintro u (rfl | rfl | rfl | rfl) <;> assumption)) hncol4
    · exact absurd h0 hne
  · rcases hstar hp₂ hq₂ hpq₂ hw₂ with ⟨_, _, h0⟩ | ⟨r₂, _, hr₂, _⟩
    · exact absurd h0 hne
    · have hw1' : w ∈ openSegment ℝ s r₁ := by
        rcases hr₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hw₁; rwa [openSegment_symm]]
      have hw2' : w ∈ openSegment ℝ s r₂ := by
        rcases hr₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hw₂; rwa [openSegment_symm]]
      refine absurd ((collinear_of_mem_openSegment_inter_left hw1' hw2').subset ?_) hncol4
      rcases hr₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · rintro u (rfl | rfl | rfl | rfl) <;> simp

private lemma diamond_openSegment_inter_eq_center {p q : ℕ} {D : Set EuclideanPlane}
    {c : EuclideanPlane} (hD : IsDiamondConfigWithCenter p q D c)
    {p₁ q₁ p₂ q₂ w : EuclideanPlane} (hp₁ : p₁ ∈ D) (hq₁ : q₁ ∈ D) (hp₂ : p₂ ∈ D)
    (hq₂ : q₂ ∈ D) (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂)
    (hncol4 : ¬ Collinear ℝ ({p₁, q₁, p₂, q₂} : Set EuclideanPlane))
    (hw₁ : w ∈ openSegment ℝ p₁ q₁) (hw₂ : w ∈ openSegment ℝ p₂ q₂) : w = c := by
  rw [isDiamondConfigWithCenter_iff] at hD
  rcases hD with ⟨hpq, z, s, s', hz, rfl, hs, hs', hinter, rfl⟩
  have hpq2 : 2 ≤ p + q := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or] at hpq; omega
  let z₀ := z ⟨0, by omega⟩; let zN := z ⟨p + q, by omega⟩
  have hz0N : z₀ ≠ zN := fun heq ↦ absurd (hz.injective heq) (by simp; omega)
  let ℓ := perpLin (zN - z₀); let φ : EuclideanPlane → ℝ := fun u ↦ ℓ (u - z₀)
  have hsp := (hz.collinear_range.affineSpan_eq_of_ne ⟨⟨0, by omega⟩, rfl⟩
    ⟨⟨p + q, by omega⟩, rfl⟩ hz0N).symm
  have hφ_axis : ∀ u ∈ range z, φ u = 0 := fun u hu ↦
    (mem_affineSpan_pair_iff_perpLin hz0N).mp (hsp ▸ subset_affineSpan ℝ _ hu)
  have hφ_star : ∀ {u}, ¬ Collinear ℝ (insert u (range z)) → φ u ≠ 0 := fun {u} hnc h0 ↦
    hnc ((collinear_affineSpan_pair z₀ zN).subset fun x hx ↦ by
      rcases hx with rfl | hx
      · exact (mem_affineSpan_pair_iff_perpLin hz0N).mpr h0
      · exact hsp ▸ subset_affineSpan ℝ _ hx)
  have hφs : φ s ≠ 0 := hφ_star hs; have hφs' : φ s' ≠ 0 := hφ_star hs'
  have hc_seg : z ⟨p, by omega⟩ ∈ segment ℝ s s' := (hinter.symm ▸ mem_singleton _).1
  have hcs : z ⟨p, by omega⟩ ≠ s := fun heq ↦
    hs (hz.collinear_range.subset <| by
      rintro u (rfl | hu) <;> [exact heq ▸ ⟨⟨p, by omega⟩, rfl⟩; exact hu])
  have hcs' : z ⟨p, by omega⟩ ≠ s' := fun heq ↦
    hs' (hz.collinear_range.subset <| by
      rintro u (rfl | hu) <;> [exact heq ▸ ⟨⟨p, by omega⟩, rfl⟩; exact hu])
  have hφ_opp : φ s * φ s' < 0 := by
    have hc_open : z ⟨p, by omega⟩ ∈ openSegment ℝ s s' := by
      rw [openSegment_eq_image_lineMap]
      exact Sbtw.mem_image_Ioo ⟨mem_segment_iff_wbtw.mp hc_seg, hcs, hcs'⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hφc⟩ := linear_openSegment_eval (φ := ℓ) (x₀ := z₀) hc_open
    change φ (z ⟨p, by omega⟩) = (1 - t) * φ s + t * φ s' at hφc
    have h0 : (1 - t) * φ s + t * φ s' = 0 := hφc.symm.trans (hφ_axis _ ⟨⟨p, by omega⟩, rfl⟩)
    have heq : φ s' = -((1 - t) / t) * φ s := by field_simp [ht0.ne']; linarith
    rw [heq]; nlinarith [div_pos (sub_pos.mpr ht1) ht0, sq_pos_of_ne_zero hφs]
  have hz_seg : ∀ u ∈ range z, u ∈ segment ℝ z₀ zN := by
    rintro _ ⟨i, rfl⟩; obtain ⟨p₀, v, tf, hv, htf, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact left_mem_segment ℝ _ _
    by_cases hiN : i.1 = p + q
    · rw [show i = ⟨p + q, by omega⟩ from Fin.ext hiN]; exact right_mem_segment ℝ _ _
    dsimp only [z₀, zN]; rw [hz_eq, hz_eq, hz_eq]
    exact (sbtw_of_strictMono_line hv htf (Fin.mk_lt_mk.mpr (by omega))
      (Fin.mk_lt_mk.mpr (by omega))).wbtw.mem_segment
  by_cases hw0 : φ w = 0
  · have hpair {u v : EuclideanPlane} (hu : u ∈ insert s (insert s' (range z)))
        (hv : v ∈ insert s (insert s' (range z))) (huv : u ≠ v) (hw : w ∈ openSegment ℝ u v) :
        (u ∈ range z ∧ v ∈ range z ∧ w ∈ segment ℝ z₀ zN) ∨
          ((u = s ∧ v = s' ∨ u = s' ∧ v = s) ∧ w ∈ segment ℝ s s') := by
      obtain ⟨t, ⟨ht0, ht1⟩, hφw⟩ := linear_openSegment_eval (φ := ℓ) (x₀ := z₀) hw
      change φ w = (1 - t) * φ u + t * φ v at hφw; rw [hw0] at hφw
      have hbadL {a b : EuclideanPlane} (ha : φ a ≠ 0) (hb : b ∈ range z) (heq : u = a)
          (heqb : v = b) : False := by
        rw [heq, heqb, hφ_axis b hb, mul_zero, add_zero] at hφw
        exact mul_ne_zero (sub_ne_zero.mpr ht1.ne') ha hφw.symm
      have hbadR {a b : EuclideanPlane} (ha : φ a ≠ 0) (hb : b ∈ range z) (heq : v = a)
          (heqb : u = b) : False := by
        rw [heq, heqb, hφ_axis b hb, mul_zero, zero_add] at hφw
        exact mul_ne_zero ht0.ne' ha hφw.symm
      rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
      · exact absurd rfl huv
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, openSegment_subset_segment ℝ _ _ hw⟩
      · exact absurd (hbadL hφs hv rfl rfl) False.elim
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, segment_symm ℝ u v ▸ openSegment_subset_segment ℝ _ _ hw⟩
      · exact absurd rfl huv
      · exact absurd (hbadL hφs' hv rfl rfl) False.elim
      · exact absurd (hbadR hφs hu rfl rfl) False.elim
      · exact absurd (hbadR hφs' hu rfl rfl) False.elim
      · exact Or.inl ⟨hu, hv, (convex_segment z₀ zN).segment_subset (hz_seg _ hu) (hz_seg _ hv)
          (openSegment_subset_segment ℝ _ _ hw)⟩
    rcases hpair hp₁ hq₁ hpq₁ hw₁ with ⟨_, _, hw₁z⟩ | ⟨hss₁, hw₁s⟩
    · rcases hpair hp₂ hq₂ hpq₂ hw₂ with ⟨_, _, _⟩ | ⟨_, hw₂s⟩
      · exact absurd (hz.collinear_range.subset (by
          rintro x (rfl | rfl | rfl | rfl) <;> assumption)) hncol4
      · exact hinter.subset ⟨hw₂s, hw₁z⟩
    · rcases hpair hp₂ hq₂ hpq₂ hw₂ with ⟨_, _, hw₂z⟩ | ⟨hss₂, _⟩
      · exact hinter.subset ⟨hw₁s, hw₂z⟩
      · refine absurd ((collinear_pair ℝ s s').subset ?_) hncol4
        rcases hss₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hss₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · rintro x (rfl | rfl | rfl | rfl) <;> simp
  · exfalso
    have hside (a₀ b₀ : EuclideanPlane) (hopp : φ a₀ * φ b₀ < 0) (hpos : 0 < φ w * φ a₀)
        (hsub : ∀ u ∈ insert s (insert s' (range z)), u ≠ a₀ → u = b₀ ∨ u ∈ range z) :
        False := by
      have hle_a : ∀ u ∈ insert s (insert s' (range z)), u ≠ a₀ → φ u * φ w ≤ 0 := by
        intro u hu hua; rcases hsub u hu hua with rfl | hu_z
        · have hprod : (φ w * φ a₀) * (φ u * φ w) = (φ w) ^ 2 * (φ a₀ * φ u) := by ring
          nlinarith [sq_pos_of_ne_zero hw0]
        · rw [hφ_axis u hu_z, zero_mul]
      have hhas {p q : EuclideanPlane} (hp : p ∈ insert s (insert s' (range z)))
          (hq : q ∈ insert s (insert s' (range z))) (hw : w ∈ openSegment ℝ p q) :
          p = a₀ ∨ q = a₀ := by
        by_contra hnot; push Not at hnot
        obtain ⟨t, ⟨ht0, ht1⟩, hφw⟩ := linear_openSegment_eval (φ := ℓ) (x₀ := z₀) hw
        change φ w = (1 - t) * φ p + t * φ q at hφw
        have hsq : 0 < (φ w) ^ 2 := sq_pos_of_ne_zero hw0
        have heq : (φ w) ^ 2 = (1 - t) * (φ p * φ w) + t * (φ q * φ w) := by
          rw [sq]; linear_combination (φ w) * hφw
        linarith only [heq, hsq, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1.le)
          (hle_a p hp hnot.1), mul_nonpos_of_nonneg_of_nonpos ht0.le (hle_a q hq hnot.2)]
      exact not_collinear_four_of_share_endpoint hpq₁ hpq₂ hncol4 hw₁ hw₂
        (hhas hp₁ hq₁ hw₁) (hhas hp₂ hq₂ hw₂)
    have hprod : (φ w * φ s) * (φ w * φ s') < 0 := by
      have : (φ w * φ s) * (φ w * φ s') = (φ w) ^ 2 * (φ s * φ s') := by ring
      nlinarith [sq_pos_of_ne_zero hw0]
    rcases lt_trichotomy (φ w * φ s) 0 with hneg | h0 | hpos
    · refine hside s' s (mul_comm (φ s) (φ s') ▸ hφ_opp) (pos_of_mul_neg_right hprod hneg.le)
        fun u hu hu' ↦ ?_
      rcases hu with rfl | rfl | hu <;> [exact Or.inl rfl; exact absurd rfl hu'; exact Or.inr hu]
    · exact (mul_ne_zero hw0 hφs) h0
    · refine hside s s' hφ_opp hpos fun u hu hu' ↦ ?_
      rcases hu with rfl | rfl | hu <;> [exact absurd rfl hu'; exact Or.inl rfl; exact Or.inr hu]

theorem IsDiamondConfig.isCompleteConfig {p q : ℕ} {X : Set EuclideanPlane}
    (h : IsDiamondConfig p q X) : IsCompleteConfig X := by
  refine isCompleteConfig_of_finite_openSegment_inter h.finite ?_
  rw [isDiamondConfig_iff] at h; obtain ⟨c, hD⟩ := h
  intro p₁ q₁ p₂ q₂ w hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hncol4 hw₁ hw₂
  rw [diamond_openSegment_inter_eq_center hD hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hncol4 hw₁ hw₂]
  rw [isDiamondConfigWithCenter_iff] at hD; rcases hD with ⟨_, z, _, _, _, rfl, _, _, _, rfl⟩
  exact Or.inr (Or.inr ⟨⟨p, by omega⟩, rfl⟩)

private lemma isSubdiamond_complete_zero_left {q : ℕ} {X : Set EuclideanPlane}
    (h : IsSubdiamondConfig 0 q X) : IsCompleteConfig X := by
  refine isCompleteConfig_of_finite_openSegment_inter h.finite ?_
  rw [isSubdiamondConfig_iff] at h; rcases h with ⟨D, c, hD, rfl⟩
  intro p₁ q₁ p₂ q₂ w hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hncol4 hw₁ hw₂
  have hwc := diamond_openSegment_inter_eq_center hD hp₁.1 hq₁.1 hp₂.1 hq₂.1 hpq₁ hpq₂ hncol4
    hw₁ hw₂
  exfalso; rw [isDiamondConfigWithCenter_iff] at hD
  rcases hD with ⟨hpq, z, s, s', hz, rfl, hs, hs', _, rfl⟩
  have hq2 : 2 ≤ q := by simp at hpq; omega
  have hnot_star {a : EuclideanPlane} (ha : ¬ Collinear ℝ (insert a (range z)))
      {v : EuclideanPlane} (hv : v ∈ range z) (hv0 : v ≠ z ⟨0, by omega⟩) :
      z ⟨0, by omega⟩ ∉ openSegment ℝ a v := fun hw ↦ by
    have hcol := (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ a v hw)).collinear
    have hsp := (hz.collinear_range.affineSpan_eq_of_ne hv ⟨⟨0, by omega⟩, rfl⟩ hv0).symm
    exact ha ((collinear_affineSpan_pair v (z ⟨0, by omega⟩)).subset fun x hx ↦ by
      rcases hx with rfl | hx
      · exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hv0
      · exact hsp ▸ subset_affineSpan ℝ _ hx)
  have hc0_not {u v : EuclideanPlane}
      (hu : u ∈ insert s (insert s' (range z)) \ {z ⟨0, by omega⟩})
      (hv : v ∈ insert s (insert s' (range z)) \ {z ⟨0, by omega⟩}) (huv : u ≠ v)
      (hw : z ⟨0, by omega⟩ ∈ openSegment ℝ u v) : (u = s ∧ v = s') ∨ (u = s' ∧ v = s) := by
    rcases hu.1 with rfl | rfl | ⟨i, rfl⟩ <;> rcases hv.1 with rfl | rfl | ⟨j, rfl⟩
    · exact absurd rfl huv
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd hw (hnot_star hs ⟨j, rfl⟩ fun h0 ↦ hv.2 h0)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl huv
    · exact absurd hw (hnot_star hs' ⟨j, rfl⟩ fun h0 ↦ hv.2 h0)
    · exact absurd (openSegment_symm ℝ (z i) v ▸ hw) (hnot_star hs ⟨i, rfl⟩ fun h0 ↦ hu.2 h0)
    · exact absurd (openSegment_symm ℝ (z i) v ▸ hw) (hnot_star hs' ⟨i, rfl⟩ fun h0 ↦ hu.2 h0)
    · exfalso
      have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hu.2 (by rw [h]; rfl)
      have hj0 : j ≠ ⟨0, by omega⟩ := fun h ↦ hv.2 (by rw [h]; rfl)
      obtain ⟨p₀, v₀, tf, hv₀, htf, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
      have hti : tf ⟨0, by omega⟩ < tf i :=
        htf (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)))
      have htj : tf ⟨0, by omega⟩ < tf j :=
        htf (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)))
      have hsbtw : Sbtw ℝ (z i) (z ⟨0, by omega⟩) (z j) :=
        ⟨mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ hw),
          fun h ↦ hu.2 h.symm, fun h ↦ hv.2 h.symm⟩
      rw [hz_eq i, hz_eq ⟨0, by omega⟩, hz_eq j, sbtw_line_iff hv₀] at hsbtw
      rcases hsbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith only [hti, htj, h1, h2]
  have h1 := hc0_not hp₁ hq₁ hpq₁ (hwc ▸ hw₁); have h2 := hc0_not hp₂ hq₂ hpq₂ (hwc ▸ hw₂)
  refine hncol4 ((collinear_pair ℝ s s').subset ?_)
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rintro x (rfl | rfl | rfl | rfl) <;> simp

theorem IsSubdiamondConfig.isCompleteConfig_of_zero {p q : ℕ} {X : Set EuclideanPlane}
    (hpq : p = 0 ∨ q = 0) (h : IsSubdiamondConfig p q X) : IsCompleteConfig X := by
  rcases hpq with rfl | rfl
  · exact isSubdiamond_complete_zero_left h
  · exact isSubdiamond_complete_zero_left h.symm

theorem IsSubdiamondConfig.not_isCompleteConfig_of_pos {p q : ℕ} {X : Set EuclideanPlane}
    (hp : 0 < p) (hq : 0 < q) (h : IsSubdiamondConfig p q X) : ¬ IsCompleteConfig X := by
  rw [isSubdiamondConfig_iff] at h; rcases h with ⟨D, c, hD, rfl⟩
  rw [isDiamondConfigWithCenter_iff] at hD
  rcases hD with ⟨_, z, s, s', hz, rfl, hs, hs', hinter, rfl⟩
  have hsX : s ∈ insert s (insert s' (range z)) \ {z ⟨p, by omega⟩} := ⟨by simp, fun h ↦
    hs (hz.collinear_range.subset <| by
      rintro u (rfl | hu) <;> [exact h ▸ ⟨⟨p, by omega⟩, rfl⟩; exact hu])⟩
  have hs'X : s' ∈ insert s (insert s' (range z)) \ {z ⟨p, by omega⟩} := ⟨by simp, fun h ↦
    hs' (hz.collinear_range.subset <| by
      rintro u (rfl | hu) <;> [exact h ▸ ⟨⟨p, by omega⟩, rfl⟩; exact hu])⟩
  have hz0X : z ⟨0, by omega⟩ ∈ insert s (insert s' (range z)) \ {z ⟨p, by omega⟩} :=
    ⟨by simp, fun h ↦ absurd (hz.injective h) (by simp; omega)⟩
  have hzNX : z ⟨p + q, by omega⟩ ∈ insert s (insert s' (range z)) \ {z ⟨p, by omega⟩} :=
    ⟨by simp, fun h ↦ absurd (hz.injective h) (by simp; omega)⟩
  have hmem : singletonConvex (z ⟨p, by omega⟩) ∈
      chLattice (insert s (insert s' (range z)) \ {z ⟨p, by omega⟩}) := by
    have heq : (singletonConvex s ⊔ singletonConvex s') ⊓
        (singletonConvex (z ⟨0, by omega⟩) ⊔ singletonConvex (z ⟨p + q, by omega⟩)) =
        singletonConvex (z ⟨p, by omega⟩) := by
      apply SetLike.coe_injective; rw [coe_inf_convex, coe_sup_convex, coe_sup_convex]
      simp only [coe_singletonConvex, singleton_union, convexHull_pair]; exact hinter
    rw [← heq]
    exact inf_mem_chLattice
      (sup_mem_chLattice (singleton_mem_chLattice hsX) (singleton_mem_chLattice hs'X))
      (sup_mem_chLattice (singleton_mem_chLattice hz0X) (singleton_mem_chLattice hzNX))
  intro hcomp; rw [isCompleteConfig_iff] at hcomp
  exact (hcomp ▸ (mem_configCompletion_iff.mpr hmem)).2 rfl

private noncomputable def baryVal (x y z u : EuclideanPlane) : ℝ :=
  perpLin (z - y) (x - y) * perpLin (z - y) (u - y)

private lemma baryVal_self_left (x y z : EuclideanPlane) :
    baryVal x y z x = (perpLin (z - y) (x - y)) ^ 2 := by rw [baryVal, sq]

private lemma baryVal_self_mid (x y z : EuclideanPlane) : baryVal x y z y = 0 := by
  rw [baryVal, sub_self, map_zero, mul_zero]

private lemma baryVal_self_right (x y z : EuclideanPlane) : baryVal x y z z = 0 := by
  rw [baryVal, perpLin_self, mul_zero]

private lemma baryVal_cycle (x y z : EuclideanPlane) :
    perpLin (z - y) (x - y) = perpLin (x - z) (y - z) := by
  simp only [perpLin_apply, PiLp.sub_apply]; ring

private lemma baryVal_lineMap (x y z p q : EuclideanPlane) (t : ℝ) :
    baryVal x y z ((1 - t) • p + t • q) = (1 - t) * baryVal x y z p + t * baryVal x y z q := by
  simp only [baryVal, perpLin_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma baryVal_signs_of_sbtw {a x y z : EuclideanPlane}
    (hΔ : perpLin (z - y) (x - y) ≠ 0) (hs : Sbtw ℝ a x z) :
    0 < baryVal x y z a ∧ baryVal y z x a = 0 ∧ baryVal z x y a < 0 := by
  obtain ⟨⟨t, ⟨ht0, ht1⟩, htx⟩, _⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp hs
  rw [AffineMap.lineMap_apply_module] at htx
  have h0 : baryVal x y z x = (1 - t) * baryVal x y z a + t * baryVal x y z z := by
    rw [← baryVal_lineMap, htx]
  have h1 : baryVal y z x x = (1 - t) * baryVal y z x a + t * baryVal y z x z := by
    rw [← baryVal_lineMap, htx]
  have h2 : baryVal z x y x = (1 - t) * baryVal z x y a + t * baryVal z x y z := by
    rw [← baryVal_lineMap, htx]
  rw [baryVal_self_left, baryVal_self_right, mul_zero, add_zero] at h0
  rw [baryVal_self_right, baryVal_self_mid, mul_zero, add_zero] at h1
  rw [baryVal_self_mid, baryVal_self_left] at h2
  have hΔ2 : 0 < (perpLin (z - y) (x - y)) ^ 2 := sq_pos_of_ne_zero hΔ
  have hΔ2' : 0 < (perpLin (y - x) (z - x)) ^ 2 := by
    rw [← baryVal_cycle y z x, ← baryVal_cycle x y z]; exact hΔ2
  refine ⟨?_, (mul_eq_zero.mp h1.symm).resolve_left (sub_ne_zero.mpr ht1.ne'), ?_⟩ <;>
    nlinarith only [h0, h2, hΔ2, hΔ2', ht0, ht1]

theorem IsSporadicConfig.isCompleteConfig {X : Set EuclideanPlane}
    (h : IsSporadicConfig X) : IsCompleteConfig X := by
  refine isCompleteConfig_of_finite_openSegment_inter h.finite ?_
  rw [isSporadicConfig_iff] at h
  rcases h with ⟨a, b, c, a', b', c', hnodup, rfl, hs1, hs2, hs3, hcol⟩
  have ha'b' : a' ≠ b' := fun heq ↦ by simp [heq] at hnodup
  have hb'c' : b' ≠ c' := fun heq ↦ by simp [heq] at hnodup
  have ha'c' : a' ≠ c' := fun heq ↦ by simp [heq] at hnodup
  have hnc' : ¬ Collinear ℝ ({a', b', c'} : Set EuclideanPlane) := by
    intro hcol3
    have hsp_ac := (hcol3.affineSpan_eq_of_ne (by simp) (by simp) ha'c').trans
      (hcol3.affineSpan_eq_of_ne (by simp) (by simp) ha'b').symm
    have hsp_cb := (hcol3.affineSpan_eq_of_ne (by simp) (by simp) hb'c'.symm).trans
      (hcol3.affineSpan_eq_of_ne (by simp) (by simp) ha'b').symm
    have hXsub : ({a, b, c, a', b', c'} : Set EuclideanPlane) ⊆
        (affineSpan ℝ ({a', b'} : Set EuclideanPlane) : Set EuclideanPlane) := by
      rintro u (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hsp_ac ▸ hs1.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp)
          (by simp) ha'c'
      · exact pair_comm b' a' ▸ hs2.wbtw.collinear.mem_affineSpan_of_mem_of_ne
          (by simp) (by simp) (by simp) ha'b'.symm
      · exact hsp_cb ▸ hs3.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp)
          (by simp) hb'c'.symm
      · exact subset_affineSpan ℝ _ (by simp)
      · exact subset_affineSpan ℝ _ (by simp)
      · exact hcol3.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ha'b'
    have hXcard : 3 ≤ ({a, b, c, a', b', c'} : Set EuclideanPlane).encard := by
      have heq : ({a, b, c, a', b', c'} : Set EuclideanPlane) =
          ([a, b, c, a', b', c'].toFinset : Set EuclideanPlane) := by ext x; simp
      rw [heq, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hnodup]; norm_num
    rcases hcol _ Subset.rfl hXcard ((collinear_affineSpan_pair a' b').subset hXsub) with
      h1 | h1 | h1
    · have : b ∈ ({a, a', c'} : Set EuclideanPlane) := h1 ▸ by simp
      rcases this with rfl | rfl | rfl <;> simp at hnodup
    · have : c ∈ ({b, b', a'} : Set EuclideanPlane) := h1 ▸ by simp
      rcases this with rfl | rfl | rfl <;> simp at hnodup
    · have : a ∈ ({c, c', b'} : Set EuclideanPlane) := h1 ▸ by simp
      rcases this with rfl | rfl | rfl <;> simp at hnodup
  have hΔ0 : perpLin (c' - b') (a' - b') ≠ 0 := fun h0 ↦
    hnc' ((collinear_insert_pair_iff hb'c').mpr h0 |>.subset
      (by rintro u (rfl | rfl | rfl) <;> simp))
  have hΔ1 : perpLin (a' - c') (b' - c') ≠ 0 := by rw [← baryVal_cycle]; exact hΔ0
  have hΔ2 : perpLin (b' - a') (c' - a') ≠ 0 := by rw [← baryVal_cycle]; exact hΔ1
  have hΔ0_sq : 0 < (perpLin (c' - b') (a' - b')) ^ 2 := sq_pos_of_ne_zero hΔ0
  have ha_sgn := baryVal_signs_of_sbtw hΔ0 hs1
  have hb_sgn := baryVal_signs_of_sbtw hΔ1 hs2
  have hc_sgn := baryVal_signs_of_sbtw hΔ2 hs3
  have ha'_sgn : 0 < baryVal a' b' c' a' ∧ baryVal b' c' a' a' = 0 ∧ baryVal c' a' b' a' = 0 :=
    ⟨baryVal_self_left _ _ _ ▸ hΔ0_sq, baryVal_self_right _ _ _, baryVal_self_mid _ _ _⟩
  have hb'_sgn : baryVal a' b' c' b' = 0 ∧ 0 < baryVal b' c' a' b' ∧ baryVal c' a' b' b' = 0 :=
    ⟨baryVal_self_mid _ _ _, by rw [baryVal_self_left, ← baryVal_cycle]; exact hΔ0_sq,
      baryVal_self_right _ _ _⟩
  have hc'_sgn : baryVal a' b' c' c' = 0 ∧ baryVal b' c' a' c' = 0 ∧ 0 < baryVal c' a' b' c' :=
    ⟨baryVal_self_right _ _ _, baryVal_self_mid _ _ _,
      by rw [baryVal_self_left, ← baryVal_cycle, ← baryVal_cycle]; exact hΔ0_sq⟩
  have hneg_rule (x₀ y₀ z₀ u₀ : EuclideanPlane)
      (hnonneg : ∀ u ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane), u ≠ u₀ →
        0 ≤ baryVal x₀ y₀ z₀ u)
      {p₁ q₁ p₂ q₂ w : EuclideanPlane}
      (hp₁ : p₁ ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane))
      (hq₁ : q₁ ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane))
      (hp₂ : p₂ ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane))
      (hq₂ : q₂ ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane))
      (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂)
      (hncol4 : ¬ Collinear ℝ ({p₁, q₁, p₂, q₂} : Set EuclideanPlane))
      (hw₁ : w ∈ openSegment ℝ p₁ q₁) (hw₂ : w ∈ openSegment ℝ p₂ q₂)
      (hneg : baryVal x₀ y₀ z₀ w < 0) : False := by
    have hhas {p q : EuclideanPlane} (hp : p ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane))
        (hq : q ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane)) (hw : w ∈ openSegment ℝ p q) :
        p = u₀ ∨ q = u₀ := by
      by_contra hnot; push Not at hnot
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (openSegment_eq_image ℝ p q).subset hw
      rw [baryVal_lineMap] at hneg
      linarith only [hneg, mul_nonneg (sub_nonneg.mpr ht1.le) (hnonneg p hp hnot.1),
        mul_nonneg ht0.le (hnonneg q hq hnot.2)]
    exact not_collinear_four_of_share_endpoint hpq₁ hpq₂ hncol4 hw₁ hw₂
      (hhas hp₁ hq₁ hw₁) (hhas hp₂ hq₂ hw₂)
  have hzero_rule (x₀ y₀ z₀ x₁ x₁' y₁ y₁' z₁ z₁' : EuclideanPlane)
      (hs_zy : Sbtw ℝ z₁ z₁' y₁')
      (hx₁ : 0 < baryVal x₀ y₀ z₀ x₁ ∧ baryVal y₀ z₀ x₀ x₁ = 0)
      (hx₁' : 0 < baryVal x₀ y₀ z₀ x₁' ∧ baryVal y₀ z₀ x₀ x₁' = 0)
      (hy₁ : baryVal x₀ y₀ z₀ y₁ < 0 ∧ 0 < baryVal y₀ z₀ x₀ y₁)
      (hy₁' : baryVal x₀ y₀ z₀ y₁' = 0 ∧ 0 < baryVal y₀ z₀ x₀ y₁')
      (hz₁ : baryVal x₀ y₀ z₀ z₁ = 0 ∧ baryVal y₀ z₀ x₀ z₁ < 0)
      (hz₁' : baryVal x₀ y₀ z₀ z₁' = 0 ∧ baryVal y₀ z₀ x₀ z₁' = 0)
      (hXset : ({a, b, c, a', b', c'} : Set EuclideanPlane) = {x₁, y₁, z₁, x₁', y₁', z₁'})
      (hcol_xz : Collinear ℝ ({x₁, x₁', z₁'} : Set EuclideanPlane))
      {p₁ q₁ p₂ q₂ w : EuclideanPlane}
      (hp₁ : p₁ ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane))
      (hq₁ : q₁ ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane))
      (hp₂ : p₂ ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane))
      (hq₂ : q₂ ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane))
      (hncol4 : ¬ Collinear ℝ ({p₁, q₁, p₂, q₂} : Set EuclideanPlane))
      (hw₁ : w ∈ openSegment ℝ p₁ q₁) (hw₂ : w ∈ openSegment ℝ p₂ q₂)
      (hx_nn : 0 ≤ baryVal x₀ y₀ z₀ w) (hy_0 : baryVal y₀ z₀ x₀ w = 0) : w = z₁' := by
    have hmem_xz {u : EuclideanPlane} (hu : u ∈ ({x₁, y₁, z₁, x₁', y₁', z₁'} : Set EuclideanPlane))
        (hu0 : baryVal y₀ z₀ x₀ u = 0) : u ∈ ({x₁, x₁', z₁'} : Set EuclideanPlane) := by
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
          exact absurd hu0 hy₁.2.ne' | exact absurd hu0 hz₁.2.ne | exact absurd hu0 hy₁'.2.ne'
    have h_eq_z₁ {u : EuclideanPlane} (hu : u ∈ ({x₁, y₁, z₁, x₁', y₁', z₁'} : Set EuclideanPlane))
        (hneg : baryVal y₀ z₀ x₀ u < 0) : u = z₁ := by
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hx₁.2 hneg.ne | exact absurd hneg (lt_asymm hy₁.2) |
          exact absurd hx₁'.2 hneg.ne | exact absurd hneg (lt_asymm hy₁'.2) |
          exact absurd hz₁'.2 hneg.ne
    have h_eq_y₁' {u : EuclideanPlane} (hu : u ∈ ({x₁, y₁, z₁, x₁', y₁', z₁'} : Set EuclideanPlane))
        (hpos : 0 < baryVal y₀ z₀ x₀ u) (hxnn : 0 ≤ baryVal x₀ y₀ z₀ u) : u = y₁' := by
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hx₁.2 hpos.ne' | exact absurd hy₁.1 hxnn.not_gt |
          exact absurd hpos (lt_asymm hz₁.2) | exact absurd hx₁'.2 hpos.ne' |
          exact absurd hz₁'.2 hpos.ne'
    have hpair {p q : EuclideanPlane} (hp : p ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane))
        (hq : q ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane)) (hw : w ∈ openSegment ℝ p q) :
        (p ∈ ({x₁, x₁', z₁'} : Set EuclideanPlane) ∧ q ∈ ({x₁, x₁', z₁'} : Set EuclideanPlane)) ∨
          ((p = z₁ ∧ q = y₁') ∨ (p = y₁' ∧ q = z₁)) := by
      obtain ⟨t, ⟨ht0, ht1⟩, htw⟩ := (openSegment_eq_image ℝ p q).subset hw
      have hlin_x : (1 - t) * baryVal x₀ y₀ z₀ p + t * baryVal x₀ y₀ z₀ q = baryVal x₀ y₀ z₀ w := by
        rw [← htw, baryVal_lineMap]
      have hlin_y : (1 - t) * baryVal y₀ z₀ x₀ p + t * baryVal y₀ z₀ x₀ q = 0 := by
        rw [← htw, baryVal_lineMap] at hy_0; exact hy_0
      have hp' := hXset ▸ hp; have hq' := hXset ▸ hq
      rcases lt_trichotomy (baryVal y₀ z₀ x₀ p) 0 with hp_neg | hp_0 | hp_pos
      · have hpz := h_eq_z₁ hp' hp_neg; subst hpz
        have hq_pos : 0 < baryVal y₀ z₀ x₀ q := pos_of_mul_pos_right
          (by linarith only [hlin_y, mul_neg_of_pos_of_neg (sub_pos.mpr ht1) hz₁.2]) ht0.le
        rw [hz₁.1, mul_zero, zero_add] at hlin_x
        exact Or.inr (Or.inl ⟨rfl, h_eq_y₁' hq' hq_pos
          (nonneg_of_mul_nonneg_right (hlin_x.symm ▸ hx_nn) ht0)⟩)
      · have hq0 : baryVal y₀ z₀ x₀ q = 0 := by
          rw [hp_0, mul_zero, zero_add] at hlin_y
          exact (mul_eq_zero.mp hlin_y).resolve_left ht0.ne'
        exact Or.inl ⟨hmem_xz hp' hp_0, hmem_xz hq' hq0⟩
      · have hq_neg : baryVal y₀ z₀ x₀ q < 0 := neg_of_mul_neg_right
          (by linarith only [hlin_y, mul_pos (sub_pos.mpr ht1) hp_pos]) ht0.le
        have hqz := h_eq_z₁ hq' hq_neg; subst hqz
        rw [hz₁.1, mul_zero, add_zero] at hlin_x
        exact Or.inr (Or.inr ⟨h_eq_y₁' hp' hp_pos
          (nonneg_of_mul_nonneg_right (hlin_x.symm ▸ hx_nn) (sub_pos.mpr ht1)), rfl⟩)
    have hzy : w ∈ openSegment ℝ z₁ y₁' := by
      rcases hpair hp₁ hq₁ hw₁ with ⟨_, _⟩ | h1
      · rcases hpair hp₂ hq₂ hw₂ with ⟨_, _⟩ | h2
        · exact absurd (hcol_xz.subset (by
            rintro u (rfl | rfl | rfl | rfl) <;> assumption)) hncol4
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hw₂; rwa [openSegment_symm]]
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hw₁; rwa [openSegment_symm]]
    obtain ⟨s, _, hsw⟩ := (openSegment_eq_image ℝ z₁ y₁').subset hzy
    obtain ⟨⟨r, _, hrz⟩, _⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp hs_zy
    rw [AffineMap.lineMap_apply_module] at hrz
    have hs_eq : (1 - s) * baryVal y₀ z₀ x₀ z₁ + s * baryVal y₀ z₀ x₀ y₁' = 0 := by
      rw [← hsw, baryVal_lineMap] at hy_0; exact hy_0
    have hr_eq : (1 - r) * baryVal y₀ z₀ x₀ z₁ + r * baryVal y₀ z₀ x₀ y₁' = 0 := by
      have h2 := hz₁'.2; rw [← hrz, baryVal_lineMap] at h2; exact h2
    have hdiff : (r - s) * (baryVal y₀ z₀ x₀ y₁' - baryVal y₀ z₀ x₀ z₁) = 0 := by
      linarith only [hs_eq, hr_eq]
    have hne : baryVal y₀ z₀ x₀ y₁' - baryVal y₀ z₀ x₀ z₁ ≠ 0 := by linarith only [hy₁'.2, hz₁.2]
    rw [← hsw, ← hrz, sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)]
  intro p₁ q₁ p₂ q₂ w hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hncol4 hw₁ hw₂
  by_cases hφ₂ : baryVal c' a' b' w < 0
  · refine absurd (hneg_rule c' a' b' a ?_ hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hncol4 hw₁ hw₂ hφ₂)
      False.elim
    intro u hu hne; rcases hu with h | h | h | h | h | h
    · exact absurd h hne
    · rw [h]; exact hb_sgn.2.1.ge
    · rw [h]; exact hc_sgn.1.le
    · rw [h]; exact ha'_sgn.2.2.ge
    · rw [h]; exact hb'_sgn.2.2.ge
    · rw [h]; exact hc'_sgn.2.2.le
  by_cases hφ₀ : baryVal a' b' c' w < 0
  · refine absurd (hneg_rule a' b' c' b ?_ hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hncol4 hw₁ hw₂ hφ₀)
      False.elim
    intro u hu hne; rcases hu with h | h | h | h | h | h
    · rw [h]; exact ha_sgn.1.le
    · exact absurd h hne
    · rw [h]; exact hc_sgn.2.1.ge
    · rw [h]; exact ha'_sgn.1.le
    · rw [h]; exact hb'_sgn.1.ge
    · rw [h]; exact hc'_sgn.1.ge
  by_cases hφ₁ : baryVal b' c' a' w < 0
  · refine absurd (hneg_rule b' c' a' c ?_ hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hncol4 hw₁ hw₂ hφ₁)
      False.elim
    intro u hu hne; rcases hu with h | h | h | h | h | h
    · rw [h]; exact ha_sgn.2.1.ge
    · rw [h]; exact hb_sgn.1.le
    · exact absurd h hne
    · rw [h]; exact ha'_sgn.2.1.ge
    · rw [h]; exact hb'_sgn.2.1.le
    · rw [h]; exact hc'_sgn.2.1.ge
  have h0_nn := not_lt.mp hφ₀; have h1_nn := not_lt.mp hφ₁; have h2_nn := not_lt.mp hφ₂
  by_cases h1_0 : baryVal b' c' a' w = 0
  · rw [hzero_rule a' b' c' a a' b b' c c' hs3 ⟨ha_sgn.1, ha_sgn.2.1⟩ ⟨ha'_sgn.1, ha'_sgn.2.1⟩
      ⟨hb_sgn.2.2, hb_sgn.1⟩ ⟨hb'_sgn.1, hb'_sgn.2.1⟩ ⟨hc_sgn.2.1, hc_sgn.2.2⟩
      ⟨hc'_sgn.1, hc'_sgn.2.1⟩ rfl hs1.wbtw.collinear hp₁ hq₁ hp₂ hq₂ hncol4 hw₁ hw₂ h0_nn h1_0]
    simp
  by_cases h2_0 : baryVal c' a' b' w = 0
  · rw [hzero_rule b' c' a' b b' c c' a a' hs1 ⟨hb_sgn.1, hb_sgn.2.1⟩ ⟨hb'_sgn.2.1, hb'_sgn.2.2⟩
      ⟨hc_sgn.2.2, hc_sgn.1⟩ ⟨hc'_sgn.2.1, hc'_sgn.2.2⟩ ⟨ha_sgn.2.1, ha_sgn.2.2⟩
      ⟨ha'_sgn.2.1, ha'_sgn.2.2⟩ (by ext u; simp; tauto) hs2.wbtw.collinear hp₁ hq₁ hp₂ hq₂
      hncol4 hw₁ hw₂ h1_nn h2_0]
    simp
  by_cases h0_0 : baryVal a' b' c' w = 0
  · rw [hzero_rule c' a' b' c c' a a' b b' hs2 ⟨hc_sgn.1, hc_sgn.2.1⟩ ⟨hc'_sgn.2.2, hc'_sgn.1⟩
      ⟨ha_sgn.2.2, ha_sgn.1⟩ ⟨ha'_sgn.2.2, ha'_sgn.1⟩ ⟨hb_sgn.2.1, hb_sgn.2.2⟩
      ⟨hb'_sgn.2.2, hb'_sgn.1⟩ (by ext u; simp; tauto) hs3.wbtw.collinear hp₁ hq₁ hp₂ hq₂
      hncol4 hw₁ hw₂ h2_nn h0_0]
    simp
  exfalso
  obtain ⟨t, ⟨ht0, ht1⟩, htw⟩ := (openSegment_eq_image ℝ p₁ q₁).subset hw₁
  have hp_case (x₀ y₀ z₀ : EuclideanPlane) (hpos : 0 < baryVal x₀ y₀ z₀ w) :
      0 < baryVal x₀ y₀ z₀ p₁ ∨ 0 < baryVal x₀ y₀ z₀ q₁ := by
    by_contra hnot; push Not at hnot; refine hpos.not_ge ?_; dsimp only at htw
    rw [← htw, baryVal_lineMap]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1.le) hnot.1)
      (mul_nonpos_of_nonneg_of_nonpos ht0.le hnot.2)
  have hnot_two {u : EuclideanPlane} (hu : u ∈ ({a, b, c, a', b', c'} : Set EuclideanPlane)) :
      ¬ (0 < baryVal a' b' c' u ∧ 0 < baryVal b' c' a' u) ∧
        ¬ (0 < baryVal b' c' a' u ∧ 0 < baryVal c' a' b' u) ∧
        ¬ (0 < baryVal a' b' c' u ∧ 0 < baryVal c' a' b' u) := by
    rcases hu with h | h | h | h | h | h <;> rw [h]
    · exact ⟨fun ⟨_, h⟩ ↦ h.ne' ha_sgn.2.1, fun ⟨h, _⟩ ↦ h.ne' ha_sgn.2.1,
        fun ⟨_, h⟩ ↦ lt_asymm h ha_sgn.2.2⟩
    · exact ⟨fun ⟨h, _⟩ ↦ lt_asymm h hb_sgn.2.2, fun ⟨_, h⟩ ↦ h.ne' hb_sgn.2.1,
        fun ⟨_, h⟩ ↦ h.ne' hb_sgn.2.1⟩
    · exact ⟨fun ⟨h, _⟩ ↦ h.ne' hc_sgn.2.1, fun ⟨h, _⟩ ↦ lt_asymm h hc_sgn.2.2,
        fun ⟨h, _⟩ ↦ h.ne' hc_sgn.2.1⟩
    · exact ⟨fun ⟨_, h⟩ ↦ h.ne' ha'_sgn.2.1, fun ⟨h, _⟩ ↦ h.ne' ha'_sgn.2.1,
        fun ⟨_, h⟩ ↦ h.ne' ha'_sgn.2.2⟩
    · exact ⟨fun ⟨h, _⟩ ↦ h.ne' hb'_sgn.1, fun ⟨_, h⟩ ↦ h.ne' hb'_sgn.2.2,
        fun ⟨h, _⟩ ↦ h.ne' hb'_sgn.1⟩
    · exact ⟨fun ⟨h, _⟩ ↦ h.ne' hc'_sgn.1, fun ⟨h, _⟩ ↦ h.ne' hc'_sgn.2.1,
        fun ⟨h, _⟩ ↦ h.ne' hc'_sgn.1⟩
  rcases hp_case a' b' c' (lt_of_le_of_ne h0_nn (Ne.symm h0_0)) with hp0 | hq0 <;>
    rcases hp_case b' c' a' (lt_of_le_of_ne h1_nn (Ne.symm h1_0)) with hp1 | hq1 <;>
    rcases hp_case c' a' b' (lt_of_le_of_ne h2_nn (Ne.symm h2_0)) with hp2 | hq2
  · exact (hnot_two hp₁).1 ⟨hp0, hp1⟩
  · exact (hnot_two hp₁).1 ⟨hp0, hp1⟩
  · exact (hnot_two hp₁).2.2 ⟨hp0, hp2⟩
  · exact (hnot_two hq₁).2.1 ⟨hq1, hq2⟩
  · exact (hnot_two hp₁).2.1 ⟨hp1, hp2⟩
  · exact (hnot_two hq₁).2.2 ⟨hq0, hq2⟩
  · exact (hnot_two hq₁).1 ⟨hq0, hq1⟩
  · exact (hnot_two hq₁).1 ⟨hq0, hq1⟩

end CompletenessResults

end Papers.arxiv_2407_17210
