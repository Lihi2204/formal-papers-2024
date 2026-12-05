module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Hypercubes,
   $n$-groupoids, and mixtures", arXiv:2409.10730, https://arxiv.org/abs/2409.10730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10730.MaterialWalks

/-!
# Material $n$-Groupoids, Core Transitivity, and Continuous-Symmetry Mixtures

This module formalizes the closure of conservative (material) objective $n$-skeletons under the
directional $n$-groupoid operations, the core groupoid of a material $n$-groupoid and its
intersection characterization, the equivalence between material uniformity of an $n$-constituent
mixture and transitivity of the material core groupoid, and the continuous-symmetry separation
example on $\mathbb{R}^3$, from Marcelo Epstein, *Hypercubes, $n$-groupoids, and mixtures*
(`arXiv:2409.10730`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_10730.isConservative_tildeAlpha`,
  `Papers.arxiv_2409_10730.isConservative_tildeBeta`,
  `Papers.arxiv_2409_10730.isConservative_idAlong`,
  `Papers.arxiv_2409_10730.isConservative_invAlong`,
  `Papers.arxiv_2409_10730.allTwoFacesCommute_compAlong`,
  `Papers.arxiv_2409_10730.isConservative_compAlong`: closure of conservativity and 2-face
  commutativity under all directional $n$-groupoid operations.
- `Papers.arxiv_2409_10730.MaterialDirSkeletonObj`,
  `Papers.arxiv_2409_10730.MaterialDirSkeletonObj.instGroupoid`: directional
  `CategoryTheory.Groupoid` structures on conservative $(n + 1)$-skeletons along each coordinate
  class `I : Fin (n + 1)`.
- `Papers.arxiv_2409_10730.isConservative_coreSkeleton_iff`,
  `Papers.arxiv_2409_10730.MaterialCoreObj`,
  `Papers.arxiv_2409_10730.MaterialCoreObj.instGroupoid`,
  `Papers.arxiv_2409_10730.materialCore_nonempty_hom_iff_mem_iInf`: core groupoid of the material
  $n$-groupoid (`[NeZero n]`) and characterization of core arrows as common morphisms in the
  intersection subgroupoid `⨅ I, Z I`.
- `Papers.arxiv_2409_10730.IsMateriallyUniform`,
  `Papers.arxiv_2409_10730.IsUniformMixture`,
  `Papers.arxiv_2409_10730.isUniformMixture_imp_forall_isMateriallyUniform`,
  `Papers.arxiv_2409_10730.isUniformMixture_iff_isPreconnected_materialCore`,
  `Papers.arxiv_2409_10730.oneJet_isUniformMixture_iff_isPreconnected_materialCore`:
  material uniformity of $n$-constituent mixtures and transitivity of the material core.
- `Papers.arxiv_2409_10730.exists_continuousSymmetry_ternaryMixture_uniform` and
`Papers.arxiv_2409_10730.exists_continuousSymmetry_ternaryMixture_pairwiseCompatible_not_uniform`
  — positive uniform 3-constituent witness and binary-compatible non-uniform 3-constituent
  separation theorem with positive-dimensional continuous Lie symmetry groups on
  `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2409.10730`, Section 4, lines
389–445, Corollary 4.1, and Section 5, lines 447–450).

## Formalization Notes

None.
-/

public section

open CategoryTheory
open scoped Manifold ContDiff

namespace Papers.arxiv_2409_10730

universe v u

section MaterialNGroupoidClosure

private theorem hypercubeAdj_iff_adjFrom_or_symm' {n : ℕ} {u v : Fin n → Bool} :
    (SimpleGraph.hypercubeGraph n).Adj u v ↔ AdjFrom u v ∨ AdjFrom v u :=
  vertexAdj_iff.symm.trans vertexAdj_iff_adjFrom_or_symm

private lemma groupoid_inv_inv' {C : Type u} [Groupoid.{v, u} C] {x y : C} (f : x ⟶ y) :
    Groupoid.inv (Groupoid.inv f) = f := by
  simp only [Groupoid.inv_eq_inv, IsIso.inv_inv]

private lemma groupoid_inv_comp' {C : Type u} [Groupoid.{v, u} C] {x y z : C}
    (f : x ⟶ y) (g : y ⟶ z) :
    Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f := by
  simp only [Groupoid.inv_eq_inv, IsIso.inv_comp]

private lemma stepWeight_congr' {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {u u' v v' : Fin n → Bool} (hu : u = u') (hv : v = v')
    (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v)
    (hAdj' : (SimpleGraph.hypercubeGraph n).Adj u' v') :
    stepWeight s hAdj =
      eqToHom (congrArg s.vertex hu) ≫ stepWeight s hAdj' ≫
        eqToHom (congrArg s.vertex hv.symm) := by
  subst hu hv; simp

private lemma stepWeight_congr_skeleton {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    {s₁ s₂ : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)} (hs : s₁ = s₂)
    {u v : Fin n → Bool} (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v) :
    stepWeight s₁ hAdj =
      eqToHom (congrArg (fun a ↦ a.vertex u) hs) ≫ stepWeight s₂ hAdj ≫
        eqToHom (congrArg (fun a ↦ a.vertex v) hs.symm) := by
  subst hs; simp

private lemma walkWeight_congr' {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {u u' v : Fin n → Bool} (hu : u = u')
    (p : (SimpleGraph.hypercubeGraph n).Walk u v) :
    walkWeight s (p.copy hu rfl) = eqToHom (congrArg s.vertex hu.symm) ≫ walkWeight s p := by
  subst hu; simp

/-- Conservativity is preserved by the lower source facet projection `tildeAlpha I`. -/
theorem isConservative_tildeAlpha {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : IsConservative s) :
    IsConservative (hWide := facetSubgroupoids_isWide hWide I) (tildeAlpha I s) :=
  (isConservative_iff_allTwoFacesCommute _).mpr
    (allTwoFacesCommute_tildeAlpha I ((isConservative_iff_allTwoFacesCommute s).mp hs))

/-- Conservativity is preserved by the upper target facet projection `tildeBeta I`. -/
theorem isConservative_tildeBeta {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : IsConservative s) :
    IsConservative (hWide := facetSubgroupoids_isWide hWide I) (tildeBeta I s) :=
  (isConservative_iff_allTwoFacesCommute _).mpr
    (allTwoFacesCommute_tildeBeta I ((isConservative_iff_allTwoFacesCommute s).mp hs))

private lemma idAlong_I_edge_val {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1))
    (A : ObjectiveSkeleton (wideFamilyGroupoid (facetSubgroupoids Z I)
      (facetSubgroupoids_isWide hWide I)))
    (x : Fin (n + 1) → Bool) (hx : x I = false) :
    ((idAlong (Z := wideFamilyGroupoid Z hWide) I A).edge I x hx).1 =
      eqToHom (by
        simp only [idAlong_vertex]
        congr 1
        ext j
        exact (Function.update_of_ne (Fin.succAbove_ne I j) true x).symm) := by
  have hα : tildeAlpha I (idAlong (Z := wideFamilyGroupoid Z hWide) I A) = A :=
    tildeAlpha_idAlong (Z := wideFamilyGroupoid Z hWide) I A
  have hβ : tildeBeta I (idAlong (Z := wideFamilyGroupoid Z hWide) I A) = A :=
    tildeBeta_idAlong (Z := wideFamilyGroupoid Z hWide) I A
  have hba : tildeBeta I (idAlong (Z := wideFamilyGroupoid Z hWide) I A) =
      tildeAlpha I (idAlong (Z := wideFamilyGroupoid Z hWide) I A) :=
    hβ.trans hα.symm
  have hcomp : compAlong I (idAlong (Z := wideFamilyGroupoid Z hWide) I A)
      (idAlong (Z := wideFamilyGroupoid Z hWide) I A) hba =
      idAlong (Z := wideFamilyGroupoid Z hWide) I A :=
    (compAlong_congr_right I (idAlong (Z := wideFamilyGroupoid Z hWide) I A)
      (congrArg (idAlong (Z := wideFamilyGroupoid Z hWide) I) hα)
      (tildeBeta_idAlong (Z := wideFamilyGroupoid Z hWide) I
        (tildeAlpha I (idAlong (Z := wideFamilyGroupoid Z hWide) I A))) hba).symm.trans
      (compAlong_id_left I (idAlong (Z := wideFamilyGroupoid Z hWide) I A))
  have he_heq :
      HEq ((idAlong (Z := wideFamilyGroupoid Z hWide) I A).edge I x hx)
        (zComp (wideFamilyGroupoid Z hWide) I
          ((idAlong (Z := wideFamilyGroupoid Z hWide) I A).edge I x hx)
          (zComp (wideFamilyGroupoid Z hWide) I
            (zEqToHom (wideFamilyGroupoid Z hWide) I
              (tildeBeta_eq_tildeAlpha_vertex_update hba hx))
            ((idAlong (Z := wideFamilyGroupoid Z hWide) I A).edge I x hx))) := by
    refine HEq.trans ?_
      (compAlong_edge_eq_heq I (idAlong (Z := wideFamilyGroupoid Z hWide) I A)
        (idAlong (Z := wideFamilyGroupoid Z hWide) I A) hba rfl x hx)
    rw [hcomp]
  have he1 := eq_of_heq he_heq
  have he1_val := congrArg Subtype.val he1
  rw [wideFamilyGroupoid_zComp_val, wideFamilyGroupoid_zComp_val,
    wideFamilyGroupoid_zEqToHom_val] at he1_val
  have hcancel := Groupoid.inv (((idAlong (Z := wideFamilyGroupoid Z hWide) I A).edge I x hx).1) ≫=
    he1_val
  rw [← Category.assoc, Groupoid.inv_comp, Category.id_comp] at hcancel
  have hinv_eq := (eqToHom
    (tildeBeta_eq_tildeAlpha_vertex_update hba hx).symm) ≫= hcancel
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] at hinv_eq
  exact hinv_eq.symm

private lemma projAdj {n : ℕ} (I : Fin (n + 1)) {x w : Fin (n + 1) → Bool}
    (hAdj : (SimpleGraph.hypercubeGraph (n + 1)).Adj x w) (hxw : x I = w I) :
    (SimpleGraph.hypercubeGraph n).Adj
      (fun j ↦ x (I.succAbove j)) (fun j ↦ w (I.succAbove j)) := by
  rcases hypercubeAdj_iff_adjFrom_or_symm'.mp hAdj with h | h
  · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
    rcases Fin.eq_self_or_eq_succAbove I K with hKI | ⟨j, rfl⟩
    · exact absurd hxw (by
        rw [hKI] at hK
        rw [(adjFromAt_iff.mp hK).1, (adjFromAt_iff.mp hK).2.1]
        exact Bool.false_ne_true)
    · exact hypercubeAdj_iff_adjFrom_or_symm'.mpr (Or.inl (adjFrom_iff.mpr ⟨j, by
        rw [adjFromAt_iff] at hK ⊢
        exact ⟨hK.1, hK.2.1, fun m hm ↦ hK.2.2 _ (Fin.succAbove_right_injective.ne hm)⟩⟩))
  · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
    rcases Fin.eq_self_or_eq_succAbove I K with hKI | ⟨j, rfl⟩
    · exact absurd hxw.symm (by
        rw [hKI] at hK
        rw [(adjFromAt_iff.mp hK).1, (adjFromAt_iff.mp hK).2.1]
        exact Bool.false_ne_true)
    · exact hypercubeAdj_iff_adjFrom_or_symm'.mpr (Or.inr (adjFrom_iff.mpr ⟨j, by
        rw [adjFromAt_iff] at hK ⊢
        exact ⟨hK.1, hK.2.1, fun m hm ↦ hK.2.2 _ (Fin.succAbove_right_injective.ne hm)⟩⟩))

private def projWalk {n : ℕ} (I : Fin (n + 1)) :
    ∀ {x y : Fin (n + 1) → Bool}, (SimpleGraph.hypercubeGraph (n + 1)).Walk x y →
      (SimpleGraph.hypercubeGraph n).Walk
        (fun j ↦ x (I.succAbove j)) (fun j ↦ y (I.succAbove j))
  | _, _, .nil => .nil
  | x, _, .cons (v := w) hAdj p =>
    if hxw : x I = w I then
      .cons (projAdj I hAdj hxw) (projWalk I p)
    else
      have hslice : (fun j ↦ x (I.succAbove j)) = (fun j ↦ w (I.succAbove j)) := by
        ext j
        rcases hypercubeAdj_iff_adjFrom_or_symm'.mp hAdj with h | h
        · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
          rcases Fin.eq_self_or_eq_succAbove I K with hKI | ⟨m, rfl⟩
          · rw [hKI] at hK
            exact (adjFromAt_iff.mp hK).2.2 _ (Fin.succAbove_ne I j)
          · exact absurd ((adjFromAt_iff.mp hK).2.2 I (Fin.succAbove_ne I m).symm) hxw
        · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
          rcases Fin.eq_self_or_eq_succAbove I K with hKI | ⟨m, rfl⟩
          · rw [hKI] at hK
            exact ((adjFromAt_iff.mp hK).2.2 _ (Fin.succAbove_ne I j)).symm
          · exact absurd ((adjFromAt_iff.mp hK).2.2 I (Fin.succAbove_ne I m).symm).symm hxw
      (projWalk I p).copy hslice.symm rfl

private lemma stepWeight_idAlong {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1))
    (A : ObjectiveSkeleton (wideFamilyGroupoid (facetSubgroupoids Z I)
      (facetSubgroupoids_isWide hWide I)))
    {x w : Fin (n + 1) → Bool} (hAdj : (SimpleGraph.hypercubeGraph (n + 1)).Adj x w) :
    stepWeight (idAlong (Z := wideFamilyGroupoid Z hWide) I A) hAdj =
      eqToHom (idAlong_vertex (Z := wideFamilyGroupoid Z hWide) I A x) ≫
        walkWeight (hWide := facetSubgroupoids_isWide hWide I) A
          (projWalk I (.cons hAdj .nil)) ≫
        eqToHom (idAlong_vertex (Z := wideFamilyGroupoid Z hWide) I A w).symm := by
  by_cases hxw : x I = w I
  · dsimp only [projWalk]
    rw [dite_eq_left hxw, walkWeight_cons, walkWeight_nil, Category.comp_id]
    have hadj_sub := projAdj I hAdj hxw
    cases hxI : x I
    · have hwI : w I = false := hxw.symm.trans hxI
      have hx' : insertCoord I false (fun j ↦ x (I.succAbove j)) = x := by
        rw [← hxI, eq_insertCoord_self]
      have hw' : insertCoord I false (fun j ↦ w (I.succAbove j)) = w := by
        rw [← hwI, eq_insertCoord_self]
      rw [stepWeight_congr' (idAlong (Z := wideFamilyGroupoid Z hWide) I A)
        hx'.symm hw'.symm hAdj (adj_insertCoord I false hadj_sub)]
      have hα : tildeAlpha I (idAlong (Z := wideFamilyGroupoid Z hWide) I A) = A :=
        tildeAlpha_idAlong (Z := wideFamilyGroupoid Z hWide) I A
      have hlift := walkWeight_liftFacetWalk_false
        (idAlong (Z := wideFamilyGroupoid Z hWide) I A) I (.cons hadj_sub .nil)
      simp only [liftFacetWalk_cons, liftFacetWalk_nil, walkWeight_cons, walkWeight_nil,
        Category.comp_id] at hlift
      rw [hlift, stepWeight_congr_skeleton (hWide := facetSubgroupoids_isWide hWide I) hα hadj_sub]
      simp [Category.assoc]
    · have hwI : w I = true := hxw.symm.trans hxI
      have hx' : insertCoord I true (fun j ↦ x (I.succAbove j)) = x := by
        rw [← hxI, eq_insertCoord_self]
      have hw' : insertCoord I true (fun j ↦ w (I.succAbove j)) = w := by
        rw [← hwI, eq_insertCoord_self]
      rw [stepWeight_congr' (idAlong (Z := wideFamilyGroupoid Z hWide) I A)
        hx'.symm hw'.symm hAdj (adj_insertCoord I true hadj_sub)]
      have hβ : tildeBeta I (idAlong (Z := wideFamilyGroupoid Z hWide) I A) = A :=
        tildeBeta_idAlong (Z := wideFamilyGroupoid Z hWide) I A
      have hlift := walkWeight_liftFacetWalk_true
        (idAlong (Z := wideFamilyGroupoid Z hWide) I A) I (.cons hadj_sub .nil)
      simp only [liftFacetWalk_cons, liftFacetWalk_nil, walkWeight_cons, walkWeight_nil,
        Category.comp_id] at hlift
      rw [hlift, stepWeight_congr_skeleton (hWide := facetSubgroupoids_isWide hWide I) hβ hadj_sub]
      simp [Category.assoc]
  · dsimp only [projWalk]
    rw [dite_eq_right hxw,
      walkWeight_congr' (hWide := facetSubgroupoids_isWide hWide I) A _ .nil, walkWeight_nil]
    cases hxI : x I
    · have hwI : w I = true :=
        Bool.eq_true_of_not_eq_false (fun hw ↦ hxw (hxI.trans hw.symm))
      have hslice : (fun j ↦ x (I.succAbove j)) = (fun j ↦ w (I.succAbove j)) := by
        ext j
        rcases hypercubeAdj_iff_adjFrom_or_symm'.mp hAdj with h | h
        · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
          rcases Fin.eq_self_or_eq_succAbove I K with hKI | ⟨m, rfl⟩
          · rw [hKI] at hK
            exact (adjFromAt_iff.mp hK).2.2 _ (Fin.succAbove_ne I j)
          · exact absurd ((adjFromAt_iff.mp hK).2.2 I (Fin.succAbove_ne I m).symm) hxw
        · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
          rcases Fin.eq_self_or_eq_succAbove I K with hKI | ⟨m, rfl⟩
          · rw [hKI] at hK
            exact ((adjFromAt_iff.mp hK).2.2 _ (Fin.succAbove_ne I j)).symm
          · exact absurd ((adjFromAt_iff.mp hK).2.2 I (Fin.succAbove_ne I m).symm).symm hxw
      have hx' : insertCoord I false (fun j ↦ x (I.succAbove j)) = x := by
        rw [← hxI, eq_insertCoord_self]
      have hw' : insertCoord I true (fun j ↦ x (I.succAbove j)) = w := by
        rw [hslice, ← hwI, eq_insertCoord_self]
      have hAdj' : (SimpleGraph.hypercubeGraph (n + 1)).Adj
          (insertCoord I false (fun j ↦ x (I.succAbove j)))
          (insertCoord I true (fun j ↦ x (I.succAbove j))) := by
        rw [hx', hw']; exact hAdj
      rw [stepWeight_congr' (idAlong (Z := wideFamilyGroupoid Z hWide) I A)
          hx'.symm hw'.symm hAdj hAdj',
        stepWeight_bridgeStep I (idAlong (Z := wideFamilyGroupoid Z hWide) I A)
          (fun j ↦ x (I.succAbove j)) hAdj',
        bridgeStep_def, idAlong_I_edge_val]
      simp
    · have hwI : w I = false := by
        cases hw : w I
        · rfl
        · exact absurd (hxI.trans hw.symm) hxw
      have hslice : (fun j ↦ w (I.succAbove j)) = (fun j ↦ x (I.succAbove j)) := by
        ext j
        rcases hypercubeAdj_iff_adjFrom_or_symm'.mp hAdj.symm with h | h
        · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
          rcases Fin.eq_self_or_eq_succAbove I K with hKI | ⟨m, rfl⟩
          · rw [hKI] at hK
            exact (adjFromAt_iff.mp hK).2.2 _ (Fin.succAbove_ne I j)
          · exact absurd ((adjFromAt_iff.mp hK).2.2 I (Fin.succAbove_ne I m).symm).symm hxw
        · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
          rcases Fin.eq_self_or_eq_succAbove I K with hKI | ⟨m, rfl⟩
          · rw [hKI] at hK
            exact ((adjFromAt_iff.mp hK).2.2 _ (Fin.succAbove_ne I j)).symm
          · exact absurd ((adjFromAt_iff.mp hK).2.2 I (Fin.succAbove_ne I m).symm) hxw
      have hw' : insertCoord I false (fun j ↦ w (I.succAbove j)) = w := by
        rw [← hwI, eq_insertCoord_self]
      have hx' : insertCoord I true (fun j ↦ w (I.succAbove j)) = x := by
        rw [hslice, ← hxI, eq_insertCoord_self]
      have hAdj' : (SimpleGraph.hypercubeGraph (n + 1)).Adj
          (insertCoord I false (fun j ↦ w (I.succAbove j)))
          (insertCoord I true (fun j ↦ w (I.succAbove j))) := by
        rw [hw', hx']; exact hAdj.symm
      rw [← groupoid_inv_inv' (stepWeight
          (idAlong (Z := wideFamilyGroupoid Z hWide) I A) hAdj),
        ← stepWeight_symm,
        stepWeight_congr' (idAlong (Z := wideFamilyGroupoid Z hWide) I A)
          hw'.symm hx'.symm hAdj.symm hAdj',
        stepWeight_bridgeStep I (idAlong (Z := wideFamilyGroupoid Z hWide) I A)
          (fun j ↦ w (I.succAbove j)) hAdj',
        bridgeStep_def, idAlong_I_edge_val]
      simp [Groupoid.inv_eq_inv, inv_eqToHom]

private lemma walkWeight_idAlong {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1))
    (A : ObjectiveSkeleton (wideFamilyGroupoid (facetSubgroupoids Z I)
      (facetSubgroupoids_isWide hWide I)))
    {x y : Fin (n + 1) → Bool} (p : (SimpleGraph.hypercubeGraph (n + 1)).Walk x y) :
    walkWeight (idAlong (Z := wideFamilyGroupoid Z hWide) I A) p =
      eqToHom (idAlong_vertex (Z := wideFamilyGroupoid Z hWide) I A x) ≫
        walkWeight (hWide := facetSubgroupoids_isWide hWide I) A (projWalk I p) ≫
        eqToHom (idAlong_vertex (Z := wideFamilyGroupoid Z hWide) I A y).symm := by
  induction p with
  | nil => simp [projWalk]
  | @cons x w y hAdj p ih =>
    rw [walkWeight_cons, stepWeight_idAlong I A hAdj, ih]
    dsimp only [projWalk]
    by_cases hxw : x I = w I
    · simp only [dite_eq_left hxw,
        walkWeight_cons (hWide := facetSubgroupoids_isWide hWide I),
        walkWeight_nil (hWide := facetSubgroupoids_isWide hWide I)]
      simp [Category.assoc]
    · simp only [dite_eq_right hxw,
        walkWeight_congr' (hWide := facetSubgroupoids_isWide hWide I),
        walkWeight_nil (hWide := facetSubgroupoids_isWide hWide I)]
      simp [Category.assoc]

/-- Conservativity is preserved by the identity extension `idAlong I`. -/
theorem isConservative_idAlong {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1))
    {A : ObjectiveSkeleton (wideFamilyGroupoid (facetSubgroupoids Z I)
      (facetSubgroupoids_isWide hWide I))}
    (hA : IsConservative (hWide := facetSubgroupoids_isWide hWide I) A) :
    IsConservative (idAlong (Z := wideFamilyGroupoid Z hWide) I A) := by
  rw [isConservative_def] at hA ⊢
  intro x p
  rw [walkWeight_idAlong I A p, hA _ (projWalk I p)]
  simp

/-- 2-face commutativity is preserved by the identity extension `idAlong I`. -/
theorem allTwoFacesCommute_idAlong {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1))
    {A : ObjectiveSkeleton (wideFamilyGroupoid (facetSubgroupoids Z I)
      (facetSubgroupoids_isWide hWide I))}
    (hA : AllTwoFacesCommute (hWide := facetSubgroupoids_isWide hWide I) A) :
    AllTwoFacesCommute (idAlong (Z := wideFamilyGroupoid Z hWide) I A) :=
  (isConservative_iff_allTwoFacesCommute _).mp
    (isConservative_idAlong I ((isConservative_iff_allTwoFacesCommute A).mpr hA))

private lemma adj_flipCoord {n : ℕ} (I : Fin (n + 1)) {x w : Fin (n + 1) → Bool}
    (hAdj : (SimpleGraph.hypercubeGraph (n + 1)).Adj x w) :
    (SimpleGraph.hypercubeGraph (n + 1)).Adj
      (Function.update x I (!x I)) (Function.update w I (!w I)) := by
  have forward_flip : ∀ {a b : Fin (n + 1) → Bool}, AdjFrom a b →
      (SimpleGraph.hypercubeGraph (n + 1)).Adj
        (Function.update a I (!a I)) (Function.update b I (!b I)) := by
    intro a b h
    obtain ⟨K, hK⟩ := adjFrom_iff.mp h
    obtain ⟨haK, rfl⟩ := adjFromAt_iff_eq_update.mp hK
    by_cases hKI : K = I
    · subst hKI
      refine hypercubeAdj_iff_adjFrom_or_symm'.mpr (Or.inr (adjFrom_iff.mpr ⟨K, ?_⟩))
      rw [adjFromAt_iff_eq_update]
      refine ⟨by simp, ?_⟩
      ext j
      by_cases hj : j = K
      · subst hj; simp [haK]
      · simp [hj]
    · refine hypercubeAdj_iff_adjFrom_or_symm'.mpr (Or.inl (adjFrom_iff.mpr ⟨K, ?_⟩))
      rw [adjFromAt_iff_eq_update]
      refine ⟨by rw [Function.update_of_ne hKI]; exact haK, ?_⟩
      rw [Function.update_of_ne (Ne.symm hKI), Function.update_comm (Ne.symm hKI)]
  rcases hypercubeAdj_iff_adjFrom_or_symm'.mp hAdj with h | h
  · exact forward_flip h
  · exact (forward_flip h).symm

private def flipWalk {n : ℕ} (I : Fin (n + 1)) :
    ∀ {x y : Fin (n + 1) → Bool}, (SimpleGraph.hypercubeGraph (n + 1)).Walk x y →
      (SimpleGraph.hypercubeGraph (n + 1)).Walk
        (Function.update x I (!x I)) (Function.update y I (!y I))
  | _, _, .nil => .nil
  | _, _, .cons hAdj q => .cons (adj_flipCoord I hAdj) (flipWalk I q)

private lemma stepWeight_invAlong {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {x w : Fin (n + 1) → Bool} (hAdj : (SimpleGraph.hypercubeGraph (n + 1)).Adj x w) :
    stepWeight (invAlong I s) hAdj =
      eqToHom (invAlong_vertex I s x) ≫
        stepWeight s (adj_flipCoord I hAdj) ≫
        eqToHom (invAlong_vertex I s w).symm := by
  have forward_step : ∀ {a b : Fin (n + 1) → Bool} (h : AdjFrom a b)
      (hAdj' : (SimpleGraph.hypercubeGraph (n + 1)).Adj a b),
      stepWeight (invAlong I s) hAdj' =
        eqToHom (invAlong_vertex I s a) ≫
          stepWeight s (adj_flipCoord I hAdj') ≫
          eqToHom (invAlong_vertex I s b).symm := by
    intro a b h hAdj'
    obtain ⟨K, hK⟩ := adjFrom_iff.mp h
    obtain ⟨haK, rfl⟩ := adjFromAt_iff_eq_update.mp hK
    rw [stepWeight_of_adjFrom (invAlong I s) hAdj' h,
      directedEdgeWeight_eq_of_adjFromAt (invAlong I s) h (adjFromAt_update haK)]
    by_cases hKI : K = I
    · subst hKI
      have hfl1 : Function.update a K (!a K) = Function.update a K true := by simp [haK]
      have hfl2 : Function.update (Function.update a K true) K
          (!(Function.update a K true K)) = a := by
        ext j
        by_cases hj : j = K
        · subst hj; simp [haK]
        · simp [hj]
      have hadj_rev : AdjFrom (Function.update (Function.update a K true) K
          (!(Function.update a K true K))) (Function.update a K (!a K)) := by
        rw [hfl1, hfl2]; exact adjFrom_iff.mpr ⟨K, adjFromAt_update haK⟩
      have hfl2K : Function.update (Function.update a K true) K
          (!(Function.update a K true K)) K = false := by
        rw [hfl2]; exact haK
      rw [stepWeight_of_adjFrom_symm s (adj_flipCoord K hAdj') hadj_rev,
        directedEdgeWeight_eq_of_adjFromAt s hadj_rev
          (adjFromAt_iff_eq_update.mpr ⟨hfl2K,
            hfl1.trans (congrFun (congrFun (congrArg Function.update hfl2.symm) K) true)⟩)]
      have he1 := zHom_lhs_eq_of_heq hWide hWide
        ((invAlong_vertex K s a).trans (congrArg s.vertex hfl1))
        ((invAlong_vertex K s (Function.update a K true)).trans (congrArg s.vertex hfl2)) rfl
        (invAlong_edge_eq_heq K s rfl a haK)
      have he2 := zHom_lhs_eq_of_heq hWide hWide (congrArg s.vertex hfl2)
        (congrArg s.vertex (congrFun (congrFun (congrArg Function.update hfl2) K) true)) rfl
        (ObjectiveSkeleton.edge_congr_heq s rfl hfl2 hfl2K haK)
      rw [he1, wideFamilyGroupoid_zInv_val, he2]
      simp [Groupoid.inv_eq_inv, inv_eqToHom, Category.assoc]
    · have haK' : (Function.update a I (!a I)) K = false := by
        rw [Function.update_of_ne hKI]; exact haK
      have hcomm : Function.update (Function.update a K true) I (!(Function.update a K true I)) =
          Function.update (Function.update a I (!a I)) K true := by
        rw [Function.update_of_ne (Ne.symm hKI), Function.update_comm (Ne.symm hKI)]
      have hadj_fwd : AdjFrom (Function.update a I (!a I))
          (Function.update (Function.update a K true) I (!(Function.update a K true I))) := by
        rw [hcomm]; exact adjFrom_iff.mpr ⟨K, adjFromAt_update haK'⟩
      rw [stepWeight_of_adjFrom s (adj_flipCoord I hAdj') hadj_fwd,
        directedEdgeWeight_eq_of_adjFromAt s hadj_fwd
          (adjFromAt_iff_eq_update.mpr ⟨haK', hcomm⟩)]
      have he1 := zHom_lhs_eq_of_heq hWide hWide
        (invAlong_vertex I s a)
        ((invAlong_vertex I s (Function.update a K true)).trans (congrArg s.vertex hcomm)) rfl
        (invAlong_edge_ne_heq I s hKI a haK)
      rw [he1]
      simp [Category.assoc]
  rcases hypercubeAdj_iff_adjFrom_or_symm'.mp hAdj with h | h
  · exact forward_step h hAdj
  · rw [← groupoid_inv_inv' (stepWeight (invAlong I s) hAdj), ← stepWeight_symm,
      forward_step h hAdj.symm,
      stepWeight_congr' s rfl rfl (adj_flipCoord I hAdj.symm) (adj_flipCoord I hAdj).symm,
      stepWeight_symm s (adj_flipCoord I hAdj)]
    simp [Groupoid.inv_eq_inv, inv_eqToHom, Category.assoc]

private lemma walkWeight_invAlong {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {x y : Fin (n + 1) → Bool} (p : (SimpleGraph.hypercubeGraph (n + 1)).Walk x y) :
    walkWeight (invAlong I s) p =
      eqToHom (invAlong_vertex I s x) ≫
        walkWeight s (flipWalk I p) ≫
        eqToHom (invAlong_vertex I s y).symm := by
  induction p with
  | nil => simp [flipWalk]
  | cons hAdj p ih =>
    rw [flipWalk, walkWeight_cons, walkWeight_cons, stepWeight_invAlong I s hAdj, ih]
    simp [Category.assoc]

/-- Conservativity is preserved by the directional inverse `invAlong I`. -/
theorem isConservative_invAlong {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : IsConservative s) :
    IsConservative (invAlong I s) := by
  rw [isConservative_def] at hs ⊢
  intro x p
  rw [walkWeight_invAlong I s p, hs _ (flipWalk I p)]
  simp

/-- 2-face commutativity is preserved by the directional inverse `invAlong I`. -/
theorem allTwoFacesCommute_invAlong {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : AllTwoFacesCommute s) :
    AllTwoFacesCommute (invAlong I s) :=
  (isConservative_iff_allTwoFacesCommute _).mp
    (isConservative_invAlong I ((isConservative_iff_allTwoFacesCommute s).mpr hs))

private lemma twoFace_compAlong_of_ne {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s t : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : AllTwoFacesCommute s) (ht : AllTwoFacesCommute t)
    (h : tildeBeta I t = tildeAlpha I s)
    {J K : Fin (n + 1)} (hJK : J ≠ K) (hJI : J ≠ I) (hKI : K ≠ I)
    (x₀ : Fin (n + 1) → Bool) (hxJ : x₀ J = false) (hxK : x₀ K = false) :
    TwoFaceCommutes (compAlong I s t h) hJK x₀ hxJ hxK := by
  rw [allTwoFacesCommute_def] at hs ht
  rw [twoFaceCommutes_def]
  by_cases hxI : x₀ I = false
  · have hxJI : (Function.update x₀ J true) I = false := by
      rw [Function.update_of_ne (Ne.symm hJI)]; exact hxI
    have hxKI : (Function.update x₀ K true) I = false := by
      rw [Function.update_of_ne (Ne.symm hKI)]; exact hxI
    have hxJKI : (Function.update (Function.update x₀ J true) K true) I = false := by
      rw [Function.update_of_ne (Ne.symm hKI)]; exact hxJI
    have hxKJI : (Function.update (Function.update x₀ K true) J true) I = false := by
      rw [Function.update_of_ne (Ne.symm hJI)]; exact hxKI
    have e1 := zHom_lhs_eq_of_heq hWide hWide (by simp [hxI]) (by simp [hxJI]) rfl
      (compAlong_edge_ne_false_heq I s t h hJI hxJ hxI)
    have e2 := zHom_lhs_eq_of_heq hWide hWide (by simp [hxJI]) (by simp [hxJKI]) rfl
      (compAlong_edge_ne_false_heq I s t h hKI
        (by rw [Function.update_of_ne (Ne.symm hJK)]; exact hxK) hxJI)
    have e3 := zHom_lhs_eq_of_heq hWide hWide (by simp [hxI]) (by simp [hxKI]) rfl
      (compAlong_edge_ne_false_heq I s t h hKI hxK hxI)
    have e4 := zHom_lhs_eq_of_heq hWide hWide (by simp [hxKI]) (by simp [hxKJI]) rfl
      (compAlong_edge_ne_false_heq I s t h hJI
        (by rw [Function.update_of_ne hJK]; exact hxJ) hxKI)
    have h2f := ht J K hJK x₀ hxJ hxK
    rw [twoFaceCommutes_def] at h2f
    have h2f' := reassoc_of% h2f
    rw [e1, e2, e3, e4]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    simp only [h2f', eqToHom_trans]
  · have hxJI : (Function.update x₀ J true) I ≠ false := by
      rw [Function.update_of_ne (Ne.symm hJI)]; exact hxI
    have hxKI : (Function.update x₀ K true) I ≠ false := by
      rw [Function.update_of_ne (Ne.symm hKI)]; exact hxI
    have hxJKI : (Function.update (Function.update x₀ J true) K true) I ≠ false := by
      rw [Function.update_of_ne (Ne.symm hKI)]; exact hxJI
    have hxKJI : (Function.update (Function.update x₀ K true) J true) I ≠ false := by
      rw [Function.update_of_ne (Ne.symm hJI)]; exact hxKI
    have e1 := zHom_lhs_eq_of_heq hWide hWide (by simp [hxI]) (by simp [hxJI]) rfl
      (compAlong_edge_ne_true_heq I s t h hJI hxJ hxI)
    have e2 := zHom_lhs_eq_of_heq hWide hWide (by simp [hxJI]) (by simp [hxJKI]) rfl
      (compAlong_edge_ne_true_heq I s t h hKI
        (by rw [Function.update_of_ne (Ne.symm hJK)]; exact hxK) hxJI)
    have e3 := zHom_lhs_eq_of_heq hWide hWide (by simp [hxI]) (by simp [hxKI]) rfl
      (compAlong_edge_ne_true_heq I s t h hKI hxK hxI)
    have e4 := zHom_lhs_eq_of_heq hWide hWide (by simp [hxKI]) (by simp [hxKJI]) rfl
      (compAlong_edge_ne_true_heq I s t h hJI
        (by rw [Function.update_of_ne hJK]; exact hxJ) hxKI)
    have h2f := hs J K hJK x₀ hxJ hxK
    rw [twoFaceCommutes_def] at h2f
    have h2f' := reassoc_of% h2f
    rw [e1, e2, e3, e4]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    simp only [h2f', eqToHom_trans]

private lemma twoFace_compAlong_I_left {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s t : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : AllTwoFacesCommute s) (ht : AllTwoFacesCommute t)
    (h : tildeBeta I t = tildeAlpha I s)
    {K : Fin (n + 1)} (hIK : I ≠ K)
    (x₀ : Fin (n + 1) → Bool) (hxI : x₀ I = false) (hxK : x₀ K = false) :
    TwoFaceCommutes (compAlong I s t h) hIK x₀ hxI hxK := by
  rw [allTwoFacesCommute_def] at hs ht
  rw [twoFaceCommutes_def]
  have hxKI : (Function.update x₀ K true) I = false := by
    rw [Function.update_of_ne hIK]; exact hxI
  have hxI_true : (Function.update x₀ I true) I ≠ false := by simp
  have hxKI_true : (Function.update (Function.update x₀ K true) I true) I ≠ false := by simp
  have hxIK_true : (Function.update (Function.update x₀ I true) K true) I ≠ false := by
    rw [Function.update_of_ne hIK]; simp
  have e1 := zHom_lhs_eq_of_heq hWide hWide (by simp [hxI]) (by simp) rfl
    (compAlong_edge_eq_heq I s t h rfl x₀ hxI)
  rw [wideFamilyGroupoid_zComp_val, wideFamilyGroupoid_zComp_val, wideFamilyGroupoid_zEqToHom_val]
    at e1
  have e2 := zHom_lhs_eq_of_heq hWide hWide (by simp) (by simp [hxIK_true]) rfl
    (compAlong_edge_ne_true_heq I s t h (Ne.symm hIK)
      (by rw [Function.update_of_ne (Ne.symm hIK)]; exact hxK) hxI_true)
  have e3 := zHom_lhs_eq_of_heq hWide hWide (by simp [hxI]) (by simp [hxKI]) rfl
    (compAlong_edge_ne_false_heq I s t h (Ne.symm hIK) hxK hxI)
  have e4 := zHom_lhs_eq_of_heq hWide hWide (by simp [hxKI]) (by simp) rfl
    (compAlong_edge_eq_heq I s t h rfl (Function.update x₀ K true) hxKI)
  rw [wideFamilyGroupoid_zComp_val, wideFamilyGroupoid_zComp_val, wideFamilyGroupoid_zEqToHom_val]
    at e4
  have h2f_s0 := hs I K hIK x₀ hxI hxK
  have h2f_t0 := ht I K hIK x₀ hxI hxK
  rw [twoFaceCommutes_def] at h2f_s0 h2f_t0
  have h2f_s := reassoc_of% h2f_s0
  have h2f_t := reassoc_of% h2f_t0
  have hmid_edge :
      CategoryStruct.comp
        (eqToHom (tildeBeta_eq_tildeAlpha_vertex_update h hxI)) (s.edge K x₀ hxK).1 =
      CategoryStruct.comp
        (t.edge K (Function.update x₀ I true)
          (by rw [Function.update_of_ne (Ne.symm hIK)]; exact hxK)).1
        (eqToHom ((congrArg t.vertex (Function.update_comm hIK true true x₀)).trans
          (tildeBeta_eq_tildeAlpha_vertex_update h hxKI))) := by
    rcases Fin.eq_self_or_eq_succAbove I K with hIK' | ⟨k, rfl⟩
    · exact absurd hIK'.symm hIK
    · let u₀ : Fin n → Bool := fun j ↦ x₀ (I.succAbove j)
      have hu₀_k : u₀ k = false := by simpa [u₀] using hxK
      have hx0 : insertCoord I false u₀ = x₀ := by rw [← hxI, eq_insertCoord_self]
      have hx1 : insertCoord I true u₀ = Function.update x₀ I true := by
        ext m
        rcases Fin.eq_self_or_eq_succAbove I m with rfl | ⟨r, rfl⟩
        · simp
        · simp [u₀, Fin.succAbove_ne I r]
      have hx1_up : insertCoord I true (Function.update u₀ k true) =
          Function.update (Function.update x₀ (I.succAbove k) true) I true := by
        ext m
        rcases Fin.eq_self_or_eq_succAbove I m with hIm | ⟨r, rfl⟩
        · rw [hIm]; simp
        · by_cases hrk : r = k
          · subst hrk; simp
          · simp [u₀, Fin.succAbove_right_injective.ne hrk, hrk]
      have hx0_up : insertCoord I false (Function.update u₀ k true) =
          Function.update x₀ (I.succAbove k) true := by
        ext m
        rcases Fin.eq_self_or_eq_succAbove I m with hIm | ⟨r, rfl⟩
        · rw [hIm]; simp [hxI]
        · by_cases hrk : r = k
          · subst hrk; simp
          · simp [u₀, Fin.succAbove_right_injective.ne hrk, hrk]
      have hx1_comm : insertCoord I true (Function.update u₀ k true) =
          Function.update (insertCoord I true u₀) (I.succAbove k) true := by
        rw [hx1_up, hx1, Function.update_comm hIK]
      have hx0_comm : insertCoord I false (Function.update u₀ k true) =
          Function.update (insertCoord I false u₀) (I.succAbove k) true := by
        rw [hx0_up, hx0]
      have hβ : ((tildeBeta I t).edge k u₀ hu₀_k).1 =
          eqToHom (congrArg (fun a ↦ a.vertex u₀) h) ≫
            ((tildeAlpha I s).edge k u₀ hu₀_k).1 ≫
            eqToHom (congrArg (fun a ↦ a.vertex (Function.update u₀ k true)) h.symm) := by
        have hheq : HEq ((tildeBeta I t).edge k u₀ hu₀_k) ((tildeAlpha I s).edge k u₀ hu₀_k) := by
          rw [h]
        exact zHom_lhs_eq_of_heq (facetSubgroupoids_isWide hWide I)
          (facetSubgroupoids_isWide hWide I)
          (congrArg (fun a ↦ a.vertex u₀) h)
          (congrArg (fun a ↦ a.vertex (Function.update u₀ k true)) h) rfl hheq
      have h1 := zHom_lhs_eq_of_heq (facetSubgroupoids_isWide hWide I) hWide
        (tildeBeta_vertex I t u₀)
        ((tildeBeta_vertex I t (Function.update u₀ k true)).trans (congrArg t.vertex hx1_comm)) rfl
        (tildeBeta_edge_heq I t k u₀ hu₀_k)
      have h2 := zHom_lhs_eq_of_heq (facetSubgroupoids_isWide hWide I) hWide
        (tildeAlpha_vertex I s u₀)
        ((tildeAlpha_vertex I s (Function.update u₀ k true)).trans (congrArg s.vertex hx0_comm)) rfl
        (tildeAlpha_edge_heq I s k u₀ hu₀_k)
      rw [h1, h2] at hβ
      have he_t := zHom_lhs_eq_of_heq hWide hWide (congrArg t.vertex hx1)
        (congrArg t.vertex (hx1_comm.symm.trans
          (hx1_up.trans (Function.update_comm (Ne.symm hIK) true true x₀)))) rfl
        (ObjectiveSkeleton.edge_congr_heq t rfl hx1 (by simpa using hu₀_k)
          (by rw [Function.update_of_ne (Ne.symm hIK)]; exact hxK))
      have he_s := zHom_lhs_eq_of_heq hWide hWide (congrArg s.vertex hx0)
        (congrArg s.vertex (hx0_comm.symm.trans hx0_up)) rfl
        (ObjectiveSkeleton.edge_congr_heq s rfl hx0 (by simpa using hu₀_k) hxK)
      rw [he_t, he_s] at hβ
      have hβ' := eqToHom ((congrArg t.vertex hx1.symm).trans (tildeBeta_vertex I t u₀).symm) ≫=
        (hβ =≫ eqToHom ((tildeBeta_vertex I t (Function.update u₀ k true)).trans
          ((congrArg t.vertex hx1_up).trans (tildeBeta_eq_tildeAlpha_vertex_update h hxKI))))
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] at hβ'
      exact hβ'.symm
  have hmid_edge' := reassoc_of% hmid_edge
  rw [e1, e2, e3, e4]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [h2f_s, hmid_edge', h2f_t]
  simp only [eqToHom_trans_assoc, eqToHom_trans]

/-- 2-face commutativity is preserved by directional composition `compAlong I`. -/
theorem allTwoFacesCommute_compAlong {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s t : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : AllTwoFacesCommute s) (ht : AllTwoFacesCommute t)
    (h : tildeBeta I t = tildeAlpha I s) :
    AllTwoFacesCommute (compAlong I s t h : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) := by
  rw [allTwoFacesCommute_def]
  intro J K hJK x₀ hxJ hxK
  by_cases hJI : J = I
  · subst hJI
    exact twoFace_compAlong_I_left J hs ht h hJK x₀ hxJ hxK
  · by_cases hKI : K = I
    · subst hKI
      have hsym := twoFace_compAlong_I_left K hs ht h (Ne.symm hJK) x₀ hxK hxJ
      rw [twoFaceCommutes_def] at hsym ⊢
      have hsym' := (hsym.symm =≫
        eqToHom (congrArg (compAlong K s t h).vertex (Function.update_comm hJK true true x₀).symm))
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hsym'
      exact hsym'
    · exact twoFace_compAlong_of_ne I hs ht h hJK hJI hKI x₀ hxJ hxK

/-- Conservativity is preserved by directional composition `compAlong I`. -/
theorem isConservative_compAlong {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s t : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : IsConservative s) (ht : IsConservative t)
    (h : tildeBeta I t = tildeAlpha I s) :
    IsConservative (compAlong I s t h : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) :=
  (isConservative_iff_allTwoFacesCommute _).mpr
    (allTwoFacesCommute_compAlong I
      ((isConservative_iff_allTwoFacesCommute s).mp hs)
      ((isConservative_iff_allTwoFacesCommute t).mp ht) h)

/-- Object wrapper for the `I`-th directional groupoid structure on conservative $(n + 1)$-skeletons
of the material $n$-groupoid. -/
@[ext]
structure MaterialDirSkeletonObj {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    (Z : Fin (n + 1) → Subgroupoid G) (hWide : ∀ K : Fin (n + 1), (Z K).IsWide)
    (I : Fin (n + 1)) : Type max u v where
  /-- Underlying conservative $n$-skeleton serving as source/target facet. -/
  as : {A : ObjectiveSkeleton (wideFamilyGroupoid (facetSubgroupoids Z I)
    (facetSubgroupoids_isWide hWide I)) //
    IsConservative (hWide := facetSubgroupoids_isWide hWide I) A}

namespace MaterialDirSkeletonObj

/-- The `I`-th directional `CategoryTheory.Groupoid` structure on conservative $(n + 1)$-skeletons
with composition given by `compAlong I`. -/
instance instGroupoid {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    (Z : Fin (n + 1) → Subgroupoid G) (hWide : ∀ K : Fin (n + 1), (Z K).IsWide)
    (I : Fin (n + 1)) : Groupoid.{max u v, max u v} (MaterialDirSkeletonObj Z hWide I) where
  Hom A C := {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide) //
    IsConservative s ∧ tildeAlpha I s = A.as.1 ∧ tildeBeta I s = C.as.1}
  id A :=
    have hα : tildeAlpha I (idAlong (Z := wideFamilyGroupoid Z hWide) I A.as.1) = A.as.1 :=
      tildeAlpha_idAlong (Z := wideFamilyGroupoid Z hWide) I A.as.1
    have hβ : tildeBeta I (idAlong (Z := wideFamilyGroupoid Z hWide) I A.as.1) = A.as.1 :=
      tildeBeta_idAlong (Z := wideFamilyGroupoid Z hWide) I A.as.1
    ⟨idAlong (Z := wideFamilyGroupoid Z hWide) I A.as.1, isConservative_idAlong I A.as.2, hα, hβ⟩
  comp f g := ⟨compAlong I g.1 f.1 (f.2.2.2.trans g.2.2.1.symm),
    isConservative_compAlong I g.2.1 f.2.1 _,
    (tildeAlpha_compAlong I g.1 f.1 _).trans f.2.2.1,
    (tildeBeta_compAlong I g.1 f.1 _).trans g.2.2.2⟩
  inv f := ⟨invAlong I f.1, isConservative_invAlong I f.2.1,
    (tildeAlpha_invAlong I f.1).trans f.2.2.2,
    (tildeBeta_invAlong I f.1).trans f.2.2.1⟩
  id_comp f := Subtype.ext <|
    (compAlong_congr_right I f.1 (congrArg (idAlong I) f.2.2.1.symm) _ _).trans
      (compAlong_id_left I f.1)
  comp_id f := Subtype.ext <|
    (compAlong_congr_left I f.1 (congrArg (idAlong I) f.2.2.2.symm) _ _).trans
      (compAlong_id_right I f.1)
  assoc f g h := Subtype.ext (compAlong_assoc I f.1 g.1 h.1 _ _ _ _)
  inv_comp f := Subtype.ext <|
    (compAlong_inv_left I f.1).trans (congrArg (idAlong I) f.2.2.2)
  comp_inv f := Subtype.ext <|
    (compAlong_inv_right I f.1).trans (congrArg (idAlong I) f.2.2.1)

end MaterialDirSkeletonObj

end MaterialNGroupoidClosure

section MaterialCoreGroupoid

private lemma update_ne_originVertex' {n : ℕ} (u : Fin n → Bool) (J : Fin n) :
    Function.update u J true ≠ originVertex n := by
  intro h
  have hJ := congrFun h J
  rw [Function.update_self, originVertex_apply] at hJ
  exact Bool.false_ne_true.symm hJ

/-- Membership in an `Fin`-indexed infimum of subgroupoids `⨅ I, Z I`. -/
theorem mem_iInf_arrows_iff {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {X Y : G} {φ : X ⟶ Y} :
    φ ∈ (⨅ I, Z I).arrows X Y ↔ ∀ I : Fin n, φ ∈ (Z I).arrows X Y := by
  rw [iInf, Subgroupoid.mem_sInf_arrows]
  exact ⟨fun h I ↦ h (Z I) ⟨I, rfl⟩, by rintro h _ ⟨I, rfl⟩; exact h I⟩

/-- A core skeleton is conservative if and only if all `n` of its outgoing arrows from
`originVertex n` coincide in the ambient groupoid `G`. -/
theorem IsCoreSkeleton.isConservative_iff {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)} (hs_core : IsCoreSkeleton s) :
    IsConservative s ↔
      ∀ I J : Fin n,
        (CoreGroupoidObj.coreArrow (X := ⟨s.vertex (originVertex n)⟩)
          (Y := ⟨s.vertex (onesVertex n)⟩) ⟨s, hs_core, rfl, rfl⟩ I).1 =
        (CoreGroupoidObj.coreArrow (X := ⟨s.vertex (originVertex n)⟩)
          (Y := ⟨s.vertex (onesVertex n)⟩) ⟨s, hs_core, rfl, rfl⟩ J).1 := by
  have hedge0 : ∀ I : Fin n,
      (s.edge I (originVertex n) (originVertex_apply n I)).1 =
        (CoreGroupoidObj.coreArrow (X := ⟨s.vertex (originVertex n)⟩)
          (Y := ⟨s.vertex (onesVertex n)⟩) ⟨s, hs_core, rfl, rfl⟩ I).1 ≫
          eqToHom (hs_core.vertex_eq_onesVertex
            (update_ne_originVertex' (originVertex n) I)).symm := by
    intro I
    have he := zHom_lhs_eq_of_heq hWide hWide rfl
      (hs_core.vertex_eq_onesVertex (update_ne_originVertex' (originVertex n) I)) rfl
      (CoreGroupoidObj.coreArrow_heq (X := ⟨s.vertex (originVertex n)⟩)
        (Y := ⟨s.vertex (onesVertex n)⟩) ⟨s, hs_core, rfl, rfl⟩ I).symm
    simpa using he
  have hedge_ne : ∀ (I : Fin n) (u : Fin n → Bool) (hu : u I = false) (hu0 : u ≠ originVertex n),
      (s.edge I u hu).1 =
        eqToHom ((hs_core.vertex_eq_onesVertex hu0).trans
          (hs_core.vertex_eq_onesVertex (update_ne_originVertex' u I)).symm) := by
    intro I u hu hu0
    have he := zHom_lhs_eq_of_heq hWide hWide rfl
      ((hs_core.vertex_eq_onesVertex (update_ne_originVertex' u I)).trans
        (hs_core.vertex_eq_onesVertex hu0).symm) rfl
      (((isCoreSkeleton_iff.mp hs_core) I u hu hu0).2.trans
        (heq_of_eq (zId_def (wideFamilyGroupoid Z hWide) I (s.vertex u)).symm))
    rw [wideFamilyGroupoid_zId_val] at he
    simp only [eqToHom_refl, Category.id_comp] at he
    exact he
  rw [isConservative_iff_allTwoFacesCommute, allTwoFacesCommute_def]
  constructor
  · intro hall I J
    by_cases hIJ : I = J
    · subst hIJ; rfl
    · have h2f := hall I J hIJ (originVertex n) (originVertex_apply n I) (originVertex_apply n J)
      rw [twoFaceCommutes_def] at h2f
      rw [hedge0 I, hedge0 J,
        hedge_ne J (Function.update (originVertex n) I true) _
          (update_ne_originVertex' (originVertex n) I),
        hedge_ne I (Function.update (originVertex n) J true) _
          (update_ne_originVertex' (originVertex n) J)]
        at h2f
      simp only [Category.assoc, eqToHom_trans] at h2f
      have hcancel := h2f =≫
        eqToHom (hs_core.vertex_eq_onesVertex
          (update_ne_originVertex' (Function.update (originVertex n) I true) J))
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hcancel
      exact hcancel
  · intro heq I J hIJ x₀ hxI hxJ
    rw [twoFaceCommutes_def]
    by_cases hx0 : x₀ = originVertex n
    · subst hx0
      rw [hedge0 I, hedge0 J,
        hedge_ne J (Function.update (originVertex n) I true) _
          (update_ne_originVertex' (originVertex n) I),
        hedge_ne I (Function.update (originVertex n) J true) _
          (update_ne_originVertex' (originVertex n) J),
        heq I J]
      simp only [Category.assoc, eqToHom_trans]
    · rw [hedge_ne I x₀ hxI hx0, hedge_ne J x₀ hxJ hx0,
        hedge_ne J (Function.update x₀ I true) _ (update_ne_originVertex' x₀ I),
        hedge_ne I (Function.update x₀ J true) _ (update_ne_originVertex' x₀ J)]
      simp only [eqToHom_trans]

/-- A core skeleton constructed from an `n`-tuple `f` (`[NeZero n]`) is conservative if and only
if all `n` outgoing arrows `f I` coincide in the ambient groupoid `G`. -/
theorem isConservative_coreSkeleton_iff {G : Type u} [Groupoid.{v, u} G] {n : ℕ} [NeZero n]
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (X Y : G) (f : ∀ J : Fin n, zHom (wideFamilyGroupoid Z hWide) J X Y) :
    IsConservative (CoreGroupoidObj.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f).1 ↔
      ∀ I J : Fin n, (f I).1 = (f J).1 := by
  let cHom := CoreGroupoidObj.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f
  rw [cHom.2.1.isConservative_iff]
  constructor
  · intro h I J
    have hIJ := h I J
    have hcI := congrArg Subtype.val
      (CoreGroupoidObj.coreArrow_homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f I)
    have hcJ := congrArg Subtype.val
      (CoreGroupoidObj.coreArrow_homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f J)
    have h1 := zHom_lhs_eq_of_heq hWide hWide cHom.2.2.1 cHom.2.2.2 rfl
      ((CoreGroupoidObj.coreArrow_heq ⟨cHom.1, cHom.2.1, rfl, rfl⟩ I).trans
        (CoreGroupoidObj.coreArrow_heq cHom I).symm)
    have h2 := zHom_lhs_eq_of_heq hWide hWide cHom.2.2.1 cHom.2.2.2 rfl
      ((CoreGroupoidObj.coreArrow_heq ⟨cHom.1, cHom.2.1, rfl, rfl⟩ J).trans
        (CoreGroupoidObj.coreArrow_heq cHom J).symm)
    rw [h1, hcI, h2, hcJ] at hIJ
    have hcancel := eqToHom cHom.2.2.1.symm ≫= (hIJ =≫ eqToHom cHom.2.2.2)
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] at hcancel
    exact hcancel
  · intro h I J
    have hcI := congrArg Subtype.val
      (CoreGroupoidObj.coreArrow_homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f I)
    have hcJ := congrArg Subtype.val
      (CoreGroupoidObj.coreArrow_homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f J)
    have h1 := zHom_lhs_eq_of_heq hWide hWide cHom.2.2.1 cHom.2.2.2 rfl
      ((CoreGroupoidObj.coreArrow_heq ⟨cHom.1, cHom.2.1, rfl, rfl⟩ I).trans
        (CoreGroupoidObj.coreArrow_heq cHom I).symm)
    have h2 := zHom_lhs_eq_of_heq hWide hWide cHom.2.2.1 cHom.2.2.2 rfl
      ((CoreGroupoidObj.coreArrow_heq ⟨cHom.1, cHom.2.1, rfl, rfl⟩ J).trans
        (CoreGroupoidObj.coreArrow_heq cHom J).symm)
    rw [h1, hcI, h2, hcJ, h I J]

/-- Object wrapper for the core groupoid of the material $n$-groupoid on `G`. -/
@[ext]
structure MaterialCoreObj {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    (Z : Fin n → Subgroupoid G) (hWide : ∀ I : Fin n, (Z I).IsWide) : Type u where
  /-- Underlying base object in `G`. -/
  as : G

/-- Morphism type of conservative core skeletons between `X` and `Y` in `MaterialCoreObj`. -/
abbrev MaterialCoreHom {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (X Y : MaterialCoreObj Z hWide) : Type max u v :=
  {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide) //
    IsConservative s ∧ IsCoreSkeleton s ∧
      s.vertex (originVertex n) = X.as ∧ s.vertex (onesVertex n) = Y.as}

namespace MaterialCoreObj

/-- Forget the conservativity proof of a material core morphism to view it as a coarse core
skeleton morphism. -/
def toCoarseCore {G : Type u} [Groupoid.{v, u} G] {n : ℕ} [NeZero n]
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    {X Y : MaterialCoreObj Z hWide} (s : MaterialCoreHom X Y) :
    @Quiver.Hom (CoreGroupoidObj (wideFamilyGroupoid Z hWide))
      (CoreGroupoidObj.instGroupoid (wideFamilyGroupoid Z hWide)).toQuiver ⟨X.as⟩ ⟨Y.as⟩ :=
  ⟨s.1, s.2.2⟩

/-- Construct a material core skeleton morphism `X ⟶ Y` from a common arrow in `⨅ I, Z I`. -/
def homMk {G : Type u} [Groupoid.{v, u} G] {n : ℕ} [NeZero n]
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    {X Y : MaterialCoreObj Z hWide} (φ : X.as ⟶ Y.as)
    (hφ : φ ∈ (⨅ I, Z I).arrows X.as Y.as) : MaterialCoreHom X Y :=
  let f : ∀ J : Fin n, zHom (wideFamilyGroupoid Z hWide) J X.as Y.as :=
    fun J ↦ ⟨φ, mem_iInf_arrows_iff.mp hφ J⟩
  let c := CoreGroupoidObj.homMk (X := ⟨X.as⟩) (Y := ⟨Y.as⟩) f
  ⟨c.1, (isConservative_coreSkeleton_iff X.as Y.as f).mpr (fun _ _ ↦ rfl), c.2.1, c.2.2.1, c.2.2.2⟩

/-- Extract the underlying common ambient arrow `X.as ⟶ Y.as` in `⨅ I, Z I` from a material core
skeleton morphism. -/
def coreArrow {G : Type u} [Groupoid.{v, u} G] {n : ℕ} [NeZero n]
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    {X Y : MaterialCoreObj Z hWide} (s : MaterialCoreHom X Y) :
    {φ : X.as ⟶ Y.as // φ ∈ (⨅ I, Z I).arrows X.as Y.as} :=
  let g : ∀ J : Fin n, zHom (wideFamilyGroupoid Z hWide) J X.as Y.as :=
    fun J ↦ CoreGroupoidObj.coreArrow (toCoarseCore s) J
  have hg_eq : ∀ I J : Fin n, (g I).1 = (g J).1 := by
    have hmk : (CoreGroupoidObj.homMk (X := ⟨X.as⟩) (Y := ⟨Y.as⟩) g).1 = s.1 :=
      congrArg Subtype.val
        (CoreGroupoidObj.homMk_coreArrow (X := ⟨X.as⟩) (Y := ⟨Y.as⟩) (toCoarseCore s))
    exact (isConservative_coreSkeleton_iff X.as Y.as g).mp (hmk ▸ s.2.1)
  ⟨(g 0).1, mem_iInf_arrows_iff.mpr fun J ↦ by
    rw [hg_eq 0 J]; exact (g J).2⟩

/-- Extracting the common ambient arrow from `homMk φ hφ` recovers `φ`. -/
theorem coreArrow_homMk_val {G : Type u} [Groupoid.{v, u} G] {n : ℕ} [NeZero n]
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    {X Y : MaterialCoreObj Z hWide} (φ : X.as ⟶ Y.as)
    (hφ : φ ∈ (⨅ I, Z I).arrows X.as Y.as) :
    (coreArrow (homMk φ hφ)).1 = φ := by
  dsimp only [coreArrow, homMk, toCoarseCore]
  rw [CoreGroupoidObj.coreArrow_homMk]

/-- Two material core morphisms with the same underlying common ambient arrow are equal. -/
theorem eq_of_coreArrow_val_eq {G : Type u} [Groupoid.{v, u} G] {n : ℕ} [NeZero n]
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    {X Y : MaterialCoreObj Z hWide} {s t : MaterialCoreHom X Y}
    (h : (coreArrow s).1 = (coreArrow t).1) : s = t := by
  have hco : toCoarseCore s = toCoarseCore t := by
    refine CoreGroupoidObj.eq_of_coreArrow_eq fun J ↦ ?_
    have hs_mk : (CoreGroupoidObj.homMk (X := ⟨X.as⟩) (Y := ⟨Y.as⟩)
        (CoreGroupoidObj.coreArrow (toCoarseCore s))).1 = s.1 :=
      congrArg Subtype.val
        (CoreGroupoidObj.homMk_coreArrow (X := ⟨X.as⟩) (Y := ⟨Y.as⟩) (toCoarseCore s))
    have ht_mk : (CoreGroupoidObj.homMk (X := ⟨X.as⟩) (Y := ⟨Y.as⟩)
        (CoreGroupoidObj.coreArrow (toCoarseCore t))).1 = t.1 :=
      congrArg Subtype.val
        (CoreGroupoidObj.homMk_coreArrow (X := ⟨X.as⟩) (Y := ⟨Y.as⟩) (toCoarseCore t))
    have hs_J : (CoreGroupoidObj.coreArrow (toCoarseCore s) J).1 = (coreArrow s).1 :=
      (isConservative_coreSkeleton_iff X.as Y.as
        (CoreGroupoidObj.coreArrow (toCoarseCore s))).mp (hs_mk ▸ s.2.1) J 0
    have ht_J : (CoreGroupoidObj.coreArrow (toCoarseCore t) J).1 = (coreArrow t).1 :=
      (isConservative_coreSkeleton_iff X.as Y.as
        (CoreGroupoidObj.coreArrow (toCoarseCore t))).mp (ht_mk ▸ t.2.1) J 0
    exact Subtype.ext (hs_J.trans (h.trans ht_J.symm))
  exact Subtype.ext (congrArg
    (fun x : {x : ObjectiveSkeleton (wideFamilyGroupoid Z hWide) // IsCoreSkeleton x ∧
      x.vertex (originVertex n) = X.as ∧ x.vertex (onesVertex n) = Y.as} ↦ x.1) hco)

/-- Core `CategoryTheory.Groupoid` instance for `[NeZero n]` whose morphisms `X ⟶ Y` are
conservative core skeletons with source `X.as` and target `Y.as`. -/
instance instGroupoid {G : Type u} [Groupoid.{v, u} G] {n : ℕ} [NeZero n]
    (Z : Fin n → Subgroupoid G) (hWide : ∀ I : Fin n, (Z I).IsWide) :
    Groupoid.{max u v, u} (MaterialCoreObj Z hWide) where
  Hom X Y := MaterialCoreHom X Y
  id X := homMk (𝟙 X.as) (mem_iInf_arrows_iff.mpr fun I ↦ (hWide I).id_mem X.as)
  comp s t := homMk ((coreArrow s).1 ≫ (coreArrow t).1)
    ((⨅ I, Z I).mul (coreArrow s).2 (coreArrow t).2)
  inv s := homMk (Groupoid.inv (coreArrow s).1) ((⨅ I, Z I).inv (coreArrow s).2)
  id_comp s := eq_of_coreArrow_val_eq (by simp [coreArrow_homMk_val])
  comp_id s := eq_of_coreArrow_val_eq (by simp [coreArrow_homMk_val])
  assoc s t r := eq_of_coreArrow_val_eq (by simp [coreArrow_homMk_val, Category.assoc])
  inv_comp s := eq_of_coreArrow_val_eq (by simp [coreArrow_homMk_val])
  comp_inv s := eq_of_coreArrow_val_eq (by simp [coreArrow_homMk_val])

end MaterialCoreObj

/-- Two objects in the material core groupoid (`[NeZero n]`) admit a core morphism between them if
and only if the intersection subgroupoid `⨅ I, Z I` has an arrow between their base points. -/
theorem materialCore_nonempty_hom_iff_mem_iInf {G : Type u} [Groupoid.{v, u} G] {n : ℕ} [NeZero n]
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (X Y : MaterialCoreObj Z hWide) :
    Nonempty (X ⟶ Y) ↔ Nonempty ((⨅ I, Z I).arrows X.as Y.as) := by
  constructor
  · rintro ⟨s⟩
    exact ⟨⟨(MaterialCoreObj.coreArrow s).1, (MaterialCoreObj.coreArrow s).2⟩⟩
  · rintro ⟨⟨φ, hφ⟩⟩
    exact ⟨MaterialCoreObj.homMk φ hφ⟩

end MaterialCoreGroupoid

section MaterialUniformityAndCorollary

/-- A single wide constituent subgroupoid `S` of `G` is materially uniform if its induced groupoid
is transitive (preconnected) on `G`. -/
def IsMateriallyUniform {G : Type u} [Groupoid.{v, u} G] (S : Subgroupoid G) (hS : S.IsWide) :
    Prop :=
  @IsPreconnected G (wideToGroupoid S hS).toCategory

/-- Pointwise arrow characterization of `IsMateriallyUniform`. -/
theorem isMateriallyUniform_iff {G : Type u} [Groupoid.{v, u} G]
    (S : Subgroupoid G) (hS : S.IsWide) :
    IsMateriallyUniform S hS ↔ ∀ X Y : G, Nonempty (S.arrows X Y) := by
  let instC : Category.{v} G := (wideToGroupoid S hS).toCategory
  let instG : IsGroupoid G :=
    ⟨fun {a b} f ↦ ⟨⟨(wideToGroupoid S hS).inv f,
      (wideToGroupoid S hS).comp_inv f, (wideToGroupoid S hS).inv_comp f⟩⟩⟩
  exact (@Groupoid.isPreconnected_iff_forall_nonempty_hom G instC instG).trans
    ⟨fun h X Y ↦ let ⟨f⟩ := h X Y; ⟨⟨f.1, f.2⟩⟩, fun h X Y ↦ let ⟨⟨f, hf⟩⟩ := h X Y; ⟨⟨f, hf⟩⟩⟩

/-- An $n$-constituent mixture `Z : Fin n → Subgroupoid G` is materially uniform if every pair of
points is connected by a common material isomorphism belonging to every constituent `Z I`. -/
def IsUniformMixture {G : Type u} [Groupoid.{v, u} G] {n : ℕ} (Z : Fin n → Subgroupoid G) : Prop :=
  ∀ X Y : G, Nonempty ((⨅ I, Z I).arrows X Y)

/-- Wide witness for the intersection subgroupoid `⨅ I, Z I`. -/
theorem iInf_isWide {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} (hWide : ∀ I : Fin n, (Z I).IsWide) :
    (⨅ I, Z I).IsWide :=
  ⟨fun X ↦ mem_iInf_arrows_iff.mpr fun I ↦ (hWide I).id_mem X⟩

/-- Material uniformity of a mixture `Z` is equivalent to material uniformity of the intersection
subgroupoid `⨅ I, Z I`. -/
theorem isUniformMixture_iff_isMateriallyUniform_iInf {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    (Z : Fin n → Subgroupoid G) (hWide : ∀ I : Fin n, (Z I).IsWide) :
    IsUniformMixture Z ↔ IsMateriallyUniform (⨅ I, Z I) (iInf_isWide hWide) :=
  (isMateriallyUniform_iff (⨅ I, Z I) (iInf_isWide hWide)).symm

/-- Any uniform mixture of `n` wide constituents has materially uniform individual constituents. -/
theorem isUniformMixture_imp_forall_isMateriallyUniform {G : Type u} [Groupoid.{v, u} G]
    {n : ℕ} {Z : Fin n → Subgroupoid G} (hWide : ∀ I : Fin n, (Z I).IsWide)
    (hUnif : IsUniformMixture Z) (I : Fin n) :
    IsMateriallyUniform (Z I) (hWide I) := by
  rw [isMateriallyUniform_iff]
  intro X Y
  obtain ⟨⟨φ, hφ⟩⟩ := hUnif X Y
  exact ⟨⟨φ, mem_iInf_arrows_iff.mp hφ I⟩⟩

/-- A mixture of `n` (`[NeZero n]`) wide constituents is materially uniform if and only if the
core of its material $n$-groupoid is transitive (`IsPreconnected`). -/
theorem isUniformMixture_iff_isPreconnected_materialCore {G : Type u} [Groupoid.{v, u} G]
    {n : ℕ} [NeZero n] (Z : Fin n → Subgroupoid G) (hWide : ∀ I : Fin n, (Z I).IsWide) :
    IsUniformMixture Z ↔ IsPreconnected (MaterialCoreObj Z hWide) := by
  rw [Groupoid.isPreconnected_iff_forall_nonempty_hom]
  refine ⟨fun h X Y ↦ (materialCore_nonempty_hom_iff_mem_iInf X Y).mpr (h X.as Y.as), ?_⟩
  intro h X Y
  exact (materialCore_nonempty_hom_iff_mem_iInf (⟨X⟩ : MaterialCoreObj Z hWide) ⟨Y⟩).mp
    (h ⟨X⟩ ⟨Y⟩)

/-- Specialization of the material-core transitivity criterion to wide subgroupoids of the 1-jet
groupoid $\Pi^1(\mathcal{B}) \rightrightarrows \mathcal{B}$. -/
theorem oneJet_isUniformMixture_iff_isPreconnected_materialCore
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
    {n : ℕ} [NeZero n] (Z : Fin n → Subgroupoid (OneJetObj I B))
    (hWide : ∀ K : Fin n, (Z K).IsWide) :
    IsUniformMixture Z ↔ IsPreconnected (MaterialCoreObj Z hWide) :=
  isUniformMixture_iff_isPreconnected_materialCore Z hWide

end MaterialUniformityAndCorollary

section SectionFiveContinuousSymmetryMixture

private def shearMat (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = j then 1 else if i = 0 ∧ j = 2 then s else if i = 1 ∧ j = 2 then t else 0

private lemma shearMat_zero : shearMat 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMat]

private lemma shearMat_mul (s₁ t₁ s₂ t₂ : ℝ) :
    shearMat s₁ t₁ * shearMat s₂ t₂ = shearMat (s₁ + s₂) (t₁ + t₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private def shearGL (s t : ℝ) : GL (Fin 3) ℝ where
  val := shearMat s t
  inv := shearMat (-s) (-t)
  val_inv := by rw [shearMat_mul, add_neg_cancel, add_neg_cancel, shearMat_zero]
  inv_val := by rw [shearMat_mul, neg_add_cancel, neg_add_cancel, shearMat_zero]

private lemma shearGL_zero : shearGL 0 0 = 1 :=
  Units.ext shearMat_zero

private lemma shearGL_mul (s₁ t₁ s₂ t₂ : ℝ) :
    shearGL s₁ t₁ * shearGL s₂ t₂ = shearGL (s₁ + s₂) (t₁ + t₂) :=
  Units.ext (shearMat_mul s₁ t₁ s₂ t₂)

private lemma shearGL_inv (s t : ℝ) :
    (shearGL s t)⁻¹ = shearGL (-s) (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [shearGL_mul, add_neg_cancel, add_neg_cancel, shearGL_zero]

private lemma shearGL_apply_02 (s t : ℝ) :
    (shearGL s t : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = s := by
  simp [shearGL, shearMat]

private lemma shearGL_apply_12 (s t : ℝ) :
    (shearGL s t : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = t := by
  simp [shearGL, shearMat]

private lemma shearGL_injective {s₁ t₁ s₂ t₂ : ℝ} (h : shearGL s₁ t₁ = shearGL s₂ t₂) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  have h02 := congrArg (fun M : GL (Fin 3) ℝ ↦ (M : Matrix (Fin 3) (Fin 3) ℝ) 0 2) h
  have h12 := congrArg (fun M : GL (Fin 3) ℝ ↦ (M : Matrix (Fin 3) (Fin 3) ℝ) 1 2) h
  simp only [shearGL_apply_02, shearGL_apply_12] at h02 h12
  exact ⟨h02, h12⟩

private lemma continuous_shearMat {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s ↦ shearMat (f s) (g s)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  dsimp only [shearMat, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact hf
  · exact hg
  · exact continuous_const

private lemma continuous_shearGL_fst : Continuous (fun s : ℝ ↦ shearGL s 0) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_shearMat continuous_id continuous_const,
    continuous_shearMat continuous_id.neg continuous_const⟩

private def twoDimShearSubgroup : Subgroup (GL (Fin 3) ℝ) where
  carrier := {M | ∃ s t : ℝ, M = shearGL s t}
  one_mem' := ⟨0, 0, shearGL_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨s₁, t₁, rfl⟩ ⟨s₂, t₂, rfl⟩
    exact ⟨s₁ + s₂, t₁ + t₂, shearGL_mul s₁ t₁ s₂ t₂⟩
  inv_mem' := by
    rintro _ ⟨s, t, rfl⟩
    exact ⟨-s, -t, shearGL_inv s t⟩

private def oneDimShearSubgroup : Subgroup (GL (Fin 3) ℝ) where
  carrier := {M | ∃ s : ℝ, M = shearGL s 0}
  one_mem' := ⟨0, shearGL_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩
    refine ⟨s₁ + s₂, ?_⟩
    rw [shearGL_mul, add_zero]
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    refine ⟨-s, ?_⟩
    rw [shearGL_inv, neg_zero]

/-- Global identity coordinate chart on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def euclidThreeChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 3))

/-- Every point of `EuclideanSpace ℝ (Fin 3)` lies in the source of `euclidThreeChart`. -/
@[simp]
theorem mem_euclidThreeChart_source (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ euclidThreeChart.source :=
  trivial

/-- The global identity chart on `EuclideanSpace ℝ (Fin 3)` lies in its maximal smooth atlas. -/
theorem euclidThreeChart_mem_atlas :
    euclidThreeChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (EuclideanSpace ℝ (Fin 3)) := by
  have hc := IsManifold.chart_mem_maximalAtlas
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ∞) (0 : EuclideanSpace ℝ (Fin 3))
  rwa [chartAt_self_eq] at hc

private noncomputable def chartFrameSubgroupoid (G : Subgroup (GL (Fin 3) ℝ))
    (P : EuclideanSpace ℝ (Fin 3) → GL (Fin 3) ℝ) :
    Subgroupoid (OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) where
  arrows X Y := {j : X ⟶ Y | ∃ g ∈ G,
    singleChartMatrix euclidThreeChart euclidThreeChart_mem_atlas
      (mem_euclidThreeChart_source X.as) (mem_euclidThreeChart_source Y.as) j =
      P Y.as * g * (P X.as)⁻¹}
  inv hj := by
    obtain ⟨g, hg, hj'⟩ := hj
    refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
    rw [singleChartMatrix_inv, hj']
    group
  mul := by
    rintro X Y W j₁ ⟨g₁, hg₁, hj₁'⟩ j₂ ⟨g₂, hg₂, hj₂'⟩
    refine ⟨g₂ * g₁, G.mul_mem hg₂ hg₁, ?_⟩
    rw [singleChartMatrix_comp euclidThreeChart euclidThreeChart_mem_atlas
      (mem_euclidThreeChart_source X.as) (mem_euclidThreeChart_source Y.as)
      (mem_euclidThreeChart_source W.as) j₁ j₂, hj₁', hj₂']
    group

private lemma chartFrameSubgroupoid_isWide (G : Subgroup (GL (Fin 3) ℝ))
    (P : EuclideanSpace ℝ (Fin 3) → GL (Fin 3) ℝ) :
    (chartFrameSubgroupoid G P).IsWide := by
  refine ⟨fun X ↦ ⟨1, G.one_mem, ?_⟩⟩
  rw [singleChartMatrix_id]
  group

private lemma chartFrameSubgroupoid_isMateriallyUniform (G : Subgroup (GL (Fin 3) ℝ))
    (P : EuclideanSpace ℝ (Fin 3) → GL (Fin 3) ℝ) :
    IsMateriallyUniform (chartFrameSubgroupoid G P) (chartFrameSubgroupoid_isWide G P) := by
  rw [isMateriallyUniform_iff]
  intro X Y
  obtain ⟨j, hj⟩ := chartMatrix_surjective
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source X.as)
    euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source Y.as)
    (P Y.as * 1 * (P X.as)⁻¹)
  rw [← singleChartMatrix_def] at hj
  exact ⟨⟨j, 1, G.one_mem, hj⟩⟩

private noncomputable def ternaryUniformConstituents :
    Fin 3 → Subgroupoid (OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  ![chartFrameSubgroupoid twoDimShearSubgroup (fun _ ↦ 1),
    chartFrameSubgroupoid oneDimShearSubgroup (fun _ ↦ 1),
    chartFrameSubgroupoid oneDimShearSubgroup (fun _ ↦ 1)]

private noncomputable def ternarySeparationConstituents :
    Fin 3 → Subgroupoid (OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  ![chartFrameSubgroupoid twoDimShearSubgroup (fun _ ↦ 1),
    chartFrameSubgroupoid oneDimShearSubgroup (fun x ↦ shearGL 0 (x 0)),
    chartFrameSubgroupoid oneDimShearSubgroup (fun _ ↦ 1)]

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`: three materially uniform
constituents with positive-dimensional continuous Lie symmetry subgroups (`ℝ²` and `ℝ` embedded as
unipotent shears in `GL (Fin 3) ℝ`) whose mixture is materially uniform and whose material
3-groupoid core is transitive. -/
theorem exists_continuousSymmetry_ternaryMixture_uniform :
    ∃ (Z : Fin 3 → Subgroupoid (OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))))
      (hWide : ∀ K : Fin 3, (Z K).IsWide)
      (γ : Fin 3 → ℝ → GL (Fin 3) ℝ),
      (∀ K : Fin 3, Continuous (γ K)) ∧
      (∀ K : Fin 3, Function.Injective (γ K)) ∧
      (∀ (K : Fin 3) (s t : ℝ), γ K (s + t) = γ K s * γ K t) ∧
      (∀ (K : Fin 3) (X : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) (s : ℝ),
        ∃ j : X ⟶ X, j ∈ (Z K).arrows X X ∧
          singleChartMatrix euclidThreeChart euclidThreeChart_mem_atlas
            (mem_euclidThreeChart_source X.as) (mem_euclidThreeChart_source X.as) j = γ K s) ∧
      (∀ K : Fin 3, IsMateriallyUniform (Z K) (hWide K)) ∧
      IsUniformMixture Z ∧
      IsPreconnected (MaterialCoreObj Z hWide) := by
  have hWide : ∀ K : Fin 3, (ternaryUniformConstituents K).IsWide := fun K ↦ by
    fin_cases K
    · exact chartFrameSubgroupoid_isWide twoDimShearSubgroup (fun _ ↦ 1)
    · exact chartFrameSubgroupoid_isWide oneDimShearSubgroup (fun _ ↦ 1)
    · exact chartFrameSubgroupoid_isWide oneDimShearSubgroup (fun _ ↦ 1)
  let γ : Fin 3 → ℝ → GL (Fin 3) ℝ := fun _ s ↦ shearGL s 0
  have hγ_cont : ∀ K : Fin 3, Continuous (γ K) := fun _ ↦ continuous_shearGL_fst
  have hγ_inj : ∀ K : Fin 3, Function.Injective (γ K) := fun _ s₁ s₂ h ↦
    (shearGL_injective h).1
  have hγ_mul : ∀ (K : Fin 3) (s t : ℝ), γ K (s + t) = γ K s * γ K t := fun _ s t ↦ by
    dsimp only [γ]
    rw [shearGL_mul, add_zero]
  have hγ_sym : ∀ (K : Fin 3) (X : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))) (s : ℝ),
      ∃ j : X ⟶ X, j ∈ (ternaryUniformConstituents K).arrows X X ∧
        singleChartMatrix euclidThreeChart euclidThreeChart_mem_atlas
          (mem_euclidThreeChart_source X.as) (mem_euclidThreeChart_source X.as) j = γ K s := by
    intro K X s
    obtain ⟨j, hj⟩ := chartMatrix_surjective
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source X.as)
      euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source X.as) (γ K s)
    rw [← singleChartMatrix_def] at hj
    refine ⟨j, ?_, hj⟩
    fin_cases K
    · exact ⟨shearGL s 0, ⟨s, 0, rfl⟩, by simp [hj, γ]⟩
    · exact ⟨shearGL s 0, ⟨s, rfl⟩, by simp [hj, γ]⟩
    · exact ⟨shearGL s 0, ⟨s, rfl⟩, by simp [hj, γ]⟩
  have hConst : ∀ K : Fin 3, IsMateriallyUniform (ternaryUniformConstituents K) (hWide K) :=
    fun K ↦ by
      fin_cases K
      · exact chartFrameSubgroupoid_isMateriallyUniform twoDimShearSubgroup (fun _ ↦ 1)
      · exact chartFrameSubgroupoid_isMateriallyUniform oneDimShearSubgroup (fun _ ↦ 1)
      · exact chartFrameSubgroupoid_isMateriallyUniform oneDimShearSubgroup (fun _ ↦ 1)
  have hUnif : IsUniformMixture ternaryUniformConstituents := by
    intro X Y
    obtain ⟨j, hj⟩ := chartMatrix_surjective
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source X.as)
      euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source Y.as)
      (1 : GL (Fin 3) ℝ)
    rw [← singleChartMatrix_def] at hj
    refine ⟨⟨j, mem_iInf_arrows_iff.mpr fun K ↦ ?_⟩⟩
    fin_cases K
    · exact ⟨1, ⟨0, 0, shearGL_zero.symm⟩, by simp [hj]⟩
    · exact ⟨1, ⟨0, shearGL_zero.symm⟩, by simp [hj]⟩
    · exact ⟨1, ⟨0, shearGL_zero.symm⟩, by simp [hj]⟩
  have hPre : IsPreconnected (MaterialCoreObj ternaryUniformConstituents hWide) :=
    (isUniformMixture_iff_isPreconnected_materialCore ternaryUniformConstituents hWide).mp hUnif
  exact ⟨ternaryUniformConstituents, hWide, γ, hγ_cont, hγ_inj, hγ_mul, hγ_sym,
    hConst, hUnif, hPre⟩

/-- Continuous-symmetry separation theorem on `EuclideanSpace ℝ (Fin 3)`: three materially
uniform constituents `Z : Fin 3 → Subgroupoid (OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
(EuclideanSpace ℝ (Fin 3)))` admitting positive-dimensional continuous 1-parameter Lie symmetry
subgroups in `GL (Fin 3) ℝ` such that every constituent `Z I` is binary-compatible with `Z 0`
(`IsPreconnected (MaterialCoreObj ![Z 0, Z I] ...)`), yet the ternary mixture is NOT materially
uniform and the core of its material 3-groupoid fails to be transitive. -/
theorem exists_continuousSymmetry_ternaryMixture_pairwiseCompatible_not_uniform :
    ∃ (Z : Fin 3 → Subgroupoid (OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))))
      (hWide : ∀ K : Fin 3, (Z K).IsWide)
      (γ : Fin 3 → ℝ → GL (Fin 3) ℝ),
      (∀ K : Fin 3, Continuous (γ K)) ∧
      (∀ K : Fin 3, Function.Injective (γ K)) ∧
      (∀ (K : Fin 3) (s t : ℝ), γ K (s + t) = γ K s * γ K t) ∧
      (∀ (K : Fin 3) (X : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) (s : ℝ),
        ∃ j : X ⟶ X, j ∈ (Z K).arrows X X ∧
          singleChartMatrix euclidThreeChart euclidThreeChart_mem_atlas
            (mem_euclidThreeChart_source X.as) (mem_euclidThreeChart_source X.as) j = γ K s) ∧
      (∀ K : Fin 3, IsMateriallyUniform (Z K) (hWide K)) ∧
      (∀ I : Fin 3,
        IsPreconnected (MaterialCoreObj ![Z 0, Z I]
          (Fin.cases (hWide 0) (Fin.cases (hWide I) (fun i ↦ Fin.elim0 i))))) ∧
      ¬ IsUniformMixture Z ∧
      ¬ IsPreconnected (MaterialCoreObj Z hWide) := by
  have hWide : ∀ K : Fin 3, (ternarySeparationConstituents K).IsWide := fun K ↦ by
    fin_cases K
    · exact chartFrameSubgroupoid_isWide twoDimShearSubgroup (fun _ ↦ 1)
    · exact chartFrameSubgroupoid_isWide oneDimShearSubgroup (fun x ↦ shearGL 0 (x 0))
    · exact chartFrameSubgroupoid_isWide oneDimShearSubgroup (fun _ ↦ 1)
  let γ : Fin 3 → ℝ → GL (Fin 3) ℝ := fun _ s ↦ shearGL s 0
  have hγ_cont : ∀ K : Fin 3, Continuous (γ K) := fun _ ↦ continuous_shearGL_fst
  have hγ_inj : ∀ K : Fin 3, Function.Injective (γ K) := fun _ s₁ s₂ h ↦
    (shearGL_injective h).1
  have hγ_mul : ∀ (K : Fin 3) (s t : ℝ), γ K (s + t) = γ K s * γ K t := fun _ s t ↦ by
    dsimp only [γ]
    rw [shearGL_mul, add_zero]
  have hγ_sym : ∀ (K : Fin 3) (X : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))) (s : ℝ),
      ∃ j : X ⟶ X, j ∈ (ternarySeparationConstituents K).arrows X X ∧
        singleChartMatrix euclidThreeChart euclidThreeChart_mem_atlas
          (mem_euclidThreeChart_source X.as) (mem_euclidThreeChart_source X.as) j = γ K s := by
    intro K X s
    obtain ⟨j, hj⟩ := chartMatrix_surjective
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source X.as)
      euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source X.as) (γ K s)
    rw [← singleChartMatrix_def] at hj
    refine ⟨j, ?_, hj⟩
    fin_cases K
    · exact ⟨shearGL s 0, ⟨s, 0, rfl⟩, by simp [hj, γ]⟩
    · refine ⟨shearGL s 0, ⟨s, rfl⟩, ?_⟩
      rw [hj, shearGL_inv, shearGL_mul, shearGL_mul]
      dsimp only [γ]
      exact congrArg₂ shearGL (by ring) (by ring)
    · exact ⟨shearGL s 0, ⟨s, rfl⟩, by simp [hj, γ]⟩
  have hConst : ∀ K : Fin 3, IsMateriallyUniform (ternarySeparationConstituents K) (hWide K) :=
    fun K ↦ by
      fin_cases K
      · exact chartFrameSubgroupoid_isMateriallyUniform twoDimShearSubgroup (fun _ ↦ 1)
      · exact chartFrameSubgroupoid_isMateriallyUniform oneDimShearSubgroup
          (fun x ↦ shearGL 0 (x 0))
      · exact chartFrameSubgroupoid_isMateriallyUniform oneDimShearSubgroup (fun _ ↦ 1)
  have hBin : ∀ I : Fin 3,
      IsPreconnected (MaterialCoreObj ![ternarySeparationConstituents 0,
          ternarySeparationConstituents I]
        (Fin.cases (hWide 0) (Fin.cases (hWide I) (fun i ↦ Fin.elim0 i)))) := by
    intro I
    rw [← isUniformMixture_iff_isPreconnected_materialCore]
    intro X Y
    fin_cases I
    · obtain ⟨j, hj⟩ := chartMatrix_surjective
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source X.as)
        euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source Y.as)
        (1 : GL (Fin 3) ℝ)
      rw [← singleChartMatrix_def] at hj
      refine ⟨⟨j, mem_iInf_arrows_iff.mpr fun k ↦ ?_⟩⟩
      fin_cases k <;> exact ⟨1, ⟨0, 0, shearGL_zero.symm⟩, by simp [hj]⟩
    · obtain ⟨j, hj⟩ := chartMatrix_surjective
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source X.as)
        euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source Y.as)
        (shearGL 0 (Y.as 0 - X.as 0))
      rw [← singleChartMatrix_def] at hj
      refine ⟨⟨j, mem_iInf_arrows_iff.mpr fun k ↦ ?_⟩⟩
      fin_cases k
      · exact ⟨shearGL 0 (Y.as 0 - X.as 0), ⟨0, Y.as 0 - X.as 0, rfl⟩, by simp [hj]⟩
      · refine ⟨1, ⟨0, shearGL_zero.symm⟩, ?_⟩
        dsimp only [ternarySeparationConstituents, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hj, mul_one, shearGL_inv, shearGL_mul]
        exact congrArg₂ shearGL (by ring) (by ring)
    · obtain ⟨j, hj⟩ := chartMatrix_surjective
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source X.as)
        euclidThreeChart euclidThreeChart_mem_atlas (mem_euclidThreeChart_source Y.as)
        (1 : GL (Fin 3) ℝ)
      rw [← singleChartMatrix_def] at hj
      refine ⟨⟨j, mem_iInf_arrows_iff.mpr fun k ↦ ?_⟩⟩
      fin_cases k
      · exact ⟨1, ⟨0, 0, shearGL_zero.symm⟩, by simp [hj]⟩
      · exact ⟨1, ⟨0, shearGL_zero.symm⟩, by simp [hj]⟩
  have hNotUnif : ¬ IsUniformMixture ternarySeparationConstituents := by
    intro hUnif
    let X : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) := ⟨0⟩
    let Y : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
      ⟨EuclideanSpace.single 0 1⟩
    obtain ⟨⟨j, hj⟩⟩ := hUnif X Y
    have hj1 := mem_iInf_arrows_iff.mp hj 1
    have hj2 := mem_iInf_arrows_iff.mp hj 2
    rcases hj1 with ⟨g₁, ⟨s₁, rfl⟩, hm₁⟩
    rcases hj2 with ⟨g₂, ⟨s₂, rfl⟩, hm₂⟩
    rw [shearGL_inv, shearGL_mul, shearGL_mul] at hm₁
    simp only [one_mul, inv_one, mul_one] at hm₂
    have heq := hm₁.symm.trans hm₂
    have h12 := (shearGL_injective heq).2
    simp [X, Y] at h12
  have hNotPre : ¬ IsPreconnected (MaterialCoreObj ternarySeparationConstituents hWide) :=
    fun hpre ↦ hNotUnif
      ((isUniformMixture_iff_isPreconnected_materialCore
        ternarySeparationConstituents hWide).mpr hpre)
  exact ⟨ternarySeparationConstituents, hWide, γ, hγ_cont, hγ_inj, hγ_mul, hγ_sym,
    hConst, hBin, hNotUnif, hNotPre⟩

end SectionFiveContinuousSymmetryMixture

end Papers.arxiv_2409_10730
