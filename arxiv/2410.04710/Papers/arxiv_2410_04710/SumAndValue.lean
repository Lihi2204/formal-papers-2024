/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Liguo Jiao, Vu Hong Quan,
   Duong Thi Viet An, "Approximate optimality conditions and sensitivity analysis in nearly
   convex optimization", arXiv:2410.04710v1, https://arxiv.org/abs/2410.04710. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04710.RelativeInterior

/-!
# Sums and Parametric Optimal Value Functions of Nearly Convex Objects

This module proves the three preservation results for near convexity cited in Sections 2–4 of
arXiv:2410.04710v1 (*Approximate optimality conditions and sensitivity analysis in nearly convex
optimization*):

1. **Sum of nearly convex functions** (`IsNearlyConvexFn.add`, cf. Nam–Thieu–Yen [23],
   Corollary 4.3): if `φ₁, φ₂ : E → EReal` are nearly convex and never `⊥` and
   `ri (dom φ₁) ∩ ri (dom φ₂) ≠ ∅`, then `φ₁ + φ₂` is nearly convex.
2. **Minkowski sum of nearly convex set-valued mappings** (`IsNearlyConvexSetMap.add`,
   cf. Nam–Thieu–Yen [23], Theorem 4.2): if `F₁, F₂ : E → Set F` are nearly convex and
   `ri (dom F₁) ∩ ri (dom F₂) ≠ ∅`, then the lifted graph sets
   `Ω₁ = {(x, y₁, y₂) | y₁ ∈ F₁ x}` and `Ω₂ = {(x, y₁, y₂) | y₂ ∈ F₂ x}` satisfy
   `ri Ω₁ ∩ ri Ω₂ ≠ ∅` and `F₁ + F₂` is nearly convex.
3. **Near convexity of parametric optimal value functions**
   (`IsNearlyConvexFn.isNearlyConvexFn_iInf`, cf. Huy–Nam–Yen [15], Theorem 5.2): if
   `f : E × F → EReal` is nearly convex, then `m(x) = inf_{y} f(x, y)` is nearly convex.

## Source correspondence

Read against `main.tex` (`arXiv:2410.04710v1`):

* Theorem 2.1 (line 330): `IsNearlyConvexFn.add`.
* Corollary 2.3 (lines 451, 462): `IsNearlyConvexSetMap.add`.
* Proposition 4.1 & Proposition 4.2 (lines 611–614, 756–765):
  `IsNearlyConvexFn.isNearlyConvexFn_iInf`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2410_04710

section SumNearConvexity

private def swapEpigraphMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((E × ℝ) × ℝ) →L[ℝ] (E × ℝ) × ℝ where
  toLinearMap :=
    { toFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := by fun_prop

private def addEpigraphMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((E × ℝ) × ℝ) →L[ℝ] E × ℝ where
  toLinearMap :=
    { toFun := fun q ↦ (q.1.1, q.1.2 + q.2)
      map_add' := fun a b ↦ Prod.ext rfl (add_add_add_comm _ _ _ _)
      map_smul' := fun c a ↦ Prod.ext rfl (by simp; ring) }
  cont := by fun_prop

private lemma addEpigraphMap_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : (E × ℝ) × ℝ) : addEpigraphMap E q = (q.1.1, q.1.2 + q.2) := rfl

private lemma swapEpigraphMap_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : (E × ℝ) × ℝ) : swapEpigraphMap E q = ((q.1.1, q.2), q.1.2) := rfl

private def firstGraphMap (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : (E × F) × F →L[ℝ] E × F × F where
  toLinearMap :=
    { toFun := fun q ↦ (q.1.1, q.1.2, q.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := by fun_prop

private lemma firstGraphMap_apply (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (q : (E × F) × F) :
    firstGraphMap E F q = (q.1.1, q.1.2, q.2) := rfl

private def secondGraphMap (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : (E × F) × F →L[ℝ] E × F × F where
  toLinearMap :=
    { toFun := fun q ↦ (q.1.1, q.2, q.1.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := by fun_prop

private lemma secondGraphMap_apply (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (q : (E × F) × F) :
    secondGraphMap E F q = (q.1.1, q.2, q.1.2) := rfl

private def addGraphMap (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : (E × F × F) →L[ℝ] E × F where
  toLinearMap :=
    { toFun := fun p ↦ (p.1, p.2.1 + p.2.2)
      map_add' := fun a b ↦ Prod.ext rfl (add_add_add_comm _ _ _ _)
      map_smul' := fun c a ↦ Prod.ext rfl (by simp [smul_add]) }
  cont := by fun_prop

private lemma addGraphMap_apply (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : E × F × F) :
    addGraphMap E F p = (p.1, p.2.1 + p.2.2) := rfl

private lemma epigraph_prod_univ_eq {E : Type*} (φ : E → EReal) :
    epigraph φ ×ˢ (univ : Set ℝ) = {q : (E × ℝ) × ℝ | q.1 ∈ epigraph φ} := by
  ext ⟨⟨x, r₁⟩, r₂⟩
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩

private lemma swapEpigraph_image_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) :
    swapEpigraphMap E '' (epigraph φ ×ˢ (univ : Set ℝ)) =
      {q : (E × ℝ) × ℝ | (q.1.1, q.2) ∈ epigraph φ} := by
  ext ⟨⟨x, r₁⟩, r₂⟩
  refine ⟨?_, fun h ↦ ⟨((x, r₂), r₁), ⟨h, trivial⟩, swapEpigraphMap_apply E _⟩⟩
  rintro ⟨⟨⟨a, b⟩, c⟩, ⟨hab, -⟩, heq⟩
  rw [swapEpigraphMap_apply] at heq
  have ha : a = x := congrArg (fun q : (E × ℝ) × ℝ ↦ q.1.1) heq
  have hb : b = r₂ := congrArg (fun q : (E × ℝ) × ℝ ↦ q.2) heq
  subst ha hb
  exact hab

private lemma firstGraph_image_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → Set F) :
    firstGraphMap E F '' (setGraph G ×ˢ (univ : Set F)) = {p : E × F × F | p.2.1 ∈ G p.1} := by
  ext ⟨x, y₁, y₂⟩
  refine ⟨?_, fun h ↦ ⟨((x, y₁), y₂), ⟨mem_setGraph_iff.2 h, trivial⟩, firstGraphMap_apply E F _⟩⟩
  rintro ⟨⟨⟨a, b⟩, c⟩, ⟨hab, -⟩, heq⟩
  rw [firstGraphMap_apply] at heq
  have ha : a = x := congrArg (fun p : E × F × F ↦ p.1) heq
  have hb : b = y₁ := congrArg (fun p : E × F × F ↦ p.2.1) heq
  subst ha hb
  exact mem_setGraph_iff.1 hab

private lemma secondGraph_image_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → Set F) :
    secondGraphMap E F '' (setGraph G ×ˢ (univ : Set F)) = {p : E × F × F | p.2.2 ∈ G p.1} := by
  ext ⟨x, y₁, y₂⟩
  refine ⟨?_, fun h ↦ ⟨((x, y₂), y₁), ⟨mem_setGraph_iff.2 h, trivial⟩, secondGraphMap_apply E F _⟩⟩
  rintro ⟨⟨⟨a, b⟩, c⟩, ⟨hab, -⟩, heq⟩
  rw [secondGraphMap_apply] at heq
  have ha : a = x := congrArg (fun p : E × F × F ↦ p.1) heq
  have hb : b = y₂ := congrArg (fun p : E × F × F ↦ p.2.2) heq
  subst ha hb
  exact mem_setGraph_iff.1 hab

private lemma intrinsicInterior_prod_univ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : Set X) :
    intrinsicInterior ℝ (S ×ˢ (univ : Set Y)) = intrinsicInterior ℝ S ×ˢ (univ : Set Y) := by
  rw [intrinsicInterior_prod_eq, TauCeti.intrinsicInterior_univ]

private lemma isNearlyConvex_inter_normed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {Ω₁ Ω₂ : Set X} (h₁ : IsNearlyConvex Ω₁) (h₂ : IsNearlyConvex Ω₂)
    (hri : (intrinsicInterior ℝ Ω₁ ∩ intrinsicInterior ℝ Ω₂).Nonempty) :
    IsNearlyConvex (Ω₁ ∩ Ω₂) := by
  let b := Module.finBasis ℝ X
  let e : X ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) :=
    (b.equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ X) → ℝ)).symm).toContinuousLinearEquiv
  have he₁ : IsNearlyConvex (e '' Ω₁) := h₁.continuousLinear_image e.toContinuousLinearMap
  have he₂ : IsNearlyConvex (e '' Ω₂) := h₂.continuousLinear_image e.toContinuousLinearMap
  have heri : (intrinsicInterior ℝ (e '' Ω₁) ∩ intrinsicInterior ℝ (e '' Ω₂)).Nonempty := by
    have he_ri₁ : intrinsicInterior ℝ (e '' Ω₁) = e '' intrinsicInterior ℝ Ω₁ := by
      simpa using h₁.intrinsicInterior_linear_image e.toContinuousLinearMap
    have he_ri₂ : intrinsicInterior ℝ (e '' Ω₂) = e '' intrinsicInterior ℝ Ω₂ := by
      simpa using h₂.intrinsicInterior_linear_image e.toContinuousLinearMap
    rw [he_ri₁, he_ri₂]
    obtain ⟨z, hz₁, hz₂⟩ := hri
    exact ⟨e z, mem_image_of_mem e hz₁, mem_image_of_mem e hz₂⟩
  have hinter : IsNearlyConvex (e '' Ω₁ ∩ e '' Ω₂) := (he₁.inter he₂ heri).1
  have himg : e.symm '' (e '' Ω₁ ∩ e '' Ω₂) = Ω₁ ∩ Ω₂ := by
    ext x
    simp
  rw [← himg]
  exact hinter.continuousLinear_image e.symm.toContinuousLinearMap

/-- Pointwise sum of two nearly convex functions whose effective domains have intersecting
relative interiors is nearly convex. -/
theorem IsNearlyConvexFn.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ₁ φ₂ : E → EReal}
    (hbot₁ : ∀ x, φ₁ x ≠ ⊥) (hbot₂ : ∀ x, φ₂ x ≠ ⊥)
    (hφ₁ : IsNearlyConvexFn φ₁) (hφ₂ : IsNearlyConvexFn φ₂)
    (hri : (intrinsicInterior ℝ (effDom φ₁) ∩ intrinsicInterior ℝ (effDom φ₂)).Nonempty) :
    IsNearlyConvexFn (φ₁ + φ₂) := by
  have hprod₁ : IsNearlyConvex (epigraph φ₁ ×ˢ (univ : Set ℝ)) :=
    (isNearlyConvexFn_iff.1 hφ₁).prod isNearlyConvex_univ
  have hprod₂ : IsNearlyConvex (epigraph φ₂ ×ˢ (univ : Set ℝ)) :=
    (isNearlyConvexFn_iff.1 hφ₂).prod isNearlyConvex_univ
  have hA₁_nc : IsNearlyConvex {q : (E × ℝ) × ℝ | q.1 ∈ epigraph φ₁} := by
    rw [← epigraph_prod_univ_eq]; exact hprod₁
  have hA₂_nc : IsNearlyConvex {q : (E × ℝ) × ℝ | (q.1.1, q.2) ∈ epigraph φ₂} := by
    rw [← swapEpigraph_image_eq]; exact hprod₂.continuousLinear_image (swapEpigraphMap E)
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hri
  have hxt₁ : φ₁ x₀ ≠ ⊤ := mem_effDom_iff.1 (intrinsicInterior_subset hx₀₁)
  have hxt₂ : φ₂ x₀ ≠ ⊤ := mem_effDom_iff.1 (intrinsicInterior_subset hx₀₂)
  let r₁ := (φ₁ x₀).toReal + 1
  let r₂ := (φ₂ x₀).toReal + 1
  have hr₁ : (x₀, r₁) ∈ intrinsicInterior ℝ (epigraph φ₁) := by
    refine (hφ₁.mem_intrinsicInterior_epigraph_iff hbot₁).2 ⟨hx₀₁, ?_⟩
    conv_lhs => rw [← EReal.coe_toReal hxt₁ (hbot₁ x₀)]
    rw [EReal.coe_lt_coe_iff]
    linarith
  have hr₂ : (x₀, r₂) ∈ intrinsicInterior ℝ (epigraph φ₂) := by
    refine (hφ₂.mem_intrinsicInterior_epigraph_iff hbot₂).2 ⟨hx₀₂, ?_⟩
    conv_lhs => rw [← EReal.coe_toReal hxt₂ (hbot₂ x₀)]
    rw [EReal.coe_lt_coe_iff]
    linarith
  have hriA₁ : ((x₀, r₁), r₂) ∈ intrinsicInterior ℝ {q : (E × ℝ) × ℝ | q.1 ∈ epigraph φ₁} := by
    rw [← epigraph_prod_univ_eq, intrinsicInterior_prod_univ]
    exact ⟨hr₁, trivial⟩
  have hriA₂ :
      ((x₀, r₁), r₂) ∈ intrinsicInterior ℝ {q : (E × ℝ) × ℝ | (q.1.1, q.2) ∈ epigraph φ₂} := by
    rw [← swapEpigraph_image_eq, hprod₂.intrinsicInterior_linear_image (swapEpigraphMap E),
      intrinsicInterior_prod_univ]
    exact ⟨((x₀, r₂), r₁), ⟨hr₂, trivial⟩, swapEpigraphMap_apply E _⟩
  have hinter : IsNearlyConvex
      ({q : (E × ℝ) × ℝ | q.1 ∈ epigraph φ₁} ∩ {q : (E × ℝ) × ℝ | (q.1.1, q.2) ∈ epigraph φ₂}) :=
    isNearlyConvex_inter_normed hA₁_nc hA₂_nc ⟨((x₀, r₁), r₂), hriA₁, hriA₂⟩
  have himg : addEpigraphMap E ''
      ({q : (E × ℝ) × ℝ | q.1 ∈ epigraph φ₁} ∩ {q : (E × ℝ) × ℝ | (q.1.1, q.2) ∈ epigraph φ₂}) =
      epigraph (φ₁ + φ₂) := by
    ext ⟨x, r⟩
    constructor
    · rintro ⟨⟨⟨x', s₁⟩, s₂⟩, ⟨hs₁, hs₂⟩, heq⟩
      rw [addEpigraphMap_apply] at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [mem_epigraph_iff, Pi.add_apply, EReal.coe_add]
      exact add_le_add (mem_epigraph_iff.1 hs₁) (mem_epigraph_iff.1 hs₂)
    · intro hle
      rw [mem_epigraph_iff, Pi.add_apply] at hle
      have hxt₁' : φ₁ x ≠ ⊤ := by
        intro htop
        rw [htop, EReal.top_add_of_ne_bot (hbot₂ x)] at hle
        exact not_le_of_gt (EReal.coe_lt_top r) hle
      have hxt₂' : φ₂ x ≠ ⊤ := by
        intro htop
        rw [htop, EReal.add_top_of_ne_bot (hbot₁ x)] at hle
        exact not_le_of_gt (EReal.coe_lt_top r) hle
      set a₁ := (φ₁ x).toReal
      set a₂ := (φ₂ x).toReal
      have ha₁ : (a₁ : EReal) = φ₁ x := EReal.coe_toReal hxt₁' (hbot₁ x)
      have ha₂ : (a₂ : EReal) = φ₂ x := EReal.coe_toReal hxt₂' (hbot₂ x)
      rw [← ha₁, ← ha₂] at hle
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      refine ⟨((x, a₁), r - a₁), ⟨?_, ?_⟩, ?_⟩
      · simp only [mem_ofPred_eq]
        rw [mem_epigraph_iff, ← ha₁]
      · simp only [mem_ofPred_eq]
        rw [mem_epigraph_iff, ← ha₂, EReal.coe_le_coe_iff]
        linarith
      · rw [addEpigraphMap_apply]
        exact Prod.ext rfl (add_sub_cancel a₁ r)
  rw [isNearlyConvexFn_iff, ← himg]
  exact hinter.continuousLinear_image (addEpigraphMap E)

/-- Minkowski sum of two nearly convex set-valued mappings with intersecting domain relative
interiors is nearly convex, and the lifted graph sets `Ω₁, Ω₂` have intersecting relative
interiors. -/
theorem IsNearlyConvexSetMap.add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {F₁ F₂ : E → Set F}
    (hF₁ : IsNearlyConvexSetMap F₁) (hF₂ : IsNearlyConvexSetMap F₂)
    (hri : (intrinsicInterior ℝ (setDom F₁) ∩ intrinsicInterior ℝ (setDom F₂)).Nonempty) :
    IsNearlyConvexSetMap (setMapAdd F₁ F₂) ∧
      (intrinsicInterior ℝ {p : E × F × F | p.2.1 ∈ F₁ p.1} ∩
        intrinsicInterior ℝ {p : E × F × F | p.2.2 ∈ F₂ p.1}).Nonempty := by
  have hprod₁ : IsNearlyConvex (setGraph F₁ ×ˢ (univ : Set F)) :=
    (isNearlyConvexSetMap_iff.1 hF₁).prod isNearlyConvex_univ
  have hprod₂ : IsNearlyConvex (setGraph F₂ ×ˢ (univ : Set F)) :=
    (isNearlyConvexSetMap_iff.1 hF₂).prod isNearlyConvex_univ
  have hΩ₁_nc : IsNearlyConvex {p : E × F × F | p.2.1 ∈ F₁ p.1} := by
    rw [← firstGraph_image_eq]; exact hprod₁.continuousLinear_image (firstGraphMap E F)
  have hΩ₂_nc : IsNearlyConvex {p : E × F × F | p.2.2 ∈ F₂ p.1} := by
    rw [← secondGraph_image_eq]; exact hprod₂.continuousLinear_image (secondGraphMap E F)
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hri
  rw [hF₁.intrinsicInterior_setDom_eq] at hx₀₁
  rw [hF₂.intrinsicInterior_setDom_eq] at hx₀₂
  obtain ⟨⟨x₁, y₁⟩, hy₁, hx₁eq⟩ := hx₀₁
  obtain ⟨⟨x₂, y₂⟩, hy₂, hx₂eq⟩ := hx₀₂
  dsimp only at hx₁eq hx₂eq
  subst hx₁eq
  rw [hx₂eq] at hy₂
  have hmem₁ : (x₁, y₁, y₂) ∈ intrinsicInterior ℝ {p : E × F × F | p.2.1 ∈ F₁ p.1} := by
    rw [← firstGraph_image_eq, hprod₁.intrinsicInterior_linear_image (firstGraphMap E F),
      intrinsicInterior_prod_univ]
    exact ⟨((x₁, y₁), y₂), ⟨hy₁, trivial⟩, firstGraphMap_apply E F _⟩
  have hmem₂ : (x₁, y₁, y₂) ∈ intrinsicInterior ℝ {p : E × F × F | p.2.2 ∈ F₂ p.1} := by
    rw [← secondGraph_image_eq, hprod₂.intrinsicInterior_linear_image (secondGraphMap E F),
      intrinsicInterior_prod_univ]
    exact ⟨((x₁, y₂), y₁), ⟨hy₂, trivial⟩, secondGraphMap_apply E F _⟩
  have hriΩ :
      (intrinsicInterior ℝ {p : E × F × F | p.2.1 ∈ F₁ p.1} ∩
        intrinsicInterior ℝ {p : E × F × F | p.2.2 ∈ F₂ p.1}).Nonempty :=
    ⟨(x₁, y₁, y₂), hmem₁, hmem₂⟩
  have hinter : IsNearlyConvex
      ({p : E × F × F | p.2.1 ∈ F₁ p.1} ∩ {p : E × F × F | p.2.2 ∈ F₂ p.1}) :=
    isNearlyConvex_inter_normed hΩ₁_nc hΩ₂_nc hriΩ
  have himg : addGraphMap E F ''
      ({p : E × F × F | p.2.1 ∈ F₁ p.1} ∩ {p : E × F × F | p.2.2 ∈ F₂ p.1}) =
      setGraph (setMapAdd F₁ F₂) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨x', z₁, z₂⟩, ⟨hz₁, hz₂⟩, heq⟩
      rw [addGraphMap_apply] at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [mem_setGraph_iff, mem_setMapAdd_iff]
      exact ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    · intro h
      rw [mem_setGraph_iff, mem_setMapAdd_iff] at h
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := h
      exact ⟨(x, z₁, z₂), ⟨hz₁, hz₂⟩, addGraphMap_apply E F _⟩
  refine ⟨?_, hriΩ⟩
  rw [isNearlyConvexSetMap_iff, ← himg]
  exact hinter.continuousLinear_image (addGraphMap E F)

/-- Near convexity of the parametric optimal value function `m(x) = inf_y f(x, y)` (Huy–Nam–Yen
[15], Theorem 5.2). -/
theorem IsNearlyConvexFn.isNearlyConvexFn_iInf {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × F → EReal}
    (hf : IsNearlyConvexFn f) :
    IsNearlyConvexFn (fun x : E ↦ ⨅ y : F, f (x, y)) := by
  let π : ((E × F) × ℝ) →L[ℝ] E × ℝ :=
    { toLinearMap :=
        { toFun := fun q ↦ (q.1.1, q.2)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := by fun_prop }
  have hsub : π '' epigraph f ⊆ epigraph (fun x : E ↦ ⨅ y : F, f (x, y)) := by
    rintro _ ⟨⟨⟨x, y⟩, r⟩, hfr, rfl⟩
    simp only [mem_epigraph_iff] at hfr ⊢
    exact (iInf_le (fun y' ↦ f (x, y')) y).trans hfr
  have hcl : epigraph (fun x : E ↦ ⨅ y : F, f (x, y)) ⊆ closure (π '' epigraph f) := by
    rintro ⟨x, r⟩ hmr
    simp only [mem_epigraph_iff] at hmr
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hlt : (⨅ y : F, f (x, y)) < ((r + ε / 2 : ℝ) : EReal) :=
      hmr.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
    obtain ⟨y, hy⟩ := iInf_lt_iff.1 hlt
    refine ⟨π ((x, y), r + ε / 2), mem_image_of_mem π (mem_epigraph_iff.2 hy.le), ?_⟩
    simp only [π, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Prod.dist_eq,
      dist_self]
    refine max_lt hε ?_
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  obtain ⟨C, hC, hCsub, hsubC⟩ := isNearlyConvex_iff.1
    ((isNearlyConvexFn_iff.1 hf).continuousLinear_image π)
  rw [isNearlyConvexFn_iff, isNearlyConvex_iff]
  refine ⟨C, hC, hCsub.trans hsub, hcl.trans ?_⟩
  rw [closure_eq_of_subset_closure hCsub hsubC]

end SumNearConvexity

end Papers.arxiv_2410_04710
