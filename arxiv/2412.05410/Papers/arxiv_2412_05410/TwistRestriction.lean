/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam H. Fuller, Pradyut Karmakar, "Fourier
   coefficients and rapid decay in reduced groupoid C*-algebras", arXiv:2412.05410,
   https://arxiv.org/abs/2412.05410, DOI: https://doi.org/10.1090/proc/17429. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05410.FourierSupport

import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization

/-!
# Twist Restriction, Section Extension, and Restriction for Invariant Subgroupoids

Formalization of twist restrictions $\Sigma|_{G_V} \to G_V$ for open or closed invariant
subsets $V \subseteq G^{(0)}$ (`main.tex:405-420`) of Fuller--Karmakar (`arXiv:2412.05410v1`),
under standard Lean axioms:

1. **Twist restriction (`twistRestrict`, `twistLineFiberEquiv`)**:
   restriction of a twist `E : Twist G` to an open or closed invariant subgroupoid `G_V`, with
   canonical fiberwise linear isometry equivalences `LineFiber (twistRestrict E hV hVoc) γ ≃ₗᵢ[ℂ]
   LineFiber E (ι γ)`.
2. **Open invariant extension (`extendSection`)**:
   extension by zero $C_c(\Sigma|_{G_U}; G_U) \hookrightarrow C_c(\Sigma; G)$ for open invariant
   $U \subseteq G^{(0)}$, characterizing sections supported in $G_U$.
3. **Closed invariant restriction (`restrictSection`, `surjective_restrictSection`)**:
   surjective restriction map $C_c(\Sigma; G) \twoheadrightarrow C_c(\Sigma|_{G_V}; G_V)$ for closed
   invariant $V \subseteq G^{(0)}$, via Tietze/zero-at-infinity extension and bisection partitions
   of unity.
-/

public section

open scoped Topology CompactlySupported ZeroAtInfty InnerProductSpace
open Filter CategoryTheory

namespace Papers.arxiv_2412_05410

open CStarAlgebra.EtaleGroupoid

section TwistRestrictionDefs

variable {G : Type*} [Groupoid G]

private lemma subgrp_mapTotal_ginv (H : Subgroupoid G) (γ : Quiver.Total H.objs) :
    H.hom.toPrefunctor.mapTotal (ginv γ) = ginv (H.hom.toPrefunctor.mapTotal γ) := by
  cases γ; exact Quiver.Total.ext rfl rfl (heq_of_eq (CategoryTheory.Subgroupoid.coe_inv_coe' H _))

private lemma subgrp_mapTotal_gmul (H : Subgroupoid G) {α β : Quiver.Total H.objs}
    (h : α.left = β.right) : H.hom.toPrefunctor.mapTotal (gmul α β h) = gmul
      (H.hom.toPrefunctor.mapTotal α) (H.hom.toPrefunctor.mapTotal β) (congrArg Subtype.val h) := by
  rcases α with ⟨x, y, f⟩; rcases β with ⟨y', z, g⟩; dsimp only at h; subst h; simp [gmul_mk]

private lemma subgrp_mapTotal_gmul_ginv (H : Subgroupoid G) {α β : Quiver.Total H.objs}
    (h : α.left = (ginv β).right) :
    H.hom.toPrefunctor.mapTotal (gmul α (ginv β) h) =
      gmul (H.hom.toPrefunctor.mapTotal α) (ginv (H.hom.toPrefunctor.mapTotal β))
        (by rw [ginv_right]; exact congrArg Subtype.val h) :=
  (subgrp_mapTotal_gmul H h).trans (gmul_congr rfl (subgrp_mapTotal_ginv H β) _ _)

variable [TopologicalSpace (Quiver.Total G)]

private lemma subgrp_symm_val (H : Subgroupoid G) {γ : Quiver.Total G} (hγ : γ ∈ H.arrowSet) :
    H.hom.toPrefunctor.mapTotal ((subgroupoidTotalHomeomorph H).symm ⟨γ, hγ⟩) = γ :=
  congrArg Subtype.val ((subgroupoidTotalHomeomorph H).apply_symm_apply ⟨γ, hγ⟩)

private lemma subgrp_symm_left (H : Subgroupoid G) {γ : Quiver.Total G} (hγ : γ ∈ H.arrowSet) :
    (((subgroupoidTotalHomeomorph H).symm ⟨γ, hγ⟩).left).1 = γ.left :=
  congrArg Quiver.Total.left (subgrp_symm_val H hγ)

private lemma subgrp_symm_right (H : Subgroupoid G) {γ : Quiver.Total G} (hγ : γ ∈ H.arrowSet) :
    (((subgroupoidTotalHomeomorph H).symm ⟨γ, hγ⟩).right).1 = γ.right :=
  congrArg Quiver.Total.right (subgrp_symm_val H hγ)

private lemma preimageBisection (H : Subgroupoid G) {B : Set (Quiver.Total G)}
    (hB : IsOpenBisection B) : IsOpenBisection (H.hom.toPrefunctor.mapTotal ⁻¹' B) :=
  ⟨hB.isOpen.preimage (isEmbedding_mapTotal_subgroupoid H).continuous,
    fun _ ha _ hb h ↦ (isEmbedding_mapTotal_subgroupoid H).injective
      (hB.injOn_left ha hb (congrArg Subtype.val h)),
    fun _ ha _ hb h ↦ (isEmbedding_mapTotal_subgroupoid H).injective
      (hB.injOn_right ha hb (congrArg Subtype.val h))⟩

private lemma subgrp_symm_proj_eq {V : Set G} (hV : IsInvariant G V)
    {γ₀ : Quiver.Total (invariantSubgroupoid V hV).objs} {δ : Quiver.Total G}
    (hδ : δ ∈ (invariantSubgroupoid V hV).arrowSet)
    (h : δ = (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal γ₀) :
    (subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).symm ⟨δ, hδ⟩ = γ₀ :=
  (subgroupoidTotalHomeomorph _).injective (Subtype.ext
    ((congrArg Subtype.val ((subgroupoidTotalHomeomorph _).apply_symm_apply ⟨δ, hδ⟩)).trans
      (h.trans (subgroupoidTotalHomeomorph_apply _ γ₀).symm)))

variable [TopologicalSpace G]

private lemma twistRestrict_unitEmbed_mem {V : Set G} (hV : IsInvariant G V) (E : Twist G)
    (z : Circle) (x : (invariantSubgroupoid V hV).objs) :
    E.proj (E.unitEmbed z x.1) ∈ (invariantSubgroupoid V hV).arrowSet := by
  rw [E.proj_unitEmbed, (invariantSubgroupoid V hV).gunit_mem_arrowSet_iff]; exact x.2

private lemma twistRestrict_inv_mem {V : Set G} (hV : IsInvariant G V) (E : Twist G)
    (σ : {σ : E.carrier // E.proj σ ∈ (invariantSubgroupoid V hV).arrowSet}) :
    E.proj (E.inv σ.1) ∈ (invariantSubgroupoid V hV).arrowSet := by
  rw [E.proj_inv, (invariantSubgroupoid V hV).ginv_mem_arrowSet_iff]; exact σ.2

private lemma twistRestrict_mul_comp {V : Set G} (hV : IsInvariant G V) (E : Twist G)
    {σ₁ σ₂ : {σ : E.carrier // E.proj σ ∈ (invariantSubgroupoid V hV).arrowSet}}
    (h : ((subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).symm
        ⟨E.proj σ₁.1, σ₁.2⟩).left =
      ((subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).symm
        ⟨E.proj σ₂.1, σ₂.2⟩).right) : (E.proj σ₁.1).left = (E.proj σ₂.1).right := by
  simpa [subgrp_symm_left, subgrp_symm_right] using congrArg Subtype.val h

private lemma twistRestrict_mul_mem {V : Set G} (hV : IsInvariant G V) (E : Twist G)
    {σ₁ σ₂ : {σ : E.carrier // E.proj σ ∈ (invariantSubgroupoid V hV).arrowSet}}
    (h : (E.proj σ₁.1).left = (E.proj σ₂.1).right) :
    E.proj (E.mul σ₁.1 σ₂.1 h) ∈ (invariantSubgroupoid V hV).arrowSet := by
  rw [E.proj_mul]; exact (invariantSubgroupoid V hV).gmul_mem_arrowSet σ₁.2 σ₂.2 h

private lemma twistRestrict_isOpenMap_proj {V : Set G} (hV : IsInvariant G V) (E : Twist G)
    {W : Set {σ : E.carrier // E.proj σ ∈ (invariantSubgroupoid V hV).arrowSet}} (hW : IsOpen W) :
    IsOpen ((fun σ : {σ : E.carrier // E.proj σ ∈ (invariantSubgroupoid V hV).arrowSet} ↦
      (subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).symm ⟨E.proj σ.1, σ.2⟩) '' W) := by
  let H := invariantSubgroupoid V hV; obtain ⟨U₀, hU₀o, rfl⟩ := isOpen_induced_iff.mp hW
  have himg : (fun σ : {σ : E.carrier // E.proj σ ∈ H.arrowSet} ↦
        (subgroupoidTotalHomeomorph H).symm ⟨E.proj σ.1, σ.2⟩) '' (Subtype.val ⁻¹' U₀) =
      (subgroupoidTotalHomeomorph H).symm '' (Subtype.val ⁻¹' (E.proj '' U₀)) := by
    ext γ; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨σ, hσH, hσU, h⟩ ↦ ⟨E.proj σ, hσH, ⟨σ, hσU, rfl⟩, h⟩,
      fun ⟨δ, hδH, ⟨σ, hσU, hσδ⟩, h⟩ ↦ ⟨σ, hσδ ▸ hδH, hσU, by simpa [hσδ] using h⟩⟩
  rw [himg, (subgroupoidTotalHomeomorph H).symm.isOpen_image]
  exact (E.isOpenMap_proj U₀ hU₀o).preimage continuous_subtype_val

private lemma twistRestrict_surjective_proj {V : Set G} (hV : IsInvariant G V) (E : Twist G)
    (γ : Quiver.Total (invariantSubgroupoid V hV).objs) :
    ∃ σ : {σ : E.carrier // E.proj σ ∈ (invariantSubgroupoid V hV).arrowSet},
      (subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).symm ⟨E.proj σ.1, σ.2⟩ = γ := by
  let H := invariantSubgroupoid V hV
  obtain ⟨σ, hσ⟩ := E.surjective_proj (H.hom.toPrefunctor.mapTotal γ)
  exact ⟨⟨σ, by rw [mem_arrowSet_invariantSubgroupoid_iff, hσ]; exact
      (objs_invariantSubgroupoid (G := G) (U := V) hV).subset γ.left.2⟩,
    subgrp_symm_proj_eq hV _ hσ⟩

private lemma twistRestrict_locallyTrivial {V : Set G} (hV : IsInvariant G V) (E : Twist G)
    (γ : Quiver.Total (invariantSubgroupoid V hV).objs) :
    ∃ (B : Set (Quiver.Total (invariantSubgroupoid V hV).objs))
      (S : B → {σ : E.carrier // E.proj σ ∈ (invariantSubgroupoid V hV).arrowSet}),
      IsOpenBisection B ∧ γ ∈ B ∧ Continuous S ∧ ∀ δ : B,
        (subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).symm
          ⟨E.proj (S δ).1, (S δ).2⟩ = δ.1 := by
  let H := invariantSubgroupoid V hV; let ι := H.hom.toPrefunctor.mapTotal
  obtain ⟨B₀, S₀, hB₀, hγB₀, hS₀, hproj₀⟩ := E.locallyTrivial (ι γ)
  have hS_mem : ∀ δ : (ι ⁻¹' B₀), E.proj (S₀ ⟨ι δ.1, δ.2⟩) ∈ H.arrowSet := fun δ ↦ by
    rw [mem_arrowSet_invariantSubgroupoid_iff, hproj₀ ⟨ι δ.1, δ.2⟩]
    exact (objs_invariantSubgroupoid (G := G) (U := V) hV).subset δ.1.left.2
  refine ⟨ι ⁻¹' B₀, fun δ ↦ ⟨S₀ ⟨ι δ.1, δ.2⟩, hS_mem δ⟩, preimageBisection H hB₀, hγB₀,
    Continuous.subtype_mk (hS₀.comp (Continuous.subtype_mk
      ((isEmbedding_mapTotal_subgroupoid H).continuous.comp continuous_subtype_val)
      fun δ ↦ δ.2)) hS_mem, fun δ ↦ subgrp_symm_proj_eq hV _ (hproj₀ ⟨ι δ.1, δ.2⟩)⟩

variable [TauCeti.IsTopologicalGroupoid G]

/-- Restriction `Σ|_{G_V} → G_V` of a twist `E` to an open or closed invariant subgroupoid. -/
noncomputable def twistRestrict (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) : Twist (invariantSubgroupoid V hV).objs where
  carrier := {σ : E.carrier // E.proj σ ∈ (invariantSubgroupoid V hV).arrowSet}
  instTop := inferInstance
  instT2 := inferInstance
  instLC := hVoc.elim
    (fun hVo ↦ ((isOpen_arrowSet_invariantSubgroupoid hV hVo).preimage
      E.continuous_proj).locallyCompactSpace)
    (fun hVc ↦ ((isClosed_arrowSet_invariantSubgroupoid hV hVc).preimage
      E.continuous_proj).locallyCompactSpace)
  proj σ := (subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).symm ⟨E.proj σ.1, σ.2⟩
  unitEmbed z x := ⟨E.unitEmbed z x.1, twistRestrict_unitEmbed_mem hV E z x⟩
  smulCircle z σ := ⟨E.smulCircle z σ.1, E.proj_smulCircle z σ.1 ▸ σ.2⟩
  inv σ := ⟨E.inv σ.1, twistRestrict_inv_mem hV E σ⟩
  mul σ₁ σ₂ h := ⟨E.mul σ₁.1 σ₂.1 (twistRestrict_mul_comp hV E h),
    twistRestrict_mul_mem hV E (twistRestrict_mul_comp hV E h)⟩
  proj_unitEmbed _ _ := (subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).injective
    (Subtype.ext (by simp [subgroupoidTotalHomeomorph_apply, E.proj_unitEmbed]; rfl))
  unitEmbed_injective p₁ p₂ h :=
    let h1 := E.unitEmbed_injective (a₁ := (p₁.1, p₁.2.1)) (a₂ := (p₂.1, p₂.2.1))
      (congrArg Subtype.val h)
    Prod.ext (congrArg (fun p : Circle × G ↦ p.1) h1)
      (Subtype.ext (congrArg (fun p : Circle × G ↦ p.2) h1))
  exists_unitEmbed_of_proj_eq_gunit {σ x} h := by
    obtain ⟨z, hz⟩ := E.exists_unitEmbed_of_proj_eq_gunit (x := x.1) (by
      simpa [subgrp_symm_val,
        show (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal (gunit x) = gunit x.1 from rfl]
        using congrArg (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal h)
    exact ⟨z, Subtype.ext hz⟩
  unitEmbed_mul z w x := Subtype.ext (E.unitEmbed_mul z w x.1)
  proj_smulCircle z σ := (subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).injective
    (Subtype.ext (by simp [E.proj_smulCircle]))
  one_smulCircle σ := Subtype.ext (E.one_smulCircle σ.1)
  mul_smulCircle z w σ := Subtype.ext (E.mul_smulCircle z w σ.1)
  existsUnique_smulCircle_of_proj_eq {σ₁ σ₂} h := by
    obtain ⟨z, hz, hu⟩ := E.existsUnique_smulCircle_of_proj_eq (by
      simpa [subgrp_symm_val] using
        congrArg (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal h)
    exact ⟨z, Subtype.ext hz, fun w hw ↦ hu w (congrArg Subtype.val hw)⟩
  smulCircle_eq_mul_left z σ := Subtype.ext
    (by simpa [subgrp_symm_right] using E.smulCircle_eq_mul_left z σ.1)
  smulCircle_eq_mul_right z σ := Subtype.ext
    (by simpa [subgrp_symm_left] using E.smulCircle_eq_mul_right z σ.1)
  proj_mul _ _ _ := (subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).injective (Subtype.ext
    (by simp [subgroupoidTotalHomeomorph_apply, subgrp_mapTotal_gmul, subgrp_symm_val, E.proj_mul]))
  mul_assoc σ₁ σ₂ σ₃ _ _ := Subtype.ext (E.mul_assoc σ₁.1 σ₂.1 σ₃.1 _ _)
  mul_unitEmbed_one σ := Subtype.ext (by simpa [subgrp_symm_left] using E.mul_unitEmbed_one σ.1)
  unitEmbed_one_mul σ := Subtype.ext (by simpa [subgrp_symm_right] using E.unitEmbed_one_mul σ.1)
  proj_inv _ := (subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).injective (Subtype.ext
    (by simp [subgroupoidTotalHomeomorph_apply, subgrp_mapTotal_ginv, subgrp_symm_val, E.proj_inv]))
  mul_inv_cancel σ := Subtype.ext (by simpa [subgrp_symm_right] using E.mul_inv_cancel σ.1)
  inv_mul_cancel σ := Subtype.ext (by simpa [subgrp_symm_left] using E.inv_mul_cancel σ.1)
  smulCircle_mul_left z σ₁ σ₂ _ := Subtype.ext (E.smulCircle_mul_left z σ₁.1 σ₂.1 _)
  smulCircle_mul_right z σ₁ σ₂ _ := Subtype.ext (E.smulCircle_mul_right z σ₁.1 σ₂.1 _)
  inv_smulCircle z σ := Subtype.ext (E.inv_smulCircle z σ.1)
  continuous_proj := (subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).symm.continuous.comp
    ((E.continuous_proj.comp continuous_subtype_val).subtype_mk _)
  continuous_unitEmbed := (E.continuous_unitEmbed.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_smulCircle := (E.continuous_smulCircle.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_inv := (E.continuous_inv.comp continuous_subtype_val).subtype_mk _
  continuous_mul := (E.continuous_mul.comp
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk
      fun p ↦ twistRestrict_mul_comp hV E p.2)).subtype_mk _
  isOpenMap_proj _ hW := twistRestrict_isOpenMap_proj hV E hW
  surjective_proj := twistRestrict_surjective_proj hV E
  locallyTrivial := twistRestrict_locallyTrivial hV E

private noncomputable def twistFiberEquiv (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) (γ : Quiver.Total (invariantSubgroupoid V hV).objs) :
    (twistRestrict E hV hVoc).Fiber γ ≃
      E.Fiber ((invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal γ) where
  toFun σ := ⟨σ.1.1, (subgrp_symm_val (invariantSubgroupoid V hV) σ.1.2).symm.trans
    (congrArg (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal σ.2)⟩
  invFun σ := ⟨⟨σ.1, (mem_arrowSet_invariantSubgroupoid_iff hV).mpr
      (by rw [σ.2]; exact (objs_invariantSubgroupoid (G := G) (U := V) hV).subset γ.left.2)⟩,
    subgrp_symm_proj_eq hV _ σ.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Canonical linear isometry equivalence identifying the line fiber of `twistRestrict E hV hVoc`
at `γ` with the line fiber of `E` at `ι γ`. -/
noncomputable def twistLineFiberEquiv (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) (γ : Quiver.Total (invariantSubgroupoid V hV).objs) :
    LineFiber (twistRestrict E hV hVoc) γ ≃ₗᵢ[ℂ]
      LineFiber E ((invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal γ) :=
  let σ₀ := LineFiber.baseLift (twistRestrict E hV hVoc) γ
  (LineFiber.equivOfLift σ₀).symm.trans (LineFiber.equivOfLift (twistFiberEquiv E hV hVoc γ σ₀))

private lemma twistLineFiberEquiv_mk (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) (γ : Quiver.Total (invariantSubgroupoid V hV).objs)
    (z : ℂ) (σ : (twistRestrict E hV hVoc).Fiber γ) :
    twistLineFiberEquiv E hV hVoc γ (LineFiber.mk z σ) =
      LineFiber.mk z (twistFiberEquiv E hV hVoc γ σ) := by
  let E_V := twistRestrict E hV hVoc; let σ₀ := LineFiber.baseLift E_V γ
  obtain ⟨u, hu, -⟩ := E_V.existsUnique_smulCircle_of_proj_eq (σ.2.trans σ₀.2.symm)
  have hσ : σ = ⟨E_V.smulCircle u σ₀.1, (E_V.proj_smulCircle u σ₀.1).trans σ₀.2⟩ :=
    Subtype.ext hu.symm
  have hcirc : star (u : ℂ) * ((u : ℂ) * z) = z := by
    calc star (u : ℂ) * ((u : ℂ) * z) = (star (u : ℂ) * (u : ℂ)) * z := by ring
      _ = 1 * z := by rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
          inv_mul_cancel, Circle.coe_one]
      _ = z := one_mul z
  have h1 : LineFiber.mk z σ = LineFiber.mk ((u : ℂ) * z) σ₀ := by
    rw [hσ]; conv_lhs => rw [← hcirc]
    exact LineFiber.mk_smulCircle u ((u : ℂ) * z) σ₀
  have h2 : twistFiberEquiv E hV hVoc γ σ =
      ⟨E.smulCircle u (twistFiberEquiv E hV hVoc γ σ₀).1,
        (E.proj_smulCircle u _).trans (twistFiberEquiv E hV hVoc γ σ₀).2⟩ :=
    Subtype.ext (congrArg (Subtype.val : E_V.carrier → E.carrier) hu.symm)
  rw [twistLineFiberEquiv, LinearIsometryEquiv.trans_apply, h1]
  change LineFiber.equivOfLift (twistFiberEquiv E hV hVoc γ σ₀)
    (LineFiber.coord σ₀ (LineFiber.mk ((u : ℂ) * z) σ₀)) = _
  rw [LineFiber.coord_mk]; change LineFiber.mk ((u : ℂ) * z) (twistFiberEquiv E hV hVoc γ σ₀) = _
  rw [h2]; conv_rhs => rw [← hcirc]
  exact (LineFiber.mk_smulCircle u ((u : ℂ) * z) (twistFiberEquiv E hV hVoc γ σ₀)).symm

/-- Compatibility of `twistLineFiberEquiv` with fiberwise multiplication. -/
theorem twistLineFiberEquiv_fiberMul (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) {α β : Quiver.Total (invariantSubgroupoid V hV).objs}
    (h : α.left = β.right) (u : LineFiber (twistRestrict E hV hVoc) α)
    (v : LineFiber (twistRestrict E hV hVoc) β) :
    twistLineFiberEquiv E hV hVoc (gmul α β h) (LineFiber.fiberMul h u v) =
      LineFiber.fiberCast (show gmul
          ((invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal α)
          ((invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal β)
          (congrArg Subtype.val h) =
          (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal (gmul α β h) from
        match α, β, h with
        | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => by simp [gmul_mk])
        (LineFiber.fiberMul (congrArg Subtype.val h) (twistLineFiberEquiv E hV hVoc α u)
          (twistLineFiberEquiv E hV hVoc β v)) := by
  induction u using LineFiber.ind with
  | h z₁ σ₁ => induction v using LineFiber.ind with
    | h z₂ σ₂ =>
      rw [LineFiber.fiberMul_mk, twistLineFiberEquiv_mk, twistLineFiberEquiv_mk,
        twistLineFiberEquiv_mk]
      erw [LineFiber.fiberMul_mk]
      rw [LineFiber.fiberCast_mk]; congr 1

/-- Compatibility of `twistLineFiberEquiv` with `LineFiber.fiberCast`. -/
theorem twistLineFiberEquiv_fiberCast (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) {γ₁ γ₂ : Quiver.Total (invariantSubgroupoid V hV).objs}
    (h : γ₁ = γ₂) (v : LineFiber (twistRestrict E hV hVoc) γ₁) :
    twistLineFiberEquiv E hV hVoc γ₂ (LineFiber.fiberCast h v) =
      LineFiber.fiberCast (congrArg (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal h)
        (twistLineFiberEquiv E hV hVoc γ₁ v) := by subst h; rfl

/-- Compatibility of `twistLineFiberEquiv` with the unit-space fiber identification. -/
theorem twistLineFiberEquiv_unitFiberEquiv (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) (x : (invariantSubgroupoid V hV).objs) (z : ℂ) :
    twistLineFiberEquiv E hV hVoc (gunit x)
        (LineFiber.unitFiberEquiv (twistRestrict E hV hVoc) x z) =
      LineFiber.unitFiberEquiv E x.1 z := by
  change twistLineFiberEquiv E hV hVoc (gunit x) (LineFiber.mk z _) = LineFiber.mk z _
  rw [twistLineFiberEquiv_mk]; rfl

private lemma coord_twistFiberEquiv (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) (γ : Quiver.Total (invariantSubgroupoid V hV).objs)
    (σ : (twistRestrict E hV hVoc).Fiber γ) (v : LineFiber (twistRestrict E hV hVoc) γ) :
    LineFiber.coord (twistFiberEquiv E hV hVoc γ σ) (twistLineFiberEquiv E hV hVoc γ v) =
      LineFiber.coord σ v := by
  rw [← LineFiber.mk_coord σ v, twistLineFiberEquiv_mk, LineFiber.coord_mk, LineFiber.coord_mk]

private noncomputable def restrictBisection (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) {B₀ : Set (Quiver.Total G)} (S₀ : B₀ → E.carrier)
    (hproj₀ : ∀ δ : B₀, E.proj (S₀ δ) = δ.1) :
    ((invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal ⁻¹' B₀) →
      (twistRestrict E hV hVoc).carrier := fun γ ↦
  ⟨S₀ ⟨(invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal γ.1, γ.2⟩, by
    rw [mem_arrowSet_invariantSubgroupoid_iff, hproj₀ _]
    exact (objs_invariantSubgroupoid (G := G) (U := V) hV).subset γ.1.left.2⟩

private lemma continuous_restrictBisection (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) {B₀ : Set (Quiver.Total G)} {S₀ : B₀ → E.carrier}
    (hS₀ : Continuous S₀) (hproj₀ : ∀ δ : B₀, E.proj (S₀ δ) = δ.1) :
    Continuous (restrictBisection E hV hVoc S₀ hproj₀) :=
  Continuous.subtype_mk (hS₀.comp (Continuous.subtype_mk
    ((isEmbedding_mapTotal_subgroupoid (invariantSubgroupoid V hV)).continuous.comp
      continuous_subtype_val) fun γ ↦ γ.2)) _

private lemma proj_restrictBisection (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) {B₀ : Set (Quiver.Total G)} (S₀ : B₀ → E.carrier)
    (hproj₀ : ∀ δ : B₀, E.proj (S₀ δ) = δ.1)
    (γ : (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal ⁻¹' B₀) :
    (twistRestrict E hV hVoc).proj (restrictBisection E hV hVoc S₀ hproj₀ γ) = γ.1 :=
  subgrp_symm_proj_eq hV _ (hproj₀ _)

end TwistRestrictionDefs

section SectionExtensionAndRestriction

variable {G : Type*} [Groupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]

omit [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] in
private lemma fiberCast_zero_tr {E : Twist G} {γ₁ γ₂ : Quiver.Total G} (h : γ₁ = γ₂) :
    LineFiber.fiberCast h (0 : LineFiber E γ₁) = 0 := by cases h; rfl

omit [T2Space (Quiver.Total G)] in
private lemma restrictSectionFun_continuous (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) (g : CompactlySupportedSection E) :
    IsContinuousSection (twistRestrict E hV hVoc) fun γ ↦
      (twistLineFiberEquiv E hV hVoc γ).symm
        (g ((invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal γ)) := by
  let H := invariantSubgroupoid V hV; let E_V := twistRestrict E hV hVoc
  let ι := H.hom.toPrefunctor.mapTotal
  intro B S hB hS hproj; rw [continuous_iff_continuousAt]; intro γ₀
  obtain ⟨B₀, S₀, hB₀, hγ₀B₀, hS₀, hproj₀⟩ := E.locallyTrivial (ι γ₀.1)
  let W : Set B := {γ : B | ι γ.1 ∈ B₀}
  have hWo : IsOpen W := hB₀.isOpen.preimage ((isEmbedding_mapTotal_subgroupoid H).continuous.comp
    continuous_subtype_val)
  let S₀' : W → E_V.carrier := fun γ ↦ restrictBisection E hV hVoc S₀ hproj₀ ⟨γ.1.1, γ.2⟩
  have hS₀' : Continuous S₀' := (continuous_restrictBisection E hV hVoc hS₀ hproj₀).comp
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) fun γ ↦ γ.2)
  have hproj₀' : ∀ γ : W, E_V.proj (S₀' γ) = γ.1.1 := fun γ ↦
    proj_restrictBisection E hV hVoc S₀ hproj₀ ⟨γ.1.1, γ.2⟩
  obtain ⟨u, hu_cont, hu_spec⟩ := E_V.exists_continuous_circle_of_proj_eq
    (hS.comp continuous_subtype_val) hS₀' fun γ ↦ (hproj γ.1).trans (hproj₀' γ).symm
  have heqW : ∀ γ : W, LineFiber.coord ⟨S γ.1, hproj γ.1⟩
      ((twistLineFiberEquiv E hV hVoc γ.1.1).symm (g (ι γ.1.1))) =
      star (u γ : ℂ) * LineFiber.coord ⟨S₀ ⟨ι γ.1.1, γ.2⟩, hproj₀ ⟨ι γ.1.1, γ.2⟩⟩
        (g (ι γ.1.1)) := fun γ ↦ by
    let σ₀' : E_V.Fiber γ.1.1 := ⟨S₀' γ, hproj₀' γ⟩
    have hSγ : (⟨S γ.1, hproj γ.1⟩ : E_V.Fiber γ.1.1) =
        ⟨E_V.smulCircle (u γ) σ₀'.1, (E_V.proj_smulCircle (u γ) σ₀'.1).trans σ₀'.2⟩ :=
      Subtype.ext (hu_spec γ).symm
    rw [hSγ, LineFiber.coord_smulCircle]; congr 1
    rw [← coord_twistFiberEquiv E hV hVoc γ.1.1 σ₀', LinearIsometryEquiv.apply_symm_apply]; rfl
  have hcontW : Continuous (fun γ : W ↦ LineFiber.coord ⟨S γ.1, hproj γ.1⟩
      ((twistLineFiberEquiv E hV hVoc γ.1.1).symm (g (ι γ.1.1)))) := by
    rw [show (fun γ : W ↦ LineFiber.coord ⟨S γ.1, hproj γ.1⟩ _) = fun γ : W ↦ star (u γ : ℂ) *
        LineFiber.coord ⟨S₀ ⟨ι γ.1.1, γ.2⟩, hproj₀ ⟨ι γ.1.1, γ.2⟩⟩ (g (ι γ.1.1)) from funext heqW]
    exact (continuous_star.comp (continuous_subtype_val.comp hu_cont)).mul
      ((g.continuous_toFun B₀ S₀ hB₀ hS₀ hproj₀).comp (Continuous.subtype_mk
        ((isEmbedding_mapTotal_subgroupoid H).continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)) fun γ ↦ γ.2))
  exact (hWo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨γ₀, hγ₀B₀⟩)).mp hcontW.continuousAt

/-- Extension by zero $C_c(\Sigma|_{G_U}; G_U) \hookrightarrow C_c(\Sigma; G)$ for an open
invariant subset $U \subseteq G^{(0)}$. -/
noncomputable def extendSection (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) (f : CompactlySupportedSection (twistRestrict E hU (Or.inl hUo))) :
    CompactlySupportedSection E :=
  let H := invariantSubgroupoid U hU; let ι := H.hom.toPrefunctor.mapTotal
  let F : ∀ γ : Quiver.Total G, LineFiber E γ := fun γ ↦ by
    classical exact if hγ : γ ∈ H.arrowSet then
      LineFiber.fiberCast (subgrp_symm_val H hγ) (twistLineFiberEquiv E hU (Or.inl hUo) _
        (f ((subgroupoidTotalHomeomorph H).symm ⟨γ, hγ⟩)))
    else 0
  { toFun := F
    continuous_toFun := fun B S hB hS hproj ↦ by
      classical
      rw [continuous_iff_continuousAt]; intro δ₀
      by_cases hδ₀ : δ₀.1 ∈ H.arrowSet
      · let B' := ι ⁻¹' B; let S' := restrictBisection E hU (Or.inl hUo) S hproj
        have hS' := continuous_restrictBisection E hU (Or.inl hUo) hS hproj
        have hproj' := proj_restrictBisection E hU (Or.inl hUo) S hproj
        let W : Set B := {δ : B | δ.1 ∈ H.arrowSet}
        have hWo : IsOpen W := (isOpen_arrowSet_invariantSubgroupoid hU hUo).preimage
          continuous_subtype_val
        have htoB'_mem : ∀ δ : W,
            ι ((subgroupoidTotalHomeomorph H).symm ⟨δ.1.1, δ.2⟩) ∈ B := fun δ ↦ by
          change H.hom.toPrefunctor.mapTotal _ ∈ B; rw [subgrp_symm_val H δ.2]; exact δ.1.2
        let toB' : W → B' := fun δ ↦
          ⟨(subgroupoidTotalHomeomorph H).symm ⟨δ.1.1, δ.2⟩, htoB'_mem δ⟩
        have htoB' : Continuous toB' := Continuous.subtype_mk
          ((subgroupoidTotalHomeomorph H).symm.continuous.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
              fun δ ↦ δ.2)) htoB'_mem
        have heqW : (fun δ : W ↦ LineFiber.coord ⟨S δ.1, hproj δ.1⟩ (F δ.1)) =
            fun δ : W ↦ LineFiber.coord ⟨S' (toB' δ), hproj' (toB' δ)⟩ (f (toB' δ).1) :=
          funext fun δ ↦ by
            dsimp only [F]; split_ifs with hn
            · let γ := (subgroupoidTotalHomeomorph H).symm ⟨δ.1.1, δ.2⟩
              have hcast : ∀ (η₁ η₂ : Quiver.Total G) (hη : η₁ = η₂) (σ₁ : E.Fiber η₁)
                  (v : LineFiber E η₁),
                  LineFiber.coord ⟨σ₁.1, σ₁.2.trans hη⟩ (LineFiber.fiberCast hη v) =
                    LineFiber.coord σ₁ v := by rintro η₁ η₂ rfl _ _; rfl
              let σ' : (twistRestrict E hU (Or.inl hUo)).Fiber γ := ⟨S' (toB' δ), hproj' (toB' δ)⟩
              have hσeq : (⟨S δ.1, hproj δ.1⟩ : E.Fiber δ.1.1) =
                  ⟨(twistFiberEquiv E hU (Or.inl hUo) γ σ').1,
                    (twistFiberEquiv E hU (Or.inl hUo) γ σ').2.trans (subgrp_symm_val H δ.2)⟩ :=
                Subtype.ext (congrArg S (Subtype.ext (subgrp_symm_val H δ.2))).symm
              rw [hσeq, hcast _ _ (subgrp_symm_val H δ.2) (twistFiberEquiv E hU (Or.inl hUo) γ σ'),
                coord_twistFiberEquiv]
            · exact False.elim (hn δ.2)
        refine (hWo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨δ₀, hδ₀⟩)).mp ?_
        change ContinuousAt (fun δ : W ↦ LineFiber.coord ⟨S δ.1, hproj δ.1⟩ (F δ.1)) ⟨δ₀, hδ₀⟩
        rw [heqW]
        exact (f.continuous_toFun B' S' (preimageBisection H hB) hS' hproj').comp htoB'
          |>.continuousAt
      · let K := ι '' sectionSupport (twistRestrict E hU (Or.inl hUo)) f.toFun
        have hKc : IsClosed K := (f.hasCompactSupport_toFun.image
          (isEmbedding_mapTotal_subgroupoid H).continuous).isClosed
        have hδ₀K : δ₀.1 ∉ K := by
          rintro ⟨γ, _, hγeq⟩; exact hδ₀ (hγeq ▸ H.range_mapTotal_hom ▸ ⟨γ, rfl⟩)
        refine (continuousAt_const (y := (0 : ℂ))).congr (EventuallyEq.symm ?_)
        filter_upwards [(hKc.isOpen_compl.preimage continuous_subtype_val).mem_nhds hδ₀K]
          with δ hδK
        dsimp only [F]; split_ifs with hδ
        · have hf0 : f ((subgroupoidTotalHomeomorph H).symm ⟨δ.1, hδ⟩) = 0 := by_contra fun hne ↦
            hδK ⟨_, subset_closure hne, subgrp_symm_val H hδ⟩
          rw [hf0, map_zero, fiberCast_zero_tr, LineFiber.coord_zero]
        · rw [LineFiber.coord_zero]
    hasCompactSupport_toFun := by
      classical
      let K := ι '' sectionSupport (twistRestrict E hU (Or.inl hUo)) f.toFun
      have hKc : IsCompact K :=
        f.hasCompactSupport_toFun.image (isEmbedding_mapTotal_subgroupoid H).continuous
      refine hKc.of_isClosed_subset isClosed_closure (closure_minimal (fun γ hγ ↦ ?_) hKc.isClosed)
      dsimp only [Set.mem_ofPred_eq, F] at hγ; split_ifs at hγ with hγH
      · refine ⟨_, subset_closure fun h0 ↦ hγ ?_, subgrp_symm_val H hγH⟩
        rw [h0, map_zero, fiberCast_zero_tr]
      · exact False.elim (hγ rfl) }

/-- Evaluation of `extendSection` on arrows in the open invariant subgroupoid `G_U`. -/
theorem extendSection_apply_of_mem (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) (f : CompactlySupportedSection (twistRestrict E hU (Or.inl hUo)))
    (γ : Quiver.Total (invariantSubgroupoid U hU).objs) :
    extendSection E hU hUo f ((invariantSubgroupoid U hU).hom.toPrefunctor.mapTotal γ) =
      twistLineFiberEquiv E hU (Or.inl hUo) γ (f γ) := by
  classical
  let H := invariantSubgroupoid U hU
  have hγ : H.hom.toPrefunctor.mapTotal γ ∈ H.arrowSet := H.range_mapTotal_hom ▸ ⟨γ, rfl⟩
  have hsymm : (subgroupoidTotalHomeomorph H).symm ⟨H.hom.toPrefunctor.mapTotal γ, hγ⟩ = γ :=
    subgrp_symm_proj_eq hU _ rfl
  change dite (H.hom.toPrefunctor.mapTotal γ ∈ H.arrowSet) _ _ = _
  split_ifs
  rw [← twistLineFiberEquiv_fiberCast E hU (Or.inl hUo) hsymm,
    LineFiber.fiberCast_apply f.toFun hsymm]

/-- Vanishing of `extendSection` outside the open invariant subgroupoid `G_U`. -/
theorem extendSection_apply_of_notMem (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) (f : CompactlySupportedSection (twistRestrict E hU (Or.inl hUo)))
    {γ : Quiver.Total G} (hγ : γ ∉ (invariantSubgroupoid U hU).arrowSet) :
    extendSection E hU hUo f γ = 0 := by
  classical
  change dite (γ ∈ (invariantSubgroupoid U hU).arrowSet) _ _ = 0
  exact dite_eq_right_iff.mpr fun hm ↦ False.elim (hγ hm)

/-- Closed support of `extendSection E hU hUo f` lies in `G_U`. -/
theorem sectionSupport_extendSection_subset (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) (f : CompactlySupportedSection (twistRestrict E hU (Or.inl hUo))) :
    sectionSupport E (extendSection E hU hUo f).toFun ⊆ (invariantSubgroupoid U hU).arrowSet := by
  classical
  let H := invariantSubgroupoid U hU
  have hKc : IsClosed (H.hom.toPrefunctor.mapTotal ''
      sectionSupport (twistRestrict E hU (Or.inl hUo)) f.toFun) :=
    (f.hasCompactSupport_toFun.image (isEmbedding_mapTotal_subgroupoid H).continuous).isClosed
  refine (closure_minimal (fun γ hγ ↦ ?_) hKc).trans
    (by rintro _ ⟨γ, _, rfl⟩; exact H.range_mapTotal_hom ▸ ⟨γ, rfl⟩)
  by_cases hγH : γ ∈ H.arrowSet
  · have hne : (extendSection E hU hUo f).toFun γ ≠ 0 := hγ
    change dite (γ ∈ H.arrowSet) _ _ ≠ 0 at hne
    split_ifs at hne
    refine ⟨_, subset_closure fun h0 ↦ hne ?_, subgrp_symm_val H hγH⟩
    rw [h0, map_zero, fiberCast_zero_tr]
  · exact False.elim (hγ (extendSection_apply_of_notMem E hU hUo f hγH))

/-- Every compactly supported section on `E` whose support lies in `G_U` comes from extending
a compactly supported section on `Σ|_{G_U}`. -/
theorem exists_extendSection_eq_of_sectionSupport_subset (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) {g : CompactlySupportedSection E}
    (hg : sectionSupport E g.toFun ⊆ (invariantSubgroupoid U hU).arrowSet) :
    ∃ f : CompactlySupportedSection (twistRestrict E hU (Or.inl hUo)),
      extendSection E hU hUo f = g := by
  let H := invariantSubgroupoid U hU; let E_U := twistRestrict E hU (Or.inl hUo)
  let ι := H.hom.toPrefunctor.mapTotal
  have hpre : IsCompact (ι ⁻¹' sectionSupport E g.toFun) :=
    (isEmbedding_mapTotal_subgroupoid H).isInducing.isCompact_iff.mpr (by
      rw [Set.image_preimage_eq_iff.mpr (H.range_mapTotal_hom.symm ▸ hg)]
      exact g.hasCompactSupport_toFun)
  let f : CompactlySupportedSection E_U :=
    { toFun := fun γ ↦ (twistLineFiberEquiv E hU (Or.inl hUo) γ).symm (g (ι γ))
      continuous_toFun := restrictSectionFun_continuous E hU (Or.inl hUo) g
      hasCompactSupport_toFun := hpre.of_isClosed_subset isClosed_closure
        (closure_minimal (fun γ hγ ↦ subset_closure fun h0 ↦ hγ (by simp [h0]))
          (isClosed_closure.preimage (isEmbedding_mapTotal_subgroupoid H).continuous)) }
  refine ⟨f, CompactlySupportedSection.ext fun γ ↦ ?_⟩
  by_cases hγ : γ ∈ H.arrowSet
  · obtain ⟨γ', rfl⟩ := H.range_mapTotal_hom.symm ▸ hγ
    rw [extendSection_apply_of_mem]; exact LinearIsometryEquiv.apply_symm_apply _ _
  · have hg0 : g γ = 0 := by_contra fun hne ↦ hγ (hg (subset_closure hne))
    rw [extendSection_apply_of_notMem E hU hUo f hγ, hg0]

omit [T2Space (Quiver.Total G)] in
/-- Restriction $C_c(\Sigma; G) \to C_c(\Sigma|_{G_V}; G_V)$ for a closed invariant subset
$V \subseteq G^{(0)}$. -/
noncomputable def restrictSection (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVc : IsClosed V) (g : CompactlySupportedSection E) :
    CompactlySupportedSection (twistRestrict E hV (Or.inr hVc)) :=
  let H := invariantSubgroupoid V hV; let ι := H.hom.toPrefunctor.mapTotal
  { toFun := fun γ ↦ (twistLineFiberEquiv E hV (Or.inr hVc) γ).symm (g (ι γ))
    continuous_toFun := restrictSectionFun_continuous E hV (Or.inr hVc) g
    hasCompactSupport_toFun := by
      have hι : Topology.IsClosedEmbedding ι :=
        isClosedEmbedding_mapTotal_subgroupoid (isClosed_arrowSet_invariantSubgroupoid hV hVc)
      refine (hι.isCompact_preimage g.hasCompactSupport_toFun).of_isClosed_subset isClosed_closure
        (closure_minimal (fun γ hγ ↦ subset_closure fun h0 ↦ hγ (by simp [h0]))
          (isClosed_closure.preimage hι.continuous)) }

omit [T2Space (Quiver.Total G)] in
/-- Pointwise evaluation formula for `restrictSection`. -/
@[simp] theorem restrictSection_apply (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVc : IsClosed V) (g : CompactlySupportedSection E)
    (γ : Quiver.Total (invariantSubgroupoid V hV).objs) :
    restrictSection E hV hVc g γ =
      (twistLineFiberEquiv E hV (Or.inr hVc) γ).symm
        (g ((invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal γ)) := by rfl

private lemma exists_zeroAtInfty_extension_tr {X₁ X : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X] [T2Space X₁] [T2Space X]
    [LocallyCompactSpace X] {ι : X₁ → X} (hι : Topology.IsClosedEmbedding ι) (f : C₀(X₁, ℂ)) :
    ∃ g : C₀(X, ℂ), ∀ x : X₁, g (ι x) = f x := by
  let e : OnePoint X₁ → OnePoint X := OnePoint.map ι
  have he_cont : Continuous e := OnePoint.continuous_map hι.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact hι.tendsto_cocompact)
  have he_inj : Function.Injective e := fun a b hab ↦ by
    induction a using OnePoint.rec <;> induction b using OnePoint.rec
    · rfl
    · exact False.elim (OnePoint.infty_ne_coe _ hab)
    · exact False.elim (OnePoint.coe_ne_infty _ hab)
    · simp only [e, OnePoint.map_some, OnePoint.coe_eq_coe] at hab
      exact congrArg OnePoint.some (hι.injective hab)
  obtain ⟨g₁, hg₁⟩ :=
    ContinuousMap.exists_extension' (he_cont.isClosedEmbedding he_inj) f.toOnePoint
  refine ⟨g₁.toZeroAtInfty, fun x ↦ ?_⟩
  have h1 : g₁ (ι x : OnePoint X) = f.toOnePoint x := by
    simpa [e, OnePoint.map_some] using congrFun hg₁ (x : OnePoint X₁)
  have hinf : g₁ OnePoint.infty = f.toOnePoint OnePoint.infty := by
    simpa [e, OnePoint.map_infty] using congrFun hg₁ OnePoint.infty
  simp only [ContinuousMap.toZeroAtInfty_apply, h1, hinf,
    ZeroAtInftyContinuousMap.toOnePoint_coe, ZeroAtInftyContinuousMap.toOnePoint_infty, sub_zero]

/-- Surjectivity of `restrictSection : C_c(Σ; G) → C_c(Σ|_{G_V}; G_V)` on compactly supported
sections for any closed invariant subset $V \subseteq G^{(0)}$. -/
theorem surjective_restrictSection [LocallyCompactSpace (Quiver.Total G)] (E : Twist G)
    {V : Set G} (hV : IsInvariant G V) (hVc : IsClosed V) :
    Function.Surjective (restrictSection E hV hVc) := by
  classical
  intro g
  let H_F := invariantSubgroupoid V hV
  let E_F := twistRestrict E hV (Or.inr hVc)
  let ι := H_F.hom.toPrefunctor.mapTotal
  have hι_closed : Topology.IsClosedEmbedding ι :=
    isClosedEmbedding_mapTotal_subgroupoid (isClosed_arrowSet_invariantSubgroupoid hV hVc)
  have : LocallyCompactSpace (Quiver.Total H_F.objs) :=
    locallyCompactSpace_total_subgroupoid_of_isClosed
      (isClosed_arrowSet_invariantSubgroupoid hV hVc)
  let K₀ := sectionSupport E_F g.toFun; let K := ι '' K₀
  have hK : IsCompact K := g.hasCompactSupport_toFun.image hι_closed.continuous
  choose B₀ S₀ hB₀ hmem₀ hS₀ hproj₀ using fun δ : Quiver.Total G ↦ E.locallyTrivial δ
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun δ : K ↦ B₀ δ.1) (fun δ ↦ (hB₀ δ.1).isOpen)
    fun δ hδ ↦ Set.mem_iUnion.mpr ⟨⟨δ, hδ⟩, hmem₀ δ⟩
  have hKt : K ⊆ ⋃ i : t, B₀ i.1.1 := fun δ hδ ↦ by
    obtain ⟨a, ha, hδa⟩ := Set.mem_iUnion₂.mp (ht hδ); exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hδa⟩
  obtain ⟨χ, _, hχB, hχsum, _⟩ := exists_bisection_partitionOfUnity hK
    (fun i : t ↦ B₀ i.1.1) (fun i : t ↦ hB₀ i.1.1) hKt
  have hpiece : ∀ i : t, ∃ ξ : CompactlySupportedContinuousMap (Quiver.Total G) ℂ,
      tsupport ξ ⊆ B₀ i.1.1 ∧ ∀ γ : Quiver.Total H_F.objs, (hγ : ι γ ∈ B₀ i.1.1) →
        ξ (ι γ) = (χ i (ι γ) : ℂ) * LineFiber.coord ⟨S₀ i.1.1 ⟨ι γ, hγ⟩, hproj₀ i.1.1 ⟨ι γ, hγ⟩⟩
          (twistLineFiberEquiv E hV (Or.inr hVc) γ (g γ)) := by
    intro i
    let φfun : Quiver.Total H_F.objs → ℂ := fun γ ↦ if hγ : ι γ ∈ B₀ i.1.1 then
      ((χ i (ι γ) : ℂ) * LineFiber.coord ⟨S₀ i.1.1 ⟨ι γ, hγ⟩, hproj₀ i.1.1 ⟨ι γ, hγ⟩⟩
        (twistLineFiberEquiv E hV (Or.inr hVc) γ (g γ)))
      else 0
    have hφ_cont : Continuous φfun := continuous_iff_continuousAt.mpr fun γ₀ ↦ by
      by_cases hγ₀ : ι γ₀ ∈ B₀ i.1.1
      · let B' := ι ⁻¹' B₀ i.1.1
        let S' := restrictBisection E hV (Or.inr hVc) (S₀ i.1.1) (hproj₀ i.1.1)
        have hS' := continuous_restrictBisection E hV (Or.inr hVc) (hS₀ i.1.1) (hproj₀ i.1.1)
        have hproj' := proj_restrictBisection E hV (Or.inr hVc) (S₀ i.1.1) (hproj₀ i.1.1)
        have hfun : (fun γ : B' ↦ φfun γ.1) = fun γ : B' ↦
            (χ i (ι γ.1) : ℂ) * LineFiber.coord ⟨S' γ, hproj' γ⟩ (g γ.1) := funext fun γ ↦ by
          dsimp only [φfun]; split_ifs with hn
          · congr 1
            rw [← coord_twistFiberEquiv E hV (Or.inr hVc) γ.1 ⟨S' γ, hproj' γ⟩]; rfl
          · exact False.elim (hn γ.2)
        refine ((hB₀ i.1.1).isOpen.preimage hι_closed.continuous |>.isOpenEmbedding_subtypeVal
          |>.continuousAt_iff (x := ⟨γ₀, hγ₀⟩)).mp ?_
        change ContinuousAt (fun γ : B' ↦ φfun γ.1) ⟨γ₀, hγ₀⟩
        rw [hfun]
        exact ((Complex.continuous_ofReal.comp ((χ i).continuous.comp
          (hι_closed.continuous.comp continuous_subtype_val))).mul
          (g.continuous_toFun B' S' (preimageBisection H_F (hB₀ i.1.1)) hS' hproj')).continuousAt
      · have hev : φfun =ᶠ[𝓝 γ₀] fun _ ↦ (0 : ℂ) := by
          filter_upwards [((isClosed_closure.preimage hι_closed.continuous).isOpen_compl).mem_nhds
            (fun hm ↦ hγ₀ (hχB i hm))] with γ hγ
          dsimp only [φfun]; split_ifs with hm
          · simp [image_eq_zero_of_notMem_tsupport hγ]
          · rfl
        exact continuousAt_const.congr hev.symm
    have hφ_zero : Tendsto φfun (cocompact (Quiver.Total H_F.objs)) (𝓝 0) :=
      Metric.tendsto_nhds.mpr fun ε hε ↦ mem_cocompact.mpr ⟨ι ⁻¹' tsupport (χ i),
        hι_closed.isCompact_preimage (χ i).hasCompactSupport, fun γ hγ ↦ by
          have h0 : φfun γ = 0 := by
            dsimp only [φfun]; split_ifs with hm
            · simp [image_eq_zero_of_notMem_tsupport hγ]
            · rfl
          simpa [h0] using hε⟩
    obtain ⟨ψ, hψ⟩ := exists_zeroAtInfty_extension_tr hι_closed ⟨⟨φfun, hφ_cont⟩, hφ_zero⟩
    obtain ⟨η, hη1, hηc, hηB, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (χ i).hasCompactSupport (hB₀ i.1.1).isOpen (hχB i)
    have hξ_sub : tsupport (fun δ ↦ (η δ : ℂ) * ψ δ) ⊆ tsupport η :=
      closure_minimal (fun δ hδ ↦ subset_tsupport η (fun h0 ↦ hδ (by simp [h0]))) isClosed_closure
    let ξ : CompactlySupportedContinuousMap (Quiver.Total G) ℂ :=
      ⟨⟨fun δ ↦ (η δ : ℂ) * ψ δ, (Complex.continuous_ofReal.comp η.continuous).mul ψ.continuous⟩,
        hηc.of_isClosed_subset isClosed_closure hξ_sub⟩
    refine ⟨ξ, hξ_sub.trans hηB, fun γ hγ ↦ ?_⟩
    change (η (ι γ) : ℂ) * ψ (ι γ) = _; rw [hψ γ]
    change (η (ι γ) : ℂ) * φfun γ = _
    by_cases hts : ι γ ∈ tsupport (χ i)
    · rw [hη1 hts, Pi.one_apply, Complex.ofReal_one, one_mul]
      dsimp only [φfun]; split_ifs; rfl
    · dsimp only [φfun]; split_ifs
      rw [image_eq_zero_of_notMem_tsupport hts, Complex.ofReal_zero, zero_mul, mul_zero]
  choose ξ hξB hξeq using hpiece
  let f : CompactlySupportedSection E := ∑ i : t, CompactlySupportedSection.bisectionSection
    (B₀ i.1.1) (S₀ i.1.1) (hB₀ i.1.1) (hS₀ i.1.1) (hproj₀ i.1.1) (ξ i) (hξB i)
  refine ⟨f, CompactlySupportedSection.ext fun γ ↦ ?_⟩
  change (twistLineFiberEquiv E hV (Or.inr hVc) γ).symm (f (ι γ)) = g γ
  rw [LinearIsometryEquiv.symm_apply_eq]; dsimp only [f]
  rw [CompactlySupportedSection.sum_apply]
  have hterm : ∀ i : t, CompactlySupportedSection.bisectionSection (B₀ i.1.1) (S₀ i.1.1)
      (hB₀ i.1.1) (hS₀ i.1.1) (hproj₀ i.1.1) (ξ i) (hξB i) (ι γ) =
      (χ i (ι γ) : ℂ) • twistLineFiberEquiv E hV (Or.inr hVc) γ (g γ) := by
    intro i; by_cases hγB : ι γ ∈ B₀ i.1.1
    · rw [CompactlySupportedSection.bisectionSection_apply_of_mem hγB, hξeq i γ hγB,
        ← LineFiber.smul_mk, LineFiber.mk_coord]
    · rw [CompactlySupportedSection.bisectionSection_apply_of_notMem hγB,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hγB (hχB i hm),
        Complex.ofReal_zero, zero_smul]
  simp_rw [hterm, ← Finset.sum_smul]
  by_cases hγK : γ ∈ K₀
  · have hsum1 : (∑ i : t, (χ i (ι γ) : ℂ)) = 1 := by
      exact_mod_cast hχsum (ι γ) ⟨γ, hγK, rfl⟩
    rw [hsum1, one_smul]
  · have hg0 : g γ = 0 := by_contra fun hne ↦ hγK (subset_closure hne)
    simp [hg0]

end SectionExtensionAndRestriction

end Papers.arxiv_2412_05410
