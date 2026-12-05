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

public import Papers.arxiv_2412_05410.TwistRestriction
public import Papers.arxiv_2412_05410.UnitExpectation

import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Invariant Subgroupoid C*-Algebra Sequence

Formalization of the top exact/complex row
$C_r^*(\Sigma|_{G_U}; G_U) \hookrightarrow C_r^*(\Sigma; G) \twoheadrightarrow
C_r^*(\Sigma|_{G_F}; G_F)$ of the invariant subgroupoid diagram (`main.tex:405-420`) of
Fuller--Karmakar (`arXiv:2412.05410v1`), under standard Lean axioms:

1. **Fiberwise L2 bridge (`fiberL2InvariantEquiv`, `fiberRepCLM_extendSection_mem`,
   `fiberRepCLM_restrictSection`)**:
   canonical Hilbert space equivalences
   $\ell^2(\Sigma|_{G_V}, (G_V)_x) \simeq \ell^2(\Sigma_x, G_x)$ intertwining compactly supported
   extension and restriction representations.
2. **Open invariant inclusion (`invariantInclusion`)**:
   isometric $*$-homomorphism $C_r^*(\Sigma|_{G_U}; G_U) \hookrightarrow C_r^*(\Sigma; G)$ with
   image $\overline{C_c(\Sigma|_{G_U}; G_U)}^{\|\cdot\|_r}$ and explicit Fourier coefficients.
3. **Closed invariant restriction (`closedInvariantRestrict`)**:
   contractive surjective $*$-homomorphism
   $C_r^*(\Sigma; G) \twoheadrightarrow C_r^*(\Sigma|_{G_F}; G_F)$ with kernel
   $\{a \in C_r^*(\Sigma; G) \colon \mathrm{supp}(a) \subseteq G_U\}$.
-/

public section

open scoped Topology ComplexOrder CompactlySupported InnerProductSpace
open Filter CategoryTheory

namespace Papers.arxiv_2412_05410

open CStarAlgebra.EtaleGroupoid

section FiberwiseOperators

private lemma isClosed_eq_of_denseRange_is {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f g : X → Y} (hf : Continuous f) (hg : Continuous g) {ι : Type*} {d : ι → X}
    (hd : DenseRange d) (h : ∀ i, f (d i) = g (d i)) : ∀ x, f x = g x := fun x ↦
  (hd.closure_range ▸ closure_minimal (by rintro _ ⟨i, rfl⟩; exact h i)
    (isClosed_eq hf hg)) (Set.mem_univ x)

private lemma memℓp_two_iff_is {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    (f : ∀ i, F i) : Memℓp f 2 ↔ Summable fun i ↦ ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma norm_sq_lp_eq_tsum_is {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    (x : lp F 2) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private noncomputable def conjCLM {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) : H₂ →L[ℂ] H₂ :=
  Φ.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
    Φ.symm.toLinearIsometry.toContinuousLinearMap

private lemma conjCLM_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (Φ : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁)
    (v : H₂) : conjCLM Φ T v = Φ (T (Φ.symm v)) := rfl

private lemma conjCLM_norm_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (Φ : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁)
    {C : ℝ} (hC : 0 ≤ C) (hT : ‖T‖ ≤ C) : ‖conjCLM Φ T‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
    rw [conjCLM_apply, Φ.norm_map]
    exact (T.le_opNorm _).trans (mul_le_mul hT (by rw [Φ.symm.norm_map]) (norm_nonneg _) hC)

private lemma conjCLM_add {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (Φ : H₁ ≃ₗᵢ[ℂ] H₂) (T₁ T₂ : H₁ →L[ℂ] H₁) :
    conjCLM Φ (T₁ + T₂) = conjCLM Φ T₁ + conjCLM Φ T₂ :=
  ContinuousLinearMap.ext fun v ↦ by simp only [conjCLM_apply, add_apply, map_add]

private lemma conjCLM_smul {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (Φ : H₁ ≃ₗᵢ[ℂ] H₂) (c : ℂ)
    (T : H₁ →L[ℂ] H₁) : conjCLM Φ (c • T) = c • conjCLM Φ T :=
  ContinuousLinearMap.ext fun v ↦ by simp only [conjCLM_apply, smul_apply, map_smul]

private lemma conjCLM_mul_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (Φ : H₁ ≃ₗᵢ[ℂ] H₂) (T₁ T₂ : H₁ →L[ℂ] H₁) (v : H₂) :
    conjCLM Φ (T₁ * T₂) v = conjCLM Φ T₁ (conjCLM Φ T₂ v) := by
  simp only [conjCLM_apply, mul_apply_eq_comp, LinearIsometryEquiv.symm_apply_apply]

private lemma conjCLM_star_inner {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂]
    (Φ : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) (u v : H₂) :
    ⟪conjCLM Φ (star T) u, v⟫_ℂ = ⟪u, conjCLM Φ T v⟫_ℂ := by
  simp only [conjCLM_apply, ContinuousLinearMap.star_eq_adjoint]
  calc ⟪Φ (ContinuousLinearMap.adjoint T (Φ.symm u)), v⟫_ℂ
      = ⟪Φ (ContinuousLinearMap.adjoint T (Φ.symm u)), Φ (Φ.symm v)⟫_ℂ := by
        rw [Φ.apply_symm_apply]
    _ = ⟪ContinuousLinearMap.adjoint T (Φ.symm u), Φ.symm v⟫_ℂ := Φ.inner_map_map _ _
    _ = ⟪Φ.symm u, T (Φ.symm v)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = ⟪Φ (Φ.symm u), Φ (T (Φ.symm v))⟫_ℂ := (Φ.inner_map_map _ _).symm
    _ = ⟪u, Φ (T (Φ.symm v))⟫_ℂ := by rw [Φ.apply_symm_apply]

end FiberwiseOperators

section TwistBridge

variable {G : Type*} [Groupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
  [IsEtaleGroupoid G]

local instance instIsEtaleGroupoidInvariantSubgroupoidSeq (V : Set G) (hV : IsInvariant G V) :
    IsEtaleGroupoid (invariantSubgroupoid V hV).objs :=
  isEtaleGroupoid_invariantSubgroupoid V hV

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] in
private lemma subgrp_mapTotal_ginv_is (H : Subgroupoid G) (γ : Quiver.Total H.objs) :
    H.hom.toPrefunctor.mapTotal (ginv γ) = ginv (H.hom.toPrefunctor.mapTotal γ) := by
  cases γ; exact Quiver.Total.ext rfl rfl (heq_of_eq (CategoryTheory.Subgroupoid.coe_inv_coe' H _))

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] in
private lemma subgrp_mapTotal_gmul_is (H : Subgroupoid G) {α β : Quiver.Total H.objs}
    (h : α.left = β.right) : H.hom.toPrefunctor.mapTotal (gmul α β h) = gmul
      (H.hom.toPrefunctor.mapTotal α) (H.hom.toPrefunctor.mapTotal β) (congrArg Subtype.val h) := by
  rcases α with ⟨x, y, f⟩; rcases β with ⟨y', z, g⟩; dsimp only at h; subst h; simp [gmul_mk]

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] in
private lemma subgrp_mapTotal_gmul_ginv_is (H : Subgroupoid G) {α β : Quiver.Total H.objs}
    (h : α.left = (ginv β).right) :
    H.hom.toPrefunctor.mapTotal (gmul α (ginv β) h) =
      gmul (H.hom.toPrefunctor.mapTotal α) (ginv (H.hom.toPrefunctor.mapTotal β))
        (by rw [ginv_right]; exact congrArg Subtype.val h) :=
  (subgrp_mapTotal_gmul_is H h).trans (gmul_congr rfl (subgrp_mapTotal_ginv_is H β) _ _)

omit [TopologicalSpace G] [IsEtaleGroupoid G] in
private lemma subgrp_symm_val_is (H : Subgroupoid G) {γ : Quiver.Total G} (hγ : γ ∈ H.arrowSet) :
    H.hom.toPrefunctor.mapTotal ((subgroupoidTotalHomeomorph H).symm ⟨γ, hγ⟩) = γ :=
  congrArg Subtype.val ((subgroupoidTotalHomeomorph H).apply_symm_apply ⟨γ, hγ⟩)

omit [TopologicalSpace G] [IsEtaleGroupoid G] in
private lemma subgrp_symm_left_is (H : Subgroupoid G) {γ : Quiver.Total G} (hγ : γ ∈ H.arrowSet) :
    (((subgroupoidTotalHomeomorph H).symm ⟨γ, hγ⟩).left).1 = γ.left :=
  congrArg Quiver.Total.left (subgrp_symm_val_is H hγ)

omit [TopologicalSpace G] [IsEtaleGroupoid G] in
private lemma subgrp_symm_proj_eq_is {V : Set G} (hV : IsInvariant G V)
    {γ₀ : Quiver.Total (invariantSubgroupoid V hV).objs} {δ : Quiver.Total G}
    (hδ : δ ∈ (invariantSubgroupoid V hV).arrowSet)
    (h : δ = (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal γ₀) :
    (subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).symm ⟨δ, hδ⟩ = γ₀ :=
  (subgroupoidTotalHomeomorph _).injective (Subtype.ext
    ((congrArg Subtype.val ((subgroupoidTotalHomeomorph _).apply_symm_apply ⟨δ, hδ⟩)).trans
      (h.trans (subgroupoidTotalHomeomorph_apply _ γ₀).symm)))

omit [IsEtaleGroupoid G] in
private lemma fiberCast_fiberCast_is {E : Twist G} {γ₁ γ₂ γ₃ : Quiver.Total G}
    (h₁ : γ₁ = γ₂) (h₂ : γ₂ = γ₃) (v : LineFiber E γ₁) :
    LineFiber.fiberCast h₂ (LineFiber.fiberCast h₁ v) = LineFiber.fiberCast (h₁.trans h₂) v := by
  cases h₁; cases h₂; rfl

omit [IsEtaleGroupoid G] in
private lemma fiberCast_zero_is {E : Twist G} {γ₁ γ₂ : Quiver.Total G} (h : γ₁ = γ₂) :
    LineFiber.fiberCast h (0 : LineFiber E γ₁) = 0 := by cases h; rfl

omit [IsEtaleGroupoid G] in
private lemma inner_fiberCast_mul_aux_is {E : Twist G} {α₁ α₂ β₁ β₂ δ₁ δ₂ : Quiver.Total G}
    (h₁ : α₁ = β₁) (h₂ : α₂ = β₂) (hδ : δ₁ = δ₂)
    {hmul₁ : δ₁.left = α₂.right} {hmul₂ : δ₂.left = β₂.right}
    {hc₁ : β₁ = α₁} {hc₂ : gmul δ₁ α₂ hmul₁ = α₁} {hc₃ : gmul δ₂ β₂ hmul₂ = β₁}
    (s : ∀ γ : Quiver.Total G, LineFiber E γ) (v₁ : LineFiber E β₁) (v₂ : LineFiber E β₂) :
    ⟪LineFiber.fiberCast hc₁ v₁, LineFiber.fiberCast hc₂
        (LineFiber.fiberMul hmul₁ (s δ₁) (LineFiber.fiberCast h₂.symm v₂))⟫_ℂ =
      ⟪v₁, LineFiber.fiberCast hc₃ (LineFiber.fiberMul hmul₂ (s δ₂) v₂)⟫_ℂ := by
  subst h₁; subst h₂; subst hδ; simp only [LineFiber.fiberCast_rfl]

omit [TopologicalSpace G] [IsEtaleGroupoid G] in
private noncomputable def sourceFiberInvariantEquiv {V : Set G} (hV : IsInvariant G V)
    (x : (invariantSubgroupoid V hV).objs) :
    SourceFiber (invariantSubgroupoid V hV).objs x ≃ SourceFiber G x.1 where
  toFun η := ⟨(invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal η.1, congrArg Subtype.val η.2⟩
  invFun γ := ⟨(subgroupoidTotalHomeomorph (invariantSubgroupoid V hV)).symm
      ⟨γ.1, (mem_arrowSet_invariantSubgroupoid_iff hV).mpr
        (by rw [γ.2]; exact (objs_invariantSubgroupoid (G := G) (U := V) hV).subset x.2)⟩,
    Subtype.ext ((subgrp_symm_left_is (invariantSubgroupoid V hV) _).trans γ.2)⟩
  left_inv η := Subtype.ext (subgrp_symm_proj_eq_is hV _ rfl)
  right_inv γ := Subtype.ext (subgrp_symm_val_is (invariantSubgroupoid V hV) _)

omit [TopologicalSpace G] [IsEtaleGroupoid G] in
private lemma sourceFiberInvariantEquiv_coe {V : Set G} (hV : IsInvariant G V)
    (x : (invariantSubgroupoid V hV).objs)
    (η : SourceFiber (invariantSubgroupoid V hV).objs x) :
    (sourceFiberInvariantEquiv hV x η).1 =
      (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal η.1 := rfl

variable [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

private noncomputable def fiberL2InvariantEquiv (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) (x : (invariantSubgroupoid V hV).objs) :
    FiberL2 (twistRestrict E hV hVoc) x ≃ₗᵢ[ℂ] FiberL2 E x.1 :=
  let e := sourceFiberInvariantEquiv hV x
  let F : FiberL2 (twistRestrict E hV hVoc) x → FiberL2 E x.1 := fun ξ ↦
    ⟨fun γ ↦ LineFiber.fiberCast
      ((sourceFiberInvariantEquiv_coe hV x (e.symm γ)).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply γ)))
      (twistLineFiberEquiv E hV hVoc (e.symm γ).1 (ξ (e.symm γ))), by
      change Memℓp _ 2; rw [memℓp_two_iff_is]
      refine (e.symm.summable_iff.mpr ((memℓp_two_iff_is (ξ : ∀ η, _)).mp (lp.memℓp ξ))).congr
        fun γ ↦ by rw [LineFiber.norm_fiberCast, LinearIsometryEquiv.norm_map]; rfl⟩
  { toFun := F
    invFun := fun ζ ↦ ⟨fun η ↦ (twistLineFiberEquiv E hV hVoc η.1).symm
      (LineFiber.fiberCast (sourceFiberInvariantEquiv_coe hV x η) (ζ (e η))), by
      change Memℓp _ 2; rw [memℓp_two_iff_is]
      have hnorm : ∀ η, ‖(twistLineFiberEquiv E hV hVoc η.1).symm
          (LineFiber.fiberCast (sourceFiberInvariantEquiv_coe hV x η) (ζ (e η)))‖ ^ 2 =
          ‖ζ (e η)‖ ^ 2 := fun η ↦ by
        dsimp only [e]; rw [LinearIsometryEquiv.norm_map, LineFiber.norm_fiberCast]
      exact (e.summable_iff.mpr ((memℓp_two_iff_is (ζ : ∀ γ, _)).mp (lp.memℓp ζ))).congr
        fun η ↦ (hnorm η).symm⟩
    left_inv := fun ξ ↦ lp.ext (funext fun η ↦ by
      have hcast : ∀ (α : SourceFiber (invariantSubgroupoid V hV).objs x) (hα : α = η)
          (h₁ : (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal α.1 =
            (sourceFiberInvariantEquiv hV x η).1)
          (h₂ : (sourceFiberInvariantEquiv hV x η).1 =
            (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal η.1),
          LineFiber.fiberCast h₂ (LineFiber.fiberCast h₁
            (twistLineFiberEquiv E hV hVoc α.1 (ξ α))) =
            twistLineFiberEquiv E hV hVoc η.1 (ξ η) := by
        rintro α rfl h₁ h₂; rw [fiberCast_fiberCast_is]; rfl
      change (twistLineFiberEquiv E hV hVoc η.1).symm (LineFiber.fiberCast _ (F ξ (e η))) = ξ η
      dsimp only [F, e]
      rw [hcast _ ((sourceFiberInvariantEquiv hV x).symm_apply_apply η) _ _,
        LinearIsometryEquiv.symm_apply_apply])
    right_inv := fun ζ ↦ lp.ext (funext fun γ ↦ by
      change LineFiber.fiberCast _ ((twistLineFiberEquiv E hV hVoc (e.symm γ).1)
        ((twistLineFiberEquiv E hV hVoc (e.symm γ).1).symm _)) = ζ γ
      rw [LinearIsometryEquiv.apply_symm_apply]
      have hcast : ∀ (γ' : SourceFiber G x.1) (hγ : γ' = γ)
          (h₁ : γ'.1 = (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal (e.symm γ).1)
          (h₂ : (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal (e.symm γ).1 = γ.1),
          LineFiber.fiberCast h₂ (LineFiber.fiberCast h₁ (ζ γ')) = ζ γ := by
        rintro γ' rfl h₁ h₂; rw [fiberCast_fiberCast_is]; rfl
      exact hcast _ (e.apply_symm_apply γ) _ _)
    map_add' := fun _ _ ↦ lp.ext (funext fun γ ↦ by
      change LineFiber.fiberCast _ (twistLineFiberEquiv E hV hVoc _ (_ + _)) =
        LineFiber.fiberCast _ _ + LineFiber.fiberCast _ _
      rw [map_add, LineFiber.fiberCast_add])
    map_smul' := fun c ξ ↦ lp.ext (funext fun γ ↦ by
      change LineFiber.fiberCast _ (twistLineFiberEquiv E hV hVoc _ (c • ξ (e.symm γ))) =
        c • LineFiber.fiberCast _ (twistLineFiberEquiv E hV hVoc _ (ξ (e.symm γ)))
      rw [map_smul, LineFiber.fiberCast_smul])
    norm_map' := fun ξ ↦ by
      have hsq : ‖F ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
        rw [norm_sq_lp_eq_tsum_is (F ξ), norm_sq_lp_eq_tsum_is ξ, ← e.symm.tsum_eq]
        exact tsum_congr fun γ ↦ by
          change ‖LineFiber.fiberCast _ (twistLineFiberEquiv E hV hVoc _ (ξ (e.symm γ)))‖ ^ 2 = _
          rw [LineFiber.norm_fiberCast, LinearIsometryEquiv.norm_map]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

omit [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma fiberL2InvariantEquiv_fiberSingle (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVoc : IsOpen V ∨ IsClosed V) (x : (invariantSubgroupoid V hV).objs)
    (η : SourceFiber (invariantSubgroupoid V hV).objs x)
    (v : LineFiber (twistRestrict E hV hVoc) η.1) :
    fiberL2InvariantEquiv E hV hVoc x (fiberSingle (twistRestrict E hV hVoc) η v) =
      fiberSingle E (sourceFiberInvariantEquiv hV x η)
        (LineFiber.fiberCast (sourceFiberInvariantEquiv_coe hV x η).symm
          (twistLineFiberEquiv E hV hVoc η.1 v)) := by
  let e := sourceFiberInvariantEquiv hV x; refine lp.ext (funext fun γ ↦ ?_)
  change LineFiber.fiberCast _ (twistLineFiberEquiv E hV hVoc _ (fiberSingle _ η v (e.symm γ))) = _
  by_cases hγ : γ = e η
  · subst hγ
    have haux : ∀ (η' : SourceFiber (invariantSubgroupoid V hV).objs x) (hη : η' = η)
        (hmap : (invariantSubgroupoid V hV).hom.toPrefunctor.mapTotal η'.1 = (e η).1),
        LineFiber.fiberCast hmap (twistLineFiberEquiv E hV hVoc η'.1
          (fiberSingle (twistRestrict E hV hVoc) η v η')) =
          fiberSingle E (e η) (LineFiber.fiberCast (sourceFiberInvariantEquiv_coe hV x η).symm
            (twistLineFiberEquiv E hV hVoc η.1 v)) (e η) := by
      rintro η' rfl _; rw [fiberSingle_apply_self, fiberSingle_apply_self]
    exact haux _ (e.symm_apply_apply η) _
  · have hne : e.symm γ ≠ η := fun h ↦ hγ (by rw [← h, e.apply_symm_apply])
    rw [fiberSingle_apply_ne _ hne v, map_zero, fiberCast_zero_is, fiberSingle_apply_ne _ hγ _]

private lemma fiberRepCLM_extendSection_mem (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) (f : CompactlySupportedSection (twistRestrict E hU (Or.inl hUo)))
    (y : (invariantSubgroupoid U hU).objs) :
    conjCLM (fiberL2InvariantEquiv E hU (Or.inl hUo) y) (fiberRepCLM f y) =
      fiberRepCLM (extendSection E hU hUo f) y.1 := by
  have : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
    (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
  let Φ := fiberL2InvariantEquiv E hU (Or.inl hUo) y; let e := sourceFiberInvariantEquiv hU y
  refine fiberL2_ext_op fun η₁ η₂ v₁ v₂ ↦ ?_
  let η₁' := e.symm η₁; let η₂' := e.symm η₂
  have hη₁ : (invariantSubgroupoid U hU).hom.toPrefunctor.mapTotal η₁'.1 = η₁.1 :=
    (sourceFiberInvariantEquiv_coe hU y η₁').symm.trans
      (congrArg Subtype.val (e.apply_symm_apply η₁))
  have hη₂ : (invariantSubgroupoid U hU).hom.toPrefunctor.mapTotal η₂'.1 = η₂.1 :=
    (sourceFiberInvariantEquiv_coe hU y η₂').symm.trans
      (congrArg Subtype.val (e.apply_symm_apply η₂))
  have hsing : ∀ (η : SourceFiber G y.1) (v : LineFiber E η.1)
      (hη : (invariantSubgroupoid U hU).hom.toPrefunctor.mapTotal (e.symm η).1 = η.1),
      Φ (fiberSingle (twistRestrict E hU (Or.inl hUo)) (e.symm η)
        ((twistLineFiberEquiv E hU (Or.inl hUo) (e.symm η).1).symm
          (LineFiber.fiberCast hη.symm v))) = fiberSingle E η v := fun η v hη ↦ by
    rw [fiberL2InvariantEquiv_fiberSingle, LinearIsometryEquiv.apply_symm_apply]
    have hl : ∀ (α : SourceFiber G y.1) (hα : α = η) (hc : η.1 = α.1),
        fiberSingle E α (LineFiber.fiberCast hc v) = fiberSingle E η v := by
      rintro α rfl _; rfl
    exact hl (e (e.symm η)) (e.apply_symm_apply η) _
  change ⟪fiberSingle E η₁ v₁, Φ (fiberRepCLM f y (Φ.symm (fiberSingle E η₂ v₂)))⟫_ℂ = _
  rw [inner_fiberRepCLM_single]
  conv_lhs =>
    rw [← hsing η₁ v₁ hη₁, ← hsing η₂ v₂ hη₂, LinearIsometryEquiv.symm_apply_apply,
      Φ.inner_map_map, inner_fiberRepCLM_single]
  let γ₀' := gmul η₁'.1 (ginv η₂'.1) (by rw [ginv_right, η₁'.2, η₂'.2])
  rw [← (twistLineFiberEquiv E hU (Or.inl hUo) η₁'.1).inner_map_map, twistLineFiberEquiv_fiberCast,
    twistLineFiberEquiv_fiberMul, ← extendSection_apply_of_mem E hU hUo f γ₀',
    LinearIsometryEquiv.apply_symm_apply (twistLineFiberEquiv E hU (Or.inl hUo) η₁'.1),
    LinearIsometryEquiv.apply_symm_apply (twistLineFiberEquiv E hU (Or.inl hUo) η₂'.1),
    fiberCast_fiberCast_is]
  exact inner_fiberCast_mul_aux_is hη₁ hη₂
    ((subgrp_mapTotal_gmul_ginv_is _ _).trans (gmul_congr hη₁ (congrArg ginv hη₂) _ _))
    (extendSection E hU hUo f).toFun v₁ v₂

omit [LocallyCompactSpace (Quiver.Total G)] in
private lemma fiberRepCLM_extendSection_notMem (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) (f : CompactlySupportedSection (twistRestrict E hU (Or.inl hUo)))
    {x : G} (hx : x ∉ U) : fiberRepCLM (extendSection E hU hUo f) x = 0 := by
  refine fiberL2_ext_op fun η₁ η₂ v₁ v₂ ↦ ?_
  rw [inner_fiberRepCLM_single, zero_apply, inner_zero_right]
  have hnot : gmul η₁.1 (ginv η₂.1) (by rw [ginv_right, η₁.2, η₂.2]) ∉
      (invariantSubgroupoid U hU).arrowSet := by
    rw [mem_arrowSet_invariantSubgroupoid_iff, gmul_left, ginv_left]
    exact fun hr ↦ hx (η₂.2 ▸ hU.mem_left_of_mem_right hr)
  rw [extendSection_apply_of_notMem E hU hUo f hnot, LineFiber.zero_fiberMul,
    fiberCast_zero_is, inner_zero_right]

omit [T2Space (Quiver.Total G)] in
private lemma fiberRepCLM_restrictSection (E : Twist G) {V : Set G} (hV : IsInvariant G V)
    (hVc : IsClosed V) (g : CompactlySupportedSection E) (y : (invariantSubgroupoid V hV).objs) :
    conjCLM (fiberL2InvariantEquiv E hV (Or.inr hVc) y).symm (fiberRepCLM g y.1) =
      fiberRepCLM (restrictSection E hV hVc g) y := by
  have : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid V hV).objs) :=
    locallyCompactSpace_total_subgroupoid_of_isClosed
      (isClosed_arrowSet_invariantSubgroupoid hV hVc)
  let Φ := fiberL2InvariantEquiv E hV (Or.inr hVc) y
  refine fiberL2_ext_op fun η₁ η₂ v₁ v₂ ↦ ?_
  change ⟪fiberSingle _ η₁ v₁, Φ.symm (fiberRepCLM g y.1 (Φ (fiberSingle _ η₂ v₂)))⟫_ℂ = _
  rw [← Φ.inner_map_map, LinearIsometryEquiv.apply_symm_apply, fiberL2InvariantEquiv_fiberSingle,
    fiberL2InvariantEquiv_fiberSingle, inner_fiberRepCLM_single, inner_fiberRepCLM_single,
    ← (twistLineFiberEquiv E hV (Or.inr hVc) η₁.1).inner_map_map, twistLineFiberEquiv_fiberCast,
    twistLineFiberEquiv_fiberMul, restrictSection_apply, LinearIsometryEquiv.apply_symm_apply,
    fiberCast_fiberCast_is]
  exact inner_fiberCast_mul_aux_is (sourceFiberInvariantEquiv_coe hV y η₁)
    (sourceFiberInvariantEquiv_coe hV y η₂)
    ((gmul_congr (sourceFiberInvariantEquiv_coe hV y η₁)
      (congrArg ginv (sourceFiberInvariantEquiv_coe hV y η₂)) _ _).trans
      (subgrp_mapTotal_gmul_ginv_is _ _).symm)
    g.toFun _ _

end TwistBridge

section FiberwiseLift

private noncomputable def fiberwiseGroupoidOp {G' : Type*} [Category G'] [IsGroupoid G']
    [TopologicalSpace G'] [TopologicalSpace (Quiver.Total G')]
    (E' : Twist G') (T : ∀ x : G', FiberL2 E' x →L[ℂ] FiberL2 E' x)
    (C : ℝ) (hC : 0 ≤ C) (hT : ∀ x : G', ‖T x‖ ≤ C) : GroupoidL2 E' →L[ℂ] GroupoidL2 E' :=
  have hmem : ∀ Ξ : GroupoidL2 E', Memℓp (fun x ↦ T x (Ξ x)) 2 := fun Ξ ↦ by
    rw [memℓp_two_iff_is]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
      (((memℓp_two_iff_is (Ξ : ∀ x, _)).mp (lp.memℓp Ξ)).mul_left (C ^ 2))
    calc ‖T x (Ξ x)‖ ^ 2 ≤ (‖T x‖ * ‖Ξ x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((T x).le_opNorm _) 2
      _ ≤ (C * ‖Ξ x‖) ^ 2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hT x) (norm_nonneg _)) 2
      _ = C ^ 2 * ‖Ξ x‖ ^ 2 := by ring
  LinearMap.mkContinuous
    { toFun := fun Ξ ↦ ⟨fun x ↦ T x (Ξ x), hmem Ξ⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun x ↦ map_add (T x) _ _)
      map_smul' := fun c _ ↦ lp.ext (funext fun x ↦ map_smul (T x) c _) }
    C fun Ξ ↦ by
      let Ψ : GroupoidL2 E' := ⟨fun x ↦ T x (Ξ x), hmem Ξ⟩
      have hsq : ‖Ψ‖ ^ 2 ≤ (C * ‖Ξ‖) ^ 2 := by
        rw [norm_sq_lp_eq_tsum_is Ψ, mul_pow, norm_sq_lp_eq_tsum_is Ξ, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun x ↦ ?_)
          ((memℓp_two_iff_is (Ψ : ∀ x, _)).mp (lp.memℓp Ψ))
          (((memℓp_two_iff_is (Ξ : ∀ x, _)).mp (lp.memℓp Ξ)).mul_left (C ^ 2))
        calc ‖Ψ x‖ ^ 2 ≤ (‖T x‖ * ‖Ξ x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((T x).le_opNorm _) 2
          _ ≤ (C * ‖Ξ x‖) ^ 2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hT x) (norm_nonneg _)) 2
          _ = C ^ 2 * ‖Ξ x‖ ^ 2 := by ring
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

private lemma fiberwiseGroupoidOp_apply {G' : Type*} [Category G'] [IsGroupoid G']
    [TopologicalSpace G'] [TopologicalSpace (Quiver.Total G')]
    (E' : Twist G') (T : ∀ x : G', FiberL2 E' x →L[ℂ] FiberL2 E' x)
    (C : ℝ) (hC : 0 ≤ C) (hT : ∀ x : G', ‖T x‖ ≤ C) (Ξ : GroupoidL2 E') (x : G') :
    fiberwiseGroupoidOp E' T C hC hT Ξ x = T x (Ξ x) := rfl

private lemma norm_fiberwiseGroupoidOp_le {G' : Type*} [Category G'] [IsGroupoid G']
    [TopologicalSpace G'] [TopologicalSpace (Quiver.Total G')]
    (E' : Twist G') (T : ∀ x : G', FiberL2 E' x →L[ℂ] FiberL2 E' x)
    (C : ℝ) (hC : 0 ≤ C) (hT : ∀ x : G', ‖T x‖ ≤ C) :
    ‖fiberwiseGroupoidOp E' T C hC hT‖ ≤ C := by
  dsimp only [fiberwiseGroupoidOp]; exact LinearMap.mkContinuous_norm_le _ hC _

private lemma fiberRepOfCStar_eq_of_coe {G' : Type*} [Category G'] [IsGroupoid G']
    [TopologicalSpace G'] [TopologicalSpace (Quiver.Total G')] [IsEtaleGroupoid G']
    [T2Space (Quiver.Total G')] [LocallyCompactSpace (Quiver.Total G')]
    {E' : Twist G'} {a : ReducedGroupoidCStar E'}
    {T : ∀ x : G', FiberL2 E' x →L[ℂ] FiberL2 E' x} {C : ℝ} {hC : 0 ≤ C} {hT : ∀ x, ‖T x‖ ≤ C}
    (ha : (a : GroupoidL2 E' →L[ℂ] GroupoidL2 E') = fiberwiseGroupoidOp E' T C hC hT)
    (x : G') : fiberRepOfCStar E' x a = T x := by
  ext ξ γ
  have h1 := congrArg (fun (Ξ : GroupoidL2 E') ↦ Ξ x γ)
    (congrArg (fun (A : GroupoidL2 E' →L[ℂ] GroupoidL2 E') ↦ A (groupoidSingle E' x ξ)) ha)
  have h2 := congrArg (fun (ζ : FiberL2 E' x) ↦ ζ γ)
    (coe_reducedGroupoidCStar_apply a (groupoidSingle E' x ξ) x)
  rw [groupoidSingle_apply_self] at h2
  rw [fiberwiseGroupoidOp_apply, groupoidSingle_apply_self] at h1
  exact h2.symm.trans h1

variable {G₁ G₂ : Type*} [Category G₁] [IsGroupoid G₁]
  [TopologicalSpace G₁] [TopologicalSpace (Quiver.Total G₁)] [IsEtaleGroupoid G₁]
  [T2Space (Quiver.Total G₁)] [LocallyCompactSpace (Quiver.Total G₁)]
  [Category G₂] [IsGroupoid G₂]
  [TopologicalSpace G₂] [TopologicalSpace (Quiver.Total G₂)] [IsEtaleGroupoid G₂]
  [T2Space (Quiver.Total G₂)] [LocallyCompactSpace (Quiver.Total G₂)]

private lemma mem_range_coe_of_dense (E₁ : Twist G₁) (E₂ : Twist G₂)
    (rawOp : ReducedGroupoidCStar E₁ →L[ℂ] (GroupoidL2 E₂ →L[ℂ] GroupoidL2 E₂))
    (hCc : ∀ f : CompactlySupportedSection E₁, ∃ b : ReducedGroupoidCStar E₂,
      (b : GroupoidL2 E₂ →L[ℂ] GroupoidL2 E₂) = rawOp (toReducedGroupoidCStar E₁ f))
    (a : ReducedGroupoidCStar E₁) :
    ∃ b : ReducedGroupoidCStar E₂, (b : GroupoidL2 E₂ →L[ℂ] GroupoidL2 E₂) = rawOp a := by
  let coeOp : ReducedGroupoidCStar E₂ → (GroupoidL2 E₂ →L[ℂ] GroupoidL2 E₂) := fun b ↦ b
  have hiso : Isometry coeOp := Isometry.of_dist_eq fun _ _ ↦ rfl
  have himg : rawOp a ∈ rawOp '' closure (Set.range (toReducedGroupoidCStar E₁)) :=
    ⟨a, (denseRange_toReducedGroupoidCStar E₁).closure_range ▸ Set.mem_univ a, rfl⟩
  exact closure_minimal (by rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩; exact hCc f)
    hiso.isClosedEmbedding.isClosed_range (image_closure_subset_closure_image rawOp.continuous himg)

private noncomputable def liftFiberwiseRawOp (E₁ : Twist G₁) (E₂ : Twist G₂)
    (T : ReducedGroupoidCStar E₁ → ∀ y : G₂, FiberL2 E₂ y →L[ℂ] FiberL2 E₂ y)
    (hnorm : ∀ a y, ‖T a y‖ ≤ ‖a‖) (hadd : ∀ a b y, T (a + b) y = T a y + T b y)
    (hsmul : ∀ (c : ℂ) a y, T (c • a) y = c • T a y) :
    ReducedGroupoidCStar E₁ →L[ℂ] (GroupoidL2 E₂ →L[ℂ] GroupoidL2 E₂) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ fiberwiseGroupoidOp E₂ (T a) ‖a‖ (norm_nonneg a) (hnorm a)
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun Ξ ↦ lp.ext (funext fun y ↦ by
        simp only [add_apply, lp.coeFn_add, Pi.add_apply, fiberwiseGroupoidOp_apply, hadd])
      map_smul' := fun c a ↦ ContinuousLinearMap.ext fun Ξ ↦ lp.ext (funext fun y ↦ by
        simp only [RingHom.id_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
          fiberwiseGroupoidOp_apply, hsmul]) }
    1 fun a ↦ by
      rw [one_mul]; exact norm_fiberwiseGroupoidOp_le E₂ (T a) ‖a‖ (norm_nonneg a) (hnorm a)

omit [IsEtaleGroupoid G₂] [T2Space (Quiver.Total G₂)] [LocallyCompactSpace (Quiver.Total G₂)] in
private lemma liftFiberwiseRawOp_apply (E₁ : Twist G₁) (E₂ : Twist G₂)
    (T : ReducedGroupoidCStar E₁ → ∀ y : G₂, FiberL2 E₂ y →L[ℂ] FiberL2 E₂ y)
    (hnorm hadd hsmul) (a : ReducedGroupoidCStar E₁) :
    liftFiberwiseRawOp E₁ E₂ T hnorm hadd hsmul a =
      fiberwiseGroupoidOp E₂ (T a) ‖a‖ (norm_nonneg a) (hnorm a) := rfl

private lemma exists_liftFiberwise_coe (E₁ : Twist G₁) (E₂ : Twist G₂)
    (T : ReducedGroupoidCStar E₁ → ∀ y : G₂, FiberL2 E₂ y →L[ℂ] FiberL2 E₂ y)
    (hnorm : ∀ a y, ‖T a y‖ ≤ ‖a‖) (hadd : ∀ a b y, T (a + b) y = T a y + T b y)
    (hsmul : ∀ (c : ℂ) a y, T (c • a) y = c • T a y)
    (hCc : ∀ f : CompactlySupportedSection E₁, ∃ g : CompactlySupportedSection E₂,
      ∀ y, T (toReducedGroupoidCStar E₁ f) y = fiberRepCLM g y)
    (a : ReducedGroupoidCStar E₁) :
    ∃ b : ReducedGroupoidCStar E₂,
      (b : GroupoidL2 E₂ →L[ℂ] GroupoidL2 E₂) =
        liftFiberwiseRawOp E₁ E₂ T hnorm hadd hsmul a :=
  mem_range_coe_of_dense E₁ E₂ (liftFiberwiseRawOp E₁ E₂ T hnorm hadd hsmul) (fun f ↦ by
    obtain ⟨g, hg⟩ := hCc f
    refine ⟨toReducedGroupoidCStar E₂ g, ContinuousLinearMap.ext fun Ξ ↦ lp.ext (funext fun y ↦ ?_)⟩
    change directSumRepCLM g Ξ y = T (toReducedGroupoidCStar E₁ f) y (Ξ y)
    rw [directSumRepCLM_apply, hg y]) a

private noncomputable def liftFiberwiseStarAlgHom (E₁ : Twist G₁) (E₂ : Twist G₂)
    (T : ReducedGroupoidCStar E₁ → ∀ y : G₂, FiberL2 E₂ y →L[ℂ] FiberL2 E₂ y)
    (hnorm : ∀ a y, ‖T a y‖ ≤ ‖a‖) (hadd : ∀ a b y, T (a + b) y = T a y + T b y)
    (hsmul : ∀ (c : ℂ) a y, T (c • a) y = c • T a y)
    (hmul : ∀ a b y v, T (a * b) y v = T a y (T b y v))
    (hadj : ∀ a y u v, ⟪T (star a) y u, v⟫_ℂ = ⟪u, T a y v⟫_ℂ)
    (hCc : ∀ f : CompactlySupportedSection E₁, ∃ g : CompactlySupportedSection E₂,
      ∀ y, T (toReducedGroupoidCStar E₁ f) y = fiberRepCLM g y) :
    ReducedGroupoidCStar E₁ →⋆ₙₐ[ℂ] ReducedGroupoidCStar E₂ :=
  let lift := fun a ↦ Classical.choose (exists_liftFiberwise_coe E₁ E₂ T hnorm hadd hsmul hCc a)
  have hspec : ∀ a, (lift a : GroupoidL2 E₂ →L[ℂ] GroupoidL2 E₂) =
      liftFiberwiseRawOp E₁ E₂ T hnorm hadd hsmul a :=
    fun a ↦ Classical.choose_spec (exists_liftFiberwise_coe E₁ E₂ T hnorm hadd hsmul hCc a)
  { toFun := lift
    map_zero' := ReducedGroupoidCStar.ext ((hspec 0).trans (map_zero _))
    map_add' := fun a b ↦ ReducedGroupoidCStar.ext ((hspec (a + b)).trans
      ((map_add _ a b).trans (congrArg₂ (· + ·) (hspec a).symm (hspec b).symm)))
    map_mul' := fun a b ↦ ReducedGroupoidCStar.ext (ContinuousLinearMap.ext fun Ξ ↦
      lp.ext (funext fun y ↦ by
        have hrep : ∀ c, fiberRepOfCStar E₂ y (lift c) = T c y :=
          fun c ↦ fiberRepOfCStar_eq_of_coe
            ((hspec c).trans (liftFiberwiseRawOp_apply E₁ E₂ T hnorm hadd hsmul c)) y
        rw [ReducedGroupoidCStar.coe_mul, mul_apply_eq_comp,
          coe_reducedGroupoidCStar_apply, coe_reducedGroupoidCStar_apply (lift a),
          coe_reducedGroupoidCStar_apply (lift b), hrep (a * b), hrep a, hrep b, hmul]))
    map_smul' := fun c a ↦ ReducedGroupoidCStar.ext ((hspec (c • a)).trans
      ((map_smul _ c a).trans (congrArg (c • ·) (hspec a).symm)))
    map_star' := fun a ↦ ReducedGroupoidCStar.ext (by
      rw [ReducedGroupoidCStar.coe_star, ContinuousLinearMap.star_eq_adjoint, hspec, hspec]
      refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun Ξ₁ Ξ₂ ↦ ?_
      simp only [lp.inner_eq_tsum]; refine tsum_congr fun y ↦ ?_
      change ⟪T (star a) y (Ξ₁ y), Ξ₂ y⟫_ℂ = ⟪Ξ₁ y, T a y (Ξ₂ y)⟫_ℂ
      exact hadj a y (Ξ₁ y) (Ξ₂ y)) }

private lemma fiberRepOfCStar_liftFiberwiseStarAlgHom (E₁ : Twist G₁) (E₂ : Twist G₂)
    (T : ReducedGroupoidCStar E₁ → ∀ y : G₂, FiberL2 E₂ y →L[ℂ] FiberL2 E₂ y)
    (hnorm hadd hsmul hmul hadj hCc) (a : ReducedGroupoidCStar E₁) (y : G₂) :
    fiberRepOfCStar E₂ y (liftFiberwiseStarAlgHom E₁ E₂ T hnorm hadd hsmul hmul hadj hCc a) =
      T a y :=
  fiberRepOfCStar_eq_of_coe ((Classical.choose_spec
    (exists_liftFiberwise_coe E₁ E₂ T hnorm hadd hsmul hCc a)).trans
    (liftFiberwiseRawOp_apply E₁ E₂ T hnorm hadd hsmul a)) y

private lemma norm_liftFiberwiseStarAlgHom_le (E₁ : Twist G₁) (E₂ : Twist G₂)
    (T : ReducedGroupoidCStar E₁ → ∀ y : G₂, FiberL2 E₂ y →L[ℂ] FiberL2 E₂ y)
    (hnorm hadd hsmul hmul hadj hCc) (a : ReducedGroupoidCStar E₁) :
    ‖liftFiberwiseStarAlgHom E₁ E₂ T hnorm hadd hsmul hmul hadj hCc a‖ ≤ ‖a‖ :=
  norm_le_of_forall_norm_fiberRepOfCStar_le (norm_nonneg a) fun y ↦ by
    rw [fiberRepOfCStar_liftFiberwiseStarAlgHom]; exact hnorm a y

private lemma liftFiberwiseStarAlgHom_toReducedGroupoidCStar (E₁ : Twist G₁) (E₂ : Twist G₂)
    (T : ReducedGroupoidCStar E₁ → ∀ y : G₂, FiberL2 E₂ y →L[ℂ] FiberL2 E₂ y)
    (hnorm hadd hsmul hmul hadj hCc) {f : CompactlySupportedSection E₁}
    {g : CompactlySupportedSection E₂}
    (hg : ∀ y, T (toReducedGroupoidCStar E₁ f) y = fiberRepCLM g y) :
    liftFiberwiseStarAlgHom E₁ E₂ T hnorm hadd hsmul hmul hadj hCc
        (toReducedGroupoidCStar E₁ f) =
      toReducedGroupoidCStar E₂ g :=
  ReducedGroupoidCStar.ext (ContinuousLinearMap.ext fun Ξ ↦ lp.ext (funext fun y ↦ by
    rw [coe_reducedGroupoidCStar_apply, coe_toReducedGroupoidCStar, directSumRepCLM_apply,
      fiberRepOfCStar_liftFiberwiseStarAlgHom, hg y]))

end FiberwiseLift

section InvariantCStarSequence

variable {G : Type*} [Groupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

local instance instIsEtaleGroupoidInvariantSubgroupoidSeq' (V : Set G) (hV : IsInvariant G V) :
    IsEtaleGroupoid (invariantSubgroupoid V hV).objs :=
  isEtaleGroupoid_invariantSubgroupoid V hV

private lemma continuous_fourierCoeff_apply_is (E : Twist G) (γ : Quiver.Total G) :
    Continuous (fun a : ReducedGroupoidCStar E ↦ fourierCoeff a γ) :=
  Metric.continuous_iff.mpr fun a ε hε ↦ ⟨ε, hε, fun {a'} ha' ↦ by
    rw [dist_eq_norm] at ha' ⊢
    calc ‖fourierCoeff a' γ - fourierCoeff a γ‖ = ‖fourierCoeff (a' - a) γ‖ := by
          rw [← VanishingAtInfinitySection.sub_apply, map_sub]
      _ ≤ ‖a' - a‖ := (VanishingAtInfinitySection.norm_apply_le _ γ).trans (norm_fourierCoeff_le _)
      _ < ε := ha'⟩

private noncomputable def invariantInclusionFiberOp (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U)
    (a : let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
        (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
      ReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo))) (x : G) :
    FiberL2 E x →L[ℂ] FiberL2 E x := by
  classical
  let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
    (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
  exact if hx : x ∈ (invariantSubgroupoid U hU).objs then
    conjCLM (fiberL2InvariantEquiv E hU (Or.inl hUo) ⟨x, hx⟩)
      (fiberRepOfCStar (twistRestrict E hU (Or.inl hUo)) ⟨x, hx⟩ a)
  else 0

private lemma invariantInclusionFiberOp_of_mem (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) (a : let _ :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
      ReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)))
    {x : G} (hx : x ∈ (invariantSubgroupoid U hU).objs) :
    invariantInclusionFiberOp E hU hUo a x =
      conjCLM (fiberL2InvariantEquiv E hU (Or.inl hUo) ⟨x, hx⟩)
        (let _ := (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
         fiberRepOfCStar (twistRestrict E hU (Or.inl hUo)) ⟨x, hx⟩ a) := by
  classical
  unfold invariantInclusionFiberOp
  split_ifs
  rfl

private lemma invariantInclusionFiberOp_of_notMem (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) (a : let _ :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
      ReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)))
    {x : G} (hx : x ∉ (invariantSubgroupoid U hU).objs) :
    invariantInclusionFiberOp E hU hUo a x = 0 := by
  classical
  unfold invariantInclusionFiberOp
  split_ifs
  rfl

private lemma invariantInclusionFiberOp_norm (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ := (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    ∀ a x, ‖invariantInclusionFiberOp E hU hUo a x‖ ≤ ‖a‖ := by
  extract_lets instLC; intro a x
  by_cases hx : x ∈ (invariantSubgroupoid U hU).objs
  · rw [invariantInclusionFiberOp_of_mem E hU hUo a hx]
    exact conjCLM_norm_le _ _ (norm_nonneg a) (norm_fiberRepOfCStar_le ⟨x, hx⟩ a)
  · rw [invariantInclusionFiberOp_of_notMem E hU hUo a hx, norm_zero]; exact norm_nonneg a

private lemma invariantInclusionFiberOp_add (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ := (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    ∀ a b x, invariantInclusionFiberOp E hU hUo (a + b) x =
      invariantInclusionFiberOp E hU hUo a x + invariantInclusionFiberOp E hU hUo b x := by
  extract_lets instLC; intro a b x
  by_cases hx : x ∈ (invariantSubgroupoid U hU).objs
  · rw [invariantInclusionFiberOp_of_mem E hU hUo _ hx,
      invariantInclusionFiberOp_of_mem E hU hUo _ hx,
      invariantInclusionFiberOp_of_mem E hU hUo _ hx, map_add, conjCLM_add]
  · rw [invariantInclusionFiberOp_of_notMem E hU hUo _ hx,
      invariantInclusionFiberOp_of_notMem E hU hUo _ hx,
      invariantInclusionFiberOp_of_notMem E hU hUo _ hx, add_zero]

private lemma invariantInclusionFiberOp_smul (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ := (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    ∀ (c : ℂ) a x, invariantInclusionFiberOp E hU hUo (c • a) x =
      c • invariantInclusionFiberOp E hU hUo a x := by
  extract_lets instLC; intro c a x
  by_cases hx : x ∈ (invariantSubgroupoid U hU).objs
  · rw [invariantInclusionFiberOp_of_mem E hU hUo _ hx,
      invariantInclusionFiberOp_of_mem E hU hUo _ hx, map_smul, conjCLM_smul]
  · rw [invariantInclusionFiberOp_of_notMem E hU hUo _ hx,
      invariantInclusionFiberOp_of_notMem E hU hUo _ hx, smul_zero]

private lemma invariantInclusionFiberOp_mul (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ := (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    ∀ a b x v, invariantInclusionFiberOp E hU hUo (a * b) x v =
      invariantInclusionFiberOp E hU hUo a x (invariantInclusionFiberOp E hU hUo b x v) := by
  extract_lets instLC; intro a b x v
  by_cases hx : x ∈ (invariantSubgroupoid U hU).objs
  · rw [invariantInclusionFiberOp_of_mem E hU hUo _ hx,
      invariantInclusionFiberOp_of_mem E hU hUo _ hx,
      invariantInclusionFiberOp_of_mem E hU hUo _ hx, fiberRepOfCStar_mul, conjCLM_mul_apply]
  · rw [invariantInclusionFiberOp_of_notMem E hU hUo _ hx,
      invariantInclusionFiberOp_of_notMem E hU hUo _ hx,
      invariantInclusionFiberOp_of_notMem E hU hUo _ hx, zero_apply, map_zero]

private lemma invariantInclusionFiberOp_adj (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ := (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    ∀ a x u v, ⟪invariantInclusionFiberOp E hU hUo (star a) x u, v⟫_ℂ =
      ⟪u, invariantInclusionFiberOp E hU hUo a x v⟫_ℂ := by
  extract_lets instLC; intro a x u v
  by_cases hx : x ∈ (invariantSubgroupoid U hU).objs
  · rw [invariantInclusionFiberOp_of_mem E hU hUo _ hx,
      invariantInclusionFiberOp_of_mem E hU hUo _ hx, fiberRepOfCStar_star, conjCLM_star_inner]
  · rw [invariantInclusionFiberOp_of_notMem E hU hUo _ hx,
      invariantInclusionFiberOp_of_notMem E hU hUo _ hx]
    simp only [zero_apply, inner_zero_left, inner_zero_right]

private lemma invariantInclusionFiberOp_cc (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ := (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    ∀ f : CompactlySupportedSection (twistRestrict E hU (Or.inl hUo)),
      ∃ g : CompactlySupportedSection E,
        ∀ x, invariantInclusionFiberOp E hU hUo
          (toReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)) f) x = fiberRepCLM g x := by
  extract_lets instLC; intro f
  refine ⟨extendSection E hU hUo f, fun x ↦ ?_⟩
  by_cases hx : x ∈ (invariantSubgroupoid U hU).objs
  · rw [invariantInclusionFiberOp_of_mem E hU hUo _ hx,
      fiberRepOfCStar_toReducedGroupoidCStar, fiberRepCLM_extendSection_mem]
  · rw [invariantInclusionFiberOp_of_notMem E hU hUo _ hx]
    exact (fiberRepCLM_extendSection_notMem E hU hUo f
      fun h ↦ hx ((objs_invariantSubgroupoid hU).symm ▸ h)).symm

/-- Canonical injective $*$-homomorphism $C_r^*(\Sigma|_{G_U}; G_U) \to C_r^*(\Sigma; G)$ for an
open invariant subset $U \subseteq G^{(0)}$. -/
noncomputable def invariantInclusion (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    ReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)) →⋆ₙₐ[ℂ] ReducedGroupoidCStar E := by
  extract_lets instLC
  exact liftFiberwiseStarAlgHom (twistRestrict E hU (Or.inl hUo)) E
    (invariantInclusionFiberOp E hU hUo) (invariantInclusionFiberOp_norm E hU hUo)
    (invariantInclusionFiberOp_add E hU hUo) (invariantInclusionFiberOp_smul E hU hUo)
    (invariantInclusionFiberOp_mul E hU hUo) (invariantInclusionFiberOp_adj E hU hUo)
    (invariantInclusionFiberOp_cc E hU hUo)

private lemma invariantInclusion_toReducedGroupoidCStar (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    ∀ f : CompactlySupportedSection (twistRestrict E hU (Or.inl hUo)),
      invariantInclusion E hU hUo (toReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)) f) =
        toReducedGroupoidCStar E (extendSection E hU hUo f) := by
  extract_lets instLC; intro f
  exact liftFiberwiseStarAlgHom_toReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)) E
    (invariantInclusionFiberOp E hU hUo) (invariantInclusionFiberOp_norm E hU hUo)
    (invariantInclusionFiberOp_add E hU hUo) (invariantInclusionFiberOp_smul E hU hUo)
    (invariantInclusionFiberOp_mul E hU hUo) (invariantInclusionFiberOp_adj E hU hUo)
    (invariantInclusionFiberOp_cc E hU hUo) fun x ↦ by
      by_cases hx : x ∈ (invariantSubgroupoid U hU).objs
      · rw [invariantInclusionFiberOp_of_mem E hU hUo _ hx,
          fiberRepOfCStar_toReducedGroupoidCStar, fiberRepCLM_extendSection_mem]
      · rw [invariantInclusionFiberOp_of_notMem E hU hUo _ hx]
        exact (fiberRepCLM_extendSection_notMem E hU hUo f
          fun h ↦ hx ((objs_invariantSubgroupoid hU).symm ▸ h)).symm

/-- The invariant subgroupoid inclusion `invariantInclusion` is an isometry. -/
theorem isometry_invariantInclusion (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    Isometry (invariantInclusion E hU hUo) := by
  extract_lets instLC
  refine Isometry.of_dist_eq fun a b ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]; let c := a - b
  refine le_antisymm
    (norm_liftFiberwiseStarAlgHom_le (twistRestrict E hU (Or.inl hUo)) E
      (invariantInclusionFiberOp E hU hUo) (invariantInclusionFiberOp_norm E hU hUo)
      (invariantInclusionFiberOp_add E hU hUo) (invariantInclusionFiberOp_smul E hU hUo)
      (invariantInclusionFiberOp_mul E hU hUo) (invariantInclusionFiberOp_adj E hU hUo)
      (invariantInclusionFiberOp_cc E hU hUo) c)
    (norm_le_of_forall_norm_fiberRepOfCStar_le (norm_nonneg _) fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
  let Φ := fiberL2InvariantEquiv E hU (Or.inl hUo) x
  have hx : fiberRepOfCStar E x.1 (invariantInclusion E hU hUo c) =
      invariantInclusionFiberOp E hU hUo c x.1 :=
    fiberRepOfCStar_liftFiberwiseStarAlgHom (twistRestrict E hU (Or.inl hUo)) E
      (invariantInclusionFiberOp E hU hUo) (invariantInclusionFiberOp_norm E hU hUo)
      (invariantInclusionFiberOp_add E hU hUo) (invariantInclusionFiberOp_smul E hU hUo)
      (invariantInclusionFiberOp_mul E hU hUo) (invariantInclusionFiberOp_adj E hU hUo)
      (invariantInclusionFiberOp_cc E hU hUo) c x.1
  rw [invariantInclusionFiberOp_of_mem E hU hUo c x.2] at hx
  calc ‖fiberRepOfCStar (twistRestrict E hU (Or.inl hUo)) x c v‖
      = ‖Φ (fiberRepOfCStar (twistRestrict E hU (Or.inl hUo)) x c (Φ.symm (Φ v)))‖ := by
        rw [Φ.norm_map, Φ.symm_apply_apply]
    _ = ‖fiberRepOfCStar E x.1 (invariantInclusion E hU hUo c) (Φ v)‖ := by
        rw [hx, conjCLM_apply]
    _ ≤ ‖fiberRepOfCStar E x.1 (invariantInclusion E hU hUo c)‖ * ‖Φ v‖ :=
        (fiberRepOfCStar E x.1 _).le_opNorm _
    _ ≤ ‖invariantInclusion E hU hUo c‖ * ‖Φ v‖ :=
        mul_le_mul_of_nonneg_right (norm_fiberRepOfCStar_le _ _) (norm_nonneg _)
    _ = ‖invariantInclusion E hU hUo c‖ * ‖v‖ := by rw [Φ.norm_map]

/-- Characterization of the image of `invariantInclusion`:
`range (invariantInclusion E hU hUo) = closure (C_c(Σ|_{G_U}; G_U))`. -/
theorem range_invariantInclusion_eq (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    Set.range (invariantInclusion E hU hUo) =
      closure (sectionsSupportedIn E (invariantSubgroupoid U hU).arrowSet) := by
  extract_lets instLC
  let H := invariantSubgroupoid U hU; let E_U := twistRestrict E hU (Or.inl hUo)
  have himg_eq : invariantInclusion E hU hUo '' Set.range (toReducedGroupoidCStar E_U) =
      sectionsSupportedIn E H.arrowSet := by
    ext b; constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨extendSection E hU hUo f, sectionSupport_extendSection_subset E hU hUo f,
        (invariantInclusion_toReducedGroupoidCStar E hU hUo f).symm⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨f, hext⟩ := exists_extendSection_eq_of_sectionSupport_subset E hU hUo hg
      exact ⟨toReducedGroupoidCStar E_U f, ⟨f, rfl⟩,
        (invariantInclusion_toReducedGroupoidCStar E hU hUo f).trans (congrArg _ hext)⟩
  rw [← (isometry_invariantInclusion E hU hUo).isClosedEmbedding.isClosed_range.closure_eq,
    ← himg_eq]
  exact le_antisymm (closure_minimal (fun _ ⟨a, ha⟩ ↦ ha ▸ image_closure_subset_closure_image
    (isometry_invariantInclusion E hU hUo).continuous
    ⟨a, (denseRange_toReducedGroupoidCStar E_U).closure_range ▸ Set.mem_univ a, rfl⟩)
    isClosed_closure) (closure_mono (Set.image_subset_range _ _))

/-- Fourier coefficient compatibility on `invariantInclusion`: arrows in `G_U`. -/
theorem fourierCoeff_invariantInclusion_mem (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    ∀ (a : ReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)))
      (γ : Quiver.Total (invariantSubgroupoid U hU).objs),
      fourierCoeff (invariantInclusion E hU hUo a)
          ((invariantSubgroupoid U hU).hom.toPrefunctor.mapTotal γ) =
        twistLineFiberEquiv E hU (Or.inl hUo) γ (fourierCoeff a γ) := by
  extract_lets instLC; intro a γ
  have hL : Continuous fun b : ReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)) ↦
      fourierCoeff (invariantInclusion E hU hUo b)
        ((invariantSubgroupoid U hU).hom.toPrefunctor.mapTotal γ) :=
    (continuous_fourierCoeff_apply_is E _).comp (isometry_invariantInclusion E hU hUo).continuous
  have hR : Continuous fun b : ReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)) ↦
      twistLineFiberEquiv E hU (Or.inl hUo) γ (fourierCoeff b γ) :=
    (twistLineFiberEquiv E hU (Or.inl hUo) γ).continuous.comp (continuous_fourierCoeff_apply_is _ γ)
  exact isClosed_eq_of_denseRange_is hL hR (denseRange_toReducedGroupoidCStar _) (fun f ↦ by
    rw [invariantInclusion_toReducedGroupoidCStar, fourierCoeff_toReducedGroupoidCStar,
      fourierCoeff_toReducedGroupoidCStar]; exact extendSection_apply_of_mem E hU hUo f γ) a

/-- Fourier coefficient vanishing for `invariantInclusion` outside `G_U`. -/
theorem fourierCoeff_invariantInclusion_notMem (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    ∀ (a : ReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)))
      {δ : Quiver.Total G}, δ ∉ (invariantSubgroupoid U hU).arrowSet →
      fourierCoeff (invariantInclusion E hU hUo a) δ = 0 := by
  extract_lets instLC; intro a δ hδ
  have hcont : Continuous fun b : ReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)) ↦
      fourierCoeff (invariantInclusion E hU hUo b) δ :=
    (continuous_fourierCoeff_apply_is E δ).comp (isometry_invariantInclusion E hU hUo).continuous
  exact isClosed_eq_of_denseRange_is hcont continuous_const (denseRange_toReducedGroupoidCStar _)
    (fun f ↦ by
      rw [invariantInclusion_toReducedGroupoidCStar, fourierCoeff_toReducedGroupoidCStar]
      exact extendSection_apply_of_notMem E hU hUo f hδ) a

private noncomputable def closedInvariantRestrictFiberOp (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) (a : ReducedGroupoidCStar E)
    (y : (invariantSubgroupoid Uᶜ hU.compl).objs) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    FiberL2 (twistRestrict E hU.compl (Or.inr hUo.isClosed_compl)) y →L[ℂ]
      FiberL2 (twistRestrict E hU.compl (Or.inr hUo.isClosed_compl)) y := by
  extract_lets instLC
  exact conjCLM (fiberL2InvariantEquiv E hU.compl (Or.inr hUo.isClosed_compl) y).symm
    (fiberRepOfCStar E y.1 a)

private lemma closedInvariantRestrictFiberOp_def (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) (a : ReducedGroupoidCStar E)
    (y : (invariantSubgroupoid Uᶜ hU.compl).objs) :
    closedInvariantRestrictFiberOp E hU hUo a y =
      conjCLM (fiberL2InvariantEquiv E hU.compl (Or.inr hUo.isClosed_compl) y).symm
        (fiberRepOfCStar E y.1 a) := by rfl

private lemma closedInvariantRestrictFiberOp_norm (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) :
    let _ := locallyCompactSpace_total_subgroupoid_of_isClosed
      (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ a y, ‖closedInvariantRestrictFiberOp E hU hUo a y‖ ≤ ‖a‖ := by
  extract_lets instLC; intro a y
  exact conjCLM_norm_le _ _ (norm_nonneg a) (norm_fiberRepOfCStar_le y.1 a)

private lemma closedInvariantRestrictFiberOp_add (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) :
    let _ := locallyCompactSpace_total_subgroupoid_of_isClosed
      (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ a b y, closedInvariantRestrictFiberOp E hU hUo (a + b) y =
      closedInvariantRestrictFiberOp E hU hUo a y +
        closedInvariantRestrictFiberOp E hU hUo b y := by
  extract_lets instLC; intro a b y
  rw [closedInvariantRestrictFiberOp_def, map_add, conjCLM_add]; rfl

private lemma closedInvariantRestrictFiberOp_smul (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) :
    let _ := locallyCompactSpace_total_subgroupoid_of_isClosed
      (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ (c : ℂ) a y, closedInvariantRestrictFiberOp E hU hUo (c • a) y =
      c • closedInvariantRestrictFiberOp E hU hUo a y := by
  extract_lets instLC; intro c a y
  rw [closedInvariantRestrictFiberOp_def, map_smul, conjCLM_smul]; rfl

private lemma closedInvariantRestrictFiberOp_mul (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) :
    let _ := locallyCompactSpace_total_subgroupoid_of_isClosed
      (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ a b y v, closedInvariantRestrictFiberOp E hU hUo (a * b) y v =
      closedInvariantRestrictFiberOp E hU hUo a y
        (closedInvariantRestrictFiberOp E hU hUo b y v) := by
  extract_lets instLC; intro a b y v
  rw [closedInvariantRestrictFiberOp_def, fiberRepOfCStar_mul, conjCLM_mul_apply]; rfl

private lemma closedInvariantRestrictFiberOp_adj (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) :
    let _ := locallyCompactSpace_total_subgroupoid_of_isClosed
      (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ a y u v, ⟪closedInvariantRestrictFiberOp E hU hUo (star a) y u, v⟫_ℂ =
      ⟪u, closedInvariantRestrictFiberOp E hU hUo a y v⟫_ℂ := by
  extract_lets instLC; intro a y u v
  rw [closedInvariantRestrictFiberOp_def, fiberRepOfCStar_star, conjCLM_star_inner]; rfl

private lemma closedInvariantRestrictFiberOp_cc (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) :
    let _ := locallyCompactSpace_total_subgroupoid_of_isClosed
      (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ f : CompactlySupportedSection E,
      ∃ g : CompactlySupportedSection (twistRestrict E hU.compl (Or.inr hUo.isClosed_compl)),
        ∀ y, closedInvariantRestrictFiberOp E hU hUo (toReducedGroupoidCStar E f) y =
          fiberRepCLM g y := by
  extract_lets instLC; intro f
  refine ⟨restrictSection E hU.compl hUo.isClosed_compl f, fun y ↦ ?_⟩
  rw [closedInvariantRestrictFiberOp_def, fiberRepOfCStar_toReducedGroupoidCStar,
    fiberRepCLM_restrictSection E hU.compl hUo.isClosed_compl f y]

/-- Canonical surjective $*$-homomorphism $C_r^*(\Sigma; G) \to C_r^*(\Sigma|_{G_F}; G_F)$ for
the closed invariant complement $F = U^c$. -/
noncomputable def closedInvariantRestrict (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ReducedGroupoidCStar E →⋆ₙₐ[ℂ]
      ReducedGroupoidCStar (twistRestrict E hU.compl (Or.inr hUo.isClosed_compl)) := by
  extract_lets instLC
  exact liftFiberwiseStarAlgHom E (twistRestrict E hU.compl (Or.inr hUo.isClosed_compl))
    (closedInvariantRestrictFiberOp E hU hUo) (closedInvariantRestrictFiberOp_norm E hU hUo)
    (closedInvariantRestrictFiberOp_add E hU hUo) (closedInvariantRestrictFiberOp_smul E hU hUo)
    (closedInvariantRestrictFiberOp_mul E hU hUo) (closedInvariantRestrictFiberOp_adj E hU hUo)
    (closedInvariantRestrictFiberOp_cc E hU hUo)

private lemma closedInvariantRestrict_toReducedGroupoidCStar (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ f : CompactlySupportedSection E,
      closedInvariantRestrict E hU hUo (toReducedGroupoidCStar E f) =
        toReducedGroupoidCStar (twistRestrict E hU.compl (Or.inr hUo.isClosed_compl))
          (restrictSection E hU.compl hUo.isClosed_compl f) := by
  extract_lets instLC; intro f
  exact liftFiberwiseStarAlgHom_toReducedGroupoidCStar E
    (twistRestrict E hU.compl (Or.inr hUo.isClosed_compl))
    (closedInvariantRestrictFiberOp E hU hUo) (closedInvariantRestrictFiberOp_norm E hU hUo)
    (closedInvariantRestrictFiberOp_add E hU hUo) (closedInvariantRestrictFiberOp_smul E hU hUo)
    (closedInvariantRestrictFiberOp_mul E hU hUo) (closedInvariantRestrictFiberOp_adj E hU hUo)
    (closedInvariantRestrictFiberOp_cc E hU hUo) fun y ↦ by
      rw [closedInvariantRestrictFiberOp_def, fiberRepOfCStar_toReducedGroupoidCStar,
        fiberRepCLM_restrictSection E hU.compl hUo.isClosed_compl f y]

/-- Contractivity `‖φ(a)‖ ≤ ‖a‖` of the closed invariant subgroupoid restriction map. -/
theorem norm_closedInvariantRestrict_le (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ a : ReducedGroupoidCStar E, ‖closedInvariantRestrict E hU hUo a‖ ≤ ‖a‖ := by
  extract_lets instLC; intro a
  exact norm_liftFiberwiseStarAlgHom_le E
    (twistRestrict E hU.compl (Or.inr hUo.isClosed_compl))
    (closedInvariantRestrictFiberOp E hU hUo) (closedInvariantRestrictFiberOp_norm E hU hUo)
    (closedInvariantRestrictFiberOp_add E hU hUo) (closedInvariantRestrictFiberOp_smul E hU hUo)
    (closedInvariantRestrictFiberOp_mul E hU hUo) (closedInvariantRestrictFiberOp_adj E hU hUo)
    (closedInvariantRestrictFiberOp_cc E hU hUo) a

/-- Fourier coefficient compatibility on `closedInvariantRestrict`. -/
theorem fourierCoeff_closedInvariantRestrict (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ (a : ReducedGroupoidCStar E)
      (γ : Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs),
      fourierCoeff (closedInvariantRestrict E hU hUo a) γ =
        (twistLineFiberEquiv E hU.compl (Or.inr hUo.isClosed_compl) γ).symm
          (fourierCoeff a ((invariantSubgroupoid Uᶜ hU.compl).hom.toPrefunctor.mapTotal γ)) := by
  extract_lets instLC; intro a γ
  let ι := (invariantSubgroupoid Uᶜ hU.compl).hom.toPrefunctor.mapTotal
  have hcont_res : Continuous (closedInvariantRestrict E hU hUo) :=
    Metric.continuous_iff.mpr fun b ε hε ↦ ⟨ε, hε, fun {b'} hb' ↦ by
      rw [dist_eq_norm] at hb' ⊢
      exact ((map_sub (closedInvariantRestrict E hU hUo) b' b) ▸
        norm_closedInvariantRestrict_le E hU hUo (b' - b)).trans_lt hb'⟩
  have hL : Continuous fun b : ReducedGroupoidCStar E ↦
      fourierCoeff (closedInvariantRestrict E hU hUo b) γ :=
    (continuous_fourierCoeff_apply_is _ γ).comp hcont_res
  have hR : Continuous fun b : ReducedGroupoidCStar E ↦
      (twistLineFiberEquiv E hU.compl (Or.inr hUo.isClosed_compl) γ).symm (fourierCoeff b (ι γ)) :=
    (twistLineFiberEquiv E hU.compl (Or.inr hUo.isClosed_compl) γ).symm.continuous.comp
      (continuous_fourierCoeff_apply_is E (ι γ))
  exact isClosed_eq_of_denseRange_is hL hR (denseRange_toReducedGroupoidCStar E) (fun f ↦ by
    rw [closedInvariantRestrict_toReducedGroupoidCStar, fourierCoeff_toReducedGroupoidCStar,
      fourierCoeff_toReducedGroupoidCStar]
    exact restrictSection_apply E hU.compl hUo.isClosed_compl f γ) a

/-- Fourier coefficient norms are preserved by `closedInvariantRestrict`. -/
theorem norm_fourierCoeff_closedInvariantRestrict (E : Twist G) {U : Set G}
    (hU : IsInvariant G U) (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ (a : ReducedGroupoidCStar E)
      (γ : Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs),
      ‖fourierCoeff (closedInvariantRestrict E hU hUo a) γ‖ =
        ‖fourierCoeff a ((invariantSubgroupoid Uᶜ hU.compl).hom.toPrefunctor.mapTotal γ)‖ := by
  extract_lets instLC; intro a γ
  rw [fourierCoeff_closedInvariantRestrict, LinearIsometryEquiv.norm_map]

/-- Kernel characterization of `closedInvariantRestrict` (`main.tex:418`):
`closedInvariantRestrict E hU hUo a = 0 ↔ openSupport E a ⊆ G_U`. -/
theorem ker_closedInvariantRestrict_iff (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ a : ReducedGroupoidCStar E,
      closedInvariantRestrict E hU hUo a = 0 ↔
        openSupport E a ⊆ (invariantSubgroupoid U hU).arrowSet := by
  extract_lets instLC; intro a
  let H_F := invariantSubgroupoid Uᶜ hU.compl
  constructor
  · intro ha0 δ hδ; by_contra hδU
    obtain ⟨γ, hγ⟩ := H_F.range_mapTotal_hom.symm ▸ (show δ ∈ H_F.arrowSet from hδU)
    have hnorm := norm_fourierCoeff_closedInvariantRestrict E hU hUo a γ
    rw [ha0, map_zero, VanishingAtInfinitySection.zero_apply, norm_zero, hγ, eq_comm,
      norm_eq_zero] at hnorm
    exact (mem_openSupport_iff E a δ).mp hδ hnorm
  · intro hsub; refine fourierCoeff_injective (VanishingAtInfinitySection.ext fun γ ↦ ?_)
    rw [map_zero, VanishingAtInfinitySection.zero_apply, fourierCoeff_closedInvariantRestrict,
      LinearIsometryEquiv.map_eq_zero_iff]
    by_contra hne
    exact ((objs_invariantSubgroupoid (G := G) (U := Uᶜ) hU.compl).subset γ.left.2)
      ((mem_arrowSet_invariantSubgroupoid_iff hU).mp (hsub hne))

/-- Surjectivity of `closedInvariantRestrict : C_r^*(Σ; G) → C_r^*(Σ|_{G_F}; G_F)`. -/
theorem surjective_closedInvariantRestrict (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    Function.Surjective (closedInvariantRestrict E hU hUo) := by
  extract_lets instLC
  let E_F := twistRestrict E hU.compl (Or.inr hUo.isClosed_compl)
  have hsub : Set.range (toReducedGroupoidCStar E_F) ⊆
      Set.range (closedInvariantRestrict E hU hUo) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨f, rfl⟩ := surjective_restrictSection E hU.compl hUo.isClosed_compl g
    exact ⟨toReducedGroupoidCStar E f,
      closedInvariantRestrict_toReducedGroupoidCStar E hU hUo f⟩
  rw [← Set.range_eq_univ, ← (closedInvariantRestrict E hU hUo).isClosed_setRange.closure_eq]
  exact Set.univ_subset_iff.mp
    ((denseRange_toReducedGroupoidCStar E_F).closure_range ▸ closure_mono hsub)

end InvariantCStarSequence

end Papers.arxiv_2412_05410
