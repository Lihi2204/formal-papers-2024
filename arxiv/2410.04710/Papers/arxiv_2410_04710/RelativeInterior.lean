/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Liguo Jiao, Vu Hong Quan,
   Duong Thi Viet An, "Approximate optimality conditions and sensitivity analysis in nearly
   convex optimization", arXiv:2410.04710, https://arxiv.org/abs/2410.04710. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04710.Basic
public import TauCeti.Analysis.Convex.Intrinsic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Relative Interiors, Separation, and Intersections of Nearly Convex Sets

This module establishes the finite-dimensional geometric properties of nearly convex sets used in
Sections 2–4 of arXiv:2410.04710 (*Approximate optimality conditions and sensitivity analysis in
nearly convex optimization*):

1. Invariance of the relative interior `intrinsicInterior ℝ` between a nearly convex set `D`, its
   convex core `C`, and its closure `closure D`.
2. Commutation of `intrinsicInterior ℝ` with linear images (in particular, coordinate projections
   onto effective domains `effDom φ` and `setDom G`).
3. Characterization of `intrinsicInterior ℝ (epigraph φ)` for proper nearly convex functions.
4. Proper hyperplane separation of a point outside `intrinsicInterior ℝ Ω` from a nonempty nearly
   convex set `Ω`.
5. Preservation of near convexity and relative interior under finite intersections when relative
   interiors meet.

## Main declarations

* `Papers.«arxiv-2410.04710».intrinsicInterior_closure_eq_of_convex` — `ri (closure C) = ri C` for
  a convex subset `C` of a finite-dimensional real normed space.
* `Papers.«arxiv-2410.04710».IsNearlyConvex.intrinsicInterior_eq_core` — `ri D = ri C` when
  `C ⊆ D ⊆ closure C` and `C` is convex.
* `Papers.«arxiv-2410.04710».intrinsicInterior_linear_image` and
  `Papers.«arxiv-2410.04710».IsNearlyConvex.intrinsicInterior_linear_image` — linear image formula
  `ri (L '' D) = L '' ri D`.
* `Papers.«arxiv-2410.04710».IsNearlyConvexFn.mem_intrinsicInterior_epigraph_iff` —
  `(x, λ) ∈ ri (epi φ) ↔ x ∈ ri (dom φ) ∧ φ x < λ`.
* `Papers.«arxiv-2410.04710».IsNearlyConvex.exists_proper_sep_point` — proper separation of a point
  outside `ri Ω` from a nonempty nearly convex set `Ω`.
* `Papers.«arxiv-2410.04710».IsNearlyConvex.inter` and
  `Papers.«arxiv-2410.04710».IsNearlyConvex.iInter_fin` — near convexity of binary and finite
  intersections under relative-interior qualification.

## Source correspondence

Read against `main.tex` (`arXiv:2410.04710`):

* Proposition 2.2 (lines 229–248): `IsNearlyConvexFn.mem_intrinsicInterior_epigraph_iff` and
  `IsNearlyConvex.exists_proper_sep_point`.
* Theorem 2.1, Corollary 2.2, Corollary 2.3, Theorem 2.2 (lines 320–497):
  `IsNearlyConvexFn.isNearlyConvex_effDom`, `IsNearlyConvexSetMap.isNearlyConvex_setDom`,
  `IsNearlyConvex.inter`, `IsNearlyConvex.iInter_fin`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2410_04710

/-! ### Relative interior of convex closures and nearly convex sets -/

section RelativeInteriorCore

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- In a finite-dimensional real normed space, the affine span of `closure C` equals the affine
span of `C`. -/
theorem affineSpan_closure_eq (C : Set E) :
    affineSpan ℝ (closure C) = affineSpan ℝ C := by
  refine le_antisymm ?_ (affineSpan_mono ℝ subset_closure)
  exact affineSpan_le.2 (closure_minimal (subset_affineSpan ℝ C)
    (affineSpan ℝ C).isClosed_of_finiteDimensional)

/-- Rockafellar's closure invariance: for a convex set `C` in a finite-dimensional real normed
space, `intrinsicInterior ℝ (closure C) = intrinsicInterior ℝ C`. -/
theorem intrinsicInterior_closure_eq_of_convex {C : Set E} (hC : Convex ℝ C) :
    intrinsicInterior ℝ (closure C) = intrinsicInterior ℝ C := by
  refine subset_antisymm (fun y hy ↦ ?_)
    (TauCeti.intrinsicInterior_mono_of_affineSpan_eq subset_closure (affineSpan_closure_eq C).symm)
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp at hy
  obtain ⟨x, hx⟩ := hne.intrinsicInterior hC
  have hv : y - x ∈ (affineSpan ℝ (closure C)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hy)
      (subset_closure (intrinsicInterior_subset hx))
  obtain ⟨t, htmem, htpos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace htpos : 0 < t := mem_Ioi.1 htpos
  have hz : y + t • (y - x) ∈ intrinsicClosure ℝ C := by
    rwa [intrinsicClosure_eq_closure]
  refine hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx hz
    ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, by field_simp; ring, ?_⟩
  match_scalars
  · field_simp
    ring
  · field_simp

/-- A nearly convex set `D` with convex core `C` (`C ⊆ D ⊆ closure C`) has the same affine span
and relative interior as `C` and `closure D`. -/
theorem IsNearlyConvex.affineSpan_eq_core {D C : Set E} (hCD : C ⊆ D) (hDC : D ⊆ closure C) :
    affineSpan ℝ D = affineSpan ℝ C := by
  refine le_antisymm ?_ (affineSpan_mono ℝ hCD)
  rw [← affineSpan_closure_eq C]
  exact affineSpan_mono ℝ hDC

/-- Invariance of `intrinsicInterior ℝ` between a nearly convex set `D` and its convex core `C`. -/
theorem IsNearlyConvex.intrinsicInterior_eq_core {D C : Set E} (hC : Convex ℝ C)
    (hCD : C ⊆ D) (hDC : D ⊆ closure C) :
    intrinsicInterior ℝ D = intrinsicInterior ℝ C := by
  have h1 : intrinsicInterior ℝ C ⊆ intrinsicInterior ℝ D :=
    TauCeti.intrinsicInterior_mono_of_affineSpan_eq hCD
      (IsNearlyConvex.affineSpan_eq_core hCD hDC).symm
  have h2 : intrinsicInterior ℝ D ⊆ intrinsicInterior ℝ (closure C) := by
    refine TauCeti.intrinsicInterior_mono_of_affineSpan_eq hDC ?_
    rw [IsNearlyConvex.affineSpan_eq_core hCD hDC, affineSpan_closure_eq]
  rw [intrinsicInterior_closure_eq_of_convex hC] at h2
  exact subset_antisymm h2 h1

/-- A nearly convex set has the same relative interior as its closure. -/
theorem IsNearlyConvex.intrinsicInterior_closure_eq {D : Set E} (hD : IsNearlyConvex D) :
    intrinsicInterior ℝ (closure D) = intrinsicInterior ℝ D := by
  obtain ⟨C, hC, hCD, hDC⟩ := isNearlyConvex_iff.1 hD
  rw [closure_eq_of_subset_closure hCD hDC, intrinsicInterior_closure_eq_of_convex hC,
    IsNearlyConvex.intrinsicInterior_eq_core hC hCD hDC]

/-- Every nonempty nearly convex set in a finite-dimensional real normed space has a nonempty
convex relative interior. -/
theorem IsNearlyConvex.intrinsicInterior_nonempty {D : Set E} (hD : IsNearlyConvex D)
    (hne : D.Nonempty) : (intrinsicInterior ℝ D).Nonempty := by
  obtain ⟨C, hC, hCD, hDC⟩ := isNearlyConvex_iff.1 hD
  have hCne : C.Nonempty := by
    by_contra hCempty
    rw [not_nonempty_iff_eq_empty] at hCempty
    rw [hCempty, closure_empty] at hDC
    obtain ⟨x, hx⟩ := hne
    exact hDC hx
  rw [IsNearlyConvex.intrinsicInterior_eq_core hC hCD hDC]
  exact hCne.intrinsicInterior hC

/-- Every nearly convex set has a convex relative interior. -/
theorem IsNearlyConvex.convex_intrinsicInterior {D : Set E} (hD : IsNearlyConvex D) :
    Convex ℝ (intrinsicInterior ℝ D) := by
  obtain ⟨C, hC, hCD, hDC⟩ := isNearlyConvex_iff.1 hD
  rw [IsNearlyConvex.intrinsicInterior_eq_core hC hCD hDC]
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp [show b = 1 by linarith, hy]
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp [show a = 1 by linarith, hx]
  exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hx (subset_intrinsicClosure (intrinsicInterior_subset hy)) ⟨a, b, hapos, hbpos, hab, rfl⟩

/-- Relative interior commutes with linear images for convex sets in finite dimensions. -/
theorem Convex.intrinsicInterior_linear_image {C : Set E} (hC : Convex ℝ C) (L : E →ₗ[ℝ] F) :
    intrinsicInterior ℝ (L '' C) = L '' intrinsicInterior ℝ C := by
  refine subset_antisymm (fun y hy ↦ ?_) ?_
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · simp at hy
    obtain ⟨x₀, hx₀⟩ := hne.intrinsicInterior hC
    obtain ⟨x₁, hx₁, rfl⟩ := intrinsicInterior_subset hy
    have hv : L x₁ - L x₀ ∈ (affineSpan ℝ (L '' C)).direction := by
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (mem_image_of_mem L hx₁)
        (mem_image_of_mem L (intrinsicInterior_subset hx₀))
    obtain ⟨t, htmem, htpos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hv).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace htpos : 0 < t := mem_Ioi.1 htpos
    obtain ⟨x₂, hx₂, hx₂eq⟩ := htmem
    let x := (1 / (1 + t)) • x₂ + (t / (1 + t)) • x₀
    have hxmem : x ∈ intrinsicInterior ℝ C := by
      refine hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx₀
        (subset_intrinsicClosure hx₂) ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity,
          by field_simp; ring, ?_⟩
      dsimp only [x]
      abel
    refine ⟨x, hxmem, ?_⟩
    dsimp only [x]
    rw [map_add, map_smul, map_smul, hx₂eq]
    match_scalars
    · field_simp
    · field_simp
      ring
  · rintro _ ⟨x, hx, rfl⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hx ⊢
    have hmap : (affineSpan ℝ C).map L.toAffineMap = affineSpan ℝ (L '' C) :=
      AffineSubspace.map_span L.toAffineMap C
    refine ⟨?_, ?_⟩
    · rw [← hmap]
      exact ⟨x, hx.1, rfl⟩
    · have hdir_eq : (affineSpan ℝ (L '' C)).direction = (affineSpan ℝ C).direction.map L := by
        rw [← hmap, AffineSubspace.map_direction]
        rfl
      have hdir_map : (affineSpan ℝ C).direction ≤
          (affineSpan ℝ (L '' C)).direction.comap L := by
        rw [hdir_eq]
        intro v hv
        exact ⟨v, hv, rfl⟩
      let Ldir : (affineSpan ℝ C).direction →ₗ[ℝ] (affineSpan ℝ (L '' C)).direction :=
        L.restrict hdir_map
      have hsurj : Function.Surjective Ldir := by
        rintro ⟨w, hw⟩
        rw [hdir_eq] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact ⟨⟨v, hv⟩, rfl⟩
      have hopen : IsOpenMap Ldir := LinearMap.isOpenMap_of_finiteDimensional Ldir hsurj
      obtain ⟨r, hrpos, hrball⟩ := Metric.eventually_nhds_iff_ball.1 hx.2
      let U : Set (affineSpan ℝ C).direction :=
        {v | x + (v : E) ∈ Metric.ball x r}
      have hUopen : IsOpen U :=
        Metric.isOpen_ball.preimage (continuous_const.add continuous_subtype_val)
      have h0U : (0 : (affineSpan ℝ C).direction) ∈ U := by
        simp [U, hrpos]
      have hopen_nhds : Ldir '' U ∈ 𝓝 (0 : (affineSpan ℝ (L '' C)).direction) := by
        have h0 : Ldir 0 = 0 := map_zero Ldir
        rw [← h0]
        exact (hopen U hUopen).mem_nhds (mem_image_of_mem Ldir h0U)
      obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff_ball.1 hopen_nhds
      rw [Metric.eventually_nhds_iff_ball]
      refine ⟨δ, hδpos, fun y hyball hyaff ↦ ?_⟩
      have hv : y - L x ∈ (affineSpan ℝ (L '' C)).direction :=
        AffineSubspace.vsub_mem_direction hyaff
          (subset_affineSpan ℝ (L '' C) (mem_image_of_mem L
            (hrball x (Metric.mem_ball_self hrpos) hx.1)))
      have hvball : (⟨y - L x, hv⟩ : (affineSpan ℝ (L '' C)).direction) ∈ Metric.ball 0 δ := by
        rw [Metric.mem_ball, dist_zero_right]
        change ‖y - L x‖ < δ
        rw [Metric.mem_ball, dist_eq_norm] at hyball
        exact hyball
      obtain ⟨v, hvU, hveq⟩ := hδball _ hvball
      have hxv_aff : x + (v : E) ∈ affineSpan ℝ C := by
        rw [add_comm]
        exact AffineSubspace.vadd_mem_of_mem_direction v.2 hx.1
      have hxv_C : x + (v : E) ∈ C := hrball (x + (v : E)) hvU hxv_aff
      refine ⟨x + (v : E), hxv_C, ?_⟩
      have hLv : L (v : E) = y - L x := congrArg Subtype.val hveq
      rw [map_add, hLv]
      abel

/-- Relative interior commutes with continuous linear images for nearly convex sets. -/
theorem IsNearlyConvex.intrinsicInterior_linear_image {D : Set E} (hD : IsNearlyConvex D)
    (L : E →L[ℝ] F) :
    intrinsicInterior ℝ (L '' D) = L '' intrinsicInterior ℝ D := by
  obtain ⟨C, hC, hCD, hDC⟩ := isNearlyConvex_iff.1 hD
  have hLC : Convex ℝ (L '' C) := hC.linear_image L.toLinearMap
  have hLC_sub : L '' C ⊆ L '' D := image_mono hCD
  have hLD_cl : L '' D ⊆ closure (L '' C) :=
    (image_mono hDC).trans (image_closure_subset_closure_image L.continuous)
  rw [IsNearlyConvex.intrinsicInterior_eq_core hLC hLC_sub hLD_cl,
    IsNearlyConvex.intrinsicInterior_eq_core hC hCD hDC]
  exact Convex.intrinsicInterior_linear_image hC L.toLinearMap

/-- Transport of `intrinsicInterior` between `E × F` and `WithLp 2 (E × F)`. -/
theorem intrinsicInterior_withLp_prod_eq (S : Set (E × F)) :
    intrinsicInterior ℝ (WithLp.toLp 2 '' S) = WithLp.toLp 2 '' intrinsicInterior ℝ S := by
  let e : (E × F) ≃ᵃ[ℝ] WithLp 2 (E × F) :=
    ((WithLp.linearEquiv 2 ℝ (E × F)).symm).toAffineEquiv
  exact e.intrinsicInterior_image S

end RelativeInteriorCore

/-! ### Domains and epigraphs of nearly convex functions and set-valued mappings -/

section EpigraphAndDomain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For any `φ : E → EReal`, `effDom φ = Prod.fst '' epigraph φ`. -/
theorem effDom_eq_fst_image_epigraph (φ : E → EReal) :
    effDom φ = Prod.fst '' epigraph φ := by
  ext x
  simp only [mem_effDom_iff, mem_image, mem_epigraph_iff, Prod.exists]
  constructor
  · intro htop
    exact ⟨x, (φ x).toReal, EReal.le_coe_toReal htop, rfl⟩
  · rintro ⟨a, r, hr, rfl⟩ htop
    rw [htop] at hr
    exact not_le_of_gt (EReal.coe_lt_top r) hr

omit [FiniteDimensional ℝ E] in
/-- For a proper nearly convex function `φ`, `effDom φ` is nearly convex and
`ri (effDom φ) = Prod.fst '' ri (epigraph φ)`. -/
theorem IsNearlyConvexFn.isNearlyConvex_effDom (φ : E → EReal) (hφ : IsNearlyConvexFn φ) :
    IsNearlyConvex (effDom φ) := by
  rw [effDom_eq_fst_image_epigraph φ]
  exact (isNearlyConvexFn_iff.1 hφ).continuousLinear_image (ContinuousLinearMap.fst ℝ E ℝ)

/-- Relative interior of the effective domain as the first projection of `ri (epigraph φ)`. -/
theorem IsNearlyConvexFn.intrinsicInterior_effDom_eq (φ : E → EReal) (hφ : IsNearlyConvexFn φ) :
    intrinsicInterior ℝ (effDom φ) = Prod.fst '' intrinsicInterior ℝ (epigraph φ) := by
  rw [effDom_eq_fst_image_epigraph φ]
  exact (isNearlyConvexFn_iff.1 hφ).intrinsicInterior_linear_image (ContinuousLinearMap.fst ℝ E ℝ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- `setDom G = Prod.fst '' setGraph G`. -/
theorem setDom_eq_fst_image_setGraph (G : E → Set F) :
    setDom G = Prod.fst '' setGraph G := by
  ext x
  simp only [mem_setDom_iff, mem_image, mem_setGraph_iff, Prod.exists]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨x, y, hy, rfl⟩, fun ⟨a, y, hy, ha⟩ ↦ ⟨y, ha ▸ hy⟩⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- For a nearly convex set-valued mapping `G`, `setDom G` is nearly convex and
`ri (setDom G) = Prod.fst '' ri (setGraph G)`. -/
theorem IsNearlyConvexSetMap.isNearlyConvex_setDom {G : E → Set F} (hG : IsNearlyConvexSetMap G) :
    IsNearlyConvex (setDom G) := by
  rw [setDom_eq_fst_image_setGraph]
  exact (isNearlyConvexSetMap_iff.1 hG).continuousLinear_image (ContinuousLinearMap.fst ℝ E F)

/-- Relative interior of `setDom G` as the first projection of `ri (setGraph G)`. -/
theorem IsNearlyConvexSetMap.intrinsicInterior_setDom_eq {G : E → Set F}
    (hG : IsNearlyConvexSetMap G) :
    intrinsicInterior ℝ (setDom G) = Prod.fst '' intrinsicInterior ℝ (setGraph G) := by
  rw [setDom_eq_fst_image_setGraph]
  exact (isNearlyConvexSetMap_iff.1 hG).intrinsicInterior_linear_image
    (ContinuousLinearMap.fst ℝ E F)

/-- Characterization of the relative interior of the epigraph of a proper nearly convex function
(`ri (epi φ) = {(x, λ) | x ∈ ri (dom φ), φ x < λ}`). -/
theorem IsNearlyConvexFn.mem_intrinsicInterior_epigraph_iff {φ : E → EReal}
    (hbot : ∀ x, φ x ≠ ⊥) (hφ : IsNearlyConvexFn φ) {x : E} {lam : ℝ} :
    (x, lam) ∈ intrinsicInterior ℝ (epigraph φ) ↔
      x ∈ intrinsicInterior ℝ (effDom φ) ∧ φ x < (lam : EReal) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hlt⟩ ↦ ?_⟩
  · rw [hφ.intrinsicInterior_effDom_eq φ]
    exact ⟨(x, lam), h, rfl⟩
  · have hmem : (x, lam) ∈ epigraph φ := intrinsicInterior_subset h
    have hv : ((0 : E), (1 : ℝ)) ∈ (affineSpan ℝ (epigraph φ)).direction := by
      rw [direction_affineSpan]
      have hmem1 : (x, lam + 1) ∈ epigraph φ := by
        simp only [mem_epigraph_iff] at hmem ⊢
        exact hmem.trans (EReal.coe_le_coe_iff.2 (by linarith))
      simpa using vsub_mem_vectorSpan ℝ hmem1 hmem
    obtain ⟨t, htmem, htneg⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior h hv).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    replace htneg : t < 0 := mem_Iio.1 htneg
    simp only [mem_epigraph_iff, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
      Prod.mk_add_mk, add_zero] at htmem
    exact htmem.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  · rw [hφ.intrinsicInterior_effDom_eq φ] at hx
    obtain ⟨⟨x', mu⟩, hmu_ri, rfl⟩ := hx
    have hmu_epi : (x', mu) ∈ epigraph φ := intrinsicInterior_subset hmu_ri
    have hxt : φ x' ≠ ⊤ := ne_top_of_lt hlt
    have hxb : φ x' ≠ ⊥ := hbot x'
    set r := (φ x').toReal
    have hr : (r : EReal) = φ x' := EReal.coe_toReal hxt hxb
    rw [← hr, EReal.coe_lt_coe_iff] at hlt
    have hcont : ContinuousAt (fun t : ℝ ↦ (lam - t * mu) / (1 - t)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hlim : Tendsto (fun t : ℝ ↦ (lam - t * mu) / (1 - t)) (𝓝[>] 0)
        (𝓝 ((lam - 0 * mu) / (1 - 0))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simp only [zero_mul, sub_zero, div_one] at hlim
    obtain ⟨t, ⟨htlt, htpos⟩, ht1⟩ :=
      (((hlim.eventually (lt_mem_nhds hlt)).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).and
        (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))).exists
    replace htpos : 0 < t := mem_Ioi.1 htpos
    replace ht1 : t < 1 := mem_Iio.1 ht1
    let lam₁ := (lam - t * mu) / (1 - t)
    have hlam₁_epi : (x', lam₁) ∈ epigraph φ := by
      simp only [mem_epigraph_iff, ← hr, EReal.coe_le_coe_iff]
      exact htlt.le
    obtain ⟨C, hC, hCD, hDC⟩ := isNearlyConvex_iff.1 (isNearlyConvexFn_iff.1 hφ)
    have hmu_C : (x', mu) ∈ intrinsicInterior ℝ C := by
      rwa [IsNearlyConvex.intrinsicInterior_eq_core hC hCD hDC] at hmu_ri
    have hlam₁_cl : (x', lam₁) ∈ intrinsicClosure ℝ C := by
      rw [intrinsicClosure_eq_closure]
      exact hDC hlam₁_epi
    rw [IsNearlyConvex.intrinsicInterior_eq_core hC hCD hDC]
    refine hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hmu_C hlam₁_cl ⟨t, 1 - t, htpos, sub_pos.2 ht1, add_sub_cancel t 1, ?_⟩
    ext
    · change t • x' + (1 - t) • x' = x'
      rw [← add_smul, add_sub_cancel, one_smul]
    · change t * mu + (1 - t) * lam₁ = lam
      dsimp only [lam₁]
      have hne1 : 1 - t ≠ 0 := sub_ne_zero.2 ht1.ne'
      field_simp [hne1]
      ring

end EpigraphAndDomain

/-! ### Proper point separation and finite intersections of nearly convex sets -/

section SeparationAndIntersection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Proper separation of a point `x₀ ∉ ri Ω` from a nonempty nearly convex set `Ω`: there exist
`w : E` and `z₀ ∈ Ω` with `inner ℝ w x₀ ≤ inner ℝ w x` for all `x ∈ Ω` and
`inner ℝ w x₀ < inner ℝ w z₀`. -/
theorem IsNearlyConvex.exists_proper_sep_point {Ω : Set E} (hΩ : IsNearlyConvex Ω)
    (hne : Ω.Nonempty) {x₀ : E} (hx₀ : x₀ ∉ intrinsicInterior ℝ Ω) :
    ∃ w : E, ∃ z₀ ∈ Ω, (∀ x ∈ Ω, inner ℝ w x₀ ≤ inner ℝ w x) ∧ inner ℝ w x₀ < inner ℝ w z₀ := by
  let K := closure Ω
  have hKconv : Convex ℝ K := hΩ.convex_closure
  have hKcl : IsClosed K := isClosed_closure
  have hx₀K_ri : x₀ ∉ intrinsicInterior ℝ K := by
    rwa [hΩ.intrinsicInterior_closure_eq]
  by_cases hx₀K : x₀ ∈ K
  · -- Case 1: `x₀ ∈ closure Ω \ ri (closure Ω)`.
    obtain ⟨c, hc⟩ := hΩ.intrinsicInterior_nonempty hne
    have hcK : c ∈ intrinsicInterior ℝ K := by
      rwa [hΩ.intrinsicInterior_closure_eq]
    let V := (affineSpan ℝ K).direction
    let S : Set V := {v | c + (v : E) ∈ K}
    have hSconv : Convex ℝ S := TauCeti.convex_setOf_add_mem hKconv
    have h0Sint : (0 : V) ∈ interior S :=
      mem_interior_iff_mem_nhds.2 (TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hcK)
    have hv₀_dir : x₀ - c ∈ V := by
      dsimp only [V]
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ hx₀K (intrinsicInterior_subset hcK)
    let v₀ : V := ⟨x₀ - c, hv₀_dir⟩
    have hv₀_not_int : v₀ ∉ interior S := by
      intro hv₀int
      apply hx₀K_ri
      rw [TauCeti.mem_intrinsicInterior_iff_eventually]
      refine ⟨subset_affineSpan ℝ K hx₀K, ?_⟩
      obtain ⟨r, hrpos, hrball⟩ := Metric.eventually_nhds_iff_ball.1
        (isOpen_interior.mem_nhds hv₀int)
      rw [Metric.eventually_nhds_iff_ball]
      refine ⟨r, hrpos, fun y hyball hyaff ↦ ?_⟩
      have hyv : y - c ∈ V :=
        AffineSubspace.vsub_mem_direction hyaff
          (subset_affineSpan ℝ K (intrinsicInterior_subset hcK))
      have hdist : dist (⟨y - c, hyv⟩ : V) v₀ < r := by
        rw [Metric.mem_ball, dist_eq_norm] at hyball
        rw [Subtype.dist_eq, dist_eq_norm]
        simpa [v₀, sub_sub_sub_cancel_right] using hyball
      have hmemS : (⟨y - c, hyv⟩ : V) ∈ S := interior_subset (hrball _ hdist)
      simpa [S] using hmemS
    obtain ⟨ℓ, hℓne, hℓmax⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hSconv hv₀_not_int ⟨0, h0Sint⟩
    -- Extend `-ℓ` from `V` to `E` via orthogonal projection onto `V` and represent via Riesz.
    let fE : StrongDual ℝ E := (-ℓ).comp V.orthogonalProjectionOnto
    let w : E := (InnerProductSpace.toDual ℝ E).symm fE
    have hw_apply (u : E) : inner ℝ w u = fE u :=
      InnerProductSpace.toDual_symm_apply
    have h0_lt_v₀ : 0 < ℓ v₀ := by
      by_contra hle
      push Not at hle
      have hnonpos : ∀ v ∈ interior S, ℓ v ≤ 0 :=
        fun v hv ↦ (hℓmax v (interior_subset hv)).trans hle
      obtain ⟨r, hrpos, hrball⟩ := Metric.eventually_nhds_iff_ball.1
        (isOpen_interior.mem_nhds h0Sint)
      apply hℓne
      ext v
      simp only [zero_apply]
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
        let t := r / (2 * ‖v‖)
        have htpos : 0 < t := by positivity
        have htmem : t • v ∈ interior S := by
          refine hrball (t • v) ?_
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
          dsimp only [t]
          field_simp [hnorm_pos.ne']
          linarith
        have hpos_dir : ℓ (t • v) ≤ 0 := hnonpos _ htmem
        have hneg_dir : ℓ ((-t) • v) ≤ 0 := by
          refine hrball ((-t) • v) ?_ |> hnonpos _
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_pos htpos]
          dsimp only [t]
          field_simp [hnorm_pos.ne']
          linarith
        rw [map_smul, smul_eq_mul] at hpos_dir hneg_dir
        have h1 : ℓ v ≤ 0 := nonpos_of_mul_nonpos_right hpos_dir htpos
        have h2 : 0 ≤ ℓ v := by
          have : (-t) * ℓ v ≤ 0 := hneg_dir
          nlinarith
        linarith
    refine ⟨w, c, intrinsicInterior_subset hc, fun x hx ↦ ?_, ?_⟩
    · have hxK : x ∈ K := subset_closure hx
      have hxv : x - c ∈ V :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hxK)
          (subset_affineSpan ℝ K (intrinsicInterior_subset hcK))
      have hxvS : (⟨x - c, hxv⟩ : V) ∈ S := by
        simp [S, hxK]
      have hproj_x : V.orthogonalProjectionOnto (x - c) = ⟨x - c, hxv⟩ :=
        V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - c, hxv⟩
      have hproj_x₀ : V.orthogonalProjectionOnto (x₀ - c) = v₀ :=
        V.orthogonalProjectionOnto_mem_subspace_eq_self v₀
      have hdiff : inner ℝ w (x - c) - inner ℝ w (x₀ - c) = ℓ v₀ - ℓ ⟨x - c, hxv⟩ := by
        rw [hw_apply, hw_apply]
        dsimp only [fE]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          neg_apply, neg_apply, hproj_x, hproj_x₀]
        ring
      have hsub : inner ℝ w x - inner ℝ w x₀ = inner ℝ w (x - c) - inner ℝ w (x₀ - c) := by
        rw [inner_sub_right, inner_sub_right]
        ring
      linarith [hℓmax ⟨x - c, hxv⟩ hxvS]
    · have hproj_x₀ : V.orthogonalProjectionOnto (x₀ - c) = v₀ :=
        V.orthogonalProjectionOnto_mem_subspace_eq_self v₀
      have hdiff : inner ℝ w c - inner ℝ w x₀ = -inner ℝ w (x₀ - c) := by
        rw [inner_sub_right]
        ring
      rw [hw_apply (x₀ - c)] at hdiff
      dsimp only [fE] at hdiff
      rw [ContinuousLinearMap.comp_apply, neg_apply, hproj_x₀, neg_neg] at hdiff
      linarith
  · -- Case 2: `x₀ ∉ closure Ω`. Apply strict point-closed Hahn–Banach separation.
    obtain ⟨fE, u, hfx₀u, hufK⟩ := geometric_hahn_banach_point_closed hKconv hKcl hx₀K
    let w : E := (InnerProductSpace.toDual ℝ E).symm fE
    have hw_apply (z : E) : inner ℝ w z = fE z := InnerProductSpace.toDual_symm_apply
    obtain ⟨z₀, hz₀⟩ := hne
    refine ⟨w, z₀, hz₀, fun x hx ↦ ?_, ?_⟩
    · rw [hw_apply, hw_apply]
      exact (hfx₀u.trans (hufK x (subset_closure hx))).le
    · rw [hw_apply, hw_apply]
      exact hfx₀u.trans (hufK z₀ (subset_closure hz₀))

/-- Binary intersection of nearly convex sets whose relative interiors meet is nearly convex,
and `ri (Ω₁ ∩ Ω₂) = ri Ω₁ ∩ ri Ω₂`. -/
theorem IsNearlyConvex.inter {Ω₁ Ω₂ : Set E} (h₁ : IsNearlyConvex Ω₁) (h₂ : IsNearlyConvex Ω₂)
    (hri : (intrinsicInterior ℝ Ω₁ ∩ intrinsicInterior ℝ Ω₂).Nonempty) :
    IsNearlyConvex (Ω₁ ∩ Ω₂) ∧
      intrinsicInterior ℝ (Ω₁ ∩ Ω₂) = intrinsicInterior ℝ Ω₁ ∩ intrinsicInterior ℝ Ω₂ := by
  obtain ⟨C₁, hC₁, hC₁Ω, hΩC₁⟩ := isNearlyConvex_iff.1 h₁
  obtain ⟨C₂, hC₂, hC₂Ω, hΩC₂⟩ := isNearlyConvex_iff.1 h₂
  have hriC : (intrinsicInterior ℝ C₁ ∩ intrinsicInterior ℝ C₂).Nonempty := by
    rwa [← IsNearlyConvex.intrinsicInterior_eq_core hC₁ hC₁Ω hΩC₁,
      ← IsNearlyConvex.intrinsicInterior_eq_core hC₂ hC₂Ω hΩC₂]
  obtain ⟨z, hzC₁, hzC₂⟩ := hriC
  have hcl_inter : closure C₁ ∩ closure C₂ ⊆ closure (C₁ ∩ C₂) := by
    intro x ⟨hx₁, hx₂⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hxz : x = z
    · exact ⟨z, ⟨intrinsicInterior_subset hzC₁, intrinsicInterior_subset hzC₂⟩, by simp [hxz, hε]⟩
    have hdist_pos : 0 < dist x z := dist_pos.2 hxz
    let t := min (1 / 2 : ℝ) (ε / (2 * dist x z))
    have htpos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let y := (1 - t) • x + t • z
    have hyC₁ : y ∈ intrinsicInterior ℝ C₁ := by
      refine hC₁.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hzC₁
        (by rwa [intrinsicClosure_eq_closure])
        ⟨t, 1 - t, htpos, sub_pos.2 ht1, add_sub_cancel t 1, ?_⟩
      dsimp only [y]
      abel
    have hyC₂ : y ∈ intrinsicInterior ℝ C₂ := by
      refine hC₂.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hzC₂
        (by rwa [intrinsicClosure_eq_closure])
        ⟨t, 1 - t, htpos, sub_pos.2 ht1, add_sub_cancel t 1, ?_⟩
      dsimp only [y]
      abel
    refine ⟨y, ⟨intrinsicInterior_subset hyC₁, intrinsicInterior_subset hyC₂⟩, ?_⟩
    have hxy : dist x y = t * dist x z := by
      rw [dist_eq_norm, dist_eq_norm]
      have heq : x - y = t • (x - z) := by
        dsimp only [y]
        match_scalars
        · ring
        · ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    rw [hxy]
    calc t * dist x z ≤ (ε / (2 * dist x z)) * dist x z :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
      _ = ε / 2 := by field_simp [hdist_pos.ne']
      _ < ε := half_lt_self hε
  have hcore_sub : C₁ ∩ C₂ ⊆ Ω₁ ∩ Ω₂ := inter_subset_inter hC₁Ω hC₂Ω
  have hcl_sub : Ω₁ ∩ Ω₂ ⊆ closure (C₁ ∩ C₂) :=
    (inter_subset_inter hΩC₁ hΩC₂).trans hcl_inter
  refine ⟨isNearlyConvex_iff.2 ⟨C₁ ∩ C₂, hC₁.inter hC₂, hcore_sub, hcl_sub⟩, ?_⟩
  rw [IsNearlyConvex.intrinsicInterior_eq_core (hC₁.inter hC₂) hcore_sub hcl_sub,
    TauCeti.intrinsicInterior_inter hC₁ hC₂ ⟨z, hzC₁, hzC₂⟩,
    IsNearlyConvex.intrinsicInterior_eq_core hC₁ hC₁Ω hΩC₁,
    IsNearlyConvex.intrinsicInterior_eq_core hC₂ hC₂Ω hΩC₂]

/-- Finite intersection of `p + 1` nearly convex sets whose relative interiors have a common point
is nearly convex and its relative interior is the intersection of their relative interiors. -/
theorem IsNearlyConvex.iInter_fin : ∀ {p : ℕ} {Ω : Fin (p + 1) → Set E},
    (∀ i, IsNearlyConvex (Ω i)) →
    (⋂ i, intrinsicInterior ℝ (Ω i)).Nonempty →
    IsNearlyConvex (⋂ i, Ω i) ∧
      intrinsicInterior ℝ (⋂ i, Ω i) = ⋂ i, intrinsicInterior ℝ (Ω i)
  | 0, Ω, hΩ, _ => by
    have h0 : (⋂ i : Fin 1, Ω i) = Ω 0 := by
      ext x
      simp [Fin.forall_fin_one]
    have h0' : (⋂ i : Fin 1, intrinsicInterior ℝ (Ω i)) = intrinsicInterior ℝ (Ω 0) := by
      ext x
      simp [Fin.forall_fin_one]
    rw [h0, h0']
    exact ⟨hΩ 0, rfl⟩
  | p + 1, Ω, hΩ, hri => by
    have hsplit : (⋂ i : Fin (p + 2), Ω i) = Ω 0 ∩ ⋂ j : Fin (p + 1), Ω j.succ := by
      ext x
      simp [Fin.forall_fin_succ]
    have hsplit_ri : (⋂ i : Fin (p + 2), intrinsicInterior ℝ (Ω i)) =
        intrinsicInterior ℝ (Ω 0) ∩ ⋂ j : Fin (p + 1), intrinsicInterior ℝ (Ω j.succ) := by
      ext x
      simp [Fin.forall_fin_succ]
    rw [hsplit_ri] at hri
    obtain ⟨hinter_tail, hri_tail⟩ := IsNearlyConvex.iInter_fin (fun j ↦ hΩ j.succ)
      ⟨hri.choose, hri.choose_spec.2⟩
    have hri_pair : (intrinsicInterior ℝ (Ω 0) ∩
        intrinsicInterior ℝ (⋂ j : Fin (p + 1), Ω j.succ)).Nonempty := by
      rw [hri_tail]
      exact hri
    obtain ⟨hnc, hri_eq⟩ := (hΩ 0).inter hinter_tail hri_pair
    rw [hsplit, hsplit_ri]
    refine ⟨hnc, ?_⟩
    rwa [hri_tail] at hri_eq

end SeparationAndIntersection

end Papers.arxiv_2410_04710
