/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Perletti, Ian A. B. Strachan, "Regular
   F -manifolds with eventual identities", arXiv:2407.06368v1, https://arxiv.org/abs/2407.06368,
   DOI: https://doi.org/10.1088/1751-8121/ad8793. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Geometry.Manifold.CommutingFrame
public import Papers.arxiv_2407_06368.MultiBlockCommutingSolver
public import Papers.arxiv_2407_06368.SingleBlockDualCoords

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Multi-Block Dual Flat-Shift Coordinates (Corollary 3.11) and 5D Non-Vacuity

Simultaneous straightening of the commuting multi-block dual Krylov frame `v_{i(α)}` to coordinate
vector fields `∂/∂w^{i(α)}`, regularity and Euler-field structure of the multi-block dual
`F`-manifold `(V, *, E)` (Corollary 3.11, both conditional on commuting `v₂` and unconditional via
local solver construction), and a `5`-dimensional two-block (`![3, 2]`) non-Euler regular
non-vacuity witness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_06368.multiBlock_dual_coordinates_of_commuting_v2`,
  `Papers.arxiv_2407_06368.multiBlock_dual_coordinates_theorem`:
  Corollary 3.11 — local smooth coordinates `{w^{i(α)}}` straightening `v_{i(α)} = ∂/∂w^{i(α)}`
  together with regularity and dual multiplication on `(FM_dual, E_dual)`.
* `Papers.arxiv_2407_06368.multiBlock_dual_nonvacuous`:
  `5`-dimensional two-block (`![3, 2]`) non-Euler regular intended-domain non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 3.2 (lines 1045–1052):
  Corollary 3.11.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_06368

open Bundle FiberBundle Filter Manifold Set TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff Topology


private theorem mbF_inj' {r : ℕ} {k : Fin r → ℕ} {α β : Fin r} {i : Fin (k α)} {j : Fin (k β)}
    (h : (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = (multiBlockFlatIndex (k) ⟨(β), (j)⟩)) : α = β ∧ HEq
        i j :=
  have e := (multiBlockFlatIndex k).injective h
  ⟨congrArg Sigma.fst e, (Sigma.ext_iff.1 e).2⟩

/-! ### 1. Multi-Block Weak-Eventual Identities, Block Projection & Slice Bridge -/

section DualCoordinates

variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}

/-! ### 6. Dual Flat-Shift Coordinates (Corollary 3.11) & Intended-Domain Non-Vacuity -/

private theorem chart_shift_unit_open_mb {k : Fin r → ℕ} {V₀ : Opens ((EuclideanSpace ℝ (Fin (∑ α, k
    α))))}
    {x₀ : V₀} {v₀ : Fin (∑ α, k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
        (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
        α))))) : (V₀) → Type _)⟯)}
    {e₀ : OpenPartialHomeomorph V₀ ((EuclideanSpace ℝ (Fin (∑ α, k α))))}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ∞ V₀) (hx₀ : x₀
        ∈ e₀.source)
    (he₀0 : e₀ x₀ = 0)
    (hmfd₀ : ∀ y ∈ e₀.source, ∀ q : Fin (∑ α, k α),
      mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k
          α))))) e₀ y (v₀ q y) =
        EuclideanSpace.basisFun (Fin (∑ α, k α)) ℝ q) :
    ∃ (V : Opens ((EuclideanSpace ℝ (Fin (∑ α, k α))))) (hVV₀ : V ≤ V₀) (_ : (x₀ : (EuclideanSpace ℝ
        (Fin (∑ α, k α)))) ∈ V)
      (e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (∑ α, k α)))))
      (w : Fin (∑ α, k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯)),
      (∀ x : V, e x ∈ multiBlockRegularLocus k ⊤) ∧
        e ∈ IsManifold.maximalAtlas ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ∞ V ∧ e.source =
            Set.univ ∧
        (∀ x : V, ∀ q : Fin (∑ α, k α), w q x = e x q) ∧
        (∀ x : V, ∀ q : Fin (∑ α, k α),
          mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k
              α))))) e x
            (restrictVectorField hVV₀ (v₀ q) x) =
              EuclideanSpace.basisFun (Fin (∑ α, k α)) ℝ q) ∧
        (∀ q₁ q₂ : Fin (∑ α, k α),
          (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).anchorDeriv
              (restrictVectorField hVV₀ (v₀ q₁)) (w q₂) =
            if q₁ = q₂ then 1 else 0) := by
  let n := ∑ α, k α
  let c₁ : (EuclideanSpace ℝ (Fin (n))) := WithLp.toLp 2 fun q ↦
    let ⟨α, i⟩ := (multiBlockFlatIndex k).symm q; if i.1 = 0 then (α.1 : ℝ) + 1 else 1
  have hc₁ (α : Fin r) (i : Fin (k α)) :
      c₁ (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = if i.1 = 0 then (α.1 : ℝ) + 1 else 1 := by
    change (match (multiBlockFlatIndex k).symm (multiBlockFlatIndex (k) ⟨(α), (i)⟩) with
      | ⟨γ, j⟩ => if j.1 = 0 then (γ.1 : ℝ) + 1 else 1) = _
    rw [(multiBlockFlatIndex k).symm_apply_apply]
  have hc₁_mem : c₁ ∈ multiBlockRegularLocus k ⊤ :=
    (mem_multiBlockRegularLocus_iff k ⊤ ⟨c₁, trivial⟩).2 <| (multiBlock_isRegularAt_iff k ⊤ _).2
      ⟨fun α h2 ↦ by change c₁ (multiBlockFlatIndex (k) ⟨(α), (⟨1, h2⟩)⟩) ≠ 0; rw [hc₁]; norm_num,
       fun {α β} hα hβ hne h ↦ hne <| Fin.ext <| Nat.cast_injective (R := ℝ) <| by
         change c₁ (multiBlockFlatIndex (k) ⟨(α), (⟨0, hα⟩)⟩) = c₁ (multiBlockFlatIndex (k) ⟨(β),
             (⟨0, hβ⟩)⟩) at h
         rw [hc₁, hc₁] at h; simp only [↓reduceIte] at h; linarith⟩
  let e₁ := e₀.transHomeomorph (Homeomorph.addRight c₁)
  have he₁_cd : ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin
      (n))))) ∞ e₁ e₁.source :=
    ((contMDiff_id (n := ∞)).add (contMDiff_const (n := ∞))).comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas (n := ∞) he₀)
  have he₁_symm_cd : ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin
      (n))))) ∞ e₁.symm e₁.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) he₀).comp
      ((contMDiff_id (n := ∞)).add (contMDiff_const (n := ∞))).contMDiffOn fun _ hz ↦ hz
  let S₀ : Set V₀ := e₁.source ∩ e₁ ⁻¹' (multiBlockRegularLocus k ⊤ : Set ((EuclideanSpace ℝ (Fin
      (n)))))
  have hS₀_open : IsOpen S₀ :=
    e₁.continuousOn.isOpen_inter_preimage e₁.open_source (multiBlockRegularLocus k ⊤).isOpen
  have hx₀_S₀ : x₀ ∈ S₀ := ⟨hx₀, by
    change e₀ x₀ + c₁ ∈ (multiBlockRegularLocus k ⊤ : Set ((EuclideanSpace ℝ (Fin (n))))); rwa
        [he₀0, zero_add]⟩
  let V : Opens ((EuclideanSpace ℝ (Fin (n)))) :=
    ⟨(Subtype.val : V₀ → (EuclideanSpace ℝ (Fin (n)))) '' S₀, V₀.isOpen.isOpenMap_subtype_val S₀
        hS₀_open⟩
  have hVV₀ : V ≤ V₀ := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
  have hx₀V : (x₀ : (EuclideanSpace ℝ (Fin (n)))) ∈ V := ⟨x₀, hx₀_S₀, rfl⟩
  let ι := Opens.inclusion hVV₀
  have hι_S₀ (x : V) : ι x ∈ S₀ := by
    obtain ⟨y, hyS, hy_eq⟩ := x.2; rwa [show ι x = y from Subtype.ext hy_eq.symm]
  let T : Set ((EuclideanSpace ℝ (Fin (n)))) := e₁.target ∩ e₁.symm ⁻¹' S₀
  have hT_open : IsOpen T := e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target hS₀_open
  let e_inv : (EuclideanSpace ℝ (Fin (n))) → V := fun z ↦
    by classical exact if hz : z ∈ T then ⟨(e₁.symm z : (EuclideanSpace ℝ (Fin (n)))), ⟨e₁.symm z,
        hz.2, rfl⟩⟩
      else ⟨(x₀ : (EuclideanSpace ℝ (Fin (n)))), hx₀V⟩
  have he_cd : ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n)))))
      ∞ (fun x : V ↦ e₁ (ι x)) Set.univ :=
    he₁_cd.comp (contMDiff_inclusion (n := ∞) hVV₀).contMDiffOn fun x _ ↦ (hι_S₀ x).1
  have he_inv_cd : ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin
      (n))))) ∞ e_inv T :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff V e_inv T).1 <| fun z₀ hz₀ ↦ by
      have hev : Subtype.val ∘ e_inv =ᶠ[𝓝 z₀] (Subtype.val : V₀ → (EuclideanSpace ℝ (Fin (n)))) ∘
          e₁.symm := by
        filter_upwards [hT_open.mem_nhds hz₀] with z hz; dsimp [e_inv]; rw [dite_eq_left hz]
      exact (hev.contMDiffAt_iff.2 (contMDiff_subtype_val.contMDiffAt.comp z₀
        (he₁_symm_cd.contMDiffAt (e₁.open_target.mem_nhds hz₀.1)))).contMDiffWithinAt
  have hm_T (x : V) : e₁ (ι x) ∈ T := ⟨e₁.map_source (hι_S₀ x).1,
    show e₁.symm (e₁ (ι x)) ∈ S₀ by rw [e₁.left_inv (hι_S₀ x).1]; exact hι_S₀ x⟩
  let e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (n)))) :=
    { toFun := fun x ↦ e₁ (ι x), invFun := e_inv, source := Set.univ, target := T,
      map_source' := fun x _ ↦ hm_T x, map_target' := fun _ _ ↦ Set.mem_univ _,
      left_inv' := fun x _ ↦ by
        dsimp [e_inv]; rw [dite_eq_left (hm_T x)]
        exact Subtype.ext (congrArg (Subtype.val : V₀ → (EuclideanSpace ℝ (Fin (n)))) (e₁.left_inv
            (hι_S₀ x).1)),
      right_inv' := fun z hz ↦ by
        dsimp [e_inv]; rw [dite_eq_left hz]
        rw [show ι ⟨(e₁.symm z : (EuclideanSpace ℝ (Fin (n)))), ⟨e₁.symm z, hz.2, rfl⟩⟩ = e₁.symm z
            from
          Subtype.ext rfl]
        exact e₁.right_inv hz.1,
      open_source := isOpen_univ, open_target := hT_open,
      continuousOn_toFun := he_cd.continuousOn, continuousOn_invFun := he_inv_cd.continuousOn }
  have he_smooth : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin
      (n))))) ∞ e := contMDiffOn_univ.1 he_cd
  let w (q : Fin n) : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯) :=
    ⟨fun x ↦ e x q, (EuclideanSpace.proj (𝕜 := ℝ) q).contMDiff.comp he_smooth⟩
  have hmfd (x : V) (q : Fin n) : mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace
      ℝ (Fin (n))))) e x
      (restrictVectorField hVV₀ (v₀ q) x) = EuclideanSpace.basisFun (Fin n) ℝ q := by
    have he₀_md : MDifferentiableAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace ℝ
        (Fin (n))))) e₀ (ι x) :=
      ((contMDiffOn_of_mem_maximalAtlas (n := ∞) he₀).contMDiffAt
        (e₀.open_source.mem_nhds (hι_S₀ x).1)).mdifferentiableAt (by simp)
    have hadd_md : MDifferentiableAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace ℝ
        (Fin (n))))) (fun z ↦ z + c₁) (e₀ (ι x)) :=
      ((contMDiff_id (n := ∞)).add (contMDiff_const (n := ∞))).contMDiffAt.mdifferentiableAt
        (by simp)
    have hι_md : MDifferentiableAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin
        (n))))) ι x :=
      (contMDiff_inclusion (n := ∞) hVV₀).mdifferentiableAt (by simp)
    have hv_pt : (restrictVectorField hVV₀ (v₀ q) x : TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin
        (n))))) (ι x)) =
        v₀ q (ι x) := restrictVectorField_apply hVV₀ (v₀ q) x
    rw [show (e : V → (EuclideanSpace ℝ (Fin (n)))) = (fun z ↦ z + c₁) ∘ e₀ ∘ ι from rfl,
      mfderiv_comp_apply x hadd_md (he₀_md.comp x hι_md),
      mfderiv_comp_apply x he₀_md hι_md, TauCeti.Manifold.mfderiv_inclusion_apply,
      hv_pt, hmfd₀ (ι x) (hι_S₀ x).1 q]
    have hfd : fderiv ℝ (fun z : (EuclideanSpace ℝ (Fin (n))) ↦ z + c₁) (e₀ (ι x)) =
        ContinuousLinearMap.id ℝ ((EuclideanSpace ℝ (Fin (n)))) := ((hasFDerivAt_id (e₀ (ι
            x))).add_const c₁).fderiv
    change (mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) (fun z
        : (EuclideanSpace ℝ (Fin (n))) ↦ z + c₁) (e₀ (ι x))
      (EuclideanSpace.basisFun (Fin n) ℝ q) : (EuclideanSpace ℝ (Fin (n)))) = _
    rw [mfderiv_eq_fderiv, hfd]; rfl
  refine ⟨V, hVV₀, hx₀V, e, w, fun x ↦ (hι_S₀ x).2,
    e.mem_maximalAtlas_of_contMDiffOn he_cd he_inv_cd, rfl, fun _ _ ↦ rfl, hmfd, fun q₁ q₂ ↦ ?_⟩
  ext x; have hproj_md := ((EuclideanSpace.proj (𝕜 := ℝ) q₂).contMDiff (n := ∞)).mdifferentiableAt
    (x := e x) (by simp)
  rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
    show (w q₂ : V → ℝ) = EuclideanSpace.proj (𝕜 := ℝ) q₂ ∘ e from rfl,
    mvfderiv_comp_apply x hproj_md (he_smooth.mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv, (EuclideanSpace.proj (𝕜 := ℝ) q₂).fderiv, hmfd]
  change (EuclideanSpace.basisFun (Fin n) ℝ q₁) q₂ = _
  rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  split_ifs <;> first | rfl | exact absurd ‹_› (Ne.symm ‹_›)

private theorem restrictVectorField_multiBlock_powSection
    {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))} (hVU : V ≤ U) (X : (Cₛ^∞⟮(𝓘(ℝ,
        EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) (m : ℕ) :
    restrictVectorField hVU ((multiBlockFManifold k U).toCommAssocAlgebroid.powSection
        (multiBlockUnit k U) X m) =
      (multiBlockFManifold k V).toCommAssocAlgebroid.powSection (multiBlockUnit k V)
        (restrictVectorField hVU X) m := by
  induction m with
  | zero => rw [CommAssocAlgebroid.powSection_zero, CommAssocAlgebroid.powSection_zero,
      restrictVectorField_multiBlockUnit]
  | succ m ih => rw [CommAssocAlgebroid.powSection_succ, CommAssocAlgebroid.powSection_succ,
      restrictVectorField_multiBlock_mul hVU, ih]

private theorem restrictVectorField_multiBlockPart
    {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))} (hVU : V ≤ U) (α : Fin r) (X :
        (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) :
    multiBlockPart α (restrictVectorField hVU X) =
      restrictVectorField hVU (multiBlockPart α X) := by
  rw [coordSection_ext_iff]; intro q; obtain ⟨⟨β, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective q
  by_cases hβα : β = α
  · subst hβα; simp [compFun_restrictVectorField]
  · simp [compFun_multiBlockPart_of_ne hβα, compFun_restrictVectorField]

private theorem restrictVectorField_multiBlockInv
    {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))} (hVU : V ≤ U) {E : (Cₛ^∞⟮(𝓘(ℝ,
        EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)}
    (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E) (multiBlockFlatIndex (k) ⟨(α),
        (⟨0, h0⟩)⟩) x ≠ 0)) (hEV : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun
        (restrictVectorField hVU E) (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0)) :
    restrictVectorField hVU (multiBlockInv hE) = multiBlockInv hEV := by
  let FMV := multiBlockFManifold k V
  have hmul : FMV.mul (restrictVectorField hVU E) (restrictVectorField hVU (multiBlockInv hE)) =
      multiBlockUnit k V := by
    rw [← restrictVectorField_multiBlock_mul hVU, mul_multiBlockInv hE,
      restrictVectorField_multiBlockUnit]
  exact ((multiBlockUnit_isIdentitySection k V).mul_left _).symm.trans <|
    (congrArg (FMV.mul · (restrictVectorField hVU (multiBlockInv hE)))
      (multiBlockInv_mul hEV).symm).trans <|
      (FMV.mul_assoc _ _ _).trans <|
        (congrArg (FMV.mul (multiBlockInv hEV)) hmul).trans
          ((multiBlockUnit_isIdentitySection k V).mul_right _)

private theorem restrictVectorField_multiBlockDualFrame
    {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))} (hVU : V ≤ U) {E v₂ : (Cₛ^∞⟮(𝓘(ℝ,
        EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)}
    (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E) (multiBlockFlatIndex (k) ⟨(α),
        (⟨0, h0⟩)⟩) x ≠ 0)) (hEV : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun
        (restrictVectorField hVU E) (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (α : Fin r) (i : Fin (k α)) :
    multiBlockDualFrame hEV (restrictVectorField hVU v₂) α i =
      restrictVectorField hVU (multiBlockDualFrame hE v₂ α i) := by
  have hinv := restrictVectorField_multiBlockInv hVU hE hEV
  have hp1 := restrictVectorField_multiBlockPart hVU α E
  have hp2 := restrictVectorField_multiBlockPart hVU α v₂
  have h1 : (multiBlockFManifold k V).mul (multiBlockInv hEV)
      (multiBlockPart α (restrictVectorField hVU v₂)) =
      restrictVectorField hVU ((multiBlockFManifold k U).mul (multiBlockInv hE)
        (multiBlockPart α v₂)) :=
    (congrArg₂ (fun A B ↦ (multiBlockFManifold k V).mul A B) hinv.symm hp2).trans
      (restrictVectorField_multiBlock_mul hVU (multiBlockInv hE) (multiBlockPart α v₂)).symm
  have h2 : (multiBlockFManifold k V).toCommAssocAlgebroid.powSection (multiBlockUnit k V)
      ((multiBlockFManifold k V).mul (multiBlockInv hEV)
        (multiBlockPart α (restrictVectorField hVU v₂))) i.1 =
      restrictVectorField hVU ((multiBlockFManifold k U).toCommAssocAlgebroid.powSection
        (multiBlockUnit k U) ((multiBlockFManifold k U).mul (multiBlockInv hE)
          (multiBlockPart α v₂)) i.1) :=
    (congrArg (fun X ↦ (multiBlockFManifold k V).toCommAssocAlgebroid.powSection
      (multiBlockUnit k V) X i.1) h1).trans
        (restrictVectorField_multiBlock_powSection hVU _ i.1).symm
  rw [multiBlockDualFrame_def, multiBlockDualFrame_def]
  exact (congrArg₂ (fun A B ↦ (multiBlockFManifold k V).mul A B) hp1 h2).trans
    (restrictVectorField_multiBlock_mul hVU (multiBlockPart α E)
      ((multiBlockFManifold k U).toCommAssocAlgebroid.powSection (multiBlockUnit k U)
        ((multiBlockFManifold k U).mul (multiBlockInv hE) (multiBlockPart α v₂)) i.1)).symm

/-- Given weak-eventual `E` (invertible) and commuting weak-eventual `v₂` (`v₂^{α,0} = 0`,
`v₂^{α,1}(p) ≠ 0` for `1 < k α`), constructs an open neighborhood `V ≤ U` of `p`, a smooth chart
`e ∈ IsManifold.maximalAtlas` (`e.source = Set.univ`), and smooth coordinates `w α i`
straightening `v_{i(α)} = ∂/∂w^{i(α)}` on `V` while mapping `V` into
`multiBlockRegularLocus k ⊤`. -/
theorem multiBlock_dual_coordinates_of_commuting_v2 {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)}
    (p : U) (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E) (multiBlockFlatIndex (k)
        ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0)) (hEw : IsMultiBlockWeakEventualIdentity E)
    (hv₂w : IsMultiBlockWeakEventualIdentity v₂) (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun
        (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) = 0))
    (hv₂1 : ∀ (α : Fin r) (h2 : 1 < k α), compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨1, h2⟩)⟩) p ≠
        0)
    (hcomm : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket E v₂ =
        0) :
    ∃ (V : Opens ((EuclideanSpace ℝ (Fin (∑ α, k α))))) (hVU : V ≤ U) (_ : (p : (EuclideanSpace ℝ
        (Fin (∑ α, k α)))) ∈ V)
      (hEV : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun (restrictVectorField hVU E)
          (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
      (e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (∑ α, k α)))))
      (w : ∀ α : Fin r, Fin (k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯)),
      let v := multiBlockDualFrame hEV (restrictVectorField hVU v₂)
      (∀ x : V, e x ∈ multiBlockRegularLocus k ⊤) ∧
        e ∈ IsManifold.maximalAtlas ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ∞ V ∧ e.source =
            Set.univ ∧
        (∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α), w α i x = e x (multiBlockFlatIndex (k) ⟨(α), (i)⟩))
            ∧
        (∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α),
          mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k
              γ))))) e x (v α i x) =
            EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) ∧
        ∀ (α α' : Fin r) (i : Fin (k α)) (i' : Fin (k α')),
          (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).anchorDeriv (v α
              i) (w α' i') =
            if (⟨α, i⟩ : (β : Fin r) × Fin (k β)) = ⟨α', i'⟩ then 1 else 0 := by
  let v₀ : Fin (∑ α, k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ
      (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type
      _)⟯) := fun q ↦
    let ⟨α, j⟩ := (multiBlockFlatIndex k).symm q; multiBlockDualFrame hE v₂ α j
  have hv₀_lin : LinearIndependent ℝ (fun q : Fin (∑ α, k α) ↦ v₀ q p) :=
    (multiBlockDualFrame_linearIndependent_iff hE hv₂0 p).2 hv₂1
  have hv₀_comm : ∀ q₁ q₂ : Fin (∑ α, k α), ∀ᶠ y in 𝓝 p,
      VectorField.mlieBracket ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) (v₀ q₁) (v₀ q₂) y = 0 :=
          fun q₁ q₂ ↦
    Eventually.of_forall <| congrFun <| by
      dsimp only [v₀]; rcases (multiBlockFlatIndex k).symm q₁ with ⟨α, i⟩
      rcases (multiBlockFlatIndex k).symm q₂ with ⟨β, j⟩
      exact (multiBlockDualFrame_commute hE hEw hv₂w hcomm α i β j).2
  obtain ⟨e₀, he₀, hp₀, he₀0, hmfd₀, -⟩ :=
    Manifold.exists_smooth_chart_mfderiv_eq_basis_of_mlieBracket_eq_zero
      (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) (EuclideanSpace.basisFun (Fin (∑ α, k α))
          ℝ).toBasis
      hv₀_lin hv₀_comm
  obtain ⟨V, hVU, hpV, e, w_flat, he_reg, he_mem, he_src, hw_eq, hmfd_rest, had_rest⟩ :=
    chart_shift_unit_open_mb he₀ hp₀ he₀0 hmfd₀
  have hEV : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun (restrictVectorField hVU E)
      (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0) := fun α h0 x ↦ by
    rw [compFun_restrictVectorField, restrictSmoothFun_apply]; exact hE α h0 _
  have hv_rest (α : Fin r) (i : Fin (k α)) :
      multiBlockDualFrame hEV (restrictVectorField hVU v₂) α i =
        restrictVectorField hVU (v₀ (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) := by
    rw [show v₀ (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = multiBlockDualFrame hE v₂ α i from by
      dsimp [v₀]; rw [(multiBlockFlatIndex k).symm_apply_apply]]
    exact restrictVectorField_multiBlockDualFrame hVU hE hEV α i
  refine ⟨V, hVU, hpV, hEV, e, fun α i ↦ w_flat (multiBlockFlatIndex (k) ⟨(α), (i)⟩), he_reg,
      he_mem, he_src,
    fun x α i ↦ hw_eq x (multiBlockFlatIndex (k) ⟨(α), (i)⟩), fun x α i ↦ hv_rest α i ▸ hmfd_rest x
        (multiBlockFlatIndex (k) ⟨(α), (i)⟩),
    fun α α' i i' ↦ ?_⟩
  rw [hv_rest α i, had_rest (multiBlockFlatIndex (k) ⟨(α), (i)⟩) (multiBlockFlatIndex (k) ⟨(α'),
      (i')⟩)]
  split_ifs with heq heq' heq'
  · rfl
  · exact absurd ((multiBlockFlatIndex k).injective heq) heq'
  · exact absurd (congrArg (multiBlockFlatIndex k) heq') heq
  · rfl


private theorem mb_frame_expand {k : Fin r → ℕ} {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k
    α))))}
    (v : ∀ α : Fin r, Fin (k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace
        ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) →
        Type _)⟯)) {e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (∑ α, k α))))}
    (he_smooth : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin
        (∑ α, k α))))) ∞ e)
    (he_inv_md : ∀ x : V, MDifferentiableAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α)))))
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) e.symm (e x))
    (he_left : ∀ x : V, e.symm (e x) = x) (w : ∀ α : Fin r, Fin (k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ
        (Fin (∑ α, (k) α)))), (V); ℝ⟯))
    (hw_eq : ∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α), w α i x = e x (multiBlockFlatIndex (k) ⟨(α),
        (i)⟩))
    (hmfd : ∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α),
      mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k
          γ))))) e x (v α i x) =
        EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (Z :
            (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
            α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯)) :
    Z = ∑ q : Fin (∑ α, k α),
      (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).anchorDeriv Z
        (let ⟨α, i⟩ := (multiBlockFlatIndex k).symm q; w α i) •
        (let ⟨α, i⟩ := (multiBlockFlatIndex k).symm q; v α i) := by
  let n := ∑ α, k α
  let v_flat : Fin n →
      (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
        (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯) :=
    fun q ↦ let ⟨α, i⟩ := (multiBlockFlatIndex k).symm q; v α i
  let w_flat : Fin n → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯) :=
    fun q ↦ let ⟨α, i⟩ := (multiBlockFlatIndex k).symm q; w α i
  refine ContMDiffSection.ext fun x ↦ ?_
  have hinj : Function.Injective (mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace
      ℝ (Fin (n))))) e x) := fun a b hab ↦ by
    have hcomp := mfderiv_comp x (he_inv_md x) (he_smooth.mdifferentiableAt (by simp))
    rw [show e.symm ∘ e = id from funext he_left, mfderiv_id] at hcomp
    exact (DFunLike.congr_fun hcomp a).trans
      ((congrArg (mfderiv _ _ e.symm (e x)) hab).trans (DFunLike.congr_fun hcomp b).symm)
  apply hinj
  let evalAt : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
      α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯) →ₗ[ℝ]
      TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) x :=
    ⟨⟨fun W ↦ W x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  rw [show (∑ q : Fin n, (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
      (V)).anchorDeriv Z (w_flat q) • v_flat q) x =
      ∑ q : Fin n, (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
          (V)).anchorDeriv Z (w_flat q) x • v_flat q x from
    (map_sum evalAt _ Finset.univ).trans (Finset.sum_congr rfl fun _ _ ↦
      ContMDiffSection.smul_apply _ _ _), map_sum]
  let u : (EuclideanSpace ℝ (Fin (n))) := mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ,
      EuclideanSpace ℝ (Fin (n))))) e x (Z x); change u = _
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hmfd_q : mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) e
      x (v_flat q x) =
      EuclideanSpace.basisFun (Fin n) ℝ q := by
    dsimp [v_flat]; rcases hq : (multiBlockFlatIndex k).symm q with ⟨α, i⟩
    rw [hmfd x α i, show (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = q from ((multiBlockFlatIndex
        k).symm_apply_eq.1 hq).symm]
  have hw_fn : (w_flat q : V → ℝ) = EuclideanSpace.proj (𝕜 := ℝ) q ∘ e := funext fun y ↦ by
    dsimp [w_flat]; rcases hq : (multiBlockFlatIndex k).symm q with ⟨α, i⟩
    rw [hw_eq y α i, show (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = q from ((multiBlockFlatIndex
        k).symm_apply_eq.1 hq).symm]
  rw [map_smul, hmfd_q, EuclideanSpace.basisFun_repr]; congr 1
  rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply, hw_fn,
    mvfderiv_comp_apply x (((EuclideanSpace.proj (𝕜 := ℝ) q).contMDiff (n := ∞)).mdifferentiableAt
      (by simp)) (he_smooth.mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv, (EuclideanSpace.proj (𝕜 := ℝ) q).fderiv]; rfl

private theorem mbFlat_bracket_euler_v {E_sp H M : Type*} [NormedAddCommGroup E_sp]
    [NormedSpace ℝ E_sp] [FiniteDimensional ℝ E_sp] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E_sp H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} (v : Fin n → Cₛ^∞⟮I; E_sp, (TangentSpace I : M → Type _)⟯) (w : Fin n → C^∞⟮I, M; ℝ⟯)
    (hcomm : ∀ q₁ q₂, (LieAlgebroid.tangent I M).bracket (v q₁) (v q₂) = 0)
    (had : ∀ q₁ q₂, (LieAlgebroid.tangent I M).anchorDeriv (v q₁) (w q₂) =
      if q₁ = q₂ then 1 else 0) (q : Fin n) :
    (LieAlgebroid.tangent I M).bracket (∑ q', w q' • v q') (v q) = -v q := by
  rw [(LieAlgebroid.tangent I M).bracket_swap]; refine congrArg Neg.neg ?_; rw [map_sum]
  have ht (q' : Fin n) : (LieAlgebroid.tangent I M).bracket (v q) (w q' • v q') =
      (if q = q' then (1 : C^∞⟮I, M; ℝ⟯) else 0) • v q' := by
    rw [(LieAlgebroid.tangent I M).bracket_smul_right, hcomm, smul_zero, zero_add, had]
  exact (Finset.sum_eq_single q (fun q' _ hne ↦ by rw [ht, ite_eq_right hne.symm, zero_smul])
    (fun hq ↦ absurd (Finset.mem_univ q) hq)).trans (by rw [ht, ite_eq_left rfl, one_smul])

private theorem abstract_flat_frame_isEulerField {E_sp H M : Type*} [NormedAddCommGroup E_sp]
    [NormedSpace ℝ E_sp] [FiniteDimensional ℝ E_sp] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E_sp H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (FM : FManifold I M) {n : ℕ}
    (v : Fin n → Cₛ^∞⟮I; E_sp, (TangentSpace I : M → Type _)⟯) (w : Fin n → C^∞⟮I, M; ℝ⟯)
    (hcomm : ∀ q₁ q₂, (LieAlgebroid.tangent I M).bracket (v q₁) (v q₂) = 0)
    (had : ∀ q₁ q₂, (LieAlgebroid.tangent I M).anchorDeriv (v q₁) (w q₂) =
      if q₁ = q₂ then 1 else 0)
    (hmul_br : ∀ q₁ q₂, (LieAlgebroid.tangent I M).bracket (∑ q, w q • v q) (FM.mul (v q₁) (v q₂)) =
      -FM.mul (v q₁) (v q₂))
    (hspan : ∀ Z : Cₛ^∞⟮I; E_sp, (TangentSpace I : M → Type _)⟯,
      Z = ∑ q : Fin n, (LieAlgebroid.tangent I M).anchorDeriv Z (w q) • v q) :
    FM.IsEulerField (∑ q : Fin n, w q • v q) := by
  let A := FM.tangentFAlgebroid
  have hbr_t (X Y) : A.bracket X Y = (LieAlgebroid.tangent I M).bracket X Y :=
    congrArg (fun L' ↦ L'.bracket X Y) FM.tangentFAlgebroid_toLieAlgebroid
  have hmul_t (X Y) : A.mul X Y = FM.mul X Y :=
    congrArg (fun C ↦ C.mul X Y) FM.tangentFAlgebroid_toCommAssocAlgebroid
  have hanch_t (X f) : A.anchorDeriv X f = (LieAlgebroid.tangent I M).anchorDeriv X f :=
    congrArg (fun L' ↦ L'.anchorDeriv X f) FM.tangentFAlgebroid_toLieAlgebroid
  let E_dual := ∑ q : Fin n, w q • v q
  have hbr_v (q : Fin n) : A.bracket E_dual (v q) = -v q :=
    (hbr_t E_dual (v q)).trans (mbFlat_bracket_euler_v v w hcomm had q)
  have hP_vv (q₁ q₂ : Fin n) :
      A.hertlingManinTensor E_dual (v q₁) (v q₂) = A.mul (v q₁) (v q₂) := by
    rw [A.hertlingManinTensor_def, hbr_t, hmul_t, hmul_br, hbr_v q₁, hbr_v q₂, map_neg,
      LinearMap.neg_apply, map_neg]; simp only [hmul_t]; abel
  have hadd (B₁ B₂ C) : A.hertlingManinTensor E_dual (B₁ + B₂) C =
      A.hertlingManinTensor E_dual B₁ C + A.hertlingManinTensor E_dual B₂ C := by
    simp only [FAlgebroid.hertlingManinTensor_def, map_add, LinearMap.add_apply]; abel
  have hsmul (f : C^∞⟮I, M; ℝ⟯) (B C) :
      A.hertlingManinTensor E_dual (f • B) C = f • A.hertlingManinTensor E_dual B C := by
    rw [FAlgebroid.hertlingManinTensor_def, FAlgebroid.hertlingManinTensor_def, A.mul_smul_left,
      A.bracket_smul_right, A.bracket_smul_right, map_add, LinearMap.add_apply]
    simp only [A.mul_smul_left, smul_sub]; abel
  rw [isEulerField_iff, FAlgebroid.isEulerSection_iff]; intro X Y; classical
  have hy (q₁ : Fin n) (t : Finset (Fin n)) :
      A.hertlingManinTensor E_dual (v q₁) (∑ q₂ ∈ t, A.anchorDeriv Y (w q₂) • v q₂) =
        A.mul (v q₁) (∑ q₂ ∈ t, A.anchorDeriv Y (w q₂) • v q₂) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert q₂ t hq iht =>
      rw [Finset.sum_insert hq, A.hertlingManinTensor_comm, hadd, hsmul,
        A.hertlingManinTensor_comm E_dual (v q₂), A.hertlingManinTensor_comm E_dual _ (v q₁),
        hP_vv, iht, map_add, A.mul_smul_right]
  have hx (u : Finset (Fin n)) :
      A.hertlingManinTensor E_dual (∑ q₁ ∈ u, A.anchorDeriv X (w q₁) • v q₁) Y =
        A.mul (∑ q₁ ∈ u, A.anchorDeriv X (w q₁) • v q₁) Y := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert q₁ u hq ihu =>
      have h1 : A.hertlingManinTensor E_dual (v q₁) Y = A.mul (v q₁) Y := by
        have hY : Y = ∑ q₂ : Fin n, A.anchorDeriv Y (w q₂) • v q₂ := by
          simpa only [hanch_t] using hspan Y
        conv_lhs => rw [hY]
        rw [hy q₁ Finset.univ, ← hY]
      rw [Finset.sum_insert hq, hadd, hsmul, h1, ihu, map_add, LinearMap.add_apply,
        A.mul_smul_left]
  have hX : X = ∑ q₁ : Fin n, A.anchorDeriv X (w q₁) • v q₁ := by
    simpa only [hanch_t] using hspan X
  simpa only [← hX] using hx Finset.univ

private theorem mb_flat_comm {k : Fin r → ℕ} {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k
    α))))}
    (v : ∀ α : Fin r, Fin (k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace
        ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) →
        Type _)⟯)) (v_flat : Fin (∑ α, k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
        (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
        α))))) : (V) → Type _)⟯))
    (hv_mbF : ∀ α i, v_flat (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = v α i)
    (hcomm_v : ∀ α i β j, (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
        (V)).bracket (v α i) (v β j) = 0)
    (q₁ q₂ : Fin (∑ α, k α)) :
    (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket (v_flat q₁)
        (v_flat q₂) = 0 := by
  obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective q₁
  obtain ⟨⟨β, j⟩, rfl⟩ := (multiBlockFlatIndex k).surjective q₂
  rw [hv_mbF, hv_mbF]; exact hcomm_v α i β j

private theorem mb_flat_anchorDeriv {k : Fin r → ℕ} {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r,
    k α))))}
    (v : ∀ α : Fin r, Fin (k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace
        ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) →
        Type _)⟯)) (w : ∀ α : Fin r, Fin (k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))),
        (V); ℝ⟯))
    (v_flat : Fin (∑ α, k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ
        (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) →
        Type _)⟯)) (w_flat : Fin (∑ α, k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V);
        ℝ⟯))
    (hv_mbF : ∀ α i, v_flat (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = v α i)
    (hw_mbF : ∀ α i, w_flat (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = w α i)
    (had_v : ∀ (α α' : Fin r) (i : Fin (k α)) (i' : Fin (k α')),
      (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).anchorDeriv (v α i)
          (w α' i') =
        if (⟨α, i⟩ : (β : Fin r) × Fin (k β)) = ⟨α', i'⟩ then 1 else 0)
    (q₁ q₂ : Fin (∑ α, k α)) :
    (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).anchorDeriv (v_flat q₁)
        (w_flat q₂) = if q₁ = q₂ then 1 else 0 := by
  obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective q₁
  obtain ⟨⟨α', i'⟩, rfl⟩ := (multiBlockFlatIndex k).surjective q₂
  rw [hv_mbF, hw_mbF, had_v α α' i i']
  split_ifs with h1 h2 h2 <;> first | rfl |
    exact absurd (congrArg (multiBlockFlatIndex k) h1) h2 |
    exact absurd ((multiBlockFlatIndex k).injective h2) h1

private theorem mb_flat_mul_br {k : Fin r → ℕ} {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k
    α))))}
    (FM_dual : FManifold ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) V)
    (v : ∀ α : Fin r, Fin (k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace
        ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) →
        Type _)⟯))
    (v_flat : Fin (∑ α, k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ
        (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) →
        Type _)⟯)) (w_flat : Fin (∑ α, k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V);
        ℝ⟯))
    (hv_mbF : ∀ α i, v_flat (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = v α i)
    (hmul_v : ∀ (α : Fin r) (i : Fin (k α)) (β : Fin r) (j : Fin (k β)),
      FM_dual.mul (v α i) (v β j) =
        if _ : α = β then if hij : i.1 + j.1 < k α then v α ⟨i.1 + j.1, hij⟩ else 0 else 0)
    (hcomm_flat : ∀ q₁ q₂, (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
        (V)).bracket (v_flat q₁) (v_flat q₂) = 0)
    (had_flat : ∀ q₁ q₂, (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
        (V)).anchorDeriv (v_flat q₁) (w_flat q₂) =
      if q₁ = q₂ then 1 else 0)
    (q₁ q₂ : Fin (∑ α, k α)) :
    (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket (∑ q, w_flat q
        • v_flat q) (FM_dual.mul (v_flat q₁) (v_flat q₂)) =
      -FM_dual.mul (v_flat q₁) (v_flat q₂) := by
  obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective q₁
  obtain ⟨⟨β, j⟩, rfl⟩ := (multiBlockFlatIndex k).surjective q₂
  have h_eq : FM_dual.mul (v_flat (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (v_flat (multiBlockFlatIndex
      (k) ⟨(β), (j)⟩)) =
      if _ : α = β then if hij : i.1 + j.1 < k α then v α ⟨i.1 + j.1, hij⟩ else 0 else 0 :=
    (congrArg₂ (fun A B ↦ FM_dual.mul A B) (hv_mbF α i) (hv_mbF β j)).trans (hmul_v α i β j)
  by_cases hαβ : α = β
  · subst hαβ
    by_cases hij : i.1 + j.1 < k α
    · have h_eq' : FM_dual.mul (v_flat (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (v_flat
        (multiBlockFlatIndex (k) ⟨(α), (j)⟩)) =
          v_flat (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 + j.1, hij⟩)⟩) :=
        h_eq.trans ((dite_eq_left rfl).trans
          ((dite_eq_left hij).trans (hv_mbF α ⟨i.1 + j.1, hij⟩).symm))
      exact (congrArg ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
          (V)).bracket _) h_eq').trans
        ((mbFlat_bracket_euler_v v_flat w_flat hcomm_flat had_flat _).trans
          (congrArg Neg.neg h_eq'.symm))
    · have h_eq' : FM_dual.mul (v_flat (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (v_flat
        (multiBlockFlatIndex (k) ⟨(α), (j)⟩)) = 0 :=
        h_eq.trans ((dite_eq_left rfl).trans (dite_eq_right hij))
      exact (congrArg ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
          (V)).bracket _) h_eq').trans
        (((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket
            _).map_zero.trans (neg_zero.symm.trans (congrArg Neg.neg h_eq').symm))
  · have h_eq' : FM_dual.mul (v_flat (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (v_flat
      (multiBlockFlatIndex (k) ⟨(β), (j)⟩)) = 0 :=
      h_eq.trans (dite_eq_right hαβ)
    exact (congrArg ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
        (V)).bracket _) h_eq').trans
      (((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket
          _).map_zero.trans (neg_zero.symm.trans (congrArg Neg.neg h_eq').symm))

private theorem dualFManifold_mb_isEulerField {k : Fin r → ℕ}
    {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))} {FM_dual : FManifold ((𝓘(ℝ,
        EuclideanSpace ℝ (Fin (∑ α, k α))))) V}
    (v : ∀ α : Fin r, Fin (k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace
        ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) →
        Type _)⟯))
    (hcomm_v : ∀ α i β j, (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
        (V)).bracket (v α i) (v β j) = 0)
    (hmul_v : ∀ (α : Fin r) (i : Fin (k α)) (β : Fin r) (j : Fin (k β)),
      FM_dual.mul (v α i) (v β j) =
        if _ : α = β then if hij : i.1 + j.1 < k α then v α ⟨i.1 + j.1, hij⟩ else 0 else 0)
    {e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (∑ α, k α))))}
    (he_smooth : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin
        (∑ α, k α))))) ∞ e)
    (he_inv_md : ∀ x : V, MDifferentiableAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α)))))
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) e.symm (e x))
    (he_left : ∀ x : V, e.symm (e x) = x) (w : ∀ α : Fin r, Fin (k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ
        (Fin (∑ α, (k) α)))), (V); ℝ⟯))
    (hw_eq : ∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α), w α i x = e x (multiBlockFlatIndex (k) ⟨(α),
        (i)⟩))
    (hmfd : ∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α),
      mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k
          γ))))) e x (v α i x) =
        EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩))
    (had_v : ∀ (α α' : Fin r) (i : Fin (k α)) (i' : Fin (k α')),
      (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).anchorDeriv (v α i)
          (w α' i') =
        if (⟨α, i⟩ : (β : Fin r) × Fin (k β)) = ⟨α', i'⟩ then 1 else 0) :
    FM_dual.IsEulerField (∑ α : Fin r, ∑ i : Fin (k α), w α i • v α i) := by
  let v_flat : Fin (∑ α, k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ
      (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type
      _)⟯) :=
    fun q ↦ let ⟨α, i⟩ := (multiBlockFlatIndex k).symm q; v α i
  let w_flat : Fin (∑ α, k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯) :=
    fun q ↦ let ⟨α, i⟩ := (multiBlockFlatIndex k).symm q; w α i
  have hv_mbF (α : Fin r) (i : Fin (k α)) : v_flat (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = v α i :=
      by
    dsimp [v_flat]; rw [(multiBlockFlatIndex k).symm_apply_apply]
  have hw_mbF (α : Fin r) (i : Fin (k α)) : w_flat (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = w α i :=
      by
    dsimp [w_flat]; rw [(multiBlockFlatIndex k).symm_apply_apply]
  have hE_sum : (∑ α : Fin r, ∑ i : Fin (k α), w α i • v α i) =
      ∑ q : Fin (∑ α, k α), w_flat q • v_flat q := by
    rw [← (multiBlockFlatIndex k).sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hv_mbF, hw_mbF]
  have hcomm_flat := mb_flat_comm v v_flat hv_mbF hcomm_v
  have had_flat := mb_flat_anchorDeriv v w v_flat w_flat hv_mbF hw_mbF had_v
  rw [hE_sum]
  exact abstract_flat_frame_isEulerField FM_dual v_flat w_flat hcomm_flat had_flat
    (mb_flat_mul_br FM_dual v v_flat w_flat hv_mbF hmul_v hcomm_flat had_flat)
    (mb_frame_expand v he_smooth he_inv_md he_left w hw_eq hmfd)

private theorem mb_shiftOp_intertwine {k : Fin r → ℕ} (u : (EuclideanSpace ℝ (Fin (∑ α, k α))))
    (S : Module.End ℝ ((EuclideanSpace ℝ (Fin (∑ α, k α)))))
    (hS_basis : ∀ (β : Fin r) (s : Fin (k β)),
      S (EuclideanSpace.basisFun (Fin (∑ α, k α)) ℝ (multiBlockFlatIndex (k) ⟨(β), (s)⟩)) =
        ∑ j : Fin (k β), (if hij : j.1 + s.1 < k β then
          u (multiBlockFlatIndex (k) ⟨(β), (j)⟩) • EuclideanSpace.basisFun (Fin (∑ α, k α)) ℝ
              (multiBlockFlatIndex (k) ⟨(β), (⟨j.1 + s.1, hij⟩)⟩)
          else 0))
    (proj : ∀ α : Fin r, (EuclideanSpace ℝ (Fin (∑ γ, k γ))) →ₗ[ℝ] (EuclideanSpace ℝ (Fin (k α))))
    (hproj : ∀ α v i, proj α v i = v (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (α : Fin r) (p :
        Polynomial ℝ)
    (v : (EuclideanSpace ℝ (Fin (∑ γ, k γ)))) :
    proj α (Polynomial.aeval S p v) =
      Polynomial.aeval (singleBlockShiftOp (k α) (proj α u)) p (proj α v) := by
  have hinter : proj α ∘ₗ S = singleBlockShiftOp (k α) (proj α u) ∘ₗ proj α := by
    apply (EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ).toBasis.ext; intro q
    obtain ⟨⟨β, s⟩, rfl⟩ := (multiBlockFlatIndex k).surjective q
    rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.comp_apply, hS_basis]
    have hpi : proj α (EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ (multiBlockFlatIndex (k) ⟨(β),
        (s)⟩)) =
        if hβα : β = α then EuclideanSpace.basisFun (Fin (k α)) ℝ (hβα ▸ s) else 0 := by
      ext i; rw [hproj, EuclideanSpace.basisFun_apply, PiLp.single_apply]
      by_cases hβα : β = α
      · subst hβα; rw [dite_eq_left rfl, EuclideanSpace.basisFun_apply, PiLp.single_apply]
        by_cases his : i = s
        · subst his; simp
        · rw [ite_eq_right fun h ↦ his (eq_of_heq (mbF_inj' h).2), ite_eq_right his]
      · rw [dite_eq_right hβα, PiLp.zero_apply, ite_eq_right fun h ↦ hβα (mbF_inj' h).1.symm]
    ext i; rw [hproj, WithLp.ofLp_sum, Finset.sum_apply, hpi]
    by_cases hβα : β = α
    · subst hβα; rw [dite_eq_left rfl, singleBlockShiftOp_apply, Finset.sum_congr rfl fun j _ ↦
        Finset.sum_eq_single s (fun _ _ hs' ↦ by simp [EuclideanSpace.basisFun_apply, hs'])
          (fun hs ↦ absurd (Finset.mem_univ s) hs)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.basisFun_apply, PiLp.single_eq_same, mul_one]
      split_ifs with hij hsum hsum
      · have hidx : (multiBlockFlatIndex (k) ⟨(β), (i)⟩) = (multiBlockFlatIndex (k) ⟨(β), (⟨j.1 +
          s.1, hij⟩)⟩) :=
          congrArg (multiBlockFlatIndex k) (congrArg (Sigma.mk β) (Fin.ext hsum.symm))
        rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.single_apply,
          ite_eq_left hidx, mul_one, hproj]
      · rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.single_apply,
          ite_eq_right fun h ↦ hsum (congrArg Fin.val (eq_of_heq (mbF_inj' h).2)).symm, mul_zero]
      · exact absurd (hsum ▸ i.2) hij
      · rw [PiLp.zero_apply]
    · rw [dite_eq_right hβα, map_zero, PiLp.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs
      · rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.single_apply,
          ite_eq_right (fun h ↦ hβα (mbF_inj' h).1.symm), mul_zero]
      · rfl
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
  | monomial m c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, map_smul]; congr 1
    induction m generalizing v with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, pow_succ',
        Module.End.mul_eq_comp, LinearMap.comp_apply, ← ih,
        ← LinearMap.comp_apply (proj α) S, hinter, LinearMap.comp_apply]

private theorem dualFManifold_mb_isRegular {k : Fin r → ℕ}
    {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))} {FM_dual : FManifold ((𝓘(ℝ,
        EuclideanSpace ℝ (Fin (∑ α, k α))))) V}
    {E_V : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯)} (v : ∀ α :
        Fin r, Fin (k α) → (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin
        (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type
        _)⟯))
    (hE0 : ∀ α (h0 : 0 < k α), v α ⟨0, h0⟩ = multiBlockPart α E_V)
    (hli_v : ∀ x : V, LinearIndependent ℝ (fun q : Fin (∑ α, k α) ↦
      let ⟨α, i⟩ := (multiBlockFlatIndex k).symm q; v α i x))
    (hId_dual : FM_dual.IsIdentitySection E_V)
    (hmul_v : ∀ (α : Fin r) (i : Fin (k α)) (β : Fin r) (j : Fin (k β)),
      FM_dual.mul (v α i) (v β j) =
        if _ : α = β then if hij : i.1 + j.1 < k α then v α ⟨i.1 + j.1, hij⟩ else 0 else 0)
    {e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (∑ α, k α))))}
    (he_reg : ∀ x : V, e x ∈ multiBlockRegularLocus k ⊤)
    (w : ∀ α : Fin r, Fin (k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯))
    (hw_eq : ∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α), w α i x = e x (multiBlockFlatIndex (k) ⟨(α),
        (i)⟩)) :
    FM_dual.IsRegular (∑ α : Fin r, ∑ i : Fin (k α), w α i • v α i) := by
  let n := ∑ α, k α
  let E_dual : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
      α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯) := ∑ α :
      Fin r, ∑ i : Fin (k α), w α i • v α i
  rw [FManifold.isRegular_iff]; intro x; rw [FM_dual.isRegularAt_iff_isCyclicVector hId_dual]
  have hli := hli_v x
  have hfin : Module.finrank ℝ (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) x) = n :=
    (tangentOpenEuclEquiv x).finrank_eq.trans finrank_euclideanSpace_fin
  have : FiniteDimensional ℝ (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) x) :=
    (tangentOpenEuclEquiv x).symm.finiteDimensional
  have hsp : Submodule.span ℝ (Set.range fun q : Fin n ↦
      let ⟨α, i⟩ := (multiBlockFlatIndex k).symm q; v α i x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli).trans (by rw [Fintype.card_fin, hfin]))
  let B : Module.Basis (Fin n) ℝ (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) x) :=
      Module.Basis.mk hli hsp.ge
  let eqv : TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) x ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin (n)))
      :=
    B.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have heqv_mb (α : Fin r) (i : Fin (k α)) :
      eqv (v α i x) = EuclideanSpace.basisFun (Fin n) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩) := by
    have hB_mb : B (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = v α i x := by
      rw [Module.Basis.mk_apply]; dsimp; rw [(multiBlockFlatIndex k).symm_apply_apply]
    rw [← hB_mb]; ext q'; change B.equivFun (B (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) q' = _
    rw [Module.Basis.equivFun_self, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    split_ifs <;> first | rfl | exact absurd ‹_› (Ne.symm ‹_›)
  let S : Module.End ℝ ((EuclideanSpace ℝ (Fin (n)))) := eqv.conj (FM_dual.bundleMul x (E_dual
      x)).toLinearMap
  let evalAt : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
      α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯) →ₗ[ℝ]
      TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) x :=
    ⟨⟨fun Z ↦ Z x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hS_basis (β : Fin r) (s : Fin (k β)) :
      S (EuclideanSpace.basisFun (Fin n) ℝ (multiBlockFlatIndex (k) ⟨(β), (s)⟩)) =
        ∑ j : Fin (k β), (if hij : j.1 + s.1 < k β then
          e x (multiBlockFlatIndex (k) ⟨(β), (j)⟩) • EuclideanSpace.basisFun (Fin n) ℝ
              (multiBlockFlatIndex (k) ⟨(β), (⟨j.1 + s.1, hij⟩)⟩)
          else 0) := by
    rw [← heqv_mb β s]
    change eqv ((FM_dual.bundleMul x (E_dual x)) (eqv.symm (eqv (v β s x)))) = _
    rw [eqv.symm_apply_apply, FM_dual.bundleMul_apply E_dual (v β s) x]
    have hmul_sum : FM_dual.mul E_dual (v β s) =
        ∑ γ : Fin r, ∑ j : Fin (k γ), w γ j • FM_dual.mul (v γ j) (v β s) := by
      refine (congrArg (fun M : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ
          (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) →
          Type _)⟯) →ₗ[(C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯)] (Cₛ^∞⟮(𝓘(ℝ,
          EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
          (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯) ↦ M (v β s))
        (map_sum FM_dual.mul (fun γ ↦ ∑ j : Fin (k γ), w γ j • v γ j) Finset.univ)).trans ?_
      rw [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ FM_dual.toCommAssocAlgebroid.mul_smul_left _ _ _
    have hmul_pt : FM_dual.mul E_dual (v β s) x =
        ∑ γ : Fin r, ∑ j : Fin (k γ), w γ j x • FM_dual.mul (v γ j) (v β s) x := by
      have h1 : evalAt (FM_dual.mul E_dual (v β s)) =
          ∑ γ : Fin r, evalAt (∑ j : Fin (k γ), w γ j • FM_dual.mul (v γ j) (v β s)) := by
        simpa only [map_sum] using congrArg evalAt hmul_sum
      refine h1.trans (Finset.sum_congr rfl fun γ _ ↦ ?_)
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ ContMDiffSection.smul_apply _ _ _
    rw [hmul_pt, map_sum, Finset.sum_eq_single β (fun γ _ hγβ ↦ (map_sum _ _ _).trans <|
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hmul_v, dite_eq_right hγβ]; change eqv ((w γ j x) • 0) = 0; simp)
      (fun hβ ↦ absurd (Finset.mem_univ β) hβ), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmul_v, dite_eq_left rfl]; split_ifs with hlt
    · rw [map_smul, heqv_mb, hw_eq]
    · change eqv ((w β j x) • 0) = 0; simp
  let proj (α : Fin r) : (EuclideanSpace ℝ (Fin (n))) →ₗ[ℝ] (EuclideanSpace ℝ (Fin (k α))) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ u (multiBlockFlatIndex (k) ⟨(α), (i)⟩),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have haeval (α : Fin r) (p : Polynomial ℝ) (u : (EuclideanSpace ℝ (Fin (n)))) :=
    mb_shiftOp_intertwine (e x) S hS_basis proj (fun _ _ _ ↦ rfl) α p u
  let e₀ : (EuclideanSpace ℝ (Fin (n))) := eqv (E_V x)
  have he₀_block (α : Fin r) (i : Fin (k α)) : proj α e₀ i = if i.1 = 0 then 1 else 0 := by
    have hsec_eq : E_V = ∑ β : Fin r, if h0 : 0 < k β then v β ⟨0, h0⟩ else 0 :=
      (sum_multiBlockPart E_V).symm.trans <| Finset.sum_congr rfl fun β _ ↦ by
        split_ifs with h0
        · exact (hE0 β h0).symm
        · rw [multiBlockPart_def]
          exact Finset.sum_eq_zero fun j _ ↦ absurd (Nat.zero_lt_of_lt j.2) h0
    have hev_pt : E_V x = ∑ β : Fin r, (if h0 : 0 < k β then v β ⟨0, h0⟩ x else 0) :=
      (congrArg evalAt hsec_eq).trans <| (map_sum evalAt _ Finset.univ).trans
        (Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> rfl)
    change e₀ (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = _; dsimp [e₀]
    rw [hev_pt, map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single α
      (fun β _ hβα ↦ by split_ifs <;> [rw [heqv_mb, EuclideanSpace.basisFun_apply,
        PiLp.single_apply, ite_eq_right (fun h ↦ hβα (mbF_inj' h).1.symm)]; simp])
      (fun hα ↦ absurd (Finset.mem_univ α) hα)]
    have h0 : 0 < k α := Nat.zero_lt_of_lt i.2
    rw [dite_eq_left h0, heqv_mb, EuclideanSpace.basisFun_apply]
    change (WithLp.equiv 2 (Fin n → ℝ) (WithLp.toLp 2
      (Pi.single (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) (1 : ℝ)))) (multiBlockFlatIndex (k)
          ⟨(α), (i)⟩) = _
    rw [WithLp.equiv_apply, WithLp.ofLp_toLp]
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, h0⟩ from Fin.ext hi0, Pi.single_eq_same]; simp
    · rw [Pi.single_eq_of_ne fun h ↦ hi0 (congrArg Fin.val (eq_of_heq (mbF_inj' h).2)),
        ite_eq_right hi0]
  have hreg_cond := (multiBlock_isRegularAt_iff k ⊤ ⟨e x, trivial⟩).1
    ((mem_multiBlockRegularLocus_iff k ⊤ ⟨e x, trivial⟩).1 (he_reg x))
  let q_blk : Fin r → Polynomial ℝ := fun α ↦
    if hα : 0 < k α then (Polynomial.X - Polynomial.C (e x (multiBlockFlatIndex (k) ⟨(α), (⟨0,
        hα⟩)⟩))) ^ k α else 1
  let Q : Polynomial ℝ := ∏ α : Fin r, q_blk α
  have hann_le : S.krylovAnnihilator e₀ ≤ Ideal.span {Q} := fun p hp ↦ by
    rw [Module.End.mem_krylovAnnihilator_iff] at hp; rw [Ideal.mem_span_singleton]
    have hdvd_all (α : Fin r) : q_blk α ∣ p := by
      dsimp [q_blk]; split_ifs with hα
      · have hp_blk : Polynomial.aeval (singleBlockShiftOp (k α) (proj α (e x))) p (proj α e₀) =
            0 := by
          have h0 := congrArg (proj α) hp; rwa [haeval α, map_zero] at h0
        have hann := singleBlockShiftOp_krylovAnnihilator hα (proj α (e x)) (proj α e₀)
          (he₀_block α) fun h2 ↦ hreg_cond.1 α h2
        have hproj0 : (proj α (e x)) ⟨0, hα⟩ = e x (multiBlockFlatIndex (k) ⟨(α), (⟨0, hα⟩)⟩) := rfl
        rw [hproj0] at hann
        exact Ideal.mem_span_singleton.1 (hann ▸ Module.End.mem_krylovAnnihilator_iff.2 hp_blk)
      · exact one_dvd p
    have hpair : Pairwise (fun α β ↦ IsCoprime (q_blk α) (q_blk β)) := fun α β hne ↦ by
      dsimp [q_blk]; split_ifs with hα hβ hβ
      · exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.2 (hreg_cond.2 hα hβ hne)).isUnit).pow
      · exact isCoprime_one_right
      · exact isCoprime_one_left
      · exact isCoprime_one_right
    exact Finset.prod_dvd_of_coprime (hpair.set_pairwise _) fun α _ ↦ hdvd_all α
  have hQ_ann : Q ∈ S.krylovAnnihilator e₀ := by
    rw [Module.End.mem_krylovAnnihilator_iff]; ext p
    obtain ⟨⟨α, i'⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
    change proj α (Polynomial.aeval S Q e₀) i' = 0; rw [haeval α]
    have hα : 0 < k α := Nat.zero_lt_of_lt i'.2
    obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem q_blk (Finset.mem_univ α)
    rw [show Q = q_blk α * R from hR, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
    dsimp [q_blk]; rw [dite_eq_left hα, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
    have hnil := singleBlockShiftOp_sub_smul_pow_eq_zero (k α) hα (proj α (e x))
    rw [show (e x (multiBlockFlatIndex (k) ⟨(α), (⟨0, hα⟩)⟩) : ℝ) = (proj α (e x)) ⟨0, hα⟩ from rfl,
        hnil,
      LinearMap.zero_apply, PiLp.zero_apply]
  have hann_eq : S.krylovAnnihilator e₀ = Ideal.span {Q} :=
    le_antisymm hann_le (Ideal.span_le.2 (Set.singleton_subset_iff.2 hQ_ann))
  have hQ_deg : Q.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic (f := q_blk) (s := Finset.univ) fun α _ ↦ by
      dsimp [q_blk]; split_ifs <;>
        [exact (Polynomial.monic_X_sub_C _).pow _; exact Polynomial.monic_one]]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; dsimp [q_blk]; split_ifs with hα
    · rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    · rw [Polynomial.natDegree_one]; omega
  have hfin_cyc : Module.finrank ℝ (S.krylovSubmodule e₀) = Module.finrank ℝ ((EuclideanSpace ℝ (Fin
      (n)))) := by
    rw [← (S.krylovQuotientEquiv e₀).finrank_eq,
      ((Submodule.quotEquivOfEq _ _ hann_eq).restrictScalars ℝ).finrank_eq,
      _root_.finrank_quotient_span_eq_natDegree, hQ_deg, finrank_euclideanSpace_fin]
  exact (eqv.isCyclicVector_conj_iff
    (f := (FM_dual.bundleMul x (E_dual x)).toLinearMap) (v := E_V x)).1
    ((Module.End.isCyclicVector_def S e₀).2 (Submodule.eq_top_of_finrank_eq hfin_cyc))

private theorem restrictVectorField_comp {V W U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k
    α))))}
    (hVW : V ≤ W) (hWU : W ≤ U) (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
        (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
        α))))) : (U) → Type _)⟯)) :
    restrictVectorField hVW (restrictVectorField hWU X) =
      restrictVectorField (hVW.trans hWU) X := by
  rw [coordSection_ext_iff]; intro p; ext x; simp [compFun_restrictVectorField]

private theorem dualFManifold_mb_props {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}
    {E_V v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
        α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯)} (hEV :
        (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun (E_V) (multiBlockFlatIndex (k) ⟨(α),
        (⟨0, h0⟩)⟩) x ≠ 0))
    (hEV_w : IsMultiBlockWeakEventualIdentity E_V)
    (hEV_ps : (multiBlockFManifold k V).IsPseudoeventualIdentity (multiBlockUnit k V) E_V)
    (hv₂w : IsMultiBlockWeakEventualIdentity v₂) (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun
        (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) = 0))
    (hv₂1 : ∀ (α : Fin r) (h2 : 1 < k α) (x : V), compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨1,
        h2⟩)⟩) x ≠ 0)
    (hcomm : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket E_V v₂
        = 0)
    {e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (∑ α, k α))))}
    (he_reg : ∀ x : V, e x ∈ multiBlockRegularLocus k ⊤)
    (he_mem : e ∈ IsManifold.maximalAtlas ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ∞ V) (he_src :
        e.source = Set.univ)
    (w : ∀ α : Fin r, Fin (k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯))
    (hw_eq : ∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α), w α i x = e x (multiBlockFlatIndex (k) ⟨(α),
        (i)⟩))
    (hmfd : ∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α),
      mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k
          γ))))) e x (multiBlockDualFrame hEV v₂ α i x) =
        EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩))
    (had_v : ∀ (α α' : Fin r) (i : Fin (k α)) (i' : Fin (k α')),
      (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).anchorDeriv
          (multiBlockDualFrame hEV v₂ α i) (w α' i') =
        if (⟨α, i⟩ : (β : Fin r) × Fin (k β)) = ⟨α', i'⟩ then 1 else 0) :
    let FM_dual := (multiBlockFManifold k V).dualFManifold
      (multiBlockUnit_isIdentitySection k V) hEV_ps (multiBlockInv_mul hEV)
    let E_dual : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
        α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯) := ∑ α :
        Fin r, ∑ i : Fin (k α), w α i • multiBlockDualFrame hEV v₂ α i
    FM_dual.IsEulerField E_dual ∧ FM_dual.IsRegular E_dual := by
  intro FM_dual E_dual
  have hId_dual := (multiBlockFManifold k V).dualFManifold_isIdentitySection
    (multiBlockUnit_isIdentitySection k V) hEV_ps (multiBlockInv_mul hEV)
  have hmul_v := multiBlockDualFrame_dualFManifold_mul hEV_ps hEV hv₂0
  have he_smooth : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ((𝓘(ℝ, EuclideanSpace ℝ
      (Fin (∑ α, k α))))) ∞ e :=
    contMDiffOn_univ.1 (he_src ▸ contMDiffOn_of_mem_maximalAtlas (n := ∞) he_mem)
  have he_inv_md (x : V) :
      MDifferentiableAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
          α, k α))))) e.symm (e x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) he_mem).contMDiffAt
      (e.open_target.mem_nhds (e.map_source
        (by rw [he_src]; exact Set.mem_univ x)))).mdifferentiableAt (by simp)
  have hEuler := dualFManifold_mb_isEulerField (multiBlockDualFrame hEV v₂)
    (fun α i β j ↦ (multiBlockDualFrame_commute hEV hEV_w hv₂w hcomm α i β j).1) hmul_v
    he_smooth he_inv_md (fun x ↦ e.left_inv (by rw [he_src]; exact Set.mem_univ x)) w hw_eq
    hmfd had_v
  have hReg := dualFManifold_mb_isRegular (multiBlockDualFrame hEV v₂)
    (multiBlockDualFrame_zero hEV v₂)
    (fun x ↦ (multiBlockDualFrame_linearIndependent_iff hEV hv₂0 x).2 fun α h2 ↦ hv₂1 α h2 x)
    hId_dual hmul_v he_reg w hw_eq
  exact ⟨hEuler, hReg⟩

private theorem multiBlockDualFrame_congr_eq {k : Fin r → ℕ}
    {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))} {E₁ E₂ v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace
        ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ,
        EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯)} (hEq : E₁ = E₂)
    (hE₁ : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun (E₁) (multiBlockFlatIndex (k) ⟨(α),
        (⟨0, h0⟩)⟩) x ≠ 0)) (hE₂ : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun (E₂)
        (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0)) (α : Fin r) (i : Fin (k α)) :
    multiBlockDualFrame hE₁ v₂ α i = multiBlockDualFrame hE₂ v₂ α i := by
  subst hEq; rfl

private abbrev IsFlatMBChart {r : ℕ} {k : Fin r → ℕ} {V : Opens ((EuclideanSpace ℝ (Fin (∑ α, k
    α))))}
    (e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (∑ α, k α)))))
    (w : ∀ α : Fin r, Fin (k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯)) (Q :
        Prop) : Prop :=
  e ∈ IsManifold.maximalAtlas ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ∞ V ∧ e.source = Set.univ
      ∧
    (∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α), w α i x = e x (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) ∧ Q

private theorem multiBlock_dual_coordinates_lift (p : U) {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin
    (∑ α, (k) α))))) : (U) → Type _)⟯)}
    {V₀ : Opens ((EuclideanSpace ℝ (Fin (∑ α, k α))))} (hV₀U : V₀ ≤ U) {v₂₀ : (Cₛ^∞⟮(𝓘(ℝ,
        EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V₀) → Type _)⟯)}
    (hEw : IsMultiBlockWeakEventualIdentity E) (hv₂₀w : IsMultiBlockWeakEventualIdentity v₂₀)
    (hv₂₀0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂₀) (multiBlockFlatIndex (k) ⟨(α), (⟨0,
        h0⟩)⟩) = 0))
    (hv₂₀1 : ∀ (α : Fin r) (h2 : 1 < k α) (x : V₀), compFun v₂₀ (multiBlockFlatIndex (k) ⟨(α), (⟨1,
        h2⟩)⟩) x ≠ 0)
    (hcomm₀ : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V₀)).bracket
        (restrictVectorField hV₀U E) v₂₀ = 0)
    {V : Opens ((EuclideanSpace ℝ (Fin (∑ α, k α))))} (hVV₀ : V ≤ V₀) (hpV : (p : (EuclideanSpace ℝ
        (Fin (∑ α, k α)))) ∈ V)
    (hEV' : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun (restrictVectorField hVV₀
        (restrictVectorField hV₀U E)) (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    {e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (∑ α, k α))))} {w : ∀ α : Fin r, Fin (k α)
        → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯)}
    (he_reg : ∀ x : V, e x ∈ multiBlockRegularLocus k ⊤)
    (he_mem : e ∈ IsManifold.maximalAtlas ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ∞ V) (he_src :
        e.source = Set.univ)
    (hw_eq : ∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α), w α i x = e x (multiBlockFlatIndex (k) ⟨(α),
        (i)⟩))
    (hmfd : ∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α),
      mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k
          γ))))) e x
        (multiBlockDualFrame hEV' (restrictVectorField hVV₀ v₂₀) α i x) =
        EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩))
    (had_v : ∀ (α α' : Fin r) (i : Fin (k α)) (i' : Fin (k α')),
      (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).anchorDeriv
          (multiBlockDualFrame hEV' (restrictVectorField hVV₀ v₂₀) α i)
          (w α' i') =
        if (⟨α, i⟩ : (β : Fin r) × Fin (k β)) = ⟨α', i'⟩ then 1 else 0) :
    ∃ (V : Opens ((EuclideanSpace ℝ (Fin (∑ α, k α))))) (hVU : V ≤ U) (_ : (p : (EuclideanSpace ℝ
        (Fin (∑ α, k α)))) ∈ V)
      (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
          α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯)) (hEV
          : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun (restrictVectorField hVU E)
          (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
      (hEV_ps : (multiBlockFManifold k V).IsPseudoeventualIdentity (multiBlockUnit k V)
        (restrictVectorField hVU E))
      (e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (∑ α, k α)))))
      (w : ∀ α : Fin r, Fin (k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯)),
      let E_V := restrictVectorField hVU E
      let v := multiBlockDualFrame hEV v₂
      let FM_dual := (multiBlockFManifold k V).dualFManifold
        (multiBlockUnit_isIdentitySection k V) hEV_ps (multiBlockInv_mul hEV)
      let E_dual : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α,
          (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯) :=
          ∑ α : Fin r, ∑ i : Fin (k α), w α i • v α i
      IsMultiBlockWeakEventualIdentity v₂ ∧ (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂)
          (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) = 0) ∧
        (∀ (α : Fin r) (h2 : 1 < k α) (x : V), compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨1, h2⟩)⟩)
            x ≠ 0) ∧
        (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket E_V v₂ = 0
            ∧
        (∀ (α : Fin r) (h0 : 0 < k α), v α ⟨0, h0⟩ = multiBlockPart α E_V) ∧
        (∀ (α : Fin r) (h1 : 1 < k α), v α ⟨1, h1⟩ = multiBlockPart α v₂) ∧
        (∀ α i β j, (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket
            (v α i) (v β j) = 0 ∧
          VectorField.mlieBracket ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) (v α i) (v β j) = 0) ∧
        FM_dual.IsIdentitySection E_V ∧
        (∀ α i β j, FM_dual.mul (v α i) (v β j) =
          if _ : α = β then
            if hij : i.1 + j.1 < k α then v α ⟨i.1 + j.1, hij⟩ else 0
          else 0) ∧
        IsFlatMBChart e w
          ((∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α),
            mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k
                γ))))) e x (v α i x) =
              EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) ∧
          (∀ α α' i i', (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
              (V)).anchorDeriv (v α i) (w α' i') =
            if (⟨α, i⟩ : (β : Fin r) × Fin (k β)) = ⟨α', i'⟩ then 1 else 0) ∧
          FM_dual.IsEulerField E_dual ∧ FM_dual.IsRegular E_dual ∧
          FM_dual.IsGenericallyRegular E_dual) := by
  have hVU : V ≤ U := hVV₀.trans hV₀U
  have hE_eq := (restrictVectorField_comp hVV₀ hV₀U E).symm
  have hEV : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun (restrictVectorField hVU E)
      (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0) := fun α h0 x ↦ by
    rw [hE_eq]; exact hEV' α h0 x
  have hEV_w : IsMultiBlockWeakEventualIdentity (restrictVectorField hVU E) := hEw.restrict hVU
  have hEV_ps := (isMultiBlockWeakEventualIdentity_iff _).1 hEV_w
  let v₂ := restrictVectorField hVV₀ v₂₀
  have hv₂w : IsMultiBlockWeakEventualIdentity v₂ := hv₂₀w.restrict hVV₀
  have hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0,
      h0⟩)⟩) = 0) := fun α h0 ↦ by
    dsimp [v₂]; rw [compFun_restrictVectorField, hv₂₀0 α h0, map_zero]
  have hv₂1 (α : Fin r) (h2 : 1 < k α) (x : V) : compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨1,
      h2⟩)⟩) x ≠ 0 := by
    dsimp [v₂]; rw [compFun_restrictVectorField, restrictSmoothFun_apply]; exact hv₂₀1 α h2 _
  have hcomm : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket
      (restrictVectorField hVU E) v₂ = 0 :=
    (congrArg (fun X ↦ (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
        (V)).bracket X v₂) hE_eq).trans <|
      (restrictVectorField_bracket hVV₀ (restrictVectorField hV₀U E) v₂₀).symm.trans <|
        (congrArg (restrictVectorField hVV₀) hcomm₀).trans (map_zero _)
  have hv_tr (α : Fin r) (i : Fin (k α)) :
      multiBlockDualFrame hEV v₂ α i =
        multiBlockDualFrame hEV' (restrictVectorField hVV₀ v₂₀) α i :=
    multiBlockDualFrame_congr_eq hE_eq hEV hEV' α i
  have hmfd' (x : V) (α : Fin r) (i : Fin (k α)) :
      mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k
          γ))))) e x (multiBlockDualFrame hEV v₂ α i x) =
        EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩) :=
    (congrArg (mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
        γ, k γ))))) e x)
      (congrArg (· x) (hv_tr α i))).trans (hmfd x α i)
  have had_v' (α α' : Fin r) (i : Fin (k α)) (i' : Fin (k α')) :
      (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).anchorDeriv
          (multiBlockDualFrame hEV v₂ α i) (w α' i') =
        if (⟨α, i⟩ : (β : Fin r) × Fin (k β)) = ⟨α', i'⟩ then 1 else 0 :=
    (congrArg (fun X ↦ (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
        (V)).anchorDeriv X (w α' i')) (hv_tr α i)).trans (had_v α α' i i')
  obtain ⟨hEuler, hReg⟩ := dualFManifold_mb_props hEV hEV_w hEV_ps hv₂w hv₂0 hv₂1 hcomm he_reg
    he_mem he_src w hw_eq hmfd' had_v'
  exact ⟨V, hVU, hpV, v₂, hEV, hEV_ps, e, w, hv₂w, hv₂0, hv₂1, hcomm,
    multiBlockDualFrame_zero hEV v₂, multiBlockDualFrame_one hEV v₂,
    multiBlockDualFrame_commute hEV hEV_w hv₂w hcomm,
    (multiBlockFManifold k V).dualFManifold_isIdentitySection
      (multiBlockUnit_isIdentitySection k V) hEV_ps (multiBlockInv_mul hEV),
    multiBlockDualFrame_dualFManifold_mul hEV_ps hEV hv₂0,
    he_mem, he_src, hw_eq, hmfd', had_v', hEuler, hReg, hReg.isGenericallyRegular⟩

/-- Given any eventual identity `E` on `multiBlockFManifold k U` and any point `p : U`,
constructs an open neighborhood `V ≤ U` of `p`, a commuting weak-eventual identity `v₂` on `V`
(`v₂^{α,0} = 0`, `v₂^{α,1} ≠ 0`), a smooth chart `e ∈ IsManifold.maximalAtlas`
(`e.source = Set.univ`), and flat-shift coordinates `w α i` straightening `v_{i(α)} = ∂/∂w^{i(α)}`
on the regular dual `F`-manifold `(FM_dual, E_dual)` with dual multiplication
`v_{i(α)} * v_{j(β)} = δ_{αβ} v_{(i+j)(α)}`. -/
theorem multiBlock_dual_coordinates_theorem (p : U) {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)}
    (hEv : (multiBlockFManifold k U).IsEventualIdentity (multiBlockUnit k U) E) :
    ∃ (V : Opens ((EuclideanSpace ℝ (Fin (∑ α, k α))))) (hVU : V ≤ U) (_ : (p : (EuclideanSpace ℝ
        (Fin (∑ α, k α)))) ∈ V)
      (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
          α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯)) (hEV
          : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun (restrictVectorField hVU E)
          (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
      (hEV_ps : (multiBlockFManifold k V).IsPseudoeventualIdentity (multiBlockUnit k V)
        (restrictVectorField hVU E))
      (e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (∑ α, k α)))))
      (w : ∀ α : Fin r, Fin (k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯)),
      let E_V := restrictVectorField hVU E
      let v := multiBlockDualFrame hEV v₂
      let FM_dual := (multiBlockFManifold k V).dualFManifold
        (multiBlockUnit_isIdentitySection k V) hEV_ps (multiBlockInv_mul hEV)
      let E_dual : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α,
          (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯) :=
          ∑ α : Fin r, ∑ i : Fin (k α), w α i • v α i
      IsMultiBlockWeakEventualIdentity v₂ ∧ (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂)
          (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) = 0) ∧
        (∀ (α : Fin r) (h2 : 1 < k α) (x : V), compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨1, h2⟩)⟩)
            x ≠ 0) ∧
        (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket E_V v₂ = 0
            ∧
        (∀ (α : Fin r) (h0 : 0 < k α), v α ⟨0, h0⟩ = multiBlockPart α E_V) ∧
        (∀ (α : Fin r) (h1 : 1 < k α), v α ⟨1, h1⟩ = multiBlockPart α v₂) ∧
        (∀ α i β j, (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket
            (v α i) (v β j) = 0 ∧
          VectorField.mlieBracket ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) (v α i) (v β j) = 0) ∧
        FM_dual.IsIdentitySection E_V ∧
        (∀ α i β j, FM_dual.mul (v α i) (v β j) =
          if _ : α = β then
            if hij : i.1 + j.1 < k α then v α ⟨i.1 + j.1, hij⟩ else 0
          else 0) ∧
        e ∈ IsManifold.maximalAtlas ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ∞ V ∧ e.source =
            Set.univ ∧
        (∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α), w α i x = e x (multiBlockFlatIndex (k) ⟨(α), (i)⟩))
            ∧
        (∀ x : V, ∀ α : Fin r, ∀ i : Fin (k α),
          mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k
              γ))))) e x (v α i x) =
            EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) ∧
        (∀ α α' i i', (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
            (V)).anchorDeriv (v α i) (w α' i') =
          if (⟨α, i⟩ : (β : Fin r) × Fin (k β)) = ⟨α', i'⟩ then 1 else 0) ∧
        FM_dual.IsEulerField E_dual ∧ FM_dual.IsRegular E_dual ∧
        FM_dual.IsGenericallyRegular E_dual := by
  obtain ⟨V₀, hV₀U, hpV₀, v₂₀, hEV₀, hv₂₀w, hv₂₀0, hv₂₀1, hcomm₀⟩ :=
    exists_local_commuting_multiBlock_v2 p hEv
  have hEw : IsMultiBlockWeakEventualIdentity E :=
    (isMultiBlockWeakEventualIdentity_iff_atlas E).2
      ((multiBlock_isEventualIdentity_iff_atlas k U E).1 hEv).1
  obtain ⟨V, hVV₀, hpV, hEV', e, w, he_reg, he_mem, he_src, hw_eq, hmfd, had_v⟩ :=
    multiBlock_dual_coordinates_of_commuting_v2 ⟨(p : _), hpV₀⟩ hEV₀ (hEw.restrict hV₀U)
      hv₂₀w hv₂₀0 (fun α h2 ↦ hv₂₀1 α h2 _) hcomm₀
  exact multiBlock_dual_coordinates_lift p hV₀U hEw hv₂₀w hv₂₀0 hv₂₀1 hcomm₀
    hVV₀ hpV hEV' he_reg he_mem he_src hw_eq hmfd had_v

private theorem nonvacuous_5d_atlas {U : Opens ((EuclideanSpace ℝ (Fin (∑ α, ![3, 2] α))))}
    (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (![3, 2]) α)))); (EuclideanSpace ℝ (Fin (∑ α, (![3,
        2]) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (![3, 2]) α))))) : (U) → Type
        _)⟯)) (i00 i10 i11 : Fin (∑ α, ![3, 2] α))
    (hi00 : i00 = (multiBlockFlatIndex (![3, 2]) ⟨(0), (⟨0, by decide⟩)⟩)) (hi10 : i10 =
        (multiBlockFlatIndex (![3, 2]) ⟨(1), (⟨0, by decide⟩)⟩))
    (hi11 : i11 = (multiBlockFlatIndex (![3, 2]) ⟨(1), (⟨1, by decide⟩)⟩))
    (hcomp : ∀ q, compFun E q = (if q = i00 then 1 else 0) +
      (if q = i10 then coordFun U i10 else 0) + (if q = i11 then coordFun U i11 else 0)) :
    IsMultiBlockAtlas E := by
  have mbF_ne {α β : Fin 2} {i : Fin (![3, 2] α)} {j : Fin (![3, 2] β)}
      (hne : (⟨α, i⟩ : (γ : Fin 2) × Fin (![3, 2] γ)) ≠ ⟨β, j⟩) :
      (multiBlockFlatIndex (![3, 2]) ⟨(α), (i)⟩) ≠ (multiBlockFlatIndex (![3, 2]) ⟨(β), (j)⟩) :=
    fun h ↦ hne ((multiBlockFlatIndex ![3, 2]).injective h)
  have hne01 (m : Fin (![3, 2] 0)) (j : Fin (![3, 2] 1)) :
      (⟨0, m⟩ : (γ : Fin 2) × Fin (![3, 2] γ)) ≠ ⟨1, j⟩ :=
    fun h ↦ Fin.zero_ne_one (congrArg Sigma.fst h)
  have hne10 (m : Fin (![3, 2] 1)) (j : Fin (![3, 2] 0)) :
      (⟨1, m⟩ : (γ : Fin 2) × Fin (![3, 2] γ)) ≠ ⟨0, j⟩ :=
    fun h ↦ Fin.zero_ne_one (congrArg Sigma.fst h).symm
  have hE0 : ∀ m : Fin (![3, 2] 0),
      compFun E (multiBlockFlatIndex (![3, 2]) ⟨(0), (m)⟩) = if m.1 = 0 then 1 else 0 := fun m ↦ by
    rw [hcomp, hi00, hi10, hi11, ite_eq_right (mbF_ne (hne01 m _)),
      ite_eq_right (mbF_ne (hne01 m _)), add_zero, add_zero]
    by_cases hm : m.1 = 0
    · rw [show m = ⟨0, by decide⟩ from Fin.ext hm, ite_eq_left rfl]; simp
    · rw [ite_eq_right fun h ↦ hm (congrArg Fin.val (eq_of_heq (mbF_inj' h).2)), ite_eq_right hm]
  have hE1 : ∀ m : Fin (![3, 2] 1),
      compFun E (multiBlockFlatIndex (![3, 2]) ⟨(1), (m)⟩) = coordFun U (multiBlockFlatIndex (![3,
          2]) ⟨(1), (m)⟩) := fun m ↦ by
    rw [hcomp, hi00, hi10, hi11, ite_eq_right (mbF_ne (hne10 m _)), zero_add]
    fin_cases m
    · rw [ite_eq_left rfl, ite_eq_right (mbF_ne (by decide)), add_zero]
    · rw [ite_eq_right (mbF_ne (by decide)), ite_eq_left rfl, zero_add]
  have hd0 : ∀ (m : Fin (![3, 2] 0)) (β : Fin 2) (l : Fin (![3, 2] β)),
      coordDeriv (multiBlockFlatIndex (![3, 2]) ⟨(β), (l)⟩) (compFun E (multiBlockFlatIndex (![3,
          2]) ⟨(0), (m)⟩)) = 0 := fun m β l ↦ by
    rw [hE0 m]; split_ifs <;> [exact Derivation.map_one_eq_zero _; exact map_zero _]
  rw [isMultiBlockAtlas_iff]; intro α m β l; rw [multiBlockAtlasRHS_def]
  rcases (by fin_cases α <;> simp : α = 0 ∨ α = 1) with rfl | rfl
  · rw [hd0 m β l]; by_cases hβα : β = 0
    · subst hβα; rw [ite_eq_left rfl]
      split_ifs <;> simp only [hd0, smul_zero, sub_self]
    · rw [ite_eq_right hβα]
  · rw [hE1 m]; by_cases hβα : β = 1
    · subst hβα; rw [ite_eq_left rfl]
      have h0_1 : 0 < ![3, 2] 1 := by simp
      have h1_1 : 1 < ![3, 2] 1 := by simp
      have hm_cases : m = ⟨0, h0_1⟩ ∨ m = ⟨1, h1_1⟩ := by fin_cases m <;> simp
      have hl_cases : l = ⟨0, h0_1⟩ ∨ l = ⟨1, h1_1⟩ := by fin_cases l <;> simp
      have e_id (a b : Fin (![3, 2] 1)) (h : a.1 = b.1) :
          (multiBlockFlatIndex (![3, 2]) ⟨(1), (a)⟩) = (multiBlockFlatIndex (![3, 2]) ⟨(1), (b)⟩) :=
        congrArg (fun x ↦ (multiBlockFlatIndex (![3, 2]) ⟨(1), (x)⟩)) (Fin.ext h)
      have e_ne (a b : Fin (![3, 2] 1)) (h : a.1 ≠ b.1) :
          (multiBlockFlatIndex (![3, 2]) ⟨(1), (a)⟩) ≠ (multiBlockFlatIndex (![3, 2]) ⟨(1), (b)⟩) :=
        fun heq ↦ h (congrArg Fin.val (eq_of_heq (mbF_inj' heq).2))
      rcases hm_cases with rfl | rfl <;> rcases hl_cases with rfl | rfl
      · rw [ite_eq_left (by simp), dite_eq_left (by simp), hE1, hE1, coordDeriv_coordFun,
          coordDeriv_coordFun, coordDeriv_coordFun, ite_eq_left rfl,
          ite_eq_left (e_id _ _ (by simp)), ite_eq_left (e_id _ _ (by simp))]
        dsimp; norm_num
      · rw [ite_eq_right (by simp), coordDeriv_coordFun_of_ne U (e_ne _ _ (by simp))]
      · rw [ite_eq_left (by simp), dite_eq_right (by simp), hE1, coordDeriv_coordFun_of_ne U
          (e_ne _ _ (by simp)), coordDeriv_coordFun_of_ne U (e_ne _ _ (by simp))]
        dsimp; norm_num
      · rw [ite_eq_left (by simp), dite_eq_left (by simp), hE1, coordDeriv_coordFun_self,
          coordDeriv_coordFun, ite_eq_left (e_id _ _ (by simp))]
        dsimp; norm_num
    · have hne : (⟨β, l⟩ : (γ : Fin 2) × Fin (![3, 2] γ)) ≠ ⟨1, m⟩ :=
        fun h ↦ hβα (congrArg Sigma.fst h)
      rw [ite_eq_right hβα, coordDeriv_coordFun_of_ne U (mbF_ne hne).symm]

/-- Intended-domain `5`-dimensional two-block (`![3, 2]`) non-vacuity witness for
`multiBlock_dual_coordinates_theorem` on an open regular locus with a non-Euler eventual identity.
-/
theorem multiBlock_dual_nonvacuous :
    let k : Fin 2 → ℕ := ![3, 2]
    ∃ (U : Opens ((EuclideanSpace ℝ (Fin (∑ α, k α))))) (p : U) (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ
        (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ,
        EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)),
      (multiBlockFManifold k U).IsRegular (multiBlockEuler k U) ∧
        E ≠ multiBlockEuler k U ∧
        (multiBlockFManifold k U).IsEventualIdentity (multiBlockUnit k U) E ∧
        ∃ (V : Opens ((EuclideanSpace ℝ (Fin (∑ α, k α))))) (hVU : V ≤ U) (_ : (p : (EuclideanSpace
            ℝ (Fin (∑ α, k α)))) ∈ V)
          (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
              α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯))
              (hEV : (∀ (α : Fin (2)) (h0 : 0 < (k) α) (x : (V)), compFun (restrictVectorField hVU
              E) (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
          (hEV_ps : (multiBlockFManifold k V).IsPseudoeventualIdentity (multiBlockUnit k V)
            (restrictVectorField hVU E))
          (e : OpenPartialHomeomorph V ((EuclideanSpace ℝ (Fin (∑ α, k α)))))
          (w : ∀ α : Fin 2, Fin (k α) → (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯)),
          let E_V := restrictVectorField hVU E
          let v := multiBlockDualFrame hEV v₂
          let FM_dual := (multiBlockFManifold k V).dualFManifold
            (multiBlockUnit_isIdentitySection k V) hEV_ps (multiBlockInv_mul hEV)
          let E_dual : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑
              α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type
              _)⟯) := ∑ α : Fin 2, ∑ i : Fin (k α), w α i • v α i
          IsMultiBlockWeakEventualIdentity v₂ ∧ (∀ (α : Fin (2)) (h0 : 0 < (k) α), compFun (v₂)
              (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) = 0) ∧
            (∀ (α : Fin 2) (h2 : 1 < k α) (x : V), compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨1,
                h2⟩)⟩) x ≠ 0) ∧
            (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket E_V v₂
                = 0 ∧
            (∀ α i β j, (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
                (V)).bracket (v α i) (v β j) = 0) ∧
            (∀ α i β j, FM_dual.mul (v α i) (v β j) =
              if _ : α = β then
                if hij : i.1 + j.1 < k α then v α ⟨i.1 + j.1, hij⟩ else 0
              else 0) ∧
            e ∈ IsManifold.maximalAtlas ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, k α))))) ∞ V ∧
            (∀ x : V, ∀ α : Fin 2, ∀ i : Fin (k α),
              mfderiv ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ))))) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ,
                  k γ))))) e x (v α i x) =
                EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) ∧
            (∀ α α' i i', (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
                (V)).anchorDeriv (v α i) (w α' i') =
              if (⟨α, i⟩ : (β : Fin 2) × Fin (k β)) = ⟨α', i'⟩ then 1 else 0) ∧
            FM_dual.IsEulerField E_dual ∧ FM_dual.IsRegular E_dual := by
  let k : Fin 2 → ℕ := ![3, 2]
  let i00 := (multiBlockFlatIndex (k) ⟨(0), (⟨0, by decide⟩)⟩); let i10 := (multiBlockFlatIndex (k)
      ⟨(1), (⟨0, by decide⟩)⟩)
  let i11 := (multiBlockFlatIndex (k) ⟨(1), (⟨1, by decide⟩)⟩)
  let U₀ : Opens ((EuclideanSpace ℝ (Fin (∑ α, k α)))) :=
    ⟨{x : (EuclideanSpace ℝ (Fin (∑ α, k α))) | x i00 ≠ 0 ∧ x i10 ≠ 0},
      (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) i00).continuous).inter
        (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) i10).continuous)⟩
  let U : Opens ((EuclideanSpace ℝ (Fin (∑ α, k α)))) := multiBlockRegularLocus k ⊤ ⊓ U₀
  let p_val : (α : Fin 2) → Fin (k α) → ℝ := fun α i ↦
    if α = 0 then (if i.1 = 0 then 2 else if i.1 = 1 then 1 else 0) else 1
  let p_vec : (EuclideanSpace ℝ (Fin (∑ α, k α))) := WithLp.toLp 2 fun q ↦
    let ⟨α, i⟩ := (multiBlockFlatIndex k).symm q; p_val α i
  have hp_val (α : Fin 2) (i : Fin (k α)) : p_vec (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = p_val α i
      := by
    change p_val ((multiBlockFlatIndex k).symm (multiBlockFlatIndex (k) ⟨(α), (i)⟩)).1
      ((multiBlockFlatIndex k).symm (multiBlockFlatIndex (k) ⟨(α), (i)⟩)).2 = _
    rw [(multiBlockFlatIndex k).symm_apply_apply]
  have hp_reg : p_vec ∈ multiBlockRegularLocus k ⊤ :=
    (mem_multiBlockRegularLocus_iff k ⊤ ⟨p_vec, trivial⟩).2 <| (multiBlock_isRegularAt_iff k ⊤ _).2
      ⟨fun α h2 ↦ by fin_cases α <;> (change p_vec _ ≠ 0; rw [hp_val]; norm_num [p_val]),
       fun {α β} hα hβ hne h ↦ by
         fin_cases α <;> fin_cases β <;> try exact absurd rfl hne
         all_goals (change p_vec _ = p_vec _ at h; rw [hp_val, hp_val] at h
                    norm_num [p_val] at h)⟩
  let p : U := ⟨p_vec, hp_reg,
    ⟨by rw [hp_val]; norm_num [p_val], by rw [hp_val]; norm_num [p_val]⟩⟩
  let E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯) := (1 :
      (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯)) • coordField U i00 +
    coordFun U i10 • coordField U i10 + coordFun U i11 • coordField U i11
  have hcomp_E (q : Fin (∑ α, k α)) : compFun E q =
      (if q = i00 then 1 else 0) + (if q = i10 then coordFun U i10 else 0) +
        (if q = i11 then coordFun U i11 else 0) := by dsimp [E]; simp [compFun_coordField]
  have hi_ne {α β : Fin 2} {i : Fin (k α)} {j : Fin (k β)}
      (hne : (⟨α, i⟩ : (γ : Fin 2) × Fin (k γ)) ≠ ⟨β, j⟩) : (multiBlockFlatIndex (k) ⟨(α), (i)⟩) ≠
          (multiBlockFlatIndex (k) ⟨(β), (j)⟩) :=
    fun h ↦ hne ((multiBlockFlatIndex k).injective h)
  have hcomp_E00 : compFun E i00 = 1 := by
    rw [hcomp_E, ite_eq_left rfl, ite_eq_right (hi_ne (by decide)),
      ite_eq_right (hi_ne (by decide)), add_zero, add_zero]
  have hcomp_E10 : compFun E i10 = coordFun U i10 := by
    rw [hcomp_E, ite_eq_right (hi_ne (by decide)), ite_eq_left rfl,
      ite_eq_right (hi_ne (by decide)), zero_add, add_zero]
  have hE_inv : (∀ (α : Fin (2)) (h0 : 0 < (k) α) (x : (U)), compFun (E) (multiBlockFlatIndex (k)
      ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0) := fun α h0 x ↦ by
    fin_cases α
    · change compFun E i00 x ≠ 0; rw [hcomp_E00]; exact one_ne_zero
    · change compFun E i10 x ≠ 0; rw [hcomp_E10, coordFun_apply]; exact x.2.2.2
  have hEv : (multiBlockFManifold k U).IsEventualIdentity (multiBlockUnit k U) E :=
    (multiBlock_isEventualIdentity_iff_atlas k U E).2
      ⟨nonvacuous_5d_atlas E i00 i10 i11 rfl rfl rfl hcomp_E, hE_inv⟩
  have hReg_eu : (multiBlockFManifold k U).IsRegular (multiBlockEuler k U) :=
    (FManifold.isRegular_iff _ _).2 fun x ↦ (multiBlock_isRegularAt_iff k U x).2 <|
      (multiBlock_isRegularAt_iff k ⊤ ⟨(x : _), trivial⟩).1
        ((mem_multiBlockRegularLocus_iff k ⊤ ⟨(x : _), trivial⟩).1 x.2.1)
  have hne : E ≠ multiBlockEuler k U := fun h ↦ by
    have hp0 := congrArg (fun X ↦ compFun X i00 p) h
    rw [hcomp_E00, compFun_multiBlockEuler, coordFun_apply] at hp0
    have hval : p_vec i00 = 2 := hp_val 0 ⟨0, by decide⟩
    change (1 : ℝ) = p_vec i00 at hp0; linarith
  obtain ⟨V, hVU, hpV, v₂, hEV, hEV_ps, e, w, hv₂w, hv₂0, hv₂1, hcomm, -, -, hbr, -, hmul,
    he_mem, -, -, hmfd, had, hEuler, hReg, -⟩ := multiBlock_dual_coordinates_theorem p hEv
  exact ⟨U, p, E, hReg_eu, hne, hEv, V, hVU, hpV, v₂, hEV, hEV_ps, e, w, hv₂w, hv₂0, hv₂1, hcomm,
    fun α i β j ↦ (hbr α i β j).1, hmul, he_mem, hmfd, had, hEuler, hReg⟩

end DualCoordinates

end Papers.arxiv_2407_06368
