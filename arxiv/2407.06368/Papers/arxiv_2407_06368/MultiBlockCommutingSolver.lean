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


public import Papers.arxiv_2407_06368.MultiBlockDualFrame
public import Papers.arxiv_2407_06368.SingleBlockCommutingSolver

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Multi-Block Commutation PDEs, Theorem 3.10, and Constructive Local Solver

Blockwise coordinate PDE characterization of `[E, v₂] = 0`, pairwise Lie
bracket vanishing for the entire multi-block dual Krylov frame (Theorem 3.10), and constructive
local smooth existence of a commuting weak-eventual identity `v₂` via convex block-product
decoupling and single-block planar-transport integration under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_06368.multiBlock_bracket_v2_eq_zero_iff`,
  `Papers.arxiv_2407_06368.multiBlock_bracket_v2_comm12`:
  blockwise decoupling and coordinate PDE system for `[E, v₂] = 0`.
* `Papers.arxiv_2407_06368.multiBlockDualFrame_commute`:
  Theorem 3.10 pairwise commutativity of `{v_{i(α)}}`.
* `Papers.arxiv_2407_06368.exists_local_commuting_multiBlock_v2`:
  constructive local smooth existence of a commuting weak-eventual identity `v₂` on an open
  neighborhood of any point where each block lead component `E^{0(α)}` is nonzero.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 3.2 (lines 1033–1044):
  commutation PDE and Theorem 3.10.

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

/-! ### 5. Commutation PDEs (`comm12_gen`), Theorem 3.10, Constructive Local `v₂` -/

section CommutationAndCoordinates

variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}

/-- Restriction along `V ≤ U` preserves `IsMultiBlockWeakEventualIdentity`. -/
theorem IsMultiBlockWeakEventualIdentity.restrict {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k
    α))))}
    (hVU : V ≤ U) {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑
        α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)}
        (hE : IsMultiBlockWeakEventualIdentity E) :
    IsMultiBlockWeakEventualIdentity (restrictVectorField hVU E) :=
  (isMultiBlockWeakEventualIdentity_iff_atlas _).2
    (((isMultiBlockWeakEventualIdentity_iff_atlas E).1 hE).restrict hVU)

/-- Restriction commutes with `multiBlockFManifold` multiplication. -/
theorem restrictVectorField_multiBlock_mul {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}
    (hVU : V ≤ U) (X Y : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin
        (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type
        _)⟯)) :
    restrictVectorField hVU ((multiBlockFManifold k U).mul X Y) =
      (multiBlockFManifold k V).mul (restrictVectorField hVU X) (restrictVectorField hVU Y) := by
  rw [coordSection_ext_iff]; intro p; obtain ⟨⟨α, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  simp only [compFun_restrictVectorField, compFun_multiBlock_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> simp

/-- Restriction preserves `multiBlockUnit`. -/
theorem restrictVectorField_multiBlockUnit {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}
    (hVU : V ≤ U) : restrictVectorField hVU (multiBlockUnit k U) = multiBlockUnit k V := by
  rw [coordSection_ext_iff]; intro p; obtain ⟨⟨α, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  simp

private theorem multiBlockSliceField_zero (x₀ : U) (α : Fin r) :
    multiBlockSliceField k U x₀ α 0 = 0 := by rw [coordSection_ext_iff]; intro i; ext y; simp

@[simp]
private theorem multiBlockPart_zero (α : Fin r) : multiBlockPart (k := k) (U := U) α 0 = 0 := by
  rw [coordSection_ext_iff]; intro p; obtain ⟨⟨β, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  rw [compFun_zero]
  by_cases hβα : β = α
  · subst hβα; rw [compFun_multiBlockPart_same, compFun_zero]
  · exact compFun_multiBlockPart_of_ne hβα _ m

private theorem multiBlockSliceField_bracket (x₀ : U) (α : Fin r) {X Y : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace
    ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ,
    EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)}
    (hX : IsMultiBlockAtlas X) (hY : IsMultiBlockAtlas Y) :
    multiBlockSliceField k U x₀ α ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
        α))))) (U)).bracket X Y) =
      (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α))))) (multiBlockSliceOpen k U x₀
          α)).bracket
        (multiBlockSliceField k U x₀ α X) (multiBlockSliceField k U x₀ α Y) := by
  rw [coordSection_ext_iff]; intro m; ext y
  rw [compFun_multiBlockSliceField_apply, compFun_bracket, compFun_bracket,
    ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_sum, Finset.sum_apply,
    ← (multiBlockFlatIndex k).sum_comp, Fintype.sum_sigma]
  refine (Finset.sum_eq_single α
    (fun β _ hβα ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
        ContMDiffMap.coe_mul, Pi.mul_apply, hY.coordDeriv_eq_zero_of_ne m l hβα,
        hX.coordDeriv_eq_zero_of_ne m l hβα, ContMDiffMap.coe_zero, Pi.zero_apply,
        mul_zero, mul_zero, sub_self])
    (fun hα ↦ absurd (Finset.mem_univ α) hα)).trans (Finset.sum_congr rfl fun l _ ↦ by
      simp only [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
        compFun_multiBlockSliceField_apply, coordDeriv_compFun_multiBlockSliceField])

private theorem bracket_multiBlockPart_eq {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE_at : IsMultiBlockAtlas E)
    (hv₂_at : IsMultiBlockAtlas v₂) (α : Fin r) :
    (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket (multiBlockPart
        α E) (multiBlockPart α v₂) =
      multiBlockPart α ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
          (U)).bracket E v₂) := by
  rw [coordSection_ext_iff]; intro p; obtain ⟨⟨γ, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  by_cases hγα : γ = α
  · subst hγα; rw [compFun_multiBlockPart_same, compFun_bracket, compFun_bracket,
      ← (multiBlockFlatIndex k).sum_comp, Fintype.sum_sigma,
      ← (multiBlockFlatIndex k).sum_comp, Fintype.sum_sigma]
    rw [Finset.sum_eq_single γ
      (fun β _ hβ ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [compFun_multiBlockPart_of_ne hβ, compFun_multiBlockPart_of_ne hβ, zero_mul, zero_mul,
          sub_self]) (fun h ↦ absurd (Finset.mem_univ γ) h),
      Finset.sum_eq_single γ
        (fun β _ hβ ↦ Finset.sum_eq_zero fun l _ ↦ by
          rw [hv₂_at.coordDeriv_eq_zero_of_ne m l hβ, hE_at.coordDeriv_eq_zero_of_ne m l hβ,
            mul_zero, mul_zero, sub_self]) (fun h ↦ absurd (Finset.mem_univ γ) h)]
    simp [compFun_multiBlockPart_same]
  · rw [compFun_multiBlockPart_of_ne hγα, compFun_bracket, ← (multiBlockFlatIndex k).sum_comp,
      Fintype.sum_sigma]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [compFun_multiBlockPart_of_ne hγα, compFun_multiBlockPart_of_ne hγα, map_zero,
        mul_zero, mul_zero, sub_self]

private theorem bracket_multiBlockPart_of_ne {X Y : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (hX : IsMultiBlockAtlas X)
    (hY : IsMultiBlockAtlas Y) {α β : Fin r} (hβα : β ≠ α) :
    (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket (multiBlockPart
        α X) (multiBlockPart β Y) = 0 := by
  rw [coordSection_ext_iff]; intro p; obtain ⟨⟨γ, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  rw [compFun_zero, compFun_bracket, ← (multiBlockFlatIndex k).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun δ _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hδα : δ = α
  · subst hδα
    have h0 : coordDeriv (multiBlockFlatIndex (k) ⟨(δ), (l)⟩) (compFun (multiBlockPart β Y)
        (multiBlockFlatIndex (k) ⟨(γ), (m)⟩)) = 0 := by
      by_cases hγβ : γ = β
      · subst hγβ; rw [compFun_multiBlockPart_same, hY.coordDeriv_eq_zero_of_ne m l hβα.symm]
      · rw [compFun_multiBlockPart_of_ne hγβ, map_zero]
    rw [h0, compFun_multiBlockPart_of_ne hβα.symm, mul_zero, zero_mul, sub_self]
  · have h0 : coordDeriv (multiBlockFlatIndex (k) ⟨(δ), (l)⟩) (compFun (multiBlockPart α X)
      (multiBlockFlatIndex (k) ⟨(γ), (m)⟩)) = 0 := by
      by_cases hγα : γ = α
      · subst hγα; rw [compFun_multiBlockPart_same, hX.coordDeriv_eq_zero_of_ne m l hδα]
      · rw [compFun_multiBlockPart_of_ne hγα, map_zero]
    rw [h0, compFun_multiBlockPart_of_ne hδα, mul_zero, zero_mul, sub_self]

private theorem slice_bracket_pt_eq {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (x₀ : U) (α : Fin r) (h0 : 0 < k α)
    (m : Fin (k α)) (y : multiBlockSliceOpen k U x₀ α) :
    (compFun (multiBlockSliceField k U x₀ α E) ⟨0, h0⟩ *
        coordDeriv ⟨0, h0⟩ (compFun (multiBlockSliceField k U x₀ α v₂) m) +
      ∑ l : Fin (k α), (if 1 ≤ l.1 ∧ l.1 ≤ m.1 then
        compFun (multiBlockSliceField k U x₀ α E) l *
            coordDeriv l (compFun (multiBlockSliceField k U x₀ α v₂) m) -
          compFun (multiBlockSliceField k U x₀ α v₂) l *
            coordDeriv l (compFun (multiBlockSliceField k U x₀ α E) m)
        else 0)) y =
    (compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) *
        coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) (compFun v₂ (multiBlockFlatIndex (k)
            ⟨(α), (m)⟩)) +
      ∑ l : Fin (k α), (if 1 ≤ l.1 ∧ l.1 ≤ m.1 then
        compFun E (multiBlockFlatIndex (k) ⟨(α), (l)⟩) * coordDeriv (multiBlockFlatIndex (k) ⟨(α),
            (l)⟩) (compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (m)⟩)) -
          compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (l)⟩) * coordDeriv (multiBlockFlatIndex (k)
              ⟨(α), (l)⟩) (compFun E (multiBlockFlatIndex (k) ⟨(α), (m)⟩))
        else 0)) (multiBlockSliceMap k U x₀ α y) := by
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_sum, Pi.add_apply,
    Pi.mul_apply, Finset.sum_apply]; congr 1
  · rw [compFun_multiBlockSliceField_apply, coordDeriv_compFun_multiBlockSliceField]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs
    · simp only [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
        compFun_multiBlockSliceField_apply, coordDeriv_compFun_multiBlockSliceField]
    · rfl

/-- **Multi-block commutation PDE characterization**: under `IsMultiBlockAtlas E`,
`IsMultiBlockAtlas v₂`, and `v₂^{α,0} = 0`, full commutation `[E, v₂] = 0` is equivalent to
blockwise commutation `[v_{1(α)}, v_{2(α)}] = 0` for all `α`, and to the explicit coordinate PDE
system in every block. -/
theorem multiBlock_bracket_v2_eq_zero_iff {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE_at : IsMultiBlockAtlas E)
    (hv₂_at : IsMultiBlockAtlas v₂) (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂)
        (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) = 0)) :
    (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket E v₂ = 0 ↔
      (∀ α : Fin r, (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket
          (multiBlockPart α E) (multiBlockPart α v₂) = 0) ∧
      ∀ (α : Fin r) (h0 : 0 < k α) (m : Fin (k α)), 1 ≤ m.1 →
        compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) * coordDeriv (multiBlockFlatIndex (k)
            ⟨(α), (⟨0, h0⟩)⟩) (compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (m)⟩)) +
          ∑ l : Fin (k α), (if 1 ≤ l.1 ∧ l.1 ≤ m.1 then
            compFun E (multiBlockFlatIndex (k) ⟨(α), (l)⟩) * coordDeriv (multiBlockFlatIndex (k)
                ⟨(α), (l)⟩) (compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (m)⟩)) -
              compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (l)⟩) * coordDeriv (multiBlockFlatIndex (k)
                  ⟨(α), (l)⟩) (compFun E (multiBlockFlatIndex (k) ⟨(α), (m)⟩))
            else 0) = 0 := by
  have hslice_br : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket
      E v₂ = 0 ↔
      ∀ (x₀ : U) (α : Fin r), (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α)))))
        (multiBlockSliceOpen k U x₀ α)).bracket (multiBlockSliceField k U x₀ α E)
        (multiBlockSliceField k U x₀ α v₂) = 0 := by
    refine ⟨fun h x₀ α ↦ ?_, fun h ↦ ?_⟩
    · rw [← multiBlockSliceField_bracket x₀ α hE_at hv₂_at, h, multiBlockSliceField_zero]
    · rw [coordSection_ext_iff]; intro p
      obtain ⟨⟨α, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p; ext x₀
      rw [compFun_slice_basepoint _ x₀ α m, multiBlockSliceField_bracket x₀ α hE_at hv₂_at,
        h x₀ α, compFun_zero, ContMDiffMap.coe_zero, Pi.zero_apply, compFun_zero,
        ContMDiffMap.coe_zero, Pi.zero_apply]
  have hE_s (x₀ : U) (α : Fin r) := ((isMultiBlockAtlas_iff_slice E).1 hE_at).2 x₀ α
  have hv₂_s (x₀ : U) (α : Fin r) := ((isMultiBlockAtlas_iff_slice v₂).1 hv₂_at).2 x₀ α
  refine ⟨fun h ↦ ⟨fun α ↦ ?_, fun α h0 m hm ↦ ?_⟩, fun ⟨hpart, _⟩ ↦ ?_⟩
  · rw [bracket_multiBlockPart_eq hE_at hv₂_at, h, multiBlockPart_zero]
  · ext x₀
    have hs := congrArg (· (multiBlockSliceBasepoint k U x₀ α))
      ((singleBlock_bracket_v2_eq_zero_iff h0 (hE_s x₀ α) (hv₂_s x₀ α)
        (slice_v2_zero hv₂0 x₀ α h0)).1 (hslice_br.1 h x₀ α) m hm)
    rwa [slice_bracket_pt_eq x₀ α h0 m, multiBlockSliceMap_basepoint] at hs
  · have hsum_l : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket E
      v₂ =
        ∑ α : Fin r, (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
            (U)).bracket (multiBlockPart α E) v₂ := by
      conv_lhs => rw [← sum_multiBlockPart E]
      rw [(LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket_swap,
          map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
          (k) α))))) (U)).bracket_swap _ _).symm
    rw [hsum_l]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    conv_lhs => rw [← sum_multiBlockPart v₂]; rw [map_sum]
    exact (Finset.sum_eq_single α
      (fun β _ hβα ↦ bracket_multiBlockPart_of_ne hE_at hv₂_at hβα)
      (fun hα ↦ absurd (Finset.mem_univ α) hα)).trans (hpart α)

/-- Explicit coordinate PDE formula for `∂_{α,0} (v₂^{α,m})` at every point `x : U` when
`E^{α,0}` vanishes nowhere and `[E, v₂] = 0`. -/
theorem multiBlock_bracket_v2_comm12 {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hE_at : IsMultiBlockAtlas E) (hv₂_at : IsMultiBlockAtlas v₂) (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 <
        (k) α), compFun (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) = 0))
    (hcomm : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket E v₂ =
        0) (α : Fin r) (h0 : 0 < k α) (m : Fin (k α))
    (hm : 1 ≤ m.1) (x : U) :
    coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) (compFun v₂ (multiBlockFlatIndex (k) ⟨(α),
        (m)⟩)) x =
      -(compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x)⁻¹ *
        (∑ l : Fin (k α), (if 1 ≤ l.1 ∧ l.1 ≤ m.1 then
          compFun E (multiBlockFlatIndex (k) ⟨(α), (l)⟩) * coordDeriv (multiBlockFlatIndex (k) ⟨(α),
              (l)⟩) (compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (m)⟩)) -
            compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (l)⟩) * coordDeriv (multiBlockFlatIndex (k)
                ⟨(α), (l)⟩) (compFun E (multiBlockFlatIndex (k) ⟨(α), (m)⟩))
          else 0)) x := by
  have hx := congrArg (· x)
    (((multiBlock_bracket_v2_eq_zero_iff hE_at hv₂_at hv₂0).1 hcomm).2 α h0 m hm)
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_zero, Pi.add_apply,
    Pi.mul_apply, Pi.zero_apply] at hx
  calc coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) (compFun v₂ (multiBlockFlatIndex (k)
      ⟨(α), (m)⟩)) x
    _ = (compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x)⁻¹ *
          (compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x *
            coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) (compFun v₂ (multiBlockFlatIndex
                (k) ⟨(α), (m)⟩)) x) := by
        rw [← mul_assoc, inv_mul_cancel₀ (hE α h0 x), one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_left hx, mul_neg, neg_mul]

/-- Under `IsMultiBlockWeakEventualIdentity E`, `IsMultiBlockWeakEventualIdentity v₂`, and
`[E, v₂] = 0`, all multi-block dual Krylov vector fields `{v_{i(α)}}` pairwise commute in both
`LieAlgebroid.tangent.bracket` and pointwise `VectorField.mlieBracket`. -/
theorem multiBlockDualFrame_commute {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hEw : IsMultiBlockWeakEventualIdentity E) (hv₂w : IsMultiBlockWeakEventualIdentity v₂)
    (hcomm : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket E v₂ =
        0)
    (α : Fin r) (i : Fin (k α)) (β : Fin r) (j : Fin (k β)) :
    (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket
        (multiBlockDualFrame hE v₂ α i) (multiBlockDualFrame hE v₂ β j) = 0 ∧
      VectorField.mlieBracket ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ γ, k γ)))))
        (multiBlockDualFrame hE v₂ α i) (multiBlockDualFrame hE v₂ β j) = 0 := by
  have hbr : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket
      (multiBlockDualFrame hE v₂ α i)
      (multiBlockDualFrame hE v₂ β j) = 0 := by
    by_cases hαβ : α = β
    · subst hαβ; have hE_at := (isMultiBlockWeakEventualIdentity_iff_atlas E).1 hEw
      have hv₂_at := (isMultiBlockWeakEventualIdentity_iff_atlas v₂).1 hv₂w
      have h0 : 0 < k α := Nat.zero_lt_of_lt i.2
      rw [coordSection_ext_iff]; intro p
      obtain ⟨⟨γ, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
      rw [compFun_zero]
      by_cases hγα : γ = α
      · subst hγα; ext x₀
        rw [compFun_slice_basepoint _ x₀ γ m, multiBlockSliceField_bracket x₀ γ
          (multiBlockDualFrame_isMultiBlockAtlas hE hEw hv₂w γ i)
          (multiBlockDualFrame_isMultiBlockAtlas hE hEw hv₂w γ j),
          multiBlockSliceField_multiBlockDualFrame hE v₂ x₀ γ h0 i,
          multiBlockSliceField_multiBlockDualFrame hE v₂ x₀ γ h0 j]
        have hEw_s : IsSingleBlockWeakEventualIdentity (multiBlockSliceField k U x₀ γ E) :=
          (isSingleBlockWeakEventualIdentity_iff _).2 <|
            (singleBlock_isPseudoeventualIdentity_iff_atlas _ _).2 <|
              ((isMultiBlockAtlas_iff_slice E).1 hE_at).2 x₀ γ
        have hv₂w_s : IsSingleBlockWeakEventualIdentity (multiBlockSliceField k U x₀ γ v₂) :=
          (isSingleBlockWeakEventualIdentity_iff _).2 <|
            (singleBlock_isPseudoeventualIdentity_iff_atlas _ _).2 <|
              ((isMultiBlockAtlas_iff_slice v₂).1 hv₂_at).2 x₀ γ
        have hcomm_s : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k γ)))))
              (multiBlockSliceOpen k U x₀ γ)).bracket (multiBlockSliceField k U x₀ γ E)
              (multiBlockSliceField k U x₀ γ v₂) = 0 := by
          rw [← multiBlockSliceField_bracket x₀ γ hE_at hv₂_at, hcomm, multiBlockSliceField_zero]
        rw [(singleBlockDualFrame_commute h0 (multiBlockSliceField_lead_ne_zero hE x₀ γ h0)
          hEw_s hv₂w_s hcomm_s i j).1, compFun_zero, ContMDiffMap.coe_zero, Pi.zero_apply,
          ContMDiffMap.coe_zero, Pi.zero_apply]
      · rw [compFun_bracket, ← (multiBlockFlatIndex k).sum_comp, Fintype.sum_sigma]
        refine Finset.sum_eq_zero fun δ _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hδα : δ = α
        · subst hδα; rw [compFun_multiBlockDualFrame_of_ne hE v₂ hγα i m,
            compFun_multiBlockDualFrame_of_ne hE v₂ hγα j m,
            map_zero, mul_zero, mul_zero, sub_self]
        · rw [compFun_multiBlockDualFrame_of_ne hE v₂ hδα i l,
            compFun_multiBlockDualFrame_of_ne hE v₂ hδα j l, zero_mul, zero_mul, sub_self]
    · rw [← multiBlockPart_multiBlockDualFrame_same hE v₂ α i,
        ← multiBlockPart_multiBlockDualFrame_same hE v₂ β j]
      exact bracket_multiBlockPart_of_ne (multiBlockDualFrame_isMultiBlockAtlas hE hEw hv₂w α i)
        (multiBlockDualFrame_isMultiBlockAtlas hE hEw hv₂w β j) (Ne.symm hαβ)
  exact ⟨hbr, funext fun x ↦ by rw [← LieAlgebroid.tangent_bracket_apply, hbr]; rfl⟩


private def multiBlockProjCLM' (k : Fin r → ℕ) (α : Fin r) :
    (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β))) →L[ℝ] (EuclideanSpace ℝ (Fin (k α))) :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun z ↦ WithLp.toLp 2 fun i ↦ z (multiBlockFlatIndex (k) ⟨(α), (i)⟩), fun _ _ ↦ rfl⟩, fun _ _
        ↦ rfl⟩

private theorem multiBlockProjCLM'_apply (k : Fin r → ℕ) (α : Fin r)
    (z : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))) (i : Fin (k α)) :
    multiBlockProjCLM' k α z i = z (multiBlockFlatIndex (k) ⟨(α), (i)⟩) := rfl

private theorem coe_multiBlockSliceBasepoint_eq (x₀ : U) (α : Fin r) :
    (multiBlockSliceBasepoint k U x₀ α : (EuclideanSpace ℝ (Fin (k α)))) =
      multiBlockProjCLM' k α (x₀ : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))) := by
  ext i; rw [multiBlockProjCLM'_apply, ← multiBlockUpdateBlock_apply_same k (x₀ : _) α
    (multiBlockSliceBasepoint k U x₀ α : (EuclideanSpace ℝ (Fin (k α)))) i,
    ← coe_multiBlockSliceMap_apply, multiBlockSliceMap_basepoint]

private def mbProdBox (k : Fin r → ℕ) (W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α))))) :
    Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α)))) :=
  ⟨⋂ α : Fin r, multiBlockProjCLM' k α ⁻¹' (W α : Set _),
    isOpen_iInter_of_finite fun α ↦ (W α).isOpen.preimage (multiBlockProjCLM' k α).continuous⟩

private def mbBoxProj {k : Fin r → ℕ} {W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α))))} (α :
    Fin r) :
    C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ β, k β)))), mbProdBox k W; (𝓘(ℝ, EuclideanSpace ℝ (Fin (k
        α)))), W α⟯ :=
  ⟨fun z ↦ ⟨multiBlockProjCLM' k α (z : (EuclideanSpace ℝ (Fin (∑ β, k β)))), Set.mem_iInter.1 z.2
      α⟩,
    (TauCeti.ContMDiff.subtypeVal_comp_iff (W α) _).1 <|
      (multiBlockProjCLM' k α).contMDiff.comp contMDiff_subtype_val⟩

private theorem coordDeriv_comp_mbBoxProj {k : Fin r → ℕ} {W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ
    (Fin (k α))))}
    (α : Fin r) (f : C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (k α)))), W α; ℝ⟯) (β : Fin r) (l : Fin (k β))
        :
    coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) (f.comp (mbBoxProj α)) =
      if hβα : β = α then (coordDeriv (hβα ▸ l) f).comp (mbBoxProj α) else 0 := by
  ext z; classical
  let G : (EuclideanSpace ℝ (Fin (k α))) → ℝ := fun y ↦ if hy : y ∈ W α then f ⟨y, hy⟩ else 0
  have hG_eq : G ∘ (Subtype.val : W α → _) = f := funext fun y ↦ dite_eq_left y.2
  have hG_cd : ContDiffAt ℝ ∞ G (mbBoxProj α z : (EuclideanSpace ℝ (Fin (k α)))) :=
    contMDiffAt_iff_contDiffAt.1 <| contMDiffAt_subtype_iff.1 <| by
      change ContMDiffAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α))))) 𝓘(ℝ) ∞ (G ∘ Subtype.val) (mbBoxProj
          α z)
      rw [hG_eq]; exact f.contMDiff.contMDiffAt
  have hcomp_eq : ((G ∘ multiBlockProjCLM' k α) ∘ (Subtype.val : mbProdBox k W → _)) =ᶠ[𝓝 z]
      f.comp (mbBoxProj α) := Filter.EventuallyEq.of_eq <| funext fun w ↦ by
    change (if h : _ then f ⟨_, h⟩ else 0) = f (mbBoxProj α w)
    exact dite_eq_left (Set.mem_iInter.1 w.2 α)
  have hfd : HasFDerivAt (G ∘ multiBlockProjCLM' k α)
      ((fderiv ℝ G (mbBoxProj α z : (EuclideanSpace ℝ (Fin (k α))))).comp (multiBlockProjCLM' k α))
      (z : (EuclideanSpace ℝ (Fin (∑ γ, k γ)))) :=
    (hG_cd.differentiableAt (by simp)).hasFDerivAt.comp (z : (EuclideanSpace ℝ (Fin (∑ γ, k γ))))
      ((multiBlockProjCLM' k α).hasFDerivAt (x := (z : (EuclideanSpace ℝ (Fin (∑ γ, k γ))))))
  rw [coordDeriv_apply_of_eventuallyEq (multiBlockFlatIndex (k) ⟨(β), (l)⟩) (f.comp (mbBoxProj α))
      hcomp_eq, hfd.fderiv,
    ContinuousLinearMap.comp_apply]
  have hproj_b : multiBlockProjCLM' k α
      (EuclideanSpace.basisFun (Fin (∑ γ, k γ)) ℝ (multiBlockFlatIndex (k) ⟨(β), (l)⟩)) =
      if hβα : β = α then EuclideanSpace.basisFun (Fin (k α)) ℝ (hβα ▸ l) else 0 := by
    ext i; rw [multiBlockProjCLM'_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    by_cases hβα : β = α
    · subst hβα; rw [dite_eq_left rfl, EuclideanSpace.basisFun_apply, PiLp.single_apply]
      by_cases hil : i = l
      · subst hil; simp
      · rw [ite_eq_right fun h ↦ hil (eq_of_heq (mbF_inj' h).2), ite_eq_right hil]
    · rw [dite_eq_right hβα, PiLp.zero_apply, ite_eq_right fun h ↦ hβα (mbF_inj' h).1.symm]
  rw [hproj_b]; split_ifs with hβα
  · subst hβα; rw [ContMDiffMap.comp_apply,
      coordDeriv_apply_of_eventuallyEq l f (Filter.EventuallyEq.of_eq hG_eq)]
  · rw [map_zero]; rfl

private theorem coordDeriv_mb_pullback {W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α))))}
    (α : Fin r) (f : C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (k α)))), W α; ℝ⟯) (l : Fin (k α)) (z :
        mbProdBox k W) :
    coordDeriv (multiBlockFlatIndex (k) ⟨(α), (l)⟩) (f.comp (mbBoxProj α)) z = coordDeriv l f
        (mbBoxProj α z) := by
  rw [coordDeriv_comp_mbBoxProj, dite_eq_left rfl]; rfl

private def mbProdPullback {W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α))))}
    (v₂_s : ∀ α : Fin r, Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (k α)))); (EuclideanSpace ℝ (Fin (k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α))))) : W α → Type _)⟯) : (Cₛ^∞⟮(𝓘(ℝ,
          EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
          (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (mbProdBox k W) → Type _)⟯)
          :=
  ∑ α : Fin r, ∑ m : Fin (k α),
    ((compFun (v₂_s α) m).comp (mbBoxProj α)) • coordField (mbProdBox k W) (multiBlockFlatIndex (k)
        ⟨(α), (m)⟩)

private theorem compFun_mbProdPullback {W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α))))}
    (v₂_s : ∀ α : Fin r, Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (k α)))); (EuclideanSpace ℝ (Fin (k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α))))) : W α → Type _)⟯)
    (α : Fin r) (m : Fin (k α)) :
    compFun (mbProdPullback v₂_s) (multiBlockFlatIndex (k) ⟨(α), (m)⟩) = (compFun (v₂_s α) m).comp
        (mbBoxProj α) := by
  dsimp [mbProdPullback]; rw [compFun_sum]
  have h1 : ∀ β ∈ (Finset.univ : Finset (Fin r)), β ≠ α →
      compFun (∑ j : Fin (k β), ((compFun (v₂_s β) j).comp (mbBoxProj β)) •
        coordField (mbProdBox k W) (multiBlockFlatIndex (k) ⟨(β), (j)⟩)) (multiBlockFlatIndex (k)
            ⟨(α), (m)⟩) = 0 := fun β _ hβα ↦ by
    rw [compFun_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [compFun_smul,
        compFun_coordField_of_ne (mbProdBox k W) (fun h ↦ hβα (mbF_inj' h).1.symm), mul_zero]
  refine (Finset.sum_eq_single α h1 (fun hα ↦ absurd (Finset.mem_univ α) hα)).trans ?_
  rw [compFun_sum]
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin (k α))), j ≠ m →
      compFun (((compFun (v₂_s α) j).comp (mbBoxProj α)) •
        coordField (mbProdBox k W) (multiBlockFlatIndex (k) ⟨(α), (j)⟩)) (multiBlockFlatIndex (k)
            ⟨(α), (m)⟩) = 0 := fun j _ hj ↦ by
    rw [compFun_smul,
      compFun_coordField_of_ne (mbProdBox k W) (fun h ↦ hj (eq_of_heq (mbF_inj' h).2).symm),
      mul_zero]
  exact (Finset.sum_eq_single m h2 (fun hm ↦ absurd (Finset.mem_univ m) hm)).trans (by simp)

private theorem mem_prodBox_updateBlock (p : U) (W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k
    α)))))
    (hW_mem : ∀ α : Fin r, multiBlockProjCLM' k α (p : (EuclideanSpace ℝ (Fin (∑ β, k β)))) ∈ W α)
    (α : Fin r) (z : mbProdBox k W) :
    multiBlockUpdateBlock k (p : _) α (multiBlockProjCLM' k α (z : _)) ∈ mbProdBox k W := by
  refine Set.mem_iInter.2 fun β ↦ ?_
  change multiBlockProjCLM' k β
    (multiBlockUpdateBlock k (p : _) α (multiBlockProjCLM' k α (z : _))) ∈ W β
  by_cases hβα : β = α
  · subst hβα
    rw [show multiBlockProjCLM' k β (multiBlockUpdateBlock k (p : _) β (multiBlockProjCLM' k β
      (z : _))) = multiBlockProjCLM' k β (z : _) from
        by ext i; exact multiBlockUpdateBlock_apply_same k (p : _) β _ i]
    exact Set.mem_iInter.1 z.2 β
  · rw [show multiBlockProjCLM' k β (multiBlockUpdateBlock k (p : _) α (multiBlockProjCLM' k α
      (z : _))) = multiBlockProjCLM' k β (p : _) from
        by ext i; exact multiBlockUpdateBlock_apply_ne k (p : _) hβα _ i]
    exact hW_mem β

private theorem multiBlock_eq_slice_on_prodBox (p : U)
    (W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α)))))
    (hW_mem : ∀ α : Fin r, multiBlockProjCLM' k α (p : (EuclideanSpace ℝ (Fin (∑ β, k β)))) ∈ W α)
    (hW_conv : ∀ α : Fin r, Convex ℝ (W α : Set ((EuclideanSpace ℝ (Fin (k α))))))
    (hV_sub : mbProdBox k W ≤ U) {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
        (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
        α))))) : (U) → Type _)⟯)} (hE_at : IsMultiBlockAtlas E)
    (α : Fin r) (m : Fin (k α)) (z : mbProdBox k W) :
    compFun E (multiBlockFlatIndex (k) ⟨(α), (m)⟩) (Opens.inclusion hV_sub z) =
      compFun (multiBlockSliceField k U p α E) m
        ⟨multiBlockProjCLM' k α (z : (EuclideanSpace ℝ (Fin (∑ β, k β)))),
          (mem_multiBlockSliceOpen_iff k U p α _).2
            (hV_sub (mem_prodBox_updateBlock p W hW_mem α z))⟩ := by
  classical
  let V := mbProdBox k W
  let w₀ := multiBlockUpdateBlock k (p : _) α (multiBlockProjCLM' k α (z : _))
  have hw₀_V : w₀ ∈ V := mem_prodBox_updateBlock p W hW_mem α z
  have hV_conv : Convex ℝ (V : Set ((EuclideanSpace ℝ (Fin (∑ β, k β))))) :=
    convex_iInter fun β ↦ (hW_conv β).linear_preimage (multiBlockProjCLM' k β).toLinearMap
  let fV : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (V); ℝ⟯) := restrictSmoothFun hV_sub
      (compFun E (multiBlockFlatIndex (k) ⟨(α), (m)⟩))
  let F : (EuclideanSpace ℝ (Fin (∑ β, k β))) → ℝ := fun y ↦ if hy : y ∈ V then fV ⟨y, hy⟩ else 0
  have hF_eq : F ∘ (Subtype.val : V → _) = fV := funext fun y ↦ dite_eq_left y.2
  let φ : ℝ → ℝ := fun t ↦ F (AffineMap.lineMap w₀ (z : (EuclideanSpace ℝ (Fin (∑ β, k β)))) t)
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t := fun t ht ↦ by
    let y_pt : V := ⟨AffineMap.lineMap w₀ (z : (EuclideanSpace ℝ (Fin (∑ β, k β)))) t,
      hV_conv.lineMap_mem hw₀_V z.2 ht⟩
    have hF_cd : ContDiffAt ℝ ∞ F (y_pt : _) := contMDiffAt_iff_contDiffAt.1 <|
      contMDiffAt_subtype_iff.1 <| by
        change ContMDiffAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ β, k β))))) 𝓘(ℝ) ∞ (F ∘ Subtype.val) y_pt
        rw [hF_eq]; exact fV.contMDiff.contMDiffAt
    have hline : HasDerivAt (fun s : ℝ ↦ AffineMap.lineMap w₀ (z : (EuclideanSpace ℝ (Fin (∑ β, k
        β)))) s)
        ((z : (EuclideanSpace ℝ (Fin (∑ β, k β)))) - w₀) t := by
      rw [show (fun s : ℝ ↦ AffineMap.lineMap w₀ (z : (EuclideanSpace ℝ (Fin (∑ β, k β)))) s) =
          fun s ↦ s • ((z : (EuclideanSpace ℝ (Fin (∑ β, k β)))) - w₀) + w₀ by
        ext s q; simp [AffineMap.lineMap_apply_module, smul_sub]; ring]
      simpa using ((hasDerivAt_id t).smul_const ((z : _) - w₀)).add_const w₀
    have hcomp := (hF_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline
    have hd0 : fderiv ℝ F (y_pt : (EuclideanSpace ℝ (Fin (∑ β, k β)))) ((z : (EuclideanSpace ℝ (Fin
        (∑ β, k β)))) - w₀) = 0 := by
      rw [← (EuclideanSpace.basisFun (Fin (∑ β, k β)) ℝ).sum_repr ((z : _) - w₀), map_sum]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      obtain ⟨⟨β, l⟩, rfl⟩ := (multiBlockFlatIndex k).surjective q
      rw [map_smul, EuclideanSpace.basisFun_repr]
      by_cases hβα : β = α
      · subst hβα
        have hzd : ((z : (EuclideanSpace ℝ (Fin (∑ γ, k γ)))) - w₀) (multiBlockFlatIndex (k) ⟨(β),
            (l)⟩) = 0 := by
          rw [PiLp.sub_apply, multiBlockUpdateBlock_apply_same, multiBlockProjCLM'_apply,
            sub_self]
        rw [hzd, zero_smul]
      · have hcd0 := congrArg (· y_pt) ((hE_at.restrict hV_sub).coordDeriv_eq_zero_of_ne m l hβα)
        rw [compFun_restrictVectorField, coordDeriv_apply_of_eventuallyEq (multiBlockFlatIndex (k)
            ⟨(β), (l)⟩) fV
          (EventuallyEq.of_eq hF_eq), ContMDiffMap.coe_zero, Pi.zero_apply] at hcd0
        rw [hcd0, smul_zero]
    rwa [hd0] at hcomp
  have hφ_const : φ 1 = φ 0 := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ (0 : ℝ)) (zero_lt_one (α := ℝ))
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hφ_deriv t (Set.Ioo_subset_Icc_self ht))
    rw [sub_zero, div_one] at hc; exact sub_eq_zero.1 hc.symm
  have h1 : φ 1 = compFun E (multiBlockFlatIndex (k) ⟨(α), (m)⟩) (Opens.inclusion hV_sub z) := by
    change (if hy : AffineMap.lineMap w₀ (z : (EuclideanSpace ℝ (Fin (∑ β, k β)))) 1 ∈ V then fV ⟨_,
        hy⟩ else 0) = _
    rw [AffineMap.lineMap_apply_one, dite_eq_left z.2, restrictSmoothFun_apply]
  let y₀ : multiBlockSliceOpen k U p α :=
    ⟨multiBlockProjCLM' k α (z : (EuclideanSpace ℝ (Fin (∑ β, k β)))),
      (mem_multiBlockSliceOpen_iff k U p α _).2 (hV_sub hw₀_V)⟩
  have h0 : φ 0 = compFun (multiBlockSliceField k U p α E) m y₀ := by
    change (if hy : AffineMap.lineMap w₀ (z : (EuclideanSpace ℝ (Fin (∑ β, k β)))) 0 ∈ V then fV ⟨_,
        hy⟩ else 0) = _
    rw [AffineMap.lineMap_apply_zero, dite_eq_left hw₀_V, restrictSmoothFun_apply,
      compFun_multiBlockSliceField_apply,
      show Opens.inclusion hV_sub ⟨w₀, hw₀_V⟩ = multiBlockSliceMap k U p α y₀ from
        Subtype.ext (coe_multiBlockSliceMap_apply k U p α y₀).symm]
  exact h1.symm.trans (hφ_const.trans h0)

private theorem restrictFun_eq_slice_comp_mbBoxProj_apply (p : U)
    (W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α)))))
    (hW_mem : ∀ α : Fin r, multiBlockProjCLM' k α (p : (EuclideanSpace ℝ (Fin (∑ β, k β)))) ∈ W α)
    (hW_conv : ∀ α : Fin r, Convex ℝ (W α : Set ((EuclideanSpace ℝ (Fin (k α))))))
    (W₀ : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α)))))
    (hW_sub : ∀ α : Fin r, W α ≤ W₀ α) (hW₀_sub : ∀ α : Fin r, W₀ α ≤ multiBlockSliceOpen k U p α)
    (hV_sub : mbProdBox k W ≤ U) {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
        (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
        α))))) : (U) → Type _)⟯)} (hE_at : IsMultiBlockAtlas E)
    (α : Fin r) (m : Fin (k α)) (z : mbProdBox k W) :
    compFun (restrictVectorField hV_sub E) (multiBlockFlatIndex (k) ⟨(α), (m)⟩) z =
      compFun (restrictVectorField (hW_sub α)
        (restrictVectorField (hW₀_sub α) (multiBlockSliceField k U p α E))) m
          (mbBoxProj α z) := by
  rw [compFun_restrictVectorField, restrictSmoothFun_apply,
    multiBlock_eq_slice_on_prodBox p W hW_mem hW_conv hV_sub hE_at α m z,
    compFun_restrictVectorField, restrictSmoothFun_apply, compFun_restrictVectorField,
    restrictSmoothFun_apply]; rfl

private theorem prodBox_ball_subset_opens (p : U) {δ : ℝ} (hδpos : 0 < δ)
    (hδU : Metric.ball (p : (EuclideanSpace ℝ (Fin (∑ α, k α)))) δ ⊆ (U : Set _))
    {W₀ : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α))))}
    (hpW₀ : ∀ α : Fin r, multiBlockProjCLM' k α (p : (EuclideanSpace ℝ (Fin (∑ β, k β)))) ∈ W₀ α) :
    ∃ (W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α)))))
      (_ : ∀ α, W α ≤ W₀ α) (_ : ∀ α, multiBlockProjCLM' k α (p : (EuclideanSpace ℝ (Fin (∑ β, k
          β)))) ∈ W α)
      (_ : ∀ α, Convex ℝ (W α : Set ((EuclideanSpace ℝ (Fin (k α)))))), mbProdBox k W ≤ U := by
  let r_prod : ℝ := δ / (Real.sqrt (r + 1) + 1)
  have hr_pos : 0 < r_prod := by positivity
  choose ε₀ hε₀pos hε₀_sub using fun α : Fin r ↦
    Metric.isOpen_iff.1 (W₀ α).isOpen _ (hpW₀ α)
  let ρ : Fin r → ℝ := fun α ↦ min (ε₀ α) r_prod
  have hρpos (α : Fin r) : 0 < ρ α := lt_min (hε₀pos α) hr_pos
  let W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α)))) := fun α ↦
    ⟨Metric.ball (multiBlockProjCLM' k α (p : (EuclideanSpace ℝ (Fin (∑ β, k β))))) (ρ α),
        Metric.isOpen_ball⟩
  refine ⟨W, fun α _ hy ↦ hε₀_sub α (Metric.ball_subset_ball (min_le_left _ _) hy),
    fun α ↦ Metric.mem_ball_self (hρpos α), fun α ↦ convex_ball _ _, fun z hz ↦ hδU ?_⟩
  rw [Metric.mem_ball, ← Real.sqrt_sq (dist_nonneg (x := z) (y := (p : _)))]
  have hsq : dist z (p : (EuclideanSpace ℝ (Fin (∑ α, k α)))) ^ 2 =
      ∑ α : Fin r, dist (multiBlockProjCLM' k α z) (multiBlockProjCLM' k α (p : _)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, ← (multiBlockFlatIndex k).sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [EuclideanSpace.dist_sq_eq]; rfl
  have hsum_lt : (∑ α : Fin r,
      dist (multiBlockProjCLM' k α z) (multiBlockProjCLM' k α (p : _)) ^ 2) < δ ^ 2 :=
    calc ∑ α : Fin r, dist (multiBlockProjCLM' k α z) (multiBlockProjCLM' k α (p : _)) ^ 2
      _ ≤ ∑ α : Fin r, r_prod ^ 2 := Finset.sum_le_sum fun α _ ↦ pow_le_pow_left₀ dist_nonneg
          ((Set.mem_iInter.1 hz α).le.trans (min_le_right _ _)) 2
      _ = (r : ℝ) * r_prod ^ 2 := by simp
      _ < ((r : ℝ) + 1) * r_prod ^ 2 := by nlinarith [sq_nonneg r_prod]
      _ ≤ δ ^ 2 := by
          have hden : (r : ℝ) + 1 ≤ (Real.sqrt ((r : ℝ) + 1) + 1) ^ 2 := by
            have hsq' := (Real.sq_sqrt (show (0 : ℝ) ≤ r + 1 by positivity)).symm
            nlinarith [Real.sqrt_nonneg ((r : ℝ) + 1)]
          dsimp [r_prod]; rw [div_pow, ← mul_div_assoc, mul_comm ((r : ℝ) + 1)]
          exact div_le_of_le_mul₀ (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hden (sq_nonneg δ))
  rw [hsq]
  exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt).trans_eq
    (Real.sqrt_sq hδpos.le)

private theorem isMultiBlockAtlas_mbProdPullback {W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k
    α))))}
    (v₂_s : ∀ α : Fin r, Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (k α)))); (EuclideanSpace ℝ (Fin (k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α))))) : W α → Type _)⟯)
    (hv_at : ∀ α, IsSingleBlockAtlas (v₂_s α)) :
    IsMultiBlockAtlas (mbProdPullback v₂_s) := by
  rw [isMultiBlockAtlas_iff_slice]; refine ⟨fun {α β} hβα m l ↦ ?_, fun x₀ α ↦ ?_⟩
  · rw [compFun_mbProdPullback, coordDeriv_comp_mbBoxProj, dite_eq_right hβα]
  · rw [isSingleBlockAtlas_iff]; intro m l; ext y
    rw [coordDeriv_compFun_multiBlockSliceField, compFun_mbProdPullback, coordDeriv_mb_pullback,
      (isSingleBlockAtlas_iff _).1 (hv_at α) m l,
      singleBlockAtlasRHS_def, singleBlockAtlasRHS_def]
    split_ifs <;> simp only [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_smul,
      Pi.smul_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
      coordDeriv_compFun_multiBlockSliceField, compFun_mbProdPullback, coordDeriv_mb_pullback]

private theorem bracket_pullback_block_sum {W : ∀ α : Fin r, Opens ((EuclideanSpace ℝ (Fin (k α))))}
    {E_V v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
        α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (mbProdBox k W) → Type
        _)⟯)} (α : Fin r) (m : Fin (k α))
    {Eα vα : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (k α)))); (EuclideanSpace ℝ (Fin (k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α))))) : W α → Type _)⟯}
    (hE_fn : ∀ j : Fin (k α), compFun E_V (multiBlockFlatIndex (k) ⟨(α), (j)⟩) = (compFun Eα j).comp
        (mbBoxProj α))
    (hv_fn : ∀ j : Fin (k α), compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (j)⟩) = (compFun vα j).comp
        (mbBoxProj α))
    (hbr : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α))))) (W α)).bracket Eα vα = 0)
    (z : mbProdBox k W) :
    (∑ l : Fin (k α), (compFun E_V (multiBlockFlatIndex (k) ⟨(α), (l)⟩) z *
        coordDeriv (multiBlockFlatIndex (k) ⟨(α), (l)⟩) (compFun v₂ (multiBlockFlatIndex (k) ⟨(α),
            (m)⟩)) z -
      compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (l)⟩) z *
        coordDeriv (multiBlockFlatIndex (k) ⟨(α), (l)⟩) (compFun E_V (multiBlockFlatIndex (k) ⟨(α),
            (m)⟩)) z)) = 0 := by
  have hcomm_α := congrArg (fun X ↦ compFun X m (mbBoxProj α z)) hbr
  rw [compFun_zero, ContMDiffMap.coe_zero, Pi.zero_apply, compFun_bracket] at hcomm_α
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply] at hcomm_α
  rw [← hcomm_α]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hE_fn l, hE_fn m, hv_fn l, hv_fn m, ContMDiffMap.comp_apply, ContMDiffMap.comp_apply,
    coordDeriv_mb_pullback, coordDeriv_mb_pullback]

/-- **Constructive local multi-block commuting `v₂` solver**: given any eventual identity `E`
on `multiBlockFManifold k U` and any `p : U`, shrinks `U` to an open neighborhood `V ≤ U` of `p`
and constructs a smooth weak-eventual identity `v₂` on `V` (`v₂^{α,0} = 0`, `v₂^{α,1} ≠ 0` on `V`
when `1 < k α`) commuting with `E|_V`. -/
theorem exists_local_commuting_multiBlock_v2 (p : U) {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)}
    (hEv : (multiBlockFManifold k U).IsEventualIdentity (multiBlockUnit k U) E) :
    ∃ (V : Opens ((EuclideanSpace ℝ (Fin (∑ α, k α))))) (hVU : V ≤ U) (_ : (p : (EuclideanSpace ℝ
        (Fin (∑ α, k α)))) ∈ V)
      (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
          α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯)),
      (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (V)), compFun (restrictVectorField hVU E)
          (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0) ∧
        IsMultiBlockWeakEventualIdentity v₂ ∧
        (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) =
            0) ∧
        (∀ (α : Fin r) (h2 : 1 < k α) (x : V), compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨1, h2⟩)⟩)
            x ≠ 0) ∧
        (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket
            (restrictVectorField hVU E) v₂ = 0 := by
  obtain ⟨hE_at, hE_inv⟩ := (multiBlock_isEventualIdentity_iff_atlas k U E).1 hEv
  obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.1 U.isOpen (p : (EuclideanSpace ℝ (Fin (∑ α, k α))))
      p.2
  have hslice_sol : ∀ α : Fin r, ∃ (Wα : Opens ((EuclideanSpace ℝ (Fin (k α)))))
      (_ : multiBlockProjCLM' k α (p : (EuclideanSpace ℝ (Fin (∑ β, k β)))) ∈ Wα)
      (hWα : Wα ≤ multiBlockSliceOpen k U p α)
      (vα : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (k α)))); (EuclideanSpace ℝ (Fin (k α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α))))) : Wα → Type _)⟯),
      (∀ (h0 : 0 < k α), compFun vα ⟨0, h0⟩ = 0) ∧
        (∀ (h2 : 1 < k α) (y : Wα), compFun vα ⟨1, h2⟩ y ≠ 0) ∧
        IsSingleBlockAtlas vα ∧
        ∀ (h0 : 0 < k α), (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α))))) Wα).bracket
          (restrictVectorField hWα (multiBlockSliceField k U p α E)) vα = 0 := fun α ↦ by
    by_cases h0 : 0 < k α
    · have hEw_α : IsSingleBlockWeakEventualIdentity (multiBlockSliceField k U p α E) :=
        (isSingleBlockWeakEventualIdentity_iff _).2 <|
          (singleBlock_isPseudoeventualIdentity_iff_atlas _ _).2 <|
            ((isMultiBlockAtlas_iff_slice E).1 hE_at).2 p α
      obtain ⟨Wα, hWUα, hpWα, vα, -, hvαw, hvα0, hvα1, hcommα⟩ :=
        exists_local_commuting_weakEventual_v2 h0 (multiBlockSliceBasepoint k U p α) hEw_α
          (multiBlockSliceField_lead_ne_zero hE_inv p α h0 (multiBlockSliceBasepoint k U p α))
      rw [coe_multiBlockSliceBasepoint_eq] at hpWα
      exact ⟨Wα, hpWα, hWUα, vα, fun _ ↦ hvα0, hvα1,
        (singleBlock_isPseudoeventualIdentity_iff_atlas _ _).1
          ((isSingleBlockWeakEventualIdentity_iff _).1 hvαw), fun _ ↦ hcommα⟩
    · have hp_s : multiBlockProjCLM' k α (p : _) ∈ multiBlockSliceOpen k U p α := by
        rw [← coe_multiBlockSliceBasepoint_eq]; exact (multiBlockSliceBasepoint k U p α).2
      exact ⟨multiBlockSliceOpen k U p α, hp_s, le_rfl, 0, fun h ↦ absurd h h0,
        fun h2 ↦ absurd (lt_trans zero_lt_one h2) h0,
        (isSingleBlockAtlas_iff _).2 fun m _ ↦ absurd (Nat.zero_lt_of_lt m.2) h0,
        fun h ↦ absurd h h0⟩
  choose W₀ hpW₀ hW₀_sub v₀ hv₀0 hv₀1 hv₀_at hcomm₀ using hslice_sol
  obtain ⟨W, hW_sub, hpW, hW_conv, hV_sub⟩ := prodBox_ball_subset_opens p hδpos hδU hpW₀
  let V := mbProdBox k W
  let v₂_s (α : Fin r) := restrictVectorField (hW_sub α) (v₀ α)
  let v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (V) → Type _)⟯) :=
      mbProdPullback v₂_s
  have hv₂_at : IsMultiBlockAtlas v₂ :=
    isMultiBlockAtlas_mbProdPullback v₂_s fun α ↦ (hv₀_at α).restrict (hW_sub α)
  let E_V := restrictVectorField hV_sub E
  have hE_fn (α : Fin r) (j : Fin (k α)) :
      compFun E_V (multiBlockFlatIndex (k) ⟨(α), (j)⟩) = (compFun (restrictVectorField (hW_sub α)
        (restrictVectorField (hW₀_sub α) (multiBlockSliceField k U p α E))) j).comp
          (mbBoxProj α) := by
    ext z; exact restrictFun_eq_slice_comp_mbBoxProj_apply p W hpW hW_conv W₀ hW_sub hW₀_sub
      hV_sub hE_at α j z
  have hv_fn (α : Fin r) (j : Fin (k α)) :
      compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (j)⟩) = (compFun (v₂_s α) j).comp (mbBoxProj α) :=
    compFun_mbProdPullback v₂_s α j
  have hcomm : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (V)).bracket E_V
      v₂ = 0 := by
    rw [coordSection_ext_iff]; intro q
    obtain ⟨⟨α, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective q
    rw [compFun_zero, compFun_bracket, ← (multiBlockFlatIndex k).sum_comp, Fintype.sum_sigma]
    have hother : ∀ β ∈ (Finset.univ : Finset (Fin r)), β ≠ α →
        ∑ l : Fin (k β), (compFun E_V (multiBlockFlatIndex (k) ⟨(β), (l)⟩) *
          coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) (compFun v₂ (multiBlockFlatIndex (k) ⟨(α),
              (m)⟩)) -
          compFun v₂ (multiBlockFlatIndex (k) ⟨(β), (l)⟩) * coordDeriv (multiBlockFlatIndex (k)
              ⟨(β), (l)⟩) (compFun E_V (multiBlockFlatIndex (k) ⟨(α), (m)⟩))) = 0 :=
      fun β _ hβα ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [hv₂_at.coordDeriv_eq_zero_of_ne m l hβα,
          (hE_at.restrict hV_sub).coordDeriv_eq_zero_of_ne m l hβα, mul_zero, mul_zero, sub_self]
    refine (Finset.sum_eq_single α hother (fun hα ↦ absurd (Finset.mem_univ α) hα)).trans ?_
    ext z
    have hbr_α : (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α))))) (W α)).bracket
        (restrictVectorField (hW_sub α)
          (restrictVectorField (hW₀_sub α) (multiBlockSliceField k U p α E)))
        (v₂_s α) = 0 := by
      rw [← restrictVectorField_bracket (hW_sub α), hcomm₀ α (Nat.zero_lt_of_lt m.2), map_zero]
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
      ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    exact bracket_pullback_block_sum α m (hE_fn α) (hv_fn α) hbr_α z
  exact ⟨V, hV_sub, Set.mem_iInter.2 hpW, v₂,
    fun α h0 x ↦ by
      rw [compFun_restrictVectorField, restrictSmoothFun_apply]; exact hE_inv α h0 _,
    (isMultiBlockWeakEventualIdentity_iff_atlas _).2 hv₂_at,
    fun α h0 ↦ by rw [hv_fn]; ext z; simp [v₂_s, compFun_restrictVectorField, hv₀0 α h0],
    fun α h2 x ↦ by
      rw [hv_fn]; change compFun (v₂_s α) ⟨1, h2⟩ (mbBoxProj α x) ≠ 0
      rw [compFun_restrictVectorField, restrictSmoothFun_apply]; exact hv₀1 α h2 _,
    hcomm⟩


end CommutationAndCoordinates

end Papers.arxiv_2407_06368
