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


public import Papers.arxiv_2407_06368.MultiBlockEventual
public import Papers.arxiv_2407_06368.SingleBlockDualRecurrence

/-!
# Multi-Block Dual Krylov Frame, Product Law, and Weak-Eventual Closure

Multi-block weak-eventual identities, block projections `multiBlockPart`, the block-indexed dual
Krylov frame `v_{i(α)}` with block-slice bridge, the double-sum component recursion and dual
multiplication law `v_{i(α)} * v_{j(β)} = δ_{αβ} v_{(i+j)(α)}` (Theorem 3.7), component
recurrences and diagonal nonvanishing
(`\label{vjj_gen}`, Remark 3.8), and weak-eventual closure plus triangular coordinate support
(Proposition 3.9) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_06368.IsMultiBlockWeakEventualIdentity`,
  `Papers.arxiv_2407_06368.isMultiBlockWeakEventualIdentity_iff_atlas`,
  `Papers.arxiv_2407_06368.multiBlockPart`,
  `Papers.arxiv_2407_06368.multiBlockDualFrame`,
  `Papers.arxiv_2407_06368.multiBlockSliceField_multiBlockDualFrame`:
  multi-block weak-eventual identities, block projections, dual Krylov frame, and block-slice
  bridge.
* `Papers.arxiv_2407_06368.multiBlockDualFrame_succ_compFun`,
  `Papers.arxiv_2407_06368.multiBlockDualFrame_dualMul`,
  `Papers.arxiv_2407_06368.multiBlockDualFrame_dualFManifold_mul`:
  Theorem 3.7 component recursion and dual multiplication law.
* `Papers.arxiv_2407_06368.compFun_multiBlockDualFrame_ffsim`,
  `Papers.arxiv_2407_06368.compFun_multiBlockDualFrame_ffhat`,
  `Papers.arxiv_2407_06368.compFun_multiBlockDualFrame_diag`,
  `Papers.arxiv_2407_06368.multiBlockDualFrame_linearIndependent_iff`:
  Remark 3.8 recurrences, diagonal formula, and pointwise linear independence criterion.
* `Papers.arxiv_2407_06368.multiBlockDualFrame_isWeakEventualIdentity`,
  `Papers.arxiv_2407_06368.multiBlockDualFrame_levelSum_isWeakEventualIdentity`,
  `Papers.arxiv_2407_06368.coordDeriv_compFun_multiBlockDualFrame_eq_zero`:
  Proposition 3.9 weak-eventual closure and triangular coordinate support.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 3.2 (lines 971–1032):
  Theorem 3.7, Remark 3.8, and
  Proposition 3.9.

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

section FrameAndBridge

variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}

/-- Weak-eventual identity vector field on `multiBlockFManifold k U`: a smooth vector field
satisfying the David–Strachan Lie-derivative compatibility equation without requiring
multiplicative invertibility. -/
def IsMultiBlockWeakEventualIdentity (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) : Prop :=
  (multiBlockFManifold k U).IsPseudoeventualIdentity (multiBlockUnit k U) E

/-- Definitional unfolding of `IsMultiBlockWeakEventualIdentity`. -/
theorem isMultiBlockWeakEventualIdentity_def (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) :
    IsMultiBlockWeakEventualIdentity E =
      (multiBlockFManifold k U).IsPseudoeventualIdentity (multiBlockUnit k U) E := (rfl)

/-- Logical unfolding of `IsMultiBlockWeakEventualIdentity`. -/
theorem isMultiBlockWeakEventualIdentity_iff (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) :
    IsMultiBlockWeakEventualIdentity E ↔
      (multiBlockFManifold k U).IsPseudoeventualIdentity (multiBlockUnit k U) E := Iff.rfl

/-- Equivalence between `IsMultiBlockWeakEventualIdentity` and the decoupled triangular PDE system
`IsMultiBlockAtlas`. -/
@[simp]
theorem isMultiBlockWeakEventualIdentity_iff_atlas (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)) :
    IsMultiBlockWeakEventualIdentity E ↔ IsMultiBlockAtlas E :=
  multiBlock_isPseudoeventualIdentity_iff_atlas k U E

private theorem mb_tangent_mul_eq :
    (multiBlockFManifold k U).tangentFAlgebroid.mul = (multiBlockFManifold k U).mul :=
  congrArg CommAssocAlgebroid.mul (multiBlockFManifold k U).tangentFAlgebroid_toCommAssocAlgebroid

private theorem mb_tangent_powSection_eq :
    (multiBlockFManifold k U).tangentFAlgebroid.powSection =
      (multiBlockFManifold k U).toCommAssocAlgebroid.powSection :=
  congrArg CommAssocAlgebroid.powSection
    (multiBlockFManifold k U).tangentFAlgebroid_toCommAssocAlgebroid

private theorem mb_unit_tangent_id :
    (multiBlockFManifold k U).tangentFAlgebroid.IsIdentitySection (multiBlockUnit k U) := by
  rw [CommAssocAlgebroid.isIdentitySection_iff,
    (multiBlockFManifold k U).tangentFAlgebroid_toCommAssocAlgebroid]
  exact (multiBlockUnit_isIdentitySection k U).mul_left

private theorem isWeak_iff_mb_tangent (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) :
    IsMultiBlockWeakEventualIdentity X ↔
      (multiBlockFManifold k U).tangentFAlgebroid.IsPseudoeventualIdentity
        (multiBlockUnit k U) X :=
  (isMultiBlockWeakEventualIdentity_iff X).trans
    ((multiBlockFManifold k U).isPseudoeventualIdentity_iff _ X)

/-- Projection of a smooth vector field `X` onto its `α`-th Jordan block coordinates
`∑ i : Fin (k α), X^{α,i} ∂_{α,i}`. -/
def multiBlockPart (α : Fin r) (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ
    (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type
    _)⟯) :=
  ∑ i : Fin (k α), compFun X (multiBlockFlatIndex (k) ⟨(α), (i)⟩) • coordField U
      (multiBlockFlatIndex (k) ⟨(α), (i)⟩)

/-- Definitional unfolding of `multiBlockPart`. -/
theorem multiBlockPart_def (α : Fin r) (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) :
    multiBlockPart α X =
      ∑ i : Fin (k α), compFun X (multiBlockFlatIndex (k) ⟨(α), (i)⟩) • coordField U
          (multiBlockFlatIndex (k) ⟨(α), (i)⟩) := (rfl)

@[simp]
theorem compFun_multiBlockPart_same (α : Fin r) (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)) (i : Fin (k α)) :
    compFun (multiBlockPart α X) (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = compFun X
        (multiBlockFlatIndex (k) ⟨(α), (i)⟩) := by
  rw [multiBlockPart_def, compFun_sum]
  exact (Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [compFun_smul, compFun_coordField_of_ne U (fun h ↦ hj (eq_of_heq (mbF_inj' h).2).symm),
        mul_zero]) (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp)

/-- Components of `multiBlockPart α X` outside block `α` vanish. -/
theorem compFun_multiBlockPart_of_ne {α β : Fin r} (hβα : β ≠ α) (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ
    (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace
    ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯))
    (j : Fin (k β)) : compFun (multiBlockPart α X) (multiBlockFlatIndex (k) ⟨(β), (j)⟩) = 0 := by
  rw [multiBlockPart_def, compFun_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [compFun_smul, compFun_coordField_of_ne U (fun h ↦ hβα (mbF_inj' h).1), mul_zero]

/-- Decomposition of any smooth vector field `X` into the sum of its Jordan-block parts. -/
@[simp]
theorem sum_multiBlockPart (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ
    (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type
    _)⟯)) : (∑ α : Fin r, multiBlockPart α X) = X := by
  conv_rhs => rw [← sum_compFun_smul_coordField X]
  rw [← (multiBlockFlatIndex k).sum_comp, Fintype.sum_sigma]; rfl

@[simp]
theorem multiBlockPart_idem (α : Fin r) (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) :
    multiBlockPart α (multiBlockPart α X) = multiBlockPart α X := by
  rw [coordSection_ext_iff]; intro p; obtain ⟨⟨β, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  by_cases hβα : β = α
  · subst hβα; rw [compFun_multiBlockPart_same, compFun_multiBlockPart_same]
  · rw [compFun_multiBlockPart_of_ne hβα, compFun_multiBlockPart_of_ne hβα]

private theorem mul_multiBlockPart_left (α : Fin r) (X Y : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)) :
    (multiBlockFManifold k U).mul (multiBlockPart α X) Y =
      multiBlockPart α ((multiBlockFManifold k U).mul X Y) := by
  rw [coordSection_ext_iff]; intro p; obtain ⟨⟨β, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  by_cases hβα : β = α
  · subst hβα; rw [compFun_multiBlockPart_same, compFun_multiBlock_mul, compFun_multiBlock_mul]
    simp [compFun_multiBlockPart_same]
  · rw [compFun_multiBlockPart_of_ne hβα, compFun_multiBlock_mul]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [compFun_multiBlockPart_of_ne hβα, zero_mul, ite_self]

/-- Block projection `multiBlockPart α` preserves `IsMultiBlockAtlas`. -/
theorem IsMultiBlockAtlas.multiBlockPart {X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hX : IsMultiBlockAtlas X) (α : Fin r) :
    IsMultiBlockAtlas (Papers.arxiv_2407_06368.multiBlockPart α X) := by
  rw [isMultiBlockAtlas_iff]; intro γ m β l
  by_cases hγα : γ = α
  · subst hγα; rw [compFun_multiBlockPart_same, (isMultiBlockAtlas_iff X).1 hX γ m β l]
    by_cases hβγ : β = γ
    · subst hβγ; rw [multiBlockAtlasRHS_same, multiBlockAtlasRHS_same]
      split_ifs <;> simp [compFun_multiBlockPart_same]
    · rw [multiBlockAtlasRHS_of_ne _ m l hβγ, multiBlockAtlasRHS_of_ne _ m l hβγ]
  · rw [compFun_multiBlockPart_of_ne hγα, map_zero]
    by_cases hβγ : β = γ
    · subst hβγ; rw [multiBlockAtlasRHS_same]
      split_ifs <;> simp [compFun_multiBlockPart_of_ne hγα]
    · rw [multiBlockAtlasRHS_of_ne _ m l hβγ]

/-- Block-indexed dual Krylov vector fields `v_{i(α)} = E_α ∘ (E⁻¹ ∘ v_{2,α})^i` (`0`-indexed,
`α : Fin r`, `i : Fin (k α)`) on `multiBlockFManifold k U`. -/
def multiBlockDualFrame {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ
    (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type
    _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E) (multiBlockFlatIndex (k)
    ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0)) (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯))
    (α : Fin r) (i : Fin (k α)) : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace
        ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) →
        Type _)⟯) :=
  (multiBlockFManifold k U).mul (multiBlockPart α E)
    ((multiBlockFManifold k U).toCommAssocAlgebroid.powSection (multiBlockUnit k U)
      ((multiBlockFManifold k U).mul (multiBlockInv hE) (multiBlockPart α v₂)) i.1)

/-- Definitional unfolding of `multiBlockDualFrame`. -/
theorem multiBlockDualFrame_def {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0)) (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯))
    (α : Fin r) (i : Fin (k α)) :
    multiBlockDualFrame hE v₂ α i =
      (multiBlockFManifold k U).mul (multiBlockPart α E)
        ((multiBlockFManifold k U).toCommAssocAlgebroid.powSection (multiBlockUnit k U)
          ((multiBlockFManifold k U).mul (multiBlockInv hE) (multiBlockPart α v₂)) i.1) := (rfl)

/-- Initial element `i = 0` of `multiBlockDualFrame` in block `α` equals `multiBlockPart α E`. -/
@[simp]
theorem multiBlockDualFrame_zero {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0)) (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯))
    (α : Fin r) (h0 : 0 < k α) :
    multiBlockDualFrame hE v₂ α ⟨0, h0⟩ = multiBlockPart α E := by
  rw [multiBlockDualFrame_def, Fin.val_mk, CommAssocAlgebroid.powSection_zero,
    (multiBlockUnit_isIdentitySection k U).mul_right]

/-- Subdiagonal element `i = 1` (`1 < k α`) of `multiBlockDualFrame` equals `multiBlockPart α v₂`.
-/
@[simp]
theorem multiBlockDualFrame_one {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0)) (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯))
    (α : Fin r) (h1 : 1 < k α) :
    multiBlockDualFrame hE v₂ α ⟨1, h1⟩ = multiBlockPart α v₂ := by
  rw [multiBlockDualFrame_def, Fin.val_mk, (multiBlockUnit_isIdentitySection k U).powSection_one,
    mul_multiBlockPart_left, ← (multiBlockFManifold k U).mul_assoc E _ _, mul_multiBlockInv hE,
    (multiBlockUnit_isIdentitySection k U).mul_left, multiBlockPart_idem]

/-- Each `multiBlockDualFrame hE v₂ α i` is supported purely in Jordan block `α`. -/
@[simp]
theorem multiBlockPart_multiBlockDualFrame_same {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) (α : Fin r)
        (i : Fin (k α)) :
    multiBlockPart α (multiBlockDualFrame hE v₂ α i) = multiBlockDualFrame hE v₂ α i := by
  rw [multiBlockDualFrame_def, mul_multiBlockPart_left, multiBlockPart_idem]

/-- Cross-block components (`β ≠ α`) of `multiBlockDualFrame hE v₂ α i` vanish identically. -/
theorem compFun_multiBlockDualFrame_of_ne {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) {α β : Fin r}
        (hβα : β ≠ α) (i : Fin (k α)) (m : Fin (k β)) :
    compFun (multiBlockDualFrame hE v₂ α i) (multiBlockFlatIndex (k) ⟨(β), (m)⟩) = 0 := by
  rw [← multiBlockPart_multiBlockDualFrame_same hE v₂ α i]
  exact compFun_multiBlockPart_of_ne hβα _ m

@[simp]
theorem multiBlockSliceField_multiBlockPart_same (x₀ : U) (α : Fin r) (X : (Cₛ^∞⟮(𝓘(ℝ,
    EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace
    ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) :
    multiBlockSliceField k U x₀ α (multiBlockPart α X) = multiBlockSliceField k U x₀ α X := by
  rw [coordSection_ext_iff]; intro i; simp

@[simp]
theorem multiBlockSliceField_multiBlockUnit (x₀ : U) (α : Fin r) :
    multiBlockSliceField k U x₀ α (multiBlockUnit k U) =
      singleBlockUnit (k α) (multiBlockSliceOpen k U x₀ α) := by
  rw [coordSection_ext_iff]; intro i; ext y
  rw [compFun_multiBlockSliceField_apply, compFun_multiBlockUnit, compFun_singleBlockUnit]
  split_ifs <;> rfl

/-- Nonvanishing of the leading coordinate of `multiBlockSliceField k U x₀ α E` on a positive
Jordan block `0 < k α`. -/
theorem multiBlockSliceField_lead_ne_zero {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0)) (x₀ : U)
    (α : Fin r) (h0 : 0 < k α) (y : multiBlockSliceOpen k U x₀ α) :
    compFun (multiBlockSliceField k U x₀ α E) ⟨0, h0⟩ y ≠ 0 := by
  rw [compFun_multiBlockSliceField_apply]; exact hE α h0 _

/-- `multiBlockSliceField` carries `multiBlockInv hE` to `singleBlockInv` on block `α`. -/
theorem multiBlockSliceField_multiBlockInv {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (x₀ : U) (α : Fin r) (h0 : 0 < k α) :
    multiBlockSliceField k U x₀ α (multiBlockInv hE) =
      singleBlockInv h0 (multiBlockSliceField_lead_ne_zero hE x₀ α h0) := by
  have hmul : (singleBlockFManifold (k α) (multiBlockSliceOpen k U x₀ α)).mul
      (multiBlockSliceField k U x₀ α (multiBlockInv hE)) (multiBlockSliceField k U x₀ α E) =
      singleBlockUnit (k α) (multiBlockSliceOpen k U x₀ α) := by
    rw [← multiBlockSliceField_mul, multiBlockInv_mul hE, multiBlockSliceField_multiBlockUnit]
  exact (singleBlockUnit_isIdentitySection (k α) _).inv_unique hmul (singleBlockInv_mul h0 _)

private theorem multiBlockSliceField_powSection (x₀ : U) (α : Fin r) (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace
    ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ,
    EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) (m : ℕ) :
    multiBlockSliceField k U x₀ α
        ((multiBlockFManifold k U).toCommAssocAlgebroid.powSection (multiBlockUnit k U) X m) =
      (singleBlockFManifold (k α) (multiBlockSliceOpen k U x₀ α)).toCommAssocAlgebroid.powSection
        (singleBlockUnit (k α) (multiBlockSliceOpen k U x₀ α))
        (multiBlockSliceField k U x₀ α X) m := by
  induction m with
  | zero => rw [CommAssocAlgebroid.powSection_zero, CommAssocAlgebroid.powSection_zero,
      multiBlockSliceField_multiBlockUnit]
  | succ m ih => rw [CommAssocAlgebroid.powSection_succ, CommAssocAlgebroid.powSection_succ,
      multiBlockSliceField_mul, ih]

/-- **Block-slice bridge for `multiBlockDualFrame`**: restricting `multiBlockDualFrame hE v₂ α i`
to the smooth block slice `multiBlockSliceOpen k U x₀ α` recovers `singleBlockDualFrame`. -/
theorem multiBlockSliceField_multiBlockDualFrame {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) (x₀ : U) (α :
        Fin r) (h0 : 0 < k α) (i : Fin (k α)) :
    multiBlockSliceField k U x₀ α (multiBlockDualFrame hE v₂ α i) =
      singleBlockDualFrame h0 (multiBlockSliceField_lead_ne_zero hE x₀ α h0)
        (multiBlockSliceField k U x₀ α v₂) i := by
  rw [multiBlockDualFrame_def, multiBlockSliceField_mul, multiBlockSliceField_multiBlockPart_same,
    multiBlockSliceField_powSection, multiBlockSliceField_mul,
    multiBlockSliceField_multiBlockInv hE x₀ α h0, multiBlockSliceField_multiBlockPart_same,
    singleBlockDualFrame_def, singleBlockKrylovField_def]

private theorem compFun_multiBlockDualFrame_eq_slice {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) (x₀ : U) (α :
        Fin r) (h0 : 0 < k α) (i J : Fin (k α)) :
    compFun (multiBlockDualFrame hE v₂ α i) (multiBlockFlatIndex (k) ⟨(α), (J)⟩) x₀ =
      compFun (singleBlockDualFrame h0 (multiBlockSliceField_lead_ne_zero hE x₀ α h0)
        (multiBlockSliceField k U x₀ α v₂) i) J (multiBlockSliceBasepoint k U x₀ α) := by
  rw [← multiBlockSliceField_multiBlockDualFrame hE v₂ x₀ α h0 i,
    compFun_multiBlockSliceField_apply, multiBlockSliceMap_basepoint]

/-- Component of `X` at basepoint `x₀` equals the component of its `α`-slice at the slice
basepoint. -/
theorem compFun_slice_basepoint (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) (x₀ : U) (α : Fin r) (J : Fin (k α)) :
    compFun X (multiBlockFlatIndex (k) ⟨(α), (J)⟩) x₀ =
      compFun (multiBlockSliceField k U x₀ α X) J (multiBlockSliceBasepoint k U x₀ α) := by
  rw [compFun_multiBlockSliceField_apply, multiBlockSliceMap_basepoint]

/-- Vanishing of `v₂^{α,0}` propagates to the `α`-slice field `multiBlockSliceField`. -/
theorem slice_v2_zero {v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ
    (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type
    _)⟯)} (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂) (multiBlockFlatIndex (k) ⟨(α),
    (⟨0, h0⟩)⟩) = 0)) (x₀ : U) (α : Fin r)
    (h0 : 0 < k α) : compFun (multiBlockSliceField k U x₀ α v₂) ⟨0, h0⟩ = 0 := by
  ext y; rw [compFun_multiBlockSliceField_apply, hv₂0 α h0]; rfl

end FrameAndBridge

/-! ### 2. Component Recursion & Dual Multiplication Law -/

section DualMulAndRecursion

private theorem singleBlockDualFrame_succ_compFun_aux {n : ℕ} {W : Opens ((EuclideanSpace ℝ (Fin
    (n))))}
    (hn : 0 < n)
    {E_sec v₂ : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (n)))); (EuclideanSpace ℝ (Fin (n))), (TangentSpace
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin (n))))) : W → Type _)⟯}
    (hE : ∀ y : W, compFun E_sec ⟨0, hn⟩ y ≠ 0) (hv₂0 : compFun v₂ ⟨0, hn⟩ = 0)
    {i : ℕ} (hi : i + 1 < n) {m : Fin n} (him : i + 1 ≤ m.1) :
    compFun (singleBlockDualFrame hn hE v₂ ⟨i + 1, hi⟩) m =
      ∑ a ∈ Finset.Icc (⟨i, by omega⟩ : Fin n) ⟨m.1 - 1, by omega⟩,
        ∑ b ∈ Finset.Icc (⟨1, by omega⟩ : Fin n) ⟨m.1 - a.1, by omega⟩,
          compFun (singleBlockDualFrame hn hE v₂ ⟨i, by omega⟩) a *
            compFun v₂ b * compFun (singleBlockInv hn hE) ⟨m.1 - a.1 - b.1, by omega⟩ := by
  let vi := singleBlockDualFrame hn hE v₂ ⟨i, by omega⟩
  have hstep : singleBlockDualFrame hn hE v₂ ⟨i + 1, hi⟩ =
      (singleBlockFManifold n W).mul ((singleBlockFManifold n W).mul vi v₂)
        (singleBlockInv hn hE) := by
    rw [singleBlockDualFrame_def, Fin.val_mk, singleBlockKrylovField_succ,
      ← singleBlockDualFrame_def hn hE v₂ ⟨i, by omega⟩,
      (singleBlockFManifold n W).mul_comm (singleBlockInv hn hE) v₂,
      ← (singleBlockFManifold n W).mul_assoc]
  rw [hstep, compFun_singleBlock_mul]; simp_rw [compFun_singleBlock_mul]
  let f (a b c : Fin n) := compFun vi a * compFun v₂ b * compFun (singleBlockInv hn hE) c
  have hpull (s c : Fin n) :
      (if s.1 + c.1 = m.1 then (∑ a : Fin n, ∑ b : Fin n,
          if a.1 + b.1 = s.1 then compFun vi a * compFun v₂ b else 0) *
        compFun (singleBlockInv hn hE) c else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if a.1 + b.1 = s.1 ∧ s.1 + c.1 = m.1 then f a b c else 0 := by
    split_ifs with hsc
    · simp only [Finset.sum_mul, ite_mul, zero_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a.1 + b.1 = s.1 <;> simp [f, hab, hsc]
    · exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right fun h ↦ hsc h.2).symm
  simp_rw [hpull]
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm,
    Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm),
    Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)]
  let Ia : Finset (Fin n) := Finset.Icc ⟨i, by omega⟩ ⟨m.1 - 1, by omega⟩
  let Ib (a : Fin n) : Finset (Fin n) := Finset.Icc ⟨1, by omega⟩ ⟨m.1 - a.1, by omega⟩
  have hterm (a b : Fin n) :
      (∑ s : Fin n, ∑ c : Fin n, if a.1 + b.1 = s.1 ∧ s.1 + c.1 = m.1 then f a b c else 0) =
        if a ∈ Ia ∧ b ∈ Ib a then f a b ⟨m.1 - a.1 - b.1, by omega⟩ else 0 := by
    by_cases hmem : a ∈ Ia ∧ b ∈ Ib a
    · rw [ite_eq_left hmem]
      have ha1 : i ≤ a.1 := Fin.le_def.1 (Finset.mem_Icc.1 hmem.1).1
      have ha2 : a.1 ≤ m.1 - 1 := Fin.le_def.1 (Finset.mem_Icc.1 hmem.1).2
      have hb1 : 1 ≤ b.1 := Fin.le_def.1 (Finset.mem_Icc.1 hmem.2).1
      have hb2 : b.1 ≤ m.1 - a.1 := Fin.le_def.1 (Finset.mem_Icc.1 hmem.2).2
      rw [Finset.sum_eq_single (⟨a.1 + b.1, by omega⟩ : Fin n)
        (fun _ _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hs (Fin.ext h.1.symm))
        (fun hs ↦ absurd (Finset.mem_univ _) hs)]
      exact (Finset.sum_eq_single (⟨m.1 - a.1 - b.1, by omega⟩ : Fin n)
        (fun _ _ hc ↦ ite_eq_right fun h ↦ hc (Fin.ext (by dsimp at h ⊢; omega)))
        (fun hc ↦ absurd (Finset.mem_univ _) hc)).trans (ite_eq_left ⟨rfl, by dsimp; omega⟩)
    · rw [ite_eq_right hmem]; refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with hsc
      · by_cases hai : a.1 < i
        · simp [f, vi, singleBlockDualFrame_def, compFun_singleBlockKrylovField_eq_zero_of_lt hn
            (compFun_singleBlockInv_mul_zero hn hE hv₂0) E_sec i a hai]
        · rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
          · rw [show b = ⟨0, hn⟩ from Fin.ext hb0]; simp [f, hv₂0]
          · exact absurd ⟨Finset.mem_Icc.2 ⟨Fin.le_def.2 (Nat.not_lt.1 hai),
              Fin.le_def.2 (by dsimp; omega)⟩,
              Finset.mem_Icc.2 ⟨Fin.le_def.2 hbpos, Fin.le_def.2 (by dsimp; omega)⟩⟩ hmem
      · rfl
  simp_rw [hterm]
  have hinner (a : Fin n) : (∑ b : Fin n,
      if a ∈ Ia ∧ b ∈ Ib a then f a b ⟨m.1 - a.1 - b.1, by omega⟩ else 0) =
      if a ∈ Ia then ∑ b ∈ Ib a, f a b ⟨m.1 - a.1 - b.1, by omega⟩ else 0 := by
    by_cases ha : a ∈ Ia
    · simp only [ha, true_and, ↓reduceIte]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    · simp [ha]
  simp_rw [hinner]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}

/-- Lower-triangular support of `multiBlockDualFrame`: when `v₂^{α,0} = 0`, components `m < i`
within block `α` vanish. -/
theorem compFun_multiBlockDualFrame_eq_zero_of_lt {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0,
        h0⟩)⟩) = 0)) (α : Fin r) (i m : Fin (k α)) (hmi : m.1 < i.1) :
    compFun (multiBlockDualFrame hE v₂ α i) (multiBlockFlatIndex (k) ⟨(α), (m)⟩) = 0 := by
  ext x₀; have h0 : 0 < k α := Nat.zero_lt_of_lt i.2
  rw [compFun_multiBlockDualFrame_eq_slice hE v₂ x₀ α h0, singleBlockDualFrame_def,
    compFun_singleBlockKrylovField_eq_zero_of_lt h0
      (compFun_singleBlockInv_mul_zero _ _ (slice_v2_zero hv₂0 x₀ α h0)) _ i.1 m hmi]; rfl

/-- Double-sum coordinate recursion for `multiBlockDualFrame hE v₂ α ⟨i + 1, hi⟩` (`i + 1 ≤ m.1`)
when `v₂^{α,0} = 0`. -/
theorem multiBlockDualFrame_succ_compFun {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0,
        h0⟩)⟩) = 0)) (α : Fin r) {i : ℕ} (hi : i + 1 < k α) {m : Fin (k α)}
    (him : i + 1 ≤ m.1) :
    compFun (multiBlockDualFrame hE v₂ α ⟨i + 1, hi⟩) (multiBlockFlatIndex (k) ⟨(α), (m)⟩) =
      ∑ a ∈ Finset.Icc (⟨i, by omega⟩ : Fin (k α)) ⟨m.1 - 1, by omega⟩,
        ∑ b ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k α)) ⟨m.1 - a.1, by omega⟩,
          compFun (multiBlockDualFrame hE v₂ α ⟨i, by omega⟩) (multiBlockFlatIndex (k) ⟨(α), (a)⟩) *
            compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (b)⟩) *
            compFun (multiBlockInv hE) (multiBlockFlatIndex (k) ⟨(α), (⟨m.1 - a.1 - b.1, by
                omega⟩)⟩) := by
  have h0 : 0 < k α := by omega
  ext x₀
  have hs := congrArg (· (multiBlockSliceBasepoint k U x₀ α))
    (singleBlockDualFrame_succ_compFun_aux h0 (multiBlockSliceField_lead_ne_zero hE x₀ α h0)
      (slice_v2_zero hv₂0 x₀ α h0) hi him)
  simp only [ContMDiffMap.coe_sum, ContMDiffMap.coe_mul, Finset.sum_apply, Pi.mul_apply] at hs ⊢
  rw [compFun_multiBlockDualFrame_eq_slice hE v₂ x₀ α h0, hs]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [compFun_multiBlockDualFrame_eq_slice hE v₂ x₀ α h0, compFun_slice_basepoint v₂ x₀ α b,
    compFun_slice_basepoint (multiBlockInv hE) x₀ α _,
    multiBlockSliceField_multiBlockInv hE x₀ α h0]

private theorem multiBlockSliceField_twist_mul {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (x₀ : U) (α : Fin r) (h0 : 0 < k α) (X Y : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
        (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
        α))))) : (U) → Type _)⟯)) :
    multiBlockSliceField k U x₀ α
        (((multiBlockFManifold k U).toCommAssocAlgebroid.twist (multiBlockInv hE)).mul X Y) =
      ((singleBlockFManifold (k α) (multiBlockSliceOpen k U x₀ α)).toCommAssocAlgebroid.twist
        (singleBlockInv h0 (multiBlockSliceField_lead_ne_zero hE x₀ α h0))).mul
        (multiBlockSliceField k U x₀ α X) (multiBlockSliceField k U x₀ α Y) := by
  rw [CommAssocAlgebroid.twist_mul, CommAssocAlgebroid.twist_mul, multiBlockSliceField_mul,
    multiBlockSliceField_mul, multiBlockSliceField_multiBlockInv hE x₀ α h0]

private theorem mul_multiBlockDualFrame_of_ne {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    {α β : Fin r} (hαβ : α ≠ β) (i : Fin (k α)) (j : Fin (k β)) :
    (multiBlockFManifold k U).mul
      (multiBlockDualFrame hE v₂ α i) (multiBlockDualFrame hE v₂ β j) = 0 := by
  rw [coordSection_ext_iff]; intro p; obtain ⟨⟨γ, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  rw [compFun_zero, compFun_multiBlock_mul]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_; split_ifs
  · by_cases hγα : γ = α
    · subst hγα; rw [compFun_multiBlockDualFrame_of_ne hE v₂ hαβ j _, mul_zero]
    · rw [compFun_multiBlockDualFrame_of_ne hE v₂ hγα i _, zero_mul]
  · rfl

/-- **Multi-block dual multiplication law**: in the twisted `CommAssocAlgebroid`,
`v_{i(α)} * v_{j(β)} = δ_{αβ} v_{(i+j)(α)}` (`0` when `k α ≤ i + j`) whenever `v₂^{α,0} = 0`. -/
theorem multiBlockDualFrame_dualMul {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0,
        h0⟩)⟩) = 0)) (α : Fin r) (i : Fin (k α)) (β : Fin r) (j : Fin (k β)) :
    ((multiBlockFManifold k U).toCommAssocAlgebroid.twist (multiBlockInv hE)).mul
        (multiBlockDualFrame hE v₂ α i) (multiBlockDualFrame hE v₂ β j) =
      if _ : α = β then
        if hij : i.1 + j.1 < k α then multiBlockDualFrame hE v₂ α ⟨i.1 + j.1, hij⟩ else 0
      else 0 := by
  by_cases hαβ : α = β
  · subst hαβ; rw [dite_eq_left rfl, coordSection_ext_iff]
    intro p; obtain ⟨⟨γ, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
    by_cases hγα : γ = α
    · subst hγα; ext x₀; have h0 : 0 < k γ := Nat.zero_lt_of_lt i.2
      rw [compFun_slice_basepoint _ x₀ γ m, multiBlockSliceField_twist_mul hE x₀ γ h0,
        multiBlockSliceField_multiBlockDualFrame hE v₂ x₀ γ h0 i,
        multiBlockSliceField_multiBlockDualFrame hE v₂ x₀ γ h0 j,
        singleBlockDualFrame_def, singleBlockDualFrame_def, singleBlockKrylovField_dualMul]
      by_cases hij : i.1 + j.1 < k γ
      · rw [dite_eq_left hij, compFun_multiBlockDualFrame_eq_slice hE v₂ x₀ γ h0,
          singleBlockDualFrame_def]
      · rw [dite_eq_right hij, singleBlockKrylovField_eq_zero_of_ge h0
          (compFun_singleBlockInv_mul_zero _ _ (slice_v2_zero hv₂0 x₀ γ h0)) _ (Nat.not_lt.1 hij),
          compFun_zero, compFun_zero]; rfl
    · rw [CommAssocAlgebroid.twist_mul, ← multiBlockPart_multiBlockDualFrame_same hE v₂ α i,
        mul_multiBlockPart_left, mul_multiBlockPart_left, compFun_multiBlockPart_of_ne hγα]
      split_ifs with hij
      · exact (compFun_multiBlockDualFrame_of_ne hE v₂ hγα ⟨i.1 + j.1, hij⟩ m).symm
      · exact (compFun_zero U _).symm
  · rw [dite_eq_right hαβ, CommAssocAlgebroid.twist_mul, mul_multiBlockDualFrame_of_ne hE hαβ i j]
    exact (congrArg (· (multiBlockInv hE))
      (multiBlockFManifold k U).mul.map_zero).trans (LinearMap.zero_apply _)

/-- Dual `F`-manifold multiplication law `v_{i(α)} * v_{j(β)} = δ_{αβ} v_{(i+j)(α)}`. -/
theorem multiBlockDualFrame_dualFManifold_mul {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)}
    (hPs : (multiBlockFManifold k U).IsPseudoeventualIdentity (multiBlockUnit k U) E)
    (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E) (multiBlockFlatIndex (k) ⟨(α),
        (⟨0, h0⟩)⟩) x ≠ 0)) (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂)
        (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) = 0))
    (α : Fin r) (i : Fin (k α)) (β : Fin r) (j : Fin (k β)) :
    ((multiBlockFManifold k U).dualFManifold (multiBlockUnit_isIdentitySection k U) hPs
        (multiBlockInv_mul hE)).mul
        (multiBlockDualFrame hE v₂ α i) (multiBlockDualFrame hE v₂ β j) =
      if _ : α = β then
        if hij : i.1 + j.1 < k α then multiBlockDualFrame hE v₂ α ⟨i.1 + j.1, hij⟩ else 0
      else 0 :=
  (congrArg (fun C ↦ C.mul (multiBlockDualFrame hE v₂ α i) (multiBlockDualFrame hE v₂ β j))
    ((multiBlockFManifold k U).dualFManifold_toCommAssocAlgebroid
      (multiBlockUnit_isIdentitySection k U) hPs (multiBlockInv_mul hE))).trans
    (multiBlockDualFrame_dualMul hE hv₂0 α i β j)

end DualMulAndRecursion

/-! ### 3. Recurrences, Diagonal Nonvanishing & Linear Independence -/

section RecurrencesAndIndependence

variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}

/-- First multi-block component recurrence for `multiBlockDualFrame` (`2 ≤ j.1 ≤ J.1`). -/
theorem compFun_multiBlockDualFrame_ffsim {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0,
        h0⟩)⟩) = 0)) (α : Fin r) {j J : Fin (k α)} (hj : 2 ≤ j.1) (hjJ : j.1 ≤ J.1)
    (x : U) :
    compFun (multiBlockDualFrame hE v₂ α j) (multiBlockFlatIndex (k) ⟨(α), (J)⟩) x =
      -(compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨0, by omega⟩)⟩) x)⁻¹ * (∑ s : Fin (J.1 - j.1),
        compFun (multiBlockDualFrame hE v₂ α j) (multiBlockFlatIndex (k) ⟨(α), (⟨J.1 - (s.1 + 1), by
            omega⟩)⟩) x *
          compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨s.1 + 1, by omega⟩)⟩) x) +
      (compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨0, by omega⟩)⟩) x)⁻¹ * ∑ s : Fin J.1,
        compFun (multiBlockDualFrame hE v₂ α ⟨j.1 - 1, by omega⟩) (multiBlockFlatIndex (k) ⟨(α),
            (⟨s.1, by omega⟩)⟩) x *
          compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨J.1 - s.1, by omega⟩)⟩) x := by
  have h0 : 0 < k α := by omega
  have h := compFun_singleBlockDualFrame_ffsim h0 (multiBlockSliceField_lead_ne_zero hE x α h0)
    (slice_v2_zero hv₂0 x α h0) hj hjJ (multiBlockSliceBasepoint k U x α)
  simp_rw [compFun_multiBlockDualFrame_eq_slice hE v₂ x α h0, compFun_slice_basepoint E x α,
    compFun_slice_basepoint v₂ x α]; exact h

/-- Second multi-block component recurrence for `multiBlockDualFrame` (`2 ≤ j.1 ≤ J.1`). -/
theorem compFun_multiBlockDualFrame_ffhat {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0,
        h0⟩)⟩) = 0)) (α : Fin r) {j J : Fin (k α)} (hj : 2 ≤ j.1) (hjJ : j.1 ≤ J.1)
    (x : U) :
    compFun (multiBlockDualFrame hE v₂ α j) (multiBlockFlatIndex (k) ⟨(α), (J)⟩) x =
      (compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨1, by omega⟩)⟩) x * (compFun E
          (multiBlockFlatIndex (k) ⟨(α), (⟨0, by omega⟩)⟩) x)⁻¹) *
        compFun (multiBlockDualFrame hE v₂ α ⟨j.1 - 1, by omega⟩)
          (multiBlockFlatIndex (k) ⟨(α), (⟨J.1 - 1, by omega⟩)⟩) x -
      (compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨0, by omega⟩)⟩) x)⁻¹ * ∑ s : Fin (J.1 - j.1),
        (compFun (multiBlockDualFrame hE v₂ α j) (multiBlockFlatIndex (k) ⟨(α), (⟨J.1 - (s.1 + 1),
            by omega⟩)⟩) x *
            compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨s.1 + 1, by omega⟩)⟩) x -
          compFun (multiBlockDualFrame hE v₂ α ⟨j.1 - 1, by omega⟩)
            (multiBlockFlatIndex (k) ⟨(α), (⟨J.1 - 1 - (s.1 + 1), by omega⟩)⟩) x *
            compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨s.1 + 2, by omega⟩)⟩) x) := by
  have h0 : 0 < k α := by omega
  have h := compFun_singleBlockDualFrame_ffhat h0 (multiBlockSliceField_lead_ne_zero hE x α h0)
    (slice_v2_zero hv₂0 x α h0) hj hjJ (multiBlockSliceBasepoint k U x α)
  simp_rw [compFun_multiBlockDualFrame_eq_slice hE v₂ x α h0, compFun_slice_basepoint E x α,
    compFun_slice_basepoint v₂ x α]; exact h

/-- Diagonal component formula (`1 ≤ j.1`):
`v_{j(α)}^{j(α)}(x) = (v₂^{1(α)}(x))^j · ((E^{0(α)}(x))^(j - 1))⁻¹`. -/
theorem compFun_multiBlockDualFrame_diag {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0,
        h0⟩)⟩) = 0)) (α : Fin r) {j : Fin (k α)} (hj : 1 ≤ j.1) (x : U) :
    compFun (multiBlockDualFrame hE v₂ α j) (multiBlockFlatIndex (k) ⟨(α), (j)⟩) x =
      (compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨1, by omega⟩)⟩) x) ^ j.1 *
        ((compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨0, by omega⟩)⟩) x) ^ (j.1 - 1))⁻¹ := by
  have h0 : 0 < k α := by omega
  rw [compFun_multiBlockDualFrame_eq_slice hE v₂ x α h0, compFun_slice_basepoint v₂ x α,
    compFun_slice_basepoint E x α]
  exact compFun_singleBlockDualFrame_diag h0 (multiBlockSliceField_lead_ne_zero hE x α h0)
    (slice_v2_zero hv₂0 x α h0) hj (multiBlockSliceBasepoint k U x α)

private theorem multiBlockDualFrame_sum_zero_iff {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (x : U) (c : (α : Fin r) × Fin (k α) → ℝ) :
    (∑ q : (α : Fin r) × Fin (k α), c q • multiBlockDualFrame hE v₂ q.1 q.2 x = 0) ↔
      ∀ (α : Fin r) (h0 : 0 < k α),
        ∑ j : Fin (k α), c ⟨α, j⟩ •
          singleBlockDualFrame h0 (multiBlockSliceField_lead_ne_zero hE x α h0)
            (multiBlockSliceField k U x α v₂) j (multiBlockSliceBasepoint k U x α) = 0 := by
  let eqv := tangentOpenEuclEquiv x
  have hcomp (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α,
      (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) (p :
      Fin (∑ α, k α)) : eqv (X x) p = compFun X p x := by
    rw [tangentOpenEuclEquiv_apply, ← compFun_apply]
  have hLHS (α : Fin r) (m : Fin (k α)) :
      (eqv (∑ q : (β : Fin r) × Fin (k β),
          c q • multiBlockDualFrame hE v₂ q.1 q.2 x)) (multiBlockFlatIndex (k) ⟨(α), (m)⟩) =
        ∑ j : Fin (k α), c ⟨α, j⟩ * compFun (singleBlockDualFrame (Nat.zero_lt_of_lt m.2)
          (multiBlockSliceField_lead_ne_zero hE x α (Nat.zero_lt_of_lt m.2))
          (multiBlockSliceField k U x α v₂) j) m (multiBlockSliceBasepoint k U x α) := by
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_sigma]
    refine (Finset.sum_eq_single α
      (fun β _ hβα ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, PiLp.smul_apply, smul_eq_mul, hcomp,
          compFun_multiBlockDualFrame_of_ne hE v₂ hβα.symm j m, ContMDiffMap.coe_zero,
          Pi.zero_apply, mul_zero])
      (fun hα ↦ absurd (Finset.mem_univ α) hα)).trans (Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, hcomp,
        compFun_multiBlockDualFrame_eq_slice hE v₂ x α (Nat.zero_lt_of_lt m.2)])
  have hRHS (α : Fin r) (h0 : 0 < k α) (m : Fin (k α)) :
      (tangentOpenEuclEquiv (multiBlockSliceBasepoint k U x α) (∑ j : Fin (k α), c ⟨α, j⟩ •
          singleBlockDualFrame h0 (multiBlockSliceField_lead_ne_zero hE x α h0)
            (multiBlockSliceField k U x α v₂) j (multiBlockSliceBasepoint k U x α))) m =
        ∑ j : Fin (k α), c ⟨α, j⟩ * compFun (singleBlockDualFrame h0
          (multiBlockSliceField_lead_ne_zero hE x α h0)
          (multiBlockSliceField k U x α v₂) j) m (multiBlockSliceBasepoint k U x α) := by
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, tangentOpenEuclEquiv_apply, ← compFun_apply]
  rw [← eqv.map_eq_zero_iff, PiLp.ext_iff]
  refine ⟨fun h α h0 ↦ (tangentOpenEuclEquiv (multiBlockSliceBasepoint k U x α)).injective ?_,
    fun h p ↦ ?_⟩
  · rw [map_zero, PiLp.ext_iff]; intro m
    rw [hRHS α h0 m, ← hLHS α m, h (multiBlockFlatIndex (k) ⟨(α), (m)⟩), PiLp.zero_apply,
        PiLp.zero_apply]
  · obtain ⟨⟨α, m⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
    have hpt := congrArg (fun v ↦ tangentOpenEuclEquiv (multiBlockSliceBasepoint k U x α) v m)
      (h α (Nat.zero_lt_of_lt m.2))
    rw [map_zero, PiLp.zero_apply, hRHS α (Nat.zero_lt_of_lt m.2) m] at hpt
    rw [PiLp.zero_apply, hLHS α m, hpt]

/-- Sharp pointwise linear independence criterion for the flattened `multiBlockDualFrame`:
the `∑ α, k α` frame vectors at `x` are linearly independent iff every block with `1 < k α` has
nonzero subdiagonal component `v₂^{1(α)}(x) ≠ 0`. -/
theorem multiBlockDualFrame_linearIndependent_iff {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0,
        h0⟩)⟩) = 0)) (x : U) :
    LinearIndependent ℝ (fun p : Fin (∑ α, k α) ↦
        let ⟨α, j⟩ := (multiBlockFlatIndex k).symm p; multiBlockDualFrame hE v₂ α j x) ↔
      ∀ (α : Fin r) (h2 : 1 < k α), compFun v₂ (multiBlockFlatIndex (k) ⟨(α), (⟨1, h2⟩)⟩) x ≠ 0 :=
          by
  change LinearIndependent ℝ ((fun q : (α : Fin r) × Fin (k α) ↦
      multiBlockDualFrame hE v₂ q.1 q.2 x) ∘ (multiBlockFlatIndex k).symm) ↔ _
  rw [linearIndependent_equiv (multiBlockFlatIndex k).symm, Fintype.linearIndependent_iff]
  simp_rw [multiBlockDualFrame_sum_zero_iff hE x]
  refine ⟨fun hli α h2 ↦ ?_, fun hv2 c hc ⟨α, j⟩ ↦ ?_⟩
  · have h0 : 0 < k α := lt_trans zero_lt_one h2
    have hli_α : LinearIndependent ℝ (fun j : Fin (k α) ↦
        singleBlockDualFrame h0 (multiBlockSliceField_lead_ne_zero hE x α h0)
          (multiBlockSliceField k U x α v₂) j (multiBlockSliceBasepoint k U x α)) := by
      rw [Fintype.linearIndependent_iff]; intro d hd j; classical
      let c : (β : Fin r) × Fin (k β) → ℝ := fun q ↦ if h : q.1 = α then d (h ▸ q.2) else 0
      simpa [c] using hli c (fun β hβ ↦ by
        by_cases hβα : β = α
        · subst hβα; simpa [c] using hd
        · exact Finset.sum_eq_zero fun i _ ↦ by simp [c, hβα]) ⟨α, j⟩
    have hne := (singleBlockDualFrame_linearIndependent_iff h0
      (multiBlockSliceField_lead_ne_zero hE x α h0)
      (slice_v2_zero hv₂0 x α h0) (multiBlockSliceBasepoint k U x α)).1 hli_α h2
    rwa [compFun_multiBlockSliceField_apply, multiBlockSliceMap_basepoint] at hne
  · have h0 : 0 < k α := Nat.zero_lt_of_lt j.2
    have hli_α := (singleBlockDualFrame_linearIndependent_iff h0
      (multiBlockSliceField_lead_ne_zero hE x α h0)
      (slice_v2_zero hv₂0 x α h0) (multiBlockSliceBasepoint k U x α)).2 fun h2 ↦ by
      rw [compFun_multiBlockSliceField_apply, multiBlockSliceMap_basepoint]; exact hv2 α h2
    exact Fintype.linearIndependent_iff.1 hli_α (fun i ↦ c ⟨α, i⟩) (hc α h0) j

end RecurrencesAndIndependence

/-! ### 4. Weak-Eventual Closure & Coordinate Support -/

section ClosureAndSupport

variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}

private theorem isWeak_multiBlockInv {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hEw : IsMultiBlockWeakEventualIdentity E) :
    IsMultiBlockWeakEventualIdentity (multiBlockInv hE) := by
  have hmul : (multiBlockFManifold k U).tangentFAlgebroid.mul (multiBlockInv hE) E =
      multiBlockUnit k U := by rw [mb_tangent_mul_eq]; exact multiBlockInv_mul hE
  exact (isWeak_iff_mb_tangent _).2
    (((multiBlockFManifold k U).tangentFAlgebroid.isPseudoeventualIdentity_inv_iff
      mb_unit_tangent_id hmul).2 ((isWeak_iff_mb_tangent _).1 hEw))

/-- Weak-eventual identity closure for every dual frame vector field
`multiBlockDualFrame hE v₂ α i`. -/
theorem multiBlockDualFrame_isWeakEventualIdentity {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hEw : IsMultiBlockWeakEventualIdentity E) (hv₂w : IsMultiBlockWeakEventualIdentity v₂)
    (α : Fin r) (i : Fin (k α)) :
    IsMultiBlockWeakEventualIdentity (multiBlockDualFrame hE v₂ α i) := by
  have hEp : IsMultiBlockWeakEventualIdentity (multiBlockPart α E) :=
    (isMultiBlockWeakEventualIdentity_iff_atlas _).2
      (((isMultiBlockWeakEventualIdentity_iff_atlas E).1 hEw).multiBlockPart α)
  have hv₂p : IsMultiBlockWeakEventualIdentity (multiBlockPart α v₂) :=
    (isMultiBlockWeakEventualIdentity_iff_atlas _).2
      (((isMultiBlockWeakEventualIdentity_iff_atlas v₂).1 hv₂w).multiBlockPart α)
  have hIp := isWeak_multiBlockInv hE hEw
  rw [multiBlockDualFrame_def, isWeak_iff_mb_tangent, ← mb_tangent_mul_eq,
    ← mb_tangent_powSection_eq]
  exact ((isWeak_iff_mb_tangent _).1 hEp).mul mb_unit_tangent_id
    ((((isWeak_iff_mb_tangent _).1 hIp).mul mb_unit_tangent_id
      ((isWeak_iff_mb_tangent _).1 hv₂p)).powSection mb_unit_tangent_id i.1)

/-- Decoupled triangular PDE (`IsMultiBlockAtlas`) closure for `multiBlockDualFrame`. -/
theorem multiBlockDualFrame_isMultiBlockAtlas {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (hEw : IsMultiBlockWeakEventualIdentity E) (hv₂w : IsMultiBlockWeakEventualIdentity v₂)
    (α : Fin r) (i : Fin (k α)) :
    IsMultiBlockAtlas (multiBlockDualFrame hE v₂ α i) :=
  (isMultiBlockWeakEventualIdentity_iff_atlas _).1
    (multiBlockDualFrame_isWeakEventualIdentity hE hEw hv₂w α i)

/-- Every level-`i` sum `∑ α : Fin r, v_{i(α)}` across all blocks of size `> i` is a multi-block
weak-eventual identity. -/
theorem multiBlockDualFrame_levelSum_isWeakEventualIdentity {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ
    (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace
    ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)}
    (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E) (multiBlockFlatIndex (k) ⟨(α),
        (⟨0, h0⟩)⟩) x ≠ 0)) (hEw : IsMultiBlockWeakEventualIdentity E)
    (hv₂w : IsMultiBlockWeakEventualIdentity v₂) (i : ℕ) :
    IsMultiBlockWeakEventualIdentity
      (∑ α : Fin r, if hi : i < k α then multiBlockDualFrame hE v₂ α ⟨i, hi⟩ else 0) := by
  rw [isWeak_iff_mb_tangent]
  have hzero : (multiBlockFManifold k U).tangentFAlgebroid.IsPseudoeventualIdentity
      (multiBlockUnit k U) 0 := by
    rw [show (0 : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α,
        (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) =
        (0 : ℝ) • multiBlockUnit k U by rw [zero_smul]]
    exact mb_unit_tangent_id.isPseudoeventualIdentity.const_smul 0
  have hfin (s : Finset (Fin r)) :
      (multiBlockFManifold k U).tangentFAlgebroid.IsPseudoeventualIdentity (multiBlockUnit k U)
        (∑ α ∈ s, if hi : i < k α then multiBlockDualFrame hE v₂ α ⟨i, hi⟩ else 0) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact hzero
    | insert α s hα ih =>
      rw [Finset.sum_insert hα]
      refine (?_ : (multiBlockFManifold k U).tangentFAlgebroid.IsPseudoeventualIdentity
        _ _).add ih
      split_ifs with hi
      · exact (isWeak_iff_mb_tangent _).1
          (multiBlockDualFrame_isWeakEventualIdentity hE hEw hv₂w α ⟨i, hi⟩)
      · exact hzero
  exact hfin Finset.univ

/-- Coordinate-support theorem for `multiBlockDualFrame`: `∂_{β,l} (v_{j(α)}^{J(α)}) = 0` whenever
`β ≠ α` or (`j.1 ≤ J.1` and `J.1 - j.1 + 1 < l.1`), so `v_{j(α)}^{J(α)}` (`j ≤ J`) depends only on
the first `J - j + 2` coordinates of block `α`. -/
theorem coordDeriv_compFun_multiBlockDualFrame_eq_zero {E v₂ : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin
    (∑ α, (k) α))))) : (U) → Type _)⟯)}
    (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E) (multiBlockFlatIndex (k) ⟨(α),
        (⟨0, h0⟩)⟩) x ≠ 0)) (hEw : IsMultiBlockWeakEventualIdentity E)
    (hv₂w : IsMultiBlockWeakEventualIdentity v₂) (hv₂0 : (∀ (α : Fin (r)) (h0 : 0 < (k) α), compFun
        (v₂) (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) = 0))
    {α β : Fin r} (j J : Fin (k α)) (l : Fin (k β))
    (hsup : β ≠ α ∨ (j.1 ≤ J.1 ∧ J.1 - j.1 + 1 < l.1)) :
    coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) (compFun (multiBlockDualFrame hE v₂ α j)
        (multiBlockFlatIndex (k) ⟨(α), (J)⟩)) = 0 := by
  by_cases hβα : β = α
  · subst hβα; rcases hsup with hne | ⟨hjJ, hl⟩
    · exact absurd rfl hne
    · ext x₀; have h0 : 0 < k β := Nat.zero_lt_of_lt j.2
      have hEw_s : IsSingleBlockWeakEventualIdentity (multiBlockSliceField k U x₀ β E) :=
        (isSingleBlockWeakEventualIdentity_iff _).2 <|
          (singleBlock_isPseudoeventualIdentity_iff_atlas _ _).2 <|
            ((isMultiBlockAtlas_iff_slice E).1
              ((isMultiBlockWeakEventualIdentity_iff_atlas E).1 hEw)).2 x₀ β
      have hv₂w_s : IsSingleBlockWeakEventualIdentity (multiBlockSliceField k U x₀ β v₂) :=
        (isSingleBlockWeakEventualIdentity_iff _).2 <|
          (singleBlock_isPseudoeventualIdentity_iff_atlas _ _).2 <|
            ((isMultiBlockAtlas_iff_slice v₂).1
              ((isMultiBlockWeakEventualIdentity_iff_atlas v₂).1 hv₂w)).2 x₀ β
      have hpt := congrArg (· (multiBlockSliceBasepoint k U x₀ β))
        (coordDeriv_compFun_singleBlockDualFrame_eq_zero h0
          (multiBlockSliceField_lead_ne_zero hE x₀ β h0) hEw_s hv₂w_s
          (slice_v2_zero hv₂0 x₀ β h0) hjJ (k := l) hl)
      rwa [← multiBlockSliceField_multiBlockDualFrame hE v₂ x₀ β h0 j,
        coordDeriv_compFun_multiBlockSliceField, multiBlockSliceMap_basepoint] at hpt
  · exact (multiBlockDualFrame_isMultiBlockAtlas hE hEw hv₂w α j).coordDeriv_eq_zero_of_ne J l hβα

end ClosureAndSupport


end Papers.arxiv_2407_06368
