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

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2407_06368.RegularModel
public import Papers.arxiv_2407_06368.SingleBlockAtlas
public import Papers.arxiv_2407_06368.SingleBlockDualAlgebra

/-!
# Eventual Identities on Multiple Jordan Blocks and Block-Toeplitz Nijenhuis Operators

PDE characterization of pseudoeventual, eventual, and Manin eventual identities on
`multiBlockFManifold k U` via block decoupling and smooth block-slice restriction to
`SingleBlockAtlas`, compatibility, Euler identity, dual product, and block-Toeplitz Nijenhuis
matrices under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_06368.IsMultiBlockAtlas`, `Papers.arxiv_2407_06368.multiBlockSliceField`,
  `Papers.arxiv_2407_06368.isMultiBlockAtlas_iff_slice`: decoupled multi-block PDE system and
  block-slice reduction.
* `Papers.arxiv_2407_06368.multiBlock_isPseudoeventualIdentity_iff_lieReg`,
  `Papers.arxiv_2407_06368.multiBlock_lieReg_iff_crossZero_and_star`,
  `Papers.arxiv_2407_06368.multiBlock_isEventualIdentity_iff_atlas`,
  `Papers.arxiv_2407_06368.multiBlock_atlas_compat`,
  `Papers.arxiv_2407_06368.multiBlockEuler_isManinEventualIdentity`,
  `Papers.arxiv_2407_06368.multiBlock_dualMul_coordField`: cross-block decoupling, Theorem 3.1
  characterization, Remark 3.2 compatibility, Example 3.5 Euler field, and Remark 3.6 dual
  structure constants.
* `Papers.arxiv_2407_06368.multiBlockNijenhuisMatrix`,
  `Papers.arxiv_2407_06368.toMatrix_multiBlock_bundleMul`,
  `Papers.arxiv_2407_06368.multiBlock_nijenhuisTorsion_mulEnd_eq_zero_of_isEventualIdentity`,
  `Papers.arxiv_2407_06368.multiBlock_regular_eventualIdentity_nonvacuous`: block-Toeplitz
  Nijenhuis operator matrix, torsion vanishing, and arbitrary-block non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`):
  * Section 3.1 (lines 880–970): decoupling, Theorem 3.1, Remark 3.2, Example 3.5, and Remark 3.6.
  * Section 4 (lines 1054–1070): block-Toeplitz Nijenhuis operator matrix and torsion vanishing.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2407_06368
open Bundle FiberBundle Manifold TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff Topology

private theorem mbF_inj {r : ℕ} {k : Fin r → ℕ} {α β : Fin r} {i : Fin (k α)} {j : Fin (k β)}
    (h : (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = (multiBlockFlatIndex (k) ⟨(β), (j)⟩)) : α = β ∧ HEq
        i j := by
  have e := (multiBlockFlatIndex k).injective h; exact ⟨congrArg Sigma.fst e, (Sigma.ext_iff.1 e).2⟩
private theorem mbF_val_eq {r : ℕ} {k : Fin r → ℕ} {β : Fin r} {a b : Fin (k β)}
    (h : (multiBlockFlatIndex (k) ⟨(β), (a)⟩) = (multiBlockFlatIndex (k) ⟨(β), (b)⟩)) : a.1 = b.1 :=
        congrArg Fin.val (eq_of_heq (mbF_inj h).2)
private theorem fin_mk_eq {n : ℕ} (a : ℕ) {ha : a < n} (v : Fin n) (h : a = v.1) :
    (⟨a, ha⟩ : Fin n) = v := Fin.ext h
/-! ### 1. Multi-Block Triangular Atlas PDE System -/
section AtlasSystem
variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}
/-- Right-hand side of the multi-block eventual-identity PDE system (`0`-indexed). -/
def multiBlockAtlasRHS (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ
    (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type
    _)⟯)) (α : Fin r) (m : Fin (k α)) (β : Fin r) (l : Fin (k β)) :
    (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯) := if β = α then (if (l).1 ≤ (m).1
        then (if h : 1 < (k) (α) ∧ (m).1 - (l).1 + 1 < (k) (α) then ((l).1 : ℝ) • (coordDeriv
        (multiBlockFlatIndex (k) ⟨(α), (⟨1, h.1⟩)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α),
        (⟨(m).1 - (l).1 + 1, h.2⟩)⟩))) else 0) - (((l).1 : ℝ) - 1) • (coordDeriv
        (multiBlockFlatIndex (k) ⟨(α), (⟨0, lt_of_le_of_lt (Nat.zero_le _) (m).2⟩)⟩) (compFun (E)
        (multiBlockFlatIndex (k) ⟨(α), (⟨(m).1 - (l).1, lt_of_le_of_lt (Nat.sub_le _ _) (m).2⟩)⟩)))
        else 0) else 0
/-- Definitional unfolding of `multiBlockAtlasRHS`. -/
theorem multiBlockAtlasRHS_def (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) (α : Fin r) (m : Fin (k α)) (β : Fin r)
    (l : Fin (k β)) :
    multiBlockAtlasRHS E α m β l = if β = α then (if (l).1 ≤ (m).1 then (if h : 1 < (k) (α) ∧ (m).1
        - (l).1 + 1 < (k) (α) then ((l).1 : ℝ) • (coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨1,
        h.1⟩)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (⟨(m).1 - (l).1 + 1, h.2⟩)⟩))) else 0) -
        (((l).1 : ℝ) - 1) • (coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨0, lt_of_le_of_lt
        (Nat.zero_le _) (m).2⟩)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (⟨(m).1 - (l).1,
        lt_of_le_of_lt (Nat.sub_le _ _) (m).2⟩)⟩))) else 0) else 0 := (rfl)
/-- Cross-block entries (`β ≠ α`) of `multiBlockAtlasRHS` vanish. -/
theorem multiBlockAtlasRHS_of_ne (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) {α : Fin r} (m : Fin (k α)) {β : Fin r}
    (l : Fin (k β)) (h : β ≠ α) :
    multiBlockAtlasRHS E α m β l = 0 := by rw [multiBlockAtlasRHS_def, ite_eq_right h]
/-- Intra-block (`β = α`) unfolding of `multiBlockAtlasRHS`. -/
theorem multiBlockAtlasRHS_same (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) (α : Fin r) (m l : Fin (k α)) :
    multiBlockAtlasRHS E α m α l = (if (l).1 ≤ (m).1 then (if h : 1 < (k) (α) ∧ (m).1 - (l).1 + 1 <
        (k) (α) then ((l).1 : ℝ) • (coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨1, h.1⟩)⟩) (compFun
        (E) (multiBlockFlatIndex (k) ⟨(α), (⟨(m).1 - (l).1 + 1, h.2⟩)⟩))) else 0) - (((l).1 : ℝ) -
        1) • (coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨0, lt_of_le_of_lt (Nat.zero_le _)
        (m).2⟩)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (⟨(m).1 - (l).1, lt_of_le_of_lt
        (Nat.sub_le _ _) (m).2⟩)⟩))) else 0) := by
  rw [multiBlockAtlasRHS_def, ite_eq_left rfl]
/-- Above the intra-block diagonal (`m < l`), `multiBlockAtlasRHS E α m α l` vanishes. -/
theorem multiBlockAtlasRHS_of_gt (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) (α : Fin r) {m l : Fin (k α)} (h : m.1 < l.1) :
    multiBlockAtlasRHS E α m α l = 0 := by rw [multiBlockAtlasRHS_same, ite_eq_right (by omega)]
/-- Block-decoupled lower-triangular eventual-identity PDE system on `multiBlockFManifold k U`. -/
def IsMultiBlockAtlas (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin
    (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) :
    Prop := (∀ (α : Fin (r)) (m : Fin ((k) α)) (β : Fin (r)) (l : Fin ((k) β)), (coordDeriv
    (multiBlockFlatIndex (k) ⟨(β), (l)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (m)⟩))) =
    multiBlockAtlasRHS (E) α m β l)
/-- Definitional unfolding of `IsMultiBlockAtlas`. -/
theorem isMultiBlockAtlas_def (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) : IsMultiBlockAtlas E = (∀ (α : Fin (r)) (m : Fin ((k) α)) (β : Fin
    (r)) (l : Fin ((k) β)), (coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) (compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (m)⟩))) = multiBlockAtlasRHS (E) α m β l) := (rfl)
@[simp, grind =] theorem isMultiBlockAtlas_iff (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)) :
    IsMultiBlockAtlas E ↔ (∀ (α : Fin (r)) (m : Fin ((k) α)) (β : Fin (r)) (l : Fin ((k) β)),
        (coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α),
        (m)⟩))) = multiBlockAtlasRHS (E) α m β l) := Iff.rfl
/-- Cross-block coordinate independence under `IsMultiBlockAtlas`: `β ≠ α → ∂_{β,l} E^{α,m} = 0`. -/
theorem IsMultiBlockAtlas.coordDeriv_eq_zero_of_ne {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (h : IsMultiBlockAtlas E)
    {α : Fin r} (m : Fin (k α)) {β : Fin r} (l : Fin (k β)) (hβα : β ≠ α) :
    (coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α),
        (m)⟩))) = 0 := (h α m β l).trans (multiBlockAtlasRHS_of_ne E m l hβα)
/-- Intra-block lower-triangularity under `IsMultiBlockAtlas`: `m < l → ∂_{α,l} E^{α,m} = 0`. -/
theorem IsMultiBlockAtlas.coordDeriv_eq_zero_of_lt {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (h : IsMultiBlockAtlas E)
    (α : Fin r) {m l : Fin (k α)} (hml : m.1 < l.1) :
    (coordDeriv (multiBlockFlatIndex (k) ⟨(α), (l)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α),
        (m)⟩))) = 0 := (h α m α l).trans (multiBlockAtlasRHS_of_gt E α hml)
/-- Restriction along an open inclusion `V ≤ U` preserves `IsMultiBlockAtlas`. -/
theorem IsMultiBlockAtlas.restrict {V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))} (hVU :
    V ≤ U)
    {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)} (h :
        IsMultiBlockAtlas E) : IsMultiBlockAtlas (restrictVectorField hVU E) := by
  intro α m β l; rw [compFun_restrictVectorField, ← restrictSmoothFun_coordDeriv, h α m β l,
    multiBlockAtlasRHS_def, multiBlockAtlasRHS_def]; split_ifs <;> simp [Algebra.smul_def]
end AtlasSystem
/-! ### 2. Smooth Block-Slice Embedding Bridge to `SingleBlockAtlas` -/
section BlockSlice
variable {r : ℕ} (k : Fin r → ℕ)
private def multiBlockEmbedCLM (α : Fin r) : (EuclideanSpace ℝ (Fin (k α))) →L[ℝ] (EuclideanSpace ℝ
    (Fin (∑ β : Fin r, k β))) :=
  ∑ i : Fin (k α), (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
    (EuclideanSpace.basisFun (Fin (∑ β : Fin r, k β)) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩))
private theorem multiBlockEmbedCLM_apply (α : Fin r) (y : (EuclideanSpace ℝ (Fin (k α)))) (p : Fin
    (∑ β, k β)) :
    multiBlockEmbedCLM k α y p = ∑ i : Fin (k α), if p = (multiBlockFlatIndex (k) ⟨(α), (i)⟩) then y
        i else 0 := by
  simp only [multiBlockEmbedCLM, sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero]
private theorem multiBlockEmbedCLM_apply_same (α : Fin r) (y : (EuclideanSpace ℝ (Fin (k α)))) (i :
    Fin (k α)) :
    multiBlockEmbedCLM k α y (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = y i :=
  (multiBlockEmbedCLM_apply k α y (multiBlockFlatIndex (k) ⟨(α), (i)⟩)).trans <|
    (Finset.sum_eq_single i (fun _ _ hj ↦ ite_eq_right fun h ↦ hj (eq_of_heq (mbF_inj h).2).symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (ite_eq_left rfl)
private theorem multiBlockEmbedCLM_apply_ne {α β : Fin r} (h : β ≠ α) (y : (EuclideanSpace ℝ (Fin (k
    α))))
    (j : Fin (k β)) : multiBlockEmbedCLM k α y (multiBlockFlatIndex (k) ⟨(β), (j)⟩) = 0 :=
  (multiBlockEmbedCLM_apply k α y _).trans <|
    Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun heq ↦ h (mbF_inj heq).1
private theorem multiBlockEmbedCLM_basisFun (α : Fin r) (i : Fin (k α)) :
    multiBlockEmbedCLM k α (EuclideanSpace.basisFun (Fin (k α)) ℝ i) =
      EuclideanSpace.basisFun (Fin (∑ β : Fin r, k β)) ℝ (multiBlockFlatIndex (k) ⟨(α), (i)⟩) := by
  ext p; obtain ⟨⟨β, j⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p; by_cases hβα : β = α
  · subst hβα; rw [multiBlockEmbedCLM_apply_same, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, PiLp.single_apply]; by_cases hij : j = i
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij (eq_of_heq (mbF_inj h).2))]
  · rw [multiBlockEmbedCLM_apply_ne k hβα, EuclideanSpace.basisFun_apply, PiLp.single_apply,
      ite_eq_right (fun h ↦ hβα (mbF_inj h).1)]
private def multiBlockProjCLM (α : Fin r) : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β))) →L[ℝ]
    (EuclideanSpace ℝ (Fin (k α))) :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun z ↦ WithLp.toLp 2 fun i ↦ z (multiBlockFlatIndex (k) ⟨(α), (i)⟩), fun _ _ ↦ rfl⟩, fun _ _
        ↦ rfl⟩
/-- Replace the `α`-th block coordinates of `z` by `y`, leaving all other blocks unchanged. -/
def multiBlockUpdateBlock (z : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))) (α : Fin r) (y :
    (EuclideanSpace ℝ (Fin (k α)))) :
    (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β))) :=
  z - multiBlockEmbedCLM k α (multiBlockProjCLM k α z) + multiBlockEmbedCLM k α y
@[simp] theorem multiBlockUpdateBlock_apply_same (z : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β))))
    (α : Fin r)
    (y : (EuclideanSpace ℝ (Fin (k α)))) (i : Fin (k α)) : multiBlockUpdateBlock k z α y
        (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = y i := by
  dsimp only [multiBlockUpdateBlock]; rw [PiLp.add_apply, PiLp.sub_apply,
    multiBlockEmbedCLM_apply_same, multiBlockEmbedCLM_apply_same]
  change z (multiBlockFlatIndex (k) ⟨(α), (i)⟩) - z (multiBlockFlatIndex (k) ⟨(α), (i)⟩) + y i = y
      i; rw [sub_self, zero_add]
@[simp] theorem multiBlockUpdateBlock_apply_ne (z : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))) {α
    β : Fin r}
    (h : β ≠ α) (y : (EuclideanSpace ℝ (Fin (k α)))) (j : Fin (k β)) :
    multiBlockUpdateBlock k z α y (multiBlockFlatIndex (k) ⟨(β), (j)⟩) = z (multiBlockFlatIndex (k)
        ⟨(β), (j)⟩) := by
  dsimp only [multiBlockUpdateBlock]; rw [PiLp.add_apply, PiLp.sub_apply,
    multiBlockEmbedCLM_apply_ne k h, multiBlockEmbedCLM_apply_ne k h, sub_zero, add_zero]
variable (U : Opens ((EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))))
/-- Open `α`-block coordinate slice `{y | multiBlockUpdateBlock k x₀ α y ∈ U}` through `x₀ : U`. -/
def multiBlockSliceOpen (x₀ : U) (α : Fin r) : Opens ((EuclideanSpace ℝ (Fin (k α)))) :=
  ⟨{y | multiBlockUpdateBlock k (x₀ : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))) α y ∈ U},
    U.isOpen.preimage (continuous_const.add (multiBlockEmbedCLM k α).continuous)⟩
@[simp] theorem mem_multiBlockSliceOpen_iff (x₀ : U) (α : Fin r) (y : (EuclideanSpace ℝ (Fin (k
    α)))) :
    y ∈ multiBlockSliceOpen k U x₀ α ↔
      multiBlockUpdateBlock k (x₀ : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))) α y ∈ U := Iff.rfl
/-- Smooth `α`-block slice inclusion map `multiBlockSliceOpen k U x₀ α → U`. -/
def multiBlockSliceMap (x₀ : U) (α : Fin r) :
    C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (k α)))), multiBlockSliceOpen k U x₀ α; (𝓘(ℝ, EuclideanSpace ℝ
        (Fin (∑ β : Fin r, k β)))), U⟯ :=
  ⟨fun y ↦ ⟨multiBlockUpdateBlock k (x₀ : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))) α (y :
      (EuclideanSpace ℝ (Fin (k α)))), y.2⟩,
    (ContMDiff.subtypeVal_comp_iff U _).1 <|
      contMDiff_const.add ((multiBlockEmbedCLM k α).contMDiff.comp contMDiff_subtype_val)⟩
@[simp] theorem coe_multiBlockSliceMap_apply (x₀ : U) (α : Fin r)
    (y : multiBlockSliceOpen k U x₀ α) : ((multiBlockSliceMap k U x₀ α y : U) :
      (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))) = multiBlockUpdateBlock k (x₀ : _) α (y :
          (EuclideanSpace ℝ (Fin (k α)))) := (rfl)
/-- Basepoint coordinate projection of `x₀` inside `multiBlockSliceOpen k U x₀ α`. -/
def multiBlockSliceBasepoint (x₀ : U) (α : Fin r) : multiBlockSliceOpen k U x₀ α :=
  ⟨multiBlockProjCLM k α (x₀ : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))), by
    rw [mem_multiBlockSliceOpen_iff, multiBlockUpdateBlock, sub_add_cancel]; exact x₀.2⟩
@[simp] theorem multiBlockSliceMap_basepoint (x₀ : U) (α : Fin r) :
    multiBlockSliceMap k U x₀ α (multiBlockSliceBasepoint k U x₀ α) = x₀ := by
  ext p; rw [coe_multiBlockSliceMap_apply]
  dsimp only [multiBlockSliceBasepoint, multiBlockUpdateBlock]; rw [sub_add_cancel]
/-- Pullback derivative formula along `multiBlockSliceMap` in block coordinate `i : Fin (k α)`. -/
theorem coordDeriv_comp_multiBlockSliceMap (x₀ : U) (α : Fin r) (f : (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ
    (Fin (∑ α, (k) α)))), (U); ℝ⟯)) (i : Fin (k α))
    (y : multiBlockSliceOpen k U x₀ α) : coordDeriv i (f.comp (multiBlockSliceMap k U x₀ α)) y =
      coordDeriv (multiBlockFlatIndex (k) ⟨(α), (i)⟩) f (multiBlockSliceMap k U x₀ α y) := by
  classical
  let x : U := multiBlockSliceMap k U x₀ α y
  let F : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β))) → ℝ := fun z ↦ if hz : z ∈ U then f ⟨z, hz⟩
      else 0
  have hF_eq : (F ∘ (Subtype.val : U → _)) = f := funext fun w ↦ dite_eq_left w.2
  have hF_fd : HasFDerivAt F (fderiv ℝ F (x : _))
      (multiBlockUpdateBlock k (x₀ : _) α (y : (EuclideanSpace ℝ (Fin (k α))))) :=
    ((contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 (by
      change ContMDiffAt _ 𝓘(ℝ) ∞ (F ∘ Subtype.val) x; rw [hF_eq]; exact f.contMDiff.contMDiffAt
      ))).differentiableAt (by simp)).hasFDerivAt
  have hG_eq : ((F ∘ multiBlockUpdateBlock k (x₀ : _) α) ∘ Subtype.val) =
      (f.comp (multiBlockSliceMap k U x₀ α) : multiBlockSliceOpen k U x₀ α → ℝ) :=
    funext fun w ↦ dite_eq_left w.2
  have hUpd : HasFDerivAt (multiBlockUpdateBlock k (x₀ : _) α)
      (0 + multiBlockEmbedCLM k α) (y : (EuclideanSpace ℝ (Fin (k α)))) :=
    (hasFDerivAt_const _ (y : (EuclideanSpace ℝ (Fin (k α))))).add (multiBlockEmbedCLM k
        α).hasFDerivAt
  rw [coordDeriv_apply_of_eventuallyEq i _ (Filter.EventuallyEq.of_eq hG_eq),
    coordDeriv_apply_of_eventuallyEq (multiBlockFlatIndex (k) ⟨(α), (i)⟩) f
        (Filter.EventuallyEq.of_eq hF_eq),
    (hF_fd.comp (y : (EuclideanSpace ℝ (Fin (k α)))) hUpd).fderiv, ContinuousLinearMap.comp_apply,
        add_apply,
    zero_apply, zero_add, multiBlockEmbedCLM_basisFun]
/-- Induced smooth vector field on `multiBlockSliceOpen k U x₀ α` for block `α`. -/
def multiBlockSliceField (x₀ : U) (α : Fin r) (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)) :
    Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (k α)))); (EuclideanSpace ℝ (Fin (k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (k α))))) : multiBlockSliceOpen k U x₀ α → Type _)⟯
          :=
  ∑ i : Fin (k α), ((compFun E (multiBlockFlatIndex (k) ⟨(α), (i)⟩)).comp (multiBlockSliceMap k U x₀
      α)) •
    coordField (multiBlockSliceOpen k U x₀ α) i
@[simp] theorem compFun_multiBlockSliceField (x₀ : U) (α : Fin r) (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ
    (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace
    ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯))
    (i : Fin (k α)) : compFun (multiBlockSliceField k U x₀ α E) i =
      (compFun E (multiBlockFlatIndex (k) ⟨(α), (i)⟩)).comp (multiBlockSliceMap k U x₀ α) := by
  dsimp only [multiBlockSliceField]; rw [compFun_sum]; exact (Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [compFun_smul, compFun_coordField_of_ne _ hj.symm, mul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp)
/-- Pointwise component formula for `multiBlockSliceField k U x₀ α E`. -/
theorem compFun_multiBlockSliceField_apply (x₀ : U) (α : Fin r) (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ
    (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace
    ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) (i : Fin (k α))
    (y : multiBlockSliceOpen k U x₀ α) : compFun (multiBlockSliceField k U x₀ α E) i y =
      compFun E (multiBlockFlatIndex (k) ⟨(α), (i)⟩) (multiBlockSliceMap k U x₀ α y) := by
  rw [compFun_multiBlockSliceField, ContMDiffMap.comp_apply]
/-- Block-slice coordinate derivative identity for `multiBlockSliceField k U x₀ α E`. -/
theorem coordDeriv_compFun_multiBlockSliceField (x₀ : U) (α : Fin r) (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace
    ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ,
    EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯))
    (i m : Fin (k α)) (y : multiBlockSliceOpen k U x₀ α) :
    coordDeriv i (compFun (multiBlockSliceField k U x₀ α E) m) y =
      (coordDeriv (multiBlockFlatIndex (k) ⟨(α), (i)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α),
          (m)⟩))) (multiBlockSliceMap k U x₀ α y) := by
  rw [compFun_multiBlockSliceField]; exact coordDeriv_comp_multiBlockSliceMap k U x₀ α _ i y
/-- `multiBlockSliceField` intertwines `multiBlockFManifold` and `singleBlockFManifold` products. -/
theorem multiBlockSliceField_mul (x₀ : U) (α : Fin r) (X Y : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)) :
    multiBlockSliceField k U x₀ α ((multiBlockFManifold k U).mul X Y) =
      (singleBlockFManifold (k α) (multiBlockSliceOpen k U x₀ α)).mul
        (multiBlockSliceField k U x₀ α X) (multiBlockSliceField k U x₀ α Y) := by
  rw [coordSection_ext_iff]; intro i; ext y; rw [compFun_multiBlockSliceField_apply,
    compFun_multiBlock_mul, compFun_singleBlock_mul]; simp only [ContMDiffMap.coe_sum,
    Finset.sum_apply, apply_ite, ContMDiffMap.coe_mul, ContMDiffMap.coe_zero]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
private theorem singleBlockAtlasRHS_multiBlockSliceField_apply (x₀ : U) (α : Fin r)
    (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) (m l : Fin (k
        α)) (y : multiBlockSliceOpen k U x₀ α) :
    singleBlockAtlasRHS (multiBlockSliceField k U x₀ α E) m l y =
      multiBlockAtlasRHS E α m α l (multiBlockSliceMap k U x₀ α y) := by
  rw [singleBlockAtlasRHS_def, multiBlockAtlasRHS_same]; split_ifs <;>
    simp only [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
      ContMDiffMap.coe_smul, Pi.smul_apply, coordDeriv_compFun_multiBlockSliceField]
end BlockSlice
/-- `IsMultiBlockAtlas` iff cross-block derivatives vanish and block slices are single-block. -/
theorem isMultiBlockAtlas_iff_slice {r : ℕ} {k : Fin r → ℕ}
    {U : Opens ((EuclideanSpace ℝ (Fin (∑ β : Fin r, k β))))} (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin
        (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace
        ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) : IsMultiBlockAtlas E ↔
      (∀ {α β : Fin r}, β ≠ α → ∀ (m : Fin (k α)) (l : Fin (k β)), (coordDeriv (multiBlockFlatIndex
          (k) ⟨(β), (l)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (m)⟩))) = 0) ∧
      ∀ (x₀ : U) (α : Fin r), IsSingleBlockAtlas (multiBlockSliceField k U x₀ α E) := by
  simp_rw [isSingleBlockAtlas_iff]; refine ⟨fun h ↦ ⟨fun hβα m l ↦
    h.coordDeriv_eq_zero_of_ne m l hβα, fun x₀ α m l ↦ ?_⟩, fun ⟨hcross, hslice⟩ α m β l ↦ ?_⟩
  · ext y; rw [coordDeriv_compFun_multiBlockSliceField,
      singleBlockAtlasRHS_multiBlockSliceField_apply, h α m α l]
  · by_cases hβα : β = α
    · subst hβα; ext x₀; simpa only [coordDeriv_compFun_multiBlockSliceField,
        singleBlockAtlasRHS_multiBlockSliceField_apply, multiBlockSliceMap_basepoint] using
        congrArg (fun g ↦ g (multiBlockSliceBasepoint k U x₀ β)) (hslice x₀ β m l)
    · rw [hcross hβα m l, multiBlockAtlasRHS_of_ne E m l hβα]
/-! ### 3. Multi-Block Coordinate Lie Equation, Decoupling, and Eventual Identity Theorem -/
section AbstractFrameHelper
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
local notation "TSec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
private theorem fManifold_hertlingManinTensor_eq (FM : FManifold I M) (E_sec Y Z : TSec) :
    FM.tangentFAlgebroid.hertlingManinTensor E_sec Y Z =
      (LieAlgebroid.tangent I M).bracket E_sec (FM.mul Y Z) -
        FM.mul ((LieAlgebroid.tangent I M).bracket E_sec Y) Z -
        FM.mul Y ((LieAlgebroid.tangent I M).bracket E_sec Z) := by
  rw [FAlgebroid.hertlingManinTensor_def,
    congrArg LieAlgebroid.bracket FM.tangentFAlgebroid_toLieAlgebroid,
    congrArg CommAssocAlgebroid.mul FM.tangentFAlgebroid_toCommAssocAlgebroid]
private theorem fManifold_isPseudoeventual_iff_frame {κ : Type*} [Fintype κ] (FM : FManifold I M)
    (e E_sec : TSec) (B : κ → TSec) (c : TSec → κ → C^∞⟮I, M; ℝ⟯)
    (hspan : ∀ X, ∑ j : κ, c X j • B j = X) : FM.IsPseudoeventualIdentity e E_sec ↔ ∀ j s : κ,
      FM.tangentFAlgebroid.hertlingManinTensor E_sec (B j) (B s) =
        FM.mul (FM.mul ((LieAlgebroid.tangent I M).bracket e E_sec) (B j)) (B s) := by
  let A := FM.tangentFAlgebroid; have hadd (Y₁ Y₂ Z) : A.hertlingManinTensor E_sec (Y₁ + Y₂) Z =
      A.hertlingManinTensor E_sec Y₁ Z + A.hertlingManinTensor E_sec Y₂ Z := by
    simp only [FAlgebroid.hertlingManinTensor_def, map_add, LinearMap.add_apply]; abel
  have hsmul (f : C^∞⟮I, M; ℝ⟯) (Y Z) : A.hertlingManinTensor E_sec (f • Y) Z =
      f • A.hertlingManinTensor E_sec Y Z := by
    rw [FAlgebroid.hertlingManinTensor_def, FAlgebroid.hertlingManinTensor_def, A.mul_smul_left,
      A.bracket_smul_right, A.bracket_smul_right, map_add, LinearMap.add_apply]
    simp only [A.mul_smul_left, smul_sub]; abel
  have hEq (j s : κ) : A.mul (A.mul (A.bracket e E_sec) (B j)) (B s) =
      FM.mul (FM.mul ((LieAlgebroid.tangent I M).bracket e E_sec) (B j)) (B s) := by
    rw [congrArg LieAlgebroid.bracket FM.tangentFAlgebroid_toLieAlgebroid,
      congrArg CommAssocAlgebroid.mul FM.tangentFAlgebroid_toCommAssocAlgebroid]
  rw [isPseudoeventualIdentity_iff, FAlgebroid.isPseudoeventualIdentity_iff]
  refine ⟨fun h j s ↦ (h (B j) (B s)).trans (hEq j s), fun hbasis X Y ↦ ?_⟩
  classical
  have hb (j s : κ) := (hbasis j s).trans (hEq j s).symm
  have hy (j : κ) (t : Finset κ) : A.hertlingManinTensor E_sec (B j) (∑ s ∈ t, c Y s • B s) =
      A.mul (A.mul (A.bracket e E_sec) (B j)) (∑ s ∈ t, c Y s • B s) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert s t hs iht => rw [Finset.sum_insert hs, A.hertlingManinTensor_comm, hadd, hsmul,
        A.hertlingManinTensor_comm E_sec (B s), A.hertlingManinTensor_comm E_sec _ (B j), iht, hb,
        map_add, A.mul_smul_right]
  have hx (u : Finset κ) : A.hertlingManinTensor E_sec (∑ j ∈ u, c X j • B j)
      (∑ s : κ, c Y s • B s) = A.mul (A.mul (A.bracket e E_sec) (∑ j ∈ u, c X j • B j))
        (∑ s : κ, c Y s • B s) := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert j u hj ihu => rw [Finset.sum_insert hj, hadd, hsmul, hy, ihu, map_add, map_add,
        LinearMap.add_apply, A.mul_smul_right, A.mul_smul_left]
  simpa only [hspan] using hx Finset.univ
end AbstractFrameHelper
section MultiBlockLieImplicit
variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}
private theorem compFun_multiBlock_mul_coordField_right (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)) (β : Fin r)
    (s : Fin (k β)) (α : Fin r) (i : Fin (k α)) :
    compFun ((multiBlockFManifold k U).mul X (coordField U (multiBlockFlatIndex (k) ⟨(β), (s)⟩)))
        (multiBlockFlatIndex (k) ⟨(α), (i)⟩) =
      if β = α ∧ s.1 ≤ i.1 then
        compFun X (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - s.1, lt_of_le_of_lt (Nat.sub_le _ _)
            i.2⟩)⟩) else 0 := by
  rw [compFun_multiBlock_mul]; by_cases hβα : β = α
  · cases hβα; have hinner (a : Fin (k β)) : (∑ b : Fin (k β), if a.1 + b.1 = i.1 then
        compFun X (multiBlockFlatIndex (k) ⟨(β), (a)⟩) * compFun (coordField U (multiBlockFlatIndex
            (k) ⟨(β), (s)⟩)) (multiBlockFlatIndex (k) ⟨(β), (b)⟩) else 0) =
        if a.1 + s.1 = i.1 then compFun X (multiBlockFlatIndex (k) ⟨(β), (a)⟩) else 0 :=
      (Finset.sum_eq_single s (fun b _ hb ↦ by
        rw [compFun_coordField_of_ne U (fun h ↦ hb (eq_of_heq (mbF_inj h).2)), mul_zero, ite_self])
        (fun hs ↦ absurd (Finset.mem_univ s) hs)).trans (by rw [compFun_coordField_self, mul_one])
    rw [Finset.sum_congr rfl fun a _ ↦ hinner a]; by_cases hsi : s.1 ≤ i.1
    · rw [ite_eq_left ⟨rfl, hsi⟩]; exact (Finset.sum_eq_single
        ⟨i.1 - s.1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
        (fun a _ ha ↦ ite_eq_right fun h ↦ ha (Fin.ext (by dsimp; omega)))
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (ite_eq_left (by dsimp; omega))
    · rw [ite_eq_right (fun h ↦ hsi h.2), Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)]
  · rw [ite_eq_right (fun h ↦ hβα h.1)]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
      fun _ _ ↦ by rw [compFun_coordField_of_ne U fun h ↦ hβα (mbF_inj h).1.symm, mul_zero,
        ite_self]
private theorem compFun_mb_bracket_coordField_right (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)) (q p : Fin (∑ α, k α)) :
    compFun ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket X
        (coordField U q)) p = -coordDeriv q (compFun X p) := by
  have hc (s) : coordDeriv s (compFun (coordField U q) p) = 0 := by
    rw [compFun_coordField]; split_ifs <;> simp
  rw [compFun_bracket, Finset.sum_eq_single q
    (fun s _ hs ↦ by rw [hc, mul_zero, compFun_coordField_of_ne U hs, zero_mul, sub_zero])
    (fun hq ↦ absurd (Finset.mem_univ q) hq), hc, mul_zero, compFun_coordField_self, one_mul,
    zero_sub]
private theorem compFun_mb_bracket_coordField_left (q : Fin (∑ α, k α)) (X : (Cₛ^∞⟮(𝓘(ℝ,
    EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace
    ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯))
    (p : Fin (∑ α, k α)) :
    compFun ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket
        (coordField U q) X) p = coordDeriv q (compFun X p) := by
  rw [LieAlgebroid.bracket_swap, compFun_neg, compFun_mb_bracket_coordField_right, neg_neg]
/-- Coordinate Hertling–Manin Lie PDE condition on `multiBlockFManifold k U` (`0`-indexed). -/
def IsMultiBlockLieReg (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ
    (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type
    _)⟯)) : Prop := (∀ (α : Fin (r)) (i : Fin ((k) α)) (β : Fin (r)) (j : Fin ((k) β)) (γ : Fin (r))
    (s : Fin ((k) γ)), -(if h : γ = β ∧ j.1 + s.1 < (k) β then (coordDeriv (multiBlockFlatIndex (k)
    ⟨(β), (⟨j.1 + s.1, h.2⟩)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (i)⟩))) else 0) + (if γ =
    α ∧ s.1 ≤ i.1 then (coordDeriv (multiBlockFlatIndex (k) ⟨(β), (j)⟩) (compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - s.1, by omega⟩)⟩))) else 0) + (if β = α ∧ j.1 ≤ i.1 then
    (coordDeriv (multiBlockFlatIndex (k) ⟨(γ), (s)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α),
    (⟨i.1 - j.1, by omega⟩)⟩))) else 0) = if β = α ∧ γ = α ∧ j.1 + s.1 ≤ i.1 then ∑ σ : Fin (r), if
    hσ : 0 < (k) σ then (coordDeriv (multiBlockFlatIndex (k) ⟨(σ), (⟨0, hσ⟩)⟩) (compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - j.1 - s.1, by omega⟩)⟩))) else 0 else 0)
@[simp, grind =] theorem isMultiBlockLieReg_iff (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)) :
    IsMultiBlockLieReg E ↔ (∀ (α : Fin (r)) (i : Fin ((k) α)) (β : Fin (r)) (j : Fin ((k) β)) (γ :
        Fin (r)) (s : Fin ((k) γ)), -(if h : γ = β ∧ j.1 + s.1 < (k) β then (coordDeriv
        (multiBlockFlatIndex (k) ⟨(β), (⟨j.1 + s.1, h.2⟩)⟩) (compFun (E) (multiBlockFlatIndex (k)
        ⟨(α), (i)⟩))) else 0) + (if γ = α ∧ s.1 ≤ i.1 then (coordDeriv (multiBlockFlatIndex (k)
        ⟨(β), (j)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - s.1, by omega⟩)⟩))) else 0)
        + (if β = α ∧ j.1 ≤ i.1 then (coordDeriv (multiBlockFlatIndex (k) ⟨(γ), (s)⟩) (compFun (E)
        (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - j.1, by omega⟩)⟩))) else 0) = if β = α ∧ γ = α ∧ j.1
        + s.1 ≤ i.1 then ∑ σ : Fin (r), if hσ : 0 < (k) σ then (coordDeriv (multiBlockFlatIndex (k)
        ⟨(σ), (⟨0, hσ⟩)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - j.1 - s.1, by
        omega⟩)⟩))) else 0 else 0) := Iff.rfl
/-- Intra-block decoupled coordinate Lie PDE condition on each Jordan block `α` (`0`-indexed). -/
def IsMultiBlockStar (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin
    (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) :
    Prop := (∀ (α : Fin (r)) (i j s : Fin ((k) α)), -(if h : j.1 + s.1 < (k) α then (coordDeriv
    (multiBlockFlatIndex (k) ⟨(α), (⟨j.1 + s.1, h⟩)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α),
    (i)⟩))) else 0) + (if s.1 ≤ i.1 then (coordDeriv (multiBlockFlatIndex (k) ⟨(α), (j)⟩) (compFun
    (E) (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - s.1, by omega⟩)⟩))) else 0) + (if j.1 ≤ i.1 then
    (coordDeriv (multiBlockFlatIndex (k) ⟨(α), (s)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α),
    (⟨i.1 - j.1, by omega⟩)⟩))) else 0) = if h0 : 0 < (k) α ∧ j.1 + s.1 ≤ i.1 then (coordDeriv
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0.1⟩)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 -
    j.1 - s.1, by omega⟩)⟩))) else 0)
@[simp, grind =] theorem isMultiBlockStar_iff (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)) :
    IsMultiBlockStar E ↔ (∀ (α : Fin (r)) (i j s : Fin ((k) α)), -(if h : j.1 + s.1 < (k) α then
        (coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨j.1 + s.1, h⟩)⟩) (compFun (E)
        (multiBlockFlatIndex (k) ⟨(α), (i)⟩))) else 0) + (if s.1 ≤ i.1 then (coordDeriv
        (multiBlockFlatIndex (k) ⟨(α), (j)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 -
        s.1, by omega⟩)⟩))) else 0) + (if j.1 ≤ i.1 then (coordDeriv (multiBlockFlatIndex (k) ⟨(α),
        (s)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - j.1, by omega⟩)⟩))) else 0) = if
        h0 : 0 < (k) α ∧ j.1 + s.1 ≤ i.1 then (coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨0,
        h0.1⟩)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - j.1 - s.1, by omega⟩)⟩))) else
        0) := Iff.rfl
end MultiBlockLieImplicit
section MultiBlockLieExplicit
variable {r : ℕ} (k : Fin r → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α)))))
/-- Product of two coordinate vector fields on `multiBlockFManifold k U`. -/
theorem multiBlockFManifold_mul_coordField (α : Fin r) (i : Fin (k α)) (β : Fin r) (j : Fin (k β)) :
    (multiBlockFManifold k U).mul (coordField U (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (coordField U
        (multiBlockFlatIndex (k) ⟨(β), (j)⟩)) =
      if h : β = α ∧ i.1 + j.1 < k α then coordField U (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 + j.1,
          h.2⟩)⟩) else 0 := by
  rw [coordSection_ext_iff]; intro p; obtain ⟨⟨γ, s⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  rw [compFun_multiBlock_mul_coordField_right]; by_cases hβα : β = α
  · subst hβα; by_cases hβγ : β = γ
    · subst hβγ; by_cases hij : i.1 + j.1 < k β
      · rw [dite_eq_left ⟨rfl, hij⟩]; by_cases hjs : j.1 ≤ s.1
        · rw [ite_eq_left ⟨rfl, hjs⟩]; by_cases heq : s.1 - j.1 = i.1
          · rw [fin_mk_eq (s.1 - j.1) i heq, (fin_mk_eq (i.1 + j.1) (ha := hij) s (by omega)).symm,
              compFun_coordField_self, compFun_coordField_self]
          · rw [compFun_coordField_of_ne U (fun h ↦ heq (mbF_val_eq h)),
              compFun_coordField_of_ne U fun h ↦
                heq (by have h' := mbF_val_eq h; change s.1 = i.1 + j.1 at h'; omega)]
        · rw [ite_eq_right (fun h ↦ hjs h.2)]; exact (compFun_coordField_of_ne U fun h ↦
            hjs (by have h' := mbF_val_eq h; change s.1 = i.1 + j.1 at h'; omega)).symm
      · rw [dite_eq_right (fun h ↦ hij h.2), compFun_zero]; by_cases hjs : j.1 ≤ s.1
        · rw [ite_eq_left ⟨rfl, hjs⟩]; exact compFun_coordField_of_ne U fun h ↦
            hij (by have h' := mbF_val_eq h; have := s.2; change s.1 - j.1 = i.1 at h'; omega)
        · rw [ite_eq_right (fun h ↦ hjs h.2)]
    · rw [ite_eq_right (fun h ↦ hβγ h.1)]; split_ifs with h
      · exact (compFun_coordField_of_ne U fun e ↦ hβγ (mbF_inj e).1.symm).symm
      · exact (compFun_zero U _).symm
  · rw [dite_eq_right (fun h ↦ hβα h.1), compFun_zero]; split_ifs with h
    · exact compFun_coordField_of_ne U fun e ↦ hβα (h.1.trans (mbF_inj e).1)
    · rfl
private theorem compFun_multiBlock_hertlingManinTensor_coordField (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ
    (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace
    ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) (α : Fin r)
    (i : Fin (k α)) (β : Fin r) (j : Fin (k β)) (γ : Fin r) (s : Fin (k γ)) :
    compFun ((multiBlockFManifold k U).tangentFAlgebroid.hertlingManinTensor E
        (coordField U (multiBlockFlatIndex (k) ⟨(β), (j)⟩)) (coordField U (multiBlockFlatIndex (k)
            ⟨(γ), (s)⟩))) (multiBlockFlatIndex (k) ⟨(α), (i)⟩) =
      -(if h : γ = β ∧ j.1 + s.1 < k β then (coordDeriv (multiBlockFlatIndex (k) ⟨(β), (⟨j.1 + s.1,
          h.2⟩)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (i)⟩))) else 0) +
        (if γ = α ∧ s.1 ≤ i.1 then (coordDeriv (multiBlockFlatIndex (k) ⟨(β), (j)⟩) (compFun (E)
            (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - s.1, by omega⟩)⟩))) else 0) +
        (if β = α ∧ j.1 ≤ i.1 then (coordDeriv (multiBlockFlatIndex (k) ⟨(γ), (s)⟩) (compFun (E)
            (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - j.1, by omega⟩)⟩))) else 0) := by
  let FM := multiBlockFManifold k U; have h2 {δ ε : Fin r} (a : Fin (k δ)) (b : Fin (k ε)) :
      compFun (FM.mul ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
          (U)).bracket E (coordField U (multiBlockFlatIndex (k) ⟨(δ), (a)⟩)))
        (coordField U (multiBlockFlatIndex (k) ⟨(ε), (b)⟩))) (multiBlockFlatIndex (k) ⟨(α), (i)⟩) =
            -(if ε = α ∧ b.1 ≤ i.1 then
          (coordDeriv (multiBlockFlatIndex (k) ⟨(δ), (a)⟩) (compFun (E) (multiBlockFlatIndex (k)
              ⟨(α), (⟨i.1 - b.1, by omega⟩)⟩))) else 0) := by
    rw [compFun_multiBlock_mul_coordField_right]
    split_ifs <;> [exact compFun_mb_bracket_coordField_right E _ _; simp]
  have h1 : compFun ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
      (U)).bracket E (FM.mul (coordField U (multiBlockFlatIndex (k) ⟨(β), (j)⟩))
      (coordField U (multiBlockFlatIndex (k) ⟨(γ), (s)⟩)))) (multiBlockFlatIndex (k) ⟨(α), (i)⟩) =
          -(if h : γ = β ∧ j.1 + s.1 < k β then
        (coordDeriv (multiBlockFlatIndex (k) ⟨(β), (⟨j.1 + s.1, h.2⟩)⟩) (compFun (E)
            (multiBlockFlatIndex (k) ⟨(α), (i)⟩))) else 0) := by
    rw [multiBlockFManifold_mul_coordField]
    split_ifs <;> [exact compFun_mb_bracket_coordField_right E _ _; simp]
  rw [fManifold_hertlingManinTensor_eq, compFun_sub, compFun_sub, h1, h2 j s,
    FM.mul_comm (coordField U (multiBlockFlatIndex (k) ⟨(β), (j)⟩)), h2 s j]; abel
private theorem compFun_multiBlock_unitBracket_mul_coordField (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin
    (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ
    (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)) (α : Fin r)
    (i : Fin (k α)) (β : Fin r) (j : Fin (k β)) (γ : Fin r) (s : Fin (k γ)) :
    compFun ((multiBlockFManifold k U).mul ((multiBlockFManifold k U).mul
        ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket
            (multiBlockUnit k U) E)
        (coordField U (multiBlockFlatIndex (k) ⟨(β), (j)⟩))) (coordField U (multiBlockFlatIndex (k)
            ⟨(γ), (s)⟩))) (multiBlockFlatIndex (k) ⟨(α), (i)⟩) =
      if β = α ∧ γ = α ∧ j.1 + s.1 ≤ i.1 then ∑ σ : Fin r, if hσ : 0 < k σ then
          (coordDeriv (multiBlockFlatIndex (k) ⟨(σ), (⟨0, hσ⟩)⟩) (compFun (E) (multiBlockFlatIndex
              (k) ⟨(α), (⟨i.1 - j.1 - s.1, by omega⟩)⟩))) else 0 else 0 := by
  have hunit : multiBlockUnit k U =
      ∑ σ : Fin r, if hσ : 0 < k σ then coordField U (multiBlockFlatIndex (k) ⟨(σ), (⟨0, hσ⟩)⟩) else
          0 := by
    rw [multiBlockUnit_def]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; by_cases hσ : 0 < k σ
    · rw [dite_eq_left hσ]; exact (Finset.sum_eq_single (⟨0, hσ⟩ : Fin (k σ))
        (fun a _ ha ↦ ite_eq_right fun ha0 ↦ ha (Fin.ext ha0))
        (fun h0 ↦ absurd (Finset.mem_univ _) h0)).trans (ite_eq_left rfl)
    · rw [dite_eq_right hσ]
      exact Finset.sum_eq_zero fun a _ ↦ absurd (lt_of_le_of_lt (Nat.zero_le _) a.2) hσ
  have hbr (p : Fin (∑ α : Fin r, k α)) :
      compFun ((LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) (U)).bracket
          (multiBlockUnit k U) E) p = ∑ σ : Fin r,
        if hσ : 0 < k σ then coordDeriv (multiBlockFlatIndex (k) ⟨(σ), (⟨0, hσ⟩)⟩) (compFun E p)
            else 0 := by
    rw [hunit, map_sum, LinearMap.sum_apply, compFun_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> [exact compFun_mb_bracket_coordField_left _ E p; simp]
  rw [(multiBlockFManifold k U).mul_assoc, multiBlockFManifold_mul_coordField]
  by_cases h : β = α ∧ γ = α ∧ j.1 + s.1 ≤ i.1
  · rcases h with ⟨rfl, rfl, hle⟩
    rw [dite_eq_left ⟨rfl, lt_of_le_of_lt hle i.2⟩, ite_eq_left ⟨rfl, rfl, hle⟩,
      compFun_multiBlock_mul_coordField_right, ite_eq_left ⟨rfl, hle⟩, hbr,
      fin_mk_eq (i.1 - (j.1 + s.1)) ⟨i.1 - j.1 - s.1, by omega⟩ (by dsimp; omega)]
  · rw [ite_eq_right h]; split_ifs with hlt
    · rcases hlt with ⟨rfl, _⟩
      rw [compFun_multiBlock_mul_coordField_right, ite_eq_right (fun h2 ↦ h ⟨h2.1, h2.1, h2.2⟩)]
    · rw [map_zero, compFun_zero]
/-- `E` is a pseudoeventual identity on `multiBlockFManifold k U` iff `IsMultiBlockLieReg E`. -/
theorem multiBlock_isPseudoeventualIdentity_iff_lieReg (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)) :
    (multiBlockFManifold k U).IsPseudoeventualIdentity (multiBlockUnit k U) E ↔
      IsMultiBlockLieReg E := by
  rw [fManifold_isPseudoeventual_iff_frame (multiBlockFManifold k U) (multiBlockUnit k U) E
      (coordField U) compFun sum_compFun_smul_coordField, isMultiBlockLieReg_iff]
  refine ⟨fun h α i β j γ s ↦ ?_, fun h p₁ p₂ ↦ ?_⟩
  · simpa only [compFun_multiBlock_hertlingManinTensor_coordField,
      compFun_multiBlock_unitBracket_mul_coordField] using
      congrArg (compFun · (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (h (multiBlockFlatIndex (k) ⟨(β),
          (j)⟩) (multiBlockFlatIndex (k) ⟨(γ), (s)⟩))
  · obtain ⟨⟨β, j⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p₁
    obtain ⟨⟨γ, s⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p₂
    rw [coordSection_ext_iff]; intro p; obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
    exact (compFun_multiBlock_hertlingManinTensor_coordField k U E α i β j γ s).trans <|
      (h α i β j γ s).trans (compFun_multiBlock_unitBracket_mul_coordField k U E α i β j γ s).symm
end MultiBlockLieExplicit
section MultiBlockDecoupling
variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}
/-- Cross-block derivative vanishing: `β ≠ α → ∂_{β,l} E^{α,m} = 0` for pseudoeventual `E`. -/
theorem coordDeriv_eq_zero_of_ne_block {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)}
    (hE : (multiBlockFManifold k U).IsPseudoeventualIdentity (multiBlockUnit k U) E) {α β : Fin r}
    (hβα : β ≠ α) (m : Fin (k α)) (l : Fin (k β)) : (coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩)
        (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (m)⟩))) = 0 := by
  have hβ0 : 0 < k β := lt_of_le_of_lt (Nat.zero_le _) l.2
  have heq := (multiBlock_isPseudoeventualIdentity_iff_lieReg k U E).1 hE α m β l β ⟨0, hβ0⟩
  have hl' : l.1 + (⟨0, hβ0⟩ : Fin (k β)).1 < k β := (Nat.add_zero l.1).symm ▸ l.2
  rw [dite_eq_left ⟨rfl, hl'⟩, ite_eq_right (fun h ↦ hβα h.1), ite_eq_right (fun h ↦ hβα h.1),
    ite_eq_right (fun h ↦ hβα h.1), add_zero, add_zero, neg_eq_zero,
    fin_mk_eq (l.1 + 0) l (Nat.add_zero l.1)] at heq; exact heq
/-- Equivalence between `IsMultiBlockLieReg` and cross-block vanishing plus `IsMultiBlockStar`. -/
theorem multiBlock_lieReg_iff_crossZero_and_star (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)) : IsMultiBlockLieReg E ↔
    (∀ {α β : Fin r}, β ≠ α → ∀ (m : Fin (k α)) (l : Fin (k β)), (coordDeriv (multiBlockFlatIndex
        (k) ⟨(β), (l)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (m)⟩))) = 0) ∧
      IsMultiBlockStar E := by
  have hRHS (hcross : ∀ {α β : Fin r}, β ≠ α → ∀ (m : Fin (k α)) (l : Fin (k β)),
      (coordDeriv (multiBlockFlatIndex (k) ⟨(β), (l)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α),
          (m)⟩))) = 0) (α : Fin r) (i j s : Fin (k α)) :
      (if j.1 + s.1 ≤ i.1 then ∑ σ : Fin r, if hσ : 0 < k σ then
          (coordDeriv (multiBlockFlatIndex (k) ⟨(σ), (⟨0, hσ⟩)⟩) (compFun (E) (multiBlockFlatIndex
              (k) ⟨(α), (⟨i.1 - j.1 - s.1, by omega⟩)⟩))) else 0 else 0) =
      if h0 : 0 < k α ∧ j.1 + s.1 ≤ i.1 then
        (coordDeriv (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0.1⟩)⟩) (compFun (E) (multiBlockFlatIndex
            (k) ⟨(α), (⟨i.1 - j.1 - s.1, by omega⟩)⟩))) else 0 := by
    have hα0 : 0 < k α := lt_of_le_of_lt (Nat.zero_le _) i.2; by_cases hle : j.1 + s.1 ≤ i.1
    · rw [ite_eq_left hle, dite_eq_left ⟨hα0, hle⟩]
      refine (Finset.sum_eq_single α ?_ (fun hα ↦ absurd (Finset.mem_univ α) hα)).trans
        (dite_eq_left hα0); intro σ _ hσα; split_ifs with hσ <;> [exact hcross hσα _ ⟨0, hσ⟩; rfl]
    · rw [ite_eq_right hle, dite_eq_right (fun h ↦ hle h.2)]
  refine ⟨fun hLie ↦ ?_, fun ⟨hcross, hStar⟩ α i β j γ s ↦ ?_⟩
  · have hcross {α β : Fin r} (hβα : β ≠ α) := coordDeriv_eq_zero_of_ne_block
      ((multiBlock_isPseudoeventualIdentity_iff_lieReg k U E).2 hLie) hβα
    refine ⟨hcross, fun α i j s ↦ ?_⟩; have h := hLie α i α j α s; simp only [true_and] at h
    exact h.trans (hRHS hcross α i j s)
  · have hd {p : Prop} [Decidable p] {δ : Fin r} (hδα : δ ≠ α) (l : p → Fin (k δ))
        (m : p → Fin (k α)) : (if hp : p then (coordDeriv (multiBlockFlatIndex (k) ⟨(δ), (l hp)⟩)
            (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (m hp)⟩))) else 0) = 0 := by
      split_ifs with hp <;> [exact hcross hδα _ _; rfl]
    have hi {p : Prop} [Decidable p] {δ : Fin r} (hδα : δ ≠ α) (l : Fin (k δ)) (m : Fin (k α)) :
        (if p then (coordDeriv (multiBlockFlatIndex (k) ⟨(δ), (l)⟩) (compFun (E)
            (multiBlockFlatIndex (k) ⟨(α), (m)⟩))) else 0) = 0 := by
      split_ifs <;> [exact hcross hδα _ _; rfl]
    by_cases hβα : β = α
    · cases hβα; by_cases hγα : γ = α
      · cases hγα; simp only [true_and]; exact (hStar α i j s).trans (hRHS hcross α i j s).symm
      · rw [dite_eq_right (fun h : γ = α ∧ _ ↦ hγα h.1), ite_eq_right (fun h : γ = α ∧ _ ↦ hγα h.1),
          hi hγα, ite_eq_right (fun h : α = α ∧ γ = α ∧ _ ↦ hγα h.2.1), neg_zero, add_zero,
          add_zero]
    · rw [hd hβα, hi hβα, ite_eq_right (fun h : β = α ∧ _ ↦ hβα h.1),
        ite_eq_right (fun h : β = α ∧ γ = α ∧ _ ↦ hβα h.1), neg_zero, add_zero, add_zero]
/-- `IsMultiBlockStar E` iff `IsSingleBlockAlmostAtlas` holds on every block slice. -/
theorem multiBlock_star_iff_slice_almostAtlas (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)) : IsMultiBlockStar E ↔
    ∀ (x₀ : U) (α : Fin r), IsSingleBlockAlmostAtlas (multiBlockSliceField k U x₀ α E) := by
  simp_rw [isSingleBlockAlmostAtlas_iff]
  have hd {p : Prop} [Decidable p] {x₀ : U} {α : Fin r}
      {g : p → C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (k α)))), multiBlockSliceOpen k U x₀ α; ℝ⟯} {f : p →
          (C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))), (U); ℝ⟯)}
      (y : multiBlockSliceOpen k U x₀ α)
      (h : ∀ hp, g hp y = f hp (multiBlockSliceMap k U x₀ α y)) :
      (if hp : p then g hp else 0) y =
        (if hp : p then f hp else 0) (multiBlockSliceMap k U x₀ α y) := by
    split_ifs with hp <;> [exact h hp; rfl]
  refine ⟨fun hStar x₀ α i j s ↦ ?_, fun hSlice α i j s ↦ ?_⟩
  · ext y; simpa only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_neg, Pi.neg_apply,
      ← dite_eq_ite, hd y fun _ ↦ coordDeriv_compFun_multiBlockSliceField k U x₀ α E _ _ y]
      using congrArg (· (multiBlockSliceMap k U x₀ α y)) (hStar α i j s)
  · ext x₀; let y₀ := multiBlockSliceBasepoint k U x₀ α
    have hpt := congrArg (· y₀) (hSlice x₀ α i j s)
    simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_neg, Pi.neg_apply,
      ← dite_eq_ite, hd y₀ fun _ ↦ coordDeriv_compFun_multiBlockSliceField k U x₀ α E _ _ y₀] at hpt
    rwa [multiBlockSliceMap_basepoint] at hpt
end MultiBlockDecoupling
section MultiBlockMainExplicit
variable {r : ℕ} (k : Fin r → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α)))))
/-- **Multi-block weak-eventual identity PDE characterization**. -/
theorem multiBlock_isPseudoeventualIdentity_iff_atlas (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)) :
    (multiBlockFManifold k U).IsPseudoeventualIdentity (multiBlockUnit k U) E ↔
      IsMultiBlockAtlas E := by
  rw [multiBlock_isPseudoeventualIdentity_iff_lieReg, multiBlock_lieReg_iff_crossZero_and_star,
    multiBlock_star_iff_slice_almostAtlas, isMultiBlockAtlas_iff_slice]
  exact and_congr_right' (forall_congr' fun _ ↦ forall_congr' fun _ ↦
    singleBlock_almostAtlas_iff_atlas _)
/-- **Unconditional multi-block eventual identity characterization**. -/
theorem multiBlock_isEventualIdentity_iff_atlas (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)) :
    (multiBlockFManifold k U).IsEventualIdentity (multiBlockUnit k U) E ↔
      IsMultiBlockAtlas E ∧ (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
          (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0) := by
  have hC := congrArg CommAssocAlgebroid.mul
    (multiBlockFManifold k U).tangentFAlgebroid_toCommAssocAlgebroid
  rw [isEventualIdentity_iff, FAlgebroid.isEventualIdentity_iff, ← isPseudoeventualIdentity_iff,
    multiBlock_isPseudoeventualIdentity_iff_atlas]; simp only [hC, multiBlock_exists_inv_iff k U]
/-- **Multi-block eventual identity characterization for invertible vector fields**. -/
theorem multiBlock_isEventualIdentity_iff_atlas_of_inv (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯))
    (hinv : ∃ Y, (multiBlockFManifold k U).mul Y E = multiBlockUnit k U) :
    (multiBlockFManifold k U).IsEventualIdentity (multiBlockUnit k U) E ↔ IsMultiBlockAtlas E := by
  rw [multiBlock_isEventualIdentity_iff_atlas, ← multiBlock_exists_inv_iff k U E]
  exact ⟨And.left, fun h ↦ ⟨h, hinv⟩⟩
/-- **Multi-block Manin eventual identity characterization for invertible vector fields**. -/
theorem multiBlock_isManinEventualIdentity_iff_atlas_of_inv (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin
    (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ
    (Fin (∑ α, (k) α))))) : (U) → Type _)⟯))
    (hinv : ∃ Y, (multiBlockFManifold k U).mul Y E = multiBlockUnit k U) :
    (multiBlockFManifold k U).IsManinEventualIdentity (multiBlockUnit k U) E ↔
      IsMultiBlockAtlas E :=
  ((multiBlockFManifold k U).isManinEventualIdentity_iff_isEventualIdentity
    (multiBlockUnit_isIdentitySection k U)).trans
    (multiBlock_isEventualIdentity_iff_atlas_of_inv k U E hinv)
/-- **Unconditional multi-block Manin eventual identity characterization**. -/
theorem multiBlock_isManinEventualIdentity_iff_atlas (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)) :
    (multiBlockFManifold k U).IsManinEventualIdentity (multiBlockUnit k U) E ↔
      IsMultiBlockAtlas E ∧ (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
          (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0) :=
  ((multiBlockFManifold k U).isManinEventualIdentity_iff_isEventualIdentity
    (multiBlockUnit_isIdentitySection k U)).trans (multiBlock_isEventualIdentity_iff_atlas k U E)
/-- Block-sum expansion, cross-block independence, and PDE system of every eventual identity. -/
theorem multiBlock_eventualIdentity_blockForm_and_atlas (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯))
    (hE : (multiBlockFManifold k U).IsEventualIdentity (multiBlockUnit k U) E) :
    E = (∑ α : Fin r, ∑ i : Fin (k α), compFun E (multiBlockFlatIndex (k) ⟨(α), (i)⟩) • coordField U
        (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) ∧
      (∀ {α β : Fin r}, β ≠ α → ∀ (m : Fin (k α)) (l : Fin (k β)), (coordDeriv (multiBlockFlatIndex
          (k) ⟨(β), (l)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(α), (m)⟩))) = 0) ∧
      IsMultiBlockAtlas E ∧ (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
          (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0) := by
  obtain ⟨hAtlas, hinv⟩ := (multiBlock_isEventualIdentity_iff_atlas k U E).1 hE
  refine ⟨?_, fun hβα m l ↦ hAtlas.coordDeriv_eq_zero_of_ne m l hβα, hAtlas, hinv⟩
  conv_lhs => rw [← sum_compFun_smul_coordField E]
  rw [← (multiBlockFlatIndex k).sum_comp, Fintype.sum_sigma]
/-- The canonical Euler vector field `multiBlockEuler k U` satisfies `IsMultiBlockAtlas`. -/
theorem multiBlockEuler_isMultiBlockAtlas : IsMultiBlockAtlas (multiBlockEuler k U) :=
  (multiBlock_isPseudoeventualIdentity_iff_atlas k U (multiBlockEuler k U)).1
    ((multiBlockEuler_isEulerField k U).isPseudoeventualIdentity
      (multiBlockUnit_isIdentitySection k U))
/-- `multiBlockEuler k U` is an eventual identity whenever leading block coordinates `≠ 0`. -/
theorem multiBlockEuler_isEventualIdentity (hU : ∀ (α : Fin r) (h0 : 0 < k α) (x : U),
      (x : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))) (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) ≠
          0) :
    (multiBlockFManifold k U).IsEventualIdentity (multiBlockUnit k U) (multiBlockEuler k U) :=
  (multiBlock_isEventualIdentity_iff_atlas k U (multiBlockEuler k U)).2
    ⟨multiBlockEuler_isMultiBlockAtlas k U, fun α h0 x ↦ by simpa using hU α h0 x⟩
/-- `multiBlockEuler k U` is a Manin eventual identity when leading block coordinates `≠ 0`. -/
theorem multiBlockEuler_isManinEventualIdentity (hU : ∀ (α : Fin r) (h0 : 0 < k α) (x : U),
      (x : (EuclideanSpace ℝ (Fin (∑ β : Fin r, k β)))) (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) ≠
          0) :
    (multiBlockFManifold k U).IsManinEventualIdentity (multiBlockUnit k U) (multiBlockEuler k U) :=
  ((multiBlockFManifold k U).isManinEventualIdentity_iff_isEventualIdentity
    (multiBlockUnit_isIdentitySection k U)).2 (multiBlockEuler_isEventualIdentity k U hU)
end MultiBlockMainExplicit
/-! ### 4. Compatibility and Dual Product Structure Constants -/
section CompatibilityAndDual
variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}
/-- Mixed-partial compatibility `∂_{α,i} ∂_{β,j} E^{γ,m} = ∂_{β,j} ∂_{α,i} E^{γ,m}`. -/
theorem multiBlock_atlas_compat (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) (α : Fin r) (i : Fin (k α)) (β : Fin r)
    (j : Fin (k β)) (γ : Fin r) (m : Fin (k γ)) :
    coordDeriv (multiBlockFlatIndex (k) ⟨(α), (i)⟩) (coordDeriv (multiBlockFlatIndex (k) ⟨(β), (j)⟩)
        (compFun (E) (multiBlockFlatIndex (k) ⟨(γ), (m)⟩))) =
      coordDeriv (multiBlockFlatIndex (k) ⟨(β), (j)⟩) (coordDeriv (multiBlockFlatIndex (k) ⟨(α),
          (i)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(γ), (m)⟩))) := coordDeriv_comm _ _ _
/-- When `α ≠ γ` or `β ≠ γ`, both mixed partials of `E^{γ,m}` vanish under `IsMultiBlockAtlas`. -/
theorem multiBlock_atlas_compat_eq_zero_of_ne {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (hAtlas : IsMultiBlockAtlas E)
    {α : Fin r} (i : Fin (k α)) {β : Fin r} (j : Fin (k β)) {γ : Fin r} (m : Fin (k γ))
    (hne : α ≠ γ ∨ β ≠ γ) : coordDeriv (multiBlockFlatIndex (k) ⟨(α), (i)⟩) (coordDeriv
        (multiBlockFlatIndex (k) ⟨(β), (j)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(γ), (m)⟩))) = 0
        ∧
      coordDeriv (multiBlockFlatIndex (k) ⟨(β), (j)⟩) (coordDeriv (multiBlockFlatIndex (k) ⟨(α),
          (i)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(γ), (m)⟩))) = 0 := by
  rcases hne with hαγ | hβγ
  · have h0 : coordDeriv (multiBlockFlatIndex (k) ⟨(β), (j)⟩) (coordDeriv (multiBlockFlatIndex (k)
      ⟨(α), (i)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(γ), (m)⟩))) = 0 := by
      rw [hAtlas.coordDeriv_eq_zero_of_ne m i hαγ, map_zero]
    exact ⟨(multiBlock_atlas_compat E α i β j γ m).trans h0, h0⟩
  · have h0 : coordDeriv (multiBlockFlatIndex (k) ⟨(α), (i)⟩) (coordDeriv (multiBlockFlatIndex (k)
      ⟨(β), (j)⟩) (compFun (E) (multiBlockFlatIndex (k) ⟨(γ), (m)⟩))) = 0 := by
      rw [hAtlas.coordDeriv_eq_zero_of_ne m j hβγ, map_zero]
    exact ⟨h0, (multiBlock_atlas_compat E β j α i γ m).trans h0⟩
/-- Formal compatibility of `multiBlockAtlasRHS` along any solution of `IsMultiBlockAtlas`. -/
theorem multiBlockAtlasRHS_comm {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hAtlas : IsMultiBlockAtlas E) (α : Fin r)
    (i : Fin (k α)) (β : Fin r) (j : Fin (k β)) (γ : Fin r) (m : Fin (k γ)) :
    coordDeriv (multiBlockFlatIndex (k) ⟨(α), (i)⟩) (multiBlockAtlasRHS E γ m β j) =
      coordDeriv (multiBlockFlatIndex (k) ⟨(β), (j)⟩) (multiBlockAtlasRHS E γ m α i) := by
  rw [← hAtlas γ m β j, ← hAtlas γ m α i, coordDeriv_comm]
/-- Coordinate component formula for the multi-block dual product `∂_{α,i} * ∂_{β,j}`. -/
theorem compFun_multiBlock_dualMul_coordField {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (α : Fin r) (i : Fin (k α)) (β : Fin r) (j : Fin (k β)) (γ : Fin r) (s : Fin (k γ)) :
    compFun (((multiBlockFManifold k U).toCommAssocAlgebroid.twist (multiBlockInv hE)).mul
        (coordField U (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (coordField U (multiBlockFlatIndex (k)
            ⟨(β), (j)⟩))) (multiBlockFlatIndex (k) ⟨(γ), (s)⟩) =
      if h : β = α ∧ γ = α ∧ i.1 + j.1 ≤ s.1 then compFun (multiBlockInv hE)
        (multiBlockFlatIndex (k) ⟨(α), (⟨s.1 - i.1 - j.1, by have hs := s.2; cases h.2.1; omega⟩)⟩)
            else 0 := by
  rw [CommAssocAlgebroid.twist_mul, multiBlockFManifold_mul_coordField]; split_ifs with hm hc hc
  · rcases hm with ⟨rfl, _⟩; rcases hc with ⟨_, rfl, hle⟩
    rw [(multiBlockFManifold k U).mul_comm, compFun_multiBlock_mul_coordField_right,
      ite_eq_left ⟨rfl, hle⟩,
      fin_mk_eq (s.1 - (i.1 + j.1)) ⟨s.1 - i.1 - j.1, by omega⟩ (by dsimp; omega)]
  · rcases hm with ⟨rfl, _⟩; rw [(multiBlockFManifold k U).mul_comm,
      compFun_multiBlock_mul_coordField_right, ite_eq_right (fun h2 ↦ hc ⟨rfl, h2.1.symm, h2.2⟩)]
  · rcases hc with ⟨rfl, rfl, hle⟩; exact absurd ⟨rfl, lt_of_le_of_lt hle s.2⟩ hm
  · rw [map_zero, LinearMap.zero_apply, compFun_zero]
/-- Coordinate frame expansion of the multi-block dual product `∂_{α,i} * ∂_{β,j}`. -/
theorem multiBlock_dualMul_coordField {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0)) (α : Fin r)
    (i : Fin (k α)) (β : Fin r) (j : Fin (k β)) :
    ((multiBlockFManifold k U).toCommAssocAlgebroid.twist (multiBlockInv hE)).mul
        (coordField U (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (coordField U (multiBlockFlatIndex (k)
            ⟨(β), (j)⟩)) =
      if β = α then ∑ s : Fin (k α), (if h : i.1 + j.1 ≤ s.1 then
        compFun (multiBlockInv hE) (multiBlockFlatIndex (k) ⟨(α), (⟨s.1 - i.1 - j.1, by omega⟩)⟩)
            else 0) •
        coordField U (multiBlockFlatIndex (k) ⟨(α), (s)⟩) else 0 := by
  rw [coordSection_ext_iff]; intro p; obtain ⟨⟨γ, s⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  rw [compFun_multiBlock_dualMul_coordField hE α i β j γ s]; by_cases hβα : β = α
  · cases hβα; rw [ite_eq_left rfl, compFun_sum]; by_cases hγα : γ = α
    · cases hγα; rw [Finset.sum_eq_single s]
      · rw [compFun_smul, compFun_coordField_self, mul_one]; simp only [true_and]
      · intro t _ ht; rw [compFun_smul,
          compFun_coordField_of_ne U (fun h ↦ ht (eq_of_heq (mbF_inj h).2).symm), mul_zero]
      · exact fun hs ↦ absurd (Finset.mem_univ s) hs
    · rw [dite_eq_right (fun h ↦ hγα h.2.1)]; symm; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [compFun_smul, compFun_coordField_of_ne U (fun h ↦ hγα (mbF_inj h).1), mul_zero]
  · rw [dite_eq_right (fun h ↦ hβα h.1), ite_eq_right hβα, compFun_zero]
/-- Cross-block coordinate vector fields are orthogonal under the dual product (`α ≠ β`). -/
theorem multiBlock_dualMul_coordField_of_ne_block {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    {α β : Fin r} (hαβ : α ≠ β) (i : Fin (k α)) (j : Fin (k β)) :
    ((multiBlockFManifold k U).toCommAssocAlgebroid.twist (multiBlockInv hE)).mul
        (coordField U (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (coordField U (multiBlockFlatIndex (k)
            ⟨(β), (j)⟩)) = 0 := by
  rw [multiBlock_dualMul_coordField hE α i β j, ite_eq_right hαβ.symm]
/-- Intra-block nilpotency of the dual product on coordinate vector fields when `k α ≤ i + j`. -/
theorem multiBlock_dualMul_coordField_of_ge {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)} (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E)
    (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) x ≠ 0))
    (α : Fin r) {i j : Fin (k α)} (hij : k α ≤ i.1 + j.1) :
    ((multiBlockFManifold k U).toCommAssocAlgebroid.twist (multiBlockInv hE)).mul
        (coordField U (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (coordField U (multiBlockFlatIndex (k)
            ⟨(α), (j)⟩)) = 0 := by
  rw [multiBlock_dualMul_coordField hE α i α j, ite_eq_left rfl]; exact Finset.sum_eq_zero fun s _ ↦
    by rw [dite_eq_right (fun h ↦ absurd (lt_of_le_of_lt h s.2) (Nat.not_lt.mpr hij)), zero_smul]
/-- Dual `F`-manifold coordinate component formula for `∂_{α,i} * ∂_{β,j}`. -/
theorem compFun_multiBlock_dualFManifold_mul_coordField {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)}
    (hPs : (multiBlockFManifold k U).IsPseudoeventualIdentity (multiBlockUnit k U) E)
    (hE : (∀ (α : Fin (r)) (h0 : 0 < (k) α) (x : (U)), compFun (E) (multiBlockFlatIndex (k) ⟨(α),
        (⟨0, h0⟩)⟩) x ≠ 0)) (α : Fin r) (i : Fin (k α)) (β : Fin r) (j : Fin (k β))
    (γ : Fin r) (s : Fin (k γ)) :
    compFun (((multiBlockFManifold k U).dualFManifold (multiBlockUnit_isIdentitySection k U) hPs
        (multiBlockInv_mul hE)).mul (coordField U (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (coordField
            U (multiBlockFlatIndex (k) ⟨(β), (j)⟩)))
      (multiBlockFlatIndex (k) ⟨(γ), (s)⟩) = if h : β = α ∧ γ = α ∧ i.1 + j.1 ≤ s.1 then compFun
          (multiBlockInv hE)
        (multiBlockFlatIndex (k) ⟨(α), (⟨s.1 - i.1 - j.1, by have hs := s.2; cases h.2.1; omega⟩)⟩)
            else 0 :=
  (congrArg (fun C ↦ compFun (C.mul (coordField U (multiBlockFlatIndex (k) ⟨(α), (i)⟩)) (coordField
      U (multiBlockFlatIndex (k) ⟨(β), (j)⟩)))
      (multiBlockFlatIndex (k) ⟨(γ), (s)⟩)) ((multiBlockFManifold k
          U).dualFManifold_toCommAssocAlgebroid
      (multiBlockUnit_isIdentitySection k U) hPs (multiBlockInv_mul hE))).trans
    (compFun_multiBlock_dualMul_coordField hE α i β j γ s)
end CompatibilityAndDual
/-! ### 5. Block-Diagonal Lower-Triangular Toeplitz Nijenhuis Operator & Non-Vacuity -/
section Nijenhuis
variable {r : ℕ} (k : Fin r → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α)))))
/-- Block-indexed coordinate basis `p ↦ coordField U (multiBlockFlatIndex k p) x` of `T_x U`. -/
def multiBlockCoordBasis (x : U) :
    Module.Basis ((α : Fin r) × Fin (k α)) ℝ (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin
        r, k α))))) x) :=
  ((EuclideanSpace.basisFun (Fin (∑ α : Fin r, k α)) ℝ).toBasis.reindex
    (multiBlockFlatIndex k).symm).map (tangentOpenEuclEquiv x).symm
@[simp] theorem multiBlockCoordBasis_apply (x : U) (p : (α : Fin r) × Fin (k α)) :
    multiBlockCoordBasis k U x p = coordField U (multiBlockFlatIndex k p) x := by
  apply (tangentOpenEuclEquiv x).injective; dsimp only [multiBlockCoordBasis]
  rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Module.Basis.reindex_apply,
    Equiv.symm_symm, OrthonormalBasis.coe_toBasis, tangentOpenEuclEquiv_apply, coordField_apply]
@[simp] theorem multiBlockCoordBasis_repr_apply (X : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)) (x : U)
    (p : (α : Fin r) × Fin (k α)) :
    (multiBlockCoordBasis k U x).repr (X x) p = compFun X (multiBlockFlatIndex k p) x := by
  let evalAt : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k)
      α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯) →ₗ[ℝ]
      TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))) x :=
    ⟨⟨fun Y ↦ Y x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hX : X x = ∑ q : (α : Fin r) × Fin (k α),
      compFun X (multiBlockFlatIndex k q) x • multiBlockCoordBasis k U x q := by
    have hsum := congrArg evalAt (sum_compFun_smul_coordField X).symm
    rw [map_sum, ← (multiBlockFlatIndex k).sum_comp] at hsum
    exact hsum.trans (Finset.sum_congr rfl fun q _ ↦ by
      change (compFun X (multiBlockFlatIndex k q) • coordField U (multiBlockFlatIndex k q)) x = _
      rw [ContMDiffSection.smul_apply, multiBlockCoordBasis_apply])
  let f := Finsupp.lapply (R := ℝ) p ∘ₗ (multiBlockCoordBasis k U x).repr.toLinearMap
  have hf (q) (c : ℝ) : f (c • multiBlockCoordBasis k U x q) = Finsupp.single q c p := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, map_smul,
      Module.Basis.repr_self, Finsupp.smul_single', mul_one]
  change f (X x) = _; rw [hX, map_sum]; exact (Finset.sum_eq_single p
    (fun q _ hqp ↦ (hf q _).trans (Finsupp.single_eq_of_ne hqp.symm))
    (fun hp ↦ absurd (Finset.mem_univ p) hp)).trans ((hf p _).trans Finsupp.single_eq_same)
end Nijenhuis
section NijenhuisMatrix
variable {r : ℕ} {k : Fin r → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α))))}
/-- Lower-triangular Toeplitz matrix of the `α`-th Jordan block of `E ∘ -` at `x : U`. -/
def multiBlockNijenhuisBlockMatrix (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) (α : Fin r) (x : U) :
    Matrix (Fin (k α)) (Fin (k α)) ℝ := Matrix.of fun i j ↦
  if h : j.1 ≤ i.1 then compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - j.1, by omega⟩)⟩) x else 0
@[simp] theorem multiBlockNijenhuisBlockMatrix_apply (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑
    α, (k) α))))) : (U) → Type _)⟯)) (α : Fin r) (x : U)
    (i j : Fin (k α)) : multiBlockNijenhuisBlockMatrix E α x i j =
      if h : j.1 ≤ i.1 then compFun E (multiBlockFlatIndex (k) ⟨(α), (⟨i.1 - j.1, by omega⟩)⟩) x
          else 0 := (rfl)
/-- Block-diagonal lower-triangular Toeplitz matrix of `E ∘ -` at `x : U`. -/
def multiBlockNijenhuisMatrix (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) (x : U) :
    Matrix ((α : Fin r) × Fin (k α)) ((α : Fin r) × Fin (k α)) ℝ :=
  Matrix.blockDiagonal' (fun α ↦ multiBlockNijenhuisBlockMatrix E α x)
/-- Definitional unfolding of `multiBlockNijenhuisMatrix`. -/
theorem multiBlockNijenhuisMatrix_def (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) (x : U) : multiBlockNijenhuisMatrix E x =
    Matrix.blockDiagonal' (fun α ↦ multiBlockNijenhuisBlockMatrix E α x) := (rfl)
/-- Matrix of `(multiBlockFManifold k U).bundleMul x (E x)` in `multiBlockCoordBasis`. -/
theorem toMatrix_multiBlock_bundleMul (E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))));
    (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α))))) : (U) → Type _)⟯)) (x : U) :
    LinearMap.toMatrix (multiBlockCoordBasis k U x) (multiBlockCoordBasis k U x)
        ((multiBlockFManifold k U).bundleMul x (E x)).toLinearMap =
      multiBlockNijenhuisMatrix E x := by
  ext ⟨α, i⟩ ⟨β, j⟩; rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    multiBlockCoordBasis_apply, (multiBlockFManifold k U).bundleMul_apply,
    multiBlockCoordBasis_repr_apply, compFun_multiBlock_mul_coordField_right,
    multiBlockNijenhuisMatrix_def]; by_cases hαβ : α = β
  · cases hαβ; rw [Matrix.blockDiagonal'_apply_eq, multiBlockNijenhuisBlockMatrix_apply]
    by_cases hji : j.1 ≤ i.1
    · rw [ite_eq_left ⟨rfl, hji⟩, dite_eq_left hji]
    · rw [ite_eq_right (fun h ↦ hji h.2), dite_eq_right hji, ContMDiffMap.coe_zero, Pi.zero_apply]
  · rw [Matrix.blockDiagonal'_apply_ne (fun γ ↦ multiBlockNijenhuisBlockMatrix E γ x) i j hαβ,
      ite_eq_right (fun h ↦ hαβ h.1.symm), ContMDiffMap.coe_zero, Pi.zero_apply]
/-- Section multiplication `E ∘ -` is Nijenhuis whenever `IsMultiBlockAtlas E`. -/
theorem multiBlock_nijenhuisTorsion_mulEnd_eq_zero {E : (Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k)
    α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α,
    (k) α))))) : (U) → Type _)⟯)} (h : IsMultiBlockAtlas E) :
    LinearMap.nijenhuisTorsion (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
        (U)).bracket
      ((multiBlockFManifold k U).toCommAssocAlgebroid.mulEnd E) = 0 := by
  let FM := multiBlockFManifold k U
  have hPs := (FM.isPseudoeventualIdentity_iff _ _).1
    ((multiBlock_isPseudoeventualIdentity_iff_atlas k U E).2 h)
  rw [← congrArg LieAlgebroid.bracket FM.tangentFAlgebroid_toLieAlgebroid,
    ← congrArg CommAssocAlgebroid.mulEnd FM.tangentFAlgebroid_toCommAssocAlgebroid]
  exact hPs.nijenhuisTorsion_mulEnd_eq_zero
/-- For any eventual identity `E` on `multiBlockFManifold k U`, `E ∘ -` is Nijenhuis. -/
theorem multiBlock_nijenhuisTorsion_mulEnd_eq_zero_of_isEventualIdentity {E : (Cₛ^∞⟮(𝓘(ℝ,
    EuclideanSpace ℝ (Fin (∑ α, (k) α)))); (EuclideanSpace ℝ (Fin (∑ α, (k) α))), (TangentSpace
    ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α))))) : (U) → Type _)⟯)}
    (hE : (multiBlockFManifold k U).IsEventualIdentity (multiBlockUnit k U) E) :
    LinearMap.nijenhuisTorsion (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
        (U)).bracket
      ((multiBlockFManifold k U).toCommAssocAlgebroid.mulEnd E) = 0 :=
  multiBlock_nijenhuisTorsion_mulEnd_eq_zero
    ((multiBlock_isEventualIdentity_iff_atlas k U E).1 hE).1
end NijenhuisMatrix
/-- Joint non-vacuity: open domain `V` where `multiBlockEuler` is regular, eventual, Nijenhuis. -/
theorem multiBlock_regular_eventualIdentity_nonvacuous {r : ℕ} (k : Fin r → ℕ) :
    ∃ V : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α)))), Nonempty V ∧
      (multiBlockFManifold k V).IsRegular (multiBlockEuler k V) ∧
      (multiBlockFManifold k V).IsEventualIdentity (multiBlockUnit k V) (multiBlockEuler k V) ∧
      LinearMap.nijenhuisTorsion (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α, (k) α)))))
          (V)).bracket
        ((multiBlockFManifold k V).toCommAssocAlgebroid.mulEnd (multiBlockEuler k V)) = 0 := by
  let U₀ : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin r, k α)))) :=
    ⟨⋂ α : Fin r, if h0 : 0 < k α then {x | x (multiBlockFlatIndex (k) ⟨(α), (⟨0, h0⟩)⟩) ≠ 0} else
        Set.univ,
      isOpen_iInter_of_finite fun α ↦ by
        split_ifs with h0
        · exact isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (multiBlockFlatIndex (k) ⟨(α), (⟨0,
            h0⟩)⟩)).continuous
        · exact isOpen_univ⟩
  let V := multiBlockRegularLocus k ⊤ ⊓ U₀
  let x₀ : (EuclideanSpace ℝ (Fin (∑ α, k α))) := WithLp.toLp 2 fun p ↦ (((multiBlockFlatIndex
      k).symm p).1.1 : ℝ) + 1
  have hx₀ (α : Fin r) (i : Fin (k α)) : x₀ (multiBlockFlatIndex (k) ⟨(α), (i)⟩) = (α.1 : ℝ) + 1 :=
      by
    change (((multiBlockFlatIndex k).symm _).1.1 : ℝ) + 1 = _; rw [Equiv.symm_apply_apply]
  have hx₀_reg : x₀ ∈ multiBlockRegularLocus k ⊤ :=
    (mem_multiBlockRegularLocus_iff k ⊤ ⟨x₀, trivial⟩).2 <| (multiBlock_isRegularAt_iff k ⊤ _).2
      ⟨fun α h2 ↦ by change x₀ _ ≠ 0; rw [hx₀]; positivity,
       fun {α β} hα hβ hne h ↦ hne <| Fin.ext <| Nat.cast_injective (R := ℝ) <| by
         have h' : x₀ (multiBlockFlatIndex (k) ⟨(α), (⟨0, hα⟩)⟩) = x₀ (multiBlockFlatIndex (k) ⟨(β),
             (⟨0, hβ⟩)⟩) := h; rw [hx₀, hx₀] at h'
         linarith⟩
  have hx₀_U₀ : x₀ ∈ U₀ := Set.mem_iInter.2 fun α ↦ by
    split_ifs with h0 <;> [(change x₀ _ ≠ 0; rw [hx₀]; positivity); trivial]
  have hreg : (multiBlockFManifold k V).IsRegular (multiBlockEuler k V) :=
    (FManifold.isRegular_iff _ _).2 fun x ↦ (multiBlock_isRegularAt_iff k V x).2 <|
      (multiBlock_isRegularAt_iff k ⊤ _).1
        ((mem_multiBlockRegularLocus_iff k ⊤ ⟨(x : _), trivial⟩).1 x.2.1)
  have hev := multiBlockEuler_isEventualIdentity k V fun α h0 x ↦ by
    have h := Set.mem_iInter.1 x.2.2 α; rwa [dite_eq_left h0] at h
  exact ⟨V, ⟨⟨x₀, hx₀_reg, hx₀_U₀⟩⟩, hreg, hev,
    multiBlock_nijenhuisTorsion_mulEnd_eq_zero_of_isEventualIdentity hev⟩
end Papers.arxiv_2407_06368
