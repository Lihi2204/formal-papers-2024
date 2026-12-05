module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Guo, "Symmetry of Derived Delooping
   Level", arXiv:2406.00253 (v2), https://arxiv.org/abs/2406.00253v2, DOI:
   https://doi.org/10.1007/s10468-025-10355-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2406_00253.TensorChain
public import TauCeti.RingTheory.Semisimple.BasicAlgebra

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.RingTheory.Nilpotent.Reduced
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Derived Delooping Level of Tensor Products (Section 4)

This module formalizes Section 4 (`Submission_v3.tex:491-585`) of Ruoyu Guo's *Symmetry of Derived
Delooping Level* (`arXiv:2406.00253v2`).

## Main results

* `ddellMod_simple_tensor_le`: Proposition 4.2 (`prop:ddell of tensor`), proving
  `ddell_{Λ₁ ⊗ Λ₂} (S ⊗[K] T) ≤ s + t` when `(s + t + 1)-dell_{Λ₁} (Ω^s S) = 0` and
  `pd_{Λ₂} T ≤ t` (parameters `m, n` in Lean).
* `exists_tensor_equiv_of_isSimpleModule_of_isAlgClosed`: simple-module tensor splitting over an
  algebraically closed field `K` (`[Field K] [IsAlgClosed K]`) for arbitrary finite-dimensional
  `K`-algebras `Λ₁, Λ₂`, proved via Schur's lemma and Jacobson density.
* `isSimpleModule_tensorRight_of_isBasic_of_isAlgClosed`: over `[Field K] [IsAlgClosed K]`, when
  `Λ₁, Λ₂` are basic (`TauCeti.IsBasic`), every simple right module `S` over `Λ₁` and `T` over `Λ₂`
  satisfies `Module.finrank K S = 1`, `Module.finrank K T = 1`, and `S ⊗[K] T` is a simple right
  `(Λ₁ ⊗[K] Λ₂)`-module of `K`-dimension `1`.
* `ddellAlg_tensor_eq_FindimLeft_of_ge_of_splitting`: general-field form of the first corollary
  of Section 4 taking the simple-module tensor splitting hypothesis `hsimple` explicitly.
* `ddellAlg_tensor_eq_FindimLeft_of_ge`, `ddellAlg_tensor_eq_FindimLeft`: the two corollaries of
  Section 4 over an algebraically closed field `K` (`[Field K] [IsAlgClosed K]`), proving
  `ddell Λ₁ + ddell Λ₂ = ddell (Λ₁ ⊗[K] Λ₂) = Findim (Λ₁ ⊗[K] Λ₂)ᵒᵖ` without an external
  splitting assumption.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian MulOpposite TensorProduct

universe u

/-! ### 1. Truncated Projective Resolutions and Proposition 4.2 -/

section Proposition42

private lemma moduleFinite_syzygy1_of_noetherian (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    [IsNoetherianRing Aᵐᵒᵖ] (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [Module.Finite Aᵐᵒᵖ M] : Module.Finite Aᵐᵒᵖ (syzygy1 Aᵐᵒᵖ M) := by
  have _ : Module.Finite Aᵐᵒᵖ (syzygy Aᵐᵒᵖ 1 M) := moduleFinite_syzygy Aᵐᵒᵖ 1 M
  obtain ⟨e0⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ (syzygyZeroEquiv Aᵐᵒᵖ M)
  let e1 : syzygy Aᵐᵒᵖ 1 M ≃ₗ[Aᵐᵒᵖ] syzygy1 Aᵐᵒᵖ M := (syzygySuccEquiv Aᵐᵒᵖ 0 M).trans e0
  exact Module.Finite.equiv e1

private lemma termPack_congr_prop {A : Type u} [Ring A]
    (Q : ∀ (X : Type u) [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X], Prop)
    {fp₁ fp₂ : FiniteRightModule A} (h : fp₁ = fp₂)
    (h1 : @Q fp₁.carrier fp₁.addCommGroup fp₁.module fp₁.finite) :
    @Q fp₂.carrier fp₂.addCommGroup fp₂.module fp₂.finite := by
  cases h
  exact h1

/-- Truncated projective resolution chain `0 → Ω^m M → P_{m-1} → ⋯ → P_0 → M → 0` of length `m`
over a semiprimary Noetherian ring `Aᵒᵖ`. -/
private noncomputable def truncatedProjChain (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    [IsNoetherianRing Aᵐᵒᵖ] : (m : ℕ) → (M : Type u) → [AddCommGroup M] → [Module Aᵐᵒᵖ M] →
    [Module.Finite Aᵐᵒᵖ M] → ExactResolutionChain A M m
  | 0, M, _, _, _ =>
    have _ : Module.Finite Aᵐᵒᵖ (syzygy Aᵐᵒᵖ 0 M) := moduleFinite_syzygy Aᵐᵒᵖ 0 M
    .zero (syzygy Aᵐᵒᵖ 0 M) (syzygyZeroEquiv Aᵐᵒᵖ M)
  | m + 1, M, _, _, _ =>
    have _ : Module.Finite Aᵐᵒᵖ (syzygy1 Aᵐᵒᵖ M) := moduleFinite_syzygy1_of_noetherian A M
    .succ (projCoverMod Aᵐᵒᵖ M) (projCoverMap Aᵐᵒᵖ M)
      (isProjectiveCover_projCoverMap Aᵐᵒᵖ M).surjective
      (exactResolutionChainCongr (LinearEquiv.refl Aᵐᵒᵖ (syzygy1 Aᵐᵒᵖ M))
        (truncatedProjChain A m (syzygy1 Aᵐᵒᵖ M)))

private lemma truncatedProjChain_term_lt_projective (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    [IsNoetherianRing Aᵐᵒᵖ] (m : ℕ) (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [Module.Finite Aᵐᵒᵖ M] (i : ℕ) (hi : i < m) :
    Module.Projective Aᵐᵒᵖ ((truncatedProjChain A m M).term i (Nat.le_of_lt hi)) := by
  induction m generalizing M i with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    have _ : Module.Finite Aᵐᵒᵖ (syzygy1 Aᵐᵒᵖ M) := moduleFinite_syzygy1_of_noetherian A M
    cases i with
    | zero => exact (isProjectiveCover_projCoverMap Aᵐᵒᵖ M).projective
    | succ i =>
      have hi' : i < m := Nat.succ_lt_succ_iff.mp hi
      have hpack : (truncatedProjChain A (m + 1) M).termPack (i + 1) (Nat.le_of_lt hi) =
          (truncatedProjChain A m (syzygy1 Aᵐᵒᵖ M)).termPack i (Nat.le_of_lt hi') :=
        exactResolutionChainCongr_termPack _ _ i (Nat.le_of_lt hi')
      let P : ∀ (X : Type u) [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X], Prop :=
        fun X _ _ _ ↦ Module.Projective Aᵐᵒᵖ X
      have hih : @P ((truncatedProjChain A m (syzygy1 Aᵐᵒᵖ M)).term i (Nat.le_of_lt hi'))
          ((truncatedProjChain A m (syzygy1 Aᵐᵒᵖ M)).instAddCommGroupTerm i (Nat.le_of_lt hi'))
          ((truncatedProjChain A m (syzygy1 Aᵐᵒᵖ M)).instModuleTerm i (Nat.le_of_lt hi'))
          ((truncatedProjChain A m (syzygy1 Aᵐᵒᵖ M)).instModuleFiniteTerm i (Nat.le_of_lt hi')) :=
        ih (syzygy1 Aᵐᵒᵖ M) i hi'
      exact termPack_congr_prop P hpack.symm hih

private lemma truncatedProjChain_term_eq_syzygy (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    [IsNoetherianRing Aᵐᵒᵖ] (m : ℕ) (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [Module.Finite Aᵐᵒᵖ M] :
    Nonempty ((truncatedProjChain A m M).term m (le_refl m) ≃ₗ[Aᵐᵒᵖ] syzygy Aᵐᵒᵖ m M) := by
  induction m generalizing M with
  | zero =>
    let _ := A
    exact ⟨LinearEquiv.refl Aᵐᵒᵖ (syzygy Aᵐᵒᵖ 0 M)⟩
  | succ m ih =>
    have _ : Module.Finite Aᵐᵒᵖ (syzygy1 Aᵐᵒᵖ M) := moduleFinite_syzygy1_of_noetherian A M
    have hpack : (truncatedProjChain A (m + 1) M).termPack (m + 1) (le_refl (m + 1)) =
        (truncatedProjChain A m (syzygy1 Aᵐᵒᵖ M)).termPack m (le_refl m) :=
      exactResolutionChainCongr_termPack _ _ m (le_refl m)
    let P : ∀ (X : Type u) [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X], Prop :=
      fun X _ _ _ ↦ Nonempty (X ≃ₗ[Aᵐᵒᵖ] syzygy Aᵐᵒᵖ m (syzygy1 Aᵐᵒᵖ M))
    have hih : @P ((truncatedProjChain A m (syzygy1 Aᵐᵒᵖ M)).term m (le_refl m))
        ((truncatedProjChain A m (syzygy1 Aᵐᵒᵖ M)).instAddCommGroupTerm m (le_refl m))
        ((truncatedProjChain A m (syzygy1 Aᵐᵒᵖ M)).instModuleTerm m (le_refl m))
        ((truncatedProjChain A m (syzygy1 Aᵐᵒᵖ M)).instModuleFiniteTerm m (le_refl m)) :=
      ih (syzygy1 Aᵐᵒᵖ M)
    have hres : @P ((truncatedProjChain A (m + 1) M).term (m + 1) (le_refl (m + 1)))
        ((truncatedProjChain A (m + 1) M).instAddCommGroupTerm (m + 1) (le_refl (m + 1)))
        ((truncatedProjChain A (m + 1) M).instModuleTerm (m + 1) (le_refl (m + 1)))
        ((truncatedProjChain A (m + 1) M).instModuleFiniteTerm (m + 1) (le_refl (m + 1))) :=
      termPack_congr_prop P hpack.symm hih
    obtain ⟨e'⟩ := hres
    obtain ⟨eshift⟩ := syzygy_add_nonempty_linearEquiv Aᵐᵒᵖ m 1 M
    obtain ⟨e0⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ (syzygyZeroEquiv Aᵐᵒᵖ M)
    let e1 : syzygy Aᵐᵒᵖ 1 M ≃ₗ[Aᵐᵒᵖ] syzygy1 Aᵐᵒᵖ M :=
      (syzygySuccEquiv Aᵐᵒᵖ 0 M).trans e0
    obtain ⟨esyz1⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ m e1
    exact ⟨e'.trans (esyz1.symm.trans eshift.symm)⟩

private lemma syzygy_projective_of_hasProjectiveDimensionLT (A : Type u) [Ring A]
    [IsSemiprimaryRing Aᵐᵒᵖ] (n : ℕ) (T : Type u) [AddCommGroup T] [Module Aᵐᵒᵖ T]
    (hT : HasProjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ T) (n + 1)) :
    Module.Projective Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n T) := by
  induction n generalizing T with
  | zero =>
    have _ : Module.Projective Aᵐᵒᵖ T :=
      (IsProjective.iff_projective T).mpr
        ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of Aᵐᵒᵖ T)).mpr hT)
    exact Module.Projective.of_equiv (syzygyZeroEquiv Aᵐᵒᵖ T).symm
  | succ n ih =>
    have hker₀ : HasProjectiveDimensionLT
        (ModuleCat.of Aᵐᵒᵖ ↥(LinearMap.ker (projCoverMap Aᵐᵒᵖ T))) (n + 1) :=
      ((projCoverMap Aᵐᵒᵖ T).hasProjectiveDimensionLE_succ_iff_ker
        (isProjectiveCover_projCoverMap Aᵐᵒᵖ T).surjective n).mp hT
    let eKer : ModuleCat.of Aᵐᵒᵖ (syzygy1 Aᵐᵒᵖ T) ≃ₗ[Aᵐᵒᵖ]
        ModuleCat.of Aᵐᵒᵖ ↥(LinearMap.ker (projCoverMap Aᵐᵒᵖ T)) :=
      { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hker : HasProjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ (syzygy1 Aᵐᵒᵖ T)) (n + 1) :=
      hasProjectiveDimensionLT_of_iso eKer.toModuleIso.symm (n + 1)
    have _ : Module.Projective Aᵐᵒᵖ (syzygy Aᵐᵒᵖ n (syzygy1 Aᵐᵒᵖ T)) := ih (syzygy1 Aᵐᵒᵖ T) hker
    obtain ⟨eshift⟩ := syzygy_add_nonempty_linearEquiv Aᵐᵒᵖ n 1 T
    obtain ⟨e0⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ (syzygyZeroEquiv Aᵐᵒᵖ T)
    let e1 : syzygy Aᵐᵒᵖ 1 T ≃ₗ[Aᵐᵒᵖ] syzygy1 Aᵐᵒᵖ T :=
      (syzygySuccEquiv Aᵐᵒᵖ 0 T).trans e0
    obtain ⟨esyz1⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ n e1
    exact Module.Projective.of_equiv (esyz1.symm.trans eshift.symm)

/-- If `k-dell X₁ = 0` and `k-dell X₂ = 0`, then `k-dell (X₁ × X₂) = 0`. -/
private lemma kdellMod_prod_eq_zero (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (k : ℕ)
    (X₁ X₂ : Type u) [AddCommGroup X₁] [Module Aᵐᵒᵖ X₁]
    [AddCommGroup X₂] [Module Aᵐᵒᵖ X₂]
    (h1 : kdellMod A k X₁ = 0) (h2 : kdellMod A k X₂ = 0) :
    kdellMod A k (X₁ × X₂) = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hw1 : ∃ (N₁ : Type u) (_ : AddCommGroup N₁) (_ : Module Aᵐᵒᵖ N₁)
      (_ : Module.Finite Aᵐᵒᵖ N₁),
      IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ 0 X₁) (syzygy Aᵐᵒᵖ (0 + k) N₁) := by
    by_contra hno
    push Not at hno
    have hge1 : (1 : ℕ∞) ≤ kdellMod A k X₁ := by
      refine le_sInf ?_
      rintro x ⟨d, rfl, N, _, _, _, hsum⟩
      rcases d with _ | d'
      · exact absurd hsum (hno N inferInstance inferInstance inferInstance)
      · exact ENat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.zero_le d'))
    rw [h1] at hge1
    exact not_lt_of_ge hge1 (Nat.cast_pos.mpr Nat.one_pos)
  have hw2 : ∃ (N₂ : Type u) (_ : AddCommGroup N₂) (_ : Module Aᵐᵒᵖ N₂)
      (_ : Module.Finite Aᵐᵒᵖ N₂),
      IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ 0 X₂) (syzygy Aᵐᵒᵖ (0 + k) N₂) := by
    by_contra hno
    push Not at hno
    have hge1 : (1 : ℕ∞) ≤ kdellMod A k X₂ := by
      refine le_sInf ?_
      rintro x ⟨d, rfl, N, _, _, _, hsum⟩
      rcases d with _ | d'
      · exact absurd hsum (hno N inferInstance inferInstance inferInstance)
      · exact ENat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.zero_le d'))
    rw [h2] at hge1
    exact not_lt_of_ge hge1 (Nat.cast_pos.mpr Nat.one_pos)
  obtain ⟨N₁, _, _, hN₁_fin, hsum1⟩ := hw1
  obtain ⟨N₂, _, _, hN₂_fin, hsum2⟩ := hw2
  obtain ⟨eL⟩ := syzygy_prod_nonempty_linearEquiv Aᵐᵒᵖ 0 X₁ X₂
  obtain ⟨eR⟩ := syzygy_prod_nonempty_linearEquiv Aᵐᵒᵖ (0 + k) N₁ N₂
  have hprod_sum : IsStableDirectSummand Aᵐᵒᵖ
      (syzygy Aᵐᵒᵖ 0 X₁ × syzygy Aᵐᵒᵖ 0 X₂) (syzygy Aᵐᵒᵖ (0 + k) N₁ × syzygy Aᵐᵒᵖ (0 + k) N₂) := by
    rcases hsum1 with ⟨P₁, _, _, _, _, hd1'⟩
    rcases hsum2 with ⟨P₂, _, _, _, _, hd2'⟩
    refine ⟨P₁ × P₂, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    let eMid : ((syzygy Aᵐᵒᵖ (0 + k) N₁ × P₁) × (syzygy Aᵐᵒᵖ (0 + k) N₂ × P₂)) ≃ₗ[Aᵐᵒᵖ]
        ((syzygy Aᵐᵒᵖ (0 + k) N₁ × syzygy Aᵐᵒᵖ (0 + k) N₂) × (P₁ × P₂)) :=
      { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    exact (hd1'.prodMap hd2').of_linearEquiv_right eMid
  have htot : IsStableDirectSummand Aᵐᵒᵖ
      (syzygy Aᵐᵒᵖ 0 (X₁ × X₂)) (syzygy Aᵐᵒᵖ (0 + k) (N₁ × N₂)) :=
    (hprod_sum.of_linearEquiv_left eL).of_linearEquiv_right eR.symm
  exact kdellMod_le_of_exists A (N₁ × N₂) htot

private lemma isArtinianRing_op_of_finite_fieldDel (K : Type u) [Field K]
    (Λ : Type u) [Ring Λ] [Algebra K Λ] [Module.Finite K Λ] :
    IsArtinianRing Λᵐᵒᵖ :=
  isArtinian_of_tower K (S := Λᵐᵒᵖ) (M := Λᵐᵒᵖ) inferInstance

/-- For finitely generated right modules `S ∈ mod Λ₁` and `T ∈ mod Λ₂` with `pd_{Λ₂} T ≤ t` and
`(s + t + 1)-dell_{Λ₁}(Ω^s S) = 0` (`s = m`, `t = n`), we have
`ddell_{Λ₁ ⊗[K] Λ₂}(S ⊗[K] T) ≤ s + t`. -/
theorem ddellMod_simple_tensor_le (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂]
    (S : Type u) [AddCommGroup S] [Module Λ₁ᵐᵒᵖ S] [Module K S] [IsScalarTower K Λ₁ᵐᵒᵖ S]
    [Module.Finite Λ₁ᵐᵒᵖ S]
    (T : Type u) [AddCommGroup T] [Module Λ₂ᵐᵒᵖ T] [Module K T] [IsScalarTower K Λ₂ᵐᵒᵖ T]
    [Module.Finite Λ₂ᵐᵒᵖ T]
    (m n : ℕ)
    (hm : have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ :=
        (TauCeti.isSemiprimaryRing_mulOpposite_iff Λ₁).mpr (isSemiprimaryRing_of_finite_field K Λ₁)
      kdellMod Λ₁ (m + n + 1) (syzygy Λ₁ᵐᵒᵖ m S) = 0)
    (hn : CategoryTheory.projectiveDimension (ModuleCat.of Λ₂ᵐᵒᵖ T) ≤ (n : WithBot ℕ∞)) :
    have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff (Λ₁ ⊗[K] Λ₂)).mpr
        (isSemiprimaryRing_of_finite_field K (Λ₁ ⊗[K] Λ₂))
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (S ⊗[K] T) := moduleTensorRight K Λ₁ Λ₂ S T
    ddellMod (Λ₁ ⊗[K] Λ₂) (S ⊗[K] T) ≤ ((m + n : ℕ) : ℕ∞) := by
  have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₁
  have _ : IsSemiprimaryRing Λ₂ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₂
  have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    isSemiprimaryRing_op_of_finite_field K (Λ₁ ⊗[K] Λ₂)
  have _ : IsNoetherianRing Λ₁ᵐᵒᵖ := isNoetherianRing_op_of_finite_field K Λ₁
  have _ : IsNoetherianRing Λ₂ᵐᵒᵖ := isNoetherianRing_op_of_finite_field K Λ₂
  have _ : IsNoetherianRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    isNoetherianRing_op_of_finite_field K (Λ₁ ⊗[K] Λ₂)
  intro _
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (S ⊗[K] T) := moduleTensorRight K Λ₁ Λ₂ S T
  have hm' : kdellMod Λ₁ (m + n + 1) (syzygy Λ₁ᵐᵒᵖ m S) = 0 := hm
  have hT_lt : HasProjectiveDimensionLT (ModuleCat.of Λ₂ᵐᵒᵖ T) (n + 1) :=
    (projectiveDimension_le_iff _ _).mp hn
  let ch₁ := truncatedProjChain Λ₁ m S
  let ch₂ := truncatedProjChain Λ₂ n T
  let ch := tensorExactResolutionChain K Λ₁ Λ₂ ch₁ ch₂
  refine sInf_le ⟨m + n, m + n, rfl, le_refl (m + n), S ⊗[K] T, inferInstance, inferInstance,
    LinearEquiv.refl (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (S ⊗[K] T), ch, fun r hr ↦ ?_⟩
  have hzero : kdellMod (Λ₁ ⊗[K] Λ₂) (r + 1) (ch.term r hr) = 0 := by
    refine tensorExactResolutionChain_term_prop K Λ₁ Λ₂
      (fun X _ _ _ ↦ kdellMod (Λ₁ ⊗[K] Λ₂) (r + 1) X = 0)
      (kdellMod_eq_zero_of_projective (Λ₁ ⊗[K] Λ₂) (r + 1) PUnit.{u + 1})
      (fun _ _ _ _ _ _ _ _ e h ↦ (kdellMod_eq_of_linearEquiv (Λ₁ ⊗[K] Λ₂) (r + 1) e).trans h)
      (fun X₁ X₂ _ _ _ _ _ _ h1 h2 ↦ kdellMod_prod_eq_zero (Λ₁ ⊗[K] Λ₂) (r + 1) X₁ X₂ h1 h2)
      ch₁ ch₂ r hr fun i hi j hj hij ↦ ?_
    have hQj_proj : Module.Projective Λ₂ᵐᵒᵖ (ch₂.term j hj) := by
      rcases lt_or_eq_of_le hj with hj_lt | hj_eq
      · exact truncatedProjChain_term_lt_projective Λ₂ n T j hj_lt
      · subst hj_eq
        obtain ⟨eT⟩ := truncatedProjChain_term_eq_syzygy Λ₂ j T
        have hsyz_proj := syzygy_projective_of_hasProjectiveDimensionLT Λ₂ j T hT_lt
        exact Module.Projective.of_equiv eT.symm
    rcases lt_or_eq_of_le hi with hi_lt | hi_eq
    · have hPi_proj : Module.Projective Λ₁ᵐᵒᵖ (ch₁.term i hi) :=
        truncatedProjChain_term_lt_projective Λ₁ m S i hi_lt
      have hten_proj : Module.Projective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ
          (KRightMod K Λ₁ (ch₁.term i hi) ⊗[K] KRightMod K Λ₂ (ch₂.term j hj)) :=
        moduleProjective_tensorRight K Λ₁ Λ₂ _ _
      exact kdellMod_eq_zero_of_projective (Λ₁ ⊗[K] Λ₂) (r + 1) _
    · subst hi_eq
      have _ : Module.Finite Λ₁ᵐᵒᵖ (syzygy Λ₁ᵐᵒᵖ i S) := moduleFinite_syzygy Λ₁ᵐᵒᵖ i S
      obtain ⟨eS⟩ := truncatedProjChain_term_eq_syzygy Λ₁ i S
      let eSK : KRightMod K Λ₁ (ch₁.term i hi) ≃ₗ[Λ₁ᵐᵒᵖ] KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ i S) :=
        (KRightMod.linearEquiv K Λ₁ _).trans
          (eS.trans (KRightMod.linearEquiv K Λ₁ _).symm)
      let eTen : (KRightMod K Λ₁ (ch₁.term i hi) ⊗[K] KRightMod K Λ₂ (ch₂.term j hj)) ≃ₗ[
          (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ]
          (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ i S) ⊗[K] KRightMod K Λ₂ (ch₂.term j hj)) :=
        { toFun := tensorRightMap K Λ₁ Λ₂ eSK.toLinearMap LinearMap.id
          invFun := tensorRightMap K Λ₁ Λ₂ eSK.symm.toLinearMap LinearMap.id
          left_inv := fun x ↦ by
            induction x using TensorProduct.inductionOn with
            | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
            | tmul a b =>
              change eSK.symm (eSK a) ⊗ₜ[K] b = a ⊗ₜ[K] b
              rw [eSK.symm_apply_apply]
          right_inv := fun x ↦ by
            induction x using TensorProduct.inductionOn with
            | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
            | tmul a b =>
              change eSK (eSK.symm a) ⊗ₜ[K] b = a ⊗ₜ[K] b
              rw [eSK.apply_symm_apply]
          map_add' := map_add _
          map_smul' := (tensorRightMap K Λ₁ Λ₂ eSK.toLinearMap LinearMap.id).map_smul }
      rw [kdellMod_eq_of_linearEquiv (Λ₁ ⊗[K] Λ₂) (r + 1) eTen]
      have hle_step := kdellMod_tensor_projective_le K Λ₁ Λ₂ (r + 1)
        (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ i S)) (KRightMod K Λ₂ (ch₂.term j hj))
      have heq_syz : kdellMod Λ₁ (r + 1) (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ i S)) =
          kdellMod Λ₁ (r + 1) (syzygy Λ₁ᵐᵒᵖ i S) :=
        kdellMod_eq_of_linearEquiv Λ₁ (r + 1) (KRightMod.linearEquiv K Λ₁ _)
      have hle_k : kdellMod Λ₁ (r + 1) (syzygy Λ₁ᵐᵒᵖ i S) ≤
          kdellMod Λ₁ (i + n + 1) (syzygy Λ₁ᵐᵒᵖ i S) :=
        kdellMod_le_of_le Λ₁ (by omega : r + 1 ≤ i + n + 1) (syzygy Λ₁ᵐᵒᵖ i S)
      rw [← nonpos_iff_eq_zero]
      calc kdellMod (Λ₁ ⊗[K] Λ₂) (r + 1)
              (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ i S) ⊗[K] KRightMod K Λ₂ (ch₂.term j hj))
          ≤ kdellMod Λ₁ (r + 1) (KRightMod K Λ₁ (syzygy Λ₁ᵐᵒᵖ i S)) := hle_step
        _ = kdellMod Λ₁ (r + 1) (syzygy Λ₁ᵐᵒᵖ i S) := heq_syz
        _ ≤ kdellMod Λ₁ (i + n + 1) (syzygy Λ₁ᵐᵒᵖ i S) := hle_k
        _ = 0 := hm'
  rw [hzero]
  exact zero_le

end Proposition42

/-! ### 2. Simple-Module Tensor Splitting over Algebraically Closed Fields -/

section TensorSimpleSplitting

private lemma exists_simple_submodule_of_finiteDimensional
    (K A M : Type u) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [FiniteDimensional K M] [Nontrivial M] :
    ∃ N : Submodule A M, IsSimpleModule A N := by
  classical
  let S : Set ℕ :=
    {d | ∃ N : Submodule A M, N ≠ ⊥ ∧ Module.finrank K (N.restrictScalars K) = d}
  have hS : S.Nonempty :=
    ⟨Module.finrank K ((⊤ : Submodule A M).restrictScalars K), ⊤, top_ne_bot, rfl⟩
  obtain ⟨N, hN_ne, hN_dim⟩ := Nat.find_spec hS
  have hN_nt : Nontrivial N := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hN_ne (eq_bot_iff.mpr fun x hx ↦ congr_arg Subtype.val (hsub.elim ⟨x, hx⟩ 0))
  refine ⟨N, { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun L ↦ ?_ }⟩
  by_cases hL : L = ⊥
  · exact Or.inl hL
  · right
    let L' : Submodule A M := L.map N.subtype
    have hL'_ne : L' ≠ ⊥ := by
      intro hbot
      apply hL
      rw [eq_bot_iff]
      intro x hx
      have hx' : (x : M) ∈ L' := ⟨x, hx, rfl⟩
      rw [hbot, Submodule.mem_bot] at hx'
      exact Subtype.ext hx'
    have hL'_le : L' ≤ N := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hL'_mem : Module.finrank K (L'.restrictScalars K) ∈ S := ⟨L', hL'_ne, rfl⟩
    have hle_dim :
        Module.finrank K (N.restrictScalars K) ≤ Module.finrank K (L'.restrictScalars K) := by
      rw [hN_dim]
      exact Nat.find_min' hS hL'_mem
    have heqK : L'.restrictScalars K = N.restrictScalars K :=
      Submodule.eq_of_le_of_finrank_le hL'_le hle_dim
    have heq : L' = N := Submodule.ext fun x ↦ SetLike.ext_iff.mp heqK x
    rw [eq_top_iff]
    intro x _
    have hxN : (x : M) ∈ L' := (SetLike.ext_iff.mp heq (x : M)).mpr x.2
    obtain ⟨y, hy, hyx⟩ := hxN
    have hy' : y = x := Subtype.ext hyx
    exact hy' ▸ hy

private structure ResLeftMod (K Λ₁ Λ₂ W : Type u) where
  toW : W

private lemma ResLeftMod.ext {K Λ₁ Λ₂ W : Type u} {x y : ResLeftMod K Λ₁ Λ₂ W}
    (h : x.toW = y.toW) : x = y := by
  cases x; cases y; congr

private instance instAddCommGroupResLeftMod (K Λ₁ Λ₂ W : Type u) [AddCommGroup W] :
    AddCommGroup (ResLeftMod K Λ₁ Λ₂ W) where
  add x y := ⟨x.toW + y.toW⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toW⟩
  sub x y := ⟨x.toW - y.toW⟩
  nsmul n x := ⟨n • x.toW⟩
  zsmul z x := ⟨z • x.toW⟩
  add_assoc x y z := ResLeftMod.ext (add_assoc x.toW y.toW z.toW)
  zero_add x := ResLeftMod.ext (zero_add x.toW)
  add_zero x := ResLeftMod.ext (add_zero x.toW)
  nsmul_zero x := ResLeftMod.ext (zero_nsmul x.toW)
  nsmul_succ n x := ResLeftMod.ext (succ_nsmul x.toW n)
  sub_eq_add_neg x y := ResLeftMod.ext (sub_eq_add_neg x.toW y.toW)
  zsmul_zero' x := ResLeftMod.ext (zero_zsmul x.toW)
  zsmul_succ' n x := ResLeftMod.ext (SubNegMonoid.zsmul_succ' n x.toW)
  zsmul_neg' n x := ResLeftMod.ext (SubNegMonoid.zsmul_neg' n x.toW)
  neg_add_cancel x := ResLeftMod.ext (neg_add_cancel x.toW)
  add_comm x y := ResLeftMod.ext (add_comm x.toW y.toW)

private def leftResAlgHom (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] :
    Λ₁ᵐᵒᵖ →ₐ[K] (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ where
  toFun a := op (unop a ⊗ₜ[K] (1 : Λ₂))
  map_one' := rfl
  map_mul' a₁ a₂ := by
    apply unop_injective
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  map_zero' := by simp
  map_add' a₁ a₂ := by
    apply unop_injective
    simp [TensorProduct.add_tmul]
  commutes' c := by
    apply unop_injective
    change algebraMap K Λ₁ c ⊗ₜ[K] (1 : Λ₂) = algebraMap K (Λ₁ ⊗[K] Λ₂) c
    rfl

private instance instModuleOppResLeftMod (K Λ₁ Λ₂ W : Type u) [Field K]
    [Ring Λ₁] [Algebra K Λ₁] [Ring Λ₂] [Algebra K Λ₂]
    [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W] :
    Module Λ₁ᵐᵒᵖ (ResLeftMod K Λ₁ Λ₂ W) where
  smul a x := ⟨leftResAlgHom K Λ₁ Λ₂ a • x.toW⟩
  one_smul x := ResLeftMod.ext (by
    change leftResAlgHom K Λ₁ Λ₂ 1 • x.toW = x.toW; rw [map_one, one_smul])
  mul_smul a₁ a₂ x := ResLeftMod.ext (by
    change leftResAlgHom K Λ₁ Λ₂ (a₁ * a₂) • x.toW =
      leftResAlgHom K Λ₁ Λ₂ a₁ • (leftResAlgHom K Λ₁ Λ₂ a₂ • x.toW)
    rw [map_mul, mul_smul])
  smul_zero _ := ResLeftMod.ext (smul_zero _)
  smul_add _ _ _ := ResLeftMod.ext (smul_add _ _ _)
  add_smul a₁ a₂ x := ResLeftMod.ext (by
    change leftResAlgHom K Λ₁ Λ₂ (a₁ + a₂) • x.toW =
      leftResAlgHom K Λ₁ Λ₂ a₁ • x.toW + leftResAlgHom K Λ₁ Λ₂ a₂ • x.toW
    rw [map_add, add_smul])
  zero_smul x := ResLeftMod.ext (by
    change leftResAlgHom K Λ₁ Λ₂ 0 • x.toW = 0; rw [map_zero, zero_smul])

private instance instModuleKResLeftMod (K Λ₁ Λ₂ W : Type u) [Field K]
    [Ring Λ₁] [Algebra K Λ₁] [Ring Λ₂] [Algebra K Λ₂]
    [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W] :
    Module K (ResLeftMod K Λ₁ Λ₂ W) where
  smul c x := ⟨algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ c • x.toW⟩
  one_smul x := ResLeftMod.ext (by
    change algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ 1 • x.toW = x.toW; rw [map_one, one_smul])
  mul_smul c₁ c₂ x := ResLeftMod.ext (by
    change algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (c₁ * c₂) • x.toW =
      algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ c₁ • (algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ c₂ • x.toW)
    rw [map_mul, mul_smul])
  smul_zero _ := ResLeftMod.ext (smul_zero _)
  smul_add _ _ _ := ResLeftMod.ext (smul_add _ _ _)
  add_smul c₁ c₂ x := ResLeftMod.ext (by
    change algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (c₁ + c₂) • x.toW =
      algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ c₁ • x.toW + algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ c₂ • x.toW
    rw [map_add, add_smul])
  zero_smul x := ResLeftMod.ext (by
    change algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ 0 • x.toW = 0; rw [map_zero, zero_smul])

private instance instIsScalarTowerResLeftMod (K Λ₁ Λ₂ W : Type u) [Field K]
    [Ring Λ₁] [Algebra K Λ₁] [Ring Λ₂] [Algebra K Λ₂]
    [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W] :
    IsScalarTower K Λ₁ᵐᵒᵖ (ResLeftMod K Λ₁ Λ₂ W) :=
  ⟨fun c a x ↦ ResLeftMod.ext (by
    change leftResAlgHom K Λ₁ Λ₂ (c • a) • x.toW =
      algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ c • (leftResAlgHom K Λ₁ Λ₂ a • x.toW)
    rw [map_smul, Algebra.smul_def, mul_smul])⟩

private lemma finiteDimensional_resLeftMod (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂]
    (W : Type u) [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W]
    [hW : IsSimpleModule (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W] :
    FiniteDimensional K (ResLeftMod K Λ₁ Λ₂ W) := by
  have _ : Nontrivial W := hW.nontrivial
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let f : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ →ₗ[K] ResLeftMod K Λ₁ Λ₂ W :=
    { toFun := fun r ↦ ⟨r • w₀⟩
      map_add' := fun r₁ r₂ ↦ ResLeftMod.ext (add_smul r₁ r₂ w₀)
      map_smul' := fun c r ↦ ResLeftMod.ext (by
        change (c • r) • w₀ = algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ c • (r • w₀)
        rw [Algebra.smul_def, mul_smul]) }
  have hf_surj : Function.Surjective f := fun x ↦ by
    obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ hw₀ x.toW
    exact ⟨r, ResLeftMod.ext hr⟩
  have _ : Module.Finite K (Λ₁ ⊗[K] Λ₂) := inferInstance
  have _ : Module.Finite K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  exact Module.Finite.of_surjective f hf_surj

private structure TensorHom (K Λ₁ Λ₂ W : Type u) [Field K]
    [Ring Λ₁] [Algebra K Λ₁] [Ring Λ₂] [Algebra K Λ₂]
    [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W]
    (S₀ : Submodule Λ₁ᵐᵒᵖ (ResLeftMod K Λ₁ Λ₂ W)) where
  toLinearMap : S₀ →ₗ[Λ₁ᵐᵒᵖ] ResLeftMod K Λ₁ Λ₂ W

private lemma TensorHom.ext {K Λ₁ Λ₂ W : Type u} [Field K]
    [Ring Λ₁] [Algebra K Λ₁] [Ring Λ₂] [Algebra K Λ₂]
    [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W]
    {S₀ : Submodule Λ₁ᵐᵒᵖ (ResLeftMod K Λ₁ Λ₂ W)}
    {φ₁ φ₂ : TensorHom K Λ₁ Λ₂ W S₀}
    (h : φ₁.toLinearMap = φ₂.toLinearMap) : φ₁ = φ₂ := by
  cases φ₁; cases φ₂; congr

private instance instAddCommGroupTensorHom (K Λ₁ Λ₂ W : Type u) [Field K]
    [Ring Λ₁] [Algebra K Λ₁] [Ring Λ₂] [Algebra K Λ₂]
    [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W]
    (S₀ : Submodule Λ₁ᵐᵒᵖ (ResLeftMod K Λ₁ Λ₂ W)) :
    AddCommGroup (TensorHom K Λ₁ Λ₂ W S₀) where
  add φ₁ φ₂ := ⟨φ₁.toLinearMap + φ₂.toLinearMap⟩
  zero := ⟨0⟩
  neg φ := ⟨-φ.toLinearMap⟩
  sub φ₁ φ₂ := ⟨φ₁.toLinearMap - φ₂.toLinearMap⟩
  nsmul n φ := ⟨n • φ.toLinearMap⟩
  zsmul z φ := ⟨z • φ.toLinearMap⟩
  add_assoc _ _ _ := TensorHom.ext (add_assoc _ _ _)
  zero_add _ := TensorHom.ext (zero_add _)
  add_zero _ := TensorHom.ext (add_zero _)
  nsmul_zero _ := TensorHom.ext (zero_nsmul _)
  nsmul_succ _ _ := TensorHom.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := TensorHom.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := TensorHom.ext (zero_zsmul _)
  zsmul_succ' _ _ := TensorHom.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := TensorHom.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := TensorHom.ext (neg_add_cancel _)
  add_comm _ _ := TensorHom.ext (add_comm _ _)

private def rightResAlgHom (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] :
    Λ₂ᵐᵒᵖ →ₐ[K] (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ where
  toFun b := op ((1 : Λ₁) ⊗ₜ[K] unop b)
  map_one' := rfl
  map_mul' b₁ b₂ := by
    apply unop_injective
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  map_zero' := by simp
  map_add' b₁ b₂ := by
    apply unop_injective
    simp [TensorProduct.tmul_add]
  commutes' c := by
    apply unop_injective
    change (1 : Λ₁) ⊗ₜ[K] algebraMap K Λ₂ c = algebraMap K (Λ₁ ⊗[K] Λ₂) c
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

private lemma leftResAlgHom_commute_rightResAlgHom (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (a : Λ₁ᵐᵒᵖ) (b : Λ₂ᵐᵒᵖ) :
    Commute (leftResAlgHom K Λ₁ Λ₂ a) (rightResAlgHom K Λ₁ Λ₂ b) := by
  apply unop_injective
  change unop (rightResAlgHom K Λ₁ Λ₂ b) * unop (leftResAlgHom K Λ₁ Λ₂ a) =
    unop (leftResAlgHom K Λ₁ Λ₂ a) * unop (rightResAlgHom K Λ₁ Λ₂ b)
  dsimp [leftResAlgHom, rightResAlgHom]
  simp only [one_mul, mul_one]

private instance instModuleOppTensorHom (K Λ₁ Λ₂ W : Type u) [Field K]
    [Ring Λ₁] [Algebra K Λ₁] [Ring Λ₂] [Algebra K Λ₂]
    [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W]
    (S₀ : Submodule Λ₁ᵐᵒᵖ (ResLeftMod K Λ₁ Λ₂ W)) :
    Module Λ₂ᵐᵒᵖ (TensorHom K Λ₁ Λ₂ W S₀) where
  smul b φ := ⟨{
    toFun := fun s ↦ ⟨rightResAlgHom K Λ₁ Λ₂ b • (φ.toLinearMap s).toW⟩
    map_add' := fun s₁ s₂ ↦ ResLeftMod.ext (by
      rw [φ.toLinearMap.map_add]
      change rightResAlgHom K Λ₁ Λ₂ b • ((φ.toLinearMap s₁).toW + (φ.toLinearMap s₂).toW) =
        rightResAlgHom K Λ₁ Λ₂ b • (φ.toLinearMap s₁).toW +
          rightResAlgHom K Λ₁ Λ₂ b • (φ.toLinearMap s₂).toW
      exact smul_add _ _ _)
    map_smul' := fun a s ↦ ResLeftMod.ext (by
      rw [RingHom.id_apply, φ.toLinearMap.map_smul]
      change rightResAlgHom K Λ₁ Λ₂ b • (leftResAlgHom K Λ₁ Λ₂ a • (φ.toLinearMap s).toW) =
        leftResAlgHom K Λ₁ Λ₂ a • (rightResAlgHom K Λ₁ Λ₂ b • (φ.toLinearMap s).toW)
      rw [← mul_smul, ← mul_smul, (leftResAlgHom_commute_rightResAlgHom K Λ₁ Λ₂ a b).symm]) }⟩
  one_smul _ := TensorHom.ext (LinearMap.ext fun _ ↦ ResLeftMod.ext (by
    change rightResAlgHom K Λ₁ Λ₂ 1 • _ = _; rw [map_one, one_smul]))
  mul_smul b₁ b₂ _ := TensorHom.ext (LinearMap.ext fun _ ↦ ResLeftMod.ext (by
    change rightResAlgHom K Λ₁ Λ₂ (b₁ * b₂) • _ =
      rightResAlgHom K Λ₁ Λ₂ b₁ • (rightResAlgHom K Λ₁ Λ₂ b₂ • _)
    rw [map_mul, mul_smul]))
  smul_zero _ := TensorHom.ext (LinearMap.ext fun _ ↦ ResLeftMod.ext (smul_zero _))
  smul_add _ _ _ := TensorHom.ext (LinearMap.ext fun _ ↦ ResLeftMod.ext (smul_add _ _ _))
  add_smul b₁ b₂ _ := TensorHom.ext (LinearMap.ext fun _ ↦ ResLeftMod.ext (by
    change rightResAlgHom K Λ₁ Λ₂ (b₁ + b₂) • _ =
      rightResAlgHom K Λ₁ Λ₂ b₁ • _ + rightResAlgHom K Λ₁ Λ₂ b₂ • _
    rw [map_add, add_smul]))
  zero_smul _ := TensorHom.ext (LinearMap.ext fun _ ↦ ResLeftMod.ext (by
    change rightResAlgHom K Λ₁ Λ₂ 0 • _ = 0; rw [map_zero, zero_smul]))

private instance instModuleKTensorHom (K Λ₁ Λ₂ W : Type u) [Field K]
    [Ring Λ₁] [Algebra K Λ₁] [Ring Λ₂] [Algebra K Λ₂]
    [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W]
    (S₀ : Submodule Λ₁ᵐᵒᵖ (ResLeftMod K Λ₁ Λ₂ W)) :
    Module K (TensorHom K Λ₁ Λ₂ W S₀) where
  smul c φ := ⟨{
    toFun := fun s ↦ c • φ.toLinearMap s
    map_add' := fun s₁ s₂ ↦ by simp [smul_add]
    map_smul' := fun a s ↦ ResLeftMod.ext (by
      rw [RingHom.id_apply, φ.toLinearMap.map_smul]
      change algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ c •
          (leftResAlgHom K Λ₁ Λ₂ a • (φ.toLinearMap s).toW) =
        leftResAlgHom K Λ₁ Λ₂ a •
          (algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ c • (φ.toLinearMap s).toW)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]) }⟩
  one_smul φ := TensorHom.ext (LinearMap.ext fun s ↦ one_smul K _)
  mul_smul c₁ c₂ φ := TensorHom.ext (LinearMap.ext fun s ↦ mul_smul c₁ c₂ _)
  smul_zero c := TensorHom.ext (LinearMap.ext fun s ↦ smul_zero c)
  smul_add c φ₁ φ₂ := TensorHom.ext (LinearMap.ext fun s ↦ smul_add c _ _)
  add_smul c₁ c₂ φ := TensorHom.ext (LinearMap.ext fun s ↦ add_smul c₁ c₂ _)
  zero_smul φ := TensorHom.ext (LinearMap.ext fun s ↦ zero_smul K _)

private instance instIsScalarTowerTensorHom (K Λ₁ Λ₂ W : Type u) [Field K]
    [Ring Λ₁] [Algebra K Λ₁] [Ring Λ₂] [Algebra K Λ₂]
    [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W]
    (S₀ : Submodule Λ₁ᵐᵒᵖ (ResLeftMod K Λ₁ Λ₂ W)) :
    IsScalarTower K Λ₂ᵐᵒᵖ (TensorHom K Λ₁ Λ₂ W S₀) :=
  ⟨fun c b φ ↦ TensorHom.ext (LinearMap.ext fun s ↦ ResLeftMod.ext (by
    change rightResAlgHom K Λ₁ Λ₂ (c • b) • (φ.toLinearMap s).toW =
      algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ c • (rightResAlgHom K Λ₁ Λ₂ b • (φ.toLinearMap s).toW)
    rw [map_smul, Algebra.smul_def, mul_smul]))⟩

private lemma finiteDimensional_tensorHom (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (W : Type u) [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W]
    [FiniteDimensional K (ResLeftMod K Λ₁ Λ₂ W)]
    (S₀ : Submodule Λ₁ᵐᵒᵖ (ResLeftMod K Λ₁ Λ₂ W)) :
    FiniteDimensional K (TensorHom K Λ₁ Λ₂ W S₀) := by
  have _ : FiniteDimensional K S₀ :=
    Module.Finite.of_injective (S₀.subtype.restrictScalars K) Subtype.val_injective
  let forget : TensorHom K Λ₁ Λ₂ W S₀ →ₗ[K] (S₀ →ₗ[K] ResLeftMod K Λ₁ Λ₂ W) :=
    { toFun := fun φ ↦ φ.toLinearMap.restrictScalars K
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun c φ ↦ LinearMap.ext fun _ ↦ rfl }
  have hinj : Function.Injective forget := fun φ₁ φ₂ h ↦
    TensorHom.ext (LinearMap.ext fun s ↦ LinearMap.congr_fun h s)
  exact Module.Finite.of_injective forget hinj

/-- Over an algebraically closed field `K`, every simple right `(Λ₁ ⊗[K] Λ₂)`-module `W` over
arbitrary finite-dimensional `K`-algebras `Λ₁, Λ₂` decomposes as `S ⊗[K] T` for simple right
modules `S` over `Λ₁` and `T` over `Λ₂`. -/
theorem exists_tensor_equiv_of_isSimpleModule_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂]
    (W : Type u) [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W]
    [hW : IsSimpleModule (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W] :
    ∃ (S : Type u) (_ : AddCommGroup S) (_ : Module Λ₁ᵐᵒᵖ S) (_ : Module K S)
      (_ : IsScalarTower K Λ₁ᵐᵒᵖ S) (_ : IsSimpleModule Λ₁ᵐᵒᵖ S)
      (T : Type u) (_ : AddCommGroup T) (_ : Module Λ₂ᵐᵒᵖ T) (_ : Module K T)
      (_ : IsScalarTower K Λ₂ᵐᵒᵖ T) (_ : IsSimpleModule Λ₂ᵐᵒᵖ T),
      Nonempty (let _ := moduleTensorRight K Λ₁ Λ₂ S T;
        W ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (S ⊗[K] T)) := by
  have _ : FiniteDimensional K (ResLeftMod K Λ₁ Λ₂ W) :=
    finiteDimensional_resLeftMod K Λ₁ Λ₂ W
  have _ : Nontrivial (ResLeftMod K Λ₁ Λ₂ W) := by
    have _ : Nontrivial W := hW.nontrivial
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    exact ⟨⟨0⟩, ⟨w₀⟩, fun h ↦ hw₀ (congr_arg ResLeftMod.toW h).symm⟩
  obtain ⟨S₀, hS_simp⟩ :=
    exists_simple_submodule_of_finiteDimensional K Λ₁ᵐᵒᵖ (ResLeftMod K Λ₁ Λ₂ W)
  have _ : FiniteDimensional K S₀ :=
    Module.Finite.of_injective (S₀.subtype.restrictScalars K) Subtype.val_injective
  have _ : FiniteDimensional K (TensorHom K Λ₁ Λ₂ W S₀) :=
    finiteDimensional_tensorHom K Λ₁ Λ₂ W S₀
  have _ : Nontrivial (TensorHom K Λ₁ Λ₂ W S₀) := by
    have _ : Nontrivial S₀ := hS_simp.nontrivial
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S₀)
    refine ⟨⟨0⟩, ⟨S₀.subtype⟩, fun h ↦ hs₀ (Subtype.ext ?_)⟩
    exact (LinearMap.congr_fun (congr_arg TensorHom.toLinearMap h) s₀).symm
  obtain ⟨T₀, hT_simp⟩ :=
    exists_simple_submodule_of_finiteDimensional K Λ₂ᵐᵒᵖ (TensorHom K Λ₁ Λ₂ W S₀)
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (S₀ ⊗[K] T₀) := moduleTensorRight K Λ₁ Λ₂ S₀ T₀
  let eval₀ : S₀ →ₗ[K] T₀ →ₗ[K] ResLeftMod K Λ₁ Λ₂ W :=
    { toFun := fun s ↦
        { toFun := fun φ ↦ φ.1.toLinearMap s
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_add' := fun s₁ s₂ ↦ by ext φ; exact map_add φ.1.toLinearMap s₁ s₂
      map_smul' := fun c s ↦ by
        ext φ
        rw [LinearMap.smul_apply]
        change φ.1.toLinearMap (c • s) = c • φ.1.toLinearMap s
        rw [← algebraMap_smul Λ₁ᵐᵒᵖ c s, φ.1.toLinearMap.map_smul, algebraMap_smul] }
  let ΦK : (S₀ ⊗[K] T₀) →ₗ[K] ResLeftMod K Λ₁ Λ₂ W := TensorProduct.lift eval₀
  let Φ : (S₀ ⊗[K] T₀) →ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] W :=
    { toFun := fun x ↦ (ΦK x).toW
      map_add' := fun x y ↦ by rw [map_add]; rfl
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        obtain ⟨t, rfl⟩ := MulOpposite.op_surjective r
        induction t using TensorProduct.inductionOn with
        | tmul a b =>
          induction x using TensorProduct.inductionOn with
          | tmul s φ =>
            rw [moduleTensorRight_smul_tmul K Λ₁ Λ₂ a b s φ]
            change ((op b • φ).1.toLinearMap (op a • s)).toW =
              op (a ⊗ₜ[K] b) • ((φ.1.toLinearMap s).toW)
            change rightResAlgHom K Λ₁ Λ₂ (op b) • ((φ.1.toLinearMap (op a • s)).toW) = _
            rw [φ.1.toLinearMap.map_smul]
            change rightResAlgHom K Λ₁ Λ₂ (op b) •
                (leftResAlgHom K Λ₁ Λ₂ (op a) • (φ.1.toLinearMap s).toW) = _
            rw [← mul_smul]
            congr 1
            apply unop_injective
            change unop (leftResAlgHom K Λ₁ Λ₂ (op a)) *
              unop (rightResAlgHom K Λ₁ Λ₂ (op b)) = a ⊗ₜ[K] b
            dsimp [leftResAlgHom, rightResAlgHom]
            rw [mul_one, one_mul]
          | add x₁ x₂ ih₁ ih₂ =>
            rw [smul_add, map_add, map_add]
            change (ΦK (op (a ⊗ₜ[K] b) • x₁)).toW + (ΦK (op (a ⊗ₜ[K] b) • x₂)).toW =
              op (a ⊗ₜ[K] b) • ((ΦK x₁).toW + (ΦK x₂).toW)
            rw [ih₁, ih₂, smul_add]
        | add t₁ t₂ ih₁ ih₂ =>
          rw [MulOpposite.op_add, add_smul, map_add]
          change (ΦK (op t₁ • x)).toW + (ΦK (op t₂ • x)).toW = (op t₁ + op t₂) • (ΦK x).toW
          rw [ih₁, ih₂, add_smul] }
  have hΦ_tmul : ∀ (s : S₀) (φ : T₀), Φ (s ⊗ₜ[K] φ) = (φ.1.toLinearMap s).toW := fun _ _ ↦ rfl
  have hΦ_surj : Function.Surjective Φ := by
    have _ : Nontrivial S₀ := hS_simp.nontrivial
    have _ : Nontrivial T₀ := hT_simp.nontrivial
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S₀)
    obtain ⟨φ₀, hφ₀⟩ := exists_ne (0 : T₀)
    have hφ₀_ne : φ₀.1.toLinearMap ≠ 0 := fun hzero ↦
      hφ₀ (Subtype.ext (TensorHom.ext hzero))
    have hker_bot : LinearMap.ker φ₀.1.toLinearMap = ⊥ :=
      (hS_simp.eq_bot_or_eq_top _).resolve_right fun htop ↦
        hφ₀_ne (LinearMap.ker_eq_top.mp htop)
    have hne0 : Φ (s₀ ⊗ₜ[K] φ₀) ≠ 0 := by
      rw [hΦ_tmul]
      intro hw0
      have hs0_ker : s₀ ∈ LinearMap.ker φ₀.1.toLinearMap := ResLeftMod.ext hw0
      rw [hker_bot, Submodule.mem_bot] at hs0_ker
      exact hs₀ hs0_ker
    have hrange : LinearMap.range Φ = ⊤ :=
      (hW.eq_bot_or_eq_top _).resolve_left fun hbot ↦ by
        have hmem : Φ (s₀ ⊗ₜ[K] φ₀) ∈ (⊥ : Submodule (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W) :=
          hbot ▸ ⟨s₀ ⊗ₜ[K] φ₀, rfl⟩
        exact hne0 ((Submodule.mem_bot _).mp hmem)
    exact LinearMap.range_eq_top.mp hrange
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    let d : ℕ := Module.finrank K S₀
    let b : Module.Basis (Fin d) K S₀ := Module.finBasis K S₀
    let coordT : Fin d → (S₀ ⊗[K] T₀) →ₗ[K] T₀ := fun i ↦
      TensorProduct.lift
        { toFun := fun s ↦
            { toFun := fun φ ↦ b.repr s i • φ
              map_add' := fun _ _ ↦ smul_add _ _ _
              map_smul' := fun c φ ↦ smul_comm _ _ _ }
          map_add' := fun s₁ s₂ ↦ by ext φ; simp [add_smul]
          map_smul' := fun c s ↦ by ext φ; simp [mul_smul] }
    have hx_expand : ∀ z : S₀ ⊗[K] T₀, z = ∑ i : Fin d, b i ⊗ₜ[K] coordT i z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ ih₁ ih₂ =>
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
        exact congr_arg₂ (· + ·) ih₁ ih₂
      | tmul s φ =>
        have hs : ∑ i : Fin d, b.repr s i • b i = s := b.sum_repr s
        calc s ⊗ₜ[K] φ = (∑ i : Fin d, b.repr s i • b i) ⊗ₜ[K] φ := by rw [hs]
          _ = ∑ i : Fin d, (b.repr s i • b i) ⊗ₜ[K] φ := TensorProduct.sum_tmul _ _ _
          _ = ∑ i : Fin d, b i ⊗ₜ[K] (b.repr s i • φ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [TensorProduct.smul_tmul]
          _ = ∑ i : Fin d, b i ⊗ₜ[K] coordT i (s ⊗ₜ[K] φ) := rfl
    have hb_ind : LinearIndependent (Module.End Λ₁ᵐᵒᵖ S₀) b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hgK : ∑ j : Fin d, TauCeti.endAlgEquivSelfOfIsSimpleModule (k := K) (g j) • b j = 0 := by
        simpa only [TauCeti.endAlgEquivSelfOfIsSimpleModule_smul, Module.End.smul_def] using hg
      have hcoeff := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hgK i
      exact (TauCeti.endAlgEquivSelfOfIsSimpleModule (k := K) (A := Λ₁ᵐᵒᵖ) (S := S₀)).injective
        (hcoeff.trans (map_zero _).symm)
    have hcoeff_zero : ∀ j : Fin d, coordT j x = 0 := by
      intro j
      obtain ⟨a, ha⟩ := hb_ind.exists_smul_eq (fun i ↦ if i = j then b j else 0)
      have hact0 : Φ ((op (unop a ⊗ₜ[K] (1 : Λ₂)) : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) • x) = 0 := by
        rw [Φ.map_smul, hx, smul_zero]
      have hact_lhs :
          (op (unop a ⊗ₜ[K] (1 : Λ₂)) : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) • x = b j ⊗ₜ[K] coordT j x := by
        conv_lhs => rw [hx_expand x]
        rw [Finset.smul_sum]
        have hterm : ∀ i : Fin d,
            (op (unop a ⊗ₜ[K] (1 : Λ₂)) : (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ) • (b i ⊗ₜ[K] coordT i x) =
              if i = j then b j ⊗ₜ[K] coordT j x else 0 := fun i ↦ by
          rw [moduleTensorRight_smul_tmul K Λ₁ Λ₂ (unop a) 1, op_unop, op_one, one_smul, ha i]
          split_ifs with hij
          · subst hij; rfl
          · exact TensorProduct.zero_tmul _ _
        simp_rw [hterm]
        simp
      rw [hact_lhs, hΦ_tmul] at hact0
      have hbj_ker : b j ∈ LinearMap.ker (coordT j x).1.toLinearMap := ResLeftMod.ext hact0
      have hker_top : LinearMap.ker (coordT j x).1.toLinearMap = ⊤ :=
        (hS_simp.eq_bot_or_eq_top _).resolve_left fun hbot ↦ by
          have hmem : b j ∈ (⊥ : Submodule Λ₁ᵐᵒᵖ S₀) := hbot ▸ hbj_ker
          exact b.ne_zero j ((Submodule.mem_bot _).mp hmem)
      exact Subtype.ext (TensorHom.ext (LinearMap.ker_eq_top.mp hker_top))
    rw [Submodule.mem_bot, hx_expand x]
    simp [hcoeff_zero]
  exact ⟨S₀, inferInstance, inferInstance, inferInstance, inferInstance, hS_simp,
    T₀, inferInstance, inferInstance, inferInstance, inferInstance, hT_simp,
    ⟨(LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm⟩⟩

/-- Over an algebraically closed field `K`, every simple right module `S` over a basic
finite-dimensional `K`-algebra `Λ` (`TauCeti.IsBasic Λ`) has `K`-dimension `1`. -/
theorem finrank_eq_one_of_isBasic_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K]
    (Λ : Type*) [Ring Λ] [Algebra K Λ] [Module.Finite K Λ] (hΛ : TauCeti.IsBasic Λ)
    (S : Type*) [AddCommGroup S] [Module Λᵐᵒᵖ S] [Module K S] [IsScalarTower K Λᵐᵒᵖ S]
    [hS : IsSimpleModule Λᵐᵒᵖ S] :
    Module.finrank K S = 1 := by
  classical
  have _ : Module.Finite Λᵐᵒᵖ S := moduleFinite_of_isSimpleModule Λᵐᵒᵖ S
  have _ : Module.Finite K Λᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have _ : Module.Finite K S := Module.Finite.trans Λᵐᵒᵖ S
  obtain ⟨hss, hred⟩ := (TauCeti.isBasic_def Λ).mp hΛ
  have _ : FiniteDimensional K (Λ ⧸ Ring.jacobson Λ) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K (Ring.jacobson Λ)).toLinearMap
      Ideal.Quotient.mk_surjective
  obtain ⟨n, d, _, ⟨σ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (Λ ⧸ Ring.jacobson Λ)
  have hsub : ∀ i, Subsingleton (Fin (d i)) := by
    simpa only [TauCeti.isReduced_pi_iff, Matrix.isReduced_iff_subsingleton] using
      isReduced_of_injective σ.symm σ.symm.injective
  have hcomm_jac : ∀ x y : Λ, x * y - y * x ∈ Ring.jacobson Λ := by
    intro x y
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply σ.injective
    ext i p q
    have hpq : p = q := Subsingleton.elim p q
    subst hpq
    have hmul : ∀ M N : Matrix (Fin (d i)) (Fin (d i)) K, (M * N) p p = M p p * N p p :=
      fun M N ↦ by
        rw [Matrix.mul_apply, Fintype.sum_eq_single p fun k hk ↦
          absurd (Subsingleton.elim k p) hk]
    simp [hmul, mul_comm]
  have hsmul_comm : ∀ (a b : Λᵐᵒᵖ) (s : S), a • (b • s) = b • (a • s) := by
    intro a b s
    have hmem : a * b - b * a ∈ Ring.jacobson Λᵐᵒᵖ := by
      rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff]
      simpa using hcomm_jac b.unop a.unop
    have hann := (Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator Λᵐᵒᵖ S hmem)) s
    rw [sub_smul, mul_smul, mul_smul, sub_eq_zero] at hann
    exact hann
  have _ : Nontrivial S := hS.nontrivial
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  have hspan : Submodule.span K ({s₀} : Set S) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective Λᵐᵒᵖ hs₀ y
    let f : Module.End Λᵐᵒᵖ S :=
      { toFun := fun s ↦ a • s
        map_add' := fun _ _ ↦ smul_add a _ _
        map_smul' := fun r s ↦ by
          rw [RingHom.id_apply]
          exact (hsmul_comm r a s).symm }
    have hfa : a • s₀ = TauCeti.endAlgEquivSelfOfIsSimpleModule (k := K) f • s₀ :=
      (TauCeti.endAlgEquivSelfOfIsSimpleModule_smul f s₀).symm
    rw [← ha]
    change a • s₀ ∈ Submodule.span K ({s₀} : Set S)
    rw [hfa]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton s₀))
  rw [← _root_.finrank_top K S, ← hspan, finrank_span_singleton hs₀]

/-- Matching `Submission_v3.tex:496`: over an algebraically closed field `K`, if `Λ₁, Λ₂` are
basic finite-dimensional `K`-algebras, then any simple right modules `S` over `Λ₁` and `T` over
`Λ₂` are `1`-dimensional over `K`, and `S ⊗[K] T` is `1`-dimensional over `K` and hence a simple
right `(Λ₁ ⊗[K] Λ₂)`-module. -/
theorem isSimpleModule_tensorRight_of_isBasic_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁] (hΛ₁ : TauCeti.IsBasic Λ₁)
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂] (hΛ₂ : TauCeti.IsBasic Λ₂)
    (S : Type*) [AddCommGroup S] [Module Λ₁ᵐᵒᵖ S] [Module K S] [IsScalarTower K Λ₁ᵐᵒᵖ S]
    [hS : IsSimpleModule Λ₁ᵐᵒᵖ S]
    (T : Type*) [AddCommGroup T] [Module Λ₂ᵐᵒᵖ T] [Module K T] [IsScalarTower K Λ₂ᵐᵒᵖ T]
    [hT : IsSimpleModule Λ₂ᵐᵒᵖ T] :
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (S ⊗[K] T) := moduleTensorRight K Λ₁ Λ₂ S T
    Module.finrank K S = 1 ∧ Module.finrank K T = 1 ∧
      Module.finrank K (S ⊗[K] T) = 1 ∧ IsSimpleModule (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (S ⊗[K] T) := by
  let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (S ⊗[K] T) := moduleTensorRight K Λ₁ Λ₂ S T
  have hS1 : Module.finrank K S = 1 := finrank_eq_one_of_isBasic_of_isAlgClosed K Λ₁ hΛ₁ S
  have hT1 : Module.finrank K T = 1 := finrank_eq_one_of_isBasic_of_isAlgClosed K Λ₂ hΛ₂ T
  have hST1 : Module.finrank K (S ⊗[K] T) = 1 := by
    rw [Module.finrank_tensorProduct, hS1, hT1, mul_one]
  have _ : Module.Finite Λ₁ᵐᵒᵖ S := moduleFinite_of_isSimpleModule Λ₁ᵐᵒᵖ S
  have _ : Module.Finite K Λ₁ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have _ : Module.Finite K S := Module.Finite.trans Λ₁ᵐᵒᵖ S
  have _ : Module.Finite Λ₂ᵐᵒᵖ T := moduleFinite_of_isSimpleModule Λ₂ᵐᵒᵖ T
  have _ : Module.Finite K Λ₂ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have _ : Module.Finite K T := Module.Finite.trans Λ₂ᵐᵒᵖ T
  have _ : FiniteDimensional K (S ⊗[K] T) := inferInstance
  have _ : IsScalarTower K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (S ⊗[K] T) :=
    IsScalarTower.of_algebraMap_smul fun c z ↦ by
      change tensorRightAlgHom K Λ₁ Λ₂ S T (algebraMap K (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ c) z = c • z
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
  have hnt : Nontrivial (S ⊗[K] T) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    rw [Module.finrank_zero_of_subsingleton] at hST1
    exact zero_ne_one hST1
  have hST_simp : IsSimpleModule (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (S ⊗[K] T) :=
    { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
      eq_bot_or_eq_top := fun N ↦ by
        let NK : Submodule K (S ⊗[K] T) := N.restrictScalars K
        have hle : Module.finrank K NK ≤ 1 := hST1 ▸ Submodule.finrank_le NK
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · left
          have hbot : NK = ⊥ := (Submodule.finrank_eq_zero).mp h0
          exact Submodule.ext fun x ↦ SetLike.ext_iff.mp hbot x
        · right
          have htop : NK = ⊤ := Submodule.eq_top_of_finrank_eq (h1.trans hST1.symm)
          exact Submodule.ext fun x ↦ SetLike.ext_iff.mp htop x }
  exact ⟨hS1, hT1, hST1, hST_simp⟩

end TensorSimpleSplitting

/-! ### 3. Corollaries for Tensor Products of Algebras -/

section Section4Corollaries

private lemma kdellMod_syzygy_eq_zero_of_le (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    [IsNoetherianRing Aᵐᵒᵖ] {k m : ℕ}
    (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]
    (h : kdellMod A k M ≤ (m : ℕ∞)) :
    kdellMod A k (syzygy Aᵐᵒᵖ m M) = 0 := by
  have hw : ∃ (d : ℕ) (_ : d ≤ m) (N : Type u) (_ : AddCommGroup N) (_ : Module Aᵐᵒᵖ N)
      (_ : Module.Finite Aᵐᵒᵖ N),
      IsStableDirectSummand Aᵐᵒᵖ (syzygy Aᵐᵒᵖ d M) (syzygy Aᵐᵒᵖ (d + k) N) := by
    by_contra hno
    push Not at hno
    have hgt : ((m + 1 : ℕ) : ℕ∞) ≤ kdellMod A k M := by
      refine le_sInf ?_
      rintro x ⟨d, rfl, N, _, _, _, hsum⟩
      by_cases hdm : d ≤ m
      · exact absurd hsum (hno d hdm N inferInstance inferInstance inferInstance)
      · exact ENat.natCast_le_natCast.mpr (by omega)
    have hlt := lt_of_le_of_lt hgt
      (lt_of_le_of_lt h (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self m)))
    exact lt_irrefl _ hlt
  obtain ⟨d, hdm, N, _, _, hN_fin, hsum⟩ := hw
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hdm
  have _ : Module.Finite Aᵐᵒᵖ (syzygy Aᵐᵒᵖ d M) := moduleFinite_syzygy Aᵐᵒᵖ d M
  have _ : Module.Finite Aᵐᵒᵖ (syzygy Aᵐᵒᵖ (d + k) N) := moduleFinite_syzygy Aᵐᵒᵖ (d + k) N
  have hsum_r := syzygy_isStableDirectSummand_of_isStableDirectSummand Aᵐᵒᵖ r hsum
  obtain ⟨eL⟩ := syzygy_add_nonempty_linearEquiv Aᵐᵒᵖ r d M
  obtain ⟨eR1⟩ := syzygy_add_nonempty_linearEquiv Aᵐᵒᵖ r (d + k) N
  obtain ⟨eR2⟩ := syzygy_add_nonempty_linearEquiv Aᵐᵒᵖ (0 + k) m N
  have heqL : r + d = m := by omega
  have heqR1 : r + (d + k) = m + k := by omega
  have heqR2 : (0 + k) + m = m + k := by omega
  have _ : Module.Finite Aᵐᵒᵖ (syzygy Aᵐᵒᵖ m N) := moduleFinite_syzygy Aᵐᵒᵖ m N
  have htot : IsStableDirectSummand Aᵐᵒᵖ
      (syzygy Aᵐᵒᵖ 0 (syzygy Aᵐᵒᵖ m M)) (syzygy Aᵐᵒᵖ (0 + k) (syzygy Aᵐᵒᵖ m N)) :=
    IsStableDirectSummand.of_linearEquiv_left (syzygyZeroEquiv Aᵐᵒᵖ _)
      (IsStableDirectSummand.of_linearEquiv_left (syzygyEquivOfEq Aᵐᵒᵖ heqL.symm M)
        (IsStableDirectSummand.of_linearEquiv_left eL
          (hsum_r.of_linearEquiv_right
            (eR1.symm.trans ((syzygyEquivOfEq Aᵐᵒᵖ (heqR1.trans heqR2.symm) N).trans eR2)))))
  rw [← nonpos_iff_eq_zero]
  exact kdellMod_le_of_exists A (syzygy Aᵐᵒᵖ m N) htot

private lemma ddellMod_le_of_linearEquivTen {S : Type u} [Ring S] [IsSemiprimaryRing Sᵐᵒᵖ]
    {X Y : Type u} [AddCommGroup X] [Module Sᵐᵒᵖ X] [AddCommGroup Y] [Module Sᵐᵒᵖ Y]
    (e : X ≃ₗ[Sᵐᵒᵖ] Y) :
    ddellMod S X ≤ ddellMod S Y := by
  refine le_sInf ?_
  rintro x ⟨m, n, rfl, hnm, M₀, _, _, e₀, ch, hch⟩
  exact sInf_le ⟨m, n, rfl, hnm, M₀, inferInstance, inferInstance, e₀.trans e.symm, ch, hch⟩

/-- General-field tensor-product derived delooping level identity taking the simple-module
tensor splitting hypothesis `hsimple` explicitly: if `Findim Λ₁ᵒᵖ = k-dell Λ₁ = m` for all
`k ≥ n + 1`, `gldim Λ₂ = n`, and every simple right `(Λ₁ ⊗[K] Λ₂)`-module decomposes as
`S ⊗[K] T`, then `ddell Λ₁ + ddell Λ₂ = ddell (Λ₁ ⊗[K] Λ₂) = Findim (Λ₁ ⊗[K] Λ₂)ᵒᵖ`. -/
theorem ddellAlg_tensor_eq_FindimLeft_of_ge_of_splitting (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂]
    (m n : ℕ)
    (hFindim1 : FindimLeft.{u, u} Λ₁ = (m : WithBot ℕ∞))
    (hgldim2 : gldimRight.{u, u} Λ₂ = (n : WithBot ℕ∞))
    (hkdell1 : ∀ k : ℕ, n + 1 ≤ k →
      have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ :=
        (TauCeti.isSemiprimaryRing_mulOpposite_iff Λ₁).mpr (isSemiprimaryRing_of_finite_field K Λ₁)
      kdellAlg Λ₁ k = (m : WithBot ℕ∞))
    (hsimple : ∀ (W : Type u) [AddCommGroup W] [Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W]
      [IsSimpleModule (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W],
      ∃ (S : Type u) (_ : AddCommGroup S) (_ : Module Λ₁ᵐᵒᵖ S) (_ : Module K S)
        (_ : IsScalarTower K Λ₁ᵐᵒᵖ S) (_ : IsSimpleModule Λ₁ᵐᵒᵖ S)
        (T : Type u) (_ : AddCommGroup T) (_ : Module Λ₂ᵐᵒᵖ T) (_ : Module K T)
        (_ : IsScalarTower K Λ₂ᵐᵒᵖ T) (_ : IsSimpleModule Λ₂ᵐᵒᵖ T),
        Nonempty (let _ := moduleTensorRight K Λ₁ Λ₂ S T;
          W ≃ₗ[(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ] (S ⊗[K] T))) :
    have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff Λ₁).mpr (isSemiprimaryRing_of_finite_field K Λ₁)
    have _ : IsSemiprimaryRing Λ₂ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff Λ₂).mpr (isSemiprimaryRing_of_finite_field K Λ₂)
    have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff (Λ₁ ⊗[K] Λ₂)).mpr
        (isSemiprimaryRing_of_finite_field K (Λ₁ ⊗[K] Λ₂))
    ddellAlg Λ₁ + ddellAlg Λ₂ = ddellAlg (Λ₁ ⊗[K] Λ₂) ∧
      ddellAlg (Λ₁ ⊗[K] Λ₂) = FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) := by
  have _ : IsSemiprimaryRing Λ₁ := isSemiprimaryRing_of_finite_field K Λ₁
  have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂) := isSemiprimaryRing_of_finite_field K (Λ₁ ⊗[K] Λ₂)
  have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₁
  have _ : IsSemiprimaryRing Λ₂ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₂
  have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    isSemiprimaryRing_op_of_finite_field K (Λ₁ ⊗[K] Λ₂)
  have _ : IsNoetherianRing Λ₁ᵐᵒᵖ := isNoetherianRing_op_of_finite_field K Λ₁
  have _ : IsArtinianRing Λ₁ᵐᵒᵖ := isArtinianRing_op_of_finite_fieldDel K Λ₁
  have _ : IsArtinianRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    isArtinianRing_op_of_finite_fieldDel K (Λ₁ ⊗[K] Λ₂)
  intro _ _ _
  have hddell1 : ddellAlg Λ₁ = (m : WithBot ℕ∞) := by
    refine le_antisymm ?_ ?_
    · calc ddellAlg Λ₁ ≤ dellAlg Λ₁ := ddellAlg_le_dellAlg Λ₁
        _ ≤ kdellAlg Λ₁ (n + 1) := dellAlg_le_kdellAlg Λ₁ (by omega : 1 ≤ n + 1)
        _ = (m : WithBot ℕ∞) := hkdell1 (n + 1) (le_refl (n + 1))
    · rw [← hFindim1]
      exact FindimLeft_le_ddellAlg Λ₁
  have hgldim2_lt : gldimRight.{u, u} Λ₂ < ⊤ := by
    rw [hgldim2]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n)
  have hall2 := all_invariants_eq_of_gldimRight_lt_top (R := K) Λ₂ hgldim2_lt (by omega : 1 ≤ 1)
  have hddell2 : ddellAlg Λ₂ = (n : WithBot ℕ∞) :=
    (hall2.2.2.2.1.trans hall2.2.2.2.2).symm.trans hgldim2
  have hgR2_op : gldimRight.{u, u} Λ₂ᵐᵒᵖ = (n : WithBot ℕ∞) := by
    rw [gldimRight_def]
    exact (TauCeti.globalDimension_mulOpposite_of_moduleFinite K Λ₂ᵐᵒᵖ).trans hgldim2
  have hFindim2 : FindimLeft.{u, u} Λ₂ = (n : WithBot ℕ∞) := by
    rw [FindimLeft_def, FindimRight_eq_gldimRight_of_ne_top Λ₂ᵐᵒᵖ]
    · exact hgR2_op
    · rw [hgR2_op]
      intro h
      cases h
  have hddellTen_le : ddellAlg (Λ₁ ⊗[K] Λ₂) ≤ ((m + n : ℕ) : WithBot ℕ∞) := by
    refine iSup₂_le fun W _ ↦ iSup₂_le fun _ _ ↦ ?_
    obtain ⟨S, _, _, _, _, hS_simp, T, _, _, _, _, hT_simp, ⟨eW⟩⟩ := hsimple W
    have _ : Module.Finite Λ₁ᵐᵒᵖ S := moduleFinite_of_isSimpleModule Λ₁ᵐᵒᵖ S
    have _ : Module.Finite Λ₂ᵐᵒᵖ T := moduleFinite_of_isSimpleModule Λ₂ᵐᵒᵖ T
    let _ : Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (S ⊗[K] T) := moduleTensorRight K Λ₁ Λ₂ S T
    have hkdellS : kdellMod Λ₁ (m + n + 1) S ≤ (m : ℕ∞) := by
      have h1 : (kdellMod Λ₁ (m + n + 1) S : WithBot ℕ∞) ≤ kdellAlg Λ₁ (m + n + 1) :=
        le_iSup₂ (f := fun (X : Type u) (_ : AddCommGroup X) ↦
          ⨆ (_ : Module Λ₁ᵐᵒᵖ X) (_ : IsSimpleModule Λ₁ᵐᵒᵖ X),
            (kdellMod Λ₁ (m + n + 1) X : WithBot ℕ∞)) S inferInstance |>.trans'
          (le_iSup₂ (f := fun (_ : Module Λ₁ᵐᵒᵖ S) (_ : IsSimpleModule Λ₁ᵐᵒᵖ S) ↦
            (kdellMod Λ₁ (m + n + 1) S : WithBot ℕ∞)) inferInstance hS_simp)
      rw [hkdell1 (m + n + 1) (by omega)] at h1
      exact WithBot.coe_le_coe.mp h1
    have hsyzS : kdellMod Λ₁ (m + n + 1) (syzygy Λ₁ᵐᵒᵖ m S) = 0 :=
      kdellMod_syzygy_eq_zero_of_le Λ₁ S hkdellS
    have hpdT : CategoryTheory.projectiveDimension (ModuleCat.of Λ₂ᵐᵒᵖ T) ≤ (n : WithBot ℕ∞) := by
      rw [← hgldim2]
      exact ModuleCat.projectiveDimension_le_globalDimension (ModuleCat.of Λ₂ᵐᵒᵖ T)
    have hST := ddellMod_simple_tensor_le K Λ₁ Λ₂ S T m n hsyzS hpdT
    have hW_le : ddellMod (Λ₁ ⊗[K] Λ₂) W ≤ ddellMod (Λ₁ ⊗[K] Λ₂) (S ⊗[K] T) :=
      ddellMod_le_of_linearEquivTen eW
    exact WithBot.coe_le_coe.mpr (hW_le.trans hST)
  have hsum_eq : ddellAlg Λ₁ + ddellAlg Λ₂ = ((m + n : ℕ) : WithBot ℕ∞) := by
    rw [hddell1, hddell2]
    rfl
  have hFindim_ge : ((m + n : ℕ) : WithBot ℕ∞) ≤ FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) := by
    calc ((m + n : ℕ) : WithBot ℕ∞) = (m : WithBot ℕ∞) + (n : WithBot ℕ∞) := rfl
      _ = FindimLeft.{u, u} Λ₁ + FindimLeft.{u, u} Λ₂ := by rw [hFindim1, hFindim2]
      _ ≤ FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) := FindimLeft_tensor_ge_add K Λ₁ Λ₂
  have hFindim_le : FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) ≤ ddellAlg (Λ₁ ⊗[K] Λ₂) :=
    FindimLeft_le_ddellAlg (Λ₁ ⊗[K] Λ₂)
  have hddellTen_eq : ddellAlg (Λ₁ ⊗[K] Λ₂) = ((m + n : ℕ) : WithBot ℕ∞) :=
    le_antisymm hddellTen_le (hFindim_ge.trans hFindim_le)
  have hFindimTen_eq : FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) = ((m + n : ℕ) : WithBot ℕ∞) :=
    le_antisymm (hFindim_le.trans hddellTen_le) hFindim_ge
  exact ⟨hsum_eq.trans hddellTen_eq.symm, hddellTen_eq.trans hFindimTen_eq.symm⟩

/-- Over an algebraically closed field `K`, if `gldim Λ₂ = n < ∞` and
`Findim Λ₁ᵒᵖ = k-dell Λ₁ = m` for all `k ≥ n + 1`, then
`ddell Λ₁ + ddell Λ₂ = ddell (Λ₁ ⊗[K] Λ₂) = Findim (Λ₁ ⊗[K] Λ₂)ᵒᵖ`. -/
theorem ddellAlg_tensor_eq_FindimLeft_of_ge (K : Type u) [Field K] [IsAlgClosed K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂]
    (m n : ℕ)
    (hFindim1 : FindimLeft.{u, u} Λ₁ = (m : WithBot ℕ∞))
    (hgldim2 : gldimRight.{u, u} Λ₂ = (n : WithBot ℕ∞))
    (hkdell1 : ∀ k : ℕ, n + 1 ≤ k →
      have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₁
      kdellAlg Λ₁ k = (m : WithBot ℕ∞)) :
    have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₁
    have _ : IsSemiprimaryRing Λ₂ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₂
    have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      isSemiprimaryRing_op_of_finite_field K (Λ₁ ⊗[K] Λ₂)
    ddellAlg Λ₁ + ddellAlg Λ₂ = ddellAlg (Λ₁ ⊗[K] Λ₂) ∧
      ddellAlg (Λ₁ ⊗[K] Λ₂) = FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) :=
  ddellAlg_tensor_eq_FindimLeft_of_ge_of_splitting K Λ₁ Λ₂ m n hFindim1 hgldim2 hkdell1
    (exists_tensor_equiv_of_isSimpleModule_of_isAlgClosed K Λ₁ Λ₂)

/-- Over an algebraically closed field `K`, if `Findim Λ₁ᵒᵖ = k-dell Λ₁ = m < ∞` for all
`k ≥ 1` and `gldim Λ₂ < ∞`, then
`ddell Λ₁ + ddell Λ₂ = ddell (Λ₁ ⊗[K] Λ₂) = Findim (Λ₁ ⊗[K] Λ₂)ᵒᵖ`. -/
theorem ddellAlg_tensor_eq_FindimLeft (K : Type u) [Field K] [IsAlgClosed K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁] [Module.Finite K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂] [Module.Finite K Λ₂]
    (m : ℕ)
    (hFindim1 : FindimLeft.{u, u} Λ₁ = (m : WithBot ℕ∞))
    (hkdell1 : ∀ k : ℕ, 1 ≤ k →
      have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₁
      kdellAlg Λ₁ k = (m : WithBot ℕ∞))
    (hgldim2 : gldimRight.{u, u} Λ₂ ≠ ⊤) :
    have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₁
    have _ : IsSemiprimaryRing Λ₂ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₂
    have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      isSemiprimaryRing_op_of_finite_field K (Λ₁ ⊗[K] Λ₂)
    ddellAlg Λ₁ + ddellAlg Λ₂ = ddellAlg (Λ₁ ⊗[K] Λ₂) ∧
      ddellAlg (Λ₁ ⊗[K] Λ₂) = FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) := by
  have _ : IsSemiprimaryRing Λ₁ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₁
  have _ : IsSemiprimaryRing Λ₂ᵐᵒᵖ := isSemiprimaryRing_op_of_finite_field K Λ₂
  have _ : IsSemiprimaryRing (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
    isSemiprimaryRing_op_of_finite_field K (Λ₁ ⊗[K] Λ₂)
  intro _ _ _
  rcases subsingleton_or_nontrivial Λ₂ᵐᵒᵖ with hsub2 | hnt2
  · have hsubTen : Subsingleton (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ :=
      ⟨fun a b ↦ unop_injective (by
        have hzero : ∀ z : Λ₁ ⊗[K] Λ₂, z = 0 := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul x y =>
            have hy : y = 0 := congr_arg unop (hsub2.elim (op y) (op (0 : Λ₂)))
            simp [hy]
          | add u v ihu ihv => simp [ihu, ihv]
        rw [hzero a.unop, hzero b.unop])⟩
    have hdd2 : ddellAlg Λ₂ = ⊥ :=
      le_bot_iff.mp (iSup₂_le fun T _ ↦ iSup₂_le fun _ hT ↦
        absurd (Module.subsingleton Λ₂ᵐᵒᵖ T) (not_subsingleton_iff_nontrivial.mpr hT.nontrivial))
    have hddTen : ddellAlg (Λ₁ ⊗[K] Λ₂) = ⊥ :=
      le_bot_iff.mp (iSup₂_le fun W _ ↦ iSup₂_le fun _ hW ↦
        absurd (Module.subsingleton (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ W)
          (not_subsingleton_iff_nontrivial.mpr hW.nontrivial))
    have hFinTen : FindimLeft.{u, u} (Λ₁ ⊗[K] Λ₂) = ⊥ := by
      rw [FindimLeft_def, FindimRight_def]
      refine le_bot_iff.mp (iSup₂_le fun M _ ↦ ?_)
      have hsubM : Subsingleton M := by
        let _ : Module ((Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ)ᵐᵒᵖ M := inferInstance
        have hsubOp : Subsingleton ((Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ)ᵐᵒᵖ :=
          ⟨fun x y ↦ congr_arg op (hsubTen.elim x.unop y.unop)⟩
        exact Module.subsingleton ((Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ)ᵐᵒᵖ M
      exact ((projectiveDimension_eq_bot_iff M).mpr
        (ModuleCat.isZero_iff_subsingleton.mpr hsubM)).le
    rw [hdd2, hddTen, hFinTen, WithBot.add_bot]
    exact ⟨rfl, rfl⟩
  · have hne_bot : gldimRight.{u, u} Λ₂ ≠ ⊥ := by
      intro hbot
      rw [gldimRight_def, TauCeti.globalDimension_eq_bot_iff] at hbot
      have _ : Subsingleton Λ₂ᵐᵒᵖ := hbot
      exact false_of_nontrivial_of_subsingleton Λ₂ᵐᵒᵖ
    obtain ⟨n, hn⟩ : ∃ n : ℕ, gldimRight.{u, u} Λ₂ = (n : WithBot ℕ∞) := by
      cases h : gldimRight.{u, u} Λ₂ with
      | bot => exact absurd h hne_bot
      | coe x =>
        cases x with
        | top => exact absurd h hgldim2
        | coe n => exact ⟨n, rfl⟩
    exact ddellAlg_tensor_eq_FindimLeft_of_ge K Λ₁ Λ₂ m n hFindim1 hn
      (fun k hk ↦ hkdell1 k (by omega))

end Section4Corollaries

end Papers.arxiv_2406_00253
