module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Azodi, Benjamin Lienhard, Herschel
   A. Rabitz, "Measuring Entanglement by Exploiting its Anti-symmetric Nature", arXiv:2409.17236
   (v1), https://arxiv.org/abs/2409.17236v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates

/-!
# Fermionic Fock Space and Canonical Anti-Commutation Relations

This module formalizes the finite-mode fermionic Fock space `FockSpace I = EuclideanSpace ℂ
(Finset I)` and the creation/annihilation operators `fermionCreate` / `fermionAnnihilate` using
`TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates`, together with the canonical anti-commutation
relations (CAR) and multi-fermion Fock state orthonormality used in the beamsplitter entanglement
probe of `arXiv:2409.17236v1` (`MainV3.tex`, lines 394–425).

## Main declarations

- `FockSpace`, `fockVacuum`, `fockVacuum_ofLp`, `norm_fockVacuum`: finite-mode fermionic Fock space
  and unit-norm vacuum vector `|0⟩`.
- `fermionCreate`, `fermionAnnihilate`, `fermionCreate_anticomm`, `fermionCreate_mul_self`,
  `fermionCreate_apply_apply_self`, `fermionCreate_apply_swap`, `fermionAnnihilate_anticomm`,
  `fermionCreate_annihilate_anticomm`, `fermionAnnihilate_fockVacuum`, `inner_fermionCreate_left`:
  creation/annihilation operators, CAR `{a†_i, a†_j} = 0`, `(a†_i)^2 = 0`, `{a†_i, a_j} = δ_{ij} I`,
  and adjointness.
- `fermionCreate_single_of_mem`, `fermionCreate_single_of_notMem`, `norm_sq_fermionCreate_single`,
  `fermionCreate_fockVacuum`, `inner_fermionCreate_fockVacuum`, `fermionCreate_pair_eq_zero_of_eq`,
  `fermionCreate_pair_of_ne`, `fermionCreate_pair_of_lt`, `fermionCreate_pair_of_gt`,
  `inner_fermionCreate_pair_eq_zero`, `inner_fermionCreate_pair_eq_one`,
  `inner_fermionCreate_pair_of_lt`: single- and two-mode Fock basis states and orthonormality.

## Source correspondence

- `MainV3.tex` (`arXiv:2409.17236v1`, lines 394–425):
  - Eq. (396), line 422 (`{b†_{j₁}, b†_{j₂}} = 0`, `(b†_j)² = 0`,
    `b†_{j₁} b†_{j₂} = -b†_{j₂} b†_{j₁}`): `fermionCreate`, `fermionCreate_anticomm`,
    `fermionCreate_mul_self`, `fermionCreate_apply_swap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17236

open scoped InnerProductSpace

section FockCAR

/-- Fermionic Fock space over a mode index type `I`, modeled as `L²(Finset I; ℂ)`. -/
abbrev FockSpace (I : Type*) := EuclideanSpace ℂ (Finset I)

/-- The vacuum state `|0⟩` in `FockSpace I`, supported on `∅`. -/
noncomputable def fockVacuum (I : Type*) [DecidableEq I] : FockSpace I :=
  EuclideanSpace.single (∅ : Finset I) (1 : ℂ)

/-- Definitional unfolding of `fockVacuum`. -/
theorem fockVacuum_def (I : Type*) [DecidableEq I] :
    fockVacuum I = EuclideanSpace.single (∅ : Finset I) (1 : ℂ) := by rfl

@[simp]
theorem fockVacuum_ofLp {I : Type*} [DecidableEq I] (s : Finset I) :
    (fockVacuum I).ofLp s = if s = ∅ then 1 else 0 := by
  classical
  rw [fockVacuum_def]
  exact PiLp.single_apply 2 ℂ (∅ : Finset I) (1 : ℂ) s

/-- The Fock vacuum has unit norm. -/
theorem norm_fockVacuum (I : Type*) [DecidableEq I] [Fintype I] :
    ‖fockVacuum I‖ = 1 := by
  rw [fockVacuum_def]
  simp

/-- Fermionic creation operator `a†_i` on `FockSpace I`. -/
noncomputable def fermionCreate {I : Type*} [LinearOrder I] [Fintype I] (i : I) :
    Module.End ℂ (FockSpace I) :=
  (WithLp.linearEquiv 2 ℂ (Finset I → ℂ)).symm.conj
    ((Pi.basisFun ℂ I).exteriorCreation i)

/-- Definitional unfolding of `fermionCreate`. -/
theorem fermionCreate_def {I : Type*} [LinearOrder I] [Fintype I] (i : I) :
    fermionCreate i =
      (WithLp.linearEquiv 2 ℂ (Finset I → ℂ)).symm.conj
        ((Pi.basisFun ℂ I).exteriorCreation i) := by rfl

@[simp]
theorem fermionCreate_ofLp {I : Type*} [LinearOrder I] [Fintype I]
    (i : I) (φ : FockSpace I) (s : Finset I) :
    (fermionCreate i φ).ofLp s =
      if i ∈ s then
        TauCeti.ExteriorAlgebra.basisEraseSign i s • φ.ofLp (s.erase i)
      else 0 := by
  rw [fermionCreate_def, LinearEquiv.conj_apply]
  change ((Pi.basisFun ℂ I).exteriorCreation i φ.ofLp) s = _
  rw [Module.Basis.exteriorCreation_apply]

/-- Fermionic annihilation operator `a_i` on `FockSpace I`. -/
noncomputable def fermionAnnihilate {I : Type*} [LinearOrder I] [Fintype I] (i : I) :
    Module.End ℂ (FockSpace I) :=
  (WithLp.linearEquiv 2 ℂ (Finset I → ℂ)).symm.conj
    ((Pi.basisFun ℂ I).exteriorContraction i)

/-- Definitional unfolding of `fermionAnnihilate`. -/
theorem fermionAnnihilate_def {I : Type*} [LinearOrder I] [Fintype I] (i : I) :
    fermionAnnihilate i =
      (WithLp.linearEquiv 2 ℂ (Finset I → ℂ)).symm.conj
        ((Pi.basisFun ℂ I).exteriorContraction i) := by rfl

@[simp]
theorem fermionAnnihilate_ofLp {I : Type*} [LinearOrder I] [Fintype I]
    (i : I) (φ : FockSpace I) (s : Finset I) :
    (fermionAnnihilate i φ).ofLp s =
      if i ∈ s then 0
      else TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) • φ.ofLp (insert i s) := by
  rw [fermionAnnihilate_def, LinearEquiv.conj_apply]
  change ((Pi.basisFun ℂ I).exteriorContraction i φ.ofLp) s = _
  rw [Module.Basis.exteriorContraction_apply]

/-- Creation operators anti-commute: `{a†_i, a†_j} = 0`. -/
theorem fermionCreate_anticomm {I : Type*} [LinearOrder I] [Fintype I] (i j : I) :
    fermionCreate i * fermionCreate j + fermionCreate j * fermionCreate i = 0 := by
  rw [fermionCreate_def, fermionCreate_def]
  simp only [Module.End.mul_eq_comp, ← LinearEquiv.conj_comp, ← map_add]
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    Module.Basis.exteriorCreation_mul_exteriorCreation_add_swap, map_zero]

/-- Creation operators square to zero: `(a†_i)² = 0`. -/
theorem fermionCreate_mul_self {I : Type*} [LinearOrder I] [Fintype I] (i : I) :
    fermionCreate i * fermionCreate i = 0 := by
  have h := fermionCreate_anticomm i i
  rw [← two_smul ℂ (fermionCreate i * fermionCreate i)] at h
  exact smul_eq_zero.mp h |>.resolve_left two_ne_zero

/-- Applying the same creation operator twice annihilates any Fock vector. -/
theorem fermionCreate_apply_apply_self {I : Type*} [LinearOrder I] [Fintype I]
    (i : I) (φ : FockSpace I) :
    fermionCreate i (fermionCreate i φ) = 0 := by
  have h := congrArg (fun T : Module.End ℂ (FockSpace I) ↦ T φ) (fermionCreate_mul_self i)
  simpa [Module.End.mul_eq_comp] using h

/-- Swapping two creation operators introduces a minus sign. -/
theorem fermionCreate_apply_swap {I : Type*} [LinearOrder I] [Fintype I]
    (i j : I) (φ : FockSpace I) :
    fermionCreate i (fermionCreate j φ) = -fermionCreate j (fermionCreate i φ) := by
  have h := congrArg (fun T : Module.End ℂ (FockSpace I) ↦ T φ) (fermionCreate_anticomm i j)
  simp only [LinearMap.add_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
    LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Annihilation operators anti-commute: `{a_i, a_j} = 0`. -/
theorem fermionAnnihilate_anticomm {I : Type*} [LinearOrder I] [Fintype I] (i j : I) :
    fermionAnnihilate i * fermionAnnihilate j +
      fermionAnnihilate j * fermionAnnihilate i = 0 := by
  rw [fermionAnnihilate_def, fermionAnnihilate_def]
  simp only [Module.End.mul_eq_comp, ← LinearEquiv.conj_comp, ← map_add]
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    Module.Basis.exteriorContraction_mul_exteriorContraction_add_swap, map_zero]

/-- Canonical anti-commutation relation: `{a†_i, a_j} = δ_{i,j} I`. -/
theorem fermionCreate_annihilate_anticomm {I : Type*} [LinearOrder I] [Fintype I] (i j : I) :
    fermionCreate i * fermionAnnihilate j + fermionAnnihilate j * fermionCreate i =
      if i = j then 1 else 0 := by
  rw [fermionCreate_def, fermionAnnihilate_def]
  simp only [Module.End.mul_eq_comp, ← LinearEquiv.conj_comp, ← map_add]
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    Module.Basis.exteriorCreation_mul_exteriorContraction_add_swap]
  split_ifs
  · exact LinearEquiv.conj_id _
  · exact map_zero _

/-- Annihilating the vacuum gives zero. -/
theorem fermionAnnihilate_fockVacuum {I : Type*} [LinearOrder I] [Fintype I] (i : I) :
    fermionAnnihilate i (fockVacuum I) = 0 := by
  ext s
  simp [Finset.insert_ne_empty]

/-- `fermionAnnihilate i` is the Hilbert-space adjoint of `fermionCreate i`. -/
theorem inner_fermionCreate_left {I : Type*} [LinearOrder I] [Fintype I]
    (i : I) (φ ψ : FockSpace I) :
    ⟪fermionCreate i φ, ψ⟫_ℂ = ⟪φ, fermionAnnihilate i ψ⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    RCLike.star_def]
  have h := (Pi.basisFun ℂ I).sum_exteriorCreation_apply_mul i (star φ.ofLp) ψ.ofLp
  simp only [Pi.star_apply, RCLike.star_def] at h
  have hL : (∑ s : Finset I, ψ.ofLp s * (starRingEnd ℂ) ((fermionCreate i φ).ofLp s)) =
      ∑ s : Finset I, (Pi.basisFun ℂ I).exteriorCreation i (star φ.ofLp) s * ψ.ofLp s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [fermionCreate_ofLp, Module.Basis.exteriorCreation_apply]
    split_ifs with hs
    · simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, Pi.star_apply,
        RCLike.star_def]
      ring
    · simp
  have hR : (∑ s : Finset I, (fermionAnnihilate i ψ).ofLp s * (starRingEnd ℂ) (φ.ofLp s)) =
      ∑ s : Finset I, (starRingEnd ℂ) (φ.ofLp s) *
        (Pi.basisFun ℂ I).exteriorContraction i ψ.ofLp s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [fermionAnnihilate_ofLp, Module.Basis.exteriorContraction_apply]
    ring
  rw [hL, hR, h]

/-- Creating an already-occupied mode `i ∈ s` annihilates `|s⟩`. -/
theorem fermionCreate_single_of_mem {I : Type*} [LinearOrder I] [Fintype I]
    {i : I} {s : Finset I} (hi : i ∈ s) :
    fermionCreate i (EuclideanSpace.single s (1 : ℂ)) = 0 := by
  ext t
  simp only [fermionCreate_ofLp, PiLp.zero_apply]
  split_ifs with ht
  · have hne : t.erase i ≠ s := fun h ↦ Finset.notMem_erase i t (h ▸ hi)
    simp [hne]
  · rfl

/-- Creating an unoccupied mode `i ∉ s` sends `|s⟩` to
`basisEraseSign i (insert i s) • |insert i s⟩`. -/
theorem fermionCreate_single_of_notMem {I : Type*} [LinearOrder I] [Fintype I]
    {i : I} {s : Finset I} (hi : i ∉ s) :
    fermionCreate i (EuclideanSpace.single s (1 : ℂ)) =
      TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) •
        EuclideanSpace.single (insert i s) (1 : ℂ) := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  ext t
  change (fermionCreate i (EuclideanSpace.single s (1 : ℂ))).ofLp t =
    (((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤ) : ℂ) •
      EuclideanSpace.single (insert i s) (1 : ℂ)).ofLp t
  rw [fermionCreate_ofLp, PiLp.smul_apply, smul_eq_mul]
  change (if i ∈ t then TauCeti.ExteriorAlgebra.basisEraseSign i t •
      (EuclideanSpace.single s (1 : ℂ)).ofLp (t.erase i) else 0) =
    ((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤ) : ℂ) *
      (EuclideanSpace.single (insert i s) (1 : ℂ)).ofLp t
  by_cases hts : t = insert i s
  · subst hts
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_insert_self i s) h),
      Finset.erase_insert hi]
    simp [Units.smul_def, zsmul_eq_mul]
  · simp only [PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hts), mul_zero]
    split_ifs with hit hter
    · exact absurd (by rw [← hter, Finset.insert_erase hit]) hts
    · exact smul_zero _
    · rfl

/-- Squared norm of `a†_i |s⟩`: `1` if `i ∉ s`, and `0` if `i ∈ s`. -/
theorem norm_sq_fermionCreate_single {I : Type*} [LinearOrder I] [Fintype I]
    (i : I) (s : Finset I) :
    ‖fermionCreate i (EuclideanSpace.single s (1 : ℂ))‖ ^ 2 = if i ∈ s then 0 else 1 := by
  split_ifs with hi
  · rw [fermionCreate_single_of_mem hi, norm_zero, sq, mul_zero]
  · rw [fermionCreate_single_of_notMem hi, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
      norm_smul, Complex.norm_intCast]
    rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s)) with
      h | h <;> rw [h] <;> simp

/-- Creating mode `i` from the vacuum produces `EuclideanSpace.single {i} 1`. -/
theorem fermionCreate_fockVacuum {I : Type*} [LinearOrder I] [Fintype I] (i : I) :
    fermionCreate i (fockVacuum I) = EuclideanSpace.single ({i} : Finset I) (1 : ℂ) := by
  rw [fockVacuum_def, fermionCreate_single_of_notMem (Finset.notMem_empty i)]
  have hins : insert i (∅ : Finset I) = {i} := by ext; simp
  have hflt : ({i} : Finset I).filter (fun j ↦ j < i) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    exact lt_irrefl _
  have hsign : TauCeti.ExteriorAlgebra.basisEraseSign i ({i} : Finset I) = 1 := by
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hflt,
      Finset.card_empty, pow_zero]
  rw [hins, hsign, one_smul]

/-- Single-fermion Fock vectors `a†_i |0⟩` are orthonormal. -/
@[simp]
theorem inner_fermionCreate_fockVacuum {I : Type*} [LinearOrder I] [Fintype I] (i j : I) :
    ⟪fermionCreate i (fockVacuum I), fermionCreate j (fockVacuum I)⟫_ℂ =
      if i = j then 1 else 0 := by
  rw [fermionCreate_fockVacuum, fermionCreate_fockVacuum, EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply, Finset.singleton_inj]

/-- Creating the same mode twice from the vacuum vanishes. -/
theorem fermionCreate_pair_eq_zero_of_eq {I : Type*} [LinearOrder I] [Fintype I] (x : I) :
    fermionCreate x (fermionCreate x (fockVacuum I)) = 0 :=
  fermionCreate_apply_apply_self x (fockVacuum I)

/-- Two-mode creation from the vacuum for `x ≠ y` in terms of `EuclideanSpace.single {x, y} 1`. -/
theorem fermionCreate_pair_of_ne {I : Type*} [LinearOrder I] [Fintype I]
    {x y : I} (hxy : x ≠ y) :
    fermionCreate x (fermionCreate y (fockVacuum I)) =
      TauCeti.ExteriorAlgebra.basisEraseSign x ({x, y} : Finset I) •
        EuclideanSpace.single ({x, y} : Finset I) (1 : ℂ) := by
  rw [fermionCreate_fockVacuum,
    fermionCreate_single_of_notMem (Finset.notMem_singleton.mpr hxy), Finset.insert_eq]

/-- For `x < y`, `a†_x a†_y |0⟩ = EuclideanSpace.single {x, y} 1`. -/
theorem fermionCreate_pair_of_lt {I : Type*} [LinearOrder I] [Fintype I]
    {x y : I} (hxy : x < y) :
    fermionCreate x (fermionCreate y (fockVacuum I)) =
      EuclideanSpace.single ({x, y} : Finset I) (1 : ℂ) := by
  rw [fermionCreate_pair_of_ne hxy.ne]
  have hflt : ({x, y} : Finset I).filter (fun z ↦ z < x) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl)
    · exact lt_irrefl _
    · exact lt_asymm hxy
  rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hflt,
    Finset.card_empty, pow_zero, one_smul]

/-- For `y < x`, `a†_x a†_y |0⟩ = -EuclideanSpace.single {x, y} 1`. -/
theorem fermionCreate_pair_of_gt {I : Type*} [LinearOrder I] [Fintype I]
    {x y : I} (hxy : y < x) :
    fermionCreate x (fermionCreate y (fockVacuum I)) =
      -EuclideanSpace.single ({x, y} : Finset I) (1 : ℂ) := by
  rw [fermionCreate_apply_swap, fermionCreate_pair_of_lt hxy, Finset.pair_comm]

/-- Distinct mode pairs `{x₁, y₁} ≠ {x₂, y₂}` yield orthogonal two-fermion Fock states. -/
theorem inner_fermionCreate_pair_eq_zero {I : Type*} [LinearOrder I] [Fintype I]
    {x₁ y₁ x₂ y₂ : I} (hne : ({x₁, y₁} : Finset I) ≠ {x₂, y₂}) :
    ⟪fermionCreate x₁ (fermionCreate y₁ (fockVacuum I)),
      fermionCreate x₂ (fermionCreate y₂ (fockVacuum I))⟫_ℂ = 0 := by
  by_cases h₁ : x₁ = y₁
  · subst h₁; rw [fermionCreate_pair_eq_zero_of_eq, inner_zero_left]
  · by_cases h₂ : x₂ = y₂
    · subst h₂; rw [fermionCreate_pair_eq_zero_of_eq, inner_zero_right]
    · rw [fermionCreate_pair_of_ne h₁, fermionCreate_pair_of_ne h₂, Units.smul_def,
        Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ,
        inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
      simp [hne.symm]

/-- A two-fermion Fock state with `x ≠ y` has unit norm squared. -/
theorem inner_fermionCreate_pair_eq_one {I : Type*} [LinearOrder I] [Fintype I]
    {x y : I} (hxy : x ≠ y) :
    ⟪fermionCreate x (fermionCreate y (fockVacuum I)),
      fermionCreate x (fermionCreate y (fockVacuum I))⟫_ℂ = 1 := by
  rw [fermionCreate_pair_of_ne hxy, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
    inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
  simp only [map_one, PiLp.single_apply, ↓reduceIte, mul_one, map_intCast]
  norm_cast
  rw [← sq, Int.units_sq]
  rfl

/-- Ordered two-fermion Fock states (`x < y`) are orthonormal. -/
theorem inner_fermionCreate_pair_of_lt {I : Type*} [LinearOrder I] [Fintype I]
    {x₁ y₁ x₂ y₂ : I} (h₁ : x₁ < y₁) (h₂ : x₂ < y₂) :
    ⟪fermionCreate x₁ (fermionCreate y₁ (fockVacuum I)),
      fermionCreate x₂ (fermionCreate y₂ (fockVacuum I))⟫_ℂ =
      if x₁ = x₂ ∧ y₁ = y₂ then 1 else 0 := by
  by_cases h : x₁ = x₂ ∧ y₁ = y₂
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr (fun H ↦ absurd ⟨rfl, rfl⟩ H)]
    exact inner_fermionCreate_pair_eq_one h₁.ne
  · rw [ite_eq_right_iff.mpr (fun H ↦ absurd H h)]
    refine inner_fermionCreate_pair_eq_zero fun heq ↦ h ?_
    have hm₁ : x₁ ∈ ({x₂, y₂} : Finset I) := by rw [← heq]; exact Finset.mem_insert_self _ _
    have hm₂ : y₁ ∈ ({x₂, y₂} : Finset I) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hm₃ : x₂ ∈ ({x₁, y₁} : Finset I) := by rw [heq]; exact Finset.mem_insert_self _ _
    have hm₄ : y₂ ∈ ({x₁, y₁} : Finset I) := by
      rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂ hm₃ hm₄
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
      rcases hm₃ with hx | hx <;> rcases hm₄ with hy | hy <;>
      first | exact ⟨rfl, rfl⟩ | order

end FockCAR

end Papers.arxiv_2409_17236
