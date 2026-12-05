module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "Unisingular Specht
   Modules", arXiv:2406.16558, https://arxiv.org/abs/2406.16558. Original paper copyright (c)
   2024 John Cullinan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.TensorStandard
public import PaperLib.RepresentationTheory.Symmetric.TwoRowPermutation
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Induction.Restriction
public import TauCeti.RepresentationTheory.Symmetric.Partitions
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Shared Definitions and Invariance Lemmas for Unisingular Specht Modules

This module introduces the paper-specific notion of a unisingular finite-dimensional group
representation (`IsUnisingular`) and offending conjugacy classes (`IsOffendingClass`), proves basic
eigenvalue, characteristic-polynomial, conjugacy-class, representation-isomorphism, and base-change
invariances, and establishes combinatorial properties of the even-part count `evenPartCount`
(`E(μ)`) and the two-column conjugate partition `(2^2, 1^{n-4}) = (n-2, 2)'`.

## Main declarations

* `Papers.arxiv_2406_16558.IsUnisingular`: a representation `V : FDRep k G` is unisingular if
  `LinearMap.det (1 - V.ρ g) = 0` for every `g : G`.
* `Papers.arxiv_2406_16558.isUnisingular_iff_isRoot_charpoly`,
  `Papers.arxiv_2406_16558.isUnisingular_iff_hasEigenvalue`,
  `Papers.arxiv_2406_16558.isUnisingular_res_alternatingGroup_iff`,
  `Papers.arxiv_2406_16558.isUnisingular_iff_of_nonempty_iso`,
  `Papers.arxiv_2406_16558.isUnisingular_baseChange_iff`,
  `Papers.arxiv_2406_16558.isUnisingular_spechtModuleℂ_iff_ℚ`: core characterizations and
  invariance of unisingularity.
* `Papers.arxiv_2406_16558.IsOffendingClass`: conjugacy classes `C_μ` on which a Specht module
  `S^λ` does not have `1` as an eigenvalue.
* `Papers.arxiv_2406_16558.evenPartCount`: number `E(μ)` of even parts in a partition `μ`.
* `Papers.arxiv_2406_16558.sign_perm_eq_neg_one_iff_odd_evenPartCount`: sign parity of a
  permutation in terms of `evenPartCount`.
* `Papers.arxiv_2406_16558.conjugate_twoRow_two_eq_schreyerPartition`,
  `Papers.arxiv_2406_16558.twoTwoOnes_parts`: identification of `(n - 2, 2)'` with
  `(2^2, 1^{n - 4})`.

## Source correspondence

Formalizes the definitions and standing conventions of `main.tex`
(`arXiv:2406.16558`, Section 1, line 175; Section 2, lines 225–260; Section 4, Definition 4.2 of
`E(μ)` at line 480; Section 5, offending class definition at line 799). See
`README.md#formalization-notes` for formalization notes on compiled statement discrepancies in
later sections.
-/

public section

namespace Papers.arxiv_2406_16558

open Polynomial PaperLib
open scoped TensorProduct

/-! ### Unisingular Representations and Basic Invariances -/

section Unisingular

/-- A finite-dimensional representation `V : FDRep k G` is **unisingular** if
`det (1 - V.ρ g) = 0` for every `g : G`. -/
def IsUnisingular {k : Type*} {G : Type*} [Field k] [Monoid G] (V : FDRep k G) : Prop :=
  ∀ g : G, LinearMap.det (1 - V.ρ g) = 0

/-- Unfolding equivalence for `IsUnisingular`. -/
theorem isUnisingular_def {k : Type*} {G : Type*} [Field k] [Monoid G] (V : FDRep k G) :
    IsUnisingular V ↔ ∀ g : G, LinearMap.det (1 - V.ρ g) = 0 := by
  rfl

/-- `V` is unisingular if and only if `1` is a root of `(V.ρ g).charpoly` for every `g : G`. -/
theorem isUnisingular_iff_isRoot_charpoly {k : Type*} {G : Type*} [Field k] [Monoid G]
    (V : FDRep k G) :
    IsUnisingular V ↔ ∀ g : G, Polynomial.IsRoot (V.ρ g).charpoly 1 := by
  refine forall_congr' fun g ↦ ?_
  rw [Polynomial.IsRoot.def, LinearMap.eval_charpoly, map_one, Module.End.one_eq_id]

/-- `V` is unisingular if and only if `1` is an eigenvalue of `V.ρ g` for every `g : G`. -/
theorem isUnisingular_iff_hasEigenvalue {k : Type*} {G : Type*} [Field k] [Monoid G]
    (V : FDRep k G) :
    IsUnisingular V ↔ ∀ g : G, Module.End.HasEigenvalue (V.ρ g) 1 := by
  rw [isUnisingular_iff_isRoot_charpoly]
  exact forall_congr' fun g ↦ (Module.End.hasEigenvalue_iff_isRoot_charpoly (V.ρ g) 1).symm

/-- Negation of unisingularity in terms of a non-unitary eigenvalue witness. -/
theorem not_isUnisingular_iff_exists_not_hasEigenvalue {k : Type*} {G : Type*} [Field k] [Monoid G]
    (V : FDRep k G) :
    ¬ IsUnisingular V ↔ ∃ g : G, ¬ Module.End.HasEigenvalue (V.ρ g) 1 := by
  rw [isUnisingular_iff_hasEigenvalue, not_forall]

/-- Negation of unisingularity in terms of evaluating the characteristic polynomial at `1`. -/
theorem not_isUnisingular_iff_exists_eval_charpoly_ne_zero {k : Type*} {G : Type*} [Field k]
    [Monoid G] (V : FDRep k G) :
    ¬ IsUnisingular V ↔ ∃ g : G, (V.ρ g).charpoly.eval 1 ≠ 0 := by
  rw [isUnisingular_iff_isRoot_charpoly, not_forall]
  simp [Polynomial.IsRoot.def]

/-- Restriction of `V` to the alternating group `alternatingGroup (Fin n)` is unisingular if and
only if every even permutation has `1` as an eigenvalue on `V`. -/
theorem isUnisingular_res_alternatingGroup_iff {k : Type*} [Field k] {n : ℕ}
    (V : FDRep k (Equiv.Perm (Fin n))) :
    IsUnisingular ((alternatingGroup (Fin n)).resFDRep V) ↔
      ∀ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 → Module.End.HasEigenvalue (V.ρ σ) 1 := by
  rw [isUnisingular_iff_hasEigenvalue]
  constructor
  · intro h σ hσ
    exact h ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hσ⟩
  · intro h ⟨σ, hσ⟩
    exact h σ (Equiv.Perm.mem_alternatingGroup.mp hσ)

/-- Isomorphic `FDRep` representations have equal characteristic polynomials at every element. -/
theorem charpoly_eq_of_nonempty_iso {k : Type*} {G : Type*} [Field k] [Monoid G]
    {V W : FDRep k G} (h : Nonempty (V ≅ W)) (g : G) :
    (V.ρ g).charpoly = (W.ρ g).charpoly := by
  obtain ⟨iso⟩ := h
  have hconj := FDRep.Iso.conj_ρ iso g
  have hcp := congrArg LinearMap.charpoly hconj
  rw [LinearEquiv.charpoly_conj] at hcp
  exact hcp.symm

/-- Eigenvalues are preserved by `FDRep` isomorphisms. -/
theorem hasEigenvalue_iff_of_nonempty_iso {k : Type*} {G : Type*} [Field k] [Monoid G]
    {V W : FDRep k G} (h : Nonempty (V ≅ W)) (g : G) (μ : k) :
    Module.End.HasEigenvalue (V.ρ g) μ ↔ Module.End.HasEigenvalue (W.ρ g) μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_eq_of_nonempty_iso h g]

/-- Unisingularity is preserved by `FDRep` isomorphisms. -/
theorem isUnisingular_iff_of_nonempty_iso {k : Type*} {G : Type*} [Field k] [Monoid G]
    {V W : FDRep k G} (h : Nonempty (V ≅ W)) :
    IsUnisingular V ↔ IsUnisingular W := by
  simp only [isUnisingular_iff_hasEigenvalue, hasEigenvalue_iff_of_nonempty_iso h]

/-- Characteristic polynomials are constant on conjugacy classes. -/
theorem charpoly_eq_of_isConj {k : Type*} {G : Type*} [Field k] [Group G]
    (V : FDRep k G) {g₁ g₂ : G} (h : IsConj g₁ g₂) :
    (V.ρ g₁).charpoly = (V.ρ g₂).charpoly := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  let e : V ≃ₗ[k] V :=
    { toLinearMap := V.ρ c
      invFun := V.ρ c⁻¹
      left_inv := fun v ↦ by
        change V.ρ c⁻¹ (V.ρ c v) = v
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      right_inv := fun v ↦ by
        change V.ρ c (V.ρ c⁻¹ v) = v
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] }
  have hconj : e.conj (V.ρ g₁) = V.ρ (c * g₁ * c⁻¹) := by
    refine LinearMap.ext fun v ↦ ?_
    change V.ρ c (V.ρ g₁ (V.ρ c⁻¹ v)) = V.ρ (c * g₁ * c⁻¹) v
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  rw [← hconj, LinearEquiv.charpoly_conj]

/-- Eigenvalues are invariant under group conjugation. -/
theorem hasEigenvalue_iff_of_isConj {k : Type*} {G : Type*} [Field k] [Group G]
    (V : FDRep k G) {g₁ g₂ : G} (h : IsConj g₁ g₂) (μ : k) :
    Module.End.HasEigenvalue (V.ρ g₁) μ ↔ Module.End.HasEigenvalue (V.ρ g₂) μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_eq_of_isConj V h]

/-- Characteristic polynomials on `Equiv.Perm (Fin n)` depend only on the partition (conjugacy
class) of a permutation. -/
theorem charpoly_eq_of_partition_eq {k : Type*} [Field k] {n : ℕ}
    (V : FDRep k (Equiv.Perm (Fin n))) {σ τ : Equiv.Perm (Fin n)}
    (h : σ.partition = τ.partition) :
    (V.ρ σ).charpoly = (V.ρ τ).charpoly :=
  charpoly_eq_of_isConj V (Equiv.Perm.partition_eq_of_isConj.mpr h)

/-- Eigenvalues on `Equiv.Perm (Fin n)` depend only on the partition of a permutation. -/
theorem hasEigenvalue_iff_of_partition_eq {k : Type*} [Field k] {n : ℕ}
    (V : FDRep k (Equiv.Perm (Fin n))) {σ τ : Equiv.Perm (Fin n)}
    (h : σ.partition = τ.partition) (μ : k) :
    Module.End.HasEigenvalue (V.ρ σ) μ ↔ Module.End.HasEigenvalue (V.ρ τ) μ :=
  hasEigenvalue_iff_of_isConj V (Equiv.Perm.partition_eq_of_isConj.mpr h) μ

/-- Characteristic polynomials on `Equiv.Perm (Fin n)` depend only on `cycleType`. -/
theorem charpoly_eq_of_cycleType_eq {k : Type*} [Field k] {n : ℕ}
    (V : FDRep k (Equiv.Perm (Fin n))) {σ τ : Equiv.Perm (Fin n)}
    (h : σ.cycleType = τ.cycleType) :
    (V.ρ σ).charpoly = (V.ρ τ).charpoly :=
  charpoly_eq_of_isConj V (Equiv.Perm.isConj_iff_cycleType_eq.mpr h)

/-- The cycle-type partition of `σ : Equiv.Perm (Fin n)` typed in `n.Partition`. -/
noncomputable def permPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : n.Partition :=
  (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ)

/-- `permPartition σ` has the same parts multiset as `σ.partition`. -/
@[simp]
theorem parts_permPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permPartition σ).parts = σ.partition.parts :=
  TauCeti.parts_partitionEquivConjClasses_symm_mk n σ

/-- Every partition `μ : n.Partition` is realized as the cycle-type partition of some
`σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_parts_partition_eq {n : ℕ} (μ : n.Partition) :
    ∃ σ : Equiv.Perm (Fin n), σ.partition.parts = μ.parts := by
  obtain ⟨σ, hσ⟩ := ConjClasses.exists_rep (TauCeti.partitionEquivConjClasses n μ)
  refine ⟨σ, ?_⟩
  rw [← TauCeti.parts_partitionEquivConjClasses_symm_mk n σ, hσ, Equiv.symm_apply_apply]

/-- Every partition `μ : n.Partition` equals `permPartition σ` for some `σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_permPartition_eq {n : ℕ} (μ : n.Partition) :
    ∃ σ : Equiv.Perm (Fin n), permPartition σ = μ := by
  obtain ⟨σ, hσ⟩ := exists_perm_parts_partition_eq μ
  exact ⟨σ, Nat.Partition.ext (by rw [parts_permPartition, hσ])⟩

/-- Characteristic polynomials on `Equiv.Perm (Fin n)` depend only on `σ.partition.parts`. -/
theorem charpoly_eq_of_parts_partition_eq {k : Type*} [Field k] {n : ℕ}
    (V : FDRep k (Equiv.Perm (Fin n))) {σ τ : Equiv.Perm (Fin n)}
    (h : σ.partition.parts = τ.partition.parts) :
    (V.ρ σ).charpoly = (V.ρ τ).charpoly :=
  charpoly_eq_of_partition_eq V (Nat.Partition.ext h)

/-- Eigenvalues on `Equiv.Perm (Fin n)` depend only on `σ.partition.parts`. -/
theorem hasEigenvalue_iff_of_parts_partition_eq {k : Type*} [Field k] {n : ℕ}
    (V : FDRep k (Equiv.Perm (Fin n))) {σ τ : Equiv.Perm (Fin n)}
    (h : σ.partition.parts = τ.partition.parts) (μ : k) :
    Module.End.HasEigenvalue (V.ρ σ) μ ↔ Module.End.HasEigenvalue (V.ρ τ) μ :=
  hasEigenvalue_iff_of_partition_eq V (Nat.Partition.ext h) μ

/-- A partition `μ ⊢ n` indexes an **offending class** `C_μ` for the Specht module `S^λ` if some
(equivalently every) element of cycle type `μ` does not have `1` as an eigenvalue on `S^λ`. -/
def IsOffendingClass {n : ℕ} (lam μ : n.Partition) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), permPartition σ = μ ∧
    ¬ Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam).ρ σ) 1

/-- Unfolding equivalence for `IsOffendingClass`. -/
theorem isOffendingClass_def {n : ℕ} (lam μ : n.Partition) :
    IsOffendingClass lam μ ↔
      ∃ σ : Equiv.Perm (Fin n), permPartition σ = μ ∧
        ¬ Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam).ρ σ) 1 := by
  rfl

/-- Universal characterization of `IsOffendingClass`: `μ` is an offending class for `S^λ` if and
only if every permutation of cycle type `μ` lacks `1` as an eigenvalue on `S^λ`. -/
theorem isOffendingClass_iff_forall {n : ℕ} (lam μ : n.Partition) :
    IsOffendingClass lam μ ↔
      ∀ σ : Equiv.Perm (Fin n), permPartition σ = μ →
        ¬ Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam).ρ σ) 1 := by
  constructor
  · rintro ⟨τ, hτ, hne⟩ σ hσ heig
    have hparts : σ.partition.parts = τ.partition.parts := by
      rw [← parts_permPartition σ, ← parts_permPartition τ, hσ, hτ]
    exact hne ((hasEigenvalue_iff_of_parts_partition_eq (TauCeti.spechtModuleℂ lam)
      hparts 1).mp heig)
  · intro hall
    obtain ⟨σ, hσ⟩ := exists_perm_permPartition_eq μ
    exact ⟨σ, hσ, hall σ hσ⟩

/-- Characterization of `IsOffendingClass` via `σ.partition.parts = μ.parts`. -/
theorem isOffendingClass_iff_forall_parts {n : ℕ} (lam μ : n.Partition) :
    IsOffendingClass lam μ ↔
      ∀ σ : Equiv.Perm (Fin n), σ.partition.parts = μ.parts →
        ¬ Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ lam).ρ σ) 1 := by
  rw [isOffendingClass_iff_forall]
  refine forall_congr' fun σ ↦ imp_congr_left ?_
  constructor
  · intro h; rw [← parts_permPartition, h]
  · intro h; exact Nat.Partition.ext (by rw [parts_permPartition, h])

/-- A complex Specht module `S^λ` fails to be unisingular if and only if it admits at least one
offending class `μ ⊢ n`. -/
theorem not_isUnisingular_spechtModuleℂ_iff_exists_isOffendingClass {n : ℕ} (lam : n.Partition) :
    ¬ IsUnisingular (TauCeti.spechtModuleℂ lam) ↔ ∃ μ : n.Partition, IsOffendingClass lam μ := by
  rw [not_isUnisingular_iff_exists_not_hasEigenvalue]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨permPartition σ, σ, rfl, hσ⟩
  · rintro ⟨_, σ, _, hσ⟩
    exact ⟨σ, hσ⟩

section BaseChange

universe u

/-- Base change of an `FDRep K G` maps characteristic polynomials via `algebraMap K L`. -/
theorem charpoly_baseChange {K L : Type u} {G : Type*} [Field K] [Field L]
    [Algebra K L] [Monoid G] (V : FDRep K G) (g : G) :
    ((FDRep.of (_root_.Representation.baseChange L V.ρ)).ρ g).charpoly =
      (V.ρ g).charpoly.map (algebraMap K L) := by
  rw [FDRep.of_ρ', _root_.Representation.baseChange_apply, LinearMap.charpoly_baseChange]

/-- Base change preserves eigenvalues of `K`-scalars in a field extension `L / K`. -/
theorem hasEigenvalue_baseChange_iff {K L : Type u} {G : Type*} [Field K] [Field L]
    [Algebra K L] [Monoid G] (V : FDRep K G) (g : G) (μ : K) :
    Module.End.HasEigenvalue
        ((FDRep.of (_root_.Representation.baseChange L V.ρ)).ρ g) (algebraMap K L μ) ↔
      Module.End.HasEigenvalue (V.ρ g) μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_baseChange,
    Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_map,
    Polynomial.eval₂_hom, map_eq_zero_iff (algebraMap K L) (RingHom.injective _)]

/-- Base change preserves unisingularity along any field extension `L / K`. -/
theorem isUnisingular_baseChange_iff {K L : Type u} {G : Type*} [Field K] [Field L]
    [Algebra K L] [Monoid G] (V : FDRep K G) :
    IsUnisingular (FDRep.of (_root_.Representation.baseChange L V.ρ)) ↔ IsUnisingular V := by
  rw [isUnisingular_iff_isRoot_charpoly, isUnisingular_iff_isRoot_charpoly]
  refine forall_congr' fun g ↦ ?_
  rw [charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_map,
    ← (algebraMap K L).map_one, Polynomial.eval₂_hom,
    map_eq_zero_iff (algebraMap K L) (RingHom.injective _)]

/-- Complex and rational Specht modules are simultaneously unisingular. -/
theorem isUnisingular_spechtModuleℂ_iff_ℚ {n : ℕ} (lam : n.Partition) :
    IsUnisingular (TauCeti.spechtModuleℂ lam) ↔
      IsUnisingular (TauCeti.spechtModule (R := ℚ) lam) := by
  rw [isUnisingular_iff_isRoot_charpoly, isUnisingular_iff_isRoot_charpoly]
  refine forall_congr' fun σ ↦ ?_
  let Vℚ := TauCeti.spechtModule (R := ℚ) lam
  have hcp := congrArg (fun X : FDRep ℂ (Equiv.Perm (Fin n)) ↦ (X.ρ σ).charpoly)
    (TauCeti.spechtModuleℂ_def lam)
  rw [FDRep.of_ρ' (_root_.Representation.baseChange ℂ Vℚ.ρ),
    _root_.Representation.baseChange_apply, LinearMap.charpoly_baseChange] at hcp
  rw [hcp, Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_map,
    ← (algebraMap ℚ ℂ).map_one, Polynomial.eval₂_hom,
    map_eq_zero_iff (algebraMap ℚ ℂ) (RingHom.injective _)]

end BaseChange

/-- Eigenvalues on a direct sum `X ⊞ Y` are the union of eigenvalues on `X` and `Y`. -/
theorem hasEigenvalue_biprod_iff {k : Type*} {G : Type*} [Field k] [Monoid G]
    (X Y : FDRep k G) (g : G) (μ : k) :
    Module.End.HasEigenvalue ((X ⊞ Y).ρ g) μ ↔
      Module.End.HasEigenvalue (X.ρ g) μ ∨ Module.End.HasEigenvalue (Y.ρ g) μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff_isRoot_charpoly,
    FDRep.charpoly_biprod, Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]
  rfl

end Unisingular

/-! ### Even-Part Count `E(μ)` and Two-Column Conjugate `(2^2, 1^{n-4})` -/

section Partitions

/-- The number `E(μ)` of even parts comprising a partition `μ`. -/
def evenPartCount {n : ℕ} (μ : n.Partition) : ℕ :=
  (μ.parts.filter Even).card

/-- Defining equation for `evenPartCount`. -/
theorem evenPartCount_def {n : ℕ} (μ : n.Partition) :
    evenPartCount μ = (μ.parts.filter Even).card := by
  rfl

/-- `evenPartCount μ` equals `μ.cycleType` even-part count when `μ = σ.partition`. -/
theorem evenPartCount_partition_eq_cycleType {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    evenPartCount σ.partition = (σ.cycleType.filter Even).card := by
  rw [evenPartCount_def, Equiv.Perm.parts_partition, Multiset.filter_add]
  have h1 : (Multiset.replicate (Fintype.card (Fin n) - σ.support.card) 1).filter Even = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    rw [Multiset.mem_replicate] at ha
    rw [ha.2]
    exact Nat.not_even_one
  rw [h1, add_zero]

private theorem neg_one_units_pow_eq_neg_one_iff (k : ℕ) :
    (-1 : ℤˣ) ^ k = -1 ↔ Odd k := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow]
    refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd hk (Nat.not_even_iff_odd.mpr h)⟩
  · rw [hk.neg_one_pow]
    exact ⟨fun _ ↦ hk, fun _ ↦ rfl⟩

private theorem neg_one_units_pow_eq_one_iff (k : ℕ) :
    (-1 : ℤˣ) ^ k = 1 ↔ Even k := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow]
    exact ⟨fun _ ↦ hk, fun _ ↦ rfl⟩
  · rw [hk.neg_one_pow]
    refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd hk (Nat.not_odd_iff_even.mpr h)⟩

/-- Sign of a permutation `σ` in terms of `evenPartCount σ.partition`:
`sign σ = (-1) ^ evenPartCount σ.partition`. -/
theorem sign_perm_eq_neg_one_pow_evenPartCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ evenPartCount σ.partition := by
  rw [Equiv.Perm.sign_of_cycleType', evenPartCount_partition_eq_cycleType]
  have hpow : ∀ m : Multiset ℕ,
      (m.map fun d ↦ -(-1 : ℤˣ) ^ d).prod = (-1 : ℤˣ) ^ (m.filter Even).card := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.filter_cons]
      by_cases ha : Even a
      · rw [ite_eq_left ha, Multiset.singleton_add, Multiset.card_cons, pow_succ',
          ha.neg_one_pow, show -(1 : ℤˣ) = -1 from rfl, ih]
      · rw [ite_eq_right ha, ih, (Nat.not_even_iff_odd.mp ha).neg_one_pow]
        norm_num
  exact hpow σ.cycleType

/-- A permutation is odd if and only if `evenPartCount σ.partition` is odd. -/
theorem sign_perm_eq_neg_one_iff_odd_evenPartCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = -1 ↔ Odd (evenPartCount σ.partition) := by
  rw [sign_perm_eq_neg_one_pow_evenPartCount, neg_one_units_pow_eq_neg_one_iff]

/-- A permutation lies in `alternatingGroup (Fin n)` if and only if `evenPartCount σ.partition` is
even. -/
theorem mem_alternatingGroup_iff_even_evenPartCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ ∈ alternatingGroup (Fin n) ↔ Even (evenPartCount σ.partition) := by
  rw [Equiv.Perm.mem_alternatingGroup, sign_perm_eq_neg_one_pow_evenPartCount,
    neg_one_units_pow_eq_one_iff]

/-- For `n ≥ 4`, `(n - 2, 2)` equals `Nat.Partition.schreyerPartition n 2`. -/
theorem twoRow_two_eq_schreyerPartition {n : ℕ} (hn : 4 ≤ n) :
    Nat.Partition.twoRow n 2 hn = Nat.Partition.schreyerPartition n 2 := by
  apply Nat.Partition.ext
  rw [Nat.Partition.twoRow_parts, ite_eq_left (by omega : 0 < 2),
    Nat.Partition.schreyerPartition_parts (by omega) (by omega), Nat.sub_self,
    Multiset.replicate_zero]
  rfl

/-- For `n ≥ 4`, the conjugate `(n - 2, 2)'` equals `Nat.Partition.schreyerPartition n (n - 2)`. -/
theorem conjugate_twoRow_two_eq_schreyerPartition {n : ℕ} (hn : 4 ≤ n) :
    (Nat.Partition.twoRow n 2 hn).conjugate = Nat.Partition.schreyerPartition n (n - 2) := by
  rw [twoRow_two_eq_schreyerPartition hn,
    Nat.Partition.conjugate_schreyerPartition (by omega) (by omega)]

/-- For `n ≥ 4`, the parts multiset of `(2^2, 1^{n - 4}) = (n - 2, 2)'` is
`2 ::ₘ 2 ::ₘ Multiset.replicate (n - 4) 1`. -/
theorem twoTwoOnes_parts {n : ℕ} (hn : 4 ≤ n) :
    (Nat.Partition.twoRow n 2 hn).conjugate.parts =
      2 ::ₘ 2 ::ₘ Multiset.replicate (n - 4) 1 := by
  rw [conjugate_twoRow_two_eq_schreyerPartition hn,
    Nat.Partition.schreyerPartition_parts (by omega) (by omega)]
  have hsub : n - (n - 2) = 2 := by omega
  have hsub4 : n - 2 - 2 = n - 4 := by omega
  rw [hsub, hsub4]

end Partitions

end Papers.arxiv_2406_16558
