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

public import Papers.arxiv_2406_00253.TrivExtSelfInjective

import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.Algebra.Module.ProjectiveCover.Basic

/-!
# Modules over the Triangular Matrix Extension (Construction 2.4 / Section 3)

This module formalizes the module-category representation of the upper triangular matrix algebra
`Λ = [[A, S̄], [0, B]]` (`S̄ = top A = A / rad A`, `B = T(S̄)`) from Sections 2–3 of Ruoyu Guo's
*Symmetry of Derived Delooping Level* (`arXiv:2406.00253v2`); Peirce idempotent splitting and
Lemma 3.1 (`shortExact_first_of_shortExact_triangularMod`,
`exists_syzygy1_triangularMod_decomposition`) are developed on top of these carriers in
`Papers.arxiv_2406_00253.TriangularSyzygy`.

## Main definitions and results

* `radSubmod`, `TopMod`, `topMk`, `topMap`, `topMapTrivExt`: nominal wrapper for the top quotient
  `M / (M · rad A)` representing `M ⊗_A S̄`, together with its functorial action from right
  `A`-modules to right `S̄`- and `B`-modules.
* `jacobson_le_radSubmod`, `topMap_syzygy1Subtype_eq_zero`: over a semiprimary ring `A`,
  `rad M ≤ M · rad A` and `topMap A` vanishes on `syzygy1Subtype Aᵐᵒᵖ M`.
* `TriangularMod`, `triangularHom`: right `Λ`-modules `(M_A, N_B, f)` with
  `f : TopMod A M →ₗ[Bᵐᵒᵖ] N` and morphisms `(α, β)`.
* `zeroRightMod`, `zeroLeftMod`, `projTriangularMod`: the embeddings `(M_A, 0, 0)` and `(0, N_B, 0)`
  and the projective object `(P, P ⊗_A S̄, 1)`.
* `moduleFinite_triangularMod`: finite generation of `(M_A, N_B, f)` over `Λᵐᵒᵖ`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open MulOpposite

universe u v w t

/-! ### 1. Top Quotient Functor `M ↦ M ⊗_A S̄` -/

section TopMod

/-- The radical submodule `M · rad A` of a right `A`-module `M`. -/
def radSubmod (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    Submodule Aᵐᵒᵖ M :=
  Submodule.span Aᵐᵒᵖ { x : M | ∃ (r : A) (_ : r ∈ Ring.jacobson A) (m : M), x = op r • m }

/-- Nominal wrapper for the top quotient `M / (M · rad A)` representing `M ⊗_A S̄` for a right
`A`-module `M`, avoiding orphan global instances on Mathlib's `Submodule.Quotient`. -/
@[ext]
structure TopMod (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    Type v where
  /-- Wrap a quotient element of `M ⧸ radSubmod A M`. -/
  ofQuot ::
  /-- Underlying quotient element in `M ⧸ radSubmod A M`. -/
  toQuot : M ⧸ radSubmod A M

namespace TopMod

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module Aᵐᵒᵖ M]

@[simp] theorem toQuot_ofQuot (q : M ⧸ radSubmod A M) : (ofQuot q : TopMod A M).toQuot = q := rfl
@[simp] theorem ofQuot_toQuot (x : TopMod A M) : ofQuot x.toQuot = x := rfl

instance instAddCommGroup : AddCommGroup (TopMod A M) where
  add x y := ⟨x.toQuot + y.toQuot⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toQuot⟩
  sub x y := ⟨x.toQuot - y.toQuot⟩
  nsmul n x := ⟨n • x.toQuot⟩
  zsmul z x := ⟨z • x.toQuot⟩
  add_assoc _ _ _ := congrArg ofQuot (add_assoc _ _ _)
  zero_add _ := congrArg ofQuot (zero_add _)
  add_zero _ := congrArg ofQuot (add_zero _)
  nsmul_zero _ := congrArg ofQuot (zero_smul ℕ _)
  nsmul_succ n _ := congrArg ofQuot (succ_nsmul _ n)
  sub_eq_add_neg _ _ := congrArg ofQuot (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg ofQuot (zero_zsmul _)
  zsmul_succ' n _ := congrArg ofQuot (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := congrArg ofQuot (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := congrArg ofQuot (neg_add_cancel _)
  add_comm _ _ := congrArg ofQuot (add_comm _ _)

instance instModuleAOp : Module Aᵐᵒᵖ (TopMod A M) where
  smul a x := ⟨a • x.toQuot⟩
  one_smul _ := congrArg ofQuot (one_smul Aᵐᵒᵖ _)
  mul_smul _ _ _ := congrArg ofQuot (mul_smul _ _ _)
  smul_zero _ := congrArg ofQuot (smul_zero _)
  smul_add _ _ _ := congrArg ofQuot (smul_add _ _ _)
  add_smul _ _ _ := congrArg ofQuot (add_smul _ _ _)
  zero_smul _ := congrArg ofQuot (zero_smul Aᵐᵒᵖ _)

@[simp] theorem zero_toQuot : (0 : TopMod A M).toQuot = 0 := rfl
@[simp] theorem add_toQuot (x y : TopMod A M) : (x + y).toQuot = x.toQuot + y.toQuot := rfl
@[simp] theorem neg_toQuot (x : TopMod A M) : (-x).toQuot = -x.toQuot := rfl
@[simp] theorem sub_toQuot (x y : TopMod A M) : (x - y).toQuot = x.toQuot - y.toQuot := rfl
@[simp] theorem ofQuot_zero : (ofQuot 0 : TopMod A M) = 0 := rfl
@[simp] theorem ofQuot_add (p q : M ⧸ radSubmod A M) :
    (ofQuot (p + q) : TopMod A M) = ofQuot p + ofQuot q := rfl
@[simp] theorem ofQuot_neg (q : M ⧸ radSubmod A M) :
    (ofQuot (-q) : TopMod A M) = -ofQuot q := rfl
@[simp] theorem ofQuot_sub (p q : M ⧸ radSubmod A M) :
    (ofQuot (p - q) : TopMod A M) = ofQuot p - ofQuot q := rfl

end TopMod

/-- Canonical `Aᵐᵒᵖ`-linear quotient map `M →ₗ[Aᵐᵒᵖ] TopMod A M`. -/
def topMk (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    M →ₗ[Aᵐᵒᵖ] TopMod A M where
  toFun m := ⟨(radSubmod A M).mkQ m⟩
  map_add' m₁ m₂ := congr_arg TopMod.ofQuot ((radSubmod A M).mkQ.map_add m₁ m₂)
  map_smul' a m := congr_arg TopMod.ofQuot ((radSubmod A M).mkQ.map_smul a m)

/-- Definitional unfolding of `topMk`. -/
lemma topMk_def (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] (m : M) :
    topMk A M m = ⟨(radSubmod A M).mkQ m⟩ :=
  rfl

/-- Kernel characterization of `topMk A M`. -/
lemma topMk_eq_zero_iff (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (m : M) : topMk A M m = 0 ↔ m ∈ radSubmod A M := by
  constructor
  · intro h
    exact (Submodule.Quotient.mk_eq_zero (radSubmod A M)).mp (congr_arg TopMod.toQuot h)
  · intro h
    exact congr_arg TopMod.ofQuot ((Submodule.Quotient.mk_eq_zero (radSubmod A M)).mpr h)

/-- Surjectivity of `topMk A M`. -/
lemma topMk_surjective (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    Function.Surjective (topMk A M) := by
  intro ⟨q⟩
  obtain ⟨m, hm⟩ := (radSubmod A M).mkQ_surjective q
  exact ⟨m, congr_arg TopMod.ofQuot hm⟩

/-- Right action of `a : A` on `TopMod A M` induced by scalar multiplication. -/
def topActA (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] (a : A) :
    TopMod A M →+ TopMod A M where
  toFun x := QuotientAddGroup.lift (radSubmod A M).toAddSubgroup
    ((topMk A M).toAddMonoidHom.comp
      { toFun := fun m ↦ op a • m
        map_zero' := smul_zero (op a)
        map_add' := fun m₁ m₂ ↦ smul_add (op a) m₁ m₂ })
    (fun m hm ↦ by
      change topMk A M (op a • m) = 0
      rw [topMk_eq_zero_iff]
      exact (radSubmod A M).smul_mem (op a) hm)
    x.toQuot
  map_zero' := map_zero (QuotientAddGroup.lift _ _ _)
  map_add' x y := (QuotientAddGroup.lift _ _ _).map_add x.toQuot y.toQuot

/-- Induced right action of `TopAlg A` on `TopMod A M`. -/
def topActTopAlg (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    TopAlg A →+ (TopMod A M →+ TopMod A M) where
  toFun s := QuotientAddGroup.lift (Ring.jacobson A).toAddSubgroup
    { toFun := topActA A M
      map_zero' := AddMonoidHom.ext fun x ↦ by
        obtain ⟨m, rfl⟩ := topMk_surjective A M x
        rw [AddMonoidHom.zero_apply]
        change topMk A M (op (0 : A) • m) = 0
        rw [op_zero, zero_smul, map_zero]
      map_add' := fun a₁ a₂ ↦ AddMonoidHom.ext fun x ↦ by
        obtain ⟨m, rfl⟩ := topMk_surjective A M x
        rw [AddMonoidHom.add_apply]
        change topMk A M (op (a₁ + a₂) • m) =
          topMk A M (op a₁ • m) + topMk A M (op a₂ • m)
        rw [op_add, add_smul, map_add] }
    (fun r hr ↦ AddMonoidHom.ext fun x ↦ by
      obtain ⟨m, rfl⟩ := topMk_surjective A M x
      rw [AddMonoidHom.zero_apply]
      change topMk A M (op r • m) = 0
      rw [topMk_eq_zero_iff]
      exact Submodule.subset_span ⟨r, hr, m, rfl⟩)
    s.toQuot
  map_zero' := map_zero (QuotientAddGroup.lift _ _ _)
  map_add' s₁ s₂ := (QuotientAddGroup.lift _ _ _).map_add s₁.toQuot s₂.toQuot

instance instModuleTopModTopAlgOp (A : Type u) [Ring A] (M : Type v)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    Module (TopAlg A)ᵐᵒᵖ (TopMod A M) where
  smul s x := topActTopAlg A M (unop s) x
  one_smul x := by
    obtain ⟨m, rfl⟩ := topMk_surjective A M x
    change topMk A M (op (1 : A) • m) = topMk A M m
    rw [op_one, one_smul]
  mul_smul s₁ s₂ x := by
    obtain ⟨a₁, ha₁⟩ := topAlgMkHom_surjective A (unop s₁)
    obtain ⟨a₂, ha₂⟩ := topAlgMkHom_surjective A (unop s₂)
    have hs₁ : s₁ = op (topAlgMkHom A a₁) := unop_injective ha₁.symm
    have hs₂ : s₂ = op (topAlgMkHom A a₂) := unop_injective ha₂.symm
    rw [hs₁, hs₂]
    obtain ⟨m, rfl⟩ := topMk_surjective A M x
    change topActTopAlg A M (topAlgMkHom A a₂ * topAlgMkHom A a₁) (topMk A M m) =
      topActTopAlg A M (topAlgMkHom A a₁) (topActTopAlg A M (topAlgMkHom A a₂) (topMk A M m))
    rw [← map_mul]
    change topMk A M (op (a₂ * a₁) • m) = topMk A M (op a₁ • (op a₂ • m))
    rw [op_mul, mul_smul]
  smul_zero s := (topActTopAlg A M (unop s)).map_zero
  smul_add s x y := (topActTopAlg A M (unop s)).map_add x y
  add_smul s₁ s₂ x := by
    change topActTopAlg A M (unop s₁ + unop s₂) x =
      topActTopAlg A M (unop s₁) x + topActTopAlg A M (unop s₂) x
    rw [map_add, AddMonoidHom.add_apply]
  zero_smul x := by
    change topActTopAlg A M 0 x = 0
    rw [map_zero, AddMonoidHom.zero_apply]

instance instModuleTopModTrivExtOp (A : Type u) [Ring A] (M : Type v)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    Module (TrivExtTopAlg A)ᵐᵒᵖ (TopMod A M) :=
  Module.compHom (TopMod A M) (trivExtTopAlgFstHom A).op

lemma topMk_smul_mk (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (a : A) (m : M) :
    (op (topAlgMkHom A a) : (TopAlg A)ᵐᵒᵖ) • topMk A M m = topMk A M (op a • m) :=
  rfl

@[simp]
lemma topMk_smul_trivExt (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (b : TrivExtTopAlg A) (x : TopMod A M) :
    (op b : (TrivExtTopAlg A)ᵐᵒᵖ) • x = (op b.fst : (TopAlg A)ᵐᵒᵖ) • x :=
  rfl

/-- Functorial action `topMap A α : TopMod A M₁ →ₗ[(TopAlg A)ᵐᵒᵖ] TopMod A M₂` of a right
`A`-linear map `α : M₁ →ₗ[Aᵐᵒᵖ] M₂`. -/
def topMap (A : Type u) [Ring A] {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Aᵐᵒᵖ M₂]
    (α : M₁ →ₗ[Aᵐᵒᵖ] M₂) :
    TopMod A M₁ →ₗ[(TopAlg A)ᵐᵒᵖ] TopMod A M₂ where
  toFun x := ⟨Submodule.mapQ (radSubmod A M₁) (radSubmod A M₂) α (by
    rw [radSubmod, radSubmod, Submodule.span_le]
    rintro _ ⟨r, hr, m, rfl⟩
    change α (op r • m) ∈ Submodule.span Aᵐᵒᵖ _
    rw [map_smul]
    exact Submodule.subset_span ⟨r, hr, α m, rfl⟩) x.toQuot⟩
  map_add' x y := congr_arg TopMod.ofQuot ((Submodule.mapQ _ _ _ _).map_add x.toQuot y.toQuot)
  map_smul' s x := by
    obtain ⟨a, ha⟩ := topAlgMkHom_surjective A (unop s)
    have hs : s = op (topAlgMkHom A a) := unop_injective ha.symm
    obtain ⟨m, rfl⟩ := topMk_surjective A M₁ x
    rw [hs]
    change topMk A M₂ (α (op a • m)) = topMk A M₂ (op a • α m)
    rw [map_smul]

/-- `topMap` viewed as a `(TrivExtTopAlg A)ᵐᵒᵖ`-linear map. -/
def topMapTrivExt (A : Type u) [Ring A] {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Aᵐᵒᵖ M₂]
    (α : M₁ →ₗ[Aᵐᵒᵖ] M₂) :
    TopMod A M₁ →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] TopMod A M₂ where
  toFun := topMap A α
  map_add' := (topMap A α).map_add'
  map_smul' b x := (topMap A α).map_smul' (op (unop b).fst) x

@[simp]
lemma topMap_apply_topMk (A : Type u) [Ring A] {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Aᵐᵒᵖ M₂]
    (α : M₁ →ₗ[Aᵐᵒᵖ] M₂) (m : M₁) :
    topMap A α (topMk A M₁ m) = topMk A M₂ (α m) :=
  rfl

@[simp]
lemma topMapTrivExt_apply_topMk (A : Type u) [Ring A] {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Aᵐᵒᵖ M₂]
    (α : M₁ →ₗ[Aᵐᵒᵖ] M₂) (m : M₁) :
    topMapTrivExt A α (topMk A M₁ m) = topMk A M₂ (α m) :=
  rfl

/-- Surjectivity of `topMap A α` whenever `α` is surjective. -/
lemma topMap_surjective (A : Type u) [Ring A] {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Aᵐᵒᵖ M₂]
    {α : M₁ →ₗ[Aᵐᵒᵖ] M₂} (hα : Function.Surjective α) :
    Function.Surjective (topMap A α) := by
  intro y
  obtain ⟨m₂, rfl⟩ := topMk_surjective A M₂ y
  obtain ⟨m₁, rfl⟩ := hα m₂
  exact ⟨topMk A M₁ m₁, rfl⟩

/-- Over a semiprimary ring `A`, `Module.jacobson Aᵐᵒᵖ P ≤ radSubmod A P` for any right `A`-module
`P`. -/
theorem jacobson_le_radSubmod (A : Type u) [Ring A] [IsSemiprimaryRing A]
    (P : Type v) [AddCommGroup P] [Module Aᵐᵒᵖ P] :
    Module.jacobson Aᵐᵒᵖ P ≤ radSubmod A P := by
  have hS_ss : IsSemisimpleRing (TopAlg A) := inferInstance
  have hSop_ss : IsSemisimpleRing (TopAlg A)ᵐᵒᵖ := isSemisimpleRing_mulOpposite_iff.mpr hS_ss
  have _ : IsSemisimpleModule (TopAlg A)ᵐᵒᵖ (TopMod A P) :=
    IsSemisimpleRing.isSemisimpleModule
  let f : P →ₛₗ[(topAlgMkHom A).op] TopMod A P :=
    { toFun := topMk A P
      map_add' := (topMk A P).map_add'
      map_smul' := fun _ _ ↦ rfl }
  have _ : RingHomSurjective (topAlgMkHom A).op :=
    ⟨fun s ↦ by
      obtain ⟨a, ha⟩ := topAlgMkHom_surjective A (unop s)
      exact ⟨op a, unop_injective ha⟩⟩
  have hle : Module.jacobson Aᵐᵒᵖ P ≤ LinearMap.ker f :=
    IsSemisimpleModule.jacobson_le_ker (f := f)
  have hker : LinearMap.ker f = radSubmod A P := by
    ext m
    simp only [LinearMap.mem_ker, f]
    exact topMk_eq_zero_iff A P m
  rwa [hker] at hle

/-- Over a semiprimary ring `A`, `topMap A (syzygy1Subtype Aᵐᵒᵖ M) = 0`. -/
theorem topMap_syzygy1Subtype_eq_zero (A : Type u) [Ring A] [IsSemiprimaryRing A]
    [IsSemiprimaryRing Aᵐᵒᵖ] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    topMap A (syzygy1Subtype Aᵐᵒᵖ M) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.zero_apply]
  obtain ⟨z, rfl⟩ := topMk_surjective A (syzygy1 Aᵐᵒᵖ M) x
  change topMk A (projCoverMod Aᵐᵒᵖ M) z.1 = 0
  rw [topMk_eq_zero_iff]
  have hz_ker : z.1 ∈ LinearMap.ker (projCoverMap Aᵐᵒᵖ M) := z.2
  have hle : LinearMap.ker (projCoverMap Aᵐᵒᵖ M) ≤
      Module.jacobson Aᵐᵒᵖ (projCoverMod Aᵐᵒᵖ M) :=
    (isProjectiveCover_projCoverMap Aᵐᵒᵖ M).ker_le_jacobson
  exact jacobson_le_radSubmod A (projCoverMod Aᵐᵒᵖ M) (hle hz_ker)

end TopMod

/-! ### 2. Right `Λ`-Modules `(M_A, N_B, f)` -/

section TriangularMod

/-- Right `Λ`-module `(M_A, N_B, f)` over `Λ = [[A, S̄], [0, B]]`, where `f : M ⊗_A S̄ →ₗ[Bᵐᵒᵖ] N`.
-/
@[ext]
structure TriangularMod (A : Type u) [Ring A] (M : Type v) (N : Type w)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N]
    (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N) : Type (max v w) where
  /-- First component in `M`. -/
  fst : M
  /-- Second component in `N`. -/
  snd : N

section BasicInstances

variable {A : Type u} [Ring A] {M : Type v} {N : Type w}
  [AddCommGroup M] [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N]
  {f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N}

instance instZeroTriangularMod : Zero (TriangularMod A M N f) := ⟨⟨0, 0⟩⟩

instance instAddTriangularMod : Add (TriangularMod A M N f) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

instance instNegTriangularMod : Neg (TriangularMod A M N f) :=
  ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

instance instSubTriangularMod : Sub (TriangularMod A M N f) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

instance instAddCommGroupTriangularMod : AddCommGroup (TriangularMod A M N f) where
  add_assoc x y z := by apply TriangularMod.ext <;> exact add_assoc _ _ _
  zero_add x := by apply TriangularMod.ext <;> exact zero_add _
  add_zero x := by apply TriangularMod.ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply TriangularMod.ext <;> exact neg_add_cancel _
  sub_eq_add_neg x y := by apply TriangularMod.ext <;> exact sub_eq_add_neg _ _
  add_comm x y := by apply TriangularMod.ext <;> exact add_comm _ _

instance instModuleTriangularMod :
    Module (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f) where
  smul r x :=
    ⟨op (unop r).fst • x.fst,
     f ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M x.fst) + op (unop r).snd • x.snd⟩
  one_smul x := by
    apply TriangularMod.ext
    · change op (1 : A) • x.fst = x.fst
      rw [op_one, one_smul]
    · change f ((op (0 : TopAlg A) : (TopAlg A)ᵐᵒᵖ) • topMk A M x.fst) +
        op (1 : TrivExtTopAlg A) • x.snd = x.snd
      rw [op_zero, zero_smul, map_zero, zero_add, op_one, one_smul]
  mul_smul r₁ r₂ x := by
    apply TriangularMod.ext
    · have ha : (unop (r₁ * r₂)).fst = (unop r₂).fst * (unop r₁).fst := rfl
      change op (unop (r₁ * r₂)).fst • x.fst = op (unop r₁).fst • (op (unop r₂).fst • x.fst)
      rw [ha, op_mul, mul_smul]
    · have hm : (unop (r₁ * r₂)).offDiag =
          topAlgMkHom A (unop r₂).fst * (unop r₁).offDiag +
            (unop r₂).offDiag * (unop r₁).snd.fst := rfl
      have hb : (unop (r₁ * r₂)).snd = (unop r₂).snd * (unop r₁).snd := rfl
      change f ((op (unop (r₁ * r₂)).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M x.fst) +
        op (unop (r₁ * r₂)).snd • x.snd =
        f ((op (unop r₁).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M (op (unop r₂).fst • x.fst)) +
        op (unop r₁).snd • (f ((op (unop r₂).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M x.fst) +
          op (unop r₂).snd • x.snd)
      rw [hm, hb, op_add, add_smul, map_add, op_mul, mul_smul, ← topMk_smul_mk,
        op_mul, mul_smul, ← topMk_smul_trivExt, f.map_smul (op (unop r₁).snd),
        op_mul, mul_smul, smul_add]
      abel
  smul_zero r := by
    apply TriangularMod.ext
    · exact smul_zero _
    · change f ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M 0) +
        op (unop r).snd • (0 : N) = 0
      rw [map_zero, smul_zero, map_zero, smul_zero, add_zero]
  smul_add r x y := by
    apply TriangularMod.ext
    · exact smul_add _ _ _
    · change f ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M (x.fst + y.fst)) +
        op (unop r).snd • (x.snd + y.snd) =
        (f ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M x.fst) +
          op (unop r).snd • x.snd) +
        (f ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M y.fst) +
          op (unop r).snd • y.snd)
      rw [map_add, smul_add, map_add, smul_add]
      abel
  add_smul r₁ r₂ x := by
    apply TriangularMod.ext
    · change op ((unop r₁).fst + (unop r₂).fst) • x.fst =
        op (unop r₁).fst • x.fst + op (unop r₂).fst • x.fst
      rw [op_add, add_smul]
    · change f ((op ((unop r₁).offDiag + (unop r₂).offDiag) : (TopAlg A)ᵐᵒᵖ) •
          topMk A M x.fst) +
        op ((unop r₁).snd + (unop r₂).snd) • x.snd =
        (f ((op (unop r₁).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M x.fst) +
          op (unop r₁).snd • x.snd) +
        (f ((op (unop r₂).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M x.fst) +
          op (unop r₂).snd • x.snd)
      rw [op_add, add_smul, map_add, op_add, add_smul]
      abel
  zero_smul x := by
    apply TriangularMod.ext
    · change op (0 : A) • x.fst = 0
      rw [op_zero, zero_smul]
    · change f ((op (0 : TopAlg A) : (TopAlg A)ᵐᵒᵖ) • topMk A M x.fst) +
        op (0 : TrivExtTopAlg A) • x.snd = 0
      rw [op_zero, zero_smul, map_zero, op_zero, zero_smul, add_zero]

end BasicInstances

/-- Morphism `(α, β) : (M₁, N₁, f₁) →ₗ[Λᵐᵒᵖ] (M₂, N₂, f₂)` satisfying `β ∘ f₁ = f₂ ∘ (α ⊗ 1)`. -/
def triangularHom (A : Type u) [Ring A]
    {M₁ : Type v} {N₁ : Type w} {M₂ : Type t} {N₂ : Type*}
    [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁] [AddCommGroup N₁] [Module (TrivExtTopAlg A)ᵐᵒᵖ N₁]
    [AddCommGroup M₂] [Module Aᵐᵒᵖ M₂] [AddCommGroup N₂] [Module (TrivExtTopAlg A)ᵐᵒᵖ N₂]
    {f₁ : TopMod A M₁ →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N₁}
    {f₂ : TopMod A M₂ →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N₂}
    (α : M₁ →ₗ[Aᵐᵒᵖ] M₂) (β : N₁ →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N₂)
    (hcomm : β.comp f₁ = f₂.comp (topMapTrivExt A α)) :
    TriangularMod A M₁ N₁ f₁ →ₗ[(TriangularExtAlg A)ᵐᵒᵖ] TriangularMod A M₂ N₂ f₂ where
  toFun x := ⟨α x.fst, β x.snd⟩
  map_add' x y := by apply TriangularMod.ext <;> exact map_add _ _ _
  map_smul' r x := by
    apply TriangularMod.ext
    · exact map_smul α (op (unop r).fst) x.fst
    · change β (f₁ ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M₁ x.fst) +
        op (unop r).snd • x.snd) =
        f₂ ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M₂ (α x.fst)) +
        op (unop r).snd • β x.snd
      rw [map_add, β.map_smul (op (unop r).snd) x.snd]
      congr 1
      have hc :=
        LinearMap.congr_fun hcomm ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M₁ x.fst)
      change β (f₁ ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M₁ x.fst)) =
        f₂ (topMapTrivExt A α ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M₁ x.fst)) at hc
      have h1 : (op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M₁ x.fst =
          (op (TrivExtTopAlg.inl (unop r).offDiag) : (TrivExtTopAlg A)ᵐᵒᵖ) •
            topMk A M₁ x.fst :=
        rfl
      have h2 : (op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M₂ (α x.fst) =
          (op (TrivExtTopAlg.inl (unop r).offDiag) : (TrivExtTopAlg A)ᵐᵒᵖ) •
            topMk A M₂ (α x.fst) :=
        rfl
      rw [h1] at hc ⊢
      rw [h2, hc, (topMapTrivExt A α).map_smul]
      rfl

/-- The embedded right `Λ`-module `(M_A, 0, 0)`. -/
abbrev zeroRightMod (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    Type (max u v) :=
  TriangularMod A M PUnit.{u + 1} 0

/-- The embedded right `Λ`-module `(0, N_B, 0)`. -/
abbrev zeroLeftMod (A : Type u) [Ring A] (N : Type w)
    [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N] :
    Type (max u w) :=
  TriangularMod A PUnit.{u + 1} N 0

/-- The projective right `Λ`-module `(P, P ⊗_A S̄, 1)` associated to a right `A`-module `P`. -/
abbrev projTriangularMod (A : Type u) [Ring A] (P : Type v) [AddCommGroup P] [Module Aᵐᵒᵖ P] :
    Type v :=
  TriangularMod A P (TopMod A P) LinearMap.id

/-- If `M` is finitely generated over `Aᵐᵒᵖ` and `N` is finitely generated over `Bᵐᵒᵖ`, then
`(M, N, f)` is finitely generated over `Λᵐᵒᵖ`. -/
theorem moduleFinite_triangularMod (A : Type u) [Ring A]
    (M : Type v) (N : Type w) [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]
    [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N] [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ N]
    (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N) :
    Module.Finite (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f) := by
  classical
  obtain ⟨sM, hsM⟩ := (Module.finite_def (R := Aᵐᵒᵖ) (M := M)).mp ‹Module.Finite Aᵐᵒᵖ M›
  obtain ⟨sN, hsN⟩ :=
    (Module.finite_def (R := (TrivExtTopAlg A)ᵐᵒᵖ) (M := N)).mp
      ‹Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ N›
  let gens : Finset (TriangularMod A M N f) :=
    sM.image (fun m : M ↦ (⟨m, 0⟩ : TriangularMod A M N f)) ∪
    sN.image (fun n : N ↦ (⟨0, n⟩ : TriangularMod A M N f))
  refine ⟨⟨gens, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have hx1 : x.fst ∈ Submodule.span Aᵐᵒᵖ (sM : Set M) := by
    rw [hsM]; exact Submodule.mem_top
  have hx2 : x.snd ∈ Submodule.span (TrivExtTopAlg A)ᵐᵒᵖ (sN : Set N) := by
    rw [hsN]; exact Submodule.mem_top
  have h1 : (⟨x.fst, 0⟩ : TriangularMod A M N f) ∈ Submodule.span (TriangularExtAlg A)ᵐᵒᵖ
      (gens : Set (TriangularMod A M N f)) := by
    generalize x.fst = x₁ at hx1 ⊢
    induction hx1 using Submodule.span_induction with
    | mem u hu =>
      refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ ?_))
      exact Finset.mem_image.mpr ⟨u, Finset.mem_coe.mp hu, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      have heq : (⟨u + v, 0⟩ : TriangularMod A M N f) = ⟨u, 0⟩ + ⟨v, 0⟩ := by
        apply TriangularMod.ext
        · rfl
        · exact (add_zero (0 : N)).symm
      rw [heq]; exact Submodule.add_mem _ hu hv
    | smul a u _ hu =>
      have heq : (⟨a • u, 0⟩ : TriangularMod A M N f) =
          op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) • (⟨u, 0⟩ : TriangularMod A M N f) := by
        apply TriangularMod.ext
        · rfl
        · change (0 : N) = f ((op (0 : TopAlg A) : (TopAlg A)ᵐᵒᵖ) • topMk A M u) +
            op (0 : TrivExtTopAlg A) • (0 : N)
          rw [op_zero, zero_smul, map_zero, smul_zero, add_zero]
      rw [heq]; exact Submodule.smul_mem _ _ hu
  have h2 : (⟨0, x.snd⟩ : TriangularMod A M N f) ∈ Submodule.span (TriangularExtAlg A)ᵐᵒᵖ
      (gens : Set (TriangularMod A M N f)) := by
    generalize x.snd = x₂ at hx2 ⊢
    induction hx2 using Submodule.span_induction with
    | mem v hv =>
      refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ ?_))
      exact Finset.mem_image.mpr ⟨v, Finset.mem_coe.mp hv, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      have heq : (⟨0, u + v⟩ : TriangularMod A M N f) = ⟨0, u⟩ + ⟨0, v⟩ := by
        apply TriangularMod.ext
        · exact (add_zero (0 : M)).symm
        · rfl
      rw [heq]; exact Submodule.add_mem _ hu hv
    | smul b v _ hv =>
      have heq : (⟨0, b • v⟩ : TriangularMod A M N f) =
          op (⟨0, 0, unop b⟩ : TriangularExtAlg A) • (⟨0, v⟩ : TriangularMod A M N f) := by
        apply TriangularMod.ext
        · change (0 : M) = op (0 : A) • (0 : M); rw [smul_zero]
        · change b • v = f ((op (0 : TopAlg A) : (TopAlg A)ᵐᵒᵖ) • topMk A M 0) + b • v
          rw [map_zero, smul_zero, map_zero, zero_add]
      rw [heq]; exact Submodule.smul_mem _ _ hv
  have hsum : x = (⟨x.fst, 0⟩ : TriangularMod A M N f) + ⟨0, x.snd⟩ := by
    apply TriangularMod.ext
    · exact (add_zero x.fst).symm
    · exact (zero_add x.snd).symm
  rw [hsum]
  exact Submodule.add_mem _ h1 h2

end TriangularMod

end Papers.arxiv_2406_00253
