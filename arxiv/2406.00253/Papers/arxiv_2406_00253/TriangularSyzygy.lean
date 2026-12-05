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

public import Papers.arxiv_2406_00253.TriangularModules

import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.Algebra.Module.ProjectiveCover.Basic

/-!
# Idempotent Decomposition and Syzygies over `Λ = [[A, S̄], [0, B]]` (Lemma 3.1)

This module formalizes the Auslander–Reiten–Smalø Peirce decomposition of right `Λ`-modules and
Lemma 3.1 (`lem:SES in mod lambda and A`) of Ruoyu Guo's *Symmetry of Derived Delooping Level*
(`arXiv:2406.00253v2`), together with the infinite deloopability of embedded right `B`-modules
`(0, Z, 0)` over `Λ`.

## Main results

* `modE1`, `modE2`, `structMapOfRightMod`, `equivTriangularMod`: every right `Λ`-module `X` is
  `Λᵐᵒᵖ`-linearly equivalent to `(X e₁, X e₂, f_X)`.
* `projective_projTriangularMod`, `projective_zeroLeftMod`: `(P, P ⊗_A S̄, 1)` and `(0, Q, 0)` are
  projective right `Λ`-modules whenever `P` (resp. `Q`) is projective over `Aᵐᵒᵖ` (resp. `Bᵐᵒᵖ`).
* `shortExact_first_of_shortExact_triangularMod`: Lemma 3.1(1) (`lem:SES in mod lambda and A` (1)).
* `shortExact_syzygy1_triangularMod`, `exists_syzygy1_triangularMod_decomposition`,
  `exists_syzygy_triangularMod_decomposition`: Lemma 3.1(2) (`lem:SES in mod lambda and A` (2))
  (including the explicit short exact sequence with projective `Q` and `Z ∈ add(B ⊕ top B)`),
  the stable `Ω¹` decomposition, and its iterated syzygy consequence.
* `isInfinitelyDeloopable_zeroLeftMod`: every embedded finitely generated right `B`-module
  `(0, Z, 0)` is infinitely deloopable over `Λ`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open MulOpposite

universe u v w t

/-! ### 1. Idempotent Decomposition of Arbitrary Right `Λ`-Modules -/

section IdempotentDecomp

/-- First Peirce component `X e₁` of a right `Λ`-module `X` as an additive subgroup of `X`. -/
def modE1 (A : Type u) [Ring A] (X : Type v) [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    AddSubgroup X where
  carrier := { x | ∃ y : X, x = op (⟨1, 0, 0⟩ : TriangularExtAlg A) • y }
  add_mem' := fun {x₁ x₂} ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦
    ⟨y₁ + y₂, by rw [hy₁, hy₂, smul_add]⟩
  zero_mem' := ⟨0, (smul_zero _).symm⟩
  neg_mem' := fun {x} ⟨y, hy⟩ ↦ ⟨-y, by rw [hy, smul_neg]⟩

instance instSMulModE1 (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    SMul Aᵐᵒᵖ (modE1 A X) where
  smul a x := ⟨op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) • x.1,
    ⟨op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) • x.1, by
      rw [← mul_smul]
      congr 1
      apply unop_injective
      apply FormalTriangular.ext <;> simp⟩⟩

@[simp] private lemma coe_smul_modE1 (A : Type u) [Ring A] {X : Type v}
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] (a : Aᵐᵒᵖ) (x : modE1 A X) :
    ((a • x : modE1 A X) : X) = op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) • (x : X) := rfl

instance instMulActionModE1 (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    MulAction Aᵐᵒᵖ (modE1 A X) where
  one_smul := fun ⟨_, y, rfl⟩ ↦ Subtype.ext (by
    rw [coe_smul_modE1]
    change op (⟨1, 0, 0⟩ : TriangularExtAlg A) • (op (⟨1, 0, 0⟩ : TriangularExtAlg A) • y) =
      op (⟨1, 0, 0⟩ : TriangularExtAlg A) • y
    rw [← mul_smul, ← op_mul, FormalTriangular.mk_idemLeft,
      FormalTriangular.idemLeft_mul_idemLeft])
  mul_smul a₁ a₂ x := Subtype.ext (by
    rw [coe_smul_modE1, coe_smul_modE1, coe_smul_modE1, ← mul_smul]
    congr 1
    apply unop_injective
    apply FormalTriangular.ext <;> simp)

instance instDistribMulActionModE1 (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    DistribMulAction Aᵐᵒᵖ (modE1 A X) where
  smul_zero a := Subtype.ext (by rw [coe_smul_modE1, ZeroMemClass.coe_zero, smul_zero])
  smul_add a x y := Subtype.ext (by
    rw [coe_smul_modE1, AddSubgroup.coe_add, AddSubgroup.coe_add,
      coe_smul_modE1, coe_smul_modE1, smul_add])

instance instModuleModE1 (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    Module Aᵐᵒᵖ (modE1 A X) where
  add_smul a₁ a₂ x := Subtype.ext (by
    rw [coe_smul_modE1, AddSubgroup.coe_add, coe_smul_modE1, coe_smul_modE1,
      ← Module.add_smul (R := (TriangularExtAlg A)ᵐᵒᵖ)]
    congr 1
    apply unop_injective
    apply FormalTriangular.ext <;> simp)
  zero_smul x := Subtype.ext (by
    rw [coe_smul_modE1, ZeroMemClass.coe_zero]
    exact zero_smul (TriangularExtAlg A)ᵐᵒᵖ x.1)

/-- Canonical projection `x ↦ x e₁` into the first Peirce component `X e₁`. -/
def mkModE1 (A : Type u) [Ring A] {X : Type v}
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] (x : X) : modE1 A X :=
  ⟨op (⟨1, 0, 0⟩ : TriangularExtAlg A) • x, ⟨x, rfl⟩⟩

@[simp] private lemma coe_mkModE1 (A : Type u) [Ring A] {X : Type v}
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] (x : X) :
    ((mkModE1 A x : modE1 A X) : X) = op (⟨1, 0, 0⟩ : TriangularExtAlg A) • x := rfl

/-- Second Peirce component `X e₂` of a right `Λ`-module `X` as an additive subgroup of `X`. -/
def modE2 (A : Type u) [Ring A] (X : Type v) [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    AddSubgroup X where
  carrier := { x | ∃ y : X, x = op (⟨0, 0, 1⟩ : TriangularExtAlg A) • y }
  add_mem' := fun {x₁ x₂} ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦
    ⟨y₁ + y₂, by rw [hy₁, hy₂, smul_add]⟩
  zero_mem' := ⟨0, (smul_zero _).symm⟩
  neg_mem' := fun {x} ⟨y, hy⟩ ↦ ⟨-y, by rw [hy, smul_neg]⟩

instance instSMulModE2 (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    SMul (TrivExtTopAlg A)ᵐᵒᵖ (modE2 A X) where
  smul b x := ⟨op (⟨0, 0, unop b⟩ : TriangularExtAlg A) • x.1,
    ⟨op (⟨0, 0, unop b⟩ : TriangularExtAlg A) • x.1, by
      rw [← mul_smul]
      congr 1
      apply unop_injective
      apply FormalTriangular.ext <;> simp⟩⟩

@[simp] private lemma coe_smul_modE2 (A : Type u) [Ring A] {X : Type v}
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] (b : (TrivExtTopAlg A)ᵐᵒᵖ) (x : modE2 A X) :
    ((b • x : modE2 A X) : X) = op (⟨0, 0, unop b⟩ : TriangularExtAlg A) • (x : X) := rfl

instance instMulActionModE2 (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    MulAction (TrivExtTopAlg A)ᵐᵒᵖ (modE2 A X) where
  one_smul := fun ⟨_, y, rfl⟩ ↦ Subtype.ext (by
    rw [coe_smul_modE2]
    change op (⟨0, 0, 1⟩ : TriangularExtAlg A) • (op (⟨0, 0, 1⟩ : TriangularExtAlg A) • y) =
      op (⟨0, 0, 1⟩ : TriangularExtAlg A) • y
    rw [← mul_smul, ← op_mul, FormalTriangular.mk_idemRight,
      FormalTriangular.idemRight_mul_idemRight])
  mul_smul b₁ b₂ x := Subtype.ext (by
    rw [coe_smul_modE2, coe_smul_modE2, coe_smul_modE2, ← mul_smul]
    congr 1
    apply unop_injective
    apply FormalTriangular.ext <;> simp)

instance instDistribMulActionModE2 (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    DistribMulAction (TrivExtTopAlg A)ᵐᵒᵖ (modE2 A X) where
  smul_zero b := Subtype.ext (by rw [coe_smul_modE2, ZeroMemClass.coe_zero, smul_zero])
  smul_add b x y := Subtype.ext (by
    rw [coe_smul_modE2, AddSubgroup.coe_add, AddSubgroup.coe_add,
      coe_smul_modE2, coe_smul_modE2, smul_add])

instance instModuleModE2 (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    Module (TrivExtTopAlg A)ᵐᵒᵖ (modE2 A X) where
  add_smul b₁ b₂ x := Subtype.ext (by
    rw [coe_smul_modE2, AddSubgroup.coe_add, coe_smul_modE2, coe_smul_modE2,
      ← Module.add_smul (R := (TriangularExtAlg A)ᵐᵒᵖ)]
    congr 1
    apply unop_injective
    apply FormalTriangular.ext <;> simp)
  zero_smul x := Subtype.ext (by
    rw [coe_smul_modE2, ZeroMemClass.coe_zero]
    exact zero_smul (TriangularExtAlg A)ᵐᵒᵖ x.1)

/-- Canonical projection `x ↦ x e₂` into the second Peirce component `X e₂`. -/
def mkModE2 (A : Type u) [Ring A] {X : Type v}
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] (x : X) : modE2 A X :=
  ⟨op (⟨0, 0, 1⟩ : TriangularExtAlg A) • x, ⟨x, rfl⟩⟩

@[simp] private lemma coe_mkModE2 (A : Type u) [Ring A] {X : Type v}
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] (x : X) :
    ((mkModE2 A x : modE2 A X) : X) = op (⟨0, 0, 1⟩ : TriangularExtAlg A) • x := rfl

private lemma radSubmod_toAddSubgroup_le (A : Type u) [Ring A] (M : Type v)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    (radSubmod A M).toAddSubgroup ≤
      AddSubgroup.closure
        { x : M | ∃ (r : A) (_ : r ∈ Ring.jacobson A) (m : M), x = op r • m } := by
  let S : Set M := { x : M | ∃ (r : A) (_ : r ∈ Ring.jacobson A) (m : M), x = op r • m }
  let N : Submodule Aᵐᵒᵖ M :=
    { carrier := AddSubgroup.closure S
      add_mem' := fun ha hb ↦ AddSubgroup.add_mem _ ha hb
      zero_mem' := AddSubgroup.zero_mem _
      smul_mem' := fun a {x} hx ↦ by
        induction hx using AddSubgroup.closure_induction with
        | mem u hu =>
          rcases hu with ⟨r, hr, m, rfl⟩
          refine AddSubgroup.subset_closure
            ⟨r * unop a, Ideal.mul_mem_right (unop a) (Ring.jacobson A) hr, m, ?_⟩
          change op (unop a) • (op r • m) = op (r * unop a) • m
          rw [← mul_smul, ← op_mul]
        | zero =>
          rw [smul_zero]
          exact AddSubgroup.zero_mem _
        | neg u _ hu =>
          rw [smul_neg]
          exact AddSubgroup.neg_mem _ hu
        | add u v _ _ hu hv =>
          rw [smul_add]
          exact AddSubgroup.add_mem _ hu hv }
  have hle : Submodule.span Aᵐᵒᵖ S ≤ N :=
    Submodule.span_le.mpr fun x hx ↦ AddSubgroup.subset_closure hx
  exact hle

/-- Structure homomorphism `f_X : X e₁ ⊗_A S̄ →ₗ[Bᵐᵒᵖ] X e₂` of a right `Λ`-module `X`. -/
def structMapOfRightMod (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    TopMod A (modE1 A X) →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] modE2 A X where
  toFun x := QuotientAddGroup.lift (radSubmod A (modE1 A X)).toAddSubgroup
    { toFun := fun m ↦ ⟨op (⟨0, 1, 0⟩ : TriangularExtAlg A) • (m : X),
        ⟨op (⟨0, 1, 0⟩ : TriangularExtAlg A) • (m : X), by
          rw [← mul_smul]
          congr 1
          apply unop_injective
          apply FormalTriangular.ext <;> simp⟩⟩
      map_zero' := Subtype.ext (smul_zero _)
      map_add' := fun m₁ m₂ ↦ Subtype.ext (smul_add _ _ _) }
    (fun m hm ↦ by
      have hm' := radSubmod_toAddSubgroup_le A (modE1 A X) hm
      clear hm
      induction hm' using AddSubgroup.closure_induction with
      | mem u hu =>
        rcases hu with ⟨r, hr, m₀, rfl⟩
        rw [AddMonoidHom.mem_ker]
        apply Subtype.ext
        change op (⟨0, 1, 0⟩ : TriangularExtAlg A) • ((op r • m₀ : modE1 A X) : X) = 0
        rw [coe_smul_modE1, ← mul_smul]
        have hzero : op (⟨0, 1, 0⟩ : TriangularExtAlg A) * op ⟨unop (op r), 0, 0⟩ =
            (0 : (TriangularExtAlg A)ᵐᵒᵖ) := by
          apply unop_injective
          apply FormalTriangular.ext
          · simp
          · simp [(topAlgMkHom_eq_zero_iff A).mpr hr]
          · simp
        rw [hzero, zero_smul]
      | zero => exact AddSubgroup.zero_mem _
      | neg u _ hu => exact AddSubgroup.neg_mem _ hu
      | add u v _ _ hu hv => exact AddSubgroup.add_mem _ hu hv)
    x.toQuot
  map_add' x y := by
    obtain ⟨m₁, rfl⟩ := topMk_surjective A (modE1 A X) x
    obtain ⟨m₂, rfl⟩ := topMk_surjective A (modE1 A X) y
    apply Subtype.ext
    exact smul_add _ _ _
  map_smul' b x := by
    obtain ⟨m, rfl⟩ := topMk_surjective A (modE1 A X) x
    obtain ⟨a, ha⟩ := topAlgMkHom_surjective A (unop b).fst
    have h1 : (b • topMk A (modE1 A X) m) = topMk A (modE1 A X) (op a • m) := by
      change (op (unop b).fst : (TopAlg A)ᵐᵒᵖ) • topMk A (modE1 A X) m = _
      rw [← ha, topMk_smul_mk]
    rw [RingHom.id_apply]
    change QuotientAddGroup.lift (radSubmod A (modE1 A X)).toAddSubgroup _ _
        (b • topMk A (modE1 A X) m).toQuot =
      b • QuotientAddGroup.lift (radSubmod A (modE1 A X)).toAddSubgroup _ _
        (topMk A (modE1 A X) m).toQuot
    rw [h1]
    apply Subtype.ext
    change op (⟨0, 1, 0⟩ : TriangularExtAlg A) • ((op a • m : modE1 A X) : X) =
      ((b • (⟨op (⟨0, 1, 0⟩ : TriangularExtAlg A) • (m : X), _⟩ : modE2 A X) : modE2 A X) : X)
    rw [coe_smul_modE2, coe_smul_modE1, ← mul_smul, ← mul_smul]
    congr 1
    apply unop_injective
    apply FormalTriangular.ext
    · simp
    · simp [ha]
    · simp

/-- Auslander–Reiten–Smalø equivalence `X ≃ₗ[Λᵐᵒᵖ] (X e₁, X e₂, f_X)` for every right
`Λ`-module `X`. -/
def equivTriangularMod (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X] :
    X ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
      TriangularMod A (modE1 A X) (modE2 A X) (structMapOfRightMod A X) where
  toFun x := ⟨mkModE1 A x, mkModE2 A x⟩
  invFun p := (p.fst : X) + (p.snd : X)
  left_inv x := by
    change op (⟨1, 0, 0⟩ : TriangularExtAlg A) • x + op (⟨0, 0, 1⟩ : TriangularExtAlg A) • x = x
    rw [← add_smul, ← MulOpposite.op_add, FormalTriangular.mk_idemLeft,
      FormalTriangular.mk_idemRight, FormalTriangular.idemLeft_add_idemRight,
      MulOpposite.op_one, one_smul]
  right_inv p := by
    rcases p with ⟨⟨m, y₁, rfl⟩, ⟨n, y₂, rfl⟩⟩
    apply TriangularMod.ext
    · apply Subtype.ext
      change op (⟨1, 0, 0⟩ : TriangularExtAlg A) •
        (op (⟨1, 0, 0⟩ : TriangularExtAlg A) • y₁ +
          op (⟨0, 0, 1⟩ : TriangularExtAlg A) • y₂) =
        op (⟨1, 0, 0⟩ : TriangularExtAlg A) • y₁
      rw [smul_add, ← mul_smul, ← mul_smul, ← op_mul, ← op_mul,
        FormalTriangular.mk_idemLeft, FormalTriangular.mk_idemRight,
        FormalTriangular.idemLeft_mul_idemLeft, FormalTriangular.idemRight_mul_idemLeft,
        op_zero, zero_smul, add_zero]
    · apply Subtype.ext
      change op (⟨0, 0, 1⟩ : TriangularExtAlg A) •
        (op (⟨1, 0, 0⟩ : TriangularExtAlg A) • y₁ +
          op (⟨0, 0, 1⟩ : TriangularExtAlg A) • y₂) =
        op (⟨0, 0, 1⟩ : TriangularExtAlg A) • y₂
      rw [smul_add, ← mul_smul, ← mul_smul, ← op_mul, ← op_mul,
        FormalTriangular.mk_idemLeft, FormalTriangular.mk_idemRight,
        FormalTriangular.idemLeft_mul_idemRight, FormalTriangular.idemRight_mul_idemRight,
        op_zero, zero_smul, zero_add]
  map_add' x y := by
    apply TriangularMod.ext <;> apply Subtype.ext <;> exact smul_add _ _ _
  map_smul' r x := by
    rw [RingHom.id_apply]
    obtain ⟨a, ha⟩ := topAlgMkHom_surjective A (unop r).offDiag
    have hsm : ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A (modE1 A X) (mkModE1 A x)) =
        topMk A (modE1 A X) (op a • mkModE1 A x) := by
      rw [← ha, topMk_smul_mk]
    apply TriangularMod.ext
    · apply Subtype.ext
      change ((mkModE1 A (r • x) : modE1 A X) : X) =
        ((op (unop r).fst • mkModE1 A x : modE1 A X) : X)
      rw [coe_mkModE1, coe_smul_modE1, coe_mkModE1, ← mul_smul, ← mul_smul]
      congr 1
      apply unop_injective
      apply FormalTriangular.ext <;> simp
    · apply Subtype.ext
      change ((mkModE2 A (r • x) : modE2 A X) : X) =
        ((structMapOfRightMod A X
          ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A (modE1 A X) (mkModE1 A x)) +
          op (unop r).snd • mkModE2 A x : modE2 A X) : X)
      rw [hsm, AddSubgroup.coe_add, coe_mkModE2, coe_smul_modE2, coe_mkModE2]
      have hval : (structMapOfRightMod A X (topMk A (modE1 A X) (op a • mkModE1 A x)) : X) =
          op (⟨0, 1, 0⟩ : TriangularExtAlg A) •
            (op (⟨unop (op a), 0, 0⟩ : TriangularExtAlg A) •
              (op (⟨1, 0, 0⟩ : TriangularExtAlg A) • x)) := rfl
      rw [hval, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← add_smul]
      congr 1
      apply unop_injective
      apply FormalTriangular.ext
      · simp
      · simp [ha]
      · simp

end IdempotentDecomp

/-! ### 2. Projective Objects, Finite Generation, and Lemma 3.1 -/

section Lemma31

/-- If `P` is finitely generated over `Aᵐᵒᵖ`, then `TopMod A P` is finitely generated over
`Bᵐᵒᵖ`. -/
theorem moduleFinite_topMod (A : Type u) [Ring A] (P : Type v)
    [AddCommGroup P] [Module Aᵐᵒᵖ P] [Module.Finite Aᵐᵒᵖ P] :
    Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ (TopMod A P) := by
  classical
  obtain ⟨d, g, hg⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ P
  have hfinFin : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ (TopMod A (Fin d → Aᵐᵒᵖ)) := by
    refine ⟨⟨Finset.univ.image (fun i : Fin d ↦ topMk A (Fin d → Aᵐᵒᵖ) (Pi.single i 1)), ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨v, rfl⟩ := topMk_surjective A (Fin d → Aᵐᵒᵖ) x
    have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : Aᵐᵒᵖ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hmk : topMk A (Fin d → Aᵐᵒᵖ) v =
        ∑ i : Fin d,
          (op (TrivExtTopAlg.inl (topAlgMkHom A (unop (v i)))) : (TrivExtTopAlg A)ᵐᵒᵖ) •
            topMk A (Fin d → Aᵐᵒᵖ) (Pi.single i 1) := by
      conv_lhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change topMk A (Fin d → Aᵐᵒᵖ) (op (unop (v i)) • Pi.single i 1) =
        (op (topAlgMkHom A (unop (v i))) : (TopAlg A)ᵐᵒᵖ) •
          topMk A (Fin d → Aᵐᵒᵖ) (Pi.single i 1)
      rw [topMk_smul_mk]
    change topMk A (Fin d → Aᵐᵒᵖ) v ∈ _
    rw [hmk]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact Module.Finite.of_surjective (topMapTrivExt A g) (topMap_surjective A hg)

private def topEquivTrivExt (A : Type u) [Ring A] {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Aᵐᵒᵖ M₂]
    (e : M₁ ≃ₗ[Aᵐᵒᵖ] M₂) :
    TopMod A M₁ ≃ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] TopMod A M₂ :=
  { toLinearMap := topMapTrivExt A e.toLinearMap
    invFun := topMapTrivExt A e.symm.toLinearMap
    left_inv := fun x ↦ by
      obtain ⟨m, rfl⟩ := topMk_surjective A M₁ x
      change topMk A M₁ (e.symm (e m)) = topMk A M₁ m
      rw [e.symm_apply_apply]
    right_inv := fun y ↦ by
      obtain ⟨m, rfl⟩ := topMk_surjective A M₂ y
      change topMk A M₂ (e (e.symm m)) = topMk A M₂ m
      rw [e.apply_symm_apply] }

private def projTriangularModEquiv (A : Type u) [Ring A] {P₁ : Type v} {P₂ : Type w}
    [AddCommGroup P₁] [Module Aᵐᵒᵖ P₁] [AddCommGroup P₂] [Module Aᵐᵒᵖ P₂]
    (e : P₁ ≃ₗ[Aᵐᵒᵖ] P₂) :
    projTriangularMod A P₁ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ] projTriangularMod A P₂ :=
  { toLinearMap := triangularHom A e.toLinearMap (topEquivTrivExt A e).toLinearMap rfl
    invFun := triangularHom A e.symm.toLinearMap (topEquivTrivExt A e).symm.toLinearMap (by
      ext x
      obtain ⟨m, rfl⟩ := topMk_surjective A P₂ x
      rfl)
    left_inv := fun ⟨p, t⟩ ↦ by
      apply TriangularMod.ext
      · exact e.symm_apply_apply p
      · exact (topEquivTrivExt A e).symm_apply_apply t
    right_inv := fun ⟨p, t⟩ ↦ by
      apply TriangularMod.ext
      · exact e.apply_symm_apply p
      · exact (topEquivTrivExt A e).apply_symm_apply t }

private theorem projective_projTriangularMod_max (A : Type u) [Ring A] (P : Type (max u v))
    [AddCommGroup P] [Module Aᵐᵒᵖ P] [Module.Projective Aᵐᵒᵖ P] :
    Module.Projective (TriangularExtAlg A)ᵐᵒᵖ (@projTriangularMod.{u, max u v} A _ P _ _) := by
  refine Module.Projective.of_lifting_property.{max u v, u}
    (R := (TriangularExtAlg A)ᵐᵒᵖ) (P := @projTriangularMod.{u, max u v} A _ P _ _)
    fun {E F _ _ _ _} g h hg ↦ ?_
  let e₁ : (TriangularExtAlg A)ᵐᵒᵖ := op ⟨1, 0, 0⟩
  let e₁₂ : (TriangularExtAlg A)ᵐᵒᵖ := op ⟨0, 1, 0⟩
  let gA : modE1 A E →ₗ[Aᵐᵒᵖ] modE1 A F :=
    { toFun := fun x ↦ ⟨g x.1, by
        rcases x.2 with ⟨e, he⟩
        exact ⟨g e, by rw [he, g.map_smul]⟩⟩
      map_add' := fun x₁ x₂ ↦ by apply Subtype.ext; exact g.map_add x₁.1 x₂.1
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply]
        apply Subtype.ext
        simp only [coe_smul_modE1, g.map_smul] }
  have hgA : Function.Surjective gA := by
    rintro ⟨f, e₀, rfl⟩
    obtain ⟨e, rfl⟩ := hg e₀
    refine ⟨⟨e₁ • e, ⟨e, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact g.map_smul _ e
  let hA : P →ₗ[Aᵐᵒᵖ] modE1 A F :=
    { toFun := fun p ↦ ⟨h ⟨p, 0⟩, ⟨h ⟨p, 0⟩, by
        rw [← h.map_smul]
        congr 1
        apply TriangularMod.ext
        · change p = op (1 : A) • p; simp
        · change (0 : TopMod A P) = (op (0 : TopAlg A) : (TopAlg A)ᵐᵒᵖ) • topMk A P p +
            op (0 : TrivExtTopAlg A) • (0 : TopMod A P)
          simp⟩⟩
      map_add' := fun p₁ p₂ ↦ by
        apply Subtype.ext
        have heq : (⟨p₁ + p₂, 0⟩ : @projTriangularMod.{u, max u v} A _ P _ _) =
            ⟨p₁, 0⟩ + ⟨p₂, 0⟩ := by
          apply TriangularMod.ext
          · change p₁ + p₂ = p₁ + p₂; rfl
          · change (0 : TopMod A P) = 0 + 0; exact (add_zero 0).symm
        simp only [AddSubgroup.coe_add]
        rw [heq, map_add]
      map_smul' := fun a p ↦ by
        rw [RingHom.id_apply]
        apply Subtype.ext
        have heq : (⟨a • p, 0⟩ : @projTriangularMod.{u, max u v} A _ P _ _) =
            op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) •
              (⟨p, 0⟩ : @projTriangularMod.{u, max u v} A _ P _ _) := by
          apply TriangularMod.ext
          · rfl
          · change (0 : TopMod A P) =
              (op (0 : TopAlg A) : (TopAlg A)ᵐᵒᵖ) • topMk A P p +
                op (0 : TrivExtTopAlg A) • (0 : TopMod A P)
            simp
        simp only [coe_smul_modE1]
        rw [heq, map_smul] }
  obtain ⟨sA, hsA⟩ := Module.projective_lifting_property gA hA hgA
  let radHom : (P ⧸ radSubmod A P) →+ E :=
    QuotientAddGroup.lift (radSubmod A P).toAddSubgroup
      { toFun := fun p ↦ e₁₂ • (sA p).1
        map_zero' := by rw [map_zero, ZeroMemClass.coe_zero, smul_zero]
        map_add' := fun p₁ p₂ ↦ by rw [map_add, AddSubgroup.coe_add, smul_add] }
      (fun p hp ↦ by
        have hm' := radSubmod_toAddSubgroup_le A P hp
        clear hp
        induction hm' using AddSubgroup.closure_induction with
        | mem u hu =>
          rcases hu with ⟨r, hr, p₀, rfl⟩
          rw [AddMonoidHom.mem_ker]
          change e₁₂ • (sA (op r • p₀)).1 = 0
          rw [sA.map_smul, coe_smul_modE1, ← mul_smul]
          have hz : e₁₂ * op (⟨unop (op r), 0, 0⟩ : TriangularExtAlg A) =
              (0 : (TriangularExtAlg A)ᵐᵒᵖ) := by
            apply unop_injective
            dsimp only [e₁₂]
            apply FormalTriangular.ext
            · simp
            · simp [(topAlgMkHom_eq_zero_iff A).mpr hr]
            · simp
          rw [hz, zero_smul]
        | zero => exact AddSubgroup.zero_mem _
        | neg u _ hu => exact AddSubgroup.neg_mem _ hu
        | add u v _ _ hu hv => exact AddSubgroup.add_mem _ hu hv)
  let liftRad : TopMod A P →+ E :=
    { toFun := fun x ↦ radHom x.toQuot
      map_zero' := radHom.map_zero
      map_add' := fun x y ↦ radHom.map_add x.toQuot y.toQuot }
  let s : @projTriangularMod.{u, max u v} A _ P _ _ →ₗ[(TriangularExtAlg A)ᵐᵒᵖ] E :=
    { toFun := fun x ↦ e₁ • (sA x.fst).1 + liftRad x.snd
      map_add' := fun x y ↦ by
        change e₁ • (sA (x.fst + y.fst)).1 + liftRad (x.snd + y.snd) =
          (e₁ • (sA x.fst).1 + liftRad x.snd) + (e₁ • (sA y.fst).1 + liftRad y.snd)
        rw [map_add, map_add, AddSubgroup.coe_add, smul_add]
        abel
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        rcases x with ⟨x1, x2⟩
        obtain ⟨p', rfl⟩ := topMk_surjective A P x2
        obtain ⟨a_m, ha_m⟩ := topAlgMkHom_surjective A (unop r).offDiag
        obtain ⟨a_b, ha_b⟩ := topAlgMkHom_surjective A (unop r).snd.fst
        have hm_eq : (op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A P x1 =
            topMk A P (op a_m • x1) := by
          rw [← ha_m, topMk_smul_mk]
        have hb_eq : (op (unop r).snd : (TrivExtTopAlg A)ᵐᵒᵖ) • topMk A P p' =
            topMk A P (op a_b • p') := by
          change (op (unop r).snd.fst : (TopAlg A)ᵐᵒᵖ) • topMk A P p' = _
          rw [← ha_b, topMk_smul_mk]
        have hsum_top : (op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A P x1 +
            (op (unop r).snd : (TrivExtTopAlg A)ᵐᵒᵖ) • topMk A P p' =
            topMk A P (op a_m • x1 + op a_b • p') := by
          rw [hm_eq, hb_eq, map_add]
        have hrx_snd : (r • (⟨x1, topMk A P p'⟩ : projTriangularMod A P)).snd =
            (op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A P x1 +
              op (unop r).snd • topMk A P p' := rfl
        have hlift1 : liftRad (topMk A P (op a_m • x1 + op a_b • p')) =
            e₁₂ • ↑(sA (op a_m • x1 + op a_b • p')) := rfl
        have hlift2 : liftRad (⟨x1, topMk A P p'⟩ : projTriangularMod A P).snd =
            e₁₂ • ↑(sA p') := rfl
        have hrx_fst : (r • (⟨x1, topMk A P p'⟩ : projTriangularMod A P)).fst =
            op (unop r).fst • x1 := rfl
        have hx_fst : (⟨x1, topMk A P p'⟩ : projTriangularMod A P).fst = x1 := rfl
        rw [hrx_snd, hsum_top, hlift1, hlift2, hrx_fst, hx_fst]
        rw [sA.map_smul (op (unop r).fst), map_add, sA.map_smul (op a_m), sA.map_smul (op a_b),
          coe_smul_modE1, AddSubgroup.coe_add, coe_smul_modE1, coe_smul_modE1]
        rw [smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
        have h_re1 : r * e₁ = e₁ * op ⟨unop (op (unop r).fst), 0, 0⟩ +
            e₁₂ * op ⟨unop (op a_m), 0, 0⟩ := by
          apply unop_injective
          dsimp only [e₁, e₁₂]
          apply FormalTriangular.ext
          · simp
          · simp [ha_m]
          · simp
        have h_re12 : r * e₁₂ = e₁₂ * op ⟨unop (op a_b), 0, 0⟩ := by
          apply unop_injective
          dsimp only [e₁₂]
          apply FormalTriangular.ext
          · simp
          · simp [ha_b]
          · simp
        rw [h_re1, h_re12, add_smul]
        abel }
  refine ⟨s, LinearMap.ext fun ⟨x1, x2⟩ ↦ ?_⟩
  rw [LinearMap.comp_apply]
  obtain ⟨p', rfl⟩ := topMk_surjective A P x2
  change g (s ⟨x1, topMk A P p'⟩) = h ⟨x1, topMk A P p'⟩
  have h1 : g (s ⟨x1, topMk A P p'⟩) =
      e₁ • g (sA x1).1 + e₁₂ • g (sA p').1 := by
    change g (e₁ • (sA x1).1 + e₁₂ • (sA p').1) = _
    rw [map_add, g.map_smul, g.map_smul]
  have hg1 : g (sA x1).1 = h ⟨x1, 0⟩ := congr_arg Subtype.val (LinearMap.congr_fun hsA x1)
  have hg2 : g (sA p').1 = h ⟨p', 0⟩ := congr_arg Subtype.val (LinearMap.congr_fun hsA p')
  rw [h1, hg1, hg2, ← h.map_smul, ← h.map_smul, ← map_add]
  congr 1
  apply TriangularMod.ext
  · change op (1 : A) • x1 + op (0 : A) • p' = x1
    rw [op_one, one_smul, op_zero, zero_smul, add_zero]
  · change ((op (0 : TopAlg A) : (TopAlg A)ᵐᵒᵖ) • topMk A P x1 +
        op (0 : TrivExtTopAlg A) • (0 : TopMod A P)) +
      ((op (1 : TopAlg A) : (TopAlg A)ᵐᵒᵖ) • topMk A P p' +
        op (0 : TrivExtTopAlg A) • (0 : TopMod A P)) = topMk A P p'
    rw [op_zero, zero_smul, op_zero, zero_smul, op_one, one_smul]
    abel

/-- If `P` is projective over `Aᵐᵒᵖ`, then `(P, P ⊗_A S̄, 1)` is projective over `Λᵐᵒᵖ`. -/
theorem projective_projTriangularMod (A : Type u) [Ring A] (P : Type v)
    [AddCommGroup P] [Module Aᵐᵒᵖ P] [Module.Projective Aᵐᵒᵖ P] :
    Module.Projective (TriangularExtAlg A)ᵐᵒᵖ (@projTriangularMod.{u, v} A _ P _ _) := by
  have _ : Module.Projective Aᵐᵒᵖ (ULift.{u} P) :=
    Module.Projective.of_equiv (ULift.moduleEquiv (R := Aᵐᵒᵖ) (M := P)).symm
  have _ : Module.Projective (TriangularExtAlg A)ᵐᵒᵖ
      (projTriangularMod A (ULift.{u} P)) :=
    projective_projTriangularMod_max.{u, v} A (ULift.{u} P)
  exact Module.Projective.of_equiv
    (projTriangularModEquiv A (ULift.moduleEquiv (R := Aᵐᵒᵖ) (M := P)))

/-- If `Q` is projective over `Bᵐᵒᵖ`, then `(0, Q, 0)` is projective over `Λᵐᵒᵖ`. -/
theorem projective_zeroLeftMod (A : Type u) [Ring A] (Q : Type w)
    [AddCommGroup Q] [Module (TrivExtTopAlg A)ᵐᵒᵖ Q]
    [Module.Projective (TrivExtTopAlg A)ᵐᵒᵖ Q] :
    Module.Projective (TriangularExtAlg A)ᵐᵒᵖ (@zeroLeftMod.{u, w} A _ Q _ _) := by
  refine Module.Projective.of_lifting_property.{max u w, u}
    (R := (TriangularExtAlg A)ᵐᵒᵖ) (P := @zeroLeftMod.{u, w} A _ Q _ _)
    fun {E F _ _ _ _} g h hg ↦ ?_
  let e₂ : (TriangularExtAlg A)ᵐᵒᵖ := op ⟨0, 0, 1⟩
  let gB : modE2 A E →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] modE2 A F :=
    { toFun := fun x ↦ ⟨g x.1, by
        rcases x.2 with ⟨e, he⟩
        exact ⟨g e, by rw [he, g.map_smul]⟩⟩
      map_add' := fun x₁ x₂ ↦ by apply Subtype.ext; exact g.map_add x₁.1 x₂.1
      map_smul' := fun b x ↦ by
        rw [RingHom.id_apply]
        apply Subtype.ext
        simp only [coe_smul_modE2, g.map_smul] }
  have hgB : Function.Surjective gB := by
    rintro ⟨f, e₀, rfl⟩
    obtain ⟨e, rfl⟩ := hg e₀
    refine ⟨⟨e₂ • e, ⟨e, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact g.map_smul _ e
  let hB : Q →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] modE2 A F :=
    { toFun := fun q ↦ ⟨h ⟨PUnit.unit, q⟩, ⟨h ⟨PUnit.unit, q⟩, by
        rw [← h.map_smul]
        congr 1
        apply TriangularMod.ext
        · rfl
        · change q = (0 : TopMod A PUnit.{u + 1} →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] Q) _ +
            op (1 : TrivExtTopAlg A) • q
          simp⟩⟩
      map_add' := fun q₁ q₂ ↦ by
        apply Subtype.ext
        have heq : (⟨PUnit.unit, q₁ + q₂⟩ : @zeroLeftMod.{u, w} A _ Q _ _) =
            ⟨PUnit.unit, q₁⟩ + ⟨PUnit.unit, q₂⟩ := by
          apply TriangularMod.ext <;> rfl
        simp only [AddSubgroup.coe_add]
        rw [heq, map_add]
      map_smul' := fun b q ↦ by
        rw [RingHom.id_apply]
        apply Subtype.ext
        have heq : (⟨PUnit.unit, b • q⟩ : @zeroLeftMod.{u, w} A _ Q _ _) =
            op (⟨0, 0, unop b⟩ : TriangularExtAlg A) •
              (⟨PUnit.unit, q⟩ : @zeroLeftMod.{u, w} A _ Q _ _) := by
          apply TriangularMod.ext
          · rfl
          · change b • q = (0 : TopMod A PUnit.{u + 1} →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] Q) _ + b • q
            simp
        simp only [coe_smul_modE2]
        rw [heq, map_smul] }
  obtain ⟨sB, hsB⟩ := Module.projective_lifting_property gB hB hgB
  let s : @zeroLeftMod.{u, w} A _ Q _ _ →ₗ[(TriangularExtAlg A)ᵐᵒᵖ] E :=
    { toFun := fun x ↦ e₂ • (sB x.snd).1
      map_add' := fun x y ↦ by
        change e₂ • (sB (x.snd + y.snd)).1 =
          e₂ • (sB x.snd).1 + e₂ • (sB y.snd).1
        rw [map_add, AddSubgroup.coe_add, smul_add]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        have hsnd : ((r • x : @zeroLeftMod.{u, w} A _ Q _ _).snd) = op (unop r).snd • x.snd := by
          change (0 : TopMod A PUnit.{u + 1} →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] Q) _ +
            op (unop r).snd • x.snd = _
          rw [LinearMap.zero_apply, zero_add]
        rcases (sB x.snd).2 with ⟨y, hy⟩
        rw [hsnd, sB.map_smul, coe_smul_modE2, hy, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
        congr 1
        apply unop_injective
        dsimp only [e₂]
        apply FormalTriangular.ext <;> simp }
  refine ⟨s, LinearMap.ext fun x ↦ ?_⟩
  rw [LinearMap.comp_apply]
  have hsB_x : g (sB x.snd).1 = h ⟨PUnit.unit, x.snd⟩ :=
    congr_arg Subtype.val (LinearMap.congr_fun hsB x.snd)
  change g (e₂ • (sB x.snd).1) = h x
  rw [g.map_smul, hsB_x, ← h.map_smul]
  congr 1
  apply TriangularMod.ext
  · rfl
  · change (0 : TopMod A PUnit.{u + 1} →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] Q) _ +
      op (1 : TrivExtTopAlg A) • x.snd = x.snd
    simp

/-- Lemma 3.1(1) (`lem:SES in mod lambda and A` (1)): a short exact sequence
`0 → (M', N', f') → (C, D, g) → (M, N, f) → 0` in `mod Λ` induces a short exact sequence
`0 → M' → C → M → 0` in `mod A`. -/
theorem shortExact_first_of_shortExact_triangularMod (A : Type u) [Ring A]
    {M' : Type v} {N' : Type w} {C : Type t} {D : Type*} {M : Type*} {N : Type*}
    [AddCommGroup M'] [Module Aᵐᵒᵖ M'] [AddCommGroup N'] [Module (TrivExtTopAlg A)ᵐᵒᵖ N']
    [AddCommGroup C] [Module Aᵐᵒᵖ C] [AddCommGroup D] [Module (TrivExtTopAlg A)ᵐᵒᵖ D]
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N]
    {f' : TopMod A M' →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N'}
    {g : TopMod A C →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] D}
    {f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N}
    {α₁ : M' →ₗ[Aᵐᵒᵖ] C} {β₁ : N' →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] D}
    (hc₁ : β₁.comp f' = g.comp (topMapTrivExt A α₁))
    {α₂ : C →ₗ[Aᵐᵒᵖ] M} {β₂ : D →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N}
    (hc₂ : β₂.comp g = f.comp (topMapTrivExt A α₂))
    (hinj : Function.Injective (triangularHom A α₁ β₁ hc₁))
    (hsurj : Function.Surjective (triangularHom A α₂ β₂ hc₂))
    (hexact : Function.Exact (triangularHom A α₁ β₁ hc₁) (triangularHom A α₂ β₂ hc₂)) :
    Function.Injective α₁ ∧ Function.Surjective α₂ ∧ Function.Exact α₁ α₂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro m₁ m₂ h
    have heq : triangularHom A α₁ β₁ hc₁ ⟨m₁, 0⟩ = triangularHom A α₁ β₁ hc₁ ⟨m₂, 0⟩ := by
      apply TriangularMod.ext
      · exact h
      · change β₁ 0 = β₁ 0; rfl
    exact congr_arg TriangularMod.fst (hinj heq)
  · intro m
    obtain ⟨⟨c, d⟩, hcd⟩ := hsurj ⟨m, 0⟩
    exact ⟨c, congr_arg TriangularMod.fst hcd⟩
  · rw [LinearMap.exact_iff] at hexact ⊢
    ext c
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hc
      have hker : triangularHom A α₂ β₂ hc₂ ⟨c, -g (topMk A C c)⟩ = 0 := by
        apply TriangularMod.ext
        · exact hc
        · change β₂ (-g (topMk A C c)) = 0
          rw [map_neg, neg_eq_zero]
          have hcomm := LinearMap.congr_fun hc₂ (topMk A C c)
          change β₂ (g (topMk A C c)) = f (topMapTrivExt A α₂ (topMk A C c)) at hcomm
          rw [hcomm, topMapTrivExt_apply_topMk, hc, map_zero, map_zero]
      have hmem : (⟨c, -g (topMk A C c)⟩ : TriangularMod A C D g) ∈
          LinearMap.ker (triangularHom A α₂ β₂ hc₂) := hker
      rw [hexact, LinearMap.mem_range] at hmem
      rcases hmem with ⟨⟨m', n'⟩, hm'n'⟩
      exact ⟨m', congr_arg TriangularMod.fst hm'n'⟩
    · rintro ⟨m', rfl⟩
      have hmem : triangularHom A α₁ β₁ hc₁ ⟨m', 0⟩ ∈
          LinearMap.range (triangularHom A α₁ β₁ hc₁) := ⟨⟨m', 0⟩, rfl⟩
      rw [← hexact, LinearMap.mem_ker] at hmem
      exact congr_arg TriangularMod.fst hmem

private noncomputable def schanuelKerEquiv (S : Type u) [Ring S]
    (P₁ : Type v) (P₂ : Type w) {M : Type t}
    [AddCommGroup P₁] [Module S P₁] [Module.Projective S P₁]
    [AddCommGroup P₂] [Module S P₂] [Module.Projective S P₂]
    [AddCommGroup M] [Module S M]
    (f₁ : P₁ →ₗ[S] M) (hf₁ : Function.Surjective f₁)
    (f₂ : P₂ →ₗ[S] M) (hf₂ : Function.Surjective f₂) :
    (LinearMap.ker f₁ × P₂) ≃ₗ[S] (P₁ × LinearMap.ker f₂) := by
  have hrange : LinearMap.range f₁ = LinearMap.range f₂ := by
    rw [LinearMap.range_eq_top.mpr hf₁, LinearMap.range_eq_top.mpr hf₂]
  have hex := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp hrange
  let θ := Classical.choose hex
  have hθ : ∀ u : P₁ × P₂, f₁ u.1 = f₂ (θ u).2 :=
    LinearMap.congr_fun (Classical.choose_spec hex)
  exact
    { toFun := fun p ↦ ⟨(θ (p.1.1, p.2)).1, ⟨(θ (p.1.1, p.2)).2, by
        rw [LinearMap.mem_ker, ← hθ]
        exact LinearMap.mem_ker.mp p.1.2⟩⟩
      invFun := fun q ↦ ⟨⟨(θ.symm (q.1, q.2.1)).1, by
        rw [LinearMap.mem_ker, hθ, θ.apply_symm_apply]
        exact LinearMap.mem_ker.mp q.2.2⟩, (θ.symm (q.1, q.2.1)).2⟩
      left_inv := fun p ↦ by
        dsimp only
        have h := θ.symm_apply_apply (p.1.1, p.2)
        have h1 : (θ.symm (θ (p.1.1, p.2))).1 = p.1.1 := congr_arg Prod.fst h
        have h2 : (θ.symm (θ (p.1.1, p.2))).2 = p.2 := congr_arg Prod.snd h
        exact Prod.ext (Subtype.ext h1) h2
      right_inv := fun q ↦ by
        dsimp only
        have h := θ.apply_symm_apply (q.1, q.2.1)
        have h1 : (θ (θ.symm (q.1, q.2.1))).1 = q.1 := congr_arg Prod.fst h
        have h2 : (θ (θ.symm (q.1, q.2.1))).2 = q.2.1 := congr_arg Prod.snd h
        exact Prod.ext h1 (Subtype.ext h2)
      map_add' := fun p₁ p₂ ↦ by
        have h := θ.map_add (p₁.1.1, p₁.2) (p₂.1.1, p₂.2)
        have h1 : (θ ((p₁ + p₂).1.1, (p₁ + p₂).2)).1 =
            (θ (p₁.1.1, p₁.2) + θ (p₂.1.1, p₂.2)).1 := congr_arg Prod.fst h
        have h2 : (θ ((p₁ + p₂).1.1, (p₁ + p₂).2)).2 =
            (θ (p₁.1.1, p₁.2) + θ (p₂.1.1, p₂.2)).2 := congr_arg Prod.snd h
        exact Prod.ext h1 (Subtype.ext h2)
      map_smul' := fun r p ↦ by
        have h := θ.map_smul r (p.1.1, p.2)
        have h1 : (θ ((r • p).1.1, (r • p).2)).1 = (r • θ (p.1.1, p.2)).1 :=
          congr_arg Prod.fst h
        have h2 : (θ ((r • p).1.1, (r • p).2)).2 = (r • θ (p.1.1, p.2)).2 :=
          congr_arg Prod.snd h
        exact Prod.ext h1 (Subtype.ext h2) }

/-- Right `Λ`-scalar action on the second component of `(0, N, 0)`. -/
lemma zeroLeftMod_smul_snd (A : Type u) [Ring A] (N : Type v)
    [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N]
    (r : (TriangularExtAlg A)ᵐᵒᵖ) (x : zeroLeftMod A N) :
    (r • x).snd = op (unop r).snd • x.snd := by
  change (0 : TopMod A PUnit.{u + 1} →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N) _ +
    op (unop r).snd • x.snd = op (unop r).snd • x.snd
  rw [LinearMap.zero_apply, zero_add]

/-- Functorial `Λᵐᵒᵖ`-linear equivalence `(M₁, 0, 0) ≃ₗ[Λᵐᵒᵖ] (M₂, 0, 0)` induced by
`e : M₁ ≃ₗ[Aᵐᵒᵖ] M₂`. -/
def zeroRightModLinearEquiv (A : Type u) [Ring A] {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Aᵐᵒᵖ M₂]
    (e : M₁ ≃ₗ[Aᵐᵒᵖ] M₂) :
    zeroRightMod A M₁ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroRightMod A M₂ where
  toFun z := ⟨e z.fst, PUnit.unit⟩
  invFun y := ⟨e.symm y.fst, PUnit.unit⟩
  left_inv := fun ⟨m, ⟨⟩⟩ ↦ by apply TriangularMod.ext <;> simp
  right_inv := fun ⟨m, ⟨⟩⟩ ↦ by apply TriangularMod.ext <;> simp
  map_add' x y := by
    apply TriangularMod.ext
    · exact e.map_add x.fst y.fst
    · rfl
  map_smul' r x := by
    rw [RingHom.id_apply]
    apply TriangularMod.ext
    · exact e.map_smul (op (unop r).fst) x.fst
    · rfl

/-- Functorial `Λᵐᵒᵖ`-linear equivalence `(0, N₁, 0) ≃ₗ[Λᵐᵒᵖ] (0, N₂, 0)` induced by
`e : N₁ ≃ₗ[Bᵐᵒᵖ] N₂`. -/
def zeroLeftModLinearEquiv (A : Type u) [Ring A] {N₁ : Type v} {N₂ : Type w}
    [AddCommGroup N₁] [Module (TrivExtTopAlg A)ᵐᵒᵖ N₁]
    [AddCommGroup N₂] [Module (TrivExtTopAlg A)ᵐᵒᵖ N₂]
    (e : N₁ ≃ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N₂) :
    zeroLeftMod A N₁ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroLeftMod A N₂ where
  toFun z := ⟨PUnit.unit, e z.snd⟩
  invFun y := ⟨PUnit.unit, e.symm y.snd⟩
  left_inv := fun ⟨⟨⟩, n⟩ ↦ by apply TriangularMod.ext <;> simp
  right_inv := fun ⟨⟨⟩, n⟩ ↦ by apply TriangularMod.ext <;> simp
  map_add' x y := by
    apply TriangularMod.ext
    · rfl
    · exact e.map_add x.snd y.snd
  map_smul' r x := by
    rw [RingHom.id_apply]
    apply TriangularMod.ext
    · rfl
    · rw [zeroLeftMod_smul_snd, zeroLeftMod_smul_snd]
      exact e.map_smul (op (unop r).snd) x.snd

private def triangularSyzygy1KerEquiv (A : Type u) [Ring A]
    (P : Type*) [AddCommGroup P] [Module Aᵐᵒᵖ P]
    (Q : Type*) [AddCommGroup Q] [Module (TrivExtTopAlg A)ᵐᵒᵖ Q]
    (M : Type*) [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (N : Type*) [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N]
    (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N)
    (πM : P →ₗ[Aᵐᵒᵖ] M) (πN : Q →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N)
    (hker_rad : LinearMap.ker πM ≤ radSubmod A P)
    (Z : Submodule (TrivExtTopAlg A)ᵐᵒᵖ (TopMod A P × Q))
    (hZ_iff : ∀ u : TopMod A P × Q, u ∈ Z ↔ f (topMapTrivExt A πM u.1) + πN u.2 = 0)
    (Φ : (projTriangularMod A P × zeroLeftMod A Q) →ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
      TriangularMod A M N f)
    (hΦ_apply : ∀ x : projTriangularMod A P × zeroLeftMod A Q,
      Φ x = ⟨πM x.1.fst, f (topMapTrivExt A πM x.1.snd) + πN x.2.snd⟩) :
    LinearMap.ker Φ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
      zeroRightMod A (LinearMap.ker πM) × zeroLeftMod A Z :=
  have hfst : ∀ x : LinearMap.ker Φ, x.1.1.fst ∈ LinearMap.ker πM := fun x ↦ by
    have h1 := congr_arg TriangularMod.fst (LinearMap.mem_ker.mp x.2)
    rw [hΦ_apply x.1] at h1
    exact LinearMap.mem_ker.mpr h1
  have hmemZ : ∀ x : LinearMap.ker Φ, (x.1.1.snd, x.1.2.snd) ∈ Z := fun x ↦ by
    have h2 := congr_arg TriangularMod.snd (LinearMap.mem_ker.mp x.2)
    rw [hΦ_apply x.1] at h2
    exact (hZ_iff _).mpr h2
  { toFun := fun x ↦
      ⟨⟨⟨x.1.1.fst, hfst x⟩, PUnit.unit⟩, ⟨PUnit.unit, ⟨(x.1.1.snd, x.1.2.snd), hmemZ x⟩⟩⟩
    invFun := fun y ↦ ⟨⟨⟨y.1.fst.1, y.2.snd.1.1⟩, ⟨PUnit.unit, y.2.snd.1.2⟩⟩, by
      rw [LinearMap.mem_ker, hΦ_apply]
      apply TriangularMod.ext
      · exact LinearMap.mem_ker.mp y.1.fst.2
      · exact (hZ_iff _).mp y.2.snd.2⟩
    left_inv := fun ⟨⟨⟨p, t⟩, ⟨⟨⟩, q⟩⟩, hx⟩ ↦ Subtype.ext rfl
    right_inv := fun ⟨⟨⟨p, hp⟩, ⟨⟩⟩, ⟨⟨⟩, ⟨⟨t, q⟩, hz⟩⟩⟩ ↦ rfl
    map_add' := fun _ _ ↦ by
      apply Prod.ext
      · apply TriangularMod.ext <;> rfl
      · apply TriangularMod.ext <;> rfl
    map_smul' := fun r x ↦ by
      rw [RingHom.id_apply]
      have htp : topMk A P x.1.1.fst = 0 :=
        (topMk_eq_zero_iff A P x.1.1.fst).mpr (hker_rad (hfst x))
      apply Prod.ext
      · apply TriangularMod.ext <;> rfl
      · apply TriangularMod.ext
        · rfl
        · change _ = (r • (⟨PUnit.unit, ⟨(x.1.1.snd, x.1.2.snd), hmemZ x⟩⟩ : zeroLeftMod A Z)).snd
          rw [zeroLeftMod_smul_snd A Z r]
          apply Subtype.ext
          apply Prod.ext
          · change (op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A P x.1.1.fst +
                op (unop r).snd • x.1.1.snd = op (unop r).snd • x.1.1.snd
            rw [htp, smul_zero, zero_add]
          · change (0 : TopMod A PUnit.{u + 1} →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] Q) _ +
                op (unop r).snd • x.1.2.snd = op (unop r).snd • x.1.2.snd
            rw [LinearMap.zero_apply, zero_add] }

/-- Epimorphism `(P, P ⊗_A S̄, 1) × (0, Q, 0) ↠ (M, N, f)` induced by `πM : P → M` and
`πN : Q → N`. -/
def triangularCoverMap (A : Type u) [Ring A]
    {P : Type*} {Q : Type*} {M : Type*} {N : Type*}
    [AddCommGroup P] [Module Aᵐᵒᵖ P]
    [AddCommGroup Q] [Module (TrivExtTopAlg A)ᵐᵒᵖ Q]
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N]
    (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N)
    (πM : P →ₗ[Aᵐᵒᵖ] M) (πN : Q →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N) :
    (projTriangularMod A P × zeroLeftMod A Q) →ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
      TriangularMod A M N f where
  toFun x := ⟨πM x.1.fst, f (topMapTrivExt A πM x.1.snd) + πN x.2.snd⟩
  map_add' x y := by
    apply TriangularMod.ext
    · exact map_add πM x.1.fst y.1.fst
    · change f (topMapTrivExt A πM (x.1.snd + y.1.snd)) + πN (x.2.snd + y.2.snd) =
        (f (topMapTrivExt A πM x.1.snd) + πN x.2.snd) +
        (f (topMapTrivExt A πM y.1.snd) + πN y.2.snd)
      rw [map_add, map_add, map_add]
      abel
  map_smul' r x := by
    apply TriangularMod.ext
    · exact map_smul πM (op (unop r).fst) x.1.fst
    · change f (topMapTrivExt A πM ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A P x.1.fst +
          op (unop r).snd • x.1.snd)) +
        πN ((0 : TopMod A PUnit.{u + 1} →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] Q) _ +
          op (unop r).snd • x.2.snd) =
        f ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M (πM x.1.fst)) +
        op (unop r).snd • (f (topMapTrivExt A πM x.1.snd) + πN x.2.snd)
      have hsm_m : topMapTrivExt A πM ((op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A P x.1.fst) =
          (op (unop r).offDiag : (TopAlg A)ᵐᵒᵖ) • topMk A M (πM x.1.fst) :=
        (topMap A πM).map_smul (op (unop r).offDiag) (topMk A P x.1.fst)
      have hsm_b : topMapTrivExt A πM (op (unop r).snd • x.1.snd) =
          op (unop r).snd • topMapTrivExt A πM x.1.snd :=
        (topMapTrivExt A πM).map_smul (op (unop r).snd) x.1.snd
      rw [map_add, map_add, hsm_m, hsm_b, f.map_smul (op (unop r).snd),
        LinearMap.zero_apply, zero_add, πN.map_smul (op (unop r).snd), smul_add]
      abel

/-- `triangularCoverMap A f πM πN` is surjective whenever `πM` and `πN` are surjective. -/
theorem triangularCoverMap_surjective (A : Type u) [Ring A]
    {P : Type*} {Q : Type*} {M : Type*} {N : Type*}
    [AddCommGroup P] [Module Aᵐᵒᵖ P]
    [AddCommGroup Q] [Module (TrivExtTopAlg A)ᵐᵒᵖ Q]
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N]
    (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N)
    {πM : P →ₗ[Aᵐᵒᵖ] M} {πN : Q →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N}
    (hπM : Function.Surjective πM) (hπN : Function.Surjective πN) :
    Function.Surjective (triangularCoverMap A f πM πN) := by
  intro y
  obtain ⟨p, hp⟩ := hπM y.fst
  obtain ⟨q, hq⟩ := hπN (y.snd - f (topMapTrivExt A πM (topMk A P p)))
  refine ⟨⟨⟨p, topMk A P p⟩, ⟨PUnit.unit, q⟩⟩, ?_⟩
  apply TriangularMod.ext
  · exact hp
  · change f (topMapTrivExt A πM (topMk A P p)) + πN q = y.snd
    rw [hq, add_sub_cancel]

private theorem exists_projCover_finModel_surjective
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (N : Type t) [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N]
    [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ N] :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module (TrivExtTopAlg A)ᵐᵒᵖ Q)
      (_ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Q)
      (_ : Module.Projective (TrivExtTopAlg A)ᵐᵒᵖ Q)
      (πN : Q →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N), Function.Surjective πN := by
  have _ : IsArtinianRing (TrivExtTopAlg A)ᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
  rcases exists_finite_model_linearEquiv (TrivExtTopAlg A)ᵐᵒᵖ N with ⟨N₀, _, _, _, ⟨eN⟩⟩
  let Q : Type u := projCoverMod (TrivExtTopAlg A)ᵐᵒᵖ N₀
  let πN : Q →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N := eN.symm.toLinearMap ∘ₗ projCoverMap _ N₀
  have hQ_proj : Module.Projective (TrivExtTopAlg A)ᵐᵒᵖ Q :=
    (isProjectiveCover_projCoverMap (TrivExtTopAlg A)ᵐᵒᵖ N₀).projective
  have hQ_fin : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Q := instModuleFiniteProjCoverMod _ N₀
  have hπN_surj : Function.Surjective πN :=
    eN.symm.surjective.comp (isProjectiveCover_projCoverMap (TrivExtTopAlg A)ᵐᵒᵖ N₀).surjective
  exact ⟨Q, inferInstance, inferInstance, hQ_fin, hQ_proj, πN, hπN_surj⟩

private theorem shortExact_syzygy1_triangularMod_aux
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (P : Type (max u w)) (Q : Type u) (M : Type w) (N : Type t) (K : Type (max u w))
    [AddCommGroup P] [Module Aᵐᵒᵖ P] [Module.Finite Aᵐᵒᵖ P]
    [AddCommGroup Q] [Module (TrivExtTopAlg A)ᵐᵒᵖ Q]
    [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Q]
    [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N]
    [AddCommGroup K] [Module Aᵐᵒᵖ K]
    (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N)
    (πM : P →ₗ[Aᵐᵒᵖ] M) (hπM : Function.Surjective πM)
    (hker_rad : LinearMap.ker πM ≤ radSubmod A P)
    (eK : LinearMap.ker πM ≃ₗ[Aᵐᵒᵖ] K)
    (πN : Q →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N) (hπN : Function.Surjective πN) :
    ∃ (Z : Type u) (_ : AddCommGroup Z) (_ : Module (TrivExtTopAlg A)ᵐᵒᵖ Z)
      (_ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Z)
      (i : (zeroRightMod A K × zeroLeftMod A Z) →ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
        (projTriangularMod A P × zeroLeftMod A Q)),
      let p := triangularCoverMap (P := P) (Q := Q) A f πM πN
      Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p ∧
      ∃ r s : ℕ, IsDirectSummand (TrivExtTopAlg A)ᵐᵒᵖ Z
        ((Fin r → (TrivExtTopAlg A)ᵐᵒᵖ) × (Fin s → TopAlg A)) := by
  have _ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ (TopMod A P) := moduleFinite_topMod A P
  let Φ := triangularCoverMap (P := P) (Q := Q) A f πM πN
  have hΦ_surj : Function.Surjective Φ :=
    triangularCoverMap_surjective (P := P) (Q := Q) A f hπM hπN
  let ψZ : (TopMod A P × Q) →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N :=
    (f.comp (topMapTrivExt A πM)).comp (LinearMap.fst _ _ _) + πN.comp (LinearMap.snd _ _ _)
  let Zsub : Submodule (TrivExtTopAlg A)ᵐᵒᵖ (TopMod A P × Q) := LinearMap.ker ψZ
  have _ : IsArtinianRing (TrivExtTopAlg A)ᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
  have hZsub_fin : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Zsub :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Zsub)
  rcases exists_finite_model_linearEquiv (TrivExtTopAlg A)ᵐᵒᵖ Zsub with ⟨Z, _, _, hZ_fin, ⟨eZ⟩⟩
  let eKerSub : LinearMap.ker Φ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
      zeroRightMod A (LinearMap.ker πM) × zeroLeftMod A Zsub :=
    triangularSyzygy1KerEquiv A P Q M N f πM πN hker_rad Zsub (fun _ ↦ Iff.rfl) Φ (fun _ ↦ rfl)
  let eKer : LinearMap.ker Φ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
      zeroRightMod A K × zeroLeftMod A Z :=
    eKerSub.trans ((zeroRightModLinearEquiv A eK).prodCongr (zeroLeftModLinearEquiv A eZ))
  let i : (zeroRightMod A K × zeroLeftMod A Z) →ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
      (projTriangularMod A P × zeroLeftMod A Q) :=
    (LinearMap.ker Φ).subtype.comp eKer.symm.toLinearMap
  have hi_inj : Function.Injective i := Subtype.val_injective.comp eKer.symm.injective
  have hip_exact : Function.Exact i Φ := by
    rw [LinearMap.exact_iff, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      Submodule.range_subtype]
  obtain ⟨r, s, hrs⟩ := exists_isDirectSummand_trivExtTopAlg_prod_topAlg R A Z
  exact ⟨Z, inferInstance, inferInstance, hZ_fin, i, hi_inj, hΦ_surj, hip_exact, r, s, hrs⟩

/-- Lemma 3.1(2) (`lem:SES in mod lambda and A` (2), explicit short exact sequence): if `P` is the
projective cover of `M` in `mod A`, then there exists a short exact sequence in `mod Λ`
`0 → (Ω¹_A M, 0, 0) × (0, Z, 0) → (P, P ⊗_A S̄, 1) × (0, Q, 0) → (M, N, f) → 0`
where `Q` is a finitely generated projective right `B`-module and `Z ∈ add(B ⊕ top B)`. -/
theorem shortExact_syzygy1_triangularMod
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (M : Type w) (N : Type t) [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]
    [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N] [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ N]
    (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N) :
    have _ : IsSemiprimaryRing A := isSemiprimaryRing_of_artinAlg R A
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module (TrivExtTopAlg A)ᵐᵒᵖ Q)
      (_ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Q)
      (_ : Module.Projective (TrivExtTopAlg A)ᵐᵒᵖ Q)
      (Z : Type u) (_ : AddCommGroup Z) (_ : Module (TrivExtTopAlg A)ᵐᵒᵖ Z)
      (_ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Z)
      (i : (zeroRightMod A (syzygy1 Aᵐᵒᵖ M) × zeroLeftMod A Z) →ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
        (projTriangularMod A (projCoverMod Aᵐᵒᵖ M) × zeroLeftMod A Q))
      (πN : Q →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N),
      let p := triangularCoverMap (P := projCoverMod Aᵐᵒᵖ M) (Q := Q) A f
        (projCoverMap Aᵐᵒᵖ M) πN
      Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p ∧
      ∃ r s : ℕ, IsDirectSummand (TrivExtTopAlg A)ᵐᵒᵖ Z
        ((Fin r → (TrivExtTopAlg A)ᵐᵒᵖ) × (Fin s → TopAlg A)) := by
  intro _ _
  obtain ⟨Q, _, _, hQ_fin, hQ_proj, πN, hπN_surj⟩ :=
    exists_projCover_finModel_surjective R A N
  let P := projCoverMod Aᵐᵒᵖ M
  let πM : P →ₗ[Aᵐᵒᵖ] M := projCoverMap Aᵐᵒᵖ M
  have _ : Module.Finite Aᵐᵒᵖ P := instModuleFiniteProjCoverMod Aᵐᵒᵖ M
  have hπM_surj : Function.Surjective πM := (isProjectiveCover_projCoverMap Aᵐᵒᵖ M).surjective
  have hker_rad : LinearMap.ker πM ≤ radSubmod A P :=
    fun p hp ↦ jacobson_le_radSubmod A _
      ((isProjectiveCover_projCoverMap Aᵐᵒᵖ M).ker_le_jacobson hp)
  let eK : LinearMap.ker πM ≃ₗ[Aᵐᵒᵖ] syzygy1 Aᵐᵒᵖ M :=
    LinearEquiv.refl Aᵐᵒᵖ (syzygy1 Aᵐᵒᵖ M)
  obtain ⟨Z, _, _, hZ_fin, i, hi_inj, hΦ_surj, hip_exact, r, s, hrs⟩ :=
    shortExact_syzygy1_triangularMod_aux R A P Q M N (syzygy1 Aᵐᵒᵖ M)
      f πM hπM_surj hker_rad eK πN hπN_surj
  exact ⟨Q, inferInstance, inferInstance, hQ_fin, hQ_proj, Z, inferInstance, inferInstance, hZ_fin,
    i, πN, hi_inj, hΦ_surj, hip_exact, r, s, hrs⟩

/-- Lemma 3.1(2) (`lem:SES in mod lambda and A` (2), stable `Ω¹` decomposition): for every
finitely generated right `Λ`-module `(M, N, f)`, `Ω¹_Λ(M, N, f)` decomposes stably as
`(Ω¹_A M, 0, 0) × (0, Z, 0)` for some finitely generated right `B`-module `Z`. -/
theorem exists_syzygy1_triangularMod_decomposition
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (M : Type w) (N : Type t) [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]
    [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N] [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ N]
    (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N) :
    have _ : IsSemiprimaryRing A := isSemiprimaryRing_of_artinAlg R A
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    ∃ (Z : Type u) (_ : AddCommGroup Z) (_ : Module (TrivExtTopAlg A)ᵐᵒᵖ Z)
      (_ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Z),
      IsStableDirectSummand (TriangularExtAlg A)ᵐᵒᵖ
        (syzygy1 (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f))
        (zeroRightMod A (syzygy1 Aᵐᵒᵖ M) × zeroLeftMod A Z) ∧
      IsStableDirectSummand (TriangularExtAlg A)ᵐᵒᵖ
        (zeroRightMod A (syzygy1 Aᵐᵒᵖ M))
        (syzygy1 (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f)) := by
  intro _ _ _
  obtain ⟨Q, _, _, _, _, Z, _, _, hZ_fin, i, πN, hi_inj, hΦ_surj, hip_exact, _⟩ :=
    shortExact_syzygy1_triangularMod R A M N f
  have _ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ (TopMod A (projCoverMod Aᵐᵒᵖ M)) :=
    moduleFinite_topMod A (projCoverMod Aᵐᵒᵖ M)
  have _ : Module.Projective (TriangularExtAlg A)ᵐᵒᵖ (projTriangularMod A (projCoverMod Aᵐᵒᵖ M)) :=
    projective_projTriangularMod A (projCoverMod Aᵐᵒᵖ M)
  have _ : Module.Projective (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A Q) :=
    projective_zeroLeftMod A Q
  have _ : Module.Finite (TriangularExtAlg A)ᵐᵒᵖ (projTriangularMod A (projCoverMod Aᵐᵒᵖ M)) :=
    moduleFinite_triangularMod A (projCoverMod Aᵐᵒᵖ M) (TopMod A (projCoverMod Aᵐᵒᵖ M))
      LinearMap.id
  have _ : Module.Finite (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A Q) :=
    moduleFinite_triangularMod A PUnit.{u + 1} Q 0
  let E := projTriangularMod A (projCoverMod Aᵐᵒᵖ M) × zeroLeftMod A Q
  rcases exists_finite_model_linearEquiv (TriangularExtAlg A)ᵐᵒᵖ E with ⟨E₀, _, _, hE₀_fin, ⟨eE⟩⟩
  have hE₀_proj : Module.Projective (TriangularExtAlg A)ᵐᵒᵖ E₀ := Module.Projective.of_equiv eE
  let Φ := triangularCoverMap (P := projCoverMod Aᵐᵒᵖ M) (Q := Q) A f
    (projCoverMap Aᵐᵒᵖ M) πN
  let eKer : LinearMap.ker Φ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
      (zeroRightMod A (syzygy1 Aᵐᵒᵖ M) × zeroLeftMod A Z) :=
    (LinearEquiv.ofEq (LinearMap.ker Φ) (LinearMap.range i)
      (LinearMap.exact_iff.mp hip_exact)).trans (LinearEquiv.ofInjective i hi_inj).symm
  have hsyz_ker : IsDirectSummand (TriangularExtAlg A)ᵐᵒᵖ
      (syzygy1 (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f)) (LinearMap.ker Φ) :=
    syzygy1_isDirectSummand_ker_of_projective_surjective (TriangularExtAlg A)ᵐᵒᵖ hΦ_surj
  have h1 : IsStableDirectSummand (TriangularExtAlg A)ᵐᵒᵖ
      (syzygy1 (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f))
      (zeroRightMod A (syzygy1 Aᵐᵒᵖ M) × zeroLeftMod A Z) :=
    (hsyz_ker.of_linearEquiv_right eKer).isStableDirectSummand
  have hker_syz : IsStableDirectSummand (TriangularExtAlg A)ᵐᵒᵖ (LinearMap.ker Φ)
      (syzygy1 (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f)) := by
    have _ : Module.Projective (TriangularExtAlg A)ᵐᵒᵖ
        (projCoverMod (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f)) :=
      (isProjectiveCover_projCoverMap (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f)).projective
    let eKers := schanuelKerEquiv (TriangularExtAlg A)ᵐᵒᵖ
      (projCoverMod (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f)) E
      (projCoverMap (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f))
      (isProjectiveCover_projCoverMap (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f)).surjective
      Φ hΦ_surj
    have hKer_ds : IsDirectSummand (TriangularExtAlg A)ᵐᵒᵖ (LinearMap.ker Φ)
        (syzygy1 (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f) × E₀) :=
      ((IsDirectSummand.inr_prod (TriangularExtAlg A)ᵐᵒᵖ
        (projCoverMod (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f))
        (LinearMap.ker Φ)).of_linearEquiv_right eKers.symm).of_linearEquiv_right
        ((LinearEquiv.refl _ _).prodCongr eE)
    exact ⟨E₀, inferInstance, inferInstance, hE₀_fin, hE₀_proj, hKer_ds⟩
  have h2 : IsStableDirectSummand (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A (syzygy1 Aᵐᵒᵖ M))
      (syzygy1 (TriangularExtAlg A)ᵐᵒᵖ (TriangularMod A M N f)) :=
    ((IsDirectSummand.inl_prod (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A (syzygy1 Aᵐᵒᵖ M))
      (zeroLeftMod A Z)).of_linearEquiv_right eKer.symm).isStableDirectSummand.trans hker_syz
  exact ⟨Z, inferInstance, inferInstance, hZ_fin, h1, h2⟩

/-- Every embedded finitely generated right `B`-module `(0, Z, 0)` is infinitely deloopable over
`Λ = [[A, S̄], [0, B]]`. -/
theorem isInfinitelyDeloopable_zeroLeftMod
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (Z : Type w) [AddCommGroup Z] [Module (TrivExtTopAlg A)ᵐᵒᵖ Z]
    [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Z] :
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    IsInfinitelyDeloopable (TriangularExtAlg A) (zeroLeftMod A Z) := by
  intro _
  let B := TrivExtTopAlg A
  let Λ := TriangularExtAlg A
  have hA_sp : IsSemiprimaryRing A := isSemiprimaryRing_of_artinAlg R A
  have hAop_sp : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsArtinianRing Bᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
  rcases exists_finite_model_linearEquiv Bᵐᵒᵖ Z with ⟨Z₀, _, _, hZ₀_fin, ⟨eZ⟩⟩
  have hstep1 : ∀ (M : Type u) [AddCommGroup M] [Module Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M],
      ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module Bᵐᵒᵖ W) (_ : Module.Finite Bᵐᵒᵖ W),
        IsStableDirectSummand Λᵐᵒᵖ (zeroLeftMod A M) (syzygy1 Λᵐᵒᵖ (zeroLeftMod A W)) := by
    intro M _ _ _
    obtain ⟨W, _, _, hW_fin, hM_W⟩ := exists_isStableDirectSummand_syzygy1_trivExtTopAlg R A M
    rcases hM_W with ⟨Q', _, _, hQ'_fin, hQ'_proj, hd⟩
    let Q := projCoverMod Bᵐᵒᵖ W
    let π := projCoverMap Bᵐᵒᵖ W
    have hQ_proj : Module.Projective Bᵐᵒᵖ Q := (isProjectiveCover_projCoverMap Bᵐᵒᵖ W).projective
    have hQ_fin : Module.Finite Bᵐᵒᵖ Q := instModuleFiniteProjCoverMod Bᵐᵒᵖ W
    have _ : Module.Projective Λᵐᵒᵖ (zeroLeftMod A Q) := projective_zeroLeftMod A Q
    have hzeroQ_fin : Module.Finite Λᵐᵒᵖ (zeroLeftMod A Q) :=
      moduleFinite_triangularMod A PUnit.{u + 1} Q 0
    let Ψ : zeroLeftMod A Q →ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroLeftMod A W :=
      { toFun := fun x ↦ ⟨PUnit.unit, π x.snd⟩
        map_add' := fun x y ↦ by
          apply TriangularMod.ext
          · rfl
          · exact π.map_add x.snd y.snd
        map_smul' := fun r x ↦ by
          apply TriangularMod.ext
          · rfl
          · change π ((0 : TopMod A PUnit.{u + 1} →ₗ[Bᵐᵒᵖ] Q) _ + op (unop r).snd • x.snd) =
              (0 : TopMod A PUnit.{u + 1} →ₗ[Bᵐᵒᵖ] W) _ + op (unop r).snd • π x.snd
            simp }
    have hΨ_surj : Function.Surjective Ψ := fun y ↦ by
      obtain ⟨q, hq⟩ := (isProjectiveCover_projCoverMap Bᵐᵒᵖ W).surjective y.snd
      refine ⟨⟨PUnit.unit, q⟩, ?_⟩
      apply TriangularMod.ext
      · rfl
      · exact hq
    let eKerΨ : LinearMap.ker Ψ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ]
        zeroLeftMod A (syzygy1 (TrivExtTopAlg A)ᵐᵒᵖ W) :=
      { toFun := fun x ↦
          ⟨PUnit.unit, ⟨x.1.snd, LinearMap.mem_ker.mpr (congr_arg TriangularMod.snd x.2)⟩⟩
        invFun := fun y : zeroLeftMod A (syzygy1 Bᵐᵒᵖ W) ↦
          Subtype.mk (⟨PUnit.unit, y.snd.1⟩ : zeroLeftMod A Q)
            (LinearMap.mem_ker.mpr (by
              apply TriangularMod.ext
              · rfl
              · exact LinearMap.mem_ker.mp y.snd.2))
        left_inv := fun ⟨⟨⟨⟩, q⟩, hx⟩ ↦ rfl
        right_inv := fun ⟨⟨⟩, ⟨q, hq⟩⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r x ↦ by
          apply TriangularMod.ext
          · rfl
          · apply Subtype.ext
            change (0 : TopMod A PUnit.{u + 1} →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] Q)
                (topMk A PUnit.{u + 1} PUnit.unit) + op (unop r).snd • x.1.snd =
              ((0 : TopMod A PUnit.{u + 1} →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ]
                  syzygy1 (TrivExtTopAlg A)ᵐᵒᵖ W)
                (topMk A PUnit.{u + 1} PUnit.unit) +
                op (unop r).snd •
                  ⟨x.1.snd, LinearMap.mem_ker.mpr (congr_arg TriangularMod.snd x.2)⟩).1
            rw [LinearMap.zero_apply, zero_add, LinearMap.zero_apply, zero_add]
            rfl }
    have hkerΨ_syz : IsStableDirectSummand (TriangularExtAlg A)ᵐᵒᵖ (LinearMap.ker Ψ)
        (syzygy1 (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A W)) := by
      have _ : Module.Projective (TriangularExtAlg A)ᵐᵒᵖ
          (projCoverMod (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A W)) :=
        (isProjectiveCover_projCoverMap (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A W)).projective
      let eKers := schanuelKerEquiv (TriangularExtAlg A)ᵐᵒᵖ
        (projCoverMod (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A W)) (zeroLeftMod A Q)
        (projCoverMap (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A W))
        (isProjectiveCover_projCoverMap (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A W)).surjective
        Ψ hΨ_surj
      have hKer_ds : IsDirectSummand (TriangularExtAlg A)ᵐᵒᵖ (LinearMap.ker Ψ)
          (syzygy1 (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A W) × zeroLeftMod A Q) :=
        (IsDirectSummand.inr_prod (TriangularExtAlg A)ᵐᵒᵖ
          (projCoverMod (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A W))
          (LinearMap.ker Ψ)).of_linearEquiv_right eKers.symm
      exact ⟨zeroLeftMod A Q, inferInstance, inferInstance, hzeroQ_fin, inferInstance, hKer_ds⟩
    rcases hd with ⟨s, r, hsr⟩
    let sΛ : zeroLeftMod A M →ₗ[Λᵐᵒᵖ]
        zeroLeftMod A (syzygy1 Bᵐᵒᵖ W) × zeroLeftMod A Q' :=
      { toFun := fun x ↦ (⟨PUnit.unit, (s x.snd).1⟩, ⟨PUnit.unit, (s x.snd).2⟩)
        map_add' := fun x y ↦ by
          apply Prod.ext
          · apply TriangularMod.ext
            · rfl
            · change (s (x.snd + y.snd)).1 = (s x.snd).1 + (s y.snd).1
              rw [s.map_add, Prod.fst_add]
          · apply TriangularMod.ext
            · rfl
            · change (s (x.snd + y.snd)).2 = (s x.snd).2 + (s y.snd).2
              rw [s.map_add, Prod.snd_add]
        map_smul' := fun r' x ↦ by
          rw [RingHom.id_apply]
          apply Prod.ext
          · apply TriangularMod.ext
            · rfl
            · rw [Prod.smul_fst, zeroLeftMod_smul_snd A (syzygy1 Bᵐᵒᵖ W) r',
                zeroLeftMod_smul_snd A M r' x]
              change (s (op (unop r').snd • x.snd)).1 = op (unop r').snd • (s x.snd).1
              rw [s.map_smul]
              rfl
          · apply TriangularMod.ext
            · rfl
            · rw [Prod.smul_snd, zeroLeftMod_smul_snd A Q' r',
                zeroLeftMod_smul_snd A M r' x]
              change (s (op (unop r').snd • x.snd)).2 = op (unop r').snd • (s x.snd).2
              rw [s.map_smul]
              rfl }
    let rΛ : (zeroLeftMod A (syzygy1 Bᵐᵒᵖ W) × zeroLeftMod A Q') →ₗ[Λᵐᵒᵖ]
        zeroLeftMod A M :=
      { toFun := fun y ↦ ⟨PUnit.unit, r (y.1.snd, y.2.snd)⟩
        map_add' := fun y₁ y₂ ↦ by
          apply TriangularMod.ext
          · rfl
          · change r (y₁.1.snd + y₂.1.snd, y₁.2.snd + y₂.2.snd) =
              r (y₁.1.snd, y₁.2.snd) + r (y₂.1.snd, y₂.2.snd)
            rw [← Prod.mk_add_mk, r.map_add]
        map_smul' := fun r' y ↦ by
          rw [RingHom.id_apply]
          apply TriangularMod.ext
          · rfl
          · rw [zeroLeftMod_smul_snd A M r' ⟨PUnit.unit, r (y.1.snd, y.2.snd)⟩]
            dsimp only
            rw [Prod.smul_fst, Prod.smul_snd,
              zeroLeftMod_smul_snd A (syzygy1 Bᵐᵒᵖ W) r' y.1,
              zeroLeftMod_smul_snd A Q' r' y.2, ← Prod.smul_mk, r.map_smul] }
    have _ : Module.Projective Λᵐᵒᵖ (zeroLeftMod A Q') := projective_zeroLeftMod A Q'
    have hzeroQ'_fin : Module.Finite Λᵐᵒᵖ (zeroLeftMod A Q') :=
      moduleFinite_triangularMod A PUnit.{u + 1} Q' 0
    have hM_syzW : IsStableDirectSummand Λᵐᵒᵖ (zeroLeftMod A M)
        (zeroLeftMod A (syzygy1 Bᵐᵒᵖ W)) := by
      refine ⟨zeroLeftMod A Q', inferInstance, inferInstance, hzeroQ'_fin, inferInstance,
        ⟨sΛ, rΛ, ?_⟩⟩
      apply LinearMap.ext
      intro x
      apply TriangularMod.ext
      · rfl
      · change r (s x.snd) = x.snd
        exact LinearMap.congr_fun hsr x.snd
    exact ⟨W, inferInstance, inferInstance, hW_fin,
      (hM_syzW.of_linearEquiv_right eKerΨ.symm).trans hkerΨ_syz⟩
  have hstep : ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module Bᵐᵒᵖ M] [Module.Finite Bᵐᵒᵖ M],
      ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module Bᵐᵒᵖ W) (_ : Module.Finite Bᵐᵒᵖ W),
        IsStableDirectSummand Λᵐᵒᵖ (zeroLeftMod A M) (syzygy Λᵐᵒᵖ k (zeroLeftMod A W)) := by
    intro k
    induction k with
    | zero =>
      intro M _ _ _
      exact ⟨M, inferInstance, inferInstance, inferInstance,
        (IsDirectSummand.refl Λᵐᵒᵖ (zeroLeftMod A M)).isStableDirectSummand.of_linearEquiv_right
          (syzygyZeroEquiv Λᵐᵒᵖ (zeroLeftMod A M)).symm⟩
    | succ k ih =>
      intro M _ _ _
      obtain ⟨W₁, _, _, _, hM_W₁⟩ := hstep1 M
      obtain ⟨W, _, _, _, hW₁_W⟩ := ih W₁
      obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv Λᵐᵒᵖ
        (syzygyZeroEquiv Λᵐᵒᵖ (zeroLeftMod A W₁))
      have e1' : syzygy Λᵐᵒᵖ 1 (zeroLeftMod A W₁) ≃ₗ[Λᵐᵒᵖ] syzygy1 Λᵐᵒᵖ (zeroLeftMod A W₁) :=
        (syzygySuccEquiv Λᵐᵒᵖ 0 (zeroLeftMod A W₁)).trans e1
      have hM_syz1 : IsStableDirectSummand Λᵐᵒᵖ (zeroLeftMod A M)
          (syzygy Λᵐᵒᵖ 1 (zeroLeftMod A W₁)) :=
        hM_W₁.of_linearEquiv_right e1'.symm
      have hW₁_syz1 : IsStableDirectSummand Λᵐᵒᵖ (syzygy Λᵐᵒᵖ 1 (zeroLeftMod A W₁))
          (syzygy Λᵐᵒᵖ 1 (syzygy Λᵐᵒᵖ k (zeroLeftMod A W))) :=
        hW₁_W.map_syzygy 1
      obtain ⟨eadd⟩ := syzygy_add_nonempty_linearEquiv Λᵐᵒᵖ 1 k (zeroLeftMod A W)
      have hW₁_syz : IsStableDirectSummand Λᵐᵒᵖ (syzygy Λᵐᵒᵖ 1 (zeroLeftMod A W₁))
          (syzygy Λᵐᵒᵖ (k + 1) (zeroLeftMod A W)) :=
        (hW₁_syz1.of_linearEquiv_right eadd.symm).of_linearEquiv_right
          (syzygyEquivOfEq Λᵐᵒᵖ (Nat.add_comm 1 k) (zeroLeftMod A W))
      exact ⟨W, inferInstance, inferInstance, inferInstance, hM_syz1.trans hW₁_syz⟩
  intro k _
  rw [← nonpos_iff_eq_zero]
  obtain ⟨W, _, _, _, hZ⟩ := hstep k Z₀
  have hzeroW_fin : Module.Finite Λᵐᵒᵖ (zeroLeftMod A W) :=
    moduleFinite_triangularMod A PUnit.{u + 1} W 0
  rw [kdellMod_eq_of_linearEquiv (TriangularExtAlg A) k (zeroLeftModLinearEquiv A eZ)]
  exact kdellMod_le_of_exists Λ (zeroLeftMod A W)
    ((hZ.of_linearEquiv_left (syzygyZeroEquiv Λᵐᵒᵖ (zeroLeftMod A Z₀))).of_linearEquiv_right
      (syzygyEquivOfEq Λᵐᵒᵖ (Nat.zero_add k).symm (zeroLeftMod A W)))

/-- Iterated Lemma 3.1(2): for every `i ≥ 1` and every finitely generated right `Λ`-module
`(M, N, f)`, `Ω^i_Λ(M, N, f)` decomposes stably as `(Ω^i_A M, 0, 0) × (0, Z_i, 0)` for some
finitely generated right `B`-module `Z_i`. -/
theorem exists_syzygy_triangularMod_decomposition
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    have _ : IsSemiprimaryRing A := isSemiprimaryRing_of_artinAlg R A
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    ∀ (i : ℕ) (_ : 1 ≤ i) (M : Type w) (N : Type t)
      [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]
      [AddCommGroup N] [Module (TrivExtTopAlg A)ᵐᵒᵖ N] [Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ N]
      (f : TopMod A M →ₗ[(TrivExtTopAlg A)ᵐᵒᵖ] N),
      ∃ (Z : Type u) (_ : AddCommGroup Z) (_ : Module (TrivExtTopAlg A)ᵐᵒᵖ Z)
        (_ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ Z),
        IsStableDirectSummand (TriangularExtAlg A)ᵐᵒᵖ
          (syzygy (TriangularExtAlg A)ᵐᵒᵖ i (TriangularMod A M N f))
          (zeroRightMod A (syzygy Aᵐᵒᵖ i M) × zeroLeftMod A Z) ∧
        IsStableDirectSummand (TriangularExtAlg A)ᵐᵒᵖ
          (zeroRightMod A (syzygy Aᵐᵒᵖ i M))
          (syzygy (TriangularExtAlg A)ᵐᵒᵖ i (TriangularMod A M N f)) := by
  intro _ _ _ i hi
  let B := TrivExtTopAlg A
  let Λ := TriangularExtAlg A
  have hBop_art : IsArtinianRing Bᵐᵒᵖ := isArtinianRing_trivExtTopAlg_op R A
  have hAop_noeth : IsNoetherianRing Aᵐᵒᵖ := by
    have _ : IsArtinianRing Aᵐᵒᵖ := isArtinianRing_op_of_artinAlg R A
    exact inferInstance
  have hBop_noeth : IsNoetherianRing Bᵐᵒᵖ := inferInstance
  have hΛop_noeth : IsNoetherianRing Λᵐᵒᵖ := by
    have _ : IsArtinianRing Λᵐᵒᵖ := isArtinianRing_triangularExtAlg_op R A
    exact inferInstance
  induction i with
  | zero => exact absurd hi (by omega)
  | succ i ih =>
    intro M N _ _ _ _ _ _ f
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · obtain ⟨Z, _, _, hZ_fin, h1, h2⟩ := exists_syzygy1_triangularMod_decomposition R A M N f
      obtain ⟨eΛ⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv Λᵐᵒᵖ
        (syzygyZeroEquiv Λᵐᵒᵖ (TriangularMod A M N f))
      have eΛ' : syzygy Λᵐᵒᵖ 1 (TriangularMod A M N f) ≃ₗ[Λᵐᵒᵖ]
          syzygy1 Λᵐᵒᵖ (TriangularMod A M N f) :=
        (syzygySuccEquiv Λᵐᵒᵖ 0 (TriangularMod A M N f)).trans eΛ
      obtain ⟨eA⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv Aᵐᵒᵖ (syzygyZeroEquiv Aᵐᵒᵖ M)
      have eA' : syzygy Aᵐᵒᵖ 1 M ≃ₗ[Aᵐᵒᵖ] syzygy1 Aᵐᵒᵖ M :=
        (syzygySuccEquiv Aᵐᵒᵖ 0 M).trans eA
      let eR := zeroRightModLinearEquiv A eA'
      refine ⟨Z, inferInstance, inferInstance, hZ_fin, ?_, ?_⟩
      · exact ((h1.of_linearEquiv_left eΛ').of_linearEquiv_right
          (eR.symm.prodCongr (LinearEquiv.refl Λᵐᵒᵖ (zeroLeftMod A Z))))
      · exact (h2.of_linearEquiv_left eR).of_linearEquiv_right eΛ'.symm
    · obtain ⟨Z_i, _, _, hZi_fin, h1_i, h2_i⟩ := ih hi_pos M N f
      have hfin_syzAi : Module.Finite Aᵐᵒᵖ (syzygy Aᵐᵒᵖ i M) := moduleFinite_syzygy Aᵐᵒᵖ i M
      obtain ⟨Z', _, _, hZ'_fin, h1_M, h2_M⟩ :=
        exists_syzygy1_triangularMod_decomposition R A (syzygy Aᵐᵒᵖ i M) PUnit.{u + 1} 0
      obtain ⟨Z'', _, _, hZ''_fin, h1_Z, _⟩ :=
        exists_syzygy1_triangularMod_decomposition R A PUnit.{u + 1} Z_i 0
      have hsyz1_sub : Subsingleton (syzygy1 Aᵐᵒᵖ PUnit.{u + 1}) := by
        have hsurj0 : Function.Surjective (0 : PUnit.{u + 1} →ₗ[Aᵐᵒᵖ] PUnit.{u + 1}) :=
          fun ⟨⟩ ↦ ⟨PUnit.unit, rfl⟩
        have hds0 := syzygy1_isDirectSummand_ker_of_projective_surjective Aᵐᵒᵖ hsurj0
        rcases hds0 with ⟨s0, r0, hsr0⟩
        refine ⟨fun x y ↦ ?_⟩
        have hx : r0 (s0 x) = x := LinearMap.congr_fun hsr0 x
        have hy : r0 (s0 y) = y := LinearMap.congr_fun hsr0 y
        have hsxy : s0 x = s0 y := Subtype.ext (Subsingleton.elim _ _)
        rw [← hx, ← hy, hsxy]
      have hzero_sub : Subsingleton (zeroRightMod A (syzygy1 Aᵐᵒᵖ PUnit.{u + 1})) :=
        ⟨fun x y ↦ by
          apply TriangularMod.ext
          · exact Subsingleton.elim _ _
          · rfl⟩
      let eProd : ((zeroRightMod A (syzygy1 Aᵐᵒᵖ (syzygy Aᵐᵒᵖ i M)) × zeroLeftMod A Z') ×
          (zeroRightMod A (syzygy1 Aᵐᵒᵖ PUnit.{u + 1}) × zeroLeftMod A Z'')) ≃ₗ[Λᵐᵒᵖ]
          (zeroRightMod A (syzygy1 Aᵐᵒᵖ (syzygy Aᵐᵒᵖ i M)) × zeroLeftMod A (Z' × Z'')) :=
        { toFun := fun p ↦ ⟨p.1.1, ⟨PUnit.unit, (p.1.2.snd, p.2.2.snd)⟩⟩
          invFun := fun q ↦ ⟨⟨q.1, ⟨PUnit.unit, q.2.snd.1⟩⟩, ⟨0, ⟨PUnit.unit, q.2.snd.2⟩⟩⟩
          left_inv := fun ⟨⟨a, ⟨⟨⟩, b⟩⟩, ⟨c, ⟨⟨⟩, d⟩⟩⟩ ↦ by
            apply Prod.ext
            · rfl
            · apply Prod.ext
              · apply TriangularMod.ext
                · exact Subsingleton.elim _ _
                · rfl
              · rfl
          right_inv := fun ⟨a, ⟨⟨⟩, ⟨b, d⟩⟩⟩ ↦ rfl
          map_add' := fun p₁ p₂ ↦ by
            apply Prod.ext
            · rfl
            · apply TriangularMod.ext <;> rfl
          map_smul' := fun r' p ↦ by
            apply Prod.ext
            · rfl
            · apply TriangularMod.ext
              · rfl
              · apply Prod.ext
                · change (0 : TopMod A PUnit.{u + 1} →ₗ[Bᵐᵒᵖ] Z') _ +
                      op (unop r').snd • p.1.2.snd =
                    ((0 : TopMod A PUnit.{u + 1} →ₗ[Bᵐᵒᵖ] (Z' × Z'')) _ +
                      op (unop r').snd • (p.1.2.snd, p.2.2.snd)).1
                  rw [LinearMap.zero_apply, LinearMap.zero_apply]
                  rfl
                · change (0 : TopMod A PUnit.{u + 1} →ₗ[Bᵐᵒᵖ] Z'') _ +
                    op (unop r').snd • p.2.2.snd =
                    ((0 : TopMod A PUnit.{u + 1} →ₗ[Bᵐᵒᵖ] (Z' × Z'')) _ +
                      op (unop r').snd • (p.1.2.snd, p.2.2.snd)).2
                  rw [LinearMap.zero_apply, LinearMap.zero_apply]
                  rfl }
      have _ : Module.Finite Bᵐᵒᵖ (Z' × Z'') := inferInstance
      obtain ⟨eprod_syz⟩ := syzygy1_prod_nonempty_linearEquiv Λᵐᵒᵖ
        (zeroRightMod A (syzygy Aᵐᵒᵖ i M)) (zeroLeftMod A Z_i)
      have hstep1 : IsStableDirectSummand Λᵐᵒᵖ
          (syzygy1 Λᵐᵒᵖ (syzygy Λᵐᵒᵖ i (TriangularMod A M N f)))
          (zeroRightMod A (syzygy1 Aᵐᵒᵖ (syzygy Aᵐᵒᵖ i M)) × zeroLeftMod A (Z' × Z'')) := by
        have ha : IsStableDirectSummand Λᵐᵒᵖ
            (syzygy1 Λᵐᵒᵖ (syzygy Λᵐᵒᵖ i (TriangularMod A M N f)))
            (syzygy1 Λᵐᵒᵖ (zeroRightMod A (syzygy Aᵐᵒᵖ i M)) ×
              syzygy1 Λᵐᵒᵖ (zeroLeftMod A Z_i)) :=
          h1_i.map_syzygy1.of_linearEquiv_right eprod_syz
        rcases h1_M with ⟨P₁, _, _, hP₁_fin, hP₁_proj, hdM⟩
        rcases h1_Z with ⟨P₂, _, _, hP₂_fin, hP₂_proj, hdZ⟩
        have hcomb : IsStableDirectSummand Λᵐᵒᵖ
            (syzygy1 Λᵐᵒᵖ (zeroRightMod A (syzygy Aᵐᵒᵖ i M)) ×
              syzygy1 Λᵐᵒᵖ (zeroLeftMod A Z_i))
            ((zeroRightMod A (syzygy1 Aᵐᵒᵖ (syzygy Aᵐᵒᵖ i M)) × zeroLeftMod A Z') ×
              (zeroRightMod A (syzygy1 Aᵐᵒᵖ PUnit.{u + 1}) × zeroLeftMod A Z'')) := by
          refine ⟨P₁ × P₂, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
          let eShuf :
              (((zeroRightMod A (syzygy1 Aᵐᵒᵖ (syzygy Aᵐᵒᵖ i M)) × zeroLeftMod A Z') × P₁) ×
                ((zeroRightMod A (syzygy1 Aᵐᵒᵖ PUnit.{u + 1}) × zeroLeftMod A Z'') × P₂)) ≃ₗ[Λᵐᵒᵖ]
              (((zeroRightMod A (syzygy1 Aᵐᵒᵖ (syzygy Aᵐᵒᵖ i M)) × zeroLeftMod A Z') ×
                (zeroRightMod A (syzygy1 Aᵐᵒᵖ PUnit.{u + 1}) × zeroLeftMod A Z'')) ×
                (P₁ × P₂)) :=
            { toFun := fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))
              invFun := fun y ↦ ((y.1.1, y.2.1), (y.1.2, y.2.2))
              left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
              right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          exact (hdM.prodMap hdZ).of_linearEquiv_right eShuf
        exact ha.trans (hcomb.of_linearEquiv_right eProd)
      let eR_succ := zeroRightModLinearEquiv A (syzygySuccEquiv Aᵐᵒᵖ i M)
      refine ⟨Z' × Z'', inferInstance, inferInstance, inferInstance, ?_, ?_⟩
      · exact ((hstep1.of_linearEquiv_left
            (syzygySuccEquiv Λᵐᵒᵖ i (TriangularMod A M N f))).of_linearEquiv_right
          (eR_succ.symm.prodCongr (LinearEquiv.refl Λᵐᵒᵖ (zeroLeftMod A (Z' × Z'')))))
      · exact ((h2_M.of_linearEquiv_left eR_succ).trans h2_i.map_syzygy1).of_linearEquiv_right
          (syzygySuccEquiv Λᵐᵒᵖ i (TriangularMod A M N f)).symm

end Lemma31

end Papers.arxiv_2406_00253
