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

public import PaperLib.RingTheory.Noetherian.FormalTriangular
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Jacobson.Radical
public import Papers.arxiv_2406_00253.BoundsAndGlobalDim

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Multi-Point Triangular Matrix Extension (Construction 2.4)

This module formalizes Construction 2.4 of Ruoyu Guo's *Symmetry of Derived Delooping Level*
(`arXiv:2406.00253v2`): nominal wrappers `TopAlg A` (`S̄ = top A = A / rad A`) and
`TrivExtTopAlg A` (`B = T(S̄)`), the upper triangular matrix algebra
`Λ = FormalTriangular A (TrivExtTopAlg A) (TopAlg A)`, its opposite
`Λᵒᵖ ≃+* FormalTriangular (TrivExtTopAlg A)ᵐᵒᵖ Aᵐᵒᵖ (OpBimodule A (TopAlg A))`, and Artinian
properties over Artin base rings.

## Main definitions and results

* `TopAlg`, `TrivExtTopAlg`: nominal wrappers for `S̄ = top A = A / rad A` and its trivial
  square-zero extension `B = T(S̄)` avoiding global instance collisions on Mathlib quotient and
  trivial-extension types.
* `TriangularExtAlg`, `TriangularLowerAlg`, `triangularExtAlgOpRingEquiv`: the upper triangular
  matrix algebra `Λ = [[A, S̄], [0, B]]`, lower triangular algebra `Ã = [[B, S̄], [0, A]]` /
  `FormalTriangular`, and the opposite-ring transpose isomorphism from
  `PaperLib.RingTheory.Noetherian.FormalTriangular` (Construction 2.4).
* `isArtinianRing_triangularExtAlg`, `isArtinianRing_triangularExtAlg_op`: `Λ` and `Λᵒᵖ` are
  Artinian whenever `A` is an Artin `R`-algebra.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_00253

open CategoryTheory MulOpposite TensorProduct

universe u v w

/-! ### 1. Top Algebra `S̄ = top A` and Trivial Extension `B = T(S̄)` -/

section TopAndTrivExt

/-- Nominal wrapper for the semisimple quotient `S̄ = top A = A / rad A` of a ring `A`. -/
@[ext]
structure TopAlg (A : Type u) [Ring A] : Type u where
  /-- Wrap a quotient element of `A ⧸ Ring.jacobson A`. -/
  ofQuot ::
  /-- Underlying quotient element in `A ⧸ Ring.jacobson A`. -/
  toQuot : A ⧸ Ring.jacobson A

namespace TopAlg

variable {A : Type u} [Ring A]

@[simp] theorem toQuot_ofQuot (q : A ⧸ Ring.jacobson A) : (ofQuot q).toQuot = q := rfl
@[simp] theorem ofQuot_toQuot (x : TopAlg A) : ofQuot x.toQuot = x := rfl

instance instRing : Ring (TopAlg A) where
  add x y := ⟨x.toQuot + y.toQuot⟩
  zero := ⟨0⟩
  one := ⟨1⟩
  mul x y := ⟨x.toQuot * y.toQuot⟩
  neg x := ⟨-x.toQuot⟩
  sub x y := ⟨x.toQuot - y.toQuot⟩
  nsmul n x := ⟨n • x.toQuot⟩
  zsmul z x := ⟨z • x.toQuot⟩
  natCast n := ⟨n⟩
  intCast z := ⟨z⟩
  add_assoc x y z := congrArg ofQuot (add_assoc x.toQuot y.toQuot z.toQuot)
  zero_add x := congrArg ofQuot (zero_add x.toQuot)
  add_zero x := congrArg ofQuot (add_zero x.toQuot)
  nsmul_zero x := congrArg ofQuot (zero_smul ℕ x.toQuot)
  nsmul_succ n x := congrArg ofQuot (succ_nsmul x.toQuot n)
  add_comm x y := congrArg ofQuot (add_comm x.toQuot y.toQuot)
  left_distrib x y z := congrArg ofQuot (left_distrib x.toQuot y.toQuot z.toQuot)
  right_distrib x y z := congrArg ofQuot (right_distrib x.toQuot y.toQuot z.toQuot)
  zero_mul x := congrArg ofQuot (zero_mul x.toQuot)
  mul_zero x := congrArg ofQuot (mul_zero x.toQuot)
  mul_assoc x y z := congrArg ofQuot (mul_assoc x.toQuot y.toQuot z.toQuot)
  one_mul x := congrArg ofQuot (one_mul x.toQuot)
  mul_one x := congrArg ofQuot (mul_one x.toQuot)
  natCast_zero := congrArg ofQuot Nat.cast_zero
  natCast_succ n := congrArg ofQuot (Nat.cast_succ n)
  intCast_ofNat n := congrArg ofQuot (Int.cast_natCast n)
  intCast_negSucc n := congrArg ofQuot (Int.cast_negSucc n)
  sub_eq_add_neg x y := congrArg ofQuot (sub_eq_add_neg x.toQuot y.toQuot)
  zsmul_zero' x := congrArg ofQuot (zero_zsmul x.toQuot)
  zsmul_succ' n x := congrArg ofQuot (SubNegMonoid.zsmul_succ' n x.toQuot)
  zsmul_neg' n x := congrArg ofQuot (SubNegMonoid.zsmul_neg' n x.toQuot)
  neg_add_cancel x := congrArg ofQuot (neg_add_cancel x.toQuot)

@[simp] theorem zero_toQuot : (0 : TopAlg A).toQuot = 0 := rfl
@[simp] theorem one_toQuot : (1 : TopAlg A).toQuot = 1 := rfl
@[simp] theorem add_toQuot (x y : TopAlg A) : (x + y).toQuot = x.toQuot + y.toQuot := rfl
@[simp] theorem neg_toQuot (x : TopAlg A) : (-x).toQuot = -x.toQuot := rfl
@[simp] theorem sub_toQuot (x y : TopAlg A) : (x - y).toQuot = x.toQuot - y.toQuot := rfl
@[simp] theorem mul_toQuot (x y : TopAlg A) : (x * y).toQuot = x.toQuot * y.toQuot := rfl

@[simp] theorem ofQuot_zero : (ofQuot 0 : TopAlg A) = 0 := rfl
@[simp] theorem ofQuot_one : (ofQuot 1 : TopAlg A) = 1 := rfl
@[simp] theorem ofQuot_add (p q : A ⧸ Ring.jacobson A) :
    (ofQuot (p + q) : TopAlg A) = ofQuot p + ofQuot q := rfl
@[simp] theorem ofQuot_neg (q : A ⧸ Ring.jacobson A) :
    (ofQuot (-q) : TopAlg A) = -ofQuot q := rfl
@[simp] theorem ofQuot_sub (p q : A ⧸ Ring.jacobson A) :
    (ofQuot (p - q) : TopAlg A) = ofQuot p - ofQuot q := rfl
@[simp] theorem ofQuot_mul (p q : A ⧸ Ring.jacobson A) :
    (ofQuot (p * q) : TopAlg A) = ofQuot p * ofQuot q := rfl

end TopAlg

/-- Canonical ring isomorphism `TopAlg A ≃+* (A ⧸ Ring.jacobson A)`. -/
def topAlgRingEquiv (A : Type u) [Ring A] : TopAlg A ≃+* (A ⧸ Ring.jacobson A) where
  toFun := TopAlg.toQuot
  invFun := TopAlg.ofQuot
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Canonical quotient ring homomorphism `A →+* TopAlg A`. -/
def topAlgMkHom (A : Type u) [Ring A] : A →+* TopAlg A :=
  (topAlgRingEquiv A).symm.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson A))

@[simp]
theorem topAlgMkHom_apply (A : Type u) [Ring A] (a : A) :
    topAlgMkHom A a = TopAlg.ofQuot (Ideal.Quotient.mk (Ring.jacobson A) a) := rfl

theorem topAlgMkHom_surjective (A : Type u) [Ring A] : Function.Surjective (topAlgMkHom A) :=
  (topAlgRingEquiv A).symm.surjective.comp Ideal.Quotient.mk_surjective

instance instRingHomSurjectiveTopAlgMkHom (A : Type u) [Ring A] :
    RingHomSurjective (topAlgMkHom A) :=
  ⟨topAlgMkHom_surjective A⟩

theorem topAlgMkHom_eq_zero_iff (A : Type u) [Ring A] {a : A} :
    topAlgMkHom A a = 0 ↔ a ∈ Ring.jacobson A := by
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congr_arg TopAlg.toQuot h)
  · intro h
    exact congr_arg TopAlg.ofQuot (Ideal.Quotient.eq_zero_iff_mem.mpr h)

instance instIsSemisimpleRingTopAlg (A : Type u) [Ring A] [IsSemiprimaryRing A] :
    IsSemisimpleRing (TopAlg A) :=
  (topAlgRingEquiv A).isSemisimpleRing_iff.mpr IsSemiprimaryRing.isSemisimpleRing

instance instModuleTopAlgLeft (A : Type u) [Ring A] : Module A (TopAlg A) :=
  Module.compHom (TopAlg A) (topAlgMkHom A)

@[simp]
theorem smul_topAlg_left (A : Type u) [Ring A] (a : A) (s : TopAlg A) :
    a • s = topAlgMkHom A a * s := rfl

instance instModuleTopAlgRight (A : Type u) [Ring A] : Module Aᵐᵒᵖ (TopAlg A) where
  smul a s := s * topAlgMkHom A (unop a)
  one_smul s := by
    change s * topAlgMkHom A 1 = s
    rw [map_one, mul_one]
  mul_smul a₁ a₂ s := by
    change s * topAlgMkHom A (unop a₂ * unop a₁) =
      (s * topAlgMkHom A (unop a₂)) * topAlgMkHom A (unop a₁)
    rw [map_mul, mul_assoc]
  smul_zero _ := zero_mul _
  smul_add _ _ _ := add_mul _ _ _
  add_smul a₁ a₂ s := by
    change s * topAlgMkHom A (unop a₁ + unop a₂) =
      s * topAlgMkHom A (unop a₁) + s * topAlgMkHom A (unop a₂)
    rw [map_add, mul_add]
  zero_smul s := by
    change s * topAlgMkHom A 0 = 0
    rw [map_zero, mul_zero]

@[simp]
theorem smul_topAlg_right (A : Type u) [Ring A] (a : Aᵐᵒᵖ) (s : TopAlg A) :
    a • s = s * topAlgMkHom A (unop a) := rfl

instance instModuleTopAlgOpOp (A : Type u) [Ring A] : Module Aᵐᵒᵖᵐᵒᵖ (TopAlg A) :=
  Module.compHom (TopAlg A) ((topAlgMkHom A).comp (RingEquiv.opOp A).symm.toRingHom)

@[simp]
theorem smul_topAlg_opOp (A : Type u) [Ring A] (a : Aᵐᵒᵖᵐᵒᵖ) (s : TopAlg A) :
    a • s = topAlgMkHom A (unop (unop a)) * s := rfl

/-- Non-instance `R`-algebra structure on `TopAlg A` induced by `[Algebra R A]` (kept non-instance
so setting `R = A` never collides with `instModuleTopAlgLeft`). -/
@[instance_reducible]
def topAlgAlgebraOfAlgebra (R : Type v) [CommRing R] (A : Type u) [Ring A] [Algebra R A] :
    Algebra R (TopAlg A) where
  smul r x := (topAlgMkHom A).comp (algebraMap R A) r * x
  algebraMap := (topAlgMkHom A).comp (algebraMap R A)
  commutes' r x := by
    obtain ⟨a, rfl⟩ := topAlgMkHom_surjective A x
    change topAlgMkHom A (algebraMap R A r) * topAlgMkHom A a =
      topAlgMkHom A a * topAlgMkHom A (algebraMap R A r)
    rw [← map_mul, ← map_mul, Algebra.commutes r a]
  smul_def' _ _ := rfl

theorem moduleFinite_topAlg (R : Type v) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    [Module.Finite R A] :
    @Module.Finite R (TopAlg A) _ _ (topAlgAlgebraOfAlgebra R A).toModule := by
  let _ : Algebra R (TopAlg A) := topAlgAlgebraOfAlgebra R A
  let f : A →ₗ[R] TopAlg A :=
    { toFun := topAlgMkHom A
      map_add' := map_add _
      map_smul' := fun r a ↦ by
        change topAlgMkHom A (r • a) = r • topAlgMkHom A a
        rw [Algebra.smul_def, Algebra.smul_def]
        exact map_mul _ _ _ }
  exact Module.Finite.of_surjective f (topAlgMkHom_surjective A)

/-- Nominal wrapper for the trivial square-zero extension `B = T(S̄) = S̄ ⋉ S̄` of
`S̄ = top A`. -/
structure TrivExtTopAlg (A : Type u) [Ring A] : Type u where
  /-- Wrap an element of `TrivSqZeroExt (TopAlg A) (TopAlg A)`. -/
  ofTriv ::
  /-- Underlying element of `TrivSqZeroExt (TopAlg A) (TopAlg A)`. -/
  toTriv : TrivSqZeroExt (TopAlg A) (TopAlg A)

namespace TrivExtTopAlg

variable {A : Type u} [Ring A]

/-- First coordinate in `TopAlg A`. -/
def fst (x : TrivExtTopAlg A) : TopAlg A := x.toTriv.fst
/-- Second coordinate in `TopAlg A`. -/
def snd (x : TrivExtTopAlg A) : TopAlg A := x.toTriv.snd
/-- Diagonal embedding `TopAlg A → TrivExtTopAlg A`. -/
def inl (a : TopAlg A) : TrivExtTopAlg A := ⟨TrivSqZeroExt.inl a⟩
/-- Square-zero ideal embedding `TopAlg A → TrivExtTopAlg A`. -/
def inr (c : TopAlg A) : TrivExtTopAlg A := ⟨TrivSqZeroExt.inr c⟩

@[ext]
theorem ext' {x y : TrivExtTopAlg A} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  congrArg ofTriv (TrivSqZeroExt.ext h1 h2)

@[simp] theorem toTriv_ofTriv (t : TrivSqZeroExt (TopAlg A) (TopAlg A)) :
    (ofTriv t).toTriv = t := rfl
@[simp] theorem ofTriv_toTriv (x : TrivExtTopAlg A) : ofTriv x.toTriv = x := rfl

instance instRing : Ring (TrivExtTopAlg A) where
  add x y := ⟨x.toTriv + y.toTriv⟩
  zero := ⟨0⟩
  one := ⟨1⟩
  mul x y := ⟨x.toTriv * y.toTriv⟩
  neg x := ⟨-x.toTriv⟩
  sub x y := ⟨x.toTriv - y.toTriv⟩
  nsmul n x := ⟨n • x.toTriv⟩
  zsmul z x := ⟨z • x.toTriv⟩
  natCast n := ⟨n⟩
  intCast z := ⟨z⟩
  add_assoc x y z := congrArg ofTriv (add_assoc x.toTriv y.toTriv z.toTriv)
  zero_add x := congrArg ofTriv (zero_add x.toTriv)
  add_zero x := congrArg ofTriv (add_zero x.toTriv)
  nsmul_zero x := congrArg ofTriv (zero_smul ℕ x.toTriv)
  nsmul_succ n x := congrArg ofTriv (succ_nsmul x.toTriv n)
  add_comm x y := congrArg ofTriv (add_comm x.toTriv y.toTriv)
  left_distrib x y z := congrArg ofTriv (left_distrib x.toTriv y.toTriv z.toTriv)
  right_distrib x y z := congrArg ofTriv (right_distrib x.toTriv y.toTriv z.toTriv)
  zero_mul x := congrArg ofTriv (zero_mul x.toTriv)
  mul_zero x := congrArg ofTriv (mul_zero x.toTriv)
  mul_assoc x y z := congrArg ofTriv (mul_assoc x.toTriv y.toTriv z.toTriv)
  one_mul x := congrArg ofTriv (one_mul x.toTriv)
  mul_one x := congrArg ofTriv (mul_one x.toTriv)
  natCast_zero := congrArg ofTriv Nat.cast_zero
  natCast_succ n := congrArg ofTriv (Nat.cast_succ n)
  intCast_ofNat n := congrArg ofTriv (Int.cast_natCast n)
  intCast_negSucc n := congrArg ofTriv (Int.cast_negSucc n)
  sub_eq_add_neg x y := congrArg ofTriv (sub_eq_add_neg x.toTriv y.toTriv)
  zsmul_zero' x := congrArg ofTriv (zero_zsmul x.toTriv)
  zsmul_succ' n x := congrArg ofTriv (SubNegMonoid.zsmul_succ' n x.toTriv)
  zsmul_neg' n x := congrArg ofTriv (SubNegMonoid.zsmul_neg' n x.toTriv)
  neg_add_cancel x := congrArg ofTriv (neg_add_cancel x.toTriv)

@[simp] theorem zero_fst : (0 : TrivExtTopAlg A).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : TrivExtTopAlg A).snd = 0 := rfl
@[simp] theorem one_fst : (1 : TrivExtTopAlg A).fst = 1 := rfl
@[simp] theorem one_snd : (1 : TrivExtTopAlg A).snd = 0 := rfl
@[simp] theorem add_fst (x y : TrivExtTopAlg A) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : TrivExtTopAlg A) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst (x : TrivExtTopAlg A) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd (x : TrivExtTopAlg A) : (-x).snd = -x.snd := rfl
@[simp] theorem sub_fst (x y : TrivExtTopAlg A) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem sub_snd (x y : TrivExtTopAlg A) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem mul_fst (x y : TrivExtTopAlg A) : (x * y).fst = x.fst * y.fst := rfl
@[simp] theorem mul_snd (x y : TrivExtTopAlg A) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl
@[simp] theorem inl_fst (a : TopAlg A) : (inl a).fst = a := rfl
@[simp] theorem inl_snd (a : TopAlg A) : (inl a).snd = 0 := rfl
@[simp] theorem inr_fst (c : TopAlg A) : (inr c).fst = 0 := rfl
@[simp] theorem inr_snd (c : TopAlg A) : (inr c).snd = c := rfl
@[simp] theorem inl_zero : (inl 0 : TrivExtTopAlg A) = 0 := by apply ext' <;> simp
@[simp] theorem inl_one : (inl 1 : TrivExtTopAlg A) = 1 := by apply ext' <;> simp
@[simp] theorem inr_zero : (inr 0 : TrivExtTopAlg A) = 0 := by apply ext' <;> simp
@[simp] theorem inl_add (a b : TopAlg A) : inl (a + b) = inl a + inl b := by apply ext' <;> simp
@[simp] theorem inr_add (a b : TopAlg A) : inr (a + b) = inr a + inr b := by apply ext' <;> simp
@[simp] theorem inl_mul (a b : TopAlg A) : inl (a * b) = inl a * inl b := by apply ext' <;> simp
@[simp] theorem inr_mul_inr (a b : TopAlg A) : inr a * inr b = 0 := by apply ext' <;> simp
@[simp] theorem inl_mul_inr (a b : TopAlg A) : inl a * inr b = inr (a * b) := by
  apply ext' <;> simp
@[simp] theorem inr_mul_inl (a b : TopAlg A) : inr a * inl b = inr (a * b) := by
  apply ext' <;> simp

end TrivExtTopAlg

/-- Canonical ring isomorphism `TrivExtTopAlg A ≃+* TrivSqZeroExt (TopAlg A) (TopAlg A)`. -/
def trivExtTopAlgRingEquiv (A : Type u) [Ring A] :
    TrivExtTopAlg A ≃+* TrivSqZeroExt (TopAlg A) (TopAlg A) where
  toFun := TrivExtTopAlg.toTriv
  invFun := TrivExtTopAlg.ofTriv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Canonical projection `T(S̄) →+* S̄` for the non-commutative ring `S̄ = top A`. -/
def trivExtTopAlgFstHom (A : Type u) [Ring A] : TrivExtTopAlg A →+* TopAlg A where
  toFun := TrivExtTopAlg.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem trivExtTopAlgFstHom_apply (A : Type u) [Ring A] (x : TrivExtTopAlg A) :
    trivExtTopAlgFstHom A x = x.fst := rfl

/-- Canonical diagonal inclusion `S̄ →+* T(S̄)`. -/
def trivExtTopAlgInlHom (A : Type u) [Ring A] : TopAlg A →+* TrivExtTopAlg A where
  toFun := TrivExtTopAlg.inl
  map_one' := TrivExtTopAlg.inl_one
  map_mul' := TrivExtTopAlg.inl_mul
  map_zero' := TrivExtTopAlg.inl_zero
  map_add' := TrivExtTopAlg.inl_add

@[simp]
theorem trivExtTopAlgInlHom_apply (A : Type u) [Ring A] (a : TopAlg A) :
    trivExtTopAlgInlHom A a = TrivExtTopAlg.inl a := rfl

instance instModuleTrivExtTopAlgLeft (A : Type u) [Ring A] :
    Module (TrivExtTopAlg A) (TopAlg A) :=
  Module.compHom (TopAlg A) (trivExtTopAlgFstHom A)

@[simp]
theorem smul_trivExtTopAlg_left (A : Type u) [Ring A] (b : TrivExtTopAlg A) (s : TopAlg A) :
    b • s = b.fst * s := rfl

instance instModuleTrivExtTopAlgRight (A : Type u) [Ring A] :
    Module (TrivExtTopAlg A)ᵐᵒᵖ (TopAlg A) where
  smul b s := s * (unop b).fst
  one_smul s := mul_one s
  mul_smul _ _ s := (mul_assoc s _ _).symm
  smul_zero _ := zero_mul _
  smul_add _ _ _ := add_mul _ _ _
  add_smul _ _ _ := mul_add _ _ _
  zero_smul _ := mul_zero _

@[simp]
theorem smul_trivExtTopAlg_right (A : Type u) [Ring A] (b : (TrivExtTopAlg A)ᵐᵒᵖ)
    (s : TopAlg A) : b • s = s * (unop b).fst := rfl

instance instSMulCommClassATrivExtOp (A : Type u) [Ring A] :
    SMulCommClass A (TrivExtTopAlg A)ᵐᵒᵖ (TopAlg A) where
  smul_comm a b s := (mul_assoc (topAlgMkHom A a) s (unop b).fst).symm

instance instSMulCommClassTrivExtAOp (A : Type u) [Ring A] :
    SMulCommClass (TrivExtTopAlg A) Aᵐᵒᵖ (TopAlg A) where
  smul_comm b a s := (mul_assoc b.fst s (topAlgMkHom A (unop a))).symm

instance instSMulCommClassTrivExtOpAOpOp (A : Type u) [Ring A] :
    SMulCommClass (TrivExtTopAlg A)ᵐᵒᵖ Aᵐᵒᵖᵐᵒᵖ (TopAlg A) where
  smul_comm b a s := mul_assoc (topAlgMkHom A (unop (unop a))) s (unop b).fst

/-- Non-instance `R`-algebra structure on `TrivExtTopAlg A` induced by `[Algebra R A]` (kept
non-instance to avoid `Module R` diamonds). -/
@[instance_reducible]
def trivExtTopAlgAlgebraOfAlgebra (R : Type v) [CommRing R] (A : Type u) [Ring A] [Algebra R A] :
    Algebra R (TrivExtTopAlg A) where
  smul r x := (trivExtTopAlgInlHom A).comp ((topAlgAlgebraOfAlgebra R A).algebraMap) r * x
  algebraMap := (trivExtTopAlgInlHom A).comp ((topAlgAlgebraOfAlgebra R A).algebraMap)
  commutes' r x := by
    let _ : Algebra R (TopAlg A) := topAlgAlgebraOfAlgebra R A
    apply TrivExtTopAlg.ext'
    · change (algebraMap R (TopAlg A) r * x.fst) = x.fst * algebraMap R (TopAlg A) r
      exact Algebra.commutes r x.fst
    · change (algebraMap R (TopAlg A) r * x.snd + 0 * x.fst) =
        x.fst * 0 + x.snd * algebraMap R (TopAlg A) r
      rw [zero_mul, mul_zero, add_zero, zero_add]
      exact Algebra.commutes r x.snd
  smul_def' _ _ := rfl

theorem moduleFinite_trivExtTopAlg (R : Type v) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    [Module.Finite R A] :
    @Module.Finite R (TrivExtTopAlg A) _ _ (trivExtTopAlgAlgebraOfAlgebra R A).toModule := by
  let _ : Algebra R (TopAlg A) := topAlgAlgebraOfAlgebra R A
  let _ : Algebra R (TrivExtTopAlg A) := trivExtTopAlgAlgebraOfAlgebra R A
  let _ : Module.Finite R (TopAlg A) := moduleFinite_topAlg R A
  let e : TrivExtTopAlg A ≃ₗ[R] TopAlg A × TopAlg A :=
    { toFun := fun b ↦ (b.fst, b.snd)
      invFun := fun p ↦ TrivExtTopAlg.inl p.1 + TrivExtTopAlg.inr p.2
      left_inv := fun _ ↦ by apply TrivExtTopAlg.ext' <;> simp
      right_inv := fun _ ↦ by apply Prod.ext <;> simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r b ↦ by
        rw [RingHom.id_apply]
        apply Prod.ext
        · change (algebraMap R (TrivExtTopAlg A) r * b).fst = r • b.fst
          simp only [TrivExtTopAlg.mul_fst]
          exact (Algebra.smul_def r b.fst).symm
        · change (algebraMap R (TrivExtTopAlg A) r * b).snd = r • b.snd
          simp only [TrivExtTopAlg.mul_snd]
          have h0 : (algebraMap R (TrivExtTopAlg A) r).snd = 0 := rfl
          rw [h0, zero_mul, add_zero]
          exact (Algebra.smul_def r b.snd).symm }
  have _ : Module.Finite R (TopAlg A × TopAlg A) := Module.Finite.prod
  exact Module.Finite.equiv e.symm

end TopAndTrivExt

/-! ### 2. Triangular Matrix Algebra `Λ` and Opposite Algebra `Λᵒᵖ` -/

section TriangularConstruction

/-- The upper triangular matrix algebra `Λ = [[A, S̄], [0, B]]` associated to `A`, built directly
on `FormalTriangular`. -/
abbrev TriangularExtAlg (A : Type u) [Ring A] : Type u :=
  FormalTriangular A (TrivExtTopAlg A) (TopAlg A)

/-- The transposed formal triangular matrix algebra `[[B, S̄], [0, A]]` associated to `A`. -/
abbrev TriangularLowerAlg (A : Type u) [Ring A] : Type u :=
  FormalTriangular (TrivExtTopAlg A) A (TopAlg A)

/-- Anti-isomorphism `Λᵒᵖ ≃+* [[Bᵒᵖ, S̄], [0, Aᵒᵖ]]` realized via
`FormalTriangular.opRingEquiv`. -/
def triangularExtAlgOpRingEquiv (A : Type u) [Ring A] :
    (TriangularExtAlg A)ᵐᵒᵖ ≃+*
      FormalTriangular (TrivExtTopAlg A)ᵐᵒᵖ Aᵐᵒᵖ (FormalTriangular.OpBimodule A (TopAlg A)) :=
  FormalTriangular.opRingEquiv A (TrivExtTopAlg A) (TopAlg A)

/-- Diagonal `R`-algebra structure map `R →+* TriangularExtAlg A`. -/
def triangularExtAlgAlgebraMap (R : Type v) [CommRing R] (A : Type u) [Ring A]
    [Algebra R A] : R →+* TriangularExtAlg A where
  toFun r := ⟨algebraMap R A r, 0, (trivExtTopAlgAlgebraOfAlgebra R A).algebraMap r⟩
  map_one' := by apply FormalTriangular.ext <;> simp
  map_mul' r₁ r₂ := by
    apply FormalTriangular.ext
    · exact map_mul (algebraMap R A) r₁ r₂
    · simp
    · exact map_mul (trivExtTopAlgAlgebraOfAlgebra R A).algebraMap r₁ r₂
  map_zero' := by apply FormalTriangular.ext <;> simp
  map_add' r₁ r₂ := by apply FormalTriangular.ext <;> simp

instance instAlgebraTriangularExtAlg (R : Type v) [CommRing R] (A : Type u) [Ring A]
    [Algebra R A] : Algebra R (TriangularExtAlg A) where
  smul r x := triangularExtAlgAlgebraMap R A r * x
  algebraMap := triangularExtAlgAlgebraMap R A
  commutes' r x := by
    let _ : Algebra R (TopAlg A) := topAlgAlgebraOfAlgebra R A
    let _ : Algebra R (TrivExtTopAlg A) := trivExtTopAlgAlgebraOfAlgebra R A
    apply FormalTriangular.ext
    · exact Algebra.commutes r x.fst
    · change algebraMap R A r • x.offDiag + op x.snd • (0 : TopAlg A) =
        x.fst • (0 : TopAlg A) +
          op ((trivExtTopAlgAlgebraOfAlgebra R A).algebraMap r) • x.offDiag
      rw [smul_zero, smul_zero, add_zero, zero_add]
      change topAlgMkHom A (algebraMap R A r) * x.offDiag =
        x.offDiag * topAlgMkHom A (algebraMap R A r)
      exact Algebra.commutes r x.offDiag
    · exact Algebra.commutes r x.snd
  smul_def' _ _ := rfl

private def triangularExtAlgLinearEquivProd (R : Type v) [CommRing R] (A : Type u) [Ring A]
    [Algebra R A] :
    let _ : Algebra R (TopAlg A) := topAlgAlgebraOfAlgebra R A
    let _ : Algebra R (TrivExtTopAlg A) := trivExtTopAlgAlgebraOfAlgebra R A
    TriangularExtAlg A ≃ₗ[R] A × TopAlg A × TrivExtTopAlg A :=
  let _ : Algebra R (TopAlg A) := topAlgAlgebraOfAlgebra R A
  let _ : Algebra R (TrivExtTopAlg A) := trivExtTopAlgAlgebraOfAlgebra R A
  { toFun := fun x ↦ (x.fst, x.offDiag, x.snd)
    invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun r x ↦ by
      rw [RingHom.id_apply]
      apply Prod.ext
      · change algebraMap R A r * x.fst = r • x.fst
        exact (Algebra.smul_def r x.fst).symm
      · apply Prod.ext
        · change algebraMap R A r • x.offDiag + op x.snd • (0 : TopAlg A) =
            topAlgMkHom A (algebraMap R A r) * x.offDiag
          rw [smul_zero, add_zero]
          rfl
        · change (trivExtTopAlgAlgebraOfAlgebra R A).algebraMap r * x.snd = r • x.snd
          exact (Algebra.smul_def r x.snd).symm }

/-- Over an Artin `R`-algebra `A`, `TriangularExtAlg A` is finitely generated over `R`. -/
theorem moduleFinite_triangularExtAlg (R : Type v) [CommRing R] (A : Type u) [Ring A]
    [Algebra R A] [Module.Finite R A] :
    Module.Finite R (TriangularExtAlg A) := by
  let _ : Algebra R (TopAlg A) := topAlgAlgebraOfAlgebra R A
  let _ : Algebra R (TrivExtTopAlg A) := trivExtTopAlgAlgebraOfAlgebra R A
  have _ : Module.Finite R (TopAlg A) := moduleFinite_topAlg R A
  have _ : Module.Finite R (TrivExtTopAlg A) := moduleFinite_trivExtTopAlg R A
  have _ : Module.Finite R (TopAlg A × TrivExtTopAlg A) := Module.Finite.prod
  have _ : Module.Finite R (A × TopAlg A × TrivExtTopAlg A) := Module.Finite.prod
  exact Module.Finite.equiv (triangularExtAlgLinearEquivProd R A).symm

/-- Over an Artin `R`-algebra `A`, `TriangularExtAlg A` is Artinian. -/
theorem isArtinianRing_triangularExtAlg (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    IsArtinianRing (TriangularExtAlg A) := by
  have _ : Module.Finite R (TriangularExtAlg A) := moduleFinite_triangularExtAlg R A
  have hart : IsArtinian R (TriangularExtAlg A) := isArtinian_of_fg_of_artinian'
  have hArt := isArtinian_of_tower R (S := TriangularExtAlg A) hart
  exact ⟨hArt.apply⟩

/-- Over an Artin `R`-algebra `A`, `(TriangularExtAlg A)ᵐᵒᵖ` is Artinian. -/
theorem isArtinianRing_triangularExtAlg_op (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    IsArtinianRing (TriangularExtAlg A)ᵐᵒᵖ := by
  have _ : Module.Finite R (TriangularExtAlg A) := moduleFinite_triangularExtAlg R A
  have _ : Module.Finite R (TriangularExtAlg A)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  have hart : IsArtinian R (TriangularExtAlg A)ᵐᵒᵖ := isArtinian_of_fg_of_artinian'
  have hArt := isArtinian_of_tower R (S := (TriangularExtAlg A)ᵐᵒᵖ) hart
  exact ⟨hArt.apply⟩

end TriangularConstruction

end Papers.arxiv_2406_00253
