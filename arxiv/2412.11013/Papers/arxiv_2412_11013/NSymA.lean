module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, "A Hopf algebra
   generalization of the symmetric functions in partially commutative variables",
   arXiv:2412.11013, https://arxiv.org/abs/2412.11013. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11013.ClassicalNSym
public import Papers.arxiv_2412_11013.PSentences

import Mathlib.Data.Finset.Sigma

/-!
# Colored Noncommutative Symmetric Functions (`NSymA`)

Formalization of the Hopf algebra of sentences and colored noncommutative symmetric functions
`NSymA A` (`NSym_A`) over `ℚ`, its complete homogeneous basis `nsymAH` (`H_I`), universal property,
size grading, graded connected bialgebra and Hopf algebra structures, antipode formula
`S(H_I) = ∑_{J ⪯ I^r} (-1)^{ℓ(J)} H_J`, reversal and complement involutions, and the uncoloring
Hopf morphism `nsymAUncolor : NSymA A →ₐc[ℚ] ClassicalNSym` (together with its unary-alphabet
Hopf isomorphism `nsymAUncolorEquiv`) for Spencer Daugherty's paper *A Hopf algebra generalization
of the symmetric functions in partially commutative variables* (`arXiv:2412.11013v1`).

## Main declarations

- **Carrier, basis, universal property & grading**: `NSymA`, `nsymAEquiv`, `nsymAH`,
  `nsymAHWord`, `nsymACoeffH`, `nsymABasisH`, `nsymALift`, `nsymAGrade`, `nsymADecompose`,
  `instDecompositionNsymAGrade`.
- **Bialgebra & Hopf algebra**: `nsymAHListOpt`, `comulHomNSymA`, `counitHomNSymA`,
  `comulHomNSymA_nsymAH`, `instBialgebraNSymA`, `comul_nsymAH`, `counit_nsymAH`,
  `instGradedAlgebraNsymAGrade`, `instIsConnectedGradedNSymA`, `instHopfAlgebraNSymA`.
- **Antipode**: `refines_nil_right`, `refines_singleton_right_iff`, `refines_append_right_iff`,
  `antipode_nsymAHWord`, `antipode_nsymAH`.
- **Reversal, complement & uncoloring**: `nsymARev`, `nsymARev_nsymARev`, `nsymARev_mul`,
  `nsymAComp`, `nsymAComp_nsymAComp`, `compPNatOfSentence`, `sentenceOfCompPNat`,
  `nsymAUncolorAlgHom`, `nsymAUncolor`, `nsymAUncolorEquiv`, `nsymAUncolor_bijective`.

## Source correspondence

- `arXiv:2412.11013v1`, Section 2.4.1 (`main.tex` L409–L420) & Section 4 (`main.tex` L2367–L2374):
  `NSymA`, `nsymAH`, `nsymAH_mul`, `comul_nsymAH`, `antipode_nsymAH`, `nsymARev`, `nsymAComp`,
  `nsymAUncolor`, `nsymAUncolorEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11013

open TensorProduct Coalgebra Bialgebra Finset
open scoped Coalgebra

/-! ### Part 1: Carrier, Basis, Universal Property, and Size Grading -/

section CarrierAndGrading

/-- Colored noncommutative symmetric functions `NSym_A` over `ℚ`: the `ℚ`-algebra freely generated
by noncommuting elements `H_w` indexed by nonempty colored words `w : NonemptyWord A`. -/
@[ext]
structure NSymA (A : Type*) where
  /-- The underlying element of `MonoidAlgebra ℚ (FreeMonoid (NonemptyWord A))`. -/
  toMonoidAlgebra : MonoidAlgebra ℚ (FreeMonoid (NonemptyWord A))

namespace NSymA

variable {A : Type*}

theorem toMonoidAlgebra_injective : Function.Injective (toMonoidAlgebra (A := A)) :=
  fun _ _ h ↦ NSymA.ext h

noncomputable instance instZero : Zero (NSymA A) := ⟨⟨0⟩⟩
noncomputable instance instOne : One (NSymA A) := ⟨⟨1⟩⟩
noncomputable instance instAdd : Add (NSymA A) :=
  ⟨fun x y ↦ ⟨x.toMonoidAlgebra + y.toMonoidAlgebra⟩⟩
noncomputable instance instNeg : Neg (NSymA A) := ⟨fun x ↦ ⟨-x.toMonoidAlgebra⟩⟩
noncomputable instance instSub : Sub (NSymA A) :=
  ⟨fun x y ↦ ⟨x.toMonoidAlgebra - y.toMonoidAlgebra⟩⟩
noncomputable instance instMul : Mul (NSymA A) :=
  ⟨fun x y ↦ ⟨x.toMonoidAlgebra * y.toMonoidAlgebra⟩⟩
noncomputable instance instSMulNat : SMul ℕ (NSymA A) := ⟨fun n x ↦ ⟨n • x.toMonoidAlgebra⟩⟩
noncomputable instance instSMulInt : SMul ℤ (NSymA A) := ⟨fun z x ↦ ⟨z • x.toMonoidAlgebra⟩⟩
noncomputable instance instSMulRat : SMul ℚ (NSymA A) := ⟨fun q x ↦ ⟨q • x.toMonoidAlgebra⟩⟩

noncomputable instance instAddCommGroup : AddCommGroup (NSymA A) where
  add_assoc _ _ _ := NSymA.ext (add_assoc _ _ _)
  zero_add _ := NSymA.ext (zero_add _)
  add_zero _ := NSymA.ext (add_zero _)
  nsmul n x := n • x
  nsmul_zero _ := NSymA.ext (zero_smul ℕ _)
  nsmul_succ _ _ := NSymA.ext (succ_nsmul _ _)
  zsmul z x := z • x
  zsmul_zero' _ := NSymA.ext (zero_smul ℤ _)
  zsmul_succ' n x := NSymA.ext (SubNegMonoid.zsmul_succ' n x.toMonoidAlgebra)
  zsmul_neg' n x := NSymA.ext (SubNegMonoid.zsmul_neg' n x.toMonoidAlgebra)
  neg_add_cancel _ := NSymA.ext (neg_add_cancel _)
  add_comm _ _ := NSymA.ext (add_comm _ _)
  sub_eq_add_neg _ _ := NSymA.ext (sub_eq_add_neg _ _)

noncomputable instance instRing : Ring (NSymA A) where
  __ := instAddCommGroup
  mul_assoc _ _ _ := NSymA.ext (mul_assoc _ _ _)
  one_mul _ := NSymA.ext (one_mul _)
  mul_one _ := NSymA.ext (mul_one _)
  left_distrib _ _ _ := NSymA.ext (left_distrib _ _ _)
  right_distrib _ _ _ := NSymA.ext (right_distrib _ _ _)
  zero_mul _ := NSymA.ext (zero_mul _)
  mul_zero _ := NSymA.ext (mul_zero _)
  natCast n := ⟨(n : MonoidAlgebra ℚ (FreeMonoid (NonemptyWord A)))⟩
  natCast_zero := NSymA.ext Nat.cast_zero
  natCast_succ n := NSymA.ext (Nat.cast_succ n)
  intCast z := ⟨(z : MonoidAlgebra ℚ (FreeMonoid (NonemptyWord A)))⟩
  intCast_ofNat n := NSymA.ext (Int.cast_natCast n)
  intCast_negSucc n := NSymA.ext (Int.cast_negSucc n)
  npow n x := ⟨x.toMonoidAlgebra ^ n⟩
  npow_zero _ := NSymA.ext (pow_zero _)
  npow_succ n x := NSymA.ext (pow_succ x.toMonoidAlgebra n)

noncomputable instance instAlgebraRat : Algebra ℚ (NSymA A) where
  algebraMap :=
    { toFun := fun q ↦ ⟨algebraMap ℚ (MonoidAlgebra ℚ (FreeMonoid (NonemptyWord A))) q⟩
      map_one' := NSymA.ext (map_one _)
      map_mul' := fun _ _ ↦ NSymA.ext (map_mul _ _ _)
      map_zero' := NSymA.ext (map_zero _)
      map_add' := fun _ _ ↦ NSymA.ext (map_add _ _ _) }
  commutes' q x := NSymA.ext (Algebra.commutes q x.toMonoidAlgebra)
  smul_def' q x := NSymA.ext (Algebra.smul_def q x.toMonoidAlgebra)

@[simp] theorem toMonoidAlgebra_zero : (0 : NSymA A).toMonoidAlgebra = 0 := rfl
@[simp] theorem toMonoidAlgebra_one : (1 : NSymA A).toMonoidAlgebra = 1 := rfl
@[simp] theorem toMonoidAlgebra_add (x y : NSymA A) :
    (x + y).toMonoidAlgebra = x.toMonoidAlgebra + y.toMonoidAlgebra := rfl
@[simp] theorem toMonoidAlgebra_neg (x : NSymA A) : (-x).toMonoidAlgebra = -x.toMonoidAlgebra := rfl
@[simp] theorem toMonoidAlgebra_sub (x y : NSymA A) :
    (x - y).toMonoidAlgebra = x.toMonoidAlgebra - y.toMonoidAlgebra := rfl
@[simp] theorem toMonoidAlgebra_mul (x y : NSymA A) :
    (x * y).toMonoidAlgebra = x.toMonoidAlgebra * y.toMonoidAlgebra := rfl
@[simp] theorem toMonoidAlgebra_smul (q : ℚ) (x : NSymA A) :
    (q • x).toMonoidAlgebra = q • x.toMonoidAlgebra := rfl
@[simp] theorem toMonoidAlgebra_algebraMap (q : ℚ) :
    (algebraMap ℚ (NSymA A) q).toMonoidAlgebra =
      algebraMap ℚ (MonoidAlgebra ℚ (FreeMonoid (NonemptyWord A))) q := rfl

end NSymA

variable {A : Type*}

/-- Algebra equivalence identifying `NSymA A` with
`MonoidAlgebra ℚ (FreeMonoid (NonemptyWord A))`. -/
noncomputable def nsymAEquiv : NSymA A ≃ₐ[ℚ] MonoidAlgebra ℚ (FreeMonoid (NonemptyWord A)) where
  toFun := NSymA.toMonoidAlgebra
  invFun := NSymA.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem nsymAEquiv_apply (x : NSymA A) : nsymAEquiv x = x.toMonoidAlgebra := rfl
@[simp] theorem nsymAEquiv_symm_apply (x : MonoidAlgebra ℚ (FreeMonoid (NonemptyWord A))) :
    nsymAEquiv.symm x = ⟨x⟩ := rfl

/-- Colored complete homogeneous basis element `H_I` in `NSymA A`, indexed by a sentence `I`. -/
noncomputable def nsymAH (I : Sentence A) : NSymA A :=
  ⟨MonoidAlgebra.single (FreeMonoid.ofList I) 1⟩

theorem nsymAH_def (I : Sentence A) :
    nsymAH I = ⟨MonoidAlgebra.single (FreeMonoid.ofList I) 1⟩ := rfl

@[simp] theorem toMonoidAlgebra_nsymAH (I : Sentence A) :
    (nsymAH I).toMonoidAlgebra = MonoidAlgebra.single (FreeMonoid.ofList I) 1 := rfl

@[simp] theorem nsymAH_nil : nsymAH ([] : Sentence A) = 1 := rfl

theorem nsymAH_mul (I J : Sentence A) : nsymAH I * nsymAH J = nsymAH (I ++ J) :=
  NSymA.ext (by simp)

/-- Single-word generator `H_w = H_{(w)}` in `NSymA A`. -/
noncomputable def nsymAHWord (w : NonemptyWord A) : NSymA A := nsymAH [w]

theorem nsymAHWord_def (w : NonemptyWord A) : nsymAHWord w = nsymAH [w] := rfl

theorem nsymAH_cons (w : NonemptyWord A) (I : Sentence A) :
    nsymAH (w :: I) = nsymAHWord w * nsymAH I := by
  rw [nsymAHWord_def, nsymAH_mul, List.singleton_append]

theorem nsymAH_prod (I : Sentence A) : (I.map nsymAHWord).prod = nsymAH I := by
  induction I with
  | nil => simp
  | cons w I ih => rw [List.map_cons, List.prod_cons, ih, ← nsymAH_cons]

theorem nsymAH_injective : Function.Injective (nsymAH (A := A)) := fun _ _ h ↦
  congrArg FreeMonoid.toList
    ((MonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).mp (congrArg NSymA.toMonoidAlgebra h))

@[simp] theorem nsymAH_inj {I J : Sentence A} : nsymAH I = nsymAH J ↔ I = J :=
  nsymAH_injective.eq_iff

@[simp] theorem nsymAH_ne_zero (I : Sentence A) : nsymAH I ≠ 0 := fun h ↦
  MonoidAlgebra.single_ne_zero.mpr (one_ne_zero (α := ℚ)) (congrArg NSymA.toMonoidAlgebra h)

/-- Linear coordinate functional extracting `[H_I](x)` in `NSymA A`. -/
noncomputable def nsymACoeffH (I : Sentence A) : NSymA A →ₗ[ℚ] ℚ where
  toFun x := x.toMonoidAlgebra.coeff (FreeMonoid.ofList I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nsymACoeffH_def (I : Sentence A) (x : NSymA A) :
    nsymACoeffH I x = x.toMonoidAlgebra.coeff (FreeMonoid.ofList I) := rfl

@[simp] theorem nsymACoeffH_nsymAH (I J : Sentence A) [Decidable (J = I)] :
    nsymACoeffH I (nsymAH J) = if J = I then 1 else 0 := by
  classical
  rw [nsymACoeffH_def, toMonoidAlgebra_nsymAH, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : J = I
  · subst h; simp
  · have hne : FreeMonoid.ofList J ≠ FreeMonoid.ofList I :=
      fun heq ↦ h (congrArg FreeMonoid.toList heq)
    rw [ite_eq_right hne, ite_eq_right h]

theorem nsymACoeffH_nsymAH_self (I : Sentence A) : nsymACoeffH I (nsymAH I) = 1 := by
  classical simp

theorem nsymACoeffH_nsymAH_of_ne {I J : Sentence A} (h : J ≠ I) :
    nsymACoeffH I (nsymAH J) = 0 := by
  classical simp [h]

theorem ext_nsymACoeffH {x y : NSymA A}
    (h : ∀ I : Sentence A, nsymACoeffH I x = nsymACoeffH I y) : x = y := by
  apply NSymA.ext
  ext m
  simpa only [nsymACoeffH_def, FreeMonoid.ofList_toList] using h m.toList

/-- Colored complete homogeneous basis `{H_I}` of `NSymA A`. -/
noncomputable def nsymABasisH : Module.Basis (Sentence A) ℚ (NSymA A) :=
  ((MonoidAlgebra.basis (FreeMonoid (NonemptyWord A)) ℚ).reindex FreeMonoid.toListEquiv).map
    nsymAEquiv.symm.toLinearEquiv

@[simp] theorem nsymABasisH_apply (I : Sentence A) : nsymABasisH I = nsymAH I := by
  rw [nsymABasisH, Module.Basis.map_apply, Module.Basis.reindex_apply, MonoidAlgebra.basis_apply]
  rfl

@[simp] theorem nsymABasisH_repr_apply (x : NSymA A) (I : Sentence A) :
    nsymABasisH.repr x I = nsymACoeffH I x := by
  rw [nsymABasisH, Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.repr_reindex_apply]
  rfl

theorem eq_sum_nsymACoeffH_smul_nsymAH (x : NSymA A) :
    x = ∑ I ∈ (nsymABasisH.repr x).support, nsymACoeffH I x • nsymAH I := by
  conv_lhs => rw [← nsymABasisH.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [nsymABasisH_repr_apply, nsymABasisH_apply]

/-- Universal `ℚ`-algebra homomorphism out of `NSymA A` sending `H_w` to `f w`. -/
noncomputable def nsymALift {B : Type*} [Semiring B] [Algebra ℚ B] (f : NonemptyWord A → B) :
    NSymA A →ₐ[ℚ] B :=
  (MonoidAlgebra.lift ℚ B (FreeMonoid (NonemptyWord A)) (FreeMonoid.lift f)).comp
    nsymAEquiv.toAlgHom

theorem nsymALift_def {B : Type*} [Semiring B] [Algebra ℚ B] (f : NonemptyWord A → B) :
    nsymALift f =
      (MonoidAlgebra.lift ℚ B (FreeMonoid (NonemptyWord A)) (FreeMonoid.lift f)).comp
        nsymAEquiv.toAlgHom := rfl

@[simp] theorem nsymALift_nsymAH {B : Type*} [Semiring B] [Algebra ℚ B]
    (f : NonemptyWord A → B) (I : Sentence A) :
    nsymALift f (nsymAH I) = (I.map f).prod := by
  change MonoidAlgebra.lift ℚ B (FreeMonoid (NonemptyWord A)) (FreeMonoid.lift f)
      (MonoidAlgebra.single (FreeMonoid.ofList I) 1) = (I.map f).prod
  rw [MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_ofList]

@[simp] theorem nsymALift_nsymAHWord {B : Type*} [Semiring B] [Algebra ℚ B]
    (f : NonemptyWord A → B) (w : NonemptyWord A) :
    nsymALift f (nsymAHWord w) = f w := by
  rw [nsymAHWord_def, nsymALift_nsymAH, List.map_singleton, List.prod_singleton]

theorem nsymA_algHom_ext {B : Type*} [Semiring B] [Algebra ℚ B]
    {φ₁ φ₂ : NSymA A →ₐ[ℚ] B}
    (h : ∀ w : NonemptyWord A, φ₁ (nsymAHWord w) = φ₂ (nsymAHWord w)) : φ₁ = φ₂ := by
  have hlin : φ₁.toLinearMap = φ₂.toLinearMap := nsymABasisH.ext fun I ↦ by
    simp only [nsymABasisH_apply, AlgHom.toLinearMap_apply]
    induction I with
    | nil => simp
    | cons w I ih => rw [nsymAH_cons, map_mul, map_mul, h w, ih]
  ext x
  exact DFunLike.congr_fun hlin x

/-- Degree-`n` homogeneous submodule of `NSymA A`, consisting of elements supported on sentences of
total color size `n`. -/
noncomputable def nsymAGrade (n : ℕ) : Submodule ℚ (NSymA A) where
  carrier := {x | ∀ I : Sentence A, I.size ≠ n → nsymACoeffH I x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy I hI := by rw [map_add, hx I hI, hy I hI, add_zero]
  smul_mem' _ _ hx I hI := by rw [map_smul, hx I hI, smul_zero]

@[simp] theorem mem_nsymAGrade_iff {n : ℕ} {x : NSymA A} :
    x ∈ nsymAGrade n ↔ ∀ I : Sentence A, I.size ≠ n → nsymACoeffH I x = 0 :=
  Iff.rfl

theorem nsymAH_mem_nsymAGrade (I : Sentence A) : nsymAH I ∈ nsymAGrade I.size := by
  classical
  intro J hJ
  rw [nsymACoeffH_nsymAH, ite_eq_right]
  rintro rfl
  exact hJ rfl

theorem nsymAH_mem_nsymAGrade_of_eq {I : Sentence A} {n : ℕ} (h : I.size = n) :
    nsymAH I ∈ nsymAGrade n :=
  h ▸ nsymAH_mem_nsymAGrade I

theorem nsymAHWord_mem_nsymAGrade (w : NonemptyWord A) : nsymAHWord w ∈ nsymAGrade w.size := by
  simpa [nsymAHWord_def, Sentence.size_singleton] using nsymAH_mem_nsymAGrade [w]

theorem size_eq_of_mem_support_of_mem_nsymAGrade {n : ℕ} {x : NSymA A} (hx : x ∈ nsymAGrade n)
    {I : Sentence A} (hI : I ∈ (nsymABasisH.repr x).support) : I.size = n := by
  by_contra hne
  exact Finsupp.mem_support_iff.mp hI (by rw [nsymABasisH_repr_apply]; exact hx I hne)

/-- Decomposition linear map for the size grading on `NSymA A`. -/
noncomputable def nsymADecompose : NSymA A →ₗ[ℚ] DirectSum ℕ (fun n ↦ nsymAGrade (A := A) n) :=
  nsymABasisH.constr ℚ fun I ↦
    DirectSum.lof ℚ ℕ (fun n ↦ nsymAGrade (A := A) n) I.size ⟨nsymAH I, nsymAH_mem_nsymAGrade I⟩

@[simp] theorem nsymADecompose_nsymAH (I : Sentence A) :
    nsymADecompose (nsymAH I) =
      DirectSum.lof ℚ ℕ (fun n ↦ nsymAGrade (A := A) n) I.size
        ⟨nsymAH I, nsymAH_mem_nsymAGrade I⟩ := by
  simpa [nsymADecompose] using nsymABasisH.constr_basis (S := ℚ)
    (fun J ↦ DirectSum.lof ℚ ℕ (fun n ↦ nsymAGrade (A := A) n) J.size
      ⟨nsymAH J, nsymAH_mem_nsymAGrade J⟩) I

theorem nsymADecompose_nsymAH_of_size_eq {I : Sentence A} {n : ℕ} (h : I.size = n) :
    nsymADecompose (nsymAH I) =
      DirectSum.lof ℚ ℕ (fun m ↦ nsymAGrade (A := A) m) n
        ⟨nsymAH I, nsymAH_mem_nsymAGrade_of_eq h⟩ := by
  subst h; exact nsymADecompose_nsymAH I

noncomputable instance instDecompositionNsymAGrade :
    DirectSum.Decomposition (nsymAGrade (A := A)) :=
  DirectSum.Decomposition.ofLinearMap nsymAGrade nsymADecompose
    (nsymABasisH.ext fun I ↦ by simp)
    (DirectSum.linearMap_ext ℚ fun n ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof]
      have hx_eq := eq_sum_nsymACoeffH_smul_nsymAH x.1
      conv_lhs => rw [hx_eq]
      rw [map_sum, ← Finset.sum_attach (nsymABasisH.repr x.1).support]
      have hterm : ∀ I : {I : Sentence A // I ∈ (nsymABasisH.repr x.1).support},
          nsymADecompose (nsymACoeffH I.1 x.1 • nsymAH I.1) =
            DirectSum.lof ℚ ℕ (fun m ↦ nsymAGrade (A := A) m) n
              (nsymACoeffH I.1 x.1 • ⟨nsymAH I.1, nsymAH_mem_nsymAGrade_of_eq
                (size_eq_of_mem_support_of_mem_nsymAGrade x.2 I.2)⟩) := fun I ↦ by
        rw [map_smul, nsymADecompose_nsymAH_of_size_eq
          (size_eq_of_mem_support_of_mem_nsymAGrade x.2 I.2), ← map_smul]
      rw [Finset.sum_congr rfl (fun I _ ↦ hterm I), ← map_sum]
      congr 1
      ext1
      simp only [Submodule.coe_sum, SetLike.val_smul]
      exact (Finset.sum_attach (nsymABasisH.repr x.1).support
        (fun I ↦ nsymACoeffH I x.1 • nsymAH I)).trans hx_eq.symm)

end CarrierAndGrading

/-! ### Part 2: Bialgebra and Hopf Algebra Structure (§2.4.1) -/

section BialgebraAndHopf

variable {A : Type*}

/-- Sends the empty list `[]` to `1` and a nonempty color list `l` to `H_l` in `NSymA A`. -/
noncomputable def nsymAHListOpt : List A → NSymA A
  | [] => 1
  | a :: l => nsymAHWord ⟨a :: l, List.cons_ne_nil a l⟩

@[simp] theorem nsymAHListOpt_nil : nsymAHListOpt ([] : List A) = 1 := rfl

theorem nsymAHListOpt_of_ne_nil {l : List A} (hl : l ≠ []) :
    nsymAHListOpt l = nsymAHWord ⟨l, hl⟩ := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

@[simp] theorem nsymAH_flatten_singleton (l : List A) :
    nsymAH (WeakSentence.flatten [l]) = nsymAHListOpt l := by
  cases l <;> rfl

theorem nsymAHListOpt_mem_nsymAGrade (l : List A) : nsymAHListOpt l ∈ nsymAGrade l.length := by
  cases l with
  | nil => rw [nsymAHListOpt_nil, List.length_nil, ← nsymAH_nil]; exact nsymAH_mem_nsymAGrade []
  | cons a t => exact nsymAHWord_mem_nsymAGrade ⟨a :: t, List.cons_ne_nil a t⟩

theorem nsymAHListOpt_mem_nsymAGrade_of_eq {l : List A} {n : ℕ} (h : l.length = n) :
    nsymAHListOpt l ∈ nsymAGrade n :=
  h ▸ nsymAHListOpt_mem_nsymAGrade l

theorem sum_rightContainedFinset_singleton {M : Type*} [AddCommMonoid M]
    (w : NonemptyWord A) (g : WeakSentence A → WeakSentence A → M) :
    ∑ J ∈ WeakSentence.rightContainedFinset [w], g (WeakSentence.rightDiv [w] J) J =
      ∑ p ∈ Finset.antidiagonal w.size, g [w.val.take p.1] [w.val.drop p.1] := by
  symm
  refine Finset.sum_bij (fun p _ ↦ ([w.val.drop p.1] : WeakSentence A)) ?_ ?_ ?_ ?_
  · intro p _
    rw [WeakSentence.mem_rightContainedFinset_iff, WeakSentence.rightContained_cons,
      WeakSentence.rightContained_nil_right]
    exact ⟨List.drop_suffix _ _, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hs₁ := Finset.mem_antidiagonal.mp hp₁
    have hs₂ := Finset.mem_antidiagonal.mp hp₂
    have hlen := congrArg List.length (List.head_eq_of_cons_eq heq)
    simp only [List.length_drop, ← NonemptyWord.size_def] at hlen
    exact Prod.ext (by omega) (by omega)
  · intro J hJ
    rw [WeakSentence.mem_rightContainedFinset_iff] at hJ
    have hlen : J.length = 1 := hJ.1
    rcases J with _ | ⟨v, _ | _⟩
    · simp at hlen
    · rcases (WeakSentence.rightContained_cons.mp hJ).1 with ⟨u, hu⟩
      have huv : u.length + v.length = w.size := by
        rw [← List.length_append, hu, NonemptyWord.size_def]
      refine ⟨(u.length, v.length), Finset.mem_antidiagonal.mpr huv, ?_⟩
      dsimp only
      rw [← hu, List.drop_left]
    · simp at hlen
  · intro p hp
    have hs := Finset.mem_antidiagonal.mp hp
    have htake : w.size - (w.val.drop p.1).length = p.1 := by
      rw [List.length_drop, ← NonemptyWord.size_def]; omega
    rw [WeakSentence.rightDiv_cons, WeakSentence.rightDiv_nil_left, htake]

/-- Comultiplication `ℚ`-algebra homomorphism on `NSymA A`, defined on single-word generators by
`Δ(H_w) = ∑_{J ⊆_R (w)} H_{flatten((w) /_R J)} ⊗ H_{flatten(J)}`. -/
noncomputable def comulHomNSymA : NSymA A →ₐ[ℚ] NSymA A ⊗[ℚ] NSymA A :=
  nsymALift fun w : NonemptyWord A ↦
    ∑ J ∈ WeakSentence.rightContainedFinset [w],
      nsymAH ((WeakSentence.rightDiv [w] J).flatten) ⊗ₜ[ℚ] nsymAH J.flatten

/-- Counit `ℚ`-algebra homomorphism on `NSymA A`, sending every generator `H_w` to `0`. -/
noncomputable def counitHomNSymA : NSymA A →ₐ[ℚ] ℚ :=
  nsymALift fun _ : NonemptyWord A ↦ (0 : ℚ)

theorem comulHomNSymA_nsymAHWord_eq_antidiagonal (w : NonemptyWord A) :
    comulHomNSymA (nsymAHWord w) =
      ∑ p ∈ Finset.antidiagonal w.size,
        nsymAHListOpt (w.val.take p.1) ⊗ₜ[ℚ] nsymAHListOpt (w.val.drop p.1) := by
  rw [comulHomNSymA, nsymALift_nsymAHWord,
    sum_rightContainedFinset_singleton w (fun U V ↦ nsymAH U.flatten ⊗ₜ[ℚ] nsymAH V.flatten)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [nsymAH_flatten_singleton, nsymAH_flatten_singleton]

theorem comulHomNSymA_nsymAHListOpt (l : List A) :
    comulHomNSymA (nsymAHListOpt l) =
      ∑ p ∈ Finset.antidiagonal l.length,
        nsymAHListOpt (l.take p.1) ⊗ₜ[ℚ] nsymAHListOpt (l.drop p.1) := by
  cases l with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons a t => exact comulHomNSymA_nsymAHWord_eq_antidiagonal ⟨a :: t, List.cons_ne_nil a t⟩

theorem counitHomNSymA_nsymAHListOpt (l : List A) :
    counitHomNSymA (nsymAHListOpt l) = if l.length = 0 then 1 else 0 := by
  cases l with
  | nil => simp
  | cons a t =>
    change counitHomNSymA (nsymAHWord ⟨a :: t, List.cons_ne_nil a t⟩) =
      if (a :: t).length = 0 then 1 else 0
    rw [counitHomNSymA, nsymALift_nsymAHWord, List.length_cons, ite_eq_right (Nat.succ_ne_zero _)]

/-- Multiplicative coproduct formula on all colored complete homogeneous basis elements:
`Δ(H_I) = ∑_{J ⊆_R I} H_{flatten(I /_R J)} ⊗ H_{flatten(J)}`. -/
theorem comulHomNSymA_nsymAH (I : Sentence A) :
    comulHomNSymA (nsymAH I) =
      ∑ J ∈ WeakSentence.rightContainedFinset I,
        nsymAH ((WeakSentence.rightDiv I J).flatten) ⊗ₜ[ℚ] nsymAH J.flatten := by
  induction I with
  | nil =>
    have hrc : WeakSentence.rightContainedFinset ([] : Sentence A) = {[]} := by ext J; simp
    rw [nsymAH_nil, map_one, hrc, Finset.sum_singleton, WeakSentence.rightDiv_nil_left,
      WeakSentence.flatten_nil, nsymAH_nil, Algebra.TensorProduct.one_def]
  | cons w I ih =>
    have hw : comulHomNSymA (nsymAHWord w) = ∑ J₁ ∈ WeakSentence.rightContainedFinset [w],
        nsymAH ((WeakSentence.rightDiv [w] J₁).flatten) ⊗ₜ[ℚ] nsymAH J₁.flatten := by
      rw [comulHomNSymA, nsymALift_nsymAHWord]
    rw [nsymAH_cons, map_mul, hw, ih, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ p.1 ++ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h₁, h₂⟩
      rw [WeakSentence.mem_rightContainedFinset_iff] at h₁ h₂ ⊢
      have hlen₁ : p.1.length = 1 := h₁.1
      rcases h1 : p.1 with _ | ⟨v, _ | _⟩
      · rw [h1] at hlen₁; simp at hlen₁
      · rw [h1] at h₁
        exact WeakSentence.rightContained_cons.mpr
          ⟨(WeakSentence.rightContained_cons.mp h₁).1, h₂⟩
      · rw [h1] at hlen₁; simp at hlen₁
    · intro p₁ hp₁ p₂ hp₂ heq
      have hl : p₁.1.length = p₂.1.length :=
        (WeakSentence.mem_rightContainedFinset_iff.mp (Finset.mem_product.mp hp₁).1).1.trans
          (WeakSentence.mem_rightContainedFinset_iff.mp (Finset.mem_product.mp hp₂).1).1.symm
      exact Prod.ext (List.append_inj_left heq hl) (List.append_inj_right heq hl)
    · intro J hJ
      rw [WeakSentence.mem_rightContainedFinset_iff] at hJ
      have hlen : J.length = (w :: I).length := hJ.1
      rcases J with _ | ⟨v, J₂⟩
      · simp at hlen
      · obtain ⟨hv, hJ₂⟩ := WeakSentence.rightContained_cons.mp hJ
        refine ⟨([v], J₂), Finset.mem_product.mpr ⟨?_,
          WeakSentence.mem_rightContainedFinset_iff.mpr hJ₂⟩, rfl⟩
        rw [WeakSentence.mem_rightContainedFinset_iff, WeakSentence.rightContained_cons,
          WeakSentence.rightContained_nil_right]
        exact ⟨hv, rfl⟩
    · intro p hp
      have hlen₁ : p.1.length = 1 :=
        (WeakSentence.mem_rightContainedFinset_iff.mp (Finset.mem_product.mp hp).1).1
      rcases h1 : p.1 with _ | ⟨v, _ | _⟩
      · rw [h1] at hlen₁; simp at hlen₁
      · rw [Algebra.TensorProduct.tmul_mul_tmul, nsymAH_mul, nsymAH_mul,
          ← WeakSentence.flatten_append, ← WeakSentence.flatten_append,
          WeakSentence.rightDiv_cons, WeakSentence.rightDiv_nil_left, List.singleton_append,
          List.singleton_append, WeakSentence.rightDiv_cons]
      · rw [h1] at hlen₁; simp at hlen₁

noncomputable instance instBialgebraNSymA : Bialgebra ℚ (NSymA A) :=
  .ofAlgHom comulHomNSymA counitHomNSymA
    (nsymA_algHom_ext fun w ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, comulHomNSymA_nsymAHWord_eq_antidiagonal,
        map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comulHomNSymA_nsymAHListOpt,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, Algebra.TensorProduct.assoc_tmul]
      let f : ℕ → ℕ → ℕ → NSymA A ⊗[ℚ] (NSymA A ⊗[ℚ] NSymA A) := fun i j _ ↦
        nsymAHListOpt (w.val.take i) ⊗ₜ[ℚ]
          (nsymAHListOpt ((w.val.drop i).take j) ⊗ₜ[ℚ] nsymAHListOpt (w.val.drop (i + j)))
      have hlhs :
          (∑ p ∈ Finset.antidiagonal w.size, ∑ q ∈ Finset.antidiagonal (w.val.take p.1).length,
            nsymAHListOpt ((w.val.take p.1).take q.1) ⊗ₜ[ℚ]
              (nsymAHListOpt ((w.val.take p.1).drop q.1) ⊗ₜ[ℚ]
                nsymAHListOpt (w.val.drop p.1))) =
            ∑ p ∈ Finset.antidiagonal w.size, ∑ q ∈ Finset.antidiagonal p.1, f q.1 q.2 p.2 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_sum := Finset.mem_antidiagonal.mp hp
        have htl : (w.val.take p.1).length = p.1 := by
          rw [List.length_take, ← NonemptyWord.size_def]; omega
        rw [htl]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hq_sum := Finset.mem_antidiagonal.mp hq
        have htt : (w.val.take p.1).take q.1 = w.val.take q.1 := by
          rw [List.take_take, min_eq_left (by omega)]
        have hdt : (w.val.take p.1).drop q.1 = (w.val.drop q.1).take q.2 := by
          rw [List.drop_take, show p.1 - q.1 = q.2 by omega]
        dsimp only [f]
        rw [htt, hdt, hq_sum]
      have hrhs :
          (∑ p ∈ Finset.antidiagonal w.size, ∑ q ∈ Finset.antidiagonal (w.val.drop p.1).length,
            nsymAHListOpt (w.val.take p.1) ⊗ₜ[ℚ]
              (nsymAHListOpt ((w.val.drop p.1).take q.1) ⊗ₜ[ℚ]
                nsymAHListOpt ((w.val.drop p.1).drop q.1))) =
            ∑ p ∈ Finset.antidiagonal w.size, ∑ q ∈ Finset.antidiagonal p.2, f p.1 q.1 q.2 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_sum := Finset.mem_antidiagonal.mp hp
        have hdl : (w.val.drop p.1).length = p.2 := by
          rw [List.length_drop, ← NonemptyWord.size_def]; omega
        rw [hdl]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [f]; rw [List.drop_drop]
      rw [hlhs, hrhs]
      exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst w.size f)
    (nsymA_algHom_ext fun w ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, comulHomNSymA_nsymAHWord_eq_antidiagonal,
        map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rw [Finset.sum_eq_single (0, w.size)]
      · simp [nsymAHListOpt_of_ne_nil w.ne_nil]
      · intro p hp hne
        have hp_sum := Finset.mem_antidiagonal.mp hp
        have htl : (w.val.take p.1).length ≠ 0 := by
          rw [List.length_take, ← NonemptyWord.size_def, min_eq_left (by omega)]
          exact fun h0 ↦ hne (Prod.ext h0 (by omega))
        rw [counitHomNSymA_nsymAHListOpt, ite_eq_right htl, TensorProduct.zero_tmul]
      · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add w.size)) hnot)
    (nsymA_algHom_ext fun w ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, comulHomNSymA_nsymAHWord_eq_antidiagonal,
        map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rw [Finset.sum_eq_single (w.size, 0)]
      · have htw : w.val.take w.size = w.val := List.take_length
        have hdl0 : (w.val.drop w.size).length = 0 := by
          rw [List.length_drop, ← NonemptyWord.size_def, Nat.sub_self]
        rw [counitHomNSymA_nsymAHListOpt, ite_eq_left hdl0, htw, nsymAHListOpt_of_ne_nil w.ne_nil]
        simp
      · intro p hp hne
        have hp_sum := Finset.mem_antidiagonal.mp hp
        have hdl : (w.val.drop p.1).length ≠ 0 := by
          rw [List.length_drop, ← NonemptyWord.size_def]
          have hp2 : p.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
          omega
        rw [counitHomNSymA_nsymAHListOpt, ite_eq_right hdl, TensorProduct.tmul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero w.size)) hnot)

@[simp] theorem comul_nsymAH (I : Sentence A) :
    Coalgebra.comul (R := ℚ) (nsymAH I) =
      ∑ J ∈ WeakSentence.rightContainedFinset I,
        nsymAH ((WeakSentence.rightDiv I J).flatten) ⊗ₜ[ℚ] nsymAH J.flatten :=
  comulHomNSymA_nsymAH I

theorem comul_nsymAHWord_eq_antidiagonal (w : NonemptyWord A) :
    Coalgebra.comul (R := ℚ) (nsymAHWord w) =
      ∑ p ∈ Finset.antidiagonal w.size,
        nsymAHListOpt (w.val.take p.1) ⊗ₜ[ℚ] nsymAHListOpt (w.val.drop p.1) :=
  comulHomNSymA_nsymAHWord_eq_antidiagonal w

@[simp] theorem counit_nsymAHWord (w : NonemptyWord A) :
    Coalgebra.counit (R := ℚ) (nsymAHWord w) = 0 := by
  change counitHomNSymA (nsymAHWord w) = 0
  rw [counitHomNSymA, nsymALift_nsymAHWord]

theorem counit_nsymAH_nil : Coalgebra.counit (R := ℚ) (nsymAH ([] : Sentence A)) = 1 := by
  simp

theorem counit_nsymAH_of_ne_nil {I : Sentence A} (hI : I ≠ []) :
    Coalgebra.counit (R := ℚ) (nsymAH I) = 0 := by
  rcases List.exists_cons_of_ne_nil hI with ⟨w, I', rfl⟩
  rw [nsymAH_cons, Bialgebra.counit_mul, counit_nsymAHWord, zero_mul]

@[simp] theorem counit_nsymAH (I : Sentence A) [Decidable (I = [])] :
    Coalgebra.counit (R := ℚ) (nsymAH I) = if I = [] then 1 else 0 := by
  cases I with
  | nil => simp
  | cons w I' =>
    rw [ite_eq_right (List.cons_ne_nil w I')]
    exact counit_nsymAH_of_ne_nil (List.cons_ne_nil w I')

theorem size_rightDiv_flatten_add_size_flatten {I : Sentence A} {J : WeakSentence A}
    (h : WeakSentence.RightContained J I) :
    Sentence.size ((WeakSentence.rightDiv I J).flatten) + Sentence.size J.flatten = I.size := by
  rw [WeakSentence.rightContained_iff_forall₂] at h
  induction h with
  | nil => rfl
  | @cons v w J' I' hv _ ih =>
    rw [WeakSentence.size_flatten, WeakSentence.size_flatten] at ih
    rw [WeakSentence.rightDiv_cons, WeakSentence.size_flatten, WeakSentence.size_flatten]
    simp only [List.map_cons, List.sum_cons, Sentence.size_cons]
    rcases hv with ⟨u, hu⟩
    have hulen : u.length + v.length = w.size := by
      rw [← List.length_append, hu, NonemptyWord.size_def]
    have htake : (w.val.take (w.size - v.length)).length = u.length := by
      rw [List.length_take, ← NonemptyWord.size_def]; omega
    omega

instance instGradedMonoidNsymAGrade : SetLike.GradedMonoid (nsymAGrade (A := A)) where
  one_mem := by rw [← nsymAH_nil]; exact nsymAH_mem_nsymAGrade []
  mul_mem {i j x y} hx hy := by
    rw [eq_sum_nsymACoeffH_smul_nsymAH x, eq_sum_nsymACoeffH_smul_nsymAH y,
      ← Finset.sum_attach (nsymABasisH.repr x).support,
      ← Finset.sum_attach (nsymABasisH.repr y).support, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun I _ ↦ Submodule.sum_mem _ fun J _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, nsymAH_mul]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (nsymAH_mem_nsymAGrade_of_eq ?_))
    rw [Sentence.size_append, size_eq_of_mem_support_of_mem_nsymAGrade hx I.2,
      size_eq_of_mem_support_of_mem_nsymAGrade hy J.2]

noncomputable instance instGradedAlgebraNsymAGrade :
    GradedAlgebra (nsymAGrade (A := A)) :=
  { toGradedMonoid := instGradedMonoidNsymAGrade
    toDecomposition := instDecompositionNsymAGrade }

instance instIsConnectedGradedNSymA :
    Bialgebra.IsConnectedGraded ℚ (nsymAGrade (A := A)) where
  grade_zero_le_range := by
    rintro x hx
    refine ⟨nsymACoeffH [] x, ext_nsymACoeffH fun I ↦ ?_⟩
    classical
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, ← nsymAH_nil, map_smul,
      nsymACoeffH_nsymAH, smul_eq_mul]
    by_cases hI : I = []
    · subst hI; simp
    · rw [ite_eq_right (Ne.symm hI), mul_zero, hx I (mt Sentence.size_eq_zero_iff.mp hI)]
  counit_eq_zero_of_mem_pos {n} hn {x} hx := by
    rw [eq_sum_nsymACoeffH_smul_nsymAH x, ← Finset.sum_attach (nsymABasisH.repr x).support,
      map_sum]
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    have hI : I.1.size = n := size_eq_of_mem_support_of_mem_nsymAGrade hx I.2
    have hne : I.1 ≠ [] := fun h0 ↦ by rw [h0, Sentence.size_nil] at hI; omega
    rw [map_smul, counit_nsymAH_of_ne_nil hne, smul_zero]
  comul_mem_antidiagonal {n x} hx := by
    rw [eq_sum_nsymACoeffH_smul_nsymAH x, ← Finset.sum_attach (nsymABasisH.repr x).support,
      map_sum]
    refine Submodule.sum_mem _ fun I _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hI : I.1.size = n := size_eq_of_mem_support_of_mem_nsymAGrade hx I.2
    rw [comul_nsymAH]
    refine Submodule.sum_mem _ fun J hJ ↦ ?_
    have hsum := (size_rightDiv_flatten_add_size_flatten
      (WeakSentence.mem_rightContainedFinset_iff.mp hJ)).trans hI
    have hij : (Sentence.size (WeakSentence.rightDiv I.1 J).flatten, Sentence.size J.flatten) ∈
        Finset.antidiagonal n := Finset.mem_antidiagonal.mpr hsum
    exact IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦
        LinearMap.range (TensorProduct.map (nsymAGrade ij.1).subtype (nsymAGrade ij.2).subtype))
      (fun _ _ ↦ bot_le) hij)
      ⟨⟨nsymAH (WeakSentence.rightDiv I.1 J).flatten, nsymAH_mem_nsymAGrade _⟩ ⊗ₜ[ℚ]
        ⟨nsymAH J.flatten, nsymAH_mem_nsymAGrade _⟩, rfl⟩

noncomputable instance instHopfAlgebraNSymA : HopfAlgebra ℚ (NSymA A) :=
  Bialgebra.hopfAlgebraOfConnectedGraded nsymAGrade

end BialgebraAndHopf

/-! ### Part 3: Antipode Formula (§2.4.1) -/

section AntipodeFormula

variable {A : Type*}

theorem refines_nil_right {J : Sentence A} : J.Refines ([] : Sentence A) ↔ J = [] :=
  ⟨fun h ↦ Sentence.size_eq_zero_iff.mp h.size_eq, fun h ↦ h ▸ Sentence.refines_refl []⟩

theorem refines_singleton_right_iff {J : Sentence A} {w : NonemptyWord A} :
    J.Refines [w] ↔ J.maxWord = w.val := by
  constructor
  · exact fun h ↦ by simpa [Sentence.maxWord_singleton] using h.maxWord_eq
  · intro hm
    have hJne : J ≠ [] := fun h0 ↦ w.ne_nil (by rw [← hm, h0, Sentence.maxWord_nil])
    have hw : J.concatWords hJne = w := NonemptyWord.ext hm
    exact (Sentence.refines_iff_exists_blocks J [w]).mpr ⟨[J],
      fun _ hB ↦ (List.mem_singleton.mp hB) ▸ hJne, by simp, by simp [hw]⟩

private lemma pmap_concatWords_append {L₁ L₂ : List (Sentence A)}
    (hL : ∀ B ∈ L₁ ++ L₂, B ≠ []) :
    (L₁ ++ L₂).pmap Sentence.concatWords hL =
      L₁.pmap Sentence.concatWords (fun B hB ↦ hL B (List.mem_append_left _ hB)) ++
        L₂.pmap Sentence.concatWords (fun B hB ↦ hL B (List.mem_append_right _ hB)) := by
  induction L₁ with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, List.pmap_cons]; exact congrArg _ (ih _)

private lemma take_pmap_concatWords :
    ∀ (k : ℕ) (L : List (Sentence A)) (hL : ∀ B ∈ L, B ≠ []),
      (L.pmap Sentence.concatWords hL).take k =
        (L.take k).pmap Sentence.concatWords (fun B hB ↦ hL B (List.mem_of_mem_take hB))
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | k + 1, _ :: L, _ => congrArg _ (take_pmap_concatWords k L _)

private lemma drop_pmap_concatWords :
    ∀ (k : ℕ) (L : List (Sentence A)) (hL : ∀ B ∈ L, B ≠ []),
      (L.pmap Sentence.concatWords hL).drop k =
        (L.drop k).pmap Sentence.concatWords (fun B hB ↦ hL B (List.mem_of_mem_drop hB))
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | k + 1, _ :: L, _ => drop_pmap_concatWords k L _

theorem refines_append_right_iff {J I₁ I₂ : Sentence A} :
    J.Refines (I₁ ++ I₂) ↔
      ∃ J₁ J₂ : Sentence A, J = J₁ ++ J₂ ∧ J₁.Refines I₁ ∧ J₂.Refines I₂ := by
  constructor
  · intro h
    obtain ⟨L, hL, rfl, hpmap⟩ := (Sentence.refines_iff_exists_blocks J (I₁ ++ I₂)).mp h
    have h₁ := congrArg (List.take (List.length I₁)) hpmap
    rw [List.take_left, take_pmap_concatWords] at h₁
    have h₂ := congrArg (List.drop (List.length I₁)) hpmap
    rw [List.drop_left, drop_pmap_concatWords] at h₂
    exact ⟨(L.take (List.length I₁)).flatten, (L.drop (List.length I₁)).flatten,
      by rw [← List.flatten_append, List.take_append_drop],
      (Sentence.refines_iff_exists_blocks _ _).mpr ⟨_, _, rfl, h₁⟩,
      (Sentence.refines_iff_exists_blocks _ _).mpr ⟨_, _, rfl, h₂⟩⟩
  · rintro ⟨J₁, J₂, rfl, h₁, h₂⟩
    obtain ⟨L₁, hL₁, rfl, rfl⟩ := (Sentence.refines_iff_exists_blocks J₁ I₁).mp h₁
    obtain ⟨L₂, hL₂, rfl, rfl⟩ := (Sentence.refines_iff_exists_blocks J₂ I₂).mp h₂
    have hL : ∀ B ∈ L₁ ++ L₂, B ≠ [] := fun B hB ↦
      (List.mem_append.mp hB).elim (hL₁ B) (hL₂ B)
    exact (Sentence.refines_iff_exists_blocks _ _).mpr
      ⟨L₁ ++ L₂, hL, List.flatten_append, (pmap_concatWords_append hL).symm⟩

private def sentencesWithMaxWord : List A → Finset (Sentence A)
  | [] => {[]}
  | a :: l => Sentence.refinesFinset [⟨a :: l, List.cons_ne_nil a l⟩]

private lemma mem_sentencesWithMaxWord_iff {l : List A} {J : Sentence A} :
    J ∈ sentencesWithMaxWord l ↔ J.maxWord = l := by
  cases l with
  | nil =>
    simp only [sentencesWithMaxWord, Finset.mem_singleton]
    exact ⟨fun h ↦ h ▸ rfl,
      fun h ↦ Sentence.size_eq_zero_iff.mp (by rw [← Sentence.length_maxWord, h, List.length_nil])⟩
  | cons a t =>
    rw [sentencesWithMaxWord, Sentence.mem_refinesFinset_iff, refines_singleton_right_iff]

private def wordDropList (l : List A) (k : ℕ) (hk : k < l.length) : NonemptyWord A :=
  ⟨l.drop k, by simp only [ne_eq, List.drop_eq_nil_iff]; omega⟩

@[simp] private lemma val_wordDropList (l : List A) (k : ℕ) (hk : k < l.length) :
    (wordDropList l k hk).val = l.drop k := rfl

/-- Antipode formula on single-word generators:
`S(H_w) = ∑_{J ⪯ (w)} (-1)^{ℓ(J)} H_J`. -/
theorem antipode_nsymAHWord (w : NonemptyWord A) :
    HopfAlgebra.antipode ℚ (nsymAHWord w) =
      ∑ J ∈ Sentence.refinesFinset [w], (-1 : ℚ) ^ J.length • nsymAH J := by
  have hmain : ∀ n : ℕ, ∀ v : NonemptyWord A, v.size = n →
      HopfAlgebra.antipode ℚ (nsymAHWord v) =
        ∑ J ∈ Sentence.refinesFinset [v], (-1 : ℚ) ^ J.length • nsymAH J := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      cases n with
      | zero => exact absurd hv v.size_pos.ne'
      | succ m =>
        have hv_len : v.val.length = m + 1 := hv
        have hcounit : Coalgebra.counit (R := ℚ) (nsymAHWord v) = 0 := counit_nsymAHWord v
        have hcomul : Coalgebra.comul (R := ℚ) (nsymAHWord v) -
            nsymAHWord v ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] nsymAHWord v =
            ∑ k ∈ Finset.Ico 1 (m + 1),
              nsymAHListOpt (v.val.take k) ⊗ₜ[ℚ] nsymAHListOpt (v.val.drop k) := by
          rw [comul_nsymAHWord_eq_antidiagonal, hv,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
            ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
          have htk_all : v.val.take (m + 1) = v.val := by rw [← hv_len, List.take_length]
          have hdp_all : v.val.drop (m + 1) = [] := by rw [List.drop_eq_nil_iff, hv_len]
          rw [htk_all, hdp_all, List.take_zero, List.drop_zero, nsymAHListOpt_nil,
            nsymAHListOpt_of_ne_nil v.ne_nil]
          abel
        have hrec := HopfAlgebra.antipode_eq_neg_sub_sum_antipode_mul_of_comul_sub
          (Finset.Ico 1 (m + 1)) (nsymAHWord v)
          (fun k ↦ nsymAHListOpt (v.val.take k)) (fun k ↦ nsymAHListOpt (v.val.drop k))
          hcounit hcomul
        have hrange : HopfAlgebra.antipode ℚ (nsymAHWord v) =
            - ∑ k ∈ Finset.range (m + 1),
                HopfAlgebra.antipode ℚ (nsymAHListOpt (v.val.take k)) *
                  nsymAHListOpt (v.val.drop k) := by
          rw [hrec, ← Nat.Ico_zero_eq_range,
            Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), List.take_zero,
            List.drop_zero, nsymAHListOpt_nil, nsymAHListOpt_of_ne_nil v.ne_nil,
            HopfAlgebra.antipode_one, one_mul]
          abel
        rw [hrange, ← Finset.sum_attach (Finset.range (m + 1)), ← Finset.sum_neg_distrib]
        have hih : ∀ k : {k : ℕ // k ∈ Finset.range (m + 1)},
            -(HopfAlgebra.antipode ℚ (nsymAHListOpt (v.val.take k.1)) *
                nsymAHListOpt (v.val.drop k.1)) =
              ∑ J₁ ∈ sentencesWithMaxWord (v.val.take k.1),
                (-1 : ℚ) ^ (J₁ ++ [wordDropList v.val k.1
                  (by rw [hv_len]; exact Finset.mem_range.mp k.2)]).length •
                  nsymAH (J₁ ++ [wordDropList v.val k.1
                    (by rw [hv_len]; exact Finset.mem_range.mp k.2)]) := by
          intro k
          have hklt : k.1 < v.val.length := by rw [hv_len]; exact Finset.mem_range.mp k.2
          have hright : nsymAHListOpt (v.val.drop k.1) = nsymAH [wordDropList v.val k.1 hklt] :=
            nsymAHListOpt_of_ne_nil (wordDropList v.val k.1 hklt).ne_nil
          have hleft : HopfAlgebra.antipode ℚ (nsymAHListOpt (v.val.take k.1)) =
              ∑ J₁ ∈ sentencesWithMaxWord (v.val.take k.1), (-1 : ℚ) ^ J₁.length • nsymAH J₁ := by
            rcases htk : v.val.take k.1 with _ | ⟨a, t⟩
            · rw [nsymAHListOpt_nil, HopfAlgebra.antipode_one]
              simp [sentencesWithMaxWord, Sentence.length_eq_list_length]
            · have hlen : (⟨a :: t, List.cons_ne_nil a t⟩ : NonemptyWord A).size = k.1 := by
                have hc := congrArg List.length htk
                rw [List.length_take, min_eq_left hklt.le] at hc
                exact hc.symm
              simpa [sentencesWithMaxWord, nsymAHListOpt, hlen] using
                ih k.1 (Finset.mem_range.mp k.2) ⟨a :: t, List.cons_ne_nil a t⟩ hlen
          rw [hleft, hright, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
          simp only [Sentence.length_eq_list_length, List.length_append, List.length_singleton,
            Algebra.smul_mul_assoc, nsymAH_mul, pow_succ, mul_neg, mul_one, neg_smul]
        let g : (Σ k : {k : ℕ // k ∈ Finset.range (m + 1)}, Sentence A) → NSymA A := fun p ↦
          (-1 : ℚ) ^ (p.2 ++ [wordDropList v.val p.1.1
            (by rw [hv_len]; exact Finset.mem_range.mp p.1.2)]).length •
            nsymAH (p.2 ++ [wordDropList v.val p.1.1
              (by rw [hv_len]; exact Finset.mem_range.mp p.1.2)])
        rw [Finset.sum_congr rfl (fun k _ ↦ hih k)]
        change (∑ k ∈ (Finset.range (m + 1)).attach,
          ∑ J₁ ∈ sentencesWithMaxWord (v.val.take k.1), g ⟨k, J₁⟩) = _
        rw [← Finset.sum_sigma (Finset.range (m + 1)).attach
          (fun k ↦ sentencesWithMaxWord (v.val.take k.1)) g]
        refine Finset.sum_bij
          (fun p _ ↦ p.2 ++ [wordDropList v.val p.1.1
            (by rw [hv_len]; exact Finset.mem_range.mp p.1.2)]) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_sigma.mp hp with ⟨_, hp₂⟩
          rw [Sentence.mem_refinesFinset_iff, refines_singleton_right_iff, Sentence.maxWord_append,
            mem_sentencesWithMaxWord_iff.mp hp₂, Sentence.maxWord_singleton, val_wordDropList,
            List.take_append_drop]
        · intro p₁ hp₁ p₂ hp₂ heq
          have hd : p₁.2 = p₂.2 := by simpa using congrArg List.dropLast heq
          have hk₁ : p₁.1.1 = p₁.2.size := by
            rw [← Sentence.length_maxWord,
              mem_sentencesWithMaxWord_iff.mp (Finset.mem_sigma.mp hp₁).2,
              List.length_take, hv_len, min_eq_left (Finset.mem_range.mp p₁.1.2).le]
          have hk₂ : p₂.1.1 = p₂.2.size := by
            rw [← Sentence.length_maxWord,
              mem_sentencesWithMaxWord_iff.mp (Finset.mem_sigma.mp hp₂).2,
              List.length_take, hv_len, min_eq_left (Finset.mem_range.mp p₂.1.2).le]
          exact Sigma.ext (Subtype.ext (by rw [hk₁, hk₂, hd])) (heq_of_eq hd)
        · intro J hJ
          have hm : J.maxWord = v.val :=
            refines_singleton_right_iff.mp (Sentence.mem_refinesFinset_iff.mp hJ)
          have hne : J ≠ [] := fun h0 ↦ v.ne_nil (by rw [← hm, h0, Sentence.maxWord_nil])
          have hdrop : J.dropLast ++ [J.getLast hne] = J := List.dropLast_append_getLast hne
          have hmw := congrArg Sentence.maxWord hdrop
          rw [Sentence.maxWord_append, Sentence.maxWord_singleton, hm] at hmw
          have hsz_lt : Sentence.size J.dropLast < m + 1 := by
            have h1 := congrArg Sentence.size hdrop
            rw [Sentence.size_append, Sentence.size_singleton, ← Sentence.length_maxWord J, hm,
              hv_len] at h1
            have hpos := (J.getLast hne).size_pos
            omega
          have htl : (Sentence.maxWord J.dropLast).length = Sentence.size J.dropLast :=
            Sentence.length_maxWord _
          refine ⟨⟨⟨Sentence.size J.dropLast, Finset.mem_range.mpr hsz_lt⟩, J.dropLast⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
              mem_sentencesWithMaxWord_iff.mpr (by dsimp only; rw [← hmw, ← htl, List.take_left])⟩,
            ?_⟩
          have hlast : wordDropList v.val (Sentence.size J.dropLast)
              (by rw [hv_len]; exact hsz_lt) = J.getLast hne :=
            NonemptyWord.ext (by rw [val_wordDropList, ← hmw, ← htl, List.drop_left])
          dsimp only
          rw [hlast, hdrop]
        · intro _ _; rfl
  exact hmain w.size w rfl

/-- Antipode formula on the colored complete homogeneous basis (`main.tex` L411):
`S(H_I) = ∑_{J ⪯ I^r} (-1)^{ℓ(J)} H_J`. -/
theorem antipode_nsymAH (I : Sentence A) :
    HopfAlgebra.antipode ℚ (nsymAH I) =
      ∑ J ∈ Sentence.refinesFinset I.reverse, (-1 : ℚ) ^ J.length • nsymAH J := by
  induction I with
  | nil =>
    have href : Sentence.refinesFinset ([] : Sentence A) = {[]} := by
      ext J; simp [refines_nil_right]
    rw [nsymAH_nil, HopfAlgebra.antipode_one, Sentence.reverse_nil, href, Finset.sum_singleton]
    simp
  | cons w I ih =>
    have hrev : Sentence.reverse (w :: I) = I.reverse ++ [w] := List.reverse_cons
    rw [nsymAH_cons, HopfAlgebra.antipode_mul_antidistrib, ih, antipode_nsymAHWord, hrev,
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ p.1 ++ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h₁, h₂⟩
      exact Sentence.mem_refinesFinset_iff.mpr (refines_append_right_iff.mpr
        ⟨p.1, p.2, rfl, Sentence.mem_refinesFinset_iff.mp h₁,
          Sentence.mem_refinesFinset_iff.mp h₂⟩)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hsz : p₁.1.size = p₂.1.size :=
        (Sentence.mem_refinesFinset_iff.mp (Finset.mem_product.mp hp₁).1).size_eq.trans
          (Sentence.mem_refinesFinset_iff.mp (Finset.mem_product.mp hp₂).1).size_eq.symm
      have hlen : p₁.1.length = p₂.1.length := by
        rcases List.append_eq_append_iff.mp heq with ⟨t, ht₁, _⟩ | ⟨t, ht₁, _⟩
        · have ht0 : Sentence.size t = 0 := by
            have := congrArg Sentence.size ht₁; rw [Sentence.size_append, hsz] at this; omega
          rw [Sentence.size_eq_zero_iff.mp ht0, List.append_nil] at ht₁; rw [ht₁]
        · have ht0 : Sentence.size t = 0 := by
            have := congrArg Sentence.size ht₁; rw [Sentence.size_append, hsz] at this; omega
          rw [Sentence.size_eq_zero_iff.mp ht0, List.append_nil] at ht₁; rw [ht₁]
      exact Prod.ext (List.append_inj_left heq hlen) (List.append_inj_right heq hlen)
    · intro J hJ
      obtain ⟨J₁, J₂, rfl, h₁, h₂⟩ :=
        refines_append_right_iff.mp (Sentence.mem_refinesFinset_iff.mp hJ)
      exact ⟨(J₁, J₂), Finset.mem_product.mpr
        ⟨Sentence.mem_refinesFinset_iff.mpr h₁, Sentence.mem_refinesFinset_iff.mpr h₂⟩, rfl⟩
    · intro p _
      simp only [Sentence.length_eq_list_length, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, nsymAH_mul, List.length_append, pow_add]
      rw [mul_comm ((-1 : ℚ) ^ List.length p.2)]

end AntipodeFormula

/-! ### Part 4: Reversal, Complement, and Uncoloring (§2.4.1 & L2367–L2374) -/

section ReversalComplementUncoloring

variable {A : Type*}

/-- Linear reversal involution `x ↦ x^r` on `NSymA A`, extending `H_I ↦ H_{I^r}`. -/
noncomputable def nsymARev : NSymA A →ₗ[ℚ] NSymA A :=
  nsymABasisH.constr ℚ fun I ↦ nsymAH I.reverse

@[simp] theorem nsymARev_nsymAH (I : Sentence A) :
    nsymARev (nsymAH I) = nsymAH I.reverse := by
  simpa [nsymARev] using nsymABasisH.constr_basis (S := ℚ) (fun J ↦ nsymAH J.reverse) I

@[simp] theorem nsymARev_nsymAHWord (w : NonemptyWord A) :
    nsymARev (nsymAHWord w) = nsymAHWord w := by
  rw [nsymAHWord_def, nsymARev_nsymAH, Sentence.reverse_singleton]

@[simp] theorem nsymARev_one : nsymARev (1 : NSymA A) = 1 := by
  rw [← nsymAH_nil, nsymARev_nsymAH, Sentence.reverse_nil, nsymAH_nil]

@[simp] theorem nsymARev_nsymARev (x : NSymA A) : nsymARev (nsymARev x) = x :=
  DFunLike.congr_fun (nsymABasisH.ext fun I ↦ by simp :
    (nsymARev (A := A)).comp nsymARev = LinearMap.id) x

theorem nsymARev_involutive : Function.Involutive (nsymARev (A := A)) := nsymARev_nsymARev

theorem nsymARev_mul (x y : NSymA A) : nsymARev (x * y) = nsymARev y * nsymARev x := by
  let lhs : NSymA A →ₗ[ℚ] NSymA A →ₗ[ℚ] NSymA A :=
    LinearMap.mk₂ ℚ (fun a b ↦ nsymARev (a * b))
      (fun _ _ _ ↦ by rw [add_mul, map_add]) (fun _ _ _ ↦ by rw [Algebra.smul_mul_assoc, map_smul])
      (fun _ _ _ ↦ by rw [mul_add, map_add]) (fun _ _ _ ↦ by rw [Algebra.mul_smul_comm, map_smul])
  let rhs : NSymA A →ₗ[ℚ] NSymA A →ₗ[ℚ] NSymA A :=
    LinearMap.mk₂ ℚ (fun a b ↦ nsymARev b * nsymARev a)
      (fun _ _ _ ↦ by rw [map_add, mul_add]) (fun _ _ _ ↦ by rw [map_smul, Algebra.mul_smul_comm])
      (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, Algebra.smul_mul_assoc])
  have heq : lhs = rhs := nsymABasisH.ext fun I ↦ nsymABasisH.ext fun J ↦ by
    simp [lhs, rhs, nsymAH_mul, Sentence.reverse_append]
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

/-- Linear complement involution `x ↦ x^c` on `NSymA A`, extending `H_I ↦ H_{I^c}`. -/
noncomputable def nsymAComp : NSymA A →ₗ[ℚ] NSymA A :=
  nsymABasisH.constr ℚ fun I ↦ nsymAH I.complement

@[simp] theorem nsymAComp_nsymAH (I : Sentence A) :
    nsymAComp (nsymAH I) = nsymAH I.complement := by
  simpa [nsymAComp] using nsymABasisH.constr_basis (S := ℚ) (fun J ↦ nsymAH J.complement) I

@[simp] theorem nsymAComp_one : nsymAComp (1 : NSymA A) = 1 := by
  rw [← nsymAH_nil, nsymAComp_nsymAH, Sentence.complement_nil, nsymAH_nil]

@[simp] theorem nsymAComp_nsymAComp (x : NSymA A) : nsymAComp (nsymAComp x) = x :=
  DFunLike.congr_fun (nsymABasisH.ext fun I ↦ by simp :
    (nsymAComp (A := A)).comp nsymAComp = LinearMap.id) x

theorem nsymAComp_involutive : Function.Involutive (nsymAComp (A := A)) := nsymAComp_nsymAComp

/-- Positive-integer size `|w| : ℕ+` of a nonempty word `w`. -/
def NonemptyWord.sizePNat (w : NonemptyWord A) : ℕ+ := ⟨w.size, w.size_pos⟩

@[simp] theorem NonemptyWord.val_sizePNat (w : NonemptyWord A) : w.sizePNat.val = w.size := rfl

/-- Strong composition `wℓ(I) : List ℕ+` of word sizes of a sentence `I`. -/
def compPNatOfSentence (I : Sentence A) : List ℕ+ :=
  I.map NonemptyWord.sizePNat

theorem compPNatOfSentence_def (I : Sentence A) :
    compPNatOfSentence I = I.map NonemptyWord.sizePNat := rfl

@[simp] theorem compPNatOfSentence_nil : compPNatOfSentence ([] : Sentence A) = [] := rfl

@[simp] theorem compPNatOfSentence_cons (w : NonemptyWord A) (I : Sentence A) :
    compPNatOfSentence (w :: I) = w.sizePNat :: compPNatOfSentence I := rfl

@[simp] theorem compPNatOfSentence_singleton (w : NonemptyWord A) :
    compPNatOfSentence [w] = [w.sizePNat] := rfl

@[simp] theorem compPNatOfSentence_append (I J : Sentence A) :
    compPNatOfSentence (I ++ J) = compPNatOfSentence I ++ compPNatOfSentence J :=
  List.map_append

@[simp] theorem compPNatOfSentence_reverse (I : Sentence A) :
    compPNatOfSentence I.reverse = (compPNatOfSentence I).reverse :=
  List.map_reverse

@[simp] theorem length_compPNatOfSentence (I : Sentence A) :
    (compPNatOfSentence I).length = I.length :=
  List.length_map _

@[simp] theorem map_val_compPNatOfSentence (I : Sentence A) :
    (compPNatOfSentence I).map PNat.val = I.wordLengths.blocks := by
  rw [compPNatOfSentence_def, List.map_map]; rfl

@[simp] theorem compWeight_compPNatOfSentence (I : Sentence A) :
    NSym.compWeight (compPNatOfSentence I) = I.size := by
  rw [NSym.compWeight_def, map_val_compPNatOfSentence, Sentence.wordLengths_blocks,
    Sentence.size_def]

/-- Monochromatic sentence realizing a strong composition `α : List ℕ+` using `default`. -/
def sentenceOfCompPNat [Inhabited A] (α : List ℕ+) : Sentence A :=
  α.map fun a ↦ NonemptyWord.replicate default a.val a.pos

@[simp] theorem compPNatOfSentence_sentenceOfCompPNat [Inhabited A] (α : List ℕ+) :
    compPNatOfSentence (sentenceOfCompPNat (A := A) α) = α := by
  rw [compPNatOfSentence_def, sentenceOfCompPNat, List.map_map]
  have hid : (NonemptyWord.sizePNat ∘
      fun a : ℕ+ ↦ NonemptyWord.replicate (default : A) a.val a.pos) = id := by
    funext a; exact PNat.eq (NonemptyWord.size_replicate default a.val a.pos)
  rw [hid, List.map_id]

@[simp] theorem sentenceOfCompPNat_compPNatOfSentence [Unique A] (I : Sentence A) :
    sentenceOfCompPNat (compPNatOfSentence I) = I := by
  rw [sentenceOfCompPNat, compPNatOfSentence_def, List.map_map]
  have hid : ((fun a : ℕ+ ↦ NonemptyWord.replicate (default : A) a.val a.pos) ∘
      (NonemptyWord.sizePNat (A := A))) = id := by
    funext w
    exact NonemptyWord.size_injective (NonemptyWord.size_replicate default w.size w.size_pos)
  rw [hid, List.map_id]

/-- Uncoloring `ℚ`-algebra homomorphism `υ : NSymA A →ₐ[ℚ] ClassicalNSym` sending `H_w` to
`H_{|w|}`. -/
noncomputable def nsymAUncolorAlgHom : NSymA A →ₐ[ℚ] ClassicalNSym :=
  nsymALift fun w : NonemptyWord A ↦ nsymH [w.sizePNat]

@[simp] theorem nsymAUncolorAlgHom_nsymAHWord (w : NonemptyWord A) :
    nsymAUncolorAlgHom (nsymAHWord w) = nsymH [w.sizePNat] := by
  rw [nsymAUncolorAlgHom, nsymALift_nsymAHWord]

@[simp] theorem nsymAUncolorAlgHom_nsymAH (I : Sentence A) :
    nsymAUncolorAlgHom (nsymAH I) = nsymH (compPNatOfSentence I) := by
  rw [nsymAUncolorAlgHom, nsymALift_nsymAH, nsymH_prod, compPNatOfSentence_def, List.map_map]
  rfl

theorem nsymAUncolorAlgHom_nsymAHListOpt (l : List A) :
    nsymAUncolorAlgHom (nsymAHListOpt l) = nsymHGen l.length := by
  cases l with
  | nil => simp
  | cons a t =>
    change nsymAUncolorAlgHom (nsymAHWord ⟨a :: t, List.cons_ne_nil a t⟩) = nsymHGen (a :: t).length
    rw [nsymAUncolorAlgHom_nsymAHWord, ← nsymHGen_pnat]
    rfl

theorem counitAlgHom_comp_nsymAUncolorAlgHom :
    (Bialgebra.counitAlgHom ℚ ClassicalNSym).comp (nsymAUncolorAlgHom (A := A)) =
      Bialgebra.counitAlgHom ℚ (NSymA A) :=
  nsymA_algHom_ext fun w ↦ by
    rw [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
      nsymAUncolorAlgHom_nsymAHWord, counit_nsymH, ite_eq_right (List.cons_ne_nil _ _),
      counit_nsymAHWord]

theorem map_nsymAUncolorAlgHom_comp_comulAlgHom :
    (Algebra.TensorProduct.map (nsymAUncolorAlgHom (A := A)) nsymAUncolorAlgHom).comp
        (Bialgebra.comulAlgHom ℚ (NSymA A)) =
      (Bialgebra.comulAlgHom ℚ ClassicalNSym).comp nsymAUncolorAlgHom :=
  nsymA_algHom_ext fun w ↦ by
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_nsymAHWord_eq_antidiagonal,
      map_sum, Algebra.TensorProduct.map_tmul, nsymAUncolorAlgHom_nsymAHListOpt,
      nsymAUncolorAlgHom_nsymAHWord]
    rw [← nsymHGen_pnat, NonemptyWord.val_sizePNat, comul_nsymHGen]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sum := Finset.mem_antidiagonal.mp hp
    have htl : (w.val.take p.1).length = p.1 := by
      rw [List.length_take, ← NonemptyWord.size_def, min_eq_left (by omega)]
    have hdl : (w.val.drop p.1).length = p.2 := by
      rw [List.length_drop, ← NonemptyWord.size_def]; omega
    rw [htl, hdl]

/-- Uncoloring bialgebra and Hopf morphism `υ : NSymA A →ₐc[ℚ] ClassicalNSym` sending
`H_I ↦ H_{wℓ(I)}` (`main.tex` L414 & L2373). -/
noncomputable def nsymAUncolor : NSymA A →ₐc[ℚ] ClassicalNSym :=
  BialgHom.ofAlgHom nsymAUncolorAlgHom
    counitAlgHom_comp_nsymAUncolorAlgHom map_nsymAUncolorAlgHom_comp_comulAlgHom

@[simp] theorem coe_nsymAUncolor_toAlgHom :
    (nsymAUncolor (A := A) : NSymA A →ₐ[ℚ] ClassicalNSym) = nsymAUncolorAlgHom := rfl

@[simp] theorem nsymAUncolor_nsymAH (I : Sentence A) :
    nsymAUncolor (nsymAH I) = nsymH (compPNatOfSentence I) :=
  nsymAUncolorAlgHom_nsymAH I

@[simp] theorem nsymAUncolor_nsymAHWord (w : NonemptyWord A) :
    nsymAUncolor (nsymAHWord w) = nsymH [w.sizePNat] :=
  nsymAUncolorAlgHom_nsymAHWord w

theorem nsymAUncolor_antipode (x : NSymA A) :
    nsymAUncolor (HopfAlgebra.antipode ℚ x) = HopfAlgebra.antipode ℚ (nsymAUncolor x) :=
  BialgHomClass.map_antipode nsymAUncolor x

theorem nsymAUncolor_surjective [Nonempty A] : Function.Surjective (nsymAUncolor (A := A)) := by
  rcases ‹Nonempty A› with ⟨a⟩
  intro y
  refine ⟨∑ α ∈ (nsymBasisH.repr y).support,
    nsymBasisH.repr y α • nsymAH (@sentenceOfCompPNat A ⟨a⟩ α), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← nsymBasisH.linearCombination_repr y, Finsupp.linearCombination_apply,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, nsymAUncolor_nsymAH, @compPNatOfSentence_sentenceOfCompPNat A ⟨a⟩ α,
    nsymBasisH_apply]

/-- Inverse `ℚ`-algebra homomorphism `ClassicalNSym →ₐ[ℚ] NSymA A` for a unary alphabet
`[Unique A]`, sending `H_a` to `H_{a_0}` where `a_0` is the unique word of size `a`. -/
noncomputable def nsymAColorUnaryAlgHom [Unique A] : ClassicalNSym →ₐ[ℚ] NSymA A :=
  nsymLift fun a : ℕ+ ↦ nsymAHWord (NonemptyWord.replicate default a.val a.pos)

@[simp] theorem nsymAColorUnaryAlgHom_nsymH [Unique A] (α : List ℕ+) :
    nsymAColorUnaryAlgHom (nsymH α) = nsymAH (sentenceOfCompPNat (A := A) α) := by
  rw [nsymAColorUnaryAlgHom, nsymLift_nsymH, sentenceOfCompPNat, ← nsymAH_prod, List.map_map]
  rfl

/-- Algebra equivalence `NSymA A ≃ₐ[ℚ] ClassicalNSym` when `[Unique A]`. -/
noncomputable def nsymAUncolorAlgEquiv [Unique A] : NSymA A ≃ₐ[ℚ] ClassicalNSym :=
  AlgEquiv.ofAlgHom nsymAUncolorAlgHom (nsymAColorUnaryAlgHom (A := A))
    (classicalNSym_algHom_ext fun a ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, nsymAColorUnaryAlgHom_nsymH,
        nsymAUncolorAlgHom_nsymAH, compPNatOfSentence_sentenceOfCompPNat])
    (nsymA_algHom_ext fun w ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, nsymAUncolorAlgHom_nsymAHWord,
        nsymAColorUnaryAlgHom_nsymH, sentenceOfCompPNat, List.map_singleton, ← nsymAHWord_def]
      exact congrArg nsymAHWord
        (NonemptyWord.size_injective (NonemptyWord.size_replicate default w.size w.size_pos)))

/-- Bialgebra and Hopf isomorphism `υ : NSymA A ≃ₐc[ℚ] ClassicalNSym` when the alphabet `A` has a
unique color (`main.tex` L414–L415 & L2367–L2374). -/
noncomputable def nsymAUncolorEquiv [Unique A] : NSymA A ≃ₐc[ℚ] ClassicalNSym :=
  BialgEquiv.ofAlgEquiv (nsymAUncolorAlgEquiv (A := A))
    (by
      rw [nsymAUncolorAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom]
      exact counitAlgHom_comp_nsymAUncolorAlgHom)
    (by
      rw [nsymAUncolorAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom]
      exact map_nsymAUncolorAlgHom_comp_comulAlgHom)

@[simp] theorem coe_nsymAUncolorEquiv [Unique A] :
    ⇑(nsymAUncolorEquiv (A := A)) = nsymAUncolor := rfl

@[simp] theorem nsymAUncolorEquiv_apply [Unique A] (x : NSymA A) :
    nsymAUncolorEquiv x = nsymAUncolor x := rfl

@[simp] theorem nsymAUncolorEquiv_symm_nsymH [Unique A] (α : List ℕ+) :
    (nsymAUncolorEquiv (A := A)).symm (nsymH α) = nsymAH (sentenceOfCompPNat (A := A) α) :=
  nsymAColorUnaryAlgHom_nsymH α

theorem nsymAUncolor_bijective [Unique A] : Function.Bijective (nsymAUncolor (A := A)) :=
  (nsymAUncolorEquiv (A := A)).bijective

theorem nsymAUncolorEquiv_antipode [Unique A] (x : NSymA A) :
    nsymAUncolorEquiv (HopfAlgebra.antipode ℚ x) =
      HopfAlgebra.antipode ℚ (nsymAUncolorEquiv x) :=
  BialgHomClass.map_antipode (nsymAUncolorEquiv (A := A)) x

theorem nsymAUncolorEquiv_symm_antipode [Unique A] (y : ClassicalNSym) :
    (nsymAUncolorEquiv (A := A)).symm (HopfAlgebra.antipode ℚ y) =
      HopfAlgebra.antipode ℚ ((nsymAUncolorEquiv (A := A)).symm y) :=
  BialgHomClass.map_antipode (nsymAUncolorEquiv (A := A)).symm y

theorem nsymAUncolor_bijective_of_card_eq_one [Fintype A] (hA : Fintype.card A = 1) :
    Function.Bijective (nsymAUncolor (A := A)) := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hA
  exact @nsymAUncolor_bijective A ⟨⟨a⟩, ha⟩

/-- Bialgebra and Hopf isomorphism `NSymA A ≃ₐc[ℚ] ClassicalNSym` when `Fintype.card A = 1`. -/
noncomputable def nsymAUncolorEquivOfCardEqOne [Fintype A] (hA : Fintype.card A = 1) :
    NSymA A ≃ₐc[ℚ] ClassicalNSym :=
  BialgEquiv.ofBijective nsymAUncolor (nsymAUncolor_bijective_of_card_eq_one hA)

end ReversalComplementUncoloring

end Papers.arxiv_2412_11013
