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

public import Mathlib.Algebra.Algebra.Rat
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Eulerian
public import Papers.arxiv_2412_11013.ClassicalSym

import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Classical Noncommutative Symmetric Functions (`ClassicalNSym`)

Formalization of the classical noncommutative symmetric functions `ClassicalNSym` (`NSym`) over `ℚ`,
the complete homogeneous (`nsymH`), ribbon (`nsymR`), and elementary (`nsymE`) bases, the algebraic
coarsening/refinement lattice lemmas, the graded connected Hopf algebra structure, the antipode
formula `S(H_α) = ∑_{β ≤ α^r} (-1)^{ℓ(β)} H_β`, and the forgetful Hopf morphism
`nsymChi : ClassicalNSym →ₐc[ℚ] Sym` for Spencer Daugherty's paper *A Hopf algebra generalization of
the symmetric functions in partially commutative variables* (`arXiv:2412.11013v1`).

## Main declarations

- **Wrapper & bases**: `ClassicalNSym`, `equivNSym`, `equivNSymRing`, `nsymH`, `nsymHGen`,
  `nsymCoeffH`, `nsymBasisH`, `nsymR`, `nsymCoeffR`, `nsymBasisR`, `nsymLift`, `nsymGrade`,
  `nsymE`, `nsymEGen`, `nsymBasisE`.
- **Refinements & Hopf algebra**: `refinements`, `coarsens_cons_right_iff`,
  `coarsens_append_right_iff`, `coarsens_reverse_iff`, `instBialgebraClassicalNSym`,
  `instIsCocommClassicalNSym`, `instGradedAlgebraNsymGrade`,
  `instIsConnectedGradedClassicalNSym`, `instHopfAlgebraClassicalNSym`, `antipode_nsymHGen`,
  `antipode_nsymH`, `antipode_antipode_classicalNSym`.
- **Forgetful morphism**: `partitionOfComp`, `compOfPartition`, `compsOfPartition`, `nsymChi`,
  `nsymChi_nsymH`, `nsymChi_nsymE`, `nsymChi_surjective`.

## Source correspondence

- `arXiv:2412.11013v1`, Section 2.2–2.3:
  `ClassicalNSym`, `nsymH`, `nsymR`, `nsymE`, `nsymR_mul`, `nsymE_mul`,
  `nsymH_eq_sum_refinements_nsymE`, `comul_nsymHGen`, `antipode_nsymH`, `nsymChi`,
  `nsymChi_surjective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11013

open TensorProduct Coalgebra Bialgebra Finset
open scoped Coalgebra

/-! ### Part 1: `ClassicalNSym` Wrapper and Classical Bases -/

section Wrapper

/-- Wrapper around `NSym ℚ` carrying the classical Hopf algebra structure of noncommutative
symmetric functions over `ℚ`. -/
@[ext]
structure ClassicalNSym where
  /-- The underlying element of `NSym ℚ`. -/
  toNSym : NSym ℚ

namespace ClassicalNSym

theorem toNSym_injective : Function.Injective toNSym := fun _ _ h ↦ ClassicalNSym.ext h

noncomputable instance instZero : Zero ClassicalNSym := ⟨⟨0⟩⟩
noncomputable instance instOne : One ClassicalNSym := ⟨⟨1⟩⟩
noncomputable instance instAdd : Add ClassicalNSym := ⟨fun x y ↦ ⟨x.toNSym + y.toNSym⟩⟩
noncomputable instance instNeg : Neg ClassicalNSym := ⟨fun x ↦ ⟨-x.toNSym⟩⟩
noncomputable instance instSub : Sub ClassicalNSym := ⟨fun x y ↦ ⟨x.toNSym - y.toNSym⟩⟩
noncomputable instance instMul : Mul ClassicalNSym := ⟨fun x y ↦ ⟨x.toNSym * y.toNSym⟩⟩
noncomputable instance instSMulNat : SMul ℕ ClassicalNSym := ⟨fun n x ↦ ⟨n • x.toNSym⟩⟩
noncomputable instance instSMulInt : SMul ℤ ClassicalNSym := ⟨fun z x ↦ ⟨z • x.toNSym⟩⟩
noncomputable instance instSMulRat : SMul ℚ ClassicalNSym := ⟨fun q x ↦ ⟨q • x.toNSym⟩⟩

noncomputable instance instAddCommGroup : AddCommGroup ClassicalNSym where
  add_assoc _ _ _ := ClassicalNSym.ext (add_assoc _ _ _)
  zero_add _ := ClassicalNSym.ext (zero_add _)
  add_zero _ := ClassicalNSym.ext (add_zero _)
  nsmul n x := n • x
  nsmul_zero _ := ClassicalNSym.ext (zero_smul ℕ _)
  nsmul_succ _ _ := ClassicalNSym.ext (succ_nsmul _ _)
  zsmul z x := z • x
  zsmul_zero' _ := ClassicalNSym.ext (zero_smul ℤ _)
  zsmul_succ' n x := ClassicalNSym.ext (SubNegMonoid.zsmul_succ' n x.toNSym)
  zsmul_neg' n x := ClassicalNSym.ext (SubNegMonoid.zsmul_neg' n x.toNSym)
  neg_add_cancel _ := ClassicalNSym.ext (neg_add_cancel _)
  add_comm _ _ := ClassicalNSym.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ClassicalNSym.ext (sub_eq_add_neg _ _)

noncomputable instance instRing : Ring ClassicalNSym where
  __ := instAddCommGroup
  mul_assoc _ _ _ := ClassicalNSym.ext (mul_assoc _ _ _)
  one_mul _ := ClassicalNSym.ext (one_mul _)
  mul_one _ := ClassicalNSym.ext (mul_one _)
  left_distrib _ _ _ := ClassicalNSym.ext (left_distrib _ _ _)
  right_distrib _ _ _ := ClassicalNSym.ext (right_distrib _ _ _)
  zero_mul _ := ClassicalNSym.ext (zero_mul _)
  mul_zero _ := ClassicalNSym.ext (mul_zero _)
  natCast n := ⟨(n : NSym ℚ)⟩
  natCast_zero := ClassicalNSym.ext Nat.cast_zero
  natCast_succ n := ClassicalNSym.ext (Nat.cast_succ n)
  intCast z := ⟨(z : NSym ℚ)⟩
  intCast_ofNat n := ClassicalNSym.ext (Int.cast_natCast n)
  intCast_negSucc n := ClassicalNSym.ext (Int.cast_negSucc n)
  npow n x := ⟨x.toNSym ^ n⟩
  npow_zero _ := ClassicalNSym.ext (pow_zero _)
  npow_succ n x := ClassicalNSym.ext (pow_succ x.toNSym n)

noncomputable instance instAlgebraRat : Algebra ℚ ClassicalNSym where
  algebraMap :=
    { toFun := fun q ↦ ⟨algebraMap ℚ (NSym ℚ) q⟩
      map_one' := ClassicalNSym.ext (map_one _)
      map_mul' := fun _ _ ↦ ClassicalNSym.ext (map_mul _ _ _)
      map_zero' := ClassicalNSym.ext (map_zero _)
      map_add' := fun _ _ ↦ ClassicalNSym.ext (map_add _ _ _) }
  commutes' q x := ClassicalNSym.ext (Algebra.commutes q x.toNSym)
  smul_def' q x := ClassicalNSym.ext (Algebra.smul_def q x.toNSym)

@[simp] theorem toNSym_zero : (0 : ClassicalNSym).toNSym = 0 := rfl
@[simp] theorem toNSym_one : (1 : ClassicalNSym).toNSym = 1 := rfl
@[simp] theorem toNSym_add (x y : ClassicalNSym) : (x + y).toNSym = x.toNSym + y.toNSym := rfl
@[simp] theorem toNSym_neg (x : ClassicalNSym) : (-x).toNSym = -x.toNSym := rfl
@[simp] theorem toNSym_sub (x y : ClassicalNSym) : (x - y).toNSym = x.toNSym - y.toNSym := rfl
@[simp] theorem toNSym_mul (x y : ClassicalNSym) : (x * y).toNSym = x.toNSym * y.toNSym := rfl
@[simp] theorem toNSym_smul (q : ℚ) (x : ClassicalNSym) : (q • x).toNSym = q • x.toNSym := rfl
@[simp] theorem toNSym_algebraMap (q : ℚ) :
    (algebraMap ℚ ClassicalNSym q).toNSym = algebraMap ℚ (NSym ℚ) q := rfl

end ClassicalNSym

/-- Algebra equivalence identifying `ClassicalNSym` with `NSym ℚ`. -/
noncomputable def equivNSym : ClassicalNSym ≃ₐ[ℚ] NSym ℚ where
  toFun := ClassicalNSym.toNSym
  invFun := ClassicalNSym.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Ring equivalence identifying `ClassicalNSym` with `NSym ℚ`. -/
noncomputable def equivNSymRing : ClassicalNSym ≃+* NSym ℚ := equivNSym.toRingEquiv

@[simp] theorem equivNSym_apply (x : ClassicalNSym) : equivNSym x = x.toNSym := rfl
@[simp] theorem equivNSym_symm_apply (x : NSym ℚ) : equivNSym.symm x = ⟨x⟩ := rfl
@[simp] theorem equivNSymRing_apply (x : ClassicalNSym) : equivNSymRing x = x.toNSym := rfl
@[simp] theorem equivNSymRing_symm_apply (x : NSym ℚ) : equivNSymRing.symm x = ⟨x⟩ := rfl

/-- Complete homogeneous basis element `H_α` in `ClassicalNSym`. -/
noncomputable def nsymH (α : List ℕ+) : ClassicalNSym := ⟨NSym.HBasis α⟩

theorem nsymH_def (α : List ℕ+) : nsymH α = ⟨NSym.HBasis α⟩ := rfl
@[simp] theorem toNSym_nsymH (α : List ℕ+) : (nsymH α).toNSym = NSym.HBasis α := rfl
@[simp] theorem nsymH_nil : nsymH [] = 1 := ClassicalNSym.ext NSym.HBasis_nil

theorem nsymH_mul (α β : List ℕ+) : nsymH α * nsymH β = nsymH (α ++ β) :=
  ClassicalNSym.ext (NSym.HBasis_mul α β)

theorem nsymH_prod (α : List ℕ+) : nsymH α = (α.map fun a ↦ nsymH [a]).prod := by
  induction α with
  | nil => simp
  | cons a α ih => rw [List.map_cons, List.prod_cons, ← ih, nsymH_mul, List.singleton_append]

/-- Complete homogeneous generator `H_n` in `ClassicalNSym` (with `H_0 = 1`). -/
noncomputable def nsymHGen (n : ℕ) : ClassicalNSym := ⟨NSym.HGen (n : ℤ)⟩

theorem nsymHGen_def (n : ℕ) : nsymHGen n = ⟨NSym.HGen (n : ℤ)⟩ := rfl
@[simp] theorem toNSym_nsymHGen (n : ℕ) : (nsymHGen n).toNSym = NSym.HGen (n : ℤ) := rfl
@[simp] theorem nsymHGen_zero : nsymHGen 0 = 1 := ClassicalNSym.ext (by simp)

theorem nsymHGen_pnat (a : ℕ+) : nsymHGen a.val = nsymH [a] :=
  ClassicalNSym.ext (NSym.HGen_pnat a)

theorem nsymHGen_succ (n : ℕ) : nsymHGen (n + 1) = nsymH [⟨n + 1, Nat.succ_pos n⟩] :=
  nsymHGen_pnat ⟨n + 1, Nat.succ_pos n⟩

/-- Linear coordinate functional extracting `[H_α](x)` in `ClassicalNSym`. -/
noncomputable def nsymCoeffH (α : List ℕ+) : ClassicalNSym →ₗ[ℚ] ℚ :=
  (NSym.coeffH (R := ℚ) α).comp equivNSym.toLinearMap

theorem nsymCoeffH_def (α : List ℕ+) (x : ClassicalNSym) :
    nsymCoeffH α x = NSym.coeffH α x.toNSym := rfl

@[simp] theorem nsymCoeffH_nsymH (α β : List ℕ+) :
    nsymCoeffH α (nsymH β) = if β = α then 1 else 0 :=
  NSym.coeffH_HBasis α β

theorem ext_nsymCoeffH {x y : ClassicalNSym}
    (h : ∀ α : List ℕ+, nsymCoeffH α x = nsymCoeffH α y) : x = y :=
  ClassicalNSym.ext (NSym.ext_coeffH h)

/-- Complete homogeneous basis `{H_α}` of `ClassicalNSym`. -/
noncomputable def nsymBasisH : Module.Basis (List ℕ+) ℚ ClassicalNSym :=
  (NSym.basisH ℚ).map equivNSym.symm.toLinearEquiv

@[simp] theorem nsymBasisH_apply (α : List ℕ+) : nsymBasisH α = nsymH α := by
  simp [nsymBasisH, nsymH]

@[simp] theorem nsymBasisH_repr_apply (x : ClassicalNSym) (α : List ℕ+) :
    nsymBasisH.repr x α = nsymCoeffH α x := rfl

/-- Ribbon basis element `R_α` in `ClassicalNSym`. -/
noncomputable def nsymR (α : List ℕ+) : ClassicalNSym := ⟨NSym.RBasis α⟩

theorem nsymR_def (α : List ℕ+) : nsymR α = ⟨NSym.RBasis α⟩ := rfl
@[simp] theorem toNSym_nsymR (α : List ℕ+) : (nsymR α).toNSym = NSym.RBasis α := rfl
@[simp] theorem nsymR_nil : nsymR [] = 1 := ClassicalNSym.ext NSym.RBasis_nil

@[simp] theorem nsymR_singleton (a : ℕ+) : nsymR [a] = nsymH [a] :=
  ClassicalNSym.ext (NSym.RBasis_singleton a)

theorem nsymR_eq_sum_coarsenings (α : List ℕ+) :
    nsymR α = ∑ β ∈ NSym.coarsenings α, ((-1 : ℚ) ^ (α.length - β.length)) • nsymH β := by
  apply equivNSym.injective
  rw [equivNSym_apply, toNSym_nsymR, NSym.RBasis_eq_sum_coarsenings, map_sum]
  simp

/-- Möbius inverse expressing `H_α` as the sum of `R_β` over all coarsenings `β` of `α`. -/
theorem nsymH_eq_sum_coarsenings_nsymR (α : List ℕ+) :
    nsymH α = ∑ β ∈ NSym.coarsenings α, nsymR β := by
  apply equivNSym.injective
  rw [equivNSym_apply, toNSym_nsymH, NSym.HBasis_eq_sum_coarsenings_RBasis, map_sum]
  simp

theorem nsymR_mul {α β : List ℕ+} (hα : α ≠ []) (hβ : β ≠ []) :
    nsymR α * nsymR β = nsymR (α ++ β) + nsymR (NSym.nearConcat α β) :=
  ClassicalNSym.ext (NSym.RBasis_mul hα hβ)

/-- Ribbon basis `{R_α}` of `ClassicalNSym`. -/
noncomputable def nsymBasisR : Module.Basis (List ℕ+) ℚ ClassicalNSym :=
  (NSym.basisR ℚ).map equivNSym.symm.toLinearEquiv

@[simp] theorem nsymBasisR_apply (α : List ℕ+) : nsymBasisR α = nsymR α := by
  simp [nsymBasisR, nsymR]

@[simp] theorem nsymBasisR_repr_apply (x : ClassicalNSym) (α : List ℕ+) :
    nsymBasisR.repr x α = (NSym.basisR ℚ).repr x.toNSym α := rfl

/-- Linear coordinate functional extracting `[R_α](x)` in `ClassicalNSym`. -/
noncomputable def nsymCoeffR (α : List ℕ+) : ClassicalNSym →ₗ[ℚ] ℚ :=
  nsymBasisR.coord α

@[simp] theorem nsymCoeffR_nsymR (α β : List ℕ+) :
    nsymCoeffR α (nsymR β) = if β = α then 1 else 0 := by
  rw [nsymCoeffR, Module.Basis.coord_apply, ← nsymBasisR_apply β, nsymBasisR.repr_self,
    Finsupp.single_apply]

@[simp] theorem nsymCoeffR_nsymH (α β : List ℕ+) [Decidable (NSym.Coarsens α β)] :
    nsymCoeffR β (nsymH α) = if NSym.Coarsens α β then 1 else 0 := by
  rw [nsymH_eq_sum_coarsenings_nsymR, map_sum]
  simp_rw [nsymCoeffR_nsymR]
  by_cases h : NSym.Coarsens α β
  · rw [ite_eq_left h, Finset.sum_eq_single β]
    · simp
    · intro δ _ hne; exact ite_eq_right hne
    · intro hnot; exact absurd (NSym.mem_coarsenings_iff.mpr h) hnot
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun δ hδ ↦ ?_
    exact ite_eq_right fun (hEq : δ = β) ↦ h (hEq ▸ NSym.mem_coarsenings_iff.mp hδ)

/-- Universal `ℚ`-algebra homomorphism out of `ClassicalNSym` sending `H_a` to `f a`. -/
noncomputable def nsymLift {B : Type*} [Ring B] [Algebra ℚ B] (f : ℕ+ → B) :
    ClassicalNSym →ₐ[ℚ] B :=
  (NSym.lift (R := ℚ) f).comp equivNSym.toAlgHom

@[simp] theorem nsymLift_nsymH {B : Type*} [Ring B] [Algebra ℚ B] (f : ℕ+ → B) (α : List ℕ+) :
    nsymLift f (nsymH α) = (α.map f).prod := by
  simp [nsymLift, NSym.lift_HBasis]

@[simp] theorem nsymLift_nsymHGen {B : Type*} [Ring B] [Algebra ℚ B] (f : ℕ+ → B) (a : ℕ+) :
    nsymLift f (nsymHGen a.val) = f a := by
  rw [nsymHGen_pnat, nsymLift_nsymH, List.map_singleton, List.prod_singleton]

theorem classicalNSym_algHom_ext {B : Type*} [Semiring B] [Algebra ℚ B]
    {φ₁ φ₂ : ClassicalNSym →ₐ[ℚ] B} (h : ∀ a : ℕ+, φ₁ (nsymH [a]) = φ₂ (nsymH [a])) :
    φ₁ = φ₂ := by
  have h' : φ₁.comp equivNSym.symm.toAlgHom = φ₂.comp equivNSym.symm.toAlgHom :=
    NSym.algHom_ext fun a ↦ by simpa [nsymH] using h a
  ext x
  simpa using DFunLike.congr_fun h' x.toNSym

/-- Degree-`n` homogeneous submodule of `ClassicalNSym`. -/
noncomputable def nsymGrade (n : ℕ) : Submodule ℚ ClassicalNSym :=
  (NSym.weightSubmodule ℚ n).comap equivNSym.toLinearMap

@[simp] theorem mem_nsymGrade_iff {n : ℕ} {x : ClassicalNSym} :
    x ∈ nsymGrade n ↔ ∀ α : List ℕ+, NSym.compWeight α ≠ n → nsymCoeffH α x = 0 :=
  Iff.rfl

theorem nsymH_mem_nsymGrade (α : List ℕ+) : nsymH α ∈ nsymGrade (NSym.compWeight α) :=
  NSym.HBasis_mem_weightSubmodule rfl

theorem nsymR_mem_nsymGrade (α : List ℕ+) : nsymR α ∈ nsymGrade (NSym.compWeight α) :=
  NSym.RBasis_mem_weightSubmodule rfl

theorem nsymHGen_mem_nsymGrade (n : ℕ) : nsymHGen n ∈ nsymGrade n := by
  cases n with
  | zero => rw [nsymHGen_zero, ← nsymH_nil]; exact nsymH_mem_nsymGrade []
  | succ k => rw [nsymHGen_succ]; exact nsymH_mem_nsymGrade [⟨k + 1, Nat.succ_pos k⟩]

theorem eq_sum_compsOfWeight_nsymCoeffH_smul_nsymH {n : ℕ} {x : ClassicalNSym}
    (hx : x ∈ nsymGrade n) :
    x = ∑ α ∈ NSym.compsOfWeight n, nsymCoeffH α x • nsymH α := by
  apply equivNSym.injective
  rw [map_sum]
  simpa [nsymCoeffH_def] using NSym.eq_sum_compsOfWeight_coeffH_smul_HBasis hx

/-- Decomposition linear map for the weight grading on `ClassicalNSym`. -/
noncomputable def nsymDecompose : ClassicalNSym →ₗ[ℚ] DirectSum ℕ (fun n ↦ nsymGrade n) :=
  nsymBasisH.constr ℚ fun α ↦
    DirectSum.lof ℚ ℕ (fun n ↦ nsymGrade n) (NSym.compWeight α) ⟨nsymH α, nsymH_mem_nsymGrade α⟩

@[simp] theorem nsymDecompose_nsymH (α : List ℕ+) :
    nsymDecompose (nsymH α) =
      DirectSum.lof ℚ ℕ (fun n ↦ nsymGrade n) (NSym.compWeight α)
        ⟨nsymH α, nsymH_mem_nsymGrade α⟩ := by
  simpa [nsymDecompose] using nsymBasisH.constr_basis (S := ℚ)
    (fun β ↦ DirectSum.lof ℚ ℕ (fun n ↦ nsymGrade n) (NSym.compWeight β)
      ⟨nsymH β, nsymH_mem_nsymGrade β⟩) α

noncomputable instance instDecompositionNsymGrade : DirectSum.Decomposition nsymGrade :=
  DirectSum.Decomposition.ofLinearMap nsymGrade nsymDecompose
    (nsymBasisH.ext fun α ↦ by simp)
    (DirectSum.linearMap_ext ℚ fun n ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof]
      have hx_eq := eq_sum_compsOfWeight_nsymCoeffH_smul_nsymH x.2
      conv_lhs => rw [hx_eq]
      rw [map_sum]
      have hterm : ∀ (α : List ℕ+) (hα : α ∈ NSym.compsOfWeight n),
          nsymDecompose (nsymCoeffH α x.1 • nsymH α) =
            DirectSum.lof ℚ ℕ (fun m ↦ nsymGrade m) n
              (nsymCoeffH α x.1 • ⟨nsymH α, by
                rw [← NSym.mem_compsOfWeight_iff.mp hα]
                exact nsymH_mem_nsymGrade α⟩) := by
        intro α hα
        have hw : NSym.compWeight α = n := NSym.mem_compsOfWeight_iff.mp hα
        rw [map_smul, nsymDecompose_nsymH, ← map_smul]
        subst hw
        rfl
      rw [← Finset.sum_attach (NSym.compsOfWeight n),
        Finset.sum_congr rfl (fun α _ ↦ hterm α.1 α.2), ← map_sum]
      congr 1
      ext1
      simp only [Submodule.coe_sum, SetLike.val_smul]
      exact (Finset.sum_attach (NSym.compsOfWeight n)
        (fun α ↦ nsymCoeffH α x.1 • nsymH α)).trans hx_eq.symm)

end Wrapper

/-! ### Part 2: Algebraic Coarsening Lattice and Refinements -/

section CoarseningAlgebra

private lemma coarsens_nil_left {α : List ℕ+} : NSym.Coarsens [] α ↔ α = [] := by
  constructor
  · rintro ⟨S, rfl⟩; rfl
  · rintro rfl; exact NSym.coarsens_refl []

theorem coarsens_nil_right {β : List ℕ+} : NSym.Coarsens β [] ↔ β = [] := by
  constructor
  · intro h
    have hw := (NSym.compWeight_eq_of_coarsens h).symm
    rw [NSym.compWeight_nil, NSym.compWeight_eq_zero_iff] at hw
    exact hw
  · rintro rfl; exact NSym.coarsens_refl []

theorem coarsens_singleton_right {β : List ℕ+} {a : ℕ+} :
    NSym.Coarsens β [a] ↔ NSym.compWeight β = a.val := by
  constructor
  · intro h
    simpa [NSym.compWeight_singleton] using (NSym.compWeight_eq_of_coarsens h).symm
  · intro hw
    have hne : β ≠ [] := fun h0 ↦ by
      rw [h0, NSym.compWeight_nil] at hw
      exact a.pos.ne hw
    refine ⟨Finset.univ, ?_⟩
    have hlen : (NSym.coarsenComp β (Finset.univ : Finset (Fin (β.length - 1)))).length = 1 := by
      rw [NSym.length_coarsenComp, Finset.card_univ, Fintype.card_fin]
      have hpos : 0 < β.length := List.length_pos_of_ne_nil hne
      omega
    have hwt := NSym.compWeight_coarsenComp β (Finset.univ : Finset (Fin (β.length - 1)))
    rw [hw] at hwt
    rcases l : NSym.coarsenComp β (Finset.univ : Finset (Fin (β.length - 1))) with _ | ⟨x, t⟩
    · rw [l] at hlen; simp at hlen
    · rw [l] at hlen hwt
      rcases t with _ | ⟨y, u⟩
      · simp only [NSym.compWeight_cons, NSym.compWeight_nil, add_zero] at hwt
        exact congrArg (· :: []) (PNat.eq hwt)
      · simp at hlen

private lemma ne_nil_of_mem_coarsenings {γ δ : List ℕ+} (hγ : γ ≠ [])
    (hδ : δ ∈ NSym.coarsenings γ) : δ ≠ [] := by
  intro h0
  have hw := (NSym.compWeight_eq_of_coarsens (NSym.mem_coarsenings_iff.mp hδ)).symm
  rw [h0, NSym.compWeight_nil, NSym.compWeight_eq_zero_iff] at hw
  exact hγ hw

private lemma coarsens_append_from_parts {γ₁ γ₂ α₁ α₂ : List ℕ+}
    (h₁ : NSym.Coarsens γ₁ α₁) (h₂ : NSym.Coarsens γ₂ α₂) :
    NSym.Coarsens (γ₁ ++ γ₂) (α₁ ++ α₂) := by
  classical
  rcases γ₁ with _ | ⟨a, t⟩
  · rw [coarsens_nil_left.mp h₁, List.nil_append, List.nil_append]; exact h₂
  · rcases γ₂ with _ | ⟨b, u⟩
    · rw [coarsens_nil_left.mp h₂, List.append_nil, List.append_nil]; exact h₁
    · have hexp : nsymH ((a :: t) ++ (b :: u)) =
          ∑ p ∈ NSym.coarsenings (a :: t) ×ˢ NSym.coarsenings (b :: u),
            (nsymR (p.1 ++ p.2) + nsymR (NSym.nearConcat p.1 p.2)) := by
        rw [← nsymH_mul, nsymH_eq_sum_coarsenings_nsymR (a :: t),
          nsymH_eq_sum_coarsenings_nsymR (b :: u), Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_product] at hp
        exact nsymR_mul (ne_nil_of_mem_coarsenings (List.cons_ne_nil a t) hp.1)
          (ne_nil_of_mem_coarsenings (List.cons_ne_nil b u) hp.2)
      have hc := congrArg (nsymCoeffR (α₁ ++ α₂)) hexp
      rw [nsymCoeffR_nsymH, map_sum] at hc
      let f : List ℕ+ × List ℕ+ → ℚ := fun p ↦
        nsymCoeffR (α₁ ++ α₂) (nsymR (p.1 ++ p.2) + nsymR (NSym.nearConcat p.1 p.2))
      have hterm_nn : ∀ p ∈ NSym.coarsenings (a :: t) ×ˢ NSym.coarsenings (b :: u),
          (0 : ℚ) ≤ f p := fun p _ ↦ by
        dsimp only [f]
        rw [map_add, nsymCoeffR_nsymR, nsymCoeffR_nsymR]
        by_cases hA : p.1 ++ p.2 = α₁ ++ α₂ <;>
          by_cases hB : NSym.nearConcat p.1 p.2 = α₁ ++ α₂ <;>
          simp [hA, hB]
      have hmem : (α₁, α₂) ∈ NSym.coarsenings (a :: t) ×ˢ NSym.coarsenings (b :: u) :=
        Finset.mem_product.mpr ⟨NSym.mem_coarsenings_iff.mpr h₁, NSym.mem_coarsenings_iff.mpr h₂⟩
      have h1 : (1 : ℚ) ≤ f (α₁, α₂) := by
        dsimp only [f]
        rw [map_add, nsymCoeffR_nsymR, ite_eq_left rfl, nsymCoeffR_nsymR]
        by_cases hB : NSym.nearConcat α₁ α₂ = α₁ ++ α₂ <;> simp [hB]
      have hpos : (1 : ℚ) ≤ ∑ p ∈ NSym.coarsenings (a :: t) ×ˢ NSym.coarsenings (b :: u), f p :=
        h1.trans (Finset.single_le_sum hterm_nn hmem)
      change (if NSym.Coarsens ((a :: t) ++ (b :: u)) (α₁ ++ α₂) then (1 : ℚ) else 0) =
        ∑ p ∈ NSym.coarsenings (a :: t) ×ˢ NSym.coarsenings (b :: u), f p at hc
      rw [← hc] at hpos
      by_contra hnot
      rw [ite_eq_right hnot] at hpos
      exact absurd hpos (by decide)

theorem coarsens_cons_right_iff {γ : List ℕ+} {a : ℕ+} {α : List ℕ+} :
    NSym.Coarsens γ (a :: α) ↔
      ∃ γ₁ γ₂ : List ℕ+, γ = γ₁ ++ γ₂ ∧ NSym.compWeight γ₁ = a.val ∧ NSym.Coarsens γ₂ α := by
  classical
  constructor
  · intro h
    induction γ generalizing a α with
    | nil => exact absurd (coarsens_nil_left.mp h) (List.cons_ne_nil a α)
    | cons c γ' ih =>
      rcases γ' with _ | ⟨c₂, γ''⟩
      · have heq : a :: α = [c] := by
          have hw := NSym.compWeight_eq_of_coarsens h
          have hl := NSym.length_le_of_coarsens h
          rcases α with _ | ⟨x, t⟩
          · simp only [NSym.compWeight_singleton] at hw; exact congrArg (· :: []) (PNat.eq hw)
          · simp at hl
        rcases List.cons.inj heq with ⟨ha, hα⟩
        subst ha hα
        exact ⟨[a], [], rfl, NSym.compWeight_singleton a, NSym.coarsens_refl []⟩
      · have hexp : nsymH (c :: c₂ :: γ'') =
            ∑ δ ∈ NSym.coarsenings (c₂ :: γ''),
              (nsymR (c :: δ) + nsymR (NSym.nearConcat [c] δ)) := by
          rw [← List.singleton_append, ← nsymH_mul, ← nsymR_singleton,
            nsymH_eq_sum_coarsenings_nsymR (c₂ :: γ''), Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ hδ ↦ ?_
          exact nsymR_mul (List.cons_ne_nil c [])
            (ne_nil_of_mem_coarsenings (List.cons_ne_nil c₂ γ'') hδ)
        have hc := congrArg (nsymCoeffR (a :: α)) hexp
        rw [nsymCoeffR_nsymH, ite_eq_left h, map_sum] at hc
        have hnz : ∃ δ ∈ NSym.coarsenings (c₂ :: γ''),
            nsymCoeffR (a :: α) (nsymR (c :: δ) + nsymR (NSym.nearConcat [c] δ)) ≠ 0 := by
          by_contra hall
          push Not at hall
          rw [Finset.sum_eq_zero hall] at hc
          exact one_ne_zero hc
        rcases hnz with ⟨δ, hδ, hterm⟩
        have hδne := ne_nil_of_mem_coarsenings (List.cons_ne_nil c₂ γ'') hδ
        rcases List.exists_cons_of_ne_nil hδne with ⟨d, δ', rfl⟩
        rw [map_add, NSym.nearConcat_singleton_cons, nsymCoeffR_nsymR, nsymCoeffR_nsymR] at hterm
        by_cases h1 : c :: d :: δ' = a :: α
        · rcases List.cons.inj h1 with ⟨rfl, rfl⟩
          exact ⟨[c], c₂ :: γ'', rfl, NSym.compWeight_singleton c,
            NSym.mem_coarsenings_iff.mp hδ⟩
        · have h2 : (c + d) :: δ' = a :: α := by
            by_contra hne
            simp [h1, hne] at hterm
          rcases List.cons.inj h2 with ⟨hcd, rfl⟩
          obtain ⟨γ₁', γ₂, hsplit, hw1, h2'⟩ := ih (NSym.mem_coarsenings_iff.mp hδ)
          refine ⟨c :: γ₁', γ₂, by rw [List.cons_append, hsplit], ?_, h2'⟩
          rw [NSym.compWeight_cons, hw1, ← hcd]
          rfl
  · rintro ⟨γ₁, γ₂, rfl, h1, h2⟩
    exact coarsens_append_from_parts (coarsens_singleton_right.mpr h1) h2

theorem coarsens_append_right_iff {γ α β : List ℕ+} :
    NSym.Coarsens γ (α ++ β) ↔
      ∃ γ₁ γ₂ : List ℕ+, γ = γ₁ ++ γ₂ ∧ NSym.Coarsens γ₁ α ∧ NSym.Coarsens γ₂ β := by
  constructor
  · intro h
    induction α generalizing γ with
    | nil => exact ⟨[], γ, rfl, NSym.coarsens_refl [], h⟩
    | cons a α' ih =>
      rw [List.cons_append, coarsens_cons_right_iff] at h
      rcases h with ⟨γ₁', γ₂', rfl, hw, h₂⟩
      obtain ⟨δ₁, δ₂, rfl, hδ₁, hδ₂⟩ := ih h₂
      exact ⟨γ₁' ++ δ₁, δ₂, (List.append_assoc _ _ _).symm,
        coarsens_append_from_parts (coarsens_singleton_right.mpr hw) hδ₁, hδ₂⟩
  · rintro ⟨γ₁, γ₂, rfl, h₁, h₂⟩
    exact coarsens_append_from_parts h₁ h₂

theorem coarsens_reverse_iff {β α : List ℕ+} :
    NSym.Coarsens β.reverse α.reverse ↔ NSym.Coarsens β α := by
  suffices h : ∀ γ δ : List ℕ+, NSym.Coarsens γ δ → NSym.Coarsens γ.reverse δ.reverse from
    ⟨fun hrev ↦ by simpa using h _ _ hrev, h β α⟩
  intro γ δ hγδ
  induction δ generalizing γ with
  | nil => rw [coarsens_nil_right.mp hγδ]; exact NSym.coarsens_refl []
  | cons a δ' ih =>
    rw [coarsens_cons_right_iff] at hγδ
    rcases hγδ with ⟨γ₁, γ₂, rfl, hw, h₂⟩
    rw [List.reverse_append, List.reverse_cons]
    refine coarsens_append_from_parts (ih γ₂ h₂) (coarsens_singleton_right.mpr ?_)
    rwa [NSym.compWeight_reverse]

/-- Finite set of all refinements `β ≤ α` of a strong composition `α`. -/
noncomputable def refinements (α : List ℕ+) : Finset (List ℕ+) := by
  classical exact (NSym.compsOfWeight (NSym.compWeight α)).filter fun β ↦ NSym.Coarsens β α

@[simp] theorem mem_refinements_iff {α β : List ℕ+} :
    β ∈ refinements α ↔ NSym.Coarsens β α := by
  classical
  simp only [refinements, Finset.mem_filter, NSym.mem_compsOfWeight_iff, and_iff_right_iff_imp]
  exact fun h ↦ (NSym.compWeight_eq_of_coarsens h).symm

theorem length_le_of_mem_refinements {α β : List ℕ+} (h : β ∈ refinements α) :
    α.length ≤ β.length :=
  NSym.length_le_of_coarsens (mem_refinements_iff.mp h)

theorem compWeight_eq_of_mem_refinements {α β : List ℕ+} (h : β ∈ refinements α) :
    NSym.compWeight β = NSym.compWeight α :=
  (NSym.compWeight_eq_of_coarsens (mem_refinements_iff.mp h)).symm

end CoarseningAlgebra

/-! ### Part 3: Classical `NSym` Hopf Algebra, Elementary Basis, and Forgetful Map -/

section ClassicalNSymHopf

/-- Comultiplication algebra homomorphism on `ClassicalNSym` sending
`H_a ↦ ∑_{i+j=a} H_i ⊗ H_j`. -/
noncomputable def comulHomNSym : ClassicalNSym →ₐ[ℚ] ClassicalNSym ⊗[ℚ] ClassicalNSym :=
  nsymLift fun a : ℕ+ ↦ ∑ p ∈ Finset.antidiagonal a.val, nsymHGen p.1 ⊗ₜ[ℚ] nsymHGen p.2

/-- Counit algebra homomorphism on `ClassicalNSym` sending `H_a ↦ 0` for `a ≥ 1`. -/
noncomputable def counitHomNSym : ClassicalNSym →ₐ[ℚ] ℚ :=
  nsymLift fun _ : ℕ+ ↦ (0 : ℚ)

@[simp] theorem comulHomNSym_nsymHGen (n : ℕ) :
    comulHomNSym (nsymHGen n) =
      ∑ p ∈ Finset.antidiagonal n, nsymHGen p.1 ⊗ₜ[ℚ] nsymHGen p.2 := by
  cases n with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ k =>
    let a : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    change comulHomNSym (nsymHGen a.val) =
      ∑ p ∈ Finset.antidiagonal a.val, nsymHGen p.1 ⊗ₜ[ℚ] nsymHGen p.2
    rw [comulHomNSym, nsymLift_nsymHGen]

@[simp] theorem counitHomNSym_nsymHGen (n : ℕ) :
    counitHomNSym (nsymHGen n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ k =>
    let a : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    change counitHomNSym (nsymHGen a.val) = if a.val = 0 then 1 else 0
    rw [counitHomNSym, nsymLift_nsymHGen, ite_eq_right a.ne_zero]

noncomputable instance instBialgebraClassicalNSym : Bialgebra ℚ ClassicalNSym :=
  .ofAlgHom comulHomNSym counitHomNSym
    (classicalNSym_algHom_ext fun a ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← nsymHGen_pnat, comulHomNSym_nsymHGen,
        map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, Algebra.TensorProduct.assoc_tmul]
      exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst _ fun i j k ↦
        nsymHGen i ⊗ₜ[ℚ] (nsymHGen j ⊗ₜ[ℚ] nsymHGen k))
    (classicalNSym_algHom_ext fun a ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← nsymHGen_pnat, comulHomNSym_nsymHGen,
        map_sum, Algebra.TensorProduct.map_tmul, counitHomNSym_nsymHGen, AlgHom.id_apply]
      rw [Finset.sum_eq_single (0, a.val)]
      · simp
      · intro p hp hne
        have hps := Finset.mem_antidiagonal.mp hp
        have hp1 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
        simp [hp1]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (zero_add a.val)) hnot)
    (classicalNSym_algHom_ext fun a ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← nsymHGen_pnat, comulHomNSym_nsymHGen,
        map_sum, Algebra.TensorProduct.map_tmul, counitHomNSym_nsymHGen, AlgHom.id_apply]
      rw [Finset.sum_eq_single (a.val, 0)]
      · simp
      · intro p hp hne
        have hps := Finset.mem_antidiagonal.mp hp
        have hp2 : p.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
        simp [hp2]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero a.val)) hnot)

@[simp] theorem comul_nsymHGen (n : ℕ) :
    Coalgebra.comul (R := ℚ) (nsymHGen n) =
      ∑ p ∈ Finset.antidiagonal n, nsymHGen p.1 ⊗ₜ[ℚ] nsymHGen p.2 :=
  comulHomNSym_nsymHGen n

@[simp] theorem counit_nsymHGen (n : ℕ) :
    Coalgebra.counit (R := ℚ) (nsymHGen n) = if n = 0 then 1 else 0 :=
  counitHomNSym_nsymHGen n

@[simp] theorem counit_nsymH (α : List ℕ+) :
    Coalgebra.counit (R := ℚ) (nsymH α) = if α = [] then 1 else 0 := by
  cases α with
  | nil => simp
  | cons a α =>
    rw [ite_eq_right (List.cons_ne_nil a α)]
    change counitHomNSym (nsymH (a :: α)) = 0
    rw [nsymH_prod, List.map_cons, List.prod_cons, map_mul, ← nsymHGen_pnat,
      counitHomNSym_nsymHGen, ite_eq_right a.ne_zero, zero_mul]

instance instIsCocommClassicalNSym : Coalgebra.IsCocomm ℚ ClassicalNSym where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm ℚ ClassicalNSym ClassicalNSym).toAlgHom.comp
          (Bialgebra.comulAlgHom ℚ ClassicalNSym) =
        Bialgebra.comulAlgHom ℚ ClassicalNSym :=
      classicalNSym_algHom_ext fun a ↦ by
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply,
          ← nsymHGen_pnat, comul_nsymHGen, map_sum, Algebra.TensorProduct.comm_tmul]
        exact Finset.Nat.sum_antidiagonal_swap.symm.trans (by simp)
    exact congrArg AlgHom.toLinearMap h

/-- Comultiplication of `H_α` lies in the span of homogeneous tensor products of total degree
`|α|`. -/
theorem comul_nsymH_mem_tensorWeightSpan (α : List ℕ+) :
    Coalgebra.comul (R := ℚ) (nsymH α) ∈
      Submodule.span ℚ {z : ClassicalNSym ⊗[ℚ] ClassicalNSym |
        ∃ u v : ℕ, u + v = NSym.compWeight α ∧
          ∃ a b : ClassicalNSym, a ∈ nsymGrade u ∧ b ∈ nsymGrade v ∧ z = a ⊗ₜ[ℚ] b} := by
  induction α with
  | nil =>
    rw [nsymH_nil, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    refine Submodule.subset_span ⟨0, 0, rfl, 1, 1, ?_, ?_, rfl⟩
    · rw [← nsymH_nil]; exact nsymH_mem_nsymGrade []
    · rw [← nsymH_nil]; exact nsymH_mem_nsymGrade []
  | cons a α ih =>
    have hmul_eq : Coalgebra.comul (R := ℚ) (nsymH (a :: α)) =
        Coalgebra.comul (R := ℚ) (nsymH [a]) * Coalgebra.comul (R := ℚ) (nsymH α) := by
      rw [← Bialgebra.comul_mul, nsymH_mul, List.singleton_append]
    rw [hmul_eq, ← nsymHGen_pnat, comul_nsymHGen, Finset.sum_mul]
    have hmul_grade : ∀ {i j : ℕ} {x y : ClassicalNSym},
        x ∈ nsymGrade i → y ∈ nsymGrade j → x * y ∈ nsymGrade (i + j) := by
      intro i j x y hx hy
      rw [eq_sum_compsOfWeight_nsymCoeffH_smul_nsymH hx,
        eq_sum_compsOfWeight_nsymCoeffH_smul_nsymH hy, Finset.sum_mul_sum]
      refine Submodule.sum_mem _ fun γ hγ ↦ Submodule.sum_mem _ fun δ hδ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, nsymH_mul]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      have hw : NSym.compWeight (γ ++ δ) = i + j := by
        rw [NSym.compWeight_append, NSym.mem_compsOfWeight_iff.mp hγ,
          NSym.mem_compsOfWeight_iff.mp hδ]
      rw [← hw]
      exact nsymH_mem_nsymGrade (γ ++ δ)
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = a.val := Finset.mem_antidiagonal.mp hp
    set S : Set (ClassicalNSym ⊗[ℚ] ClassicalNSym) :=
      {z | ∃ u v : ℕ, u + v = NSym.compWeight α ∧
        ∃ a' b' : ClassicalNSym, a' ∈ nsymGrade u ∧ b' ∈ nsymGrade v ∧ z = a' ⊗ₜ[ℚ] b'}
    set T : Submodule ℚ (ClassicalNSym ⊗[ℚ] ClassicalNSym) :=
      Submodule.span ℚ {z | ∃ u v : ℕ, u + v = NSym.compWeight (a :: α) ∧
        ∃ a' b' : ClassicalNSym, a' ∈ nsymGrade u ∧ b' ∈ nsymGrade v ∧ z = a' ⊗ₜ[ℚ] b'}
    have hmem : ∀ z ∈ Submodule.span ℚ S, (nsymHGen p.1 ⊗ₜ[ℚ] nsymHGen p.2) * z ∈ T := by
      intro z hz
      induction hz using Submodule.span_induction with
      | zero => rw [mul_zero]; exact T.zero_mem
      | add x₁ x₂ _ _ hx₁ hx₂ => rw [mul_add]; exact T.add_mem hx₁ hx₂
      | smul q x _ hx => rw [Algebra.mul_smul_comm]; exact T.smul_mem q hx
      | mem z hz =>
        rcases hz with ⟨u₂, v₂, huv₂, a₂, b₂, ha₂, hb₂, rfl⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.subset_span ⟨p.1 + u₂, p.2 + v₂, by rw [NSym.compWeight_cons]; omega,
          nsymHGen p.1 * a₂, nsymHGen p.2 * b₂,
          hmul_grade (nsymHGen_mem_nsymGrade p.1) ha₂,
          hmul_grade (nsymHGen_mem_nsymGrade p.2) hb₂, rfl⟩
    exact hmem _ ih

instance instGradedMonoidNsymGrade : SetLike.GradedMonoid nsymGrade where
  one_mem := by rw [← nsymH_nil]; exact nsymH_mem_nsymGrade []
  mul_mem {i j x y} hx hy := by
    rw [eq_sum_compsOfWeight_nsymCoeffH_smul_nsymH hx,
      eq_sum_compsOfWeight_nsymCoeffH_smul_nsymH hy, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun α hα ↦ Submodule.sum_mem _ fun β hβ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, nsymH_mul]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    have hw : NSym.compWeight (α ++ β) = i + j := by
      rw [NSym.compWeight_append, NSym.mem_compsOfWeight_iff.mp hα,
        NSym.mem_compsOfWeight_iff.mp hβ]
    rw [← hw]
    exact nsymH_mem_nsymGrade (α ++ β)

noncomputable instance instGradedAlgebraNsymGrade : GradedAlgebra nsymGrade :=
  { toGradedMonoid := instGradedMonoidNsymGrade
    toDecomposition := instDecompositionNsymGrade }

instance instIsConnectedGradedClassicalNSym :
    Bialgebra.IsConnectedGraded ℚ nsymGrade where
  grade_zero_le_range := by
    rintro x hx
    have hx' := eq_sum_compsOfWeight_nsymCoeffH_smul_nsymH hx
    rw [NSym.compsOfWeight_zero, Finset.sum_singleton, nsymH_nil,
      ← Algebra.algebraMap_eq_smul_one] at hx'
    exact ⟨nsymCoeffH [] x, hx'.symm⟩
  counit_eq_zero_of_mem_pos {n} hn {x} hx := by
    rw [eq_sum_compsOfWeight_nsymCoeffH_smul_nsymH hx, map_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hne : α ≠ [] := fun h0 ↦ by
      have hw := NSym.mem_compsOfWeight_iff.mp hα
      rw [h0, NSym.compWeight_nil] at hw
      omega
    rw [map_smul, counit_nsymH, ite_eq_right hne, smul_zero]
  comul_mem_antidiagonal {n x} hx := by
    rw [eq_sum_compsOfWeight_nsymCoeffH_smul_nsymH hx, map_sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hwt : NSym.compWeight α = n := NSym.mem_compsOfWeight_iff.mp hα
    refine Submodule.span_le.mpr (fun z hz ↦ ?_) (comul_nsymH_mem_tensorWeightSpan α)
    rcases hz with ⟨u, v, huv, a, b, ha, hb, rfl⟩
    have hij : (u, v) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (huv.trans hwt)
    exact IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦
        LinearMap.range (TensorProduct.map (nsymGrade ij.1).subtype (nsymGrade ij.2).subtype))
      (fun _ _ ↦ bot_le) hij) ⟨⟨a, ha⟩ ⊗ₜ[ℚ] ⟨b, hb⟩, rfl⟩

noncomputable instance instHopfAlgebraClassicalNSym : HopfAlgebra ℚ ClassicalNSym :=
  Bialgebra.hopfAlgebraOfConnectedGraded nsymGrade

private def pnatSub (m : ℕ) (k : Fin (m + 1)) : ℕ+ :=
  ⟨m + 1 - k.1, Nat.sub_pos_of_lt k.2⟩

@[simp] private lemma pnatSub_val (m : ℕ) (k : Fin (m + 1)) :
    (pnatSub m k).val = m + 1 - k.1 := rfl

private noncomputable def compsAppendLastEquiv (n : ℕ) :
    (Σ k : Fin (n + 1), {β : List ℕ+ // β ∈ NSym.compsOfWeight k.1}) ≃
      {γ : List ℕ+ // γ ∈ NSym.compsOfWeight (n + 1)} where
  toFun p := ⟨p.2.1 ++ [pnatSub n p.1], by
    rw [NSym.mem_compsOfWeight_iff, NSym.compWeight_append,
      NSym.mem_compsOfWeight_iff.mp p.2.2, NSym.compWeight_singleton, pnatSub_val]
    omega⟩
  invFun γ :=
    have hne : γ.1 ≠ [] := fun h0 ↦ by
      have hw := NSym.mem_compsOfWeight_iff.mp γ.2
      rw [h0, NSym.compWeight_nil] at hw
      exact Nat.zero_ne_add_one n hw
    have hwt : NSym.compWeight γ.1.dropLast < n + 1 := by
      have hw := NSym.mem_compsOfWeight_iff.mp γ.2
      have hdrop : γ.1.dropLast ++ [γ.1.getLast hne] = γ.1 := List.dropLast_append_getLast hne
      have hsum := congrArg NSym.compWeight hdrop
      rw [NSym.compWeight_append, NSym.compWeight_singleton, hw] at hsum
      have hpos : 0 < (γ.1.getLast hne).val := (γ.1.getLast hne).pos
      omega
    ⟨⟨NSym.compWeight γ.1.dropLast, hwt⟩,
      ⟨γ.1.dropLast, NSym.mem_compsOfWeight_iff.mpr rfl⟩⟩
  left_inv p := by
    rcases p with ⟨k, ⟨β, hβ⟩⟩
    have hdrop : (β ++ [pnatSub n k]).dropLast = β := by simp
    have hwt : NSym.compWeight β = k.1 := NSym.mem_compsOfWeight_iff.mp hβ
    have h1 : (⟨NSym.compWeight (β ++ [pnatSub n k]).dropLast, by
        rw [hdrop, hwt]; exact k.2⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp only; rw [hdrop, hwt])
    apply Sigma.ext h1
    dsimp only
    rw [Subtype.heq_iff_coe_eq (fun γ ↦ by rw [hdrop, hwt])]
    exact hdrop
  right_inv γ := by
    apply Subtype.ext
    have hne : γ.1 ≠ [] := fun h0 ↦ by
      have hw := NSym.mem_compsOfWeight_iff.mp γ.2
      rw [h0, NSym.compWeight_nil] at hw
      exact Nat.zero_ne_add_one n hw
    have hw := NSym.mem_compsOfWeight_iff.mp γ.2
    have hdrop : γ.1.dropLast ++ [γ.1.getLast hne] = γ.1 := List.dropLast_append_getLast hne
    have hsum := congrArg NSym.compWeight hdrop
    rw [NSym.compWeight_append, NSym.compWeight_singleton, hw] at hsum
    have hwt : NSym.compWeight γ.1.dropLast < n + 1 := by
      have hpos : 0 < (γ.1.getLast hne).val := (γ.1.getLast hne).pos
      omega
    have hlast : pnatSub n ⟨NSym.compWeight γ.1.dropLast, hwt⟩ = γ.1.getLast hne := by
      apply PNat.eq
      rw [pnatSub_val]
      dsimp only
      omega
    dsimp only
    rw [hlast, hdrop]

/-- Antipode formula on complete homogeneous generators:
`S(H_n) = ∑_{|α| = n} (-1)^{ℓ(α)} H_α`. -/
theorem antipode_nsymHGen (n : ℕ) :
    HopfAlgebra.antipode ℚ (nsymHGen n) =
      ∑ α ∈ NSym.compsOfWeight n, (-1 : ℚ) ^ α.length • nsymH α := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [nsymHGen_zero, HopfAlgebra.antipode_one, NSym.compsOfWeight_zero,
        Finset.sum_singleton, List.length_nil, pow_zero, one_smul, nsymH_nil]
    | succ m =>
      have hcounit : Coalgebra.counit (R := ℚ) (nsymHGen (m + 1)) = 0 := by
        rw [counit_nsymHGen, ite_eq_right (Nat.succ_ne_zero m)]
      have hcomul : Coalgebra.comul (R := ℚ) (nsymHGen (m + 1)) -
          nsymHGen (m + 1) ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] nsymHGen (m + 1) =
          ∑ k ∈ Finset.Ico 1 (m + 1), nsymHGen k ⊗ₜ[ℚ] nsymHGen (m + 1 - k) := by
        rw [comul_nsymHGen, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Nat.sub_self, ← Nat.Ico_zero_eq_range,
          Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), Nat.sub_zero, nsymHGen_zero]
        abel
      have hrec := HopfAlgebra.antipode_eq_neg_sub_sum_antipode_mul_of_comul_sub
        (Finset.Ico 1 (m + 1)) (nsymHGen (m + 1))
        (fun k ↦ nsymHGen k) (fun k ↦ nsymHGen (m + 1 - k)) hcounit hcomul
      have hrange : HopfAlgebra.antipode ℚ (nsymHGen (m + 1)) =
          - ∑ k ∈ Finset.range (m + 1),
              HopfAlgebra.antipode ℚ (nsymHGen k) * nsymHGen (m + 1 - k) := by
        rw [hrec, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m),
          Nat.sub_zero, nsymHGen_zero, HopfAlgebra.antipode_one, one_mul]
        abel
      rw [hrange, ← Fin.sum_univ_eq_sum_range]
      have hih : ∀ k : Fin (m + 1),
          HopfAlgebra.antipode ℚ (nsymHGen k.1) * nsymHGen (m + 1 - k.1) =
            ∑ β ∈ (NSym.compsOfWeight k.1).attach,
              (-1 : ℚ) ^ β.1.length • nsymH (β.1 ++ [pnatSub m k]) := by
        intro k
        rw [ih k.1 k.2, ← Finset.sum_attach (NSym.compsOfWeight k.1), Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Algebra.smul_mul_assoc, ← pnatSub_val m k, nsymHGen_pnat (pnatSub m k), nsymH_mul]
      simp_rw [hih, ← Finset.sum_neg_distrib]
      have hneg : ∀ (k : Fin (m + 1)) (β : {β : List ℕ+ // β ∈ NSym.compsOfWeight k.1}),
          -((-1 : ℚ) ^ β.1.length • nsymH (β.1 ++ [pnatSub m k])) =
          (-1 : ℚ) ^ (compsAppendLastEquiv m ⟨k, β⟩).1.length •
            nsymH (compsAppendLastEquiv m ⟨k, β⟩).1 := fun k β ↦ by
        have hlen : (compsAppendLastEquiv m ⟨k, β⟩).1.length = β.1.length + 1 := by
          simp [compsAppendLastEquiv]
        have hval : (compsAppendLastEquiv m ⟨k, β⟩).1 = β.1 ++ [pnatSub m k] := rfl
        rw [hlen, hval, pow_succ, mul_neg, mul_one, neg_smul]
      simp_rw [hneg]
      let g : (Σ k : Fin (m + 1), {β : List ℕ+ // β ∈ NSym.compsOfWeight k.1}) → ClassicalNSym :=
        fun p ↦ (-1 : ℚ) ^ (compsAppendLastEquiv m p).1.length • nsymH (compsAppendLastEquiv m p).1
      have hsig : (∑ x : Fin (m + 1), ∑ x₁ ∈ (NSym.compsOfWeight x.1).attach, g ⟨x, x₁⟩) =
          ∑ p ∈ Finset.univ.sigma (fun k : Fin (m + 1) ↦ (NSym.compsOfWeight k.1).attach), g p :=
        (Finset.sum_sigma (Finset.univ : Finset (Fin (m + 1)))
          (fun k ↦ (NSym.compsOfWeight k.1).attach) g).symm
      change (∑ x : Fin (m + 1), ∑ x₁ ∈ (NSym.compsOfWeight x.1).attach, g ⟨x, x₁⟩) = _
      rw [hsig]
      have heq := Equiv.sum_comp (compsAppendLastEquiv m)
        (fun γ : {γ : List ℕ+ // γ ∈ NSym.compsOfWeight (m + 1)} ↦
          (-1 : ℚ) ^ γ.1.length • nsymH γ.1)
      have huniv : Finset.univ.sigma (fun k : Fin (m + 1) ↦ (NSym.compsOfWeight k.1).attach) =
          (Finset.univ :
            Finset (Σ k : Fin (m + 1), {β : List ℕ+ // β ∈ NSym.compsOfWeight k.1})) := by
        ext ⟨k, β⟩; simp
      rw [huniv]
      exact heq.trans (Finset.sum_attach (NSym.compsOfWeight (m + 1))
        fun γ ↦ (-1 : ℚ) ^ γ.length • nsymH γ)

/-- Antipode formula on the complete homogeneous basis:
`S(H_α) = ∑_{β ≤ α^r} (-1)^{ℓ(β)} H_β`. -/
theorem antipode_nsymH (α : List ℕ+) :
    HopfAlgebra.antipode ℚ (nsymH α) =
      ∑ β ∈ refinements α.reverse, (-1 : ℚ) ^ β.length • nsymH β := by
  classical
  induction α with
  | nil =>
    rw [nsymH_nil, HopfAlgebra.antipode_one, List.reverse_nil]
    have href : refinements ([] : List ℕ+) = {[]} := by ext β; simp [coarsens_nil_right]
    rw [href, Finset.sum_singleton, List.length_nil, pow_zero, one_smul, nsymH_nil]
  | cons a α ih =>
    have hsplit : nsymH (a :: α) = nsymH [a] * nsymH α := by
      rw [nsymH_mul, List.singleton_append]
    rw [hsplit, HopfAlgebra.antipode_mul_antidistrib, ih, ← nsymHGen_pnat a, antipode_nsymHGen,
      Finset.sum_mul_sum, ← Finset.sum_product']
    have hbij : (refinements α.reverse ×ˢ NSym.compsOfWeight a.val).image
        (fun p ↦ p.1 ++ p.2) = refinements (a :: α).reverse := by
      ext γ
      rw [Finset.mem_image, mem_refinements_iff, List.reverse_cons, coarsens_append_right_iff]
      simp only [Finset.mem_product, mem_refinements_iff, NSym.mem_compsOfWeight_iff,
        coarsens_singleton_right, Prod.exists, and_comm, eq_comm]
    rw [← hbij, Finset.sum_image]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, nsymH_mul, List.length_append,
        pow_add, mul_comm ((-1 : ℚ) ^ p.1.length)]
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product, NSym.mem_compsOfWeight_iff] at hp₁ hp₂
      have hw : NSym.compWeight p₁.2 = NSym.compWeight p₂.2 := hp₁.2.trans hp₂.2.symm
      have hlen : p₁.1.length = p₂.1.length := by
        rcases List.append_eq_append_iff.mp heq with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
        · have ht0 : NSym.compWeight t = 0 := by
            have := congrArg NSym.compWeight ht2; rw [NSym.compWeight_append, hw] at this; omega
          rw [NSym.compWeight_eq_zero_iff.mp ht0, List.append_nil] at ht1; rw [ht1]
        · have ht0 : NSym.compWeight t = 0 := by
            have := congrArg NSym.compWeight ht2; rw [NSym.compWeight_append, hw] at this; omega
          rw [NSym.compWeight_eq_zero_iff.mp ht0, List.append_nil] at ht1; rw [ht1]
      exact Prod.ext ((List.append_inj heq hlen).1) ((List.append_inj heq hlen).2)

/-- Involution property of the antipode on `ClassicalNSym`: `S(S(x)) = x`. -/
theorem antipode_antipode_classicalNSym (x : ClassicalNSym) :
    HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ x) = x := by
  have hgen : ∀ n : ℕ, HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ (nsymHGen n)) =
      nsymHGen n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [nsymHGen_zero, HopfAlgebra.antipode_one, HopfAlgebra.antipode_one]
      | succ m =>
        have hl := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := ℚ) (nsymHGen (m + 1))
        rw [comul_nsymHGen, counit_nsymHGen, ite_eq_right (Nat.succ_ne_zero m), map_zero,
          map_sum, map_sum] at hl
        have hrew : ∑ p ∈ Finset.antidiagonal (m + 1),
            nsymHGen p.1 * HopfAlgebra.antipode ℚ (nsymHGen p.2) = 0 := by
          refine (Finset.sum_congr rfl fun p _ ↦ ?_).symm.trans hl
          rw [LinearMap.lTensor_tmul, LinearMap.mul'_apply]
        have hS := congrArg (HopfAlgebra.antipode ℚ) hrew
        rw [map_zero, map_sum] at hS
        have hS' : ∑ p ∈ Finset.antidiagonal (m + 1),
            HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ (nsymHGen p.2)) *
              HopfAlgebra.antipode ℚ (nsymHGen p.1) = 0 := by
          refine (Finset.sum_congr rfl fun p _ ↦ ?_).symm.trans hS
          rw [HopfAlgebra.antipode_mul_antidistrib]
        rw [← Finset.Nat.sum_antidiagonal_swap] at hS'
        dsimp only [Prod.fst_swap, Prod.snd_swap] at hS'
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
          nsymHGen_zero, HopfAlgebra.antipode_one, mul_one] at hS'
        have hl' : nsymHGen (m + 1) + ∑ j ∈ Finset.range (m + 1),
            nsymHGen j * HopfAlgebra.antipode ℚ (nsymHGen (m + 1 - j)) = 0 := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
            nsymHGen_zero, HopfAlgebra.antipode_one, mul_one, add_comm] at hrew
          exact hrew
        have hsum_eq : ∑ j ∈ Finset.range (m + 1),
            HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ (nsymHGen j)) *
              HopfAlgebra.antipode ℚ (nsymHGen (m + 1 - j)) =
            ∑ j ∈ Finset.range (m + 1),
              nsymHGen j * HopfAlgebra.antipode ℚ (nsymHGen (m + 1 - j)) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
        rw [add_comm, hsum_eq] at hS'
        exact add_right_cancel (hS'.trans hl'.symm)
  let SS : ClassicalNSym →ₐ[ℚ] ClassicalNSym :=
    AlgHom.ofLinearMap ((HopfAlgebra.antipode ℚ).comp (HopfAlgebra.antipode ℚ))
      (by simp only [LinearMap.comp_apply, HopfAlgebra.antipode_one])
      (fun a b ↦ by simp only [LinearMap.comp_apply, HopfAlgebra.antipode_mul_antidistrib])
  have hid : SS = AlgHom.id ℚ ClassicalNSym :=
    classicalNSym_algHom_ext fun a ↦ by simpa [SS, ← nsymHGen_pnat] using hgen a.val
  exact DFunLike.congr_fun hid x

/-- Elementary noncommutative symmetric function `E_α = ∑_{β ≤ α} (-1)^{|α| - ℓ(β)} H_β`. -/
noncomputable def nsymE (α : List ℕ+) : ClassicalNSym :=
  ∑ β ∈ refinements α, (-1 : ℚ) ^ (NSym.compWeight α - β.length) • nsymH β

theorem nsymE_def (α : List ℕ+) :
    nsymE α = ∑ β ∈ refinements α, (-1 : ℚ) ^ (NSym.compWeight α - β.length) • nsymH β := rfl

@[simp] theorem nsymE_nil : nsymE [] = 1 := by
  have href : refinements ([] : List ℕ+) = {[]} := by ext β; simp [coarsens_nil_right]
  simp [nsymE_def, href]

/-- Elementary generator `E_n` in `ClassicalNSym` (with `E_0 = 1`). -/
noncomputable def nsymEGen (n : ℕ) : ClassicalNSym :=
  if h : 0 < n then nsymE [⟨n, h⟩] else 1

@[simp] theorem nsymEGen_zero : nsymEGen 0 = 1 := by simp [nsymEGen]

theorem nsymEGen_pnat (a : ℕ+) : nsymEGen a.val = nsymE [a] := by
  rw [nsymEGen, dite_eq_left a.pos]
  congr 2

theorem nsymE_mul (α₁ α₂ : List ℕ+) : nsymE α₁ * nsymE α₂ = nsymE (α₁ ++ α₂) := by
  classical
  rw [nsymE_def, nsymE_def, nsymE_def, Finset.sum_mul_sum, ← Finset.sum_product']
  have hbij : (refinements α₁ ×ˢ refinements α₂).image (fun p ↦ p.1 ++ p.2) =
      refinements (α₁ ++ α₂) := by
    ext γ
    rw [Finset.mem_image, mem_refinements_iff, coarsens_append_right_iff]
    simp only [Finset.mem_product, mem_refinements_iff, Prod.exists, eq_comm]
    tauto
  rw [← hbij, Finset.sum_image]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_product, mem_refinements_iff, mem_refinements_iff] at hp
    have h1 : p.1.length ≤ NSym.compWeight α₁ := by
      rw [NSym.compWeight_eq_of_coarsens hp.1]; exact NSym.length_le_compWeight p.1
    have h2 : p.2.length ≤ NSym.compWeight α₂ := by
      rw [NSym.compWeight_eq_of_coarsens hp.2]; exact NSym.length_le_compWeight p.2
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, nsymH_mul,
      NSym.compWeight_append, List.length_append, ← pow_add]
    congr 1
    rw [show NSym.compWeight α₁ + NSym.compWeight α₂ - (p.1.length + p.2.length) =
      (NSym.compWeight α₁ - p.1.length) + (NSym.compWeight α₂ - p.2.length) by omega]
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product, mem_refinements_iff, mem_refinements_iff] at hp₁ hp₂
    have hw : NSym.compWeight p₁.1 = NSym.compWeight p₂.1 :=
      (NSym.compWeight_eq_of_coarsens hp₁.1).symm.trans (NSym.compWeight_eq_of_coarsens hp₂.1)
    have hlen : p₁.1.length = p₂.1.length := by
      rcases List.append_eq_append_iff.mp heq with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
      · have ht0 : NSym.compWeight t = 0 := by
          have := congrArg NSym.compWeight ht1; rw [NSym.compWeight_append, hw] at this; omega
        rw [NSym.compWeight_eq_zero_iff.mp ht0, List.append_nil] at ht1; rw [ht1]
      · have ht0 : NSym.compWeight t = 0 := by
          have := congrArg NSym.compWeight ht1; rw [NSym.compWeight_append, hw] at this; omega
        rw [NSym.compWeight_eq_zero_iff.mp ht0, List.append_nil] at ht1; rw [ht1]
    exact Prod.ext ((List.append_inj heq hlen).1) ((List.append_inj heq hlen).2)

theorem nsymE_prod (α : List ℕ+) : nsymE α = (α.map fun a ↦ nsymE [a]).prod := by
  induction α with
  | nil => simp
  | cons a α ih => rw [List.map_cons, List.prod_cons, ← ih, nsymE_mul, List.singleton_append]

private lemma sum_coarsenings_alt_eq_zero {γ : List ℕ+} (hγ : 2 ≤ γ.length) :
    (∑ α ∈ NSym.coarsenings γ, (-1 : ℚ) ^ (γ.length - α.length)) = 0 := by
  let φ : ClassicalNSym →ₐ[ℚ] ℚ := nsymLift fun _ : ℕ+ ↦ (1 : ℚ)
  have hφH : ∀ α : List ℕ+, φ (nsymH α) = 1 := fun α ↦ by
    rw [nsymLift_nsymH]
    exact List.prod_eq_one fun q hq ↦ (List.mem_map.mp hq).elim fun _ ⟨_, h⟩ ↦ h.symm
  have hφR : ∀ n (η : List ℕ+), η.length = n → 2 ≤ n → φ (nsymR η) = 0 := by
    intro n
    induction n with
    | zero => intro _ _ h0; omega
    | succ k ih =>
      intro η hlen hk
      rcases η with _ | ⟨c, η'⟩
      · simp at hlen
      · have hne' : η' ≠ [] := by intro h0; subst h0; simp at hlen; omega
        have hmul := congrArg φ (nsymR_mul (List.cons_ne_nil c []) hne')
        rw [map_mul, map_add, nsymR_singleton, List.singleton_append, hφH [c], one_mul] at hmul
        rcases eq_or_ne k 1 with rfl | hk1
        · rcases η' with _ | ⟨d, u⟩
          · exact absurd rfl hne'
          · cases u with
            | nil =>
              rw [NSym.nearConcat_singleton_cons, nsymR_singleton, nsymR_singleton,
                hφH [c + d], hφH [d]] at hmul
              linarith
            | cons _ _ => simp at hlen
        · have hk2 : 2 ≤ k := by omega
          have hη' : η'.length = k := by simpa using hlen
          have hnc : (NSym.nearConcat [c] η').length = k := by
            rw [NSym.length_nearConcat (List.cons_ne_nil c []) hne', List.length_singleton]
            omega
          rw [ih η' hη' hk2, ih _ hnc hk2, add_zero] at hmul
          exact hmul.symm
  have hsum : φ (nsymR γ) = ∑ α ∈ NSym.coarsenings γ, (-1 : ℚ) ^ (γ.length - α.length) := by
    rw [nsymR_eq_sum_coarsenings, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, smul_eq_mul, hφH α, mul_one]
  exact hsum.symm.trans (hφR γ.length γ rfl hγ)

private lemma nsymH_singleton_eq_sum_nsymE (a : ℕ+) :
    nsymH [a] = ∑ α ∈ refinements [a], (-1 : ℚ) ^ (a.val - α.length) • nsymE α := by
  classical
  have href : refinements [a] = NSym.compsOfWeight a.val := by
    ext α; simp [coarsens_singleton_right]
  rw [href]
  simp_rw [nsymE_def, Finset.smul_sum]
  have hswap : (∑ α ∈ NSym.compsOfWeight a.val, ∑ γ ∈ refinements α,
        (-1 : ℚ) ^ (a.val - α.length) • (-1 : ℚ) ^ (NSym.compWeight α - γ.length) • nsymH γ) =
      ∑ γ ∈ NSym.compsOfWeight a.val,
        (∑ α ∈ NSym.coarsenings γ, (-1 : ℚ) ^ (γ.length - α.length)) • nsymH γ := by
    have hext : ∀ α ∈ NSym.compsOfWeight a.val,
        (∑ γ ∈ refinements α,
          (-1 : ℚ) ^ (a.val - α.length) • (-1 : ℚ) ^ (NSym.compWeight α - γ.length) • nsymH γ) =
        ∑ γ ∈ NSym.compsOfWeight a.val,
          if γ ∈ refinements α then (-1 : ℚ) ^ (γ.length - α.length) • nsymH γ else 0 := by
      intro α hα
      have hw : NSym.compWeight α = a.val := NSym.mem_compsOfWeight_iff.mp hα
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext γ
        simp only [Finset.mem_filter, NSym.mem_compsOfWeight_iff, mem_refinements_iff]
        exact ⟨fun h ↦ ⟨(NSym.compWeight_eq_of_coarsens h).symm.trans hw, h⟩, And.right⟩)
        fun γ hγ ↦ ?_
      have hγα : NSym.Coarsens γ α := mem_refinements_iff.mp (Finset.mem_filter.mp hγ).2
      have hlen1 : α.length ≤ γ.length := NSym.length_le_of_coarsens hγα
      have hlen2 : γ.length ≤ a.val := by
        rw [← (NSym.compWeight_eq_of_coarsens hγα).symm.trans hw]
        exact NSym.length_le_compWeight γ
      rw [smul_smul, hw, ← pow_add]
      congr 1
      have hpar : (a.val - α.length) + (a.val - γ.length) =
          2 * (a.val - γ.length) + (γ.length - α.length) := by omega
      rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_smul]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext α
    simp only [Finset.mem_filter, NSym.mem_compsOfWeight_iff, mem_refinements_iff,
      NSym.mem_coarsenings_iff]
    have hγw : NSym.compWeight γ = a.val := NSym.mem_compsOfWeight_iff.mp hγ
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(NSym.compWeight_eq_of_coarsens h).trans hγw, h⟩⟩
  rw [hswap, Finset.sum_eq_single [a]]
  · have hcoars : NSym.coarsenings [a] = {[a]} := by
      ext α
      simp only [NSym.mem_coarsenings_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ by
        have hlen := NSym.length_le_of_coarsens h
        have hwt := NSym.compWeight_eq_of_coarsens h
        rcases α with _ | ⟨x, t⟩
        · simp at hwt; exact absurd hwt.symm a.ne_zero
        · rcases t with _ | ⟨y, u⟩
          · simp only [NSym.compWeight_singleton] at hwt; exact congrArg (· :: []) (PNat.eq hwt)
          · simp at hlen,
        fun h ↦ h ▸ NSym.coarsens_refl [a]⟩
    simp [hcoars]
  · intro γ hγ hne
    have hγwt : NSym.compWeight γ = a.val := NSym.mem_compsOfWeight_iff.mp hγ
    have hγlen : 2 ≤ γ.length := by
      cases γ with
      | nil => simp at hγwt; exact absurd hγwt.symm a.ne_zero
      | cons x t =>
        cases t with
        | nil =>
          simp only [NSym.compWeight_singleton] at hγwt
          exact absurd (congrArg (· :: []) (PNat.eq hγwt)) hne
        | cons y u => simp
    rw [sum_coarsenings_alt_eq_zero hγlen, zero_smul]
  · intro hnot
    exact absurd (NSym.mem_compsOfWeight_iff.mpr (NSym.compWeight_singleton a)) hnot

/-- Möbius inverse expressing `H_β` in the elementary basis:
`H_β = ∑_{α ≤ β} (-1)^{|β| - ℓ(α)} E_α`. -/
theorem nsymH_eq_sum_refinements_nsymE (β : List ℕ+) :
    nsymH β = ∑ α ∈ refinements β, (-1 : ℚ) ^ (NSym.compWeight β - α.length) • nsymE α := by
  classical
  induction β with
  | nil =>
    have href : refinements ([] : List ℕ+) = {[]} := by ext α; simp [coarsens_nil_right]
    simp [href]
  | cons b β ih =>
    have hmul : nsymH (b :: β) = nsymH [b] * nsymH β := by rw [nsymH_mul, List.singleton_append]
    rw [hmul, nsymH_singleton_eq_sum_nsymE b, ih, Finset.sum_mul_sum, ← Finset.sum_product']
    have hbij : (refinements [b] ×ˢ refinements β).image (fun p ↦ p.1 ++ p.2) =
        refinements (b :: β) := by
      ext γ
      rw [Finset.mem_image, mem_refinements_iff, coarsens_cons_right_iff]
      simp only [Finset.mem_product, mem_refinements_iff, coarsens_singleton_right, Prod.exists,
        eq_comm]
      tauto
    rw [← hbij, Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_product, mem_refinements_iff, mem_refinements_iff] at hp
      have h1 : p.1.length ≤ b.val := by
        rw [← coarsens_singleton_right.mp hp.1]; exact NSym.length_le_compWeight p.1
      have h2 : p.2.length ≤ NSym.compWeight β := by
        rw [NSym.compWeight_eq_of_coarsens hp.2]; exact NSym.length_le_compWeight p.2
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, nsymE_mul,
        NSym.compWeight_cons, List.length_append, ← pow_add]
      congr 1
      rw [show b.val + NSym.compWeight β - (p.1.length + p.2.length) =
        (b.val - p.1.length) + (NSym.compWeight β - p.2.length) by omega]
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product, mem_refinements_iff,
        coarsens_singleton_right] at hp₁ hp₂
      have hw : NSym.compWeight p₁.1 = NSym.compWeight p₂.1 := hp₁.1.trans hp₂.1.symm
      have hlen : p₁.1.length = p₂.1.length := by
        rcases List.append_eq_append_iff.mp heq with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
        · have ht0 : NSym.compWeight t = 0 := by
            have := congrArg NSym.compWeight ht1; rw [NSym.compWeight_append, hw] at this; omega
          rw [NSym.compWeight_eq_zero_iff.mp ht0, List.append_nil] at ht1; rw [ht1]
        · have ht0 : NSym.compWeight t = 0 := by
            have := congrArg NSym.compWeight ht1; rw [NSym.compWeight_append, hw] at this; omega
          rw [NSym.compWeight_eq_zero_iff.mp ht0, List.append_nil] at ht1; rw [ht1]
      exact Prod.ext ((List.append_inj heq hlen).1) ((List.append_inj heq hlen).2)

theorem nsymE_eq_antipode_nsymH_reverse (α : List ℕ+) :
    nsymE α = (-1 : ℚ) ^ NSym.compWeight α • HopfAlgebra.antipode ℚ (nsymH α.reverse) := by
  induction α with
  | nil => rw [nsymE_nil, List.reverse_nil, nsymH_nil, HopfAlgebra.antipode_one,
      NSym.compWeight_nil, pow_zero, one_smul]
  | cons a α ih =>
    have hsplit : nsymE (a :: α) = nsymE [a] * nsymE α := by rw [nsymE_mul, List.singleton_append]
    have ha : nsymE [a] = (-1 : ℚ) ^ a.val • HopfAlgebra.antipode ℚ (nsymH [a]) := by
      have href : refinements [a] = NSym.compsOfWeight a.val := by
        ext β; simp [coarsens_singleton_right]
      rw [nsymE_def, href, ← nsymHGen_pnat a, antipode_nsymHGen, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [smul_smul, ← pow_add, NSym.compWeight_singleton]
      have hlen : β.length ≤ a.val := by
        rw [← NSym.mem_compsOfWeight_iff.mp hβ]; exact NSym.length_le_compWeight β
      congr 1
      have hpar : a.val + β.length = (a.val - β.length) + 2 * β.length := by omega
      rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have hrev : (a :: α).reverse = α.reverse ++ [a] := List.reverse_cons
    rw [hsplit, ha, ih, hrev, ← nsymH_mul, HopfAlgebra.antipode_mul_antidistrib,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add, NSym.compWeight_cons]

/-- Elementary basis `{E_α}` of `ClassicalNSym`. -/
noncomputable def nsymBasisE : Module.Basis (List ℕ+) ℚ ClassicalNSym :=
  Module.Basis.mk
    (v := nsymE)
    (by
      classical
      rw [linearIndependent_iff]
      intro c hsum
      let c' : List ℕ+ →₀ ℚ :=
        Finsupp.onFinset c.support (fun α ↦ c α * (-1 : ℚ) ^ NSym.compWeight α)
          fun α h ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ h (by simp [h0])
      have hS := congrArg (HopfAlgebra.antipode ℚ) hsum
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        nsymE_eq_antipode_nsymH_reverse, antipode_antipode_classicalNSym, smul_smul, map_zero] at hS
      have hc' : Finsupp.linearCombination ℚ (fun α : List ℕ+ ↦ nsymH α.reverse) c' = 0 := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        have hsub : c'.support ⊆ c.support := Finsupp.support_onFinset_subset
        rw [Finset.sum_subset hsub (fun α _ hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot])]
        refine hS.symm.trans (Finset.sum_congr rfl fun α _ ↦ ?_) |>.symm
        simp [c']
      have hli : LinearIndependent ℚ (fun α : List ℕ+ ↦ nsymH α.reverse) := by
        have hcomp : LinearIndependent ℚ (⇑nsymBasisH ∘ List.reverse) :=
          (nsymBasisH.linearIndependent).comp List.reverse List.reverse_injective
        have hfun : (⇑nsymBasisH ∘ List.reverse) = (fun α : List ℕ+ ↦ nsymH α.reverse) := by
          funext α; simp
        rwa [hfun] at hcomp
      have hc0 := linearIndependent_iff.mp hli c' hc'
      ext α
      have hα : c' α = 0 := DFunLike.congr_fun hc0 α
      change c α * (-1 : ℚ) ^ NSym.compWeight α = 0 at hα
      have hpow : ((-1 : ℚ) ^ NSym.compWeight α) ≠ 0 := pow_ne_zero _ (by decide)
      exact (mul_eq_zero.mp hα).resolve_right hpow)
    (by
      rw [← nsymBasisH.span_eq, Submodule.span_le]
      rintro _ ⟨β, rfl⟩
      rw [SetLike.mem_coe, nsymBasisH_apply, nsymH_eq_sum_refinements_nsymE]
      exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))

@[simp] theorem nsymBasisE_apply (α : List ℕ+) : nsymBasisE α = nsymE α := by
  rw [nsymBasisE, Module.Basis.coe_mk]

/-- The graded partition `sort(α)` obtained by sorting the parts of a strong composition `α`. -/
def partitionOfComp (α : List ℕ+) : Σ n : ℕ, n.Partition :=
  ⟨NSym.compWeight α,
    { parts := (α.map PNat.val : Multiset ℕ)
      parts_pos := by
        intro i hi
        rw [Multiset.mem_coe, List.mem_map] at hi
        rcases hi with ⟨a, _, rfl⟩
        exact a.pos
      parts_sum := by rw [Multiset.sum_coe]; rfl }⟩

@[simp] theorem partitionOfComp_fst (α : List ℕ+) :
    (partitionOfComp α).1 = NSym.compWeight α := rfl

@[simp] theorem partitionOfComp_parts (α : List ℕ+) :
    (partitionOfComp α).2.parts = (α.map PNat.val : Multiset ℕ) := rfl

@[simp] theorem partitionOfComp_nil : partitionOfComp [] = ⟨0, default⟩ := by
  refine Sigma.ext rfl (heq_of_eq (Nat.Partition.ext ?_))
  rw [partitionOfComp_parts, List.map_nil, Multiset.coe_nil, Nat.Partition.partition_zero_parts]

/-- Canonical strong composition obtained by listing the parts of a graded partition `λ` in
decreasing order. -/
def compOfPartition (lam : Σ n : ℕ, n.Partition) : List ℕ+ :=
  (lam.2.parts.sort (· ≥ ·)).pmap (fun k hk ↦ (⟨k, hk⟩ : ℕ+))
    (fun _ hk ↦ lam.2.parts_pos ((Multiset.mem_sort _).mp hk))

theorem partitionOfComp_compOfPartition (lam : Σ n : ℕ, n.Partition) :
    partitionOfComp (compOfPartition lam) = lam := by
  have hmap : (compOfPartition lam).map PNat.val = lam.2.parts.sort (· ≥ ·) := by
    let f : (k : ℕ) → 0 < k → ℕ+ := fun k hk ↦ ⟨k, hk⟩
    change (List.pmap f (lam.2.parts.sort (· ≥ ·)) _).map PNat.val = _
    rw [List.map_pmap]
    exact List.pmap_eq_self.mpr fun _ _ ↦ rfl
  have hwt : NSym.compWeight (compOfPartition lam) = lam.1 := by
    rw [NSym.compWeight_def, hmap, lam.2.sum_sort_parts]
  have hparts : (partitionOfComp (compOfPartition lam)).2.parts = lam.2.parts := by
    rw [partitionOfComp_parts, hmap, Multiset.sort_eq]
  have haux : ∀ {a b : ℕ} {p : a.Partition} {q : b.Partition},
      a = b → p.parts = q.parts → (⟨a, p⟩ : Σ n : ℕ, n.Partition) = ⟨b, q⟩ := by
    rintro a _ p q rfl hpq
    exact Sigma.ext rfl (heq_of_eq (Nat.Partition.ext hpq))
  exact haux hwt hparts

/-- Finite set of all strong compositions `α` with `sort(α) = λ`. -/
def compsOfPartition (lam : Σ n : ℕ, n.Partition) : Finset (List ℕ+) :=
  (NSym.compsOfWeight lam.1).filter fun α ↦ partitionOfComp α = lam

@[simp] theorem mem_compsOfPartition_iff {lam : Σ n : ℕ, n.Partition} {α : List ℕ+} :
    α ∈ compsOfPartition lam ↔ partitionOfComp α = lam := by
  simp only [compsOfPartition, Finset.mem_filter, NSym.mem_compsOfWeight_iff,
    and_iff_right_iff_imp]
  intro h
  exact congrArg Sigma.fst h

theorem compOfPartition_mem_compsOfPartition (lam : Σ n : ℕ, n.Partition) :
    compOfPartition lam ∈ compsOfPartition lam :=
  mem_compsOfPartition_iff.mpr (partitionOfComp_compOfPartition lam)

/-- Forgetful algebra homomorphism `χ : ClassicalNSym →ₐ[ℚ] Sym` sending `H_a` to `h_a`. -/
noncomputable def nsymChiAlgHom : ClassicalNSym →ₐ[ℚ] Sym :=
  nsymLift fun a : ℕ+ ↦ symHGen a.val

/-- Forgetful bialgebra and Hopf morphism `χ : ClassicalNSym →ₐc[ℚ] Sym` sending
`H_α ↦ h_{sort(α)}`. -/
noncomputable def nsymChi : ClassicalNSym →ₐc[ℚ] Sym :=
  BialgHom.ofAlgHom nsymChiAlgHom
    (by
      apply classicalNSym_algHom_ext
      intro a
      simp only [AlgHom.comp_apply, nsymChiAlgHom, ← nsymHGen_pnat,
        nsymLift_nsymHGen, Bialgebra.counitAlgHom_apply, counit_nsymHGen, a.ne_zero, ↓reduceIte]
      exact TauCeti.SymmetricFunction.counit_of_ne_zero ℚ a.ne_zero (TauCeti.stableHsymm ℚ a.val))
    (by
      apply classicalNSym_algHom_ext
      intro a
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
        nsymChiAlgHom, ← nsymHGen_pnat, nsymLift_nsymHGen, comul_nsymHGen, map_sum, comul_symHGen]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases p.1 with
      | zero =>
        cases p.2 with
        | zero => simp
        | succ m =>
          have h1 : nsymLift (fun b : ℕ+ ↦ symHGen b.val) (nsymHGen (m + 1)) =
              symHGen (m + 1) := nsymLift_nsymHGen _ ⟨m + 1, Nat.succ_pos m⟩
          simp [h1]
      | succ k =>
        have hk : nsymLift (fun b : ℕ+ ↦ symHGen b.val) (nsymHGen (k + 1)) =
            symHGen (k + 1) := nsymLift_nsymHGen _ ⟨k + 1, Nat.succ_pos k⟩
        cases p.2 with
        | zero => simp [hk]
        | succ m =>
          have hm : nsymLift (fun b : ℕ+ ↦ symHGen b.val) (nsymHGen (m + 1)) =
              symHGen (m + 1) := nsymLift_nsymHGen _ ⟨m + 1, Nat.succ_pos m⟩
          simp [hk, hm])

@[simp] theorem nsymChi_nsymHGen (n : ℕ) : nsymChi (nsymHGen n) = symHGen n := by
  cases n with
  | zero => simp
  | succ k =>
    let a : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    change nsymChiAlgHom (nsymHGen a.val) = symHGen a.val
    rw [nsymChiAlgHom, nsymLift_nsymHGen]

@[simp] theorem nsymChi_nsymH (α : List ℕ+) : nsymChi (nsymH α) = symH (partitionOfComp α) := by
  rw [nsymH_prod, map_list_prod, symH_eq_multiset_prod, partitionOfComp_parts, Multiset.map_coe,
    Multiset.prod_coe, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ ↦ ?_
  simp only [Function.comp_apply, ← nsymHGen_pnat, nsymChi_nsymHGen]

theorem nsymChi_antipode (x : ClassicalNSym) :
    nsymChi (HopfAlgebra.antipode ℚ x) = HopfAlgebra.antipode ℚ (nsymChi x) :=
  BialgHomClass.map_antipode nsymChi x

private theorem antipode_symHGen (n : ℕ) :
    HopfAlgebra.antipode ℚ (symHGen n) = (-1 : ℚ) ^ n • symEGen n :=
  TauCeti.SymmetricFunction.antipode_of_stableHsymm (R := ℚ) n

@[simp] theorem nsymChi_nsymEGen (n : ℕ) : nsymChi (nsymEGen n) = symEGen n := by
  cases n with
  | zero => simp
  | succ k =>
    let a : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have ha : nsymE [a] = (-1 : ℚ) ^ a.val • HopfAlgebra.antipode ℚ (nsymH [a]) := by
      simpa using nsymE_eq_antipode_nsymH_reverse [a]
    change nsymChi (nsymEGen a.val) = symEGen a.val
    rw [nsymEGen_pnat a, ha, map_smul, nsymChi_antipode, ← nsymHGen_pnat a, nsymChi_nsymHGen,
      antipode_symHGen, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

@[simp] theorem nsymChi_nsymE (α : List ℕ+) : nsymChi (nsymE α) = symE (partitionOfComp α) := by
  rw [nsymE_prod, map_list_prod, symE_eq_multiset_prod, partitionOfComp_parts, Multiset.map_coe,
    Multiset.prod_coe, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ ↦ ?_
  simp only [Function.comp_apply, ← nsymEGen_pnat, nsymChi_nsymEGen]

theorem nsymChi_surjective : Function.Surjective nsymChi := by
  intro y
  refine ⟨∑ lam ∈ (symBasisH.repr y).support,
      symBasisH.repr y lam • nsymH (compOfPartition lam), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← symBasisH.linearCombination_repr y, Finsupp.linearCombination_apply,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul, nsymChi_nsymH, partitionOfComp_compOfPartition, symBasisH_apply]

end ClassicalNSymHopf

end Papers.arxiv_2412_11013
