module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2406_07569.EssentialSubalgebras
public import Papers.arxiv_2406_07569.JacobianSimplicity
public import TauCeti.Algebra.Module.Submodule.Essential

import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.TFAE

/-!
# Essentiality Criteria for Subalgebras of $\mathcal{D}(A)$

This module formalizes Lemma 3.2 (`\label{a27Dec19}`) of V. V. Bavula, arXiv:2406.07569v1,
together with a counterexample showing that the unfiltered dimension equalities in conditions (3)
and (4) of Lemma 3.2 must be restricted to the finite-dimensional filtration pieces $R_i$ and
$\mathcal{D}(A)_i$, in Lean under standard Lean axioms:

1. **Derivations in $R$ and right-module tensor products**: `subalgDerSubmodule` ($D_R = R \cap
   \mathrm{Der}_K(A)$) and the right-action wrapper `RightMod A M` enabling $M \otimes_A Q$ over
   a commutative domain $A$ without orphan instances.
2. **Counterexample to unfiltered (3)–(4)**: `lemma_a27Dec19_unfiltered_dim_counterexample` proves
   that for $K = \mathbb{Q}$, $A = \mathbb{Q}[x, y]$, $Q = \mathrm{Frac}(A)$, and
   $R = \mathbb{Q}[x, y][\partial_x] \subsetneq \mathcal{D}(A)$, both $Q \otimes_A R$ and
   $Q \otimes_A \mathcal{D}(A)$ (and their right-tensor counterparts) have rank $\aleph_0$ and
   `finrank` $0$, yet $R_1$ is not essential in $\mathcal{D}(A)_1$ and
   $Q \otimes_A R \to Q \otimes_A \mathcal{D}(A)$ is not surjective.
3. **Generation of $\mathcal{D}(Q)$ by $Q$ and $\mathrm{Der}_K(Q)$**:
   `diffOpSubalgebra_eq_adjoinDeriv_fractionRing` proves that over a characteristic-zero field $K$,
   $\mathcal{D}(Q) = Q[\mathrm{Der}_K(Q)]$ for the fraction field $Q$ of an essentially
   finite-type domain $A$.
4. **Repaired 10-way equivalence**: `lemma_a27Dec19_tfae` proves the 10-way `List.TFAE` of
   Lemma 3.2 with conditions (3) and (4) stated at every filtration level $i \ge 0$.

## Source correspondence

- Source preprint: V. V. Bavula, arXiv:2406.07569v1 (`main.tex` lines 1756–1772).
- `\label{a27Dec19}`: `lemma_a27Dec19_tfae`, `lemma_a27Dec19_unfiltered_dim_counterexample`.

## Formalization notes

- In Lemma 3.2 (`\label{a27Dec19}`, `main.tex` lines 1761–1762), conditions (3) and (4) assert
  $\dim_Q(Q \otimes_A R) = \dim_Q(Q \otimes_A \mathcal{D}(A))$ and
  $\dim_Q(R \otimes_A Q) = \dim_Q(\mathcal{D}(A) \otimes_A Q)$ without restricting to the
  filtration pieces $R_i$ and $\mathcal{D}(A)_i$. For $A = \mathbb{Q}[x, y]$ and
  $R = A[\partial_x]$, both sides have countable $Q$-dimension $\aleph_0$ while $R_1$ is not
  essential in $\mathcal{D}(A)_1$ (`lemma_a27Dec19_unfiltered_dim_counterexample`). Restricting (3)
  and (4) to all filtration levels $i \ge 0$ yields the 10-way equivalence `lemma_a27Dec19_tfae`.
-/

public section

namespace Papers.arxiv_2406_07569

open scoped Cardinal OreLocalization TensorProduct nonZeroDivisors

/-! ### 1. Derivations in `R`, `RightMod`, and tensor-product / essentiality API -/

section SubalgDerAndRightMod

/-- Submodule of derivations $D_R = R \cap \mathrm{Der}_K(A)$ inside $\mathrm{Der}_K(A)$. -/
def subalgDerSubmodule {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {R : Subalgebra K (Module.End K A)} (hAR : (Algebra.lmul K A).range ≤ R) :
    Submodule A (Derivation K A A) where
  carrier := {δ : Derivation K A A | δ.toLinearMap ∈ R}
  add_mem' h₁ h₂ := R.add_mem h₁ h₂
  zero_mem' := R.zero_mem
  smul_mem' a δ hδ := by
    have h : (a • δ).toLinearMap = Algebra.lmul K A a * δ.toLinearMap := LinearMap.ext fun _ ↦ rfl
    change (a • δ).toLinearMap ∈ R
    rw [h]; exact R.mul_mem (hAR ⟨a, rfl⟩) hδ

@[simp, grind =]
theorem mem_subalgDerSubmodule_iff {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {R : Subalgebra K (Module.End K A)} (hAR : (Algebra.lmul K A).range ≤ R)
    {δ : Derivation K A A} :
    δ ∈ subalgDerSubmodule hAR ↔ δ.toLinearMap ∈ R := Iff.rfl

/-- Wrapper viewing a right $A$-module (`Module Aᵐᵒᵖ M`) over a commutative ring $A$ as a left
$A$-module via `a • ⟨m⟩ = ⟨MulOpposite.op a • m⟩`, enabling standard `TensorProduct A` without
orphan instances. -/
@[ext]
structure RightMod (A M : Type*) where
  /-- Underlying element of the right $A$-module `M`. -/
  val : M

namespace RightMod

section AddCommMonoid

variable {A M : Type*} [AddCommMonoid M]

instance : Zero (RightMod A M) := ⟨⟨0⟩⟩
instance : Add (RightMod A M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

@[simp, grind =] theorem val_zero : (0 : RightMod A M).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : RightMod A M) : (x + y).val = x.val + y.val := rfl

instance : AddCommMonoid (RightMod A M) where
  add_assoc x y z := RightMod.ext (add_assoc x.val y.val z.val)
  zero_add x := RightMod.ext (zero_add x.val)
  add_zero x := RightMod.ext (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := RightMod.ext (zero_nsmul x.val)
  nsmul_succ n x := RightMod.ext (succ_nsmul x.val n)
  add_comm x y := RightMod.ext (add_comm x.val y.val)

end AddCommMonoid

section AddCommGroup

variable {A M : Type*} [AddCommGroup M]

instance : Neg (RightMod A M) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (RightMod A M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp, grind =] theorem val_neg (x : RightMod A M) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : RightMod A M) : (x - y).val = x.val - y.val := rfl

instance : AddCommGroup (RightMod A M) where
  toAddCommMonoid := inferInstance
  toNeg := inferInstance
  toSub := inferInstance
  neg_add_cancel x := RightMod.ext (neg_add_cancel x.val)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := RightMod.ext (zero_zsmul x.val)
  zsmul_succ' n x := RightMod.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n x := RightMod.ext (by
    change (Int.negSucc n : ℤ) • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul, Nat.succ_eq_add_one])
  sub_eq_add_neg x y := RightMod.ext (sub_eq_add_neg x.val y.val)

end AddCommGroup

section Module

variable {A M N : Type*} [CommRing A] [AddCommMonoid M] [Module Aᵐᵒᵖ M]

instance : SMul A (RightMod A M) := ⟨fun a x ↦ ⟨MulOpposite.op a • x.val⟩⟩

@[simp, grind =]
theorem val_smul (a : A) (x : RightMod A M) : (a • x).val = MulOpposite.op a • x.val := rfl

instance : Module A (RightMod A M) where
  one_smul x := RightMod.ext <| by rw [val_smul, MulOpposite.op_one, one_smul]
  mul_smul a b x := RightMod.ext <| by
    rw [val_smul, val_smul, val_smul, mul_comm a b, MulOpposite.op_mul, mul_smul]
  smul_zero a := RightMod.ext (smul_zero _)
  smul_add a x y := RightMod.ext (smul_add _ x.val y.val)
  add_smul a b x := RightMod.ext <| by
    rw [val_smul, val_add, val_smul, val_smul, MulOpposite.op_add, add_smul]
  zero_smul x := RightMod.ext <| by rw [val_smul, val_zero, MulOpposite.op_zero, zero_smul]

/-- Functorial action of `RightMod A` on $A^{\mathrm{op}}$-linear maps. -/
def map [AddCommMonoid N] [Module Aᵐᵒᵖ N] (f : M →ₗ[Aᵐᵒᵖ] N) :
    RightMod A M →ₗ[A] RightMod A N where
  toFun x := ⟨f x.val⟩
  map_add' x y := RightMod.ext (f.map_add x.val y.val)
  map_smul' a x := RightMod.ext (f.map_smul (MulOpposite.op a) x.val)

private lemma map_apply_aux [AddCommMonoid N] [Module Aᵐᵒᵖ N] (f : M →ₗ[Aᵐᵒᵖ] N)
    (x : RightMod A M) : map f x = ⟨f x.val⟩ := rfl

@[simp, grind =]
theorem map_apply [AddCommMonoid N] [Module Aᵐᵒᵖ N] (f : M →ₗ[Aᵐᵒᵖ] N) (x : RightMod A M) :
    map f x = ⟨f x.val⟩ := map_apply_aux f x

/-- Corresponding $A$-submodule of `RightMod A M` for an $A^{\mathrm{op}}$-submodule `S ≤ M`. -/
def submodule (S : Submodule Aᵐᵒᵖ M) : Submodule A (RightMod A M) where
  carrier := {x : RightMod A M | x.val ∈ S}
  add_mem' hx hy := S.add_mem hx hy
  zero_mem' := S.zero_mem
  smul_mem' a _ hx := S.smul_mem (MulOpposite.op a) hx

@[simp, grind =]
theorem mem_submodule_iff (S : Submodule Aᵐᵒᵖ M) (x : RightMod A M) :
    x ∈ submodule S ↔ x.val ∈ S := Iff.rfl

/-- Canonical $A$-linear equivalence `RightMod A S ≃ₗ[A] RightMod.submodule S`. -/
def submoduleEquiv (S : Submodule Aᵐᵒᵖ M) : RightMod A S ≃ₗ[A] submodule S where
  toFun x := ⟨⟨x.val.1⟩, x.val.2⟩
  invFun y := ⟨⟨y.1.val, y.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma submoduleEquiv_apply_aux (S : Submodule Aᵐᵒᵖ M) (x : RightMod A S) :
    (submoduleEquiv S x : RightMod A M) = ⟨(x.val : M)⟩ := rfl

@[simp, grind =]
theorem submoduleEquiv_apply (S : Submodule Aᵐᵒᵖ M) (x : RightMod A S) :
    (submoduleEquiv S x : RightMod A M) = ⟨(x.val : M)⟩ := submoduleEquiv_apply_aux S x

end Module

end RightMod

section RightTensorModule

variable {A M : Type*} [CommRing A] [AddCommMonoid M] [Module Aᵐᵒᵖ M]

/-- Canonical `FractionRing A`-module structure on `RightMod A M ⊗[A] FractionRing A` acting on
the right tensor factor. -/
scoped instance instModuleFractionRingRightModTensor :
    Module (FractionRing A) (RightMod A M ⊗[A] FractionRing A) where
  smul q := LinearMap.lTensor (RightMod A M) (Algebra.lmul A (FractionRing A) q)
  one_smul x := by
    change LinearMap.lTensor _ (Algebra.lmul A (FractionRing A) 1) x = x
    rw [map_one]; exact LinearMap.lTensor_id_apply _ _ x
  mul_smul q₁ q₂ x := by
    change LinearMap.lTensor _ (Algebra.lmul A (FractionRing A) (q₁ * q₂)) x =
      LinearMap.lTensor _ (Algebra.lmul A (FractionRing A) q₁)
        (LinearMap.lTensor _ (Algebra.lmul A (FractionRing A) q₂) x)
    rw [map_mul, LinearMap.lTensor_mul]; rfl
  smul_zero _ := map_zero _
  smul_add _ x y := map_add _ x y
  add_smul q₁ q₂ x := by
    change LinearMap.lTensor _ (Algebra.lmul A (FractionRing A) (q₁ + q₂)) x = _
    rw [map_add, LinearMap.lTensor_add]; rfl
  zero_smul x := by
    change LinearMap.lTensor _ (Algebra.lmul A (FractionRing A) 0) x = 0
    rw [map_zero, LinearMap.lTensor_zero]; rfl

@[simp]
theorem rightModTensor_smul_tmul (q : FractionRing A) (m : RightMod A M) (q' : FractionRing A) :
    q • (m ⊗ₜ[A] q') = m ⊗ₜ[A] (q * q') := rfl

/-- Canonical `FractionRing A`-linear swap equivalence
`(RightMod A M ⊗[A] FractionRing A) ≃ₗ[FractionRing A] (FractionRing A ⊗[A] RightMod A M)`. -/
def rightModTensorCommEquiv :
    (RightMod A M ⊗[A] FractionRing A) ≃ₗ[FractionRing A] (FractionRing A ⊗[A] RightMod A M) :=
  { (TensorProduct.comm A (RightMod A M) (FractionRing A)).toAddEquiv with
    map_smul' := fun q x ↦ TensorProduct.inductionOn x
      (fun m q' ↦ by
        change TensorProduct.comm A _ _ (q • (m ⊗ₜ[A] q')) =
          q • TensorProduct.comm A _ _ (m ⊗ₜ[A] q')
        rw [rightModTensor_smul_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
          ← smul_eq_mul, ← TensorProduct.smul_tmul'])
      (fun x y hx hy ↦ by
        change TensorProduct.comm A _ _ (q • (x + y)) = q • TensorProduct.comm A _ _ (x + y)
        rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hx hy) }

private lemma rightModTensorCommEquiv_tmul_aux (m : RightMod A M) (q : FractionRing A) :
    rightModTensorCommEquiv (m ⊗ₜ[A] q) = q ⊗ₜ[A] m := rfl

@[simp]
theorem rightModTensorCommEquiv_tmul (m : RightMod A M) (q : FractionRing A) :
    rightModTensorCommEquiv (m ⊗ₜ[A] q) = q ⊗ₜ[A] m := rightModTensorCommEquiv_tmul_aux m q

end RightTensorModule

section GeneralTensorAndEssential

private lemma moduleFinite_rightMod {A M : Type*} [CommRing A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [Module.Finite Aᵐᵒᵖ M] : Module.Finite A (RightMod A M) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Aᵐᵒᵖ) (M := M)
  let s' : Finset (RightMod A M) := s.image RightMod.mk
  refine ⟨⟨s', eq_top_iff.mpr fun x _ ↦ Submodule.span_induction
    (p := fun m _ ↦ (⟨m⟩ : RightMod A M) ∈ Submodule.span A (s' : Set (RightMod A M)))
    (fun m hm ↦ Submodule.subset_span (Finset.mem_image_of_mem RightMod.mk hm))
    (zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
    (fun c _ _ hm ↦ by
      obtain ⟨a, rfl⟩ := MulOpposite.op_surjective c; exact Submodule.smul_mem _ a hm)
    (hs ▸ Submodule.mem_top : x.val ∈ Submodule.span Aᵐᵒᵖ (s : Set M))⟩⟩

private lemma isEssential_rightMod_submodule_iff {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] (S : Submodule Aᵐᵒᵖ M) :
    TauCeti.IsEssential (RightMod.submodule S) ↔ TauCeti.IsEssential S := by
  rw [TauCeti.isEssential_iff_forall_exists_smul, TauCeti.isEssential_iff_forall_exists_smul]
  refine ⟨fun h m hm ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨a, haS, ha0⟩ := h ⟨m⟩ fun h0 ↦ hm (congrArg RightMod.val h0)
    exact ⟨MulOpposite.op a, haS, fun h0 ↦ ha0 (RightMod.ext h0)⟩
  · obtain ⟨c, hcS, hc0⟩ := h x.val fun h0 ↦ hx (RightMod.ext h0)
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective c
    exact ⟨a, hcS, fun h0 ↦ hc0 (congrArg RightMod.val h0)⟩

private lemma tmul_one_eq_zero_iff_exists_smul_eq_zero {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] (m : M) :
    (1 : FractionRing A) ⊗ₜ[A] m = 0 ↔ ∃ a : A, a ≠ 0 ∧ a • m = 0 := by
  have _ : IsLocalizedModule A⁰ (TensorProduct.mk A (FractionRing A) M 1) :=
    IsLocalization.tensorProduct_isLocalizedModule A⁰ (FractionRing A)
  rw [show ((1 : FractionRing A) ⊗ₜ[A] m) = TensorProduct.mk A (FractionRing A) M 1 m from rfl,
    ← map_zero (TensorProduct.mk A (FractionRing A) M 1), IsLocalizedModule.eq_iff_exists A⁰]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.1, mem_nonZeroDivisors_iff_ne_zero.mp s.2, by
      simpa [Submonoid.smul_def] using hs⟩,
    fun ⟨a, ha0, ham⟩ ↦ ⟨⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha0⟩, by
      simpa [Submonoid.smul_def] using ham⟩⟩

private lemma surjective_lTensor_subtype_iff_exists_smul_mem {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] (N : Submodule A M) :
    Function.Surjective (LinearMap.lTensor (FractionRing A) N.subtype) ↔
      ∀ m : M, ∃ a : A, a ≠ 0 ∧ a • m ∈ N := by
  let Q := FractionRing A
  refine ⟨fun hsurj m ↦ ?_, fun hclear x ↦ ?_⟩
  · have hq : (1 : Q) ⊗ₜ[A] (Submodule.Quotient.mk m : M ⧸ N) = 0 := by
      obtain ⟨x, hx⟩ := hsurj ((1 : Q) ⊗ₜ[A] m)
      have h0 : LinearMap.lTensor Q N.mkQ ((1 : Q) ⊗ₜ[A] m) = 0 := by
        rw [← hx]; exact LinearMap.mem_ker.mp (lTensor_mkQ Q N ▸ LinearMap.mem_range_self _ x)
      simpa using h0
    obtain ⟨a, ha0, ham⟩ := (tmul_one_eq_zero_iff_exists_smul_eq_zero _).mp hq
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ham
    exact ⟨a, ha0, ham⟩
  · refine TensorProduct.inductionOn x (fun q m ↦ ?_)
      (fun _ _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by rw [map_add, hu, hv]⟩)
    obtain ⟨a, ha0, ham⟩ := hclear m
    have haQ : algebraMap A Q a ≠ 0 :=
      (map_ne_zero_iff (algebraMap A Q) (IsFractionRing.injective A Q)).mpr ha0
    refine ⟨(q * (algebraMap A Q a)⁻¹) ⊗ₜ[A] ⟨a • m, ham⟩, ?_⟩
    rw [LinearMap.lTensor_tmul, Submodule.coe_subtype, ← TensorProduct.smul_tmul, Algebra.smul_def,
      mul_comm (algebraMap A Q a), mul_assoc, inv_mul_cancel₀ haQ, mul_one]

private lemma surjective_lTensor_subtype_iff_isEssential {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] (htf : ∀ (a : A) (m : M), a ≠ 0 → a • m = 0 → m = 0)
    (N : Submodule A M) :
    Function.Surjective (LinearMap.lTensor (FractionRing A) N.subtype) ↔ TauCeti.IsEssential N := by
  rw [surjective_lTensor_subtype_iff_exists_smul_mem, TauCeti.isEssential_iff_forall_exists_smul]
  refine ⟨fun h m hm ↦ let ⟨a, ha0, ham⟩ := h m; ⟨a, ham, fun h0 ↦ hm (htf a m ha0 h0)⟩,
    fun h m ↦ ?_⟩
  by_cases hm : m = 0
  · exact ⟨1, one_ne_zero, by simp [hm]⟩
  · obtain ⟨a, ham, ham0⟩ := h m hm; exact ⟨a, fun ha0 ↦ ham0 (by simp [ha0]), ham⟩

private lemma finrank_lTensor_eq_iff_surjective {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (N : Submodule A M) :
    Module.finrank (FractionRing A) (FractionRing A ⊗[A] N) =
        Module.finrank (FractionRing A) (FractionRing A ⊗[A] M) ↔
      Function.Surjective (LinearMap.lTensor (FractionRing A) N.subtype) := by
  let Q := FractionRing A
  have _ : Module.Flat A Q := IsLocalization.flat Q A⁰
  have _ : Module.Finite Q (Q ⊗[A] M) := inferInstance
  let f : Q ⊗[A] N →ₗ[Q] Q ⊗[A] M := LinearMap.baseChange Q N.subtype
  have hf_eq : (f : Q ⊗[A] N → Q ⊗[A] M) = LinearMap.lTensor Q N.subtype :=
    LinearMap.baseChange_eq_lTensor N.subtype
  have hf_inj : Function.Injective f := by
    rw [hf_eq]
    exact Module.Flat.lTensor_preserves_injective_linearMap N.subtype Subtype.val_injective
  rw [(LinearEquiv.ofInjective f hf_inj).finrank_eq, ← hf_eq, ← LinearMap.range_eq_top]
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq h, fun h ↦ by rw [h, finrank_top]⟩

private lemma finrank_lTensor_eq_iff_isEssential {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (htf : ∀ (a : A) (m : M), a ≠ 0 → a • m = 0 → m = 0) (N : Submodule A M) :
    Module.finrank (FractionRing A) (FractionRing A ⊗[A] N) =
        Module.finrank (FractionRing A) (FractionRing A ⊗[A] M) ↔
      TauCeti.IsEssential N :=
  (finrank_lTensor_eq_iff_surjective N).trans (surjective_lTensor_subtype_iff_isEssential htf N)

private lemma surjective_rTensor_rightMod_iff {A M : Type*} [CommRing A]
    [AddCommMonoid M] [Module Aᵐᵒᵖ M] (S : Submodule Aᵐᵒᵖ M) :
    Function.Surjective (LinearMap.rTensor (FractionRing A) (RightMod.map S.subtype)) ↔
      Function.Surjective (LinearMap.lTensor (FractionRing A) (RightMod.submodule S).subtype) := by
  let Q := FractionRing A
  let eL := TensorProduct.comm A (RightMod A M) Q
  let eR := (TensorProduct.comm A (RightMod A S) Q).trans
    (TensorProduct.congr (LinearEquiv.refl A Q) (RightMod.submoduleEquiv S))
  have hcomp : ∀ x, eL (LinearMap.rTensor Q (RightMod.map S.subtype) x) =
      LinearMap.lTensor Q (RightMod.submodule S).subtype (eR x) := fun x ↦
    TensorProduct.inductionOn x (fun m q ↦ by simp [eL, eR])
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (eL.symm y); exact ⟨eR x, by rw [← hcomp, hx, eL.apply_symm_apply]⟩
  · obtain ⟨z, hz⟩ := h (eL y)
    exact ⟨eR.symm z, eL.injective (by rw [hcomp, eR.apply_symm_apply, hz])⟩

private lemma finrank_rTensor_rightMod_eq_iff_isEssential {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M]
    (htf : ∀ (a : A) (m : M), a ≠ 0 → MulOpposite.op a • m = 0 → m = 0) (S : Submodule Aᵐᵒᵖ M) :
    Module.finrank (FractionRing A) (RightMod A S ⊗[A] FractionRing A) =
        Module.finrank (FractionRing A) (RightMod A M ⊗[A] FractionRing A) ↔
      TauCeti.IsEssential S := by
  let Q := FractionRing A
  have _ : Module.Finite A (RightMod A M) := moduleFinite_rightMod
  have h1 : Module.finrank Q (RightMod A S ⊗[A] Q) =
      Module.finrank Q (Q ⊗[A] RightMod.submodule S) := by
    rw [(rightModTensorCommEquiv (A := A) (M := S)).finrank_eq]
    exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Q Q)
      (RightMod.submoduleEquiv S)).finrank_eq
  have h2 : Module.finrank Q (RightMod A M ⊗[A] Q) =
      Module.finrank Q (Q ⊗[A] RightMod A M) :=
    (rightModTensorCommEquiv (A := A) (M := M)).finrank_eq
  rw [h1, h2, finrank_lTensor_eq_iff_isEssential (N := RightMod.submodule S)
      (fun a x ha h0 ↦ RightMod.ext (htf a x.val ha (congrArg RightMod.val h0))),
    isEssential_rightMod_submodule_iff]

private lemma moduleFinite_derivation_of_essFiniteType {K A : Type*} [CommRing K]
    [IsNoetherianRing K] [CommRing A] [Algebra K A] [Algebra.EssFiniteType K A] :
    Module.Finite A (Derivation K A A) := by
  have _ := isNoetherian_diffOpFiltration (K := K) (A := A) 1
  let ι : Derivation K A A →ₗ[A] diffOpFiltration K A 1 :=
    { toFun := fun δ ↦ ⟨δ.toLinearMap, δ.mem_differentialOperators_one⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have _ : IsNoetherian A (Derivation K A A) :=
    isNoetherian_of_injective ι fun δ₁ δ₂ h ↦
      Derivation.ext fun a ↦ LinearMap.congr_fun (congrArg Subtype.val h) a
  exact Module.IsNoetherian.finite A _

end GeneralTensorAndEssential

end SubalgDerAndRightMod

/-! ### 2. Counterexample to unfiltered (3)–(4) in Lemma 3.2 (`\label{a27Dec19}`) -/

section UnfilteredCounterexample

private lemma innerDer_lmul_mul {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (a : A) (P Q : Module.End K A) :
    innerDer (K := K) (Algebra.lmul K A a) (P * Q) =
      innerDer (K := K) (Algebra.lmul K A a) P * Q +
        P * innerDer (K := K) (Algebra.lmul K A a) Q := by
  apply LinearMap.ext; intro x
  simp only [innerDer_apply, LinearMap.add_apply, mul_apply_eq_comp]
  change a * P (Q x) - P (Q (a * x)) =
    (a * P (Q x) - P (a * Q x)) + P (a * Q x - Q (a * x))
  rw [map_sub]; abel

private lemma innerDer_lmul_pderiv_self {K σ : Type*} [CommRing K] (l : σ) :
    innerDer (K := K) (Algebra.lmul K (MvPolynomial σ K) (MvPolynomial.X l))
      (MvPolynomial.pderiv l).toLinearMap = -1 := by
  classical
  apply LinearMap.ext; intro f
  simp only [innerDer_apply]
  change MvPolynomial.X l * MvPolynomial.pderiv l f -
    MvPolynomial.pderiv l (MvPolynomial.X l * f) = -f
  rw [Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]
  ring

private lemma innerDer_lmul_pderiv_pow {K σ : Type*} [CommRing K] (l : σ) :
    ∀ n : ℕ, innerDer (K := K) (Algebra.lmul K (MvPolynomial σ K) (MvPolynomial.X l))
        ((MvPolynomial.pderiv l).toLinearMap ^ n) =
      -((n : ℕ) • ((MvPolynomial.pderiv l).toLinearMap ^ (n - 1)))
  | 0 => by apply LinearMap.ext; intro f; simp [innerDer_apply]
  | n + 1 => by
    rw [pow_succ', innerDer_lmul_mul, innerDer_lmul_pderiv_self, innerDer_lmul_pderiv_pow l n]
    cases n with
    | zero => simp
    | succ m =>
      apply LinearMap.ext; intro f
      simp only [Nat.add_sub_cancel, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply,
        one_apply_eq_self, LinearMap.smul_apply, map_neg, map_nsmul, pow_succ']
      rw [nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring

private lemma innerDer_pow_lmul_pderiv_pow {K σ : Type*} [CommRing K] (l : σ) :
    ∀ k : ℕ, (innerDer (K := K) (Algebra.lmul K (MvPolynomial σ K) (MvPolynomial.X l)) ^ k)
        ((MvPolynomial.pderiv l).toLinearMap ^ k) =
      (-1 : ℤ) ^ k • (k.factorial • (1 : Module.End K (MvPolynomial σ K)))
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, mul_apply_eq_comp, innerDer_lmul_pderiv_pow, Nat.add_sub_cancel,
      map_neg, map_nsmul, innerDer_pow_lmul_pderiv_pow l k, Nat.factorial_succ,
      pow_succ (-1 : ℤ)]
    apply LinearMap.ext; intro f
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, one_apply_eq_self]
    simp only [zsmul_eq_mul, nsmul_eq_mul]; push_cast; ring

private lemma innerDer_lmul_mul_lmul {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (a b : A) (P : Module.End K A) :
    innerDer (K := K) (Algebra.lmul K A a) (P * Algebra.lmul K A b) =
      innerDer (K := K) (Algebra.lmul K A a) P * Algebra.lmul K A b := by
  apply LinearMap.ext; intro x
  simp only [innerDer_apply, mul_apply_eq_comp]
  change a * P (b * x) - P (b * (a * x)) = a * P (b * x) - P (a * (b * x))
  rw [mul_left_comm b a x]

private lemma innerDer_pow_lmul_mul_lmul {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (a b : A) (k : ℕ) (P : Module.End K A) :
    (innerDer (K := K) (Algebra.lmul K A a) ^ k) (P * Algebra.lmul K A b) =
      (innerDer (K := K) (Algebra.lmul K A a) ^ k) P * Algebra.lmul K A b := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, innerDer_lmul_mul_lmul, mul_apply_eq_comp]

private lemma innerDer_pow_lmul_lmul_mul {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (a b : A) (k : ℕ) (P : Module.End K A) :
    (innerDer (K := K) (Algebra.lmul K A a) ^ k) (Algebra.lmul K A b * P) =
      Algebra.lmul K A b * (innerDer (K := K) (Algebra.lmul K A a) ^ k) P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp]
    exact LinearMap.congr_fun (commute_lmul_comp_innerDer_lmul (K := K) b a).eq.symm _

private lemma pderiv_pow_mem_diffOpFiltration {K σ : Type*} [CommRing K] (l : σ) :
    ∀ n : ℕ, (MvPolynomial.pderiv l).toLinearMap ^ n ∈ diffOpFiltration K (MvPolynomial σ K) n
  | 0 => SetLike.one_mem_graded (diffOpFiltration K (MvPolynomial σ K))
  | n + 1 => by
    rw [pow_succ]
    exact SetLike.mul_mem_graded (pderiv_pow_mem_diffOpFiltration l n)
      (MvPolynomial.pderiv (R := K) l).mem_differentialOperators_one

private lemma rank_tensor_le_aleph0_of_iUnion_fg {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommMonoid M] [Module A M] (F : ℕ → Submodule A M) (hfg : ∀ i, Module.Finite A (F i))
    (hcov : ∀ m : M, ∃ i, m ∈ F i) :
    Module.rank (FractionRing A) (FractionRing A ⊗[A] M) ≤ Cardinal.aleph0 := by
  classical
  let Q := FractionRing A
  have hfin : ∀ i : ℕ, ∃ s : Finset (F i), Submodule.span A (s : Set (F i)) = ⊤ :=
    fun i ↦ (hfg i).fg_top
  choose s hs using hfin
  let S : Set (Q ⊗[A] M) :=
    ⋃ i : ℕ, (fun x : F i ↦ (1 : Q) ⊗ₜ[A] (x : M)) '' (s i : Set (F i))
  have hS_cnt : S.Countable :=
    Set.countable_iUnion fun i ↦ (Finset.countable_toSet (s i)).image _
  have hS_span : Submodule.span Q S = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    refine TensorProduct.inductionOn x (fun q m ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
    rw [← mul_one q, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ q ?_
    obtain ⟨i, hi⟩ := hcov m
    have hmem : (⟨m, hi⟩ : F i) ∈ Submodule.span A (s i : Set (F i)) := hs i ▸ Submodule.mem_top
    refine Submodule.span_induction
      (p := fun (u : F i) _ ↦ (1 : Q) ⊗ₜ[A] (u : M) ∈ Submodule.span Q S)
      (fun g hg ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨g, hg, rfl⟩⟩))
      (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [Submodule.coe_add, TensorProduct.tmul_add]; exact add_mem hx hy)
      (fun a g _ hg ↦ by
        rw [SetLike.val_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
          ← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ (algebraMap A Q a) hg) hmem
  calc Module.rank Q (Q ⊗[A] M)
      = Module.rank Q (⊤ : Submodule Q (Q ⊗[A] M)) := (rank_top Q _).symm
    _ = Module.rank Q (Submodule.span Q S) := by rw [hS_span]
    _ ≤ #S := rank_span_le S
    _ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hS_cnt.to_subtype

private lemma rank_tensor_diffOpSubalgebra_le_aleph0 {K A : Type*} [CommRing K]
    [IsNoetherianRing K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A] :
    Module.rank (FractionRing A) (FractionRing A ⊗[A] diffOpSubalgebra K A) ≤ Cardinal.aleph0 ∧
      Module.rank (FractionRing A) (RightMod A (diffOpSubalgebra K A) ⊗[A] FractionRing A) ≤
        Cardinal.aleph0 := by
  refine ⟨?_, ?_⟩
  · let F (i : ℕ) : Submodule A (diffOpSubalgebra K A) :=
      { carrier := {P | (P : Module.End K A) ∈ diffOpFiltration K A i}
        add_mem' := add_mem, zero_mem' := zero_mem _
        smul_mem' := fun a _ hP ↦ TauCeti.smul_mem_differentialOperators a hP }
    refine rank_tensor_le_aleph0_of_iUnion_fg F (fun i ↦ ?_)
      (fun P ↦ (mem_diffOpSubalgebra_iff K A).mp P.2)
    have _ := moduleFinite_diffOpFiltration (K := K) (A := A) i
    let e : diffOpFiltration K A i ≃ₗ[A] F i :=
      { toFun := fun P ↦ ⟨⟨P.1, (mem_diffOpSubalgebra_iff K A).mpr ⟨i, P.2⟩⟩, P.2⟩
        invFun := fun P ↦ ⟨P.1.1, P.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.equiv e
  · rw [(rightModTensorCommEquiv (A := A) (M := diffOpSubalgebra K A)).rank_eq]
    refine rank_tensor_le_aleph0_of_iUnion_fg
      (fun i ↦ RightMod.submodule (diffOpFiltrationRight K A i))
      (fun i ↦ ?_) fun P ↦ by
        simp only [RightMod.mem_submodule_iff, mem_diffOpFiltrationRight_iff]
        exact (mem_diffOpSubalgebra_iff K A).mp P.val.2
    have _ := moduleFinite_diffOpFiltrationRight (K := K) (A := A) i
    have _ : Module.Finite A (RightMod A (diffOpFiltrationRight K A i)) := moduleFinite_rightMod
    exact Module.Finite.equiv (RightMod.submoduleEquiv (diffOpFiltrationRight K A i))

private lemma clear_denominators_finset {A : Type*} [CommRing A] [IsDomain A] {ι : Type*}
    (s : Finset ι) (c : ι → FractionRing A) :
    ∃ (d : A) (a : ι → A), d ≠ 0 ∧ ∀ i ∈ s, algebraMap A (FractionRing A) d * c i =
      algebraMap A (FractionRing A) (a i) := by
  classical
  have hsurj : ∀ i : ι, ∃ p : A × A⁰, c i * algebraMap A (FractionRing A) p.2.1 =
      algebraMap A (FractionRing A) p.1 := fun i ↦ IsLocalization.surj A⁰ (c i)
  choose p hp using hsurj
  let d : A := ∏ i ∈ s, (p i).2.1
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    mem_nonZeroDivisors_iff_ne_zero.mp (p i).2.2
  refine ⟨d, fun i ↦ (∏ j ∈ s.erase i, (p j).2.1) * (p i).1, hd0, fun i hi ↦ ?_⟩
  have hsplit : d = (∏ j ∈ s.erase i, (p j).2.1) * (p i).2.1 :=
    (Finset.prod_erase_mul s (fun j ↦ (p j).2.1) hi).symm
  rw [hsplit, map_mul, mul_assoc, mul_comm (algebraMap A (FractionRing A) (p i).2.1), hp i,
    ← map_mul]

private lemma coeff_eq_zero_of_innerDer_sum_eq_zero {σ : Type*} (l : σ) (s : Finset ℕ)
    (a : ℕ → MvPolynomial σ ℚ) (P : ℕ → Module.End ℚ (MvPolynomial σ ℚ))
    (hsum : ∑ n ∈ s, P n = 0)
    (heval : ∀ k n, n ∈ s → (∀ m ∈ s, k < m → a m = 0) →
      ((innerDer (K := ℚ) (Algebra.lmul ℚ (MvPolynomial σ ℚ) (MvPolynomial.X l)) ^ k) (P n)) 1 =
        if n = k then (-1 : ℤ) ^ k • (k.factorial • a k) else 0) :
    ∀ n ∈ s, a n = 0 := by
  classical
  by_contra hne; push Not at hne
  let s' := s.filter fun n ↦ a n ≠ 0
  have hs'_ne : s'.Nonempty := by
    obtain ⟨n, hn, han⟩ := hne; exact ⟨n, Finset.mem_filter.mpr ⟨hn, han⟩⟩
  let k := s'.max' hs'_ne
  have hk_mem : k ∈ s' := Finset.max'_mem s' hs'_ne
  have hk_s : k ∈ s := (Finset.mem_filter.mp hk_mem).1
  have hak_ne : a k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hgt : ∀ m ∈ s, k < m → a m = 0 := fun m hm hlt ↦ by
    by_contra ham; have hle := Finset.le_max' s' m (Finset.mem_filter.mpr ⟨hm, ham⟩); omega
  have h0 := congrArg (fun Q : Module.End ℚ (MvPolynomial σ ℚ) ↦
    ((innerDer (K := ℚ) (Algebra.lmul ℚ (MvPolynomial σ ℚ) (MvPolynomial.X l)) ^ k) Q) 1) hsum
  rw [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply,
    Finset.sum_congr rfl fun n hn ↦ heval k n hn hgt,
    Finset.sum_ite_eq' s k, ite_eq_left_iff.mpr (fun h ↦ (h hk_s).elim)] at h0
  have hfac : ((-1 : ℤ) ^ k * (k.factorial : ℤ) : ℤ) • a k = 0 := by simpa [mul_smul] using h0
  have hcoeff_ne : ((-1 : ℤ) ^ k * (k.factorial : ℤ) : ℤ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by norm_num)) (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hcoeff_A : (((-1 : ℤ) ^ k * (k.factorial : ℤ) : ℤ) : MvPolynomial σ ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr hcoeff_ne
  rw [zsmul_eq_mul] at hfac
  exact hak_ne ((mul_eq_zero.mp hfac).resolve_left hcoeff_A)

private lemma rank_counterexample_left {R : Subalgebra ℚ (Module.End ℚ (MvPolynomial (Fin 2) ℚ))}
    (hAR : (Algebra.lmul ℚ (MvPolynomial (Fin 2) ℚ)).range ≤ R)
    (hRD : R ≤ diffOpSubalgebra ℚ (MvPolynomial (Fin 2) ℚ))
    (hdx : (MvPolynomial.pderiv (0 : Fin 2)).toLinearMap ∈ R) :
    Cardinal.aleph0 ≤ Module.rank (FractionRing (MvPolynomial (Fin 2) ℚ))
      (FractionRing (MvPolynomial (Fin 2) ℚ) ⊗[MvPolynomial (Fin 2) ℚ]
        subalgLeftSubmodule hAR hRD) := by
  classical
  let A := MvPolynomial (Fin 2) ℚ; let Q := FractionRing A
  let dx : Module.End ℚ A := (MvPolynomial.pderiv (0 : Fin 2)).toLinearMap
  let vL (n : ℕ) : subalgLeftSubmodule hAR hRD :=
    ⟨⟨dx ^ n, (mem_diffOpSubalgebra_iff ℚ A).mpr ⟨n, pderiv_pow_mem_diffOpFiltration 0 n⟩⟩,
      (mem_subalgLeftSubmodule_iff hAR hRD).mpr (R.pow_mem hdx n)⟩
  have hli_L : LinearIndependent Q (fun n : ℕ ↦ (1 : Q) ⊗ₜ[A] vL n) :=
    linearIndependent_iff'.mpr fun s c hsum ↦ by
      obtain ⟨d, a, hd0, hda⟩ := clear_denominators_finset s c
      have htmul0 : (1 : Q) ⊗ₜ[A] (∑ n ∈ s, a n • vL n) = 0 := by
        have h1 := congrArg (algebraMap A Q d • ·) hsum
        rw [smul_zero, Finset.smul_sum] at h1
        rw [TensorProduct.tmul_sum]
        refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans h1
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
          ← TensorProduct.smul_tmul', ← hda n hn, ← smul_smul]
      obtain ⟨t, ht0, ht⟩ := (tmul_one_eq_zero_iff_exists_smul_eq_zero _).mp htmul0
      have hsum_val : ∀ u : Finset ℕ, ((∑ n ∈ u, a n • vL n).1 : Module.End ℚ A) =
          ∑ n ∈ u, Algebra.lmul ℚ A (a n) * dx ^ n := fun u ↦ by
        induction u using Finset.induction with
        | empty => simp
        | insert n u hn ih =>
          rw [Finset.sum_insert hn, Finset.sum_insert hn, Submodule.coe_add, Subalgebra.coe_add,
            SetLike.val_smul, coe_smul_left_diffOpSubalgebra, ih]
      have hsum0 : (∑ n ∈ s, Algebra.lmul ℚ A (a n) * dx ^ n) = 0 := by
        have hcoe := congrArg (fun z : subalgLeftSubmodule hAR hRD ↦ (z.1 : Module.End ℚ A)) ht
        rw [SetLike.val_smul, coe_smul_left_diffOpSubalgebra, hsum_val s, Submodule.coe_zero,
          Subalgebra.coe_zero] at hcoe
        exact (lmul_mul_eq_zero_iff ht0).mp hcoe
      have ha0 := coeff_eq_zero_of_innerDer_sum_eq_zero 0 s a
        (fun n ↦ Algebra.lmul ℚ A (a n) * dx ^ n) hsum0 fun k n hn hgt ↦ by
        rw [innerDer_pow_lmul_lmul_mul]; split_ifs with hnk
        · subst hnk; dsimp only [dx]
          rw [innerDer_pow_lmul_pderiv_pow, mul_apply_eq_comp, LinearMap.smul_apply,
            LinearMap.smul_apply, one_apply_eq_self]
          change a n * ((-1 : ℤ) ^ n • (n.factorial • (1 : A))) = _
          rw [mul_smul_comm, mul_smul_comm, mul_one]
        · by_cases hlt : n < k
          · rw [innerDer_lmul_pow_eq_zero_of_lt _ (pderiv_pow_mem_diffOpFiltration 0 n) hlt,
              mul_zero, LinearMap.zero_apply]
          · rw [hgt n hn (by omega), map_zero, zero_mul, LinearMap.zero_apply]
      intro n hn
      have hdQ : algebraMap A Q d ≠ 0 :=
        (map_ne_zero_iff (algebraMap A Q) (IsFractionRing.injective A Q)).mpr hd0
      exact (mul_eq_zero.mp (by rw [hda n hn, ha0 n hn, map_zero])).resolve_left hdQ
  simpa using hli_L.cardinal_lift_le_rank

private lemma rank_counterexample_right {R : Subalgebra ℚ (Module.End ℚ (MvPolynomial (Fin 2) ℚ))}
    (hAR : (Algebra.lmul ℚ (MvPolynomial (Fin 2) ℚ)).range ≤ R)
    (hRD : R ≤ diffOpSubalgebra ℚ (MvPolynomial (Fin 2) ℚ))
    (hdx : (MvPolynomial.pderiv (0 : Fin 2)).toLinearMap ∈ R) :
    Cardinal.aleph0 ≤ Module.rank (FractionRing (MvPolynomial (Fin 2) ℚ))
      (RightMod (MvPolynomial (Fin 2) ℚ) (subalgRightSubmodule hAR hRD) ⊗[MvPolynomial (Fin 2) ℚ]
        FractionRing (MvPolynomial (Fin 2) ℚ)) := by
  classical
  let A := MvPolynomial (Fin 2) ℚ; let Q := FractionRing A
  let dx : Module.End ℚ A := (MvPolynomial.pderiv (0 : Fin 2)).toLinearMap
  let vR (n : ℕ) : subalgRightSubmodule hAR hRD :=
    ⟨⟨dx ^ n, (mem_diffOpSubalgebra_iff ℚ A).mpr ⟨n, pderiv_pow_mem_diffOpFiltration 0 n⟩⟩,
      (mem_subalgRightSubmodule_iff hAR hRD).mpr (R.pow_mem hdx n)⟩
  have hli_R : LinearIndependent Q
      (fun n : ℕ ↦ (1 : Q) ⊗ₜ[A] (⟨vR n⟩ : RightMod A (subalgRightSubmodule hAR hRD))) :=
    linearIndependent_iff'ₛ.mpr fun s f g heq ↦ by
      obtain ⟨d₁, a₁, hd₁, hda₁⟩ := clear_denominators_finset s f
      obtain ⟨d₂, a₂, hd₂, hda₂⟩ := clear_denominators_finset s g
      let d := d₁ * d₂; let b₁ (n : ℕ) := d₂ * a₁ n; let b₂ (n : ℕ) := d₁ * a₂ n
      have hscale : ∀ (c : ℕ → Q) (a₀ : ℕ → A),
          (∀ n ∈ s, algebraMap A Q d * c n = algebraMap A Q (a₀ n)) →
          algebraMap A Q d • (∑ n ∈ s, c n • ((1 : Q) ⊗ₜ[A] (⟨vR n⟩ : RightMod A _))) =
            (1 : Q) ⊗ₜ[A] (∑ n ∈ s, a₀ n • (⟨vR n⟩ : RightMod A _)) := fun c a₀ h ↦ by
        rw [Finset.smul_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [smul_smul, h n hn, TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def,
          TensorProduct.smul_tmul]
      have hmk : TensorProduct.mk A Q (RightMod A (subalgRightSubmodule hAR hRD)) 1
            (∑ n ∈ s, b₁ n • ⟨vR n⟩) =
          TensorProduct.mk A Q (RightMod A (subalgRightSubmodule hAR hRD)) 1
            (∑ n ∈ s, b₂ n • ⟨vR n⟩) := by
        change (1 : Q) ⊗ₜ[A] _ = (1 : Q) ⊗ₜ[A] _
        rw [← hscale f b₁ fun n hn ↦ by
              rw [map_mul, mul_assoc, mul_left_comm (algebraMap A Q d₁), hda₁ n hn, ← map_mul],
          ← hscale g b₂ fun n hn ↦ by rw [map_mul, mul_assoc, hda₂ n hn, ← map_mul], heq]
      have _ : IsLocalizedModule A⁰
          (TensorProduct.mk A Q (RightMod A (subalgRightSubmodule hAR hRD)) 1) :=
        IsLocalization.tensorProduct_isLocalizedModule A⁰ Q
      rw [IsLocalizedModule.eq_iff_exists A⁰] at hmk
      obtain ⟨⟨t, ht_mem⟩, hteq⟩ := hmk
      have ht0 : t ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ht_mem
      have hsum_val : ∀ (c : ℕ → A) (u : Finset ℕ),
          ((∑ n ∈ u, c n • (⟨vR n⟩ : RightMod A _)).val.1 : Module.End ℚ A) =
            ∑ n ∈ u, dx ^ n * Algebra.lmul ℚ A (c n) := fun c u ↦ by
        induction u using Finset.induction with
        | empty => simp
        | insert n u hn ih =>
          rw [Finset.sum_insert hn, Finset.sum_insert hn, RightMod.val_add, RightMod.val_smul,
            Submodule.coe_add, Subalgebra.coe_add, SetLike.val_smul, coe_op_smul_diffOpSubalgebra,
            ih]
      have hsum0 : (∑ n ∈ s, dx ^ n * Algebra.lmul ℚ A (b₁ n - b₂ n)) = 0 := by
        have hmem_filt : (∑ n ∈ s, dx ^ n * Algebra.lmul ℚ A (b₁ n - b₂ n)) ∈
            diffOpFiltration ℚ A (s.sup id) :=
          Submodule.sum_mem _ fun n hn ↦ DifferentialOperator.comp_lsmul_mem
            (TauCeti.differentialOperators_mono (Finset.le_sup (f := id) hn)
              (pderiv_pow_mem_diffOpFiltration 0 n)) (b₁ n - b₂ n)
        have hcoe := congrArg (fun z : RightMod A (subalgRightSubmodule hAR hRD) ↦
          (z.val.1 : Module.End ℚ A)) hteq
        simp only [Submonoid.smul_def, RightMod.val_smul, SetLike.val_smul,
          coe_op_smul_diffOpSubalgebra, hsum_val _ s] at hcoe
        have ht' : (∑ n ∈ s, dx ^ n * Algebra.lmul ℚ A (b₁ n - b₂ n)) * Algebra.lmul ℚ A t = 0 := by
          have hsub := sub_eq_zero.mpr hcoe
          rw [← sub_mul, ← Finset.sum_sub_distrib] at hsub
          simpa [← mul_sub, ← map_sub] using hsub
        exact (mul_lmul_eq_zero_iff_of_mem_diffOpFiltration ht0 hmem_filt).mp ht'
      have hb0 := coeff_eq_zero_of_innerDer_sum_eq_zero 0 s (fun n ↦ b₁ n - b₂ n)
        (fun n ↦ dx ^ n * Algebra.lmul ℚ A (b₁ n - b₂ n)) hsum0 fun k n hn hgt ↦ by
        rw [innerDer_pow_lmul_mul_lmul]; split_ifs with hnk
        · subst hnk; dsimp only [dx]
          rw [innerDer_pow_lmul_pderiv_pow, mul_apply_eq_comp, LinearMap.smul_apply,
            LinearMap.smul_apply, one_apply_eq_self]
          change (-1 : ℤ) ^ n • (n.factorial • ((b₁ n - b₂ n) * 1)) = _; rw [mul_one]
        · by_cases hlt : n < k
          · rw [innerDer_lmul_pow_eq_zero_of_lt _ (pderiv_pow_mem_diffOpFiltration 0 n) hlt,
              zero_mul, LinearMap.zero_apply]
          · rw [hgt n hn (by omega), map_zero, mul_zero, LinearMap.zero_apply]
      intro n hn
      have hdQ : algebraMap A Q d ≠ 0 :=
        (map_ne_zero_iff (algebraMap A Q) (IsFractionRing.injective A Q)).mpr (mul_ne_zero hd₁ hd₂)
      refine mul_left_cancel₀ hdQ ?_
      calc algebraMap A Q d * f n = algebraMap A Q d₂ * (algebraMap A Q d₁ * f n) := by
            rw [map_mul, mul_assoc, mul_left_comm]
        _ = algebraMap A Q (b₁ n) := by rw [hda₁ n hn, ← (algebraMap A Q).map_mul]
        _ = algebraMap A Q (b₂ n) := by rw [sub_eq_zero.mp (hb0 n hn)]
        _ = algebraMap A Q d₁ * (algebraMap A Q d₂ * g n) := by
            rw [hda₂ n hn, ← (algebraMap A Q).map_mul]
        _ = algebraMap A Q d * g n := by rw [map_mul, mul_assoc]
  rw [(rightModTensorCommEquiv (A := A) (M := subalgRightSubmodule hAR hRD)).rank_eq]
  simpa using hli_R.cardinal_lift_le_rank

/-- Counterexample showing that the unfiltered dimension equalities in conditions (3) and (4) of
Lemma 3.2 (`\label{a27Dec19}`) do not imply essentiality: for $K = \mathbb{Q}$,
$A = \mathbb{Q}[x, y]$, $Q = \mathrm{Frac}(A)$, and $R = A[\partial_x] \subsetneq \mathcal{D}(A)$,
both left and right tensor products with $Q$ have rank $\aleph_0$ and `finrank` $0$, yet $R_1$ is
not essential in $\mathcal{D}(A)_1$ and $Q \otimes_A R \to Q \otimes_A \mathcal{D}(A)$ is not
surjective. -/
theorem lemma_a27Dec19_unfiltered_dim_counterexample :
    let A := MvPolynomial (Fin 2) ℚ
    let Q := FractionRing A
    let R : Subalgebra ℚ (Module.End ℚ A) :=
      Algebra.adjoin ℚ ((Algebra.lmul ℚ A).range ∪ {(MvPolynomial.pderiv (0 : Fin 2)).toLinearMap})
    let hAR : (Algebra.lmul ℚ A).range ≤ R := fun _ hx ↦ Algebra.subset_adjoin (Or.inl hx)
    let hRD : R ≤ diffOpSubalgebra ℚ A := Algebra.adjoin_le (by
      rintro _ (⟨a, rfl⟩ | h)
      · exact range_lmul_le_diffOpSubalgebra ⟨a, rfl⟩
      · rw [Set.mem_singleton_iff.mp h]
        exact (mem_diffOpSubalgebra_iff ℚ A).mpr
          ⟨1, (MvPolynomial.pderiv (R := ℚ) (0 : Fin 2)).mem_differentialOperators_one⟩)
    Module.rank Q (Q ⊗[A] subalgLeftSubmodule hAR hRD) = Cardinal.aleph0 ∧
      Module.rank Q (Q ⊗[A] diffOpSubalgebra ℚ A) = Cardinal.aleph0 ∧
      Module.finrank Q (Q ⊗[A] subalgLeftSubmodule hAR hRD) =
        Module.finrank Q (Q ⊗[A] diffOpSubalgebra ℚ A) ∧
      Module.rank Q (RightMod A (subalgRightSubmodule hAR hRD) ⊗[A] Q) = Cardinal.aleph0 ∧
      Module.rank Q (RightMod A (diffOpSubalgebra ℚ A) ⊗[A] Q) = Cardinal.aleph0 ∧
      Module.finrank Q (RightMod A (subalgRightSubmodule hAR hRD) ⊗[A] Q) =
        Module.finrank Q (RightMod A (diffOpSubalgebra ℚ A) ⊗[A] Q) ∧
      ¬ TauCeti.IsEssential (subalgFiltrationLeft hAR 1) ∧
      ¬ Function.Surjective (LinearMap.lTensor Q (subalgLeftSubmodule hAR hRD).subtype) := by
  classical
  intro A Q R hAR hRD
  have _ : Module.Flat A Q := IsLocalization.flat Q A⁰
  have _ : Algebra.EssFiniteType ℚ A := inferInstance
  have hdx_R : (MvPolynomial.pderiv (0 : Fin 2)).toLinearMap ∈ R :=
    Algebra.subset_adjoin (Or.inr rfl)
  obtain ⟨hle_DL, hle_DR⟩ := rank_tensor_diffOpSubalgebra_le_aleph0 (K := ℚ) (A := A)
  have hle_RL : Module.rank Q (Q ⊗[A] subalgLeftSubmodule hAR hRD) ≤
      Module.rank Q (Q ⊗[A] diffOpSubalgebra ℚ A) := by
    refine LinearMap.rank_le_of_injective
      (LinearMap.baseChange Q (subalgLeftSubmodule hAR hRD).subtype) ?_
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hle_RR : Module.rank Q (RightMod A (subalgRightSubmodule hAR hRD) ⊗[A] Q) ≤
      Module.rank Q (RightMod A (diffOpSubalgebra ℚ A) ⊗[A] Q) := by
    rw [(rightModTensorCommEquiv (A := A) (M := subalgRightSubmodule hAR hRD)).rank_eq,
      (rightModTensorCommEquiv (A := A) (M := diffOpSubalgebra ℚ A)).rank_eq]
    refine LinearMap.rank_le_of_injective
      (LinearMap.baseChange Q (RightMod.map (subalgRightSubmodule hAR hRD).subtype)) ?_
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ fun _ _ h ↦
      RightMod.ext (Subtype.ext (congrArg RightMod.val h))
  have hge_RL : Cardinal.aleph0 ≤ Module.rank Q (Q ⊗[A] subalgLeftSubmodule hAR hRD) :=
    rank_counterexample_left hAR hRD hdx_R
  have hge_RR : Cardinal.aleph0 ≤
      Module.rank Q (RightMod A (subalgRightSubmodule hAR hRD) ⊗[A] Q) :=
    rank_counterexample_right hAR hRD hdx_R
  have hrk_RL : Module.rank Q (Q ⊗[A] subalgLeftSubmodule hAR hRD) = Cardinal.aleph0 :=
    le_antisymm (hle_RL.trans hle_DL) hge_RL
  have hrk_DL : Module.rank Q (Q ⊗[A] diffOpSubalgebra ℚ A) = Cardinal.aleph0 :=
    le_antisymm hle_DL (hge_RL.trans hle_RL)
  have hrk_RR : Module.rank Q (RightMod A (subalgRightSubmodule hAR hRD) ⊗[A] Q) =
      Cardinal.aleph0 :=
    le_antisymm (hle_RR.trans hle_DR) hge_RR
  have hrk_DR : Module.rank Q (RightMod A (diffOpSubalgebra ℚ A) ⊗[A] Q) = Cardinal.aleph0 :=
    le_antisymm hle_DR (hge_RR.trans hle_RR)
  -- Non-essentiality via centralizer of `l_{X 1}`
  have hcomm_R : ∀ P ∈ R, P * Algebra.lmul ℚ A (MvPolynomial.X 1) =
      Algebra.lmul ℚ A (MvPolynomial.X 1) * P := fun P hP ↦ by
    refine Algebra.adjoin_induction ?_
      (fun q ↦ by simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one])
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, mul_add, h₁, h₂])
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]) hP
    rintro _ (⟨a, rfl⟩ | h)
    · exact LinearMap.ext fun f ↦ (show a * (MvPolynomial.X 1 * f) =
        MvPolynomial.X 1 * (a * f) by ring)
    · rw [Set.mem_singleton_iff.mp h]
      refine LinearMap.ext fun f ↦ ?_
      change MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 * f) =
        MvPolynomial.X 1 * MvPolynomial.pderiv (0 : Fin 2) f
      rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  have hno_clear : ¬ ∃ a : A, a ≠ 0 ∧
      Algebra.lmul ℚ A a * (MvPolynomial.pderiv (1 : Fin 2)).toLinearMap ∈ R := by
    rintro ⟨a, ha0, hmem⟩
    have h1 := LinearMap.congr_fun (hcomm_R _ hmem) 1
    change a * MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 1 * 1) =
      MvPolynomial.X 1 * (a * MvPolynomial.pderiv (1 : Fin 2) 1) at h1
    simp only [mul_one, MvPolynomial.pderiv_X_self, Derivation.map_one_eq_zero, mul_zero] at h1
    exact ha0 h1
  have hnot_ess : ¬ TauCeti.IsEssential (subalgFiltrationLeft hAR 1) := by
    intro hess
    let dy : diffOpFiltration ℚ A 1 :=
      ⟨(MvPolynomial.pderiv (1 : Fin 2)).toLinearMap,
        (MvPolynomial.pderiv (R := ℚ) (1 : Fin 2)).mem_differentialOperators_one⟩
    have hdy0 : dy ≠ 0 := fun h0 ↦ by
      have h1 := LinearMap.congr_fun (congrArg Subtype.val h0) (MvPolynomial.X 1)
      change MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 1) = 0 at h1
      rw [MvPolynomial.pderiv_X_self] at h1; exact one_ne_zero h1
    obtain ⟨a, haR, ha0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hess dy hdy0
    exact hno_clear ⟨a, fun h ↦ ha0 (by rw [h, zero_smul]),
      (mem_subalgFiltrationLeft_iff hAR).mp haR⟩
  have hnot_surj : ¬ Function.Surjective
      (LinearMap.lTensor Q (subalgLeftSubmodule hAR hRD).subtype) := fun hsurj ↦ by
    obtain ⟨a, ha0, ham⟩ := (surjective_lTensor_subtype_iff_exists_smul_mem _).mp hsurj
      ⟨(MvPolynomial.pderiv (1 : Fin 2)).toLinearMap,
        (mem_diffOpSubalgebra_iff ℚ A).mpr
          ⟨1, (MvPolynomial.pderiv (R := ℚ) (1 : Fin 2)).mem_differentialOperators_one⟩⟩
    exact hno_clear ⟨a, ha0, (mem_subalgLeftSubmodule_iff hAR hRD).mp ham⟩
  refine ⟨hrk_RL, hrk_DL, ?_, hrk_RR, hrk_DR, ?_, hnot_ess, hnot_surj⟩
  · rw [Module.finrank, Module.finrank, hrk_RL, hrk_DL]
  · rw [Module.finrank, Module.finrank, hrk_RR, hrk_DR]

end UnfilteredCounterexample

/-! ### 3. Generation of $\mathcal{D}(Q)$ by $Q$ and $\mathrm{Der}_K(Q)$ in characteristic zero -/

section DiffOpFractionRingGeneration

private lemma pderiv_pow_const_mul {K Λ : Type*} [CommRing K] (l : Λ)
    {a : MvPolynomial Λ K} (ha : MvPolynomial.pderiv l a = 0) :
    ∀ (k : ℕ) (b : MvPolynomial Λ K),
      ((MvPolynomial.pderiv l).toLinearMap ^ k) (a * b) =
        a * ((MvPolynomial.pderiv l).toLinearMap ^ k) b
  | 0, b => by simp
  | k + 1, b => by
    rw [pow_succ', mul_apply_eq_comp, pderiv_pow_const_mul l ha k b, mul_apply_eq_comp]
    change MvPolynomial.pderiv l (a * _) = a * MvPolynomial.pderiv l _
    rw [Derivation.leibniz, ha, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

private lemma pderiv_pow_X_pow_mul {K Λ : Type*} [CommRing K] (l : Λ)
    {g : MvPolynomial Λ K} (hg : MvPolynomial.pderiv l g = 0) (n : ℕ) :
    ∀ k : ℕ, ((MvPolynomial.pderiv l).toLinearMap ^ k) (MvPolynomial.X l ^ n * g) =
      (n.descFactorial k • MvPolynomial.X l ^ (n - k)) * g
  | 0 => by simp
  | k + 1 => by
    classical
    rw [pow_succ', mul_apply_eq_comp, pderiv_pow_X_pow_mul l hg n k]
    change MvPolynomial.pderiv l ((n.descFactorial k • MvPolynomial.X l ^ (n - k)) * g) = _
    rw [smul_mul_assoc, map_nsmul, Derivation.leibniz, hg, smul_eq_mul, smul_eq_mul, mul_zero,
      zero_add]
    by_cases hkn : k < n
    · have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hsub' : n - k - 1 = n - (k + 1) := by omega
      rw [hsub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, ← hsub,
        hsub', Nat.descFactorial_succ, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
      ring
    · have hsub0 : n - k = 0 := by omega
      have hdesc0 : n.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hsub0, hdesc0, pow_zero, Derivation.map_one_eq_zero, mul_zero, smul_zero, zero_smul,
        zero_mul]

private lemma pderiv_prod_pow_eq_zero_of_notMem {K Λ : Type*} [CommRing K] (l : Λ) (γ : Λ → ℕ)
    (s : Finset Λ) (hl : l ∉ s) :
    MvPolynomial.pderiv (R := K) l (∏ m ∈ s, MvPolynomial.X m ^ γ m) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert m s hm ih =>
    rw [Finset.prod_insert hm, Derivation.leibniz, ih (fun h ↦ hl (Finset.mem_insert_of_mem h)),
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
    have hne : m ≠ l := fun h ↦ hl (h ▸ Finset.mem_insert_self m s)
    cases hγ : γ m with
    | zero => simp
    | succ r => rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hne, mul_zero, mul_zero]

private lemma commute_pderiv {K Λ : Type*} [CommRing K] (l₁ l₂ : Λ) :
    Commute (MvPolynomial.pderiv (R := K) l₁).toLinearMap
      (MvPolynomial.pderiv (R := K) l₂).toLinearMap := by
  classical
  have hlie : ⁅MvPolynomial.pderiv (R := K) l₁, MvPolynomial.pderiv (R := K) l₂⁆ = 0 := by
    apply MvPolynomial.derivation_ext; intro m
    change MvPolynomial.pderiv (R := K) l₁ (MvPolynomial.pderiv (R := K) l₂ (MvPolynomial.X m)) -
      MvPolynomial.pderiv (R := K) l₂ (MvPolynomial.pderiv (R := K) l₁ (MvPolynomial.X m)) = 0
    by_cases h1 : m = l₁ <;> by_cases h2 : m = l₂ <;>
      simp [MvPolynomial.pderiv_X, Pi.single_apply, h1, h2] <;> split_ifs <;> simp
  exact LinearMap.ext fun f ↦ sub_eq_zero.mp
    (congrArg (fun d : Derivation K (MvPolynomial Λ K) (MvPolynomial Λ K) ↦ d f) hlie)

private lemma pairwise_commute_pderiv_pow {K Λ : Type*} [CommRing K] (α : Λ → ℕ) (s : Finset Λ) :
    (s : Set Λ).Pairwise (Function.onFun Commute
      fun m ↦ (MvPolynomial.pderiv (R := K) m).toLinearMap ^ α m) :=
  fun _ _ _ _ _ ↦ (commute_pderiv _ _).pow_pow _ _

private lemma noncommProd_pderiv_pow_const_mul {K Λ : Type*} [CommRing K] (α : Λ → ℕ)
    {a : MvPolynomial Λ K} (s : Finset Λ) (ha : ∀ m ∈ s, MvPolynomial.pderiv m a = 0)
    (b : MvPolynomial Λ K) :
    (s.noncommProd (fun m ↦ (MvPolynomial.pderiv (R := K) m).toLinearMap ^ α m)
      (pairwise_commute_pderiv_pow α s)) (a * b) =
      a * (s.noncommProd (fun m ↦ (MvPolynomial.pderiv (R := K) m).toLinearMap ^ α m)
        (pairwise_commute_pderiv_pow α s)) b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert m s hm ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hm, mul_apply_eq_comp, mul_apply_eq_comp,
      ih (fun m' hm' ↦ ha m' (Finset.mem_insert_of_mem hm')),
      pderiv_pow_const_mul m (ha m (Finset.mem_insert_self m s))]

private lemma noncommProd_pderiv_pow_monomial {K Λ : Type*} [CommRing K] (α γ : Λ → ℕ)
    (s : Finset Λ) :
    (s.noncommProd (fun m ↦ (MvPolynomial.pderiv (R := K) m).toLinearMap ^ α m)
      (pairwise_commute_pderiv_pow α s)) (∏ m ∈ s, MvPolynomial.X m ^ γ m) =
      (∏ m ∈ s, (γ m).descFactorial (α m)) • (∏ m ∈ s, MvPolynomial.X m ^ (γ m - α m)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hl, mul_apply_eq_comp,
      Finset.prod_insert hl,
      noncommProd_pderiv_pow_const_mul α s (fun m hm ↦ by
        have hne : l ≠ m := fun h ↦ hl (h ▸ hm)
        cases hγ : γ l with
        | zero => simp
        | succ r => rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hne, mul_zero]),
      ih, mul_smul_comm, map_nsmul,
      pderiv_pow_X_pow_mul l (pderiv_prod_pow_eq_zero_of_notMem l (fun m ↦ γ m - α m) s hl) (γ l),
      smul_mul_assoc, smul_smul, Finset.prod_insert hl, Finset.prod_insert hl,
      Nat.mul_comm _ ((γ l).descFactorial (α l))]

private lemma diffOpSubalgebra_le_of_formallyEtale_mvPolynomial
    {K Λ Q : Type*} [Field K] [CharZero K] [Finite Λ] [CommRing Q] [Algebra K Q]
    [Algebra (MvPolynomial Λ K) Q] [IsScalarTower K (MvPolynomial Λ K) Q]
    [Algebra.FormallyEtale (MvPolynomial Λ K) Q] (S : Subalgebra K (Module.End K Q))
    (hQ : (Algebra.lmul K Q).range ≤ S)
    (hDer : ∀ δ : Derivation K Q Q, δ.toLinearMap ∈ S) :
    diffOpSubalgebra K Q ≤ S := by
  classical
  have _ := Fintype.ofFinite Λ
  let R₀ := MvPolynomial Λ K
  let x : Λ → Q := fun l ↦ algebraMap R₀ Q (MvPolynomial.X l)
  let d₀ (l : Λ) : Derivation K R₀ Q :=
    (Algebra.linearMap R₀ Q).compDer (MvPolynomial.pderiv (R := K) l)
  let d (l : Λ) : Derivation K Q Q := (d₀ l).extendOfFormallyEtale Q
  have hd_alg : ∀ (l : Λ) (r : R₀), d l (algebraMap R₀ Q r) =
      algebraMap R₀ Q (MvPolynomial.pderiv l r) := fun l r ↦ by
    have h := congrArg (fun δ : Derivation K R₀ Q ↦ δ r)
      ((Derivation.restrictOfFormallyEtaleEquiv K R₀ Q Q).apply_symm_apply (d₀ l))
    simp [d, d₀] at h ⊢
  have hd_pow_alg : ∀ (l : Λ) (n : ℕ) (r : R₀),
      ((d l).toLinearMap ^ n) (algebraMap R₀ Q r) =
        algebraMap R₀ Q (((MvPolynomial.pderiv (R := K) l).toLinearMap ^ n) r) := fun l n ↦ by
    induction n with
    | zero => intro r; simp
    | succ n ih =>
      intro r; rw [pow_succ', mul_apply_eq_comp, ih r, pow_succ', mul_apply_eq_comp]
      exact hd_alg l _
  have hd_comm : ∀ l₁ l₂ : Λ, Commute (d l₁).toLinearMap (d l₂).toLinearMap := fun l₁ l₂ ↦ by
    have hlie : ⁅d l₁, d l₂⁆ = 0 := by
      apply (Derivation.restrictOfFormallyEtaleEquiv K R₀ Q Q).injective
      refine Derivation.ext fun r ↦ ?_
      rw [Derivation.restrictOfFormallyEtaleEquiv_apply, map_zero,
        Derivation.compAlgebraMap_apply, zero_apply]
      change d l₁ (d l₂ (algebraMap R₀ Q r)) - d l₂ (d l₁ (algebraMap R₀ Q r)) = 0
      rw [hd_alg, hd_alg, hd_alg, hd_alg, ← map_sub]
      have hc : MvPolynomial.pderiv l₁ (MvPolynomial.pderiv l₂ r) =
          MvPolynomial.pderiv l₂ (MvPolynomial.pderiv l₁ r) :=
        LinearMap.congr_fun (commute_pderiv (K := K) l₁ l₂).eq r
      rw [hc, sub_self, map_zero]
    exact LinearMap.ext fun q ↦
      sub_eq_zero.mp (congrArg (fun δ : Derivation K Q Q ↦ δ q) hlie)
  have hpair_d : ∀ (α : Λ → ℕ) (s : Finset Λ),
      (s : Set Λ).Pairwise (Function.onFun Commute fun l ↦ (d l).toLinearMap ^ α l) :=
    fun _ _ _ _ _ _ _ ↦ (hd_comm _ _).pow_pow _ _
  let D_α (α : Λ → ℕ) : Module.End K Q :=
    Finset.univ.noncommProd (fun l ↦ (d l).toLinearMap ^ α l) (hpair_d α Finset.univ)
  have hD_α_mem_S : ∀ α : Λ → ℕ, D_α α ∈ S := fun α ↦ by
    suffices ∀ s : Finset Λ,
        s.noncommProd (fun l ↦ (d l).toLinearMap ^ α l) (hpair_d α s) ∈ S from this Finset.univ
    intro s; induction s using Finset.induction with
    | empty => simp [S.one_mem]
    | insert l s hl ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hl]
      exact S.mul_mem (S.pow_mem (hDer (d l)) _) ih
  have hD_α_mem_filt : ∀ α : Λ → ℕ, D_α α ∈ diffOpFiltration K Q (∑ l, α l) := fun α ↦ by
    suffices ∀ s : Finset Λ,
        s.noncommProd (fun l ↦ (d l).toLinearMap ^ α l) (hpair_d α s) ∈
          diffOpFiltration K Q (∑ l ∈ s, α l) from this Finset.univ
    intro s; induction s using Finset.induction with
    | empty => simpa using SetLike.one_mem_graded (diffOpFiltration K Q)
    | insert l s hl ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hl, Finset.sum_insert hl]
      have hpow : ∀ n : ℕ, (d l).toLinearMap ^ n ∈ diffOpFiltration K Q n := fun n ↦
        Nat.rec (SetLike.one_mem_graded (diffOpFiltration K Q)) (fun _ ihn ↦ by
          rw [pow_succ]; exact SetLike.mul_mem_graded ihn (d l).mem_differentialOperators_one) n
      exact SetLike.mul_mem_graded (hpow (α l)) ih
  have hD_α_alg : ∀ (α : Λ → ℕ) (r : R₀),
      D_α α (algebraMap R₀ Q r) = algebraMap R₀ Q
        ((Finset.univ.noncommProd (fun l ↦ (MvPolynomial.pderiv (R := K) l).toLinearMap ^ α l)
          (pairwise_commute_pderiv_pow α Finset.univ)) r) := fun α ↦ by
    suffices ∀ (s : Finset Λ) (r : R₀),
        (s.noncommProd (fun l ↦ (d l).toLinearMap ^ α l) (hpair_d α s)) (algebraMap R₀ Q r) =
        algebraMap R₀ Q ((s.noncommProd
          (fun l ↦ (MvPolynomial.pderiv (R := K) l).toLinearMap ^ α l)
          (pairwise_commute_pderiv_pow α s)) r) from this Finset.univ
    intro s; induction s using Finset.induction with
    | empty => intro r; simp
    | insert l s hl ih =>
      intro r
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hl, mul_apply_eq_comp, ih r,
        hd_pow_alg l (α l), Finset.noncommProd_insert_of_notMem _ _ _ _ hl, mul_apply_eq_comp]
  have hD_α_monomial : ∀ α γ : Λ → ℕ,
      D_α α (∏ l : Λ, x l ^ γ l) =
        (∏ l : Λ, (α l).factorial) • ((∏ l : Λ, (γ l).choose (α l)) •
          (∏ l : Λ, x l ^ (γ l - α l))) := fun α γ ↦ by
    rw [show ∏ l : Λ, x l ^ γ l = algebraMap R₀ Q (∏ l : Λ, MvPolynomial.X l ^ γ l) by
        simp [x, map_prod, map_pow],
      hD_α_alg, noncommProd_pderiv_pow_monomial, map_nsmul,
      show ∏ l : Λ, (γ l).descFactorial (α l) =
        (∏ l : Λ, (α l).factorial) * ∏ l : Λ, (γ l).choose (α l) by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun l _ ↦ Nat.descFactorial_eq_factorial_mul_choose _ _,
      mul_smul, map_prod]
    simp_rw [map_pow]; rfl
  intro D hD
  obtain ⟨m, hDm⟩ := (mem_diffOpSubalgebra_iff K Q).mp hD
  let S_m : Finset (Λ → ℕ) :=
    (Fintype.piFinset fun _ : Λ ↦ Finset.range (m + 1)).filter fun α ↦ ∑ l, α l ≤ m
  let D_hat : Module.End K Q := ∑ α ∈ S_m, (-1 : ℤ) ^ (∑ l, α l) •
    ((((∏ l : Λ, (α l).factorial : ℕ) : K)⁻¹) •
      (Algebra.lmul K Q (adMulti (K := K) x α D 1) * D_α α))
  have hD_hat_S : D_hat ∈ S := S.sum_mem fun α _ ↦
    S.zsmul_mem (S.smul_mem (S.mul_mem (hQ ⟨_, rfl⟩) (hD_α_mem_S α)) _) _
  have hD_hat_filt : D_hat ∈ diffOpFiltration K Q m := Submodule.sum_mem _ fun α hα ↦
    zsmul_mem (Submodule.smul_mem _ _ (TauCeti.smul_mem_differentialOperators _
      (TauCeti.differentialOperators_mono (Finset.mem_filter.mp hα).2 (hD_α_mem_filt α)))) _
  have hmon_eq : ∀ γ : Λ → ℕ, D (∏ l : Λ, x l ^ γ l) = D_hat (∏ l : Λ, x l ^ γ l) := fun γ ↦ by
    rw [diffOp_canonical_form x hDm γ]; dsimp only [D_hat]; rw [LinearMap.sum_apply]
    have hterm : ∀ α ∈ S_m,
        ((-1 : ℤ) ^ (∑ l, α l) • ((((∏ l : Λ, (α l).factorial : ℕ) : K)⁻¹) •
          (Algebra.lmul K Q (adMulti (K := K) x α D 1) * D_α α))) (∏ l : Λ, x l ^ γ l) =
        (-1 : ℤ) ^ (∑ l, α l) • ((∏ l : Λ, (γ l).choose (α l)) •
          (adMulti (K := K) x α D 1 * ∏ l : Λ, x l ^ (γ l - α l))) := fun α _ ↦ by
      simp only [LinearMap.smul_apply, mul_apply_eq_comp]
      change (-1 : ℤ) ^ (∑ l, α l) • ((((∏ l : Λ, (α l).factorial : ℕ) : K)⁻¹) •
        (adMulti (K := K) x α D 1 * D_α α (∏ l : Λ, x l ^ γ l))) = _
      have hfac_ne : ((∏ l : Λ, (α l).factorial : ℕ) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.factorial_ne_zero (α l))
      rw [hD_α_monomial, mul_smul_comm, mul_smul_comm,
        ← Nat.cast_smul_eq_nsmul K (∏ l, (α l).factorial), smul_smul, inv_mul_cancel₀ hfac_ne,
        one_smul]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_subset (fun β hβ ↦ by
      rw [Finset.mem_filter] at hβ ⊢
      exact ⟨Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (by
        have := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
        omega), hβ.2⟩) fun α hα hnot ↦ ?_
    have hnot_box : α ∉ Fintype.piFinset (fun l ↦ Finset.range (γ l + 1)) := fun hb ↦
      hnot (Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp hα).2⟩)
    rw [Fintype.mem_piFinset] at hnot_box; push Not at hnot_box
    obtain ⟨l₀, hl₀⟩ := hnot_box; rw [Finset.mem_range] at hl₀
    rw [Finset.prod_eq_zero (Finset.mem_univ l₀) (Nat.choose_eq_zero_of_lt (by omega)),
      zero_smul, smul_zero]
  have heq_alg : ∀ r : R₀, D (algebraMap R₀ Q r) = D_hat (algebraMap R₀ Q r) := fun r ↦ by
    rw [MvPolynomial.as_sum r, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [MvPolynomial.monomial_eq, ← MvPolynomial.smul_eq_C_mul,
      Finsupp.prod_of_support_subset v (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      show algebraMap R₀ Q (r.coeff v • ∏ l : Λ, MvPolynomial.X l ^ v l) =
        r.coeff v • algebraMap R₀ Q (∏ l : Λ, MvPolynomial.X l ^ v l) from
        map_smul (IsScalarTower.toAlgHom K R₀ Q) _ _,
      map_smul, map_smul, map_prod]
    simp_rw [map_pow]; rw [hmon_eq v]
  exact (DifferentialOperator.ext_of_formallyUnramified (A := R₀) hDm hD_hat_filt heq_alg) ▸
    hD_hat_S

private lemma diffOpSubalgebra_le_of_fractionRing {K A : Type*} [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A]
    (S : Subalgebra K (Module.End K (FractionRing A)))
    (hQ : (Algebra.lmul K (FractionRing A)).range ≤ S)
    (hDer : ∀ δ : Derivation K (FractionRing A) (FractionRing A), δ.toLinearMap ∈ S) :
    diffOpSubalgebra K (FractionRing A) ≤ S := by
  classical
  have _ : PerfectField K := inferInstance
  let P := EssFinitePresentation.ofEssFiniteType K A
  obtain ⟨i, hi⟩ := nonSingularRows_nonempty P
  obtain ⟨j, hj⟩ := nonSingularCols_nonempty P
  have hminor : P.jacobiMinor i j ≠ 0 := (jacobiMinor_ne_zero_iff P i j).mpr ⟨hi, hj⟩
  let B := Localization.Away (P.jacobiMinor i j)
  have _ : IsDomain B := isDomain_localizationAway_jacobiMinor P hminor
  let CoordIdx := {l : Fin P.n // l ∉ Set.range j}
  let R₀ := MvPolynomial CoordIdx K
  let φ : R₀ →ₐ[K] B := MvPolynomial.aeval fun l : CoordIdx ↦ algebraMap A B (P.val l.1)
  let _ : Algebra R₀ B := φ.toAlgebra
  have _ : IsScalarTower K R₀ B := .of_algebraMap_eq fun k ↦ (φ.commutes k).symm
  have hchart := localizationAway_chart_properties P hminor
  have _ : Algebra.FormallyEtale R₀ B := hchart.2.2.1
  have _ : Algebra.FormallyEtale B (FractionRing B) :=
    .of_isLocalization (M := nonZeroDivisors B) (Rₘ := FractionRing B)
  have _ : Algebra.FormallyEtale R₀ (FractionRing B) := Algebra.FormallyEtale.comp R₀ B _
  have hpow_le : Submonoid.powers (P.jacobiMinor i j) ≤ nonZeroDivisors A := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero k hminor)
  let e : FractionRing A ≃ₐ[K] FractionRing B :=
    fractionRingAlgEquivOfIsLocalization K A B (Submonoid.powers (P.jacobiMinor i j)) hpow_le
  let ψ : R₀ →ₐ[K] FractionRing A := e.symm.toAlgHom.comp (IsScalarTower.toAlgHom K R₀ _)
  let _ : Algebra R₀ (FractionRing A) := ψ.toAlgebra
  have _ : IsScalarTower K R₀ (FractionRing A) := .of_algebraMap_eq fun k ↦ (ψ.commutes k).symm
  let eR₀ : FractionRing B ≃ₐ[R₀] FractionRing A :=
    { e.symm.toRingEquiv with commutes' := fun _ ↦ rfl }
  have _ : Algebra.FormallyEtale R₀ (FractionRing A) := Algebra.FormallyEtale.of_equiv eR₀
  exact diffOpSubalgebra_le_of_formallyEtale_mvPolynomial (Λ := CoordIdx) S hQ hDer

/-- Over a field of characteristic zero, the ring of differential operators on the fraction field
$Q = \mathrm{Frac}(A)$ of an essentially finite-type domain $A$ is generated as a $K$-algebra by
$Q$ and $\mathrm{Der}_K(Q)$. -/
theorem diffOpSubalgebra_eq_adjoinDeriv_fractionRing (K A : Type*) [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A] :
    diffOpSubalgebra K (FractionRing A) = adjoinDerivSubalgebra K (FractionRing A) Set.univ :=
  le_antisymm
    (diffOpSubalgebra_le_of_fractionRing (adjoinDerivSubalgebra K (FractionRing A) Set.univ)
      (range_lmul_le_adjoinDerivSubalgebra Set.univ)
      fun δ ↦ derivation_mem_adjoinDerivSubalgebra (Set.mem_univ δ))
    (adjoinDerivSubalgebra_le_diffOpSubalgebra Set.univ)

end DiffOpFractionRingGeneration

/-! ### 4. Repaired 10-way `List.TFAE` for Lemma 3.2 (`\label{a27Dec19}`) -/

section LemmaA27Dec19

private def diffOpFiltrationOneSubLmulDerivation {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] {P : Module.End K A} (hP : P ∈ diffOpFiltration K A 1) :
    Derivation K A A where
  toLinearMap := P - Algebra.lmul K A (P 1)
  map_one_eq_zero' := by simp
  leibniz' a b := by
    have hcomm0 : TauCeti.smulCommutator K a P ∈ diffOpFiltration K A 0 :=
      TauCeti.smulCommutator_mem_differentialOperators hP a
    have hcomm_b := DifferentialOperator.apply_eq_smul_one_of_mem_zero hcomm0 b
    simp only [TauCeti.smulCommutator_apply_apply, smul_eq_mul, mul_one] at hcomm_b
    change P (a * b) - P 1 * (a * b) = a * (P b - P 1 * b) + b * (P a - P 1 * a)
    linear_combination hcomm_b

private lemma exists_smul_mem_subalgDerSubmodule {K A : Type*} [CommRing K] [CommRing A]
    [IsDomain A] [Algebra K A] {R : Subalgebra K (Module.End K A)}
    {hAR : (Algebra.lmul K A).range ≤ R} (hder : TauCeti.IsEssential (subalgDerSubmodule hAR))
    (δ : Derivation K A A) :
    ∃ a : A, a ≠ 0 ∧ a • δ ∈ subalgDerSubmodule hAR := by
  by_cases hδ0 : δ = 0
  · exact ⟨1, one_ne_zero, by simp [hδ0]⟩
  · obtain ⟨a, haR, haδ0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hder δ hδ0
    exact ⟨a, fun h ↦ haδ0 (by simp [h]), haR⟩

private lemma isEssential_subalgDerSubmodule_iff_filtrationOne {K A : Type*} [CommRing K]
    [CommRing A] [IsDomain A] [Algebra K A] {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) :
    TauCeti.IsEssential (subalgDerSubmodule hAR) ↔
      TauCeti.IsEssential (subalgFiltrationLeft hAR 1) := by
  let inc : Derivation K A A →ₗ[A] diffOpFiltration K A 1 :=
    { toFun := fun δ ↦ ⟨δ.toLinearMap, δ.mem_differentialOperators_one⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨fun hder ↦ ?_, fun h1 ↦ ?_⟩
  · rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro P hP0
    let δ : Derivation K A A := diffOpFiltrationOneSubLmulDerivation P.2
    obtain ⟨a, ha0, haR⟩ := exists_smul_mem_subalgDerSubmodule hder δ
    have hsplit : a • P.1 = (a • δ).toLinearMap + Algebra.lmul K A (a * P.1 1) := by
      ext x; change a * P.1 x = a * (P.1 x - P.1 1 * x) + (a * P.1 1) * x; ring
    refine ⟨a, ?_, fun h0 ↦ hP0 (Subtype.ext ((lmul_mul_eq_zero_iff ha0).mp
      (congrArg Subtype.val h0)))⟩
    rw [mem_subalgFiltrationLeft_iff]; change a • P.1 ∈ R; rw [hsplit]
    exact R.add_mem ((mem_subalgDerSubmodule_iff hAR).mp haR) (hAR ⟨a * P.1 1, rfl⟩)
  · have heq : (subalgFiltrationLeft hAR 1).comap inc = subalgDerSubmodule hAR :=
      Submodule.ext fun _ ↦ by
        simp only [Submodule.mem_comap, mem_subalgFiltrationLeft_iff, mem_subalgDerSubmodule_iff]
        rfl
    exact heq ▸ h1.comap inc

private lemma surjective_subalgOre_of_isEssential_subalgDerSubmodule {K A : Type*} [Field K]
    [CharZero K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A]
    {R : Subalgebra K (Module.End K A)} (hAR : (Algebra.lmul K A).range ≤ R)
    (hRD : R ≤ diffOpSubalgebra K A)
    [OreLocalization.OreSet (subalgSubmonoid hAR A⁰)]
    [OreLocalization.OreSet (diffOpSubmonoid K A A⁰)]
    (hder : TauCeti.IsEssential (subalgDerSubmodule hAR)) :
    Function.Surjective (subalgOreToDiffOpOreAlgHom hAR hRD A⁰) := by
  let Q := FractionRing A
  let e : (diffOpSubalgebra K A)[(diffOpSubmonoid K A A⁰)⁻¹] ≃ₐ[K] diffOpSubalgebra K Q :=
    diffOpOreAlgEquiv Q A⁰ le_rfl
  let Φ : R[(subalgSubmonoid hAR A⁰)⁻¹] →ₐ[K] diffOpSubalgebra K Q :=
    e.toAlgHom.comp (subalgOreToDiffOpOreAlgHom hAR hRD A⁰)
  suffices hsurjΦ : Function.Surjective Φ by
    intro y; obtain ⟨x, hx⟩ := hsurjΦ (e y); exact ⟨x, e.injective hx⟩
  let Img : Subalgebra K (Module.End K Q) := Φ.range.map (diffOpSubalgebra K Q).val
  suffices hle : diffOpSubalgebra K Q ≤ Img by
    intro D; obtain ⟨D', ⟨x, hx⟩, hval⟩ := hle D.2; exact ⟨x, hx.trans (Subtype.ext hval)⟩
  let mkR (c : A) (hc : c ∈ A⁰) : subalgSubmonoid hAR A⁰ :=
    ⟨diffOpSubalgebraMap hAR c, (mem_subalgSubmonoid_iff hAR).mpr ⟨c, hc, rfl⟩⟩
  let mkD (c : A) (hc : c ∈ A⁰) : diffOpSubmonoid K A A⁰ :=
    ⟨diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra c,
      (mem_subalgSubmonoid_iff range_lmul_le_diffOpSubalgebra).mpr ⟨c, hc, rfl⟩⟩
  refine diffOpSubalgebra_le_of_fractionRing Img ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨⟨a, s⟩, hq⟩ := IsLocalization.surj A⁰ q
    let aR : R := diffOpSubalgebraMap hAR a
    let sR := mkR s.1 s.2
    let sD := mkD s.1 s.2
    refine ⟨Φ (aR /ₒ sR), ⟨aR /ₒ sR, rfl⟩, ?_⟩
    have he_lmul (c : A) :
        e (diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra c /ₒ
          (1 : diffOpSubmonoid K A A⁰)) =
          diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (algebraMap A Q c) := by
      apply Subtype.ext
      have h0 : (e (diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra c /ₒ 1) :
          Module.End K Q) ∈ diffOpFiltration K Q 0 :=
        (diffOpOreAlgEquiv_filtration Q A⁰ le_rfl 0 _).mpr
          ⟨_, 1, diffOpFiltration_zero_eq_range_lmul (K := K) (A := A) ▸ ⟨c, rfl⟩, rfl⟩
      have h1 := diffOpOreAlgEquiv_numerator_algebraMap (K := K) Q A⁰ le_rfl
        (diffOpSubalgebraMap (K := K) range_lmul_le_diffOpSubalgebra c) 1
      rw [map_one, coe_diffOpSubalgebraMap_apply] at h1
      change _ = algebraMap A Q (c * 1) at h1; rw [mul_one] at h1
      ext y
      rw [DifferentialOperator.apply_eq_smul_one_of_mem_zero h0 y, smul_eq_mul, h1, mul_comm]
      rfl
    have hmul : diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (algebraMap A Q s.1) *
        Φ (aR /ₒ sR) =
        diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (algebraMap A Q a) := by
      rw [← he_lmul s.1, ← he_lmul a]
      change e (sD.1 /ₒ 1) * e (subalgOreToDiffOpOreAlgHom hAR hRD A⁰ (aR /ₒ sR)) = _
      rw [← map_mul, subalgOreToDiffOpOreAlgHom_oreDiv]
      have hs_eq : (⟨Subalgebra.inclusion hRD sR.1, (mem_subalgSubmonoid_iff _).mpr
          ⟨s.1, s.2, Subtype.ext rfl⟩⟩ : diffOpSubmonoid K A A⁰) = sD :=
        Subtype.ext (Subtype.ext rfl)
      have ha_eq : Subalgebra.inclusion hRD aR =
          diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra a := Subtype.ext rfl
      rw [hs_eq, ha_eq, OreLocalization.mul_cancel]
    have hsQ : algebraMap A Q s.1 ≠ 0 :=
      (map_ne_zero_iff (algebraMap A Q) (IsFractionRing.injective A Q)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
    have hcoe := congrArg (fun z : diffOpSubalgebra K Q ↦ (z : Module.End K Q)) hmul
    change Algebra.lmul K Q (algebraMap A Q s.1) * (Φ (aR /ₒ sR) : Module.End K Q) =
      Algebra.lmul K Q (algebraMap A Q a) at hcoe
    have hsub0 : Algebra.lmul K Q (algebraMap A Q s.1) *
        ((Φ (aR /ₒ sR) : Module.End K Q) - Algebra.lmul K Q q) = 0 := by
      rw [mul_sub, hcoe, ← map_mul, mul_comm, hq, sub_self]
    exact sub_eq_zero.mp ((lmul_mul_eq_zero_iff hsQ).mp hsub0)
  · intro D
    let D_sub : diffOpSubalgebra K Q :=
      ⟨D.toLinearMap, (mem_diffOpSubalgebra_iff K Q).mpr ⟨1, D.mem_differentialOperators_one⟩⟩
    obtain ⟨P, sD, hP1, hPD⟩ :=
      (diffOpOreAlgEquiv_filtration Q A⁰ le_rfl 1 D_sub).mp D.mem_differentialOperators_one
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := (mem_subalgSubmonoid_iff _).mp sD.2
    have hmul_eq : e (sD.1 /ₒ (1 : diffOpSubmonoid K A A⁰)) * D_sub = e (P /ₒ 1) := by
      rw [← hPD, ← map_mul, OreLocalization.mul_cancel]
    have hP_one : (P : Module.End K A) 1 = 0 := by
      have h1 := congrArg (fun z : diffOpSubalgebra K Q ↦ (z : Module.End K Q) 1) hmul_eq
      change (e (sD.1 /ₒ 1) : Module.End K Q) (D 1) = (e (P /ₒ 1) : Module.End K Q) 1 at h1
      have hP1' := diffOpOreAlgEquiv_numerator_algebraMap (K := K) Q A⁰ le_rfl P 1
      rw [map_one] at hP1'; rw [D.map_one_eq_zero, map_zero, hP1'] at h1
      exact IsFractionRing.injective A Q (h1.symm.trans (map_zero _).symm)
    let δ : Derivation K A A := diffOpFiltrationOneSubLmulDerivation hP1
    have hδ_eq : δ.toLinearMap = P.1 := by
      ext x; change P.1 x - P.1 1 * x = P.1 x; rw [hP_one, zero_mul, sub_zero]
    obtain ⟨t, ht0, htR⟩ := exists_smul_mem_subalgDerSubmodule hder δ
    let PR : R := ⟨Algebra.lmul K A t * P.1,
      by rw [← hδ_eq]; exact (mem_subalgDerSubmodule_iff hAR).mp htR⟩
    let tR := mkR t (mem_nonZeroDivisors_iff_ne_zero.mpr ht0)
    let sR := mkR s₀ hs₀_mem
    refine ⟨D_sub, ⟨PR /ₒ (tR * sR), ?_⟩, rfl⟩
    change e (subalgOreToDiffOpOreAlgHom hAR hRD A⁰ (PR /ₒ (tR * sR))) = D_sub
    rw [subalgOreToDiffOpOreAlgHom_oreDiv]
    let tD := mkD t (mem_nonZeroDivisors_iff_ne_zero.mpr ht0)
    have hnum : Subalgebra.inclusion hRD PR = tD • P := Subtype.ext rfl
    have hden : ∀ hmem, (⟨Subalgebra.inclusion hRD (tR * sR).1, hmem⟩ :
        diffOpSubmonoid K A A⁰) = tD * sD := fun _ ↦ Subtype.ext <| Subtype.ext <| by
      change (Algebra.lmul K A t * Algebra.lmul K A s₀ : Module.End K A) =
        Algebra.lmul K A t * sD.1.1
      rw [← hs₀_eq, coe_diffOpSubalgebraMap_apply]
    rw [hnum, hden _, ← OreLocalization.expand' P sD tD, hPD]

/-- **Lemma 3.2 (`\label{a27Dec19}`)**: 10-way equivalence characterizing when a subalgebra
$A \subseteq R \subseteq \mathcal{D}(A)$ over an essentially finite-type domain $A$ in
characteristic zero is essential in $\mathcal{D}(A)$, with conditions (3) and (4) stated at every
filtration level $i \ge 0$. -/
theorem lemma_a27Dec19_tfae {K A : Type*} [Field K] [CharZero K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.EssFiniteType K A] {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A) :
    let Q := FractionRing A
    List.TFAE [
      Function.Surjective (LinearMap.lTensor Q (subalgLeftSubmodule hAR hRD).subtype),
      Function.Surjective
        (LinearMap.rTensor Q (RightMod.map (subalgRightSubmodule hAR hRD).subtype)),
      ∀ i : ℕ, Module.finrank Q (Q ⊗[A] subalgFiltrationLeft hAR i) =
        Module.finrank Q (Q ⊗[A] diffOpFiltration K A i),
      ∀ i : ℕ, Module.finrank Q (RightMod A (subalgFiltrationRight hAR i) ⊗[A] Q) =
        Module.finrank Q (RightMod A (diffOpFiltrationRight K A i) ⊗[A] Q),
      Module.finrank Q (Q ⊗[A] subalgDerSubmodule hAR) =
        Module.finrank Q (Q ⊗[A] Derivation K A A),
      TauCeti.IsEssential (subalgDerSubmodule hAR),
      TauCeti.IsEssential (subalgFiltrationLeft hAR 1),
      TauCeti.IsEssential (subalgFiltrationRight hAR 1),
      ∃ i : ℕ, 1 ≤ i ∧ TauCeti.IsEssential (subalgFiltrationLeft hAR i),
      ∃ i : ℕ, 1 ≤ i ∧ TauCeti.IsEssential (subalgFiltrationRight hAR i)
    ] := by
  intro Q
  let _ : OreLocalization.OreSet (subalgSubmonoid hAR A⁰) := oreSetSubalgSubmonoid hAR hRD le_rfl
  let _ : OreLocalization.OreSet (diffOpSubmonoid K A A⁰) :=
    oreSetSubalgSubmonoid range_lmul_le_diffOpSubalgebra le_rfl le_rfl
  have htf_filtL : ∀ (i : ℕ) (a : A) (P : diffOpFiltration K A i), a ≠ 0 → a • P = 0 → P = 0 :=
    fun _ a P ha0 h0 ↦ Subtype.ext ((lmul_mul_eq_zero_iff ha0).mp (congrArg Subtype.val h0))
  have htf_filtR : ∀ (i : ℕ) (a : A) (P : diffOpFiltrationRight K A i),
      a ≠ 0 → MulOpposite.op a • P = 0 → P = 0 := fun _ a P ha0 h0 ↦
    Subtype.ext <| Subtype.ext <| (mul_lmul_eq_zero_iff_of_mem_diffOpFiltration ha0
      (mem_diffOpFiltrationRight_iff.mp P.2)).mp (congrArg (fun z ↦ z.1.1) h0)
  have htf_der : ∀ (a : A) (δ : Derivation K A A), a ≠ 0 → a • δ = 0 → δ = 0 := fun a δ ha0 h0 ↦ by
    ext x; exact (mul_eq_zero.mp (show a * δ x = 0 from
      congrArg (fun d : Derivation K A A ↦ d x) h0)).resolve_left ha0
  have hfinL : ∀ i : ℕ, Module.finrank Q (Q ⊗[A] subalgFiltrationLeft hAR i) =
      Module.finrank Q (Q ⊗[A] diffOpFiltration K A i) ↔
      TauCeti.IsEssential (subalgFiltrationLeft hAR i) := fun i ↦
    have _ := moduleFinite_diffOpFiltration (K := K) (A := A) i
    finrank_lTensor_eq_iff_isEssential (htf_filtL i) (subalgFiltrationLeft hAR i)
  have hfinR : ∀ i : ℕ, Module.finrank Q (RightMod A (subalgFiltrationRight hAR i) ⊗[A] Q) =
      Module.finrank Q (RightMod A (diffOpFiltrationRight K A i) ⊗[A] Q) ↔
      TauCeti.IsEssential (subalgFiltrationRight hAR i) := fun i ↦
    have _ := moduleFinite_diffOpFiltrationRight (K := K) (A := A) i
    finrank_rTensor_rightMod_eq_iff_isEssential (htf_filtR i) (subalgFiltrationRight hAR i)
  have hfinDer : Module.finrank Q (Q ⊗[A] subalgDerSubmodule hAR) =
      Module.finrank Q (Q ⊗[A] Derivation K A A) ↔
      TauCeti.IsEssential (subalgDerSubmodule hAR) :=
    have _ := moduleFinite_derivation_of_essFiniteType (K := K) (A := A)
    finrank_lTensor_eq_iff_isEssential htf_der (subalgDerSubmodule hAR)
  tfae_have 1 → 2 := fun h1 ↦ by
    have hclearL := (surjective_lTensor_subtype_iff_exists_smul_mem _).mp h1
    have hsurjOre : Function.Surjective (subalgOreToDiffOpOreAlgHom hAR hRD A⁰) :=
      (surjective_subalgOreToDiffOpOreAlgHom_iff hAR hRD le_rfl).mpr fun P ↦
        let ⟨a, ha0, ham⟩ := hclearL P; ⟨⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha0⟩, ham⟩
    refine (surjective_rTensor_rightMod_iff _).mpr
      ((surjective_lTensor_subtype_iff_exists_smul_mem _).mpr fun P ↦ ?_)
    obtain ⟨s, hs⟩ := exists_op_smul_mem_of_surjective_subalgOreToDiffOpOreAlgHom
      hAR hRD le_rfl hsurjOre P.val
    exact ⟨s.1, mem_nonZeroDivisors_iff_ne_zero.mp s.2,
      (RightMod.mem_submodule_iff _ _).mpr (by rw [RightMod.val_smul]; exact hs)⟩
  tfae_have 2 → 4 := fun h2 i ↦ by
    have h2' := (surjective_lTensor_subtype_iff_exists_smul_mem _).mp
      ((surjective_rTensor_rightMod_iff (subalgRightSubmodule hAR hRD)).mp h2)
    rw [hfinR i, TauCeti.isEssential_iff_forall_exists_smul]
    intro P hP0; obtain ⟨a, ha0, haR⟩ := h2' ⟨P.1⟩
    rw [RightMod.mem_submodule_iff, RightMod.val_smul, mem_subalgRightSubmodule_iff] at haR
    exact ⟨MulOpposite.op a, (mem_subalgFiltrationRight_iff hAR).mpr haR,
      fun h0 ↦ hP0 (htf_filtR i a P ha0 h0)⟩
  tfae_have 4 → 3 := fun h4 i ↦
    (hfinL i).mpr ((isEssential_subalgFiltrationLeft_iff_right hAR i).mpr ((hfinR i).mp (h4 i)))
  tfae_have 3 → 7 := fun h3 ↦ (hfinL 1).mp (h3 1)
  tfae_have 7 → 8 := fun h7 ↦ (isEssential_subalgFiltrationLeft_iff_right hAR 1).mp h7
  tfae_have 8 → 10 := fun h8 ↦ ⟨1, le_rfl, h8⟩
  tfae_have 10 → 9 := fun ⟨i, hi, h10⟩ ↦
    ⟨i, hi, (isEssential_subalgFiltrationLeft_iff_right hAR i).mpr h10⟩
  tfae_have 9 → 6 := fun ⟨i, hi, h9⟩ ↦ by
    let inc : diffOpFiltration K A 1 →ₗ[A] diffOpFiltration K A i :=
      { toFun := fun P ↦ ⟨P.1, TauCeti.differentialOperators_mono hi P.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have heq : (subalgFiltrationLeft hAR i).comap inc = subalgFiltrationLeft hAR 1 :=
      Submodule.ext fun _ ↦ by
        simp only [Submodule.mem_comap, mem_subalgFiltrationLeft_iff]; rfl
    exact (isEssential_subalgDerSubmodule_iff_filtrationOne hAR).mpr (heq ▸ h9.comap inc)
  tfae_have 6 → 5 := hfinDer.mpr
  tfae_have 5 → 6 := hfinDer.mp
  tfae_have 6 → 1 := fun h6 ↦ by
    have hclear := (surjective_subalgOreToDiffOpOreAlgHom_iff hAR hRD le_rfl).mp
      (surjective_subalgOre_of_isEssential_subalgDerSubmodule hAR hRD h6)
    rw [surjective_lTensor_subtype_iff_exists_smul_mem]
    intro P; obtain ⟨s, hs⟩ := hclear P; exact ⟨s.1, mem_nonZeroDivisors_iff_ne_zero.mp s.2, hs⟩
  tfae_finish

end LemmaA27Dec19

end Papers.arxiv_2406_07569
