module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Nasehpour, "Covering conditions for
   ideals in semirings", arXiv:2411.10725, https://arxiv.org/abs/2411.10725, DOI:
   https://doi.org/10.1142/s0219498826502555. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2411_10725.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Ringoids, Nonassociative Hemirings, and Newman Algebras

This file formalizes Section 1 of Peyman Nasehpour's paper *"Covering conditions for ideals in
semirings"* (`arXiv:2411.10725`) under standard Lean axioms, using canonical `Mathlib` and
`PaperLib` carriers (`Distrib`, `NonUnitalNonAssocSemiring`, `NonAssocSemiring`, `Semifield`,
`AddHom`, `AddMonoidHom`, `BoolSemifield`, `ZMod`).

## Main declarations

* `medialEndAdd`, `medialEndDistrib`, `medialEndMonoid`, `medialEnd_isAddMedial`,
  `endomorphism_ringoid_medial_magma`: endomorphism ringoid of a medial additive magma.
* `medialEndZeroAdd`, `medialEndZeroRingoidWithZero`, `medialEndZeroMonoid`,
  `medialEndZero_isAddMedial`: ringoid with zero of zero-preserving endomorphisms of a medial
  unital additive magma.
* `prodRingoid`, `instRingoidWithZeroPi`, `ringoidDirectSumSet`, `RingoidDirectSum`,
  `instRingoidWithZeroRingoidDirectSum`: direct products and direct sums of ringoids.
* `SemifieldAlgebra`, `SemifieldAlgebra.instNonUnitalNonAssocSemiring`,
  `finitedimensional_hemiring_over_semifield`: finite-dimensional nonassociative hemialgebras over
  semifields defined by structure constants.
* `boolCrossGamma`, `BoolCrossHemiring`, `boolCross_mul_coord_zero`, `boolCross_mul_coord_one`,
  `boolCross_mul_coord_two`, `boolCross_not_assoc`: cross-product NA-hemiring on
  `BoolSemifield^3`.
* `HemiringPoly`, `HemiringPowerSeries`: polynomials and formal power series over NA-hemirings.
* `NewmanAlgebra`, `newman_mul_self`, `newman_mul_zero`, `newman_one_mul`, `newman_zero_mul`,
  `newman_isComplemented`, `newman_add_comm`, `newman_add_assoc`,
  `NewmanAlgebra.toNonAssocSemiring`, `newman_algebras_na_semirings`: complete proof that every
  Newman algebra with `0 ≠ 1` is a complemented, multiplicatively idempotent NA-semiring, with
  positive witnesses `BoolSemifield`, `ZMod 2`, and `BoolSemifield × ZMod 2`.

## Source correspondence

* `main.tex` (`arXiv:2411.10725`), Section 1
  (`\label{sec:ringoids}`, lines 144–237):
  * Proposition `\label{Endomorphismringoidmedialmagma}` (lines 148–156): `medialEndDistrib`,
    `medialEndMonoid`, `medialEnd_isAddMedial`, `endomorphism_ringoid_medial_magma`.
  * Proposition (lines 160–166): `medialEndZeroRingoidWithZero`, `medialEndZeroMonoid`,
    `medialEndZero_isAddMedial`.
  * Proposition (lines 170–172): `prodRingoid`, `instRingoidWithZeroPi`, `ringoidDirectSumSet`,
    `RingoidDirectSum`, `instRingoidWithZeroRingoidDirectSum`.
  * Theorem `\label{finitedimensionalhemiringoversemifield}` (lines 182–190): `SemifieldAlgebra`,
    `finitedimensional_hemiring_over_semifield`.
  * Example `\label{crossproductBooleansemiring}` (lines 192–194): `boolCrossGamma`,
    `BoolCrossHemiring`, `boolCross_not_assoc`.
  * Proposition (lines 198–200): `HemiringPoly`, `HemiringPowerSeries`.
  * Theorem `\label{newmanalgebrasnasemirings}` (lines 218–236): `NewmanAlgebra`,
    `NewmanAlgebra.toNonAssocSemiring`, `newman_algebras_na_semirings`.

## Formalization Notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2411_10725

/-! ### Endomorphism ringoids of medial magmas -/

section MedialEnd

/-- Pointwise addition of magma endomorphisms of a medial additive magma `M`. -/
def medialEndAdd {M : Type*} [Add M] (hM : IsAddMedial M) (f g : AddHom M M) : AddHom M M where
  toFun x := f x + g x
  map_add' x y := by
    rw [map_add, map_add]
    exact (isAddMedial_iff.mp hM) (f x) (f y) (g x) (g y)

/-- Evaluation of `medialEndAdd`. -/
@[simp, grind =]
theorem medialEndAdd_apply {M : Type*} [Add M] (hM : IsAddMedial M) (f g : AddHom M M) (x : M) :
    medialEndAdd hM f g x = f x + g x :=
  (rfl)

/-- The ringoid (`Distrib`) structure on `AddHom M M` for a medial additive magma `M`, with
pointwise addition and composition as multiplication. -/
@[instance_reducible]
def medialEndDistrib {M : Type*} [Add M] (hM : IsAddMedial M) : Distrib (AddHom M M) where
  add := medialEndAdd hM
  mul := AddHom.comp
  left_distrib f g h := by ext x; exact map_add f (g x) (h x)
  right_distrib f g h := by ext x; rfl

/-- Addition in `medialEndDistrib` is `medialEndAdd`. -/
theorem medialEndDistrib_add {M : Type*} [Add M] (hM : IsAddMedial M) :
    (medialEndDistrib hM).add = medialEndAdd hM :=
  (rfl)

/-- Multiplication in `medialEndDistrib` is `AddHom.comp`. -/
theorem medialEndDistrib_mul {M : Type*} [Add M] (hM : IsAddMedial M) :
    (medialEndDistrib hM).mul = AddHom.comp :=
  (rfl)

/-- The monoid structure on `AddHom M M` under composition of endomorphisms. -/
@[instance_reducible]
def medialEndMonoid (M : Type*) [Add M] : Monoid (AddHom M M) where
  mul := AddHom.comp
  one := AddHom.id M
  mul_assoc f g h := by ext x; rfl
  one_mul f := by ext x; rfl
  mul_one f := by ext x; rfl

/-- Multiplication in `medialEndMonoid` is `AddHom.comp`. -/
theorem medialEndMonoid_mul (M : Type*) [Add M] :
    (medialEndMonoid M).mul = AddHom.comp :=
  (rfl)

/-- The identity element of `medialEndMonoid` is `AddHom.id`. -/
theorem medialEndMonoid_one (M : Type*) [Add M] :
    (medialEndMonoid M).one = AddHom.id M :=
  (rfl)

/-- Pointwise addition on `AddHom M M` is medial whenever `M` is medial. -/
theorem medialEnd_isAddMedial {M : Type*} [Add M] (hM : IsAddMedial M) :
    @IsAddMedial (AddHom M M) (medialEndDistrib hM).toAdd :=
  (@isAddMedial_iff (AddHom M M) (medialEndDistrib hM).toAdd).mpr fun f g h k ↦ by
    ext x
    exact (isAddMedial_iff.mp hM) (f x) (g x) (h x) (k x)

/-- For a medial additive magma `M`, `AddHom M M` with pointwise addition and composition is a
ringoid whose additive magma is medial and whose multiplicative structure is a monoid. -/
theorem endomorphism_ringoid_medial_magma {M : Type*} [Add M] (hM : IsAddMedial M) :
    @IsAddMedial (AddHom M M) (medialEndDistrib hM).toAdd ∧
      (∀ f g h : AddHom M M,
        f.comp (medialEndAdd hM g h) = medialEndAdd hM (f.comp g) (f.comp h)) ∧
      (∀ f g h : AddHom M M,
        (medialEndAdd hM f g).comp h = medialEndAdd hM (f.comp h) (g.comp h)) ∧
      (∀ f g h : AddHom M M, (f.comp g).comp h = f.comp (g.comp h)) ∧
      (∀ f : AddHom M M, (AddHom.id M).comp f = f ∧ f.comp (AddHom.id M) = f) :=
  ⟨medialEnd_isAddMedial hM,
   (medialEndDistrib hM).left_distrib,
   (medialEndDistrib hM).right_distrib,
   (medialEndMonoid M).mul_assoc,
   fun f ↦ ⟨(medialEndMonoid M).one_mul f, (medialEndMonoid M).mul_one f⟩⟩

/-- Pointwise addition of zero-preserving endomorphisms of a medial unital additive magma. -/
def medialEndZeroAdd {M : Type*} [AddZeroClass M] (hM : IsAddMedial M) (f g : M →+ M) :
    M →+ M where
  toFun x := f x + g x
  map_zero' := by simp
  map_add' x y := by
    rw [map_add, map_add]
    exact (isAddMedial_iff.mp hM) (f x) (f y) (g x) (g y)

/-- Evaluation of `medialEndZeroAdd`. -/
@[simp, grind =]
theorem medialEndZeroAdd_apply {M : Type*} [AddZeroClass M] (hM : IsAddMedial M) (f g : M →+ M)
    (x : M) : medialEndZeroAdd hM f g x = f x + g x :=
  (rfl)

/-- For a medial unital additive magma `M`, `M →+ M` equipped with pointwise addition,
composition, and the zero endomorphism forms a ringoid with zero. -/
@[instance_reducible]
def medialEndZeroRingoidWithZero {M : Type*} [AddZeroClass M] (hM : IsAddMedial M) :
    RingoidWithZero (M →+ M) where
  add := medialEndZeroAdd hM
  mul := AddMonoidHom.comp
  zero := 0
  left_distrib f g h := by ext x; exact map_add f (g x) (h x)
  right_distrib f g h := by ext x; rfl
  zero_add f := by ext x; exact zero_add (f x)
  add_zero f := by ext x; exact add_zero (f x)
  zero_mul f := by ext x; rfl
  mul_zero f := by ext x; exact map_zero f

/-- Addition in `medialEndZeroRingoidWithZero` is `medialEndZeroAdd`. -/
theorem medialEndZeroRingoidWithZero_add {M : Type*} [AddZeroClass M] (hM : IsAddMedial M) :
    (medialEndZeroRingoidWithZero hM).add = medialEndZeroAdd hM :=
  (rfl)

/-- Multiplication in `medialEndZeroRingoidWithZero` is `AddMonoidHom.comp`. -/
theorem medialEndZeroRingoidWithZero_mul {M : Type*} [AddZeroClass M] (hM : IsAddMedial M) :
    (medialEndZeroRingoidWithZero hM).mul = AddMonoidHom.comp :=
  (rfl)

/-- Zero in `medialEndZeroRingoidWithZero` is the zero endomorphism `0`. -/
theorem medialEndZeroRingoidWithZero_zero {M : Type*} [AddZeroClass M] (hM : IsAddMedial M) :
    (medialEndZeroRingoidWithZero hM).zero = 0 :=
  (rfl)

/-- The monoid structure on `M →+ M` under composition. -/
@[instance_reducible]
def medialEndZeroMonoid (M : Type*) [AddZeroClass M] : Monoid (M →+ M) where
  mul := AddMonoidHom.comp
  one := AddMonoidHom.id M
  mul_assoc f g h := by ext x; rfl
  one_mul f := by ext x; rfl
  mul_one f := by ext x; rfl

/-- Pointwise addition on `M →+ M` is medial whenever `M` is medial. -/
theorem medialEndZero_isAddMedial {M : Type*} [AddZeroClass M] (hM : IsAddMedial M) :
    @IsAddMedial (M →+ M) (medialEndZeroRingoidWithZero hM).toAdd :=
  (@isAddMedial_iff (M →+ M) (medialEndZeroRingoidWithZero hM).toAdd).mpr fun f g h k ↦ by
    ext x
    exact (isAddMedial_iff.mp hM) (f x) (g x) (h x) (k x)

end MedialEnd

/-! ### Direct products and direct sums of ringoids -/

section DirectProductAndSum

/-- The direct product of a family of ringoids equipped with componentwise addition and
multiplication is a ringoid. -/
@[instance_reducible]
def prodRingoid {ι : Type*} (R : ι → Type*) [∀ i, Distrib (R i)] : Distrib (∀ i, R i) :=
  Pi.distrib

/-- The direct product of a family of ringoids with zero is a ringoid with zero. -/
instance instRingoidWithZeroPi {ι : Type*} {R : ι → Type*} [∀ i, RingoidWithZero (R i)] :
    RingoidWithZero (∀ i, R i) where

/-- The subset of `∀ i, R i` consisting of families with finitely many nonzero components. -/
def ringoidDirectSumSet {ι : Type*} (R : ι → Type*) [∀ i, Zero (R i)] : Set (∀ i, R i) :=
  {f : ∀ i, R i | {i : ι | f i ≠ 0}.Finite}

/-- Unfolding lemma for `ringoidDirectSumSet`. -/
theorem ringoidDirectSumSet_def {ι : Type*} (R : ι → Type*) [∀ i, Zero (R i)] :
    ringoidDirectSumSet R = {f : ∀ i, R i | {i : ι | f i ≠ 0}.Finite} :=
  (rfl)

/-- Membership characterization for `ringoidDirectSumSet`. -/
@[simp, grind =]
theorem mem_ringoidDirectSumSet_iff {ι : Type*} {R : ι → Type*} [∀ i, Zero (R i)]
    {f : ∀ i, R i} : f ∈ ringoidDirectSumSet R ↔ {i : ι | f i ≠ 0}.Finite :=
  Iff.rfl

/-- `ringoidDirectSumSet R` is closed under zero, addition, and multiplication in `∀ i, R i`, so
it is a subringoid with zero of the direct product. -/
theorem ringoidDirectSumSet_isSubringoid {ι : Type*} {R : ι → Type*}
    [∀ i, RingoidWithZero (R i)] :
    (0 : ∀ i, R i) ∈ ringoidDirectSumSet R ∧
      (∀ f g : ∀ i, R i, f ∈ ringoidDirectSumSet R → g ∈ ringoidDirectSumSet R →
        f + g ∈ ringoidDirectSumSet R) ∧
      (∀ f g : ∀ i, R i, f ∈ ringoidDirectSumSet R → g ∈ ringoidDirectSumSet R →
        f * g ∈ ringoidDirectSumSet R) := by
  refine ⟨by simp [mem_ringoidDirectSumSet_iff], ?_, ?_⟩
  · intro f g hf hg
    refine mem_ringoidDirectSumSet_iff.mpr
      (((mem_ringoidDirectSumSet_iff.mp hf).union (mem_ringoidDirectSumSet_iff.mp hg)).subset
        fun i hi ↦ ?_)
    by_contra hfg
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hfg
    exact hi (by simp [hfg.1, hfg.2])
  · intro f g hf _
    exact mem_ringoidDirectSumSet_iff.mpr
      ((mem_ringoidDirectSumSet_iff.mp hf).subset fun i hi hfi ↦ hi (by simp [hfi]))

/-- The direct sum `⨁ i, R i` of a family of ringoids with zero, consisting of families in
`∀ i, R i` with finitely many nonzero components. -/
structure RingoidDirectSum {ι : Type*} (R : ι → Type*) [∀ i, RingoidWithZero (R i)] where
  /-- Underlying family of components. -/
  toFun : ∀ i, R i
  /-- Finiteness of the set of nonzero coordinates. -/
  finite_support' : {i : ι | toFun i ≠ 0}.Finite

section RingoidDirectSumAPI

variable {ι : Type*} {R : ι → Type*} [∀ i, RingoidWithZero (R i)]

/-- Dependent function coercion for `RingoidDirectSum`. -/
instance instDFunLikeRingoidDirectSum : DFunLike (RingoidDirectSum R) ι R where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `RingoidDirectSum`. -/
@[ext]
theorem RingoidDirectSum.ext {f g : RingoidDirectSum R} (h : ∀ i, f i = g i) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `RingoidDirectSum.mk`. -/
@[simp]
theorem RingoidDirectSum.mk_apply {f : ∀ i, R i} {hf} (i : ι) :
    RingoidDirectSum.mk f hf i = f i :=
  rfl

/-- Every element of `RingoidDirectSum R` has finitely many nonzero coordinates. -/
theorem RingoidDirectSum.finite_support (f : RingoidDirectSum R) : {i : ι | f i ≠ 0}.Finite :=
  f.finite_support'

/-- Zero element of `RingoidDirectSum R`. -/
instance instZeroRingoidDirectSum : Zero (RingoidDirectSum R) where
  zero := ⟨0, mem_ringoidDirectSumSet_iff.mp ringoidDirectSumSet_isSubringoid.1⟩

/-- Componentwise addition on `RingoidDirectSum R`. -/
instance instAddRingoidDirectSum : Add (RingoidDirectSum R) where
  add f g := ⟨f.toFun + g.toFun, mem_ringoidDirectSumSet_iff.mp
    (ringoidDirectSumSet_isSubringoid.2.1 f.toFun g.toFun
      (mem_ringoidDirectSumSet_iff.mpr f.finite_support')
      (mem_ringoidDirectSumSet_iff.mpr g.finite_support'))⟩

/-- Componentwise multiplication on `RingoidDirectSum R`. -/
instance instMulRingoidDirectSum : Mul (RingoidDirectSum R) where
  mul f g := ⟨f.toFun * g.toFun, mem_ringoidDirectSumSet_iff.mp
    (ringoidDirectSumSet_isSubringoid.2.2 f.toFun g.toFun
      (mem_ringoidDirectSumSet_iff.mpr f.finite_support')
      (mem_ringoidDirectSumSet_iff.mpr g.finite_support'))⟩

/-- Zero evaluation in `RingoidDirectSum`. -/
@[simp, grind =]
theorem RingoidDirectSum.zero_apply (i : ι) : (0 : RingoidDirectSum R) i = 0 :=
  rfl

/-- Addition evaluation in `RingoidDirectSum`. -/
@[simp, grind =]
theorem RingoidDirectSum.add_apply (f g : RingoidDirectSum R) (i : ι) :
    (f + g) i = f i + g i :=
  rfl

/-- Multiplication evaluation in `RingoidDirectSum`. -/
@[simp, grind =]
theorem RingoidDirectSum.mul_apply (f g : RingoidDirectSum R) (i : ι) :
    (f * g) i = f i * g i :=
  rfl

/-- The direct sum `RingoidDirectSum R` of a family of ringoids with zero is a ringoid with
zero. -/
instance instRingoidWithZeroRingoidDirectSum : RingoidWithZero (RingoidDirectSum R) where
  left_distrib f g h := by ext i; exact left_distrib (f i) (g i) (h i)
  right_distrib f g h := by ext i; exact right_distrib (f i) (g i) (h i)
  zero_add f := by ext i; exact zero_add (f i)
  add_zero f := by ext i; exact add_zero (f i)
  zero_mul f := by ext i; exact zero_mul (f i)
  mul_zero f := by ext i; exact mul_zero (f i)

end RingoidDirectSumAPI

end DirectProductAndSum

/-! ### Finite-dimensional nonassociative hemialgebras over semifields -/

section SemifieldAlgebra

/-- The `n`-dimensional nonassociative hemialgebra over `K` determined by structure constants
`γ : Fin n → Fin n → Fin n → K`, with carrier `Fin n → K`, componentwise addition and scalar
multiplication, and bilinear multiplication `(a * b)_k = ∑ i, ∑ j, a_i * b_j * γ i j k`. -/
structure SemifieldAlgebra (K : Type*) (n : ℕ) (γ : Fin n → Fin n → Fin n → K) where
  /-- Coordinate vector in `K^n`. -/
  coords : Fin n → K

namespace SemifieldAlgebra

variable {K : Type*} {n : ℕ} {γ : Fin n → Fin n → Fin n → K}

/-- Extensionality for `SemifieldAlgebra`. -/
@[ext]
theorem ext {a b : SemifieldAlgebra K n γ} (h : ∀ k : Fin n, a.coords k = b.coords k) :
    a = b := by
  cases a; cases b; congr; exact funext h

/-- Zero vector in `SemifieldAlgebra K n γ`. -/
instance instZero [Zero K] : Zero (SemifieldAlgebra K n γ) where
  zero := ⟨0⟩

/-- Componentwise addition in `SemifieldAlgebra K n γ`. -/
instance instAdd [Add K] : Add (SemifieldAlgebra K n γ) where
  add a b := ⟨fun k ↦ a.coords k + b.coords k⟩

/-- Componentwise scalar multiplication in `SemifieldAlgebra K n γ`. -/
instance instSMul [Mul K] : SMul K (SemifieldAlgebra K n γ) where
  smul α a := ⟨fun k ↦ α * a.coords k⟩

/-- Multiplication in `SemifieldAlgebra K n γ` determined by structure constants `γ`. -/
instance instMul [AddCommMonoid K] [Mul K] : Mul (SemifieldAlgebra K n γ) where
  mul a b := ⟨fun k ↦ ∑ i : Fin n, ∑ j : Fin n, a.coords i * b.coords j * γ i j k⟩

/-- Zero coordinate lemma. -/
@[simp, grind =]
theorem zero_coords [Zero K] (k : Fin n) : (0 : SemifieldAlgebra K n γ).coords k = 0 :=
  rfl

/-- Addition coordinate lemma. -/
@[simp, grind =]
theorem add_coords [Add K] (a b : SemifieldAlgebra K n γ) (k : Fin n) :
    (a + b).coords k = a.coords k + b.coords k :=
  rfl

/-- Scalar multiplication coordinate lemma. -/
@[simp, grind =]
theorem smul_coords [Mul K] (α : K) (a : SemifieldAlgebra K n γ) (k : Fin n) :
    (α • a).coords k = α * a.coords k :=
  rfl

/-- Multiplication coordinate lemma. -/
@[simp, grind =]
theorem mul_coords [AddCommMonoid K] [Mul K] (a b : SemifieldAlgebra K n γ) (k : Fin n) :
    (a * b).coords k = ∑ i : Fin n, ∑ j : Fin n, a.coords i * b.coords j * γ i j k :=
  rfl

/-- Additive commutative monoid structure on `SemifieldAlgebra K n γ`. -/
instance instAddCommMonoid [AddCommMonoid K] : AddCommMonoid (SemifieldAlgebra K n γ) where
  add_assoc a b c := by ext k; exact add_assoc (a.coords k) (b.coords k) (c.coords k)
  zero_add a := by ext k; exact zero_add (a.coords k)
  add_zero a := by ext k; exact add_zero (a.coords k)
  add_comm a b := by ext k; exact add_comm (a.coords k) (b.coords k)
  nsmul m a := ⟨fun k ↦ m • a.coords k⟩
  nsmul_zero a := by ext k; exact zero_nsmul (a.coords k)
  nsmul_succ m a := by ext k; exact succ_nsmul (a.coords k) m

/-- Finite-sum coordinate lemma in `SemifieldAlgebra K n γ`. -/
@[simp]
theorem sum_coords {ι : Type*} [AddCommMonoid K] (s : Finset ι)
    (f : ι → SemifieldAlgebra K n γ) (k : Fin n) :
    (∑ i ∈ s, f i).coords k = ∑ i ∈ s, (f i).coords k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Standard basis element `a_i` of `SemifieldAlgebra K n γ` with `1` in coordinate `i` and `0`
elsewhere. -/
def stdBasis (K : Type*) [Zero K] [One K] (n : ℕ) (γ : Fin n → Fin n → Fin n → K) (i : Fin n) :
    SemifieldAlgebra K n γ :=
  ⟨fun k ↦ if k = i then 1 else 0⟩

/-- Coordinate evaluation of `stdBasis`. -/
@[simp, grind =]
theorem stdBasis_coords [Zero K] [One K] (i k : Fin n) :
    (stdBasis K n γ i).coords k = if k = i then 1 else 0 :=
  (rfl)

/-- Every element of `SemifieldAlgebra K n γ` expands uniquely in the standard basis. -/
theorem eq_sum_stdBasis [Semiring K] (a : SemifieldAlgebra K n γ) :
    a = ∑ i : Fin n, a.coords i • stdBasis K n γ i := by
  ext k
  simp [mul_ite]

/-- Basis multiplication coordinates recover the structure constants `γ i j k`. -/
theorem stdBasis_mul_coords [Semiring K] (i j k : Fin n) :
    (stdBasis K n γ i * stdBasis K n γ j).coords k = γ i j k := by
  simp [mul_coords, stdBasis_coords, ite_mul, mul_ite]

/-- Basis multiplication expansion `a_i * a_j = ∑ k, γ i j k • a_k`. -/
theorem stdBasis_mul [Semiring K] (i j : Fin n) :
    stdBasis K n γ i * stdBasis K n γ j = ∑ k : Fin n, γ i j k • stdBasis K n γ k := by
  ext k
  rw [stdBasis_mul_coords]
  simp [mul_ite]

/-- Every `SemifieldAlgebra K n γ` over a commutative semiring (in particular, any semifield) is a
nonassociative hemiring (`NonUnitalNonAssocSemiring`). -/
instance instNonUnitalNonAssocSemiring [CommSemiring K] :
    NonUnitalNonAssocSemiring (SemifieldAlgebra K n γ) where
  left_distrib a b c := by
    ext k; simp only [mul_coords, add_coords, mul_add, add_mul, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext k; simp only [mul_coords, add_coords, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext k; simp [mul_coords]
  mul_zero a := by ext k; simp [mul_coords]

/-- Left scalar compatibility `(α • a) * b = α • (a * b)`. -/
theorem smul_mul_assoc [CommSemiring K] (α : K) (a b : SemifieldAlgebra K n γ) :
    (α • a) * b = α • (a * b) := by
  ext k
  simp only [mul_coords, smul_coords, Finset.mul_sum, mul_assoc]

/-- Right scalar compatibility `a * (α • b) = α • (a * b)`. -/
theorem mul_smul_comm [CommSemiring K] (α : K) (a b : SemifieldAlgebra K n γ) :
    a * (α • b) = α • (a * b) := by
  ext k
  simp only [mul_coords, smul_coords, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, mul_assoc]

end SemifieldAlgebra

/-- For any semifield `K`, dimension `n`, and structure constants `γ`, `SemifieldAlgebra K n γ` is
a nonassociative hemiring whose multiplication satisfies
`(α • a) * b = a * (α • b) = α • (a * b)` for all `α : K` and `a, b`. -/
theorem finitedimensional_hemiring_over_semifield {K : Type*} [Semifield K] (n : ℕ)
    (γ : Fin n → Fin n → Fin n → K) :
    (∀ i j : Fin n,
      SemifieldAlgebra.stdBasis K n γ i * SemifieldAlgebra.stdBasis K n γ j =
        ∑ k : Fin n, γ i j k • SemifieldAlgebra.stdBasis K n γ k) ∧
    (∀ (α : K) (a b : SemifieldAlgebra K n γ),
      (α • a) * b = a * (α • b) ∧ a * (α • b) = α • (a * b)) :=
  ⟨fun i j ↦ SemifieldAlgebra.stdBasis_mul i j,
   fun α a b ↦
     ⟨(SemifieldAlgebra.smul_mul_assoc α a b).trans (SemifieldAlgebra.mul_smul_comm α a b).symm,
      SemifieldAlgebra.mul_smul_comm α a b⟩⟩

end SemifieldAlgebra

/-! ### Cross-product nonassociative hemiring over the Boolean semifield -/

section BoolCross

/-- Structure constants for the cross product on `BoolSemifield^3`. -/
def boolCrossGamma (i j k : Fin 3) : BoolSemifield :=
  if i ≠ j ∧ j ≠ k ∧ k ≠ i then 1 else 0

/-- Unfolding lemma for `boolCrossGamma`. -/
theorem boolCrossGamma_def (i j k : Fin 3) :
    boolCrossGamma i j k = if i ≠ j ∧ j ≠ k ∧ k ≠ i then 1 else 0 :=
  (rfl)

/-- The cross-product nonassociative hemiring on `BoolSemifield^3`. -/
abbrev BoolCrossHemiring : Type :=
  SemifieldAlgebra BoolSemifield 3 boolCrossGamma

/-- First coordinate of the cross product on `BoolSemifield^3`. -/
theorem boolCross_mul_coord_zero (u v : BoolCrossHemiring) :
    (u * v).coords 0 = u.coords 1 * v.coords 2 + u.coords 2 * v.coords 1 := by
  simp [SemifieldAlgebra.mul_coords, Fin.sum_univ_three, boolCrossGamma_def]

/-- Second coordinate of the cross product on `BoolSemifield^3`. -/
theorem boolCross_mul_coord_one (u v : BoolCrossHemiring) :
    (u * v).coords 1 = u.coords 2 * v.coords 0 + u.coords 0 * v.coords 2 := by
  simp [SemifieldAlgebra.mul_coords, Fin.sum_univ_three, boolCrossGamma_def, add_comm]

/-- Third coordinate of the cross product on `BoolSemifield^3`. -/
theorem boolCross_mul_coord_two (u v : BoolCrossHemiring) :
    (u * v).coords 2 = u.coords 0 * v.coords 1 + u.coords 1 * v.coords 0 := by
  simp [SemifieldAlgebra.mul_coords, Fin.sum_univ_three, boolCrossGamma_def]

/-- In `BoolCrossHemiring`, `(e₀ * e₁) * e₁ = e₀` while `e₀ * (e₁ * e₁) = 0`. -/
theorem boolCross_basis_nonassoc :
    let e₀ := SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 0
    let e₁ := SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 1
    let e₂ := SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 2
    e₀ * e₁ = e₂ ∧ e₂ * e₁ = e₀ ∧ e₁ * e₁ = 0 ∧
      (e₀ * e₁) * e₁ = e₀ ∧ e₀ * (e₁ * e₁) = 0 := by
  dsimp only
  have h01 :
      SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 0 *
        SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 1 =
      SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 2 := by
    ext k; rw [SemifieldAlgebra.stdBasis_mul_coords]
    fin_cases k <;> simp [boolCrossGamma_def]
  have h21 :
      SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 2 *
        SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 1 =
      SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 0 := by
    ext k; rw [SemifieldAlgebra.stdBasis_mul_coords]
    fin_cases k <;> simp [boolCrossGamma_def]
  have h11 :
      SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 1 *
        SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 1 = 0 := by
    ext k; rw [SemifieldAlgebra.stdBasis_mul_coords]
    fin_cases k <;> simp [boolCrossGamma_def]
  exact ⟨h01, h21, h11, by rw [h01, h21], by rw [h11, mul_zero]⟩

/-- The cross product on `BoolSemifield^3` is not associative. -/
theorem boolCross_not_assoc :
    ∃ a b c : BoolCrossHemiring, (a * b) * c ≠ a * (b * c) := by
  refine ⟨SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 0,
    SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 1,
    SemifieldAlgebra.stdBasis BoolSemifield 3 boolCrossGamma 1, ?_⟩
  obtain ⟨_, _, _, hL, hR⟩ := boolCross_basis_nonassoc
  rw [hL, hR]
  intro h
  have h0 := congrArg (fun x : BoolCrossHemiring ↦ x.coords 0) h
  simp at h0

end BoolCross

/-! ### Polynomials and formal power series over NA-hemirings -/

section PolyAndPowerSeries

/-- Univariate polynomials over a nonassociative hemiring `H`, represented as finitely supported
coefficient sequences `ℕ →₀ H`. -/
structure HemiringPoly (H : Type*) [NonUnitalNonAssocSemiring H] where
  /-- Coefficient sequence with finite support. -/
  toFinsupp : ℕ →₀ H

namespace HemiringPoly

variable {H : Type*} [NonUnitalNonAssocSemiring H]

/-- The `n`-th coefficient of a polynomial `p : HemiringPoly H`. -/
def coeff (p : HemiringPoly H) (n : ℕ) : H :=
  p.toFinsupp n

/-- Unfolding lemma for `HemiringPoly.coeff`. -/
theorem coeff_def (p : HemiringPoly H) (n : ℕ) : p.coeff n = p.toFinsupp n :=
  (rfl)

/-- Extensionality for `HemiringPoly`. -/
@[ext]
theorem ext {p q : HemiringPoly H} (h : ∀ n : ℕ, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q; congr; exact Finsupp.ext h

/-- Coefficient of `HemiringPoly.mk`. -/
@[simp]
theorem coeff_mk (f : ℕ →₀ H) (n : ℕ) : (HemiringPoly.mk f).coeff n = f n :=
  (rfl)

/-- Zero polynomial in `HemiringPoly H`. -/
instance instZero : Zero (HemiringPoly H) where
  zero := ⟨0⟩

/-- Addition of polynomials in `HemiringPoly H`. -/
noncomputable instance instAdd : Add (HemiringPoly H) where
  add p q := ⟨p.toFinsupp + q.toFinsupp⟩

/-- Additive commutative monoid structure on `HemiringPoly H`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (HemiringPoly H) where
  add_assoc p q r := by ext n; exact add_assoc (p.coeff n) (q.coeff n) (r.coeff n)
  zero_add p := by ext n; exact zero_add (p.coeff n)
  add_zero p := by ext n; exact add_zero (p.coeff n)
  add_comm p q := by ext n; exact add_comm (p.coeff n) (q.coeff n)
  nsmul m p := ⟨m • p.toFinsupp⟩
  nsmul_zero p := by ext n; exact zero_nsmul (p.coeff n)
  nsmul_succ m p := by ext n; exact succ_nsmul (p.coeff n) m

/-- Coefficient of zero in `HemiringPoly H`. -/
@[simp, grind =]
theorem coeff_zero (n : ℕ) : (0 : HemiringPoly H).coeff n = 0 :=
  (rfl)

/-- Coefficient of a sum in `HemiringPoly H`. -/
@[simp, grind =]
theorem coeff_add (p q : HemiringPoly H) (n : ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n :=
  (rfl)

/-- The Cauchy product of two finitely supported sequences over an NA-hemiring has finite
support. -/
theorem cauchy_support_finite (p q : HemiringPoly H) :
    (Function.support fun n : ℕ ↦
      ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * q.coeff x.2).Finite := by
  classical
  refine (((p.toFinsupp.support ×ˢ q.toFinsupp.support).image
    (fun x : ℕ × ℕ ↦ x.1 + x.2)).finite_toSet).subset fun n hn ↦ ?_
  rw [Function.mem_support] at hn
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h1 : x.1 ∈ p.toFinsupp.support :=
    Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by simp [coeff_def, h0])
  have h2 : x.2 ∈ q.toFinsupp.support :=
    Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by simp [coeff_def, h0])
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨x, Finset.mem_product.mpr ⟨h1, h2⟩, Finset.mem_antidiagonal.mp hx⟩)

/-- Cauchy multiplication of polynomials in `HemiringPoly H`. -/
noncomputable instance instMul : Mul (HemiringPoly H) where
  mul p q :=
    ⟨Finsupp.ofSupportFinite
      (fun n : ℕ ↦ ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * q.coeff x.2)
      (cauchy_support_finite p q)⟩

/-- Coefficient of a product in `HemiringPoly H`. -/
@[simp, grind =]
theorem coeff_mul (p q : HemiringPoly H) (n : ℕ) :
    (p * q).coeff n = ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * q.coeff x.2 :=
  (rfl)

/-- The polynomials `HemiringPoly H` over an NA-hemiring `H` form an NA-hemiring. -/
noncomputable instance instNonUnitalNonAssocSemiring :
    NonUnitalNonAssocSemiring (HemiringPoly H) where
  left_distrib p q r := by
    ext n; simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]
  right_distrib p q r := by
    ext n; simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]
  zero_mul p := by ext n; simp [coeff_mul]
  mul_zero p := by ext n; simp [coeff_mul]

end HemiringPoly

/-- Formal power series over a nonassociative hemiring `H`, represented as coefficient sequences
`ℕ → H`. -/
structure HemiringPowerSeries (H : Type*) [NonUnitalNonAssocSemiring H] where
  /-- Sequence of coefficients. -/
  coeff : ℕ → H

namespace HemiringPowerSeries

variable {H : Type*} [NonUnitalNonAssocSemiring H]

/-- Extensionality for `HemiringPowerSeries`. -/
@[ext]
theorem ext {f g : HemiringPowerSeries H} (h : ∀ n : ℕ, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g; congr; exact funext h

/-- Zero power series in `HemiringPowerSeries H`. -/
instance instZero : Zero (HemiringPowerSeries H) where
  zero := ⟨0⟩

/-- Componentwise addition in `HemiringPowerSeries H`. -/
instance instAdd : Add (HemiringPowerSeries H) where
  add f g := ⟨fun n ↦ f.coeff n + g.coeff n⟩

/-- Cauchy multiplication in `HemiringPowerSeries H`. -/
instance instMul : Mul (HemiringPowerSeries H) where
  mul f g := ⟨fun n ↦ ∑ x ∈ Finset.antidiagonal n, f.coeff x.1 * g.coeff x.2⟩

/-- Coefficient of zero in `HemiringPowerSeries H`. -/
@[simp, grind =]
theorem coeff_zero (n : ℕ) : (0 : HemiringPowerSeries H).coeff n = 0 :=
  rfl

/-- Coefficient of a sum in `HemiringPowerSeries H`. -/
@[simp, grind =]
theorem coeff_add (f g : HemiringPowerSeries H) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n :=
  rfl

/-- Coefficient of a product in `HemiringPowerSeries H`. -/
@[simp, grind =]
theorem coeff_mul (f g : HemiringPowerSeries H) (n : ℕ) :
    (f * g).coeff n = ∑ x ∈ Finset.antidiagonal n, f.coeff x.1 * g.coeff x.2 :=
  rfl

/-- Additive commutative monoid structure on `HemiringPowerSeries H`. -/
instance instAddCommMonoid : AddCommMonoid (HemiringPowerSeries H) where
  add_assoc f g h := by ext n; exact add_assoc (f.coeff n) (g.coeff n) (h.coeff n)
  zero_add f := by ext n; exact zero_add (f.coeff n)
  add_zero f := by ext n; exact add_zero (f.coeff n)
  add_comm f g := by ext n; exact add_comm (f.coeff n) (g.coeff n)
  nsmul m f := ⟨fun n ↦ m • f.coeff n⟩
  nsmul_zero f := by ext n; exact zero_nsmul (f.coeff n)
  nsmul_succ m f := by ext n; exact succ_nsmul (f.coeff n) m

/-- Formal power series `HemiringPowerSeries H` over an NA-hemiring `H` form an NA-hemiring. -/
instance instNonUnitalNonAssocSemiring :
    NonUnitalNonAssocSemiring (HemiringPowerSeries H) where
  left_distrib f g h := by
    ext n; simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext n; simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]
  zero_mul f := by ext n; simp [coeff_mul]
  mul_zero f := by ext n; simp [coeff_mul]

end HemiringPowerSeries

end PolyAndPowerSeries

/-! ### Newman algebras as complemented multiplicatively idempotent NA-semirings -/

/-- A Newman algebra is an algebraic system `(N, +, ·, 0, 1)` such that `(N, +, 0)` is a unital
magma, `1` is a right multiplicative identity, multiplication distributes on both sides over
addition, and every element `a` admits a complement `a'` satisfying `a * a' = 0` and
`a + a' = 1`. -/
class NewmanAlgebra (N : Type*) extends AddZeroClass N, Distrib N, One N where
  /-- Right multiplicative identity `a * 1 = a`. -/
  mul_one : ∀ a : N, a * 1 = a
  /-- Existence of a right complement `a'` with `a * a' = 0` and `a + a' = 1`. -/
  exists_complement : ∀ a : N, ∃ a' : N, a * a' = 0 ∧ a + a' = 1

section NewmanTheory

variable {S : Type*} [NewmanAlgebra S]

/-- Every element of a Newman algebra is multiplicatively idempotent: `a * a = a`. -/
theorem newman_mul_self (a : S) : a * a = a := by
  obtain ⟨a', hm, ha⟩ := NewmanAlgebra.exists_complement a
  rw [← add_zero (a * a), ← hm, ← left_distrib, ha, NewmanAlgebra.mul_one]

/-- Every Newman algebra is multiplicatively idempotent. -/
theorem newman_isMulIdempotent : IsMulIdempotent S :=
  isMulIdempotent_iff.mpr newman_mul_self

/-- Right absorption by zero in a Newman algebra: `a * 0 = 0`. -/
theorem newman_mul_zero (a : S) : a * 0 = 0 := by
  obtain ⟨a', hm, _⟩ := NewmanAlgebra.exists_complement a
  calc a * 0 = a * 0 + a * a' := by rw [hm, add_zero]
    _ = 0 := by rw [← left_distrib, zero_add, hm]

private theorem newman_compl_double_eq {a a' a'' : S}
    (h1 : a * a' = 0) (h2 : a + a' = 1) (h3 : a' * a'' = 0) (h4 : a' + a'' = 1) :
    a'' = a := by
  have haa'' : a * a'' = a := by
    rw [← zero_add (a * a''), ← h1, ← left_distrib, h4, NewmanAlgebra.mul_one]
  have h1a'' : (1 : S) * a'' = a := by
    rw [← h2, right_distrib, haa'', h3, add_zero]
  have hself : (1 : S) * a'' = a'' := by
    rw [← h4, right_distrib, h3, newman_mul_self, zero_add]
  exact hself.symm.trans h1a''

/-- Left multiplicative identity in a Newman algebra: `1 * a = a`. -/
theorem newman_one_mul (a : S) : 1 * a = a := by
  obtain ⟨a', h1, h2⟩ := NewmanAlgebra.exists_complement a
  obtain ⟨a'', h3, h4⟩ := NewmanAlgebra.exists_complement a'
  have heq : a'' = a := newman_compl_double_eq h1 h2 h3 h4
  rw [← h4, right_distrib, heq, ← heq, h3, heq, newman_mul_self, zero_add]

private theorem newman_compl_symm {a a' : S} (h1 : a * a' = 0) (h2 : a + a' = 1) :
    a' * a = 0 ∧ a' + a = 1 := by
  obtain ⟨a'', h3, h4⟩ := NewmanAlgebra.exists_complement a'
  have heq : a'' = a := newman_compl_double_eq h1 h2 h3 h4
  exact ⟨heq ▸ h3, heq ▸ h4⟩

private theorem newman_compl_unique {a a' b : S}
    (h1 : a * a' = 0) (h2 : a + a' = 1) (hb1 : a * b = 0) (hb2 : a + b = 1) : b = a' := by
  have ⟨h1', _⟩ := newman_compl_symm h1 h2
  have hb : b = a' * b := calc
    b = (a + a') * b := by rw [h2, newman_one_mul]
    _ = a' * b := by rw [right_distrib, hb1, zero_add]
  have ha' : a' = a' * b := calc
    a' = a' * (a + b) := by rw [hb2, NewmanAlgebra.mul_one]
    _ = a' * b := by rw [left_distrib, h1', zero_add]
  exact hb.trans ha'.symm

/-- Every Newman algebra is a complemented ringoid: each element has a unique two-sided
complement. -/
theorem newman_isComplemented : IsComplementedRingoid S :=
  isComplementedRingoid_iff.mpr fun a ↦ by
    obtain ⟨a', h1, h2⟩ := NewmanAlgebra.exists_complement a
    obtain ⟨h1', h2'⟩ := newman_compl_symm h1 h2
    exact ⟨a', ⟨h1, h1', h2, h2'⟩, fun b hb ↦ newman_compl_unique h1 h2 hb.1 hb.2.2.1⟩

/-- Left absorption by zero in a Newman algebra: `0 * a = 0`. -/
theorem newman_zero_mul (a : S) : 0 * a = 0 := by
  obtain ⟨a', h1, h2⟩ := NewmanAlgebra.exists_complement a
  obtain ⟨h1', _⟩ := newman_compl_symm h1 h2
  calc 0 * a = 0 * a + a' * a := by rw [h1', add_zero]
    _ = 0 := by rw [← right_distrib, zero_add, h1']

private noncomputable def nCompl (a : S) : S :=
  (NewmanAlgebra.exists_complement a).choose

private theorem nCompl_mul_right (a : S) : a * nCompl a = 0 :=
  (NewmanAlgebra.exists_complement a).choose_spec.1

private theorem nCompl_add_right (a : S) : a + nCompl a = 1 :=
  (NewmanAlgebra.exists_complement a).choose_spec.2

private theorem nCompl_mul_left (a : S) : nCompl a * a = 0 :=
  (newman_compl_symm (nCompl_mul_right a) (nCompl_add_right a)).1

private theorem newman_eq_of_add_eq_zero {x y : S} (h : x + y = 0) : x = y := by
  have hx'y : nCompl x * y = 0 := by
    have := congrArg (nCompl x * ·) h
    rwa [left_distrib, nCompl_mul_left, zero_add, newman_mul_zero] at this
  have hxy' : x * nCompl y = 0 := by
    have := congrArg (· * nCompl y) h
    rwa [right_distrib, nCompl_mul_right, add_zero, newman_zero_mul] at this
  have hx : x = x * y := calc
    x = x * (y + nCompl y) := by rw [nCompl_add_right, NewmanAlgebra.mul_one]
    _ = x * y := by rw [left_distrib, hxy', add_zero]
  have hy : y = x * y := calc
    y = (x + nCompl x) * y := by rw [nCompl_add_right, newman_one_mul]
    _ = x * y := by rw [right_distrib, hx'y, add_zero]
  exact hx.trans hy.symm

/-! #### Central decomposition `1 = c + d` (`c = 1 + 1`, `d = c'`) -/

end NewmanTheory

private def nC (S : Type*) [NewmanAlgebra S] : S := (1 : S) + 1
private noncomputable def nD (S : Type*) [NewmanAlgebra S] : S := nCompl (nC S)

section NewmanTheory

variable {S : Type*} [NewmanAlgebra S]

private theorem nC_mul (x : S) : nC S * x = x + x := by
  change ((1 : S) + 1) * x = x + x; rw [right_distrib, newman_one_mul]

private theorem mul_nC (x : S) : x * nC S = x + x := by
  change x * ((1 : S) + 1) = x + x; rw [left_distrib, NewmanAlgebra.mul_one]

private theorem nC_add_nC : nC S + nC S = nC S := by rw [← nC_mul, newman_mul_self]

private theorem nD_add_nD : nD S + nD S = 0 := by
  rw [← nC_mul]; exact nCompl_mul_right (nC S)

private theorem nC_mul_nD_mul (x : S) : nC S * (nD S * x) = 0 := by
  rw [nC_mul, ← right_distrib, nD_add_nD, newman_zero_mul]

private theorem nD_mul_mul_nC (x : S) : (nD S * x) * nC S = 0 := by
  rw [mul_nC, ← right_distrib, nD_add_nD, newman_zero_mul]

private theorem nD_mul_nC_mul (x : S) : nD S * (nC S * x) = 0 := by
  rw [nC_mul, left_distrib, ← right_distrib, nD_add_nD, newman_zero_mul]

private theorem nC_mul_mul_nD (x : S) : (nC S * x) * nD S = 0 := by
  rw [nC_mul, right_distrib, ← left_distrib, nD_add_nD, newman_mul_zero]

private theorem nC_mul_nC_mul (x : S) : nC S * (nC S * x) = nC S * x := by
  rw [nC_mul, ← right_distrib, nC_add_nC]

private theorem nD_mul_nD_mul (x : S) : nD S * (nD S * x) = nD S * x := by
  rw [← zero_add (nD S * (nD S * x)), ← nC_mul_nD_mul x, ← right_distrib,
    nD, nCompl_add_right, newman_one_mul]

private theorem nD_mul_eq_mul_nD (x : S) : nD S * x = x * nD S := by
  have h1 : (nD S * x) * nD S = nD S * x := by
    rw [← zero_add ((nD S * x) * nD S), ← nD_mul_mul_nC x, ← left_distrib,
      nD, nCompl_add_right, NewmanAlgebra.mul_one]
  rw [← h1, ← zero_add ((nD S * x) * nD S), ← nC_mul_mul_nD x,
    ← right_distrib, ← right_distrib, nD, nCompl_add_right, newman_one_mul]

private theorem nC_mul_mul_left (a b : S) : nC S * (a * b) = (nC S * a) * b := by
  rw [nC_mul, nC_mul, right_distrib]

private theorem nC_mul_mul_right (a b : S) : nC S * (a * b) = a * (nC S * b) := by
  rw [nC_mul, nC_mul, left_distrib]

private theorem nD_mul_mul_left (a b : S) : nD S * (a * b) = (nD S * a) * b := by
  have hsplit : a * b = nC S * (a * b) + (nD S * a) * b := by
    rw [nC_mul_mul_left, ← right_distrib, ← right_distrib, nD, nCompl_add_right, newman_one_mul]
  have hc0 : nC S * ((nD S * a) * b) = 0 := by
    rw [nC_mul_mul_left, nC_mul_nD_mul, newman_zero_mul]
  have hd_fix : nD S * ((nD S * a) * b) = (nD S * a) * b := by
    rw [← zero_add (nD S * ((nD S * a) * b)), ← hc0, ← right_distrib,
      nD, nCompl_add_right, newman_one_mul]
  rw [hsplit, left_distrib, nD_mul_nC_mul, zero_add, hd_fix]

private theorem nD_mul_mul_right (a b : S) : nD S * (a * b) = a * (nD S * b) := by
  have hsplit : a * b = nC S * (a * b) + a * (nD S * b) := by
    rw [nC_mul_mul_right, ← left_distrib, ← right_distrib, nD, nCompl_add_right, newman_one_mul]
  have hc0 : nC S * (a * (nD S * b)) = 0 := by
    rw [nC_mul_mul_right, nC_mul_nD_mul, newman_mul_zero]
  have hd_fix : nD S * (a * (nD S * b)) = a * (nD S * b) := by
    rw [← zero_add (nD S * (a * (nD S * b))), ← hc0, ← right_distrib,
      nD, nCompl_add_right, newman_one_mul]
  rw [hsplit, left_distrib, nD_mul_nC_mul, zero_add, hd_fix]

private theorem newman_eq_of_nC_nD {u v : S} (hc : nC S * u = nC S * v)
    (hd : nD S * u = nD S * v) : u = v := by
  calc u = (nC S + nD S) * u := by rw [nD, nCompl_add_right, newman_one_mul]
    _ = nC S * v + nD S * v := by rw [right_distrib, hc, hd]
    _ = v := by rw [← right_distrib, nD, nCompl_add_right, newman_one_mul]

/-! #### Addition laws on the Boolean part `{x | nC S * x = x}` -/

private theorem nC_part_add_self {x : S} (hx : nC S * x = x) : x + x = x := by
  rw [← nC_mul, hx]

private theorem nC_part_mul_right {x : S} (hx : nC S * x = x) : x * nC S = x := by
  rw [mul_nC, nC_part_add_self hx]

private theorem nC_part_add_mem {x y : S} (hx : nC S * x = x) (hy : nC S * y = y) :
    nC S * (x + y) = x + y := by
  rw [left_distrib, hx, hy]

private theorem nC_part_c_add {x : S} (hx : nC S * x = x) : nC S + x = nC S := by
  let xc : S := nC S * nCompl x
  have hsum : x + xc = nC S := calc
    x + xc = nC S * (x + nCompl x) := by rw [left_distrib, hx]
    _ = nC S := by rw [nCompl_add_right, NewmanAlgebra.mul_one]
  have hmul0 : x * xc = 0 := by
    change x * (nC S * nCompl x) = 0
    rw [← nC_mul_mul_right, nCompl_mul_right, newman_mul_zero]
  have hmem := nC_part_add_mem (newman_mul_self (nC S)) hx
  calc nC S + x = (nC S + x) * (x + xc) := by rw [hsum, nC_part_mul_right hmem]
    _ = x + xc := by
      rw [left_distrib, right_distrib, right_distrib, hx, newman_mul_self,
        nC_part_add_self hx, nC_mul_nC_mul, hmul0, add_zero]
    _ = nC S := hsum

private theorem nC_part_add_c {x : S} (hx : nC S * x = x) : x + nC S = nC S := by
  let xc : S := nC S * nCompl x
  have hsum : x + xc = nC S := calc
    x + xc = nC S * (x + nCompl x) := by rw [left_distrib, hx]
    _ = nC S := by rw [nCompl_add_right, NewmanAlgebra.mul_one]
  have hmul0 : x * xc = 0 := by
    change x * (nC S * nCompl x) = 0
    rw [← nC_mul_mul_right, nCompl_mul_right, newman_mul_zero]
  have hmem := nC_part_add_mem hx (newman_mul_self (nC S))
  calc x + nC S = (x + nC S) * (x + xc) := by rw [hsum, nC_part_mul_right hmem]
    _ = x + xc := by
      rw [left_distrib, right_distrib, right_distrib, newman_mul_self, hx,
        nC_part_add_self hx, hmul0, nC_mul_nC_mul, zero_add]
    _ = nC S := hsum

private theorem nC_part_absorb_rl {x y : S} (hx : nC S * x = x) (hy : nC S * y = y) :
    x + x * y = x := by
  calc x + x * y = x * (nC S + y) := by rw [left_distrib, nC_part_mul_right hx]
    _ = x := by rw [nC_part_c_add hy, nC_part_mul_right hx]

private theorem nC_part_absorb_lr {x y : S} (hx : nC S * x = x) (hy : nC S * y = y) :
    x * y + x = x := by
  calc x * y + x = x * (y + nC S) := by rw [left_distrib, nC_part_mul_right hx]
    _ = x := by rw [nC_part_add_c hy, nC_part_mul_right hx]

private theorem nC_part_absorb_rr {x y : S} (hx : nC S * x = x) (hy : nC S * y = y) :
    x + y * x = x := by
  calc x + y * x = (nC S + y) * x := by rw [right_distrib, hx]
    _ = x := by rw [nC_part_c_add hy, hx]

private theorem nC_part_absorb_ll {x y : S} (hx : nC S * x = x) (hy : nC S * y = y) :
    y * x + x = x := by
  calc y * x + x = (y + nC S) * x := by rw [right_distrib, hx]
    _ = x := by rw [nC_part_add_c hy, hx]

private theorem nC_part_add_comm {x y : S} (hx : nC S * x = x) (hy : nC S * y = y) :
    x + y = y + x := by
  have h1 : (x + y) * (y + x) = y + x := by
    rw [left_distrib, right_distrib, right_distrib, newman_mul_self, newman_mul_self,
      nC_part_absorb_ll hy hx, nC_part_absorb_rr hx hy]
  have h2 : (x + y) * (y + x) = x + y := by
    rw [right_distrib, left_distrib, left_distrib, newman_mul_self, newman_mul_self,
      nC_part_absorb_lr hx hy, nC_part_absorb_rl hy hx]
  exact h2.symm.trans h1

private theorem nC_part_mul_add_right {u v w : S} (hu : nC S * u = u) (hv : nC S * v = v)
    (hw : u * w = u) : u * (v + w) = u := by
  rw [left_distrib, hw, nC_part_absorb_lr hu hv]

private theorem nC_part_mul_add_left {u v w : S} (hu : nC S * u = u) (hv : nC S * v = v)
    (hw : u * w = u) : u * (w + v) = u := by
  rw [left_distrib, hw, nC_part_absorb_rl hu hv]

private theorem nC_part_add_assoc {x y z : S} (hx : nC S * x = x) (hy : nC S * y = y)
    (hz : nC S * z = z) : (x + y) + z = x + (y + z) := by
  let L := (x + y) + z
  let R := x + (y + z)
  have hL : nC S * L = L := nC_part_add_mem (nC_part_add_mem hx hy) hz
  have hR : nC S * R = R := nC_part_add_mem hx (nC_part_add_mem hy hz)
  have hLR : L * R = L := by
    change ((x + y) + z) * R = (x + y) + z
    rw [right_distrib, right_distrib,
      nC_part_mul_add_left hx (nC_part_add_mem hy hz) (newman_mul_self x),
      nC_part_mul_add_right hy hx (nC_part_mul_add_left hy hz (newman_mul_self y)),
      nC_part_mul_add_right hz hx (nC_part_mul_add_right hz hy (newman_mul_self z))]
  have hRL : R * L = R := by
    change (x + (y + z)) * L = x + (y + z)
    rw [right_distrib, right_distrib,
      nC_part_mul_add_left hx hz (nC_part_mul_add_left hx hy (newman_mul_self x)),
      nC_part_mul_add_left hy hz (nC_part_mul_add_right hy hx (newman_mul_self y)),
      nC_part_mul_add_right hz (nC_part_add_mem hx hy) (newman_mul_self z)]
  have h1 : L + R = R := by rw [← hLR]; exact nC_part_absorb_ll hR hL
  have h2 : R + L = L := by rw [← hRL]; exact nC_part_absorb_ll hL hR
  exact h2.symm.trans ((nC_part_add_comm hR hL).trans h1)

/-! #### Addition laws on the characteristic-2 part `{x | nD S * x = x}` -/

private theorem nD_part_add_self {x : S} (hx : nD S * x = x) : x + x = 0 := by
  rw [← nC_mul, ← hx, nC_mul_nD_mul]

private theorem nD_part_mul_right {x : S} (hx : nD S * x = x) : x * nD S = x := by
  rw [← nD_mul_eq_mul_nD, hx]

private theorem nD_part_add_mem {x y : S} (hx : nD S * x = x) (hy : nD S * y = y) :
    nD S * (x + y) = x + y := by
  rw [left_distrib, hx, hy]

private theorem nD_part_mul_mem_left {x y : S} (hx : nD S * x = x) : nD S * (x * y) = x * y := by
  rw [nD_mul_mul_left, hx]

private theorem nD_part_mul_mem_right {x y : S} (hy : nD S * y = y) : nD S * (x * y) = x * y := by
  rw [nD_mul_mul_right, hy]

private noncomputable def nDCompl (x : S) : S := nD S * nCompl x

private theorem nDCompl_mem (x : S) : nD S * nDCompl x = nDCompl x := nD_mul_nD_mul (nCompl x)

private theorem nDCompl_add_right {x : S} (hx : nD S * x = x) : x + nDCompl x = nD S := calc
  x + nDCompl x = nD S * (x + nCompl x) := by rw [left_distrib, hx, nDCompl]
  _ = nD S := by rw [nCompl_add_right, NewmanAlgebra.mul_one]

private theorem nDCompl_mul_right (x : S) : x * nDCompl x = 0 := by
  change x * (nD S * nCompl x) = 0; rw [← nD_mul_mul_right, nCompl_mul_right, newman_mul_zero]

private theorem nDCompl_mul_left (x : S) : nDCompl x * x = 0 := by
  change (nD S * nCompl x) * x = 0; rw [← nD_mul_mul_left, nCompl_mul_left, newman_mul_zero]

private theorem nD_part_d_add {x : S} (hx : nD S * x = x) : nD S + x = nDCompl x := by
  have hmem := nD_part_add_mem (newman_mul_self (nD S)) hx
  calc nD S + x = (nD S + x) * (x + nDCompl x) := by
        rw [nDCompl_add_right hx, nD_part_mul_right hmem]
    _ = nDCompl x := by
      rw [left_distrib, right_distrib, right_distrib, hx, newman_mul_self,
        nD_part_add_self hx, nDCompl_mem, nDCompl_mul_right, add_zero, zero_add]

private theorem nD_part_eq_of_ortho {u v : S} (hu : nD S * u = u) (hv : nD S * v = v)
    (h1 : nDCompl u * v = 0) (h2 : u * nDCompl v = 0) : u = v := by
  have hu' : u = u * v := calc
    u = u * (v + nDCompl v) := by rw [nDCompl_add_right hv, nD_part_mul_right hu]
    _ = u * v := by rw [left_distrib, h2, add_zero]
  have hv' : v = u * v := calc
    v = (u + nDCompl u) * v := by rw [nDCompl_add_right hu, hv]
    _ = u * v := by rw [right_distrib, h1, add_zero]
  exact hu'.trans hv'.symm

private theorem nD_part_add_comm {x y : S} (hx : nD S * x = x) (hy : nD S * y = y) :
    x + y = y + x := by
  let z := x + y
  let w := y + x
  have h1 : nDCompl z * w = 0 := by
    have h0 : nDCompl z * x + nDCompl z * y = 0 := by
      rw [← left_distrib]; exact nDCompl_mul_left z
    change nDCompl z * (y + x) = 0
    rw [left_distrib, newman_eq_of_add_eq_zero h0]
    exact nD_part_add_self (nD_part_mul_mem_right hy)
  have h2 : z * nDCompl w = 0 := by
    have h0 : y * nDCompl w + x * nDCompl w = 0 := by
      rw [← right_distrib]; exact nDCompl_mul_right w
    change (x + y) * nDCompl w = 0
    rw [right_distrib, newman_eq_of_add_eq_zero h0]
    exact nD_part_add_self (nD_part_mul_mem_left hx)
  exact nD_part_eq_of_ortho (nD_part_add_mem hx hy) (nD_part_add_mem hy hx) h1 h2

private theorem nD_part_eq_zero_of_add_eq_right {u v : S} (hu : nD S * u = u) (hv : nD S * v = v)
    (h : u + v = v) : u = 0 := by
  have h1 : u + u * v = u * v := calc
    u + u * v = u * (u + v) := by rw [left_distrib, newman_mul_self]
    _ = u * v := by rw [h]
  have h2 : u + u * v = u * nDCompl v := calc
    u + u * v = u * (nD S + v) := by rw [left_distrib, nD_part_mul_right hu]
    _ = u * nDCompl v := by rw [nD_part_d_add hv]
  calc u = u * (v + nDCompl v) := by rw [nDCompl_add_right hv, nD_part_mul_right hu]
    _ = u * v + u * v := by rw [left_distrib, h2.symm.trans h1]
    _ = 0 := nD_part_add_self (nD_part_mul_mem_left hu)

private theorem nD_part_add_cancel_right {x y : S} (hx : nD S * x = x) (hy : nD S * y = y) :
    (x + y) + y = x := by
  let z := (x + y) + y
  have h1 : nDCompl z * x = 0 := by
    have h0 : (nDCompl z * x + nDCompl z * y) + nDCompl z * y = 0 := by
      rw [← left_distrib, ← left_distrib]; exact nDCompl_mul_left z
    exact nD_part_eq_zero_of_add_eq_right
      (nD_part_mul_mem_right hx) (nD_part_mul_mem_right hy) (newman_eq_of_add_eq_zero h0)
  have h2 : z * nDCompl x = 0 := by
    change ((x + y) + y) * nDCompl x = 0
    rw [right_distrib, right_distrib, nDCompl_mul_right, zero_add]
    exact nD_part_add_self (nD_part_mul_mem_left hy)
  exact nD_part_eq_of_ortho (nD_part_add_mem (nD_part_add_mem hx hy) hy) hx h1 h2

private theorem nD_part_add_assoc {x y z : S} (hx : nD S * x = x) (hy : nD S * y = y)
    (hz : nD S * z = z) : (x + y) + z = x + (y + z) := by
  let L := (x + y) + z
  let R := x + (y + z)
  have h1 : nDCompl L * R = 0 := by
    have h0 : (nDCompl L * x + nDCompl L * y) + nDCompl L * z = 0 := by
      rw [← left_distrib, ← left_distrib]; exact nDCompl_mul_left L
    have hmx := nD_part_mul_mem_right (x := nDCompl L) hx
    have hmy := nD_part_mul_mem_right (x := nDCompl L) hy
    change nDCompl L * (x + (y + z)) = 0
    rw [left_distrib, left_distrib, ← newman_eq_of_add_eq_zero h0,
      nD_part_add_comm hmy (nD_part_add_mem hmx hmy), nD_part_add_cancel_right hmx hmy]
    exact nD_part_add_self hmx
  have h2 : L * nDCompl R = 0 := by
    have h0 : x * nDCompl R + (y * nDCompl R + z * nDCompl R) = 0 := by
      rw [← right_distrib, ← right_distrib]; exact nDCompl_mul_right R
    have hmy := nD_part_mul_mem_left (y := nDCompl R) hy
    have hmz := nD_part_mul_mem_left (y := nDCompl R) hz
    change ((x + y) + z) * nDCompl R = 0
    rw [right_distrib, right_distrib, newman_eq_of_add_eq_zero h0,
      nD_part_add_comm hmy hmz, nD_part_add_cancel_right hmz hmy]
    exact nD_part_add_self hmz
  exact nD_part_eq_of_ortho (nD_part_add_mem (nD_part_add_mem hx hy) hz)
    (nD_part_add_mem hx (nD_part_add_mem hy hz)) h1 h2

/-! #### Commutativity and associativity of addition on the whole Newman algebra -/

/-- Addition in any Newman algebra is commutative. -/
theorem newman_add_comm (a b : S) : a + b = b + a := by
  refine newman_eq_of_nC_nD ?_ ?_
  · rw [left_distrib, left_distrib]; exact nC_part_add_comm (nC_mul_nC_mul a) (nC_mul_nC_mul b)
  · rw [left_distrib, left_distrib]; exact nD_part_add_comm (nD_mul_nD_mul a) (nD_mul_nD_mul b)

/-- Addition in any Newman algebra is associative. -/
theorem newman_add_assoc (a b c : S) : (a + b) + c = a + (b + c) := by
  refine newman_eq_of_nC_nD ?_ ?_
  · rw [left_distrib, left_distrib, left_distrib, left_distrib]
    exact nC_part_add_assoc (nC_mul_nC_mul a) (nC_mul_nC_mul b) (nC_mul_nC_mul c)
  · rw [left_distrib, left_distrib, left_distrib, left_distrib]
    exact nD_part_add_assoc (nD_mul_nD_mul a) (nD_mul_nD_mul b) (nD_mul_nD_mul c)

end NewmanTheory

/-- Every Newman algebra carries the structure of a nonassociative semiring (`NonAssocSemiring`)
whose addition, multiplication, zero, and one coincide with those of the Newman algebra. -/
@[instance_reducible]
def NewmanAlgebra.toNonAssocSemiring (S : Type*) [NewmanAlgebra S] : NonAssocSemiring S where
  add_assoc := newman_add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := newman_add_comm
  nsmul := nsmulRec
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := newman_zero_mul
  mul_zero := newman_mul_zero
  one_mul := newman_one_mul
  mul_one := NewmanAlgebra.mul_one

/-- Addition in `NewmanAlgebra.toNonAssocSemiring` agrees with `NewmanAlgebra`'s addition. -/
theorem NewmanAlgebra.toNonAssocSemiring_add {S : Type*} [NewmanAlgebra S] :
    (NewmanAlgebra.toNonAssocSemiring S).add = (· + ·) :=
  (rfl)

/-- Multiplication in `NewmanAlgebra.toNonAssocSemiring` agrees with `NewmanAlgebra`'s
multiplication. -/
theorem NewmanAlgebra.toNonAssocSemiring_mul {S : Type*} [NewmanAlgebra S] :
    (NewmanAlgebra.toNonAssocSemiring S).mul = (· * ·) :=
  (rfl)

/-- Zero in `NewmanAlgebra.toNonAssocSemiring` agrees with `NewmanAlgebra`'s zero. -/
theorem NewmanAlgebra.toNonAssocSemiring_zero {S : Type*} [NewmanAlgebra S] :
    (NewmanAlgebra.toNonAssocSemiring S).zero = 0 :=
  (rfl)

/-- One in `NewmanAlgebra.toNonAssocSemiring` agrees with `NewmanAlgebra`'s one. -/
theorem NewmanAlgebra.toNonAssocSemiring_one {S : Type*} [NewmanAlgebra S] :
    (NewmanAlgebra.toNonAssocSemiring S).one = 1 :=
  (rfl)

/-- Any Newman algebra `S` with `0 ≠ 1` is a complemented, multiplicatively idempotent
nonassociative semiring (carrying `NewmanAlgebra.toNonAssocSemiring S` and `Nontrivial S`). -/
theorem newman_algebras_na_semirings {S : Type*} [NewmanAlgebra S] (h01 : (0 : S) ≠ 1) :
    Nontrivial S ∧ IsComplementedRingoid S ∧ IsMulIdempotent S ∧
      (∀ a : S, 1 * a = a) ∧ (∀ a : S, 0 * a = 0 ∧ a * 0 = 0) ∧
      (∀ a b : S, a + b = b + a) ∧ (∀ a b c : S, (a + b) + c = a + (b + c)) :=
  ⟨⟨⟨0, 1, h01⟩⟩, newman_isComplemented, newman_isMulIdempotent, newman_one_mul,
   fun a ↦ ⟨newman_zero_mul a, newman_mul_zero a⟩, newman_add_comm, newman_add_assoc⟩

/-! ### Concrete positive witnesses of Newman algebras -/

section NewmanWitnesses

/-- The Boolean semifield `BoolSemifield` is a Newman algebra (with `1 + 1 = 1`). -/
instance instNewmanAlgebraBoolSemifield : NewmanAlgebra BoolSemifield where
  mul_one := mul_one
  exists_complement a := by
    rcases BoolSemifield.eq_zero_or_eq_one a with rfl | rfl
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩

/-- The two-element field `ZMod 2` is a Newman algebra (with `1 + 1 = 0`). -/
instance instNewmanAlgebraZModTwo : NewmanAlgebra (ZMod 2) where
  mul_one := mul_one
  exists_complement a := by
    fin_cases a
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩

/-- The direct product of two Newman algebras is a Newman algebra. -/
instance instNewmanAlgebraProd {A B : Type*} [NewmanAlgebra A] [NewmanAlgebra B] :
    NewmanAlgebra (A × B) where
  left_distrib a b c := Prod.ext (left_distrib a.1 b.1 c.1) (left_distrib a.2 b.2 c.2)
  right_distrib a b c := Prod.ext (right_distrib a.1 b.1 c.1) (right_distrib a.2 b.2 c.2)
  mul_one a := Prod.ext (NewmanAlgebra.mul_one a.1) (NewmanAlgebra.mul_one a.2)
  exists_complement a := by
    obtain ⟨a₁', hm₁, ha₁⟩ := NewmanAlgebra.exists_complement a.1
    obtain ⟨a₂', hm₂, ha₂⟩ := NewmanAlgebra.exists_complement a.2
    exact ⟨(a₁', a₂'), Prod.ext hm₁ hm₂, Prod.ext ha₁ ha₂⟩

/-- `BoolSemifield × ZMod 2` is a nontrivial Newman algebra whose Boolean part (`1 + 1 = (1, 0)`)
and characteristic-2 part (`(1 + 1)' = (0, 1)`) are both nonzero. -/
theorem boolSemifield_prod_zmodTwo_witness :
    (0 : BoolSemifield × ZMod 2) ≠ 1 ∧
      IsComplementedRingoid (BoolSemifield × ZMod 2) ∧
      IsMulIdempotent (BoolSemifield × ZMod 2) :=
  ⟨by intro h; exact zero_ne_one (congrArg Prod.fst h),
   newman_isComplemented, newman_isMulIdempotent⟩

end NewmanWitnesses

end Papers.arxiv_2411_10725
