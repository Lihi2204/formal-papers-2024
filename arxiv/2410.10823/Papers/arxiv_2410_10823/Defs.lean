module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Farukh Mashurov,
   "Mutations of $\mathfrak{perm}$ algebras", arXiv:2410.10823v1,
   https://arxiv.org/abs/2410.10823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_10823/README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Tactic.Ring

/-!
# $(p,q)$-Mutations of Associative and $\mathfrak{perm}$ Algebras

Foundational definitions and low-degree algebraic identities for $(p,q)$-mutations of associative
and $\mathfrak{perm}$ algebras over a commutative ring $R$, corresponding to Section 1 and the
first part of Section 2.1 of Ivan Kaygorodov and Farukh Mashurov, *Mutations of $\mathfrak{perm}$
algebras* (`arXiv:2410.10823v1`).

## Main declarations

- `MutationAlg`: the $(p,q)$-mutation `A_{p,q}` of a non-unital ring `A` with product
  `⟨x, y⟩ = (x * p) * y - (y * q) * x`, together with `NonUnitalNonAssocRing`, `IsScalarTower`,
  and `SMulCommClass` instances.
- `mutation_associator_alt_sum_eq_zero`, `instLieAdmissibleRingMutationAlg`,
  `instLieAdmissibleAlgebraMutationAlg`: Eq. (1), showing that any
  $(p,q)$-mutation of an associative ring or algebra is Lie-admissible.
- `IsPermRing`: typeclass for associative rings satisfying the left-commutative identity
  `a * b * c = b * a * c`, with concrete noncommutative witness `PermThreeDim`.
- `mutation_eq_sub_mul_add_commutator`, `mutation_mul_right`, `mutation_mul_left`,
  `mutation_commutator_right`, `mutation_commutator_left`, `mutation_mutation_right_eq`:
  Eqs. (2) and (3).
- `mutation_left_nested_deg3`, `mutation_right_nested_deg3`, `mutation_deg4_pair`:
  Proposition 1.

## Source correspondence

- `main.tex` (`arXiv:2410.10823v1`):
  - Section 1, Eq. (1) — `MutationAlg`,
    `mutation_associator_alt_sum_eq_zero`, `instLieAdmissibleRingMutationAlg`,
    `instLieAdmissibleAlgebraMutationAlg`
  - Section 1 — `IsPermRing`, `PermThreeDim`
  - Section 2.1, Eq. (2) — `mutation_eq_sub_mul_add_commutator`,
    `mutation_mul_right`, `mutation_mul_left`, `mutation_commutator_right`,
    `mutation_commutator_left`
  - Section 2.1, Eq. (3) — `mutation_mutation_right_eq`
  - Section 2.1, Proposition 1 — `mutation_left_nested_deg3`,
    `mutation_right_nested_deg3`, `mutation_deg4_pair`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10823

universe u

/-! ### 1. $(p,q)$-Mutation Algebra and Lie-Admissibility for Associative Rings -/

/-- The $(p,q)$-mutation `A_{p,q}` of a non-unital non-associative ring `A` with fixed elements
`p, q : A`, equipped with the mutation product `⟨x, y⟩ = (x * p) * y - (y * q) * x`. -/
def MutationAlg {A : Type u} (_p _q : A) : Type u := A

namespace MutationAlg

variable {R A : Type*} {p q : A}

/-- Canonical bijection from `A` to `MutationAlg p q`. -/
def toMutation (p q : A) : A ≃ MutationAlg p q := Equiv.refl A

/-- Canonical bijection from `MutationAlg p q` to `A`. -/
def ofMutation (p q : A) : MutationAlg p q ≃ A := Equiv.refl _

/-- Unwrapping after wrapping into `MutationAlg p q` is the identity. -/
@[simp, grind =] theorem ofMutation_toMutation (a : A) :
    ofMutation p q (toMutation p q a) = a := rfl

/-- Wrapping after unwrapping from `MutationAlg p q` is the identity. -/
@[simp, grind =] theorem toMutation_ofMutation (a : MutationAlg p q) :
    toMutation p q (ofMutation p q a) = a := rfl

/-- Extensionality for `MutationAlg p q` via `ofMutation`. -/
@[ext] theorem ext {a b : MutationAlg p q} (h : ofMutation p q a = ofMutation p q b) :
    a = b := h

instance instNontrivial [Nontrivial A] : Nontrivial (MutationAlg p q) := ‹Nontrivial A›
instance instSubsingleton [Subsingleton A] : Subsingleton (MutationAlg p q) := ‹Subsingleton A›
instance instInhabited [Inhabited A] : Inhabited (MutationAlg p q) := ‹Inhabited A›
instance instAddCommGroup [AddCommGroup A] : AddCommGroup (MutationAlg p q) := ‹AddCommGroup A›
instance instSMul [SMul R A] : SMul R (MutationAlg p q) := ‹SMul R A›
instance instModule [Semiring R] [AddCommGroup A] [Module R A] : Module R (MutationAlg p q) :=
  ‹Module R A›

/-- The $(p,q)$-mutation product `⟨x, y⟩ = (x * p) * y - (y * q) * x`. -/
instance instMul [Sub A] [Mul A] : Mul (MutationAlg p q) :=
  ⟨fun x y ↦ toMutation p q
    ((ofMutation p q x * p) * ofMutation p q y - (ofMutation p q y * q) * ofMutation p q x)⟩

@[simp, grind =] theorem toMutation_zero [AddCommGroup A] :
    toMutation p q (0 : A) = 0 := rfl

@[simp, grind =] theorem ofMutation_zero [AddCommGroup A] :
    ofMutation p q (0 : MutationAlg p q) = 0 := rfl

@[simp, grind =] theorem toMutation_add [AddCommGroup A] (a b : A) :
    toMutation p q (a + b) = toMutation p q a + toMutation p q b := rfl

@[simp, grind =] theorem ofMutation_add [AddCommGroup A] (a b : MutationAlg p q) :
    ofMutation p q (a + b) = ofMutation p q a + ofMutation p q b := rfl

@[simp, grind =] theorem toMutation_neg [AddCommGroup A] (a : A) :
    toMutation p q (-a) = -toMutation p q a := rfl

@[simp, grind =] theorem ofMutation_neg [AddCommGroup A] (a : MutationAlg p q) :
    ofMutation p q (-a) = -ofMutation p q a := rfl

@[simp, grind =] theorem toMutation_sub [AddCommGroup A] (a b : A) :
    toMutation p q (a - b) = toMutation p q a - toMutation p q b := rfl

@[simp, grind =] theorem ofMutation_sub [AddCommGroup A] (a b : MutationAlg p q) :
    ofMutation p q (a - b) = ofMutation p q a - ofMutation p q b := rfl

@[simp, grind =] theorem toMutation_smul [SMul R A] (r : R) (a : A) :
    toMutation p q (r • a) = r • toMutation p q a := rfl

@[simp, grind =] theorem ofMutation_smul [SMul R A] (r : R) (a : MutationAlg p q) :
    ofMutation p q (r • a) = r • ofMutation p q a := rfl

/-- Unwrapping the mutation product `x * y` in `MutationAlg p q`. -/
@[simp, grind =] theorem ofMutation_mul [Sub A] [Mul A] (x y : MutationAlg p q) :
    ofMutation p q (x * y) =
      (ofMutation p q x * p) * ofMutation p q y - (ofMutation p q y * q) * ofMutation p q x := rfl

/-- Wrapping the mutation product `(a * p) * b - (b * q) * a` into `MutationAlg p q`. -/
theorem toMutation_mul [Sub A] [Mul A] (a b : A) :
    toMutation p q a * toMutation p q b = toMutation p q ((a * p) * b - (b * q) * a) := rfl

instance instNonUnitalNonAssocRing [NonUnitalNonAssocRing A] :
    NonUnitalNonAssocRing (MutationAlg p q) where
  left_distrib x y z := by
    apply ext
    simp only [ofMutation_mul, ofMutation_add, mul_add, add_mul]
    abel
  right_distrib x y z := by
    apply ext
    simp only [ofMutation_mul, ofMutation_add, mul_add, add_mul]
    abel
  zero_mul x := by apply ext; simp
  mul_zero x := by apply ext; simp

instance instIsScalarTower [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    IsScalarTower R (MutationAlg p q) (MutationAlg p q) where
  smul_assoc r x y := by
    apply ext
    change ofMutation p q ((r • x) * y) = ofMutation p q (r • (x * y))
    simp only [ofMutation_mul, ofMutation_smul, smul_mul_assoc, mul_smul_comm, smul_sub]

instance instSMulCommClass [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    SMulCommClass R (MutationAlg p q) (MutationAlg p q) where
  smul_comm r x y := by
    apply ext
    change ofMutation p q (r • (x * y)) = ofMutation p q (x * (r • y))
    simp only [ofMutation_mul, ofMutation_smul, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- In any associative ring `A`, the $(p,q)$-mutation `MutationAlg p q` satisfies the alternating
degree-3 associator identity
`∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ • ((x (σ 0) * x (σ 1)) * x (σ 2)) =
 ∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ • (x (σ 0) * (x (σ 1) * x (σ 2)))`. -/
theorem mutation_associator_alt_sum_eq_zero [NonUnitalRing A] (p q : A)
    (x : Fin 3 → MutationAlg p q) :
    (∑ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ • ((x (σ 0) * x (σ 1)) * x (σ 2))) =
    (∑ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ • (x (σ 0) * (x (σ 1) * x (σ 2)))) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
       Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hs1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 := rfl
  have hs2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by decide
  have hs3 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 1 := by decide
  have hs4 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have hs5 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have hs6 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  simp only [Units.smul_def, hs1, hs2, hs3, hs4, hs5, hs6, Units.val_one, Units.val_neg,
    one_zsmul, neg_one_zsmul, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
  apply ext
  simp only [ofMutation_add, ofMutation_sub, ofMutation_neg,
    ofMutation_mul, sub_mul, mul_sub, mul_assoc]
  abel
  rfl

/-- Every $(p,q)$-mutation of an associative ring is a `LieAdmissibleRing`. -/
instance instLieAdmissibleRing [NonUnitalRing A] (p q : A) :
    LieAdmissibleRing (MutationAlg p q) where
  assoc_def x y z := by
    apply ext
    simp only [associator_apply, ofMutation_add, ofMutation_sub, ofMutation_mul,
      sub_mul, mul_sub, mul_assoc]
    abel

/-- Every $(p,q)$-mutation of an associative algebra is a `LieAdmissibleAlgebra`. -/
instance instLieAdmissibleAlgebra [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (p q : A) :
    LieAdmissibleAlgebra R (MutationAlg p q) where
  smul_assoc r x y := smul_assoc r x y
  smul_comm r x y := smul_comm r x y

end MutationAlg

/-! ### 2. $\mathfrak{perm}$ Algebras and Non-Degenerate Witness -/

/-- A $\mathfrak{perm}$ ring is a non-unital associative ring satisfying the left-commutative
identity `a * b * c = b * a * c`. -/
@[ext]
class IsPermRing (A : Type*) [NonUnitalRing A] : Prop where
  /-- Left-commutativity of triple products: `a * b * c = b * a * c`. -/
  mul_left_comm_assoc : ∀ a b c : A, a * b * c = b * a * c

/-- Explicit characterization of `IsPermRing`. -/
@[simp, grind =]
theorem isPermRing_iff (A : Type*) [NonUnitalRing A] :
    IsPermRing A ↔ ∀ a b c : A, a * b * c = b * a * c :=
  ⟨fun h ↦ h.mul_left_comm_assoc, fun h ↦ ⟨h⟩⟩

namespace IsPermRing

variable {A : Type*}

/-- Every commutative non-unital ring is a $\mathfrak{perm}$ ring. -/
theorem of_nonUnitalCommRing [NonUnitalCommRing A] : IsPermRing A where
  mul_left_comm_assoc a b c := by rw [mul_comm a b]

/-- A non-unital subring of a $\mathfrak{perm}$ ring is a $\mathfrak{perm}$ ring. -/
instance instNonUnitalSubring [NonUnitalRing A] [IsPermRing A]
    (S : NonUnitalSubring A) : IsPermRing S where
  mul_left_comm_assoc a b c :=
    Subtype.ext (IsPermRing.mul_left_comm_assoc a.1 b.1 c.1)

/-- Right-associated form of left-commutativity: `a * (b * c) = b * (a * c)`. -/
theorem mul_left_comm_right [NonUnitalRing A] [IsPermRing A] (a b c : A) :
    a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, IsPermRing.mul_left_comm_assoc, mul_assoc]

/-- Commutators annihilate elements on the left: `(a * b - b * a) * c = 0`. -/
theorem commutator_mul_eq_zero [NonUnitalRing A] [IsPermRing A] (a b c : A) :
    (a * b - b * a) * c = 0 := by
  rw [sub_mul, IsPermRing.mul_left_comm_assoc, sub_self]

end IsPermRing

/-- Three-dimensional non-commutative $\mathfrak{perm}$ algebra over a commutative ring `R`,
with product `(x * y) i = (x 0 + 2 * x 1) * y i` on `Fin 3 → R`. -/
def PermThreeDim (R : Type u) : Type u := Fin 3 → R

namespace PermThreeDim

variable {R : Type u}

/-- Extensionality for `PermThreeDim R`. -/
@[ext] theorem ext {x y : PermThreeDim R} (h : ∀ i : Fin 3, x i = y i) : x = y := funext h

instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (PermThreeDim R) :=
  inferInstanceAs (AddCommMonoid (Fin 3 → R))

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (PermThreeDim R) :=
  inferInstanceAs (AddCommGroup (Fin 3 → R))

instance instSMul [Mul R] : SMul R (PermThreeDim R) :=
  ⟨fun r x i ↦ r * x i⟩

instance instModule [Semiring R] : Module R (PermThreeDim R) :=
  inferInstanceAs (Module R (Fin 3 → R))

instance instNontrivial [Nontrivial R] : Nontrivial (PermThreeDim R) :=
  inferInstanceAs (Nontrivial (Fin 3 → R))

/-- Multiplication `(x * y) i = (x 0 + 2 * x 1) * y i` on `PermThreeDim R`. -/
instance instMul [CommRing R] : Mul (PermThreeDim R) :=
  ⟨fun x y i ↦ (x 0 + 2 * x 1) * y i⟩

@[simp] theorem mul_apply [CommRing R] (x y : PermThreeDim R) (i : Fin 3) :
    (x * y) i = (x 0 + 2 * x 1) * y i := rfl

@[simp] theorem add_apply [AddCommGroup R] (x y : PermThreeDim R) (i : Fin 3) :
    (x + y) i = x i + y i := rfl

@[simp] theorem sub_apply [AddCommGroup R] (x y : PermThreeDim R) (i : Fin 3) :
    (x - y) i = x i - y i := rfl

@[simp] theorem neg_apply [AddCommGroup R] (x : PermThreeDim R) (i : Fin 3) :
    (-x) i = -x i := rfl

@[simp] theorem zero_apply [AddCommGroup R] (i : Fin 3) :
    (0 : PermThreeDim R) i = 0 := rfl

@[simp] theorem smul_apply [Mul R] (r : R) (x : PermThreeDim R) (i : Fin 3) :
    (r • x) i = r * x i := rfl

instance instNonUnitalRing [CommRing R] : NonUnitalRing (PermThreeDim R) where
  left_distrib x y z := by ext i; simp only [mul_apply, add_apply]; ring
  right_distrib x y z := by ext i; simp only [mul_apply, add_apply]; ring
  zero_mul x := by ext i; simp
  mul_zero x := by ext i; simp
  mul_assoc x y z := by ext i; simp only [mul_apply]; ring

instance instIsPermRing [CommRing R] : IsPermRing (PermThreeDim R) where
  mul_left_comm_assoc a b c := by ext i; simp only [mul_apply]; ring

instance instIsScalarTower [CommRing R] :
    IsScalarTower R (PermThreeDim R) (PermThreeDim R) where
  smul_assoc r x y := by
    ext i
    change ((r • x) * y) i = (r • (x * y)) i
    simp only [mul_apply, smul_apply]
    ring

instance instSMulCommClass [CommRing R] :
    SMulCommClass R (PermThreeDim R) (PermThreeDim R) where
  smul_comm r x y := by
    ext i
    change (r • (x * y)) i = (x * (r • y)) i
    simp only [mul_apply, smul_apply]
    ring

/-- Standard basis vectors of `PermThreeDim R`. -/
def basisVec [CommRing R] (k : Fin 3) : PermThreeDim R := fun i ↦ if i = k then 1 else 0

@[simp] theorem basisVec_apply [CommRing R] (k i : Fin 3) :
    basisVec (R := R) k i = if i = k then 1 else 0 := rfl

/-- `PermThreeDim R` is noncommutative whenever `R` is nontrivial. -/
theorem not_comm [CommRing R] [Nontrivial R] :
    basisVec (R := R) 0 * basisVec 2 ≠ basisVec 2 * basisVec 0 := by
  intro h
  have h2 := congr_fun h 2
  simp at h2

/-- `PermThreeDim R` has nonzero triple products whenever `R` is nontrivial. -/
theorem triple_ne_zero [CommRing R] [Nontrivial R] :
    (basisVec (R := R) 0 * basisVec 0) * basisVec 2 ≠ 0 := by
  intro h
  have h2 := congr_fun h 2
  simp at h2

end PermThreeDim

/-! ### 3. Mutation Identities in $\mathfrak{perm}$ Algebras (Eqs. 2–3 and Proposition 1) -/

section PermIdentities

open MutationAlg

variable {P : Type*} [NonUnitalRing P] [IsPermRing P]

/-- Mutation product expansion in a $\mathfrak{perm}$ ring:
`⟨a, b⟩ = (p - q) * (a * b) + q * (a * b - b * a)`. -/
theorem mutation_eq_sub_mul_add_commutator (p q a b : P) :
    ofMutation p q (toMutation p q a * toMutation p q b) =
      (p - q) * (a * b) + q * (a * b - b * a) := by
  simp only [ofMutation_mul, ofMutation_toMutation, sub_mul, mul_sub]
  have h1 : a * p * b = p * (a * b) := by
    rw [IsPermRing.mul_left_comm_assoc a p b, mul_assoc]
  have h2 : b * q * a = q * (b * a) := by
    rw [IsPermRing.mul_left_comm_assoc b q a, mul_assoc]
  rw [h1, h2]
  abel

/-- Right factor pulls left out of a mutation product in a $\mathfrak{perm}$ ring:
`⟨a, b * c⟩ = b * ⟨a, c⟩`. -/
theorem mutation_mul_right (p q a b c : P) :
    ofMutation p q (toMutation p q a * toMutation p q (b * c)) =
      b * ofMutation p q (toMutation p q a * toMutation p q c) := by
  simp only [ofMutation_mul, ofMutation_toMutation, mul_sub]
  have h1 : a * p * (b * c) = b * (a * p * c) := IsPermRing.mul_left_comm_right (a * p) b c
  have h2 : b * c * q * a = b * (c * q * a) := by
    rw [mul_assoc b c q, mul_assoc b (c * q) a]
  rw [h1, h2]

/-- Left factor pulls left out of a mutation product in a $\mathfrak{perm}$ ring:
`⟨a * b, c⟩ = a * ⟨b, c⟩`. -/
theorem mutation_mul_left (p q a b c : P) :
    ofMutation p q (toMutation p q (a * b) * toMutation p q c) =
      a * ofMutation p q (toMutation p q b * toMutation p q c) := by
  simp only [ofMutation_mul, ofMutation_toMutation, mul_sub]
  have h1 : a * b * p * c = a * (b * p * c) := by
    rw [mul_assoc a b p, mul_assoc a (b * p) c]
  have h2 : c * q * (a * b) = a * (c * q * b) := IsPermRing.mul_left_comm_right (c * q) a b
  rw [h1, h2]

/-- Mutation product with a right commutator in a $\mathfrak{perm}$ ring:
`⟨a, [b, c]⟩ = p * a * (b * c - c * b)`. -/
theorem mutation_commutator_right (p q a b c : P) :
    ofMutation p q (toMutation p q a * toMutation p q (b * c - c * b)) =
      p * a * (b * c - c * b) := by
  simp only [ofMutation_mul, ofMutation_toMutation]
  rw [IsPermRing.commutator_mul_eq_zero b c q, zero_mul, sub_zero,
    IsPermRing.mul_left_comm_assoc a p]

/-- Mutation product with a left commutator in a $\mathfrak{perm}$ ring:
`⟨[a, b], c⟩ = -(q * c * (a * b - b * a))`. -/
theorem mutation_commutator_left (p q a b c : P) :
    ofMutation p q (toMutation p q (a * b - b * a) * toMutation p q c) =
      -(q * c * (a * b - b * a)) := by
  simp only [ofMutation_mul, ofMutation_toMutation]
  rw [IsPermRing.commutator_mul_eq_zero a b p, zero_mul, zero_sub,
    IsPermRing.mul_left_comm_assoc c q]

/-- Right-nested mutation expansion in a $\mathfrak{perm}$ ring:
`⟨b, ⟨a, c⟩⟩ = a * p * ⟨b, c⟩ - c * q * ⟨b, a⟩`. -/
theorem mutation_mutation_right_eq (p q a b c : P) :
    ofMutation p q (toMutation p q b * (toMutation p q a * toMutation p q c)) =
      a * p * ofMutation p q (toMutation p q b * toMutation p q c) -
        c * q * ofMutation p q (toMutation p q b * toMutation p q a) := by
  rw [toMutation_mul a c, toMutation_sub, mul_sub, ofMutation_sub,
    mutation_mul_right, mutation_mul_right]

/-- Left-nested triple mutation expansion in a $\mathfrak{perm}$ ring:
`⟨⟨x₁, x₂⟩, x₃⟩ = (p - q)^2 * (x₁ * x₂ * x₃) + p * q * (x₁ * [x₂, x₃]) - q^2 * (x₂ * [x₁, x₃])`. -/
theorem mutation_left_nested_deg3 (p q x₁ x₂ x₃ : P) :
    ofMutation p q ((toMutation p q x₁ * toMutation p q x₂) * toMutation p q x₃) =
      (p - q) * (p - q) * (x₁ * x₂ * x₃) +
        p * q * (x₁ * (x₂ * x₃ - x₃ * x₂)) -
        q * q * (x₂ * (x₁ * x₃ - x₃ * x₁)) := by
  have mid : ∀ a b c d : P, a * (b * (c * d)) = a * (c * (b * d)) :=
    fun a b c d ↦ congrArg (a * ·) (IsPermRing.mul_left_comm_right b c d)
  have mid3 : ∀ a b c d e : P, a * (b * (c * (d * e))) = a * (b * (d * (c * e))) :=
    fun a b c d e ↦ congrArg (a * ·) (mid b c d e)
  rw [← toMutation_ofMutation (toMutation p q x₁ * toMutation p q x₂),
    mutation_eq_sub_mul_add_commutator p q x₁ x₂, toMutation_add,
    add_mul, ofMutation_add,
    mutation_mul_left p q (p - q) (x₁ * x₂) x₃,
    mutation_mul_left p q x₁ x₂ x₃,
    mutation_eq_sub_mul_add_commutator p q x₂ x₃,
    mutation_mul_left p q q (x₁ * x₂ - x₂ * x₁) x₃,
    mutation_commutator_left]
  simp only [mul_add, mul_sub, mul_neg, sub_mul, mul_assoc]
  rw [mid p x₁ p (x₂ * x₃),
    mid q x₁ p (x₂ * x₃),
    mid p x₁ q (x₃ * x₂),
    mid q x₁ q (x₃ * x₂),
    mid q q x₃ (x₁ * x₂),
    mid q q x₃ (x₂ * x₁),
    mid q q x₂ (x₁ * x₃),
    mid q q x₂ (x₃ * x₁),
    IsPermRing.mul_left_comm_right q p (x₁ * (x₂ * x₃)),
    mid q x₃ q (x₁ * x₂), mid3 q q x₃ x₁ x₂,
    mid q x₂ q (x₁ * x₃), mid3 q q x₂ x₁ x₃,
    mid q x₃ q (x₂ * x₁), mid3 q q x₃ x₂ x₁,
    ← mid q x₂ q (x₃ * x₁)]
  abel

/-- Right-nested triple mutation expansion in a $\mathfrak{perm}$ ring:
`⟨x₁, ⟨x₂, x₃⟩⟩ = (p - q)^2 * (x₁ * x₂ * x₃) + p * q * (x₁ * [x₂, x₃]) +
  p * q * (x₂ * [x₁, x₃]) - q^2 * (x₂ * [x₁, x₃])`. -/
theorem mutation_right_nested_deg3 (p q x₁ x₂ x₃ : P) :
    ofMutation p q (toMutation p q x₁ * (toMutation p q x₂ * toMutation p q x₃)) =
      (p - q) * (p - q) * (x₁ * x₂ * x₃) +
        p * q * (x₁ * (x₂ * x₃ - x₃ * x₂)) +
        p * q * (x₂ * (x₁ * x₃ - x₃ * x₁)) -
        q * q * (x₂ * (x₁ * x₃ - x₃ * x₁)) := by
  have mid : ∀ a b c d : P, a * (b * (c * d)) = a * (c * (b * d)) :=
    fun a b c d ↦ congrArg (a * ·) (IsPermRing.mul_left_comm_right b c d)
  have mid3 : ∀ a b c d e : P, a * (b * (c * (d * e))) = a * (b * (d * (c * e))) :=
    fun a b c d e ↦ congrArg (a * ·) (mid b c d e)
  rw [← toMutation_ofMutation (toMutation p q x₂ * toMutation p q x₃),
    mutation_eq_sub_mul_add_commutator p q x₂ x₃, toMutation_add,
    mul_add, ofMutation_add,
    mutation_mul_right p q x₁ (p - q) (x₂ * x₃),
    mutation_mul_right p q x₁ x₂ x₃,
    mutation_eq_sub_mul_add_commutator p q x₁ x₃,
    mutation_mul_right p q x₁ q (x₂ * x₃ - x₃ * x₂),
    mutation_commutator_right]
  simp only [mul_add, mul_sub, sub_mul, mul_assoc]
  rw [mid p x₂ p (x₁ * x₃),
    mid q x₂ p (x₁ * x₃),
    mid p x₂ q (x₁ * x₃),
    mid q x₂ q (x₁ * x₃),
    mid p x₂ q (x₃ * x₁),
    mid q x₂ q (x₃ * x₁),
    IsPermRing.mul_left_comm_right q p (x₁ * (x₂ * x₃)),
    IsPermRing.mul_left_comm_right q p (x₁ * (x₃ * x₂)),
    IsPermRing.mul_left_comm_right q p (x₂ * (x₁ * x₃)),
    mid3 p p x₂ x₁ x₃,
    mid3 p q x₂ x₁ x₃,
    mid3 q q x₂ x₁ x₃]
  abel

/-- Paired degree-4 mutation expansion in a $\mathfrak{perm}$ ring:
`⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩ = (p - q)^3 * (x₁ * x₂ * x₃ * x₄) +
  (p - q) * p * q * (x₁ * x₂ * [x₃, x₄]) + (p - q) * p * q * (x₁ * x₃ * [x₂, x₄]) -
  (p - q) * q^2 * (x₂ * x₃ * [x₁, x₄])`. -/
theorem mutation_deg4_pair (p q x₁ x₂ x₃ x₄ : P) :
    ofMutation p q ((toMutation p q x₁ * toMutation p q x₂) *
      (toMutation p q x₃ * toMutation p q x₄)) =
      (p - q) * (p - q) * (p - q) * (x₁ * x₂ * x₃ * x₄) +
        (p - q) * p * q * (x₁ * x₂ * (x₃ * x₄ - x₄ * x₃)) +
        (p - q) * p * q * (x₁ * x₃ * (x₂ * x₄ - x₄ * x₂)) -
        (p - q) * q * q * (x₂ * x₃ * (x₁ * x₄ - x₄ * x₁)) := by
  let b12 := ofMutation p q (toMutation p q x₁ * toMutation p q x₂)
  have hb12 : toMutation p q x₁ * toMutation p q x₂ = toMutation p q b12 := rfl
  rw [hb12, ← toMutation_ofMutation (toMutation p q x₃ * toMutation p q x₄),
    mutation_eq_sub_mul_add_commutator p q x₃ x₄, toMutation_add,
    mul_add, ofMutation_add,
    mutation_mul_right p q b12 (p - q) (x₃ * x₄),
    mutation_mul_right p q b12 x₃ x₄,
    ← hb12,
    mutation_left_nested_deg3 p q x₁ x₂ x₄,
    hb12,
    mutation_mul_right p q b12 q (x₃ * x₄ - x₄ * x₃),
    mutation_commutator_right]
  dsimp only [b12]
  rw [mutation_eq_sub_mul_add_commutator p q x₁ x₂]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
  have pull_x3 : ∀ (u v : P) (z : P),
      u * (x₃ * (v * z)) = u * (v * (x₃ * z)) :=
    fun u v z ↦ congrArg (u * ·) (IsPermRing.mul_left_comm_right x₃ v z)
  have pull_x3_4 : ∀ (u v w a b : P) (z : P),
      u * (x₃ * (v * (w * (a * (b * z))))) = u * (v * (w * (a * (b * (x₃ * z))))) := by
    intro u v w a b z
    rw [pull_x3 u v _, congrArg (u * ·) (pull_x3 v w _),
      congrArg (u * ·) (congrArg (v * ·) (pull_x3 w a _)),
      congrArg (u * ·) (congrArg (v * ·) (congrArg (w * ·) (pull_x3 a b z)))]
  have pull_x3_3 : ∀ (u v w a : P) (z : P),
      u * (x₃ * (v * (w * (a * z)))) = u * (v * (w * (a * (x₃ * z)))) := by
    intro u v w a z
    rw [pull_x3 u v _, congrArg (u * ·) (pull_x3 v w _),
      congrArg (u * ·) (congrArg (v * ·) (pull_x3 w a z))]
  have mid : ∀ a b c d : P, a * (b * (c * d)) = a * (c * (b * d)) :=
    fun a b c d ↦ congrArg (a * ·) (IsPermRing.mul_left_comm_right b c d)
  have mid4 : ∀ a b c d e f : P,
      a * (b * (c * (d * (e * f)))) = a * (b * (c * (e * (d * f)))) :=
    fun a b c d e f ↦ congrArg (a * ·) (congrArg (b * ·) (mid c d e f))
  have mid5 : ∀ a b c d e f g : P,
      a * (b * (c * (d * (e * (f * g))))) = a * (b * (c * (d * (f * (e * g))))) :=
    fun a b c d e f g ↦ congrArg (a * ·) (mid4 b c d e f g)
  rw [pull_x3_4 p p p x₁ x₂ x₄, pull_x3_4 q p p x₁ x₂ x₄,
    pull_x3_4 p q p x₁ x₂ x₄, pull_x3_4 q q p x₁ x₂ x₄,
    pull_x3_4 p p q x₁ x₂ x₄, pull_x3_4 q p q x₁ x₂ x₄,
    pull_x3_4 p q q x₁ x₂ x₄, pull_x3_4 q q q x₁ x₂ x₄,
    pull_x3_3 p p q x₁ (x₄ * x₂), pull_x3_3 q p q x₁ (x₄ * x₂),
    pull_x3_3 p q q x₂ (x₁ * x₄), pull_x3_3 q q q x₂ (x₁ * x₄),
    pull_x3_3 p q q x₂ (x₄ * x₁), pull_x3_3 q q q x₂ (x₄ * x₁),
    IsPermRing.mul_left_comm_right q p (p * _),
    IsPermRing.mul_left_comm_right q p (q * _),
    mid p q p _, mid q q p _,
    mid q p q (x₂ * (x₁ * (x₃ * x₄))),
    mid q p q (x₂ * (x₁ * (x₄ * x₃))),
    mid q p q (x₁ * (x₂ * (x₃ * x₄))),
    mid q p q (x₁ * (x₂ * (x₄ * x₃))),
    mid5 p p q x₁ x₃ x₂ x₄,
    mid5 q p q x₁ x₃ x₂ x₄,
    mid4 q q p x₂ x₁ (x₃ * x₄),
    mid4 q q p x₂ x₁ (x₄ * x₃),
    IsPermRing.mul_left_comm_right q p (p * (x₁ * (x₂ * (x₄ * x₃)))),
    mid p q p (x₁ * (x₂ * (x₄ * x₃))),
    mid q p q (x₁ * (x₂ * (x₃ * x₄)))]
  abel

end PermIdentities

end Papers.arxiv_2410_10823
