module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekalign Regasa Ashale, Girum Aklilu Abebe,
   Kolluru Venkateswarlu, "Geometry of Autometrized Lattice Ordered Monoids", arXiv:2402.01907
   (v1, 2024-02-02), https://arxiv.org/abs/2402.01907. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.SymmDiff
public import Papers.arxiv_2402_01907.Defs
public import Papers.arxiv_2402_01907.Triangles

/-!
# DRl-Semigroup Bridge and Boolean Geometry for AL-Monoids

This module formalizes the autometrized DRl-semigroup construction, Swamy's representability
characterization of Axiom (4), Boolean geometry (`BooleanALMonoid`) with the non-existence of
isosceles triangles, and an `ALMonoid` structure-compatibility lemma from
`main.tex` (`arXiv:2402.01907v1`, lines 61, 126–128, and 218)
under standard Lean axioms.

All declarations live strictly inside `namespace Papers.arxiv_2402_01907`.

## Main declarations

* `Papers.arxiv_2402_01907.DRlSemigroup.autometric_inf_add_of_eq`,
  `Papers.arxiv_2402_01907.DRlSemigroup.forall_autometric_sup_inf_eq_zero_iff_of_eq`, and
  `Papers.arxiv_2402_01907.DRlSemigroup.representableAutometrizedAlgebraOfEq`: general
  autometric bridge for commutative `DRlSemigroup`s equipped with `a ⋆ b = dsub a b ⊔ dsub b a`.
* `Papers.arxiv_2402_01907.DRlAutometrized`: equips any `DRlSemigroup A` with
  `a ⋆ b := dsub a b ⊔ dsub b a`, proving it is a `RepresentableAutometrizedAlgebra` satisfying
  Axiom (2), and satisfies Axiom (4) if and only if `DRlSemigroup.IsRepresentable A`.
* `Papers.arxiv_2402_01907.BooleanALMonoid`: equips any `BooleanAlgebra B` with the Boolean
  `ALMonoid` (`0 = ⊥`, `a + b = a ⊔ b`, `a ⋆ b = symmDiff a b`), proving self-cancellation,
  translation bijectivity, and `BooleanALMonoid.not_isIsoscelesTriangle`.
* `Papers.arxiv_2402_01907.alMonoid_agree_sup_inf_zero`: compatibility helper showing any
  `ALMonoid` sharing a lattice's order and autometric shares its `⊔`, `⊓`, and `0`.

## Source correspondence

* `main.tex`, lines 126–128 (Example 2.6): `DRlAutometrized` and
  `DRlAutometrized.instALMonoid`.
* `main.tex`, lines 61 and 218: `BooleanALMonoid` and
  `BooleanALMonoid.not_isIsoscelesTriangle`.

## Formalization Notes

* In `main.tex`, lines 126–128 (Example 2.6), the claim that every
  commutative DRl-semigroup becomes an AL-monoid under `a * b = (a - b) ∨ (b - a)` requires
  Swamy's representability condition `(a - b) ∧ (b - a) ≤ 0` (`DRlSemigroup.IsRepresentable A`).
  Every commutative `DRlSemigroup` forms a `RepresentableAutometrizedAlgebra` satisfying Axiom (2),
  and satisfies Axiom (4) if and only if `DRlSemigroup.IsRepresentable A` holds
  (`DRlAutometrized.forall_autometric_sup_inf_eq_zero_iff_isRepresentable`), which fails for the
  closed-set algebra `ClosedsAutometrized ℝ` (formalized in `ClosedsCounterexample.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2402_01907

/-! ### Autometrized DRl-semigroups and Swamy representability -/

namespace DRlSemigroup

/-- Join-recovery identity `(a ⋆ (a ⊓ b)) + b = a ⊔ b` in any `DRlSemigroup A` equipped with
`a ⋆ b = dsub a b ⊔ dsub b a`. -/
theorem autometric_inf_add_of_eq {A : Type*} [DRlSemigroup A] [HasAutometric A]
    (hstar : ∀ a b : A, a ⋆ b = dsub a b ⊔ dsub b a) (a b : A) :
    (a ⋆ (a ⊓ b)) + b = a ⊔ b := by
  rw [hstar]
  have hle : dsub (a ⊓ b) a ≤ dsub a (a ⊓ b) := calc
    dsub (a ⊓ b) a ≤ dsub a a := dsub_mono_left inf_le_left a
    _ = 0 := dsub_self a
    _ ≤ dsub a b ⊔ 0 := le_sup_right
    _ = dsub a (a ⊓ b) := (dsub_inf_self a b).symm
  rw [sup_eq_left.mpr hle, dsub_inf_self, dsub_sup_zero_add]

/-- Meet-recovery identity `(a ⋆ (a ⊓ b)) + (a ⊓ b) = a` in any `DRlSemigroup A` equipped with
`a ⋆ b = dsub a b ⊔ dsub b a`. -/
theorem autometric_inf_add_inf_of_eq {A : Type*} [DRlSemigroup A] [HasAutometric A]
    (hstar : ∀ a b : A, a ⋆ b = dsub a b ⊔ dsub b a) (a b : A) :
    (a ⋆ (a ⊓ b)) + (a ⊓ b) = a := by
  have h := autometric_inf_add_of_eq hstar a (a ⊓ b)
  rwa [inf_left_idem, sup_inf_self] at h

private theorem autometric_sup_left_eq {A : Type*} [DRlSemigroup A] [HasAutometric A]
    (hstar : ∀ a b : A, a ⋆ b = dsub a b ⊔ dsub b a) (a b : A) :
    a ⋆ (a ⊔ b) = dsub b a ⊔ 0 := by
  rw [hstar]
  have hle : dsub a (a ⊔ b) ≤ dsub (a ⊔ b) a := calc
    dsub a (a ⊔ b) ≤ 0 := dsub_nonpos_of_le le_sup_left
    _ ≤ dsub b a ⊔ 0 := le_sup_right
    _ = dsub (b ⊔ a) a := (dsub_sup_self b a).symm
    _ = dsub (a ⊔ b) a := by rw [sup_comm]
  rw [sup_eq_right.mpr hle, sup_comm a b, dsub_sup_self]

/-- Axiom (4) in a `DRlSemigroup A` equipped with `a ⋆ b = dsub a b ⊔ dsub b a` is equivalent to
Swamy's representability condition `DRlSemigroup.IsRepresentable A`. -/
theorem forall_autometric_sup_inf_eq_zero_iff_of_eq {A : Type*} [DRlSemigroup A] [HasAutometric A]
    (hstar : ∀ a b : A, a ⋆ b = dsub a b ⊔ dsub b a) :
    (∀ a b : A, (a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b)) = 0) ↔ IsRepresentable A := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have hab := h a b
    rw [autometric_sup_left_eq hstar a b, sup_comm a b,
      autometric_sup_left_eq hstar b a, inf_comm] at hab
    exact hab
  · intro h a b
    rw [autometric_sup_left_eq hstar a b, sup_comm a b,
      autometric_sup_left_eq hstar b a, inf_comm]
    exact IsRepresentable.dsub_sup_zero_inf_eq_zero a b

/-- Constructs a `RepresentableAutometrizedAlgebra` on any `DRlSemigroup A` whose autometric
satisfies `a ⋆ b = dsub a b ⊔ dsub b a`. -/
@[instance_reducible]
def representableAutometrizedAlgebraOfEq {A : Type*} [DRlSemigroup A] [HasAutometric A]
    (hstar : ∀ a b : A, a ⋆ b = dsub a b ⊔ dsub b a) :
    RepresentableAutometrizedAlgebra A where
  __ := ‹DRlSemigroup A›
  __ := ‹HasAutometric A›
  autometric_nonneg a b := by rw [hstar]; exact zero_le_dsub_sup_dsub a b
  autometric_eq_zero_iff a b := by
    rw [hstar]
    refine ⟨fun h => ?_, fun h => by subst h; rw [dsub_self, sup_idem]⟩
    exact le_antisymm ((dsub_nonpos_iff a b).mp (le_sup_left.trans h.le))
      ((dsub_nonpos_iff b a).mp (le_sup_right.trans h.le))
  autometric_comm a b := by rw [hstar, hstar, sup_comm]
  autometric_triangle a b c := by
    rw [hstar a b, hstar a c, hstar c b]
    exact sup_le ((dsub_triangle a c b).trans (add_le_add le_sup_left le_sup_left))
      ((dsub_triangle b c a).trans ((add_le_add le_sup_right le_sup_right).trans_eq (add_comm _ _)))
  autometric_zero_of_nonneg a ha := by
    rw [hstar, dsub_zero]; exact sup_eq_left.mpr ((dsub_nonpos_of_le ha).trans ha)
  isContraction_add_left a x y := by
    change (a + x) ⋆ (a + y) ≤ x ⋆ y
    have hstep : ∀ u v : A, dsub (a + u) (a + v) ≤ u ⋆ v := fun u v => by
      rw [dsub_le_iff, hstar u v, add_comm a v, ← add_assoc, add_comm (dsub u v ⊔ dsub v u + v) a]
      exact IsCommLatticeMonoid.add_le_add_left
        ((le_dsub_add u v).trans (IsCommLatticeMonoid.add_le_add_right le_sup_left v)) a
    rw [hstar (a + x) (a + y)]
    refine sup_le (hstep x y) ?_; simpa only [hstar, sup_comm] using hstep y x
  isContraction_sup_left a x y := by
    change (a ⊔ x) ⋆ (a ⊔ y) ≤ x ⋆ y
    have h0 : ∀ u v : A, 0 ≤ u ⋆ v := fun u v => by rw [hstar]; exact zero_le_dsub_sup_dsub u v
    have hstep : ∀ u v : A, dsub (a ⊔ u) (a ⊔ v) ≤ u ⋆ v := fun u v => by
      rw [dsub_le_iff, add_sup]
      refine sup_le ((le_add_of_nonneg_left (h0 u v)).trans le_sup_left) ?_
      have huv : u ≤ (u ⋆ v) + v := by
        rw [hstar]
        exact (le_dsub_add u v).trans (IsCommLatticeMonoid.add_le_add_right le_sup_left v)
      exact huv.trans le_sup_right
    rw [hstar (a ⊔ x) (a ⊔ y)]
    refine sup_le (hstep x y) ?_; simpa only [hstar, sup_comm] using hstep y x
  isContraction_inf_left a x y := by
    change (a ⊓ x) ⋆ (a ⊓ y) ≤ x ⋆ y
    have h0 : ∀ u v : A, 0 ≤ u ⋆ v := fun u v => by rw [hstar]; exact zero_le_dsub_sup_dsub u v
    have hstep : ∀ u v : A, dsub (a ⊓ u) (a ⊓ v) ≤ u ⋆ v := fun u v => by
      rw [dsub_le_iff, add_inf]
      refine le_inf (inf_le_left.trans (le_add_of_nonneg_left (h0 u v))) ?_
      have huv : u ≤ (u ⋆ v) + v := by
        rw [hstar]
        exact (le_dsub_add u v).trans (IsCommLatticeMonoid.add_le_add_right le_sup_left v)
      exact inf_le_right.trans huv
    rw [hstar (a ⊓ x) (a ⊓ y)]
    refine sup_le (hstep x y) ?_; simpa only [hstar, sup_comm] using hstep y x
  isContraction_autometric_left a x y := by
    change (a ⋆ x) ⋆ (a ⋆ y) ≤ x ⋆ y
    have htri : ∀ u v w : A, u ⋆ w ≤ (u ⋆ v) + (v ⋆ w) := fun u v w => by
      rw [hstar u w, hstar u v, hstar v w]
      exact sup_le ((dsub_triangle u v w).trans (add_le_add le_sup_left le_sup_left))
        ((dsub_triangle w v u).trans ((add_le_add le_sup_right le_sup_right).trans_eq
          (add_comm _ _)))
    have hstep : ∀ u v : A, dsub (a ⋆ u) (a ⋆ v) ≤ u ⋆ v := fun u v => by
      rw [dsub_le_iff]
      have hcomm : a ⋆ u ≤ (a ⋆ v) + (v ⋆ u) := htri a v u
      rw [add_comm] at hcomm
      simpa only [hstar u v, hstar v u, sup_comm] using hcomm
    rw [hstar (a ⋆ x) (a ⋆ y)]
    refine sup_le (hstep x y) ?_; simpa only [hstar, sup_comm] using hstep y x

end DRlSemigroup

/-- Wrapper equipping any commutative `DRlSemigroup A` with the symmetric dual-residuation
autometric `a ⋆ b := DRlSemigroup.dsub a b ⊔ DRlSemigroup.dsub b a`. -/
@[ext]
structure DRlAutometrized (A : Type*) where
  /-- Wraps an element of `A` into `DRlAutometrized A`. -/
  ofDRl ::
  /-- Extracts the underlying element of `A` from `DRlAutometrized A`. -/
  toDRl : A

namespace DRlAutometrized

/-- Unwrapping a wrapped element of `DRlAutometrized A` returns the original element. -/
@[simp] theorem toDRl_ofDRl {A : Type*} (x : A) : (ofDRl x).toDRl = x := rfl
/-- Wrapping the underlying element of `a : DRlAutometrized A` recovers `a`. -/
@[simp] theorem ofDRl_toDRl {A : Type*} (a : DRlAutometrized A) : ofDRl a.toDRl = a := rfl

/-- Canonical equivalence between `A` and `DRlAutometrized A`. -/
def equivDRl (A : Type*) : A ≃ DRlAutometrized A where
  toFun := ofDRl
  invFun := toDRl
  left_inv := toDRl_ofDRl
  right_inv := ofDRl_toDRl

/-- Forward evaluation of `equivDRl`. -/
@[simp, grind =] theorem equivDRl_apply {A : Type*} (x : A) : equivDRl A x = ofDRl x := rfl
/-- Inverse evaluation of `equivDRl`. -/
@[simp, grind =] theorem equivDRl_symm_apply {A : Type*} (a : DRlAutometrized A) :
    (equivDRl A).symm a = a.toDRl := rfl

/-- Distributive lattice structure on `DRlAutometrized A` lifted from `DRlSemigroup A`. -/
instance instDistribLattice {A : Type*} [DRlSemigroup A] : DistribLattice (DRlAutometrized A) where
  le a b := a.toDRl ≤ b.toDRl
  lt a b := a.toDRl < b.toDRl
  sup a b := ofDRl (a.toDRl ⊔ b.toDRl)
  inf a b := ofDRl (a.toDRl ⊓ b.toDRl)
  le_refl a := _root_.le_refl a.toDRl
  le_trans _ _ _ := _root_.le_trans
  lt_iff_le_not_ge a b := _root_.lt_iff_le_not_ge (a := a.toDRl) (b := b.toDRl)
  le_antisymm _ _ hab hba := DRlAutometrized.ext (_root_.le_antisymm hab hba)
  le_sup_left a b := _root_.le_sup_left (a := a.toDRl) (b := b.toDRl)
  le_sup_right a b := _root_.le_sup_right (a := a.toDRl) (b := b.toDRl)
  sup_le _ _ _ := _root_.sup_le
  inf_le_left a b := _root_.inf_le_left (a := a.toDRl) (b := b.toDRl)
  inf_le_right a b := _root_.inf_le_right (a := a.toDRl) (b := b.toDRl)
  le_inf _ _ _ := _root_.le_inf
  le_sup_inf a b c := _root_.le_sup_inf (x := a.toDRl) (y := b.toDRl) (z := c.toDRl)

/-- Order comparison on wrapped elements of `DRlAutometrized A`. -/
@[simp, grind =] theorem ofDRl_le_ofDRl {A : Type*} [DRlSemigroup A] {x y : A} :
    ofDRl x ≤ ofDRl y ↔ x ≤ y := Iff.rfl
/-- Order comparison on unwrapped elements of `DRlAutometrized A`. -/
@[simp, grind =] theorem toDRl_le_toDRl {A : Type*} [DRlSemigroup A] {a b : DRlAutometrized A} :
    a.toDRl ≤ b.toDRl ↔ a ≤ b := Iff.rfl
/-- Projection of binary joins on `DRlAutometrized A`. -/
@[simp, grind =] theorem toDRl_sup {A : Type*} [DRlSemigroup A] (a b : DRlAutometrized A) :
    (a ⊔ b).toDRl = a.toDRl ⊔ b.toDRl := rfl
/-- Projection of binary meets on `DRlAutometrized A`. -/
@[simp, grind =] theorem toDRl_inf {A : Type*} [DRlSemigroup A] (a b : DRlAutometrized A) :
    (a ⊓ b).toDRl = a.toDRl ⊓ b.toDRl := rfl

/-- Zero element on `DRlAutometrized A` lifted from `A`. -/
instance instZero {A : Type*} [Zero A] : Zero (DRlAutometrized A) where zero := ofDRl 0
/-- Addition on `DRlAutometrized A` lifted from `A`. -/
instance instAdd {A : Type*} [Add A] : Add (DRlAutometrized A) where
  add a b := ofDRl (a.toDRl + b.toDRl)

/-- Commutative additive monoid structure on `DRlAutometrized A` lifted from `A`. -/
instance instAddCommMonoid {A : Type*} [AddCommMonoid A] :
    AddCommMonoid (DRlAutometrized A) where
  nsmul n a := ofDRl (n • a.toDRl)
  nsmul_zero a := by ext; exact zero_nsmul a.toDRl
  nsmul_succ n a := by ext; exact succ_nsmul a.toDRl n
  add_assoc a b c := by ext; exact add_assoc a.toDRl b.toDRl c.toDRl
  zero_add a := by ext; exact zero_add a.toDRl
  add_zero a := by ext; exact add_zero a.toDRl
  add_comm a b := by ext; exact add_comm a.toDRl b.toDRl

/-- Projection of `0` on `DRlAutometrized A`. -/
@[simp, grind =] theorem toDRl_zero {A : Type*} [Zero A] : (0 : DRlAutometrized A).toDRl = 0 := rfl
/-- Projection of addition on `DRlAutometrized A`. -/
@[simp, grind =] theorem toDRl_add {A : Type*} [Add A] (a b : DRlAutometrized A) :
    (a + b).toDRl = a.toDRl + b.toDRl := rfl

/-- Commutative `DRlSemigroup` structure on `DRlAutometrized A` lifted from `A`. -/
instance instDRlSemigroup {A : Type*} [DRlSemigroup A] : DRlSemigroup (DRlAutometrized A) where
  __ := instAddCommMonoid
  __ := instDistribLattice.toLattice
  add_sup a b c := by ext; exact DRlSemigroup.add_sup a.toDRl b.toDRl c.toDRl
  add_inf a b c := by ext; exact DRlSemigroup.add_inf a.toDRl b.toDRl c.toDRl
  dsub a b := ofDRl (DRlSemigroup.dsub a.toDRl b.toDRl)
  dsub_le_iff a b x := DRlSemigroup.dsub_le_iff a.toDRl b.toDRl x.toDRl
  dsub_sup_zero_add_le a b := DRlSemigroup.dsub_sup_zero_add_le a.toDRl b.toDRl
  zero_le_dsub_self a := DRlSemigroup.zero_le_dsub_self a.toDRl

/-- Projection of dual residuation on `DRlAutometrized A`. -/
@[simp, grind =] theorem toDRl_dsub {A : Type*} [DRlSemigroup A] (a b : DRlAutometrized A) :
    (DRlSemigroup.dsub a b).toDRl = DRlSemigroup.dsub a.toDRl b.toDRl := rfl

/-- Canonical autometric `a ⋆ b := dsub a b ⊔ dsub b a` on `DRlAutometrized A`. -/
instance instHasAutometric {A : Type*} [DRlSemigroup A] : HasAutometric (DRlAutometrized A) where
  autometric a b := DRlSemigroup.dsub a b ⊔ DRlSemigroup.dsub b a

/-- Unfolding formula for the autometric distance on `DRlAutometrized A`. -/
theorem autometric_def {A : Type*} [DRlSemigroup A] (a b : DRlAutometrized A) :
    a ⋆ b = DRlSemigroup.dsub a b ⊔ DRlSemigroup.dsub b a := rfl
/-- Projection of the autometric distance on `DRlAutometrized A`. -/
@[simp, grind =] theorem toDRl_autometric {A : Type*} [DRlSemigroup A] (a b : DRlAutometrized A) :
    (a ⋆ b).toDRl = DRlSemigroup.dsub a.toDRl b.toDRl ⊔ DRlSemigroup.dsub b.toDRl a.toDRl := rfl

/-- Swamy representability transfers from `A` to `DRlAutometrized A`. -/
instance instIsRepresentable {A : Type*} [DRlSemigroup A] [DRlSemigroup.IsRepresentable A] :
    DRlSemigroup.IsRepresentable (DRlAutometrized A) where
  dsub_sup_zero_inf_eq_zero a b := by
    ext; exact DRlSemigroup.IsRepresentable.dsub_sup_zero_inf_eq_zero a.toDRl b.toDRl

/-- Every `DRlSemigroup A` equipped with `a ⋆ b = dsub a b ⊔ dsub b a` is a representable
autometrized algebra. -/
instance instRepresentableAutometrizedAlgebra {A : Type*} [DRlSemigroup A] :
    RepresentableAutometrizedAlgebra (DRlAutometrized A) :=
  DRlSemigroup.representableAutometrizedAlgebraOfEq fun _ _ => rfl

/-- Axiom (2) holds in every `DRlSemigroup A` under `a ⋆ b = dsub a b ⊔ dsub b a`:
`(a ⋆ (a ⊓ b)) + b = a ⊔ b`. -/
theorem autometric_inf_add {A : Type*} [DRlSemigroup A] (a b : DRlAutometrized A) :
    (a ⋆ (a ⊓ b)) + b = a ⊔ b :=
  DRlSemigroup.autometric_inf_add_of_eq (fun _ _ => rfl) a b

/-- Meet-recovery identity `(a ⋆ (a ⊓ b)) + (a ⊓ b) = a` in every `DRlAutometrized A`. -/
theorem autometric_inf_add_inf {A : Type*} [DRlSemigroup A] (a b : DRlAutometrized A) :
    (a ⋆ (a ⊓ b)) + (a ⊓ b) = a :=
  DRlSemigroup.autometric_inf_add_inf_of_eq (fun _ _ => rfl) a b

/-- Axiom (4) holds in `DRlAutometrized A` if and only if `A` satisfies Swamy's representability
condition `DRlSemigroup.IsRepresentable A`. -/
theorem forall_autometric_sup_inf_eq_zero_iff_isRepresentable {A : Type*} [DRlSemigroup A] :
    (∀ a b : DRlAutometrized A, (a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b)) = 0) ↔
      DRlSemigroup.IsRepresentable A := by
  refine (DRlSemigroup.forall_autometric_sup_inf_eq_zero_iff_of_eq
    (A := DRlAutometrized A) fun _ _ => rfl).trans ?_
  constructor
  · intro _
    refine ⟨fun x y => ?_⟩
    exact congrArg toDRl
      (DRlSemigroup.IsRepresentable.dsub_sup_zero_inf_eq_zero (ofDRl x) (ofDRl y))
  · intro _; exact instIsRepresentable

/-- Every representable `DRlSemigroup A` becomes an `ALMonoid` under
`a ⋆ b = dsub a b ⊔ dsub b a`. -/
instance instALMonoid {A : Type*} [DRlSemigroup A] [DRlSemigroup.IsRepresentable A] :
    ALMonoid (DRlAutometrized A) where
  __ := instAddCommMonoid
  __ := instDistribLattice.toLattice
  __ := instHasAutometric
  add_sup := DRlSemigroup.add_sup
  add_inf := DRlSemigroup.add_inf
  autometric_inf_add := autometric_inf_add
  isContraction_add_left := instRepresentableAutometrizedAlgebra.isContraction_add_left
  isContraction_sup_left := instRepresentableAutometrizedAlgebra.isContraction_sup_left
  isContraction_inf_left := instRepresentableAutometrizedAlgebra.isContraction_inf_left
  isContraction_autometric_left :=
    instRepresentableAutometrizedAlgebra.isContraction_autometric_left
  autometric_sup_inf_eq_zero :=
    (forall_autometric_sup_inf_eq_zero_iff_isRepresentable (A := A)).mpr inferInstance

end DRlAutometrized

/-! ### Boolean metric spaces and non-existence of isosceles triangles -/

/-- Wrapper equipping any Boolean algebra `B` with its Boolean `ALMonoid` structure: `0 = ⊥`,
`a + b = a ⊔ b`, and `a ⋆ b = symmDiff a b`. -/
@[ext]
structure BooleanALMonoid (B : Type*) where
  /-- Wraps an element of `B` into `BooleanALMonoid B`. -/
  ofBoolean ::
  /-- Extracts the underlying element of `B` from `BooleanALMonoid B`. -/
  toBoolean : B

namespace BooleanALMonoid

/-- Unwrapping a wrapped element of `BooleanALMonoid B` returns the original element. -/
@[simp] theorem toBoolean_ofBoolean {B : Type*} (x : B) : (ofBoolean x).toBoolean = x := rfl
/-- Wrapping the underlying element of `a : BooleanALMonoid B` recovers `a`. -/
@[simp] theorem ofBoolean_toBoolean {B : Type*} (a : BooleanALMonoid B) :
    ofBoolean a.toBoolean = a := rfl

/-- Canonical equivalence between `B` and `BooleanALMonoid B`. -/
def equivBoolean (B : Type*) : B ≃ BooleanALMonoid B where
  toFun := ofBoolean
  invFun := toBoolean
  left_inv := toBoolean_ofBoolean
  right_inv := ofBoolean_toBoolean

/-- Forward evaluation of `equivBoolean`. -/
@[simp, grind =] theorem equivBoolean_apply {B : Type*} (x : B) :
    equivBoolean B x = ofBoolean x := rfl
/-- Inverse evaluation of `equivBoolean`. -/
@[simp, grind =] theorem equivBoolean_symm_apply {B : Type*} (a : BooleanALMonoid B) :
    (equivBoolean B).symm a = a.toBoolean := rfl

/-- Distributive lattice structure on `BooleanALMonoid B` lifted from `[BooleanAlgebra B]`. -/
instance instDistribLattice {B : Type*} [BooleanAlgebra B] :
    DistribLattice (BooleanALMonoid B) where
  le a b := a.toBoolean ≤ b.toBoolean
  lt a b := a.toBoolean < b.toBoolean
  sup a b := ofBoolean (a.toBoolean ⊔ b.toBoolean)
  inf a b := ofBoolean (a.toBoolean ⊓ b.toBoolean)
  le_refl a := _root_.le_refl a.toBoolean
  le_trans _ _ _ := _root_.le_trans
  lt_iff_le_not_ge a b := _root_.lt_iff_le_not_ge (a := a.toBoolean) (b := b.toBoolean)
  le_antisymm _ _ hab hba := BooleanALMonoid.ext (_root_.le_antisymm hab hba)
  le_sup_left a b := _root_.le_sup_left (a := a.toBoolean) (b := b.toBoolean)
  le_sup_right a b := _root_.le_sup_right (a := a.toBoolean) (b := b.toBoolean)
  sup_le _ _ _ := _root_.sup_le
  inf_le_left a b := _root_.inf_le_left (a := a.toBoolean) (b := b.toBoolean)
  inf_le_right a b := _root_.inf_le_right (a := a.toBoolean) (b := b.toBoolean)
  le_inf _ _ _ := _root_.le_inf
  le_sup_inf a b c := _root_.le_sup_inf (x := a.toBoolean) (y := b.toBoolean) (z := c.toBoolean)

/-- Order comparison on wrapped elements of `BooleanALMonoid B`. -/
@[simp, grind =] theorem ofBoolean_le_ofBoolean {B : Type*} [BooleanAlgebra B] {x y : B} :
    ofBoolean x ≤ ofBoolean y ↔ x ≤ y := Iff.rfl
/-- Order comparison on unwrapped elements of `BooleanALMonoid B`. -/
@[simp, grind =] theorem toBoolean_le_toBoolean {B : Type*} [BooleanAlgebra B]
    {a b : BooleanALMonoid B} : a.toBoolean ≤ b.toBoolean ↔ a ≤ b := Iff.rfl
/-- Projection of binary joins on `BooleanALMonoid B`. -/
@[simp, grind =] theorem toBoolean_sup {B : Type*} [BooleanAlgebra B] (a b : BooleanALMonoid B) :
    (a ⊔ b).toBoolean = a.toBoolean ⊔ b.toBoolean := rfl
/-- Projection of binary meets on `BooleanALMonoid B`. -/
@[simp, grind =] theorem toBoolean_inf {B : Type*} [BooleanAlgebra B] (a b : BooleanALMonoid B) :
    (a ⊓ b).toBoolean = a.toBoolean ⊓ b.toBoolean := rfl

/-- Bottom element on `BooleanALMonoid B` induced from `B`. -/
instance instOrderBot {B : Type*} [BooleanAlgebra B] : OrderBot (BooleanALMonoid B) where
  bot := ofBoolean ⊥
  bot_le a := _root_.bot_le (a := a.toBoolean)

/-- Projection of `⊥` on `BooleanALMonoid B`. -/
@[simp, grind =] theorem toBoolean_bot {B : Type*} [BooleanAlgebra B] :
    (⊥ : BooleanALMonoid B).toBoolean = ⊥ := rfl

/-- Zero element `0 = ⊥` on `BooleanALMonoid B`. -/
instance instZero {B : Type*} [BooleanAlgebra B] : Zero (BooleanALMonoid B) where zero := ⊥
/-- Addition `a + b = a ⊔ b` on `BooleanALMonoid B`. -/
instance instAdd {B : Type*} [BooleanAlgebra B] : Add (BooleanALMonoid B) where add a b := a ⊔ b

/-- Commutative additive monoid structure on `BooleanALMonoid B` with `0 = ⊥` and
`a + b = a ⊔ b`. -/
instance instAddCommMonoid {B : Type*} [BooleanAlgebra B] :
    AddCommMonoid (BooleanALMonoid B) where
  nsmul := nsmulRec
  add_assoc := sup_assoc
  zero_add := bot_sup_eq
  add_zero := sup_bot_eq
  add_comm := sup_comm

/-- In `BooleanALMonoid B`, `0` equals `⊥`. -/
theorem zero_eq_bot {B : Type*} [BooleanAlgebra B] : (0 : BooleanALMonoid B) = ⊥ := rfl
/-- Projection of `0` on `BooleanALMonoid B`. -/
@[simp, grind =] theorem toBoolean_zero {B : Type*} [BooleanAlgebra B] :
    (0 : BooleanALMonoid B).toBoolean = ⊥ := rfl
/-- In `BooleanALMonoid B`, addition equals binary join `a ⊔ b`. -/
theorem add_eq_sup {B : Type*} [BooleanAlgebra B] (a b : BooleanALMonoid B) : a + b = a ⊔ b := rfl
/-- Projection of addition on `BooleanALMonoid B`. -/
@[simp, grind =] theorem toBoolean_add {B : Type*} [BooleanAlgebra B] (a b : BooleanALMonoid B) :
    (a + b).toBoolean = a.toBoolean ⊔ b.toBoolean := rfl

/-- Boolean symmetric-difference autometric `a ⋆ b = symmDiff a b` on `BooleanALMonoid B`. -/
instance instHasAutometric {B : Type*} [BooleanAlgebra B] :
    HasAutometric (BooleanALMonoid B) where
  autometric a b := ofBoolean (symmDiff a.toBoolean b.toBoolean)

/-- Unfolding formula for the Boolean autometric operation. -/
theorem autometric_def {B : Type*} [BooleanAlgebra B] (a b : BooleanALMonoid B) :
    a ⋆ b = ofBoolean (symmDiff a.toBoolean b.toBoolean) := rfl
/-- Projection of the autometric operation on `BooleanALMonoid B`. -/
@[simp, grind =] theorem toBoolean_autometric {B : Type*} [BooleanAlgebra B]
    (a b : BooleanALMonoid B) : (a ⋆ b).toBoolean = symmDiff a.toBoolean b.toBoolean := rfl

/-- Any `BooleanALMonoid B` is a commutative `DRlSemigroup` under `dsub a b = a \ b`. -/
instance instDRlSemigroup {B : Type*} [BooleanAlgebra B] :
    DRlSemigroup (BooleanALMonoid B) where
  __ := instAddCommMonoid
  __ := instDistribLattice.toLattice
  add_sup := sup_sup_distrib_left
  add_inf := sup_inf_left
  dsub a b := ofBoolean (a.toBoolean \ b.toBoolean)
  dsub_le_iff _ _ _ := sdiff_le_iff'
  dsub_sup_zero_add_le a b := by
    change (a.toBoolean \ b.toBoolean ⊔ ⊥) ⊔ b.toBoolean ≤ a.toBoolean ⊔ b.toBoolean
    rw [sup_bot_eq, sdiff_sup_self]
  zero_le_dsub_self _ := _root_.bot_le

/-- Projection of dual residuation on `BooleanALMonoid B`. -/
@[simp, grind =] theorem toBoolean_dsub {B : Type*} [BooleanAlgebra B] (a b : BooleanALMonoid B) :
    (DRlSemigroup.dsub a b).toBoolean = a.toBoolean \ b.toBoolean := rfl

/-- Every `BooleanALMonoid B` is a representable `DRlSemigroup`. -/
instance instIsRepresentable {B : Type*} [BooleanAlgebra B] :
    DRlSemigroup.IsRepresentable (BooleanALMonoid B) where
  dsub_sup_zero_inf_eq_zero a b := by
    ext; change (a.toBoolean \ b.toBoolean ⊔ ⊥) ⊓ (b.toBoolean \ a.toBoolean ⊔ ⊥) = ⊥
    rw [sup_bot_eq, sup_bot_eq, sdiff_inf_sdiff]

/-- Every `BooleanALMonoid B` is a representable autometrized algebra. -/
instance instRepresentableAutometrizedAlgebra {B : Type*} [BooleanAlgebra B] :
    RepresentableAutometrizedAlgebra (BooleanALMonoid B) :=
  DRlSemigroup.representableAutometrizedAlgebraOfEq fun _ _ => rfl

/-- Every Boolean algebra forms an `ALMonoid` under `0 = ⊥`, `a + b = a ⊔ b`, and
`a ⋆ b = symmDiff a b`. -/
instance instALMonoid {B : Type*} [BooleanAlgebra B] : ALMonoid (BooleanALMonoid B) where
  __ := instAddCommMonoid
  __ := instDistribLattice.toLattice
  __ := instHasAutometric
  add_sup := DRlSemigroup.add_sup
  add_inf := DRlSemigroup.add_inf
  autometric_inf_add := DRlSemigroup.autometric_inf_add_of_eq fun _ _ => rfl
  isContraction_add_left := instRepresentableAutometrizedAlgebra.isContraction_add_left
  isContraction_sup_left := instRepresentableAutometrizedAlgebra.isContraction_sup_left
  isContraction_inf_left := instRepresentableAutometrizedAlgebra.isContraction_inf_left
  isContraction_autometric_left :=
    instRepresentableAutometrizedAlgebra.isContraction_autometric_left
  autometric_sup_inf_eq_zero :=
    (DRlSemigroup.forall_autometric_sup_inf_eq_zero_iff_of_eq
      (A := BooleanALMonoid B) fun _ _ => rfl).mpr instIsRepresentable

/-- Right self-cancellation `(a ⋆ b) ⋆ b = a` in any Boolean `ALMonoid`. -/
@[simp, grind =] theorem autometric_cancel_right {B : Type*} [BooleanAlgebra B]
    (a b : BooleanALMonoid B) : (a ⋆ b) ⋆ b = a := by
  ext; exact symmDiff_symmDiff_cancel_right b.toBoolean a.toBoolean

/-- Left self-cancellation `a ⋆ (a ⋆ b) = b` in any Boolean `ALMonoid`. -/
@[simp, grind =] theorem autometric_cancel_left {B : Type*} [BooleanAlgebra B]
    (a b : BooleanALMonoid B) : a ⋆ (a ⋆ b) = b := by
  ext; exact symmDiff_symmDiff_cancel_left a.toBoolean b.toBoolean

/-- Left autometric translation `(a ⋆ ·)` is bijective in any Boolean `ALMonoid`. -/
theorem bijective_autometric_left {B : Type*} [BooleanAlgebra B] (a : BooleanALMonoid B) :
    Function.Bijective (a ⋆ ·) :=
  Function.Involutive.bijective (autometric_cancel_left a)

/-- Right autometric translation `(· ⋆ a)` is bijective in any Boolean `ALMonoid`. -/
theorem bijective_autometric_right {B : Type*} [BooleanAlgebra B] (a : BooleanALMonoid B) :
    Function.Bijective (· ⋆ a) :=
  Function.Involutive.bijective (fun x => autometric_cancel_right x a)

/-- There do not exist any isosceles triangles in any Boolean geometry `BooleanALMonoid B`. -/
theorem not_isIsoscelesTriangle {B : Type*} [BooleanAlgebra B] (a b c : BooleanALMonoid B) :
    ¬ IsIsoscelesTriangle a b c := by
  rintro ⟨htri, h1 | h2 | h3⟩
  · have heq : a = c := by
      calc
        a = (a ⋆ b) ⋆ b := (autometric_cancel_right a b).symm
        _ = (b ⋆ c) ⋆ b := congrArg (· ⋆ b) h1
        _ = (c ⋆ b) ⋆ b := congrArg (· ⋆ b) (ALMonoid.autometric_comm b c)
        _ = c := autometric_cancel_right c b
    exact htri.2.2 heq.symm
  · have heq : b = a := by
      calc
        b = (b ⋆ c) ⋆ c := (autometric_cancel_right b c).symm
        _ = (c ⋆ a) ⋆ c := congrArg (· ⋆ c) h2
        _ = (a ⋆ c) ⋆ c := congrArg (· ⋆ c) (ALMonoid.autometric_comm c a)
        _ = a := autometric_cancel_right a c
    exact htri.1 heq.symm
  · have heq : c = b := by
      calc
        c = (c ⋆ a) ⋆ a := (autometric_cancel_right c a).symm
        _ = (a ⋆ b) ⋆ a := congrArg (· ⋆ a) h3
        _ = (b ⋆ a) ⋆ a := congrArg (· ⋆ a) (ALMonoid.autometric_comm a b)
        _ = b := autometric_cancel_right b a
    exact htri.2.1 heq.symm

/-- Non-degenerate triangle witness on `BooleanALMonoid (Bool × Bool)` inhabiting `IsTriangle`
together with the absence of isosceles triangles. -/
theorem boolProd_isTriangle_not_isIsosceles_witness :
    let a : BooleanALMonoid (Bool × Bool) := ofBoolean (false, false)
    let b : BooleanALMonoid (Bool × Bool) := ofBoolean (true, false)
    let c : BooleanALMonoid (Bool × Bool) := ofBoolean (false, true)
    IsTriangle a b c ∧ ¬ IsIsoscelesTriangle a b c := by
  dsimp only
  have htri : IsTriangle (ofBoolean (false, false)) (ofBoolean (true, false))
      (ofBoolean (false, true)) := by
    rw [isTriangle_iff]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases congrArg toBoolean h
  exact ⟨htri, not_isIsoscelesTriangle _ _ _⟩

end BooleanALMonoid

/-! ### Compatibility helper for `ALMonoid` structures sharing an order and autometric -/

/-- Any `ALMonoid` structure on `X` whose order relation and autometric agree with a given
`Lattice X` and `HasAutometric X` (with `z ⋆ z = z`) agrees with `L`'s binary join, binary
meet, and `z` as zero element. -/
theorem alMonoid_agree_sup_inf_zero {X : Type*} (L : Lattice X) [HasAutometric X]
    (z : X) (hz : z ⋆ z = z) (M : ALMonoid X)
    (hle : ∀ a b : X, @LE.le X M.toLattice.toLE a b ↔ @LE.le X L.toLE a b)
    (hstar : ∀ a b : X, @HasAutometric.autometric X M.toHasAutometric a b = a ⋆ b) :
    (∀ a b : X, @Max.max X M.toLattice.toMax a b = @Max.max X L.toMax a b) ∧
      (∀ a b : X, @Min.min X M.toLattice.toMin a b = @Min.min X L.toMin a b) ∧
      @Zero.zero X M.toZero = z := by
  refine ⟨fun a b => ?_, fun a b => ?_, ?_⟩
  · exact @le_antisymm X L.toPartialOrder _ _
      ((hle _ _).mp (@SemilatticeSup.sup_le X M.toLattice.toSemilatticeSup a b
        (@Max.max X L.toMax a b)
        ((hle _ _).mpr (@SemilatticeSup.le_sup_left X L.toSemilatticeSup a b))
        ((hle _ _).mpr (@SemilatticeSup.le_sup_right X L.toSemilatticeSup a b))))
      (@SemilatticeSup.sup_le X L.toSemilatticeSup a b (@Max.max X M.toLattice.toMax a b)
        ((hle _ _).mp (@SemilatticeSup.le_sup_left X M.toLattice.toSemilatticeSup a b))
        ((hle _ _).mp (@SemilatticeSup.le_sup_right X M.toLattice.toSemilatticeSup a b)))
  · exact @le_antisymm X L.toPartialOrder _ _
      (@SemilatticeInf.le_inf X L.toSemilatticeInf (@Min.min X M.toLattice.toMin a b) a b
        ((hle _ _).mp (@SemilatticeInf.inf_le_left X M.toLattice.toSemilatticeInf a b))
        ((hle _ _).mp (@SemilatticeInf.inf_le_right X M.toLattice.toSemilatticeInf a b)))
      ((hle _ _).mp (@SemilatticeInf.le_inf X M.toLattice.toSemilatticeInf
        (@Min.min X L.toMin a b) a b
        ((hle _ _).mpr (@SemilatticeInf.inf_le_left X L.toSemilatticeInf a b))
        ((hle _ _).mpr (@SemilatticeInf.inf_le_right X L.toSemilatticeInf a b))))
  · have hself := @ALMonoid.autometric_self X M z
    change @HasAutometric.autometric X M.toHasAutometric z z = @Zero.zero X M.toZero at hself
    rw [hstar z z, hz] at hself; exact hself.symm

end Papers.arxiv_2402_01907
