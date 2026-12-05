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

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Algebra.Order.Group.PosPart

/-!
# Preliminary Hierarchy and Core Calculus of Autometrized Lattice-Ordered Monoids

This module formalizes Section 2 (`\section{preliminaries}`, lines 63–152) of Tekalign Regasa
Ashale, Girum Aklilu Abebe, and Kolluru Venkateswarlu, *Geometry of Autometrized Lattice Ordered
Monoids* (`arXiv:2402.01907v1`), together with the foundational algebraic and order calculus of
commutative lattice-ordered monoids, dually residuated lattice-ordered semigroups, and
autometrized lattice-ordered monoids (`ALMonoid`) under standard Lean axioms.

All declarations live strictly inside `namespace Papers.arxiv_2402_01907` to guarantee complete
namespace and notation isolation.

## Main declarations

* `Papers.arxiv_2402_01907.HasAutometric` and scoped notation `a ⋆ b`: carrier typeclass for a
  binary autometric operation.
* `Papers.arxiv_2402_01907.IsAutometricContraction`: maps `f : A → A` satisfying
  `f x ⋆ f y ≤ x ⋆ y` for all `x, y : A`.
* `Papers.arxiv_2402_01907.IsCommLatticeMonoid`: commutative additive monoids equipped with a
  lattice order over which addition distributes across both joins and meets, together with ordered
  monoid instances and disjointness-preservation lemmas under addition and scalar multiples.
* `Papers.arxiv_2402_01907.AutometrizedAlgebra`: general autometrized algebras `(A, +, ≤, ⋆, 0)`
  with commutative addition, reflexive antisymmetric relation `≤`, and metric axioms on `⋆`.
* `Papers.arxiv_2402_01907.LatticeAutometrizedAlgebra`: commutative lattice-ordered monoids with
  a metric autometric operation.
* `Papers.arxiv_2402_01907.RepresentableAutometrizedAlgebra`: semiregular lattice-ordered
  autometrized algebras whose left translations by `+`, `⊔`, `⊓`, and `⋆` are contractions.
* `Papers.arxiv_2402_01907.DRlSemigroup` and `DRlSemigroup.IsRepresentable`: Swamy's dually
  residuated lattice-ordered semigroups, their residuation calculus, lattice distributivity, and
  representability criterion `(dsub a b ⊔ 0) ⊓ (dsub b a ⊔ 0) = 0`.
* `Papers.arxiv_2402_01907.ALMonoid`: autometrized lattice-ordered monoids, proving from the
  four equational/contraction axioms that every `ALMonoid` is a `RepresentableAutometrizedAlgebra`
  and a `DistribLattice`, establishing join/meet/autometric decompositions, and proving interval
  monotonicity of distances.
* Canonical constructors and models: `ALMonoid.ofLinearOrder`, `ALMonoid.ofLatticeAddCommGroup'`,
  `ALMonoid.ofLatticeAddCommGroup`, concrete instances on `ℤ`, `ℚ`, and binary products `A × B`,
  and the Gödel / Brouwerian chain model `GodelChain L` on any bounded-below linear order `L`.

## Source correspondence

* `main.tex`, lines 65–76 (Definition 2.1): `AutometrizedAlgebra`.
* `main.tex`, lines 77–88 (Definition 2.2):
  `LatticeAutometrizedAlgebra`.
* `main.tex`, lines 89–95 (Definition 2.3):
  `RepresentableAutometrizedAlgebra`.
* `main.tex`, lines 115–122 (Definition 2.4):
  `ALMonoid` and `IsAutometricContraction`.
* `main.tex`, lines 126–128 (Example 2.6): `DRlSemigroup` and
  `DRlSemigroup.IsRepresentable` (concrete autometrized bridge in `Examples.lean`).
* `main.tex`, lines 147–152 (Lemma 2.11):
  `ALMonoid.autometric_le_autometric_of_le_of_le`, `ALMonoid.autometric_le_autometric_of_le_of_le'`,
  and `ℤ` counterexamples `ALMonoid.not_forall_autometric_mono_left_nonneg` and
  `ALMonoid.not_forall_autometric_mono_left`.
* Commented-out `%` blocks on lines 96–114 and 153–187 are uncompiled source comments and are not
  formalized as paper statements.

## Formalization Notes

* In `main.tex`, lines 147–152 (Lemma 2.11), the
  displayed statement reads "$a \le b$ implies $a \ast c \le b \ast c$, for any $c \in A$", whereas
  the proof immediately substitutes $b \wedge c = c$, $b \vee c = b$, $a \wedge c = c$, and
  $a \vee c = a$ into $(x \ast (x \wedge c)) + c = x \vee c$ to write $b \ast c + c = b$ and
  $a \ast c + c = a$, implicitly assuming $c \le a \le b$ (and also invokes additive cancellation
  as in a commutative $\ell$-group). Without the ordering hypothesis $c \le a$, the inequality fails
  already in $\mathbb{Z}$ for nonnegative elements ($a = 0, b = 1, c = 2$ gives
  $|0 - 2| = 2 > 1 = |1 - 2|$; see `ALMonoid.not_forall_autometric_mono_left_nonneg`). Both sharp
  interval monotonicity laws $c \le a \le b \implies a \ast c \le b \ast c$ and
  $a \le b \le c \implies b \ast c \le a \ast c$ hold in every `ALMonoid` without cancellation via
  the meet and join contraction axioms.
-/

@[expose] public section

namespace Papers.arxiv_2402_01907

/-! ### Autometric carrier and contractions -/

/-- Carrier typeclass equipping a type `A` with a binary autometric operation `autometric`. -/
class HasAutometric (A : Type*) where
  /-- The binary autometric distance operation `(· ⋆ ·) : A → A → A`. -/
  autometric : A → A → A

/-- Scoped notation `a ⋆ b` for the autometric distance `HasAutometric.autometric a b`. -/
scoped infixl:68 " ⋆ " => HasAutometric.autometric

/-- A map `f : A → A` is an autometric contraction if `f x ⋆ f y ≤ x ⋆ y` for all `x, y : A`. -/
def IsAutometricContraction {A : Type*} [LE A] [HasAutometric A] (f : A → A) : Prop :=
  ∀ x y : A, f x ⋆ f y ≤ x ⋆ y

/-- Unfolding equation for `IsAutometricContraction`. -/
theorem isAutometricContraction_def {A : Type*} [LE A] [HasAutometric A] (f : A → A) :
    IsAutometricContraction f = ∀ x y : A, f x ⋆ f y ≤ x ⋆ y := rfl

/-- Pointwise characterization of `IsAutometricContraction`. -/
@[simp, grind =]
theorem isAutometricContraction_iff {A : Type*} [LE A] [HasAutometric A] {f : A → A} :
    IsAutometricContraction f ↔ ∀ x y : A, f x ⋆ f y ≤ x ⋆ y := Iff.rfl

/-- Applies an autometric contraction to a pair of elements. -/
theorem IsAutometricContraction.apply {A : Type*} [LE A] [HasAutometric A] {f : A → A}
    (hf : IsAutometricContraction f) (x y : A) : f x ⋆ f y ≤ x ⋆ y :=
  hf x y

/-- The identity map on a preordered autometric carrier is an autometric contraction. -/
theorem IsAutometricContraction.id {A : Type*} [Preorder A] [HasAutometric A] :
    IsAutometricContraction (fun x : A => x) :=
  fun _ _ => le_rfl

/-- Autometric contractions on a preordered carrier are closed under composition. -/
theorem IsAutometricContraction.comp {A : Type*} [Preorder A] [HasAutometric A] {f g : A → A}
    (hf : IsAutometricContraction f) (hg : IsAutometricContraction g) :
    IsAutometricContraction (f ∘ g) :=
  fun x y => (hf (g x) (g y)).trans (hg x y)

/-! ### Birkhoff distributivity criterion for lattices -/

/-- A lattice in which relative meets and joins with a common element uniquely determine elements is
distributive. -/
@[instance_reducible]
def distribLatticeOfEqOfInfEqOfSupEq {L : Type*} [Lattice L]
    (huniq : ∀ a x y : L, a ⊓ x = a ⊓ y → a ⊔ x = a ⊔ y → x = y) : DistribLattice L := by
  have hmod : ∀ {a b c : L}, a ≤ c → a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ c := by
    intro a b c hac
    have huv : a ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ c :=
      sup_le (le_inf le_sup_left hac) (inf_le_inf_right c le_sup_right)
    apply huniq b
    · refine le_antisymm (inf_le_inf_left b huv) ?_
      have hv : b ⊓ ((a ⊔ b) ⊓ c) = b ⊓ c := by
        rw [← inf_assoc, (inf_eq_left (a := b) (b := a ⊔ b)).mpr le_sup_right]
      rw [hv]
      exact le_inf inf_le_left le_sup_right
    · have hba : b ⊔ (a ⊔ (b ⊓ c)) = a ⊔ b := by
        calc
          b ⊔ (a ⊔ (b ⊓ c)) = a ⊔ (b ⊔ (b ⊓ c)) := by ac_rfl
          _ = a ⊔ b := by rw [sup_inf_self]
      rw [hba]
      exact le_antisymm
        (sup_le ((le_inf le_sup_left hac).trans le_sup_right) le_sup_left)
        (sup_le le_sup_right inf_le_left)
  have hmod' : ∀ {a b c : L}, c ≤ a → (a ⊓ b) ⊔ c = a ⊓ (b ⊔ c) := by
    intro a b c hca
    rw [sup_comm, inf_comm a b, hmod hca, inf_comm (c ⊔ b) a, sup_comm c b]
  have hmM_aux : ∀ u v w : L,
      (u ⊓ v) ⊔ (v ⊓ w) ⊔ (w ⊓ u) ≤ (u ⊔ v) ⊓ (v ⊔ w) ⊓ (w ⊔ u) := fun u v w =>
    sup_le (sup_le
      (le_inf (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
        (inf_le_left.trans le_sup_right))
      (le_inf (le_inf (inf_le_left.trans le_sup_right) (inf_le_left.trans le_sup_left))
        (inf_le_right.trans le_sup_left)))
      (le_inf (le_inf (inf_le_right.trans le_sup_left) (inf_le_left.trans le_sup_right))
        (inf_le_right.trans le_sup_right))
  have hp_inf : ∀ u v w : L,
      let m := (u ⊓ v) ⊔ (v ⊓ w) ⊔ (w ⊓ u)
      let M := (u ⊔ v) ⊓ (v ⊔ w) ⊓ (w ⊔ u)
      ((u ⊓ M) ⊔ m) ⊓ ((v ⊓ M) ⊔ m) = m := by
    intro u v w m M
    have hmM : m ≤ M := hmM_aux u v w
    set pu := (u ⊓ M) ⊔ m
    set pv := (v ⊓ M) ⊔ m
    have hpv_eq : pv = (v ⊔ m) ⊓ M := by
      change (v ⊓ M) ⊔ m = (v ⊔ m) ⊓ M
      rw [inf_comm v M, hmod' hmM, inf_comm M (v ⊔ m)]
    have hvm : v ⊔ m = v ⊔ (w ⊓ u) :=
      le_antisymm (sup_le le_sup_left (sup_le (sup_le (inf_le_right.trans le_sup_left)
          (inf_le_left.trans le_sup_left)) le_sup_right))
        (sup_le le_sup_left (le_sup_right.trans le_sup_right))
    calc
      pu ⊓ pv = pv ⊓ ((u ⊓ M) ⊔ m) := inf_comm _ _
      _ = (pv ⊓ (u ⊓ M)) ⊔ m := (hmod' le_sup_right).symm
      _ = m := by
        rw [sup_eq_right]
        calc
          pv ⊓ (u ⊓ M) ≤ pv ⊓ u := inf_le_inf_left pv inf_le_left
          _ = u ⊓ ((v ⊔ m) ⊓ M) := by rw [inf_comm, hpv_eq]
          _ ≤ u ⊓ (v ⊔ m) := inf_le_inf_left u inf_le_left
          _ = u ⊓ (v ⊔ (w ⊓ u)) := by rw [hvm]
          _ = (u ⊓ v) ⊔ (w ⊓ u) := (hmod' inf_le_right).symm
          _ ≤ m := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have hp_sup : ∀ u v w : L,
      let m := (u ⊓ v) ⊔ (v ⊓ w) ⊔ (w ⊓ u)
      let M := (u ⊔ v) ⊓ (v ⊔ w) ⊓ (w ⊔ u)
      ((u ⊓ M) ⊔ m) ⊔ ((v ⊓ M) ⊔ m) = M := by
    intro u v w m M
    have hmM : m ≤ M := hmM_aux u v w
    set pu := (u ⊓ M) ⊔ m
    set pv := (v ⊓ M) ⊔ m
    have hpu_eq : pu = (u ⊔ m) ⊓ M := by
      change (u ⊓ M) ⊔ m = (u ⊔ m) ⊓ M
      rw [inf_comm u M, hmod' hmM, inf_comm M (u ⊔ m)]
    have hvM : v ⊓ M = v ⊓ (w ⊔ u) :=
      le_antisymm (inf_le_inf_left v inf_le_right)
        (le_inf inf_le_left (le_inf (le_inf (inf_le_left.trans le_sup_right)
          (inf_le_left.trans le_sup_left)) inf_le_right))
    calc
      pu ⊔ pv = pv ⊔ ((u ⊔ m) ⊓ M) := by rw [sup_comm, hpu_eq]
      _ = (pv ⊔ (u ⊔ m)) ⊓ M := hmod (sup_le inf_le_right hmM)
      _ = M := by
        rw [inf_eq_right]
        calc
          M ≤ (u ⊔ v) ⊓ (w ⊔ u) := le_inf (inf_le_left.trans inf_le_left) inf_le_right
          _ = u ⊔ (v ⊓ (w ⊔ u)) := (hmod le_sup_right).symm
          _ = u ⊔ (v ⊓ M) := by rw [hvM]
          _ ≤ pv ⊔ (u ⊔ m) :=
            sup_le (le_sup_left.trans le_sup_right) (le_sup_left.trans le_sup_left)
  refine DistribLattice.ofInfSupLe fun x y z => ?_
  set m := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)
  set M := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)
  have hm_xzy : (x ⊓ z) ⊔ (z ⊓ y) ⊔ (y ⊓ x) = m := by
    change (x ⊓ z) ⊔ (z ⊓ y) ⊔ (y ⊓ x) = (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)
    rw [inf_comm x z, inf_comm z y, inf_comm y x]
    ac_rfl
  have hM_xzy : (x ⊔ z) ⊓ (z ⊔ y) ⊓ (y ⊔ x) = M := by
    change (x ⊔ z) ⊓ (z ⊔ y) ⊓ (y ⊔ x) = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)
    rw [sup_comm x z, sup_comm z y, sup_comm y x]
    ac_rfl
  have hm_yzx : (y ⊓ z) ⊔ (z ⊓ x) ⊔ (x ⊓ y) = m := by
    change (y ⊓ z) ⊔ (z ⊓ x) ⊔ (x ⊓ y) = (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)
    ac_rfl
  have hM_yzx : (y ⊔ z) ⊓ (z ⊔ x) ⊓ (x ⊔ y) = M := by
    change (y ⊔ z) ⊓ (z ⊔ x) ⊓ (x ⊔ y) = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)
    ac_rfl
  have hpy_eq_pz : (y ⊓ M) ⊔ m = (z ⊓ M) ⊔ m := by
    apply huniq ((x ⊓ M) ⊔ m)
    · have h1 := hp_inf x y z
      have h2 := hp_inf x z y
      dsimp only at h1 h2
      rw [hm_xzy, hM_xzy] at h2
      exact h1.trans h2.symm
    · have h1 := hp_sup x y z
      have h2 := hp_sup x z y
      dsimp only at h1 h2
      rw [hm_xzy, hM_xzy] at h2
      exact h1.trans h2.symm
  have hm_eq_M : m = M := by
    have h1 := hp_inf y z x
    have h2 := hp_sup y z x
    dsimp only at h1 h2
    rw [hm_yzx, hM_yzx, ← hpy_eq_pz, inf_idem] at h1
    rw [hm_yzx, hM_yzx, ← hpy_eq_pz, sup_idem] at h2
    exact h1.symm.trans h2
  have hxM : x ⊓ M = x ⊓ (y ⊔ z) := by
    refine le_antisymm (inf_le_inf_left x (inf_le_left.trans inf_le_right)) ?_
    refine le_inf inf_le_left (le_inf (le_inf ?_ inf_le_right) ?_)
    · exact inf_le_left.trans le_sup_left
    · exact inf_le_left.trans le_sup_right
  have hxm : x ⊓ m = (x ⊓ y) ⊔ (x ⊓ z) := by
    have hm_reassoc : m = (y ⊓ z) ⊔ ((x ⊓ y) ⊔ (x ⊓ z)) := by
      change (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x) = (y ⊓ z) ⊔ ((x ⊓ y) ⊔ (x ⊓ z))
      rw [inf_comm z x]
      ac_rfl
    rw [hm_reassoc, ← hmod' (sup_le inf_le_left inf_le_left)]
    refine le_antisymm ?_ le_sup_right
    exact sup_le ((inf_le_inf_left x inf_le_left).trans le_sup_left) le_rfl
  rw [← hxM, ← hm_eq_M, hxm]

/-! ### Commutative lattice-ordered monoids -/

/-- A commutative additive monoid equipped with a lattice structure in which addition distributes
over binary joins and meets. -/
class IsCommLatticeMonoid (A : Type*) [AddCommMonoid A] [Lattice A] : Prop where
  /-- Left addition distributes over binary joins. -/
  add_sup (a b c : A) : a + (b ⊔ c) = (a + b) ⊔ (a + c)
  /-- Left addition distributes over binary meets. -/
  add_inf (a b c : A) : a + (b ⊓ c) = (a + b) ⊓ (a + c)

namespace IsCommLatticeMonoid

variable {A : Type*} [AddCommMonoid A] [Lattice A] [IsCommLatticeMonoid A]

/-- Right addition distributes over binary joins. -/
theorem sup_add (a b c : A) : (a ⊔ b) + c = (a + c) ⊔ (b + c) := by
  rw [add_comm, add_sup, add_comm c a, add_comm c b]

/-- Right addition distributes over binary meets. -/
theorem inf_add (a b c : A) : (a ⊓ b) + c = (a + c) ⊓ (b + c) := by
  rw [add_comm, add_inf, add_comm c a, add_comm c b]

/-- Left translation by addition is order-preserving. -/
protected theorem add_le_add_left {a b : A} (h : a ≤ b) (c : A) : c + a ≤ c + b := by
  rw [← sup_eq_right] at h ⊢
  rw [← add_sup, h]

/-- Right translation by addition is order-preserving. -/
protected theorem add_le_add_right {a b : A} (h : a ≤ b) (c : A) : a + c ≤ b + c := by
  rw [← sup_eq_right] at h ⊢
  rw [← sup_add, h]

/-- Every commutative lattice-ordered monoid is an ordered additive monoid. -/
instance (priority := 100) toIsOrderedAddMonoid : IsOrderedAddMonoid A where
  add_le_add_left _ _ h c := IsCommLatticeMonoid.add_le_add_right h c

/-- In a commutative lattice-ordered monoid, `(a ⊔ b) + (a ⊓ b) = a + b`. -/
theorem sup_add_inf_eq_add (a b : A) : (a ⊔ b) + (a ⊓ b) = a + b := by
  refine le_antisymm ?_ ?_
  · rw [sup_add]
    refine sup_le (IsCommLatticeMonoid.add_le_add_left inf_le_right a) ?_
    rw [add_comm a b]
    exact IsCommLatticeMonoid.add_le_add_left inf_le_left b
  · rw [add_inf]
    refine le_inf ?_ (IsCommLatticeMonoid.add_le_add_right le_sup_left b)
    rw [add_comm (a ⊔ b) a]
    exact IsCommLatticeMonoid.add_le_add_left le_sup_right a

/-- In a commutative lattice-ordered monoid, `(a ⊓ b) + (a ⊔ b) = a + b`. -/
theorem inf_add_sup_eq_add (a b : A) : (a ⊓ b) + (a ⊔ b) = a + b := by
  rw [add_comm, sup_add_inf_eq_add]

/-- If `x ⊓ y = 0` in a commutative lattice-ordered monoid, then `x ⊔ y = x + y`. -/
theorem sup_eq_add_of_inf_eq_zero {x y : A} (hxy : x ⊓ y = 0) : x ⊔ y = x + y := by
  have h := sup_add_inf_eq_add x y
  rwa [hxy, add_zero] at h

/-- Disjointness with `0` as meet is preserved under binary addition on the left. -/
theorem add_inf_eq_zero_of_inf_eq_zero {x y z : A} (hxz : x ⊓ z = 0) (hyz : y ⊓ z = 0) :
    (x + y) ⊓ z = 0 := by
  have hx : 0 ≤ x := hxz ▸ inf_le_left
  have hy : 0 ≤ y := hyz ▸ inf_le_left
  have hz : 0 ≤ z := hxz ▸ inf_le_right
  have hle_y : (x + y) ⊓ z ≤ y := by
    calc
      (x + y) ⊓ z ≤ (x + y) ⊓ (z + y) := inf_le_inf_left _ (le_add_of_nonneg_right hy)
      _ = (x ⊓ z) + y := (inf_add x z y).symm
      _ = y := by rw [hxz, zero_add]
  exact le_antisymm (hyz ▸ le_inf hle_y inf_le_right) (le_inf (add_nonneg hx hy) hz)

/-- Disjointness with `0` as meet is preserved under binary addition on the right. -/
theorem inf_add_eq_zero_of_inf_eq_zero {x y z : A} (hxy : x ⊓ y = 0) (hxz : x ⊓ z = 0) :
    x ⊓ (y + z) = 0 := by
  rw [inf_comm]
  exact add_inf_eq_zero_of_inf_eq_zero (by rwa [inf_comm]) (by rwa [inf_comm])

/-- If `x ⊓ y = 0`, then `(x + x) ⊓ (y + y) = 0`. -/
theorem two_add_inf_two_add_eq_zero {x y : A} (hxy : x ⊓ y = 0) :
    (x + x) ⊓ (y + y) = 0 := by
  have hxx : (x + x) ⊓ y = 0 := add_inf_eq_zero_of_inf_eq_zero hxy hxy
  exact inf_add_eq_zero_of_inf_eq_zero hxx hxx

/-- If `x ⊓ y = 0`, then `(m • x) ⊓ (n • y) = 0` for all natural numbers `m` and `n`. -/
theorem nsmul_inf_nsmul_eq_zero {x y : A} (m n : ℕ) (hxy : x ⊓ y = 0) :
    (m • x) ⊓ (n • y) = 0 := by
  have hx : 0 ≤ x := hxy ▸ inf_le_left
  have hy : 0 ≤ y := hxy ▸ inf_le_right
  have hm : ∀ k : ℕ, (k • x) ⊓ y = 0 := by
    intro k
    induction k with
    | zero => simp [inf_eq_left.mpr hy]
    | succ k ih =>
      rw [succ_nsmul]
      exact add_inf_eq_zero_of_inf_eq_zero ih hxy
  induction n with
  | zero => simp [inf_eq_right.mpr (nsmul_nonneg hx m)]
  | succ n ih =>
    rw [succ_nsmul]
    exact inf_add_eq_zero_of_inf_eq_zero ih (hm m)

end IsCommLatticeMonoid

/-! ### Preliminary hierarchy of autometrized algebras -/

/-- A general autometrized algebra `(A, +, ≤, ⋆, 0)` where `+` is a commutative binary operation,
`0` is a distinguished element, `≤` is reflexive and antisymmetric, and `⋆` satisfies the formal
nonnegativity, identity of indiscernibles, symmetry, and triangle inequality properties. -/
class AutometrizedAlgebra (A : Type*) extends Add A, Zero A, LE A, HasAutometric A where
  /-- Commutativity of addition. -/
  add_comm (a b : A) : a + b = b + a
  /-- Reflexivity of the order relation `≤`. -/
  le_refl (a : A) : a ≤ a
  /-- Antisymmetry of the order relation `≤`. -/
  le_antisymm (a b : A) : a ≤ b → b ≤ a → a = b
  /-- Nonnegativity of autometric distances: `0 ≤ a ⋆ b`. -/
  autometric_nonneg (a b : A) : 0 ≤ a ⋆ b
  /-- An autometric distance vanishes if and only if the points coincide. -/
  autometric_eq_zero_iff (a b : A) : a ⋆ b = 0 ↔ a = b
  /-- Symmetry of the autometric operation. -/
  autometric_comm (a b : A) : a ⋆ b = b ⋆ a
  /-- Triangle inequality for the autometric operation. -/
  autometric_triangle (a b c : A) : a ⋆ b ≤ (a ⋆ c) + (c ⋆ b)

namespace AutometrizedAlgebra

/-- Self-distance vanishes in any autometrized algebra. -/
theorem autometric_self {A : Type*} [AutometrizedAlgebra A] (a : A) : a ⋆ a = 0 :=
  (autometric_eq_zero_iff a a).mpr rfl

/-- Zero autometric distance implies equality in any autometrized algebra. -/
theorem eq_of_autometric_eq_zero {A : Type*} [AutometrizedAlgebra A] {a b : A} (h : a ⋆ b = 0) :
    a = b :=
  (autometric_eq_zero_iff a b).mp h

end AutometrizedAlgebra

/-- A lattice-ordered autometrized algebra: a commutative lattice-ordered monoid equipped with a
metric autometric operation `⋆`. -/
class LatticeAutometrizedAlgebra (A : Type*) extends
    AddCommMonoid A, Lattice A, HasAutometric A where
  /-- Left addition distributes over binary joins. -/
  add_sup (a b c : A) : a + (b ⊔ c) = (a + b) ⊔ (a + c)
  /-- Left addition distributes over binary meets. -/
  add_inf (a b c : A) : a + (b ⊓ c) = (a + b) ⊓ (a + c)
  /-- Nonnegativity of autometric distances. -/
  autometric_nonneg (a b : A) : 0 ≤ a ⋆ b
  /-- Vanishing of autometric distance characterizes equality. -/
  autometric_eq_zero_iff (a b : A) : a ⋆ b = 0 ↔ a = b
  /-- Symmetry of the autometric operation. -/
  autometric_comm (a b : A) : a ⋆ b = b ⋆ a
  /-- Triangle inequality for the autometric operation. -/
  autometric_triangle (a b c : A) : a ⋆ b ≤ (a ⋆ c) + (c ⋆ b)

namespace LatticeAutometrizedAlgebra

/-- Every lattice-ordered autometrized algebra is a commutative lattice-ordered monoid. -/
instance (priority := 100) toIsCommLatticeMonoid (A : Type*) [LatticeAutometrizedAlgebra A] :
    IsCommLatticeMonoid A where
  add_sup := add_sup
  add_inf := add_inf

/-- Every lattice-ordered autometrized algebra is an autometrized algebra. -/
instance (priority := 100) toAutometrizedAlgebra (A : Type*) [LatticeAutometrizedAlgebra A] :
    AutometrizedAlgebra A where
  add_comm := _root_.add_comm
  le_refl := _root_.le_refl
  le_antisymm _ _ := _root_.le_antisymm
  autometric_nonneg := autometric_nonneg
  autometric_eq_zero_iff := autometric_eq_zero_iff
  autometric_comm := autometric_comm
  autometric_triangle := autometric_triangle

end LatticeAutometrizedAlgebra

/-- A representable autometrized algebra: a semiregular lattice-ordered autometrized algebra in
which left translations by `+`, `⊔`, `⊓`, and `⋆` are autometric contractions. -/
class RepresentableAutometrizedAlgebra (A : Type*) extends LatticeAutometrizedAlgebra A where
  /-- Semiregularity: `a ⋆ 0 = a` for every nonnegative element `a`. -/
  autometric_zero_of_nonneg (a : A) : 0 ≤ a → a ⋆ 0 = a
  /-- Left addition `x ↦ a + x` is an autometric contraction. -/
  isContraction_add_left (a : A) : IsAutometricContraction (a + ·)
  /-- Left join `x ↦ a ⊔ x` is an autometric contraction. -/
  isContraction_sup_left (a : A) : IsAutometricContraction (a ⊔ ·)
  /-- Left meet `x ↦ a ⊓ x` is an autometric contraction. -/
  isContraction_inf_left (a : A) : IsAutometricContraction (a ⊓ ·)
  /-- Left autometric translation `x ↦ a ⋆ x` is an autometric contraction. -/
  isContraction_autometric_left (a : A) : IsAutometricContraction (a ⋆ ·)

namespace RepresentableAutometrizedAlgebra

variable {A : Type*} [RepresentableAutometrizedAlgebra A]

/-- In a representable autometrized algebra, `0 ⋆ a = a` whenever `0 ≤ a`. -/
theorem zero_autometric_of_nonneg {a : A} (ha : 0 ≤ a) : 0 ⋆ a = a := by
  rw [AutometrizedAlgebra.autometric_comm, autometric_zero_of_nonneg a ha]

/-- Right addition `x ↦ x + a` is an autometric contraction. -/
theorem isContraction_add_right (a : A) : IsAutometricContraction (· + a) := by
  intro x y
  simpa only [add_comm _ a] using isContraction_add_left a x y

/-- Right join `x ↦ x ⊔ a` is an autometric contraction. -/
theorem isContraction_sup_right (a : A) : IsAutometricContraction (· ⊔ a) := by
  intro x y
  simpa only [sup_comm _ a] using isContraction_sup_left a x y

/-- Right meet `x ↦ x ⊓ a` is an autometric contraction. -/
theorem isContraction_inf_right (a : A) : IsAutometricContraction (· ⊓ a) := by
  intro x y
  simpa only [inf_comm _ a] using isContraction_inf_left a x y

/-- Right autometric translation `x ↦ x ⋆ a` is an autometric contraction. -/
theorem isContraction_autometric_right (a : A) : IsAutometricContraction (· ⋆ a) := by
  intro x y
  simpa only [AutometrizedAlgebra.autometric_comm _ a] using isContraction_autometric_left a x y

end RepresentableAutometrizedAlgebra

/-! ### Dually residuated lattice-ordered semigroups -/

/-- A commutative dually residuated lattice-ordered semigroup (`DRlSemigroup`): a commutative
lattice-ordered monoid equipped with a dual residuation operation `dsub` satisfying
`dsub a b ≤ x ↔ a ≤ x + b`, `(dsub a b ⊔ 0) + b ≤ a ⊔ b`, and `0 ≤ dsub a a`. -/
class DRlSemigroup (A : Type*) extends AddCommMonoid A, Lattice A where
  /-- Left addition distributes over binary joins. -/
  add_sup (a b c : A) : a + (b ⊔ c) = (a + b) ⊔ (a + c)
  /-- Left addition distributes over binary meets. -/
  add_inf (a b c : A) : a + (b ⊓ c) = (a + b) ⊓ (a + c)
  /-- The dual residuation operation `dsub a b` (written `a - b` in Swamy's notation). -/
  dsub : A → A → A
  /-- Galois adjunction defining dual residuation: `dsub a b ≤ x ↔ a ≤ x + b`. -/
  dsub_le_iff (a b x : A) : dsub a b ≤ x ↔ a ≤ x + b
  /-- Upper bound `(dsub a b ⊔ 0) + b ≤ a ⊔ b`. -/
  dsub_sup_zero_add_le (a b : A) : (dsub a b ⊔ 0) + b ≤ a ⊔ b
  /-- Nonnegativity of self-residuation `0 ≤ dsub a a`. -/
  zero_le_dsub_self (a : A) : 0 ≤ dsub a a

namespace DRlSemigroup

section Calculus

variable {A : Type*} [DRlSemigroup A]

/-- Every `DRlSemigroup` is a commutative lattice-ordered monoid. -/
instance (priority := 100) toIsCommLatticeMonoid : IsCommLatticeMonoid A where
  add_sup := add_sup
  add_inf := add_inf

/-- Unit of the residuation adjunction: `a ≤ dsub a b + b`. -/
theorem le_dsub_add (a b : A) : a ≤ dsub a b + b :=
  (dsub_le_iff a b (dsub a b)).mp le_rfl

/-- Counit of the residuation adjunction: `dsub (a + b) b ≤ a`. -/
theorem dsub_add_le (a b : A) : dsub (a + b) b ≤ a :=
  (dsub_le_iff (a + b) b a).mpr le_rfl

/-- Dual residuation is monotone in its first argument. -/
theorem dsub_mono_left {a₁ a₂ : A} (h : a₁ ≤ a₂) (b : A) : dsub a₁ b ≤ dsub a₂ b :=
  (dsub_le_iff a₁ b (dsub a₂ b)).mpr (h.trans (le_dsub_add a₂ b))

/-- Dual residuation is antitone in its second argument. -/
theorem dsub_anti_right (a : A) {b₁ b₂ : A} (h : b₁ ≤ b₂) : dsub a b₂ ≤ dsub a b₁ :=
  (dsub_le_iff a b₂ (dsub a b₁)).mpr
    ((le_dsub_add a b₁).trans (IsCommLatticeMonoid.add_le_add_left h (dsub a b₁)))

/-- Characterization of order via nonpositivity of `dsub`. -/
theorem dsub_nonpos_iff (a b : A) : dsub a b ≤ 0 ↔ a ≤ b := by
  rw [dsub_le_iff, zero_add]

/-- If `a ≤ b`, then `dsub a b ≤ 0`. -/
theorem dsub_nonpos_of_le {a b : A} (h : a ≤ b) : dsub a b ≤ 0 :=
  (dsub_nonpos_iff a b).mpr h

/-- Self-residuation equals `0`. -/
@[simp, grind =]
theorem dsub_self (a : A) : dsub a a = 0 :=
  le_antisymm (dsub_nonpos_of_le le_rfl) (zero_le_dsub_self a)

/-- Residuating by `0` on the right is the identity. -/
@[simp, grind =]
theorem dsub_zero (a : A) : dsub a 0 = a := by
  refine le_antisymm ?_ ?_
  · rw [dsub_le_iff, add_zero]
  · simpa only [add_zero] using le_dsub_add a 0

/-- Exact join decomposition `(dsub a b ⊔ 0) + b = a ⊔ b`. -/
theorem dsub_sup_zero_add (a b : A) : (dsub a b ⊔ 0) + b = a ⊔ b := by
  refine le_antisymm (dsub_sup_zero_add_le a b) ?_
  rw [IsCommLatticeMonoid.sup_add, zero_add]
  exact sup_le_sup_right (le_dsub_add a b) b

/-- Triangle inequality for dual residuation: `dsub a c ≤ dsub a b + dsub b c`. -/
theorem dsub_triangle (a b c : A) : dsub a c ≤ dsub a b + dsub b c := by
  rw [dsub_le_iff, add_assoc]
  exact (le_dsub_add a b).trans (IsCommLatticeMonoid.add_le_add_left (le_dsub_add b c) (dsub a b))

/-- Dual residuation preserves binary joins in its first argument. -/
theorem dsub_sup_left (a b c : A) : dsub (a ⊔ b) c = dsub a c ⊔ dsub b c := by
  refine le_antisymm ?_ (sup_le (dsub_mono_left le_sup_left c) (dsub_mono_left le_sup_right c))
  rw [dsub_le_iff]
  exact sup_le ((dsub_le_iff a c _).mp le_sup_left) ((dsub_le_iff b c _).mp le_sup_right)

/-- Dual residuation converts binary meets in its second argument into joins. -/
theorem dsub_inf_right (a b c : A) : dsub a (b ⊓ c) = dsub a b ⊔ dsub a c := by
  refine le_antisymm ?_ (sup_le (dsub_anti_right a inf_le_left) (dsub_anti_right a inf_le_right))
  rw [dsub_le_iff, IsCommLatticeMonoid.add_inf]
  exact le_inf
    ((le_dsub_add a b).trans (IsCommLatticeMonoid.add_le_add_right le_sup_left b))
    ((le_dsub_add a c).trans (IsCommLatticeMonoid.add_le_add_right le_sup_right c))

/-- Identity `dsub a (a ⊓ b) = dsub a b ⊔ 0`. -/
theorem dsub_inf_self (a b : A) : dsub a (a ⊓ b) = dsub a b ⊔ 0 := by
  rw [dsub_inf_right, dsub_self, sup_comm]

/-- Identity `dsub (a ⊔ b) b = dsub a b ⊔ 0`. -/
theorem dsub_sup_self (a b : A) : dsub (a ⊔ b) b = dsub a b ⊔ 0 := by
  rw [dsub_sup_left, dsub_self]

/-- Exact meet decomposition `(dsub a b ⊔ 0) + (a ⊓ b) = a`. -/
theorem dsub_sup_zero_add_inf (a b : A) : (dsub a b ⊔ 0) + (a ⊓ b) = a := by
  have h := dsub_sup_zero_add a (a ⊓ b)
  rwa [dsub_inf_self, sup_assoc, sup_idem, sup_inf_self] at h

/-- Symmetric join of dual residuations is always nonnegative: `0 ≤ dsub a b ⊔ dsub b a`. -/
theorem zero_le_dsub_sup_dsub (a b : A) : 0 ≤ dsub a b ⊔ dsub b a := by
  calc
    0 = dsub (a ⊓ b) (a ⊓ b) := (dsub_self (a ⊓ b)).symm
    _ = dsub (a ⊓ b) a ⊔ dsub (a ⊓ b) b := dsub_inf_right (a ⊓ b) a b
    _ ≤ dsub b a ⊔ dsub a b :=
      sup_le_sup (dsub_mono_left inf_le_right a) (dsub_mono_left inf_le_left b)
    _ = dsub a b ⊔ dsub b a := sup_comm _ _

/-- Every `DRlSemigroup` has an underlying distributive lattice. -/
instance (priority := 100) toDistribLattice : DistribLattice A :=
  distribLatticeOfEqOfInfEqOfSupEq fun a x y hinf hsup => by
    have hx : x = dsub (a ⊔ x) a + (a ⊓ x) := by
      rw [sup_comm a x, dsub_sup_self, inf_comm a x, dsub_sup_zero_add_inf]
    have hy : y = dsub (a ⊔ y) a + (a ⊓ y) := by
      rw [sup_comm a y, dsub_sup_self, inf_comm a y, dsub_sup_zero_add_inf]
    rw [hx, hy, hinf, hsup]

end Calculus

/-- Swamy's representability condition on a `DRlSemigroup`: positive parts of mutual dual
residuations are disjoint, `(dsub a b ⊔ 0) ⊓ (dsub b a ⊔ 0) = 0`. -/
class IsRepresentable (A : Type*) [DRlSemigroup A] : Prop where
  /-- Disjointness of `(dsub a b ⊔ 0)` and `(dsub b a ⊔ 0)`. -/
  dsub_sup_zero_inf_eq_zero (a b : A) : (dsub a b ⊔ 0) ⊓ (dsub b a ⊔ 0) = 0

/-- Swamy's criterion `(∀ a b, dsub a b ⊓ dsub b a ≤ 0)` is equivalent to `IsRepresentable A`. -/
theorem isRepresentable_iff_dsub_inf_nonpos (A : Type*) [DRlSemigroup A] :
    (∀ a b : A, dsub a b ⊓ dsub b a ≤ 0) ↔ IsRepresentable A := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    rw [← sup_inf_right (dsub a b) (dsub b a) 0, sup_eq_right]
    exact h a b
  · intro h a b
    calc
      dsub a b ⊓ dsub b a ≤ (dsub a b ⊔ 0) ⊓ (dsub b a ⊔ 0) :=
        inf_le_inf le_sup_left le_sup_left
      _ = 0 := IsRepresentable.dsub_sup_zero_inf_eq_zero a b

/-- Constructs a `DRlSemigroup` from any lattice-ordered commutative additive group with
`dsub a b = a - b`. -/
@[instance_reducible]
def ofLatticeAddCommGroup (G : Type*) [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    DRlSemigroup G where
  add_sup a b c := _root_.add_sup b c a
  add_inf a b c := _root_.add_inf b c a
  dsub a b := a - b
  dsub_le_iff _ _ _ := sub_le_iff_le_add
  dsub_sup_zero_add_le a b := by
    rw [_root_.sup_add, sub_add_cancel, zero_add]
  zero_le_dsub_self a := by simp

end DRlSemigroup

/-! ### Autometrized lattice-ordered monoids (`ALMonoid`) and core calculus -/

/-- An autometrized lattice-ordered monoid (`ALMonoid`): a commutative lattice-ordered monoid
equipped with an autometric operation `⋆` satisfying `(a ⋆ (a ⊓ b)) + b = a ⊔ b`, left
contraction properties for `+`, `⊔`, `⊓`, and `⋆`, and `(a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b)) = 0`. -/
class ALMonoid (A : Type*) extends AddCommMonoid A, Lattice A, HasAutometric A where
  /-- Left addition distributes over binary joins. -/
  add_sup (a b c : A) : a + (b ⊔ c) = (a + b) ⊔ (a + c)
  /-- Left addition distributes over binary meets. -/
  add_inf (a b c : A) : a + (b ⊓ c) = (a + b) ⊓ (a + c)
  /-- Join recovery identity `(a ⋆ (a ⊓ b)) + b = a ⊔ b`. -/
  autometric_inf_add (a b : A) : (a ⋆ (a ⊓ b)) + b = a ⊔ b
  /-- Left addition `x ↦ a + x` is an autometric contraction. -/
  isContraction_add_left (a : A) : IsAutometricContraction (a + ·)
  /-- Left join `x ↦ a ⊔ x` is an autometric contraction. -/
  isContraction_sup_left (a : A) : IsAutometricContraction (a ⊔ ·)
  /-- Left meet `x ↦ a ⊓ x` is an autometric contraction. -/
  isContraction_inf_left (a : A) : IsAutometricContraction (a ⊓ ·)
  /-- Left autometric translation `x ↦ a ⋆ x` is an autometric contraction. -/
  isContraction_autometric_left (a : A) : IsAutometricContraction (a ⋆ ·)
  /-- Disjointness of distances to the join: `(a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b)) = 0`. -/
  autometric_sup_inf_eq_zero (a b : A) : (a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b)) = 0

namespace ALMonoid

section Calculus

variable {A : Type*} [ALMonoid A]

/-- Every `ALMonoid` is a commutative lattice-ordered monoid. -/
instance (priority := 100) toIsCommLatticeMonoid : IsCommLatticeMonoid A where
  add_sup := add_sup
  add_inf := add_inf

/-- Meet recovery identity `(a ⋆ (a ⊓ b)) + (a ⊓ b) = a`. -/
theorem autometric_inf_add_inf (a b : A) : (a ⋆ (a ⊓ b)) + (a ⊓ b) = a := by
  have h := autometric_inf_add a (a ⊓ b)
  rwa [inf_left_idem, sup_inf_self] at h

/-- Self-distance vanishes in every `ALMonoid`. -/
@[simp, grind =]
theorem autometric_self (a : A) : a ⋆ a = 0 := by
  have h := autometric_sup_inf_eq_zero a a
  rwa [sup_idem, inf_idem] at h

/-- Semiregularity on the right: `a ⋆ 0 = a` whenever `0 ≤ a`. -/
theorem autometric_zero_of_nonneg {a : A} (ha : 0 ≤ a) : a ⋆ 0 = a := by
  have h := autometric_inf_add_inf a 0
  rwa [inf_eq_right.mpr ha, add_zero] at h

/-- Every autometric distance in an `ALMonoid` is nonnegative: `0 ≤ a ⋆ b`. -/
theorem autometric_nonneg (a b : A) : 0 ≤ a ⋆ b := by
  have h0 : 0 ≤ a ⋆ (a ⊔ b) := (autometric_sup_inf_eq_zero a b) ▸ inf_le_left
  have hle : a ⋆ (a ⊔ b) ≤ a ⋆ b := by
    simpa only [sup_idem] using isContraction_sup_left a a b
  exact h0.trans hle

/-- The autometric operation in an `ALMonoid` is symmetric: `a ⋆ b = b ⋆ a`. -/
theorem autometric_comm (a b : A) : a ⋆ b = b ⋆ a := by
  have hstep : ∀ x y : A, x ⋆ y ≤ y ⋆ x := by
    intro x y
    calc
      x ⋆ y = (x ⋆ y) ⋆ 0 := (autometric_zero_of_nonneg (autometric_nonneg x y)).symm
      _ = (x ⋆ y) ⋆ (x ⋆ x) := by rw [autometric_self]
      _ ≤ y ⋆ x := isContraction_autometric_left x y x
  exact le_antisymm (hstep a b) (hstep b a)

/-- Semiregularity on the left: `0 ⋆ a = a` whenever `0 ≤ a`. -/
theorem zero_autometric_of_nonneg {a : A} (ha : 0 ≤ a) : 0 ⋆ a = a := by
  rw [autometric_comm, autometric_zero_of_nonneg ha]

/-- Right addition `x ↦ x + a` is an autometric contraction in any `ALMonoid`. -/
theorem isContraction_add_right (a : A) : IsAutometricContraction (· + a) := by
  intro x y
  simpa only [add_comm _ a] using isContraction_add_left a x y

/-- Right join `x ↦ x ⊔ a` is an autometric contraction in any `ALMonoid`. -/
theorem isContraction_sup_right (a : A) : IsAutometricContraction (· ⊔ a) := by
  intro x y
  simpa only [sup_comm _ a] using isContraction_sup_left a x y

/-- Right meet `x ↦ x ⊓ a` is an autometric contraction in any `ALMonoid`. -/
theorem isContraction_inf_right (a : A) : IsAutometricContraction (· ⊓ a) := by
  intro x y
  simpa only [inf_comm _ a] using isContraction_inf_left a x y

/-- Right autometric translation `x ↦ x ⋆ a` is an autometric contraction in any `ALMonoid`. -/
theorem isContraction_autometric_right (a : A) : IsAutometricContraction (· ⋆ a) := by
  intro x y
  simpa only [autometric_comm _ a] using isContraction_autometric_left a x y

/-- Lattice transposition identity `a ⋆ (a ⊓ b) = (a ⊔ b) ⋆ b`. -/
theorem autometric_inf_eq_sup_autometric (a b : A) : a ⋆ (a ⊓ b) = (a ⊔ b) ⋆ b := by
  refine le_antisymm ?_ ?_
  · have h : (a ⊓ (a ⊔ b)) ⋆ (a ⊓ b) ≤ (a ⊔ b) ⋆ b := isContraction_inf_left a (a ⊔ b) b
    rwa [inf_sup_self] at h
  · have h : (a ⊔ b) ⋆ ((a ⊓ b) ⊔ b) ≤ a ⋆ (a ⊓ b) := isContraction_sup_right b a (a ⊓ b)
    have hsup : (a ⊓ b) ⊔ b = b := sup_eq_right.mpr inf_le_right
    rwa [hsup] at h

/-- Disjointness of distances from the meet: `(a ⋆ (a ⊓ b)) ⊓ (b ⋆ (a ⊓ b)) = 0`. -/
theorem autometric_inf_inf_eq_zero (a b : A) : (a ⋆ (a ⊓ b)) ⊓ (b ⋆ (a ⊓ b)) = 0 := by
  have ha : a ⋆ (a ⊓ b) = b ⋆ (a ⊔ b) := by
    rw [autometric_inf_eq_sup_autometric, autometric_comm]
  have hb : b ⋆ (a ⊓ b) = a ⋆ (a ⊔ b) := by
    rw [inf_comm, autometric_inf_eq_sup_autometric, sup_comm, autometric_comm]
  rw [ha, hb, inf_comm]
  exact autometric_sup_inf_eq_zero a b

/-- Zero autometric distance implies equality in any `ALMonoid`. -/
theorem eq_of_autometric_eq_zero {a b : A} (h : a ⋆ b = 0) : a = b := by
  have hab : b = a ⊔ b := by
    have h1 : a ⋆ (a ⊓ b) ≤ 0 := by
      calc
        a ⋆ (a ⊓ b) = (a ⊓ a) ⋆ (a ⊓ b) := by rw [inf_idem]
        _ ≤ a ⋆ b := isContraction_inf_left a a b
        _ = 0 := h
    have h0 : a ⋆ (a ⊓ b) = 0 := le_antisymm h1 (autometric_nonneg a (a ⊓ b))
    have h2 := autometric_inf_add a b
    rwa [h0, zero_add] at h2
  have hba : a = a ⊔ b := by
    have h' : b ⋆ a = 0 := by rwa [autometric_comm]
    have h1 : b ⋆ (b ⊓ a) ≤ 0 := by
      calc
        b ⋆ (b ⊓ a) = (b ⊓ b) ⋆ (b ⊓ a) := by rw [inf_idem]
        _ ≤ b ⋆ a := isContraction_inf_left b b a
        _ = 0 := h'
    have h0 : b ⋆ (b ⊓ a) = 0 := le_antisymm h1 (autometric_nonneg b (b ⊓ a))
    have h2 := autometric_inf_add b a
    rwa [h0, zero_add, sup_comm] at h2
  exact hba.trans hab.symm

/-- Autometric distance vanishes if and only if the arguments are equal. -/
@[simp, grind =]
theorem autometric_eq_zero_iff (a b : A) : a ⋆ b = 0 ↔ a = b :=
  ⟨eq_of_autometric_eq_zero, fun h => h ▸ autometric_self a⟩

/-- Upper bound `y ≤ x + (y ⋆ x)` in any `ALMonoid`. -/
theorem le_add_autometric (x y : A) : y ≤ x + (y ⋆ x) := by
  have hle : y ⋆ (y ⊓ x) ≤ y ⋆ x := by
    simpa only [inf_idem] using isContraction_inf_left y y x
  calc
    y ≤ y ⊔ x := le_sup_left
    _ = (y ⋆ (y ⊓ x)) + x := (autometric_inf_add y x).symm
    _ ≤ (y ⋆ x) + x := IsCommLatticeMonoid.add_le_add_right hle x
    _ = x + (y ⋆ x) := add_comm _ _

/-- Triangle inequality `a ⋆ c ≤ (a ⋆ b) + (b ⋆ c)` in any `ALMonoid`. -/
theorem autometric_triangle (a b c : A) : a ⋆ c ≤ (a ⋆ b) + (b ⋆ c) := by
  have hcontr : (a ⋆ c) ⋆ (a ⋆ b) ≤ b ⋆ c := by
    calc
      (a ⋆ c) ⋆ (a ⋆ b) ≤ c ⋆ b := isContraction_autometric_left a c b
      _ = b ⋆ c := autometric_comm c b
  exact (le_add_autometric (a ⋆ b) (a ⋆ c)).trans
    (IsCommLatticeMonoid.add_le_add_left hcontr (a ⋆ b))

/-- Triangle inequality in the order `a ⋆ b ≤ (a ⋆ c) + (c ⋆ b)`. -/
theorem autometric_triangle' (a b c : A) : a ⋆ b ≤ (a ⋆ c) + (c ⋆ b) :=
  autometric_triangle a c b

/-- Every `ALMonoid` is a representable autometrized algebra (and hence a lattice-ordered
autometrized algebra and an autometrized algebra). -/
instance (priority := 100) toRepresentableAutometrizedAlgebra :
    RepresentableAutometrizedAlgebra A where
  add_sup := add_sup
  add_inf := add_inf
  autometric_nonneg := autometric_nonneg
  autometric_eq_zero_iff := autometric_eq_zero_iff
  autometric_comm := autometric_comm
  autometric_triangle := autometric_triangle'
  autometric_zero_of_nonneg _ ha := autometric_zero_of_nonneg ha
  isContraction_add_left := isContraction_add_left
  isContraction_sup_left := isContraction_sup_left
  isContraction_inf_left := isContraction_inf_left
  isContraction_autometric_left := isContraction_autometric_left

/-- When `b ≤ a`, `(a ⋆ b) + b = a`. -/
theorem autometric_add_of_le {a b : A} (h : b ≤ a) : (a ⋆ b) + b = a := by
  have h1 := autometric_inf_add a b
  rwa [inf_eq_right.mpr h, sup_eq_left.mpr h] at h1

/-- When `b ≤ a`, `a = (a ⋆ b) + b`. -/
theorem eq_autometric_add_of_le {a b : A} (h : b ≤ a) : a = (a ⋆ b) + b :=
  (autometric_add_of_le h).symm

/-- Decomposition `a = ((a ⊔ b) ⋆ b) + (a ⊓ b)` in terms of join and meet with `b`. -/
theorem eq_sup_autometric_add_inf (a b : A) : a = ((a ⊔ b) ⋆ b) + (a ⊓ b) := by
  rw [← autometric_inf_eq_sup_autometric, autometric_inf_add_inf]

/-- Elements of an `ALMonoid` with the same meet and join against `a` are equal. -/
theorem eq_of_inf_eq_of_sup_eq {a x y : A} (hinf : a ⊓ x = a ⊓ y) (hsup : a ⊔ x = a ⊔ y) :
    x = y := by
  have hx : x = ((a ⊔ x) ⋆ a) + (a ⊓ x) := by
    rw [sup_comm a x, inf_comm a x, ← eq_sup_autometric_add_inf]
  have hy : y = ((a ⊔ y) ⋆ a) + (a ⊓ y) := by
    rw [sup_comm a y, inf_comm a y, ← eq_sup_autometric_add_inf]
  rw [hx, hy, hinf, hsup]

/-- Every `ALMonoid` has an underlying distributive lattice. -/
instance (priority := 100) toDistribLattice : DistribLattice A :=
  distribLatticeOfEqOfInfEqOfSupEq fun _ _ _ => eq_of_inf_eq_of_sup_eq

/-- Decomposition of autometric distance via distances to the meet:
`a ⋆ b = (a ⋆ (a ⊓ b)) ⋆ (b ⋆ (a ⊓ b))`. -/
theorem autometric_eq_autometric_inf_autometric (a b : A) :
    a ⋆ b = (a ⋆ (a ⊓ b)) ⋆ (b ⋆ (a ⊓ b)) := by
  refine le_antisymm ?_ (isContraction_autometric_right (a ⊓ b) a b)
  have ha := (autometric_inf_add_inf a b).symm
  have hb : b = (b ⋆ (a ⊓ b)) + (a ⊓ b) := by
    simpa only [inf_comm b a] using (autometric_inf_add_inf b a).symm
  calc
    a ⋆ b = ((a ⋆ (a ⊓ b)) + (a ⊓ b)) ⋆ ((b ⋆ (a ⊓ b)) + (a ⊓ b)) := by
      rw [← ha, ← hb]
    _ ≤ (a ⋆ (a ⊓ b)) ⋆ (b ⋆ (a ⊓ b)) :=
      isContraction_add_right (a ⊓ b) (a ⋆ (a ⊓ b)) (b ⋆ (a ⊓ b))

/-- For disjoint elements `a ⊓ b = 0`, their autometric distance equals their join `a ⊔ b`. -/
theorem autometric_eq_sup_of_inf_eq_zero {a b : A} (h : a ⊓ b = 0) : a ⋆ b = a ⊔ b := by
  have ha : 0 ≤ a := h ▸ inf_le_left
  have hb : 0 ≤ b := h ▸ inf_le_right
  refine le_antisymm ?_ ?_
  · calc
      a ⋆ b ≤ (a ⋆ 0) + (0 ⋆ b) := autometric_triangle a 0 b
      _ = a + b := by rw [autometric_zero_of_nonneg ha, zero_autometric_of_nonneg hb]
      _ = a ⊔ b := (IsCommLatticeMonoid.sup_eq_add_of_inf_eq_zero h).symm
  · refine sup_le ?_ ?_
    · calc
        a = a ⋆ 0 := (autometric_zero_of_nonneg ha).symm
        _ = (a ⊓ a) ⋆ (a ⊓ b) := by rw [inf_idem, h]
        _ ≤ a ⋆ b := isContraction_inf_left a a b
    · calc
        b = 0 ⋆ b := (zero_autometric_of_nonneg hb).symm
        _ = (a ⊓ b) ⋆ (b ⊓ b) := by rw [h, inf_idem]
        _ ≤ a ⋆ b := isContraction_inf_right b a b

/-- For disjoint elements `a ⊓ b = 0`, their autometric distance equals their sum `a + b`. -/
theorem autometric_eq_add_of_inf_eq_zero {a b : A} (h : a ⊓ b = 0) : a ⋆ b = a + b := by
  rw [autometric_eq_sup_of_inf_eq_zero h, IsCommLatticeMonoid.sup_eq_add_of_inf_eq_zero h]

/-- Additive decomposition of autometric distance through `a ⊓ b`:
`a ⋆ b = (a ⋆ (a ⊓ b)) + ((a ⊓ b) ⋆ b)`. -/
theorem autometric_eq_autometric_inf_add (a b : A) :
    a ⋆ b = (a ⋆ (a ⊓ b)) + ((a ⊓ b) ⋆ b) := by
  rw [autometric_eq_autometric_inf_autometric a b,
    autometric_eq_add_of_inf_eq_zero (autometric_inf_inf_eq_zero a b),
    autometric_comm b (a ⊓ b)]

/-- Additive decomposition of autometric distance through `a ⊔ b`:
`a ⋆ b = (a ⋆ (a ⊔ b)) + ((a ⊔ b) ⋆ b)`. -/
theorem autometric_eq_autometric_sup_add (a b : A) :
    a ⋆ b = (a ⋆ (a ⊔ b)) + ((a ⊔ b) ⋆ b) := by
  have hb : (a ⊓ b) ⋆ b = a ⋆ (a ⊔ b) := by
    rw [autometric_comm (a ⊓ b) b, inf_comm, autometric_inf_eq_sup_autometric,
      sup_comm, autometric_comm]
  rw [autometric_eq_autometric_inf_add a b, autometric_inf_eq_sup_autometric, hb, add_comm]

/-- Decomposition of binary joins in an `ALMonoid`: `a ⊔ b = (a ⋆ b) + (a ⊓ b)`. -/
theorem sup_eq_autometric_add_inf (a b : A) : a ⊔ b = (a ⋆ b) + (a ⊓ b) := by
  calc
    a ⊔ b = (a ⋆ (a ⊓ b)) + b := (autometric_inf_add a b).symm
    _ = (a ⋆ (a ⊓ b)) + ((b ⋆ (b ⊓ a)) + (b ⊓ a)) := by
      rw [autometric_inf_add_inf b a]
    _ = ((a ⋆ (a ⊓ b)) + ((a ⊓ b) ⋆ b)) + (a ⊓ b) := by
      rw [inf_comm b a, autometric_comm b (a ⊓ b), add_assoc]
    _ = (a ⋆ b) + (a ⊓ b) := by rw [← autometric_eq_autometric_inf_add]

/-- Autometric distance between `a` and `b` equals the autometric distance between `a ⊔ b` and
`a ⊓ b`. -/
theorem autometric_eq_sup_autometric_inf (a b : A) : a ⋆ b = (a ⊔ b) ⋆ (a ⊓ b) := by
  refine le_antisymm ?_ ?_
  · rw [autometric_eq_autometric_inf_autometric a b,
      autometric_eq_sup_of_inf_eq_zero (autometric_inf_inf_eq_zero a b)]
    refine sup_le ?_ ?_
    · have h : (a ⊓ (a ⊔ b)) ⋆ (a ⊓ (a ⊓ b)) ≤ (a ⊔ b) ⋆ (a ⊓ b) :=
        isContraction_inf_left a (a ⊔ b) (a ⊓ b)
      rwa [inf_sup_self, inf_left_idem] at h
    · have h : (b ⊓ (a ⊔ b)) ⋆ (b ⊓ (a ⊓ b)) ≤ (a ⊔ b) ⋆ (a ⊓ b) :=
        isContraction_inf_left b (a ⊔ b) (a ⊓ b)
      have h1 : b ⊓ (a ⊔ b) = b := inf_eq_left.mpr le_sup_right
      have h2 : b ⊓ (a ⊓ b) = a ⊓ b := inf_eq_right.mpr inf_le_right
      rwa [h1, h2] at h
  · calc
      (a ⊔ b) ⋆ (a ⊓ b) = ((a ⋆ b) + (a ⊓ b)) ⋆ (0 + (a ⊓ b)) := by
        rw [← sup_eq_autometric_add_inf, zero_add]
      _ ≤ (a ⋆ b) ⋆ 0 := isContraction_add_right (a ⊓ b) (a ⋆ b) 0
      _ = a ⋆ b := autometric_zero_of_nonneg (autometric_nonneg a b)

/-- Autometric decomposition via distances to the join:
`a ⋆ b = (a ⋆ (a ⊔ b)) ⋆ (b ⋆ (a ⊔ b))`. -/
theorem autometric_eq_autometric_sup_autometric (a b : A) :
    a ⋆ b = (a ⋆ (a ⊔ b)) ⋆ (b ⋆ (a ⊔ b)) := by
  have ha : a ⋆ (a ⊔ b) = b ⋆ (a ⊓ b) := by
    rw [autometric_comm a (a ⊔ b), sup_comm, ← autometric_inf_eq_sup_autometric, inf_comm]
  have hb : b ⋆ (a ⊔ b) = a ⋆ (a ⊓ b) := by
    rw [autometric_comm b (a ⊔ b), ← autometric_inf_eq_sup_autometric]
  rw [ha, hb, autometric_comm (b ⋆ (a ⊓ b)), ← autometric_eq_autometric_inf_autometric]

/-- Left interval monotonicity of autometric distance: if `c ≤ a` and `a ≤ b`, then
`a ⋆ c ≤ b ⋆ c`. -/
theorem autometric_le_autometric_of_le_of_le {a b c : A} (hca : c ≤ a) (hab : a ≤ b) :
    a ⋆ c ≤ b ⋆ c := by
  have h : (a ⊓ b) ⋆ (a ⊓ c) ≤ b ⋆ c := isContraction_inf_left a b c
  rwa [inf_eq_left.mpr hab, inf_eq_right.mpr hca] at h

/-- Dual interval antitone property of autometric distance: if `a ≤ b` and `b ≤ c`, then
`b ⋆ c ≤ a ⋆ c`. -/
theorem autometric_le_autometric_of_le_of_le' {a b c : A} (hab : a ≤ b) (hbc : b ≤ c) :
    b ⋆ c ≤ a ⋆ c := by
  have h : (b ⊔ a) ⋆ (b ⊔ c) ≤ a ⋆ c := isContraction_sup_left b a c
  rwa [sup_eq_left.mpr hab, sup_eq_right.mpr hbc] at h

end Calculus

/-! ### General constructors for `ALMonoid` -/

/-- Constructs an `ALMonoid` on a linearly ordered commutative additive monoid from basic metric
and interval monotonicity conditions. -/
@[instance_reducible]
def ofLinearOrder {A : Type*} [AddCommMonoid A] [LinearOrder A] [IsOrderedAddMonoid A]
    [HasAutometric A]
    (hautometric_self : ∀ a : A, a ⋆ a = 0)
    (hautometric_nonneg : ∀ a b : A, 0 ≤ a ⋆ b)
    (hautometric_comm : ∀ a b : A, a ⋆ b = b ⋆ a)
    (hautometric_add_of_le : ∀ {a b : A}, b ≤ a → (a ⋆ b) + b = a)
    (hadd_left : ∀ a : A, IsAutometricContraction (a + ·))
    (hle_left : ∀ {x a y : A}, x ≤ a → a ≤ y → x ⋆ a ≤ x ⋆ y)
    (hle_right : ∀ {x a y : A}, x ≤ a → a ≤ y → a ⋆ y ≤ x ⋆ y)
    (hautometric_left : ∀ a : A, IsAutometricContraction (a ⋆ ·)) :
    ALMonoid A where
  add_sup a b c := by
    rcases le_total b c with hbc | hcb
    · rw [sup_eq_right.mpr hbc, sup_eq_right.mpr (add_le_add_right hbc a)]
    · rw [sup_eq_left.mpr hcb, sup_eq_left.mpr (add_le_add_right hcb a)]
  add_inf a b c := by
    rcases le_total b c with hbc | hcb
    · rw [inf_eq_left.mpr hbc, inf_eq_left.mpr (add_le_add_right hbc a)]
    · rw [inf_eq_right.mpr hcb, inf_eq_right.mpr (add_le_add_right hcb a)]
  autometric_inf_add a b := by
    rcases le_total a b with hab | hba
    · rw [inf_eq_left.mpr hab, sup_eq_right.mpr hab, hautometric_self, zero_add]
    · rw [inf_eq_right.mpr hba, sup_eq_left.mpr hba, hautometric_add_of_le hba]
  isContraction_add_left := hadd_left
  isContraction_sup_left a := by
    have hord : ∀ {x y : A}, x ≤ y → (a ⊔ x) ⋆ (a ⊔ y) ≤ x ⋆ y := by
      intro x y hxy
      rcases le_total a x with hax | hxa
      · rw [sup_eq_right.mpr hax, sup_eq_right.mpr (hax.trans hxy)]
      · rcases le_total y a with hya | hay
        · rw [sup_eq_left.mpr hxa, sup_eq_left.mpr hya, hautometric_self]
          exact hautometric_nonneg x y
        · rw [sup_eq_left.mpr hxa, sup_eq_right.mpr hay]
          exact hle_right hxa hay
    intro x y
    rcases le_total x y with hxy | hyx
    · exact hord hxy
    · rw [hautometric_comm (a ⊔ x) (a ⊔ y), hautometric_comm x y]
      exact hord hyx
  isContraction_inf_left a := by
    have hord : ∀ {x y : A}, x ≤ y → (a ⊓ x) ⋆ (a ⊓ y) ≤ x ⋆ y := by
      intro x y hxy
      rcases le_total a x with hax | hxa
      · rw [inf_eq_left.mpr hax, inf_eq_left.mpr (hax.trans hxy), hautometric_self]
        exact hautometric_nonneg x y
      · rcases le_total y a with hya | hay
        · rw [inf_eq_right.mpr hxa, inf_eq_right.mpr hya]
        · rw [inf_eq_right.mpr hxa, inf_eq_left.mpr hay, hautometric_comm x a]
          exact hautometric_comm a x ▸ hle_left hxa hay
    intro x y
    rcases le_total x y with hxy | hyx
    · exact hord hxy
    · rw [hautometric_comm (a ⊓ x) (a ⊓ y), hautometric_comm x y]
      exact hord hyx
  isContraction_autometric_left := hautometric_left
  autometric_sup_inf_eq_zero a b := by
    rcases le_total a b with hab | hba
    · rw [sup_eq_right.mpr hab, hautometric_self, inf_eq_right.mpr (hautometric_nonneg a b)]
    · rw [sup_eq_left.mpr hba, hautometric_self, inf_eq_left.mpr (hautometric_nonneg b a)]

/-- Constructs an `ALMonoid` on a lattice-ordered commutative additive group already equipped with
a `HasAutometric` instance satisfying `a ⋆ b = |a - b|`. -/
@[instance_reducible]
def ofLatticeAddCommGroup' {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    [HasAutometric G] (hautometric : ∀ a b : G, a ⋆ b = |a - b|) : ALMonoid G where
  add_sup a b c := _root_.add_sup b c a
  add_inf a b c := _root_.add_inf b c a
  autometric_inf_add a b := by
    rw [hautometric, abs_of_nonneg (sub_nonneg.mpr inf_le_left), sub_add_eq_add_sub,
      ← _root_.inf_add_sup a b, add_sub_cancel_left]
  isContraction_add_left a x y := by
    change (a + x) ⋆ (a + y) ≤ x ⋆ y
    rw [hautometric, hautometric, add_sub_add_left_eq_sub]
  isContraction_sup_left a x y := by
    change (a ⊔ x) ⋆ (a ⊔ y) ≤ x ⋆ y
    rw [hautometric, hautometric, sup_comm a x, sup_comm a y]
    exact abs_sup_sub_sup_le_abs x y a
  isContraction_inf_left a x y := by
    change (a ⊓ x) ⋆ (a ⊓ y) ≤ x ⋆ y
    rw [hautometric, hautometric, inf_comm a x, inf_comm a y]
    exact abs_inf_sub_inf_le_abs x y a
  isContraction_autometric_left a x y := by
    change (a ⋆ x) ⋆ (a ⋆ y) ≤ x ⋆ y
    rw [hautometric (a ⋆ x) (a ⋆ y), hautometric a x, hautometric a y, hautometric x y]
    calc
      |(|a - x| - |a - y|)| ≤ |(a - x) - (a - y)| := abs_abs_sub_abs_le (a - x) (a - y)
      _ = |y - x| := by rw [sub_sub_sub_cancel_left]
      _ = |x - y| := abs_sub_comm y x
  autometric_sup_inf_eq_zero a b := by
    rw [hautometric, hautometric, abs_sub_comm a (a ⊔ b), abs_sub_comm b (a ⊔ b),
      abs_of_nonneg (sub_nonneg.mpr le_sup_left), abs_of_nonneg (sub_nonneg.mpr le_sup_right),
      ← sub_sup a b (a ⊔ b), sub_self]

/-- Equips any lattice-ordered commutative additive group `G` with `a ⋆ b = |a - b|` as an
`ALMonoid`. -/
@[instance_reducible]
def ofLatticeAddCommGroup (G : Type*) [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    ALMonoid G :=
  let inst : HasAutometric G := ⟨fun a b => |a - b|⟩
  @ofLatticeAddCommGroup' G _ _ _ inst fun _ _ => rfl

end ALMonoid

/-! ### Concrete instances on `ℤ`, `ℚ`, and binary products -/

/-- Standard absolute-difference autometric `a ⋆ b = |a - b|` on `ℤ`. -/
instance instHasAutometricInt : HasAutometric ℤ where
  autometric a b := |a - b|

/-- Unfolding formula for the autometric distance on `ℤ`. -/
@[simp, grind =]
theorem int_autometric_eq (a b : ℤ) : a ⋆ b = |a - b| := rfl

/-- `ℤ` is an autometrized lattice-ordered monoid under `a ⋆ b = |a - b|`. -/
instance instALMonoidInt : ALMonoid ℤ :=
  ALMonoid.ofLatticeAddCommGroup' fun _ _ => rfl

/-- `ℤ` is a dually residuated lattice-ordered semigroup under `dsub a b = a - b`. -/
instance instDRlSemigroupInt : DRlSemigroup ℤ :=
  DRlSemigroup.ofLatticeAddCommGroup ℤ

/-- Unfolding formula for dual residuation on `ℤ`. -/
@[simp, grind =]
theorem int_dsub_eq (a b : ℤ) : DRlSemigroup.dsub a b = a - b := rfl

/-- `ℤ` is a representable `DRlSemigroup`. -/
instance instIsRepresentableDRlSemigroupInt : DRlSemigroup.IsRepresentable ℤ where
  dsub_sup_zero_inf_eq_zero a b := by
    change ((a - b) ⊔ 0) ⊓ ((b - a) ⊔ 0) = 0
    have hneg : b - a = -(a - b) := (neg_sub a b).symm
    rw [hneg]
    exact posPart_inf_negPart_eq_zero (a - b)

/-- Standard absolute-difference autometric `a ⋆ b = |a - b|` on `ℚ`. -/
instance instHasAutometricRat : HasAutometric ℚ where
  autometric a b := |a - b|

/-- Unfolding formula for the autometric distance on `ℚ`. -/
@[simp, grind =]
theorem rat_autometric_eq (a b : ℚ) : a ⋆ b = |a - b| := rfl

/-- `ℚ` is an autometrized lattice-ordered monoid under `a ⋆ b = |a - b|`. -/
instance instALMonoidRat : ALMonoid ℚ :=
  ALMonoid.ofLatticeAddCommGroup' fun _ _ => rfl

namespace ALMonoid

/-- Unconstrained left monotonicity `a ≤ b → a ⋆ c ≤ b ⋆ c` fails on nonnegative integers
(`a = 0, b = 1, c = 2`). -/
theorem not_forall_autometric_mono_left_nonneg :
    ¬ ∀ a b c : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ b → a ⋆ c ≤ b ⋆ c := by
  intro h
  have hbad := h 0 1 2 (by decide) (by decide) (by decide) (by decide)
  rw [int_autometric_eq, int_autometric_eq] at hbad
  revert hbad
  decide

/-- Unconstrained left monotonicity `a ≤ b → a ⋆ c ≤ b ⋆ c` fails on `ℤ`. -/
theorem not_forall_autometric_mono_left : ¬ ∀ a b c : ℤ, a ≤ b → a ⋆ c ≤ b ⋆ c := by
  intro h
  exact not_forall_autometric_mono_left_nonneg fun a b c _ _ _ hab => h a b c hab

end ALMonoid

/-- Componentwise autometric operation on a binary product `A × B`. -/
instance instHasAutometricProd {A B : Type*} [HasAutometric A] [HasAutometric B] :
    HasAutometric (A × B) where
  autometric x y := (x.1 ⋆ y.1, x.2 ⋆ y.2)

/-- First projection of the product autometric operation. -/
@[simp, grind =]
theorem prod_autometric_fst {A B : Type*} [HasAutometric A] [HasAutometric B] (x y : A × B) :
    (x ⋆ y).1 = x.1 ⋆ y.1 := rfl

/-- Second projection of the product autometric operation. -/
@[simp, grind =]
theorem prod_autometric_snd {A B : Type*} [HasAutometric A] [HasAutometric B] (x y : A × B) :
    (x ⋆ y).2 = x.2 ⋆ y.2 := rfl

/-- Constructor formula for the product autometric operation. -/
@[simp, grind =]
theorem prod_autometric_mk {A B : Type*} [HasAutometric A] [HasAutometric B]
    (a₁ a₂ : A) (b₁ b₂ : B) : (a₁, b₁) ⋆ (a₂, b₂) = (a₁ ⋆ a₂, b₁ ⋆ b₂) := rfl

/-- Binary products of autometrized lattice-ordered monoids are autometrized lattice-ordered
monoids under componentwise operations. -/
instance instALMonoidProd {A B : Type*} [ALMonoid A] [ALMonoid B] : ALMonoid (A × B) where
  add_sup x y z := Prod.ext (ALMonoid.add_sup x.1 y.1 z.1) (ALMonoid.add_sup x.2 y.2 z.2)
  add_inf x y z := Prod.ext (ALMonoid.add_inf x.1 y.1 z.1) (ALMonoid.add_inf x.2 y.2 z.2)
  autometric_inf_add x y :=
    Prod.ext (ALMonoid.autometric_inf_add x.1 y.1) (ALMonoid.autometric_inf_add x.2 y.2)
  isContraction_add_left a x y :=
    ⟨ALMonoid.isContraction_add_left a.1 x.1 y.1, ALMonoid.isContraction_add_left a.2 x.2 y.2⟩
  isContraction_sup_left a x y :=
    ⟨ALMonoid.isContraction_sup_left a.1 x.1 y.1, ALMonoid.isContraction_sup_left a.2 x.2 y.2⟩
  isContraction_inf_left a x y :=
    ⟨ALMonoid.isContraction_inf_left a.1 x.1 y.1, ALMonoid.isContraction_inf_left a.2 x.2 y.2⟩
  isContraction_autometric_left a x y :=
    ⟨ALMonoid.isContraction_autometric_left a.1 x.1 y.1,
      ALMonoid.isContraction_autometric_left a.2 x.2 y.2⟩
  autometric_sup_inf_eq_zero x y :=
    Prod.ext (ALMonoid.autometric_sup_inf_eq_zero x.1 y.1)
      (ALMonoid.autometric_sup_inf_eq_zero x.2 y.2)

/-! ### Gödel / Brouwerian chain AL-monoid (`GodelChain L`) -/

/-- Type wrapper equipping a bounded-below linear order `L` with its Brouwerian / Gödel chain
`ALMonoid` structure: `0 = ⊥`, `a + b = a ⊔ b`, and `a ⋆ b = if a = b then ⊥ else a ⊔ b`. -/
@[ext]
structure GodelChain (L : Type*) where
  /-- Wraps an element of `L` into `GodelChain L`. -/
  ofGodel ::
  /-- Extracts the underlying element of `L` from `GodelChain L`. -/
  toGodel : L

namespace GodelChain

/-- Unwrapping a wrapped element of `GodelChain L` returns the original element. -/
@[simp]
theorem toGodel_ofGodel {L : Type*} (x : L) : (ofGodel x).toGodel = x := rfl

/-- Wrapping the underlying element of `a : GodelChain L` recovers `a`. -/
@[simp]
theorem ofGodel_toGodel {L : Type*} (a : GodelChain L) : ofGodel a.toGodel = a := rfl

/-- Canonical equivalence between `GodelChain L` and `L`. -/
def equivGodel (L : Type*) : GodelChain L ≃ L where
  toFun := toGodel
  invFun := ofGodel
  left_inv := ofGodel_toGodel
  right_inv := toGodel_ofGodel

/-- Forward evaluation of `equivGodel`. -/
@[simp, grind =]
theorem equivGodel_apply {L : Type*} (a : GodelChain L) : equivGodel L a = a.toGodel := rfl

/-- Inverse evaluation of `equivGodel`. -/
@[simp, grind =]
theorem equivGodel_symm_apply {L : Type*} (x : L) : (equivGodel L).symm x = ofGodel x := rfl

/-- Order relation on `GodelChain L` induced from `L`. -/
instance instLE {L : Type*} [LE L] : LE (GodelChain L) where
  le a b := a.toGodel ≤ b.toGodel

/-- Strict order relation on `GodelChain L` induced from `L`. -/
instance instLT {L : Type*} [LT L] : LT (GodelChain L) where
  lt a b := a.toGodel < b.toGodel

/-- Order comparison on wrapped elements of `GodelChain L`. -/
@[simp, grind =]
theorem ofGodel_le_ofGodel {L : Type*} [LE L] {x y : L} :
    ofGodel x ≤ ofGodel y ↔ x ≤ y := Iff.rfl

/-- Order comparison on unwrapped elements of `GodelChain L`. -/
@[simp, grind =]
theorem toGodel_le_toGodel {L : Type*} [LE L] {a b : GodelChain L} :
    a.toGodel ≤ b.toGodel ↔ a ≤ b := Iff.rfl

/-- Strict order comparison on wrapped elements of `GodelChain L`. -/
@[simp, grind =]
theorem ofGodel_lt_ofGodel {L : Type*} [LT L] {x y : L} :
    ofGodel x < ofGodel y ↔ x < y := Iff.rfl

/-- Strict order comparison on unwrapped elements of `GodelChain L`. -/
@[simp, grind =]
theorem toGodel_lt_toGodel {L : Type*} [LT L] {a b : GodelChain L} :
    a.toGodel < b.toGodel ↔ a < b := Iff.rfl

/-- Linear order on `GodelChain L` induced from `[LinearOrder L]`. -/
instance instLinearOrder {L : Type*} [LinearOrder L] : LinearOrder (GodelChain L) where
  le_refl a := _root_.le_refl a.toGodel
  le_trans _ _ _ := _root_.le_trans
  lt_iff_le_not_ge a b := _root_.lt_iff_le_not_ge (a := a.toGodel) (b := b.toGodel)
  le_antisymm _ _ hab hba := GodelChain.ext (_root_.le_antisymm hab hba)
  le_total a b := by
    change a.toGodel ≤ b.toGodel ∨ b.toGodel ≤ a.toGodel
    exact _root_.le_total a.toGodel b.toGodel
  max a b := ofGodel (a.toGodel ⊔ b.toGodel)
  min a b := ofGodel (a.toGodel ⊓ b.toGodel)
  max_def a b := by
    ext
    change a.toGodel ⊔ b.toGodel = (if a.toGodel ≤ b.toGodel then b else a).toGodel
    split_ifs with h
    · exact sup_eq_right.mpr h
    · exact sup_eq_left.mpr (le_of_not_ge h)
  min_def a b := by
    ext
    change a.toGodel ⊓ b.toGodel = (if a.toGodel ≤ b.toGodel then a else b).toGodel
    split_ifs with h
    · exact inf_eq_left.mpr h
    · exact inf_eq_right.mpr (le_of_not_ge h)
  toDecidableLE a b := decidable_of_iff (a.toGodel ≤ b.toGodel) Iff.rfl
  toDecidableLT a b := decidable_of_iff (a.toGodel < b.toGodel) Iff.rfl
  toDecidableEq a b := decidable_of_iff (a.toGodel = b.toGodel) GodelChain.ext_iff.symm

/-- Projection of binary joins on `GodelChain L`. -/
@[simp, grind =]
theorem toGodel_sup {L : Type*} [LinearOrder L] (a b : GodelChain L) :
    (a ⊔ b).toGodel = a.toGodel ⊔ b.toGodel := rfl

/-- Projection of binary meets on `GodelChain L`. -/
@[simp, grind =]
theorem toGodel_inf {L : Type*} [LinearOrder L] (a b : GodelChain L) :
    (a ⊓ b).toGodel = a.toGodel ⊓ b.toGodel := rfl

/-- Bottom element on `GodelChain L` induced from `[OrderBot L]`. -/
instance instOrderBot {L : Type*} [LE L] [OrderBot L] : OrderBot (GodelChain L) where
  bot := ofGodel ⊥
  bot_le a := bot_le (a := a.toGodel)

/-- Projection of `⊥` on `GodelChain L`. -/
@[simp, grind =]
theorem toGodel_bot {L : Type*} [LE L] [OrderBot L] : (⊥ : GodelChain L).toGodel = ⊥ := rfl

/-- Zero element `0 = ⊥` on `GodelChain L`. -/
instance instZero {L : Type*} [LE L] [OrderBot L] : Zero (GodelChain L) where
  zero := ⊥

/-- Addition `a + b = a ⊔ b` on `GodelChain L`. -/
instance instAdd {L : Type*} [LinearOrder L] : Add (GodelChain L) where
  add a b := a ⊔ b

/-- In `GodelChain L`, `0` coincides with `⊥`. -/
theorem zero_eq_bot {L : Type*} [LE L] [OrderBot L] : (0 : GodelChain L) = ⊥ := rfl

/-- In `GodelChain L`, addition coincides with binary join: `a + b = a ⊔ b`. -/
theorem add_eq_sup {L : Type*} [LinearOrder L] (a b : GodelChain L) :
    a + b = a ⊔ b := rfl

/-- Commutative idempotent additive monoid on `GodelChain L` with `0 = ⊥` and `a + b = a ⊔ b`. -/
instance instAddCommMonoid {L : Type*} [LinearOrder L] [OrderBot L] :
    AddCommMonoid (GodelChain L) where
  nsmul := nsmulRec
  add_assoc := sup_assoc
  zero_add := bot_sup_eq
  add_zero := sup_bot_eq
  add_comm := sup_comm

/-- `GodelChain L` is an ordered additive monoid under join-addition. -/
instance instIsOrderedAddMonoid {L : Type*} [LinearOrder L] [OrderBot L] :
    IsOrderedAddMonoid (GodelChain L) where
  add_le_add_left _ _ hab c := sup_le_sup_right hab c

/-- Brouwerian symmetric difference autometric on `GodelChain L`:
`a ⋆ b = if a = b then ⊥ else a ⊔ b`. -/
instance instHasAutometric {L : Type*} [LinearOrder L] [OrderBot L] :
    HasAutometric (GodelChain L) where
  autometric a b := by
    classical
    exact if a = b then ⊥ else a ⊔ b

/-- Unfolding formula for the autometric operation on `GodelChain L`. -/
theorem autometric_def {L : Type*} [LinearOrder L] [OrderBot L] (a b : GodelChain L) :
    a ⋆ b = (by classical exact if a = b then ⊥ else a ⊔ b) := rfl

/-- For distinct elements of `GodelChain L`, their autometric distance is their join `a ⊔ b`. -/
theorem autometric_eq_sup_of_ne {L : Type*} [LinearOrder L] [OrderBot L] {a b : GodelChain L}
    (h : a ≠ b) : a ⋆ b = a ⊔ b := by
  rw [autometric_def]
  split_ifs with heq
  · exact absurd heq h
  · rfl

/-- Self-distance on `GodelChain L` equals `⊥`. -/
theorem autometric_self_eq_bot {L : Type*} [LinearOrder L] [OrderBot L] (a : GodelChain L) :
    a ⋆ a = ⊥ := by
  rw [autometric_def]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Self-distance on `GodelChain L` equals `0`. -/
@[grind =]
theorem autometric_self {L : Type*} [LinearOrder L] [OrderBot L] (a : GodelChain L) :
    a ⋆ a = 0 :=
  autometric_self_eq_bot a

/-- Autometric distance on `GodelChain L` is bounded above by binary join. -/
theorem autometric_le_sup {L : Type*} [LinearOrder L] [OrderBot L]
    (a b : GodelChain L) : a ⋆ b ≤ a ⊔ b := by
  rw [autometric_def]
  split_ifs
  · exact bot_le
  · exact le_rfl

/-- Every Gödel / Brouwerian chain `GodelChain L` is an `ALMonoid`. -/
instance instALMonoid {L : Type*} [LinearOrder L] [OrderBot L] : ALMonoid (GodelChain L) :=
  ALMonoid.ofLinearOrder
    autometric_self_eq_bot
    (fun _ _ => bot_le)
    (fun a b => by
      by_cases hab : a = b
      · subst hab
        rfl
      · rw [autometric_eq_sup_of_ne hab, autometric_eq_sup_of_ne (Ne.symm hab), sup_comm])
    (fun {a b} hba => by
      rw [add_eq_sup]
      by_cases hab : a = b
      · subst hab
        rw [autometric_self_eq_bot, bot_sup_eq]
      · rw [autometric_eq_sup_of_ne hab, sup_assoc, sup_idem, sup_eq_left.mpr hba])
    (fun a x y => by
      change (a + x) ⋆ (a + y) ≤ x ⋆ y
      rw [add_eq_sup, add_eq_sup]
      by_cases hxy : x = y
      · subst hxy
        rw [autometric_self_eq_bot, autometric_self_eq_bot]
      · rcases lt_or_ge (x ⊔ y) a with ha | ha
        · rw [sup_eq_left.mpr (le_sup_left.trans ha.le),
            sup_eq_left.mpr (le_sup_right.trans ha.le), autometric_self_eq_bot]
          exact bot_le
        · rw [autometric_eq_sup_of_ne hxy]
          exact (autometric_le_sup (a ⊔ x) (a ⊔ y)).trans
            (sup_le (sup_le ha le_sup_left) (sup_le ha le_sup_right)))
    (fun {x a y} hxa hay => by
      by_cases hxy : x = y
      · subst hxy
        rw [le_antisymm hxa hay, autometric_self_eq_bot]
      · rw [autometric_eq_sup_of_ne hxy]
        exact (autometric_le_sup x a).trans (sup_le le_sup_left (hay.trans le_sup_right)))
    (fun {x a y} hxa hay => by
      by_cases hxy : x = y
      · subst hxy
        rw [le_antisymm hay hxa, autometric_self_eq_bot]
      · rw [autometric_eq_sup_of_ne hxy]
        exact (autometric_le_sup a y).trans (sup_le (hay.trans le_sup_right) le_sup_right))
    (fun a x y => by
      change (a ⋆ x) ⋆ (a ⋆ y) ≤ x ⋆ y
      by_cases hxy : x = y
      · subst hxy
        rw [autometric_self_eq_bot, autometric_self_eq_bot]
      · rcases lt_or_ge (x ⊔ y) a with ha | ha
        · have hax : a ≠ x := (le_sup_left.trans_lt ha).ne'
          have hay : a ≠ y := (le_sup_right.trans_lt ha).ne'
          rw [autometric_eq_sup_of_ne hax, autometric_eq_sup_of_ne hay,
            sup_eq_left.mpr (le_sup_left.trans ha.le),
            sup_eq_left.mpr (le_sup_right.trans ha.le), autometric_self_eq_bot]
          exact bot_le
        · rw [autometric_eq_sup_of_ne hxy]
          exact (autometric_le_sup (a ⋆ x) (a ⋆ y)).trans
            (sup_le ((autometric_le_sup a x).trans (sup_le ha le_sup_left))
              ((autometric_le_sup a y).trans (sup_le ha le_sup_right))))

end GodelChain

end Papers.arxiv_2402_01907
