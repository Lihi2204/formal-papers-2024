module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier García-Martínez, Andrea Montoli,
   Diana Rodelo, Tim Van der Linden, "A comparison between weakly protomodular and protomodular
   objects in unital categories", arXiv:2409.19076, https://arxiv.org/abs/2409.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.LeftLoop
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.GaloisConnection.Defs

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Left Pseudocancellative Unital Magmas (`arXiv:2409.19076`, §2)

Formalization of left pseudocancellative unital magmas (LPMs) and their elementary theory from
Section 2 of `arXiv:2409.19076`, bridged cleanly to the canonical `LeftLoop` class in
`PaperLib.Algebra.Loop.LeftLoop`:

1. **Definition & `LeftLoop` bridge (`LeftPseudocancellativeMagma`,
   `LeftLoop.toLeftPseudocancellativeMagma`)**:
   an LPM is a unital magma `[MulOneClass X]` equipped with left division `ldiv` satisfying
   `x * ldiv x y = y`. Every `LeftLoop` (hence every `Loop`, `Group`, `PUnit`, and product of left
   loops) is canonically an LPM without `MulOneClass` diamonds.
2. **Proposition (`\label{Prop with 3 pps}`, L159–173)**:
   left multiplication is surjective (`mul_left_surjective`), left division is injective
   (`ldiv_left_injective`), `1 \ x = x` (`one_ldiv` / `ldiv_one_eq_id`), and `x \ y = 1 → x = y`
   (`eq_of_ldiv_eq_one`).
3. **Finite collapse (`Corollary`, L175–180)**:
   every finite LPM is a `LeftLoop` (`finiteLPMToLeftLoop`, `lpm_ldiv_mul_cancel_of_finite`).
4. **Construction from left-injective division (`Proposition`, L182–196)**:
   any set `(X, e, ldiv)` satisfying `hinj`, `ldiv e x = x`, and `ldiv x y = e → x = y` carries an
   LPM structure (`ofInjectiveLdiv`).
5. **Subalgebras, homomorphisms, and products (`LPMSubalgebra`, `LPMHom`,
   `lpmHomOfMulOneClassHom`)**:
   generated closure, induction, kernels, ranges, and automatic `ldiv`-preservation for
   `MulOneClass` homomorphisms into left loops.

## Main declarations

- `Papers.arxiv_2409_19076.LeftPseudocancellativeMagma`,
  `Papers.arxiv_2409_19076.leftLoopToLPM`,
  `Papers.arxiv_2409_19076.LeftPseudocancellativeMagma.instProd`,
  `Papers.arxiv_2409_19076.LeftPseudocancellativeMagma.instPi`: LPM class and canonical bridges.
- `Papers.arxiv_2409_19076.LeftPseudocancellativeMagma.mul_left_surjective`,
  `Papers.arxiv_2409_19076.LeftPseudocancellativeMagma.ldiv_left_injective`,
  `Papers.arxiv_2409_19076.LeftPseudocancellativeMagma.one_ldiv`,
  `Papers.arxiv_2409_19076.LeftPseudocancellativeMagma.ldiv_one_eq_id`,
  `Papers.arxiv_2409_19076.LeftPseudocancellativeMagma.eq_of_ldiv_eq_one`,
  `Papers.arxiv_2409_19076.finiteLPMToLeftLoop`,
  `Papers.arxiv_2409_19076.lpm_ldiv_mul_cancel_of_finite`,
  `Papers.arxiv_2409_19076.LeftPseudocancellativeMagma.ofInjectiveLdiv`.
- `Papers.arxiv_2409_19076.LPMSubalgebra`, `Papers.arxiv_2409_19076.LPMHom`,
  `Papers.arxiv_2409_19076.lpmHomOfMulOneClassHom`.

## Source correspondence

`Weakly_protomodular.tex` (`arXiv:2409.19076`):
- Definitions (L149–156): `LeftPseudocancellativeMagma`, `leftLoopToLPM`.
- `\label{Prop with 3 pps}` (L159–173): `LeftPseudocancellativeMagma.mul_left_surjective`,
  `LeftPseudocancellativeMagma.ldiv_left_injective`, `LeftPseudocancellativeMagma.one_ldiv`,
  `LeftPseudocancellativeMagma.ldiv_one_eq_id`, `LeftPseudocancellativeMagma.eq_of_ldiv_eq_one`.
- Corollary (L175–180): `finiteLPMToLeftLoop`, `lpm_ldiv_mul_cancel_of_finite`.
- Proposition (L182–196): `LeftPseudocancellativeMagma.ofInjectiveLdiv`,
  `LeftPseudocancellativeMagma.ofInjectiveLdiv_one`,
  `LeftPseudocancellativeMagma.ofInjectiveLdiv_ldiv`,
  `LeftPseudocancellativeMagma.ofInjectiveLdiv_mul_ldiv`,
  `LeftPseudocancellativeMagma.ofInjectiveLdiv_mul_of_not_mem_range`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19076

universe u v w

/-! ### Left Pseudocancellative Unital Magmas and `LeftLoop` Bridge -/

/-- A left pseudocancellative unital magma (LPM) is a unital magma `(X, *, 1)` equipped with a
left division operation `ldiv` satisfying `x * ldiv x y = y` for all `x, y : X`. -/
class LeftPseudocancellativeMagma (X : Type u) extends MulOneClass X where
  /-- Left division `ldiv x y`, a chosen right solution `z` to `x * z = y`. -/
  ldiv : X → X → X
  /-- Left multiplication cancels left division: `x * ldiv x y = y`. -/
  mul_ldiv_cancel : ∀ x y : X, x * ldiv x y = y

attribute [simp, grind =] LeftPseudocancellativeMagma.mul_ldiv_cancel

/-- Every `LeftLoop` is canonically a left pseudocancellative unital magma, preserving its
underlying `MulOneClass` without diamonds. -/
instance (priority := 100) leftLoopToLPM {Q : Type u} [LeftLoop Q] :
    LeftPseudocancellativeMagma Q where
  ldiv := LeftQuasigroup.ldiv
  mul_ldiv_cancel := LeftQuasigroup.mul_ldiv_cancel

/-- Left division in `leftLoopToLPM` coincides definitionally with `LeftQuasigroup.ldiv`. -/
@[simp] theorem leftLoop_lpm_ldiv_eq {Q : Type u} [LeftLoop Q] (x y : Q) :
    LeftPseudocancellativeMagma.ldiv x y = LeftQuasigroup.ldiv x y := rfl

namespace LeftPseudocancellativeMagma

section Basic

variable {X : Type u} [LeftPseudocancellativeMagma X]

/-- Left multiplication by any element `y : X` in an LPM is surjective. -/
theorem mul_left_surjective (y : X) : Function.Surjective (y * ·) :=
  fun x ↦ ⟨ldiv y x, mul_ldiv_cancel y x⟩

/-- Left division by any element `y : X` in an LPM is injective. -/
theorem ldiv_left_injective (y : X) : Function.Injective (ldiv y) := fun x₁ x₂ h ↦ by
  have hm := congrArg (y * ·) h
  simpa only [mul_ldiv_cancel] using hm

/-- Dividing by the identity on the left acts as the identity map: `ldiv 1 x = x`. -/
@[simp, grind =] theorem one_ldiv (x : X) : ldiv 1 x = x := by
  calc
    ldiv 1 x = 1 * ldiv 1 x := (one_mul (ldiv 1 x)).symm
    _ = x := mul_ldiv_cancel 1 x

/-- Left division by `1` in an LPM equals the identity function `id`. -/
theorem ldiv_one_eq_id : (ldiv (1 : X)) = _root_.id :=
  funext one_ldiv

/-- In any LPM, `ldiv x y = 1` implies `x = y`. -/
theorem eq_of_ldiv_eq_one {x y : X} (h : ldiv x y = 1) : x = y := by
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * ldiv x y := by rw [h]
    _ = y := mul_ldiv_cancel x y

end Basic

section OfInjectiveLdiv

/-- Constructs a `LeftPseudocancellativeMagma` on `X` from an identity candidate `e : X` and a
left-injective division map `ldiv : X → X → X` satisfying `ldiv e x = x` and
`ldiv x y = e → x = y`. -/
@[instance_reducible] noncomputable def ofInjectiveLdiv (X : Type u) (e : X) (ldiv : X → X → X)
    (hinj : ∀ y, Function.Injective (ldiv y)) (h1 : ∀ x, ldiv e x = x)
    (h2 : ∀ x y, ldiv x y = e → x = y) : LeftPseudocancellativeMagma X := by
  classical
  let mul : X → X → X := fun y x ↦ if h : ∃ z, ldiv y z = x then h.choose else y
  have hone : ∀ x, mul e x = x := fun x ↦ by
    dsimp only [mul]
    split_ifs with hex
    · exact hinj e (hex.choose_spec.trans (h1 x).symm)
    · exact absurd ⟨x, h1 x⟩ hex
  have hmul_one : ∀ y, mul y e = y := fun y ↦ by
    dsimp only [mul]
    split_ifs with hex
    · exact (h2 y hex.choose hex.choose_spec).symm
    · rfl
  have hcancel : ∀ x y, mul x (ldiv x y) = y := fun x y ↦ by
    dsimp only [mul]
    split_ifs with hex
    · exact hinj x hex.choose_spec
    · exact absurd ⟨y, rfl⟩ hex
  exact
    { one := e
      mul := mul
      ldiv := ldiv
      one_mul := hone
      mul_one := hmul_one
      mul_ldiv_cancel := hcancel }

/-- The identity element of `ofInjectiveLdiv` is `e`. -/
theorem ofInjectiveLdiv_one (X : Type u) (e : X) (ldiv : X → X → X)
    (hinj : ∀ y, Function.Injective (ldiv y)) (h1 : ∀ x, ldiv e x = x)
    (h2 : ∀ x y, ldiv x y = e → x = y) :
    have _inst := ofInjectiveLdiv X e ldiv hinj h1 h2
    (1 : X) = e := rfl

/-- The left division of `ofInjectiveLdiv` is `ldiv`. -/
theorem ofInjectiveLdiv_ldiv (X : Type u) (e : X) (ldiv : X → X → X)
    (hinj : ∀ y, Function.Injective (ldiv y)) (h1 : ∀ x, ldiv e x = x)
    (h2 : ∀ x y, ldiv x y = e → x = y) (x y : X) :
    have _inst := ofInjectiveLdiv X e ldiv hinj h1 h2
    LeftPseudocancellativeMagma.ldiv x y = ldiv x y := rfl

/-- Multiplication in `ofInjectiveLdiv` on a value `ldiv y z` recovers `z`. -/
theorem ofInjectiveLdiv_mul_ldiv (X : Type u) (e : X) (ldiv : X → X → X)
    (hinj : ∀ y, Function.Injective (ldiv y)) (h1 : ∀ x, ldiv e x = x)
    (h2 : ∀ x y, ldiv x y = e → x = y) (y z : X) :
    have _inst := ofInjectiveLdiv X e ldiv hinj h1 h2
    y * ldiv y z = z := by
  intro _inst
  exact mul_ldiv_cancel y z

/-- Multiplication in `ofInjectiveLdiv` by `y` on an element outside `Set.range (ldiv y)`
returns `y`. -/
theorem ofInjectiveLdiv_mul_of_not_mem_range (X : Type u) (e : X) (ldiv : X → X → X)
    (hinj : ∀ y, Function.Injective (ldiv y)) (h1 : ∀ x, ldiv e x = x)
    (h2 : ∀ x y, ldiv x y = e → x = y) {y x : X} (hx : x ∉ Set.range (ldiv y)) :
    have _inst := ofInjectiveLdiv X e ldiv hinj h1 h2
    y * x = y := by
  intro _inst
  classical
  change (if h : ∃ z, ldiv y z = x then h.choose else y) = y
  split_ifs with h
  · exact absurd h hx
  · rfl

end OfInjectiveLdiv

section Products

/-- Direct product of two LPMs, with coordinatewise operations (agreeing definitionally with
`Prod.instLeftLoop` on left loops). -/
instance instProd {X : Type u} {Y : Type v}
    [LeftPseudocancellativeMagma X] [LeftPseudocancellativeMagma Y] :
    LeftPseudocancellativeMagma (X × Y) where
  ldiv p q := (ldiv p.1 q.1, ldiv p.2 q.2)
  mul_ldiv_cancel _ _ := _root_.Prod.ext (mul_ldiv_cancel _ _) (mul_ldiv_cancel _ _)

/-- First coordinate of left division in a product of LPMs. -/
@[simp, grind =] theorem prod_ldiv_fst {X : Type u} {Y : Type v}
    [LeftPseudocancellativeMagma X] [LeftPseudocancellativeMagma Y] (p q : X × Y) :
    (ldiv p q).1 = ldiv p.1 q.1 := rfl

/-- Second coordinate of left division in a product of LPMs. -/
@[simp, grind =] theorem prod_ldiv_snd {X : Type u} {Y : Type v}
    [LeftPseudocancellativeMagma X] [LeftPseudocancellativeMagma Y] (p q : X × Y) :
    (ldiv p q).2 = ldiv p.2 q.2 := rfl

/-- Dependent product of LPMs, with coordinatewise operations. -/
instance instPi {J : Type u} (F : J → Type v) [∀ j, LeftPseudocancellativeMagma (F j)] :
    LeftPseudocancellativeMagma (∀ j, F j) where
  ldiv x y j := ldiv (x j) (y j)
  mul_ldiv_cancel x y := funext fun j ↦ mul_ldiv_cancel (x j) (y j)

/-- Evaluation of left division in a dependent product of LPMs. -/
@[simp, grind =] theorem pi_ldiv_apply {J : Type u} {F : J → Type v}
    [∀ j, LeftPseudocancellativeMagma (F j)] (x y : ∀ j, F j) (j : J) :
    ldiv x y j = ldiv (x j) (y j) := rfl

end Products

end LeftPseudocancellativeMagma

/-! ### Finite Collapse of LPMs to Left Loops -/

/-- Every finite left pseudocancellative unital magma admits a canonical `LeftLoop` structure
sharing the exact underlying `MulOneClass`. -/
@[instance_reducible] def finiteLPMToLeftLoop (X : Type u)
    [LeftPseudocancellativeMagma X] [Finite X] : LeftLoop X :=
  LeftLoop.ofLeftQuasigroup
    { toMul := MulOneClass.toMul
      ldiv := LeftPseudocancellativeMagma.ldiv
      mul_ldiv_cancel := LeftPseudocancellativeMagma.mul_ldiv_cancel
      ldiv_mul_cancel := fun x y ↦
        (LeftPseudocancellativeMagma.mul_left_surjective x).bijective_of_nat_card_le
          le_rfl |>.injective (LeftPseudocancellativeMagma.mul_ldiv_cancel x (x * y)) }
    rfl

/-- In any finite LPM, left division cancels left multiplication on the left. -/
theorem lpm_ldiv_mul_cancel_of_finite {X : Type u} [LeftPseudocancellativeMagma X] [Finite X]
    (x y : X) : LeftPseudocancellativeMagma.ldiv x (x * y) = y :=
  let _inst := finiteLPMToLeftLoop X
  LeftQuasigroup.ldiv_mul_cancel x y

/-! ### Subalgebras of Left Pseudocancellative Magmas -/

/-- A subalgebra of a left pseudocancellative magma `X` is a subset containing `1` and closed
under multiplication and left division. -/
structure LPMSubalgebra (X : Type u) [LeftPseudocancellativeMagma X] where
  /-- The underlying carrier set of the subalgebra. -/
  carrier : Set X
  /-- A subalgebra contains the identity element `1`. -/
  one_mem' : (1 : X) ∈ carrier
  /-- A subalgebra is closed under multiplication. -/
  mul_mem' : ∀ ⦃x y : X⦄, x ∈ carrier → y ∈ carrier → x * y ∈ carrier
  /-- A subalgebra is closed under left division. -/
  ldiv_mem' : ∀ ⦃x y : X⦄, x ∈ carrier → y ∈ carrier →
    LeftPseudocancellativeMagma.ldiv x y ∈ carrier

namespace LPMSubalgebra

section Basic

variable {X : Type u} [LeftPseudocancellativeMagma X]

/-- `SetLike` instance for `LPMSubalgebra`. -/
instance : SetLike (LPMSubalgebra X) X where
  coe s := s.carrier
  coe_injective p q h := by cases p; cases q; congr

/-- `PartialOrder` instance on `LPMSubalgebra` induced by set inclusion. -/
instance : PartialOrder (LPMSubalgebra X) := .ofSetLike (LPMSubalgebra X)

/-- `SubmonoidClass` instance for `LPMSubalgebra`. -/
instance : SubmonoidClass (LPMSubalgebra X) X where
  one_mem := LPMSubalgebra.one_mem'
  mul_mem {s _ _} hx hy := s.mul_mem' hx hy

/-- Membership in `S.carrier` is equivalent to membership in `S`. -/
@[simp] theorem mem_carrier {S : LPMSubalgebra X} {x : X} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

/-- Two subalgebras of an LPM are equal iff they have the same elements. -/
@[ext] theorem ext {S T : LPMSubalgebra X} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- A subalgebra of an LPM is closed under left division. -/
theorem ldiv_mem (S : LPMSubalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    LeftPseudocancellativeMagma.ldiv x y ∈ S :=
  S.ldiv_mem' hx hy

/-- Every `LPMSubalgebra` inherits a `LeftPseudocancellativeMagma` structure. -/
instance instLeftPseudocancellativeMagma (S : LPMSubalgebra X) :
    LeftPseudocancellativeMagma S where
  ldiv x y := ⟨LeftPseudocancellativeMagma.ldiv x.1 y.1, S.ldiv_mem x.2 y.2⟩
  mul_ldiv_cancel x y := Subtype.ext (LeftPseudocancellativeMagma.mul_ldiv_cancel x.1 y.1)

/-- Coercion of multiplication in an `LPMSubalgebra`. -/
@[simp, norm_cast] theorem coe_mul (S : LPMSubalgebra X) (x y : S) :
    ((x * y : S) : X) = (x : X) * (y : X) := rfl

/-- Coercion of left division in an `LPMSubalgebra`. -/
@[simp, norm_cast] theorem coe_ldiv (S : LPMSubalgebra X) (x y : S) :
    ((LeftPseudocancellativeMagma.ldiv x y : S) : X) =
      LeftPseudocancellativeMagma.ldiv (x : X) (y : X) := rfl

/-- Every `LPMSubalgebra` of a `LeftLoop` inherits a `LeftLoop` structure sharing the underlying
`MulOneClass`. -/
instance instLeftLoop {Q : Type u} [LeftLoop Q] (S : LPMSubalgebra Q) : LeftLoop S :=
  LeftLoop.ofLeftQuasigroup
    { toMul := MulOneClass.toMul
      ldiv := LeftPseudocancellativeMagma.ldiv
      mul_ldiv_cancel := LeftPseudocancellativeMagma.mul_ldiv_cancel
      ldiv_mul_cancel := fun x y ↦ Subtype.ext (LeftQuasigroup.ldiv_mul_cancel x.1 y.1) }
    rfl

/-- The whole magma `Set.univ` as an `LPMSubalgebra`. -/
instance : Top (LPMSubalgebra X) where
  top :=
    { carrier := Set.univ
      one_mem' := Set.mem_univ 1
      mul_mem' := fun _ _ _ _ ↦ Set.mem_univ _
      ldiv_mem' := fun _ _ _ _ ↦ Set.mem_univ _ }

/-- The trivial subalgebra `{1}` as an `LPMSubalgebra`. -/
instance : Bot (LPMSubalgebra X) where
  bot :=
    { carrier := {1}
      one_mem' := Set.mem_singleton 1
      mul_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_singleton_iff] at hx hy ⊢
        rw [hx, hy, mul_one]
      ldiv_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_singleton_iff] at hx hy ⊢
        rw [hx, hy, LeftPseudocancellativeMagma.one_ldiv] }

/-- Default `Inhabited` instance on `LPMSubalgebra`, given by `⊥`. -/
instance : Inhabited (LPMSubalgebra X) := ⟨⊥⟩

/-- Intersection of two `LPMSubalgebra`s. -/
instance : Min (LPMSubalgebra X) where
  min S T :=
    { carrier := S ∩ T
      one_mem' := ⟨OneMemClass.one_mem S, OneMemClass.one_mem T⟩
      mul_mem' := fun {_ _} ⟨hxS, hxT⟩ ⟨hyS, hyT⟩ ↦
        ⟨MulMemClass.mul_mem hxS hyS, MulMemClass.mul_mem hxT hyT⟩
      ldiv_mem' := fun {_ _} ⟨hxS, hxT⟩ ⟨hyS, hyT⟩ ↦
        ⟨S.ldiv_mem hxS hyS, T.ldiv_mem hxT hyT⟩ }

/-- Every element belongs to `⊤ : LPMSubalgebra X`. -/
@[simp] theorem mem_top (x : X) : x ∈ (⊤ : LPMSubalgebra X) := Set.mem_univ x

/-- The underlying set of `⊤ : LPMSubalgebra X` is `Set.univ`. -/
@[simp, norm_cast] theorem coe_top : ((⊤ : LPMSubalgebra X) : Set X) = Set.univ := rfl

/-- Membership in `⊥ : LPMSubalgebra X` is equality with `1`. -/
@[simp] theorem mem_bot {x : X} : x ∈ (⊥ : LPMSubalgebra X) ↔ x = 1 := Set.mem_singleton_iff

/-- The underlying set of `⊥ : LPMSubalgebra X` is `{1}`. -/
@[simp, norm_cast] theorem coe_bot : ((⊥ : LPMSubalgebra X) : Set X) = {1} := rfl

/-- Membership in `S ⊓ T` is membership in both `S` and `T`. -/
@[simp, grind =] theorem mem_inf {S T : LPMSubalgebra X} {x : X} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

/-- The underlying set of `S ⊓ T` is `(S : Set X) ∩ T`. -/
@[simp, norm_cast] theorem coe_inf (S T : LPMSubalgebra X) :
    ((S ⊓ T : LPMSubalgebra X) : Set X) = (S : Set X) ∩ T := rfl

end Basic

section Closure

variable {X : Type u} [LeftPseudocancellativeMagma X]

/-- The `LPMSubalgebra` generated by a subset `s : Set X`. -/
def closure (s : Set X) : LPMSubalgebra X where
  carrier := { x : X | ∀ T : LPMSubalgebra X, s ⊆ T → x ∈ T }
  one_mem' := fun T _ ↦ OneMemClass.one_mem T
  mul_mem' := fun _ _ hx hy T hST ↦ MulMemClass.mul_mem (hx T hST) (hy T hST)
  ldiv_mem' := fun _ _ hx hy T hST ↦ T.ldiv_mem (hx T hST) (hy T hST)

/-- Membership in `LPMSubalgebra.closure s`. -/
theorem mem_closure {s : Set X} {x : X} :
    x ∈ closure s ↔ ∀ T : LPMSubalgebra X, s ⊆ T → x ∈ T := Iff.rfl

/-- Any subset `s : Set X` is contained in `LPMSubalgebra.closure s`. -/
@[simp] theorem subset_closure {s : Set X} : s ⊆ closure s :=
  fun _ hx _ hST ↦ hST hx

/-- `LPMSubalgebra.closure s` is contained in `S` if and only if `s` is contained in `S`. -/
@[simp] theorem closure_le {s : Set X} {S : LPMSubalgebra X} : closure s ≤ S ↔ s ⊆ S :=
  ⟨Set.Subset.trans subset_closure, fun h _ hx ↦ hx S h⟩

/-- `LPMSubalgebra.closure` forms a Galois connection with coercion to `Set X`. -/
theorem gc_closure : GaloisConnection (closure : Set X → LPMSubalgebra X) SetLike.coe :=
  fun _ _ ↦ closure_le

/-- Closing the underlying set of an existing `LPMSubalgebra` recovers it. -/
@[simp] theorem closure_eq (S : LPMSubalgebra X) : closure (S : Set X) = S :=
  le_antisymm (closure_le.mpr subset_rfl) subset_closure

/-- Monotonicity of `LPMSubalgebra.closure`. -/
@[gcongr] theorem closure_mono {s t : Set X} (h : s ⊆ t) : closure s ≤ closure t :=
  gc_closure.monotone_l h

/-- Induction principle for membership in `LPMSubalgebra.closure s`. -/
@[elab_as_elim]
theorem closure_induction {s : Set X} {motive : (x : X) → x ∈ closure s → Prop}
    (mem : ∀ (x) (h : x ∈ s), motive x (subset_closure h))
    (one : motive 1 (OneMemClass.one_mem _))
    (mul : ∀ x y hx hy, motive x hx → motive y hy → motive (x * y) (mul_mem hx hy))
    (ldiv : ∀ x y hx hy, motive x hx → motive y hy →
      motive (LeftPseudocancellativeMagma.ldiv x y) (ldiv_mem _ hx hy))
    {x : X} (hx : x ∈ closure s) : motive x hx :=
  let S : LPMSubalgebra X :=
    { carrier := { x | ∃ hx, motive x hx }
      one_mem' := ⟨_, one⟩
      mul_mem' := fun {a b} ⟨_, hpx⟩ ⟨_, hpy⟩ ↦ ⟨_, mul a b _ _ hpx hpy⟩
      ldiv_mem' := fun {a b} ⟨_, hpx⟩ ⟨_, hpy⟩ ↦ ⟨_, ldiv a b _ _ hpx hpy⟩ }
  (closure_le (S := S)).mpr (fun y hy ↦ ⟨subset_closure hy, mem y hy⟩) hx |>.elim fun _ ↦ id

end Closure

end LPMSubalgebra

/-! ### Homomorphisms of Left Pseudocancellative Magmas -/

/-- A homomorphism of left pseudocancellative magmas `X →ₗₚₘ Y` is a `MulOneClass`
homomorphism that also preserves left division. -/
structure LPMHom (X : Type u) (Y : Type v)
    [LeftPseudocancellativeMagma X] [LeftPseudocancellativeMagma Y] extends X →* Y where
  /-- Left division is preserved by the homomorphism. -/
  map_ldiv' : ∀ x y : X,
    toFun (LeftPseudocancellativeMagma.ldiv x y) =
      LeftPseudocancellativeMagma.ldiv (toFun x) (toFun y)

/-- The underlying `MulOneClass` homomorphism of a left pseudocancellative magma homomorphism. -/
add_decl_doc LPMHom.toMonoidHom

/-- Scoped notation `X →ₗₚₘ Y` for left pseudocancellative magma homomorphisms from `X` to
`Y`. -/
scoped[Papers.arxiv_2409_19076.LPMHom] infixr:25 " →ₗₚₘ " => LPMHom

open scoped _root_.Papers.arxiv_2409_19076.LPMHom

namespace LPMHom

/-- The identity homomorphism on a left pseudocancellative magma. -/
def id (X : Type u) [LeftPseudocancellativeMagma X] : X →ₗₚₘ X where
  toMonoidHom := MonoidHom.id X
  map_ldiv' _ _ := rfl

section Basic

variable {X : Type u} {Y : Type v} {Z : Type w}
  [LeftPseudocancellativeMagma X] [LeftPseudocancellativeMagma Y] [LeftPseudocancellativeMagma Z]

/-- `FunLike` instance for `LPMHom`. -/
instance instFunLike : FunLike (X →ₗₚₘ Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- `MonoidHomClass` instance for `LPMHom`. -/
instance instMonoidHomClass : MonoidHomClass (X →ₗₚₘ Y) X Y where
  map_mul f := f.map_mul'
  map_one f := f.map_one'

/-- Coercing `f.toMonoidHom` to a function agrees with coercing `f` to a function. -/
@[simp] theorem coe_toMonoidHom (f : X →ₗₚₘ Y) : (f.toMonoidHom : X → Y) = f := rfl

/-- Two homomorphisms of left pseudocancellative magmas are equal if they agree on all
elements. -/
@[ext] theorem ext {f g : X →ₗₚₘ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Homomorphisms of left pseudocancellative magmas preserve left division. -/
@[simp, grind =] theorem map_ldiv (f : X →ₗₚₘ Y) (x y : X) :
    f (LeftPseudocancellativeMagma.ldiv x y) =
      LeftPseudocancellativeMagma.ldiv (f x) (f y) :=
  f.map_ldiv' x y

/-- Applying the identity homomorphism `LPMHom.id X` returns its argument. -/
@[simp] theorem id_apply (x : X) : LPMHom.id X x = x := rfl

/-- Composition of homomorphisms of left pseudocancellative magmas. -/
def comp (g : Y →ₗₚₘ Z) (f : X →ₗₚₘ Y) : X →ₗₚₘ Z where
  toMonoidHom := g.toMonoidHom.comp f.toMonoidHom
  map_ldiv' x y := by
    change g (f (LeftPseudocancellativeMagma.ldiv x y)) =
      LeftPseudocancellativeMagma.ldiv (g (f x)) (g (f y))
    rw [map_ldiv, map_ldiv]

/-- Applying the composition `g.comp f` to `x` yields `g (f x)`. -/
@[simp] theorem comp_apply (g : Y →ₗₚₘ Z) (f : X →ₗₚₘ Y) (x : X) :
    (g.comp f) x = g (f x) := rfl

/-- Composition of `LPMHom`s is associative. -/
theorem comp_assoc {W : Type*} [LeftPseudocancellativeMagma W]
    (h : Z →ₗₚₘ W) (g : Y →ₗₚₘ Z) (f : X →ₗₚₘ Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Composing with `LPMHom.id` on the left is the identity. -/
@[simp] theorem id_comp (f : X →ₗₚₘ Y) : (LPMHom.id Y).comp f = f := by
  ext x
  rfl

/-- Composing with `LPMHom.id` on the right is the identity. -/
@[simp] theorem comp_id (f : X →ₗₚₘ Y) : f.comp (LPMHom.id X) = f := by
  ext x
  rfl

/-- The image of an `LPMHom` as a subalgebra of the codomain. -/
def range (f : X →ₗₚₘ Y) : LPMSubalgebra Y where
  carrier := Set.range f
  one_mem' := ⟨1, map_one f⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, map_mul f x y⟩
  ldiv_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨LeftPseudocancellativeMagma.ldiv x y, map_ldiv f x y⟩

/-- Membership in `f.range` is membership in `Set.range f`. -/
@[simp] theorem mem_range {f : X →ₗₚₘ Y} {y : Y} : y ∈ f.range ↔ ∃ x : X, f x = y := Iff.rfl

/-- The underlying set of `f.range` is `Set.range f`. -/
@[simp, norm_cast] theorem coe_range (f : X →ₗₚₘ Y) : (f.range : Set Y) = Set.range f := rfl

/-- The kernel `{x | f x = 1}` of an `LPMHom` as a subalgebra of the domain. -/
def ker (f : X →ₗₚₘ Y) : LPMSubalgebra X where
  carrier := { x : X | f x = 1 }
  one_mem' := map_one f
  mul_mem' := fun {x y} (hx : f x = 1) (hy : f y = 1) ↦ by
    change f (x * y) = 1
    rw [map_mul, hx, hy, one_mul]
  ldiv_mem' := fun {x y} (hx : f x = 1) (hy : f y = 1) ↦ by
    change f (LeftPseudocancellativeMagma.ldiv x y) = 1
    rw [map_ldiv, hx, hy, LeftPseudocancellativeMagma.one_ldiv]

/-- Membership in `f.ker` is `f x = 1`. -/
@[simp] theorem mem_ker {f : X →ₗₚₘ Y} {x : X} : x ∈ f.ker ↔ f x = 1 := Iff.rfl

end Basic

end LPMHom

namespace LPMSubalgebra

variable {X : Type u} [LeftPseudocancellativeMagma X]

/-- The canonical embedding of an `LPMSubalgebra` into the ambient magma. -/
def subtype (S : LPMSubalgebra X) : S →ₗₚₘ X where
  toMonoidHom := SubmonoidClass.subtype S
  map_ldiv' _ _ := rfl

/-- Applying `S.subtype` returns the underlying element of `X`. -/
@[simp] theorem subtype_apply (S : LPMSubalgebra X) (x : S) : S.subtype x = x := rfl

/-- The range of `S.subtype` is `S`. -/
@[simp] theorem range_subtype (S : LPMSubalgebra X) : S.subtype.range = S := by
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

end LPMSubalgebra

/-- Every `MulOneClass` homomorphism from a left pseudocancellative magma into a left loop
automatically preserves left division, yielding an `LPMHom`. -/
def lpmHomOfMulOneClassHom {X : Type u} {Q : Type v}
    [LeftPseudocancellativeMagma X] [LeftLoop Q] (f : X →* Q) : X →ₗₚₘ Q where
  toMonoidHom := f
  map_ldiv' x y := by
    apply LeftLoop.mul_left_injective (f x)
    change f x * f (LeftPseudocancellativeMagma.ldiv x y) =
      f x * LeftPseudocancellativeMagma.ldiv (f x) (f y)
    rw [← map_mul, LeftPseudocancellativeMagma.mul_ldiv_cancel,
      LeftPseudocancellativeMagma.mul_ldiv_cancel]

/-- Applying `lpmHomOfMulOneClassHom f` to `x` equals `f x`. -/
@[simp] theorem lpmHomOfMulOneClassHom_apply {X : Type u} {Q : Type v}
    [LeftPseudocancellativeMagma X] [LeftLoop Q] (f : X →* Q) (x : X) :
    lpmHomOfMulOneClassHom f x = f x := rfl

/-- Every `MulOneClass` homomorphism from an LPM into a left loop preserves left division. -/
@[simp, grind =] theorem monoidHom_map_lpm_ldiv {X : Type u} {Q : Type v}
    [LeftPseudocancellativeMagma X] [LeftLoop Q] (f : X →* Q) (x y : X) :
    f (LeftPseudocancellativeMagma.ldiv x y) =
      LeftPseudocancellativeMagma.ldiv (f x) (f y) :=
  (lpmHomOfMulOneClassHom f).map_ldiv x y

end Papers.arxiv_2409_19076
