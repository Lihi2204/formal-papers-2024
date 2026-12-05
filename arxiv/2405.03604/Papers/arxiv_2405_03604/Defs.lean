module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean B Nganou, "MV-frames",
   arXiv:2405.03604, https://arxiv.org/abs/2405.03604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Complete
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.UniversalGroup
public import PaperLib.Order.Frame.Nucleus
public import PaperLib.Order.Frame.Regular
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Topology.Constructions

/-!
# Shared Definitions for *MV-frames* (`arXiv:2405.03604`)

This module introduces the paper-level definitions from Jean B. Nganou, *"MV-frames"*
(`arXiv:2405.03604`, Sections 1–4) strictly inside `namespace Papers.arxiv_2405_03604`, built
directly on canonical `Mathlib` and `PaperLib` carriers (`MVAlgebra`, `MVAlgebra.IsMVFrame`,
`IsCompactElement`, `IsCompactlyGenerated`, `Order.IsRegularFrame`, `Order.IsCoherentFrame`,
`ClosureOperator`, `Nucleus`, `TwoSidedIdeal`, `AddSubgroup.boundedPi`, `Order.IsStrongOrderUnit`,
`UnitalLatticeAddMonoidHom`).

## Main declarations

- **Finite Łukasiewicz chains**: `FinLukChain n` (`Set.Icc (0 : ℤ) (n + 1)` for `n : ℕ`, with
  `n + 2` elements corresponding to the paper's `Ł_{n+2}`), `FinSupportPi`, and `piCharFun`.
- **Frame & morphism predicates (Sections 1–2)**: `HasFIP`, `IsMaximalCompact`,
  `IsBooleanCompact`, `IsCompleteMVHom`, `IsCoherentMVHom`, and `discretePiTopology`.
- **Nuclei & Łukasiewicz rings (Section 3)**: `IsInductiveClosure`, `fixedSet`, `IsMVTypeNucleus`,
  `IsInductiveNucleus`, `idealAnnihilator`, `idealMul`, `IsPrimeTwoSidedIdeal`, `idealRadical`,
  and `IsLukasiewiczRing`.
- **`ℓu`-frames & morphisms (Section 4)**: `MVFrameObj`, `MVFrameHom`, `LUFrame`, `LUFrameHom`,
  `IsCompactLU`, `IsAlgebraicLU`, and `IsPosAlgebraicLU`.
-/

public section

namespace Papers.arxiv_2405_03604

universe u

open MVAlgebra

/-! ### Section 1: Finite Łukasiewicz Chains and Finite-Support Subsets -/

/-- Scoped convenience `Fact (0 ≤ (n : ℤ) + 1)` for finite Łukasiewicz chains. -/
scoped instance instFactZeroLeNatSuccInt (n : ℕ) : Fact ((0 : ℤ) ≤ (n : ℤ) + 1) :=
  ⟨by omega⟩

/-- The `(n + 2)`-element finite Łukasiewicz MV-chain `Ł_{n+2} ≅ Γ(ℤ, n + 1) = [0, n + 1] ⊆ ℤ`. -/
abbrev FinLukChain (n : ℕ) : Type := Set.Icc (0 : ℤ) ((n : ℤ) + 1)

/-- The finite-support subset `⊕_{x ∈ X} F x ⊆ ∏_{x ∈ X} F x` of elements equal to `⊥` at all
but finitely many coordinates. -/
def FinSupportPi {X : Type*} (F : X → Type*) [∀ x, Bot (F x)] : Set (∀ x : X, F x) :=
  {f | {x : X | f x ≠ ⊥}.Finite}

theorem finSupportPi_def {X : Type*} (F : X → Type*) [∀ x, Bot (F x)] :
    FinSupportPi F = {f : ∀ x : X, F x | {x : X | f x ≠ ⊥}.Finite} := by
  rfl

@[simp] theorem mem_finSupportPi {X : Type*} {F : X → Type*} [∀ x, Bot (F x)]
    {f : ∀ x : X, F x} :
    f ∈ FinSupportPi F ↔ {x : X | f x ≠ ⊥}.Finite := by
  rfl

/-- Characteristic function `χ_F : ∀ x : X, F x` equal to `⊤` on `S` and `⊥` outside `S`. -/
noncomputable def piCharFun {X : Type*} (F : X → Type*) [∀ x, Bot (F x)] [∀ x, Top (F x)]
    (S : Set X) : ∀ x : X, F x :=
  let _ := Classical.propDecidable
  fun x ↦ if x ∈ S then ⊤ else ⊥

@[simp] theorem piCharFun_apply_of_mem {X : Type*} {F : X → Type*}
    [∀ x, Bot (F x)] [∀ x, Top (F x)] {S : Set X} {x : X} (hx : x ∈ S) :
    piCharFun F S x = ⊤ := by
  classical simp [piCharFun, hx]

@[simp] theorem piCharFun_apply_of_not_mem {X : Type*} {F : X → Type*}
    [∀ x, Bot (F x)] [∀ x, Top (F x)] {S : Set X} {x : X} (hx : x ∉ S) :
    piCharFun F S x = ⊥ := by
  classical simp [piCharFun, hx]

/-! ### Section 2: Frame Notions, Coherent Morphisms, and Product Topologies -/

/-- A complete lattice `L` has the *finite intersection property* (FIP) if the meet of any two
compact elements is compact. -/
def HasFIP (L : Type*) [CompleteLattice L] : Prop :=
  ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b → IsCompactElement (a ⊓ b)

theorem hasFIP_def (L : Type*) [CompleteLattice L] :
    HasFIP L = ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b → IsCompactElement (a ⊓ b) := by
  rfl

@[simp] theorem hasFIP_iff {L : Type*} [CompleteLattice L] :
    HasFIP L ↔ ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b → IsCompactElement (a ⊓ b) := by
  rfl

/-- An element `a` of a preorder `L` is *maximal compact* if it is compact and maximal among
compact elements of `L` with respect to `≤`. -/
def IsMaximalCompact {L : Type*} [Preorder L] (a : L) : Prop :=
  IsCompactElement a ∧ ∀ b : L, IsCompactElement b → a ≤ b → b ≤ a

theorem isMaximalCompact_def {L : Type*} [Preorder L] (a : L) :
    IsMaximalCompact a = (IsCompactElement a ∧ ∀ b : L, IsCompactElement b → a ≤ b → b ≤ a) := by
  rfl

@[simp] theorem isMaximalCompact_iff {L : Type*} [Preorder L] {a : L} :
    IsMaximalCompact a ↔ IsCompactElement a ∧ ∀ b : L, IsCompactElement b → a ≤ b → b ≤ a := by
  rfl

/-- An element `a` of a complete MV-algebra `A` is *Boolean-compact* if it is both a compact
element of `A` and Boolean (`a ⊕ a = a`). In any product of finite Łukasiewicz chains indexed by
`X`, the Boolean-compact elements are precisely the characteristic functions `χ_F` of finite
subsets `F ⊆ X`. -/
def IsBooleanCompact {A : Type*} [MVAlgebra A] [CompleteLattice A] (a : A) : Prop :=
  IsCompactElement a ∧ IsBoolean a

theorem isBooleanCompact_def {A : Type*} [MVAlgebra A] [CompleteLattice A] (a : A) :
    IsBooleanCompact a = (IsCompactElement a ∧ IsBoolean a) := by
  rfl

@[simp] theorem isBooleanCompact_iff {A : Type*} [MVAlgebra A] [CompleteLattice A] {a : A} :
    IsBooleanCompact a ↔ IsCompactElement a ∧ IsBoolean a := by
  rfl

/-- An MV-homomorphism `φ : MVHom A B` between complete MV-algebras is *complete* if it preserves
arbitrary suprema and arbitrary infima. -/
def IsCompleteMVHom {A B : Type*} [MVAlgebra A] [CompleteLattice A]
    [MVAlgebra B] [CompleteLattice B] (φ : MVHom A B) : Prop :=
  (∀ S : Set A, φ (sSup S) = sSup (φ '' S)) ∧ (∀ S : Set A, φ (sInf S) = sInf (φ '' S))

theorem isCompleteMVHom_def {A B : Type*} [MVAlgebra A] [CompleteLattice A]
    [MVAlgebra B] [CompleteLattice B] (φ : MVHom A B) :
    IsCompleteMVHom φ =
      ((∀ S : Set A, φ (sSup S) = sSup (φ '' S)) ∧
        (∀ S : Set A, φ (sInf S) = sInf (φ '' S))) := by
  rfl

@[simp] theorem isCompleteMVHom_iff {A B : Type*} [MVAlgebra A] [CompleteLattice A]
    [MVAlgebra B] [CompleteLattice B] {φ : MVHom A B} :
    IsCompleteMVHom φ ↔
      (∀ S : Set A, φ (sSup S) = sSup (φ '' S)) ∧ (∀ S : Set A, φ (sInf S) = sInf (φ '' S)) := by
  rfl

/-- An MV-homomorphism `φ : MVHom A B` between complete MV-algebras is a *coherent MV-frame
homomorphism* if it preserves arbitrary suprema and maps compact elements to compact elements. -/
def IsCoherentMVHom {A B : Type*} [MVAlgebra A] [CompleteLattice A]
    [MVAlgebra B] [CompleteLattice B] (φ : MVHom A B) : Prop :=
  (∀ S : Set A, φ (sSup S) = sSup (φ '' S)) ∧ ∀ a : A, IsCompactElement a → IsCompactElement (φ a)

theorem isCoherentMVHom_def {A B : Type*} [MVAlgebra A] [CompleteLattice A]
    [MVAlgebra B] [CompleteLattice B] (φ : MVHom A B) :
    IsCoherentMVHom φ =
      ((∀ S : Set A, φ (sSup S) = sSup (φ '' S)) ∧
        ∀ a : A, IsCompactElement a → IsCompactElement (φ a)) := by
  rfl

@[simp] theorem isCoherentMVHom_iff {A B : Type*} [MVAlgebra A] [CompleteLattice A]
    [MVAlgebra B] [CompleteLattice B] {φ : MVHom A B} :
    IsCoherentMVHom φ ↔
      (∀ S : Set A, φ (sSup S) = sSup (φ '' S)) ∧
        ∀ a : A, IsCompactElement a → IsCompactElement (φ a) := by
  rfl

/-- The Stone / profinite product topology on `∀ x : X, FinLukChain (n x)` obtained as the product
of the discrete topologies on the finite chains `FinLukChain (n x)`. -/
@[instance_reducible]
def discretePiTopology {X : Type*} (n : X → ℕ) :
    TopologicalSpace (∀ x : X, FinLukChain (n x)) :=
  let _ (x : X) : TopologicalSpace (FinLukChain (n x)) := ⊥
  Pi.topologicalSpace

theorem discretePiTopology_def {X : Type*} (n : X → ℕ) :
    discretePiTopology n =
      (let _ (x : X) : TopologicalSpace (FinLukChain (n x)) := ⊥
       Pi.topologicalSpace) := by
  rfl

/-! ### Section 3: Nuclei on MV-Frames and Łukasiewicz Rings -/

/-- A closure operator `j : ClosureOperator A` on a complete lattice `A` is *inductive* if
`j x = sSup (j '' {a : A | IsCompactElement a ∧ a ≤ x})` for every `x : A`. -/
def IsInductiveClosure {A : Type*} [CompleteLattice A] (j : ClosureOperator A) : Prop :=
  ∀ x : A, j x = sSup (j '' {a : A | IsCompactElement a ∧ a ≤ x})

theorem isInductiveClosure_def {A : Type*} [CompleteLattice A] (j : ClosureOperator A) :
    IsInductiveClosure j =
      ∀ x : A, j x = sSup (j '' {a : A | IsCompactElement a ∧ a ≤ x}) := by
  rfl

@[simp] theorem isInductiveClosure_iff {A : Type*} [CompleteLattice A] {j : ClosureOperator A} :
    IsInductiveClosure j ↔
      ∀ x : A, j x = sSup (j '' {a : A | IsCompactElement a ∧ a ≤ x}) := by
  rfl

/-- Fixed-point set `{x : A | j x = x}` of a closure operator `j`. -/
def fixedSet {A : Type*} [PartialOrder A] (j : ClosureOperator A) : Set A :=
  {x : A | j x = x}

theorem fixedSet_def {A : Type*} [PartialOrder A] (j : ClosureOperator A) :
    fixedSet j = {x : A | j x = x} := by
  rfl

@[simp] theorem mem_fixedSet {A : Type*} [PartialOrder A] {j : ClosureOperator A} {x : A} :
    x ∈ fixedSet j ↔ j x = x := by
  rfl

/-- A nucleus `j : Nucleus A` (on `SemilatticeInf A` from `CompleteLattice A`) is *of MV-type* if
its fixed-point set is closed under `mvNeg` and `mvAdd`. -/
def IsMVTypeNucleus {A : Type*} [MVAlgebra A] [CompleteLattice A] (j : Nucleus A) : Prop :=
  (∀ x : A, j x = x → j (mvNeg x) = mvNeg x) ∧
    (∀ x y : A, j x = x → j y = y → j (mvAdd x y) = mvAdd x y)

theorem isMVTypeNucleus_def {A : Type*} [MVAlgebra A] [CompleteLattice A] (j : Nucleus A) :
    IsMVTypeNucleus j =
      ((∀ x : A, j x = x → j (mvNeg x) = mvNeg x) ∧
        (∀ x y : A, j x = x → j y = y → j (mvAdd x y) = mvAdd x y)) := by
  rfl

@[simp] theorem isMVTypeNucleus_iff {A : Type*} [MVAlgebra A] [CompleteLattice A] {j : Nucleus A} :
    IsMVTypeNucleus j ↔
      (∀ x : A, j x = x → j (mvNeg x) = mvNeg x) ∧
        (∀ x y : A, j x = x → j y = y → j (mvAdd x y) = mvAdd x y) := by
  rfl

/-- A nucleus `j : Nucleus A` is *inductive* if its underlying closure operator is inductive. -/
def IsInductiveNucleus {A : Type*} [CompleteLattice A] (j : Nucleus A) : Prop :=
  IsInductiveClosure j.toClosureOperator

theorem isInductiveNucleus_def {A : Type*} [CompleteLattice A] (j : Nucleus A) :
    IsInductiveNucleus j = IsInductiveClosure j.toClosureOperator := by
  rfl

@[simp] theorem isInductiveNucleus_iff {A : Type*} [CompleteLattice A] {j : Nucleus A} :
    IsInductiveNucleus j ↔
      ∀ x : A, j x = sSup (j '' {a : A | IsCompactElement a ∧ a ≤ x}) := by
  rfl

/-- Annihilator ideal `I* := {r ∈ R | ∀ x ∈ I, r * x = 0}` of a two-sided ideal `I` in a
commutative non-unital ring `R`. -/
def idealAnnihilator {R : Type*} [NonUnitalCommRing R] (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r : R | ∀ x ∈ I, r * x = 0}
    (fun _ _ ↦ zero_mul _)
    (fun {a b} ha hb x hx ↦ by rw [add_mul, ha x hx, hb x hx, add_zero])
    (fun {a} ha x hx ↦ by rw [neg_mul, ha x hx, neg_zero])
    (fun {r a} ha x hx ↦ by rw [mul_assoc, ha x hx, mul_zero])
    (fun {a r} ha x hx ↦ by rw [mul_comm a r, mul_assoc, ha x hx, mul_zero])

@[simp] theorem mem_idealAnnihilator {R : Type*} [NonUnitalCommRing R]
    {I : TwoSidedIdeal R} {r : R} :
    r ∈ idealAnnihilator I ↔ ∀ x ∈ I, r * x = 0 := by
  simp [idealAnnihilator, TwoSidedIdeal.mk']

theorem idealAnnihilator_def {R : Type*} [NonUnitalCommRing R] (I : TwoSidedIdeal R) :
    (idealAnnihilator I : Set R) = {r : R | ∀ x ∈ I, r * x = 0} := by
  ext r; exact mem_idealAnnihilator

/-- Product `I * J` of two ideals in a commutative non-unital ring `R`, defined as the ideal
generated by `{a * b | a ∈ I, b ∈ J}`. -/
def idealMul {R : Type*} [NonUnitalCommRing R] (I J : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.span {z : R | ∃ a ∈ I, ∃ b ∈ J, a * b = z}

theorem idealMul_def {R : Type*} [NonUnitalCommRing R] (I J : TwoSidedIdeal R) :
    idealMul I J = TwoSidedIdeal.span {z : R | ∃ a ∈ I, ∃ b ∈ J, a * b = z} := by
  rfl

/-- Prime ideal of a commutative non-unital ring `R`: proper ideal `P ≠ ⊤` such that
`a * b ∈ P → a ∈ P ∨ b ∈ P`. -/
def IsPrimeTwoSidedIdeal {R : Type*} [NonUnitalCommRing R] (P : TwoSidedIdeal R) : Prop :=
  P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P

theorem isPrimeTwoSidedIdeal_def {R : Type*} [NonUnitalCommRing R] (P : TwoSidedIdeal R) :
    IsPrimeTwoSidedIdeal P = (P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P) := by
  rfl

@[simp] theorem isPrimeTwoSidedIdeal_iff {R : Type*} [NonUnitalCommRing R]
    {P : TwoSidedIdeal R} :
    IsPrimeTwoSidedIdeal P ↔ P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P := by
  rfl

/-- Radical `√I := ⋂ {P ∈ Spec(R) | I ⊆ P}` of an ideal `I : TwoSidedIdeal R` as the intersection
of all prime ideals containing `I`. -/
def idealRadical {R : Type*} [NonUnitalCommRing R] (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  sInf {P : TwoSidedIdeal R | IsPrimeTwoSidedIdeal P ∧ I ≤ P}

theorem idealRadical_def {R : Type*} [NonUnitalCommRing R] (I : TwoSidedIdeal R) :
    idealRadical I = sInf {P : TwoSidedIdeal R | IsPrimeTwoSidedIdeal P ∧ I ≤ P} := by
  rfl

@[simp] theorem mem_idealRadical {R : Type*} [NonUnitalCommRing R]
    {I : TwoSidedIdeal R} {r : R} :
    r ∈ idealRadical I ↔ ∀ P : TwoSidedIdeal R, IsPrimeTwoSidedIdeal P → I ≤ P → r ∈ P := by
  simp [idealRadical, TwoSidedIdeal.mem_sInf]

/-- A *Łukasiewicz ring*: a commutative (possibly non-unital) ring `R` locally unital by
idempotents (`∀ r, ∃ e, e * e = e ∧ e * r = r`) whose ideal lattice `TwoSidedIdeal R` forms an
MV-algebra under `¬ I = I*`, `I ⊕ J = (I* · J*)*`, and `0 = ⊥`, with intrinsic MV-order coinciding
with ideal inclusion `≤`. -/
class IsLukasiewiczRing (R : Type*) [NonUnitalCommRing R] : Prop where
  /-- Every element `r ∈ R` is fixed by some idempotent `e ∈ R` (generated by idempotents). -/
  exists_idempotent_mul : ∀ r : R, ∃ e : R, e * e = e ∧ e * r = r
  /-- Associativity of `I ⊕ J = (I* · J*)*`. -/
  oplus_assoc : ∀ I J K : TwoSidedIdeal R,
    idealAnnihilator (idealMul (idealAnnihilator
      (idealAnnihilator (idealMul (idealAnnihilator I) (idealAnnihilator J))))
      (idealAnnihilator K)) =
    idealAnnihilator (idealMul (idealAnnihilator I)
      (idealAnnihilator (idealAnnihilator (idealMul (idealAnnihilator J) (idealAnnihilator K)))))
  /-- Double-annihilator involution `I** = I`. -/
  ann_ann : ∀ I : TwoSidedIdeal R, idealAnnihilator (idealAnnihilator I) = I
  /-- Łukasiewicz axiom `¬(¬I ⊕ J) ⊕ J = ¬(¬J ⊕ I) ⊕ I`. -/
  lukasiewicz : ∀ I J : TwoSidedIdeal R,
    idealAnnihilator (idealMul (idealAnnihilator
      (idealAnnihilator (idealAnnihilator (idealMul (idealAnnihilator (idealAnnihilator I))
        (idealAnnihilator J))))) (idealAnnihilator J)) =
    idealAnnihilator (idealMul (idealAnnihilator
      (idealAnnihilator (idealAnnihilator (idealMul (idealAnnihilator (idealAnnihilator J))
        (idealAnnihilator I))))) (idealAnnihilator I))
  /-- Compatibility of the MV-order `¬I ⊕ J = ⊤` with ideal inclusion `I ≤ J`. -/
  le_iff_mvLe : ∀ I J : TwoSidedIdeal R,
    I ≤ J ↔ idealAnnihilator (idealMul (idealAnnihilator (idealAnnihilator I))
      (idealAnnihilator J)) = ⊤

/-! ### Section 4: `ℓu`-Frames, MV-Frame Category Objects, and Morphisms -/

/-- Bundled complete MV-algebra object of the category `MV-Frm`. -/
structure MVFrameObj where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- MV-algebra structure on `carrier`. -/
  mvAlgebra : MVAlgebra carrier
  /-- Complete lattice structure on `carrier`. -/
  completeLattice : CompleteLattice carrier
  /-- Order compatibility making `carrier` a complete MV-algebra. -/
  isMVFrame : @IsMVFrame carrier mvAlgebra completeLattice

attribute [instance] MVFrameObj.mvAlgebra MVFrameObj.completeLattice MVFrameObj.isMVFrame

/-- Morphism of complete MV-algebras in `MV-Frm`: an MV-homomorphism preserving arbitrary suprema
(hence also arbitrary infima by De Morgan duality). -/
@[ext] structure MVFrameHom (A B : MVFrameObj.{u}) where
  /-- Underlying MV-algebra homomorphism. -/
  toMVHom : MVHom A.carrier B.carrier
  /-- Preservation of arbitrary suprema. -/
  map_sSup' : ∀ S : Set A.carrier, toMVHom (sSup S) = sSup (toMVHom '' S)

instance {A B : MVFrameObj.{u}} : CoeFun (MVFrameHom A B) (fun _ ↦ A.carrier → B.carrier) :=
  ⟨fun f ↦ f.toMVHom⟩

theorem MVFrameHom.map_sSup {A B : MVFrameObj.{u}} (f : MVFrameHom A B) (S : Set A.carrier) :
    f (sSup S) = sSup (f '' S) := f.map_sSup' S

/-- Bundled *`ℓu`-frame*: a conditionally complete abelian `ℓ`-group `G` equipped with a
nonnegative strong order unit `u ≥ 0`. -/
structure LUFrame where
  /-- Underlying abelian group carrier. -/
  carrier : Type u
  /-- Abelian group structure. -/
  addCommGroup : AddCommGroup carrier
  /-- Conditionally complete lattice structure. -/
  condCompleteLattice : ConditionallyCompleteLattice carrier
  /-- Compatibility of addition with the lattice order. -/
  isOrderedAddMonoid :
    @IsOrderedAddMonoid carrier addCommGroup.toAddCommMonoid
      condCompleteLattice.toLattice.toPartialOrder.toPreorder
  /-- Distinguished strong order unit. -/
  unit : carrier
  /-- Nonnegativity `0 ≤ unit`. -/
  unit_nonneg : 0 ≤ unit
  /-- Strong-unit property: every `x : carrier` satisfies `|x| ≤ n • unit` for some `n : ℕ`. -/
  isStrongOrderUnit :
    @Order.IsStrongOrderUnit carrier addCommGroup.toAddGroup condCompleteLattice.toLattice unit

attribute [instance] LUFrame.addCommGroup LUFrame.condCompleteLattice LUFrame.isOrderedAddMonoid

instance (G : LUFrame.{u}) : Fact ((0 : G.carrier) ≤ G.unit) := ⟨G.unit_nonneg⟩

/-- Morphism of `ℓu`-frames: a unital `ℓ`-group homomorphism preserving all suprema of nonempty
bounded-above subsets. -/
@[ext] structure LUFrameHom (G H : LUFrame.{u}) where
  /-- Underlying additive group and lattice homomorphism preserving the strong unit. -/
  toUnitalHom : UnitalLatticeAddMonoidHom G.carrier H.carrier G.unit H.unit
  /-- Preservation of all existing suprema (for every nonempty bounded-above subset `S`). -/
  map_sSup' : ∀ S : Set G.carrier, S.Nonempty → BddAbove S →
    toUnitalHom (sSup S) = sSup (toUnitalHom '' S)

instance {G H : LUFrame.{u}} : CoeFun (LUFrameHom G H) (fun _ ↦ G.carrier → H.carrier) :=
  ⟨fun f ↦ f.toUnitalHom⟩

theorem LUFrameHom.map_sSup {G H : LUFrame.{u}} (f : LUFrameHom G H) {S : Set G.carrier}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    f (sSup S) = sSup (f '' S) := f.map_sSup' S hne hbdd

/-- Compact element of an `ℓu`-frame `G`: `g ∈ G` is compact iff `|g| ⊓ u` is a compact element of
the unit-interval MV-frame `Set.Icc (0 : G) u`. -/
def IsCompactLU (G : LUFrame.{u}) (g : G.carrier) : Prop :=
  IsCompactElement (⟨|g| ⊓ G.unit, le_inf (abs_nonneg g) G.unit_nonneg, inf_le_right⟩ :
    Set.Icc (0 : G.carrier) G.unit)

theorem isCompactLU_def (G : LUFrame.{u}) (g : G.carrier) :
    IsCompactLU G g =
      IsCompactElement (⟨|g| ⊓ G.unit, le_inf (abs_nonneg g) G.unit_nonneg, inf_le_right⟩ :
        Set.Icc (0 : G.carrier) G.unit) := by
  rfl

@[simp] theorem isCompactLU_iff {G : LUFrame.{u}} {g : G.carrier} :
    IsCompactLU G g ↔
      IsCompactElement (⟨|g| ⊓ G.unit, le_inf (abs_nonneg g) G.unit_nonneg, inf_le_right⟩ :
        Set.Icc (0 : G.carrier) G.unit) := by
  rfl

/-- An `ℓu`-frame `G` is *algebraic* if every element `g ∈ G` is the least upper bound of
`{a ∈ G | IsCompactLU G a ∧ a ≤ g}`. -/
def IsAlgebraicLU (G : LUFrame.{u}) : Prop :=
  ∀ g : G.carrier, IsLUB {a : G.carrier | IsCompactLU G a ∧ a ≤ g} g

theorem isAlgebraicLU_def (G : LUFrame.{u}) :
    IsAlgebraicLU G =
      ∀ g : G.carrier, IsLUB {a : G.carrier | IsCompactLU G a ∧ a ≤ g} g := by
  rfl

@[simp] theorem isAlgebraicLU_iff {G : LUFrame.{u}} :
    IsAlgebraicLU G ↔ ∀ g : G.carrier, IsLUB {a : G.carrier | IsCompactLU G a ∧ a ≤ g} g := by
  rfl

/-- Positive-cone algebraicity for an `ℓu`-frame `G`: every nonnegative element `g ≥ 0` in `G` is
the least upper bound of `{a ∈ G | IsCompactLU G a ∧ a ≤ g}` (equivalent to `Set.Icc (0 : G) u`
being an algebraic MV-frame). -/
def IsPosAlgebraicLU (G : LUFrame.{u}) : Prop :=
  ∀ g : G.carrier, 0 ≤ g → IsLUB {a : G.carrier | IsCompactLU G a ∧ a ≤ g} g

theorem isPosAlgebraicLU_def (G : LUFrame.{u}) :
    IsPosAlgebraicLU G =
      ∀ g : G.carrier, 0 ≤ g → IsLUB {a : G.carrier | IsCompactLU G a ∧ a ≤ g} g := by
  rfl

@[simp] theorem isPosAlgebraicLU_iff {G : LUFrame.{u}} :
    IsPosAlgebraicLU G ↔
      ∀ g : G.carrier, 0 ≤ g → IsLUB {a : G.carrier | IsCompactLU G a ∧ a ≤ g} g := by
  rfl

end Papers.arxiv_2405_03604
