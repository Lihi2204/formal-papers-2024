module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Quasimodules over bounded lattices", arXiv:2411.00730,
https://arxiv.org/abs/2411.00730. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Order.Ideal
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.Minimal

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Quasimodules, Subquasimodules, and Canonical Quasimodules over Bounded Lattices

This module formalizes the foundational algebraic and order-theoretic structures for
quasimodules over bounded lattices (without assuming distributivity of the scalar lattice):
quasimodules (`IsQuasimodule`), subquasimodules and their complete lattice structure
(`Subquasimodule`), generated subquasimodules, generating sets, and bases
(`Subquasimodule.span`, `Subquasimodule.IsGenerating`, `Subquasimodule.IsBasis`), ideal
quasimodules and canonical direct products of ideal quasimodules (`IdealQuasimodule`,
`CanonicalQuasimodule`), and the basis theorem for finitely supported elements in canonical
products over principal ideals (`CanonicalQuasimodule.finiteSupport`).

## Main declarations

- `IsQuasimodule`, `IsQuasimodule.smul_zero`, `instPiIsQuasimodule`: quasimodule axioms over a
  bounded lattice `L`, annihilation of `0`, and pointwise product quasimodules.
- `Subquasimodule`: bundled subquasimodules with `SetLike`, `BoundedOrder`, `CompleteLattice`, and
  inherited `AddCommMonoid`, `SMul L`, and `IsQuasimodule L` structures.
- `Subquasimodule.span`, `Subquasimodule.gc_span_coe`, `Subquasimodule.IsGenerating`,
  `Subquasimodule.IsBasis`, `Subquasimodule.isBasis_iff_erase`: subquasimodule generation,
  Galois connection with `SetLike.coe`, generating sets, and minimal generating sets (bases).
- `IdealQuasimodule`, `IdealQuasimodule.principalOrderIso`, `IdealQuasimodule.topOrderIso`:
  quasimodule structure on an order ideal `K : Order.Ideal L` with `x + y = x ⊔ y`, `0 = ⊥`,
  `c • x = c ⊓ x`, and order isomorphisms with `Set.Iic a` and `L`.
- `CanonicalQuasimodule`, `CanonicalQuasimodule.proj`, `CanonicalQuasimodule.instIsQuasimodule`:
  canonical direct product `∀ i : I, IdealQuasimodule (K i)` and its coordinate projections.
- `CanonicalQuasimodule.principalFamily`, `CanonicalQuasimodule.finiteSupport`,
  `CanonicalQuasimodule.basisVec`, `CanonicalQuasimodule.basisVecIn`,
  `CanonicalQuasimodule.basisSet`, `CanonicalQuasimodule.span_basisSet_eq_top`,
  `CanonicalQuasimodule.coordKernel`, `CanonicalQuasimodule.span_basisVecIn_erase_eq`,
  `CanonicalQuasimodule.basisSet_isBasis_of_ne_bot`,
  `CanonicalQuasimodule.basisSetNonzero_isBasis`,
  `CanonicalQuasimodule.not_isBasis_basisSet_of_exists_eq_bot`,
  `CanonicalQuasimodule.th1_counterexample_bool_finTwo`: finitely supported subquasimodule of a
  product of principal ideals, repaired basis theorem, general nonzero-coordinate basis theorem,
  and finite counterexample when a principal generator equals `⊥`.

## Source correspondence

From `main.tex` (lines 78–183):

- Quasimodules over bounded lattices: `IsQuasimodule`, `IsQuasimodule.smul_zero`,
  `instPiIsQuasimodule`.
- Subquasimodules and complete lattice of subquasimodules: `Subquasimodule`,
  `Subquasimodule.instBoundedOrder`, `Subquasimodule.instCompleteLattice`,
  `Subquasimodule.instIsQuasimodule`.
- Generated subquasimodule, generating set, and basis: `Subquasimodule.span`,
  `Subquasimodule.IsGenerating`, `Subquasimodule.IsBasis`.
- Ideal quasimodules and canonical quasimodules (`\label{lem2}`): `IdealQuasimodule`,
  `CanonicalQuasimodule`, `CanonicalQuasimodule.proj`,
  `CanonicalQuasimodule.instIsQuasimodule`.
- Basis of the finitely supported subquasimodule (`\label{th1}`):
  `CanonicalQuasimodule.finiteSupport`, `CanonicalQuasimodule.basisSet`,
  `CanonicalQuasimodule.span_basisSet_eq_top`, `CanonicalQuasimodule.span_basisVecIn_erase_eq`,
  `CanonicalQuasimodule.basisSet_isBasis_of_ne_bot`,
  `CanonicalQuasimodule.basisSetNonzero_isBasis`,
  `CanonicalQuasimodule.th1_counterexample_bool_finTwo`.

-/

@[expose] public section

namespace Papers.arxiv_2411_00730

section QuasimoduleDef

/-- A quasimodule over a bounded lattice `L` is an additive commutative monoid `Q` equipped with a
scalar action `L × Q → Q` satisfying `a • (b • x) = (a ⊓ b) • x`, `⊥ • x = 0`, and `⊤ • x = x`
for all `a b : L` and `x : Q`. -/
class IsQuasimodule (L Q : Type*) [Lattice L] [BoundedOrder L] [AddCommMonoid Q] [SMul L Q] :
    Prop where
  /-- Scalar multiplication associates with lattice meet: `a • (b • x) = (a ⊓ b) • x`. -/
  smul_smul : ∀ (a b : L) (x : Q), a • (b • x) = (a ⊓ b) • x
  /-- Scalar multiplication by `⊥` annihilates every vector. -/
  bot_smul : ∀ x : Q, (⊥ : L) • x = 0
  /-- Scalar multiplication by `⊤` acts as the identity. -/
  top_smul : ∀ x : Q, (⊤ : L) • x = x

attribute [local simp] IsQuasimodule.bot_smul IsQuasimodule.top_smul

namespace IsQuasimodule

section Basic

variable {L Q : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid Q] [SMul L Q]
  [IsQuasimodule L Q]

/-- Scalar multiplication by any lattice element sends `0 : Q` to `0`. -/
@[simp, grind =]
theorem smul_zero (a : L) : a • (0 : Q) = 0 := by
  calc
    a • (0 : Q) = a • ((⊥ : L) • (0 : Q)) := by rw [bot_smul]
    _ = (a ⊓ ⊥) • (0 : Q) := smul_smul a ⊥ 0
    _ = (⊥ : L) • (0 : Q) := by rw [inf_bot_eq]
    _ = 0 := bot_smul 0

/-- Scalar actions by elements of `L` commute on any quasimodule `Q`. -/
theorem smul_comm (a b : L) (x : Q) : a • (b • x) = b • (a • x) := by
  rw [smul_smul, smul_smul, inf_comm]

end Basic

end IsQuasimodule

/-- Pointwise addition and scalar multiplication make a dependent product of quasimodules over `L`
into a quasimodule over `L`. -/
instance instPiIsQuasimodule {L I : Type*} {Q : I → Type*} [Lattice L] [BoundedOrder L]
    [∀ i, AddCommMonoid (Q i)] [∀ i, SMul L (Q i)] [∀ i, IsQuasimodule L (Q i)] :
    IsQuasimodule L (∀ i, Q i) where
  smul_smul a b x := funext fun i ↦ IsQuasimodule.smul_smul a b (x i)
  bot_smul x := funext fun i ↦ IsQuasimodule.bot_smul (x i)
  top_smul x := funext fun i ↦ IsQuasimodule.top_smul (x i)

end QuasimoduleDef

section SubquasimoduleDef

/-- A subquasimodule of `Q` over a bounded lattice `L` is a subset of `Q` containing `0` and
closed under addition and scalar multiplication by `L`. -/
structure Subquasimodule (L Q : Type*) [Lattice L] [BoundedOrder L] [AddCommMonoid Q]
    [SMul L Q] where
  /-- The underlying set of a subquasimodule. -/
  carrier : Set Q
  /-- Every subquasimodule contains `0`. -/
  zero_mem' : (0 : Q) ∈ carrier
  /-- Every subquasimodule is closed under addition. -/
  add_mem' : ∀ {x y : Q}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  /-- Every subquasimodule is closed under scalar multiplication by `L`. -/
  smul_mem' : ∀ (a : L) {x : Q}, x ∈ carrier → a • x ∈ carrier

namespace Subquasimodule

section Basic

variable {L Q : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid Q] [SMul L Q]

/-- `SetLike` instance identifying each `Subquasimodule L Q` with its underlying subset of `Q`. -/
instance setLike : SetLike (Subquasimodule L Q) Q where
  coe P := P.carrier
  coe_injective P₁ P₂ h := by cases P₁; cases P₂; congr

/-- Inclusion partial order on `Subquasimodule L Q`. -/
instance partialOrder : PartialOrder (Subquasimodule L Q) :=
  .ofSetLike (Subquasimodule L Q)

/-- `AddSubmonoidClass` instance witnessing closure under `0` and `+` for `Subquasimodule L Q`. -/
instance addSubmonoidClass : AddSubmonoidClass (Subquasimodule L Q) Q where
  zero_mem P := P.zero_mem'
  add_mem := @Subquasimodule.add_mem' L Q _ _ _ _

/-- `SMulMemClass` instance witnessing closure under scalar action by `L` for
`Subquasimodule L Q`. -/
instance smulMemClass : SMulMemClass (Subquasimodule L Q) L Q where
  smul_mem := @Subquasimodule.smul_mem' L Q _ _ _ _

@[simp, grind =]
theorem carrier_eq_coe (P : Subquasimodule L Q) : P.carrier = P :=
  rfl

/-- Membership in `P.carrier` coincides with membership in `P`. -/
theorem mem_carrier {P : Subquasimodule L Q} {x : Q} : x ∈ P.carrier ↔ x ∈ P :=
  Iff.rfl

@[ext]
theorem ext {P₁ P₂ : Subquasimodule L Q} (h : ∀ x, x ∈ P₁ ↔ x ∈ P₂) : P₁ = P₂ :=
  SetLike.ext h

/-- Every subquasimodule `P` contains `0`. -/
protected theorem zero_mem (P : Subquasimodule L Q) : (0 : Q) ∈ P :=
  P.zero_mem'

/-- Subquasimodules are closed under addition. -/
protected theorem add_mem (P : Subquasimodule L Q) {x y : Q} (hx : x ∈ P) (hy : y ∈ P) :
    x + y ∈ P :=
  P.add_mem' hx hy

/-- Subquasimodules are closed under scalar multiplication by `L`. -/
protected theorem smul_mem (P : Subquasimodule L Q) (a : L) {x : Q} (hx : x ∈ P) : a • x ∈ P :=
  P.smul_mem' a hx

/-- Zero element of a subquasimodule `P` inherited from `0 : Q`. -/
instance (P : Subquasimodule L Q) : Zero P :=
  ⟨⟨0, P.zero_mem⟩⟩

/-- Addition on a subquasimodule `P` inherited from `Q`. -/
instance (P : Subquasimodule L Q) : Add P :=
  ⟨fun x y ↦ ⟨x.1 + y.1, P.add_mem x.2 y.2⟩⟩

/-- Every subquasimodule `P` is inhabited by `0`. -/
instance (P : Subquasimodule L Q) : Inhabited P :=
  ⟨0⟩

/-- Additive commutative monoid structure on a subquasimodule `P`. -/
instance (P : Subquasimodule L Q) : AddCommMonoid P :=
  AddSubmonoidClass.toAddCommMonoid P

/-- Scalar action of `L` on a subquasimodule `P` inherited from `Q`. -/
instance (P : Subquasimodule L Q) : SMul L P :=
  ⟨fun a x ↦ ⟨a • x.1, P.smul_mem a x.2⟩⟩

@[simp, norm_cast]
theorem coe_zero {P : Subquasimodule L Q} : ((0 : P) : Q) = 0 :=
  rfl

@[simp, norm_cast, grind =]
theorem coe_add {P : Subquasimodule L Q} (x y : P) : ((x + y : P) : Q) = (x : Q) + (y : Q) :=
  rfl

@[simp, norm_cast, grind =]
theorem coe_smul {P : Subquasimodule L Q} (a : L) (x : P) : ((a • x : P) : Q) = a • (x : Q) :=
  rfl

/-- Coercion of a subtype element `⟨x, hx⟩ : P` back to `Q` equals `x`. -/
@[norm_cast]
theorem coe_mk {P : Subquasimodule L Q} (x : Q) (hx : x ∈ P) : ((⟨x, hx⟩ : P) : Q) = x :=
  rfl

/-- Every subquasimodule of a quasimodule is itself a quasimodule under the restricted
operations. -/
instance instIsQuasimodule [IsQuasimodule L Q] (P : Subquasimodule L Q) : IsQuasimodule L P where
  smul_smul a b x := Subtype.ext (IsQuasimodule.smul_smul a b (x : Q))
  bot_smul x := Subtype.ext (IsQuasimodule.bot_smul (x : Q))
  top_smul x := Subtype.ext (IsQuasimodule.top_smul (x : Q))

end Basic

section Lattice

variable {L Q : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid Q] [SMul L Q]

/-- The trivial subquasimodule `{0}`. -/
instance instBot [IsQuasimodule L Q] : Bot (Subquasimodule L Q) :=
  ⟨{ carrier := {0}
     zero_mem' := rfl
     add_mem' := by rintro x y rfl rfl; simp
     smul_mem' := by rintro a x rfl; simp }⟩

/-- Default inhabited instance on `Subquasimodule L Q` given by `⊥`. -/
instance [IsQuasimodule L Q] : Inhabited (Subquasimodule L Q) :=
  ⟨⊥⟩

@[simp, grind =]
theorem coe_bot [IsQuasimodule L Q] : ((⊥ : Subquasimodule L Q) : Set Q) = {0} :=
  rfl

@[simp, grind =]
theorem mem_bot [IsQuasimodule L Q] {x : Q} : x ∈ (⊥ : Subquasimodule L Q) ↔ x = 0 :=
  Set.mem_singleton_iff

/-- The whole quasimodule `Set.univ` as a subquasimodule. -/
instance instTop : Top (Subquasimodule L Q) :=
  ⟨{ carrier := Set.univ
     zero_mem' := trivial
     add_mem' := fun _ _ ↦ trivial
     smul_mem' := fun _ _ _ ↦ trivial }⟩

@[simp, grind =]
theorem coe_top : ((⊤ : Subquasimodule L Q) : Set Q) = Set.univ :=
  rfl

@[simp]
theorem mem_top {x : Q} : x ∈ (⊤ : Subquasimodule L Q) :=
  trivial

/-- Order-bottom instance on `Subquasimodule L Q` with least element `{0}`. -/
instance instOrderBot [IsQuasimodule L Q] : OrderBot (Subquasimodule L Q) where
  bot_le P x hx := by
    rw [mem_bot] at hx
    simp [hx]

/-- Order-top instance on `Subquasimodule L Q` with greatest element `⊤`. -/
instance instOrderTop : OrderTop (Subquasimodule L Q) where
  le_top _ _ _ := trivial

/-- Bounded-order instance on `Subquasimodule L Q`. -/
instance instBoundedOrder [IsQuasimodule L Q] : BoundedOrder (Subquasimodule L Q) where

/-- Binary meet `P₁ ⊓ P₂` of subquasimodules given by set intersection. -/
instance instMin : Min (Subquasimodule L Q) :=
  ⟨fun P₁ P₂ ↦
    { carrier := (P₁ : Set Q) ∩ (P₂ : Set Q)
      zero_mem' := ⟨P₁.zero_mem, P₂.zero_mem⟩
      add_mem' := fun hx hy ↦ ⟨P₁.add_mem hx.1 hy.1, P₂.add_mem hx.2 hy.2⟩
      smul_mem' := fun a _ hx ↦ ⟨P₁.smul_mem a hx.1, P₂.smul_mem a hx.2⟩ }⟩

@[simp, grind =]
theorem coe_inf {P₁ P₂ : Subquasimodule L Q} :
    ((P₁ ⊓ P₂ : Subquasimodule L Q) : Set Q) = (P₁ : Set Q) ∩ (P₂ : Set Q) :=
  rfl

@[simp, grind =]
theorem mem_inf {P₁ P₂ : Subquasimodule L Q} {x : Q} : x ∈ P₁ ⊓ P₂ ↔ x ∈ P₁ ∧ x ∈ P₂ :=
  Iff.rfl

/-- Arbitrary infimum `sInf S` of subquasimodules given by set intersection. -/
instance instInfSet : InfSet (Subquasimodule L Q) :=
  ⟨fun S ↦
    { carrier := ⋂ P ∈ S, (P : Set Q)
      zero_mem' := Set.mem_iInter₂.2 fun P _ ↦ P.zero_mem
      add_mem' := fun hx hy ↦ Set.mem_iInter₂.2 fun P hP ↦
        P.add_mem (Set.mem_iInter₂.1 hx P hP) (Set.mem_iInter₂.1 hy P hP)
      smul_mem' := fun a _ hx ↦ Set.mem_iInter₂.2 fun P hP ↦
        P.smul_mem a (Set.mem_iInter₂.1 hx P hP) }⟩

@[simp, grind =]
theorem coe_sInf {S : Set (Subquasimodule L Q)} :
    ((sInf S : Subquasimodule L Q) : Set Q) = ⋂ P ∈ S, (P : Set Q) :=
  rfl

@[simp, grind =]
theorem mem_sInf {S : Set (Subquasimodule L Q)} {x : Q} : x ∈ sInf S ↔ ∀ P ∈ S, x ∈ P :=
  Set.mem_iInter₂

/-- `sInf S` is the greatest lower bound of `S` in `Subquasimodule L Q`. -/
protected theorem isGLB_sInf (S : Set (Subquasimodule L Q)) : IsGLB S (sInf S) :=
  .of_image SetLike.coe_subset_coe isGLB_biInf

/-- The subquasimodules of a quasimodule `Q` form a complete lattice under inclusion. -/
instance instCompleteLattice [IsQuasimodule L Q] : CompleteLattice (Subquasimodule L Q) where
  sup P₁ P₂ := sInf {P | P₁ ≤ P ∧ P₂ ≤ P}
  le_sup_left _ _ := Set.subset_iInter₂ fun _ ⟨h, _⟩ ↦ h
  le_sup_right _ _ := Set.subset_iInter₂ fun _ ⟨_, h⟩ ↦ h
  sup_le _ _ _ h₁ h₂ := Set.biInter_subset_of_mem ⟨h₁, h₂⟩
  inf := (· ⊓ ·)
  le_inf _ _ _ := Set.subset_inter
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  sSup S := sInf {P | ∀ P' ∈ S, P' ≤ P}
  isLUB_sSup S := isGLB_upperBounds.mp (Subquasimodule.isGLB_sInf {P | ∀ P' ∈ S, P' ≤ P})
  isGLB_sInf S := Subquasimodule.isGLB_sInf S

@[simp, grind =]
theorem coe_iInf {ι : Sort*} {P : ι → Subquasimodule L Q} :
    ((⨅ i, P i : Subquasimodule L Q) : Set Q) = ⋂ i, (P i : Set Q) := by
  rw [iInf, coe_sInf]
  simp only [Set.mem_range, Set.iInter_exists, Set.iInter_iInter_eq']

@[simp, grind =]
theorem mem_iInf {ι : Sort*} {P : ι → Subquasimodule L Q} {x : Q} :
    x ∈ ⨅ i, P i ↔ ∀ i, x ∈ P i := by
  rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]
  rfl

end Lattice

section Span

variable {L Q : Type*} [Lattice L] [BoundedOrder L] [AddCommMonoid Q] [SMul L Q]

variable (L) in
/-- The subquasimodule of `Q` generated by a subset `A : Set Q`, defined as the intersection of
all subquasimodules containing `A`. -/
def span (A : Set Q) : Subquasimodule L Q :=
  sInf {P : Subquasimodule L Q | A ⊆ P}

theorem span_def (A : Set Q) : span L A = sInf {P : Subquasimodule L Q | A ⊆ P} :=
  rfl

/-- Membership in `span L A` holds if and only if every subquasimodule containing `A` contains
`x`. -/
theorem mem_span {A : Set Q} {x : Q} : x ∈ span L A ↔ ∀ P : Subquasimodule L Q, A ⊆ P → x ∈ P :=
  mem_sInf

@[simp]
theorem subset_span {A : Set Q} : A ⊆ (span L A : Set Q) :=
  fun _ hx ↦ mem_span.2 fun _ hP ↦ hP hx

@[simp, grind =]
theorem span_le {A : Set Q} {P : Subquasimodule L Q} : span L A ≤ P ↔ A ⊆ P :=
  ⟨Set.Subset.trans subset_span, fun h _ hx ↦ mem_span.1 hx P h⟩

/-- The generated subquasimodule operator `span L` is monotone with respect to subset
inclusion. -/
@[gcongr]
theorem span_mono {A B : Set Q} (h : A ⊆ B) : span L A ≤ span L B :=
  span_le.2 (h.trans subset_span)

@[simp, grind =]
theorem span_eq (P : Subquasimodule L Q) : span L (P : Set Q) = P :=
  le_antisymm (span_le.2 Set.Subset.rfl) subset_span

/-- `Subquasimodule.span L` is left adjoint to the coercion `SetLike.coe`. -/
theorem gc_span_coe :
    GaloisConnection (span L : Set Q → Subquasimodule L Q) SetLike.coe :=
  fun _ _ ↦ span_le

@[simp, grind =]
theorem span_empty [IsQuasimodule L Q] : span L (∅ : Set Q) = ⊥ :=
  gc_span_coe.l_bot

@[simp, grind =]
theorem span_singleton_zero [IsQuasimodule L Q] : span L ({0} : Set Q) = ⊥ :=
  le_antisymm (span_le.2 (Set.singleton_subset_iff.2 (⊥ : Subquasimodule L Q).zero_mem)) bot_le

@[simp, grind =]
theorem span_insert_zero (A : Set Q) : span L (insert (0 : Q) A) = span L A :=
  le_antisymm
    (span_le.2 (Set.insert_subset_iff.2 ⟨(span L A).zero_mem, subset_span⟩))
    (span_mono (Set.subset_insert 0 A))

/-- Induction principle for membership in `Subquasimodule.span L A`. -/
@[elab_as_elim]
theorem span_induction {A : Set Q} {p : (x : Q) → x ∈ span L A → Prop}
    (mem : ∀ (x : Q) (h : x ∈ A), p x (subset_span h))
    (zero : p 0 (span L A).zero_mem)
    (add : ∀ x y hx hy, p x hx → p y hy → p (x + y) ((span L A).add_mem hx hy))
    (smul : ∀ (a : L) (x : Q) (hx : x ∈ span L A), p x hx →
      p (a • x) ((span L A).smul_mem a hx))
    {x : Q} (hx : x ∈ span L A) : p x hx := by
  let P : Subquasimodule L Q :=
    { carrier := {y | ∃ hy, p y hy}
      zero_mem' := ⟨_, zero⟩
      add_mem' := fun ⟨_, hpx⟩ ⟨_, hpy⟩ ↦ ⟨_, add _ _ _ _ hpx hpy⟩
      smul_mem' := fun a _ ⟨_, hpx⟩ ↦ ⟨_, smul a _ _ hpx⟩ }
  exact (span_le (P := P).2 (fun y hy ↦ ⟨subset_span hy, mem y hy⟩) hx).elim fun _ ↦ id

variable (L) in
/-- A subset `A : Set Q` is a generating set of `Q` if its span is the whole quasimodule `⊤`. -/
def IsGenerating (A : Set Q) : Prop :=
  span L A = ⊤

@[grind =]
theorem isGenerating_iff (A : Set Q) : IsGenerating L A ↔ span L A = ⊤ :=
  Iff.rfl

variable (L) in
/-- A subset `A : Set Q` is a basis of `Q` if it is a minimal generating set under inclusion. -/
def IsBasis (A : Set Q) : Prop :=
  Minimal (fun S : Set Q ↦ span L S = ⊤) A

@[grind =]
theorem isBasis_iff (A : Set Q) :
    IsBasis L A ↔ span L A = ⊤ ∧ ∀ ⦃S : Set Q⦄, span L S = ⊤ → S ⊆ A → A ⊆ S :=
  Iff.rfl

/-- `A` is a basis of `Q` if and only if `A` generates `Q` and no strict subset of `A` generates
`Q`. -/
theorem isBasis_iff_ssubset (A : Set Q) :
    IsBasis L A ↔ span L A = ⊤ ∧ ∀ ⦃S : Set Q⦄, S ⊂ A → span L S ≠ ⊤ :=
  minimal_iff_forall_lt

/-- `A` is a basis of `Q` if and only if `A` generates `Q` and removing any element `a ∈ A`
strictly shrinks its span below `⊤`. -/
theorem isBasis_iff_erase (A : Set Q) :
    IsBasis L A ↔ span L A = ⊤ ∧ ∀ a ∈ A, span L (A \ {a}) ≠ ⊤ := by
  rw [isBasis_iff_ssubset]
  refine and_congr_right fun _ ↦
    ⟨fun h a ha ↦ h (Set.sdiff_singleton_ssubset.2 ha), fun h S hS htop ↦ ?_⟩
  obtain ⟨a, haA, haS⟩ := Set.exists_of_ssubset hS
  have hsub : S ⊆ A \ {a} := Set.subset_sdiff_singleton hS.subset haS
  have hle : span L S ≤ span L (A \ {a}) := span_mono hsub
  rw [htop, top_le_iff] at hle
  exact h a haA hle

end Span

end Subquasimodule

end SubquasimoduleDef

section IdealAndCanonical

/-- An order ideal `K : Order.Ideal L` of a lattice with `⊥`, viewed as a quasimodule with
`0 = ⊥`, `x + y = x ⊔ y`, and `c • x = c ⊓ x`. -/
structure IdealQuasimodule {L : Type*} [Lattice L] [OrderBot L] (K : Order.Ideal L) where
  /-- The underlying lattice element. -/
  val : L
  /-- Membership of `val` in the ideal `K`. -/
  mem : val ∈ K

namespace IdealQuasimodule

section Basic

variable {L : Type*} [Lattice L] [OrderBot L] {K : Order.Ideal L}

@[ext]
theorem ext {x y : IdealQuasimodule K} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Projection `IdealQuasimodule.val` to the underlying lattice `L` is injective. -/
theorem val_injective : Function.Injective (val : IdealQuasimodule K → L) :=
  fun _ _ h ↦ ext h

@[simp, grind =]
theorem val_inj {x y : IdealQuasimodule K} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff

/-- Decidable equality on `IdealQuasimodule K` induced from `DecidableEq L`. -/
instance [DecidableEq L] : DecidableEq (IdealQuasimodule K) :=
  fun x y ↦
    if h : x.val = y.val then isTrue (ext h) else isFalse fun hxy ↦ h (congrArg val hxy)

/-- Finiteness of `IdealQuasimodule K` when `L` is finite and membership in `K` is decidable. -/
instance [Fintype L] [DecidablePred (· ∈ K)] : Fintype (IdealQuasimodule K) :=
  Fintype.ofEquiv { a : L // a ∈ K }
    { toFun := fun a ↦ ⟨a.1, a.2⟩
      invFun := fun x ↦ ⟨x.val, x.mem⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Partial order on `IdealQuasimodule K` lifted along `val`. -/
instance : PartialOrder (IdealQuasimodule K) :=
  PartialOrder.lift val val_injective

@[simp, grind =]
theorem le_def {x y : IdealQuasimodule K} : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

/-- Sublattice structure on `IdealQuasimodule K` inherited from `L`. -/
instance : Lattice (IdealQuasimodule K) where
  sup x y := ⟨x.val ⊔ y.val, K.sup_mem x.mem y.mem⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ hx hy := sup_le hx hy
  inf x y := ⟨x.val ⊓ y.val, K.lower inf_le_left x.mem⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ hx hy := le_inf hx hy

/-- Least element `⊥` on `IdealQuasimodule K` inherited from `⊥ : L`. -/
instance : OrderBot (IdealQuasimodule K) where
  bot := ⟨⊥, K.bot_mem⟩
  bot_le _ := bot_le

/-- Zero element on `IdealQuasimodule K`, defined as `⊥`. -/
instance : Zero (IdealQuasimodule K) :=
  ⟨⊥⟩

/-- Addition on `IdealQuasimodule K`, defined as lattice join `⊔`. -/
instance : Add (IdealQuasimodule K) :=
  ⟨(· ⊔ ·)⟩

/-- Default inhabited instance on `IdealQuasimodule K` given by `0`. -/
instance : Inhabited (IdealQuasimodule K) :=
  ⟨0⟩

/-- Additive commutative monoid structure on `IdealQuasimodule K` with `0 = ⊥` and `x + y = x ⊔ y`.
-/
instance : AddCommMonoid (IdealQuasimodule K) where
  add_assoc := sup_assoc
  zero_add := bot_sup_eq
  add_zero := sup_bot_eq
  add_comm := sup_comm
  nsmul := nsmulRec

/-- Scalar multiplication of `L` on `IdealQuasimodule K`, defined by `c • x = c ⊓ x`. -/
instance : SMul L (IdealQuasimodule K) where
  smul c x := ⟨c ⊓ x.val, K.lower inf_le_right x.mem⟩

@[simp, grind =]
theorem val_bot : (⊥ : IdealQuasimodule K).val = ⊥ :=
  rfl

@[simp, grind =]
theorem val_zero : (0 : IdealQuasimodule K).val = ⊥ :=
  rfl

@[simp, grind =]
theorem val_sup (x y : IdealQuasimodule K) : (x ⊔ y).val = x.val ⊔ y.val :=
  rfl

@[simp, grind =]
theorem val_inf (x y : IdealQuasimodule K) : (x ⊓ y).val = x.val ⊓ y.val :=
  rfl

@[simp, grind =]
theorem val_add (x y : IdealQuasimodule K) : (x + y).val = x.val ⊔ y.val :=
  rfl

@[simp, grind =]
theorem val_smul (c : L) (x : IdealQuasimodule K) : (c • x).val = c ⊓ x.val :=
  rfl

@[simp]
theorem val_mk (a : L) (ha : a ∈ K) : (⟨a, ha⟩ : IdealQuasimodule K).val = a :=
  rfl

/-- Addition of bundled elements in `IdealQuasimodule K` evaluates to lattice join. -/
@[grind =]
theorem mk_add_mk (a b : L) (ha : a ∈ K) (hb : b ∈ K) :
    (⟨a, ha⟩ : IdealQuasimodule K) + ⟨b, hb⟩ = ⟨a ⊔ b, K.sup_mem ha hb⟩ :=
  rfl

@[simp, grind =]
theorem smul_mk (c a : L) (ha : a ∈ K) :
    c • (⟨a, ha⟩ : IdealQuasimodule K) = ⟨c ⊓ a, K.lower inf_le_right ha⟩ :=
  rfl

end Basic

section QuasimoduleInstance

variable {L : Type*} [Lattice L] [BoundedOrder L] {K : Order.Ideal L}

/-- Every order ideal `K` of a bounded lattice `L` is a quasimodule over `L`. -/
instance instIsQuasimodule : IsQuasimodule L (IdealQuasimodule K) where
  smul_smul a b x := ext (inf_assoc a b x.val).symm
  bot_smul x := ext (bot_inf_eq x.val)
  top_smul x := ext (top_inf_eq x.val)

end QuasimoduleInstance

section OrderIsos

/-- Order isomorphism between `IdealQuasimodule (Order.Ideal.principal a)` and the initial
segment `Set.Iic a`. -/
def principalOrderIso {L : Type*} [Lattice L] [OrderBot L] (a : L) :
    IdealQuasimodule (Order.Ideal.principal a) ≃o Set.Iic a where
  toFun x := ⟨x.val, Order.Ideal.mem_principal.1 x.mem⟩
  invFun x := ⟨x.1, Order.Ideal.mem_principal.2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem principalOrderIso_apply {L : Type*} [Lattice L] [OrderBot L] (a : L)
    (x : IdealQuasimodule (Order.Ideal.principal a)) :
    (principalOrderIso a x : L) = x.val :=
  rfl

@[simp, grind =]
theorem principalOrderIso_symm_apply {L : Type*} [Lattice L] [OrderBot L] (a : L)
    (x : Set.Iic a) :
    ((principalOrderIso a).symm x).val = x.1 :=
  rfl

/-- Order isomorphism between `IdealQuasimodule (⊤ : Order.Ideal L)` and `L`. -/
def topOrderIso (L : Type*) [Lattice L] [OrderBot L] :
    IdealQuasimodule (⊤ : Order.Ideal L) ≃o L where
  toFun x := x.val
  invFun x := ⟨x, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem topOrderIso_apply {L : Type*} [Lattice L] [OrderBot L]
    (x : IdealQuasimodule (⊤ : Order.Ideal L)) :
    topOrderIso L x = x.val :=
  rfl

@[simp, grind =]
theorem topOrderIso_symm_apply {L : Type*} [Lattice L] [OrderBot L] (a : L) :
    ((topOrderIso L).symm a).val = a :=
  rfl

end OrderIsos

end IdealQuasimodule

/-- The canonical quasimodule associated to an indexed family of order ideals
`K : I → Order.Ideal L`, defined as the dependent product `∀ i : I, IdealQuasimodule (K i)`. -/
abbrev CanonicalQuasimodule {L : Type*} [Lattice L] [OrderBot L] {I : Type*}
    (K : I → Order.Ideal L) :=
  ∀ i : I, IdealQuasimodule (K i)

namespace CanonicalQuasimodule

section Basic

variable {L I : Type*} [Lattice L] [OrderBot L] {K : I → Order.Ideal L}

/-- The `k`-th coordinate projection on a canonical quasimodule. -/
def proj (k : I) (x : CanonicalQuasimodule K) : IdealQuasimodule (K k) :=
  x k

@[grind =]
theorem proj_apply (k : I) (x : CanonicalQuasimodule K) : proj k x = x k :=
  rfl

/-- The `k`-th coordinate projection maps `0` to `0`. -/
@[grind =]
theorem proj_zero (k : I) : proj k (0 : CanonicalQuasimodule K) = 0 :=
  rfl

@[simp, grind =]
theorem proj_add (k : I) (x y : CanonicalQuasimodule K) :
    proj k (x + y) = proj k x + proj k y :=
  rfl

@[simp, grind =]
theorem proj_smul (k : I) (c : L) (x : CanonicalQuasimodule K) :
    proj k (c • x) = c • proj k x :=
  rfl

@[simp, grind =]
theorem proj_sup (k : I) (x y : CanonicalQuasimodule K) :
    proj k (x ⊔ y) = proj k x ⊔ proj k y :=
  rfl

@[simp, grind =]
theorem proj_inf (k : I) (x y : CanonicalQuasimodule K) :
    proj k (x ⊓ y) = proj k x ⊓ proj k y :=
  rfl

end Basic

section QuasimoduleInstance

/-- Every canonical product `CanonicalQuasimodule K` over a bounded lattice `L` is a quasimodule
over `L` (the statement holds for arbitrary index types `I`, including nonempty ones). -/
theorem instIsQuasimodule {L I : Type*} [Lattice L] [BoundedOrder L]
    {K : I → Order.Ideal L} : IsQuasimodule L (CanonicalQuasimodule K) :=
  inferInstance

end QuasimoduleInstance

section BasisTheorem

variable {L I : Type*} [Lattice L] [BoundedOrder L]

/-- The family of principal ideals `[0, q i]` induced by `q : I → L`. -/
def principalFamily (q : I → L) : I → Order.Ideal L :=
  fun i ↦ Order.Ideal.principal (q i)

/-- The subquasimodule of `CanonicalQuasimodule (principalFamily q)` consisting of elements with
finitely many nonzero coordinates. -/
def finiteSupport (q : I → L) :
    Subquasimodule L (CanonicalQuasimodule (principalFamily q)) where
  carrier := {x | {i : I | x i ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    refine (hx.union hy).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.add_apply, ne_eq] at hi
    simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq]
    by_contra! h
    exact hi (by simp [h.1, h.2])
  smul_mem' a {x} hx := by
    refine hx.subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, ne_eq] at hi ⊢
    intro h0
    exact hi (by simp [h0])

@[simp, grind =]
theorem mem_finiteSupport_iff (q : I → L)
    (x : CanonicalQuasimodule (principalFamily q)) :
    x ∈ finiteSupport q ↔ {i : I | x i ≠ 0}.Finite :=
  Iff.rfl

/-- The `i`-th standard generator in `CanonicalQuasimodule (principalFamily q)`, equal to `q i` at
index `i` and `0` elsewhere. -/
noncomputable def basisVec (q : I → L) (i : I) :
    CanonicalQuasimodule (principalFamily q) := fun j ↦ by
  classical
  exact if h : j = i then
    h ▸ ⟨q i, show q i ∈ principalFamily q i from Order.Ideal.mem_principal_self⟩
  else 0

@[simp, grind =]
theorem basisVec_apply_self (q : I → L) (i : I) :
    (basisVec q i i).val = q i := by
  classical
  simp [basisVec]

@[simp, grind =]
theorem basisVec_apply_ne (q : I → L) {i j : I} (hji : j ≠ i) :
    basisVec q i j = 0 := by
  classical
  simp [basisVec, hji]

/-- Each standard generator `basisVec q i` has finite support and lies in `finiteSupport q`. -/
theorem basisVec_mem_finiteSupport (q : I → L) (i : I) :
    basisVec q i ∈ finiteSupport q := by
  refine (Set.finite_singleton i).subset fun j hj ↦ ?_
  simp only [Set.mem_ofPred_eq, ne_eq] at hj
  simp only [Set.mem_singleton_iff]
  by_contra hji
  exact hj (basisVec_apply_ne q hji)

/-- `basisVec q i` bundled as an element of `finiteSupport q`. -/
noncomputable def basisVecIn (q : I → L) (i : I) : finiteSupport q :=
  ⟨basisVec q i, basisVec_mem_finiteSupport q i⟩

@[simp, grind =]
theorem coe_basisVecIn (q : I → L) (i : I) :
    ((basisVecIn q i : finiteSupport q) : CanonicalQuasimodule (principalFamily q)) =
      basisVec q i :=
  rfl

/-- The set of standard generators `{basisVecIn q i | i : I}` inside `finiteSupport q`. -/
noncomputable def basisSet (q : I → L) : Set (finiteSupport q) :=
  Set.range (basisVecIn q)

private theorem smul_basisVec_self (q : I → L)
    (x : CanonicalQuasimodule (principalFamily q)) (i : I) :
    ((x i).val • basisVec q i) i = x i := by
  ext
  simp [inf_eq_left.2 (Order.Ideal.mem_principal.1 (x i).mem)]

private theorem smul_basisVec_ne (q : I → L)
    (x : CanonicalQuasimodule (principalFamily q)) {i j : I} (hji : j ≠ i) :
    ((x i).val • basisVec q i) j = 0 := by
  simp [basisVec_apply_ne q hji]

private theorem eq_sum_smul_basisVecIn (q : I → L) (x : finiteSupport q) {F : Finset I}
    (hF : ∀ i, i ∉ F → (x : CanonicalQuasimodule (principalFamily q)) i = 0) :
    x = ∑ i ∈ F, ((x : CanonicalQuasimodule (principalFamily q)) i).val • basisVecIn q i := by
  classical
  apply Subtype.ext
  funext j
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  by_cases hj : j ∈ F
  · rw [Finset.sum_eq_single j]
    · exact (smul_basisVec_self q x j).symm
    · intro i _ hij
      exact smul_basisVec_ne q x (Ne.symm hij)
    · intro hj'
      exact (hj' hj).elim
  · rw [Finset.sum_eq_zero]
    · exact hF j hj
    · intro i hi
      exact smul_basisVec_ne q x fun hji ↦ hj (hji ▸ hi)

/-- Every vector in `finiteSupport q` lies in the subquasimodule spanned by
`basisVecIn q '' {i : I | q i ≠ ⊥}`. -/
private theorem span_basisSetNonzero_eq_top (q : I → L) :
    Subquasimodule.span L (basisVecIn q '' {i : I | q i ≠ ⊥}) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hxfin : {i : I | (x : CanonicalQuasimodule (principalFamily q)) i ≠ 0}.Finite := x.mem
  let F : Finset I := hxfin.toFinset
  have hF : ∀ i, i ∉ F → (x : CanonicalQuasimodule (principalFamily q)) i = 0 := by
    intro i hi
    by_contra hne
    exact hi (hxfin.mem_toFinset.2 hne)
  rw [eq_sum_smul_basisVecIn q x hF]
  refine sum_mem fun i hi ↦ Subquasimodule.smul_mem _ _ (Subquasimodule.subset_span ?_)
  refine ⟨i, ?_, rfl⟩
  have hxi : (x : CanonicalQuasimodule (principalFamily q)) i ≠ 0 := hxfin.mem_toFinset.1 hi
  intro hqi
  apply hxi
  ext
  have hle : ((x : CanonicalQuasimodule (principalFamily q)) i).val ≤ ⊥ :=
    hqi ▸ Order.Ideal.mem_principal.1 ((x : CanonicalQuasimodule (principalFamily q)) i).mem
  exact le_antisymm hle bot_le

/-- For any family `q : I → L`, the standard generators `basisSet q` generate `finiteSupport q`. -/
theorem span_basisSet_eq_top (q : I → L) :
    Subquasimodule.IsGenerating L (basisSet q) := by
  rw [Subquasimodule.isGenerating_iff]
  refine le_antisymm le_top ?_
  rw [← span_basisSetNonzero_eq_top q]
  exact Subquasimodule.span_mono (Set.image_subset_range _ _)

/-- The subquasimodule of `finiteSupport q` consisting of vectors whose `k`-th coordinate
vanishes. -/
def coordKernel (q : I → L) (k : I) : Subquasimodule L (finiteSupport q) where
  carrier := {x : finiteSupport q | (x : CanonicalQuasimodule (principalFamily q)) k = 0}
  zero_mem' := rfl
  add_mem' hx hy := by
    change ((_ : finiteSupport q) : CanonicalQuasimodule (principalFamily q)) k = 0 at hx hy ⊢
    simp [hx, hy]
  smul_mem' a _ hx := by
    change ((_ : finiteSupport q) : CanonicalQuasimodule (principalFamily q)) k = 0 at hx ⊢
    simp [hx]

@[simp, grind =]
theorem coe_coordKernel (q : I → L) (k : I) :
    (coordKernel q k : Set (finiteSupport q)) =
      {x : finiteSupport q | (x : CanonicalQuasimodule (principalFamily q)) k = 0} :=
  rfl

@[simp, grind =]
theorem mem_coordKernel_iff (q : I → L) (k : I) (x : finiteSupport q) :
    x ∈ coordKernel q k ↔ (x : CanonicalQuasimodule (principalFamily q)) k = 0 :=
  Iff.rfl

/-- Removing the `k`-th generator from `basisVecIn q` spans the kernel of the `k`-th projection. -/
theorem span_basisVecIn_erase_eq (q : I → L) (k : I) :
    Subquasimodule.span L (basisVecIn q '' {i : I | i ≠ k}) = coordKernel q k := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Subquasimodule.span_le]
    rintro _ ⟨i, hik, rfl⟩
    exact basisVec_apply_ne q hik.symm
  · intro x hx
    rw [mem_coordKernel_iff] at hx
    have hxfin : {i : I | (x : CanonicalQuasimodule (principalFamily q)) i ≠ 0}.Finite := x.mem
    let F : Finset I := hxfin.toFinset.erase k
    have hF : ∀ i, i ∉ F → (x : CanonicalQuasimodule (principalFamily q)) i = 0 := by
      intro i hi
      by_cases hik : i = k
      · exact hik ▸ hx
      · by_contra hne
        exact hi (Finset.mem_erase.2 ⟨hik, hxfin.mem_toFinset.2 hne⟩)
    rw [eq_sum_smul_basisVecIn q x hF]
    refine sum_mem fun i hi ↦ Subquasimodule.smul_mem _ _ (Subquasimodule.subset_span ?_)
    exact ⟨i, (Finset.mem_erase.1 hi).1, rfl⟩

theorem mem_span_basisVecIn_erase_iff (q : I → L) (k : I) (x : finiteSupport q) :
    x ∈ Subquasimodule.span L (basisVecIn q '' {i : I | i ≠ k}) ↔
      (x : CanonicalQuasimodule (principalFamily q)) k = 0 := by
  rw [span_basisVecIn_erase_eq, mem_coordKernel_iff]

/-- Unconditional basis theorem for the finitely supported subquasimodule of a canonical product of
principal ideals: the standard generators indexed by `{i : I | q i ≠ ⊥}` form a basis of
`finiteSupport q`. -/
theorem basisSetNonzero_isBasis (q : I → L) :
    Subquasimodule.IsBasis L (basisVecIn q '' {i : I | q i ≠ ⊥}) := by
  rw [Subquasimodule.isBasis_iff_erase]
  refine ⟨span_basisSetNonzero_eq_top q, ?_⟩
  rintro _ ⟨k, hk, rfl⟩ htop
  have hsub :
      (basisVecIn q '' {i : I | q i ≠ ⊥}) \ {basisVecIn q k} ⊆
        basisVecIn q '' {i : I | i ≠ k} := by
    rintro _ ⟨⟨i, hi, rfl⟩, hne⟩
    refine ⟨i, fun hik ↦ hne ?_, rfl⟩
    rw [hik]
    rfl
  have hle :
      Subquasimodule.span L ((basisVecIn q '' {i : I | q i ≠ ⊥}) \ {basisVecIn q k}) ≤
        coordKernel q k := by
    rw [← span_basisVecIn_erase_eq q k]
    exact Subquasimodule.span_mono hsub
  rw [htop, top_le_iff] at hle
  have hmem : basisVecIn q k ∈ coordKernel q k := hle ▸ Subquasimodule.mem_top
  rw [mem_coordKernel_iff] at hmem
  apply hk
  simpa [IdealQuasimodule.val_inj] using congrArg IdealQuasimodule.val hmem

/-- Repaired basis theorem for `finiteSupport q`: if every principal generator satisfies
`q i ≠ ⊥`, then `basisSet q` is a basis of `finiteSupport q`. -/
theorem basisSet_isBasis_of_ne_bot (q : I → L) (hq : ∀ i : I, q i ≠ ⊥) :
    Subquasimodule.IsBasis L (basisSet q) := by
  have hS : basisVecIn q '' {i : I | q i ≠ ⊥} = basisSet q := by
    simp [basisSet, hq]
  simpa [hS] using basisSetNonzero_isBasis q

/-- Whenever some generator `q k` equals `⊥`, `0` lies in `basisSet q` and `basisSet q` fails to
be a minimal generating set of `finiteSupport q`. -/
theorem not_isBasis_basisSet_of_exists_eq_bot (q : I → L) (hq : ∃ k : I, q k = ⊥) :
    ¬ Subquasimodule.IsBasis L (basisSet q) := by
  obtain ⟨k, hk⟩ := hq
  have hzero_vec : basisVecIn q k = 0 := by
    ext j
    by_cases hjk : j = k
    · subst hjk
      simp [hk]
    · simp [basisVec_apply_ne q hjk]
  have hzero_mem : (0 : finiteSupport q) ∈ basisSet q := ⟨k, hzero_vec⟩
  have hspan_erase :
      Subquasimodule.span L (basisSet q \ {(0 : finiteSupport q)}) = ⊤ := by
    have hins : insert (0 : finiteSupport q) (basisSet q \ {(0 : finiteSupport q)}) = basisSet q :=
      Set.insert_sdiff_self_of_mem hzero_mem
    rw [← Subquasimodule.span_insert_zero, hins]
    exact span_basisSet_eq_top q
  intro hbasis
  exact ((Subquasimodule.isBasis_iff_erase (basisSet q)).1 hbasis).2 0 hzero_mem hspan_erase

/-- Non-vacuity witness for the counterexample family `q = ![false, true]` on `Bool` and `Fin 2`. -/
theorem nontrivial_finiteSupport_bool_finTwo :
    Nontrivial (finiteSupport (![false, true] : Fin 2 → Bool)) := by
  refine ⟨⟨0, basisVecIn ![false, true] 1, fun h0 ↦ ?_⟩⟩
  have h1 := congrArg (fun x : finiteSupport (![false, true] : Fin 2 → Bool) ↦
    ((x : CanonicalQuasimodule (principalFamily ![false, true])) 1).val) h0
  simp at h1

/-- Counterexample showing that the hypothesis `∀ i, q i ≠ ⊥` cannot be omitted: for `L = Bool`,
`I = Fin 2`, and `q = ![false, true]`, the full generator family `basisSet q` contains `0` and
therefore is not a minimal generating set (not a basis) of `finiteSupport q`. -/
theorem th1_counterexample_bool_finTwo :
    ¬ Subquasimodule.IsBasis Bool (basisSet (![false, true] : Fin 2 → Bool)) :=
  not_isBasis_basisSet_of_exists_eq_bot (![false, true] : Fin 2 → Bool) ⟨0, rfl⟩

end BasisTheorem

end CanonicalQuasimodule

end IdealAndCanonical

end Papers.arxiv_2411_00730
