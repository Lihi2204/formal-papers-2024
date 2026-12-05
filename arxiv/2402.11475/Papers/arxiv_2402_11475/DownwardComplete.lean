module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali,
   "On the isomorphism problem for power semigroups", arXiv:2402.11475 (2024-02-18),
   https://arxiv.org/abs/2402.11475.
   Original paper copyright (c) 2024 Salvatore Tringali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Downward Complete Subsemigroups of Power Semigroups

This module defines downward completeness for subsemigroups of `PowerSemigroup S` (and additive
subsemigroups of `AddPowerSemigroup S`) over a type $S$ with multiplication (resp. addition),
characterizes downward completeness in terms of singleton containment and downward closure, and
establishes the basic examples of downward complete subsemigroups: the full carrier `⊤`, the
finitary subsemigroup `finSubsemigroup S` (isomorphic to `FinPowerSemigroup S`), the subsemigroup
of singletons `singletonSubsemigroup S` (isomorphic to $S$), the bounded-cardinality subsemigroups
`ltCardSubsemigroup` and `leCardSubsemigroup` for infinite cardinals $\kappa$, the
congruence-class subsemigroups `conSubsemigroup`, and arbitrary intersections, together with
negative non-vacuity checks on `AddPowerSemigroup ℕ`.

## Main declarations

- `IsDownwardComplete`, `IsAddDownwardComplete`: downward completeness of a subsemigroup (resp.
  additive subsemigroup) of `PowerSemigroup S` (resp. `AddPowerSemigroup S`), with
  `isDownwardComplete_def`, `isDownwardComplete_iff`, `IsDownwardComplete.exists_mem`,
  `IsDownwardComplete.mem_of_le`, `IsDownwardComplete.singleton_mem`,
  `isDownwardComplete_iff_singleton_mem`, and their additive counterparts.
- `isDownwardComplete_top`, `isAddDownwardComplete_top`: downward completeness of `⊤`.
- `finSubsemigroup`, `finAddSubsemigroup`, `finMulEquivFinSubsemigroup`,
  `finAddEquivFinAddSubsemigroup`: the finitary subsemigroup of `PowerSemigroup S` (resp.
  `AddPowerSemigroup S`), its downward completeness (`isDownwardComplete_finSubsemigroup`,
  `isAddDownwardComplete_finAddSubsemigroup`), and its equivalence with `FinPowerSemigroup S`
  (resp. `FinAddPowerSemigroup S`).
- `singletonSubsemigroup`, `singletonAddSubsemigroup`, `singletonMulEquiv`, `singletonAddEquiv`:
  the subsemigroup of singletons in `PowerSemigroup S` (resp. `AddPowerSemigroup S`), its downward
  completeness, and its equivalence with $S$.
- `ltCardSubsemigroup`, `ltCardAddSubsemigroup`, `leCardSubsemigroup`, `leCardAddSubsemigroup`:
  the cardinal-bounded subsemigroups for $\aleph_0 \le \kappa$, their downward completeness, and
  specialization identities `ltCardSubsemigroup_aleph0_eq_finSubsemigroup` and
  `leCardSubsemigroup_max_eq_top` (with additive counterparts).
- `conSubsemigroup`, `conAddSubsemigroup`: the subsemigroup of non-empty subsets contained in a
  single congruence class, with `isDownwardComplete_conSubsemigroup` and
  `isAddDownwardComplete_conAddSubsemigroup`.
- `isDownwardComplete_iInf`, `isDownwardComplete_sInf`, `isDownwardComplete_inf` (and additive
  counterparts): closure of downward completeness under indexed, set, and binary intersections.
- `not_isAddDownwardComplete_posNat`, `not_isAddDownwardComplete_univOnlyNat`: negative
  non-vacuity checks on `AddPowerSemigroup ℕ` separating the covering and downward-closure
  conditions.

## Source correspondence

- Specification file: `tringali.tex` (`arXiv:2402.11475`):
  - Abstract and Section 1 (lines 53, 92–93): `IsDownwardComplete`,
    `isDownwardComplete_iff_singleton_mem`.
  - Example 1.1: `isDownwardComplete_top`, `finSubsemigroup`,
    `finMulEquivFinSubsemigroup`, `singletonSubsemigroup`, `singletonMulEquiv`,
    `ltCardSubsemigroup`, `leCardSubsemigroup`, `ltCardSubsemigroup_aleph0_eq_finSubsemigroup`,
    `leCardSubsemigroup_max_eq_top`.
  - Example 1.2: `conSubsemigroup`, `isDownwardComplete_conSubsemigroup`.
  - Example 1.3: `isDownwardComplete_iInf`, `isDownwardComplete_sInf`,
    `isDownwardComplete_inf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_11475

section DownwardCompleteDef

/-- For a type $S$ with multiplication, a `Subsemigroup` $P$ of `PowerSemigroup S` is
*downward complete* if every element of $S$ lies in at least one set $X \in P$ and every
non-empty subset of a set in $P$ also belongs to $P$. -/
@[to_additive IsAddDownwardComplete
/-- For a type $S$ with addition, an `AddSubsemigroup` $P$ of `AddPowerSemigroup S` is
*downward complete* if every element of $S$ lies in at least one set $X \in P$ and every
non-empty subset of a set in $P$ also belongs to $P$. -/]
def IsDownwardComplete {S : Type*} [Mul S] (P : Subsemigroup (PowerSemigroup S)) : Prop :=
  (∀ x : S, ∃ X ∈ P, x ∈ X) ∧ (∀ ⦃X Y : PowerSemigroup S⦄, X ∈ P → Y ≤ X → Y ∈ P)

/-- Definitional unfolding of `IsDownwardComplete`. -/
@[to_additive isAddDownwardComplete_def
/-- Definitional unfolding of `IsAddDownwardComplete`. -/]
lemma isDownwardComplete_def {S : Type*} [Mul S] (P : Subsemigroup (PowerSemigroup S)) :
    IsDownwardComplete P =
      ((∀ x : S, ∃ X ∈ P, x ∈ X) ∧ (∀ ⦃X Y : PowerSemigroup S⦄, X ∈ P → Y ≤ X → Y ∈ P)) := by
  rfl

/-- Membership-level characterization of `IsDownwardComplete`. -/
@[to_additive (attr := simp, grind =) isAddDownwardComplete_iff
/-- Membership-level characterization of `IsAddDownwardComplete`. -/]
lemma isDownwardComplete_iff {S : Type*} [Mul S] {P : Subsemigroup (PowerSemigroup S)} :
    IsDownwardComplete P ↔
      (∀ x : S, ∃ X ∈ P, x ∈ X) ∧ (∀ ⦃X Y : PowerSemigroup S⦄, X ∈ P → Y ≤ X → Y ∈ P) :=
  Iff.rfl

namespace IsDownwardComplete

/-- Every element of a type $S$ with multiplication lies in at least one set belonging to a
downward complete `Subsemigroup` of `PowerSemigroup S`. -/
@[to_additive
/-- Every element of a type $S$ with addition lies in at least one set belonging to a downward
complete `AddSubsemigroup` of `AddPowerSemigroup S`. -/]
lemma exists_mem {S : Type*} [Mul S]
    {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P) (x : S) :
    ∃ X ∈ P, x ∈ X :=
  hP.1 x

/-- Any non-empty subset of a member of a downward complete `Subsemigroup` of `PowerSemigroup S`
also belongs to it. -/
@[to_additive
/-- Any non-empty subset of a member of a downward complete `AddSubsemigroup` of
`AddPowerSemigroup S` also belongs to it. -/]
lemma mem_of_le {S : Type*} [Mul S]
    {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P)
    {X Y : PowerSemigroup S} (hX : X ∈ P) (hYX : Y ≤ X) : Y ∈ P :=
  hP.2 hX hYX

/-- Every singleton $\{x\}$ belongs to any downward complete `Subsemigroup` of
`PowerSemigroup S`. -/
@[to_additive
/-- Every singleton $\{x\}$ belongs to any downward complete `AddSubsemigroup` of
`AddPowerSemigroup S`. -/]
lemma singleton_mem {S : Type*} [Mul S]
    {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P) (x : S) :
    PowerSemigroup.singleton x ∈ P := by
  obtain ⟨X, hXP, hxX⟩ := hP.exists_mem x
  exact hP.mem_of_le hXP fun _ hy ↦ (PowerSemigroup.mem_singleton_iff.mp hy) ▸ hxX

end IsDownwardComplete

/-- For a type $S$ with multiplication, a `Subsemigroup` $P$ of `PowerSemigroup S` is downward
complete if and only if it contains every singleton $\{x\}$ for $x \in S$ and is downward closed
under inclusion of non-empty subsets. -/
@[to_additive isAddDownwardComplete_iff_singleton_mem
/-- For a type $S$ with addition, an `AddSubsemigroup` $P$ of `AddPowerSemigroup S` is downward
complete if and only if it contains every singleton $\{x\}$ for $x \in S$ and is downward closed
under inclusion of non-empty subsets. -/]
lemma isDownwardComplete_iff_singleton_mem {S : Type*} [Mul S]
    {P : Subsemigroup (PowerSemigroup S)} :
    IsDownwardComplete P ↔
      (∀ x : S, PowerSemigroup.singleton x ∈ P) ∧
        (∀ ⦃X Y : PowerSemigroup S⦄, X ∈ P → Y ≤ X → Y ∈ P) :=
  ⟨fun hP ↦ ⟨fun x ↦ hP.singleton_mem x, hP.2⟩,
   fun ⟨hSing, hDown⟩ ↦
     ⟨fun x ↦ ⟨PowerSemigroup.singleton x, hSing x, PowerSemigroup.mem_singleton_iff.mpr rfl⟩,
      hDown⟩⟩

end DownwardCompleteDef

section ExamplesBasic

/-- For any type $S$ with multiplication, the top `Subsemigroup` of `PowerSemigroup S` is
downward complete. -/
@[to_additive isAddDownwardComplete_top
/-- For any type $S$ with addition, the top `AddSubsemigroup` of `AddPowerSemigroup S` is
downward complete. -/]
theorem isDownwardComplete_top {S : Type*} [Mul S] :
    IsDownwardComplete (⊤ : Subsemigroup (PowerSemigroup S)) :=
  ⟨fun x ↦ ⟨PowerSemigroup.singleton x, Subsemigroup.mem_top _,
    PowerSemigroup.mem_singleton_iff.mpr rfl⟩,
   fun _ _ _ _ ↦ Subsemigroup.mem_top _⟩

/-- For a type $S$ with multiplication, the `Subsemigroup` of `PowerSemigroup S` consisting of
all finite non-empty subsets of $S$. -/
@[to_additive finAddSubsemigroup
/-- For a type $S$ with addition, the `AddSubsemigroup` of `AddPowerSemigroup S` consisting of
all finite non-empty subsets of $S$. -/]
def finSubsemigroup (S : Type*) [Mul S] : Subsemigroup (PowerSemigroup S) where
  carrier := {X : PowerSemigroup S | (X : Set S).Finite}
  mul_mem' hX hY := hX.mul hY

/-- Definitional unfolding of `finSubsemigroup`. -/
@[to_additive finAddSubsemigroup_def
/-- Definitional unfolding of `finAddSubsemigroup`. -/]
lemma finSubsemigroup_def (S : Type*) [Mul S] :
    (finSubsemigroup S : Set (PowerSemigroup S)) =
      {X : PowerSemigroup S | (X : Set S).Finite} := by
  rfl

/-- An element `X` of `PowerSemigroup S` belongs to `finSubsemigroup S` if and only if its
underlying subset of $S$ is finite. -/
@[to_additive (attr := simp, grind =) mem_finAddSubsemigroup
/-- An element `X` of `AddPowerSemigroup S` belongs to `finAddSubsemigroup S` if and only if
its underlying subset of $S$ is finite. -/]
lemma mem_finSubsemigroup {S : Type*} [Mul S] {X : PowerSemigroup S} :
    X ∈ finSubsemigroup S ↔ (X : Set S).Finite :=
  Iff.rfl

/-- For any type $S$ with multiplication, `finSubsemigroup S` is downward complete. -/
@[to_additive isAddDownwardComplete_finAddSubsemigroup
/-- For any type $S$ with addition, `finAddSubsemigroup S` is downward complete. -/]
theorem isDownwardComplete_finSubsemigroup {S : Type*} [Mul S] :
    IsDownwardComplete (finSubsemigroup S) :=
  ⟨fun x ↦ ⟨PowerSemigroup.singleton x, Set.finite_singleton x,
    PowerSemigroup.mem_singleton_iff.mpr rfl⟩,
   fun _ _ hX hYX ↦ hX.subset hYX⟩

/-- Canonical multiplicative equivalence between `FinPowerSemigroup S` and `finSubsemigroup S`
for a type $S$ with multiplication. -/
@[to_additive finAddEquivFinAddSubsemigroup
/-- Canonical additive equivalence between `FinAddPowerSemigroup S` and `finAddSubsemigroup S`
for a type $S$ with addition. -/]
def finMulEquivFinSubsemigroup (S : Type*) [Mul S] :
    FinPowerSemigroup S ≃* finSubsemigroup S where
  toFun X := ⟨FinPowerSemigroup.toPowerSemigroup X, mem_finSubsemigroup.mpr X.coe_finite⟩
  invFun X := ⟨(X : PowerSemigroup S), X.2, (X : PowerSemigroup S).coe_nonempty⟩
  left_inv X := SetLike.coe_injective (FinPowerSemigroup.coe_toPowerSemigroup X)
  right_inv _ := Subtype.ext (SetLike.coe_injective rfl)
  map_mul' X Y := Subtype.ext (map_mul FinPowerSemigroup.toPowerSemigroup X Y)

/-- Definitional unfolding of `finMulEquivFinSubsemigroup`. -/
@[to_additive finAddEquivFinAddSubsemigroup_def
/-- Definitional unfolding of `finAddEquivFinAddSubsemigroup`. -/]
lemma finMulEquivFinSubsemigroup_def {S : Type*} [Mul S] (X : FinPowerSemigroup S) :
    finMulEquivFinSubsemigroup S X =
      ⟨FinPowerSemigroup.toPowerSemigroup X, mem_finSubsemigroup.mpr X.coe_finite⟩ := by
  rfl

/-- Coercing `finMulEquivFinSubsemigroup S X` to `PowerSemigroup S` equals
`FinPowerSemigroup.toPowerSemigroup X`. -/
@[to_additive (attr := simp, grind =) coe_finAddEquivFinAddSubsemigroup_apply
/-- Coercing `finAddEquivFinAddSubsemigroup S X` to `AddPowerSemigroup S` equals
`FinAddPowerSemigroup.toAddPowerSemigroup X`. -/]
lemma coe_finMulEquivFinSubsemigroup_apply {S : Type*} [Mul S] (X : FinPowerSemigroup S) :
    (finMulEquivFinSubsemigroup S X : PowerSemigroup S) =
      FinPowerSemigroup.toPowerSemigroup X := by
  rfl

/-- Inverse evaluation of `finMulEquivFinSubsemigroup`. -/
@[to_additive finAddEquivFinAddSubsemigroup_symm_apply
/-- Inverse evaluation of `finAddEquivFinAddSubsemigroup`. -/]
lemma finMulEquivFinSubsemigroup_symm_apply {S : Type*} [Mul S] (X : finSubsemigroup S) :
    (finMulEquivFinSubsemigroup S).symm X =
      ⟨(X : PowerSemigroup S), mem_finSubsemigroup.mp X.2,
        (X : PowerSemigroup S).coe_nonempty⟩ := by
  rfl

/-- The underlying set of `(finMulEquivFinSubsemigroup S).symm X` equals
`(X : PowerSemigroup S)`. -/
@[to_additive (attr := simp, grind =) coe_finAddEquivFinAddSubsemigroup_symm_apply
/-- The underlying set of `(finAddEquivFinAddSubsemigroup S).symm X` equals
`(X : AddPowerSemigroup S)`. -/]
lemma coe_finMulEquivFinSubsemigroup_symm_apply {S : Type*} [Mul S] (X : finSubsemigroup S) :
    ((finMulEquivFinSubsemigroup S).symm X : Set S) = (X : PowerSemigroup S) := by
  rfl

/-- Membership in `(finMulEquivFinSubsemigroup S).symm X` coincides with membership in
`(X : PowerSemigroup S)`. -/
@[to_additive (attr := simp, grind =) mem_finAddEquivFinAddSubsemigroup_symm_apply
/-- Membership in `(finAddEquivFinAddSubsemigroup S).symm X` coincides with membership in
`(X : AddPowerSemigroup S)`. -/]
lemma mem_finMulEquivFinSubsemigroup_symm_apply {S : Type*} [Mul S]
    {X : finSubsemigroup S} {x : S} :
    x ∈ (finMulEquivFinSubsemigroup S).symm X ↔ x ∈ (X : PowerSemigroup S) :=
  Iff.rfl

/-- Applying `FinPowerSemigroup.toPowerSemigroup` to `(finMulEquivFinSubsemigroup S).symm X`
yields `(X : PowerSemigroup S)`. -/
@[to_additive (attr := simp, grind =)
  toAddPowerSemigroup_finAddEquivFinAddSubsemigroup_symm_apply
/-- Applying `FinAddPowerSemigroup.toAddPowerSemigroup` to
`(finAddEquivFinAddSubsemigroup S).symm X` yields `(X : AddPowerSemigroup S)`. -/]
lemma toPowerSemigroup_finMulEquivFinSubsemigroup_symm_apply {S : Type*} [Mul S]
    (X : finSubsemigroup S) :
    FinPowerSemigroup.toPowerSemigroup ((finMulEquivFinSubsemigroup S).symm X) =
      (X : PowerSemigroup S) := by
  rfl

/-- For a type $S$ with multiplication, the `Subsemigroup` of `PowerSemigroup S` consisting of
all singleton subsets $\{x\}$ for $x \in S$. -/
@[to_additive singletonAddSubsemigroup
/-- For a type $S$ with addition, the `AddSubsemigroup` of `AddPowerSemigroup S` consisting of
all singleton subsets $\{x\}$ for $x \in S$. -/]
def singletonSubsemigroup (S : Type*) [Mul S] : Subsemigroup (PowerSemigroup S) where
  carrier := {X : PowerSemigroup S | ∃ x : S, X = PowerSemigroup.singleton x}
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, PowerSemigroup.singleton_mul_singleton x y⟩

/-- Definitional unfolding of `singletonSubsemigroup`. -/
@[to_additive singletonAddSubsemigroup_def
/-- Definitional unfolding of `singletonAddSubsemigroup`. -/]
lemma singletonSubsemigroup_def (S : Type*) [Mul S] :
    (singletonSubsemigroup S : Set (PowerSemigroup S)) =
      {X : PowerSemigroup S | ∃ x : S, X = PowerSemigroup.singleton x} := by
  rfl

/-- An element `X` of `PowerSemigroup S` belongs to `singletonSubsemigroup S` if and only if
`X = PowerSemigroup.singleton x` for some `x : S`. -/
@[to_additive (attr := simp, grind =) mem_singletonAddSubsemigroup
/-- An element `X` of `AddPowerSemigroup S` belongs to `singletonAddSubsemigroup S` if and only
if `X = AddPowerSemigroup.singleton x` for some `x : S`. -/]
lemma mem_singletonSubsemigroup {S : Type*} [Mul S] {X : PowerSemigroup S} :
    X ∈ singletonSubsemigroup S ↔ ∃ x : S, X = PowerSemigroup.singleton x :=
  Iff.rfl

/-- For any type $S$ with multiplication, `singletonSubsemigroup S` is downward complete. -/
@[to_additive isAddDownwardComplete_singletonAddSubsemigroup
/-- For any type $S$ with addition, `singletonAddSubsemigroup S` is downward complete. -/]
theorem isDownwardComplete_singletonSubsemigroup {S : Type*} [Mul S] :
    IsDownwardComplete (singletonSubsemigroup S) := by
  refine ⟨fun x ↦ ⟨PowerSemigroup.singleton x, ⟨x, rfl⟩,
    PowerSemigroup.mem_singleton_iff.mpr rfl⟩, ?_⟩
  rintro _ Y ⟨x, rfl⟩ hYx
  obtain ⟨y, hy⟩ := Y.coe_nonempty
  obtain rfl : y = x := PowerSemigroup.mem_singleton_iff.mp (hYx hy)
  refine ⟨y, PowerSemigroup.ext fun z ↦
    ⟨fun hz ↦ PowerSemigroup.mem_singleton_iff.mpr
      (PowerSemigroup.mem_singleton_iff.mp (hYx hz)), ?_⟩⟩
  intro hz
  rw [PowerSemigroup.mem_singleton_iff] at hz
  exact hz ▸ hy

/-- For a type $S$ with multiplication, the canonical multiplicative equivalence
$S \simeq^* \mathrm{singletonSubsemigroup}\; S$ sending $x \in S$ to the singleton $\{x\}$. -/
@[to_additive
/-- For a type $S$ with addition, the canonical additive equivalence
$S \simeq^+ \mathrm{singletonAddSubsemigroup}\; S$ sending $x \in S$ to the singleton $\{x\}$. -/]
noncomputable def singletonMulEquiv (S : Type*) [Mul S] :
    S ≃* singletonSubsemigroup S where
  toFun x := ⟨PowerSemigroup.singleton x, x, rfl⟩
  invFun X := Classical.choose X.2
  left_inv x :=
    PowerSemigroup.singleton_injective
      (Classical.choose_spec
        (⟨x, rfl⟩ : ∃ y, PowerSemigroup.singleton x = PowerSemigroup.singleton y)).symm
  right_inv X := Subtype.ext (Classical.choose_spec X.2).symm
  map_mul' x y := Subtype.ext (PowerSemigroup.singleton_mul_singleton x y).symm

/-- Definitional unfolding of `singletonMulEquiv`. -/
@[to_additive
/-- Definitional unfolding of `singletonAddEquiv`. -/]
lemma singletonMulEquiv_def {S : Type*} [Mul S] (x : S) :
    singletonMulEquiv S x =
      ⟨PowerSemigroup.singleton x, mem_singletonSubsemigroup.mpr ⟨x, rfl⟩⟩ := by
  rfl

/-- Evaluating `singletonMulEquiv S` at `x` yields the bundled singleton
`⟨PowerSemigroup.singleton x, mem_singletonSubsemigroup.mpr ⟨x, rfl⟩⟩`. -/
@[to_additive (attr := simp, grind =)
/-- Evaluating `singletonAddEquiv S` at `x` yields the bundled singleton
`⟨AddPowerSemigroup.singleton x, mem_singletonAddSubsemigroup.mpr ⟨x, rfl⟩⟩`. -/]
lemma singletonMulEquiv_apply {S : Type*} [Mul S] (x : S) :
    singletonMulEquiv S x =
      ⟨PowerSemigroup.singleton x, mem_singletonSubsemigroup.mpr ⟨x, rfl⟩⟩ := by
  rfl

/-- Coercing `singletonMulEquiv S x` to `PowerSemigroup S` equals
`PowerSemigroup.singleton x`. -/
@[to_additive
/-- Coercing `singletonAddEquiv S x` to `AddPowerSemigroup S` equals
`AddPowerSemigroup.singleton x`. -/]
lemma coe_singletonMulEquiv_apply {S : Type*} [Mul S] (x : S) :
    (singletonMulEquiv S x : PowerSemigroup S) = PowerSemigroup.singleton x := by
  rfl

/-- Applying `(singletonMulEquiv S).symm` to the singleton `{x}` recovers `x`. -/
@[to_additive (attr := simp, grind =)
/-- Applying `(singletonAddEquiv S).symm` to the singleton `{x}` recovers `x`. -/]
lemma singletonMulEquiv_symm_singleton {S : Type*} [Mul S] (x : S) :
    (singletonMulEquiv S).symm
      ⟨PowerSemigroup.singleton x, mem_singletonSubsemigroup.mpr ⟨x, rfl⟩⟩ = x :=
  (singletonMulEquiv S).symm_apply_apply x

end ExamplesBasic

section CardinalExamples

open Cardinal

universe u

/-- For a type $S$ with multiplication and an infinite cardinal $\kappa$, the `Subsemigroup` of
`PowerSemigroup S` consisting of all non-empty subsets $X \subseteq S$ with $|X| < \kappa$. -/
@[to_additive ltCardAddSubsemigroup
/-- For a type $S$ with addition and an infinite cardinal $\kappa$, the `AddSubsemigroup` of
`AddPowerSemigroup S` consisting of all non-empty subsets $X \subseteq S$ with
$|X| < \kappa$. -/]
def ltCardSubsemigroup {S : Type u} [Mul S] (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    Subsemigroup (PowerSemigroup S) where
  carrier := {X : PowerSemigroup S | #(X : Set S) < κ}
  mul_mem' {X Y} hX hY := by
    change #((X * Y : PowerSemigroup S) : Set S) < κ
    rw [PowerSemigroup.coe_mul, ← Set.image2_mul]
    exact mk_image2_le.trans_lt (mul_lt_of_lt hκ hX hY)

/-- Definitional unfolding of `ltCardSubsemigroup`. -/
@[to_additive ltCardAddSubsemigroup_def
/-- Definitional unfolding of `ltCardAddSubsemigroup`. -/]
lemma ltCardSubsemigroup_def {S : Type u} [Mul S] (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    (ltCardSubsemigroup (S := S) κ hκ : Set (PowerSemigroup S)) =
      {X : PowerSemigroup S | #(X : Set S) < κ} := by
  rfl

/-- An element `X` of `PowerSemigroup S` belongs to `ltCardSubsemigroup κ hκ` if and only if
`#(X : Set S) < κ`. -/
@[to_additive (attr := simp, grind =) mem_ltCardAddSubsemigroup
/-- An element `X` of `AddPowerSemigroup S` belongs to `ltCardAddSubsemigroup κ hκ` if and only
if `#(X : Set S) < κ`. -/]
lemma mem_ltCardSubsemigroup {S : Type u} [Mul S] {κ : Cardinal.{u}} {hκ : ℵ₀ ≤ κ}
    {X : PowerSemigroup S} :
    X ∈ ltCardSubsemigroup κ hκ ↔ #(X : Set S) < κ :=
  Iff.rfl

/-- For any type $S$ with multiplication and every infinite cardinal $\kappa$,
`ltCardSubsemigroup κ hκ` is downward complete. -/
@[to_additive isAddDownwardComplete_ltCardAddSubsemigroup
/-- For any type $S$ with addition and every infinite cardinal $\kappa$,
`ltCardAddSubsemigroup κ hκ` is downward complete. -/]
theorem isDownwardComplete_ltCardSubsemigroup {S : Type u} [Mul S]
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    IsDownwardComplete (ltCardSubsemigroup (S := S) κ hκ) := by
  refine ⟨fun x ↦ ⟨PowerSemigroup.singleton x, ?_,
    PowerSemigroup.mem_singleton_iff.mpr rfl⟩, ?_⟩
  · change #(PowerSemigroup.singleton x : Set S) < κ
    rw [PowerSemigroup.coe_singleton, mk_singleton]
    exact one_lt_aleph0.trans_le hκ
  · exact fun _ _ hX hYX ↦ (mk_le_mk_of_subset hYX).trans_lt hX

/-- When $\kappa = \aleph_0$, `ltCardSubsemigroup κ hκ` coincides with `finSubsemigroup S`. -/
@[to_additive ltCardAddSubsemigroup_aleph0_eq_finAddSubsemigroup
/-- When $\kappa = \aleph_0$, `ltCardAddSubsemigroup κ hκ` coincides with
`finAddSubsemigroup S`. -/]
theorem ltCardSubsemigroup_aleph0_eq_finSubsemigroup {S : Type u} [Mul S] :
    ltCardSubsemigroup (S := S) ℵ₀ le_rfl = finSubsemigroup S := by
  ext X
  exact lt_aleph0_iff_set_finite

/-- For a type $S$ with multiplication and an infinite cardinal $\kappa$, the `Subsemigroup` of
`PowerSemigroup S` consisting of all non-empty subsets $X \subseteq S$ with $|X| \le \kappa$. -/
@[to_additive leCardAddSubsemigroup
/-- For a type $S$ with addition and an infinite cardinal $\kappa$, the `AddSubsemigroup` of
`AddPowerSemigroup S` consisting of all non-empty subsets $X \subseteq S$ with
$|X| \le \kappa$. -/]
def leCardSubsemigroup {S : Type u} [Mul S] (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    Subsemigroup (PowerSemigroup S) where
  carrier := {X : PowerSemigroup S | #(X : Set S) ≤ κ}
  mul_mem' {X Y} hX hY := by
    change #((X * Y : PowerSemigroup S) : Set S) ≤ κ
    rw [PowerSemigroup.coe_mul, ← Set.image2_mul]
    exact mk_image2_le.trans (mul_le_of_le hκ hX hY)

/-- Definitional unfolding of `leCardSubsemigroup`. -/
@[to_additive leCardAddSubsemigroup_def
/-- Definitional unfolding of `leCardAddSubsemigroup`. -/]
lemma leCardSubsemigroup_def {S : Type u} [Mul S] (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    (leCardSubsemigroup (S := S) κ hκ : Set (PowerSemigroup S)) =
      {X : PowerSemigroup S | #(X : Set S) ≤ κ} := by
  rfl

/-- An element `X` of `PowerSemigroup S` belongs to `leCardSubsemigroup κ hκ` if and only if
`#(X : Set S) ≤ κ`. -/
@[to_additive (attr := simp, grind =) mem_leCardAddSubsemigroup
/-- An element `X` of `AddPowerSemigroup S` belongs to `leCardAddSubsemigroup κ hκ` if and only
if `#(X : Set S) ≤ κ`. -/]
lemma mem_leCardSubsemigroup {S : Type u} [Mul S] {κ : Cardinal.{u}} {hκ : ℵ₀ ≤ κ}
    {X : PowerSemigroup S} :
    X ∈ leCardSubsemigroup κ hκ ↔ #(X : Set S) ≤ κ :=
  Iff.rfl

/-- For any type $S$ with multiplication and every infinite cardinal $\kappa$,
`leCardSubsemigroup κ hκ` is downward complete. -/
@[to_additive isAddDownwardComplete_leCardAddSubsemigroup
/-- For any type $S$ with addition and every infinite cardinal $\kappa$,
`leCardAddSubsemigroup κ hκ` is downward complete. -/]
theorem isDownwardComplete_leCardSubsemigroup {S : Type u} [Mul S]
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    IsDownwardComplete (leCardSubsemigroup (S := S) κ hκ) := by
  refine ⟨fun x ↦ ⟨PowerSemigroup.singleton x, ?_,
    PowerSemigroup.mem_singleton_iff.mpr rfl⟩, ?_⟩
  · change #(PowerSemigroup.singleton x : Set S) ≤ κ
    rw [PowerSemigroup.coe_singleton, mk_singleton]
    exact one_le_aleph0.trans hκ
  · exact fun _ _ hX hYX ↦ (mk_le_mk_of_subset hYX).trans hX

/-- When $\kappa = \max(\aleph_0, |S|)$, `leCardSubsemigroup κ hκ` equals the top `Subsemigroup`
of `PowerSemigroup S`. -/
@[to_additive leCardAddSubsemigroup_max_eq_top
/-- When $\kappa = \max(\aleph_0, |S|)$, `leCardAddSubsemigroup κ hκ` equals the top
`AddSubsemigroup` of `AddPowerSemigroup S`. -/]
theorem leCardSubsemigroup_max_eq_top {S : Type u} [Mul S] :
    leCardSubsemigroup (S := S) (max ℵ₀ #S) (le_max_left _ _) = ⊤ := by
  ext X
  simp only [mem_leCardSubsemigroup, Subsemigroup.mem_top, iff_true]
  exact (mk_set_le (X : Set S)).trans (le_max_right _ _)

end CardinalExamples

section CongruenceAndIntersections

/-- For a type $S$ with multiplication and a congruence `c : Con S`, the `Subsemigroup` of
`PowerSemigroup S` consisting of all non-empty subsets of $S$ contained in a single
$c$-equivalence class. -/
@[to_additive conAddSubsemigroup
/-- For a type $S$ with addition and an additive congruence `c : AddCon S`, the `AddSubsemigroup`
of `AddPowerSemigroup S` consisting of all non-empty subsets of $S$ contained in a single
$c$-equivalence class. -/]
def conSubsemigroup {S : Type*} [Mul S] (c : Con S) : Subsemigroup (PowerSemigroup S) where
  carrier := {X : PowerSemigroup S | ∀ x ∈ X, ∀ y ∈ X, c x y}
  mul_mem' hX hY _ hz₁ _ hz₂ := by
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := PowerSemigroup.mem_mul.mp hz₁
    obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := PowerSemigroup.mem_mul.mp hz₂
    exact c.mul (hX x₁ hx₁ x₂ hx₂) (hY y₁ hy₁ y₂ hy₂)

/-- Definitional unfolding of `conSubsemigroup`. -/
@[to_additive conAddSubsemigroup_def
/-- Definitional unfolding of `conAddSubsemigroup`. -/]
lemma conSubsemigroup_def {S : Type*} [Mul S] (c : Con S) :
    (conSubsemigroup c : Set (PowerSemigroup S)) =
      {X : PowerSemigroup S | ∀ x ∈ X, ∀ y ∈ X, c x y} := by
  rfl

/-- An element `X` of `PowerSemigroup S` belongs to `conSubsemigroup c` if and only if every
two elements of `X` are related by `c`. -/
@[to_additive (attr := simp, grind =) mem_conAddSubsemigroup
/-- An element `X` of `AddPowerSemigroup S` belongs to `conAddSubsemigroup c` if and only if
every two elements of `X` are related by `c`. -/]
lemma mem_conSubsemigroup {S : Type*} [Mul S] {c : Con S} {X : PowerSemigroup S} :
    X ∈ conSubsemigroup c ↔ ∀ x ∈ X, ∀ y ∈ X, c x y :=
  Iff.rfl

/-- For a type $S$ with multiplication and any congruence `c : Con S`, `conSubsemigroup c` is
downward complete. -/
@[to_additive isAddDownwardComplete_conAddSubsemigroup
/-- For a type $S$ with addition and any additive congruence `c : AddCon S`,
`conAddSubsemigroup c` is downward complete. -/]
theorem isDownwardComplete_conSubsemigroup {S : Type*} [Mul S] (c : Con S) :
    IsDownwardComplete (conSubsemigroup c) := by
  refine ⟨fun x ↦ ⟨PowerSemigroup.singleton x, ?_,
    PowerSemigroup.mem_singleton_iff.mpr rfl⟩, ?_⟩
  · intro y hy z hz
    rw [PowerSemigroup.mem_singleton_iff.mp hy, PowerSemigroup.mem_singleton_iff.mp hz]
    exact c.refl x
  · exact fun _ _ hX hYX x hx y hy ↦ hX x (hYX hx) y (hYX hy)

/-- For a type $S$ with multiplication, the intersection of any indexed family of downward
complete `Subsemigroup`s of `PowerSemigroup S` is downward complete. -/
@[to_additive isAddDownwardComplete_iInf
/-- For a type $S$ with addition, the intersection of any indexed family of downward complete
`AddSubsemigroup`s of `AddPowerSemigroup S` is downward complete. -/]
theorem isDownwardComplete_iInf {S : Type*} [Mul S] {ι : Sort*}
    {P : ι → Subsemigroup (PowerSemigroup S)} (hP : ∀ i, IsDownwardComplete (P i)) :
    IsDownwardComplete (⨅ i, P i) :=
  isDownwardComplete_iff_singleton_mem.mpr
    ⟨fun x ↦ Subsemigroup.mem_iInf.mpr fun i ↦ (hP i).singleton_mem x,
     fun _ _ hX hYX ↦ Subsemigroup.mem_iInf.mpr fun i ↦
       (hP i).mem_of_le (Subsemigroup.mem_iInf.mp hX i) hYX⟩

/-- For a type $S$ with multiplication, the intersection of any set of downward complete
`Subsemigroup`s of `PowerSemigroup S` is downward complete. -/
@[to_additive isAddDownwardComplete_sInf
/-- For a type $S$ with addition, the intersection of any set of downward complete
`AddSubsemigroup`s of `AddPowerSemigroup S` is downward complete. -/]
theorem isDownwardComplete_sInf {S : Type*} [Mul S]
    {s : Set (Subsemigroup (PowerSemigroup S))} (hs : ∀ P ∈ s, IsDownwardComplete P) :
    IsDownwardComplete (sInf s) :=
  isDownwardComplete_iff_singleton_mem.mpr
    ⟨fun x ↦ Subsemigroup.mem_sInf.mpr fun P hP ↦ (hs P hP).singleton_mem x,
     fun _ _ hX hYX ↦ Subsemigroup.mem_sInf.mpr fun P hP ↦
       (hs P hP).mem_of_le (Subsemigroup.mem_sInf.mp hX P hP) hYX⟩

/-- For a type $S$ with multiplication, the intersection of two downward complete
`Subsemigroup`s of `PowerSemigroup S` is downward complete. -/
@[to_additive isAddDownwardComplete_inf
/-- For a type $S$ with addition, the intersection of two downward complete `AddSubsemigroup`s of
`AddPowerSemigroup S` is downward complete. -/]
theorem isDownwardComplete_inf {S : Type*} [Mul S] {P Q : Subsemigroup (PowerSemigroup S)}
    (hP : IsDownwardComplete P) (hQ : IsDownwardComplete Q) :
    IsDownwardComplete (P ⊓ Q) :=
  isDownwardComplete_iff_singleton_mem.mpr
    ⟨fun x ↦ ⟨hP.singleton_mem x, hQ.singleton_mem x⟩,
     fun _ _ hX hYX ↦ ⟨hP.mem_of_le hX.1 hYX, hQ.mem_of_le hX.2 hYX⟩⟩

end CongruenceAndIntersections

section NonVacuityChecks

/-- Negative non-vacuity check on `AddPowerSemigroup ℕ`: the additive subsemigroup of non-empty
subsets of positive natural numbers is downward closed (and non-empty), yet fails to be downward
complete because no member contains `0`. -/
theorem not_isAddDownwardComplete_posNat :
    ¬ IsAddDownwardComplete
      ({ carrier := {X : AddPowerSemigroup ℕ | ∀ n ∈ X, 0 < n}
         add_mem' := fun hX _hY _ hz ↦
           let ⟨x, hx, y, _, hxy⟩ := AddPowerSemigroup.mem_add.mp hz
           hxy ▸ Nat.add_pos_left (hX x hx) y } :
        AddSubsemigroup (AddPowerSemigroup ℕ)) := by
  intro h
  obtain ⟨X, hXP, h0⟩ := h.exists_mem 0
  exact Nat.lt_irrefl 0 (hXP 0 h0)

/-- Negative non-vacuity check on `AddPowerSemigroup ℕ`: the additive subsemigroup whose sole
member is `Set.univ` covers `ℕ`, yet fails to be downward complete because it is not downward
closed. -/
theorem not_isAddDownwardComplete_univOnlyNat :
    ¬ IsAddDownwardComplete
      ({ carrier := {X : AddPowerSemigroup ℕ | (X : Set ℕ) = Set.univ}
         add_mem' := fun hX hY ↦ Set.eq_univ_of_forall fun n ↦
           AddPowerSemigroup.mem_add.mpr
             ⟨0, SetLike.mem_coe.mp (hX.symm ▸ Set.mem_univ 0),
              n, SetLike.mem_coe.mp (hY.symm ▸ Set.mem_univ n), zero_add n⟩ } :
        AddSubsemigroup (AddPowerSemigroup ℕ)) := by
  intro h
  have h0 := h.mem_of_le (X := ⟨Set.univ, Set.univ_nonempty⟩)
    (Y := AddPowerSemigroup.singleton (0 : ℕ)) rfl (Set.subset_univ _)
  exact one_ne_zero
    (AddPowerSemigroup.mem_singleton_iff.mp (SetLike.mem_coe.mp (h0.symm ▸ Set.mem_univ 1)))

end NonVacuityChecks

end Papers.arxiv_2402_11475
