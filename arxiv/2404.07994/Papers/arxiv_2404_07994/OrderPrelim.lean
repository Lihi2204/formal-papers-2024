module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Boczek, Tomasz Józefiak, Marek
   Kaluszka, Andrzej Okolewski, "The Choquet-like operator with respect to an admissible order
   as a tool for aggregating multivalued data", arXiv:2404.07994 (v1),
   https://arxiv.org/abs/2404.07994v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.FinCases

/-!
# Order, Semigroup, Aggregation, and Dissimilarity Preliminaries

This module formalizes Section 2 of Boczek, Józefiak, Kaluszka, and Okolewski
(`arXiv:2404.07994v1`): bounded subsets, admissible orders, compatibility of partial and total
orders with a commutative semigroup addition, cancellation, Lemmas 2.5–2.7 (`lem:1`, `lem:2`,
`lem:3`), `K`-valued aggregation and dissimilarity functions (`def:ag`, `def:dis`), restricted
monotonicity (Definition 3.5), and `n`-ary commutative semigroup sums `finSum`.

## Main declarations

- `IsBoundedSubset`, `IsAdmissibleOrder`, `IsOrderCompatAdd`, `IsStrictOrderCompatAdd`,
  `HasAddCancel`: order and addition-compatibility predicates.
- `isOrderCompatAdd_of_strict`, `isStrictOrderCompatAdd_of_cancel`,
  `hasAddCancel_of_admissible_strictCompat`, `le_of_add_le_add_right_of_strictCompat`,
  `eq_zero_of_add_eq_zero_of_strictCompat`: Lemmas 2.5, 2.6, and 2.7 (`lem:1`–`lem:3`).
- `PointwiseLe`, `IsAggregationFun`, `IsDissimilarityFun`, `orderIcc`, `IsNonDecreasingOn`:
  Sections 2.3–2.4 and Definition 3.5.
- `finSum` and its congruence, monotonicity, splitting, and cancellation API on any
  `AddCommSemigroup`.

## Source correspondence

- `main.tex` (`arXiv:2404.07994v1`):
  - Section 2.1: `IsBoundedSubset`, `IsAdmissibleOrder`.
  - Section 2.2 (`def:2.4`, `lem:1`, `lem:2`, `lem:3`): `IsOrderCompatAdd`,
    `IsStrictOrderCompatAdd`, `HasAddCancel`, `isOrderCompatAdd_of_strict`,
    `isStrictOrderCompatAdd_of_cancel`, `hasAddCancel_of_admissible_strictCompat`,
    `le_of_add_le_add_right_of_strictCompat`, `eq_zero_of_add_eq_zero_of_strictCompat`.
  - Section 2.3 (`def:ag`): `PointwiseLe`, `IsAggregationFun`.
  - Section 2.4 (`def:dis`): `IsDissimilarityFun`.
  - Section 3.2 (Definition 3.5): `orderIcc`, `IsNonDecreasingOn`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_07994

section OrderedSemigroup

variable {U : Type*}

/-- A subset `K ⊆ U` is bounded with respect to a partial order `leP` with least element `zeroK`
and greatest element `oneK` if `zeroK, oneK ∈ K` and `zeroK ≤ x ≤ oneK` for all `x ∈ K`. -/
def IsBoundedSubset (leP : PartialOrder U) (K : Set U) (zeroK oneK : U) : Prop :=
  zeroK ∈ K ∧ oneK ∈ K ∧ ∀ ⦃x : U⦄, x ∈ K → leP.le zeroK x ∧ leP.le x oneK

/-- Definitional unfolding of `IsBoundedSubset`. -/
@[simp, grind =]
lemma isBoundedSubset_iff {leP : PartialOrder U} {K : Set U} {zeroK oneK : U} :
    IsBoundedSubset leP K zeroK oneK ↔
      zeroK ∈ K ∧ oneK ∈ K ∧ ∀ ⦃x : U⦄, x ∈ K → leP.le zeroK x ∧ leP.le x oneK := Iff.rfl

/-- The least element of a bounded subset belongs to `K`. -/
lemma IsBoundedSubset.zero_mem {leP : PartialOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) : zeroK ∈ K := (isBoundedSubset_iff.mp hK).1

/-- The greatest element of a bounded subset belongs to `K`. -/
lemma IsBoundedSubset.one_mem {leP : PartialOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) : oneK ∈ K := (isBoundedSubset_iff.mp hK).2.1

/-- Every element of a bounded subset lies between `zeroK` and `oneK` in `leP`. -/
lemma IsBoundedSubset.bounds {leP : PartialOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) {x : U} (hx : x ∈ K) :
    leP.le zeroK x ∧ leP.le x oneK := (isBoundedSubset_iff.mp hK).2.2 hx

/-- A total order `leA` on `U` is admissible with respect to a partial order `leP` if `leA`
refines `leP`, i.e., `x ≤_p z → x ≤ z` for all `x, z ∈ U`. -/
def IsAdmissibleOrder (leP : PartialOrder U) (leA : LinearOrder U) : Prop :=
  ∀ ⦃x z : U⦄, leP.le x z → leA.le x z

/-- Definitional unfolding of `IsAdmissibleOrder`. -/
@[simp, grind =]
lemma isAdmissibleOrder_iff {leP : PartialOrder U} {leA : LinearOrder U} :
    IsAdmissibleOrder leP leA ↔ ∀ ⦃x z : U⦄, leP.le x z → leA.le x z := Iff.rfl

/-- If `K` is bounded w.r.t. `leP` and `leA` is admissible w.r.t. `leP`, then `zeroK` is the least
element and `oneK` is the greatest element of `K` w.r.t. `leA`. -/
lemma IsBoundedSubset.le_admissible {leP : PartialOrder U} {leA : LinearOrder U}
    {K : Set U} {zeroK oneK : U} (hK : IsBoundedSubset leP K zeroK oneK)
    (hadm : IsAdmissibleOrder leP leA) {x : U} (hx : x ∈ K) :
    leA.le zeroK x ∧ leA.le x oneK :=
  ⟨hadm (hK.bounds hx).1, hadm (hK.bounds hx).2⟩

/-- Strict refinement: if `leA` is admissible w.r.t. `leP` and `x <_p z`, then `x < z` in `leA`. -/
lemma IsAdmissibleOrder.lt_of_lt {leP : PartialOrder U} {leA : LinearOrder U}
    (hadm : IsAdmissibleOrder leP leA) {x z : U} (h : leP.lt x z) : leA.lt x z := by
  have hle : leP.le x z := ((leP.lt_iff_le_not_ge x z).mp h).1
  have hne : x ≠ z := fun heq ↦ ((leP.lt_iff_le_not_ge x z).mp h).2 (heq ▸ leP.le_refl x)
  exact (leA.lt_iff_le_not_ge x z).mpr
    ⟨hadm hle, fun hzx ↦ hne (leA.le_antisymm x z (hadm hle) hzx)⟩

/-- A partial order `leP` is compatible with addition on `U` if `x₁ ≤_p x₂ → x₁ + v ≤_p x₂ + v`
for all `x₁, x₂, v ∈ U` (Definition 2.3 / `def:2.4`). -/
def IsOrderCompatAdd [Add U] (leP : PartialOrder U) : Prop :=
  ∀ ⦃x₁ x₂ : U⦄ (v : U), leP.le x₁ x₂ → leP.le (x₁ + v) (x₂ + v)

/-- Definitional unfolding of `IsOrderCompatAdd`. -/
@[simp, grind =]
lemma isOrderCompatAdd_iff [Add U] {leP : PartialOrder U} :
    IsOrderCompatAdd leP ↔ ∀ ⦃x₁ x₂ : U⦄ (v : U), leP.le x₁ x₂ → leP.le (x₁ + v) (x₂ + v) :=
  Iff.rfl

/-- The strict part `<_p` of a partial order `leP` is compatible with addition on `U` if
`x₁ <_p x₂ → x₁ + v <_p x₂ + v` for all `x₁, x₂, v ∈ U` (Definition 2.3 / `def:2.4`). -/
def IsStrictOrderCompatAdd [Add U] (leP : PartialOrder U) : Prop :=
  ∀ ⦃x₁ x₂ : U⦄ (v : U), leP.lt x₁ x₂ → leP.lt (x₁ + v) (x₂ + v)

/-- Definitional unfolding of `IsStrictOrderCompatAdd`. -/
@[simp, grind =]
lemma isStrictOrderCompatAdd_iff [Add U] {leP : PartialOrder U} :
    IsStrictOrderCompatAdd leP ↔ ∀ ⦃x₁ x₂ : U⦄ (v : U), leP.lt x₁ x₂ → leP.lt (x₁ + v) (x₂ + v) :=
  Iff.rfl

/-- Addition on `U` satisfies the right cancellation law if `x₁ + v = x₂ + v → x₁ = x₂`
(Definition 2.4). -/
def HasAddCancel (U : Type*) [Add U] : Prop :=
  ∀ ⦃x₁ x₂ v : U⦄, x₁ + v = x₂ + v → x₁ = x₂

/-- Definitional unfolding of `HasAddCancel`. -/
@[simp, grind =]
lemma hasAddCancel_iff [Add U] :
    HasAddCancel U ↔ ∀ ⦃x₁ x₂ v : U⦄, x₁ + v = x₂ + v → x₁ = x₂ := Iff.rfl

/-- Left cancellation from right cancellation in an `AddCommSemigroup`. -/
lemma HasAddCancel.cancel_left [AddCommSemigroup U] (hcancel : HasAddCancel U)
    {v x₁ x₂ : U} (h : v + x₁ = v + x₂) : x₁ = x₂ := by
  apply hcancel (v := v)
  rw [add_comm x₁ v, add_comm x₂ v, h]

/-- Compatibility of `leP` with addition on both sides in an `AddCommSemigroup`. -/
lemma IsOrderCompatAdd.add_le_add [AddCommSemigroup U] {leP : PartialOrder U}
    (hcompat : IsOrderCompatAdd leP) {x₁ x₂ y₁ y₂ : U}
    (hx : leP.le x₁ x₂) (hy : leP.le y₁ y₂) : leP.le (x₁ + y₁) (x₂ + y₂) := by
  have h1 : leP.le (x₁ + y₁) (x₂ + y₁) := hcompat y₁ hx
  have h2 : leP.le (y₁ + x₂) (y₂ + x₂) := hcompat x₂ hy
  rw [add_comm y₁ x₂, add_comm y₂ x₂] at h2
  exact leP.le_trans _ _ _ h1 h2

/-- If the strict part of a partial order is compatible with addition, then the partial order
itself is compatible with addition (Lemma 2.5 / `lem:1`). -/
theorem isOrderCompatAdd_of_strict [Add U] {leP : PartialOrder U}
    (hstrict : IsStrictOrderCompatAdd leP) : IsOrderCompatAdd leP := by
  intro x₁ x₂ v hle
  by_cases heq : x₁ = x₂
  · subst heq; exact leP.le_refl _
  · have hlt : leP.lt x₁ x₂ :=
      (leP.lt_iff_le_not_ge x₁ x₂).mpr ⟨hle, fun h ↦ heq (leP.le_antisymm _ _ hle h)⟩
    exact ((leP.lt_iff_le_not_ge _ _).mp (hstrict v hlt)).1

/-- If addition satisfies the cancellation law and a partial order is compatible with addition,
then its strict part is also compatible with addition (Lemma 2.6 / `lem:2`). -/
theorem isStrictOrderCompatAdd_of_cancel [Add U] {leP : PartialOrder U}
    (hcancel : HasAddCancel U) (hcompat : IsOrderCompatAdd leP) :
    IsStrictOrderCompatAdd leP := by
  intro x₁ x₂ v hlt
  have hle : leP.le x₁ x₂ := ((leP.lt_iff_le_not_ge _ _).mp hlt).1
  have hnotge : ¬ leP.le x₂ x₁ := ((leP.lt_iff_le_not_ge _ _).mp hlt).2
  have hadd_le : leP.le (x₁ + v) (x₂ + v) := hcompat v hle
  refine (leP.lt_iff_le_not_ge _ _).mpr ⟨hadd_le, fun hge ↦ ?_⟩
  have heq : x₁ + v = x₂ + v := leP.le_antisymm _ _ hadd_le hge
  have hx : x₁ = x₂ := hcancel heq
  exact hnotge (hx ▸ leP.le_refl x₁)

/-- If a total order `leA` has strict part compatible with addition, then addition satisfies the
cancellation law (Lemma 2.7(a) / `lem:3`). -/
theorem hasAddCancel_of_admissible_strictCompat [Add U] {leA : LinearOrder U}
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) : HasAddCancel U := by
  intro x₁ x₂ v heq
  by_contra hne
  rcases leA.le_total x₁ x₂ with h12 | h21
  · have hlt : leA.lt x₁ x₂ :=
      (leA.lt_iff_le_not_ge _ _).mpr ⟨h12, fun h ↦ hne (leA.le_antisymm _ _ h12 h)⟩
    have hlt' := hstrict v hlt
    rw [heq] at hlt'
    exact ((leA.lt_iff_le_not_ge _ _).mp hlt').2 (leA.le_refl _)
  · have hlt : leA.lt x₂ x₁ :=
      (leA.lt_iff_le_not_ge _ _).mpr ⟨h21, fun h ↦ hne (leA.le_antisymm _ _ h h21)⟩
    have hlt' := hstrict v hlt
    rw [heq] at hlt'
    exact ((leA.lt_iff_le_not_ge _ _).mp hlt').2 (leA.le_refl _)

/-- Right order-cancellation: if a total order `leA` has strict part compatible with addition,
then `x₁ + v ≤ x₂ + v` implies `x₁ ≤ x₂` (Lemma 2.7(b) / `lem:3`). -/
theorem le_of_add_le_add_right_of_strictCompat [Add U] {leA : LinearOrder U}
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {x₁ x₂ v : U}
    (h : leA.le (x₁ + v) (x₂ + v)) : leA.le x₁ x₂ := by
  rcases leA.le_total x₁ x₂ with h12 | h21
  · exact h12
  · by_cases heq : x₁ = x₂
    · exact heq ▸ leA.le_refl x₁
    · have hlt : leA.lt x₂ x₁ :=
        (leA.lt_iff_le_not_ge _ _).mpr ⟨h21, fun h12 ↦ heq (leA.le_antisymm _ _ h12 h21)⟩
      exact False.elim (((leA.lt_iff_le_not_ge _ _).mp (hstrict v hlt)).2 h)

/-- Left order-cancellation in a commutative semigroup under strict compatibility of `leA`. -/
theorem le_of_add_le_add_left_of_strictCompat [AddCommSemigroup U] {leA : LinearOrder U}
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {v x₁ x₂ : U}
    (h : leA.le (v + x₁) (v + x₂)) : leA.le x₁ x₂ := by
  rw [add_comm v x₁, add_comm v x₂] at h
  exact le_of_add_le_add_right_of_strictCompat hstrict h

/-- Zero-sum property: if `leA` is admissible w.r.t. `leP`, its strict part is compatible with
commutative addition, `zeroK` is the least element of `K` w.r.t. `leP`, `zeroK + zeroK ∈ K`,
and `u + v = zeroK` with `u, v ∈ K`, then `u = zeroK` and `v = zeroK` (Lemma 2.7(c) / `lem:3`). -/
theorem eq_zero_of_add_eq_zero_of_strictCompat [AddCommSemigroup U]
    {leP : PartialOrder U} {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (hzz : zeroK + zeroK ∈ K) {u v : U} (hu : u ∈ K) (hv : v ∈ K)
    (hsum : u + v = zeroK) : u = zeroK ∧ v = zeroK := by
  have hcompat : IsOrderCompatAdd leA.toPartialOrder := isOrderCompatAdd_of_strict hstrict
  have h0_le_u : leA.le zeroK u := (hK.le_admissible hadm hu).1
  have h0_le_v : leA.le zeroK v := (hK.le_admissible hadm hv).1
  have h0_le_zz : leA.le zeroK (zeroK + zeroK) := (hK.le_admissible hadm hzz).1
  have hv_le : leA.le v zeroK := by
    have h1 : leA.le (zeroK + zeroK) (u + zeroK) := hcompat zeroK h0_le_u
    have h2 : leA.le (u + v) (u + zeroK) := by
      rw [hsum]; exact leA.le_trans _ _ _ h0_le_zz h1
    exact le_of_add_le_add_left_of_strictCompat hstrict h2
  have hu_le : leA.le u zeroK := by
    have h1 : leA.le (zeroK + zeroK) (v + zeroK) := hcompat zeroK h0_le_v
    have h2 : leA.le (v + u) (v + zeroK) := by
      rw [add_comm v u, hsum]; exact leA.le_trans _ _ _ h0_le_zz h1
    exact le_of_add_le_add_left_of_strictCompat hstrict h2
  exact ⟨leA.le_antisymm _ _ hu_le h0_le_u, leA.le_antisymm _ _ hv_le h0_le_v⟩

end OrderedSemigroup

section AggregationAndDissimilarity

variable {U : Type*}

/-- Componentwise order `≤_(n)` on `K^n` induced by `leA`. -/
def PointwiseLe (leA : LinearOrder U) {K : Set U} {n : ℕ} (X Z : Fin n → K) : Prop :=
  ∀ i : Fin n, leA.le (X i).1 (Z i).1

/-- Definitional unfolding of `PointwiseLe`. -/
@[simp, grind =]
lemma pointwiseLe_iff {leA : LinearOrder U} {K : Set U} {n : ℕ} {X Z : Fin n → K} :
    PointwiseLe leA X Z ↔ ∀ i : Fin n, leA.le (X i).1 (Z i).1 := Iff.rfl

/-- Reflexivity of `PointwiseLe`. -/
lemma PointwiseLe.refl (leA : LinearOrder U) {K : Set U} {n : ℕ} (X : Fin n → K) :
    PointwiseLe leA X X := fun _ ↦ leA.le_refl _

/-- Transitivity of `PointwiseLe`. -/
lemma PointwiseLe.trans {leA : LinearOrder U} {K : Set U} {n : ℕ} {X Y Z : Fin n → K}
    (hXY : PointwiseLe leA X Y) (hYZ : PointwiseLe leA Y Z) : PointwiseLe leA X Z :=
  fun i ↦ leA.le_trans _ _ _ (hXY i) (hYZ i)

/-- An `n`-ary `K`-valued aggregation function with respect to `leA` (Definition 2.8 / `def:ag`):
monotone w.r.t. `PointwiseLe leA` and preserving the constant `zeroK` and `oneK` tuples. -/
def IsAggregationFun (leA : LinearOrder U) {K : Set U} (zeroK oneK : K) {n : ℕ}
    (Ag : (Fin n → K) → K) : Prop :=
  (∀ ⦃X Z : Fin n → K⦄, PointwiseLe leA X Z → leA.le (Ag X).1 (Ag Z).1) ∧
    Ag (fun _ ↦ zeroK) = zeroK ∧ Ag (fun _ ↦ oneK) = oneK

/-- Definitional unfolding of `IsAggregationFun`. -/
@[simp, grind =]
lemma isAggregationFun_iff {leA : LinearOrder U} {K : Set U} {zeroK oneK : K} {n : ℕ}
    {Ag : (Fin n → K) → K} :
    IsAggregationFun leA zeroK oneK Ag ↔
      (∀ ⦃X Z : Fin n → K⦄, PointwiseLe leA X Z → leA.le (Ag X).1 (Ag Z).1) ∧
        Ag (fun _ ↦ zeroK) = zeroK ∧ Ag (fun _ ↦ oneK) = oneK := Iff.rfl

/-- A `K`-valued dissimilarity function with respect to `leA` (Definition 2.9 / `def:dis`). -/
def IsDissimilarityFun (leA : LinearOrder U) {K : Set U} (zeroK oneK : K)
    (d : K → K → K) : Prop :=
  (∀ x z : K, d x z = d z x) ∧
    d zeroK oneK = oneK ∧
    (∀ x : K, d x x = zeroK) ∧
    (∀ ⦃x y z : K⦄, leA.le x.1 y.1 → leA.le y.1 z.1 →
      leA.le (d x y).1 (d x z).1 ∧ leA.le (d y z).1 (d x z).1)

/-- Definitional unfolding of `IsDissimilarityFun`. -/
@[simp, grind =]
lemma isDissimilarityFun_iff {leA : LinearOrder U} {K : Set U} {zeroK oneK : K}
    {d : K → K → K} :
    IsDissimilarityFun leA zeroK oneK d ↔
      (∀ x z : K, d x z = d z x) ∧
        d zeroK oneK = oneK ∧
        (∀ x : K, d x x = zeroK) ∧
        (∀ ⦃x y z : K⦄, leA.le x.1 y.1 → leA.le y.1 z.1 →
          leA.le (d x y).1 (d x z).1 ∧ leA.le (d y z).1 (d x z).1) := Iff.rfl

/-- Restricted order interval `[u, v]_K = {x ∈ K | u ≤ x ≤ v}` with respect to `leA`. -/
def orderIcc (leA : LinearOrder U) {K : Set U} (u v : K) : Set K :=
  {x : K | leA.le u.1 x.1 ∧ leA.le x.1 v.1}

/-- Membership characterization for `orderIcc`. -/
@[simp, grind =]
lemma mem_orderIcc_iff {leA : LinearOrder U} {K : Set U} {u v x : K} :
    x ∈ orderIcc leA u v ↔ leA.le u.1 x.1 ∧ leA.le x.1 v.1 := Iff.rfl

/-- A function `H : K → U` is non-decreasing with respect to `leA` on a subset `K₀ ⊆ K`
(Definition 3.5). -/
def IsNonDecreasingOn (leA : LinearOrder U) {K : Set U} (K₀ : Set K) (H : K → U) : Prop :=
  ∀ ⦃x₁ x₂ : K⦄, x₁ ∈ K₀ → x₂ ∈ K₀ → leA.le x₁.1 x₂.1 → leA.le (H x₁) (H x₂)

/-- Definitional unfolding of `IsNonDecreasingOn`. -/
@[simp, grind =]
lemma isNonDecreasingOn_iff {leA : LinearOrder U} {K : Set U} {K₀ : Set K} {H : K → U} :
    IsNonDecreasingOn leA K₀ H ↔
      ∀ ⦃x₁ x₂ : K⦄, x₁ ∈ K₀ → x₂ ∈ K₀ → leA.le x₁.1 x₂.1 → leA.le (H x₁) (H x₂) := Iff.rfl

end AggregationAndDissimilarity

section SemigroupSum

/-- `n`-ary sum in an arbitrary commutative semigroup `(U, +)` for `0 < n`, representing
`f 0 + f 1 + ... + f (n - 1)`. -/
def finSum {U : Type*} [AddCommSemigroup U] : ∀ {n : ℕ}, 0 < n → (Fin n → U) → U
  | 1, _, f => f 0
  | k + 2, _, f => finSum (Nat.succ_pos k) (fun i ↦ f i.castSucc) + f (Fin.last (k + 1))

/-- Base case `n = 1` for `finSum`. -/
@[simp]
lemma finSum_one {U : Type*} [AddCommSemigroup U] (f : Fin 1 → U) :
    finSum (Nat.succ_pos 0) f = f 0 := by
  rw [finSum]

/-- Step equation for `finSum` at `k + 2`. -/
lemma finSum_succ {U : Type*} [AddCommSemigroup U] {k : ℕ} (f : Fin (k + 2) → U) :
    finSum (Nat.succ_pos (k + 1)) f =
      finSum (Nat.succ_pos k) (fun i ↦ f i.castSucc) + f (Fin.last (k + 1)) := by
  rw [finSum]

/-- Explicit formula for `finSum` at `n = 2`. -/
lemma finSum_two {U : Type*} [AddCommSemigroup U] (f : Fin 2 → U) :
    finSum (by decide : 0 < 2) f = f 0 + f 1 := by
  rw [finSum, finSum]; rfl

/-- Explicit formula for `finSum` at `n = 3`. -/
lemma finSum_three {U : Type*} [AddCommSemigroup U] (f : Fin 3 → U) :
    finSum (by decide : 0 < 3) f = f 0 + f 1 + f 2 := by
  rw [finSum, finSum, finSum]; rfl

/-- Congruence for `finSum`. -/
lemma finSum_congr {U : Type*} [AddCommSemigroup U] {n : ℕ} (hn : 0 < n) {f g : Fin n → U}
    (h : ∀ i, f i = g i) : finSum hn f = finSum hn g := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    induction m with
    | zero => rw [finSum_one, finSum_one, h 0]
    | succ k ih =>
      rw [finSum_succ, finSum_succ, ih (Nat.succ_pos k) (fun i ↦ h i.castSucc), h (Fin.last _)]

/-- Proof-irrelevance for the positivity proof argument of `finSum`. -/
lemma finSum_proof_irrel {U : Type*} [AddCommSemigroup U] {n : ℕ} (h₁ h₂ : 0 < n)
    (f : Fin n → U) : finSum h₁ f = finSum h₂ f := rfl

/-- Monotonicity of `finSum` under an addition-compatible partial order `leP`. -/
lemma finSum_le_finSum {U : Type*} [AddCommSemigroup U] {leP : PartialOrder U}
    (hcompat : IsOrderCompatAdd leP) {n : ℕ} (hn : 0 < n) {f g : Fin n → U}
    (h : ∀ i, leP.le (f i) (g i)) : leP.le (finSum hn f) (finSum hn g) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    induction m with
    | zero => rw [finSum_one, finSum_one]; exact h 0
    | succ k ih =>
      rw [finSum_succ, finSum_succ]
      exact hcompat.add_le_add (ih (Nat.succ_pos k) (fun i ↦ h i.castSucc)) (h (Fin.last _))

/-- Splitting off a single index `p` from `finSum` when `2 ≤ n`. -/
lemma finSum_eq_add_rest {U : Type*} [AddCommSemigroup U] {n : ℕ} (hn : 2 ≤ n)
    (f g : Fin n → U) (p : Fin n) (hrest : ∀ i : Fin n, i ≠ p → f i = g i) :
    ∃ r : U, finSum (by omega : 0 < n) f = f p + r ∧
      finSum (by omega : 0 < n) g = g p + r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero =>
    match p with
    | ⟨0, _⟩ =>
      refine ⟨f 1, finSum_two f, ?_⟩
      rw [finSum_two, hrest 1 (by simp [Fin.ext_iff])]; rfl
    | ⟨1, _⟩ =>
      refine ⟨f 0, by rw [finSum_two, add_comm]; rfl, ?_⟩
      rw [finSum_two, add_comm, hrest 0 (by simp [Fin.ext_iff])]; rfl
  | succ k ih =>
    by_cases hp : p = Fin.last (k + 2)
    · subst hp
      refine ⟨finSum (Nat.succ_pos (k + 1)) (fun i ↦ f i.castSucc), ?_, ?_⟩
      · rw [finSum_succ, add_comm]
      · rw [finSum_succ, add_comm]
        congr 1
        exact finSum_congr (Nat.succ_pos (k + 1))
          (fun i ↦ (hrest i.castSucc (Fin.castSucc_ne_last i)).symm)
    · obtain ⟨p', rfl⟩ := Fin.exists_castSucc_eq.mpr hp
      have hrest' : ∀ i : Fin (k + 2), i ≠ p' → f i.castSucc = g i.castSucc :=
        fun i hi ↦ hrest i.castSucc (fun h ↦ hi (Fin.castSucc_injective _ h))
      obtain ⟨r, hfr, hgr⟩ := ih (by omega)
        (fun i ↦ f i.castSucc) (fun i ↦ g i.castSucc) p' hrest'
      refine ⟨r + f (Fin.last (k + 2)), ?_, ?_⟩
      · rw [finSum_succ, hfr, add_assoc]
      · rw [finSum_succ, hgr, add_assoc, hrest (Fin.last (k + 2)) (Fin.castSucc_ne_last p').symm]

/-- Replacing a single coordinate in `finSum`: if `f` and `g` agree off `p` and `f p ≤ g p`, then
`finSum f ≤ finSum g` under an addition-compatible partial order. -/
lemma finSum_le_of_eq_off_one {U : Type*} [AddCommSemigroup U] {leP : PartialOrder U}
    (hcompat : IsOrderCompatAdd leP) {n : ℕ} (hn : 0 < n) {f g : Fin n → U} (p : Fin n)
    (hrest : ∀ i, i ≠ p → f i = g i) (hp : leP.le (f p) (g p)) :
    leP.le (finSum hn f) (finSum hn g) := by
  apply finSum_le_finSum hcompat hn
  intro i
  by_cases hi : i = p
  · subst hi; exact hp
  · rw [hrest i hi]

/-- Cancelling all indices other than `p` from `finSum f ≤ finSum g` under strict compatibility
of a linear order `leA`. -/
lemma le_of_finSum_le_of_eq_off_one {U : Type*} [AddCommSemigroup U] {leA : LinearOrder U}
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {n : ℕ} (hn : 0 < n)
    {f g : Fin n → U} (p : Fin n) (hrest : ∀ i, i ≠ p → f i = g i)
    (hle : leA.le (finSum hn f) (finSum hn g)) : leA.le (f p) (g p) := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨r, hfr, hgr⟩ := finSum_eq_add_rest hn2 f g p hrest
    rw [hfr, hgr] at hle
    exact le_of_add_le_add_right_of_strictCompat hstrict hle
  · have hn1 : n = 1 := by omega
    subst hn1
    have hp0 : p = 0 := Subsingleton.elim p 0
    subst hp0
    rw [finSum_one, finSum_one] at hle
    exact hle

/-- Splitting off two distinct indices `p ≠ q` from `finSum` when `3 ≤ n`. -/
lemma finSum_eq_add_pair_rest {U : Type*} [AddCommSemigroup U] {n : ℕ} (hn : 3 ≤ n)
    (f g : Fin n → U) (p q : Fin n) (hpq : p ≠ q)
    (hrest : ∀ i : Fin n, i ≠ p → i ≠ q → f i = g i) :
    ∃ r : U, finSum (by omega : 0 < n) f = (f p + f q) + r ∧
      finSum (by omega : 0 < n) g = (g p + g q) + r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  induction m with
  | zero =>
    match p, q with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hpq
    | ⟨0, _⟩, ⟨1, _⟩ =>
      refine ⟨f 2, finSum_three f, ?_⟩
      rw [finSum_three, hrest 2 (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; rfl
    | ⟨0, _⟩, ⟨2, _⟩ =>
      refine ⟨f 1, ?_, ?_⟩
      · rw [finSum_three]; change f 0 + f 1 + f 2 = (f 0 + f 2) + f 1; ac_rfl
      · rw [finSum_three, hrest 1 (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        change g 0 + g 1 + g 2 = (g 0 + g 2) + g 1; ac_rfl
    | ⟨1, _⟩, ⟨0, _⟩ =>
      refine ⟨f 2, ?_, ?_⟩
      · rw [finSum_three]; change f 0 + f 1 + f 2 = (f 1 + f 0) + f 2; ac_rfl
      · rw [finSum_three, hrest 2 (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        change g 0 + g 1 + g 2 = (g 1 + g 0) + g 2; ac_rfl
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hpq
    | ⟨1, _⟩, ⟨2, _⟩ =>
      refine ⟨f 0, ?_, ?_⟩
      · rw [finSum_three]; change f 0 + f 1 + f 2 = (f 1 + f 2) + f 0; ac_rfl
      · rw [finSum_three, hrest 0 (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        change g 0 + g 1 + g 2 = (g 1 + g 2) + g 0; ac_rfl
    | ⟨2, _⟩, ⟨0, _⟩ =>
      refine ⟨f 1, ?_, ?_⟩
      · rw [finSum_three]; change f 0 + f 1 + f 2 = (f 2 + f 0) + f 1; ac_rfl
      · rw [finSum_three, hrest 1 (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        change g 0 + g 1 + g 2 = (g 2 + g 0) + g 1; ac_rfl
    | ⟨2, _⟩, ⟨1, _⟩ =>
      refine ⟨f 0, ?_, ?_⟩
      · rw [finSum_three]; change f 0 + f 1 + f 2 = (f 2 + f 1) + f 0; ac_rfl
      · rw [finSum_three, hrest 0 (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        change g 0 + g 1 + g 2 = (g 2 + g 1) + g 0; ac_rfl
    | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hpq
  | succ k ih =>
    by_cases hp : p = Fin.last (k + 3)
    · subst hp
      obtain ⟨q', rfl⟩ := Fin.exists_castSucc_eq.mpr hpq.symm
      have hrest' : ∀ i : Fin (k + 3), i ≠ q' → f i.castSucc = g i.castSucc :=
        fun i hi ↦ hrest i.castSucc (Fin.castSucc_ne_last i)
          (fun h ↦ hi (Fin.castSucc_injective _ h))
      obtain ⟨r, hfr, hgr⟩ := finSum_eq_add_rest (by omega : 2 ≤ k + 3)
        (fun i ↦ f i.castSucc) (fun i ↦ g i.castSucc) q' hrest'
      refine ⟨r, ?_, ?_⟩
      · rw [finSum_succ, hfr]; ac_rfl
      · rw [finSum_succ, hgr]; ac_rfl
    · by_cases hq : q = Fin.last (k + 3)
      · subst hq
        obtain ⟨p', rfl⟩ := Fin.exists_castSucc_eq.mpr hp
        have hrest' : ∀ i : Fin (k + 3), i ≠ p' → f i.castSucc = g i.castSucc :=
          fun i hi ↦ hrest i.castSucc (fun h ↦ hi (Fin.castSucc_injective _ h))
            (Fin.castSucc_ne_last i)
        obtain ⟨r, hfr, hgr⟩ := finSum_eq_add_rest (by omega : 2 ≤ k + 3)
          (fun i ↦ f i.castSucc) (fun i ↦ g i.castSucc) p' hrest'
        refine ⟨r, ?_, ?_⟩
        · rw [finSum_succ, hfr]; ac_rfl
        · rw [finSum_succ, hgr]; ac_rfl
      · obtain ⟨p', rfl⟩ := Fin.exists_castSucc_eq.mpr hp
        obtain ⟨q', rfl⟩ := Fin.exists_castSucc_eq.mpr hq
        have hpq' : p' ≠ q' := fun h ↦ hpq (congrArg Fin.castSucc h)
        have hrest' : ∀ i : Fin (k + 3), i ≠ p' → i ≠ q' → f i.castSucc = g i.castSucc :=
          fun i h1 h2 ↦ hrest i.castSucc (fun h ↦ h1 (Fin.castSucc_injective _ h))
            (fun h ↦ h2 (Fin.castSucc_injective _ h))
        obtain ⟨r, hfr, hgr⟩ := ih (by omega)
          (fun i ↦ f i.castSucc) (fun i ↦ g i.castSucc) p' q' hpq' hrest'
        refine ⟨r + f (Fin.last (k + 3)), ?_, ?_⟩
        · rw [finSum_succ, hfr, add_assoc]
        · rw [finSum_succ, hgr, add_assoc,
            hrest (Fin.last (k + 3)) (Fin.castSucc_ne_last p').symm
              (Fin.castSucc_ne_last q').symm]

/-- Replacing two distinct coordinates `p ≠ q` in `finSum`: equality of pair sums implies
equality of `finSum`. -/
lemma finSum_eq_of_eq_off_two {U : Type*} [AddCommSemigroup U] {n : ℕ} (hn : 2 ≤ n)
    {f g : Fin n → U} {p q : Fin n} (hpq : p ≠ q)
    (hrest : ∀ i, i ≠ p → i ≠ q → f i = g i) (hpair : f p + f q = g p + g q) :
    finSum (by omega : 0 < n) f = finSum (by omega : 0 < n) g := by
  by_cases hn3 : 3 ≤ n
  · obtain ⟨r, hfr, hgr⟩ := finSum_eq_add_pair_rest hn3 f g p q hpq hrest
    rw [hfr, hgr, hpair]
  · have hn2 : n = 2 := by omega
    subst hn2
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · rw [finSum_two, finSum_two]; exact hpair
    · rw [finSum_two, finSum_two, add_comm (f 0), add_comm (g 0)]; exact hpair
    · exact absurd rfl hpq

/-- Replacing two distinct coordinates `p ≠ q` in `finSum`: inequality of pair sums implies
inequality of `finSum` under an addition-compatible partial order. -/
lemma finSum_le_of_eq_off_two {U : Type*} [AddCommSemigroup U] {leP : PartialOrder U}
    (hcompat : IsOrderCompatAdd leP) {n : ℕ} (hn : 2 ≤ n) {f g : Fin n → U}
    {p q : Fin n} (hpq : p ≠ q) (hrest : ∀ i, i ≠ p → i ≠ q → f i = g i)
    (hpair : leP.le (f p + f q) (g p + g q)) :
    leP.le (finSum (by omega : 0 < n) f) (finSum (by omega : 0 < n) g) := by
  by_cases hn3 : 3 ≤ n
  · obtain ⟨r, hfr, hgr⟩ := finSum_eq_add_pair_rest hn3 f g p q hpq hrest
    rw [hfr, hgr]
    exact hcompat r hpair
  · have hn2 : n = 2 := by omega
    subst hn2
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · rw [finSum_two, finSum_two]; exact hpair
    · rw [finSum_two, finSum_two, add_comm (f 0), add_comm (g 0)]; exact hpair
    · exact absurd rfl hpq

/-- Cancelling all indices other than `p ≠ q` from `finSum f = finSum g` under cancellation. -/
lemma add_eq_add_of_finSum_eq_of_eq_off_two {U : Type*} [AddCommSemigroup U]
    (hcancel : HasAddCancel U) {n : ℕ} (hn : 2 ≤ n) {f g : Fin n → U}
    {p q : Fin n} (hpq : p ≠ q) (hrest : ∀ i, i ≠ p → i ≠ q → f i = g i)
    (heq : finSum (by omega : 0 < n) f = finSum (by omega : 0 < n) g) :
    f p + f q = g p + g q := by
  by_cases hn3 : 3 ≤ n
  · obtain ⟨r, hfr, hgr⟩ := finSum_eq_add_pair_rest hn3 f g p q hpq hrest
    rw [hfr, hgr] at heq
    exact hcancel heq
  · have hn2 : n = 2 := by omega
    subst hn2
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · rw [finSum_two, finSum_two] at heq; exact heq
    · rw [finSum_two, finSum_two, add_comm (f 0), add_comm (g 0)] at heq; exact heq
    · exact absurd rfl hpq

/-- Cancelling all indices other than `p ≠ q` from `finSum f ≤ finSum g` under strict
compatibility of a linear order `leA`. -/
lemma add_le_add_of_finSum_le_of_eq_off_two {U : Type*} [AddCommSemigroup U]
    {leA : LinearOrder U} (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    {n : ℕ} (hn : 2 ≤ n) {f g : Fin n → U} {p q : Fin n} (hpq : p ≠ q)
    (hrest : ∀ i, i ≠ p → i ≠ q → f i = g i)
    (hle : leA.le (finSum (by omega : 0 < n) f) (finSum (by omega : 0 < n) g)) :
    leA.le (f p + f q) (g p + g q) := by
  by_cases hn3 : 3 ≤ n
  · obtain ⟨r, hfr, hgr⟩ := finSum_eq_add_pair_rest hn3 f g p q hpq hrest
    rw [hfr, hgr] at hle
    exact le_of_add_le_add_right_of_strictCompat hstrict hle
  · have hn2 : n = 2 := by omega
    subst hn2
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · rw [finSum_two, finSum_two] at hle; exact hle
    · rw [finSum_two, finSum_two, add_comm (f 0), add_comm (g 0)] at hle; exact hle
    · exact absurd rfl hpq

/-- In an `AddCommMonoid`, `finSum` agrees with the standard `Finset.univ` sum `∑ i, f i`. -/
lemma finSum_eq_sum {U : Type*} [AddCommMonoid U] {n : ℕ} (hn : 0 < n) (f : Fin n → U) :
    finSum hn f = ∑ i : Fin n, f i := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    induction m with
    | zero => rw [finSum_one]; simp
    | succ k ih =>
      rw [finSum_succ, ih (Nat.succ_pos k), ← Fin.sum_univ_castSucc]

/-- If `z + z = z`, then `finSum` of the constant function `fun _ ↦ z` equals `z`. -/
lemma finSum_const_of_idempotent {U : Type*} [AddCommSemigroup U] {z : U} (hz : z + z = z)
    {n : ℕ} (hn : 0 < n) : finSum hn (fun _ : Fin n ↦ z) = z := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    induction m with
    | zero => rw [finSum_one]
    | succ k ih => rw [finSum_succ, ih (Nat.succ_pos k), hz]

/-- `n`-ary zero-sum property: if `leA` is admissible w.r.t. `leP`, its strict part is compatible
with addition, `zeroK + zeroK ∈ K`, and `finSum hn (fun i ↦ (f i).1) = zeroK`, then every
summand equals `zeroK`. -/
lemma eq_zero_of_finSum_eq_zero {U : Type*} [AddCommSemigroup U]
    {leP : PartialOrder U} {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) (hzz : zeroK + zeroK ∈ K)
    {n : ℕ} (hn : 0 < n) (f : Fin n → K) (hsum : finSum hn (fun i ↦ (f i).1) = zeroK) :
    ∀ i : Fin n, (f i).1 = zeroK := by
  have hcompat : IsOrderCompatAdd leA.toPartialOrder := isOrderCompatAdd_of_strict hstrict
  have h0_le_zz : leA.le zeroK (zeroK + zeroK) := (hK.le_admissible hadm hzz).1
  have h0_le_finSum : ∀ {m : ℕ} (hm : 0 < m) (g : Fin m → K),
      leA.le zeroK (finSum hm (fun i ↦ (g i).1)) := by
    intro m hm g
    cases m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ k =>
      induction k with
      | zero => rw [finSum_one]; exact (hK.le_admissible hadm (g 0).2).1
      | succ j ih =>
        rw [finSum_succ]
        exact leA.le_trans _ _ _ h0_le_zz
          (hcompat.add_le_add (ih (Nat.succ_pos j) (fun i ↦ g i.castSucc))
            (hK.le_admissible hadm (g (Fin.last _)).2).1)
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    induction m with
    | zero =>
      intro i
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      rw [finSum_one] at hsum
      exact hsum
    | succ k ih =>
      intro i
      rw [finSum_succ] at hsum
      have hprefix_ge : leA.le zeroK (finSum (Nat.succ_pos k) (fun j ↦ (f j.castSucc).1)) :=
        h0_le_finSum (Nat.succ_pos k) (fun j ↦ f j.castSucc)
      have hlast_ge : leA.le zeroK (f (Fin.last (k + 1))).1 :=
        (hK.le_admissible hadm (f (Fin.last (k + 1))).2).1
      have hlast_le : leA.le (f (Fin.last (k + 1))).1 zeroK := by
        have h1 : leA.le (zeroK + zeroK)
            (finSum (Nat.succ_pos k) (fun j ↦ (f j.castSucc).1) + zeroK) :=
          hcompat zeroK hprefix_ge
        have h2 : leA.le (finSum (Nat.succ_pos k) (fun j ↦ (f j.castSucc).1) +
            (f (Fin.last (k + 1))).1)
            (finSum (Nat.succ_pos k) (fun j ↦ (f j.castSucc).1) + zeroK) := by
          rw [hsum]; exact leA.le_trans _ _ _ h0_le_zz h1
        exact le_of_add_le_add_left_of_strictCompat hstrict h2
      have hlast_eq : (f (Fin.last (k + 1))).1 = zeroK :=
        leA.le_antisymm _ _ hlast_le hlast_ge
      have hprefix_le : leA.le (finSum (Nat.succ_pos k) (fun j ↦ (f j.castSucc).1)) zeroK := by
        have h1 : leA.le (zeroK + zeroK) ((f (Fin.last (k + 1))).1 + zeroK) :=
          hcompat zeroK hlast_ge
        have h2 : leA.le (finSum (Nat.succ_pos k) (fun j ↦ (f j.castSucc).1) +
            (f (Fin.last (k + 1))).1)
            (zeroK + (f (Fin.last (k + 1))).1) := by
          rw [hsum, add_comm zeroK]; exact leA.le_trans _ _ _ h0_le_zz h1
        exact le_of_add_le_add_right_of_strictCompat hstrict h2
      have hprefix_eq : finSum (Nat.succ_pos k) (fun j ↦ (f j.castSucc).1) = zeroK :=
        leA.le_antisymm _ _ hprefix_le hprefix_ge
      exact Fin.lastCases hlast_eq
        (fun j ↦ ih (Nat.succ_pos k) (fun t ↦ f t.castSucc) hprefix_eq j) i

end SemigroupSum

end Papers.arxiv_2404_07994
