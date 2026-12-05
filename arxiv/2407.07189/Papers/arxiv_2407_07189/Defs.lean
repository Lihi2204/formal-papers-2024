module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ivanov, D. Kamburova, N. Zlateva, "On
   Long Orbit Empty Value (LOEV) principle", arXiv:2407.07189, https://arxiv.org/abs/2407.07189,
   DOI: https://doi.org/10.1080/02331934.2026.2661838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Sequences

/-!
# Shared Definitions for the Long Orbit Empty Value (LOEV) Principle

This module defines, under standard Lean axioms, the shared mathematical objects, predicates, and
APIs used across Sections 2–5 of M. Ivanov, D. Kamburova, and N. Zlateva, *On Long Orbit Empty
Value (LOEV) principle* (`arXiv:2407.07189`):

- **Set-valued maps, orbits, and discrete sets**: `domSet`, `IsNonStationary`, `IsIdempotentMap`
  (including the partial-order equivalence `IsIdempotentMap.partialOrder`), `IsFiniteOrbit`,
  `IsInfiniteOrbit`, `IsOrbitEndingAt`, `IsDivergentOrbit`, and `IsDiscreteSet` (including
  `isDiscreteSet_range_of_not_exists_convergent_subseq`).
- **Orbit continuity properties $(\ast)$, $(\ast_1)$, $(\ast_2)$**: `SatisfiesStar`,
  `SatisfiesStar1`, `SatisfiesStar2`, their implication chain, and equivalence under idempotency.
- **$h$-spaces and premetric spaces**: `IsHSpace` (with `isHSpace_dist` on metric spaces),
  `IsPremetricFn` (with `IsPremetricFn.t2Space` and `isPremetricFn_dist`), `HasFiniteGLength`,
  `IsSigmaCauchy`, `IsSigmaSemicomplete`, `IsSigmaComplete` (with `isSigmaComplete_dist`), and
  `orbitStepSup` with an `ENNReal`-valued supremum API.
- **Extended-real functions on `WithTop ℝ`**: `effDom`, `IsProper`, `IsBddBelowTop`, `realInf`,
  closed-sublevel characterization `lowerSemicontinuous_withTop_iff_isClosed_sublevel`, and
  `LowerSemicontinuous.add_coe` / `LowerSemicontinuous.sub_coe` / `LowerSemicontinuous.coe_add`.

## Main declarations

- `Papers.«arxiv-2407.07189».domSet`, `Papers.«arxiv-2407.07189».IsNonStationary`,
  `Papers.«arxiv-2407.07189».IsIdempotentMap`,
  `Papers.«arxiv-2407.07189».IsIdempotentMap.partialOrder`,
  `Papers.«arxiv-2407.07189».isIdempotentMap_of_partialOrder`
- `Papers.«arxiv-2407.07189».IsFiniteOrbit`, `Papers.«arxiv-2407.07189».IsInfiniteOrbit`,
  `Papers.«arxiv-2407.07189».IsOrbitEndingAt`, `Papers.«arxiv-2407.07189».IsDivergentOrbit`,
  `Papers.«arxiv-2407.07189».IsDiscreteSet`,
  `Papers.«arxiv-2407.07189».isDiscreteSet_range_of_not_exists_convergent_subseq`
- `Papers.«arxiv-2407.07189».SatisfiesStar`, `Papers.«arxiv-2407.07189».SatisfiesStar1`,
  `Papers.«arxiv-2407.07189».SatisfiesStar2`,
  `Papers.«arxiv-2407.07189».IsIdempotentMap.satisfiesStar1_iff_satisfiesStar2`
- `Papers.«arxiv-2407.07189».IsHSpace`, `Papers.«arxiv-2407.07189».isHSpace_dist`,
  `Papers.«arxiv-2407.07189».IsPremetricFn`, `Papers.«arxiv-2407.07189».IsPremetricFn.t2Space`,
  `Papers.«arxiv-2407.07189».HasFiniteGLength`, `Papers.«arxiv-2407.07189».IsSigmaCauchy`,
  `Papers.«arxiv-2407.07189».IsSigmaSemicomplete`, `Papers.«arxiv-2407.07189».IsSigmaComplete`,
  `Papers.«arxiv-2407.07189».isPremetricFn_dist`, `Papers.«arxiv-2407.07189».isSigmaComplete_dist`,
  `Papers.«arxiv-2407.07189».orbitStepSup`
- `Papers.«arxiv-2407.07189».effDom`, `Papers.«arxiv-2407.07189».IsProper`,
  `Papers.«arxiv-2407.07189».IsBddBelowTop`, `Papers.«arxiv-2407.07189».realInf`,
  `Papers.«arxiv-2407.07189».lowerSemicontinuous_withTop_iff_isClosed_sublevel`,
  `Papers.«arxiv-2407.07189».LowerSemicontinuous.add_coe`,
  `Papers.«arxiv-2407.07189».LowerSemicontinuous.sub_coe`,
  `Papers.«arxiv-2407.07189».LowerSemicontinuous.coe_add`

## Source correspondence

- `LOEV-arxive.tex`, Section 2 (lines 79–117, 238–248, 276–289): `domSet`, `IsNonStationary`,
  `IsFiniteOrbit`, `IsInfiniteOrbit`, `IsOrbitEndingAt`, `IsDivergentOrbit`, `IsDiscreteSet`,
  `SatisfiesStar`, `SatisfiesStar1`, `SatisfiesStar2`, `IsHSpace`, `IsIdempotentMap`,
  `orbitStepSup`.
- `LOEV-arxive.tex`, Section 3 (lines 295–319, 366–370, 440–552): `IsPremetricFn`,
  `IsPremetricFn.t2Space`, `HasFiniteGLength`, `IsSigmaCauchy`, `IsSigmaSemicomplete`,
  `effDom`, `IsProper`, `IsBddBelowTop`, `realInf`, and `WithTop ℝ` lower semicontinuity.
- `LOEV-arxive.tex`, Section 4 (lines 556–560): `IsSigmaComplete`, `isHSpace_dist`,
  `isPremetricFn_dist`, `isSigmaComplete_dist`.

-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2407_07189

/-! ### Set-Valued Maps, Orbits, and Discrete Sets -/

section Orbits

variable {X : Type*}

/-- Effective domain of a set-valued map `S : X → Set X`. -/
def domSet (S : X → Set X) : Set X := {x | (S x).Nonempty}

theorem domSet_def (S : X → Set X) : domSet S = {x | (S x).Nonempty} := rfl

@[simp, grind =]
theorem mem_domSet_iff {S : X → Set X} {x : X} : x ∈ domSet S ↔ (S x).Nonempty := Iff.rfl

/-- Non-membership in `domSet S` means `S x = ∅`. -/
theorem notMem_domSet_iff {S : X → Set X} {x : X} : x ∉ domSet S ↔ S x = ∅ :=
  Set.not_nonempty_iff_eq_empty

/-- Non-stationarity condition for a set-valued map `S : X → Set X`: `x ∉ S x` for all `x`. -/
def IsNonStationary (S : X → Set X) : Prop := ∀ x, x ∉ S x

theorem isNonStationary_def (S : X → Set X) : IsNonStationary S = (∀ x, x ∉ S x) := rfl

@[simp, grind =]
theorem isNonStationary_iff {S : X → Set X} : IsNonStationary S ↔ ∀ x, x ∉ S x := Iff.rfl

/-- Under `IsNonStationary S`, no point belongs to its own image `S x`. -/
theorem IsNonStationary.not_mem_self {S : X → Set X} (hS : IsNonStationary S) (x : X) :
    x ∉ S x := hS x

/-- Under `IsNonStationary S`, any `y ∈ S x` is distinct from `x`. -/
theorem IsNonStationary.ne_of_mem {S : X → Set X} (hS : IsNonStationary S) {x y : X}
    (hy : y ∈ S x) : y ≠ x := fun h ↦ hS x (h ▸ hy)

/-- Idempotency condition for `S : X → Set X`: `S(S(x)) ⊆ S(x)` for all `x`. -/
def IsIdempotentMap (S : X → Set X) : Prop := ∀ x y z, y ∈ S x → z ∈ S y → z ∈ S x

theorem isIdempotentMap_def (S : X → Set X) :
    IsIdempotentMap S = (∀ x y z, y ∈ S x → z ∈ S y → z ∈ S x) := rfl

@[simp, grind =]
theorem isIdempotentMap_iff {S : X → Set X} :
    IsIdempotentMap S ↔ ∀ x y z, y ∈ S x → z ∈ S y → z ∈ S x := Iff.rfl

/-- Transitivity form of `IsIdempotentMap`. -/
theorem IsIdempotentMap.trans {S : X → Set X} (hS : IsIdempotentMap S) {x y z : X}
    (hxy : y ∈ S x) (hyz : z ∈ S y) : z ∈ S x := hS x y z hxy hyz

/-- Equivalence between `IsIdempotentMap S` and `∀ x, (⋃ y ∈ S x, S y) ⊆ S x`. -/
theorem isIdempotentMap_iff_biUnion_subset {S : X → Set X} :
    IsIdempotentMap S ↔ ∀ x, (⋃ y ∈ S x, S y) ⊆ S x := by
  constructor
  · intro hS x z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨y, hy, hzy⟩ := hz
    exact hS x y z hy hzy
  · intro h x y z hy hz
    exact h x (Set.mem_biUnion hy hz)

/-- Transitivity of `y = x ∨ y ∈ S x` for an idempotent map `S`. -/
theorem IsIdempotentMap.rel_trans {S : X → Set X} (hS : IsIdempotentMap S) {a b c : X}
    (hab : a = b ∨ a ∈ S b) (hbc : b = c ∨ b ∈ S c) : a = c ∨ a ∈ S c := by
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (hS c b a hbc hab)

/-- Antisymmetry of `y = x ∨ y ∈ S x` for a non-stationary idempotent map `S`. -/
theorem IsIdempotentMap.rel_antisymm {S : X → Set X} (hns : IsNonStationary S)
    (hid : IsIdempotentMap S) {a b : X} (hab : a = b ∨ a ∈ S b) (hba : b = a ∨ b ∈ S a) :
    a = b := by
  rcases hab with rfl | hab
  · rfl
  · rcases hba with rfl | hba
    · rfl
    · exact absurd (hid a b a hba hab) (hns a)

/-- Partial order on `X` induced by a non-stationary idempotent map `S`, with
`y ≤ x ↔ y = x ∨ y ∈ S x`. -/
@[instance_reducible]
def IsIdempotentMap.partialOrder {S : X → Set X} (hns : IsNonStationary S)
    (hid : IsIdempotentMap S) : PartialOrder X where
  le y x := y = x ∨ y ∈ S x
  le_refl _ := Or.inl rfl
  le_trans _ _ _ := hid.rel_trans
  le_antisymm _ _ := hid.rel_antisymm hns

/-- Order characterization for `IsIdempotentMap.partialOrder`. -/
theorem IsIdempotentMap.partialOrder_le_iff {S : X → Set X} (hns : IsNonStationary S)
    (hid : IsIdempotentMap S) (y x : X) :
    @LE.le X (hid.partialOrder hns).toLE y x ↔ y = x ∨ y ∈ S x := Iff.rfl

/-- Conversely, if `y ↦ x ↦ (y = x ∨ y ∈ S x)` is a partial order and `S` is non-stationary, then
`S` is idempotent. -/
theorem isIdempotentMap_of_partialOrder {S : X → Set X} (hns : IsNonStationary S)
    (r : PartialOrder X) (hr : ∀ y x : X, r.le y x ↔ y = x ∨ y ∈ S x) :
    IsIdempotentMap S := by
  intro x y z hy hz
  have hzy : r.le z y := (hr z y).2 (Or.inr hz)
  have hyx : r.le y x := (hr y x).2 (Or.inr hy)
  rcases (hr z x).1 (r.le_trans z y x hzy hyx) with rfl | hzx
  · exact absurd (r.le_antisymm z y hzy hyx ▸ hy) (hns y)
  · exact hzx

/-- Finite `S`-orbit of length `n` starting at `x₀`. -/
def IsFiniteOrbit (S : X → Set X) (x₀ : X) (n : ℕ) (u : Fin (n + 1) → X) : Prop :=
  u 0 = x₀ ∧ ∀ i : Fin n, u i.succ ∈ S (u i.castSucc)

theorem isFiniteOrbit_def (S : X → Set X) (x₀ : X) (n : ℕ) (u : Fin (n + 1) → X) :
    IsFiniteOrbit S x₀ n u = (u 0 = x₀ ∧ ∀ i : Fin n, u i.succ ∈ S (u i.castSucc)) := rfl

@[simp, grind =]
theorem isFiniteOrbit_iff {S : X → Set X} {x₀ : X} {n : ℕ} {u : Fin (n + 1) → X} :
    IsFiniteOrbit S x₀ n u ↔ u 0 = x₀ ∧ ∀ i : Fin n, u i.succ ∈ S (u i.castSucc) := Iff.rfl

/-- Initial point of a finite `S`-orbit. -/
theorem IsFiniteOrbit.head {S : X → Set X} {x₀ : X} {n : ℕ} {u : Fin (n + 1) → X}
    (hu : IsFiniteOrbit S x₀ n u) : u 0 = x₀ := hu.1

/-- Step property of a finite `S`-orbit. -/
theorem IsFiniteOrbit.step {S : X → Set X} {x₀ : X} {n : ℕ} {u : Fin (n + 1) → X}
    (hu : IsFiniteOrbit S x₀ n u) (i : Fin n) : u i.succ ∈ S (u i.castSucc) := hu.2 i

/-- Truncating a finite `S`-orbit at `k : Fin (n + 1)` yields a finite `S`-orbit of length
`k.val` ending at `u k`. -/
theorem IsFiniteOrbit.truncate {S : X → Set X} {x₀ : X} {n : ℕ} {u : Fin (n + 1) → X}
    (hu : IsFiniteOrbit S x₀ n u) (k : Fin (n + 1)) :
    IsFiniteOrbit S x₀ k.val (fun i : Fin (k.val + 1) ↦ u ⟨i.val, by omega⟩) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · simpa using hu.1
  · have hi : i.val < n := by omega
    simpa [Fin.castSucc, Fin.succ] using hu.2 ⟨i.val, hi⟩

/-- Infinite `S`-orbit starting at `x₀`. -/
def IsInfiniteOrbit (S : X → Set X) (x₀ : X) (u : ℕ → X) : Prop :=
  u 0 = x₀ ∧ ∀ i : ℕ, u (i + 1) ∈ S (u i)

theorem isInfiniteOrbit_def (S : X → Set X) (x₀ : X) (u : ℕ → X) :
    IsInfiniteOrbit S x₀ u = (u 0 = x₀ ∧ ∀ i : ℕ, u (i + 1) ∈ S (u i)) := rfl

@[simp, grind =]
theorem isInfiniteOrbit_iff {S : X → Set X} {x₀ : X} {u : ℕ → X} :
    IsInfiniteOrbit S x₀ u ↔ u 0 = x₀ ∧ ∀ i : ℕ, u (i + 1) ∈ S (u i) := Iff.rfl

/-- Initial point of an infinite `S`-orbit. -/
theorem IsInfiniteOrbit.head {S : X → Set X} {x₀ : X} {u : ℕ → X}
    (hu : IsInfiniteOrbit S x₀ u) : u 0 = x₀ := hu.1

/-- Step property of an infinite `S`-orbit. -/
theorem IsInfiniteOrbit.step {S : X → Set X} {x₀ : X} {u : ℕ → X}
    (hu : IsInfiniteOrbit S x₀ u) (i : ℕ) : u (i + 1) ∈ S (u i) := hu.2 i

/-- Every finite prefix of an infinite `S`-orbit is a finite `S`-orbit. -/
theorem IsInfiniteOrbit.take {S : X → Set X} {x₀ : X} {u : ℕ → X}
    (hu : IsInfiniteOrbit S x₀ u) (n : ℕ) :
    IsFiniteOrbit S x₀ n (fun i : Fin (n + 1) ↦ u i.val) :=
  ⟨hu.1, fun i ↦ hu.2 i.val⟩

/-- Along an infinite `S`-orbit for an idempotent map `S`, any later term lies in `S` of any
earlier term. -/
theorem IsIdempotentMap.mem_of_lt_infiniteOrbit {S : X → Set X} (hS : IsIdempotentMap S)
    {x₀ : X} {u : ℕ → X} (hu : IsInfiniteOrbit S x₀ u) {i j : ℕ} (hij : i < j) :
    u j ∈ S (u i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction k with
  | zero => simpa using hu.2 i
  | succ k ih =>
    have hlt : i < i + k + 1 := by omega
    exact hS (u i) (u (i + k + 1)) (u (i + k + 1 + 1)) (ih hlt) (hu.2 (i + k + 1))

section Topological

variable [TopologicalSpace X]

/-- An `S`-orbit starting at `x₀` ends at `xbar` if it is a finite `S`-orbit ending at `xbar` or
an infinite `S`-orbit converging to `xbar`. -/
def IsOrbitEndingAt (S : X → Set X) (x₀ xbar : X) : Prop :=
  (∃ n : ℕ, ∃ u : Fin (n + 1) → X, IsFiniteOrbit S x₀ n u ∧ u (Fin.last n) = xbar) ∨
    (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ Filter.Tendsto u Filter.atTop (nhds xbar))

theorem isOrbitEndingAt_def (S : X → Set X) (x₀ xbar : X) :
    IsOrbitEndingAt S x₀ xbar =
      ((∃ n : ℕ, ∃ u : Fin (n + 1) → X, IsFiniteOrbit S x₀ n u ∧ u (Fin.last n) = xbar) ∨
        (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ Filter.Tendsto u Filter.atTop (nhds xbar))) :=
  rfl

@[simp, grind =]
theorem isOrbitEndingAt_iff {S : X → Set X} {x₀ xbar : X} :
    IsOrbitEndingAt S x₀ xbar ↔
      (∃ n : ℕ, ∃ u : Fin (n + 1) → X, IsFiniteOrbit S x₀ n u ∧ u (Fin.last n) = xbar) ∨
        (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ Filter.Tendsto u Filter.atTop (nhds xbar)) :=
  Iff.rfl

/-- A finite `S`-orbit starting at `x₀` ends at its last element. -/
theorem IsFiniteOrbit.isOrbitEndingAt {S : X → Set X} {x₀ : X} {n : ℕ} {u : Fin (n + 1) → X}
    (hu : IsFiniteOrbit S x₀ n u) : IsOrbitEndingAt S x₀ (u (Fin.last n)) :=
  Or.inl ⟨n, u, hu, rfl⟩

/-- A convergent infinite `S`-orbit starting at `x₀` ends at its limit. -/
theorem IsInfiniteOrbit.isOrbitEndingAt {S : X → Set X} {x₀ xbar : X} {u : ℕ → X}
    (hu : IsInfiniteOrbit S x₀ u) (hlim : Filter.Tendsto u Filter.atTop (nhds xbar)) :
    IsOrbitEndingAt S x₀ xbar :=
  Or.inr ⟨u, hu, hlim⟩

/-- A divergent `S`-orbit starting at `x₀` is an infinite `S`-orbit that converges nowhere. -/
def IsDivergentOrbit (S : X → Set X) (x₀ : X) (u : ℕ → X) : Prop :=
  IsInfiniteOrbit S x₀ u ∧ ∀ x : X, ¬ Filter.Tendsto u Filter.atTop (nhds x)

theorem isDivergentOrbit_def (S : X → Set X) (x₀ : X) (u : ℕ → X) :
    IsDivergentOrbit S x₀ u =
      (IsInfiniteOrbit S x₀ u ∧ ∀ x : X, ¬ Filter.Tendsto u Filter.atTop (nhds x)) := rfl

@[simp, grind =]
theorem isDivergentOrbit_iff {S : X → Set X} {x₀ : X} {u : ℕ → X} :
    IsDivergentOrbit S x₀ u ↔
      IsInfiniteOrbit S x₀ u ∧ ∀ x : X, ¬ Filter.Tendsto u Filter.atTop (nhds x) := Iff.rfl

/-- Underlying infinite orbit of a divergent orbit. -/
theorem IsDivergentOrbit.isInfiniteOrbit {S : X → Set X} {x₀ : X} {u : ℕ → X}
    (hu : IsDivergentOrbit S x₀ u) : IsInfiniteOrbit S x₀ u := hu.1

/-- Non-convergence property of a divergent orbit. -/
theorem IsDivergentOrbit.not_tendsto {S : X → Set X} {x₀ : X} {u : ℕ → X}
    (hu : IsDivergentOrbit S x₀ u) (x : X) : ¬ Filter.Tendsto u Filter.atTop (nhds x) := hu.2 x

/-- A subset `M : Set X` is discrete if it is closed and all of its points are isolated in `M`. -/
def IsDiscreteSet (M : Set X) : Prop :=
  IsClosed M ∧ ∀ x ∈ M, ∃ U, IsOpen U ∧ U ∩ M = {x}

theorem isDiscreteSet_def (M : Set X) :
    IsDiscreteSet M = (IsClosed M ∧ ∀ x ∈ M, ∃ U, IsOpen U ∧ U ∩ M = {x}) := rfl

@[simp, grind =]
theorem isDiscreteSet_iff {M : Set X} :
    IsDiscreteSet M ↔ IsClosed M ∧ ∀ x ∈ M, ∃ U, IsOpen U ∧ U ∩ M = {x} := Iff.rfl

/-- Closedness of a discrete set. -/
theorem IsDiscreteSet.isClosed {M : Set X} (hM : IsDiscreteSet M) : IsClosed M := hM.1

/-- Isolation of every point of a discrete set. -/
theorem IsDiscreteSet.exists_isOpen_inter_eq_singleton {M : Set X} (hM : IsDiscreteSet M)
    {x : X} (hx : x ∈ M) : ∃ U, IsOpen U ∧ U ∩ M = {x} := hM.2 x hx

/-- `IsDiscreteSet M` is equivalent to `M` being closed with the discrete subspace topology. -/
theorem isDiscreteSet_iff_isClosed_and_discreteTopology {M : Set X} :
    IsDiscreteSet M ↔ IsClosed M ∧ DiscreteTopology M := by
  constructor
  · rintro ⟨hclosed, hiso⟩
    refine ⟨hclosed, discreteTopology_iff_isOpen_singleton.2 fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨U, hU, hUM⟩ := hiso x hx
    have hpre : ((↑) : M → X) ⁻¹' U = ({⟨x, hx⟩} : Set M) := by
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
      have hyU : y ∈ U ∩ M ↔ y ∈ ({x} : Set X) := by rw [hUM]
      simpa [hy] using hyU
    rw [← hpre]
    exact hU.preimage continuous_subtype_val
  · rintro ⟨hclosed, _⟩
    exact ⟨hclosed, fun x hx ↦ isOpen_inter_eq_singleton_of_mem_discrete
      DiscreteTopology.isDiscrete hx⟩

/-- In a first countable `T₁` space, if `u : ℕ → X` has no convergent subsequence, then
`Set.range u` is a discrete set. -/
theorem isDiscreteSet_range_of_not_exists_convergent_subseq
    [FirstCountableTopology X] [T1Space X] {u : ℕ → X}
    (hu : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : X,
      Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x)) :
    IsDiscreteSet (Set.range u) := by
  classical
  have hnot : ∀ (l : X) (φ : ℕ → ℕ), StrictMono φ →
      ¬ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds l) :=
    fun l φ hφ hlim ↦ hu ⟨φ, hφ, l, hlim⟩
  refine ⟨isClosed_range_of_not_tendsto hnot, fun x hx ↦ ?_⟩
  by_contra! hno
  have hx_cl : x ∈ closure (Set.range u \ {x}) := by
    rw [mem_closure_iff]
    intro U hU hxU
    by_contra! hdisj
    refine hno U hU ?_
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyU, hyr⟩
      by_contra hyx
      exact Set.not_nonempty_iff_eq_empty.2 hdisj ⟨y, hyU, hyr, hyx⟩
    · rintro rfl
      exact ⟨hxU, hx⟩
  obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.1 hx_cl
  choose m hm using fun k ↦ (hv_mem k).1
  have hm_atTop : Filter.Tendsto m Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    by_contra! hfreq
    have hinf : ∃ n < N, ∀ M : ℕ, ∃ k ≥ M, m k = n := by
      by_contra! hfin
      choose B hB using hfin
      let M : ℕ := Finset.sup (Finset.range N) fun n ↦ if h : n < N then B n h else 0
      obtain ⟨k, hkM, hmk⟩ := hfreq M
      have hkB : k ≥ B (m k) hmk := hkM.trans' (by
        have hmem : m k ∈ Finset.range N := Finset.mem_range.2 hmk
        have := Finset.le_sup (f := fun n ↦ if h : n < N then B n h else 0) hmem
        simpa [hmk] using this)
      exact hB (m k) hmk k hkB rfl
    obtain ⟨n, _, hn_inf⟩ := hinf
    obtain ⟨ψ, hψ_mono, hψ_eq⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.2 hn_inf)
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ u n) Filter.atTop (nhds x) :=
      (hv_lim.comp hψ_mono.tendsto_atTop).congr fun j ↦ by simp [← hm (ψ j), hψ_eq j]
    rw [tendsto_const_nhds_iff] at hconst
    exact (hv_mem (ψ 0)).2 (Set.mem_singleton_iff.2 (by rw [← hm (ψ 0), hψ_eq 0, hconst]))
  have hstep : ∀ k : ℕ, ∃ j > k, m j > m k := fun k ↦ by
    obtain ⟨j, hj⟩ := (Filter.tendsto_atTop_atTop.1 hm_atTop) (m k + 1)
    exact ⟨max j (k + 1), by omega, by have := hj (max j (k + 1)) (le_max_left _ _); omega⟩
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ Classical.choose (hstep prev))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hstep (φ k))).1
  have hmφ_mono : StrictMono (m ∘ φ) := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hstep (φ k))).2
  refine hnot x (m ∘ φ) hmφ_mono ?_
  exact (hv_lim.comp hφ_mono.tendsto_atTop).congr fun k ↦ (hm (φ k)).symm

end Topological

end Orbits

/-! ### Orbit Continuity Properties $(\ast)$, $(\ast_1)$, and $(\ast_2)$ -/

section StarProperties

variable {X : Type*} [TopologicalSpace X]

/-- Property $(\ast)$ for a set-valued map `S : X → Set X`. -/
def SatisfiesStar (S : X → Set X) : Prop :=
  IsNonStationary S ∧
    ∀ x y, y ∈ S x → ∀ u : ℕ → X, Filter.Tendsto u Filter.atTop (nhds x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, y ∈ S (u (φ k))

theorem satisfiesStar_def (S : X → Set X) :
    SatisfiesStar S =
      (IsNonStationary S ∧
        ∀ x y, y ∈ S x → ∀ u : ℕ → X, Filter.Tendsto u Filter.atTop (nhds x) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, y ∈ S (u (φ k))) := rfl

@[simp, grind =]
theorem satisfiesStar_iff {S : X → Set X} :
    SatisfiesStar S ↔
      IsNonStationary S ∧
        ∀ x y, y ∈ S x → ∀ u : ℕ → X, Filter.Tendsto u Filter.atTop (nhds x) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, y ∈ S (u (φ k)) := Iff.rfl

/-- Non-stationarity of a map satisfying `SatisfiesStar`. -/
theorem SatisfiesStar.isNonStationary {S : X → Set X} (hS : SatisfiesStar S) :
    IsNonStationary S := hS.1

/-- Property $(\ast_1)$ at `x₀` for a set-valued map `S : X → Set X`. -/
def SatisfiesStar1 (S : X → Set X) (x₀ : X) : Prop :=
  IsNonStationary S ∧
    ∀ u : ℕ → X, IsInfiniteOrbit S x₀ u → ∀ x, Filter.Tendsto u Filter.atTop (nhds x) →
      ∀ y ∈ S x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, y ∈ S (u (φ k))

theorem satisfiesStar1_def (S : X → Set X) (x₀ : X) :
    SatisfiesStar1 S x₀ =
      (IsNonStationary S ∧
        ∀ u : ℕ → X, IsInfiniteOrbit S x₀ u → ∀ x, Filter.Tendsto u Filter.atTop (nhds x) →
          ∀ y ∈ S x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, y ∈ S (u (φ k))) := rfl

@[simp, grind =]
theorem satisfiesStar1_iff {S : X → Set X} {x₀ : X} :
    SatisfiesStar1 S x₀ ↔
      IsNonStationary S ∧
        ∀ u : ℕ → X, IsInfiniteOrbit S x₀ u → ∀ x, Filter.Tendsto u Filter.atTop (nhds x) →
          ∀ y ∈ S x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, y ∈ S (u (φ k)) := Iff.rfl

/-- Non-stationarity of a map satisfying `SatisfiesStar1`. -/
theorem SatisfiesStar1.isNonStationary {S : X → Set X} {x₀ : X} (hS : SatisfiesStar1 S x₀) :
    IsNonStationary S := hS.1

/-- Property $(\ast_2)$ at `x₀` for a set-valued map `S : X → Set X`. -/
def SatisfiesStar2 (S : X → Set X) (x₀ : X) : Prop :=
  IsNonStationary S ∧
    ∀ u : ℕ → X, IsInfiniteOrbit S x₀ u → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ x, Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) →
        ∀ y ∈ S x, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, y ∈ S (u (φ (ψ j)))

theorem satisfiesStar2_def (S : X → Set X) (x₀ : X) :
    SatisfiesStar2 S x₀ =
      (IsNonStationary S ∧
        ∀ u : ℕ → X, IsInfiniteOrbit S x₀ u → ∀ φ : ℕ → ℕ, StrictMono φ →
          ∀ x, Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) →
            ∀ y ∈ S x, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, y ∈ S (u (φ (ψ j)))) := rfl

@[simp, grind =]
theorem satisfiesStar2_iff {S : X → Set X} {x₀ : X} :
    SatisfiesStar2 S x₀ ↔
      IsNonStationary S ∧
        ∀ u : ℕ → X, IsInfiniteOrbit S x₀ u → ∀ φ : ℕ → ℕ, StrictMono φ →
          ∀ x, Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) →
            ∀ y ∈ S x, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, y ∈ S (u (φ (ψ j))) := Iff.rfl

/-- Non-stationarity of a map satisfying `SatisfiesStar2`. -/
theorem SatisfiesStar2.isNonStationary {S : X → Set X} {x₀ : X} (hS : SatisfiesStar2 S x₀) :
    IsNonStationary S := hS.1

/-- Property $(\ast)$ implies $(\ast_2)$ at every base point `x₀`. -/
theorem SatisfiesStar.satisfiesStar2 {S : X → Set X} (hS : SatisfiesStar S) (x₀ : X) :
    SatisfiesStar2 S x₀ :=
  ⟨hS.1, fun u _ φ _ x hx y hy ↦ hS.2 x y hy (u ∘ φ) hx⟩

/-- Property $(\ast_2)$ at `x₀` implies $(\ast_1)$ at `x₀`. -/
theorem SatisfiesStar2.satisfiesStar1 {S : X → Set X} {x₀ : X} (hS : SatisfiesStar2 S x₀) :
    SatisfiesStar1 S x₀ :=
  ⟨hS.1, fun u hu x hx y hy ↦ hS.2 u hu id strictMono_id x hx y hy⟩

/-- Property $(\ast)$ implies $(\ast_1)$ at every base point `x₀`. -/
theorem SatisfiesStar.satisfiesStar1 {S : X → Set X} (hS : SatisfiesStar S) (x₀ : X) :
    SatisfiesStar1 S x₀ :=
  (hS.satisfiesStar2 x₀).satisfiesStar1

/-- For an idempotent set-valued map `S`, properties $(\ast_1)$ and $(\ast_2)$ at `x₀` are
equivalent. -/
theorem IsIdempotentMap.satisfiesStar1_iff_satisfiesStar2 {S : X → Set X} {x₀ : X}
    (hid : IsIdempotentMap S) :
    SatisfiesStar1 S x₀ ↔ SatisfiesStar2 S x₀ := by
  refine ⟨fun h1 ↦ ⟨h1.1, fun u hu φ hφ x hx y hy ↦ ?_⟩, fun h2 ↦ h2.satisfiesStar1⟩
  let v : ℕ → X := fun k ↦ if k = 0 then x₀ else u (φ k)
  have hv_orb : IsInfiniteOrbit S x₀ v := by
    refine ⟨rfl, fun i ↦ ?_⟩
    cases i with
    | zero =>
      have h01 : 0 < φ 1 := lt_of_le_of_lt (Nat.zero_le (φ 0)) (hφ zero_lt_one)
      simpa [v, ← hu.1] using hid.mem_of_lt_infiniteOrbit hu h01
    | succ k =>
      have hkk : φ (k + 1) < φ (k + 2) := hφ (Nat.lt_succ_self (k + 1))
      simpa [v] using hid.mem_of_lt_infiniteOrbit hu hkk
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds x) := by
    refine hx.congr' (Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    simp [v, Nat.ne_of_gt hk]
  obtain ⟨ψ₀, hψ₀_mono, hψ₀_mem⟩ := h1.2 v hv_orb x hv_lim y hy
  refine ⟨fun j ↦ ψ₀ (j + 1), fun a b hab ↦ hψ₀_mono (Nat.add_lt_add_right hab 1), fun j ↦ ?_⟩
  have hpos : ψ₀ (j + 1) ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le (ψ₀ 0))
    (hψ₀_mono (Nat.zero_lt_succ j)))
  simpa [v, hpos] using hψ₀_mem (j + 1)

end StarProperties

/-! ### $h$-Spaces -/

section HSpace

variable {X : Type*}

/-- Generalized distance predicate defining an $h$-space on a first countable Hausdorff space
`X`. -/
def IsHSpace [TopologicalSpace X] (h : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ h x y) ∧
    (∀ x y, h x y = 0 ↔ x = y) ∧
    (∀ x (u : ℕ → X),
      Filter.Tendsto (fun n ↦ h x (u n)) Filter.atTop (nhds 0) →
      Filter.Tendsto u Filter.atTop (nhds x)) ∧
    (∀ x (u : ℕ → X),
      Filter.Tendsto u Filter.atTop (nhds x) →
      Filter.Tendsto (fun n ↦ h (u (n + 1)) (u n)) Filter.atTop (nhds 0))

theorem isHSpace_def [TopologicalSpace X] (h : X → X → ℝ) :
    IsHSpace h =
      ((∀ x y, 0 ≤ h x y) ∧
        (∀ x y, h x y = 0 ↔ x = y) ∧
        (∀ x (u : ℕ → X),
          Filter.Tendsto (fun n ↦ h x (u n)) Filter.atTop (nhds 0) →
          Filter.Tendsto u Filter.atTop (nhds x)) ∧
        (∀ x (u : ℕ → X),
          Filter.Tendsto u Filter.atTop (nhds x) →
          Filter.Tendsto (fun n ↦ h (u (n + 1)) (u n)) Filter.atTop (nhds 0))) := rfl

@[simp, grind =]
theorem isHSpace_iff [TopologicalSpace X] {h : X → X → ℝ} :
    IsHSpace h ↔
      (∀ x y, 0 ≤ h x y) ∧
        (∀ x y, h x y = 0 ↔ x = y) ∧
        (∀ x (u : ℕ → X),
          Filter.Tendsto (fun n ↦ h x (u n)) Filter.atTop (nhds 0) →
          Filter.Tendsto u Filter.atTop (nhds x)) ∧
        (∀ x (u : ℕ → X),
          Filter.Tendsto u Filter.atTop (nhds x) →
          Filter.Tendsto (fun n ↦ h (u (n + 1)) (u n)) Filter.atTop (nhds 0)) := Iff.rfl

section Projections

variable [TopologicalSpace X] {h : X → X → ℝ}

/-- Nonnegativity of an $h$-space distance function. -/
theorem IsHSpace.nonneg (hh : IsHSpace h) (x y : X) : 0 ≤ h x y := hh.1 x y

/-- Zero characterization `h x y = 0 ↔ x = y` in an $h$-space. -/
theorem IsHSpace.eq_zero_iff (hh : IsHSpace h) (x y : X) : h x y = 0 ↔ x = y := hh.2.1 x y

/-- Equality from vanishing `h x y = 0` in an $h$-space. -/
theorem IsHSpace.eq_of_eq_zero (hh : IsHSpace h) {x y : X} (hxy : h x y = 0) : x = y :=
  (hh.eq_zero_iff x y).1 hxy

/-- Diagonal vanishing `h x x = 0` in an $h$-space. -/
theorem IsHSpace.self (hh : IsHSpace h) (x : X) : h x x = 0 := (hh.eq_zero_iff x x).2 rfl

/-- Strict positivity `0 < h x y` for distinct points in an $h$-space. -/
theorem IsHSpace.pos_of_ne (hh : IsHSpace h) {x y : X} (hxy : x ≠ y) : 0 < h x y :=
  lt_of_le_of_ne (hh.nonneg x y) fun h0 ↦ hxy (hh.eq_of_eq_zero h0.symm)

/-- Convergence criterion `h x (u n) → 0 → u n → x` in an $h$-space. -/
theorem IsHSpace.tendsto_of_tendsto_zero (hh : IsHSpace h) (x : X) (u : ℕ → X)
    (hu : Filter.Tendsto (fun n ↦ h x (u n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds x) := hh.2.2.1 x u hu

/-- Consecutive-step vanishing `u n → x → h (u (n + 1)) (u n) → 0` in an $h$-space. -/
theorem IsHSpace.tendsto_succ_zero (hh : IsHSpace h) (x : X) (u : ℕ → X)
    (hu : Filter.Tendsto u Filter.atTop (nhds x)) :
    Filter.Tendsto (fun n ↦ h (u (n + 1)) (u n)) Filter.atTop (nhds 0) := hh.2.2.2 x u hu

end Projections

/-- Any metric space `(X, dist)` is an $h$-space with `h = dist`. -/
theorem isHSpace_dist [MetricSpace X] : IsHSpace (dist : X → X → ℝ) := by
  refine ⟨fun x y ↦ dist_nonneg, fun x y ↦ dist_eq_zero, fun x u hu ↦ ?_, fun x u hu ↦ ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_comm] using hu
  · have hu1 : Filter.Tendsto (fun n ↦ u (n + 1)) Filter.atTop (nhds x) :=
      hu.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [dist_self] using hu1.dist hu

end HSpace

/-! ### Premetric Functions, $\Sigma_g$-Semicompleteness, and Orbit Step Suprema -/

section Premetric

variable {X : Type*}

/-- Premetric function `g : X → X → ℝ` on a topological space `X`: nonnegative, separating, and
continuous in its second argument. -/
def IsPremetricFn [TopologicalSpace X] (g : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y = 0 ↔ x = y) ∧ (∀ x, Continuous (fun y ↦ g x y))

theorem isPremetricFn_def [TopologicalSpace X] (g : X → X → ℝ) :
    IsPremetricFn g =
      ((∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y = 0 ↔ x = y) ∧
        (∀ x, Continuous (fun y ↦ g x y))) := rfl

@[simp, grind =]
theorem isPremetricFn_iff [TopologicalSpace X] {g : X → X → ℝ} :
    IsPremetricFn g ↔
      (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y = 0 ↔ x = y) ∧
        (∀ x, Continuous (fun y ↦ g x y)) := Iff.rfl

section PremetricAPI

variable [TopologicalSpace X] {g : X → X → ℝ}

/-- Nonnegativity of a premetric function. -/
theorem IsPremetricFn.nonneg (hg : IsPremetricFn g) (x y : X) : 0 ≤ g x y := hg.1 x y

/-- Zero characterization `g x y = 0 ↔ x = y` of a premetric function. -/
theorem IsPremetricFn.eq_zero_iff (hg : IsPremetricFn g) (x y : X) : g x y = 0 ↔ x = y :=
  hg.2.1 x y

/-- Equality from `g x y = 0` for a premetric function. -/
theorem IsPremetricFn.eq_of_eq_zero (hg : IsPremetricFn g) {x y : X} (hxy : g x y = 0) : x = y :=
  (hg.eq_zero_iff x y).1 hxy

/-- Diagonal vanishing `g x x = 0` of a premetric function. -/
theorem IsPremetricFn.self (hg : IsPremetricFn g) (x : X) : g x x = 0 :=
  (hg.eq_zero_iff x x).2 rfl

/-- Strict positivity `0 < g x y` for distinct points under a premetric function. -/
theorem IsPremetricFn.pos_of_ne (hg : IsPremetricFn g) {x y : X} (hxy : x ≠ y) : 0 < g x y :=
  lt_of_le_of_ne (hg.nonneg x y) fun h0 ↦ hxy (hg.eq_of_eq_zero h0.symm)

/-- Continuity of `y ↦ g x y` for each fixed `x`. -/
theorem IsPremetricFn.continuous_right (hg : IsPremetricFn g) (x : X) :
    Continuous (fun y ↦ g x y) := hg.2.2 x

/-- Any topological space admitting a premetric function is Hausdorff (`T2Space`). -/
theorem IsPremetricFn.t2Space (hg : IsPremetricFn g) : T2Space X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  let r : ℝ := g x y / 2
  have hr : 0 < r := half_pos (hg.pos_of_ne hxy)
  refine ⟨{z | g x z < r}, {z | r < g x z}, isOpen_lt (hg.continuous_right x) continuous_const,
    isOpen_lt continuous_const (hg.continuous_right x), ?_, ?_, ?_⟩
  · simp [r, hg.self x, hr]
  · simp [r, half_lt_self (hg.pos_of_ne hxy)]
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [Set.mem_ofPred_eq] at hz1 hz2
    exact lt_asymm hz1 hz2

end PremetricAPI

/-- A sequence `u : ℕ → X` has finite `g`-length if `∑ i, g (u (i + 1)) (u i)` is summable. -/
def HasFiniteGLength (g : X → X → ℝ) (u : ℕ → X) : Prop :=
  Summable (fun i ↦ g (u (i + 1)) (u i))

theorem hasFiniteGLength_def (g : X → X → ℝ) (u : ℕ → X) :
    HasFiniteGLength g u = Summable (fun i ↦ g (u (i + 1)) (u i)) := rfl

@[simp, grind =]
theorem hasFiniteGLength_iff {g : X → X → ℝ} {u : ℕ → X} :
    HasFiniteGLength g u ↔ Summable (fun i ↦ g (u (i + 1)) (u i)) := Iff.rfl

/-- Summability of step lengths for a sequence of finite `g`-length. -/
theorem HasFiniteGLength.summable {g : X → X → ℝ} {u : ℕ → X} (hu : HasFiniteGLength g u) :
    Summable (fun i ↦ g (u (i + 1)) (u i)) := hu

/-- Step lengths of a sequence of finite `g`-length tend to `0`. -/
theorem HasFiniteGLength.tendsto_zero {g : X → X → ℝ} {u : ℕ → X} (hu : HasFiniteGLength g u) :
    Filter.Tendsto (fun i ↦ g (u (i + 1)) (u i)) Filter.atTop (nhds 0) :=
  hu.summable.tendsto_atTop_zero

/-- A sequence `u : ℕ → X` is $\Sigma_g$-Cauchy if it has finite `g`-length. -/
def IsSigmaCauchy (g : X → X → ℝ) (u : ℕ → X) : Prop := HasFiniteGLength g u

theorem isSigmaCauchy_def (g : X → X → ℝ) (u : ℕ → X) :
    IsSigmaCauchy g u = HasFiniteGLength g u := rfl

@[simp, grind =]
theorem isSigmaCauchy_iff {g : X → X → ℝ} {u : ℕ → X} :
    IsSigmaCauchy g u ↔ HasFiniteGLength g u := Iff.rfl

/-- A $\Sigma_g$-Cauchy sequence has finite `g`-length. -/
theorem IsSigmaCauchy.hasFiniteGLength {g : X → X → ℝ} {u : ℕ → X} (hu : IsSigmaCauchy g u) :
    HasFiniteGLength g u := hu

/-- Step lengths of a $\Sigma_g$-Cauchy sequence tend to `0`. -/
theorem IsSigmaCauchy.tendsto_zero {g : X → X → ℝ} {u : ℕ → X} (hu : IsSigmaCauchy g u) :
    Filter.Tendsto (fun i ↦ g (u (i + 1)) (u i)) Filter.atTop (nhds 0) :=
  hu.hasFiniteGLength.tendsto_zero

/-- A topological space with `g : X → X → ℝ` is $\Sigma_g$-semicomplete if every
$\Sigma_g$-Cauchy sequence has a convergent subsequence. -/
def IsSigmaSemicomplete [TopologicalSpace X] (g : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsSigmaCauchy g u →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : X, Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x)

theorem isSigmaSemicomplete_def [TopologicalSpace X] (g : X → X → ℝ) :
    IsSigmaSemicomplete g =
      (∀ u : ℕ → X, IsSigmaCauchy g u →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : X, Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x)) := rfl

@[simp, grind =]
theorem isSigmaSemicomplete_iff [TopologicalSpace X] {g : X → X → ℝ} :
    IsSigmaSemicomplete g ↔
      ∀ u : ℕ → X, IsSigmaCauchy g u →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : X, Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) :=
  Iff.rfl

/-- A topological space with `g : X → X → ℝ` is $\Sigma_g$-complete if every $\Sigma_g$-Cauchy
sequence converges. -/
def IsSigmaComplete [TopologicalSpace X] (g : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, IsSigmaCauchy g u → ∃ x : X, Filter.Tendsto u Filter.atTop (nhds x)

theorem isSigmaComplete_def [TopologicalSpace X] (g : X → X → ℝ) :
    IsSigmaComplete g =
      (∀ u : ℕ → X, IsSigmaCauchy g u → ∃ x : X, Filter.Tendsto u Filter.atTop (nhds x)) := rfl

@[simp, grind =]
theorem isSigmaComplete_iff [TopologicalSpace X] {g : X → X → ℝ} :
    IsSigmaComplete g ↔
      ∀ u : ℕ → X, IsSigmaCauchy g u → ∃ x : X, Filter.Tendsto u Filter.atTop (nhds x) := Iff.rfl

/-- $\Sigma_g$-completeness implies $\Sigma_g$-semicompleteness. -/
theorem IsSigmaComplete.isSigmaSemicomplete [TopologicalSpace X] {g : X → X → ℝ}
    (hg : IsSigmaComplete g) : IsSigmaSemicomplete g :=
  fun u hu ↦ ⟨id, strictMono_id, hg u hu⟩

/-- The metric `dist` on any metric space is a premetric function. -/
theorem isPremetricFn_dist [MetricSpace X] : IsPremetricFn (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, fun _ ↦ continuous_const.dist continuous_id⟩

/-- On any complete metric space, `dist` is $\Sigma_{\mathrm{dist}}$-complete. -/
theorem isSigmaComplete_dist [MetricSpace X] [CompleteSpace X] :
    IsSigmaComplete (dist : X → X → ℝ) := by
  intro u hu
  have hsum : Summable (fun i ↦ dist (u i) (u (i + 1))) := by
    simpa only [dist_comm] using hu.hasFiniteGLength.summable
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)

/-- Supremum step size `sup h(S(x), x)` valued in `ℝ≥0∞` so unbounded `S(x)` is represented
without `Real.sSup` truncation. -/
noncomputable def orbitStepSup (h : X → X → ℝ) (S : X → Set X) (x : X) : ENNReal :=
  ⨆ y ∈ S x, ENNReal.ofReal (h y x)

theorem orbitStepSup_def (h : X → X → ℝ) (S : X → Set X) (x : X) :
    orbitStepSup h S x = ⨆ y ∈ S x, ENNReal.ofReal (h y x) := rfl

/-- Each `y ∈ S x` contributes at most `orbitStepSup h S x`. -/
theorem le_orbitStepSup {h : X → X → ℝ} {S : X → Set X} {x y : X} (hy : y ∈ S x) :
    ENNReal.ofReal (h y x) ≤ orbitStepSup h S x :=
  le_biSup (fun z ↦ ENNReal.ofReal (h z x)) hy

@[simp, grind =]
theorem orbitStepSup_eq_zero_of_empty {h : X → X → ℝ} {S : X → Set X} {x : X}
    (hx : S x = ∅) : orbitStepSup h S x = 0 := by
  simp [orbitStepSup, hx]

/-- If `S` is non-stationary, `h` is nonnegative and vanishes only on the diagonal, and `S x` is
nonempty, then `0 < orbitStepSup h S x`. -/
theorem orbitStepSup_pos_of_nonempty {h : X → X → ℝ} {S : X → Set X}
    (hns : IsNonStationary S) (hnn : ∀ a b, 0 ≤ h a b) (h0 : ∀ a b, h a b = 0 ↔ a = b)
    {x : X} (hx : (S x).Nonempty) : 0 < orbitStepSup h S x := by
  obtain ⟨y, hy⟩ := hx
  have hne : y ≠ x := hns.ne_of_mem hy
  have hpos : 0 < h y x := lt_of_le_of_ne (hnn y x) fun heq ↦ hne ((h0 y x).1 heq.symm)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hpos) (le_orbitStepSup hy)

/-- Any value strictly below `orbitStepSup h S x` is strictly below `ENNReal.ofReal (h y x)` for
some `y ∈ S x`. -/
theorem exists_lt_of_lt_orbitStepSup {h : X → X → ℝ} {S : X → Set X} {x : X} {a : ENNReal}
    (ha : a < orbitStepSup h S x) : ∃ y ∈ S x, a < ENNReal.ofReal (h y x) := by
  simpa [orbitStepSup, lt_iSup_iff] using ha

/-- Whenever `S` is non-stationary, `h` is nonnegative and vanishes only on the diagonal, and
`S x` is nonempty, there exists `y ∈ S x` with
`min 1 (orbitStepSup h S x) / 2 < ENNReal.ofReal (h y x)`. -/
theorem exists_half_min_lt_ofReal_of_nonempty {h : X → X → ℝ} {S : X → Set X}
    (hns : IsNonStationary S) (hnn : ∀ a b, 0 ≤ h a b) (h0 : ∀ a b, h a b = 0 ↔ a = b)
    {x : X} (hx : (S x).Nonempty) :
    ∃ y ∈ S x, min 1 (orbitStepSup h S x) / 2 < ENNReal.ofReal (h y x) := by
  have hm_pos : 0 < min 1 (orbitStepSup h S x) :=
    lt_min one_pos (orbitStepSup_pos_of_nonempty hns hnn h0 hx)
  have hm_lt_top : min 1 (orbitStepSup h S x) < ⊤ :=
    lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top
  have hhalf : min 1 (orbitStepSup h S x) / 2 < orbitStepSup h S x :=
    lt_of_lt_of_le (ENNReal.half_lt_self hm_pos.ne' hm_lt_top.ne) (min_le_right _ _)
  exact exists_lt_of_lt_orbitStepSup hhalf

/-- If `a x ≥ 0` and `ENNReal.ofReal (a x) → 0` along `f`, then `a x → 0` along `f`. -/
theorem tendsto_of_ofReal_tendsto_zero {α : Type*} {f : Filter α} {a : α → ℝ}
    (ha : ∀ x, 0 ≤ a x)
    (ht : Filter.Tendsto (fun x ↦ ENNReal.ofReal (a x)) f (nhds 0)) :
    Filter.Tendsto a f (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 ht) _ hε2] with x hx
  have hax : a x ≤ ε / 2 := (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).1 hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha x)]
  linarith

/-- If `min 1 (c i) / 2 ≤ d i` in `ℝ≥0∞` and `d i → 0`, then `c i → 0`. -/
theorem tendsto_zero_of_min_one_div_two_le {α : Type*} {f : Filter α} {c d : α → ENNReal}
    (hle : ∀ i, min 1 (c i) / 2 ≤ d i) (hd : Filter.Tendsto d f (nhds 0)) :
    Filter.Tendsto c f (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let δ : ENNReal := min (ε / 2) (ENNReal.ofReal (1 / 4))
  have hδ : 0 < δ :=
    lt_min (ENNReal.div_pos hε.ne' (by norm_num)) (ENNReal.ofReal_pos.2 (by norm_num))
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hd) δ hδ] with i hi
  have hdiv : min 1 (c i) / 2 ≤ δ := (hle i).trans hi
  have hmul : min 1 (c i) ≤ δ * 2 := (ENNReal.div_le_iff (by norm_num) (by norm_num)).1 hdiv
  have hquarter : ENNReal.ofReal (1 / 4) * 2 < 1 := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
  have hlt1 : δ * 2 < 1 := lt_of_le_of_lt (by gcongr; exact min_le_right _ _) hquarter
  have hmin_lt : min 1 (c i) < 1 := lt_of_le_of_lt hmul hlt1
  have hci_lt : c i < 1 := by
    by_contra! hge
    simp [min_eq_left hge] at hmin_lt
  rw [min_eq_right hci_lt.le] at hmul
  calc
    c i ≤ δ * 2 := hmul
    _ ≤ (ε / 2) * 2 := by gcongr; exact min_le_left _ _
    _ = ε := ENNReal.div_mul_cancel (by norm_num) (by norm_num)

/-- From `min 1 (orbitStepSup h S (u i)) / 2 < ENNReal.ofReal (h (u (i+1)) (u i))` and
`h (u (i + 1)) (u i) → 0`, it follows that `orbitStepSup h S (u i) → 0`. -/
theorem tendsto_orbitStepSup_zero_of_lt {h : X → X → ℝ} {S : X → Set X} {u : ℕ → X}
    (hlt : ∀ i, min 1 (orbitStepSup h S (u i)) / 2 < ENNReal.ofReal (h (u (i + 1)) (u i)))
    (ht : Filter.Tendsto (fun i ↦ h (u (i + 1)) (u i)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun i ↦ orbitStepSup h S (u i)) Filter.atTop (nhds 0) :=
  tendsto_zero_of_min_one_div_two_le (fun i ↦ (hlt i).le)
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)

/-- If `y k ∈ S (u k)` for all `k` and `orbitStepSup h S (u k) → 0`, then `h (y k) (u k) → 0`
provided `h` is nonnegative. -/
theorem tendsto_of_orbitStepSup_tendsto_zero {h : X → X → ℝ} {S : X → Set X} {u y : ℕ → X}
    (hnn : ∀ a b, 0 ≤ h a b) (hy : ∀ k, y k ∈ S (u k))
    (ht : Filter.Tendsto (fun k ↦ orbitStepSup h S (u k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ h (y k) (u k)) Filter.atTop (nhds 0) := by
  refine tendsto_of_ofReal_tendsto_zero (fun k ↦ hnn (y k) (u k)) ?_
  rw [ENNReal.tendsto_nhds_zero] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with k hk
  exact (le_orbitStepSup (hy k)).trans hk

end Premetric

/-! ### Extended Real Functions on `WithTop ℝ` -/

section ExtendedReal

variable {X : Type*}

/-- Effective domain of `f : X → WithTop ℝ`, consisting of points where `f x ≠ ⊤`. -/
def effDom (f : X → WithTop ℝ) : Set X := {x | f x ≠ ⊤}

theorem effDom_def (f : X → WithTop ℝ) : effDom f = {x | f x ≠ ⊤} := rfl

@[simp, grind =]
theorem mem_effDom_iff {f : X → WithTop ℝ} {x : X} : x ∈ effDom f ↔ f x ≠ ⊤ := Iff.rfl

/-- Strict-order characterization of membership in `effDom`. -/
theorem mem_effDom_iff_lt_top {f : X → WithTop ℝ} {x : X} : x ∈ effDom f ↔ f x < ⊤ :=
  WithTop.lt_top_iff_ne_top.symm

/-- Every point of `effDom f` takes a finite real value `(r : WithTop ℝ)`. -/
theorem eq_coe_of_mem_effDom {f : X → WithTop ℝ} {x : X} (hx : x ∈ effDom f) :
    ∃ r : ℝ, f x = (r : WithTop ℝ) :=
  (WithTop.ne_top_iff_exists.1 hx).imp fun _ hr ↦ hr.symm

/-- A function `f : X → WithTop ℝ` is proper if its effective domain is nonempty. -/
def IsProper (f : X → WithTop ℝ) : Prop := (effDom f).Nonempty

theorem isProper_def (f : X → WithTop ℝ) : IsProper f = (effDom f).Nonempty := rfl

@[simp, grind =]
theorem isProper_iff {f : X → WithTop ℝ} : IsProper f ↔ (effDom f).Nonempty := Iff.rfl

/-- A proper function takes a non-top value at some point. -/
theorem IsProper.exists_ne_top {f : X → WithTop ℝ} (hf : IsProper f) : ∃ x, f x ≠ ⊤ := hf

/-- A proper function takes a finite real value `(r : WithTop ℝ)` at some point. -/
theorem IsProper.exists_eq_coe {f : X → WithTop ℝ} (hf : IsProper f) :
    ∃ x : X, ∃ r : ℝ, f x = (r : WithTop ℝ) := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨r, hr⟩ := eq_coe_of_mem_effDom hx
  exact ⟨x, r, hr⟩

/-- The set of real values `{r : ℝ | ∃ x, f x = (r : WithTop ℝ)}` is nonempty when `f` is
proper. -/
theorem IsProper.nonempty_realValues {f : X → WithTop ℝ} (hf : IsProper f) :
    {r : ℝ | ∃ x, f x = (r : WithTop ℝ)}.Nonempty := by
  obtain ⟨x, r, hr⟩ := hf.exists_eq_coe
  exact ⟨r, x, hr⟩

/-- A function `f : X → WithTop ℝ` is bounded below if there exists `m : ℝ` with
`(m : WithTop ℝ) ≤ f x` for all `x`. -/
def IsBddBelowTop (f : X → WithTop ℝ) : Prop := ∃ m : ℝ, ∀ x, (m : WithTop ℝ) ≤ f x

theorem isBddBelowTop_def (f : X → WithTop ℝ) :
    IsBddBelowTop f = ∃ m : ℝ, ∀ x, (m : WithTop ℝ) ≤ f x := rfl

@[simp, grind =]
theorem isBddBelowTop_iff {f : X → WithTop ℝ} :
    IsBddBelowTop f ↔ ∃ m : ℝ, ∀ x, (m : WithTop ℝ) ≤ f x := Iff.rfl

/-- The set of finite real values attained by a bounded-below function is bounded below in `ℝ`. -/
theorem IsBddBelowTop.bddBelow_realValues {f : X → WithTop ℝ} (hf : IsBddBelowTop f) :
    BddBelow {r : ℝ | ∃ x, f x = (r : WithTop ℝ)} := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨m, ?_⟩
  rintro r ⟨x, hx⟩
  exact WithTop.coe_le_coe.1 (hx ▸ hm x)

/-- Real-valued infimum of `f : X → WithTop ℝ`, well-behaved when `IsProper f` and
`IsBddBelowTop f`. -/
noncomputable def realInf (f : X → WithTop ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x, f x = (r : WithTop ℝ)}

theorem realInf_def (f : X → WithTop ℝ) :
    realInf f = sInf {r : ℝ | ∃ x, f x = (r : WithTop ℝ)} := rfl

/-- If `f` is bounded below and `f x = (r : WithTop ℝ)`, then `realInf f ≤ r`. -/
theorem realInf_le_of_eq {f : X → WithTop ℝ} (hb : IsBddBelowTop f) {x : X} {r : ℝ}
    (hx : f x = (r : WithTop ℝ)) : realInf f ≤ r :=
  csInf_le hb.bddBelow_realValues ⟨x, hx⟩

/-- If `f` is bounded below, then `(realInf f : WithTop ℝ) ≤ f x` for every `x`. -/
theorem coe_realInf_le {f : X → WithTop ℝ} (hb : IsBddBelowTop f) (x : X) :
    (realInf f : WithTop ℝ) ≤ f x := by
  cases hx : f x with
  | top => exact le_top
  | coe r => exact WithTop.coe_le_coe.2 (realInf_le_of_eq hb hx)

/-- If `f` is proper and `(m : WithTop ℝ) ≤ f x` for all `x`, then `m ≤ realInf f`. -/
theorem le_realInf {f : X → WithTop ℝ} (hp : IsProper f) {m : ℝ}
    (hm : ∀ x, (m : WithTop ℝ) ≤ f x) : m ≤ realInf f := by
  refine le_csInf hp.nonempty_realValues ?_
  rintro r ⟨x, hx⟩
  exact WithTop.coe_le_coe.1 (hx ▸ hm x)

/-- For a proper bounded-below function `f`, `f v = (realInf f : WithTop ℝ)` if and only if
`v` minimizes `f` globally. -/
theorem eq_realInf_iff_forall_le {f : X → WithTop ℝ} (hp : IsProper f) (hb : IsBddBelowTop f)
    (v : X) : f v = (realInf f : WithTop ℝ) ↔ ∀ x, f v ≤ f x := by
  constructor
  · intro hv x
    rw [hv]
    exact coe_realInf_le hb x
  · intro hmin
    obtain ⟨x₀, r₀, hx₀⟩ := hp.exists_eq_coe
    have hv_ne : f v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hx₀ ▸ hmin x₀)
    obtain ⟨r, hr⟩ := eq_coe_of_mem_effDom hv_ne
    have h1 : realInf f ≤ r := realInf_le_of_eq hb hr
    have h2 : r ≤ realInf f := le_realInf hp fun x ↦ hr ▸ hmin x
    rw [hr, le_antisymm h2 h1]

/-- If `f` is proper and `realInf f < c`, then some point satisfies `f x < (c : WithTop ℝ)`. -/
theorem exists_lt_of_realInf_lt {f : X → WithTop ℝ} (hp : IsProper f) {c : ℝ}
    (hc : realInf f < c) : ∃ x, f x < (c : WithTop ℝ) := by
  by_cases hbdd : BddBelow {r : ℝ | ∃ x, f x = (r : WithTop ℝ)}
  · obtain ⟨r, ⟨x, hx⟩, hrc⟩ := exists_lt_of_csInf_lt hp.nonempty_realValues hc
    exact ⟨x, hx.symm ▸ WithTop.coe_lt_coe.2 hrc⟩
  · rw [bddBelow_def] at hbdd
    push Not at hbdd
    obtain ⟨r, ⟨x, hx⟩, hrc⟩ := hbdd c
    exact ⟨x, hx.symm ▸ WithTop.coe_lt_coe.2 hrc⟩

/-- If `f` is proper and `realInf f < c`, then some point takes a real value strictly below `c`. -/
theorem exists_eq_coe_lt_of_realInf_lt {f : X → WithTop ℝ} (hp : IsProper f) {c : ℝ}
    (hc : realInf f < c) : ∃ x : X, ∃ r : ℝ, f x = (r : WithTop ℝ) ∧ r < c := by
  obtain ⟨x, hx⟩ := exists_lt_of_realInf_lt hp hc
  obtain ⟨r, hr⟩ := eq_coe_of_mem_effDom (ne_top_of_lt hx)
  exact ⟨x, r, hr, WithTop.coe_lt_coe.1 (hr ▸ hx)⟩

/-- A function `f : X → WithTop ℝ` is lower semicontinuous if and only if every real sublevel
set `{x | f x ≤ (r : WithTop ℝ)}` is closed. -/
theorem lowerSemicontinuous_withTop_iff_isClosed_sublevel [TopologicalSpace X]
    {f : X → WithTop ℝ} :
    LowerSemicontinuous f ↔ ∀ r : ℝ, IsClosed {x | f x ≤ (r : WithTop ℝ)} := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  constructor
  · intro h r
    simpa [Set.preimage, Set.Iic] using h (r : WithTop ℝ)
  · intro h y
    cases y with
    | top =>
      have : f ⁻¹' Set.Iic (⊤ : WithTop ℝ) = Set.univ := by ext x; simp
      rw [this]
      exact isClosed_univ
    | coe r =>
      simpa [Set.preimage, Set.Iic] using h r

/-- Every real sublevel set of a lower semicontinuous function `f : X → WithTop ℝ` is closed. -/
theorem LowerSemicontinuous.isClosed_sublevel [TopologicalSpace X] {f : X → WithTop ℝ}
    (hf : LowerSemicontinuous f) (r : ℝ) : IsClosed {x | f x ≤ (r : WithTop ℝ)} :=
  lowerSemicontinuous_withTop_iff_isClosed_sublevel.1 hf r

/-- Pointwise addition of a continuous real-valued function preserves lower semicontinuity at `x`
for `WithTop ℝ`-valued functions. -/
theorem LowerSemicontinuousAt.add_coe [TopologicalSpace X] {f : X → WithTop ℝ} {g : X → ℝ}
    {x : X} (hf : LowerSemicontinuousAt f x) (hg : ContinuousAt g x) :
    LowerSemicontinuousAt (fun z ↦ f z + (g z : WithTop ℝ)) x := by
  intro y hy
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hy)
  cases hx : f x with
  | top =>
    let M : ℝ := r - g x + 1
    have hfx : ((M : ℝ) : WithTop ℝ) < f x := by simp [hx]
    have hg_ev : ∀ᶠ z in nhds x, g x - 1 < g z :=
      hg.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hf (M : WithTop ℝ) hfx, hg_ev] with z hfz hgz
    have hlt : ((M + (g x - 1) : ℝ) : WithTop ℝ) < f z + (g z : WithTop ℝ) :=
      WithTop.add_lt_add hfz (WithTop.coe_lt_coe.2 hgz)
    have hr_eq : (r : WithTop ℝ) = ((M + (g x - 1) : ℝ) : WithTop ℝ) := by
      congr 1; simp [M]
    rwa [hr_eq]
  | coe a =>
    dsimp only at hy
    rw [gt_iff_lt, hx, ← WithTop.coe_add, WithTop.coe_lt_coe] at hy
    let δ : ℝ := (a + g x - r) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hfx : ((a - δ : ℝ) : WithTop ℝ) < f x := by
      rw [hx, WithTop.coe_lt_coe]; linarith
    have hg_ev : ∀ᶠ z in nhds x, g x - δ < g z :=
      hg.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hf ((a - δ : ℝ) : WithTop ℝ) hfx, hg_ev] with z hfz hgz
    have hsum_lt : ((a - δ + (g x - δ) : ℝ) : WithTop ℝ) < f z + (g z : WithTop ℝ) :=
      WithTop.add_lt_add hfz (WithTop.coe_lt_coe.2 hgz)
    have hr_eq : (r : WithTop ℝ) = ((a - δ + (g x - δ) : ℝ) : WithTop ℝ) := by
      congr 1; dsimp [δ]; ring
    rwa [hr_eq]

/-- Pointwise addition of a continuous real-valued function preserves global lower
semicontinuity for `WithTop ℝ`-valued functions. -/
theorem LowerSemicontinuous.add_coe [TopologicalSpace X] {f : X → WithTop ℝ} {g : X → ℝ}
    (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun z ↦ f z + (g z : WithTop ℝ)) :=
  fun x ↦ LowerSemicontinuousAt.add_coe (hf x) hg.continuousAt

/-- Pointwise subtraction of a continuous real-valued function preserves lower semicontinuity at
`x` for `WithTop ℝ`-valued functions. -/
theorem LowerSemicontinuousAt.sub_coe [TopologicalSpace X] {f : X → WithTop ℝ} {g : X → ℝ}
    {x : X} (hf : LowerSemicontinuousAt f x) (hg : ContinuousAt g x) :
    LowerSemicontinuousAt (fun z ↦ f z - (g z : WithTop ℝ)) x := by
  have heq : (fun z ↦ f z - (g z : WithTop ℝ)) = fun z ↦ f z + ((-g z : ℝ) : WithTop ℝ) := by
    ext z
    rw [sub_eq_add_neg, WithTop.LinearOrderedAddCommGroup.coe_neg]
  rw [heq]
  exact LowerSemicontinuousAt.add_coe hf hg.neg

/-- Pointwise subtraction of a continuous real-valued function preserves global lower
semicontinuity for `WithTop ℝ`-valued functions. -/
theorem LowerSemicontinuous.sub_coe [TopologicalSpace X] {f : X → WithTop ℝ} {g : X → ℝ}
    (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun z ↦ f z - (g z : WithTop ℝ)) :=
  fun x ↦ LowerSemicontinuousAt.sub_coe (hf x) hg.continuousAt

/-- Left addition of a continuous real-valued function preserves lower semicontinuity for
`WithTop ℝ`-valued functions. -/
theorem LowerSemicontinuous.coe_add [TopologicalSpace X] {f : X → WithTop ℝ} {g : X → ℝ}
    (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun z ↦ (g z : WithTop ℝ) + f z) := by
  simpa only [add_comm] using LowerSemicontinuous.add_coe hf hg

end ExtendedReal

end Papers.arxiv_2407_07189
