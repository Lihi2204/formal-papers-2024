module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khalid Imam Rahmani, "Rahmani
   Sort: A Novel Variant of Insertion Sort Algorithm with O(nlogn) Complexity",
   arXiv:2402.19107, https://arxiv.org/abs/2402.19107. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.List.Sort
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Cost-Instrumented Algorithms for `arXiv:2402.19107`

This module formalizes the foundational definitions and pseudocode algorithms from
Mohammad Khalid Imam Rahmani, *"Rahmani Sort: A Novel Variant of Insertion Sort Algorithm
with O(nlogn) Complexity"* (`arXiv:2402.19107`), strictly inside
`namespace Papers.arxiv_2402_19107`.

## Main definitions

* `IsPartialOrderRel`: Definition 1 (`paper.md:45-50`), partial order relation on a set.
* `IsValidSortResult`: Definition 2 (`paper.md:54`), sorting as a sorted permutation.
* `IsStableSortOn`: stability predicate for key-based sorting (Table 1, `paper.md:107-114`).
* `inversionCount`: number of inversions of a list over a `LinearOrder`.
* `RahmaniStepCounts` / `RahmaniWeights`: exact 12-line sequential RAM step counts and cost
  weights matching Table 3 (`paper.md:332-348`).
* `iSearchLoop` / `shiftLoop` / `rahmaniSortByTime` / `rahmaniSort`: faithful
  `Cslib.Algorithms.Lean.TimeM`-instrumented formalization of `ISEARCH` (`paper.md:175-190`)
  and `RAHMANI-SORT` (`paper.md:156-170`).
* `upperBoundSearchLoop` / `stableRahmaniSortBy`: repaired stable variant replacing
  `a[i] ≤ a[1]` by `a[i] < a[1]` and early equal-key exit by upper-bound binary search.
* `InsertionStepCounts` / `InsertionWeights` / `insertionSortByTime` / `insertionSortImperative`:
  faithful `TimeM`-instrumented formalization of classical `INSERTION-SORT` matching
  Table 2 (`paper.md:282-294`).
* `sortedInput`, `revInput`, `nearlyRevInput`, `permList`: benchmark input families for
  best-case, worst-case, and average-case complexity analyses.
-/

public section

open Cslib.Algorithms.Lean

namespace Papers.arxiv_2402_19107

/-! ### Section 2: Partial Orders, Sorting, Stability, and Inversions -/

/-- Definition 1 (`paper.md:45-50`): a binary relation `r` on `α` is a partial order if it is
reflexive, transitive, and antisymmetric. -/
def IsPartialOrderRel {α : Type*} (r : α → α → Prop) : Prop :=
  Std.Refl r ∧ IsTrans α r ∧ Std.Antisymm r

/-- Characterization of `IsPartialOrderRel` in terms of its three axioms. -/
theorem isPartialOrderRel_iff {α : Type*} (r : α → α → Prop) :
    IsPartialOrderRel r ↔
      (∀ a, r a a) ∧ (∀ a b c, r a b → r b c → r a c) ∧ (∀ a b, r a b → r b a → a = b) := by
  constructor
  · rintro ⟨⟨hrefl⟩, ⟨htrans⟩, ⟨hanti⟩⟩
    exact ⟨hrefl, fun _ _ _ h1 h2 ↦ htrans _ _ _ h1 h2, fun _ _ h1 h2 ↦ hanti _ _ h1 h2⟩
  · rintro ⟨hrefl, htrans, hanti⟩
    exact ⟨⟨hrefl⟩, ⟨htrans⟩, ⟨hanti⟩⟩

/-- Every Mathlib `PartialOrder` satisfies Definition 1 (`paper.md:45-50`). -/
theorem isPartialOrderRel_le {α : Type*} [PartialOrder α] :
    IsPartialOrderRel ((· ≤ ·) : α → α → Prop) :=
  (isPartialOrderRel_iff _).2 ⟨le_refl, fun _ _ _ ↦ le_trans, fun _ _ ↦ le_antisymm⟩

/-- Any relation satisfying Definition 1 induces a `PartialOrder` structure on `α`. -/
theorem nonempty_partialOrder_of_isPartialOrderRel {α : Type*} {r : α → α → Prop}
    (hr : IsPartialOrderRel r) : Nonempty (PartialOrder α) := by
  rw [isPartialOrderRel_iff] at hr
  exact ⟨{ le := r
           le_refl := hr.1
           le_trans := hr.2.1
           le_antisymm := hr.2.2 }⟩

/-- Definition 2 (`paper.md:54`): `output` is a valid sorting of `input` with respect to `r`
if `output` is a permutation of `input` and is pairwise ordered by `r`. -/
def IsValidSortResult {α : Type*} (r : α → α → Prop) (input output : List α) : Prop :=
  output.Perm input ∧ output.Pairwise r

/-- Characterization of `IsValidSortResult`. -/
theorem isValidSortResult_iff {α : Type*} (r : α → α → Prop) (input output : List α) :
    IsValidSortResult r input output ↔ output.Perm input ∧ output.Pairwise r := by
  rfl

/-- For `(· ≤ ·)` on a preorder, `IsValidSortResult` matches Mathlib's `List.SortedLE`. -/
theorem isValidSortResult_le_iff_sortedLE {α : Type*} [Preorder α] (input output : List α) :
    IsValidSortResult (· ≤ ·) input output ↔ output.Perm input ∧ output.SortedLE := by
  rw [isValidSortResult_iff, List.sortedLE_iff_pairwise]

/-- Stability of a sorting function `sort` with respect to a key projection `key : α → κ`:
for every input list `xs` and every key value `k`, elements with key `k` retain their
exact original relative order. -/
def IsStableSortOn {α κ : Type*} [DecidableEq κ] (key : α → κ) (sort : List α → List α) :
    Prop :=
  ∀ (xs : List α) (k : κ),
    (sort xs).filter (fun x ↦ decide (key x = k)) =
      xs.filter (fun x ↦ decide (key x = k))

/-- Unfolding characterization of `IsStableSortOn`. -/
theorem isStableSortOn_iff {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (sort : List α → List α) :
    IsStableSortOn key sort ↔
      ∀ (xs : List α) (k : κ),
        (sort xs).filter (fun x ↦ decide (key x = k)) =
          xs.filter (fun x ↦ decide (key x = k)) := by
  rfl

/-- Number of inversions in a list `a`: pairs of indices `p < q` with `a[q] < a[p]`. -/
def inversionCount {α : Type*} [LinearOrder α] : List α → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y ↦ decide (y < x)) + inversionCount xs

/-- `inversionCount` of the empty list is `0`. -/
@[simp]
theorem inversionCount_nil {α : Type*} [LinearOrder α] :
    inversionCount ([] : List α) = 0 := by
  rfl

/-- Recursive equation for `inversionCount` on `cons`. -/
@[simp]
theorem inversionCount_cons {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    inversionCount (x :: xs) = xs.countP (fun y ↦ decide (y < x)) + inversionCount xs := by
  rfl

/-- Appending an element at the end adds one inversion for each strictly larger prefix item. -/
theorem inversionCount_append_singleton {α : Type*} [LinearOrder α] (xs : List α) (x : α) :
    inversionCount (xs ++ [x]) = inversionCount xs + xs.countP (fun y ↦ decide (x < y)) := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.cons_append, inversionCount_cons, List.countP_append, List.countP_cons,
      List.countP_nil, ih]
    by_cases h : x < a <;> simp [h] <;> omega

/-! ### Section 4.3 (Table 3): Step Counts and Weights for `RAHMANI-SORT` -/

/-- Exact sequential RAM step counts corresponding 1-to-1 to the 12 lines of Table 3
(`paper.md:332-348`), together with `isearchCalls` and exact `keyComparisons`. -/
@[ext]
structure RahmaniStepCounts where
  /-- Line 1 (`C₁`): `for i ← 2 to n do` loop-header tests. -/
  forTest : ℕ := 0
  /-- Line 2 (`C₂`): `if a[i] ≥ a[i-1] then` branch tests. -/
  checkEnd : ℕ := 0
  /-- Line 3 (`C₃`): `continue` executions. -/
  contBranch : ℕ := 0
  /-- Line 4 (`C₄`): `key ← a[i]` assignments. -/
  loadKey : ℕ := 0
  /-- Line 5 (`C₅`): `if a[i] ≤ a[1] then` branch tests. -/
  checkStart : ℕ := 0
  /-- Line 6 (`C₆`): `j ← 1` assignments. -/
  setFirst : ℕ := 0
  /-- Number of invocations of `ISEARCH(a, 1, i-1, key)`. -/
  isearchCalls : ℕ := 0
  /-- Line 7 (`C₇`): total `do ... while` iterations inside `ISEARCH` (`∑ Tᵢ`). -/
  isearchIters : ℕ := 0
  /-- Line 8 (`C₈`): `k ← i` assignments. -/
  initShift : ℕ := 0
  /-- Line 9 (`C₉`): `while k > j do` condition tests (`∑ Tᵢ'`). -/
  whileTest : ℕ := 0
  /-- Line 10 (`C₁₀`): `a[k] ← a[k-1]` array-shift writes (`∑ (Tᵢ' - 1)`). -/
  shiftWrite : ℕ := 0
  /-- Line 11 (`C₁₁`): `k ← k - 1` decrements (`∑ (Tᵢ' - 1)`). -/
  shiftDec : ℕ := 0
  /-- Line 12 (`C₁₂`): `a[j] ← key` placements. -/
  placeKey : ℕ := 0
  /-- Total elementary key comparisons across `RAHMANI-SORT` and `ISEARCH`. -/
  keyComparisons : ℕ := 0
  deriving DecidableEq, Repr

namespace RahmaniStepCounts

/-- Zero step count. -/
def zero : RahmaniStepCounts := {}

/-- Componentwise addition of `RahmaniStepCounts`. -/
def add (s t : RahmaniStepCounts) : RahmaniStepCounts where
  forTest := s.forTest + t.forTest
  checkEnd := s.checkEnd + t.checkEnd
  contBranch := s.contBranch + t.contBranch
  loadKey := s.loadKey + t.loadKey
  checkStart := s.checkStart + t.checkStart
  setFirst := s.setFirst + t.setFirst
  isearchCalls := s.isearchCalls + t.isearchCalls
  isearchIters := s.isearchIters + t.isearchIters
  initShift := s.initShift + t.initShift
  whileTest := s.whileTest + t.whileTest
  shiftWrite := s.shiftWrite + t.shiftWrite
  shiftDec := s.shiftDec + t.shiftDec
  placeKey := s.placeKey + t.placeKey
  keyComparisons := s.keyComparisons + t.keyComparisons

instance : Zero RahmaniStepCounts := ⟨RahmaniStepCounts.zero⟩
instance : Add RahmaniStepCounts := ⟨RahmaniStepCounts.add⟩

@[simp] theorem zero_forTest : (0 : RahmaniStepCounts).forTest = 0 := by rfl
@[simp] theorem zero_checkEnd : (0 : RahmaniStepCounts).checkEnd = 0 := by rfl
@[simp] theorem zero_contBranch : (0 : RahmaniStepCounts).contBranch = 0 := by rfl
@[simp] theorem zero_loadKey : (0 : RahmaniStepCounts).loadKey = 0 := by rfl
@[simp] theorem zero_checkStart : (0 : RahmaniStepCounts).checkStart = 0 := by rfl
@[simp] theorem zero_setFirst : (0 : RahmaniStepCounts).setFirst = 0 := by rfl
@[simp] theorem zero_isearchCalls : (0 : RahmaniStepCounts).isearchCalls = 0 := by rfl
@[simp] theorem zero_isearchIters : (0 : RahmaniStepCounts).isearchIters = 0 := by rfl
@[simp] theorem zero_initShift : (0 : RahmaniStepCounts).initShift = 0 := by rfl
@[simp] theorem zero_whileTest : (0 : RahmaniStepCounts).whileTest = 0 := by rfl
@[simp] theorem zero_shiftWrite : (0 : RahmaniStepCounts).shiftWrite = 0 := by rfl
@[simp] theorem zero_shiftDec : (0 : RahmaniStepCounts).shiftDec = 0 := by rfl
@[simp] theorem zero_placeKey : (0 : RahmaniStepCounts).placeKey = 0 := by rfl
@[simp] theorem zero_keyComparisons : (0 : RahmaniStepCounts).keyComparisons = 0 := by rfl

@[simp] theorem add_forTest (s t : RahmaniStepCounts) :
    (s + t).forTest = s.forTest + t.forTest := by rfl
@[simp] theorem add_checkEnd (s t : RahmaniStepCounts) :
    (s + t).checkEnd = s.checkEnd + t.checkEnd := by rfl
@[simp] theorem add_contBranch (s t : RahmaniStepCounts) :
    (s + t).contBranch = s.contBranch + t.contBranch := by rfl
@[simp] theorem add_loadKey (s t : RahmaniStepCounts) :
    (s + t).loadKey = s.loadKey + t.loadKey := by rfl
@[simp] theorem add_checkStart (s t : RahmaniStepCounts) :
    (s + t).checkStart = s.checkStart + t.checkStart := by rfl
@[simp] theorem add_setFirst (s t : RahmaniStepCounts) :
    (s + t).setFirst = s.setFirst + t.setFirst := by rfl
@[simp] theorem add_isearchCalls (s t : RahmaniStepCounts) :
    (s + t).isearchCalls = s.isearchCalls + t.isearchCalls := by rfl
@[simp] theorem add_isearchIters (s t : RahmaniStepCounts) :
    (s + t).isearchIters = s.isearchIters + t.isearchIters := by rfl
@[simp] theorem add_initShift (s t : RahmaniStepCounts) :
    (s + t).initShift = s.initShift + t.initShift := by rfl
@[simp] theorem add_whileTest (s t : RahmaniStepCounts) :
    (s + t).whileTest = s.whileTest + t.whileTest := by rfl
@[simp] theorem add_shiftWrite (s t : RahmaniStepCounts) :
    (s + t).shiftWrite = s.shiftWrite + t.shiftWrite := by rfl
@[simp] theorem add_shiftDec (s t : RahmaniStepCounts) :
    (s + t).shiftDec = s.shiftDec + t.shiftDec := by rfl
@[simp] theorem add_placeKey (s t : RahmaniStepCounts) :
    (s + t).placeKey = s.placeKey + t.placeKey := by rfl
@[simp] theorem add_keyComparisons (s t : RahmaniStepCounts) :
    (s + t).keyComparisons = s.keyComparisons + t.keyComparisons := by rfl

instance : AddCommMonoid RahmaniStepCounts where
  add_assoc a b c := by ext <;> simp [Nat.add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [Nat.add_comm]
  nsmul := nsmulRec

/-- Atomic cost for one `for` loop-header test (Table 3, line 1). -/
@[expose, simps] def oneForTest : RahmaniStepCounts := { forTest := 1 }
/-- Atomic cost for `if a[i] ≥ a[i-1]` (Table 3, line 2). -/
@[expose, simps] def oneCheckEnd : RahmaniStepCounts := { checkEnd := 1, keyComparisons := 1 }
/-- Atomic cost for `continue` (Table 3, line 3). -/
@[expose, simps] def oneContBranch : RahmaniStepCounts := { contBranch := 1 }
/-- Atomic cost for `key ← a[i]` (Table 3, line 4). -/
@[expose, simps] def oneLoadKey : RahmaniStepCounts := { loadKey := 1 }
/-- Atomic cost for `if a[i] ≤ a[1]` (Table 3, line 5). -/
@[expose, simps] def oneCheckStart : RahmaniStepCounts := { checkStart := 1, keyComparisons := 1 }
/-- Atomic cost for `j ← 1` (Table 3, line 6). -/
@[expose, simps] def oneSetFirst : RahmaniStepCounts := { setFirst := 1 }
/-- Atomic cost recording one invocation of `ISEARCH` (Table 3, line 7). -/
@[expose, simps] def oneISearchCall : RahmaniStepCounts := { isearchCalls := 1 }
/-- Atomic cost for an `ISEARCH` iteration hitting `key = a[mid]` (1 comparison). -/
@[expose, simps] def oneISearchIterEq : RahmaniStepCounts :=
  { isearchIters := 1, keyComparisons := 1 }
/-- Atomic cost for an `ISEARCH` iteration with `key ≠ a[mid]` (`=` then `<`: 2 comparisons). -/
@[expose, simps] def oneISearchIterNe : RahmaniStepCounts :=
  { isearchIters := 1, keyComparisons := 2 }
/-- Atomic cost for `k ← i` (Table 3, line 8). -/
@[expose, simps] def oneInitShift : RahmaniStepCounts := { initShift := 1 }
/-- Atomic cost for `while k > j` test (Table 3, line 9). -/
@[expose, simps] def oneWhileTest : RahmaniStepCounts := { whileTest := 1 }
/-- Atomic cost for `a[k] ← a[k-1]` (Table 3, line 10). -/
@[expose, simps] def oneShiftWrite : RahmaniStepCounts := { shiftWrite := 1 }
/-- Atomic cost for `k ← k - 1` (Table 3, line 11). -/
@[expose, simps] def oneShiftDec : RahmaniStepCounts := { shiftDec := 1 }
/-- Atomic cost for `a[j] ← key` (Table 3, line 12). -/
@[expose, simps] def onePlaceKey : RahmaniStepCounts := { placeKey := 1 }

end RahmaniStepCounts

/-- Step cost weights `C₁, …, C₁₂` in the sequential RAM model of Table 3 (`paper.md:328-348`). -/
@[ext]
structure RahmaniWeights where
  /-- Cost `C₁` of line 1 (`for i ← 2 to n do`). -/
  c1 : ℕ
  /-- Cost `C₂` of line 2 (`if a[i] ≥ a[i-1] then`). -/
  c2 : ℕ
  /-- Cost `C₃` of line 3 (`continue`). -/
  c3 : ℕ
  /-- Cost `C₄` of line 4 (`key ← a[i]`). -/
  c4 : ℕ
  /-- Cost `C₅` of line 5 (`if a[i] ≤ a[1] then`). -/
  c5 : ℕ
  /-- Cost `C₆` of line 6 (`j ← 1`). -/
  c6 : ℕ
  /-- Cost `C₇` per `ISEARCH` iteration (`else j ← ISEARCH(...)`). -/
  c7 : ℕ
  /-- Cost `C₈` of line 8 (`k ← i`). -/
  c8 : ℕ
  /-- Cost `C₉` of line 9 (`while k > j do`). -/
  c9 : ℕ
  /-- Cost `C₁₀` of line 10 (`a[k] ← a[k-1]`). -/
  c10 : ℕ
  /-- Cost `C₁₁` of line 11 (`k ← k - 1`). -/
  c11 : ℕ
  /-- Cost `C₁₂` of line 12 (`a[j] ← key`). -/
  c12 : ℕ
  deriving DecidableEq, Repr

namespace RahmaniWeights

/-- Unit sequential RAM weights (`C₁ = … = C₁₂ = 1`). -/
@[expose] def unit : RahmaniWeights where
  c1 := 1; c2 := 1; c3 := 1; c4 := 1; c5 := 1; c6 := 1
  c7 := 1; c8 := 1; c9 := 1; c10 := 1; c11 := 1; c12 := 1

/-- Every step cost `C₁, …, C₁₂` is strictly positive. -/
def Positive (w : RahmaniWeights) : Prop :=
  0 < w.c1 ∧ 0 < w.c2 ∧ 0 < w.c3 ∧ 0 < w.c4 ∧ 0 < w.c5 ∧ 0 < w.c6 ∧
    0 < w.c7 ∧ 0 < w.c8 ∧ 0 < w.c9 ∧ 0 < w.c10 ∧ 0 < w.c11 ∧ 0 < w.c12

/-- Characterization of `RahmaniWeights.Positive`. -/
theorem positive_iff (w : RahmaniWeights) :
    w.Positive ↔
      0 < w.c1 ∧ 0 < w.c2 ∧ 0 < w.c3 ∧ 0 < w.c4 ∧ 0 < w.c5 ∧ 0 < w.c6 ∧
        0 < w.c7 ∧ 0 < w.c8 ∧ 0 < w.c9 ∧ 0 < w.c10 ∧ 0 < w.c11 ∧ 0 < w.c12 := by
  rfl

/-- Unit weights are positive. -/
theorem unit_positive : RahmaniWeights.unit.Positive := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

end RahmaniWeights

/-- Weighted total running time `T = ∑_{m=1}^{12} C_m · count_m` for Table 3
(`paper.md:332-348`). -/
def RahmaniStepCounts.totalCost (w : RahmaniWeights) (s : RahmaniStepCounts) : ℕ :=
  w.c1 * s.forTest + w.c2 * s.checkEnd + w.c3 * s.contBranch + w.c4 * s.loadKey +
    w.c5 * s.checkStart + w.c6 * s.setFirst + w.c7 * s.isearchIters + w.c8 * s.initShift +
    w.c9 * s.whileTest + w.c10 * s.shiftWrite + w.c11 * s.shiftDec + w.c12 * s.placeKey

/-- Counterfactual unit-insertion cost substituting `Tᵢ' = 1` in line 9 and `Tᵢ' - 1 = 0` in
lines 10–11 (`paper.md:369-371, 379-381`). -/
def RahmaniStepCounts.unitInsertCost (w : RahmaniWeights) (s : RahmaniStepCounts) : ℕ :=
  w.c1 * s.forTest + w.c2 * s.checkEnd + w.c3 * s.contBranch + w.c4 * s.loadKey +
    w.c5 * s.checkStart + w.c6 * s.setFirst + w.c7 * s.isearchIters + w.c8 * s.initShift +
    w.c9 * s.loadKey + w.c12 * s.placeKey

/-- Expansion of `totalCost`. -/
theorem RahmaniStepCounts.totalCost_eq (w : RahmaniWeights) (s : RahmaniStepCounts) :
    s.totalCost w =
      w.c1 * s.forTest + w.c2 * s.checkEnd + w.c3 * s.contBranch + w.c4 * s.loadKey +
        w.c5 * s.checkStart + w.c6 * s.setFirst + w.c7 * s.isearchIters + w.c8 * s.initShift +
        w.c9 * s.whileTest + w.c10 * s.shiftWrite + w.c11 * s.shiftDec + w.c12 * s.placeKey := by
  rfl

/-- Expansion of `unitInsertCost`. -/
theorem RahmaniStepCounts.unitInsertCost_eq (w : RahmaniWeights) (s : RahmaniStepCounts) :
    s.unitInsertCost w =
      w.c1 * s.forTest + w.c2 * s.checkEnd + w.c3 * s.contBranch + w.c4 * s.loadKey +
        w.c5 * s.checkStart + w.c6 * s.setFirst + w.c7 * s.isearchIters + w.c8 * s.initShift +
        w.c9 * s.loadKey + w.c12 * s.placeKey := by
  rfl

/-- `totalCost` vanishes at `0`. -/
@[simp]
theorem RahmaniStepCounts.totalCost_zero (w : RahmaniWeights) :
    (0 : RahmaniStepCounts).totalCost w = 0 := by
  simp [totalCost]

/-- `totalCost` is additive in the step counts. -/
@[simp]
theorem RahmaniStepCounts.totalCost_add (w : RahmaniWeights) (s t : RahmaniStepCounts) :
    (s + t).totalCost w = s.totalCost w + t.totalCost w := by
  simp only [totalCost, add_forTest, add_checkEnd, add_contBranch, add_loadKey, add_checkStart,
    add_setFirst, add_isearchIters, add_initShift, add_whileTest, add_shiftWrite, add_shiftDec,
    add_placeKey]
  linarith

/-! ### Section 3.3: `ISEARCH` and `RAHMANI-SORT` -/

/-- Section 3.3.2 (`paper.md:175-190`): iterative binary search `ISEARCH(a, lower, upper, key)`
using 1-based indices `1 ≤ lower`, `upper ≤ a.length`. Returns the 1-based insertion index
`j` (`mid + 1` on equality, `lower` on loop exit). -/
def iSearchLoop {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) (x : κ)
    (lower upper : ℕ) (hlo : 1 ≤ lower) (hup : upper ≤ a.length) :
    TimeM RahmaniStepCounts ℕ :=
  if hle : lower ≤ upper then
    let mid := (lower + upper) / 2
    have hmid_idx : mid - 1 < a.length := by omega
    if x = key a[mid - 1] then do
      TimeM.tick .oneISearchIterEq
      pure (mid + 1)
    else if x < key a[mid - 1] then do
      TimeM.tick .oneISearchIterNe
      iSearchLoop key a x lower (mid - 1) hlo (by omega)
    else do
      TimeM.tick .oneISearchIterNe
      iSearchLoop key a x (mid + 1) upper (by omega) hup
  else
    pure lower
termination_by upper + 1 - lower
decreasing_by all_goals omega

/-- Unfolding equation for `iSearchLoop` when `lower > upper`. -/
theorem iSearchLoop_of_gt {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) (x : κ)
    {lower upper : ℕ} (hlo : 1 ≤ lower) (hup : upper ≤ a.length) (hgt : ¬ lower ≤ upper) :
    iSearchLoop key a x lower upper hlo hup = pure lower := by
  rw [iSearchLoop, dite_eq_right_of_eq_false (eq_false hgt)]

/-- Unfolding equation for `iSearchLoop` when `lower ≤ upper`. -/
theorem iSearchLoop_of_le {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) (x : κ)
    {lower upper : ℕ} (hlo : 1 ≤ lower) (hup : upper ≤ a.length) (hle : lower ≤ upper) :
    iSearchLoop key a x lower upper hlo hup =
      (let mid := (lower + upper) / 2
      have hmid_idx : mid - 1 < a.length := by omega
      if x = key a[mid - 1] then do
        TimeM.tick .oneISearchIterEq
        pure (mid + 1)
      else if x < key a[mid - 1] then do
        TimeM.tick .oneISearchIterNe
        iSearchLoop key a x lower (mid - 1) hlo (by omega)
      else do
        TimeM.tick .oneISearchIterNe
        iSearchLoop key a x (mid + 1) upper (by omega) hup) := by
  rw [iSearchLoop, dite_eq_left_of_eq_true (eq_true hle)]

/-- Section 3.3.1 (`paper.md:166-168`): the right-shifting `while k > j` loop, executing
`a[k] ← a[k - 1]` and `k ← k - 1` step by step in 0-based indices (`j₀`, `k < a.length`). -/
def shiftLoop {α : Type*} (a : List α) (j₀ : ℕ) :
    (k : ℕ) → k < a.length → TimeM RahmaniStepCounts (List α)
  | 0, _ => do
      TimeM.tick .oneWhileTest
      pure a
  | k + 1, hk =>
      if j₀ < k + 1 then do
        TimeM.tick .oneWhileTest
        TimeM.tick .oneShiftWrite
        TimeM.tick .oneShiftDec
        shiftLoop (a.set (k + 1) a[k]) j₀ k
          (by simpa [List.length_set] using Nat.lt_of_succ_lt hk)
      else do
        TimeM.tick .oneWhileTest
        pure a

/-- `shiftLoop` at `k = 0` performs one failing `while` test and leaves `a` unchanged. -/
@[simp]
theorem shiftLoop_zero {α : Type*} (a : List α) (j₀ : ℕ) (h0 : 0 < a.length) :
    shiftLoop a j₀ 0 h0 = (do TimeM.tick .oneWhileTest; pure a) := by
  rfl

/-- `shiftLoop` at `k + 1` when `j₀ < k + 1`. -/
theorem shiftLoop_succ_of_lt {α : Type*} (a : List α) {j₀ k : ℕ}
    (hk : k + 1 < a.length) (hlt : j₀ < k + 1) :
    shiftLoop a j₀ (k + 1) hk =
      (do
        TimeM.tick .oneWhileTest
        TimeM.tick .oneShiftWrite
        TimeM.tick .oneShiftDec
        shiftLoop (a.set (k + 1) a[k]) j₀ k
          (by simpa [List.length_set] using Nat.lt_of_succ_lt hk)) := by
  simp [shiftLoop, hlt]

/-- `shiftLoop` at `k + 1` when `k + 1 ≤ j₀`. -/
theorem shiftLoop_succ_of_ge {α : Type*} (a : List α) {j₀ k : ℕ}
    (hk : k + 1 < a.length) (hge : ¬ j₀ < k + 1) :
    shiftLoop a j₀ (k + 1) hk = (do TimeM.tick .oneWhileTest; pure a) := by
  simp [shiftLoop, hge]

/-- `shiftLoop` preserves the length of the list. -/
@[simp]
theorem shiftLoop_ret_length {α : Type*} (a : List α) (j₀ : ℕ) :
    ∀ (k : ℕ) (hk : k < a.length), (shiftLoop a j₀ k hk).ret.length = a.length
  | 0, _ => by rfl
  | k + 1, hk => by
    by_cases hlt : j₀ < k + 1
    · rw [shiftLoop_succ_of_lt a hk hlt]
      simp only [TimeM.ret_bind]
      simpa [List.length_set] using
        shiftLoop_ret_length (a.set (k + 1) a[k]) j₀ k
          (by simpa [List.length_set] using Nat.lt_of_succ_lt hk)
    · rw [shiftLoop_succ_of_ge a hk hlt]
      rfl

/-- One outer iteration `i = i₀ + 1` (`1 ≤ i₀ < a.length`) of `RAHMANI-SORT(a, n)`
(`paper.md:158-169`). -/
def rahmaniStepBy {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (i₀ : ℕ) (h1 : 1 ≤ i₀) (hi : i₀ < a.length) : TimeM RahmaniStepCounts (List α) := do
  TimeM.tick .oneForTest
  TimeM.tick .oneCheckEnd
  if key a[i₀ - 1] ≤ key a[i₀] then do
    TimeM.tick .oneContBranch
    pure a
  else do
    TimeM.tick .oneLoadKey
    let v := a[i₀]
    TimeM.tick .oneCheckStart
    if key v ≤ key a[0] then do
      TimeM.tick .oneSetFirst
      TimeM.tick .oneInitShift
      let a' ← shiftLoop a 0 i₀ hi
      TimeM.tick .onePlaceKey
      pure (a'.set 0 v)
    else do
      TimeM.tick .oneISearchCall
      let sr := iSearchLoop key a (key v) 1 i₀ (by omega) (by omega)
      TimeM.tick sr.time
      TimeM.tick .oneInitShift
      let a' ← shiftLoop a (sr.ret - 1) i₀ hi
      TimeM.tick .onePlaceKey
      pure (a'.set (sr.ret - 1) v)

/-- Unfolding equation for `rahmaniStepBy` when `key a[i₀ - 1] ≤ key a[i₀]` (`continue`). -/
theorem rahmaniStepBy_of_le {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length) (hle : key a[i₀ - 1] ≤ key a[i₀]) :
    rahmaniStepBy key a i₀ h1 hi =
      (do
        TimeM.tick .oneForTest
        TimeM.tick .oneCheckEnd
        TimeM.tick .oneContBranch
        pure a) := by
  simp [rahmaniStepBy, hle]

/-- Unfolding equation for `rahmaniStepBy` when `key a[i₀] < key a[i₀ - 1]` and
`key a[i₀] ≤ key a[0]` (`j ← 1`). -/
theorem rahmaniStepBy_of_lt_le_first {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length)
    (hlt : ¬ key a[i₀ - 1] ≤ key a[i₀]) (hfirst : key a[i₀] ≤ key a[0]) :
    rahmaniStepBy key a i₀ h1 hi =
      (do
        TimeM.tick .oneForTest
        TimeM.tick .oneCheckEnd
        TimeM.tick .oneLoadKey
        TimeM.tick .oneCheckStart
        TimeM.tick .oneSetFirst
        TimeM.tick .oneInitShift
        let a' ← shiftLoop a 0 i₀ hi
        TimeM.tick .onePlaceKey
        pure (a'.set 0 a[i₀])) := by
  simp [rahmaniStepBy, hlt, hfirst]

/-- Unfolding equation for `rahmaniStepBy` when `key a[0] < key a[i₀] < key a[i₀ - 1]`
(`ISEARCH` branch). -/
theorem rahmaniStepBy_of_mid {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length)
    (hlt : ¬ key a[i₀ - 1] ≤ key a[i₀]) (hfirst : ¬ key a[i₀] ≤ key a[0]) :
    rahmaniStepBy key a i₀ h1 hi =
      (do
        TimeM.tick .oneForTest
        TimeM.tick .oneCheckEnd
        TimeM.tick .oneLoadKey
        TimeM.tick .oneCheckStart
        TimeM.tick .oneISearchCall
        let sr := iSearchLoop key a (key a[i₀]) 1 i₀ (by omega) (by omega)
        TimeM.tick sr.time
        TimeM.tick .oneInitShift
        let a' ← shiftLoop a (sr.ret - 1) i₀ hi
        TimeM.tick .onePlaceKey
        pure (a'.set (sr.ret - 1) a[i₀])) := by
  simp [rahmaniStepBy, hlt, hfirst]

/-- `rahmaniStepBy` preserves list length. -/
@[simp]
theorem rahmaniStepBy_ret_length {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (i₀ : ℕ) (h1 : 1 ≤ i₀) (hi : i₀ < a.length) :
    (rahmaniStepBy key a i₀ h1 hi).ret.length = a.length := by
  by_cases hle : key a[i₀ - 1] ≤ key a[i₀]
  · rw [rahmaniStepBy_of_le key a h1 hi hle]; rfl
  · by_cases hfirst : key a[i₀] ≤ key a[0]
    · rw [rahmaniStepBy_of_lt_le_first key a h1 hi hle hfirst]
      simp
    · rw [rahmaniStepBy_of_mid key a h1 hi hle hfirst]
      simp

/-- Outer `for i ← 2 to n` loop of `RAHMANI-SORT(a, n)` (`paper.md:158-169`), starting at
0-based index `i₀` (`1 ≤ i₀`). -/
def rahmaniLoopBy {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (i₀ : ℕ) (h1 : 1 ≤ i₀) : TimeM RahmaniStepCounts (List α) :=
  if hi : i₀ < a.length then do
    let step := rahmaniStepBy key a i₀ h1 hi
    TimeM.tick step.time
    rahmaniLoopBy key step.ret (i₀ + 1) (by omega)
  else do
    TimeM.tick .oneForTest
    pure a
termination_by a.length - i₀
decreasing_by
  simp only [rahmaniStepBy_ret_length]
  omega

/-- Unfolding equation for `rahmaniLoopBy` when `i₀ < a.length`. -/
theorem rahmaniLoopBy_of_lt {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length) :
    rahmaniLoopBy key a i₀ h1 =
      (do
        let step := rahmaniStepBy key a i₀ h1 hi
        TimeM.tick step.time
        rahmaniLoopBy key step.ret (i₀ + 1) (by omega)) := by
  rw [rahmaniLoopBy, dite_eq_left_of_eq_true (eq_true hi)]

/-- Unfolding equation for `rahmaniLoopBy` when `a.length ≤ i₀`. -/
theorem rahmaniLoopBy_of_ge {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hge : ¬ i₀ < a.length) :
    rahmaniLoopBy key a i₀ h1 = (do TimeM.tick .oneForTest; pure a) := by
  rw [rahmaniLoopBy, dite_eq_right_of_eq_false (eq_false hge)]

/-- Full cost-instrumented `RAHMANI-SORT(a, n)` (`paper.md:156-170`) sorting by key
`key : α → κ`. -/
def rahmaniSortByTime {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) :
    TimeM RahmaniStepCounts (List α) :=
  rahmaniLoopBy key a 1 (le_refl 1)

/-- Output list of `RAHMANI-SORT(a, n)` sorting by key `key : α → κ`. -/
def rahmaniSortBy {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) : List α :=
  (rahmaniSortByTime key a).ret

/-- Full cost-instrumented `RAHMANI-SORT(a, n)` on a `LinearOrder α`. -/
def rahmaniSortTime {α : Type*} [LinearOrder α] (a : List α) :
    TimeM RahmaniStepCounts (List α) :=
  rahmaniSortByTime id a

/-- Output list of `RAHMANI-SORT(a, n)` on a `LinearOrder α`. -/
def rahmaniSort {α : Type*} [LinearOrder α] (a : List α) : List α :=
  (rahmaniSortTime a).ret

/-- Relating `rahmaniSortByTime` to `rahmaniLoopBy`. -/
theorem rahmaniSortByTime_eq_loop {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) :
    rahmaniSortByTime key a = rahmaniLoopBy key a 1 (le_refl 1) := by
  rfl

/-- Relating `rahmaniSortBy` to `rahmaniSortByTime`. -/
theorem rahmaniSortBy_eq_ret {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) :
    rahmaniSortBy key a = (rahmaniSortByTime key a).ret := by
  rfl

/-- Relating `rahmaniSortTime` to `rahmaniSortByTime id`. -/
theorem rahmaniSortTime_eq_by {α : Type*} [LinearOrder α] (a : List α) :
    rahmaniSortTime a = rahmaniSortByTime id a := by
  rfl

/-- Relating `rahmaniSort` to `rahmaniSortBy id`. -/
theorem rahmaniSort_eq_by {α : Type*} [LinearOrder α] (a : List α) :
    rahmaniSort a = rahmaniSortBy id a := by
  rfl

/-! ### Repaired Stable Variant of `RAHMANI-SORT` -/

/-- Upper-bound binary search (1-based indices `1 ≤ lower`, `upper ≤ a.length`) returning the
smallest 1-based index `j` with `key a[j - 1] > x` (moving right on `x ≥ key a[mid - 1]`),
repairing the stability issue of `ISEARCH` (`paper.md:113, 182-183`). -/
def upperBoundSearchLoop {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) (x : κ)
    (lower upper : ℕ) (hlo : 1 ≤ lower) (hup : upper ≤ a.length) : ℕ :=
  if hle : lower ≤ upper then
    let mid := (lower + upper) / 2
    have hmid_idx : mid - 1 < a.length := by omega
    if x < key a[mid - 1] then
      upperBoundSearchLoop key a x lower (mid - 1) hlo (by omega)
    else
      upperBoundSearchLoop key a x (mid + 1) upper (by omega) hup
  else
    lower
termination_by upper + 1 - lower
decreasing_by all_goals omega

/-- Unfolding of `upperBoundSearchLoop` when `lower > upper`. -/
theorem upperBoundSearchLoop_of_gt {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (x : κ) {lower upper : ℕ} (hlo : 1 ≤ lower) (hup : upper ≤ a.length)
    (hgt : ¬ lower ≤ upper) :
    upperBoundSearchLoop key a x lower upper hlo hup = lower := by
  rw [upperBoundSearchLoop, dite_eq_right_of_eq_false (eq_false hgt)]

/-- Unfolding of `upperBoundSearchLoop` when `lower ≤ upper`. -/
theorem upperBoundSearchLoop_of_le {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (x : κ) {lower upper : ℕ} (hlo : 1 ≤ lower) (hup : upper ≤ a.length)
    (hle : lower ≤ upper) :
    upperBoundSearchLoop key a x lower upper hlo hup =
      (let mid := (lower + upper) / 2
      have hmid_idx : mid - 1 < a.length := by omega
      if x < key a[mid - 1] then
        upperBoundSearchLoop key a x lower (mid - 1) hlo (by omega)
      else
        upperBoundSearchLoop key a x (mid + 1) upper (by omega) hup) := by
  rw [upperBoundSearchLoop, dite_eq_left_of_eq_true (eq_true hle)]

/-- One step of the stability-repaired Rahmani sort (`a[i] < a[1]` instead of `a[i] ≤ a[1]`,
and `upperBoundSearchLoop` instead of early exit on equality). -/
def stableRahmaniStepBy {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (i₀ : ℕ) (h1 : 1 ≤ i₀) (hi : i₀ < a.length) : List α :=
  if key a[i₀ - 1] ≤ key a[i₀] then
    a
  else
    let v := a[i₀]
    let j₁ :=
      if key v < key a[0] then 1
      else upperBoundSearchLoop key a (key v) 1 i₀ (by omega) (by omega)
    let j₀ := j₁ - 1
    ((shiftLoop a j₀ i₀ hi).ret).set j₀ v

/-- `stableRahmaniStepBy` when `key a[i₀ - 1] ≤ key a[i₀]`. -/
theorem stableRahmaniStepBy_of_le {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length) (hle : key a[i₀ - 1] ≤ key a[i₀]) :
    stableRahmaniStepBy key a i₀ h1 hi = a := by
  simp [stableRahmaniStepBy, hle]

/-- `stableRahmaniStepBy` when `key a[i₀] < key a[i₀ - 1]` and `key a[i₀] < key a[0]`. -/
theorem stableRahmaniStepBy_of_lt_first {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length)
    (hlt : ¬ key a[i₀ - 1] ≤ key a[i₀]) (hfirst : key a[i₀] < key a[0]) :
    stableRahmaniStepBy key a i₀ h1 hi = ((shiftLoop a 0 i₀ hi).ret).set 0 a[i₀] := by
  simp [stableRahmaniStepBy, hlt, hfirst]

/-- `stableRahmaniStepBy` when `key a[0] ≤ key a[i₀] < key a[i₀ - 1]`. -/
theorem stableRahmaniStepBy_of_mid {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length)
    (hlt : ¬ key a[i₀ - 1] ≤ key a[i₀]) (hfirst : ¬ key a[i₀] < key a[0]) :
    stableRahmaniStepBy key a i₀ h1 hi =
      (let j₀ := upperBoundSearchLoop key a (key a[i₀]) 1 i₀ (by omega) (by omega) - 1
       ((shiftLoop a j₀ i₀ hi).ret).set j₀ a[i₀]) := by
  simp [stableRahmaniStepBy, hlt, hfirst]

/-- `stableRahmaniStepBy` preserves list length. -/
@[simp]
theorem stableRahmaniStepBy_length {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (i₀ : ℕ) (h1 : 1 ≤ i₀) (hi : i₀ < a.length) :
    (stableRahmaniStepBy key a i₀ h1 hi).length = a.length := by
  unfold stableRahmaniStepBy
  split_ifs <;> simp

/-- Outer loop of the stability-repaired Rahmani sort. -/
def stableRahmaniLoopBy {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (i₀ : ℕ) (h1 : 1 ≤ i₀) : List α :=
  if hi : i₀ < a.length then
    stableRahmaniLoopBy key (stableRahmaniStepBy key a i₀ h1 hi) (i₀ + 1) (by omega)
  else
    a
termination_by a.length - i₀
decreasing_by
  simp only [stableRahmaniStepBy_length]
  omega

/-- Unfolding of `stableRahmaniLoopBy` when `i₀ < a.length`. -/
theorem stableRahmaniLoopBy_of_lt {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length) :
    stableRahmaniLoopBy key a i₀ h1 =
      stableRahmaniLoopBy key (stableRahmaniStepBy key a i₀ h1 hi) (i₀ + 1) (by omega) := by
  rw [stableRahmaniLoopBy, dite_eq_left_of_eq_true (eq_true hi)]

/-- Unfolding of `stableRahmaniLoopBy` when `a.length ≤ i₀`. -/
theorem stableRahmaniLoopBy_of_ge {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hge : ¬ i₀ < a.length) :
    stableRahmaniLoopBy key a i₀ h1 = a := by
  rw [stableRahmaniLoopBy, dite_eq_right_of_eq_false (eq_false hge)]

/-- Stability-repaired variant of `RAHMANI-SORT`. -/
def stableRahmaniSortBy {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) : List α :=
  stableRahmaniLoopBy key a 1 (le_refl 1)

/-- Relating `stableRahmaniSortBy` to `stableRahmaniLoopBy`. -/
theorem stableRahmaniSortBy_eq_loop {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) :
    stableRahmaniSortBy key a = stableRahmaniLoopBy key a 1 (le_refl 1) := by
  rfl

/-! ### Section 4.2 (Table 2): Classical `INSERTION-SORT` and Cost Model -/

/-- Exact sequential RAM step counts corresponding 1-to-1 to the 7 lines of Table 2
(`paper.md:282-294`) for classical `INSERTION-SORT`. -/
@[ext]
structure InsertionStepCounts where
  /-- Line 1 (`C₁`): `for j = 2 to n do` loop-header tests. -/
  forTest : ℕ := 0
  /-- Line 2 (`C₂`): `key = a[j]` assignments. -/
  loadKey : ℕ := 0
  /-- Line 3 (`C₃`): `i = j - 1` assignments. -/
  initIdx : ℕ := 0
  /-- Line 4 (`C₄`): `while i > 0 and key < a[i] do` condition tests (`∑ Tⱼ`). -/
  whileTest : ℕ := 0
  /-- Line 5 (`C₅`): `a[i+1] = a[i]` shifts (`∑ (Tⱼ - 1)`). -/
  shiftWrite : ℕ := 0
  /-- Line 6 (`C₆`): `i = i - 1` decrements (`∑ (Tⱼ - 1)`). -/
  shiftDec : ℕ := 0
  /-- Line 7 (`C₇`): `a[i+1] = key` placements. -/
  placeKey : ℕ := 0
  /-- Total elementary key comparisons (`key < a[i]` tests executed). -/
  keyComparisons : ℕ := 0
  deriving DecidableEq, Repr

namespace InsertionStepCounts

/-- Zero step count. -/
def zero : InsertionStepCounts := {}

/-- Componentwise addition of `InsertionStepCounts`. -/
def add (s t : InsertionStepCounts) : InsertionStepCounts where
  forTest := s.forTest + t.forTest
  loadKey := s.loadKey + t.loadKey
  initIdx := s.initIdx + t.initIdx
  whileTest := s.whileTest + t.whileTest
  shiftWrite := s.shiftWrite + t.shiftWrite
  shiftDec := s.shiftDec + t.shiftDec
  placeKey := s.placeKey + t.placeKey
  keyComparisons := s.keyComparisons + t.keyComparisons

instance : Zero InsertionStepCounts := ⟨InsertionStepCounts.zero⟩
instance : Add InsertionStepCounts := ⟨InsertionStepCounts.add⟩

@[simp] theorem zero_forTest : (0 : InsertionStepCounts).forTest = 0 := by rfl
@[simp] theorem zero_loadKey : (0 : InsertionStepCounts).loadKey = 0 := by rfl
@[simp] theorem zero_initIdx : (0 : InsertionStepCounts).initIdx = 0 := by rfl
@[simp] theorem zero_whileTest : (0 : InsertionStepCounts).whileTest = 0 := by rfl
@[simp] theorem zero_shiftWrite : (0 : InsertionStepCounts).shiftWrite = 0 := by rfl
@[simp] theorem zero_shiftDec : (0 : InsertionStepCounts).shiftDec = 0 := by rfl
@[simp] theorem zero_placeKey : (0 : InsertionStepCounts).placeKey = 0 := by rfl
@[simp] theorem zero_keyComparisons : (0 : InsertionStepCounts).keyComparisons = 0 := by rfl

@[simp] theorem add_forTest (s t : InsertionStepCounts) :
    (s + t).forTest = s.forTest + t.forTest := by rfl
@[simp] theorem add_loadKey (s t : InsertionStepCounts) :
    (s + t).loadKey = s.loadKey + t.loadKey := by rfl
@[simp] theorem add_initIdx (s t : InsertionStepCounts) :
    (s + t).initIdx = s.initIdx + t.initIdx := by rfl
@[simp] theorem add_whileTest (s t : InsertionStepCounts) :
    (s + t).whileTest = s.whileTest + t.whileTest := by rfl
@[simp] theorem add_shiftWrite (s t : InsertionStepCounts) :
    (s + t).shiftWrite = s.shiftWrite + t.shiftWrite := by rfl
@[simp] theorem add_shiftDec (s t : InsertionStepCounts) :
    (s + t).shiftDec = s.shiftDec + t.shiftDec := by rfl
@[simp] theorem add_placeKey (s t : InsertionStepCounts) :
    (s + t).placeKey = s.placeKey + t.placeKey := by rfl
@[simp] theorem add_keyComparisons (s t : InsertionStepCounts) :
    (s + t).keyComparisons = s.keyComparisons + t.keyComparisons := by rfl

instance : AddCommMonoid InsertionStepCounts where
  add_assoc a b c := by ext <;> simp [Nat.add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [Nat.add_comm]
  nsmul := nsmulRec

/-- Atomic cost for `for j = 2 to n do` (Table 2, line 1). -/
@[expose, simps] def oneForTest : InsertionStepCounts := { forTest := 1 }
/-- Atomic cost for `key = a[j]` (Table 2, line 2). -/
@[expose, simps] def oneLoadKey : InsertionStepCounts := { loadKey := 1 }
/-- Atomic cost for `i = j - 1` (Table 2, line 3). -/
@[expose, simps] def oneInitIdx : InsertionStepCounts := { initIdx := 1 }
/-- Atomic cost for `while i > 0 and key < a[i]` when `i = 0` (short-circuits without key cmp). -/
@[expose, simps] def oneWhileZero : InsertionStepCounts := { whileTest := 1 }
/-- Atomic cost for `while i > 0 and key < a[i]` when `i > 0` (1 key comparison). -/
@[expose, simps] def oneWhileCmp : InsertionStepCounts := { whileTest := 1, keyComparisons := 1 }
/-- Atomic cost for `a[i+1] = a[i]` (Table 2, line 5). -/
@[expose, simps] def oneShiftWrite : InsertionStepCounts := { shiftWrite := 1 }
/-- Atomic cost for `i = i - 1` (Table 2, line 6). -/
@[expose, simps] def oneShiftDec : InsertionStepCounts := { shiftDec := 1 }
/-- Atomic cost for `a[i+1] = key` (Table 2, line 7). -/
@[expose, simps] def onePlaceKey : InsertionStepCounts := { placeKey := 1 }

end InsertionStepCounts

/-- Step cost weights `C₁, …, C₇` in Table 2 (`paper.md:282-294`). -/
@[ext]
structure InsertionWeights where
  /-- Cost `C₁` of line 1 (`for j = 2 to n do`). -/
  c1 : ℕ
  /-- Cost `C₂` of line 2 (`key = a[j]`). -/
  c2 : ℕ
  /-- Cost `C₃` of line 3 (`i = j - 1`). -/
  c3 : ℕ
  /-- Cost `C₄` of line 4 (`while i > 0 and key < a[i] do`). -/
  c4 : ℕ
  /-- Cost `C₅` of line 5 (`a[i+1] = a[i]`). -/
  c5 : ℕ
  /-- Cost `C₆` of line 6 (`i = i - 1`). -/
  c6 : ℕ
  /-- Cost `C₇` of line 7 (`a[i+1] = key`). -/
  c7 : ℕ
  deriving DecidableEq, Repr

namespace InsertionWeights

/-- Unit sequential RAM weights (`C₁ = … = C₇ = 1`). -/
@[expose] def unit : InsertionWeights where
  c1 := 1; c2 := 1; c3 := 1; c4 := 1; c5 := 1; c6 := 1; c7 := 1

/-- Every step cost `C₁, …, C₇` is strictly positive. -/
def Positive (w : InsertionWeights) : Prop :=
  0 < w.c1 ∧ 0 < w.c2 ∧ 0 < w.c3 ∧ 0 < w.c4 ∧ 0 < w.c5 ∧ 0 < w.c6 ∧ 0 < w.c7

/-- Characterization of `InsertionWeights.Positive`. -/
theorem positive_iff (w : InsertionWeights) :
    w.Positive ↔
      0 < w.c1 ∧ 0 < w.c2 ∧ 0 < w.c3 ∧ 0 < w.c4 ∧ 0 < w.c5 ∧ 0 < w.c6 ∧ 0 < w.c7 := by
  rfl

/-- Unit weights are positive. -/
theorem unit_positive : InsertionWeights.unit.Positive := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end InsertionWeights

/-- Weighted total running time `T = ∑_{m=1}^{7} C_m · count_m` for Table 2
(`paper.md:282-294`). -/
def InsertionStepCounts.totalCost (w : InsertionWeights) (s : InsertionStepCounts) : ℕ :=
  w.c1 * s.forTest + w.c2 * s.loadKey + w.c3 * s.initIdx + w.c4 * s.whileTest +
    w.c5 * s.shiftWrite + w.c6 * s.shiftDec + w.c7 * s.placeKey

/-- Expansion of `InsertionStepCounts.totalCost`. -/
theorem InsertionStepCounts.totalCost_eq (w : InsertionWeights) (s : InsertionStepCounts) :
    s.totalCost w =
      w.c1 * s.forTest + w.c2 * s.loadKey + w.c3 * s.initIdx + w.c4 * s.whileTest +
        w.c5 * s.shiftWrite + w.c6 * s.shiftDec + w.c7 * s.placeKey := by
  rfl

/-- `InsertionStepCounts.totalCost` vanishes at `0`. -/
@[simp]
theorem InsertionStepCounts.totalCost_zero (w : InsertionWeights) :
    (0 : InsertionStepCounts).totalCost w = 0 := by
  simp [totalCost]

/-- `InsertionStepCounts.totalCost` is additive. -/
@[simp]
theorem InsertionStepCounts.totalCost_add (w : InsertionWeights) (s t : InsertionStepCounts) :
    (s + t).totalCost w = s.totalCost w + t.totalCost w := by
  simp only [totalCost, add_forTest, add_loadKey, add_initIdx, add_whileTest, add_shiftWrite,
    add_shiftDec, add_placeKey]
  linarith

/-- Inner `while i > 0 and key < a[i]` loop of classical `INSERTION-SORT` (Table 2, lines 4–6;
`i` is 1-based so `i = 0` terminates and `i = m + 1` inspects 0-based `a[m]`). Returns the
shifted list and the final 0-based insertion slot `i`. -/
def insertionWhileLoop {α κ : Type*} [LinearOrder κ] (key : α → κ) (v : α) (a : List α) :
    (i : ℕ) → i < a.length → TimeM InsertionStepCounts (List α × ℕ)
  | 0, _ => do
      TimeM.tick .oneWhileZero
      pure (a, 0)
  | m + 1, hm => do
      TimeM.tick .oneWhileCmp
      if key v < key a[m] then do
        TimeM.tick .oneShiftWrite
        TimeM.tick .oneShiftDec
        insertionWhileLoop key v (a.set (m + 1) a[m]) m
          (by simpa [List.length_set] using Nat.lt_of_succ_lt hm)
      else
        pure (a, m + 1)

/-- `insertionWhileLoop` at `i = 0`. -/
@[simp]
theorem insertionWhileLoop_zero {α κ : Type*} [LinearOrder κ] (key : α → κ) (v : α) (a : List α)
    (h0 : 0 < a.length) :
    insertionWhileLoop key v a 0 h0 = (do TimeM.tick .oneWhileZero; pure (a, 0)) := by
  rfl

/-- `insertionWhileLoop` at `m + 1` when `key v < key a[m]`. -/
theorem insertionWhileLoop_succ_of_lt {α κ : Type*} [LinearOrder κ] (key : α → κ) (v : α)
    (a : List α) {m : ℕ} (hm : m + 1 < a.length) (hlt : key v < key a[m]) :
    insertionWhileLoop key v a (m + 1) hm =
      (do
        TimeM.tick .oneWhileCmp
        TimeM.tick .oneShiftWrite
        TimeM.tick .oneShiftDec
        insertionWhileLoop key v (a.set (m + 1) a[m]) m
          (by simpa [List.length_set] using Nat.lt_of_succ_lt hm)) := by
  simp [insertionWhileLoop, hlt]

/-- `insertionWhileLoop` at `m + 1` when `¬ key v < key a[m]`. -/
theorem insertionWhileLoop_succ_of_ge {α κ : Type*} [LinearOrder κ] (key : α → κ) (v : α)
    (a : List α) {m : ℕ} (hm : m + 1 < a.length) (hge : ¬ key v < key a[m]) :
    insertionWhileLoop key v a (m + 1) hm = (do TimeM.tick .oneWhileCmp; pure (a, m + 1)) := by
  simp [insertionWhileLoop, hge]

/-- `insertionWhileLoop` preserves list length and returns an insertion index `≤ i`. -/
theorem insertionWhileLoop_ret_length_and_le {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (v : α) (a : List α) :
    ∀ (i : ℕ) (hi : i < a.length),
      (insertionWhileLoop key v a i hi).ret.1.length = a.length ∧
        (insertionWhileLoop key v a i hi).ret.2 ≤ i
  | 0, _ => ⟨by rfl, le_refl 0⟩
  | m + 1, hm => by
    by_cases hlt : key v < key a[m]
    · rw [insertionWhileLoop_succ_of_lt key v a hm hlt]
      simp only [TimeM.ret_bind]
      have ih := insertionWhileLoop_ret_length_and_le key v (a.set (m + 1) a[m]) m
        (by simpa [List.length_set] using Nat.lt_of_succ_lt hm)
      exact ⟨by simpa [List.length_set] using ih.1, Nat.le_succ_of_le ih.2⟩
    · rw [insertionWhileLoop_succ_of_ge key v a hm hlt]
      exact ⟨by rfl, le_refl (m + 1)⟩

/-- One outer iteration `j = j₀ + 1` (`1 ≤ j₀ < a.length`) of classical `INSERTION-SORT`
(Table 2, `paper.md:284-292`). -/
def insertionStepBy {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (j₀ : ℕ) (hj : j₀ < a.length) : TimeM InsertionStepCounts (List α) := do
  TimeM.tick .oneForTest
  TimeM.tick .oneLoadKey
  let v := a[j₀]
  TimeM.tick .oneInitIdx
  let res := insertionWhileLoop key v a j₀ hj
  TimeM.tick res.time
  TimeM.tick .onePlaceKey
  pure (res.ret.1.set res.ret.2 v)

/-- Unfolding equation for `insertionStepBy`. -/
theorem insertionStepBy_eq {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (j₀ : ℕ) (hj : j₀ < a.length) :
    insertionStepBy key a j₀ hj =
      (do
        TimeM.tick .oneForTest
        TimeM.tick .oneLoadKey
        TimeM.tick .oneInitIdx
        let res := insertionWhileLoop key a[j₀] a j₀ hj
        TimeM.tick res.time
        TimeM.tick .onePlaceKey
        pure (res.ret.1.set res.ret.2 a[j₀])) := by
  rfl

/-- `insertionStepBy` preserves list length. -/
@[simp]
theorem insertionStepBy_ret_length {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (j₀ : ℕ) (hj : j₀ < a.length) :
    (insertionStepBy key a j₀ hj).ret.length = a.length := by
  rw [insertionStepBy_eq]
  simp [(insertionWhileLoop_ret_length_and_le key a[j₀] a j₀ hj).1]

/-- Outer `for j = 2 to n do` loop of classical `INSERTION-SORT`. -/
def insertionLoopBy {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (j₀ : ℕ) : TimeM InsertionStepCounts (List α) :=
  if hj : j₀ < a.length then do
    let step := insertionStepBy key a j₀ hj
    TimeM.tick step.time
    insertionLoopBy key step.ret (j₀ + 1)
  else do
    TimeM.tick .oneForTest
    pure a
termination_by a.length - j₀
decreasing_by
  simp only [insertionStepBy_ret_length]
  omega

/-- Unfolding of `insertionLoopBy` when `j₀ < a.length`. -/
theorem insertionLoopBy_of_lt {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {j₀ : ℕ} (hj : j₀ < a.length) :
    insertionLoopBy key a j₀ =
      (do
        let step := insertionStepBy key a j₀ hj
        TimeM.tick step.time
        insertionLoopBy key step.ret (j₀ + 1)) := by
  rw [insertionLoopBy, dite_eq_left_of_eq_true (eq_true hj)]

/-- Unfolding of `insertionLoopBy` when `a.length ≤ j₀`. -/
theorem insertionLoopBy_of_ge {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {j₀ : ℕ} (hge : ¬ j₀ < a.length) :
    insertionLoopBy key a j₀ = (do TimeM.tick .oneForTest; pure a) := by
  rw [insertionLoopBy, dite_eq_right_of_eq_false (eq_false hge)]

/-- Full cost-instrumented classical `INSERTION-SORT` (Table 2, `paper.md:282-294`) sorting by
key `key : α → κ`. -/
def insertionSortByTime {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) :
    TimeM InsertionStepCounts (List α) :=
  insertionLoopBy key a 1

/-- Output list of classical `INSERTION-SORT` sorting by key `key : α → κ`. -/
def insertionSortBy {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) : List α :=
  (insertionSortByTime key a).ret

/-- Full cost-instrumented classical `INSERTION-SORT` on a `LinearOrder α`. -/
def insertionSortTime {α : Type*} [LinearOrder α] (a : List α) :
    TimeM InsertionStepCounts (List α) :=
  insertionSortByTime id a

/-- Output list of classical `INSERTION-SORT` on a `LinearOrder α`. -/
def insertionSortImperative {α : Type*} [LinearOrder α] (a : List α) : List α :=
  (insertionSortTime a).ret

/-- Relating `insertionSortByTime` to `insertionLoopBy`. -/
theorem insertionSortByTime_eq_loop {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) :
    insertionSortByTime key a = insertionLoopBy key a 1 := by
  rfl

/-- Relating `insertionSortBy` to `insertionSortByTime`. -/
theorem insertionSortBy_eq_ret {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) :
    insertionSortBy key a = (insertionSortByTime key a).ret := by
  rfl

/-- Relating `insertionSortTime` to `insertionSortByTime id`. -/
theorem insertionSortTime_eq_by {α : Type*} [LinearOrder α] (a : List α) :
    insertionSortTime a = insertionSortByTime id a := by
  rfl

/-- Relating `insertionSortImperative` to `insertionSortBy id`. -/
theorem insertionSortImperative_eq_by {α : Type*} [LinearOrder α] (a : List α) :
    insertionSortImperative a = insertionSortBy id a := by
  rfl

/-! ### Benchmark Input Families -/

/-- Sorted best-case input `[0, 1, …, n - 1]` of length `n` (`paper.md:207, 357`). -/
def sortedInput (n : ℕ) : List ℕ := List.range n

/-- Reverse-sorted worst-case input `[n - 1, …, 1, 0]` of length `n` (`paper.md:207, 365`). -/
def revInput (n : ℕ) : List ℕ := (List.range n).reverse

/-- Input `[0, n - 1, n - 2, …, 1]` of length `n` (for `n ≥ 1`): places the global minimum
first followed by a strictly decreasing tail so that `ISEARCH` is invoked at every step
`i ≥ 3` while retaining `(n - 1)(n - 2)/2` shifts. -/
def nearlyRevInput : ℕ → List ℕ
  | 0 => []
  | m + 1 => 0 :: (List.range m).reverse.map (· + 1)

/-- Permutation `π ∈ Equiv.Perm (Fin n)` materialized as a list of length `n`. -/
def permList {n : ℕ} (π : Equiv.Perm (Fin n)) : List (Fin n) :=
  (List.finRange n).map π

@[simp] theorem sortedInput_length (n : ℕ) : (sortedInput n).length = n := by
  simp [sortedInput]

@[simp] theorem revInput_length (n : ℕ) : (revInput n).length = n := by
  simp [revInput]

@[simp] theorem nearlyRevInput_zero : nearlyRevInput 0 = [] := by rfl

@[simp] theorem nearlyRevInput_succ (m : ℕ) :
    nearlyRevInput (m + 1) = 0 :: (List.range m).reverse.map (· + 1) := by rfl

@[simp] theorem nearlyRevInput_length (n : ℕ) : (nearlyRevInput n).length = n := by
  cases n <;> simp [nearlyRevInput]

@[simp] theorem permList_length {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permList π).length = n := by
  simp [permList]

/-- Indexing into `permList π` returns `π ⟨i, _⟩`. -/
@[simp] theorem permList_getElem {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : i < (permList π).length) :
    (permList π)[i] = π ⟨i, by simpa [permList_length] using hi⟩ := by
  simp [permList]

/-- `sortedInput n` is strictly increasing (and hence non-decreasing). -/
theorem sortedInput_pairwise_lt (n : ℕ) : (sortedInput n).Pairwise (· < ·) :=
  List.pairwise_lt_range

/-- `sortedInput n` is non-decreasing. -/
theorem sortedInput_pairwise_le (n : ℕ) : (sortedInput n).Pairwise (· ≤ ·) :=
  (sortedInput_pairwise_lt n).imp fun h ↦ le_of_lt h

/-- `revInput n` is strictly decreasing. -/
theorem revInput_pairwise_gt (n : ℕ) : (revInput n).Pairwise (· > ·) := by
  rw [revInput, List.pairwise_reverse]
  exact List.pairwise_lt_range

/-- `permList π` has no duplicate elements. -/
theorem permList_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) : (permList π).Nodup :=
  (List.nodup_finRange n).map π.injective

/-- `permList π` reversed equals `permList (Fin.revPerm.trans π)`. -/
theorem permList_reverse {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permList π).reverse = permList (Fin.revPerm.trans π) := by
  apply List.ext_getElem
  · simp [permList]
  · intro i hi1 hi2
    simp only [permList, List.getElem_reverse, List.getElem_map, List.getElem_finRange,
      List.length_map, List.length_finRange, Equiv.trans_apply, Fin.revPerm_apply]
    congr 1
    ext
    simp only [Fin.val_cast, Fin.val_rev]
    omega

end Papers.arxiv_2402_19107

end
