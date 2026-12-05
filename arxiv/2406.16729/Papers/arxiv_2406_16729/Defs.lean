module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazma Akter Zinnia, Eisuke Hanada,
   "Optimizing Search Strategies: A Study of Two-Pointer Linear Search Implementation",
   arXiv:2406.16729, https://arxiv.org/abs/2406.16729. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Algorithms.Lean.Query.Bounds
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch

/-!
# Core Definitions for Two-Pointer Linear Search (`arXiv:2406.16729`)

Formalizes the search algorithms studied in Nazma Akter Zinnia and Eisuke Hanada,
*Optimizing Search Strategies: A Study of Two-Pointer Linear Search Implementation*
(`arXiv:2406.16729`), using `Cslib.Algorithms.Lean.TimeM` for explicit operation/iteration cost
tracking and `Cslib.FreeM` / `Cslib.Query.ProbeQuery`
(`CslibFrontier.Algorithms.Lean.Query.BinarySearch`) for query-complexity bounds.

## Main definitions

* `Papers.arxiv_2406_16729.linearSearchM`, `Papers.arxiv_2406_16729.linearSearchQ`:
  standard linear search (§3.1) in `TimeM ℕ` and `FreeM ProbeQuery`.
* `Papers.arxiv_2406_16729.binarySearchM`, `Papers.arxiv_2406_16729.binarySearchViaLowerBound`:
  3-way early-exit binary search (§3.2) and threshold-probe binary search built
  directly on `Cslib.Algorithms.Lean.lowerBound` / `Cslib.Query.lowerBoundQ`.
* `Papers.arxiv_2406_16729.twoPointerSearchM`, `Papers.arxiv_2406_16729.twoPointerSearchCmpM`,
  `Papers.arxiv_2406_16729.twoPointerSearchQ`:
  proposed two-pointer linear search (§4.2 Version 2) tracking loop iterations,
  exact element equality comparisons, and query-model probes.
* `Papers.arxiv_2406_16729.twoPointerSearchAllM`:
  duplicate-collecting two-pointer scan (§4.1, §4.2 Step 7).
* `Papers.arxiv_2406_16729.twoPointerLiteralV1`:
  literal transcription of §4.2 Version 1 used to formally witness its
  off-by-one initialization and right-pointer index reporting discrepancies.
* `Papers.arxiv_2406_16729.IsUnsortedSearchAlg`:
  correctness specification for deterministic equality-probe algorithms searching unsorted arrays.
-/

public section

namespace Papers.arxiv_2406_16729

open Cslib Cslib.Algorithms.Lean Cslib.Query

/-! ## Equality and Ordering Probe Predicates -/

/-- Boolean equality test `a[i] = x` for in-bounds index `i < a.size`, and `false` out of bounds. -/
def arrayEqTest {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i : ℕ) : Bool :=
  if hi : i < a.size then decide (a[i] = x) else false

/-- `ProbeQuery` oracle answering equality probes `a[i] = x` against array `a`. -/
def arrayEqOracle {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    {ι : Type} → ProbeQuery ι → ι :=
  ProbeQuery.oracleOf (arrayEqTest a x)

/-- Boolean strict-order test `a[i] < x` for in-bounds index `i < a.size`, and `false` out of
bounds, matching `Cslib.Algorithms.Lean.lowerBound`. -/
def arrayLtTest {α : Type*} [LinearOrder α] (a : Array α) (x : α) (i : ℕ) : Bool :=
  if hi : i < a.size then decide (a[i] < x) else false

/-- `ProbeQuery` oracle answering threshold probes `a[i] < x` against array `a`. -/
def arrayLtOracle {α : Type*} [LinearOrder α] (a : Array α) (x : α) :
    {ι : Type} → ProbeQuery ι → ι :=
  ProbeQuery.oracleOf (arrayLtTest a x)

/-- Evaluation of `arrayEqTest` at an in-bounds index. -/
theorem arrayEqTest_of_lt {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i : ℕ}
    (hi : i < a.size) :
    arrayEqTest a x i = decide (a[i] = x) := by
  simp [arrayEqTest, hi]

/-- Evaluation of `arrayEqTest` at an out-of-bounds index. -/
theorem arrayEqTest_of_ge {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i : ℕ}
    (hi : a.size ≤ i) :
    arrayEqTest a x i = false := by
  simp [arrayEqTest, Nat.not_lt.mpr hi]

/-- Evaluation of `arrayEqOracle` at a probe query. -/
@[simp] theorem arrayEqOracle_probe {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i : ℕ) :
    arrayEqOracle a x (.probe i) = arrayEqTest a x i := by
  rfl

/-- Evaluation of `arrayLtTest` at an in-bounds index. -/
theorem arrayLtTest_of_lt {α : Type*} [LinearOrder α] (a : Array α) (x : α) {i : ℕ}
    (hi : i < a.size) :
    arrayLtTest a x i = decide (a[i] < x) := by
  simp [arrayLtTest, hi]

/-- Evaluation of `arrayLtTest` at an out-of-bounds index. -/
theorem arrayLtTest_of_ge {α : Type*} [LinearOrder α] (a : Array α) (x : α) {i : ℕ}
    (hi : a.size ≤ i) :
    arrayLtTest a x i = false := by
  simp [arrayLtTest, Nat.not_lt.mpr hi]

/-- Evaluation of `arrayLtOracle` at a probe query. -/
@[simp] theorem arrayLtOracle_probe {α : Type*} [LinearOrder α] (a : Array α) (x : α) (i : ℕ) :
    arrayLtOracle a x (.probe i) = arrayLtTest a x i := by
  rfl

/-! ## Section 3.1: Linear Search Algorithm -/

/-- Recursive loop for standard linear search (§3.1) starting at index `i`,
charging `1` tick per element comparison `a[i] = x`. -/
def linearSearchLoop {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i : ℕ) :
    TimeM ℕ (Option ℕ) :=
  if hi : i < a.size then do
    TimeM.tick 1
    if a[i] = x then
      pure (some i)
    else
      linearSearchLoop a x (i + 1)
  else
    pure none
termination_by a.size - i

/-- Standard linear search (§3.1) over an array `a`, returning the smallest
matching index `some i` or `none`, with `.time` equal to the number of element comparisons. -/
def linearSearchM {α : Type*} [DecidableEq α] (a : Array α) (x : α) : TimeM ℕ (Option ℕ) :=
  linearSearchLoop a x 0

/-- Query-model loop for standard linear search over `n` indices starting at `i`. -/
def linearSearchQLoop (n i : ℕ) : FreeM ProbeQuery (Option ℕ) :=
  if i < n then do
    let b ← ProbeQuery.ask i
    if b then pure (some i) else linearSearchQLoop n (i + 1)
  else
    pure none
termination_by n - i

/-- Query-model standard linear search (§3.1) over an array of length `n`. -/
def linearSearchQ (n : ℕ) : FreeM ProbeQuery (Option ℕ) :=
  linearSearchQLoop n 0

/-- Unfolding equation for `linearSearchLoop` when `i ≥ a.size`. -/
theorem linearSearchLoop_of_ge {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i : ℕ}
    (hi : a.size ≤ i) :
    linearSearchLoop a x i = pure none := by
  rw [linearSearchLoop, dite_eq_right (Nat.not_lt.mpr hi)]

/-- Unfolding equation for `linearSearchLoop` when `i < a.size` and `a[i] = x`. -/
theorem linearSearchLoop_of_eq {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i : ℕ}
    (hi : i < a.size) (hax : a[i] = x) :
    linearSearchLoop a x i = ⟨some i, 1⟩ := by
  rw [linearSearchLoop, dite_eq_left hi]
  ext <;> simp [hax]

/-- Unfolding equation for `linearSearchLoop` when `i < a.size` and `a[i] ≠ x`. -/
theorem linearSearchLoop_of_ne {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i : ℕ}
    (hi : i < a.size) (hax : a[i] ≠ x) :
    linearSearchLoop a x i =
      ⟨(linearSearchLoop a x (i + 1)).ret, 1 + (linearSearchLoop a x (i + 1)).time⟩ := by
  rw [linearSearchLoop, dite_eq_left hi]
  ext <;> simp [hax]

/-- Link between `linearSearchM` and `linearSearchLoop` at index `0`. -/
theorem linearSearchM_eq_loop {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    linearSearchM a x = linearSearchLoop a x 0 := by
  rfl

/-- Unfolding equation for `linearSearchQLoop` when `i ≥ n`. -/
theorem linearSearchQLoop_of_ge (n : ℕ) {i : ℕ} (hi : n ≤ i) :
    linearSearchQLoop n i = pure none := by
  rw [linearSearchQLoop, ite_eq_right (Nat.not_lt.mpr hi)]

/-- Unfolding equation for `linearSearchQLoop` when `i < n`. -/
theorem linearSearchQLoop_of_lt (n : ℕ) {i : ℕ} (hi : i < n) :
    linearSearchQLoop n i =
      (ProbeQuery.ask i >>= fun b ↦ if b then pure (some i) else linearSearchQLoop n (i + 1)) := by
  rw [linearSearchQLoop, ite_eq_left hi]

/-- Link between `linearSearchQ` and `linearSearchQLoop` at index `0`. -/
theorem linearSearchQ_eq_loop (n : ℕ) :
    linearSearchQ n = linearSearchQLoop n 0 := by
  rfl

/-! ## Section 3.2: Binary Search Algorithm -/

/-- Recursive loop for the 3-way early-exit binary search of §3.2 over the
half-open range `[lo, hi)` (corresponding to closed `[lo, hi - 1]` with midpoint
`mid = (lo + (hi - 1)) / 2`), charging `1` tick per midpoint probe iteration. -/
def binarySearchLoop {α : Type*} [LinearOrder α] (a : Array α) (x : α) (lo hi : ℕ) :
    TimeM ℕ (Option ℕ) :=
  if h : lo < hi ∧ hi ≤ a.size then do
    let mid := (lo + (hi - 1)) / 2
    have hmid : mid < a.size := by omega
    TimeM.tick 1
    if a[mid] = x then
      pure (some mid)
    else if x < a[mid] then
      binarySearchLoop a x lo mid
    else
      binarySearchLoop a x (mid + 1) hi
  else
    pure none
termination_by hi - lo
decreasing_by all_goals omega

/-- 3-way early-exit binary search (§3.2) on array `a`, charging `1` tick per
midpoint probe iteration. -/
def binarySearchM {α : Type*} [LinearOrder α] (a : Array α) (x : α) : TimeM ℕ (Option ℕ) :=
  binarySearchLoop a x 0 a.size

/-- Threshold-probe binary search built directly on `Cslib.Algorithms.Lean.lowerBound`
(`CslibFrontier.Algorithms.Lean.Query.BinarySearch`), followed by a single equality check. -/
def binarySearchViaLowerBound {α : Type*} [LinearOrder α] (a : Array α) (x : α) : Option ℕ :=
  let k := lowerBound (arrayLtTest a x) 0 a.size
  if hk : k < a.size then
    if a[k] = x then some k else none
  else
    none

/-- Query-model threshold-probe binary search over an array of length `n`, directly reusing
`Cslib.Query.lowerBoundQ`. -/
def binarySearchLowerBoundQ (n : ℕ) : FreeM ProbeQuery ℕ :=
  lowerBoundQ 0 n

/-- Unfolding equation for `binarySearchLoop` when the range is empty or out of bounds. -/
theorem binarySearchLoop_of_not_valid {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    {lo hi : ℕ} (h : ¬ (lo < hi ∧ hi ≤ a.size)) :
    binarySearchLoop a x lo hi = pure none := by
  rw [binarySearchLoop, dite_eq_right h]

/-- Unfolding equation for `binarySearchLoop` on a hit at the midpoint. -/
theorem binarySearchLoop_of_eq {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    {lo hi : ℕ} (h : lo < hi ∧ hi ≤ a.size)
    (heq : a[(lo + (hi - 1)) / 2]'(by omega) = x) :
    binarySearchLoop a x lo hi = ⟨some ((lo + (hi - 1)) / 2), 1⟩ := by
  rw [binarySearchLoop, dite_eq_left h]
  ext <;> simp [heq]

/-- Unfolding equation for `binarySearchLoop` when `x < a[mid]`. -/
theorem binarySearchLoop_of_lt {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    {lo hi : ℕ} (h : lo < hi ∧ hi ≤ a.size)
    (hlt : x < a[(lo + (hi - 1)) / 2]'(by omega)) :
    let mid := (lo + (hi - 1)) / 2
    binarySearchLoop a x lo hi =
      ⟨(binarySearchLoop a x lo mid).ret, 1 + (binarySearchLoop a x lo mid).time⟩ := by
  have hne : a[(lo + (hi - 1)) / 2]'(by omega) ≠ x := ne_of_gt hlt
  rw [binarySearchLoop, dite_eq_left h]
  ext <;> simp [hne, hlt]

/-- Unfolding equation for `binarySearchLoop` when `a[mid] < x`. -/
theorem binarySearchLoop_of_gt {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    {lo hi : ℕ} (h : lo < hi ∧ hi ≤ a.size)
    (hgt : a[(lo + (hi - 1)) / 2]'(by omega) < x) :
    let mid := (lo + (hi - 1)) / 2
    binarySearchLoop a x lo hi =
      ⟨(binarySearchLoop a x (mid + 1) hi).ret, 1 + (binarySearchLoop a x (mid + 1) hi).time⟩ := by
  have hne : a[(lo + (hi - 1)) / 2]'(by omega) ≠ x := ne_of_lt hgt
  have hnotlt : ¬ (x < a[(lo + (hi - 1)) / 2]'(by omega)) := not_lt_of_gt hgt
  rw [binarySearchLoop, dite_eq_left h]
  ext <;> simp [hne, hnotlt]

/-- Link between `binarySearchM` and `binarySearchLoop` on `[0, a.size)`. -/
theorem binarySearchM_eq_loop {α : Type*} [LinearOrder α] (a : Array α) (x : α) :
    binarySearchM a x = binarySearchLoop a x 0 a.size := by
  rfl

/-- Characterization of `binarySearchViaLowerBound`. -/
theorem binarySearchViaLowerBound_eq {α : Type*} [LinearOrder α] (a : Array α) (x : α) :
    binarySearchViaLowerBound a x =
      let k := lowerBound (arrayLtTest a x) 0 a.size
      if hk : k < a.size then if a[k] = x then some k else none else none := by
  rfl

/-- Link between `binarySearchLowerBoundQ` and `Cslib.Query.lowerBoundQ`. -/
theorem binarySearchLowerBoundQ_eq (n : ℕ) :
    binarySearchLowerBoundQ n = lowerBoundQ 0 n := by
  rfl

/-! ## Section 4.1 & 4.2: Two-Pointer Linear Search Algorithm -/

/-- Recursive loop for two-pointer linear search (§4.2 Version 2) on closed index range
`[i, j]`, charging `1` tick per loop iteration (checking both ends `i` and `j`). -/
def twoPointerLoop {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i j : ℕ) :
    TimeM ℕ (Option ℕ) :=
  if h : i ≤ j ∧ j < a.size then do
    TimeM.tick 1
    if a[i] = x then
      pure (some i)
    else if i < j then
      if a[j] = x then
        pure (some j)
      else
        twoPointerLoop a x (i + 1) (j - 1)
    else
      pure none
  else
    pure none
termination_by j + 1 - i
decreasing_by omega

/-- Proposed two-pointer linear search (§4.2 Version 2) tracking loop iterations in
`.time`. -/
def twoPointerSearchM {α : Type*} [DecidableEq α] (a : Array α) (x : α) : TimeM ℕ (Option ℕ) :=
  if a.size = 0 then pure none else twoPointerLoop a x 0 (a.size - 1)

/-- Recursive loop for two-pointer linear search (§4.2) charging `1` tick per individual element
equality comparison (`a[i] = x` and, when `i < j`, `a[j] = x`). -/
def twoPointerCmpLoop {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i j : ℕ) :
    TimeM ℕ (Option ℕ) :=
  if h : i ≤ j ∧ j < a.size then do
    TimeM.tick 1
    if a[i] = x then
      pure (some i)
    else if i < j then do
      TimeM.tick 1
      if a[j] = x then
        pure (some j)
      else
        twoPointerCmpLoop a x (i + 1) (j - 1)
    else
      pure none
  else
    pure none
termination_by j + 1 - i
decreasing_by omega

/-- Proposed two-pointer linear search (§4.2) tracking individual element equality comparisons in
`.time`. -/
def twoPointerSearchCmpM {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    TimeM ℕ (Option ℕ) :=
  if a.size = 0 then pure none else twoPointerCmpLoop a x 0 (a.size - 1)

/-- Query-model loop for two-pointer linear search over `n` indices on closed range `[i, j]`. -/
def twoPointerQLoop (n i j : ℕ) : FreeM ProbeQuery (Option ℕ) :=
  if i ≤ j ∧ j < n then do
    let bi ← ProbeQuery.ask i
    if bi then
      pure (some i)
    else if i < j then do
      let bj ← ProbeQuery.ask j
      if bj then
        pure (some j)
      else
        twoPointerQLoop n (i + 1) (j - 1)
    else
      pure none
  else
    pure none
termination_by j + 1 - i
decreasing_by omega

/-- Query-model proposed two-pointer linear search (§4.2) over an array of length `n`. -/
def twoPointerSearchQ (n : ℕ) : FreeM ProbeQuery (Option ℕ) :=
  if n = 0 then pure none else twoPointerQLoop n 0 (n - 1)

/-- Recursive loop for the duplicate-collecting two-pointer scan (§4.1, §4.2
Step 7) over closed index range `[i, j]`, collecting every matching index without double-counting
the midpoint when `i = j`, charging `1` tick per loop iteration. -/
def twoPointerAllLoop {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i j : ℕ) :
    TimeM ℕ (List ℕ) :=
  if h : i ≤ j ∧ j < a.size then do
    TimeM.tick 1
    let leftHit : List ℕ := if a[i] = x then [i] else []
    let rightHit : List ℕ := if i < j ∧ a[j] = x then [j] else []
    if i < j then do
      let rest ← twoPointerAllLoop a x (i + 1) (j - 1)
      pure (leftHit ++ rightHit ++ rest)
    else
      pure leftHit
  else
    pure []
termination_by j + 1 - i
decreasing_by omega

/-- Duplicate-collecting two-pointer linear search (§4.1, §4.2 Step 7), returning all
indices `k < a.size` where `a[k] = x` without duplicates, and tracking loop iterations in
`.time`. -/
def twoPointerSearchAllM {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    TimeM ℕ (List ℕ) :=
  if a.size = 0 then pure [] else twoPointerAllLoop a x 0 (a.size - 1)

/-- Literal transcription of the §4.2 Version-1 loop, which tests
`a[i] = x ∨ a[j] = x` and unconditionally reports index `i`. -/
def twoPointerLiteralV1Loop {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i j : ℕ) :
    Option ℕ :=
  if h : i ≤ j ∧ j < a.size then
    if a[i] = x ∨ a[j] = x then
      some i
    else if i < j then
      twoPointerLiteralV1Loop a x (i + 1) (j - 1)
    else
      none
  else
    none
termination_by j + 1 - i
decreasing_by omega

/-- Literal transcription of §4.2 Version 1, initializing `i = 1`,
`j = a.size - 1` and reporting `i` on any hit. Used in formalization-note counterexamples. -/
def twoPointerLiteralV1 {α : Type*} [DecidableEq α] (a : Array α) (x : α) : Option ℕ :=
  if a.size = 0 then none else twoPointerLiteralV1Loop a x 1 (a.size - 1)

/-- Unfolding equation for `twoPointerLoop` when the range is empty or out of bounds. -/
theorem twoPointerLoop_of_not_valid {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i j : ℕ}
    (h : ¬ (i ≤ j ∧ j < a.size)) :
    twoPointerLoop a x i j = pure none := by
  rw [twoPointerLoop, dite_eq_right h]

/-- Unfolding equation for `twoPointerLoop` when the left pointer matches (`a[i] = x`). -/
theorem twoPointerLoop_of_left_eq {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i j : ℕ}
    (h : i ≤ j ∧ j < a.size) (hl : a[i]'(by omega) = x) :
    twoPointerLoop a x i j = ⟨some i, 1⟩ := by
  rw [twoPointerLoop, dite_eq_left h]
  ext <;> simp [hl]

/-- Unfolding equation for `twoPointerLoop` when `i = j` and `a[i] ≠ x`. -/
theorem twoPointerLoop_of_eq_ne {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i : ℕ}
    (hi : i < a.size) (hne : a[i] ≠ x) :
    twoPointerLoop a x i i = ⟨none, 1⟩ := by
  rw [twoPointerLoop, dite_eq_left ⟨le_refl i, hi⟩]
  ext <;> simp [hne]

/-- Unfolding equation for `twoPointerLoop` when `i < j`, `a[i] ≠ x`, and `a[j] = x`. -/
theorem twoPointerLoop_of_right_eq {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i j : ℕ}
    (hij : i < j) (hj : j < a.size) (hl : a[i]'(by omega) ≠ x) (hr : a[j] = x) :
    twoPointerLoop a x i j = ⟨some j, 1⟩ := by
  rw [twoPointerLoop, dite_eq_left ⟨Nat.le_of_lt hij, hj⟩]
  ext <;> simp [hl, hij, hr]

/-- Unfolding equation for `twoPointerLoop` when `i < j` and neither endpoint matches. -/
theorem twoPointerLoop_of_ne_ne {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i j : ℕ}
    (hij : i < j) (hj : j < a.size) (hl : a[i]'(by omega) ≠ x) (hr : a[j] ≠ x) :
    twoPointerLoop a x i j =
      ⟨(twoPointerLoop a x (i + 1) (j - 1)).ret,
        1 + (twoPointerLoop a x (i + 1) (j - 1)).time⟩ := by
  rw [twoPointerLoop, dite_eq_left ⟨Nat.le_of_lt hij, hj⟩]
  ext <;> simp [hl, hij, hr]

/-- `twoPointerSearchM` on an empty array returns `pure none`. -/
theorem twoPointerSearchM_empty {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (h0 : a.size = 0) :
    twoPointerSearchM a x = pure none := by
  simp [twoPointerSearchM, h0]

/-- `twoPointerSearchM` on a nonempty array calls `twoPointerLoop` on `[0, a.size - 1]`. -/
theorem twoPointerSearchM_of_pos {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (hpos : 0 < a.size) :
    twoPointerSearchM a x = twoPointerLoop a x 0 (a.size - 1) := by
  simp [twoPointerSearchM, Nat.ne_of_gt hpos]

/-- Unfolding equation for `twoPointerCmpLoop` when the range is empty or out of bounds. -/
theorem twoPointerCmpLoop_of_not_valid {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i j : ℕ} (h : ¬ (i ≤ j ∧ j < a.size)) :
    twoPointerCmpLoop a x i j = pure none := by
  rw [twoPointerCmpLoop, dite_eq_right h]

/-- Unfolding equation for `twoPointerCmpLoop` when `a[i] = x`. -/
theorem twoPointerCmpLoop_of_left_eq {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i j : ℕ} (h : i ≤ j ∧ j < a.size) (hl : a[i]'(by omega) = x) :
    twoPointerCmpLoop a x i j = ⟨some i, 1⟩ := by
  rw [twoPointerCmpLoop, dite_eq_left h]
  ext <;> simp [hl]

/-- Unfolding equation for `twoPointerCmpLoop` when `i = j` and `a[i] ≠ x`. -/
theorem twoPointerCmpLoop_of_eq_ne {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i : ℕ}
    (hi : i < a.size) (hne : a[i] ≠ x) :
    twoPointerCmpLoop a x i i = ⟨none, 1⟩ := by
  rw [twoPointerCmpLoop, dite_eq_left ⟨le_refl i, hi⟩]
  ext <;> simp [hne]

/-- Unfolding equation for `twoPointerCmpLoop` when `i < j`, `a[i] ≠ x`, and `a[j] = x`. -/
theorem twoPointerCmpLoop_of_right_eq {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i j : ℕ} (hij : i < j) (hj : j < a.size) (hl : a[i]'(by omega) ≠ x) (hr : a[j] = x) :
    twoPointerCmpLoop a x i j = ⟨some j, 2⟩ := by
  rw [twoPointerCmpLoop, dite_eq_left ⟨Nat.le_of_lt hij, hj⟩]
  ext <;> simp [hl, hij, hr]

/-- Unfolding equation for `twoPointerCmpLoop` when `i < j` and neither endpoint matches. -/
theorem twoPointerCmpLoop_of_ne_ne {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i j : ℕ} (hij : i < j) (hj : j < a.size) (hl : a[i]'(by omega) ≠ x) (hr : a[j] ≠ x) :
    twoPointerCmpLoop a x i j =
      ⟨(twoPointerCmpLoop a x (i + 1) (j - 1)).ret,
        2 + (twoPointerCmpLoop a x (i + 1) (j - 1)).time⟩ := by
  rw [twoPointerCmpLoop, dite_eq_left ⟨Nat.le_of_lt hij, hj⟩]
  ext
  · simp [hl, hij, hr]
  · simp only [TimeM.time_bind, TimeM.time_tick, hl, ↓reduceIte, hij, hr]
    omega

/-- `twoPointerSearchCmpM` on an empty array returns `pure none`. -/
theorem twoPointerSearchCmpM_empty {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (h0 : a.size = 0) :
    twoPointerSearchCmpM a x = pure none := by
  simp [twoPointerSearchCmpM, h0]

/-- `twoPointerSearchCmpM` on a nonempty array calls `twoPointerCmpLoop` on `[0, a.size - 1]`. -/
theorem twoPointerSearchCmpM_of_pos {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (hpos : 0 < a.size) :
    twoPointerSearchCmpM a x = twoPointerCmpLoop a x 0 (a.size - 1) := by
  simp [twoPointerSearchCmpM, Nat.ne_of_gt hpos]

/-- Unfolding equation for `twoPointerQLoop` when the range is empty or out of bounds. -/
theorem twoPointerQLoop_of_not_valid (n : ℕ) {i j : ℕ} (h : ¬ (i ≤ j ∧ j < n)) :
    twoPointerQLoop n i j = pure none := by
  rw [twoPointerQLoop, ite_eq_right h]

/-- Unfolding equation for `twoPointerQLoop` when `i = j < n`. -/
theorem twoPointerQLoop_of_eq (n : ℕ) {i : ℕ} (hi : i < n) :
    twoPointerQLoop n i i =
      (ProbeQuery.ask i >>= fun bi ↦ if bi then pure (some i) else pure none) := by
  rw [twoPointerQLoop, ite_eq_left ⟨le_refl i, hi⟩]
  simp

/-- Unfolding equation for `twoPointerQLoop` when `i < j < n`. -/
theorem twoPointerQLoop_of_lt (n : ℕ) {i j : ℕ} (hij : i < j) (hj : j < n) :
    twoPointerQLoop n i j =
      (ProbeQuery.ask i >>= fun bi ↦
        if bi then pure (some i)
        else ProbeQuery.ask j >>= fun bj ↦
          if bj then pure (some j) else twoPointerQLoop n (i + 1) (j - 1)) := by
  rw [twoPointerQLoop, ite_eq_left ⟨Nat.le_of_lt hij, hj⟩]
  simp [hij]

/-- `twoPointerSearchQ` on size `0` returns `pure none`. -/
theorem twoPointerSearchQ_zero : twoPointerSearchQ 0 = pure none := by
  rfl

/-- `twoPointerSearchQ` on positive size `n` calls `twoPointerQLoop n 0 (n - 1)`. -/
theorem twoPointerSearchQ_of_pos {n : ℕ} (hpos : 0 < n) :
    twoPointerSearchQ n = twoPointerQLoop n 0 (n - 1) := by
  simp [twoPointerSearchQ, Nat.ne_of_gt hpos]

/-- Unfolding equation for `twoPointerAllLoop` when the range is empty or out of bounds. -/
theorem twoPointerAllLoop_of_not_valid {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i j : ℕ} (h : ¬ (i ≤ j ∧ j < a.size)) :
    twoPointerAllLoop a x i j = pure [] := by
  rw [twoPointerAllLoop, dite_eq_right h]

/-- Unfolding equation for `twoPointerAllLoop` when `i = j < a.size`. -/
theorem twoPointerAllLoop_of_eq {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i : ℕ}
    (hi : i < a.size) :
    twoPointerAllLoop a x i i = ⟨if a[i] = x then [i] else [], 1⟩ := by
  rw [twoPointerAllLoop, dite_eq_left ⟨le_refl i, hi⟩]
  ext <;> simp

/-- Unfolding equation for `twoPointerAllLoop` when `i < j < a.size`. -/
theorem twoPointerAllLoop_of_lt {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i j : ℕ}
    (hij : i < j) (hj : j < a.size) :
    twoPointerAllLoop a x i j =
      ⟨(if a[i]'(by omega) = x then [i] else []) ++
          (if a[j] = x then [j] else []) ++
          (twoPointerAllLoop a x (i + 1) (j - 1)).ret,
        1 + (twoPointerAllLoop a x (i + 1) (j - 1)).time⟩ := by
  rw [twoPointerAllLoop, dite_eq_left ⟨Nat.le_of_lt hij, hj⟩]
  ext <;> simp [hij]

/-- `twoPointerSearchAllM` on an empty array returns `pure []`. -/
theorem twoPointerSearchAllM_empty {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (h0 : a.size = 0) :
    twoPointerSearchAllM a x = pure [] := by
  simp [twoPointerSearchAllM, h0]

/-- `twoPointerSearchAllM` on a nonempty array calls `twoPointerAllLoop` on `[0, a.size - 1]`. -/
theorem twoPointerSearchAllM_of_pos {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (hpos : 0 < a.size) :
    twoPointerSearchAllM a x = twoPointerAllLoop a x 0 (a.size - 1) := by
  simp [twoPointerSearchAllM, Nat.ne_of_gt hpos]

/-- Unfolding equation for `twoPointerLiteralV1Loop` when the range is empty or out of bounds. -/
theorem twoPointerLiteralV1Loop_of_not_valid {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i j : ℕ} (h : ¬ (i ≤ j ∧ j < a.size)) :
    twoPointerLiteralV1Loop a x i j = none := by
  rw [twoPointerLiteralV1Loop, dite_eq_right h]

/-- Unfolding equation for `twoPointerLiteralV1Loop` when either endpoint matches. -/
theorem twoPointerLiteralV1Loop_of_hit {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i j : ℕ} (h : i ≤ j ∧ j < a.size) (hhit : a[i]'(by omega) = x ∨ a[j] = x) :
    twoPointerLiteralV1Loop a x i j = some i := by
  rw [twoPointerLiteralV1Loop, dite_eq_left h, ite_eq_left hhit]

/-- Unfolding equation for `twoPointerLiteralV1Loop` when `i = j` and `a[i] ≠ x`. -/
theorem twoPointerLiteralV1Loop_of_eq_ne {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i : ℕ} (hi : i < a.size) (hne : a[i] ≠ x) :
    twoPointerLiteralV1Loop a x i i = none := by
  rw [twoPointerLiteralV1Loop, dite_eq_left ⟨le_refl i, hi⟩]
  simp [hne]

/-- Unfolding equation for `twoPointerLiteralV1Loop` when `i < j` and neither endpoint matches. -/
theorem twoPointerLiteralV1Loop_of_ne_ne {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i j : ℕ} (hij : i < j) (hj : j < a.size) (hl : a[i]'(by omega) ≠ x) (hr : a[j] ≠ x) :
    twoPointerLiteralV1Loop a x i j = twoPointerLiteralV1Loop a x (i + 1) (j - 1) := by
  rw [twoPointerLiteralV1Loop, dite_eq_left ⟨Nat.le_of_lt hij, hj⟩]
  simp [hl, hr, hij]

/-- Unfolding equation for `twoPointerLiteralV1` on a nonempty array. -/
theorem twoPointerLiteralV1_of_pos {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (hpos : 0 < a.size) :
    twoPointerLiteralV1 a x = twoPointerLiteralV1Loop a x 1 (a.size - 1) := by
  simp [twoPointerLiteralV1, Nat.ne_of_gt hpos]

/-! ## Unsorted-Array Query-Model Search Specification -/

/-- Specification of a deterministic equality-probe algorithm searching an arbitrary (possibly
unsorted) array of length `n`. -/
structure IsUnsortedSearchAlg (alg : ℕ → FreeM ProbeQuery (Option ℕ)) : Prop where
  /-- Any index `k` returned by `alg n` is in bounds (`k < n`) and satisfies the probe predicate. -/
  sound : ∀ (n : ℕ) (t : ℕ → Bool) (k : ℕ),
    (alg n).eval (ProbeQuery.oracleOf t) = some k → k < n ∧ t k = true
  /-- Whenever some index `k < n` satisfies `t k = true`, `alg n` returns `some _`. -/
  complete : ∀ (n : ℕ) (t : ℕ → Bool) (k : ℕ),
    k < n → t k = true → ((alg n).eval (ProbeQuery.oracleOf t)).isSome

end Papers.arxiv_2406_16729
