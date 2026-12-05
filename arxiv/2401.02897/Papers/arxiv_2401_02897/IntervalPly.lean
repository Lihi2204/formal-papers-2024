module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2401_02897.Defs
public import Papers.arxiv_2401_02897.Primitives

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1D Intervals, Coordinate Compression, and `O(m log m)` Ply Sweep

This module defines general 1D intervals (`Interval1D`), coordinate-compressed elementary cells
(`cellRep`, `StrictSortedArr`, `intervalCellRangeM`), and an exact `O(m log m)` minimum- and
maximum-ply sweep (`ply1DSweepM`) in `TimeM ℕ` used across Sections 4, 5.1, 6.1, 6.2, and 7.2
of `arXiv:2401.02897`.

## Main definitions

- `LowerBound1D`, `UpperBound1D`, `Interval1D`, `ply1D`: general 1D intervals and ply count.
- `dedupSortedM`, `StrictSortedArr`, `cellRep`, `intervalCellRangeM`: coordinate compression.
- `Ply1DResult`, `ply1DSweepM`: exact `O(m log m)` 1D minimum- and maximum-ply sweep.

## Main results

- `exists_cell_equiv`, `intervalCellRangeM_spec`, `intervalCellRangeM_time_le`.
- `ply1DSweepM_spec`, `ply1DSweepM_time_le`.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### 1D Intervals and Endpoints -/

/-- Lower endpoint of a 1D interval in `ℝ`. -/
inductive LowerBound1D where
  /-- Unbounded below (`-∞`). -/
  | negInf
  /-- Strict lower bound `a < x`. -/
  | openGt (a : ℝ)
  /-- Non-strict lower bound `a ≤ x`. -/
  | closedGe (a : ℝ)

/-- Upper endpoint of a 1D interval in `ℝ`. -/
inductive UpperBound1D where
  /-- Unbounded above (`+∞`). -/
  | posInf
  /-- Strict upper bound `x < b`. -/
  | openLt (b : ℝ)
  /-- Non-strict upper bound `x ≤ b`. -/
  | closedLe (b : ℝ)

/-- A (possibly open, closed, half-open, unbounded, or empty) 1D interval in `ℝ`. -/
@[ext]
structure Interval1D where
  /-- Lower endpoint specification. -/
  lo : LowerBound1D
  /-- Upper endpoint specification. -/
  hi : UpperBound1D

/-- Lower-bound satisfaction predicate. -/
@[expose]
def LowerBound1D.sat : LowerBound1D → ℝ → Prop
  | .negInf, _ => True
  | .openGt a, x => a < x
  | .closedGe a, x => a ≤ x

/-- `-∞` lower bound is always satisfied. -/
@[simp]
theorem LowerBound1D.sat_negInf (x : ℝ) : LowerBound1D.negInf.sat x ↔ True := Iff.rfl

/-- Strict lower bound `a < x`. -/
@[simp]
theorem LowerBound1D.sat_openGt (a x : ℝ) : (LowerBound1D.openGt a).sat x ↔ a < x := Iff.rfl

/-- Closed lower bound `a ≤ x`. -/
@[simp]
theorem LowerBound1D.sat_closedGe (a x : ℝ) : (LowerBound1D.closedGe a).sat x ↔ a ≤ x := Iff.rfl

/-- Upper-bound satisfaction predicate. -/
@[expose]
def UpperBound1D.sat : UpperBound1D → ℝ → Prop
  | .posInf, _ => True
  | .openLt b, x => x < b
  | .closedLe b, x => x ≤ b

/-- `+∞` upper bound is always satisfied. -/
@[simp]
theorem UpperBound1D.sat_posInf (x : ℝ) : UpperBound1D.posInf.sat x ↔ True := Iff.rfl

/-- Strict upper bound `x < b`. -/
@[simp]
theorem UpperBound1D.sat_openLt (b x : ℝ) : (UpperBound1D.openLt b).sat x ↔ x < b := Iff.rfl

/-- Closed upper bound `x ≤ b`. -/
@[simp]
theorem UpperBound1D.sat_closedLe (b x : ℝ) : (UpperBound1D.closedLe b).sat x ↔ x ≤ b := Iff.rfl

/-- Membership of `x : ℝ` in `I : Interval1D`. -/
@[expose]
def Interval1D.mem (I : Interval1D) (x : ℝ) : Prop :=
  I.lo.sat x ∧ I.hi.sat x

/-- Membership characterization for `Interval1D`. -/
theorem Interval1D.mem_iff (I : Interval1D) (x : ℝ) :
    I.mem x ↔ I.lo.sat x ∧ I.hi.sat x := Iff.rfl

/-- The set of reals belonging to `I : Interval1D`. -/
@[expose]
def Interval1D.toSet (I : Interval1D) : Set ℝ :=
  {x | I.mem x}

/-- The whole real line `ℝ` as an `Interval1D`. -/
@[expose]
def Interval1D.univ : Interval1D :=
  ⟨.negInf, .posInf⟩

/-- Lower bound of `Interval1D.univ`. -/
@[simp]
theorem Interval1D.univ_lo : Interval1D.univ.lo = .negInf := rfl

/-- Upper bound of `Interval1D.univ`. -/
@[simp]
theorem Interval1D.univ_hi : Interval1D.univ.hi = .posInf := rfl

/-- An empty `Interval1D`. -/
@[expose]
def Interval1D.empty : Interval1D :=
  ⟨.openGt 0, .openLt 0⟩

/-- Membership in `Interval1D.univ`. -/
@[simp]
theorem Interval1D.mem_univ (x : ℝ) : Interval1D.univ.mem x := ⟨trivial, trivial⟩

/-- Non-membership in `Interval1D.empty`. -/
@[simp]
theorem Interval1D.not_mem_empty (x : ℝ) : ¬ Interval1D.empty.mem x := by
  rintro ⟨h1, h2⟩
  simp only [Interval1D.empty, LowerBound1D.sat, UpperBound1D.sat] at h1 h2
  linarith

/-- The 1D ply `Δ(x)` of a list of 1D intervals at a point `x ∈ ℝ`. -/
noncomputable def ply1D (Is : List Interval1D) (x : ℝ) : ℕ :=
  (Is.filter (fun I ↦ decProp (I.mem x))).length

/-- 1D ply of an empty interval list is zero. -/
@[simp]
theorem ply1D_nil (x : ℝ) : ply1D [] x = 0 := by
  simp [ply1D]

/-- 1D ply adds `1` if `x ∈ I` and `0` otherwise. -/
@[simp]
theorem ply1D_cons (I : Interval1D) (Is : List Interval1D) (x : ℝ) :
    ply1D (I :: Is) x = (if decProp (I.mem x) then 1 else 0) + ply1D Is x := by
  unfold ply1D
  rw [List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

/-- 1D ply is additive over list concatenation. -/
@[simp]
theorem ply1D_append (Is₁ Is₂ : List Interval1D) (x : ℝ) :
    ply1D (Is₁ ++ Is₂) x = ply1D Is₁ x + ply1D Is₂ x := by
  simp [ply1D, List.filter_append]

/-- Extracts all finite endpoint coordinates of a list of 1D intervals in `O(m)` ticks. -/
def extractEndpoints1DM : List Interval1D → TimeM ℕ (List ℝ)
  | [] => pure []
  | I :: rest => do
    tick1
    let tail ← extractEndpoints1DM rest
    let tail1 := match I.hi with
      | .posInf => tail
      | .openLt b => b :: tail
      | .closedLe b => b :: tail
    let tail2 := match I.lo with
      | .negInf => tail1
      | .openGt a => a :: tail1
      | .closedGe a => a :: tail1
    pure tail2

/-- Time bound of `extractEndpoints1DM`. -/
theorem time_extractEndpoints1DM (Is : List Interval1D) :
    (extractEndpoints1DM Is).time = Is.length := by
  induction Is with
  | nil => simp [extractEndpoints1DM]
  | cons I rest ih =>
    simp only [extractEndpoints1DM, TimeM.time_bind, time_tick1, TimeM.time_pure,
      add_zero, List.length_cons, ih]
    omega

/-- Length bound of `extractEndpoints1DM`. -/
theorem length_extractEndpoints1DM_le (Is : List Interval1D) :
    (extractEndpoints1DM Is).ret.length ≤ 2 * Is.length := by
  induction Is with
  | nil => simp [extractEndpoints1DM]
  | cons I rest ih =>
    simp only [extractEndpoints1DM, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
    cases I.lo <;> cases I.hi <;> simp only [List.length_cons] <;> omega

/-- Every finite lower endpoint of `I ∈ Is` appears in `(extractEndpoints1DM Is).ret`. -/
theorem mem_extractEndpoints1DM_of_lo {Is : List Interval1D} {I : Interval1D} (hI : I ∈ Is)
    {a : ℝ} (hlo : I.lo = .openGt a ∨ I.lo = .closedGe a) :
    a ∈ (extractEndpoints1DM Is).ret := by
  induction Is with
  | nil => simp at hI
  | cons J rest ih =>
    simp only [extractEndpoints1DM, TimeM.ret_bind, TimeM.ret_pure]
    rcases List.mem_cons.mp hI with rfl | hmem
    · rcases hlo with h | h <;> simp [h]
    · have hrec := ih hmem
      cases J.lo <;> cases J.hi <;> simp [hrec]

/-- Every finite upper endpoint of `I ∈ Is` appears in `(extractEndpoints1DM Is).ret`. -/
theorem mem_extractEndpoints1DM_of_hi {Is : List Interval1D} {I : Interval1D} (hI : I ∈ Is)
    {b : ℝ} (hhi : I.hi = .openLt b ∨ I.hi = .closedLe b) :
    b ∈ (extractEndpoints1DM Is).ret := by
  induction Is with
  | nil => simp at hI
  | cons J rest ih =>
    simp only [extractEndpoints1DM, TimeM.ret_bind, TimeM.ret_pure]
    rcases List.mem_cons.mp hI with rfl | hmem
    · rcases hhi with h | h <;> cases I.lo <;> simp [h]
    · have hrec := ih hmem
      cases J.lo <;> cases J.hi <;> simp [hrec]

/-- Deduplicates a non-decreasing list of reals in linear `O(n)` time, producing a strictly
increasing list with the same elements. -/
noncomputable def dedupSortedM : List ℝ → TimeM ℕ (List ℝ)
  | [] => pure []
  | [x] => do tick1; pure [x]
  | x :: y :: rest => do
    tick1
    let tail ← dedupSortedM (y :: rest)
    if decProp (x = y) then pure tail else pure (x :: tail)

/-- Time bound of `dedupSortedM`. -/
theorem time_dedupSortedM_le (xs : List ℝ) : (dedupSortedM xs).time ≤ xs.length := by
  fun_induction dedupSortedM xs with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih =>
    simp only [TimeM.time_bind, time_tick1, List.length_cons] at ih ⊢
    split_ifs <;> simp only [TimeM.time_pure, add_zero] <;> omega

/-- Length bound of `dedupSortedM`. -/
theorem length_dedupSortedM_le (xs : List ℝ) : (dedupSortedM xs).ret.length ≤ xs.length := by
  fun_induction dedupSortedM xs with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih =>
    simp only [TimeM.ret_bind] at ih ⊢
    split_ifs <;> simp only [TimeM.ret_pure, List.length_cons] at ih ⊢ <;> omega

/-- Membership preservation of `dedupSortedM`. -/
theorem mem_dedupSortedM_iff (xs : List ℝ) (z : ℝ) :
    z ∈ (dedupSortedM xs).ret ↔ z ∈ xs := by
  fun_induction dedupSortedM xs with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih =>
    simp only [TimeM.ret_bind]
    split_ifs with h
    · rw [decProp_eq_true] at h
      simp only [TimeM.ret_pure, ih, List.mem_cons, h]
      tauto
    · simp only [TimeM.ret_pure, List.mem_cons, ih]

/-- `dedupSortedM` on a non-decreasing list produces a strictly increasing list. -/
theorem dedupSortedM_pairwise_lt {xs : List ℝ} (hsort : xs.Pairwise (· ≤ ·)) :
    (dedupSortedM xs).ret.Pairwise (· < ·) := by
  fun_induction dedupSortedM xs with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih =>
    have htail_sort : (y :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hih := ih htail_sort
    simp only [TimeM.ret_bind]
    split_ifs with h
    · simpa [TimeM.ret_pure] using hih
    · simp only [decProp_eq_true] at h
      simp only [TimeM.ret_pure, List.pairwise_cons]
      refine ⟨?_, hih⟩
      intro z hz
      rw [mem_dedupSortedM_iff] at hz
      have hxy : x ≤ y := (List.pairwise_cons.mp hsort).1 y (by simp)
      have hyz : y ≤ z := by
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact le_rfl
        · exact (List.pairwise_cons.mp htail_sort).1 z hzr
      exact lt_of_lt_of_le (lt_of_le_of_ne hxy h) hyz

/-! ### Elementary Coordinate Cells -/

/-- Representative real point of elementary cell `c ∈ {0, ..., 2 * xs.size}` induced by a
strictly increasing array `xs : Array ℝ`. -/
noncomputable def cellRep (xs : Array ℝ) (c : ℕ) : ℝ :=
  if h0 : xs.size = 0 then
    0
  else if c = 0 then
    xs[0]'(by omega) - 1
  else if c % 2 = 1 then
    let i := c / 2
    if hi : i < xs.size then xs[i] else xs[xs.size - 1]'(by omega) + 1
  else
    let i := c / 2 - 1
    if hi : i + 1 < xs.size then (xs[i]'(by omega) + xs[i + 1]) / 2
    else xs[xs.size - 1]'(by omega) + 1

/-- Strictly increasing array predicate. -/
def StrictSortedArr (xs : Array ℝ) : Prop :=
  ∀ i j (hi : i < xs.size) (hj : j < xs.size), i < j → xs[i] < xs[j]

/-- Converts a `Pairwise (· < ·)` list to a `StrictSortedArr`. -/
theorem strictSortedArr_toArray {xs : List ℝ} (h : xs.Pairwise (· < ·)) :
    StrictSortedArr xs.toArray := by
  intro i j hi hj hij
  have hi' : i < xs.length := by simpa using hi
  have hj' : j < xs.length := by simpa using hj
  simpa [List.getElem_toArray] using (List.pairwise_iff_getElem.mp h) i j hi' hj' hij

/-- Ordering of `cellRep xs c` relative to `xs[j]`: `cellRep xs c < xs[j] ↔ c < 2 * j + 1`. -/
theorem cellRep_lt_iff {xs : Array ℝ} (hxs : StrictSortedArr xs)
    {c j : ℕ} (hc : c ≤ 2 * xs.size) (hj : j < xs.size) :
    cellRep xs c < xs[j] ↔ c < 2 * j + 1 := by
  have hne : xs.size ≠ 0 := by omega
  unfold cellRep
  simp only [hne, ↓reduceDIte]
  by_cases hc0 : c = 0
  · subst hc0
    simp only [↓reduceIte, Nat.zero_lt_succ, iff_true]
    by_cases hj0 : j = 0
    · subst hj0; linarith
    · have h0j : xs[0]'(by omega) < xs[j] := hxs 0 j (by omega) hj (by omega)
      linarith
  · simp only [hc0, ↓reduceIte]
    by_cases hodd : c % 2 = 1
    · have hi : c / 2 < xs.size := by omega
      simp only [hodd, ↓reduceIte, hi, ↓reduceDIte]
      constructor
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (show j ≤ c / 2 by omega) with rfl | hltj
        · exact lt_irrefl _ hlt
        · exact not_lt_of_gt (hxs j (c / 2) hj hi hltj) hlt
      · intro hlt
        exact hxs (c / 2) j hi hj (by omega)
    · simp only [hodd, ↓reduceIte]
      by_cases hi : (c / 2 - 1) + 1 < xs.size
      · simp only [hi, ↓reduceDIte]
        constructor
        · intro hlt
          by_contra hge
          have h1 : xs[j] ≤ xs[c / 2 - 1]'(by omega) := by
            rcases eq_or_lt_of_le (show j ≤ c / 2 - 1 by omega) with rfl | hltj
            · exact le_rfl
            · exact le_of_lt (hxs j (c / 2 - 1) hj (by omega) hltj)
          have h2 : xs[c / 2 - 1]'(by omega) < xs[(c / 2 - 1) + 1] :=
            hxs (c / 2 - 1) ((c / 2 - 1) + 1) (by omega) hi (by omega)
          linarith
        · intro hlt
          have h1 : xs[(c / 2 - 1) + 1] ≤ xs[j] := by
            rcases eq_or_lt_of_le (show (c / 2 - 1) + 1 ≤ j by omega) with rfl | hltj
            · exact le_rfl
            · exact le_of_lt (hxs ((c / 2 - 1) + 1) j hi hj hltj)
          have h2 : xs[c / 2 - 1]'(by omega) < xs[(c / 2 - 1) + 1] :=
            hxs (c / 2 - 1) ((c / 2 - 1) + 1) (by omega) hi (by omega)
          linarith
      · simp only [hi, ↓reduceDIte]
        constructor
        · intro hlt
          have hle : xs[j] ≤ xs[xs.size - 1]'(by omega) := by
            rcases eq_or_lt_of_le (show j ≤ xs.size - 1 by omega) with rfl | hltj
            · exact le_rfl
            · exact le_of_lt (hxs j (xs.size - 1) hj (by omega) hltj)
          linarith
        · intro hlt; omega

/-- Equality of `cellRep xs c` with `xs[j]`: `cellRep xs c = xs[j] ↔ c = 2 * j + 1`. -/
theorem cellRep_eq_iff {xs : Array ℝ} (hxs : StrictSortedArr xs)
    {c j : ℕ} (hc : c ≤ 2 * xs.size) (hj : j < xs.size) :
    cellRep xs c = xs[j] ↔ c = 2 * j + 1 := by
  constructor
  · intro heq
    have hnotlt : ¬ cellRep xs c < xs[j] := by linarith
    rw [cellRep_lt_iff hxs hc hj] at hnotlt
    by_contra hne
    have hgt : 2 * j + 1 < c := by omega
    have hne0 : xs.size ≠ 0 := by omega
    have hc0 : c ≠ 0 := by omega
    unfold cellRep at heq
    simp only [hne0, ↓reduceDIte, hc0, ↓reduceIte] at heq
    by_cases hodd : c % 2 = 1
    · have hi : c / 2 < xs.size := by omega
      simp only [hodd, ↓reduceIte, hi, ↓reduceDIte] at heq
      have hlt := hxs j (c / 2) hj hi (by omega)
      linarith
    · simp only [hodd, ↓reduceIte] at heq
      by_cases hi : (c / 2 - 1) + 1 < xs.size
      · simp only [hi, ↓reduceDIte] at heq
        have h1 : xs[j] ≤ xs[c / 2 - 1]'(by omega) := by
          rcases eq_or_lt_of_le (show j ≤ c / 2 - 1 by omega) with rfl | hltj
          · exact le_rfl
          · exact le_of_lt (hxs j (c / 2 - 1) hj (by omega) hltj)
        have h2 : xs[c / 2 - 1]'(by omega) < xs[(c / 2 - 1) + 1] :=
          hxs (c / 2 - 1) ((c / 2 - 1) + 1) (by omega) hi (by omega)
        linarith
      · simp only [hi, ↓reduceDIte] at heq
        have hle : xs[j] ≤ xs[xs.size - 1]'(by omega) := by
          rcases eq_or_lt_of_le (show j ≤ xs.size - 1 by omega) with rfl | hltj
          · exact le_rfl
          · exact le_of_lt (hxs j (xs.size - 1) hj (by omega) hltj)
        linarith
  · intro heq
    subst heq
    have hne : xs.size ≠ 0 := by omega
    unfold cellRep
    simp only [hne, ↓reduceDIte, show 2 * j + 1 ≠ 0 by omega, ↓reduceIte,
      show (2 * j + 1) % 2 = 1 by omega]
    have hdiv : (2 * j + 1) / 2 = j := by omega
    simp [hdiv, hj]

/-- `cellRep xs c ≤ xs[j] ↔ c ≤ 2 * j + 1`. -/
theorem cellRep_le_iff {xs : Array ℝ} (hxs : StrictSortedArr xs)
    {c j : ℕ} (hc : c ≤ 2 * xs.size) (hj : j < xs.size) :
    cellRep xs c ≤ xs[j] ↔ c ≤ 2 * j + 1 := by
  rw [le_iff_lt_or_eq, cellRep_lt_iff hxs hc hj, cellRep_eq_iff hxs hc hj]
  omega

/-- `xs[j] < cellRep xs c ↔ 2 * j + 1 < c`. -/
theorem lt_cellRep_iff {xs : Array ℝ} (hxs : StrictSortedArr xs)
    {c j : ℕ} (hc : c ≤ 2 * xs.size) (hj : j < xs.size) :
    xs[j] < cellRep xs c ↔ 2 * j + 1 < c := by
  rw [← not_le, cellRep_le_iff hxs hc hj]
  omega

/-- `xs[j] ≤ cellRep xs c ↔ 2 * j + 1 ≤ c`. -/
theorem le_cellRep_iff {xs : Array ℝ} (hxs : StrictSortedArr xs)
    {c j : ℕ} (hc : c ≤ 2 * xs.size) (hj : j < xs.size) :
    xs[j] ≤ cellRep xs c ↔ 2 * j + 1 ≤ c := by
  rw [← not_lt, cellRep_lt_iff hxs hc hj]
  omega

/-- Every real `x : ℝ` falls into an elementary cell `c ≤ 2 * xs.size` having the exact same
strict/non-strict ordering against every entry of `xs` as `cellRep xs c`. -/
theorem exists_cell_equiv (xs : Array ℝ) (hxs : StrictSortedArr xs) (x : ℝ) :
    ∃ c ≤ 2 * xs.size, ∀ j (hj : j < xs.size),
      (x < xs[j] ↔ cellRep xs c < xs[j]) ∧ (x = xs[j] ↔ cellRep xs c = xs[j]) := by
  by_cases h0 : xs.size = 0
  · exact ⟨0, by omega, fun j hj ↦ by omega⟩
  · let k := Cslib.Algorithms.Lean.lowerBound
      (fun m ↦ if hm : m < xs.size then decProp (xs[m] < x) else false) 0 xs.size
    have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < xs.size →
        (if hm' : m' < xs.size then decProp (xs[m'] < x) else false) = true →
        (if hm : m < xs.size then decProp (xs[m] < x) else false) = true := by
      intro m m' _ hmm' hm' ht
      have hm : m < xs.size := by omega
      simp only [hm', ↓reduceDIte, decProp_eq_true] at ht
      simp only [hm, ↓reduceDIte, decProp_eq_true]
      rcases eq_or_lt_of_le hmm' with rfl | hlt
      · exact ht
      · exact lt_trans (hxs m m' hm hm' hlt) ht
    have hspec := Cslib.Algorithms.Lean.lowerBound_spec
      (fun m ↦ if hm : m < xs.size then decProp (xs[m] < x) else false) hmono
    have hk_le : k ≤ xs.size := by simpa [k] using hspec.2.1
    have hlt_left : ∀ m < k, ∀ (hm : m < xs.size), xs[m] < x := by
      intro m hmk hm
      have h := hspec.2.2.1 m (Nat.zero_le m) hmk
      simpa [hm] using h
    have hge_right : ∀ m, k ≤ m → ∀ (hm : m < xs.size), x ≤ xs[m] := by
      intro m hkm hm
      have h := hspec.2.2.2 m hkm hm
      simp only [hm, ↓reduceDIte, decProp_eq_false, not_lt] at h
      exact h
    by_cases hk : k < xs.size
    · by_cases heq : x = xs[k]
      · refine ⟨2 * k + 1, by omega, fun j hj ↦ ?_⟩
        rw [cellRep_lt_iff hxs (by omega) hj, cellRep_eq_iff hxs (by omega) hj, heq]
        constructor
        · constructor
          · intro hlt
            by_contra hge
            rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | hjk
            · exact lt_irrefl _ hlt
            · exact not_lt_of_gt (hxs j k hj hk hjk) hlt
          · intro hlt; exact hxs k j hk hj (by omega)
        · constructor
          · intro heqj
            have hkj : k = j := by
              rcases lt_trichotomy k j with h1 | h1 | h1
              · exfalso; exact ne_of_lt (hxs k j hk hj h1) heqj
              · exact h1
              · exfalso; exact ne_of_gt (hxs j k hj hk h1) heqj
            omega
          · intro heqj
            have hkj : k = j := by omega
            subst hkj; rfl
      · have hlt_xk : x < xs[k] := lt_of_le_of_ne (hge_right k le_rfl hk) heq
        refine ⟨2 * k, by omega, fun j hj ↦ ?_⟩
        rw [cellRep_lt_iff hxs (by omega) hj, cellRep_eq_iff hxs (by omega) hj]
        constructor
        · constructor
          · intro hlt
            by_contra hge
            exact not_lt_of_gt (hlt_left j (by omega) hj) hlt
          · intro hlt
            rcases eq_or_lt_of_le (show k ≤ j by omega) with rfl | hltj
            · exact hlt_xk
            · exact lt_trans hlt_xk (hxs k j hk hj hltj)
        · constructor
          · intro heqj
            by_cases hjk : j < k
            · exfalso; exact ne_of_gt (hlt_left j hjk hj) heqj
            · rcases eq_or_lt_of_le (show k ≤ j by omega) with rfl | hltj
              · exact absurd heqj heq
              · exfalso; exact ne_of_lt (lt_trans hlt_xk (hxs k j hk hj hltj)) heqj
          · intro h; omega
    · refine ⟨2 * xs.size, le_rfl, fun j hj ↦ ?_⟩
      rw [cellRep_lt_iff hxs le_rfl hj, cellRep_eq_iff hxs le_rfl hj]
      have hgt : xs[j] < x := hlt_left j (by omega) hj
      constructor
      · constructor
        · intro hlt; exfalso; linarith
        · intro h; omega
      · constructor
        · intro heqj; exfalso; linarith
        · intro h; omega

/-- Binary search index for a lower endpoint of an interval. -/
noncomputable def loCellM (xs : Array ℝ) : LowerBound1D → TimeM ℕ ℕ
  | .negInf => pure 0
  | .openGt a => do
    let j ← binarySearchM (fun m ↦ if hm : m < xs.size then decProp (xs[m] < a) else false)
      0 xs.size
    pure (2 * j + 2)
  | .closedGe a => do
    let j ← binarySearchM (fun m ↦ if hm : m < xs.size then decProp (xs[m] < a) else false)
      0 xs.size
    pure (2 * j + 1)

/-- Binary search index for an upper endpoint of an interval. -/
noncomputable def hiCellM (xs : Array ℝ) : UpperBound1D → TimeM ℕ ℕ
  | .posInf => pure (2 * xs.size)
  | .openLt b => do
    let j ← binarySearchM (fun m ↦ if hm : m < xs.size then decProp (xs[m] < b) else false)
      0 xs.size
    pure (2 * j)
  | .closedLe b => do
    let j ← binarySearchM (fun m ↦ if hm : m < xs.size then decProp (xs[m] < b) else false)
      0 xs.size
    pure (2 * j + 1)

/-- Maps a 1D interval `I` whose finite endpoints appear in `xs` to its exact inclusive
elementary cell range `(l, r)` in `O(log (xs.size + 1))` time. -/
noncomputable def intervalCellRangeM (xs : Array ℝ) (I : Interval1D) : TimeM ℕ (ℕ × ℕ) := do
  let l ← loCellM xs I.lo
  let r ← hiCellM xs I.hi
  pure (l, r)

private lemma binarySearch_find_eq {xs : Array ℝ} (hxs : StrictSortedArr xs)
    {a : ℝ} (ha : a ∈ xs.toList) :
    let idx := (binarySearchM
      (fun m ↦ if hm : m < xs.size then decProp (xs[m] < a) else false) 0 xs.size).ret
    ∃ (hidx : idx < xs.size), xs[idx]'hidx = a := by
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < xs.size →
      (if hm' : m' < xs.size then decProp (xs[m'] < a) else false) = true →
      (if hm : m < xs.size then decProp (xs[m] < a) else false) = true := by
    intro m m' _ hmm' hm' ht
    have hm : m < xs.size := by omega
    simp only [hm', ↓reduceDIte, decProp_eq_true] at ht
    simp only [hm, ↓reduceDIte, decProp_eq_true]
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact ht
    · exact lt_trans (hxs m m' hm hm' hlt) ht
  have hspec := binarySearchM_spec
    (fun m ↦ if hm : m < xs.size then decProp (xs[m] < a) else false) hmono
  dsimp only at hspec ⊢
  set idx := (binarySearchM
    (fun m ↦ if hm : m < xs.size then decProp (xs[m] < a) else false) 0 xs.size).ret
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at ha
  rcases ha with ⟨j, hj, hja⟩
  have hidx_le : idx ≤ j := by
    by_contra hgt
    have hlt := hspec.2.2.1 j (Nat.zero_le j) (by omega)
    simp only [hj, ↓reduceDIte, decProp_eq_true] at hlt
    linarith
  have hidx_lt : idx < xs.size := by omega
  refine ⟨hidx_lt, ?_⟩
  have hge : a ≤ xs[idx]'hidx_lt := by
    have hf := hspec.2.2.2 idx le_rfl hidx_lt
    simp only [hidx_lt, ↓reduceDIte, decProp_eq_false, not_lt] at hf
    exact hf
  rcases eq_or_lt_of_le hidx_le with rfl | hlt
  · exact hja
  · have hlt2 := hxs idx j hidx_lt hj hlt
    linarith

/-- Correctness of `intervalCellRangeM`: for every elementary cell `c ≤ 2 * xs.size`,
`I.mem (cellRep xs c) ↔ l ≤ c ∧ c ≤ r`. -/
theorem intervalCellRangeM_spec {xs : Array ℝ} (hxs : StrictSortedArr xs) (I : Interval1D)
    (hlo : ∀ a, I.lo = .openGt a ∨ I.lo = .closedGe a → a ∈ xs.toList)
    (hhi : ∀ b, I.hi = .openLt b ∨ I.hi = .closedLe b → b ∈ xs.toList) :
    let lr := (intervalCellRangeM xs I).ret
    ∀ c ≤ 2 * xs.size, I.mem (cellRep xs c) ↔ lr.1 ≤ c ∧ c ≤ lr.2 := by
  intro lr c hc
  have hL : I.lo.sat (cellRep xs c) ↔ (loCellM xs I.lo).ret ≤ c := by
    cases h : I.lo with
    | negInf => simp [loCellM, LowerBound1D.sat]
    | openGt a =>
      obtain ⟨hidx, hxa⟩ := binarySearch_find_eq hxs (hlo a (Or.inl h))
      simp only [loCellM, LowerBound1D.sat, TimeM.ret_bind, TimeM.ret_pure]
      set j := (binarySearchM
        (fun m ↦ if hm : m < xs.size then decProp (xs[m] < a) else false) 0 xs.size).ret
      rw [← hxa, lt_cellRep_iff hxs hc hidx]
      constructor <;> intro h1 <;> omega
    | closedGe a =>
      obtain ⟨hidx, hxa⟩ := binarySearch_find_eq hxs (hlo a (Or.inr h))
      simp only [loCellM, LowerBound1D.sat, TimeM.ret_bind, TimeM.ret_pure]
      set j := (binarySearchM
        (fun m ↦ if hm : m < xs.size then decProp (xs[m] < a) else false) 0 xs.size).ret
      rw [← hxa, le_cellRep_iff hxs hc hidx]
  have hR : I.hi.sat (cellRep xs c) ↔ c ≤ (hiCellM xs I.hi).ret := by
    cases h : I.hi with
    | posInf => simp [hiCellM, UpperBound1D.sat, hc]
    | openLt b =>
      obtain ⟨hidx, hxb⟩ := binarySearch_find_eq hxs (hhi b (Or.inl h))
      simp only [hiCellM, UpperBound1D.sat, TimeM.ret_bind, TimeM.ret_pure]
      set j := (binarySearchM
        (fun m ↦ if hm : m < xs.size then decProp (xs[m] < b) else false) 0 xs.size).ret
      rw [← hxb, cellRep_lt_iff hxs hc hidx]
      constructor <;> intro h1 <;> omega
    | closedLe b =>
      obtain ⟨hidx, hxb⟩ := binarySearch_find_eq hxs (hhi b (Or.inr h))
      simp only [hiCellM, UpperBound1D.sat, TimeM.ret_bind, TimeM.ret_pure]
      set j := (binarySearchM
        (fun m ↦ if hm : m < xs.size then decProp (xs[m] < b) else false) 0 xs.size).ret
      rw [← hxb, cellRep_le_iff hxs hc hidx]
  have hpair : lr = ((loCellM xs I.lo).ret, (hiCellM xs I.hi).ret) := by
    simp [lr, intervalCellRangeM]
  rw [hpair]
  exact and_congr hL hR

/-- Upper bound `lr.2 ≤ 2 * xs.size` for `intervalCellRangeM`. -/
theorem intervalCellRangeM_snd_le {xs : Array ℝ} (hxs : StrictSortedArr xs) (I : Interval1D)
    (hhi : ∀ b, I.hi = .openLt b ∨ I.hi = .closedLe b → b ∈ xs.toList) :
    (intervalCellRangeM xs I).ret.2 ≤ 2 * xs.size := by
  simp only [intervalCellRangeM, TimeM.ret_bind, TimeM.ret_pure]
  cases h : I.hi with
  | posInf => simp [hiCellM]
  | openLt b =>
    obtain ⟨hidx, _⟩ := binarySearch_find_eq hxs (hhi b (Or.inl h))
    simp only [hiCellM, TimeM.ret_bind, TimeM.ret_pure]
    omega
  | closedLe b =>
    obtain ⟨hidx, _⟩ := binarySearch_find_eq hxs (hhi b (Or.inr h))
    simp only [hiCellM, TimeM.ret_bind, TimeM.ret_pure]
    omega

/-- Time bound of `intervalCellRangeM`: at most `2 * Nat.log 2 xs.size + 2` ticks. -/
theorem intervalCellRangeM_time_le (xs : Array ℝ) (I : Interval1D) :
    (intervalCellRangeM xs I).time ≤ 2 * Nat.log 2 xs.size + 2 := by
  simp only [intervalCellRangeM, TimeM.time_bind, TimeM.time_pure, add_zero]
  have h1 : (loCellM xs I.lo).time ≤ Nat.log 2 xs.size + 1 := by
    cases I.lo with
    | negInf => simp [loCellM]
    | openGt a =>
      simp only [loCellM, TimeM.time_bind, TimeM.time_pure, add_zero]
      simpa using binarySearchM_time_le
        (fun m ↦ if hm : m < xs.size then decProp (xs[m] < a) else false) 0 xs.size
    | closedGe a =>
      simp only [loCellM, TimeM.time_bind, TimeM.time_pure, add_zero]
      simpa using binarySearchM_time_le
        (fun m ↦ if hm : m < xs.size then decProp (xs[m] < a) else false) 0 xs.size
  have h2 : (hiCellM xs I.hi).time ≤ Nat.log 2 xs.size + 1 := by
    cases I.hi with
    | posInf => simp [hiCellM]
    | openLt b =>
      simp only [hiCellM, TimeM.time_bind, TimeM.time_pure, add_zero]
      simpa using binarySearchM_time_le
        (fun m ↦ if hm : m < xs.size then decProp (xs[m] < b) else false) 0 xs.size
    | closedLe b =>
      simp only [hiCellM, TimeM.time_bind, TimeM.time_pure, add_zero]
      simpa using binarySearchM_time_le
        (fun m ↦ if hm : m < xs.size then decProp (xs[m] < b) else false) 0 xs.size
  omega

/-! ### Exact `O(m log m)` 1D Minimum & Maximum Ply Sweep -/

/-- Result of the 1D ply sweep, returning both a minimum-ply point and a maximum-ply point
together with their exact ply values. -/
@[ext]
structure Ply1DResult where
  /-- Point in `ℝ` attaining minimum ply. -/
  minPoint : ℝ
  /-- Minimum ply attained at `minPoint`. -/
  minPly : ℕ
  /-- Point in `ℝ` attaining maximum ply. -/
  maxPoint : ℝ
  /-- Maximum ply attained at `maxPoint`. -/
  maxPly : ℕ

private noncomputable def accumulateDiffM (xs : Array ℝ) :
    List Interval1D → Array ℤ → TimeM ℕ (Array ℤ)
  | [], diff => pure diff
  | I :: rest, diff => do
    let lr ← intervalCellRangeM xs I
    if hlr : lr.1 ≤ lr.2 ∧ lr.2 ≤ 2 * xs.size ∧ 2 * xs.size + 2 ≤ diff.size then
      tick1
      let v1 := diff[lr.1]'(by omega)
      tick1
      let diff1 := diff.setIfInBounds lr.1 (v1 + 1)
      tick1
      let v2 := diff1[lr.2 + 1]'(by simp [diff1]; omega)
      tick1
      let diff2 := diff1.setIfInBounds (lr.2 + 1) (v2 - 1)
      accumulateDiffM xs rest diff2
    else
      accumulateDiffM xs rest diff

private lemma size_accumulateDiffM (xs : Array ℝ) (Is : List Interval1D) (diff : Array ℤ) :
    (accumulateDiffM xs Is diff).ret.size = diff.size := by
  induction Is generalizing diff with
  | nil => simp [accumulateDiffM]
  | cons I rest ih =>
    simp only [accumulateDiffM, TimeM.ret_bind]
    split_ifs
    · simp only [TimeM.ret_bind]
      rw [ih]; simp
    · exact ih diff

private lemma time_accumulateDiffM_le (xs : Array ℝ) (Is : List Interval1D) (diff : Array ℤ) :
    (accumulateDiffM xs Is diff).time ≤ Is.length * (2 * Nat.log 2 xs.size + 6) := by
  induction Is generalizing diff with
  | nil => simp [accumulateDiffM]
  | cons I rest ih =>
    simp only [accumulateDiffM, TimeM.time_bind, List.length_cons]
    have h1 := intervalCellRangeM_time_le xs I
    split_ifs with hlr
    · simp only [TimeM.time_bind, time_tick1]
      set lr := (intervalCellRangeM xs I).ret
      let diff1 := diff.setIfInBounds lr.1 (diff[lr.1]'(by omega) + 1)
      let diff2 := diff1.setIfInBounds (lr.2 + 1) (diff1[lr.2 + 1]'(by simp [diff1]; omega) - 1)
      have h2 := ih diff2
      nlinarith
    · have h2 := ih diff
      nlinarith

private def diffPrefixSum (diff : Array ℤ) (c : ℕ) : ℤ :=
  (List.range (c + 1)).foldl (fun acc j ↦ acc + diff.getD j 0) 0

private lemma diffPrefixSum_zero (diff : Array ℤ) :
    diffPrefixSum diff 0 = diff.getD 0 0 := by
  simp [diffPrefixSum]

private lemma diffPrefixSum_succ (diff : Array ℤ) (c : ℕ) :
    diffPrefixSum diff (c + 1) = diffPrefixSum diff c + diff.getD (c + 1) 0 := by
  simp [diffPrefixSum, List.range_succ, List.foldl_append]

private lemma diffPrefixSum_set_add (diff : Array ℤ) {idx : ℕ} (hidx : idx < diff.size)
    (δ : ℤ) (c : ℕ) :
    diffPrefixSum (diff.setIfInBounds idx (diff[idx] + δ)) c =
      diffPrefixSum diff c + if idx ≤ c then δ else 0 := by
  induction c with
  | zero =>
    simp only [diffPrefixSum_zero, Array.getD_eq_getD_getElem?]
    by_cases h0 : idx = 0
    · subst h0
      simp [hidx]
    · simp [h0]
  | succ c ih =>
    rw [diffPrefixSum_succ, diffPrefixSum_succ, ih]
    have hget : (diff.setIfInBounds idx (diff[idx] + δ)).getD (c + 1) 0 =
        diff.getD (c + 1) 0 + if idx = c + 1 then δ else 0 := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases heq : idx = c + 1
      · subst heq
        simp [hidx]
      · simp [heq]
    rw [hget]
    by_cases h1 : idx ≤ c <;> by_cases h2 : idx = c + 1 <;>
      by_cases h3 : idx ≤ c + 1 <;> simp [h1, h2, h3] <;> omega

private lemma diffPrefixSum_accumulateDiffM {xs : Array ℝ} (hxs : StrictSortedArr xs)
    (Is : List Interval1D)
    (hlo : ∀ I ∈ Is, ∀ a, I.lo = .openGt a ∨ I.lo = .closedGe a → a ∈ xs.toList)
    (hhi : ∀ I ∈ Is, ∀ b, I.hi = .openLt b ∨ I.hi = .closedLe b → b ∈ xs.toList)
    (diff : Array ℤ) (hsz : 2 * xs.size + 2 ≤ diff.size)
    {c : ℕ} (hc : c ≤ 2 * xs.size) :
    diffPrefixSum (accumulateDiffM xs Is diff).ret c =
      diffPrefixSum diff c + (ply1D Is (cellRep xs c) : ℤ) := by
  induction Is generalizing diff with
  | nil => simp [accumulateDiffM, ply1D]
  | cons I rest ih =>
    have hI_lo : ∀ a, I.lo = .openGt a ∨ I.lo = .closedGe a → a ∈ xs.toList :=
      hlo I (by simp)
    have hI_hi : ∀ b, I.hi = .openLt b ∨ I.hi = .closedLe b → b ∈ xs.toList :=
      hhi I (by simp)
    have hrest_lo : ∀ J ∈ rest, ∀ a, J.lo = .openGt a ∨ J.lo = .closedGe a → a ∈ xs.toList :=
      fun J hJ ↦ hlo J (by simp [hJ])
    have hrest_hi : ∀ J ∈ rest, ∀ b, J.hi = .openLt b ∨ J.hi = .closedLe b → b ∈ xs.toList :=
      fun J hJ ↦ hhi J (by simp [hJ])
    have hspec := intervalCellRangeM_spec hxs I hI_lo hI_hi c hc
    have hr_le := intervalCellRangeM_snd_le hxs I hI_hi
    simp only [accumulateDiffM, TimeM.ret_bind]
    set lr := (intervalCellRangeM xs I).ret
    by_cases hlr : lr.1 ≤ lr.2
    · simp only [hlr, hr_le, hsz, and_self, ↓reduceDIte, TimeM.ret_bind]
      set diff1 := diff.setIfInBounds lr.1 (diff[lr.1]'(by omega) + 1)
      set diff2 := diff1.setIfInBounds (lr.2 + 1) (diff1[lr.2 + 1]'(by simp [diff1]; omega) - 1)
      have hsz2 : 2 * xs.size + 2 ≤ diff2.size := by simp [diff2, diff1]; omega
      rw [ih hrest_lo hrest_hi diff2 hsz2]
      have hstep2 : diffPrefixSum diff2 c =
          diffPrefixSum diff1 c + if lr.2 + 1 ≤ c then -1 else 0 := by
        simpa [diff2, sub_eq_add_neg] using
          diffPrefixSum_set_add diff1 (idx := lr.2 + 1) (by simp [diff1]; omega) (-1) c
      have hstep1 : diffPrefixSum diff1 c =
          diffPrefixSum diff c + if lr.1 ≤ c then 1 else 0 := by
        simpa [diff1] using diffPrefixSum_set_add diff (idx := lr.1) (by omega) 1 c
      rw [hstep2, hstep1]
      have hply : (ply1D (I :: rest) (cellRep xs c) : ℤ) =
          (if lr.1 ≤ c ∧ c ≤ lr.2 then (1 : ℤ) else 0) + (ply1D rest (cellRep xs c) : ℤ) := by
        unfold ply1D
        rw [List.filter_cons]
        by_cases hm : I.mem (cellRep xs c)
        · have hm' : lr.1 ≤ c ∧ c ≤ lr.2 := hspec.mp hm
          simp [hm, hm']
          omega
        · have hm' : ¬ (lr.1 ≤ c ∧ c ≤ lr.2) := fun h ↦ hm (hspec.mpr h)
          simp [hm, hm']
      rw [hply]
      by_cases h1 : lr.1 ≤ c <;> by_cases h2 : lr.2 + 1 ≤ c <;>
        simp [h1, h2, show c ≤ lr.2 ↔ ¬ (lr.2 + 1 ≤ c) by omega] <;> omega
    · have hcond : ¬ (lr.1 ≤ lr.2 ∧ lr.2 ≤ 2 * xs.size ∧ 2 * xs.size + 2 ≤ diff.size) := by
        intro h; exact hlr h.1
      simp only [hcond, ↓reduceDIte]
      rw [ih hrest_lo hrest_hi diff hsz]
      have hnotmem : ¬ I.mem (cellRep xs c) := by
        intro hm
        have := hspec.mp hm
        omega
      have hply : ply1D (I :: rest) (cellRep xs c) = ply1D rest (cellRep xs c) := by
        simp [ply1D, hnotmem]
      rw [hply]

private def scanDiffM (diff : Array ℤ) (limit : ℕ) (hlim : limit < diff.size)
    (c : ℕ) (cur : ℤ) (minC : ℕ) (minV : ℤ) (maxC : ℕ) (maxV : ℤ) :
    TimeM ℕ (ℕ × ℤ × ℕ × ℤ) :=
  if h : c ≤ limit then
    let cur' := cur + diff[c]'(by omega)
    let minC' := if cur' < minV then c else minC
    let minV' := if cur' < minV then cur' else minV
    let maxC' := if maxV < cur' then c else maxC
    let maxV' := if maxV < cur' then cur' else maxV
    do
      tick1
      scanDiffM diff limit hlim (c + 1) cur' minC' minV' maxC' maxV'
  else
    pure (minC, minV, maxC, maxV)
termination_by limit + 1 - c
decreasing_by omega

private lemma time_scanDiffM_le (diff : Array ℤ) (limit : ℕ) (hlim : limit < diff.size)
    (c : ℕ) (cur : ℤ) (minC : ℕ) (minV : ℤ) (maxC : ℕ) (maxV : ℤ) :
    (scanDiffM diff limit hlim c cur minC minV maxC maxV).time ≤ limit + 1 - c := by
  fun_induction scanDiffM diff limit hlim c cur minC minV maxC maxV with
  | case1 c cur minC minV maxC maxV h cur' minC' minV' maxC' maxV' ih =>
    simp only [TimeM.time_bind, time_tick1]
    omega
  | case2 c cur minC minV maxC maxV h =>
    simp

private lemma scanDiffM_inv (diff : Array ℤ) (limit : ℕ) (hlim : limit < diff.size)
    (c : ℕ) (cur : ℤ) (minC : ℕ) (minV : ℤ) (maxC : ℕ) (maxV : ℤ)
    (hcur : c = 0 ∧ cur = 0 ∨ 0 < c ∧ cur = diffPrefixSum diff (c - 1))
    (hminC : minC ≤ limit) (hminV : minV = diffPrefixSum diff minC)
    (hmaxC : maxC ≤ limit) (hmaxV : maxV = diffPrefixSum diff maxC)
    (hmin_all : ∀ j < c, minV ≤ diffPrefixSum diff j)
    (hmax_all : ∀ j < c, diffPrefixSum diff j ≤ maxV) :
    let res := (scanDiffM diff limit hlim c cur minC minV maxC maxV).ret
    res.1 ≤ limit ∧ res.2.1 = diffPrefixSum diff res.1 ∧
      res.2.2.1 ≤ limit ∧ res.2.2.2 = diffPrefixSum diff res.2.2.1 ∧
      (∀ j ≤ limit, res.2.1 ≤ diffPrefixSum diff j) ∧
      (∀ j ≤ limit, diffPrefixSum diff j ≤ res.2.2.2) := by
  fun_induction scanDiffM diff limit hlim c cur minC minV maxC maxV with
  | case1 c cur minC minV maxC maxV h cur' minC' minV' maxC' maxV' ih =>
    simp only [TimeM.ret_bind]
    have hd : diff[c]'(by omega) = diff.getD c 0 := by
      simp [Array.getD_eq_getD_getElem?, show c < diff.size by omega]
    have hcur' : cur' = diffPrefixSum diff c := by
      dsimp only [cur']
      rw [hd]
      rcases hcur with ⟨rfl, rfl⟩ | ⟨hcpos, hprev⟩
      · simp [diffPrefixSum_zero]
      · have hsucc := diffPrefixSum_succ diff (c - 1)
        have hcm : c - 1 + 1 = c := by omega
        rw [hcm] at hsucc
        linarith
    have hminC' : minC' ≤ limit := by dsimp only [minC']; split_ifs <;> omega
    have hminV' : minV' = diffPrefixSum diff minC' := by
      dsimp only [minC', minV']; split_ifs <;> assumption
    have hmaxC' : maxC' ≤ limit := by dsimp only [maxC']; split_ifs <;> omega
    have hmaxV' : maxV' = diffPrefixSum diff maxC' := by
      dsimp only [maxC', maxV']; split_ifs <;> assumption
    have hmin_all' : ∀ j < c + 1, minV' ≤ diffPrefixSum diff j := by
      intro j hj
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · dsimp only [minV']; rw [← hcur']; split_ifs with hlt2
        · exact le_rfl
        · linarith
      · have hprev := hmin_all j hlt
        dsimp only [minV']; split_ifs with hlt2
        · linarith
        · exact hprev
    have hmax_all' : ∀ j < c + 1, diffPrefixSum diff j ≤ maxV' := by
      intro j hj
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · dsimp only [maxV']; rw [← hcur']; split_ifs with hlt2
        · exact le_rfl
        · linarith
      · have hprev := hmax_all j hlt
        dsimp only [maxV']; split_ifs with hlt2
        · linarith
        · exact hprev
    exact ih (Or.inr ⟨by omega, by simpa using hcur'⟩) hminC' hminV' hmaxC' hmaxV' hmin_all'
      hmax_all'
  | case2 c cur minC minV maxC maxV h =>
    simp only [TimeM.ret_pure]
    refine ⟨hminC, hminV, hmaxC, hmaxV, ?_, ?_⟩
    · intro j hj; exact hmin_all j (by omega)
    · intro j hj; exact hmax_all j (by omega)

/-- Exact `O(m log m)` sweep algorithm in `TimeM ℕ` computing both a minimum-ply point and a
maximum-ply point for an arbitrary list of 1D intervals `Is`. -/
noncomputable def ply1DSweepM (Is : List Interval1D) : TimeM ℕ Ply1DResult := do
  let raw ← extractEndpoints1DM Is
  let sorted ← sortByKeyM id raw
  let dedup ← dedupSortedM sorted
  let xs := dedup.toArray
  let limit := 2 * xs.size
  TimeM.tick (limit + 2)
  let diff0 : Array ℤ := Array.replicate (limit + 2) 0
  let diff ← accumulateDiffM xs Is diff0
  tick1
  let d0 := diff.getD 0 0
  if hlim : limit < diff.size then
    let res ← scanDiffM diff limit hlim 1 d0 0 d0 0 d0
    pure ⟨cellRep xs res.1, res.2.1.toNat, cellRep xs res.2.2.1, res.2.2.2.toNat⟩
  else
    pure ⟨0, 0, 0, 0⟩

private lemma diffPrefixSum_replicate_zero (n c : ℕ) :
    diffPrefixSum (Array.replicate n (0 : ℤ)) c = 0 := by
  induction c with
  | zero =>
    simp only [diffPrefixSum_zero, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> rfl
  | succ c ih =>
    rw [diffPrefixSum_succ, ih, zero_add]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> rfl

/-- Exact optimality of `ply1DSweepM`: `minPoint` attains the global minimum 1D ply over `ℝ`,
`maxPoint` attains the global maximum 1D ply over `ℝ`, and both returned counts are exact. -/
theorem ply1DSweepM_spec (Is : List Interval1D) :
    let res := (ply1DSweepM Is).ret
    res.minPly = ply1D Is res.minPoint ∧
    res.maxPly = ply1D Is res.maxPoint ∧
    (∀ x : ℝ, ply1D Is res.minPoint ≤ ply1D Is x) ∧
    (∀ x : ℝ, ply1D Is x ≤ ply1D Is res.maxPoint) := by
  simp only [ply1DSweepM, TimeM.ret_bind]
  set raw := (extractEndpoints1DM Is).ret
  set sorted := (sortByKeyM id raw).ret
  set dedup := (dedupSortedM sorted).ret
  set xs := dedup.toArray
  set limit := 2 * xs.size
  set diff0 : Array ℤ := Array.replicate (limit + 2) 0
  set diff := (accumulateDiffM xs Is diff0).ret
  have hxs : StrictSortedArr xs :=
    strictSortedArr_toArray (dedupSortedM_pairwise_lt (sortByKeyM_sorted id raw))
  have hmem_xs : ∀ z : ℝ, z ∈ xs.toList ↔ z ∈ raw := by
    intro z
    simp only [xs, dedup, mem_dedupSortedM_iff, sorted]
    exact (sortByKeyM_perm id raw).mem_iff
  have hlo : ∀ I ∈ Is, ∀ a, I.lo = .openGt a ∨ I.lo = .closedGe a → a ∈ xs.toList := by
    intro I hI a ha
    rw [hmem_xs]
    exact mem_extractEndpoints1DM_of_lo hI ha
  have hhi : ∀ I ∈ Is, ∀ b, I.hi = .openLt b ∨ I.hi = .closedLe b → b ∈ xs.toList := by
    intro I hI b hb
    rw [hmem_xs]
    exact mem_extractEndpoints1DM_of_hi hI hb
  have hdiff_sz : diff.size = limit + 2 := by
    rw [size_accumulateDiffM]
    simp [diff0]
  have hlim : limit < diff.size := by omega
  simp only [hlim, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure]
  have hpref : ∀ c ≤ limit, diffPrefixSum diff c = (ply1D Is (cellRep xs c) : ℤ) := by
    intro c hc
    have h := diffPrefixSum_accumulateDiffM hxs Is hlo hhi diff0 (by simp [diff0, limit]) hc
    simpa [diff, diff0, diffPrefixSum_replicate_zero] using h
  have hd0 : diff.getD 0 0 = diffPrefixSum diff 0 := (diffPrefixSum_zero diff).symm
  have hscan := scanDiffM_inv diff limit hlim 1 (diff.getD 0 0) 0 (diff.getD 0 0)
    0 (diff.getD 0 0) (Or.inr ⟨Nat.zero_lt_one, hd0⟩) (Nat.zero_le _) hd0
    (Nat.zero_le _) hd0
    (fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      exact le_of_eq hd0)
    (fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      exact le_of_eq hd0.symm)
  dsimp only at hscan ⊢
  set res := (scanDiffM diff limit hlim 1 (diff.getD 0 0) 0 (diff.getD 0 0)
    0 (diff.getD 0 0)).ret
  have hminV : res.2.1 = (ply1D Is (cellRep xs res.1) : ℤ) := by
    rw [hscan.2.1, hpref res.1 hscan.1]
  have hmaxV : res.2.2.2 = (ply1D Is (cellRep xs res.2.2.1) : ℤ) := by
    rw [hscan.2.2.2.1, hpref res.2.2.1 hscan.2.2.1]
  have hply_eq : ∀ x : ℝ, ∃ c ≤ limit, ply1D Is x = ply1D Is (cellRep xs c) := by
    intro x
    obtain ⟨c, hc, hce⟩ := exists_cell_equiv xs hxs x
    refine ⟨c, hc, ?_⟩
    unfold ply1D
    congr 1
    apply List.filter_congr
    intro I hI
    have hsat : I.mem x ↔ I.mem (cellRep xs c) := by
      constructor <;> rintro ⟨hl, hr⟩
      · refine ⟨?_, ?_⟩
        · cases h : I.lo with
          | negInf => trivial
          | openGt a =>
            have ha := hlo I hI a (Or.inl h)
            rw [Array.mem_toList_iff, Array.mem_iff_getElem] at ha
            rcases ha with ⟨j, hj, rfl⟩
            have ⟨hlt, heq⟩ := hce j hj
            simp only [h, LowerBound1D.sat] at hl ⊢
            by_contra hle
            rcases eq_or_lt_of_le (not_lt.mp hle) with h1 | h1
            · linarith [heq.mpr h1]
            · linarith [hlt.mpr h1]
          | closedGe a =>
            have ha := hlo I hI a (Or.inr h)
            rw [Array.mem_toList_iff, Array.mem_iff_getElem] at ha
            rcases ha with ⟨j, hj, rfl⟩
            have ⟨hlt, _⟩ := hce j hj
            simp only [h, LowerBound1D.sat] at hl ⊢
            exact not_lt.mp (fun h1 ↦ not_lt.mpr hl (hlt.mpr h1))
        · cases h : I.hi with
          | posInf => trivial
          | openLt b =>
            have hb := hhi I hI b (Or.inl h)
            rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hb
            rcases hb with ⟨j, hj, rfl⟩
            have ⟨hlt, _⟩ := hce j hj
            simp only [h, UpperBound1D.sat] at hr ⊢
            exact hlt.mp hr
          | closedLe b =>
            have hb := hhi I hI b (Or.inr h)
            rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hb
            rcases hb with ⟨j, hj, rfl⟩
            have ⟨hlt, heq⟩ := hce j hj
            simp only [h, UpperBound1D.sat] at hr ⊢
            rcases lt_or_eq_of_le hr with h1 | h1
            · exact le_of_lt (hlt.mp h1)
            · exact le_of_eq (heq.mp h1)
      · refine ⟨?_, ?_⟩
        · cases h : I.lo with
          | negInf => trivial
          | openGt a =>
            have ha := hlo I hI a (Or.inl h)
            rw [Array.mem_toList_iff, Array.mem_iff_getElem] at ha
            rcases ha with ⟨j, hj, rfl⟩
            have ⟨hlt, heq⟩ := hce j hj
            simp only [h, LowerBound1D.sat] at hl ⊢
            by_contra hle
            rcases eq_or_lt_of_le (not_lt.mp hle) with h1 | h1
            · linarith [heq.mp h1]
            · linarith [hlt.mp h1]
          | closedGe a =>
            have ha := hlo I hI a (Or.inr h)
            rw [Array.mem_toList_iff, Array.mem_iff_getElem] at ha
            rcases ha with ⟨j, hj, rfl⟩
            have ⟨hlt, _⟩ := hce j hj
            simp only [h, LowerBound1D.sat] at hl ⊢
            exact not_lt.mp (fun h1 ↦ not_lt.mpr hl (hlt.mp h1))
        · cases h : I.hi with
          | posInf => trivial
          | openLt b =>
            have hb := hhi I hI b (Or.inl h)
            rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hb
            rcases hb with ⟨j, hj, rfl⟩
            have ⟨hlt, _⟩ := hce j hj
            simp only [h, UpperBound1D.sat] at hr ⊢
            exact hlt.mpr hr
          | closedLe b =>
            have hb := hhi I hI b (Or.inr h)
            rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hb
            rcases hb with ⟨j, hj, rfl⟩
            have ⟨hlt, heq⟩ := hce j hj
            simp only [h, UpperBound1D.sat] at hr ⊢
            rcases lt_or_eq_of_le hr with h1 | h1
            · exact le_of_lt (hlt.mpr h1)
            · exact le_of_eq (heq.mpr h1)
    by_cases h : I.mem x
    · simp [h, hsat.mp h]
    · simp [h, mt hsat.mpr h]
  refine ⟨by rw [hminV]; simp, by rw [hmaxV]; simp, ?_, ?_⟩
  · intro x
    obtain ⟨c, hc, hcx⟩ := hply_eq x
    rw [hcx]
    have hle := hscan.2.2.2.2.1 c hc
    rw [hminV, hpref c hc] at hle
    exact Int.ofNat_le.mp hle
  · intro x
    obtain ⟨c, hc, hcx⟩ := hply_eq x
    rw [hcx]
    have hle := hscan.2.2.2.2.2 c hc
    rw [hmaxV, hpref c hc] at hle
    exact Int.ofNat_le.mp hle

/-- Time complexity of `ply1DSweepM`: `O(m log m)` for `m = Is.length`. -/
theorem ply1DSweepM_time_le (Is : List Interval1D) :
    (ply1DSweepM Is).time ≤ 4 * (Is.length + 1) * (Nat.clog 2 (2 * Is.length + 1) + 7) := by
  simp only [ply1DSweepM, TimeM.time_bind, time_tick1, TimeM.time_tick]
  set raw := (extractEndpoints1DM Is).ret
  set sorted := (sortByKeyM id raw).ret
  set dedup := (dedupSortedM sorted).ret
  set xs := dedup.toArray
  set diff := (accumulateDiffM xs Is (Array.replicate (2 * xs.size + 2) 0)).ret
  have ht1 := time_extractEndpoints1DM Is
  have hraw : raw.length ≤ 2 * Is.length := length_extractEndpoints1DM_le Is
  have ht2 := sortByKeyM_time_le id raw
  have hsorted : sorted.length = raw.length := sortByKeyM_length id raw
  have ht3 := time_dedupSortedM_le sorted
  have hdedup : dedup.length ≤ sorted.length := length_dedupSortedM_le sorted
  have hxs_sz : xs.size ≤ 2 * Is.length := by
    simp only [xs, List.size_toArray]
    omega
  have ht4 := time_accumulateDiffM_le xs Is (Array.replicate (2 * xs.size + 2) 0)
  have hlog1 : Nat.clog 2 raw.length ≤ Nat.clog 2 (2 * Is.length + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have hlog2 : Nat.log 2 xs.size ≤ Nat.clog 2 (2 * Is.length + 1) :=
    le_trans (Nat.log_le_clog 2 xs.size) (Nat.clog_mono_right 2 (by omega))
  have hmul1 : raw.length * Nat.clog 2 raw.length ≤
      2 * (Is.length * Nat.clog 2 (2 * Is.length + 1)) := by
    calc raw.length * Nat.clog 2 raw.length
        ≤ (2 * Is.length) * Nat.clog 2 (2 * Is.length + 1) := Nat.mul_le_mul hraw hlog1
      _ = 2 * (Is.length * Nat.clog 2 (2 * Is.length + 1)) := by ring
  have hmul2 : Is.length * (2 * Nat.log 2 xs.size + 6) ≤
      2 * (Is.length * Nat.clog 2 (2 * Is.length + 1)) + 6 * Is.length := by
    calc Is.length * (2 * Nat.log 2 xs.size + 6)
        ≤ Is.length * (2 * Nat.clog 2 (2 * Is.length + 1) + 6) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (Is.length * Nat.clog 2 (2 * Is.length + 1)) + 6 * Is.length := by ring
  have hexpand : 4 * (Is.length + 1) * (Nat.clog 2 (2 * Is.length + 1) + 7) =
      4 * (Is.length * Nat.clog 2 (2 * Is.length + 1)) + 28 * Is.length +
      4 * Nat.clog 2 (2 * Is.length + 1) + 28 := by ring
  rw [hexpand]
  split_ifs with hlim
  · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    set d0 := diff.getD 0 0
    have ht5 := time_scanDiffM_le diff (2 * xs.size) hlim 1 d0 0 d0 0 d0
    omega
  · simp only [TimeM.time_pure, add_zero]
    omega

end Papers.arxiv_2401_02897
