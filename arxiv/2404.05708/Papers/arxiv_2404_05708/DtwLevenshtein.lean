module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nis Meinert, "Walking Your Frog Fast in 4
   LoC", arXiv:2404.05708, https://arxiv.org/abs/2404.05708. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import Papers.arxiv_2404_05708.Coupling
public import Papers.arxiv_2404_05708.FastFrechet
public import Papers.arxiv_2404_05708.ScanFold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Time Warping and Levenshtein Distance (Appendix B)

Formalization of Appendix B (`sec:dtw_levenshtein`, `main.tex:523-572`) of Nis Meinert,
*Walking Your Frog Fast in 4 LoC* (`arXiv:2404.05708`):

1. **Dynamic Time Warping (DTW, Algorithm 6, `main.tex:529-545`)**: variational characterization
   over discrete couplings (`Coupling.sumCost`), correctness and `TimeM` complexity of the 4-line
   scan/fold DTW algorithm `dtwFast`, and a concrete counterexample proving that DTW does not
   satisfy the triangle inequality (`main.tex:188, 528`).
2. **Levenshtein Distance (Algorithm 7, `alg:levenshtein`, `main.tex:551-572`)**: connected
   directly to `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit` and its optimality theorem
   `isLeast_editDist`.
   - **Formalization Note**: the literal pseudocode of Algorithm 7 (`main.tex:565-569`) initializes
     the index ramps with 1-based sequences `ι_{1..Q} = [1, ..., Q]` and `ι_{2..P} = [2, ..., P]`.
     We prove (`levenshteinFastLiteral_eq_succ_editDist`) that for every nonempty pair of strings
     the literal algorithm evaluates to `editDist Costs.unit p q + 1`, give a concrete
     counterexample (`levenshteinFastLiteral_counterexample`), and prove that shifting the ramps
     to 0-based `[0, ..., Q - 1]` and `[1, ..., P - 1]` (`levenshteinFast`) yields the exact
     Levenshtein distance (`levenshteinFast_eq_editDist`).

## Main definitions

* `Papers.arxiv_2404_05708.dtwDP`, `dtwDist`: DTW dynamic programming table and distance.
* `Papers.arxiv_2404_05708.dtwMin`, `dtwNext`, `dtwFast`, `dtwFastTimed`: Algorithm 6.
* `Papers.arxiv_2404_05708.iversonMatrix`: `[p_i ≠ q_j]` indicator matrix (`main.tex:548-552`).
* `Papers.arxiv_2404_05708.levenshteinMin`, `levenshteinNext`, `levenshteinFastLiteral`,
  `levenshteinFast`: Algorithm 7 (literal 1-based ramps and repaired 0-based ramps).

## Main results

* `isLeast_dtwDist`, `dtwFast_eq_dtwDist`, `isLeast_dtwFast`: Algorithm 6 correctness.
* `dtwFastTimed_ret`, `dtwFastTimed_time_lazy_le`: `O(D'PQ)` complexity of Algorithm 6.
* `dtw_not_triangle_inequality`: DTW violates the triangle inequality (`main.tex:188, 528`).
* `levenshteinFast_eq_editDist`, `isLeast_levenshteinFast`: repaired Algorithm 7 computes the
  exact Levenshtein distance `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`.
* `levenshteinFastLiteral_eq_succ_editDist`, `levenshteinFastLiteral_ne_editDist`,
  `levenshteinFastLiteral_counterexample`: universal off-by-one characterization and counterexample
  for the literal 1-based Algorithm 7 pseudocode (`main.tex:551-572`).
-/

public section

namespace Papers.arxiv_2404_05708

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.EditDistance

/-! ### Part 1: Dynamic Time Warping (Algorithm 6, `main.tex:529-545`) -/

private def dtwAux {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (i j : ℕ) → i ≤ m → j ≤ n → α
  | 0, 0, _, _ => d 0 0
  | i + 1, 0, hi, _ =>
      dtwAux d i 0 (Nat.le_of_succ_le hi) (Nat.zero_le n) + d ⟨i + 1, Nat.lt_succ_of_le hi⟩ 0
  | 0, j + 1, _, hj =>
      dtwAux d 0 j (Nat.zero_le m) (Nat.le_of_succ_le hj) + d 0 ⟨j + 1, Nat.lt_succ_of_le hj⟩
  | i + 1, j + 1, hi, hj =>
      let a := dtwAux d i (j + 1) (Nat.le_of_succ_le hi) hj
      let b := dtwAux d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
      let c := dtwAux d (i + 1) j hi (Nat.le_of_succ_le hj)
      min a (min b c) + d ⟨i + 1, Nat.lt_succ_of_le hi⟩ ⟨j + 1, Nat.lt_succ_of_le hj⟩

/-- Dynamic programming matrix for Dynamic Time Warping (DTW). -/
def dtwDP {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
  Matrix.of fun i j ↦ dtwAux d i.val j.val (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt)

/-- Entry `(0, 0)` of `dtwDP`. -/
@[simp]
theorem dtwDP_zero_zero {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    dtwDP d 0 0 = d 0 0 := by
  simp [dtwDP, dtwAux]

/-- First column recurrence of `dtwDP`. -/
@[simp]
theorem dtwDP_succ_zero {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin m) :
    dtwDP d i.succ 0 = dtwDP d i.castSucc 0 + d i.succ 0 := by
  simp [dtwDP, dtwAux]; rfl

/-- First row recurrence of `dtwDP`. -/
@[simp]
theorem dtwDP_zero_succ {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (j : Fin n) :
    dtwDP d 0 j.succ = dtwDP d 0 j.castSucc + d 0 j.succ := by
  simp [dtwDP, dtwAux]; rfl

/-- Interior recurrence of `dtwDP`. -/
theorem dtwDP_succ_succ {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin m) (j : Fin n) :
    dtwDP d i.succ j.succ =
      min (dtwDP d i.castSucc j.succ)
        (min (dtwDP d i.castSucc j.castSucc) (dtwDP d i.succ j.castSucc)) + d i.succ j.succ := by
  simp [dtwDP, dtwAux]; rfl

/-- The Dynamic Time Warping distance `dtwDist d`. -/
def dtwDist {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : α :=
  dtwDP d (Fin.last m) (Fin.last n)

private theorem dtwAux_prefix {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    ∀ (a b : ℕ) (ha : a ≤ i.val) (hb : b ≤ j.val),
      dtwAux (prefixMatrix d i j) a b ha hb =
        dtwAux d a b (Nat.le_trans ha (Nat.lt_succ_iff.mp i.isLt))
          (Nat.le_trans hb (Nat.lt_succ_iff.mp j.isLt))
  | 0, 0, _, _ => by simp [dtwAux, prefixMatrix_apply]
  | a + 1, 0, ha, _ => by
    unfold dtwAux
    rw [dtwAux_prefix d i j a 0 (Nat.le_of_succ_le ha) (Nat.zero_le _)]
    simp [prefixMatrix_apply]
  | 0, b + 1, _, hb => by
    unfold dtwAux
    rw [dtwAux_prefix d i j 0 b (Nat.zero_le _) (Nat.le_of_succ_le hb)]
    simp [prefixMatrix_apply]
  | a + 1, b + 1, ha, hb => by
    unfold dtwAux
    rw [dtwAux_prefix d i j a (b + 1) (Nat.le_of_succ_le ha) hb,
      dtwAux_prefix d i j a b (Nat.le_of_succ_le ha) (Nat.le_of_succ_le hb),
      dtwAux_prefix d i j (a + 1) b ha (Nat.le_of_succ_le hb)]
    simp [prefixMatrix_apply]

/-- Prefix optimality for DTW. -/
theorem dtwDP_eq_dtwDist_prefix {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    dtwDP d i j = dtwDist (prefixMatrix d i j) := by
  unfold dtwDist dtwDP
  exact (dtwAux_prefix d i j i.val j.val le_rfl le_rfl).symm

/-- Monotonicity of `dtwDP` across a single `ValidStep`. -/
theorem dtwDP_le_of_validStep {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α)
    {p q : Fin (m + 1) × Fin (n + 1)} (h : ValidStep p q) :
    dtwDP d q.1 q.2 ≤ dtwDP d p.1 p.2 + d q.1 q.2 := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  rcases validStep_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · dsimp only at ha hb
    have hb' : b' = b := Fin.ext hb
    subst hb'
    have ha_lt : a.val < m := by omega
    let a₀ : Fin m := ⟨a.val, ha_lt⟩
    have ha' : a' = a₀.succ := Fin.ext ha
    have ha0 : a = a₀.castSucc := Fin.ext rfl
    subst ha'; rw [ha0]
    refine Fin.cases ?_ ?_ b'
    · rw [dtwDP_succ_zero]
    · intro j
      rw [dtwDP_succ_succ]
      exact add_le_add (min_le_left _ _) le_rfl
  · dsimp only at ha hb
    have ha' : a' = a := Fin.ext ha
    subst ha'
    have hb_lt : b.val < n := by omega
    let b₀ : Fin n := ⟨b.val, hb_lt⟩
    have hb' : b' = b₀.succ := Fin.ext hb
    have hb0 : b = b₀.castSucc := Fin.ext rfl
    subst hb'; rw [hb0]
    refine Fin.cases ?_ ?_ a'
    · rw [dtwDP_zero_succ]
    · intro i
      rw [dtwDP_succ_succ]
      exact add_le_add (le_trans (min_le_right _ _) (min_le_right _ _)) le_rfl
  · dsimp only at ha hb
    have ha_lt : a.val < m := by omega
    have hb_lt : b.val < n := by omega
    let a₀ : Fin m := ⟨a.val, ha_lt⟩
    let b₀ : Fin n := ⟨b.val, hb_lt⟩
    have ha' : a' = a₀.succ := Fin.ext ha
    have ha0 : a = a₀.castSucc := Fin.ext rfl
    have hb' : b' = b₀.succ := Fin.ext hb
    have hb0 : b = b₀.castSucc := Fin.ext rfl
    subst ha'; subst hb'; rw [ha0, hb0, dtwDP_succ_succ]
    exact add_le_add (le_trans (min_le_right _ _) (min_le_left _ _)) le_rfl

private theorem dtwDP_le_sum_chain {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    ∀ (x : Fin (m + 1) × Fin (n + 1)) (xs : List (Fin (m + 1) × Fin (n + 1))) (acc : α)
      (last : Fin (m + 1) × Fin (n + 1)),
      (x :: xs).IsChain ValidStep →
      (x :: xs).getLast? = some last →
      dtwDP d x.1 x.2 ≤ acc →
      dtwDP d last.1 last.2 ≤ acc + (xs.map fun p ↦ d p.1 p.2).sum
  | x, [], acc, last, _, hlast, hacc => by
    have hxl : x = last := Option.some.inj hlast
    subst hxl
    simpa using hacc
  | x, y :: ys, acc, last, hchain, hlast, hacc => by
    have hxy : ValidStep x y := (List.isChain_cons_cons.mp hchain).1
    have htail : (y :: ys).IsChain ValidStep := (List.isChain_cons_cons.mp hchain).2
    have hlast' : (y :: ys).getLast? = some last := by
      simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil y ys)] using hlast
    have hy : dtwDP d y.1 y.2 ≤ acc + d y.1 y.2 :=
      le_trans (dtwDP_le_of_validStep d hxy) (add_le_add hacc le_rfl)
    have hrec := dtwDP_le_sum_chain d y ys (acc + d y.1 y.2) last htail hlast' hy
    simpa [List.map_cons, List.sum_cons, add_assoc] using hrec

/-- Lower bound: `dtwDist d` is at most the additive cost of every valid coupling. -/
theorem dtwDist_le_sumCost {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α)
    (c : Coupling m n) :
    dtwDist d ≤ c.sumCost d := by
  cases hcs : c.steps with
  | nil => exact (c.steps_ne_nil hcs).elim
  | cons x xs =>
    have hx : x = (0, 0) := by
      have := c.head_eq
      rw [hcs] at this
      exact Option.some.inj this
    subst hx
    have hchain := c.chain
    have hlast := c.last_eq
    rw [hcs] at hchain hlast
    have h := dtwDP_le_sum_chain d (0, 0) xs (d 0 0) (Fin.last m, Fin.last n) hchain hlast
      (le_of_eq (dtwDP_zero_zero d))
    rw [Coupling.sumCost_eq_sum_map, hcs]
    simpa [dtwDist] using h

/-- Existence of an optimal warping path achieving `dtwDist d`. -/
theorem exists_coupling_sumCost_eq {α : Type*} [AddCommMonoid α] [LinearOrder α] :
    ∀ {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α),
      ∃ c : Coupling m n, c.sumCost d = dtwDist d
  | 0, 0, d => ⟨Coupling.singleton, by simp [dtwDist]⟩
  | m + 1, 0, d => by
    let d' : Matrix (Fin (m + 1)) (Fin 1) α := Matrix.of fun i j ↦ d i.castSucc j
    rcases exists_coupling_sumCost_eq d' with ⟨c, hc⟩
    refine ⟨c.snocRow, ?_⟩
    rw [Coupling.sumCost_snocRow, hc]
    have hmat : d' = prefixMatrix d (Fin.last m).castSucc 0 := by
      ext i j; simp only [d', prefixMatrix_apply, Matrix.of_apply, Fin.eq_zero j]; rfl
    rw [hmat, ← dtwDP_eq_dtwDist_prefix d (Fin.last m).castSucc 0]
    exact (dtwDP_succ_zero d (Fin.last m)).symm
  | 0, n + 1, d => by
    let d' : Matrix (Fin 1) (Fin (n + 1)) α := Matrix.of fun i j ↦ d i j.castSucc
    rcases exists_coupling_sumCost_eq d' with ⟨c, hc⟩
    refine ⟨c.snocCol, ?_⟩
    rw [Coupling.sumCost_snocCol, hc]
    have hmat : d' = prefixMatrix d 0 (Fin.last n).castSucc := by
      ext i j; simp only [d', prefixMatrix_apply, Matrix.of_apply, Fin.eq_zero i]; rfl
    rw [hmat, ← dtwDP_eq_dtwDist_prefix d 0 (Fin.last n).castSucc]
    exact (dtwDP_zero_succ d (Fin.last n)).symm
  | m + 1, n + 1, d => by
    let dRow : Matrix (Fin (m + 1)) (Fin (n + 2)) α := Matrix.of fun i j ↦ d i.castSucc j
    let dDiag : Matrix (Fin (m + 1)) (Fin (n + 1)) α := Matrix.of fun i j ↦ d i.castSucc j.castSucc
    let dCol : Matrix (Fin (m + 2)) (Fin (n + 1)) α := Matrix.of fun i j ↦ d i j.castSucc
    have hRow : dtwDist dRow = dtwDP d (Fin.last m).castSucc (Fin.last (n + 1)) := by
      have hmat : dRow = prefixMatrix d (Fin.last m).castSucc (Fin.last (n + 1)) := by
        ext i j; simp only [dRow, prefixMatrix_apply, Matrix.of_apply]; rfl
      rw [hmat, ← dtwDP_eq_dtwDist_prefix]
    have hDiag : dtwDist dDiag = dtwDP d (Fin.last m).castSucc (Fin.last n).castSucc := by
      have hmat : dDiag = prefixMatrix d (Fin.last m).castSucc (Fin.last n).castSucc := by
        ext i j; simp only [dDiag, prefixMatrix_apply, Matrix.of_apply]; rfl
      rw [hmat, ← dtwDP_eq_dtwDist_prefix]
    have hCol : dtwDist dCol = dtwDP d (Fin.last (m + 1)) (Fin.last n).castSucc := by
      have hmat : dCol = prefixMatrix d (Fin.last (m + 1)) (Fin.last n).castSucc := by
        ext i j; simp only [dCol, prefixMatrix_apply, Matrix.of_apply]; rfl
      rw [hmat, ← dtwDP_eq_dtwDist_prefix]
    have hrec : dtwDist d =
        min (dtwDist dRow) (min (dtwDist dDiag) (dtwDist dCol)) +
          d (Fin.last (m + 1)) (Fin.last (n + 1)) := by
      rw [hRow, hDiag, hCol]
      exact dtwDP_succ_succ d (Fin.last m) (Fin.last n)
    rcases min_choice (dtwDist dRow) (min (dtwDist dDiag) (dtwDist dCol)) with h1 | h1
    · rcases exists_coupling_sumCost_eq dRow with ⟨c, hc⟩
      refine ⟨c.snocRow, ?_⟩
      rw [Coupling.sumCost_snocRow, hc, hrec, h1]
    · rcases min_choice (dtwDist dDiag) (dtwDist dCol) with h2 | h2
      · rcases exists_coupling_sumCost_eq dDiag with ⟨c, hc⟩
        refine ⟨c.snocDiag, ?_⟩
        rw [Coupling.sumCost_snocDiag, hc, hrec, h1, h2]
      · rcases exists_coupling_sumCost_eq dCol with ⟨c, hc⟩
        refine ⟨c.snocCol, ?_⟩
        rw [Coupling.sumCost_snocCol, hc, hrec, h1, h2]

/-- Variational characterization of DTW: `dtwDist d` is the least additive cost over all valid
couplings. -/
theorem isLeast_dtwDist {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    IsLeast { v : α | ∃ c : Coupling m n, c.sumCost d = v } (dtwDist d) :=
  ⟨exists_coupling_sumCost_eq d, fun _ ⟨c, hc⟩ ↦ hc ▸ dtwDist_le_sumCost d c⟩

/-- Dyadic helper `dtw_min(a, (x₁, x₂)) = min a x₁ + x₂` from Algorithm 6 (`main.tex:532-534`). -/
def dtwMin {α : Type*} [AddCommMonoid α] [LinearOrder α] (a : α) (x : α × α) : α :=
  min a x.1 + x.2

/-- Row-transition function `dtw_next(a, x)` from Algorithm 6 (`main.tex:536-539`). -/
def dtwNext {α : Type*} [AddCommMonoid α] [LinearOrder α] {n : ℕ}
    (a x : Fin (n + 1) → α) : Fin (n + 1) → α :=
  let a' : Fin n → α := fun k ↦ min (a k.castSucc) (a k.succ)
  scan dtwMin (a 0 + x 0) fun k ↦ (a' k, x k.succ)

/-- The 4-line scan/fold DTW algorithm from Appendix B (Algorithm 6, `main.tex:541-543`,
extracting the terminal `Q`-th entry). -/
def dtwFast {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : α :=
  (fold dtwNext (scan₁ (· + ·) (d 0)) (Fin.tail d)) (Fin.last n)

/-- `dtwNext` advances row `i` of `dtwDP d` to row `i + 1`. -/
theorem dtwNext_dtwDP_row {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin m) :
    dtwNext (dtwDP d i.castSucc) (d i.succ) = dtwDP d i.succ := by
  symm
  refine eq_scan_of_rec (dtwDP_succ_zero d i) fun k ↦ ?_
  rw [dtwDP_succ_succ]
  unfold dtwMin
  dsimp only
  congr 1
  rw [min_comm (dtwDP d i.castSucc k.castSucc) (dtwDP d i.castSucc k.succ)]
  rw [min_comm (dtwDP d i.succ k.castSucc)
    (min (dtwDP d i.castSucc k.succ) (dtwDP d i.castSucc k.castSucc))]
  rw [min_assoc]

private theorem fold_dtwNext_eq_dtwDP_row {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    ∀ (k : ℕ) (hk : k ≤ m),
      fold dtwNext (scan₁ (· + ·) (d 0)) (fun i : Fin k ↦ d ⟨i.val + 1, by omega⟩) =
        dtwDP d ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _ => by
    rw [fold_zero]
    symm
    exact eq_scan₁_of_rec (dtwDP_zero_zero d) (fun j ↦ dtwDP_zero_succ d j)
  | k + 1, hk => by
    rw [fold_succ]
    have ih := fold_dtwNext_eq_dtwDP_row d k (Nat.le_of_succ_le hk)
    have hinit : Fin.init (fun i : Fin (k + 1) ↦ d ⟨i.val + 1, by omega⟩) =
        fun i : Fin k ↦ d ⟨i.val + 1, by omega⟩ := rfl
    rw [hinit, ih]
    let k₀ : Fin m := ⟨k, hk⟩
    have hk0 : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (m + 1)) = k₀.castSucc := rfl
    have hk1 : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = k₀.succ := rfl
    rw [hk0, hk1]
    exact dtwNext_dtwDP_row d k₀

/-- **Appendix B (Algorithm 6, `main.tex:529-545`) Correctness**:
`dtwFast d` computes the exact DTW distance `dtwDist d`. -/
theorem dtwFast_eq_dtwDist {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    dtwFast d = dtwDist d := by
  unfold dtwFast dtwDist
  have hrow := fold_dtwNext_eq_dtwDP_row d m le_rfl
  have htail : (fun i : Fin m ↦ d ⟨i.val + 1, by omega⟩) = Fin.tail d := by ext i j; rfl
  rw [htail] at hrow
  exact congrFun hrow (Fin.last n)

/-- Variational optimality of `dtwFast`. -/
theorem isLeast_dtwFast {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    IsLeast { v : α | ∃ c : Coupling m n, c.sumCost d = v } (dtwFast d) := by
  rw [dtwFast_eq_dtwDist]
  exact isLeast_dtwDist d

/-- Timed `dtwMin`: charges `evalCost` for entry evaluation and `2` arithmetic/comparison ticks. -/
def dtwMinTimed {α : Type*} [AddCommMonoid α] [LinearOrder α] (evalCost : ℕ)
    (a : α) (x : α × α) : TimeM ℕ α := do
  TimeM.tick (evalCost + 2)
  pure (dtwMin a x)

/-- Timed `dtwNext` step in `TimeM ℕ`. -/
def dtwNextTimed {α : Type*} [AddCommMonoid α] [LinearOrder α] {n : ℕ} (evalCost : ℕ)
    (a x : Fin (n + 1) → α) : TimeM ℕ (Fin (n + 1) → α) := do
  TimeM.tick (n + evalCost + 1)
  let a' : Fin n → α := fun k ↦ min (a k.castSucc) (a k.succ)
  scanTimed (dtwMinTimed evalCost) (a 0 + x 0) fun k ↦ (a' k, x k.succ)

/-- Timed Algorithm 6 (`dtwFast`) in `Cslib.Algorithms.Lean.TimeM`. -/
def dtwFastTimed {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ} (evalCost : ℕ)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : TimeM ℕ α := do
  TimeM.tick evalCost
  let row0 ← scanTimed (fun acc val ↦ do TimeM.tick (evalCost + 1); pure (acc + val))
    (d 0 0) (Fin.tail (d 0))
  let lastRow ← foldTimed (dtwNextTimed evalCost) row0 (Fin.tail d)
  pure (lastRow (Fin.last n))

/-- Value correctness of `dtwFastTimed`. -/
theorem dtwFastTimed_ret {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (evalCost : ℕ) (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (dtwFastTimed evalCost d).ret = dtwDist d := by
  unfold dtwFastTimed
  simp only [TimeM.ret_bind, TimeM.ret_pure, scanTimed_ret, foldTimed_ret]
  have h2 : (fun a x ↦ (dtwNextTimed evalCost a x).ret) =
      (dtwNext : (Fin (n + 1) → α) → (Fin (n + 1) → α) → (Fin (n + 1) → α)) := by
    funext a x
    simp only [dtwNextTimed, TimeM.ret_bind, scanTimed_ret]
    rfl
  rw [h2, ← scan₁_eq_scan]
  exact dtwFast_eq_dtwDist d

/-- `O(D'PQ)` complexity bound for Algorithm 6 (`dtwFastTimed`). -/
theorem dtwFastTimed_time_lazy_le {α : Type*} [AddCommMonoid α] [LinearOrder α] {m n : ℕ}
    (evalCost : ℕ) (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (dtwFastTimed evalCost d).time ≤ (evalCost + 3) * ((m + 1) * (n + 1)) := by
  unfold dtwFastTimed
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have hrow0 : (scanTimed (fun acc val ↦ do TimeM.tick (evalCost + 1); pure (acc + val))
      (d 0 0) (Fin.tail (d 0))).time = n * (evalCost + 1) :=
    scanTimed_time_of_const _ (evalCost + 1) (fun _ _ ↦ by simp) _ _
  have hnext : ∀ a x : Fin (n + 1) → α,
      (dtwNextTimed evalCost a x).time = (n + 1) * evalCost + (3 * n + 1) := by
    intro a x
    simp only [dtwNextTimed, TimeM.time_bind, TimeM.time_tick]
    have hs : (scanTimed (dtwMinTimed evalCost) (a 0 + x 0)
        (fun k ↦ (min (a k.castSucc) (a k.succ), x k.succ))).time = n * (evalCost + 2) :=
      scanTimed_time_of_const _ (evalCost + 2) (fun _ _ ↦ by simp [dtwMinTimed]) _ _
    rw [hs]
    ring
  have hfold : (foldTimed (dtwNextTimed evalCost)
      (scanTimed (fun acc val ↦ do TimeM.tick (evalCost + 1); pure (acc + val))
        (d 0 0) (Fin.tail (d 0))).ret (Fin.tail d)).time =
      m * ((n + 1) * evalCost + (3 * n + 1)) :=
    foldTimed_time_of_const _ _ hnext _ _
  rw [hrow0, hfold]
  have hcmp : n + m * (3 * n + 1) ≤ 3 * ((m + 1) * (n + 1)) := by
    calc n + m * (3 * n + 1) = 3 * m * n + m + n := by ring
      _ ≤ 3 * m * n + 3 * m + 3 * n + 3 := by omega
      _ = 3 * ((m + 1) * (n + 1)) := by ring
  calc evalCost + (n * (evalCost + 1) + m * ((n + 1) * evalCost + (3 * n + 1)))
      = evalCost * ((m + 1) * (n + 1)) + (n + m * (3 * n + 1)) := by ring
    _ ≤ evalCost * ((m + 1) * (n + 1)) + 3 * ((m + 1) * (n + 1)) :=
        Nat.add_le_add_left hcmp _
    _ = (evalCost + 3) * ((m + 1) * (n + 1)) := by ring

/-- **Non-Metricity of DTW (`main.tex:188, 528`)**:
Dynamic Time Warping fails the triangle inequality even on 1-dimensional curves in `ℝ`.
Witness: `p = [0, 0, 0]`, `q = [0, 1]`, `r = [1, 1, 1]` give
`DTW(p, q) + DTW(q, r) = 1 + 1 = 2 < 3 = DTW(p, r)`. -/
theorem dtw_not_triangle_inequality :
    ∃ (p : Fin 3 → ℝ) (q : Fin 2 → ℝ) (r : Fin 3 → ℝ),
      dtwDist (distMatrix p q) + dtwDist (distMatrix q r) < dtwDist (distMatrix p r) := by
  let p : Fin 3 → ℝ := ![0, 0, 0]
  let q : Fin 2 → ℝ := ![0, 1]
  let r : Fin 3 → ℝ := ![1, 1, 1]
  refine ⟨p, q, r, ?_⟩
  have hpq : dtwDist (distMatrix p q) ≤ 1 := by
    let c : Coupling 2 1 :=
      { steps := [(0, 0), (1, 0), (2, 1)]
        head_eq := rfl
        last_eq := rfl
        chain := by
          refine List.isChain_cons_cons.mpr ⟨validStep_row rfl rfl, ?_⟩
          refine List.isChain_cons_cons.mpr ⟨validStep_diag rfl rfl, List.isChain_singleton _⟩ }
    refine le_trans (dtwDist_le_sumCost (distMatrix p q) c) ?_
    rw [Coupling.sumCost_eq_sum_map]
    simp [c, p, q, Real.dist_eq]
  have hqr : dtwDist (distMatrix q r) ≤ 1 := by
    let c : Coupling 1 2 :=
      { steps := [(0, 0), (1, 1), (1, 2)]
        head_eq := rfl
        last_eq := rfl
        chain := by
          refine List.isChain_cons_cons.mpr ⟨validStep_diag rfl rfl, ?_⟩
          refine List.isChain_cons_cons.mpr ⟨validStep_col rfl rfl, List.isChain_singleton _⟩ }
    refine le_trans (dtwDist_le_sumCost (distMatrix q r) c) ?_
    rw [Coupling.sumCost_eq_sum_map]
    simp [c, q, r, Real.dist_eq]
  have hpr : 3 ≤ dtwDist (distMatrix p r) := by
    rcases exists_coupling_sumCost_eq (distMatrix p r) with ⟨c, hc⟩
    rw [← hc]
    have hconst : ∀ x ∈ c.steps, distMatrix p r x.1 x.2 = 1 := by
      intro x _
      rcases x with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [p, r, Real.dist_eq]
    have hsum : c.sumCost (distMatrix p r) = (c.steps.length : ℝ) := by
      rw [Coupling.sumCost_eq_sum_map]
      have hmap : c.steps.map (fun x ↦ distMatrix p r x.1 x.2) =
          List.replicate c.steps.length (1 : ℝ) := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_map, List.getElem_replicate]
          exact hconst _ (List.getElem_mem _)
      rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]
    have hlen : 3 ≤ c.steps.length := by
      suffices h : ∀ (l : List (Fin 3 × Fin 3)) (a b : Fin 3 × Fin 3),
          l.IsChain ValidStep → l.head? = some a → l.getLast? = some b →
          b.1.val - a.1.val + 1 ≤ l.length by
        have := h c.steps (0, 0) (Fin.last 2, Fin.last 2) c.chain c.head_eq c.last_eq
        simpa using this
      intro l
      induction l with
      | nil => intro _ _ _ hh; simp at hh
      | cons x xs ih =>
        intro a b hch hh hl
        have hxa : x = a := Option.some.inj hh
        subst hxa
        cases xs with
        | nil =>
          have hxb : x = b := Option.some.inj hl
          subst hxb
          simp
        | cons y ys =>
          have hxy : ValidStep x y := (List.isChain_cons_cons.mp hch).1
          have hrec := ih y b (List.isChain_cons_cons.mp hch).2 rfl (by simpa using hl)
          have hstep : y.1.val ≤ x.1.val + 1 := by
            rcases hxy.fst_eq_or_succ with h | h <;> omega
          simp only [List.length_cons] at hrec ⊢
          omega
    rw [hsum]
    exact_mod_cast hlen
  linarith

/-! ### Part 2: Levenshtein Distance (Algorithm 7, `alg:levenshtein`, `main.tex:551-572`) -/

/-- Iverson indicator mismatch matrix `d_{ij} = [p_i ≠ q_j] ∈ {0, 1}` (`main.tex:548-552`). -/
def iversonMatrix {α : Type*} [DecidableEq α] {m n : ℕ}
    (p : Fin (m + 1) → α) (q : Fin (n + 1) → α) : Matrix (Fin (m + 1)) (Fin (n + 1)) ℕ :=
  Matrix.of fun i j ↦ if p i = q j then 0 else 1

private theorem editOp_src_reverse {α : Type*} (o : EditOp α) : o.src.reverse = o.src := by
  cases o <;> rfl

private theorem editOp_tgt_reverse {α : Type*} (o : EditOp α) : o.tgt.reverse = o.tgt := by
  cases o <;> rfl

private theorem editScript_src_reverse {α : Type*} (s : EditScript α) :
    EditScript.src s.reverse = (EditScript.src s).reverse := by
  induction s with
  | nil => simp [EditScript.src_nil]
  | cons o os ih =>
    rw [List.reverse_cons, EditScript.src_append, EditScript.src_cons, EditScript.src_cons,
      EditScript.src_nil, List.append_nil, List.reverse_append, editOp_src_reverse, ih]

private theorem editScript_tgt_reverse {α : Type*} (s : EditScript α) :
    EditScript.tgt s.reverse = (EditScript.tgt s).reverse := by
  induction s with
  | nil => simp [EditScript.tgt_nil]
  | cons o os ih =>
    rw [List.reverse_cons, EditScript.tgt_append, EditScript.tgt_cons, EditScript.tgt_cons,
      EditScript.tgt_nil, List.append_nil, List.reverse_append, editOp_tgt_reverse, ih]

private theorem editScript_cost_reverse {α : Type*} (C : Costs α) (s : EditScript α) :
    EditScript.cost C s.reverse = EditScript.cost C s := by
  induction s with
  | nil => simp [EditScript.cost_nil]
  | cons o os ih =>
    rw [List.reverse_cons, EditScript.cost_append, EditScript.cost_cons, EditScript.cost_cons,
      EditScript.cost_nil, add_zero, ih, add_comm]

/-- Reversing both strings preserves `Cslib.Algorithms.Lean.EditDistance.editDist`. -/
theorem editDist_reverse {α : Type*} (C : Costs α) (x y : List α) :
    editDist C x.reverse y.reverse = editDist C x y := by
  apply le_antisymm
  · have hopt := optScript_spec (C := C) x y
    let s := (optScript C x y).reverse
    have hle := editDist_le_cost (C := C) s
    rw [editScript_src_reverse, editScript_tgt_reverse, editScript_cost_reverse,
      hopt.1, hopt.2.1, hopt.2.2] at hle
    exact hle
  · have hopt := optScript_spec (C := C) x.reverse y.reverse
    let s := (optScript C x.reverse y.reverse).reverse
    have hle := editDist_le_cost (C := C) s
    rw [editScript_src_reverse, editScript_tgt_reverse, editScript_cost_reverse,
      hopt.1, hopt.2.1, hopt.2.2, List.reverse_reverse, List.reverse_reverse] at hle
    exact hle

/-- Right-append recurrence for unit-cost Levenshtein distance (`editDist Costs.unit`). -/
theorem editDist_unit_snoc_snoc {α : Type*} [DecidableEq α]
    (x y : List α) (a b : α) :
    editDist Costs.unit (x ++ [a]) (y ++ [b]) =
      min ((if a = b then 0 else 1) + editDist Costs.unit x y)
        (min (1 + editDist Costs.unit x (y ++ [b]))
          (1 + editDist Costs.unit (x ++ [a]) y)) := by
  rw [← editDist_reverse Costs.unit (x ++ [a]) (y ++ [b]),
    List.reverse_append, List.reverse_append, List.reverse_singleton, List.reverse_singleton,
    List.singleton_append, List.singleton_append, editDist_cons_cons,
    Costs.unit_sub, Costs.unit_del, Costs.unit_ins,
    editDist_reverse Costs.unit x y]
  have h1 : editDist Costs.unit x.reverse (b :: y.reverse) =
      editDist Costs.unit x (y ++ [b]) := by
    rw [← editDist_reverse Costs.unit x (y ++ [b]), List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  have h2 : editDist Costs.unit (a :: x.reverse) y.reverse =
      editDist Costs.unit (x ++ [a]) y := by
    rw [← editDist_reverse Costs.unit (x ++ [a]) y, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  rw [h1, h2]

private theorem editDist_unit_nil_left {α : Type*} [DecidableEq α] (y : List α) :
    editDist Costs.unit [] y = y.length := by
  rw [editDist_nil_left]
  induction y with
  | nil => simp
  | cons b bs ih => simp [Costs.unit_ins, ih]; omega

private theorem editDist_unit_nil_right {α : Type*} [DecidableEq α] (x : List α) :
    editDist Costs.unit x [] = x.length := by
  rw [editDist_nil_right]
  induction x with
  | nil => simp
  | cons a as ih => simp [Costs.unit_del, ih]; omega

private theorem take_succ_ofFn {α : Type*} {n : ℕ} (p : Fin (n + 1) → α)
    (k : ℕ) (hk : k < n + 1) :
    (List.ofFn p).take (k + 1) = (List.ofFn p).take k ++ [p ⟨k, hk⟩] := by
  have hlen : k < (List.ofFn p).length := by simp [hk]
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.getElem_ofFn]

/-- Dyadic helper `levenshtein_min(a, x) = min(a + 1, x)` from Algorithm 7
(`alg:levenshtein`, `main.tex:555-557`). -/
def levenshteinMin (a x : ℕ) : ℕ :=
  min (a + 1) x

/-- Row-transition function `levenshtein_next(a, (i, x))` from Algorithm 7
(`alg:levenshtein`, `main.tex:559-562`). -/
def levenshteinNext {n : ℕ} (a : Fin (n + 1) → ℕ) (ix : ℕ × (Fin (n + 1) → ℕ)) :
    Fin (n + 1) → ℕ :=
  let a' : Fin n → ℕ := fun k ↦ min (a k.castSucc + ix.2 k.succ) (a k.succ + 1)
  scan levenshteinMin (min (ix.1 + ix.2 0) (a 0 + 1)) a'

/-- Repaired Algorithm 7 (`alg:levenshtein`, `main.tex:551-572`) using 0-based index ramps
`[0, ..., Q - 1]` and `[1, ..., P - 1]` and extracting the terminal `Q`-th entry. -/
def levenshteinFast {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) ℕ) : ℕ :=
  let vInit : Fin (n + 1) → ℕ := scan₁ levenshteinMin fun j : Fin (n + 1) ↦ j.val + d 0 j
  (fold levenshteinNext vInit fun i : Fin m ↦ (i.val + 1, d i.succ)) (Fin.last n)

/-- Literal pseudocode of Algorithm 7 (`alg:levenshtein`, `main.tex:564-570`) using the paper's
1-based index ramps `ι_{1..Q} = [1, ..., Q]` and `ι_{2..P} = [2, ..., P]`, extracting the
terminal `Q`-th entry. -/
def levenshteinFastLiteral {m n : ℕ} (d : Matrix (Fin (m + 1)) (Fin (n + 1)) ℕ) : ℕ :=
  let vInit : Fin (n + 1) → ℕ := scan₁ levenshteinMin fun j : Fin (n + 1) ↦ (j.val + 1) + d 0 j
  (fold levenshteinNext vInit fun i : Fin m ↦ (i.val + 2, d i.succ)) (Fin.last n)

/-- Initial row invariant of `levenshteinFast`: `vInit j` equals the Levenshtein distance between
the 1-character prefix `[p 0]` and the `(j + 1)`-character prefix of `q`. -/
private theorem levenshteinFast_row0 {α : Type*} [DecidableEq α] {m n : ℕ}
    (p : Fin (m + 1) → α) (q : Fin (n + 1) → α) :
    scan₁ levenshteinMin (fun j : Fin (n + 1) ↦ j.val + iversonMatrix p q 0 j) =
      fun j : Fin (n + 1) ↦
        editDist Costs.unit ((List.ofFn p).take 1) ((List.ofFn q).take (j.val + 1)) := by
  symm
  refine eq_scan₁_of_rec ?_ ?_
  · simp only [Fin.val_zero, zero_add]
    rw [take_succ_ofFn p 0 (Nat.zero_lt_succ m), take_succ_ofFn q 0 (Nat.zero_lt_succ n)]
    simp only [List.take_zero, List.nil_append, iversonMatrix, Matrix.of_apply]
    have hp0 : p ⟨0, Nat.zero_lt_succ m⟩ = p 0 := rfl
    have hq0 : q ⟨0, Nat.zero_lt_succ n⟩ = q 0 := rfl
    rw [hp0, hq0]
    have h := editDist_unit_snoc_snoc ([] : List α) ([] : List α) (p 0) (q 0)
    simp only [List.nil_append, editDist_nil_nil, editDist_unit_nil_left, editDist_unit_nil_right,
      List.length_singleton, add_zero] at h
    rw [h]
    split_ifs <;> omega
  · intro j
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [take_succ_ofFn p 0 (Nat.zero_lt_succ m),
      take_succ_ofFn q (j.val + 1) j.succ.isLt]
    simp only [List.take_zero, List.nil_append]
    have hrec := editDist_unit_snoc_snoc ([] : List α) ((List.ofFn q).take (j.val + 1))
      (p 0) (q j.succ)
    simp only [List.nil_append, editDist_unit_nil_left, List.length_take, List.length_ofFn] at hrec
    have hmin1 : min (j.val + 1) (n + 1) = j.val + 1 :=
      Nat.min_eq_left (Nat.le_of_lt j.succ.isLt)
    have hmin2 : ((List.ofFn q).take (j.val + 1) ++ [q j.succ]).length = j.val + 2 := by
      simp
    rw [hmin1, hmin2] at hrec
    have hp0 : p ⟨0, Nat.zero_lt_succ m⟩ = p 0 := rfl
    have hq_succ : q ⟨j.val + 1, j.succ.isLt⟩ = q j.succ := rfl
    rw [hp0, hq_succ, hrec]
    unfold levenshteinMin iversonMatrix
    simp only [Matrix.of_apply]
    split_ifs <;> omega

/-- Row-transition invariant of `levenshteinFast`. -/
private theorem levenshteinNext_editDist_row {α : Type*} [DecidableEq α] {m n : ℕ}
    (p : Fin (m + 1) → α) (q : Fin (n + 1) → α) (i : Fin m) :
    levenshteinNext
        (fun j : Fin (n + 1) ↦
          editDist Costs.unit ((List.ofFn p).take (i.val + 1)) ((List.ofFn q).take (j.val + 1)))
        (i.val + 1, iversonMatrix p q i.succ) =
      fun j : Fin (n + 1) ↦
        editDist Costs.unit ((List.ofFn p).take (i.val + 2)) ((List.ofFn q).take (j.val + 1)) := by
  symm
  refine eq_scan_of_rec ?_ ?_
  · simp only [Fin.val_zero, zero_add]
    rw [take_succ_ofFn p (i.val + 1) i.succ.isLt, take_succ_ofFn q 0 (Nat.zero_lt_succ n)]
    simp only [List.take_zero, List.nil_append]
    have hrec := editDist_unit_snoc_snoc ((List.ofFn p).take (i.val + 1)) ([] : List α)
      (p i.succ) (q 0)
    simp only [List.nil_append, editDist_unit_nil_right, List.length_take, List.length_ofFn] at hrec
    have hmin1 : min (i.val + 1) (m + 1) = i.val + 1 :=
      Nat.min_eq_left (Nat.le_of_lt i.succ.isLt)
    have hmin2 : ((List.ofFn p).take (i.val + 1) ++ [p i.succ]).length = i.val + 2 := by
      simp
    rw [hmin1, hmin2] at hrec
    have hp_succ : p ⟨i.val + 1, i.succ.isLt⟩ = p i.succ := rfl
    have hq_zero : q ⟨0, Nat.zero_lt_succ n⟩ = q 0 := rfl
    rw [hp_succ, hq_zero, hrec]
    simp only [iversonMatrix, Matrix.of_apply]
    split_ifs <;> omega
  · intro j
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [take_succ_ofFn p (i.val + 1) i.succ.isLt, take_succ_ofFn q (j.val + 1) j.succ.isLt]
    have hp_succ : p ⟨i.val + 1, i.succ.isLt⟩ = p i.succ := rfl
    have hq_succ : q ⟨j.val + 1, j.succ.isLt⟩ = q j.succ := rfl
    rw [hp_succ, hq_succ, editDist_unit_snoc_snoc]
    unfold levenshteinMin iversonMatrix
    simp only [Matrix.of_apply]
    have hp_eq : (List.ofFn p).take (i.val + 1) ++ [p i.succ] =
        (List.ofFn p).take (i.val + 2) := (take_succ_ofFn p (i.val + 1) i.succ.isLt).symm
    have hq_eq : (List.ofFn q).take (j.val + 1) ++ [q j.succ] =
        (List.ofFn q).take (j.val + 2) := (take_succ_ofFn q (j.val + 1) j.succ.isLt).symm
    rw [hp_eq, hq_eq]
    split_ifs <;> omega

private theorem fold_levenshteinNext_eq_editDist_row {α : Type*} [DecidableEq α] {m n : ℕ}
    (p : Fin (m + 1) → α) (q : Fin (n + 1) → α) :
    ∀ (k : ℕ) (hk : k ≤ m),
      fold levenshteinNext
        (scan₁ levenshteinMin fun j : Fin (n + 1) ↦ j.val + iversonMatrix p q 0 j)
        (fun i : Fin k ↦ (i.val + 1, iversonMatrix p q ⟨i.val + 1, by omega⟩)) =
      fun j : Fin (n + 1) ↦
        editDist Costs.unit ((List.ofFn p).take (k + 1)) ((List.ofFn q).take (j.val + 1))
  | 0, _ => by
    rw [fold_zero]
    exact levenshteinFast_row0 p q
  | k + 1, hk => by
    rw [fold_succ]
    have ih := fold_levenshteinNext_eq_editDist_row p q k (Nat.le_of_succ_le hk)
    have hinit : Fin.init (fun i : Fin (k + 1) ↦
        (i.val + 1, iversonMatrix p q ⟨i.val + 1, by omega⟩)) =
        fun i : Fin k ↦ (i.val + 1, iversonMatrix p q ⟨i.val + 1, by omega⟩) := rfl
    rw [hinit, ih]
    let k₀ : Fin m := ⟨k, hk⟩
    exact levenshteinNext_editDist_row p q k₀

/-- **Repaired Algorithm 7 (`alg:levenshtein`, `main.tex:551-572`) Correctness**:
with 0-based index ramps `[0, ..., Q - 1]` and `[1, ..., P - 1]`, `levenshteinFast` computes
the exact Levenshtein distance `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`. -/
theorem levenshteinFast_eq_editDist {α : Type*} [DecidableEq α] {m n : ℕ}
    (p : Fin (m + 1) → α) (q : Fin (n + 1) → α) :
    levenshteinFast (iversonMatrix p q) =
      editDist Costs.unit (List.ofFn p) (List.ofFn q) := by
  unfold levenshteinFast
  have hrow := fold_levenshteinNext_eq_editDist_row p q m le_rfl
  have hfun : (fun i : Fin m ↦ (i.val + 1, iversonMatrix p q ⟨i.val + 1, by omega⟩)) =
      (fun i : Fin m ↦ (i.val + 1, iversonMatrix p q i.succ)) := rfl
  rw [hfun] at hrow
  have hval := congrFun hrow (Fin.last n)
  simp only [Fin.val_last, List.take_of_length_le (by simp : (List.ofFn p).length ≤ m + 1),
    List.take_of_length_le (by simp : (List.ofFn q).length ≤ n + 1)] at hval
  exact hval

/-- Variational edit-script optimality of `levenshteinFast`, directly via `CslibFrontier`. -/
theorem isLeast_levenshteinFast {α : Type*} [DecidableEq α] {m n : ℕ}
    (p : Fin (m + 1) → α) (q : Fin (n + 1) → α) :
    IsLeast { c : ℕ | ∃ s : EditScript α,
      s.src = List.ofFn p ∧ s.tgt = List.ofFn q ∧ s.cost Costs.unit = c }
      (levenshteinFast (iversonMatrix p q)) := by
  rw [levenshteinFast_eq_editDist]
  exact isLeast_editDist Costs.unit (List.ofFn p) (List.ofFn q)

private theorem scan_levenshteinMin_add_one {n : ℕ} (t₀ : ℕ) (x : Fin n → ℕ) :
    scan levenshteinMin (t₀ + 1) (fun k ↦ x k + 1) =
      fun j ↦ scan levenshteinMin t₀ x j + 1 := by
  symm
  refine eq_scan_of_rec (by simp) fun k ↦ ?_
  rw [scan_succ]
  unfold levenshteinMin
  omega

private theorem levenshteinNext_add_one {n : ℕ} (a : Fin (n + 1) → ℕ)
    (i : ℕ) (x : Fin (n + 1) → ℕ) :
    levenshteinNext (fun j ↦ a j + 1) (i + 1, x) =
      fun j ↦ levenshteinNext a (i, x) j + 1 := by
  unfold levenshteinNext
  have h0 : min (i + 1 + x 0) (a 0 + 1 + 1) = min (i + x 0) (a 0 + 1) + 1 := by omega
  have h1 : (fun k : Fin n ↦ min (a k.castSucc + 1 + x k.succ) (a k.succ + 1 + 1)) =
      (fun k : Fin n ↦ min (a k.castSucc + x k.succ) (a k.succ + 1) + 1) := by
    funext k; omega
  rw [h0, h1, scan_levenshteinMin_add_one]

/-- Exact `+1` shift law for the literal 1-based Algorithm 7 pseudocode (`main.tex:551-572`):
on every matrix `d`, `levenshteinFastLiteral d = levenshteinFast d + 1`. -/
theorem levenshteinFastLiteral_eq_succ_fast {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) ℕ) :
    levenshteinFastLiteral d = levenshteinFast d + 1 := by
  unfold levenshteinFastLiteral levenshteinFast
  have hv : (scan₁ levenshteinMin fun j : Fin (n + 1) ↦ j.val + 1 + d 0 j) =
      fun j ↦ (scan₁ levenshteinMin fun j : Fin (n + 1) ↦ j.val + d 0 j) j + 1 := by
    rw [scan₁_eq_scan, scan₁_eq_scan]
    have h0 : (0 : Fin (n + 1)).val + 1 + d 0 0 = (0 : Fin (n + 1)).val + d 0 0 + 1 := by omega
    have ht : Fin.tail (fun j : Fin (n + 1) ↦ j.val + 1 + d 0 j) =
        fun k : Fin n ↦ Fin.tail (fun j : Fin (n + 1) ↦ j.val + d 0 j) k + 1 := by
      funext k
      simp only [Fin.tail]
      omega
    rw [h0, ht, scan_levenshteinMin_add_one]
  have hfold : ∀ (k : ℕ) (init : Fin (n + 1) → ℕ) (rows : Fin k → ℕ × (Fin (n + 1) → ℕ)),
      fold levenshteinNext (fun j ↦ init j + 1) (fun i ↦ ((rows i).1 + 1, (rows i).2)) =
        fun j ↦ fold levenshteinNext init rows j + 1 := by
    intro k
    induction k with
    | zero => intro init _; rw [fold_zero, fold_zero]
    | succ k ih =>
      intro init rows
      rw [fold_cons, fold_cons, levenshteinNext_add_one]
      exact ih (levenshteinNext init (rows 0)) (Fin.tail rows)
  have h := hfold m (scan₁ levenshteinMin fun j : Fin (n + 1) ↦ j.val + d 0 j)
    (fun i : Fin m ↦ (i.val + 1, d i.succ))
  rw [hv]
  exact congrFun h (Fin.last n)

/-- **Formalization Note (Algorithm 7, `alg:levenshtein`, `main.tex:551-572`)**:
for every nonempty pair of strings `p, q`, the literal 1-based pseudocode of Algorithm 7
evaluates to `editDist Costs.unit (List.ofFn p) (List.ofFn q) + 1`. -/
theorem levenshteinFastLiteral_eq_succ_editDist {α : Type*} [DecidableEq α] {m n : ℕ}
    (p : Fin (m + 1) → α) (q : Fin (n + 1) → α) :
    levenshteinFastLiteral (iversonMatrix p q) =
      editDist Costs.unit (List.ofFn p) (List.ofFn q) + 1 := by
  rw [levenshteinFastLiteral_eq_succ_fast, levenshteinFast_eq_editDist]

/-- Universal disproof of the literal 1-based Algorithm 7 pseudocode (`main.tex:551-572`):
for all nonempty sequences `p, q`, the literal algorithm never equals the Levenshtein distance. -/
theorem levenshteinFastLiteral_ne_editDist {α : Type*} [DecidableEq α] {m n : ℕ}
    (p : Fin (m + 1) → α) (q : Fin (n + 1) → α) :
    levenshteinFastLiteral (iversonMatrix p q) ≠
      editDist Costs.unit (List.ofFn p) (List.ofFn q) := by
  rw [levenshteinFastLiteral_eq_succ_editDist]
  exact Nat.succ_ne_self _

/-- Concrete non-degenerate counterexample to literal Algorithm 7 (`main.tex:551-572`) and
verification of the repaired 0-based algorithm on the identical 2-symbol strings `[0, 1]` and
`[0, 1]`, as well as on `[0, 1, 2]` vs `[0, 2, 1]`. -/
theorem levenshteinFastLiteral_counterexample :
    let p : Fin 2 → ℕ := ![0, 1]
    let u : Fin 3 → ℕ := ![0, 1, 2]
    let v : Fin 3 → ℕ := ![0, 2, 1]
    editDist Costs.unit (List.ofFn p) (List.ofFn p) = 0 ∧
    levenshteinFastLiteral (iversonMatrix p p) = 1 ∧
    levenshteinFast (iversonMatrix p p) = 0 ∧
    editDist Costs.unit (List.ofFn u) (List.ofFn v) = 2 ∧
    levenshteinFastLiteral (iversonMatrix u v) = 3 ∧
    levenshteinFast (iversonMatrix u v) = 2 := by
  intro p u v
  have hp : editDist Costs.unit (List.ofFn p) (List.ofFn p) = 0 := by
    have h0 : List.ofFn p = [0, 1] := by rfl
    rw [h0]
    simp [editDist_cons_cons, editDist_nil_nil, Costs.unit_sub, Costs.unit_del, Costs.unit_ins]
  have huv : editDist Costs.unit (List.ofFn u) (List.ofFn v) = 2 := by
    have hu : List.ofFn u = [0, 1, 2] := by rfl
    have hv : List.ofFn v = [0, 2, 1] := by rfl
    rw [hu, hv]
    simp [editDist_cons_cons, editDist_cons_nil, editDist_nil_cons, editDist_nil_nil,
      Costs.unit_sub, Costs.unit_del, Costs.unit_ins]
  refine ⟨hp, ?_, ?_, huv, ?_, ?_⟩
  · rw [levenshteinFastLiteral_eq_succ_editDist, hp]
  · rw [levenshteinFast_eq_editDist, hp]
  · rw [levenshteinFastLiteral_eq_succ_editDist, huv]
  · rw [levenshteinFast_eq_editDist, huv]

end Papers.arxiv_2404_05708
