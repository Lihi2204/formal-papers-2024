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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_05708.Coupling
public import Papers.arxiv_2404_05708.ScanFold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Discrete Fréchet Distance Algorithms and Theorem 1 (Sections 2–4)

Formalization of all five discrete Fréchet distance algorithms and Theorem 1 (`thm:fast`,
`main.tex:265-384`), plus the batched padded evaluation scheme of Section 4 (`main.tex:394`),
for Nis Meinert, *Walking Your Frog Fast in 4 LoC* (`arXiv:2404.05708`):

* Algorithm 1 (`alg:vanilla`, `main.tex:207-236`): top-down memoized recursion (both polymorphic
  `Option`-memoized and literal `-1`-sentinel real-valued versions).
* Algorithm 2 (`alg:fast`, `main.tex:271-288`): the 4-line scan/fold Fast Fréchet Distance
  algorithm.
* Algorithm 3 (`alg:no_recursion`, `main.tex:308-334`): bottom-up iterative dynamic programming.
* Algorithm 4 (`alg:inplace`, `main.tex:340-357`): branchless in-place matrix transformation.
* Algorithm 5 (`alg:linear`, `main.tex:364-383`): branchless linear-memory imperative loop.

Time complexity (`O(PQ)` precomputed and `O(D'PQ)` lazy) is tracked using
`Cslib.Algorithms.Lean.TimeM`, and linear working memory (`O(Q)`) is established via explicit
row-streaming state size.

## Main definitions

* `Papers.arxiv_2404_05708.frechetVanillaMemo`, `frechetVanillaSentinel`: Algorithm 1.
* `Papers.arxiv_2404_05708.frechetMaxMin`, `frechetNext`, `frechetFast`: Algorithm 2.
* `Papers.arxiv_2404_05708.frechetNoRecursionTable`, `frechetNoRecursion`: Algorithm 3.
* `Papers.arxiv_2404_05708.frechetInplaceTable`, `frechetInplace`: Algorithm 4.
* `Papers.arxiv_2404_05708.frechetLinearStep`, `frechetLinear`: Algorithm 5.
* `Papers.arxiv_2404_05708.frechetFastTimed`, `frechetNoRecursionTimed`: `TimeM ℕ` cost models.
* `Papers.arxiv_2404_05708.frechetFastBatch`: padded batch evaluation across `B` curves.

## Main results

* `frechetVanillaMemo_eq_discreteFrechetDist`, `frechetVanillaSentinel_eq_discreteFrechetDist`:
  correctness of Algorithm 1.
* `frechetNoRecursionTable_eq_dpMatrix`, `frechetNoRecursion_eq_discreteFrechetDist`:
  correctness and prefix optimality of Algorithm 3 (`main.tex:301`).
* `frechetInplaceTable_eq_dpMatrix`, `frechetInplace_eq_discreteFrechetDist`:
  correctness of Algorithm 4.
* `frechetLinear_eq_frechetFast`, `frechetLinear_eq_discreteFrechetDist`:
  correctness of Algorithm 5.
* `frechetFast_eq_discreteFrechetDist`, `isLeast_frechetFast`: Theorem 1 functional correctness.
* `frechetFastTimed_ret`, `frechetFastTimed_time`, `frechetFastTimed_time_precomputed_le`,
  `frechetFastTimed_time_lazy_le`: Theorem 1 time complexity (`O(PQ)` / `O(D'PQ)`).
* `frechetFastStream_ret`, `frechetFastStream_peakSpace`: Theorem 1 linear memory (`O(Q)`).
* `frechetFastBatch_eq`: correctness of padded batched SIMD/SIMT evaluation (`main.tex:394`).
-/

public section

namespace Papers.arxiv_2404_05708

open Cslib.Algorithms.Lean

/-! ### Algorithm 1 (`alg:vanilla`, `main.tex:207-236`) -/

private def setEntry {α : Type*} {m n : ℕ} (M : Matrix (Fin (m + 1)) (Fin (n + 1)) α)
    (i : Fin (m + 1)) (j : Fin (n + 1)) (v : α) : Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
  Matrix.of fun a b ↦ if a = i ∧ b = j then v else M a b

private def evalVanillaMemo {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (i j : ℕ) → i ≤ m → j ≤ n → Matrix (Fin (m + 1)) (Fin (n + 1)) (Option α) →
    α × Matrix (Fin (m + 1)) (Fin (n + 1)) (Option α)
  | 0, 0, _, _, M =>
      match M 0 0 with
      | some v => (v, M)
      | none => (d 0 0, setEntry M 0 0 (some (d 0 0)))
  | i + 1, 0, hi, _, M =>
      let idxI : Fin (m + 1) := ⟨i + 1, Nat.lt_succ_of_le hi⟩
      match M idxI 0 with
      | some v => (v, M)
      | none =>
          let res := evalVanillaMemo d i 0 (Nat.le_of_succ_le hi) (Nat.zero_le n) M
          let val := max res.1 (d idxI 0)
          (val, setEntry res.2 idxI 0 (some val))
  | 0, j + 1, _, hj, M =>
      let idxJ : Fin (n + 1) := ⟨j + 1, Nat.lt_succ_of_le hj⟩
      match M 0 idxJ with
      | some v => (v, M)
      | none =>
          let res := evalVanillaMemo d 0 j (Nat.zero_le m) (Nat.le_of_succ_le hj) M
          let val := max res.1 (d 0 idxJ)
          (val, setEntry res.2 0 idxJ (some val))
  | i + 1, j + 1, hi, hj, M =>
      let idxI : Fin (m + 1) := ⟨i + 1, Nat.lt_succ_of_le hi⟩
      let idxJ : Fin (n + 1) := ⟨j + 1, Nat.lt_succ_of_le hj⟩
      match M idxI idxJ with
      | some v => (v, M)
      | none =>
          let r1 := evalVanillaMemo d i (j + 1) (Nat.le_of_succ_le hi) hj M
          let r2 := evalVanillaMemo d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj) r1.2
          let r3 := evalVanillaMemo d (i + 1) j hi (Nat.le_of_succ_le hj) r2.2
          let val := max (min r1.1 (min r2.1 r3.1)) (d idxI idxJ)
          (val, setEntry r3.2 idxI idxJ (some val))

/-- Top-down memoized recursive discrete Fréchet distance algorithm (`alg:vanilla`,
`main.tex:207-236`) over any linear order, using an `Option` memoization table. -/
def frechetVanillaMemo {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : α :=
  (evalVanillaMemo d m n le_rfl le_rfl (Matrix.of fun _ _ ↦ none)).1

private def MemoConsistent {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α)
    (M : Matrix (Fin (m + 1)) (Fin (n + 1)) (Option α)) : Prop :=
  ∀ a b v, M a b = some v → v = dpMatrix d a b

private theorem memoConsistent_setEntry {α : Type*} [LinearOrder α] {m n : ℕ}
    {d : Matrix (Fin (m + 1)) (Fin (n + 1)) α}
    {M : Matrix (Fin (m + 1)) (Fin (n + 1)) (Option α)}
    (hM : MemoConsistent d M) (i : Fin (m + 1)) (j : Fin (n + 1)) {val : α}
    (hval : val = dpMatrix d i j) :
    MemoConsistent d (setEntry M i j (some val)) := by
  intro a b v hv
  simp only [setEntry, Matrix.of_apply] at hv
  split_ifs at hv with h
  · rcases h with ⟨rfl, rfl⟩
    exact (Option.some.inj hv).symm.trans hval
  · exact hM a b v hv

private theorem evalVanillaMemo_spec {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    ∀ (i j : ℕ) (hi : i ≤ m) (hj : j ≤ n)
      (M : Matrix (Fin (m + 1)) (Fin (n + 1)) (Option α)),
      MemoConsistent d M →
      (evalVanillaMemo d i j hi hj M).1 =
        dpMatrix d ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ ∧
      MemoConsistent d (evalVanillaMemo d i j hi hj M).2
  | 0, 0, _, _, M, hM => by
    unfold evalVanillaMemo
    cases h : M 0 0 with
    | some v => exact ⟨hM 0 0 v h, hM⟩
    | none =>
      refine ⟨(dpMatrix_zero_zero d).symm, ?_⟩
      exact memoConsistent_setEntry hM 0 0 (dpMatrix_zero_zero d).symm
  | i + 1, 0, hi, _, M, hM => by
    let idxI : Fin (m + 1) := ⟨i + 1, Nat.lt_succ_of_le hi⟩
    let i₀ : Fin m := ⟨i, hi⟩
    have hidx : idxI = i₀.succ := Fin.ext rfl
    unfold evalVanillaMemo
    dsimp only
    cases h : M idxI 0 with
    | some v => exact ⟨hM idxI 0 v h, hM⟩
    | none =>
      have hrec := evalVanillaMemo_spec d i 0 (Nat.le_of_succ_le hi) (Nat.zero_le n) M hM
      have hval : max (evalVanillaMemo d i 0 (Nat.le_of_succ_le hi) (Nat.zero_le n) M).1
          (d idxI 0) = dpMatrix d idxI 0 := by
        rw [hrec.1, hidx, dpMatrix_succ_zero]
        rfl
      exact ⟨hval, memoConsistent_setEntry hrec.2 idxI 0 hval⟩
  | 0, j + 1, _, hj, M, hM => by
    let idxJ : Fin (n + 1) := ⟨j + 1, Nat.lt_succ_of_le hj⟩
    let j₀ : Fin n := ⟨j, hj⟩
    have hidx : idxJ = j₀.succ := Fin.ext rfl
    unfold evalVanillaMemo
    dsimp only
    cases h : M 0 idxJ with
    | some v => exact ⟨hM 0 idxJ v h, hM⟩
    | none =>
      have hrec := evalVanillaMemo_spec d 0 j (Nat.zero_le m) (Nat.le_of_succ_le hj) M hM
      have hval : max (evalVanillaMemo d 0 j (Nat.zero_le m) (Nat.le_of_succ_le hj) M).1
          (d 0 idxJ) = dpMatrix d 0 idxJ := by
        rw [hrec.1, hidx, dpMatrix_zero_succ]
        rfl
      exact ⟨hval, memoConsistent_setEntry hrec.2 0 idxJ hval⟩
  | i + 1, j + 1, hi, hj, M, hM => by
    let idxI : Fin (m + 1) := ⟨i + 1, Nat.lt_succ_of_le hi⟩
    let idxJ : Fin (n + 1) := ⟨j + 1, Nat.lt_succ_of_le hj⟩
    let i₀ : Fin m := ⟨i, hi⟩
    let j₀ : Fin n := ⟨j, hj⟩
    have hidxI : idxI = i₀.succ := Fin.ext rfl
    have hidxJ : idxJ = j₀.succ := Fin.ext rfl
    unfold evalVanillaMemo
    dsimp only
    cases h : M idxI idxJ with
    | some v => exact ⟨hM idxI idxJ v h, hM⟩
    | none =>
      have h1 := evalVanillaMemo_spec d i (j + 1) (Nat.le_of_succ_le hi) hj M hM
      have h2 := evalVanillaMemo_spec d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
        (evalVanillaMemo d i (j + 1) (Nat.le_of_succ_le hi) hj M).2 h1.2
      have h3 := evalVanillaMemo_spec d (i + 1) j hi (Nat.le_of_succ_le hj)
        (evalVanillaMemo d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
          (evalVanillaMemo d i (j + 1) (Nat.le_of_succ_le hi) hj M).2).2 h2.2
      have hval : max (min (evalVanillaMemo d i (j + 1) (Nat.le_of_succ_le hi) hj M).1
          (min (evalVanillaMemo d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
              (evalVanillaMemo d i (j + 1) (Nat.le_of_succ_le hi) hj M).2).1
            (evalVanillaMemo d (i + 1) j hi (Nat.le_of_succ_le hj)
              (evalVanillaMemo d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
                (evalVanillaMemo d i (j + 1) (Nat.le_of_succ_le hi) hj M).2).2).1))
          (d idxI idxJ) = dpMatrix d idxI idxJ := by
        rw [h1.1, h2.1, h3.1, hidxI, hidxJ, dpMatrix_succ_succ]
        rfl
      exact ⟨hval, memoConsistent_setEntry h3.2 idxI idxJ hval⟩

/-- Algorithm 1 (`alg:vanilla`) computes `discreteFrechetDist d`. -/
theorem frechetVanillaMemo_eq_discreteFrechetDist {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    frechetVanillaMemo d = discreteFrechetDist d := by
  have h0 : MemoConsistent d (Matrix.of fun _ _ ↦ (none : Option α)) := by
    intro a b v hv
    simp at hv
  rw [discreteFrechetDist_eq_dpMatrix_last]
  exact (evalVanillaMemo_spec d m n le_rfl le_rfl _ h0).1

private noncomputable def evalVanillaSentinel {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    (i j : ℕ) → i ≤ m → j ≤ n → Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ →
    ℝ × Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ
  | 0, 0, _, _, M =>
      if M 0 0 > -1 then (M 0 0, M)
      else (d 0 0, setEntry M 0 0 (d 0 0))
  | i + 1, 0, hi, _, M =>
      let idxI : Fin (m + 1) := ⟨i + 1, Nat.lt_succ_of_le hi⟩
      if M idxI 0 > -1 then (M idxI 0, M)
      else
        let res := evalVanillaSentinel d i 0 (Nat.le_of_succ_le hi) (Nat.zero_le n) M
        let val := max res.1 (d idxI 0)
        (val, setEntry res.2 idxI 0 val)
  | 0, j + 1, _, hj, M =>
      let idxJ : Fin (n + 1) := ⟨j + 1, Nat.lt_succ_of_le hj⟩
      if M 0 idxJ > -1 then (M 0 idxJ, M)
      else
        let res := evalVanillaSentinel d 0 j (Nat.zero_le m) (Nat.le_of_succ_le hj) M
        let val := max res.1 (d 0 idxJ)
        (val, setEntry res.2 0 idxJ val)
  | i + 1, j + 1, hi, hj, M =>
      let idxI : Fin (m + 1) := ⟨i + 1, Nat.lt_succ_of_le hi⟩
      let idxJ : Fin (n + 1) := ⟨j + 1, Nat.lt_succ_of_le hj⟩
      if M idxI idxJ > -1 then (M idxI idxJ, M)
      else
        let r1 := evalVanillaSentinel d i (j + 1) (Nat.le_of_succ_le hi) hj M
        let r2 := evalVanillaSentinel d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj) r1.2
        let r3 := evalVanillaSentinel d (i + 1) j hi (Nat.le_of_succ_le hj) r2.2
        let val := max (min r1.1 (min r2.1 r3.1)) (d idxI idxJ)
        (val, setEntry r3.2 idxI idxJ val)

/-- Real-valued Algorithm 1 (`alg:vanilla`, `main.tex:207-236`) using the `-1` memoization
sentinel on `M : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ`. -/
noncomputable def frechetVanillaSentinel {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  (evalVanillaSentinel d m n le_rfl le_rfl (Matrix.of fun _ _ ↦ -1)).1

private def SentinelConsistent {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ)
    (M : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ∀ a b, M a b = -1 ∨ M a b = dpMatrix d a b

private theorem sentinelConsistent_setEntry {m n : ℕ}
    {d : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ}
    {M : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ}
    (hM : SentinelConsistent d M) (i : Fin (m + 1)) (j : Fin (n + 1)) {val : ℝ}
    (hval : val = dpMatrix d i j) :
    SentinelConsistent d (setEntry M i j val) := by
  intro a b
  simp only [setEntry, Matrix.of_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact Or.inr hval
  · exact hM a b

private theorem evalVanillaSentinel_spec {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    ∀ (i j : ℕ) (hi : i ≤ m) (hj : j ≤ n)
      (M : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ),
      SentinelConsistent d M →
      (evalVanillaSentinel d i j hi hj M).1 =
        dpMatrix d ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ ∧
      SentinelConsistent d (evalVanillaSentinel d i j hi hj M).2
  | 0, 0, _, _, M, hM => by
    unfold evalVanillaSentinel
    split_ifs with h
    · rcases hM 0 0 with heq | heq
      · linarith
      · exact ⟨heq, hM⟩
    · exact ⟨(dpMatrix_zero_zero d).symm,
        sentinelConsistent_setEntry hM 0 0 (dpMatrix_zero_zero d).symm⟩
  | i + 1, 0, hi, _, M, hM => by
    let idxI : Fin (m + 1) := ⟨i + 1, Nat.lt_succ_of_le hi⟩
    let i₀ : Fin m := ⟨i, hi⟩
    have hidx : idxI = i₀.succ := Fin.ext rfl
    unfold evalVanillaSentinel
    dsimp only
    split_ifs with h
    · rcases hM idxI 0 with heq | heq
      · linarith
      · exact ⟨heq, hM⟩
    · have hrec := evalVanillaSentinel_spec d i 0 (Nat.le_of_succ_le hi) (Nat.zero_le n) M hM
      have hval : max (evalVanillaSentinel d i 0 (Nat.le_of_succ_le hi) (Nat.zero_le n) M).1
          (d idxI 0) = dpMatrix d idxI 0 := by
        rw [hrec.1, hidx, dpMatrix_succ_zero]
        rfl
      exact ⟨hval, sentinelConsistent_setEntry hrec.2 idxI 0 hval⟩
  | 0, j + 1, _, hj, M, hM => by
    let idxJ : Fin (n + 1) := ⟨j + 1, Nat.lt_succ_of_le hj⟩
    let j₀ : Fin n := ⟨j, hj⟩
    have hidx : idxJ = j₀.succ := Fin.ext rfl
    unfold evalVanillaSentinel
    dsimp only
    split_ifs with h
    · rcases hM 0 idxJ with heq | heq
      · linarith
      · exact ⟨heq, hM⟩
    · have hrec := evalVanillaSentinel_spec d 0 j (Nat.zero_le m) (Nat.le_of_succ_le hj) M hM
      have hval : max (evalVanillaSentinel d 0 j (Nat.zero_le m) (Nat.le_of_succ_le hj) M).1
          (d 0 idxJ) = dpMatrix d 0 idxJ := by
        rw [hrec.1, hidx, dpMatrix_zero_succ]
        rfl
      exact ⟨hval, sentinelConsistent_setEntry hrec.2 0 idxJ hval⟩
  | i + 1, j + 1, hi, hj, M, hM => by
    let idxI : Fin (m + 1) := ⟨i + 1, Nat.lt_succ_of_le hi⟩
    let idxJ : Fin (n + 1) := ⟨j + 1, Nat.lt_succ_of_le hj⟩
    let i₀ : Fin m := ⟨i, hi⟩
    let j₀ : Fin n := ⟨j, hj⟩
    have hidxI : idxI = i₀.succ := Fin.ext rfl
    have hidxJ : idxJ = j₀.succ := Fin.ext rfl
    unfold evalVanillaSentinel
    dsimp only
    split_ifs with h
    · rcases hM idxI idxJ with heq | heq
      · linarith
      · exact ⟨heq, hM⟩
    · have h1 := evalVanillaSentinel_spec d i (j + 1) (Nat.le_of_succ_le hi) hj M hM
      have h2 := evalVanillaSentinel_spec d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
        (evalVanillaSentinel d i (j + 1) (Nat.le_of_succ_le hi) hj M).2 h1.2
      have h3 := evalVanillaSentinel_spec d (i + 1) j hi (Nat.le_of_succ_le hj)
        (evalVanillaSentinel d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
          (evalVanillaSentinel d i (j + 1) (Nat.le_of_succ_le hi) hj M).2).2 h2.2
      have hval : max (min (evalVanillaSentinel d i (j + 1) (Nat.le_of_succ_le hi) hj M).1
          (min (evalVanillaSentinel d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
              (evalVanillaSentinel d i (j + 1) (Nat.le_of_succ_le hi) hj M).2).1
            (evalVanillaSentinel d (i + 1) j hi (Nat.le_of_succ_le hj)
              (evalVanillaSentinel d i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
                (evalVanillaSentinel d i (j + 1) (Nat.le_of_succ_le hi) hj M).2).2).1))
          (d idxI idxJ) = dpMatrix d idxI idxJ := by
        rw [h1.1, h2.1, h3.1, hidxI, hidxJ, dpMatrix_succ_succ]
        rfl
      exact ⟨hval, sentinelConsistent_setEntry h3.2 idxI idxJ hval⟩

/-- The `-1`-sentinel real-valued Algorithm 1 (`alg:vanilla`) computes `discreteFrechetDist d`. -/
theorem frechetVanillaSentinel_eq_discreteFrechetDist {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ) :
    frechetVanillaSentinel d = discreteFrechetDist d := by
  have h0 : SentinelConsistent d (Matrix.of fun _ _ ↦ (-1 : ℝ)) := fun _ _ ↦ Or.inl rfl
  rw [discreteFrechetDist_eq_dpMatrix_last]
  exact (evalVanillaSentinel_spec d m n le_rfl le_rfl _ h0).1

/-! ### Algorithm 3 (`alg:no_recursion`, `main.tex:308-334`) -/

private def noRecCellStep {α : Type*} [LinearOrder α] {m n : ℕ}
    (d M : Matrix (Fin (m + 1)) (Fin (n + 1)) α)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
  let val :=
    if hi : i.val = 0 then
      if hj : j.val = 0 then d 0 0
      else max (M 0 ⟨j.val - 1, by omega⟩) (d i j)
    else
      if hj : j.val = 0 then max (M ⟨i.val - 1, by omega⟩ 0) (d i j)
      else
        max (min (M ⟨i.val - 1, by omega⟩ j)
          (min (M ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩)
            (M i ⟨j.val - 1, by omega⟩))) (d i j)
  setEntry M i j val

/-- Full dynamic programming table built bottom-up by Algorithm 3 (`alg:no_recursion`,
`main.tex:308-334`). -/
def frechetNoRecursionTable {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
  Fin.foldl (m + 1) (fun M i ↦ Fin.foldl (n + 1) (fun M' j ↦ noRecCellStep d M' i j) M) d

/-- Bottom-up recursion-free discrete Fréchet distance algorithm (`alg:no_recursion`,
`main.tex:308-334`). -/
def frechetNoRecursion {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : α :=
  frechetNoRecursionTable d (Fin.last m) (Fin.last n)

private theorem noRecCellStep_preserves {α : Type*} [LinearOrder α] {m n : ℕ}
    (d M : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin (m + 1)) (j : Fin (n + 1))
    (hinv : ∀ a : Fin (m + 1), ∀ b : Fin (n + 1),
      (a.val < i.val ∨ (a.val = i.val ∧ b.val < j.val)) → M a b = dpMatrix d a b) :
    ∀ a : Fin (m + 1), ∀ b : Fin (n + 1),
      (a.val < i.val ∨ (a.val = i.val ∧ b.val ≤ j.val)) →
      noRecCellStep d M i j a b = dpMatrix d a b := by
  intro a b hab
  unfold noRecCellStep setEntry
  simp only [Matrix.of_apply]
  by_cases heq : a = i ∧ b = j
  · rcases heq with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    by_cases hi : a.val = 0
    · by_cases hj : b.val = 0
      · have ha0 : a = 0 := Fin.ext hi
        have hb0 : b = 0 := Fin.ext hj
        subst ha0; subst hb0
        simp [dpMatrix_zero_zero]
      · have ha0 : a = 0 := Fin.ext hi
        let b₀ : Fin n := ⟨b.val - 1, by omega⟩
        have hb' : b = b₀.succ := Fin.ext (by simp [b₀]; omega)
        have hb0 : (⟨b.val - 1, by omega⟩ : Fin (n + 1)) = b₀.castSucc := Fin.ext rfl
        have hlt_b : b.val - 1 < b.val := Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos
        have hprev : M 0 ⟨b.val - 1, by omega⟩ = dpMatrix d 0 ⟨b.val - 1, by omega⟩ :=
          hinv 0 ⟨b.val - 1, by omega⟩ (Or.inr ⟨hi.symm, hlt_b⟩)
        simp only [hi, hj, ↓reduceDIte]
        rw [hprev, ha0, hb0, hb', dpMatrix_zero_succ]
    · by_cases hj : b.val = 0
      · have hb0 : b = 0 := Fin.ext hj
        let a₀ : Fin m := ⟨a.val - 1, by omega⟩
        have ha' : a = a₀.succ := Fin.ext (by simp [a₀]; omega)
        have ha0 : (⟨a.val - 1, by omega⟩ : Fin (m + 1)) = a₀.castSucc := Fin.ext rfl
        have hlt_a : a.val - 1 < a.val := Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.one_pos
        have hprev : M ⟨a.val - 1, by omega⟩ 0 = dpMatrix d ⟨a.val - 1, by omega⟩ 0 :=
          hinv ⟨a.val - 1, by omega⟩ 0 (Or.inl hlt_a)
        simp only [hi, hj, ↓reduceDIte]
        rw [hprev, hb0, ha0, ha', dpMatrix_succ_zero]
      · let a₀ : Fin m := ⟨a.val - 1, by omega⟩
        let b₀ : Fin n := ⟨b.val - 1, by omega⟩
        have ha' : a = a₀.succ := Fin.ext (by simp [a₀]; omega)
        have ha0 : (⟨a.val - 1, by omega⟩ : Fin (m + 1)) = a₀.castSucc := Fin.ext rfl
        have hb' : b = b₀.succ := Fin.ext (by simp [b₀]; omega)
        have hb0 : (⟨b.val - 1, by omega⟩ : Fin (n + 1)) = b₀.castSucc := Fin.ext rfl
        have hlt_a : a.val - 1 < a.val := Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.one_pos
        have hlt_b : b.val - 1 < b.val := Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos
        have h1 : M ⟨a.val - 1, by omega⟩ b = dpMatrix d ⟨a.val - 1, by omega⟩ b :=
          hinv ⟨a.val - 1, by omega⟩ b (Or.inl hlt_a)
        have h2 : M ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ =
            dpMatrix d ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ :=
          hinv ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ (Or.inl hlt_a)
        have h3 : M a ⟨b.val - 1, by omega⟩ = dpMatrix d a ⟨b.val - 1, by omega⟩ :=
          hinv a ⟨b.val - 1, by omega⟩ (Or.inr ⟨rfl, hlt_b⟩)
        simp only [hi, hj, ↓reduceDIte]
        rw [h1, h2, h3, ha0, hb0, ha', hb', dpMatrix_succ_succ]
  · simp only [heq, ↓reduceIte]
    refine hinv a b ?_
    rcases hab with hlt | ⟨haeq, hble⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨haeq, ?_⟩
      have hne : b ≠ j := fun hb ↦ heq ⟨Fin.ext haeq, hb⟩
      have : b.val ≠ j.val := fun h ↦ hne (Fin.ext h)
      omega

private theorem fin_foldl_inv {β : Type*} {N : ℕ} (f : β → Fin N → β)
    (P : (k : ℕ) → k ≤ N → β → Prop) (b₀ : β)
    (h0 : P 0 (Nat.zero_le N) b₀)
    (hstep : ∀ (i : Fin N) (b : β),
      P i.val (Nat.le_of_lt i.isLt) b → P (i.val + 1) i.isLt (f b i)) :
    P N le_rfl (Fin.foldl N f b₀) := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ N),
      P k hk (Fin.foldl k (fun acc j ↦ f acc ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) b₀) from
    h N le_rfl
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    rw [Fin.foldl_succ_last]
    exact hstep ⟨k, hk⟩ _ (ih (Nat.le_of_succ_le hk))

/-- Algorithm 3 (`alg:no_recursion`) computes the exact dynamic programming table `dpMatrix d`. -/
theorem frechetNoRecursionTable_eq_dpMatrix {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    frechetNoRecursionTable d = dpMatrix d := by
  have houter := fin_foldl_inv
    (f := fun M (i : Fin (m + 1)) ↦ Fin.foldl (n + 1) (fun M' j ↦ noRecCellStep d M' i j) M)
    (P := fun r _ M ↦ ∀ a : Fin (m + 1), ∀ b : Fin (n + 1), a.val < r → M a b = dpMatrix d a b)
    d
    (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim)
    (fun i M hM ↦ by
      have hinner := fin_foldl_inv
        (f := fun M' (j : Fin (n + 1)) ↦ noRecCellStep d M' i j)
        (P := fun c _ M' ↦ ∀ a : Fin (m + 1), ∀ b : Fin (n + 1),
          (a.val < i.val ∨ (a.val = i.val ∧ b.val < c)) → M' a b = dpMatrix d a b)
        M
        (fun a b hab ↦ by
          rcases hab with hlt | ⟨_, h0⟩
          · exact hM a b hlt
          · exact (Nat.not_lt_zero _ h0).elim)
        (fun j M' hM' a b hab ↦ by
          refine noRecCellStep_preserves d M' i j hM' a b ?_
          rcases hab with hlt | ⟨haeq, hlt⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨haeq, Nat.lt_succ_iff.mp hlt⟩)
      intro a b ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
      · exact hinner a b (Or.inl hlt)
      · exact hinner a b (Or.inr ⟨heq, b.isLt⟩))
  ext a b
  exact houter a b a.isLt

/-- Prefix optimality for Algorithm 3 (`main.tex:301`): every entry `(i, j)` of the bottom-up
table equals the discrete Fréchet distance of the prefix curves up to `(i, j)`. -/
theorem frechetNoRecursionTable_eq_prefix {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    frechetNoRecursionTable d i j = discreteFrechetDist (prefixMatrix d i j) := by
  rw [frechetNoRecursionTable_eq_dpMatrix, dpMatrix_eq_discreteFrechetDist_prefix]

/-- Algorithm 3 (`alg:no_recursion`) computes `discreteFrechetDist d`. -/
theorem frechetNoRecursion_eq_discreteFrechetDist {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    frechetNoRecursion d = discreteFrechetDist d := by
  unfold frechetNoRecursion
  rw [discreteFrechetDist_eq_dpMatrix_last, frechetNoRecursionTable_eq_dpMatrix]

/-! ### Algorithm 4 (`alg:inplace`, `main.tex:340-357`) -/

private def inplaceCellStep {α : Type*} [LinearOrder α] {m n : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin m) (j : Fin n) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
  setEntry M i.succ j.succ
    (max (min (M i.castSucc j.succ) (min (M i.castSucc j.castSucc) (M i.succ j.castSucc)))
      (M i.succ j.succ))

/-- Full matrix computed by the branchless in-place Algorithm 4 (`alg:inplace`,
`main.tex:340-357`). -/
def frechetInplaceTable {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
  let col0 := scan₁ max fun i ↦ d i 0
  let d1 : Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
    Matrix.of fun i j ↦ if j = 0 then col0 i else d i j
  let row0 := scan₁ max (d1 0)
  let d2 : Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
    Matrix.of fun i j ↦ if i = 0 then row0 j else d1 i j
  Fin.foldl m (fun M i ↦ Fin.foldl n (fun M' j ↦ inplaceCellStep M' i j) M) d2

/-- Branchless in-place discrete Fréchet distance algorithm (`alg:inplace`,
`main.tex:340-357`). -/
def frechetInplace {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : α :=
  frechetInplaceTable d (Fin.last m) (Fin.last n)

/-- Scanning column `0` with `max` yields column `0` of `dpMatrix`. -/
theorem scan₁_max_col_zero {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    scan₁ max (fun i ↦ d i 0) = fun i ↦ dpMatrix d i 0 := by
  symm
  exact eq_scan₁_of_rec (dpMatrix_zero_zero d) (fun i ↦ dpMatrix_succ_zero d i)

/-- Scanning row `0` with `max` yields row `0` of `dpMatrix`. -/
theorem scan₁_max_row_zero {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    scan₁ max (d 0) = dpMatrix d 0 := by
  symm
  exact eq_scan₁_of_rec (dpMatrix_zero_zero d) (fun j ↦ dpMatrix_zero_succ d j)

/-- Algorithm 4 (`alg:inplace`) transforms `d` in-place into `dpMatrix d`. -/
theorem frechetInplaceTable_eq_dpMatrix {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    frechetInplaceTable d = dpMatrix d := by
  let col0 := scan₁ max fun i ↦ d i 0
  let d1 : Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
    Matrix.of fun i j ↦ if j = 0 then col0 i else d i j
  let row0 := scan₁ max (d1 0)
  let d2 : Matrix (Fin (m + 1)) (Fin (n + 1)) α :=
    Matrix.of fun i j ↦ if i = 0 then row0 j else d1 i j
  have hd1_row0 : d1 0 = d 0 := by
    ext j
    simp only [d1, Matrix.of_apply]
    split_ifs with hj
    · subst hj
      exact scan₁_zero max (fun i ↦ d i 0)
    · rfl
  have hcol0 : ∀ i, col0 i = dpMatrix d i 0 := congrFun (scan₁_max_col_zero d)
  have hrow0 : ∀ j, row0 j = dpMatrix d 0 j := by
    intro j
    have : row0 = dpMatrix d 0 := by
      dsimp only [row0]
      rw [hd1_row0]
      exact scan₁_max_row_zero d
    exact congrFun this j
  have hd2_col0 : ∀ i, d2 i 0 = dpMatrix d i 0 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [d2, Matrix.of_apply, ↓reduceIte]; exact hrow0 0
    · intro i'
      have hne : i'.succ ≠ 0 := Fin.succ_ne_zero i'
      simp only [d2, d1, Matrix.of_apply, hne, ↓reduceIte]
      exact hcol0 i'.succ
  have hd2_row0 : ∀ j, d2 0 j = dpMatrix d 0 j := fun j ↦ by
    simp only [d2, Matrix.of_apply, ↓reduceIte]
    exact hrow0 j
  have hd2_int : ∀ (i : Fin m) (j : Fin n), d2 i.succ j.succ = d i.succ j.succ := fun i j ↦ by
    simp only [d2, d1, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
  let RowInv (r : ℕ) (M : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : Prop :=
    (∀ a, M a 0 = dpMatrix d a 0) ∧
    (∀ b, M 0 b = dpMatrix d 0 b) ∧
    (∀ (a : Fin m) (b : Fin n),
      if a.val < r then M a.succ b.succ = dpMatrix d a.succ b.succ
      else M a.succ b.succ = d a.succ b.succ)
  have houter := fin_foldl_inv
    (f := fun M (i : Fin m) ↦ Fin.foldl n (fun M' j ↦ inplaceCellStep M' i j) M)
    (P := fun r _ M ↦ RowInv r M)
    d2
    ⟨hd2_col0, hd2_row0, fun a b ↦ by simp [hd2_int]⟩
    (fun i M hM ↦ by
      let CellInv (c : ℕ) (M' : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : Prop :=
        (∀ a, M' a 0 = dpMatrix d a 0) ∧
        (∀ b, M' 0 b = dpMatrix d 0 b) ∧
        (∀ (a : Fin m) (b : Fin n),
          if a.val < i.val ∨ (a.val = i.val ∧ b.val < c) then
            M' a.succ b.succ = dpMatrix d a.succ b.succ
          else M' a.succ b.succ = d a.succ b.succ)
      have hinner := fin_foldl_inv
        (f := fun M' (j : Fin n) ↦ inplaceCellStep M' i j)
        (P := fun c _ M' ↦ CellInv c M')
        M
        ⟨hM.1, hM.2.1, fun a b ↦ by
          have hab := hM.2.2 a b
          simp only [Nat.not_lt_zero, and_false, or_false]
          exact hab⟩
        (fun j M' hM' ↦ by
          refine ⟨?_, ?_, ?_⟩
          · intro a
            simp only [inplaceCellStep, setEntry, Matrix.of_apply]
            have hne : ¬ (a = i.succ ∧ (0 : Fin (n + 1)) = j.succ) := fun h ↦
              Fin.succ_ne_zero j h.2.symm
            simp only [hne, ↓reduceIte]
            exact hM'.1 a
          · intro b
            simp only [inplaceCellStep, setEntry, Matrix.of_apply]
            have hne : ¬ ((0 : Fin (m + 1)) = i.succ ∧ b = j.succ) := fun h ↦
              Fin.succ_ne_zero i h.1.symm
            simp only [hne, ↓reduceIte]
            exact hM'.2.1 b
          · intro a b
            simp only [inplaceCellStep, setEntry, Matrix.of_apply]
            by_cases heq : a = i ∧ b = j
            · rcases heq with ⟨rfl, rfl⟩
              have h1 : M' a.castSucc b.succ = dpMatrix d a.castSucc b.succ := by
                by_cases ha0 : a.val = 0
                · have ha' : a.castSucc = 0 := Fin.ext ha0
                  rw [ha']; exact hM'.2.1 b.succ
                · let a' : Fin m := ⟨a.val - 1, by omega⟩
                  have ha' : a.castSucc = a'.succ := Fin.ext (by simp [a']; omega)
                  rw [ha']
                  have hlt : a'.val < a.val ∨ (a'.val = a.val ∧ b.val < b.val) :=
                    Or.inl (by dsimp [a']; omega)
                  have hmem := hM'.2.2 a' b
                  simp only [hlt, ↓reduceIte] at hmem
                  exact hmem
              have h2 : M' a.castSucc b.castSucc = dpMatrix d a.castSucc b.castSucc := by
                by_cases ha0 : a.val = 0
                · have ha' : a.castSucc = 0 := Fin.ext ha0
                  rw [ha']; exact hM'.2.1 b.castSucc
                · by_cases hb0 : b.val = 0
                  · have hb' : b.castSucc = 0 := Fin.ext hb0
                    rw [hb']; exact hM'.1 a.castSucc
                  · let a' : Fin m := ⟨a.val - 1, by omega⟩
                    let b' : Fin n := ⟨b.val - 1, by omega⟩
                    have ha' : a.castSucc = a'.succ := Fin.ext (by simp [a']; omega)
                    have hb' : b.castSucc = b'.succ := Fin.ext (by simp [b']; omega)
                    rw [ha', hb']
                    have hlt : a'.val < a.val ∨ (a'.val = a.val ∧ b'.val < b.val) :=
                      Or.inl (by dsimp [a']; omega)
                    have hmem := hM'.2.2 a' b'
                    simp only [hlt, ↓reduceIte] at hmem
                    exact hmem
              have h3 : M' a.succ b.castSucc = dpMatrix d a.succ b.castSucc := by
                by_cases hb0 : b.val = 0
                · have hb' : b.castSucc = 0 := Fin.ext hb0
                  rw [hb']; exact hM'.1 a.succ
                · let b' : Fin n := ⟨b.val - 1, by omega⟩
                  have hb' : b.castSucc = b'.succ := Fin.ext (by simp [b']; omega)
                  rw [hb']
                  have hlt : b'.val < b.val := by dsimp [b']; omega
                  have hmem := hM'.2.2 a b'
                  simp only [lt_irrefl, true_and, false_or, hlt, ↓reduceIte] at hmem
                  exact hmem
              have h4 : M' a.succ b.succ = d a.succ b.succ := by
                have hmem := hM'.2.2 a b
                simp only [lt_irrefl, and_false, or_self, ↓reduceIte] at hmem
                exact hmem
              simp only [lt_irrefl, false_or, Nat.lt_succ_self, and_self, ↓reduceIte,
                h1, h2, h3, h4, dpMatrix_succ_succ]
            · have hne : ¬ (a.succ = i.succ ∧ b.succ = j.succ) := fun h ↦
                heq ⟨Fin.succ_injective _ h.1, Fin.succ_injective _ h.2⟩
              simp only [hne, ↓reduceIte]
              have hiff : (a.val < i.val ∨ (a.val = i.val ∧ b.val < j.val + 1)) ↔
                  (a.val < i.val ∨ (a.val = i.val ∧ b.val < j.val)) := by
                constructor
                · rintro (hlt | ⟨haeq, hblt⟩)
                  · exact Or.inl hlt
                  · refine Or.inr ⟨haeq, ?_⟩
                    have hne_b : b ≠ j := fun hb ↦ heq ⟨Fin.ext haeq, hb⟩
                    have : b.val ≠ j.val := fun h ↦ hne_b (Fin.ext h)
                    omega
                · rintro (hlt | ⟨haeq, hblt⟩)
                  · exact Or.inl hlt
                  · exact Or.inr ⟨haeq, Nat.lt_succ_of_lt hblt⟩
              simp only [hiff]
              exact hM'.2.2 a b)
      refine ⟨hinner.1, hinner.2.1, fun a b ↦ ?_⟩
      have hiff : a.val < i.val + 1 ↔ (a.val < i.val ∨ (a.val = i.val ∧ b.val < n)) := by
        constructor
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, b.isLt⟩
        · rintro (hlt | ⟨heq, _⟩) <;> omega
      simp only [hiff]
      exact hinner.2.2 a b)
  ext a b
  refine Fin.cases ?_ ?_ a
  · exact houter.2.1 b
  · intro a'
    refine Fin.cases ?_ ?_ b
    · exact houter.1 a'.succ
    · intro b'
      have hmem := houter.2.2 a' b'
      simp only [a'.isLt, ↓reduceIte] at hmem
      exact hmem

/-- Algorithm 4 (`alg:inplace`) computes `discreteFrechetDist d`. -/
theorem frechetInplace_eq_discreteFrechetDist {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    frechetInplace d = discreteFrechetDist d := by
  unfold frechetInplace
  rw [discreteFrechetDist_eq_dpMatrix_last, frechetInplaceTable_eq_dpMatrix]

/-! ### Algorithm 2 (`alg:fast`, `main.tex:271-288`) & Theorem 1 (`thm:fast`) -/

/-- Dyadic helper `fréchet_maxmin(a, (x₁, x₂)) = max (min a x₁) x₂` from Algorithm 2
(`alg:fast`, `main.tex:275-277`). -/
def frechetMaxMin {α : Type*} [LinearOrder α] (a : α) (x : α × α) : α :=
  max (min a x.1) x.2

/-- Row-transition function `fréchet_next(a, x)` from Algorithm 2 (`alg:fast`,
`main.tex:279-282`). -/
def frechetNext {α : Type*} [LinearOrder α] {n : ℕ}
    (a x : Fin (n + 1) → α) : Fin (n + 1) → α :=
  let a' : Fin n → α := fun k ↦ min (a k.castSucc) (a k.succ)
  scan frechetMaxMin (max (a 0) (x 0)) fun k ↦ (a' k, x k.succ)

/-- The 4-line Fast Discrete Fréchet Distance algorithm (`alg:fast`, `main.tex:284-286`). -/
def frechetFast {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : α :=
  (fold frechetNext (scan₁ max (d 0)) (Fin.tail d)) (Fin.last n)

/-- Initial entry of `frechetNext`. -/
@[simp]
theorem frechetNext_zero {α : Type*} [LinearOrder α] {n : ℕ}
    (a x : Fin (n + 1) → α) :
    frechetNext a x 0 = max (a 0) (x 0) :=
  scan_zero _ _ _

/-- Step recurrence of `frechetNext`. -/
@[simp]
theorem frechetNext_succ {α : Type*} [LinearOrder α] {n : ℕ}
    (a x : Fin (n + 1) → α) (k : Fin n) :
    frechetNext a x k.succ =
      max (min (frechetNext a x k.castSucc) (min (a k.castSucc) (a k.succ))) (x k.succ) :=
  scan_succ _ _ _ k

/-- `frechetNext` advances row `i` of `dpMatrix d` to row `i + 1`. -/
theorem frechetNext_dpMatrix_row {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin m) :
    frechetNext (dpMatrix d i.castSucc) (d i.succ) = dpMatrix d i.succ := by
  symm
  refine eq_scan_of_rec (dpMatrix_succ_zero d i) fun k ↦ ?_
  rw [dpMatrix_succ_succ]
  unfold frechetMaxMin
  dsimp only
  congr 1
  rw [min_comm (dpMatrix d i.castSucc k.castSucc) (dpMatrix d i.castSucc k.succ)]
  rw [min_comm (dpMatrix d i.succ k.castSucc)
    (min (dpMatrix d i.castSucc k.succ) (dpMatrix d i.castSucc k.castSucc))]
  rw [min_assoc]

/-- Row invariant of `frechetFast`: folding `frechetNext` over the first `k` subsequent rows
produces row `k` of `dpMatrix d`. -/
theorem fold_frechetNext_eq_dpMatrix_row {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    ∀ (k : ℕ) (hk : k ≤ m),
      fold frechetNext (scan₁ max (d 0))
        (fun i : Fin k ↦ d ⟨i.val + 1, by omega⟩) =
        dpMatrix d ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _ => by
    rw [fold_zero]
    exact scan₁_max_row_zero d
  | k + 1, hk => by
    rw [fold_succ]
    have ih := fold_frechetNext_eq_dpMatrix_row d k (Nat.le_of_succ_le hk)
    have hinit : Fin.init (fun i : Fin (k + 1) ↦ d ⟨i.val + 1, by omega⟩) =
        fun i : Fin k ↦ d ⟨i.val + 1, by omega⟩ := rfl
    rw [hinit, ih]
    let k₀ : Fin m := ⟨k, hk⟩
    have hk0 : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (m + 1)) = k₀.castSucc := rfl
    have hk1 : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = k₀.succ := rfl
    rw [hk0, hk1]
    exact frechetNext_dpMatrix_row d k₀

/-- **Theorem 1 (`thm:fast`, `main.tex:265-289`) — Functional Correctness**:
Algorithm 2 (`alg:fast`) computes the exact discrete Fréchet distance `discreteFrechetDist d`. -/
theorem frechetFast_eq_discreteFrechetDist {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    frechetFast d = discreteFrechetDist d := by
  unfold frechetFast
  rw [discreteFrechetDist_eq_dpMatrix_last]
  have hrow := fold_frechetNext_eq_dpMatrix_row d m le_rfl
  have htail : (fun i : Fin m ↦ d ⟨i.val + 1, by omega⟩) = Fin.tail d := by
    ext i j; rfl
  rw [htail] at hrow
  exact congrFun hrow (Fin.last n)

/-- **Theorem 1 (`thm:fast`) — Variational Correctness**:
Algorithm 2 (`alg:fast`) returns the minimum bottleneck cost over all valid discrete couplings. -/
theorem isLeast_frechetFast {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    IsLeast { v : α | ∃ c : Coupling m n, c.cost d = v } (frechetFast d) := by
  rw [frechetFast_eq_discreteFrechetDist]
  exact isLeast_discreteFrechetDist d

/-! ### Algorithm 5 (`alg:linear`, `main.tex:364-383`) -/

/-- Single outer-loop iteration of the branchless linear-memory imperative Algorithm 5
(`alg:linear`, `main.tex:371-378`). -/
def frechetLinearStep {α : Type*} [LinearOrder α] {n : ℕ}
    (v x : Fin (n + 1) → α) : Fin (n + 1) → α :=
  let v1 : Fin (n + 1) → α :=
    Fin.cases (v 0) fun k ↦ min (v k.castSucc) (v k.succ)
  let v2 : Fin (n + 1) → α := Function.update v1 0 (max (v1 0) (x 0))
  Fin.foldl n
    (fun w k ↦ Function.update w k.succ (max (min (w k.castSucc) (w k.succ)) (x k.succ))) v2

/-- Branchless linear-memory imperative discrete Fréchet distance algorithm (`alg:linear`,
`main.tex:364-383`). -/
def frechetLinear {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : α :=
  (Fin.foldl m (fun v i ↦ frechetLinearStep v (d i.succ)) (scan₁ max (d 0))) (Fin.last n)

/-- One outer iteration of Algorithm 5 computes the exact same vector as `frechetNext`. -/
theorem frechetLinearStep_eq_frechetNext {α : Type*} [LinearOrder α] {n : ℕ}
    (v x : Fin (n + 1) → α) :
    frechetLinearStep v x = frechetNext v x := by
  let v1 : Fin (n + 1) → α := Fin.cases (v 0) fun k ↦ min (v k.castSucc) (v k.succ)
  let v2 : Fin (n + 1) → α := Function.update v1 0 (max (v1 0) (x 0))
  have hv1_0 : v1 0 = v 0 := rfl
  have hv1_succ : ∀ k : Fin n, v1 k.succ = min (v k.castSucc) (v k.succ) := fun k ↦ rfl
  have hloop := fin_foldl_inv
    (f := fun w (k : Fin n) ↦
      Function.update w k.succ (max (min (w k.castSucc) (w k.succ)) (x k.succ)))
    (P := fun c _ w ↦
      w 0 = frechetNext v x 0 ∧
      ∀ k : Fin n, if k.val < c then w k.succ = frechetNext v x k.succ else w k.succ = v1 k.succ)
    v2
    ⟨by simp [v2, hv1_0], fun k ↦ by
      simp only [Nat.not_lt_zero, ↓reduceIte, v2, Function.update_of_ne (Fin.succ_ne_zero k)]⟩
    (fun k w hw ↦ by
      refine ⟨?_, ?_⟩
      · simp only [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        exact hw.1
      · intro j
        by_cases hjk : j = k
        · subst hjk
          simp only [Nat.lt_succ_self, ↓reduceIte, Function.update_self]
          have hprev : w j.castSucc = frechetNext v x j.castSucc := by
            by_cases hj0 : j.val = 0
            · have h0 : j.castSucc = 0 := Fin.ext hj0
              rw [h0]; exact hw.1
            · let j' : Fin n := ⟨j.val - 1, by omega⟩
              have hj' : j.castSucc = j'.succ := Fin.ext (by simp [j']; omega)
              rw [hj']
              have hlt : j'.val < j.val := by dsimp [j']; omega
              have hmem := hw.2 j'
              simp only [hlt, ↓reduceIte] at hmem
              exact hmem
          have hcur : w j.succ = v1 j.succ := by
            have hmem := hw.2 j
            simp only [lt_irrefl, ↓reduceIte] at hmem
            exact hmem
          rw [hprev, hcur, hv1_succ, frechetNext_succ]
        · have hne : j.succ ≠ k.succ := fun h ↦ hjk (Fin.succ_injective _ h)
          rw [Function.update_of_ne hne]
          have hiff : j.val < k.val + 1 ↔ j.val < k.val := by
            have : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
            omega
          simp only [hiff]
          exact hw.2 j)
  ext j
  refine Fin.cases ?_ ?_ j
  · exact hloop.1
  · intro k
    have hk := hloop.2 k
    simp only [k.isLt, ↓reduceIte] at hk
    exact hk

/-- Algorithm 5 (`alg:linear`) computes the exact same result as Algorithm 2 (`alg:fast`). -/
theorem frechetLinear_eq_frechetFast {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    frechetLinear d = frechetFast d := by
  unfold frechetLinear frechetFast
  rw [fold_eq_fin_foldl]
  have hstep : (fun v (i : Fin m) ↦ frechetLinearStep v (d i.succ)) =
      (fun v (i : Fin m) ↦ frechetNext v (Fin.tail d i)) := by
    funext v i
    exact frechetLinearStep_eq_frechetNext v (d i.succ)
  rw [hstep]

/-- Algorithm 5 (`alg:linear`) computes `discreteFrechetDist d`. -/
theorem frechetLinear_eq_discreteFrechetDist {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    frechetLinear d = discreteFrechetDist d := by
  rw [frechetLinear_eq_frechetFast, frechetFast_eq_discreteFrechetDist]

/-! ### Theorem 1 Time Complexity (`Cslib.Algorithms.Lean.TimeM`) & Linear Memory (`O(Q)`) -/

/-- Timed scan operator: charges `stepCost` for every application of `f`. -/
def scanTimed {α β : Type*} (f : β → α → TimeM ℕ β) :
    {n : ℕ} → β → (Fin n → α) → TimeM ℕ (Fin (n + 1) → β)
  | 0, t₀, _ => pure (fun _ ↦ t₀)
  | _ + 1, t₀, x => do
      let t₁ ← f t₀ (x 0)
      let rest ← scanTimed f t₁ (Fin.tail x)
      pure (Fin.cons t₀ rest)

/-- Timed fold operator: charges the accumulated cost of `f` across `n` steps. -/
def foldTimed {α β : Type*} (f : β → α → TimeM ℕ β) :
    {n : ℕ} → β → (Fin n → α) → TimeM ℕ β
  | 0, t₀, _ => pure t₀
  | _ + 1, t₀, x => do
      let t₁ ← f t₀ (x 0)
      foldTimed f t₁ (Fin.tail x)

/-- Value projection of `scanTimed` agrees with `scan`. -/
theorem scanTimed_ret {α β : Type*} (f : β → α → TimeM ℕ β) :
    ∀ {n : ℕ} (t₀ : β) (x : Fin n → α),
      (scanTimed f t₀ x).ret = scan (fun b a ↦ (f b a).ret) t₀ x
  | 0, t₀, x => by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rw [scan_zero]
    rfl
  | _ + 1, t₀, x => by
    rw [scan_cons]
    simp only [scanTimed, TimeM.ret_bind, TimeM.ret_pure]
    rw [scanTimed_ret f (f t₀ (x 0)).ret (Fin.tail x)]

/-- Time cost of `scanTimed` when each step has constant cost `c`. -/
theorem scanTimed_time_of_const {α β : Type*} (f : β → α → TimeM ℕ β) (c : ℕ)
    (hc : ∀ b a, (f b a).time = c) :
    ∀ {n : ℕ} (t₀ : β) (x : Fin n → α), (scanTimed f t₀ x).time = n * c
  | 0, _, _ => by simp [scanTimed]
  | n + 1, t₀, x => by
    simp only [scanTimed, TimeM.time_bind, TimeM.time_pure, add_zero, hc]
    rw [scanTimed_time_of_const f c hc (f t₀ (x 0)).ret (Fin.tail x)]
    ring

/-- Value projection of `foldTimed` agrees with `fold`. -/
theorem foldTimed_ret {α β : Type*} (f : β → α → TimeM ℕ β) :
    ∀ {n : ℕ} (t₀ : β) (x : Fin n → α),
      (foldTimed f t₀ x).ret = fold (fun b a ↦ (f b a).ret) t₀ x
  | 0, t₀, x => by
    rw [fold_zero]
    rfl
  | _ + 1, t₀, x => by
    rw [fold_cons]
    simp only [foldTimed, TimeM.ret_bind]
    exact foldTimed_ret f (f t₀ (x 0)).ret (Fin.tail x)

/-- Time cost of `foldTimed` when each step has constant cost `c`. -/
theorem foldTimed_time_of_const {α β : Type*} (f : β → α → TimeM ℕ β) (c : ℕ)
    (hc : ∀ b a, (f b a).time = c) :
    ∀ {n : ℕ} (t₀ : β) (x : Fin n → α), (foldTimed f t₀ x).time = n * c
  | 0, _, _ => by simp [foldTimed]
  | n + 1, t₀, x => by
    simp only [foldTimed, TimeM.time_bind, hc]
    rw [foldTimed_time_of_const f c hc (f t₀ (x 0)).ret (Fin.tail x)]
    ring

/-- Timed `frechetMaxMin`: charges `evalCost` for lazily evaluating `x.2` and `2` unit ticks for
the `min` and `max` comparisons. -/
def frechetMaxMinTimed {α : Type*} [LinearOrder α] (evalCost : ℕ) (a : α) (x : α × α) :
    TimeM ℕ α := do
  TimeM.tick (evalCost + 2)
  pure (frechetMaxMin a x)

/-- Timed `frechetNext`: charges `evalCost * (n + 1)` for lazily evaluating row `x`, `n` ticks for
the adjacent `min` pass (`alg:fast:min`), `1` tick for `max (a 0) (x 0)`, and `2 * n` ticks for
the `n` calls to `frechetMaxMin` (`alg:fast:scan1`). -/
def frechetNextTimed {α : Type*} [LinearOrder α] {n : ℕ} (evalCost : ℕ)
    (a x : Fin (n + 1) → α) : TimeM ℕ (Fin (n + 1) → α) := do
  TimeM.tick (n + evalCost + 1)
  let a' : Fin n → α := fun k ↦ min (a k.castSucc) (a k.succ)
  scanTimed (frechetMaxMinTimed evalCost) (max (a 0) (x 0)) fun k ↦ (a' k, x k.succ)

/-- Timed Algorithm 2 (`alg:fast`) in `Cslib.Algorithms.Lean.TimeM`: charges `evalCost` (`D'`)
per distance-matrix entry evaluation and `1` tick per binary `min`/`max` comparison
(`main.tex:268-269`). -/
def frechetFastTimed {α : Type*} [LinearOrder α] {m n : ℕ} (evalCost : ℕ)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : TimeM ℕ α := do
  TimeM.tick evalCost
  let row0 ← scanTimed (fun acc val ↦ do TimeM.tick (evalCost + 1); pure (max acc val))
    (d 0 0) (Fin.tail (d 0))
  let lastRow ← foldTimed (frechetNextTimed evalCost) row0 (Fin.tail d)
  pure (lastRow (Fin.last n))

/-- The value returned by `frechetFastTimed` is `discreteFrechetDist d`. -/
theorem frechetFastTimed_ret {α : Type*} [LinearOrder α] {m n : ℕ} (evalCost : ℕ)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (frechetFastTimed evalCost d).ret = discreteFrechetDist d := by
  unfold frechetFastTimed
  simp only [TimeM.ret_bind, TimeM.ret_pure, scanTimed_ret, foldTimed_ret]
  have h2 : (fun a x ↦ (frechetNextTimed evalCost a x).ret) =
      (frechetNext : (Fin (n + 1) → α) → (Fin (n + 1) → α) → (Fin (n + 1) → α)) := by
    funext a x
    simp only [frechetNextTimed, TimeM.ret_bind, scanTimed_ret]
    rfl
  rw [h2, ← scan₁_eq_scan]
  exact frechetFast_eq_discreteFrechetDist d

/-- Exact operation count of Algorithm 2 (`alg:fast`): `evalCost * ((m + 1) * (n + 1))`
for distance evaluations plus `n + m * (3 * n + 1)` binary `min`/`max` comparisons. -/
theorem frechetFastTimed_time {α : Type*} [LinearOrder α] {m n : ℕ} (evalCost : ℕ)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (frechetFastTimed evalCost d).time =
      evalCost * ((m + 1) * (n + 1)) + (n + m * (3 * n + 1)) := by
  unfold frechetFastTimed
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have hrow0 : (scanTimed (fun acc val ↦ do TimeM.tick (evalCost + 1); pure (max acc val))
      (d 0 0) (Fin.tail (d 0))).time = n * (evalCost + 1) :=
    scanTimed_time_of_const _ (evalCost + 1) (fun _ _ ↦ by simp) _ _
  have hnext : ∀ a x : Fin (n + 1) → α,
      (frechetNextTimed evalCost a x).time = (n + 1) * evalCost + (3 * n + 1) := by
    intro a x
    simp only [frechetNextTimed, TimeM.time_bind, TimeM.time_tick]
    have hs : (scanTimed (frechetMaxMinTimed evalCost) (max (a 0) (x 0))
        (fun k ↦ (min (a k.castSucc) (a k.succ), x k.succ))).time = n * (evalCost + 2) :=
      scanTimed_time_of_const _ (evalCost + 2) (fun _ _ ↦ by simp [frechetMaxMinTimed]) _ _
    rw [hs]
    ring
  have hfold : (foldTimed (frechetNextTimed evalCost)
      (scanTimed (fun acc val ↦ do TimeM.tick (evalCost + 1); pure (max acc val))
        (d 0 0) (Fin.tail (d 0))).ret (Fin.tail d)).time =
      m * ((n + 1) * evalCost + (3 * n + 1)) :=
    foldTimed_time_of_const _ _ hnext _ _
  rw [hrow0, hfold]
  ring

/-- **Theorem 1 (`thm:fast`, `main.tex:269`) — `O(D'PQ)` Lazy Complexity Bound**:
with entry-evaluation cost `D' = evalCost`, Algorithm 2 performs at most `(D' + 3) * P * Q`
total operations (for `P = m + 1`, `Q = n + 1`). -/
theorem frechetFastTimed_time_lazy_le {α : Type*} [LinearOrder α] {m n : ℕ} (evalCost : ℕ)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (frechetFastTimed evalCost d).time ≤ (evalCost + 3) * ((m + 1) * (n + 1)) := by
  rw [frechetFastTimed_time]
  have hcmp : n + m * (3 * n + 1) ≤ 3 * ((m + 1) * (n + 1)) := by
    calc n + m * (3 * n + 1) = 3 * m * n + m + n := by ring
      _ ≤ 3 * m * n + 3 * m + 3 * n + 3 := by omega
      _ = 3 * ((m + 1) * (n + 1)) := by ring
  calc evalCost * ((m + 1) * (n + 1)) + (n + m * (3 * n + 1))
      ≤ evalCost * ((m + 1) * (n + 1)) + 3 * ((m + 1) * (n + 1)) :=
        Nat.add_le_add_left hcmp _
    _ = (evalCost + 3) * ((m + 1) * (n + 1)) := by ring

/-- **Theorem 1 (`thm:fast`, `main.tex:269`) — `O(PQ)` Precomputed Complexity Bound**:
when `d` is precomputed (unit lookup cost `evalCost = 1`), Algorithm 2 performs at most
`4 * P * Q` operations. -/
theorem frechetFastTimed_time_precomputed_le {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (frechetFastTimed 1 d).time ≤ 4 * ((m + 1) * (n + 1)) :=
  frechetFastTimed_time_lazy_le 1 d

/-- Working-memory state of the row-streaming execution of Algorithm 2 (`main.tex:268`):
holds a single row buffer of exact length `Q = n + 1` together with peak buffer size. -/
@[ext]
structure StreamState (α : Type*) (n : ℕ) where
  /-- Current DP row buffer of length `n + 1`. -/
  row : List.Vector α (n + 1)
  /-- Peak buffer size (number of scalar entries retained across steps). -/
  peakSpace : ℕ

/-- Initialize the streaming state from the first row `r₀` of length `Q = n + 1`. -/
def frechetStreamInit {α : Type*} [LinearOrder α] {n : ℕ}
    (r₀ : Fin (n + 1) → α) : StreamState α n where
  row := List.Vector.ofFn (scan₁ max r₀)
  peakSpace := n + 1

/-- Consume one row `x` of length `Q = n + 1` in-stream, replacing the buffer without retaining
any previous rows. -/
def frechetStreamStep {α : Type*} [LinearOrder α] {n : ℕ}
    (st : StreamState α n) (x : Fin (n + 1) → α) : StreamState α n where
  row := List.Vector.ofFn (frechetNext st.row.get x)
  peakSpace := max st.peakSpace (n + 1)

/-- Streaming execution of Algorithm 2 consuming rows lazily one by one (`main.tex:268`). -/
def frechetFastStream {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : StreamState α n :=
  fold frechetStreamStep (frechetStreamInit (d 0)) (Fin.tail d)

/-- The streaming execution returns the exact discrete Fréchet distance in its last buffer slot. -/
theorem frechetFastStream_ret {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (frechetFastStream d).row.get (Fin.last n) = discreteFrechetDist d := by
  have hfold : ∀ {k : ℕ} (init : Fin (n + 1) → α) (rows : Fin k → Fin (n + 1) → α),
      (fold frechetStreamStep ⟨List.Vector.ofFn init, n + 1⟩ rows).row.get =
        fold frechetNext init rows := by
    intro k
    induction k with
    | zero =>
      intro init rows
      rw [fold_zero, fold_zero]
      ext j
      exact List.Vector.get_ofFn init j
    | succ k ih =>
      intro init rows
      rw [fold_cons, fold_cons]
      have hget : (List.Vector.ofFn init).get = init := funext (List.Vector.get_ofFn init)
      have hstep : frechetStreamStep ⟨List.Vector.ofFn init, n + 1⟩ (rows 0) =
          ⟨List.Vector.ofFn (frechetNext init (rows 0)), n + 1⟩ := by
        simp [frechetStreamStep, hget]
      rw [hstep]
      exact ih (frechetNext init (rows 0)) (Fin.tail rows)
  have h := hfold (scan₁ max (d 0)) (Fin.tail d)
  rw [← frechetFast_eq_discreteFrechetDist]
  exact congrFun h (Fin.last n)

/-- **Theorem 1 (`thm:fast`, `main.tex:268`) — `O(Q)` Linear Memory**:
the streaming execution retains a peak working buffer of exact size `Q = n + 1`, independent
of `P = m + 1`. -/
theorem frechetFastStream_peakSpace {α : Type*} [LinearOrder α] {m n : ℕ}
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (frechetFastStream d).peakSpace = n + 1 := by
  have hfold : ∀ {k : ℕ} (st : StreamState α n) (rows : Fin k → Fin (n + 1) → α),
      st.peakSpace = n + 1 → (fold frechetStreamStep st rows).peakSpace = n + 1 := by
    intro k
    induction k with
    | zero => intro st _ hst; rw [fold_zero]; exact hst
    | succ k ih =>
      intro st rows hst
      rw [fold_cons]
      exact ih _ (Fin.tail rows) (by simp [frechetStreamStep, hst])
  exact hfold (frechetStreamInit (d 0)) (Fin.tail d) rfl

/-- Timed Algorithm 3 (`alg:no_recursion`, `main.tex:302`): charges `evalCost` (`D'`) for each
call `f(p_i, q_j)` plus at most `3` comparison ticks per cell `(i, j)`. -/
def frechetNoRecursionTimed {α : Type*} [LinearOrder α] {m n : ℕ} (evalCost : ℕ)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) : TimeM ℕ α := do
  let M ← foldTimed
    (fun M (i : Fin (m + 1)) ↦
      foldTimed
        (fun M' (j : Fin (n + 1)) ↦ do
          TimeM.tick (evalCost + 3)
          pure (noRecCellStep d M' i j))
        M (fun j : Fin (n + 1) ↦ j))
    d (fun i : Fin (m + 1) ↦ i)
  pure (M (Fin.last m) (Fin.last n))

/-- Algorithm 3 (`alg:no_recursion`) timed execution returns `discreteFrechetDist d`. -/
theorem frechetNoRecursionTimed_ret {α : Type*} [LinearOrder α] {m n : ℕ} (evalCost : ℕ)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (frechetNoRecursionTimed evalCost d).ret = discreteFrechetDist d := by
  unfold frechetNoRecursionTimed
  simp only [TimeM.ret_bind, TimeM.ret_pure, foldTimed_ret]
  have houter : fold (fun M (i : Fin (m + 1)) ↦
      fold (fun M' (j : Fin (n + 1)) ↦ noRecCellStep d M' i j) M (fun j ↦ j))
      d (fun i : Fin (m + 1) ↦ i) = frechetNoRecursionTable d := by
    rw [fold_eq_fin_foldl]
    unfold frechetNoRecursionTable
    congr 1
    funext M i
    exact fold_eq_fin_foldl _ M _
  rw [houter, frechetNoRecursionTable_eq_dpMatrix, discreteFrechetDist_eq_dpMatrix_last]

/-- Complexity of Algorithm 3 (`main.tex:302`): `O(D'PQ)` with explicit upper bound
`(evalCost + 3) * (m + 1) * (n + 1)`. -/
theorem frechetNoRecursionTimed_time_le {α : Type*} [LinearOrder α] {m n : ℕ} (evalCost : ℕ)
    (d : Matrix (Fin (m + 1)) (Fin (n + 1)) α) :
    (frechetNoRecursionTimed evalCost d).time ≤ (evalCost + 3) * ((m + 1) * (n + 1)) := by
  unfold frechetNoRecursionTimed
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  have hrow : ∀ (M : Matrix (Fin (m + 1)) (Fin (n + 1)) α) (i : Fin (m + 1)),
      (foldTimed (fun M' (j : Fin (n + 1)) ↦ do
        TimeM.tick (evalCost + 3); pure (noRecCellStep d M' i j)) M (fun j ↦ j)).time =
      (n + 1) * (evalCost + 3) := fun M i ↦
    foldTimed_time_of_const _ (evalCost + 3) (fun _ _ ↦ by simp) M _
  rw [foldTimed_time_of_const _ ((n + 1) * (evalCost + 3)) hrow d _]
  exact le_of_eq (by ring)

/-! ### Section 4: Batched Padded Evaluation (`main.tex:394`) -/

/-- Batched evaluation of `frechetFast` across `B` curves padded to uniform length `mMax + 1`
against a single reference curve `q` of length `n + 1` (`main.tex:394`). -/
def frechetFastBatch {S₁ S₂ α : Type*} [LinearOrder α] {B mMax n : ℕ}
    (f : S₁ → S₂ → α) (batch : Fin (mMax + 1) → Fin B → S₁)
    (q : Fin (n + 1) → S₂) : Fin B → α :=
  fun b ↦ frechetFast (Matrix.of fun i j ↦ f (batch i b) (q j))

/-- **Section 4 Batch Correctness (`main.tex:394`, Footnote 1)**:
padding a batch of curves of variable lengths `len b + 1 ≤ mMax + 1` into a uniform
`(mMax + 1) × B` tensor by repeating terminal points yields the exact discrete Fréchet distance
for every curve in the batch. -/
theorem frechetFastBatch_eq {S₁ S₂ α : Type*} [LinearOrder α] {B mMax n : ℕ}
    (f : S₁ → S₂ → α) (len : Fin B → ℕ) (hlen : ∀ b, len b ≤ mMax)
    (p : (b : Fin B) → Fin (len b + 1) → S₁) (q : Fin (n + 1) → S₂) (b : Fin B) :
    frechetFastBatch f (fun i lane ↦ padCurve (p lane) (hlen lane) i) q b =
      discreteFrechetDist (Matrix.of fun i j ↦ f (p b i) (q j)) := by
  unfold frechetFastBatch
  rw [frechetFast_eq_discreteFrechetDist]
  exact discreteFrechetDist_pad_left f (p b) q (hlen b)

/-! ### Non-Degenerate Intended-Domain Witness in `ℝ²` -/

/-- Concrete 3-vertex polygonal curve in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`):
`(0, 0) → (1, 0) → (2, 0)`. -/
noncomputable def witnessCurveP : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[2, 0]

/-- Concrete 4-vertex polygonal curve in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`):
`(0, 1) → (1, 2) → (1, 1) → (2, 1)`. -/
noncomputable def witnessCurveQ : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 1]
  | 1 => !₂[1, 2]
  | 2 => !₂[1, 1]
  | 3 => !₂[2, 1]

/-- Joint non-vacuity and multi-algorithm agreement witness on non-degenerate polygonal curves
in `EuclideanSpace ℝ (Fin 2)`: all five algorithms produce the exact positive discrete Fréchet
distance `2`. -/
theorem frechetAlgorithms_witness_euclidean :
    let d := distMatrix witnessCurveP witnessCurveQ
    frechetFast d = 2 ∧
    frechetVanillaMemo d = 2 ∧
    frechetVanillaSentinel d = 2 ∧
    frechetNoRecursion d = 2 ∧
    frechetInplace d = 2 ∧
    frechetLinear d = 2 ∧
    (frechetFastTimed 1 d).ret = 2 ∧
    (frechetFastTimed 1 d).time = 35 ∧
    (frechetFastStream d).peakSpace = 4 := by
  intro d
  have hdist : ∀ i j, d i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => Real.sqrt 5 | 0, 2 => Real.sqrt 2 | 0, 3 => Real.sqrt 5
      | 1, 0 => Real.sqrt 2 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => Real.sqrt 2
      | 2, 0 => Real.sqrt 5 | 2, 1 => Real.sqrt 5 | 2, 2 => Real.sqrt 2 | 2, 3 => 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [d, distMatrix_apply, witnessCurveP, witnessCurveQ, EuclideanSpace.dist_eq,
        Fin.sum_univ_two, Real.dist_eq] <;> norm_num
  have h2_le_sqrt5 : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hval : discreteFrechetDist d = 2 := by
    apply le_antisymm
    · -- Witness coupling: (0,0) → (1,1) → (1,2) → (2,3) has max distance 2
      let c : Coupling 2 3 :=
        { steps := [(0, 0), (1, 1), (1, 2), (2, 3)]
          head_eq := rfl
          last_eq := rfl
          chain := by
            refine List.isChain_cons_cons.mpr ⟨validStep_diag rfl rfl, ?_⟩
            refine List.isChain_cons_cons.mpr ⟨validStep_col rfl rfl, ?_⟩
            refine List.isChain_cons_cons.mpr ⟨validStep_diag rfl rfl, List.isChain_singleton _⟩ }
      refine le_trans (discreteFrechetDist_le_cost d c) ?_
      rw [Coupling.cost_le_iff]
      intro p hp
      simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rw [hdist] <;> norm_num
    · -- Every coupling visits column 1 (j = 1), where all entries are ≥ 2
      rcases exists_coupling_cost_eq d with ⟨c, hc⟩
      rw [← hc]
      have hex : ∃ p ∈ c.steps, p.2 = (1 : Fin 4) := by
        -- Any chain from (0,0) to (2,3) advancing j by at most 1 hits j = 1
        suffices h : ∀ (l : List (Fin 3 × Fin 4)),
            l.IsChain ValidStep →
            (∀ x, l.head? = some x → x.2.val ≤ 1) →
            (∀ y, l.getLast? = some y → 1 ≤ y.2.val) →
            l ≠ [] →
            ∃ p ∈ l, p.2 = 1 by
          exact h c.steps c.chain
            (fun x hx ↦ by rw [c.head_eq] at hx; cases Option.some.inj hx; simp)
            (fun y hy ↦ by rw [c.last_eq] at hy; cases Option.some.inj hy; simp)
            c.steps_ne_nil
        intro l
        induction l with
        | nil => intro _ _ _ hne; exact (hne rfl).elim
        | cons x xs ih =>
          intro hch hh hl _
          have hx : x.2.val ≤ 1 := hh x rfl
          rcases Nat.eq_or_lt_of_le hx with heq | hlt
          · exact ⟨x, List.mem_cons_self, Fin.ext heq⟩
          · cases xs with
            | nil =>
              have := hl x rfl
              omega
            | cons y ys =>
              have hxy : ValidStep x y := (List.isChain_cons_cons.mp hch).1
              have hy : y.2.val ≤ 1 := by
                rcases hxy.snd_eq_or_succ with h | h <;> omega
              rcases ih (List.isChain_cons_cons.mp hch).2
                (fun z hz ↦ by cases Option.some.inj hz; exact hy)
                (fun z hz ↦ hl z (by simpa using hz)) (List.cons_ne_nil _ _) with ⟨p, hp, hp1⟩
              exact ⟨p, List.mem_cons_of_mem x hp, hp1⟩
      rcases hex with ⟨⟨i, j⟩, hmem, rfl⟩
      have hge : 2 ≤ d i 1 := by
        fin_cases i <;> rw [hdist] <;> linarith
      exact le_trans hge (c.entry_le_cost d hmem)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [frechetFast_eq_discreteFrechetDist, hval]
  · rw [frechetVanillaMemo_eq_discreteFrechetDist, hval]
  · rw [frechetVanillaSentinel_eq_discreteFrechetDist, hval]
  · rw [frechetNoRecursion_eq_discreteFrechetDist, hval]
  · rw [frechetInplace_eq_discreteFrechetDist, hval]
  · rw [frechetLinear_eq_discreteFrechetDist, hval]
  · rw [frechetFastTimed_ret, hval]
  · rw [frechetFastTimed_time]
  · exact frechetFastStream_peakSpace d

end Papers.arxiv_2404_05708
