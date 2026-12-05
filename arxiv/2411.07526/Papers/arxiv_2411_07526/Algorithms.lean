module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randolph T. Bushman, Tanya M. Tebcherani,
   Alhassan S. Yasin, "QR Sort: A Novel Non-Comparative Sorting Algorithm", arXiv:2411.07526,
   https://arxiv.org/abs/2411.07526. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2411_07526.Correctness

import Mathlib.Logic.Function.Basic

/-!
# Executable Algorithms 1 & 2 and Step/Space Bounds (`arXiv:2411.07526`)

Time-instrumented (`Cslib.Algorithms.Lean.TimeM`) implementations and full correctness, stability,
time, and auxiliary-space proofs for Appendix A of Bushman, Tebcherani, and Yasin
(`arXiv:2411.07526`):

* Algorithm 1 (`\label{pseudo_code_counting_key_sort}`, `main.tex:364-418`): key-based stable
  Counting Sort (`countingSortM`), verified line-by-line against
  `Cslib.Algorithms.CountingSort.position`.
* Algorithm 2 (`\label{psuedo_code_qr_sort}`, `main.tex:423-480`): QR Sort with Counting Sort
  subroutines and automatic quotient-sort bypass (`qrSortM`), verified in both the single-pass
  (`max_quot = 0`) and two-pass (`max_quot ≠ 0`) branches.

## Main definitions

* `Papers.arxiv_2411_07526.countingSortM`: Algorithm 1 in `TimeM ℕ`.
* `Papers.arxiv_2411_07526.countingSortAuxSpace`: auxiliary array space `n + len(C)` of
  Algorithm 1.
* `Papers.arxiv_2411_07526.qrSortM`: Algorithm 2 in `TimeM ℕ`.
* `Papers.arxiv_2411_07526.qrSortAuxSpace`: auxiliary array space of Algorithm 2.

## Main results

* `Papers.arxiv_2411_07526.countingSortM_snd_ret`, `countingSortM_fst_ret`: exact functional
  correctness and stability of Algorithm 1.
* `Papers.arxiv_2411_07526.countingSortM_time`, `countingSortM_time_le`: exact step count
  `O(n + len(C))` of Algorithm 1.
* `Papers.arxiv_2411_07526.qrSortM_ret_eq_qrSortSeq`, `qrSortM_perm_and_sortedLE`: Algorithm 2
  always returns the canonical stably sorted output of `A`.
* `Papers.arxiv_2411_07526.qrSortM_time_of_bypass`, `qrSortM_time_of_twoPass`,
  `qrSortM_time_le`: exact and worst-case step counts `O(n + d + ⌊(m - 1)/d⌋)` of Algorithm 2.
-/

public section

namespace Papers.arxiv_2411_07526

open Cslib.Algorithms.CountingSort
open Cslib.Algorithms.Lean

section CountingSortAlgorithm

/-- Loop 1 of Algorithm 1 (`alg:line:occ`, `main.tex:378-381`): tally occurrence frequencies
`C[K[i]] ← C[K[i]] + 1` for `i = 0, ..., m - 1`, charging `1` unit of time per element. -/
def countOccLoopM {n k : ℕ} (K : Fin n → Fin k) :
    (m : ℕ) → m ≤ n → (Fin k → ℕ) → TimeM ℕ (Fin k → ℕ)
  | 0, _, C => pure C
  | m + 1, hm, C => do
    let C' ← countOccLoopM K m (Nat.le_of_succ_le hm) C
    TimeM.tick 1
    let key := K ⟨m, hm⟩
    pure (Function.update C' key (C' key + 1))

/-- Loop 1 executes in exact time `m` (so `n` steps at `m = n`, `main.tex:411`). -/
theorem countOccLoopM_time {n k : ℕ} (K : Fin n → Fin k) (m : ℕ) (hm : m ≤ n) (C : Fin k → ℕ) :
    (countOccLoopM K m hm C).time = m := by
  induction m with
  | zero =>
    simp [countOccLoopM]
  | succ m ih =>
    simp [countOccLoopM, ih]

/-- Loop 1 postcondition: starting from zeroed counts, `C[b]` equals the number of indices
`j < m` with `K[j] = b`. -/
theorem countOccLoopM_ret {n k : ℕ} (K : Fin n → Fin k) (m : ℕ) (hm : m ≤ n) (b : Fin k) :
    (countOccLoopM K m hm (fun _ => 0)).ret b =
      Nat.count (fun j => keyFun (fun i => (K i).val) j = b.val) m := by
  induction m with
  | zero =>
    simp [countOccLoopM]
  | succ m ih =>
    have hstep : (countOccLoopM K (m + 1) hm (fun _ => 0)).ret b =
        Function.update (countOccLoopM K m (Nat.le_of_succ_le hm) (fun _ => 0)).ret
          (K ⟨m, hm⟩) ((countOccLoopM K m (Nat.le_of_succ_le hm) (fun _ => 0)).ret (K ⟨m, hm⟩) + 1)
          b := by
      simp [countOccLoopM]
    rw [hstep, Nat.count_succ]
    have hkey : keyFun (fun i => (K i).val) m = (K ⟨m, hm⟩).val :=
      keyFun_val (fun i => (K i).val) ⟨m, hm⟩
    by_cases hkb : b = K ⟨m, hm⟩
    · subst hkb
      rw [Function.update_self, ih, hkey]
      simp
    · rw [Function.update_of_ne hkb, ih, hkey]
      have hne : (K ⟨m, hm⟩).val ≠ b.val := fun h => hkb (Fin.ext h.symm)
      simp [hne]

/-- Loop 2 of Algorithm 1 (`alg:line:cum_occ`, `main.tex:385-387`): compute prefix sums
`C[b] ← C[b] + C[b - 1]` for `b = 1, ..., t - 1`, charging `1` unit of time per step. -/
def cumCountLoopM {k : ℕ} :
    (t : ℕ) → t ≤ k → (Fin k → ℕ) → TimeM ℕ (Fin k → ℕ)
  | 0, _, C => pure C
  | 1, _, C => pure C
  | t + 2, ht, C => do
    let C' ← cumCountLoopM (t + 1) (Nat.le_of_succ_le ht) C
    TimeM.tick 1
    let cur : Fin k := ⟨t + 1, ht⟩
    let prev : Fin k := ⟨t, Nat.lt_of_succ_lt ht⟩
    pure (Function.update C' cur (C' cur + C' prev))

/-- Loop 2 executes in exact time `t - 1` (so `len(C) - 1` steps at `t = len(C)`,
`main.tex:412`). -/
theorem cumCountLoopM_time {k : ℕ} (t : ℕ) (ht : t ≤ k) (C : Fin k → ℕ) :
    (cumCountLoopM t ht C).time = t - 1 := by
  induction t with
  | zero =>
    simp [cumCountLoopM]
  | succ t ih =>
    cases t with
    | zero =>
      simp [cumCountLoopM]
    | succ t =>
      simp [cumCountLoopM, ih]

/-- Loop 2 invariant: entries with index `< t` hold cumulative key counts `< b + 1`, while
entries with index `≥ t` remain untouched. -/
private theorem cumCountLoopM_ret_aux {n k : ℕ} (K : Fin n → Fin k) (C : Fin k → ℕ)
    (hC : ∀ b : Fin k, C b = Nat.count (fun j => keyFun (fun i => (K i).val) j = b.val) n)
    (t : ℕ) (ht : t ≤ k) :
    (∀ b : Fin k, b.val < t →
      (cumCountLoopM t ht C).ret b =
        Nat.count (fun j => keyFun (fun i => (K i).val) j < b.val + 1) n) ∧
    (∀ b : Fin k, t ≤ b.val → (cumCountLoopM t ht C).ret b = C b) := by
  induction t with
  | zero =>
    refine ⟨fun b hb => absurd hb (Nat.not_lt_zero _), fun b _ => ?_⟩
    simp [cumCountLoopM]
  | succ t ih =>
    cases t with
    | zero =>
      refine ⟨fun b hb => ?_, fun b _ => by simp [cumCountLoopM]⟩
      have hb0 : b.val = 0 := Nat.lt_one_iff.mp hb
      simp only [cumCountLoopM, TimeM.ret_pure, hC b, hb0]
      have hzero : Nat.count (fun j => keyFun (fun i => (K i).val) j < 0) n = 0 := by
        simp only [Nat.not_lt_zero, Nat.count_false]
      rw [count_lt_succ, hzero, Nat.zero_add]
    | succ t =>
      obtain ⟨ih_lt, ih_ge⟩ := ih (Nat.le_of_succ_le ht)
      let C' := (cumCountLoopM (t + 1) (Nat.le_of_succ_le ht) C).ret
      let cur : Fin k := ⟨t + 1, ht⟩
      let prev : Fin k := ⟨t, Nat.lt_of_succ_lt ht⟩
      have hupd : ∀ b : Fin k,
          (cumCountLoopM (t + 2) ht C).ret b =
            Function.update C' cur (C' cur + C' prev) b := by
        intro b
        simp [cumCountLoopM, C', cur, prev]
      refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · rw [hupd]
        by_cases hbc : b = cur
        · subst hbc
          rw [Function.update_self]
          have hcur : C' cur =
              Nat.count (fun j => keyFun (fun i => (K i).val) j = t + 1) n := by
            dsimp only [C']
            rw [ih_ge cur (le_refl _), hC cur]
          have hprev : C' prev =
              Nat.count (fun j => keyFun (fun i => (K i).val) j < t + 1) n :=
            ih_lt prev (Nat.lt_succ_self t)
          rw [hcur, hprev, Nat.add_comm, ← count_lt_succ]
        · rw [Function.update_of_ne hbc]
          have hlt : b.val < t + 1 := by
            have hne : b.val ≠ t + 1 := fun h => hbc (Fin.ext h)
            omega
          exact ih_lt b hlt
      · rw [hupd]
        have hne : b ≠ cur := fun h => by
          have : b.val = t + 1 := congrArg Fin.val h
          omega
        rw [Function.update_of_ne hne]
        exact ih_ge b (Nat.le_of_succ_le hb)

/-- Loop 2 postcondition at `t = k`: every bin `b` stores `count(key < b + 1, n)`. -/
theorem cumCountLoopM_ret {n k : ℕ} (K : Fin n → Fin k) (C : Fin k → ℕ)
    (hC : ∀ b : Fin k, C b = Nat.count (fun j => keyFun (fun i => (K i).val) j = b.val) n)
    (b : Fin k) :
    (cumCountLoopM k le_rfl C).ret b =
      Nat.count (fun j => keyFun (fun i => (K i).val) j < b.val + 1) n :=
  (cumCountLoopM_ret_aux K C hC k le_rfl).1 b b.isLt

/-- Loop 3 of Algorithm 1 (`alg:line:find`, `main.tex:391-395`): iterate backwards from
`i = m - 1` down to `0`, placing `A[i]` at `B[C[K[i]] - 1]` and decrementing `C[K[i]]`,
charging `1` unit of time per element. -/
def scatterLoopM {n k : ℕ} (A : Fin n → ℤ) (K : Fin n → Fin k) :
    (m : ℕ) → m ≤ n → (Fin n → ℤ) → (Fin k → ℕ) → TimeM ℕ ((Fin n → ℤ) × (Fin k → ℕ))
  | 0, _, B, C => pure (B, C)
  | m + 1, hm, B, C => do
    let i : Fin n := ⟨m, hm⟩
    let key := K i
    let pos := C key - 1
    TimeM.tick 1
    let B' := if hp : pos < n then Function.update B ⟨pos, hp⟩ (A i) else B
    let C' := Function.update C key (C key - 1)
    scatterLoopM A K m (Nat.le_of_succ_le hm) B' C'

/-- Loop 3 executes in exact time `m` (so `n` steps at `m = n`, `main.tex:413`). -/
theorem scatterLoopM_time {n k : ℕ} (A : Fin n → ℤ) (K : Fin n → Fin k)
    (m : ℕ) (hm : m ≤ n) (B : Fin n → ℤ) (C : Fin k → ℕ) :
    (scatterLoopM A K m hm B C).time = m := by
  induction m generalizing B C with
  | zero =>
    simp [scatterLoopM]
  | succ m ih =>
    simp only [scatterLoopM, TimeM.time_bind, TimeM.time_tick, ih]
    omega

/-- Loop 3 invariant: iterating backwards from `m - 1` down to `0` scatters every element `A[i]`
to its exact `Cslib.Algorithms.CountingSort.position` without overwriting previously placed
elements. -/
private theorem scatterLoopM_ret_aux {n k : ℕ} (A : Fin n → ℤ) (K : Fin n → Fin k)
    (m : ℕ) (hm : m ≤ n) (B : Fin n → ℤ) (C : Fin k → ℕ)
    (hC : ∀ b : Fin k,
      C b = Nat.count (fun j => keyFun (fun i => (K i).val) j < b.val) n +
        Nat.count (fun j => keyFun (fun i => (K i).val) j = b.val) m)
    (hB : ∀ i : Fin n, m ≤ i.val →
      B (countingSortDest (fun i => (K i).val) i) = A i) :
    ∀ i : Fin n,
      (scatterLoopM A K m hm B C).ret.1 (countingSortDest (fun i => (K i).val) i) = A i := by
  induction m generalizing B C with
  | zero =>
    intro i
    simpa [scatterLoopM] using hB i (Nat.zero_le _)
  | succ m ih =>
    let i₀ : Fin n := ⟨m, hm⟩
    let key₀ : Fin k := K i₀
    have hkey₀ : keyFun (fun i => (K i).val) m = key₀.val :=
      keyFun_val (fun i => (K i).val) i₀
    have hCkey₀ : C key₀ = position (keyFun (fun i => (K i).val)) n m + 1 := by
      rw [hC key₀, Nat.count_succ, position, hkey₀]
      simp [Nat.add_assoc]
    have hpos_eq : C key₀ - 1 = position (keyFun (fun i => (K i).val)) n m := by omega
    have hpos_lt : C key₀ - 1 < n := by
      rw [hpos_eq]
      exact position_lt (keyFun (fun i => (K i).val)) hm
    have hdest₀ : (⟨C key₀ - 1, hpos_lt⟩ : Fin n) =
        countingSortDest (fun i => (K i).val) i₀ := by
      apply Fin.ext
      rw [countingSortDest_val]
      exact hpos_eq
    let B' := if hp : C key₀ - 1 < n then Function.update B ⟨C key₀ - 1, hp⟩ (A i₀) else B
    let C' := Function.update C key₀ (C key₀ - 1)
    have hC' : ∀ b : Fin k,
        C' b = Nat.count (fun j => keyFun (fun i => (K i).val) j < b.val) n +
          Nat.count (fun j => keyFun (fun i => (K i).val) j = b.val) m := by
      intro b
      by_cases hbk : b = key₀
      · subst hbk
        simp only [C', Function.update_self, hC key₀, Nat.count_succ, hkey₀, ↓reduceIte]
        omega
      · simp only [C', Function.update_of_ne hbk, hC b, Nat.count_succ]
        have hne : keyFun (fun i => (K i).val) m ≠ b.val := by
          rw [hkey₀]
          exact fun h => hbk (Fin.ext h.symm)
        simp [hne]
    have hB' : ∀ i : Fin n, m ≤ i.val →
        B' (countingSortDest (fun i => (K i).val) i) = A i := by
      intro i hi
      simp only [B', hpos_lt, ↓reduceDIte, hdest₀]
      by_cases hii₀ : i = i₀
      · subst hii₀
        exact Function.update_self _ _ _
      · have hne_dest :
            countingSortDest (fun i => (K i).val) i ≠ countingSortDest (fun i => (K i).val) i₀ :=
          (countingSortDest (fun i => (K i).val)).injective.ne hii₀
        rw [Function.update_of_ne hne_dest]
        have hge : m + 1 ≤ i.val := by
          have : i.val ≠ m := fun h => hii₀ (Fin.ext h)
          omega
        exact hB i hge
    have hstep : (scatterLoopM A K (m + 1) hm B C).ret =
        (scatterLoopM A K m (Nat.le_of_succ_le hm) B' C').ret := by
      simp [scatterLoopM, B', C', i₀, key₀]
    intro i
    rw [hstep]
    exact ih (Nat.le_of_succ_le hm) B' C' hC' hB' i

/-- Loop 4 of Algorithm 1 (`alg:line:trans`, `main.tex:399-403`): copy `B[i]` to `A[i]` for
`i = 0, ..., m - 1`, charging `1` unit of time per element. -/
def copyLoopM {n : ℕ} (B : Fin n → ℤ) :
    (m : ℕ) → m ≤ n → (Fin n → ℤ) → TimeM ℕ (Fin n → ℤ)
  | 0, _, A => pure A
  | m + 1, hm, A => do
    let A' ← copyLoopM B m (Nat.le_of_succ_le hm) A
    TimeM.tick 1
    pure (Function.update A' ⟨m, hm⟩ (B ⟨m, hm⟩))

/-- Loop 4 executes in exact time `m` (so `n` steps when `copy_B_to_A = true`,
`main.tex:414`). -/
theorem copyLoopM_time {n : ℕ} (B : Fin n → ℤ) (m : ℕ) (hm : m ≤ n) (A : Fin n → ℤ) :
    (copyLoopM B m hm A).time = m := by
  induction m with
  | zero =>
    simp [copyLoopM]
  | succ m ih =>
    simp [copyLoopM, ih]

/-- Loop 4 copies all entries `< m` from `B` into `A`. -/
private theorem copyLoopM_ret_aux {n : ℕ} (B : Fin n → ℤ) (m : ℕ) (hm : m ≤ n) (A : Fin n → ℤ) :
    ∀ i : Fin n, i.val < m → (copyLoopM B m hm A).ret i = B i := by
  induction m with
  | zero =>
    intro i hi
    exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    have hstep : (copyLoopM B (m + 1) hm A).ret i =
        Function.update (copyLoopM B m (Nat.le_of_succ_le hm) A).ret ⟨m, hm⟩ (B ⟨m, hm⟩) i := by
      simp [copyLoopM]
    rw [hstep]
    by_cases him : i = ⟨m, hm⟩
    · subst him
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne him]
      have hlt : i.val < m := by
        have : i.val ≠ m := fun h => him (Fin.ext h)
        omega
      exact ih (Nat.le_of_succ_le hm) i hlt

/-- Loop 4 postcondition at `m = n`: the output array equals `B`. -/
theorem copyLoopM_ret {n : ℕ} (B : Fin n → ℤ) (A : Fin n → ℤ) :
    (copyLoopM B n le_rfl A).ret = B := by
  funext i
  exact copyLoopM_ret_aux B n le_rfl A i i.isLt

/-- Algorithm 1 (`\label{pseudo_code_counting_key_sort}`, `main.tex:364-418`):
`Counting-Sort(A, B, C, K, copy_B_to_A)` instrumented in `TimeM ℕ`, returning `(A_out, B_out)`.
Always returns the stably sorted array in `B_out`, and copies `B_out` back into `A_out` iff
`copyBToA = true`. -/
def countingSortM {n k : ℕ} (A : Fin n → ℤ) (K : Fin n → Fin k) (copyBToA : Bool) :
    TimeM ℕ ((Fin n → ℤ) × (Fin n → ℤ)) := do
  let C₁ ← countOccLoopM K n le_rfl (fun _ => 0)
  let C₂ ← cumCountLoopM k le_rfl C₁
  let (B, _) ← scatterLoopM A K n le_rfl (fun _ => 0) C₂
  if copyBToA then
    let A' ← copyLoopM B n le_rfl A
    pure (A', B)
  else
    TimeM.tick 1
    pure (A, B)

/-- Auxiliary space used by Algorithm 1: output array `B` of length `n` plus counting array `C` of
length `k = len(C)` (`main.tex:371-372`). -/
def countingSortAuxSpace (n k : ℕ) : ℕ :=
  n + k

/-- Exact functional correctness and stability of Algorithm 1 (`B_out` always contains the stably
sorted version of `A` matching `countingSortDest`, `main.tex:371`). -/
theorem countingSortM_snd_ret {n k : ℕ} (A : Fin n → ℤ) (K : Fin n → Fin k) (copyBToA : Bool) :
    (countingSortM A K copyBToA).ret.2 = A ∘ (countingSortDest (fun i => (K i).val)).symm := by
  let C₁ := (countOccLoopM K n le_rfl (fun _ => 0)).ret
  let C₂ := (cumCountLoopM k le_rfl C₁).ret
  let B := (scatterLoopM A K n le_rfl (fun _ => 0) C₂).ret.1
  have hret2 : (countingSortM A K copyBToA).ret.2 = B := by
    cases copyBToA <;> simp [countingSortM, C₁, C₂, B]
  rw [hret2]
  have hC₁ : ∀ b : Fin k,
      C₁ b = Nat.count (fun j => keyFun (fun i => (K i).val) j = b.val) n :=
    fun b => countOccLoopM_ret K n le_rfl b
  have hC₂ : ∀ b : Fin k,
      C₂ b = Nat.count (fun j => keyFun (fun i => (K i).val) j < b.val) n +
        Nat.count (fun j => keyFun (fun i => (K i).val) j = b.val) n := by
    intro b
    rw [← count_lt_succ]
    exact cumCountLoopM_ret K C₁ hC₁ b
  have hscatter : ∀ i : Fin n, B (countingSortDest (fun i => (K i).val) i) = A i :=
    scatterLoopM_ret_aux A K n le_rfl (fun _ => 0) C₂ hC₂
      (fun i hi => absurd hi (not_le_of_gt i.isLt))
  funext p
  have h := hscatter ((countingSortDest (fun i => (K i).val)).symm p)
  simpa using h

/-- Exact specification of `A_out` in Algorithm 1 (`main.tex:370, 374, 399-403`): equals `B_out`
if `copyBToA = true`, and leaves `A` unchanged if `copyBToA = false`. -/
theorem countingSortM_fst_ret {n k : ℕ} (A : Fin n → ℤ) (K : Fin n → Fin k) (copyBToA : Bool) :
    (countingSortM A K copyBToA).ret.1 =
      if copyBToA then A ∘ (countingSortDest (fun i => (K i).val)).symm else A := by
  cases copyBToA with
  | false =>
    simp [countingSortM]
  | true =>
    have hcopy : (countingSortM A K true).ret.1 = (countingSortM A K true).ret.2 := by
      simp only [countingSortM, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, copyLoopM_ret]
    rw [hcopy, countingSortM_snd_ret]
    simp

/-- Exact step count of Algorithm 1 (`main.tex:410-416`):
`n` (occurrences) `+ (k - 1)` (prefix sums) `+ n` (scatter) `+ (if copyBToA then n else 1)`. -/
theorem countingSortM_time {n k : ℕ} (A : Fin n → ℤ) (K : Fin n → Fin k) (copyBToA : Bool) :
    (countingSortM A K copyBToA).time =
      n + (k - 1) + n + (if copyBToA then n else 1) := by
  cases copyBToA <;>
    simp [countingSortM, countOccLoopM_time, cumCountLoopM_time, scatterLoopM_time,
      copyLoopM_time, Nat.add_assoc]

/-- Worst-case linear time bound of Algorithm 1: `time ≤ 3 * n + k + 1` (`O(n + len(C))`,
`main.tex:416`). -/
theorem countingSortM_time_le {n k : ℕ} (A : Fin n → ℤ) (K : Fin n → Fin k) (copyBToA : Bool) :
    (countingSortM A K copyBToA).time ≤ 3 * n + k + 1 := by
  rw [countingSortM_time]
  cases copyBToA <;> simp <;> omega

end CountingSortAlgorithm

section QRSortAlgorithm

/-- Algorithm 2 (`\label{psuedo_code_qr_sort}`, `main.tex:423-480`):
`QR-Sort(A, d)` instrumented in `TimeM ℕ`, faithfully mirroring all lines including the
`max_quot == 0` quotient-sort bypass (`alg:line:rem_sort_1`) and the two-pass Counting Sort
pipeline (`alg:line:rem_sort_2` through `alg:line:quot_sort`). -/
def qrSortM {n : ℕ} (A : Fin n → ℤ) (hn : 0 < n) (d : ℕ) (hd : 0 < d) :
    TimeM ℕ (Fin n → ℤ) := do
  -- Line 435: compute min(A), max(A), and max_quot = ⌊(max(A) - min(A)) / d⌋ in O(n)
  TimeM.tick n
  let maxQuot := (rangePlusOne A hn - 1) / d
  -- Line 444: compute remainder keys R[i] = (A[i] - min(A)) mod d in O(n)
  TimeM.tick n
  let R : Fin n → Fin d := fun i => ⟨remainderKey A hn d i, remainderKey_lt A hn hd i⟩
  if maxQuot = 0 then
    -- Line 450: bypass quotient sort; Counting-Sort(A, B, C_r, R, true)
    let res ← countingSortM A R true
    pure res.1
  else
    -- Line 454: Counting-Sort(A, B, C_r, R, false), sorting A into B
    let resR ← countingSortM A R false
    let B := resR.2
    -- Line 458: compute quotient keys Q[i] = ⌊(B[i] - min(B)) / d⌋ in O(n)
    TimeM.tick n
    let maxQuotB := (rangePlusOne B hn - 1) / d
    let Q : Fin n → Fin (maxQuotB + 1) :=
      fun i => ⟨quotientKey B hn d i, Nat.lt_succ_of_le (quotientKey_le_maxQuot B hn d i)⟩
    -- Line 461: Counting-Sort(B, A, C_q, Q, false), writing sorted output directly into A
    let resQ ← countingSortM B Q false
    pure resQ.2

/-- Auxiliary space allocated by Algorithm 2 (`main.tex:439, 443-444, 457-458`):
arrays `B` (size `n`), key array `R`/`Q` (size `n`), remainder count array `C_r` (size `d`), and
(when `max_quot ≠ 0`) quotient count array `C_q` (size `max_quot + 1`). -/
def qrSortAuxSpace (n m d : ℕ) : ℕ :=
  if (m - 1) / d = 0 then
    2 * n + d
  else
    2 * n + d + ((m - 1) / d + 1)

/-- In the bypass branch (`max_quot = 0`), auxiliary space is `2 * n + d`. -/
theorem qrSortAuxSpace_of_bypass {n m d : ℕ} (h : (m - 1) / d = 0) :
    qrSortAuxSpace n m d = 2 * n + d := by
  simp [qrSortAuxSpace, h]

/-- General auxiliary space upper bound: `qrSortAuxSpace n m d ≤ 2 * n + d + (m - 1) / d + 1`. -/
theorem qrSortAuxSpace_le (n m d : ℕ) :
    qrSortAuxSpace n m d ≤ 2 * n + d + (m - 1) / d + 1 := by
  unfold qrSortAuxSpace
  split <;> omega

/-- Exact functional equivalence: Algorithm 2 (`qrSortM`) produces the exact same output sequence
as abstract two-pass QR Sort (`qrSortSeq`) instantiated with `countingSortDest`, in both the
bypass branch (`max_quot = 0`) and the two-pass branch (`max_quot ≠ 0`). -/
theorem qrSortM_ret_eq_qrSortSeq {n : ℕ} (A : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d) :
    (qrSortM A hn d hd).ret = qrSortSeq (fun _ K => countingSortDest K) A hn d := by
  let R : Fin n → Fin d := fun i => ⟨remainderKey A hn d i, remainderKey_lt A hn hd i⟩
  have hRval : (fun i => (R i).val) = remainderKey A hn d := rfl
  by_cases hzero : (rangePlusOne A hn - 1) / d = 0
  · have hret : (qrSortM A hn d hd).ret = (countingSortM A R true).ret.1 := by
      simp [qrSortM, R, hzero]
    rw [hret, countingSortM_fst_ret]
    simp only [↓reduceIte, hRval]
    rw [qrSortSeq_eq_comp,
      qrSortDest_eq_remPass_of_maxQuot_eq_zero (fun _ K => countingSortDest K)
        (fun _ K => isStableKeySort_countingSortDest K) A hn hzero]
  · let B := (countingSortM A R false).ret.2
    let maxQuotB := (rangePlusOne B hn - 1) / d
    let Q : Fin n → Fin (maxQuotB + 1) :=
      fun i => ⟨quotientKey B hn d i, Nat.lt_succ_of_le (quotientKey_le_maxQuot B hn d i)⟩
    have hret : (qrSortM A hn d hd).ret = (countingSortM B Q false).ret.2 := by
      simp [qrSortM, R, hzero, B, maxQuotB, Q]
    have hB : B = A ∘ (countingSortDest (remainderKey A hn d)).symm := by
      simpa [B, hRval] using countingSortM_snd_ret A R false
    have hQval : (fun i => (Q i).val) = quotientKey B hn d := rfl
    rw [hret, countingSortM_snd_ret, hQval, hB, qrSortSeq_eq_comp]
    funext p
    have hdest : qrSortDest (fun _ K => countingSortDest K) A hn d =
        (countingSortDest (remainderKey A hn d)).trans
          (countingSortDest (quotientKey (A ∘ (countingSortDest (remainderKey A hn d)).symm) hn d))
      := by
      apply Equiv.ext
      intro i
      rw [qrSortDest_apply]
      rfl
    rw [hdest]
    rfl

/-- Algorithm 2 always outputs `A ∘ Tuple.sort A` (the canonical stably sorted rearrangement). -/
theorem qrSortM_ret_eq_comp_tupleSort {n : ℕ} (A : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d) :
    (qrSortM A hn d hd).ret = A ∘ Tuple.sort A := by
  rw [qrSortM_ret_eq_qrSortSeq, qrSortSeq_eq_comp,
    qrSortDest_eq_tupleSort_symm (fun _ K => countingSortDest K)
      (fun _ K => isStableKeySort_countingSortDest K) A hn hd,
    Equiv.symm_symm]

/-- Algorithm 2 always returns a sorted permutation of the input array `A`. -/
theorem qrSortM_perm_and_sortedLE {n : ℕ} (A : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d) :
    (List.ofFn (qrSortM A hn d hd).ret).Perm (List.ofFn A) ∧
      (List.ofFn (qrSortM A hn d hd).ret).SortedLE := by
  rw [qrSortM_ret_eq_qrSortSeq]
  exact qrSortSeq_perm_and_sortedLE (fun _ K => countingSortDest K)
    (fun _ K => isStableKeySort_countingSortDest K) A hn hd

/-- Exact step count of Algorithm 2 in the bypass branch (`max_quot = 0`, skipping the quotient
sort pass): `5 * n + (d - 1)`. -/
theorem qrSortM_time_of_bypass {n : ℕ} (A : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d)
    (hzero : (rangePlusOne A hn - 1) / d = 0) :
    (qrSortM A hn d hd).time = 5 * n + (d - 1) := by
  simp only [qrSortM, hzero, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    countingSortM_time, ↓reduceIte]
  omega

/-- Exact step count of Algorithm 2 in the general two-pass branch (`max_quot ≠ 0`):
`7 * n + (d - 1) + ⌊(m - 1) / d⌋ + 2`. -/
theorem qrSortM_time_of_twoPass {n : ℕ} (A : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d)
    (hnonzero : (rangePlusOne A hn - 1) / d ≠ 0) :
    (qrSortM A hn d hd).time = 7 * n + (d - 1) + (rangePlusOne A hn - 1) / d + 2 := by
  let R : Fin n → Fin d := fun i => ⟨remainderKey A hn d i, remainderKey_lt A hn hd i⟩
  have hB : (countingSortM A R false).ret.2 =
      A ∘ (countingSortDest (remainderKey A hn d)).symm := by
    simpa [R] using countingSortM_snd_ret A R false
  have hrange : rangePlusOne (countingSortM A R false).ret.2 hn = rangePlusOne A hn := by
    rw [hB, rangePlusOne_comp_perm]
  simp only [qrSortM, hnonzero, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    countingSortM_time, Bool.false_eq_true, ↓reduceIte]
  have hrange' :
      rangePlusOne
        (countingSortM A (fun i => ⟨remainderKey A hn d i, remainderKey_lt A hn hd i⟩) false).ret.2
        hn = rangePlusOne A hn := hrange
  rw [hrange', Nat.add_sub_cancel]
  clear hB hrange hrange'
  omega

/-- Worst-case step count bound of Algorithm 2 (`main.tex:478`):
`time ≤ 7 * n + d + ⌊(m - 1) / d⌋ + 2`, i.e., `O(n + d + m / d)`. -/
theorem qrSortM_time_le {n : ℕ} (A : Fin n → ℤ) (hn : 0 < n) {d : ℕ} (hd : 0 < d) :
    (qrSortM A hn d hd).time ≤ 7 * n + d + (rangePlusOne A hn - 1) / d + 2 := by
  by_cases hzero : (rangePlusOne A hn - 1) / d = 0
  · rw [qrSortM_time_of_bypass A hn hd hzero]
    omega
  · rw [qrSortM_time_of_twoPass A hn hd hzero]
    omega

end QRSortAlgorithm

end Papers.arxiv_2411_07526
