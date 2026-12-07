module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Asymptotically Optimal
   Representation of Palindromic Structure", arXiv:2410.09984v3,
   https://arxiv.org/abs/2410.09984v3.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Close-Free Arrays (CF-Arrays)

This module formalizes the Close-Free Array (`CF-Array`) data structure from Section 5 of
Michael Itzhaki, *"Asymptotically Optimal Representation of Palindromic Structure"*
(`arXiv:2410.09984v3`, `main.tex:467-534`, Algorithms 2–3, `alg:fit` and `alg:find`).

A `CFArray` stores any `n`-element array `A : ℕ → ℕ` satisfying the close-free separation
condition `CFSeparated (2 ^ shift) n A` (`∀ i ≠ j < n, min (A i) (A j) ≤ 2 ^ shift * |i - j|`)
and value bound `∀ i < n, A i ≤ maxVal` in `O(n)` bits (when `maxVal = O(n)`), with exact
`O(log*(A i))` worst-case element access (`≤ Nat.logStar (A i) + 1` probes) and `O(n)` total
construction operations. We also include `cf_diff_constraint_counterexample`, showing that the
literal difference wording `|i - j| = Ω(|A[i] - A[j]|)` at `main.tex:471` fails for constant
arrays (whereas the operational separation condition stated at `main.tex:473` is sound).

## Main definitions

* `Papers.«arxiv-2410.09984».CFSeparated`: close-free separation condition (`main.tex:473`).
* `Papers.«arxiv-2410.09984».CFEntry`, `Papers.«arxiv-2410.09984».CFArray`: multi-level CF-Array
  structure (`main.tex:480-529`).
* `Papers.«arxiv-2410.09984».CFArray.build`, `Papers.«arxiv-2410.09984».CFArray.find`,
  `Papers.«arxiv-2410.09984».CFArray.findSteps`, `Papers.«arxiv-2410.09984».CFArray.totalFitSteps`,
  `Papers.«arxiv-2410.09984».CFArray.bitSize`: Algorithms 2–3 (`alg:fit` / `alg:find`), step
  counters, and exact bit accounting.

## Main results

* `Papers.«arxiv-2410.09984».cf_diff_constraint_counterexample`: counterexample to the literal
  `|A[i] - A[j]|` inequality at `main.tex:471`.
* `Papers.«arxiv-2410.09984».sum_log_le_of_cfSeparated`:
  `∑_{i < n} log₂(A i + 1) ≤ 2 * C * n + log₂(M + 1)` (`main.tex:477`).
* `Papers.«arxiv-2410.09984».CFArray.find_eq`: exact retrieval `find i = A i`.
* `Papers.«arxiv-2410.09984».CFArray.findSteps_le`: worst-case `findSteps i ≤ log*(A i) + 1`.
* `Papers.«arxiv-2410.09984».CFArray.totalFitSteps_le`: linear total build steps.
* `Papers.«arxiv-2410.09984».CFArray.bitSize_le`,
  `Papers.«arxiv-2410.09984».CFArray.bitSize_linear_le`: exact and linear `O(n)` bit-space bounds.
-/

public section

namespace Papers.arxiv_2410_09984

/-! ## Arithmetic summation helpers -/

private theorem sum_div_two_pow_le (m L : ℕ) :
    ∑ k ∈ Finset.range L, m / 2 ^ k ≤ 2 * m := by
  induction L generalizing m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
  | succ L ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hstep : ∑ k ∈ Finset.range L, m / 2 ^ (k + 1) =
        ∑ k ∈ Finset.range L, (m / 2) / 2 ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
    rw [hstep]
    have hih := ih (m / 2)
    omega

private theorem sum_div_two_pow_mul_le (m L : ℕ) :
    ∑ k ∈ Finset.range L, (m / 2 ^ k) * k ≤ 2 * m := by
  induction L generalizing m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
  | succ L ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, Nat.mul_zero, Nat.add_zero]
    have hstep : ∑ k ∈ Finset.range L, (m / 2 ^ (k + 1)) * (k + 1) =
        ∑ k ∈ Finset.range L, ((m / 2) / 2 ^ k) * k +
        ∑ k ∈ Finset.range L, (m / 2) / 2 ^ k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul, Nat.mul_add, Nat.mul_one]
    rw [hstep]
    have h1 := ih (m / 2)
    have h2 := sum_div_two_pow_le (m / 2) L
    omega

private theorem sq_add_two_le_five_mul_two_pow (k : ℕ) :
    (k + 2) ^ 2 ≤ 5 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have hpow : 5 * 2 ^ (k + 1 + 1 + 1) = 2 * (5 * 2 ^ (k + 1 + 1)) := by
        rw [Nat.pow_succ]; ring
      have hsq : (k + 1 + 1 + 1 + 2) ^ 2 ≤ 2 * (k + 1 + 1 + 2) ^ 2 := by
        have h1 : (k + 1 + 1 + 1 + 2) ^ 2 = k * k + 10 * k + 25 := by ring
        have h2 : (k + 1 + 1 + 2) ^ 2 = k * k + 8 * k + 16 := by ring
        omega
      omega

private theorem log_add_two_sq_le (m : ℕ) : (Nat.log 2 m + 2) ^ 2 ≤ 5 * m + 4 := by
  by_cases hm : m = 0
  · subst hm; decide
  · have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
    have h1 := sq_add_two_le_five_mul_two_pow (Nat.log 2 m)
    omega

/-! ## Close-free separation and log-sum bound (`main.tex:469-478`) -/

/-- **Close-free separation condition** (`main.tex:473`): any two distinct indices `i, j < n`
satisfy `min (A i) (A j) ≤ C * Nat.dist i j` (taking `C = 8` in `main.tex:473`). -/
def CFSeparated (C n : ℕ) (A : ℕ → ℕ) : Prop :=
  ∀ i j, i < n → j < n → i ≠ j → min (A i) (A j) ≤ C * Nat.dist i j

theorem cfSeparated_iff (C n : ℕ) (A : ℕ → ℕ) :
    CFSeparated C n A ↔
      ∀ i j, i < n → j < n → i ≠ j → min (A i) (A j) ≤ C * Nat.dist i j := by
  exact Iff.rfl

theorem CFSeparated.mono {C₁ C₂ n : ℕ} {A : ℕ → ℕ} (hC : C₁ ≤ C₂)
    (h : CFSeparated C₁ n A) : CFSeparated C₂ n A :=
  fun i j hi hj hne ↦ (h i j hi hj hne).trans (Nat.mul_le_mul_right _ hC)

/-- **Counterexample to the literal difference wording at `main.tex:471`**:
the constant array `A i = 2^(K + 1)` of length `n = 2^(K + 1)` satisfies `0 < n`,
`∀ i < n, A i ≤ n`, and `|A[i] - A[j]| = 0 ≤ |i - j|` for all `i < j < n`, yet
`∑_{i < n} log₂(A[i]) = (K + 1) * n > K * n`, contradicting the `O(n)` bit-sum bound at
`main.tex:477` for every constant `K`. -/
theorem cf_diff_constraint_counterexample (K : ℕ) :
    ∃ n : ℕ, ∃ A : ℕ → ℕ,
      0 < n ∧ (∀ i < n, A i ≤ n) ∧
      (∀ i j, i < j → j < n → Nat.dist (A i) (A j) ≤ Nat.dist i j) ∧
      K * n < ∑ i ∈ Finset.range n, Nat.log 2 (A i) := by
  refine ⟨2 ^ (K + 1), fun _ ↦ 2 ^ (K + 1), Nat.pow_pos Nat.two_pos, fun _ _ ↦ le_rfl, ?_, ?_⟩
  · intro i j _ _
    simp only [Nat.dist_self, Nat.zero_le]
  · rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range, Nat.log_pow Nat.one_lt_two]
    have hpos : 0 < 2 ^ (K + 1) := Nat.pow_pos Nat.two_pos
    rw [Nat.mul_comm (2 ^ (K + 1)) (K + 1)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self K) hpos

/-- **Logarithmic sum bound** (`main.tex:477`): for any `C`-separated array `A` of length `n` with
`0 < C` and `∀ i < n, A i ≤ M`, we have `∑_{i < n} log₂(A i + 1) ≤ 2 * C * n + log₂(M + 1)`. -/
theorem sum_log_le_of_cfSeparated {C n M : ℕ} {A : ℕ → ℕ} (hC : 0 < C)
    (hsep : CFSeparated C n A) (hbound : ∀ i < n, A i ≤ M) :
    ∑ i ∈ Finset.range n, Nat.log 2 (A i + 1) ≤ 2 * C * n + Nat.log 2 (M + 1) := by
  set L := Nat.log 2 (M + 1)
  have hle_L : ∀ i ∈ Finset.range n, Nat.log 2 (A i + 1) ≤ L := fun i hi ↦
    Nat.log_mono_right (Nat.add_le_add_right (hbound i (Finset.mem_range.mp hi)) 1)
  have hsum_eq : ∑ i ∈ Finset.range n, Nat.log 2 (A i + 1) =
      ∑ t ∈ Finset.range L,
        ((Finset.range n).filter (fun i ↦ t + 1 ≤ Nat.log 2 (A i + 1))).card := by
    have h1 : ∀ i ∈ Finset.range n, Nat.log 2 (A i + 1) =
        ∑ t ∈ Finset.range L, if t + 1 ≤ Nat.log 2 (A i + 1) then 1 else 0 := by
      intro i hi
      rw [← Finset.card_filter]
      have hset : (Finset.range L).filter (fun t ↦ t + 1 ≤ Nat.log 2 (A i + 1)) =
          Finset.range (Nat.log 2 (A i + 1)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range]
        have := hle_L i hi
        omega
      rw [hset, Finset.card_range]
    calc
      ∑ i ∈ Finset.range n, Nat.log 2 (A i + 1)
        = ∑ i ∈ Finset.range n, ∑ t ∈ Finset.range L,
            if t + 1 ≤ Nat.log 2 (A i + 1) then 1 else 0 := Finset.sum_congr rfl h1
      _ = ∑ t ∈ Finset.range L, ∑ i ∈ Finset.range n,
            if t + 1 ≤ Nat.log 2 (A i + 1) then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ Finset.range L,
            ((Finset.range n).filter (fun i ↦ t + 1 ≤ Nat.log 2 (A i + 1))).card := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.card_filter]
  rw [hsum_eq]
  have hcard_t : ∀ t ∈ Finset.range L,
      ((Finset.range n).filter (fun i ↦ t + 1 ≤ Nat.log 2 (A i + 1))).card ≤
        (C * n) / 2 ^ t + 1 := by
    intro t _
    set S := (Finset.range n).filter (fun i ↦ t + 1 ≤ Nat.log 2 (A i + 1))
    set s := (2 ^ t - 1) / C + 1
    have hs_pos : 0 < s := Nat.succ_pos _
    have hCs : 2 ^ t ≤ C * s := by
      have hdiv := Nat.div_add_mod (2 ^ t - 1) C
      have hmod := Nat.mod_lt (2 ^ t - 1) hC
      have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have hmul : C * s = C * ((2 ^ t - 1) / C) + C := Nat.mul_succ _ _
      omega
    have hinj : Set.InjOn (fun i ↦ i / s) (S : Set ℕ) := by
      intro i hi j hj hdiv
      dsimp only at hdiv
      by_contra hne
      have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      have hAi : 2 ^ t ≤ A i := by
        have h2 : 2 ^ (t + 1) ≤ A i + 1 :=
          (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mp hi'.2
        rw [Nat.pow_succ] at h2
        omega
      have hAj : 2 ^ t ≤ A j := by
        have h2 : 2 ^ (t + 1) ≤ A j + 1 :=
          (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mp hj'.2
        rw [Nat.pow_succ] at h2
        omega
      have hdist : Nat.dist i j < s := by
        have hi_eq := Nat.div_add_mod i s
        have hj_eq := Nat.div_add_mod j s
        rw [hdiv] at hi_eq
        have hi_mod := Nat.mod_lt i hs_pos
        have hj_mod := Nat.mod_lt j hs_pos
        rw [Nat.dist_eq_max_sub_min]
        omega
      have hsep_ij := hsep i j (Finset.mem_range.mp hi'.1) (Finset.mem_range.mp hj'.1) hne
      have hmin : 2 ^ t ≤ min (A i) (A j) := le_min hAi hAj
      have hCdist : C * Nat.dist i j ≤ 2 ^ t - 1 := by
        have hdle : Nat.dist i j ≤ (2 ^ t - 1) / C := by omega
        exact (Nat.mul_le_mul_left C hdle).trans (Nat.mul_div_le (2 ^ t - 1) C)
      have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      omega
    have himg : S.image (fun i ↦ i / s) ⊆ Finset.range (n / s + 1) := by
      intro x hx
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hx
      have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hi_lt)))
    have hcard_le : S.card ≤ n / s + 1 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card himg).trans_eq (Finset.card_range _)
    have hdiv_le : n / s ≤ (C * n) / 2 ^ t := by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos Nat.two_pos)]
      calc
        n / s * 2 ^ t ≤ n / s * (C * s) := Nat.mul_le_mul_left _ hCs
        _ = C * (s * (n / s)) := by ring
        _ ≤ C * n := Nat.mul_le_mul_left C (Nat.mul_div_le n s)
    omega
  calc
    ∑ t ∈ Finset.range L,
        ((Finset.range n).filter (fun i ↦ t + 1 ≤ Nat.log 2 (A i + 1))).card
      ≤ ∑ t ∈ Finset.range L, ((C * n) / 2 ^ t + 1) := Finset.sum_le_sum hcard_t
    _ = ∑ t ∈ Finset.range L, (C * n) / 2 ^ t + L := by
        rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range,
          mul_one]
    _ ≤ 2 * (C * n) + L := Nat.add_le_add_right (sum_div_two_pow_le (C * n) L) L
    _ = 2 * C * n + L := by rw [Nat.mul_assoc]

/-! ## Level structure, `alg:fit`, and `alg:find` (`main.tex:480-532`) -/

/-- Target level of a value `v` in a CF-Array with separation shift `shift` (`C = 2 ^ shift`):
`0` if `v < 2 ^ (shift + 1)`, and `Nat.log 2 v - shift` otherwise. -/
def cfTargetLevel (shift v : ℕ) : ℕ :=
  if v < 2 ^ (shift + 1) then 0 else Nat.log 2 v - shift

theorem cfTargetLevel_mono {shift v₁ v₂ : ℕ} (h : v₁ ≤ v₂) :
    cfTargetLevel shift v₁ ≤ cfTargetLevel shift v₂ := by
  simp only [cfTargetLevel]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.sub_le_sub_right (Nat.log_mono_right h) shift

theorem lt_two_pow_cfTargetLevel_add (shift v : ℕ) :
    v < 2 ^ (cfTargetLevel shift v + shift + 1) := by
  simp only [cfTargetLevel]
  split_ifs with hlt
  · simpa only [Nat.zero_add] using hlt
  · have hv_ge : 2 ^ (shift + 1) ≤ v := Nat.le_of_not_lt hlt
    have hlog_ge : shift + 1 ≤ Nat.log 2 v :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two
        (by have := Nat.one_le_two_pow (n := shift + 1); omega)).mpr hv_ge
    have hadd : Nat.log 2 v - shift + shift + 1 = Nat.log 2 v + 1 := by omega
    rw [hadd]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two v

theorem two_pow_le_of_cfTargetLevel_ge {shift v k : ℕ} (hk : 1 ≤ k)
    (hle : k ≤ cfTargetLevel shift v) : 2 ^ (k + shift) ≤ v := by
  simp only [cfTargetLevel] at hle
  split_ifs at hle with hlt
  · omega
  · have hv_ge : 2 ^ (shift + 1) ≤ v := Nat.le_of_not_lt hlt
    have hv_pos : v ≠ 0 := by have := Nat.one_le_two_pow (n := shift + 1); omega
    have hlog : k + shift ≤ Nat.log 2 v := by omega
    exact (Nat.pow_le_pow_right Nat.two_pos hlog).trans (Nat.pow_log_le_self 2 hv_pos)

theorem logStar_cfTargetLevel_add_one_le (shift v : ℕ) :
    Nat.logStar (cfTargetLevel shift v + 1) ≤ Nat.logStar v := by
  by_cases hv : v ≤ 1
  · have h0 : cfTargetLevel shift v = 0 := by
      simp only [cfTargetLevel]
      have : 2 ≤ 2 ^ (shift + 1) := by
        rw [Nat.pow_succ]
        have := Nat.one_le_two_pow (n := shift)
        omega
      simp only [show v < 2 ^ (shift + 1) by omega, ↓reduceIte]
    rw [h0, Nat.zero_add, Nat.logStar_of_le_one le_rfl]
    exact Nat.zero_le _
  · have hle : cfTargetLevel shift v + 1 ≤ v := by
      have hlog : Nat.log 2 v + 1 ≤ v := by
        have hpow := Nat.pow_log_le_self 2 (by omega : v ≠ 0)
        rcases eq_or_lt_of_le (Nat.zero_le (Nat.log 2 v)) with h0 | hpos
        · omega
        · have hstep : ∀ t ≥ 1, t + 1 ≤ 2 ^ t := by
            intro t ht
            induction t with
            | zero => omega
            | succ t ih =>
              rcases t with _ | t
              · decide
              · have := ih (by omega)
                rw [Nat.pow_succ]
                omega
          have := hstep (Nat.log 2 v) hpos
          omega
      simp only [cfTargetLevel]
      split_ifs <;> omega
    exact Nat.logStar_mono hle

/-- Number of slots allocated at level `k` of a CF-Array of length `n`. -/
def cfSlots (n k : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) / 2 ^ k + 1

theorem div_two_pow_lt_cfSlots {n k i : ℕ} (hi : i < n) : i / 2 ^ k < cfSlots n k := by
  have hn : n ≠ 0 := by omega
  simp only [cfSlots, hn, ↓reduceIte]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

/-- Maximum payload value that fits in level `k` (`k + shift + 1` payload bits):
`2 ^ (k + shift + 1) - 1`. -/
def cfMaxFit (shift k : ℕ) : ℕ := 2 ^ (k + shift + 1) - 1

theorem lt_cfMaxFit (shift k : ℕ) : k < cfMaxFit shift k := by
  simp only [cfMaxFit]
  have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (k + 1) ≤ 2 ^ (k + shift + 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  omega

theorem cfMaxFit_mono {shift k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : cfMaxFit shift k₁ ≤ cfMaxFit shift k₂ :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.two_pos (by omega)) 1

/-- Iterated maximum-jump level starting from `0`: `cfJumpIter shift 0 = 0`,
`cfJumpIter shift (r + 1) = cfMaxFit shift (cfJumpIter shift r)`. -/
def cfJumpIter (shift : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => cfMaxFit shift (cfJumpIter shift r)

private theorem twoTower_le_cfJumpIter_add_one (shift r : ℕ) :
    Nat.twoTower r ≤ cfJumpIter shift r + 1 := by
  induction r with
  | zero => simp only [Nat.twoTower_zero, cfJumpIter, Nat.zero_add, le_refl]
  | succ r ih =>
    simp only [Nat.twoTower_succ, cfJumpIter, cfMaxFit]
    have hpow_pos : 1 ≤ 2 ^ (cfJumpIter shift r + shift + 1) := Nat.one_le_two_pow
    rw [Nat.sub_add_cancel hpow_pos]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)

/-- Single slot of a CF-Array level table: a 1-bit `valid` flag and a natural-number payload
(`val < 2 ^ (k + shift + 1)` at level `k`). -/
structure CFEntry where
  /-- Whether this slot directly holds the final value (`true`) or a next-level index (`false`). -/
  valid : Bool
  /-- Stored value (when `valid = true`) or next level index (when `valid = false`). -/
  val : ℕ
  deriving DecidableEq, Repr

/-- Close-Free Array (`CF-Array`, Section 5, `main.tex:467-532`) for an `n`-element array `A`
with separation constant `C = 2 ^ shift` and value bound `maxVal`. -/
structure CFArray where
  /-- Number of elements `n` stored in the array. -/
  len : ℕ
  /-- Log₂ of the separation constant `C = 2 ^ shift`. -/
  shift : ℕ
  /-- Highest allocated level index. -/
  maxLevel : ℕ
  /-- Level tables `levels[k]` (`0 ≤ k ≤ maxLevel`), where `levels[k]` has `cfSlots len k` entries
  each of bit-width `k + shift + 2` (`k + shift + 1` payload bits + `1` valid bit). -/
  levels : Array (Array CFEntry)

/-- Read `(k, j)` from a `CFArray` (returning `{ valid := false, val := 0 }` out of bounds). -/
def CFArray.getEntry (cf : CFArray) (k j : ℕ) : CFEntry :=
  (cf.levels.getD k #[]).getD j ⟨false, 0⟩

/-- Update slot `(k, j)` in a `CFArray` (preserving all table shapes). -/
def CFArray.setEntry (cf : CFArray) (k j : ℕ) (e : CFEntry) : CFArray :=
  if hk : k < cf.levels.size then
    let row := cf.levels[k]
    if hj : j < row.size then
      { cf with levels := cf.levels.set k (row.set j e) }
    else cf
  else cf

/-- Allocate an empty `CFArray` for length `n`, separation shift `shift`, and bound `maxVal`. -/
def CFArray.init (n shift maxVal : ℕ) : CFArray :=
  let maxL := cfTargetLevel shift maxVal
  let lvls := Array.ofFn (fun k : Fin (maxL + 1) ↦ Array.replicate (cfSlots n k.val) ⟨false, 0⟩)
  { len := n, shift := shift, maxLevel := maxL, levels := lvls }

/-- Well-formedness of the table shapes and payload bit-widths of a `CFArray`: every stored entry
at level `k` has `val < 2 ^ (k + shift + 1)`. -/
def CFArray.HasValidShape (cf : CFArray) : Prop :=
  cf.levels.size = cf.maxLevel + 1 ∧
    (∀ k (hk : k < cf.levels.size), (cf.levels[k]).size = cfSlots cf.len k) ∧
    (∀ k j, (cf.getEntry k j).val < 2 ^ (k + cf.shift + 1))

theorem CFArray.hasValidShape_iff (cf : CFArray) :
    cf.HasValidShape ↔
      cf.levels.size = cf.maxLevel + 1 ∧
        (∀ k (hk : k < cf.levels.size), (cf.levels[k]).size = cfSlots cf.len k) ∧
        (∀ k j, (cf.getEntry k j).val < 2 ^ (k + cf.shift + 1)) := by rfl

private theorem CFArray.hasValidShape_init (n shift maxVal : ℕ) :
    (CFArray.init n shift maxVal).HasValidShape := by
  refine ⟨by simp only [CFArray.init, Array.size_ofFn], fun k hk ↦ ?_, fun k j ↦ ?_⟩
  · simp only [CFArray.init, Array.getElem_ofFn, Array.size_replicate]
  · simp only [CFArray.init, CFArray.getEntry]
    have hzero : ∀ (a : Array CFEntry) (j : ℕ),
        (∀ t (ht : t < a.size), a[t].val = 0) → (a.getD j ⟨false, 0⟩).val = 0 := by
      intro a j ha
      rw [Array.getD_eq_getD_getElem?]
      by_cases hj : j < a.size
      · rw [Array.getElem?_eq_getElem hj, Option.getD_some]
        exact ha j hj
      · rw [Array.getElem?_eq_none (by omega), Option.getD_none]
    have hval0 :
        (((Array.ofFn (fun k : Fin (cfTargetLevel shift maxVal + 1) ↦
          Array.replicate (cfSlots n k.val) (⟨false, 0⟩ : CFEntry))).getD k #[]).getD j
          ⟨false, 0⟩).val = 0 := by
      apply hzero
      intro t ht
      have hrow :
          (Array.ofFn (fun k : Fin (cfTargetLevel shift maxVal + 1) ↦
            Array.replicate (cfSlots n k.val) (⟨false, 0⟩ : CFEntry))).getD k #[] =
          if k < cfTargetLevel shift maxVal + 1 then
            Array.replicate (cfSlots n k) ⟨false, 0⟩
          else #[] := by
        rw [Array.getD_eq_getD_getElem?]
        by_cases hk : k < cfTargetLevel shift maxVal + 1
        · rw [Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; exact hk),
            Option.getD_some, Array.getElem_ofFn]
          simp only [hk, ↓reduceIte]
        · rw [Array.getElem?_eq_none (by simp only [Array.size_ofFn]; omega),
            Option.getD_none]
          simp only [hk, ↓reduceIte]
      simp only [hrow] at ht ⊢
      split_ifs at ht ⊢ with hk
      · simp only [Array.getElem_replicate]
      · simp only [Array.size_empty] at ht; omega
    rw [hval0]
    exact Nat.pow_pos Nat.two_pos

private theorem CFArray.setEntry_len (cf : CFArray) (k j : ℕ) (e : CFEntry) :
    (cf.setEntry k j e).len = cf.len := by
  simp only [CFArray.setEntry]; split_ifs <;> rfl

private theorem CFArray.setEntry_shift (cf : CFArray) (k j : ℕ) (e : CFEntry) :
    (cf.setEntry k j e).shift = cf.shift := by
  simp only [CFArray.setEntry]; split_ifs <;> rfl

private theorem CFArray.setEntry_maxLevel (cf : CFArray) (k j : ℕ) (e : CFEntry) :
    (cf.setEntry k j e).maxLevel = cf.maxLevel := by
  simp only [CFArray.setEntry]; split_ifs <;> rfl

private theorem CFArray.getEntry_setEntry_self {cf : CFArray} (h : cf.HasValidShape)
    {k j : ℕ} (hk : k ≤ cf.maxLevel) (hj : j < cfSlots cf.len k) (e : CFEntry) :
    (cf.setEntry k j e).getEntry k j = e := by
  have hk' : k < cf.levels.size := by rw [h.1]; omega
  have hj' : j < (cf.levels[k]).size := by rw [h.2.1 k hk']; exact hj
  simp only [CFArray.setEntry, hk', hj', ↓reduceDIte, CFArray.getEntry]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_set_self hk', Option.getD_some,
    Array.getElem?_set_self hj', Option.getD_some]

private theorem CFArray.getEntry_setEntry_ne {cf : CFArray}
    {k j k' j' : ℕ} (hne : k ≠ k' ∨ j ≠ j') (e : CFEntry) :
    (cf.setEntry k j e).getEntry k' j' = cf.getEntry k' j' := by
  by_cases hk : k < cf.levels.size
  · by_cases hj : j < (cf.levels[k]).size
    · simp only [CFArray.setEntry, hk, hj, ↓reduceDIte, CFArray.getEntry]
      by_cases hkeq : k = k'
      · subst hkeq
        have hjne : j ≠ j' := hne.resolve_left (fun hc ↦ hc rfl)
        rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_set_self hk, Option.getD_some,
          Array.getElem?_set_ne (by omega) hjne,
          Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hk, Option.getD_some]
      · rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_set_ne (by omega) hkeq,
          Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
    · simp only [CFArray.setEntry, hk, hj, ↓reduceDIte]
  · simp only [CFArray.setEntry, hk, ↓reduceDIte]

private theorem CFArray.hasValidShape_setEntry {cf : CFArray} (h : cf.HasValidShape)
    {k j : ℕ} (e : CFEntry) (he : e.val < 2 ^ (k + cf.shift + 1)) :
    (cf.setEntry k j e).HasValidShape := by
  by_cases hk : k < cf.levels.size
  · by_cases hj : j < (cf.levels[k]).size
    · refine ⟨by simp only [CFArray.setEntry, hk, hj, ↓reduceDIte, Array.size_set]; exact h.1,
        ?_, ?_⟩
      · intro k' hk'
        simp only [CFArray.setEntry, hk, hj, ↓reduceDIte, Array.size_set] at hk' ⊢
        rw [Array.getElem_set]
        split_ifs with heq
        · subst heq; simp only [Array.size_set]; exact h.2.1 k hk
        · exact h.2.1 k' hk'
      · intro k' j'
        rw [CFArray.setEntry_shift]
        by_cases hsame : k = k' ∧ j = j'
        · rcases hsame with ⟨rfl, rfl⟩
          rw [CFArray.getEntry_setEntry_self h (by rw [h.1] at hk; omega)
            (by rw [← h.2.1 k hk]; exact hj) e]
          exact he
        · have hne : k ≠ k' ∨ j ≠ j' := by
            by_contra h'; push Not at h'; exact hsame h'
          rw [CFArray.getEntry_setEntry_ne hne e]
          exact h.2.2 k' j'
    · simp only [CFArray.setEntry, hk, hj, ↓reduceDIte]; exact h
  · simp only [CFArray.setEntry, hk, ↓reduceDIte]; exact h

/-- Pointer-chasing jump function for `alg:fit` (`main.tex:500-506`):
from level `k_n < k_target`, advance to `min k_target (cfMaxFit shift k_n)`. -/
def cfNextLevel (shift k_target k_n : ℕ) : ℕ :=
  min k_target (cfMaxFit shift k_n)

/-- **Algorithm 2 (`alg:fit`) inner loop** (`main.tex:486-508`): fits entry `(i, v)` with target
level `k_target` starting at level `k_n` and returns `(updatedCF, steps)`. -/
def CFArray.fitAux (fuel k_n k_target i v : ℕ) (cf : CFArray) : CFArray × ℕ :=
  match fuel with
  | 0 => (cf, 0)
  | fuel' + 1 =>
    let j := i / 2 ^ k_n
    if k_target ≤ k_n then
      (cf.setEntry k_n j ⟨true, v⟩, 1)
    else
      let nextK := cfNextLevel cf.shift k_target k_n
      let cf' := cf.setEntry k_n j ⟨false, nextK⟩
      let res := CFArray.fitAux fuel' nextK k_target i v cf'
      (res.1, res.2 + 1)

/-- Fit all indices `0, 1, ..., m - 1` of `A` into `cf`, accumulating total step count. -/
def CFArray.buildLoop (A : ℕ → ℕ) : ℕ → CFArray → ℕ → CFArray × ℕ
  | 0, cf, steps => (cf, steps)
  | m + 1, cf, steps =>
    let (cf₁, steps₁) := CFArray.buildLoop A m cf steps
    let v := A m
    let k_t := cfTargetLevel cf₁.shift v
    let (cf₂, st) := CFArray.fitAux (cf₁.maxLevel + 2) 0 k_t m v cf₁
    (cf₂, steps₁ + st)

/-- **Build a `CFArray`** (`main.tex:480-509`) for `n`-element array `A` with separation shift
`shift` (`C = 2 ^ shift`) and value bound `maxVal`. -/
def CFArray.build (n shift maxVal : ℕ) (A : ℕ → ℕ) : CFArray :=
  (CFArray.buildLoop A n (CFArray.init n shift maxVal) 0).1

/-- Total number of `alg:fit` steps executed during `CFArray.build n shift maxVal A`. -/
def CFArray.totalFitSteps (n shift maxVal : ℕ) (A : ℕ → ℕ) : ℕ :=
  (CFArray.buildLoop A n (CFArray.init n shift maxVal) 0).2

/-- **Algorithm 3 (`alg:find`) inner loop** (`main.tex:515-528`): chases pointers from level `k_n`
for index `i` and returns `(value, probeSteps)`. -/
def CFArray.findAux (fuel k_n i : ℕ) (cf : CFArray) : ℕ × ℕ :=
  match fuel with
  | 0 => (0, 0)
  | fuel' + 1 =>
    let j := i / 2 ^ k_n
    let e := cf.getEntry k_n j
    if e.valid then
      (e.val, 1)
    else
      let res := CFArray.findAux fuel' e.val i cf
      (res.1, res.2 + 1)

/-- **Query `alg:find`** (`main.tex:513-529`): retrieve the stored value at index `i`. -/
def CFArray.find (cf : CFArray) (i : ℕ) : ℕ :=
  (CFArray.findAux (cf.maxLevel + 2) 0 i cf).1

/-- Number of array probes executed by `CFArray.find cf i`. -/
def CFArray.findSteps (cf : CFArray) (i : ℕ) : ℕ :=
  (CFArray.findAux (cf.maxLevel + 2) 0 i cf).2

/-- Exact bit-space size of a `CFArray`: `O(1)` scalar headers (`len`, `shift`, `maxLevel`),
`O((log n)^2)` level-table pointers (`cf.maxLevel + 1` pointers of `Nat.clog 2 (cf.len + 2)`
bits), plus each level `k ∈ 0..maxLevel` storing `cfSlots len k` entries of width
`k + shift + 2` bits (`k + shift + 1` payload bits + `1` valid bit). -/
def CFArray.bitSize (cf : CFArray) : ℕ :=
  (cf.maxLevel + 2) * Nat.clog 2 (cf.len + 2) +
    Nat.clog 2 (cf.shift + 2) + Nat.clog 2 (cf.maxLevel + 2) +
    ∑ k ∈ Finset.range (cf.maxLevel + 1), cfSlots cf.len k * (k + cf.shift + 2)

private theorem cf_slot_ne_of_separated {shift n : ℕ} {A : ℕ → ℕ}
    (hsep : CFSeparated (2 ^ shift) n A) {i₁ i₂ k : ℕ}
    (hi₁ : i₁ < n) (hi₂ : i₂ < n) (hne : i₁ ≠ i₂)
    (hk₁ : k ≤ cfTargetLevel shift (A i₁)) (hk₂ : k ≤ cfTargetLevel shift (A i₂)) :
    i₁ / 2 ^ k ≠ i₂ / 2 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa only [pow_zero, Nat.div_one] using hne
  · intro hdiv
    have hA₁ : 2 ^ (k + shift) ≤ A i₁ := two_pow_le_of_cfTargetLevel_ge hk_pos hk₁
    have hA₂ : 2 ^ (k + shift) ≤ A i₂ := two_pow_le_of_cfTargetLevel_ge hk_pos hk₂
    have hdist : Nat.dist i₁ i₂ < 2 ^ k := by
      have h1 := Nat.div_add_mod i₁ (2 ^ k)
      have h2 := Nat.div_add_mod i₂ (2 ^ k)
      rw [hdiv] at h1
      have hm1 := Nat.mod_lt i₁ (Nat.pow_pos Nat.two_pos (n := k))
      have hm2 := Nat.mod_lt i₂ (Nat.pow_pos Nat.two_pos (n := k))
      rw [Nat.dist_eq_max_sub_min]
      omega
    have hmin : 2 ^ (k + shift) ≤ min (A i₁) (A i₂) := le_min hA₁ hA₂
    have hsep' := hsep i₁ i₂ hi₁ hi₂ hne
    have hmul : 2 ^ shift * Nat.dist i₁ i₂ < 2 ^ (k + shift) := by
      rw [Nat.add_comm k shift, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_left hdist (Nat.pow_pos Nat.two_pos)
    omega

private def CFArray.HasChain (cf : CFArray) (i v k_target : ℕ) : ℕ → ℕ → Prop
  | 0, _ => False
  | fuel + 1, k_n =>
    if k_target ≤ k_n then
      cf.getEntry k_n (i / 2 ^ k_n) = ⟨true, v⟩
    else
      let nextK := cfNextLevel cf.shift k_target k_n
      cf.getEntry k_n (i / 2 ^ k_n) = ⟨false, nextK⟩ ∧
        cf.HasChain i v k_target fuel nextK

private theorem CFArray.fitAux_props {fuel k_n k_target i v : ℕ} {cf : CFArray}
    (hshape : cf.HasValidShape) (hi : i < cf.len) (hkt : k_target ≤ cf.maxLevel)
    (hkn : k_n ≤ k_target) (hv : v < 2 ^ (k_target + cf.shift + 1))
    (hfuel : k_target - k_n + 1 ≤ fuel) :
    let res := CFArray.fitAux fuel k_n k_target i v cf
    res.1.len = cf.len ∧ res.1.shift = cf.shift ∧ res.1.maxLevel = cf.maxLevel ∧
      res.1.HasValidShape ∧
      (∀ k' j', (k' < k_n ∨ k_target < k' ∨ j' ≠ i / 2 ^ k') →
        res.1.getEntry k' j' = cf.getEntry k' j') ∧
      res.1.HasChain i v k_target fuel k_n := by
  induction fuel generalizing k_n cf with
  | zero => omega
  | succ fuel ih =>
    simp only [CFArray.fitAux]
    by_cases hge : k_target ≤ k_n
    · have hkeq : k_n = k_target := by omega
      subst hkeq
      simp only [le_refl, ↓reduceIte]
      have hsh' : (cf.setEntry k_n (i / 2 ^ k_n) ⟨true, v⟩).HasValidShape :=
        CFArray.hasValidShape_setEntry hshape ⟨true, v⟩ hv
      refine ⟨cf.setEntry_len _ _ _, cf.setEntry_shift _ _ _, cf.setEntry_maxLevel _ _ _,
        hsh', ?_, ?_⟩
      · intro k' j' hor
        apply CFArray.getEntry_setEntry_ne
        rcases hor with h1 | h2 | h3
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · by_cases heq : k_n = k'
          · subst heq; exact Or.inr (Ne.symm h3)
          · exact Or.inl heq
      · simp only [CFArray.HasChain, le_refl, ↓reduceIte]
        exact CFArray.getEntry_setEntry_self hshape hkt (div_two_pow_lt_cfSlots hi) ⟨true, v⟩
    · simp only [hge, ↓reduceIte]
      set nextK := cfNextLevel cf.shift k_target k_n
      have hnext_gt : k_n < nextK := by
        simp only [nextK, cfNextLevel]
        exact lt_min (by omega) (lt_cfMaxFit cf.shift k_n)
      have hnext_le : nextK ≤ k_target := min_le_left _ _
      have hnext_fit : nextK < 2 ^ (k_n + cf.shift + 1) := by
        have h1 : nextK ≤ cfMaxFit cf.shift k_n := min_le_right _ _
        simp only [cfMaxFit] at h1
        have hpos : 1 ≤ 2 ^ (k_n + cf.shift + 1) := Nat.one_le_two_pow
        omega
      set cf' := cf.setEntry k_n (i / 2 ^ k_n) ⟨false, nextK⟩
      have hsh' : cf'.HasValidShape :=
        CFArray.hasValidShape_setEntry hshape ⟨false, nextK⟩ hnext_fit
      have hih := ih (k_n := nextK) (cf := cf') hsh' (by rw [cf.setEntry_len]; exact hi)
        (by rw [cf.setEntry_maxLevel]; exact hkt) hnext_le
        (by rw [cf.setEntry_shift]; exact hv) (by omega)
      refine ⟨hih.1.trans (cf.setEntry_len _ _ _),
        hih.2.1.trans (cf.setEntry_shift _ _ _),
        hih.2.2.1.trans (cf.setEntry_maxLevel _ _ _),
        hih.2.2.2.1, ?_, ?_⟩
      · intro k' j' hor
        have h1 : (CFArray.fitAux fuel nextK k_target i v cf').1.getEntry k' j' =
            cf'.getEntry k' j' := by
          apply hih.2.2.2.2.1
          rcases hor with hlt | hgt | hjne
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl hgt)
          · exact Or.inr (Or.inr hjne)
        rw [h1]
        apply CFArray.getEntry_setEntry_ne
        rcases hor with hlt | hgt | hjne
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · by_cases heq : k_n = k'
          · subst heq; exact Or.inr (Ne.symm hjne)
          · exact Or.inl heq
      · simp only [CFArray.HasChain, hge, ↓reduceIte]
        have hsh_eq : (CFArray.fitAux fuel nextK k_target i v cf').1.shift = cf.shift :=
          hih.2.1.trans (cf.setEntry_shift _ _ _)
        rw [hsh_eq]
        refine ⟨?_, hih.2.2.2.2.2⟩
        rw [hih.2.2.2.2.1 k_n (i / 2 ^ k_n) (Or.inl hnext_gt)]
        exact CFArray.getEntry_setEntry_self hshape (by omega) (div_two_pow_lt_cfSlots hi) _

private theorem CFArray.fitAux_steps_le_iter {fuel k_n k_target i v r d : ℕ} {cf : CFArray}
    (hkn : cfJumpIter cf.shift r ≤ k_n) (hkt : k_target ≤ cfJumpIter cf.shift (r + d)) :
    (CFArray.fitAux fuel k_n k_target i v cf).2 ≤ d + 1 := by
  induction d generalizing fuel k_n r cf with
  | zero =>
    simp only [Nat.add_zero] at hkt
    have hge : k_target ≤ k_n := le_trans hkt hkn
    cases fuel with
    | zero => simp only [CFArray.fitAux]; omega
    | succ f => simp only [CFArray.fitAux, hge, ↓reduceIte, le_refl]
  | succ d ih =>
    cases fuel with
    | zero => simp only [CFArray.fitAux]; omega
    | succ f =>
      simp only [CFArray.fitAux]
      by_cases hge : k_target ≤ k_n
      · simp only [hge, ↓reduceIte]; omega
      · simp only [hge, ↓reduceIte]
        set nextK := cfNextLevel cf.shift k_target k_n
        by_cases hreach : k_target ≤ cfMaxFit cf.shift k_n
        · have hne : nextK = k_target := min_eq_left hreach
          rw [hne]
          cases f with
          | zero => simp only [CFArray.fitAux]; omega
          | succ f' => simp only [CFArray.fitAux, le_refl, ↓reduceIte]; omega
        · have hne : nextK = cfMaxFit cf.shift k_n := min_eq_right (Nat.le_of_not_ge hreach)
          have hge_next : cfJumpIter cf.shift (r + 1) ≤ nextK := by
            rw [hne, cfJumpIter]
            exact cfMaxFit_mono hkn
          have hkt' : k_target ≤ cfJumpIter cf.shift ((r + 1) + d) := by
            simpa only [Nat.add_assoc, Nat.add_comm 1 d] using hkt
          have hih := ih (fuel := f) (k_n := nextK) (r := r + 1)
            (cf := cf.setEntry k_n (i / 2 ^ k_n) ⟨false, nextK⟩)
            (by rw [cf.setEntry_shift]; exact hge_next)
            (by rw [cf.setEntry_shift]; exact hkt')
          omega

private theorem CFArray.hasChain_preserved {cf₁ cf₂ : CFArray} {i v k_target fuel k_n : ℕ}
    (hshift : cf₂.shift = cf₁.shift)
    (hchain : cf₁.HasChain i v k_target fuel k_n)
    (heq : ∀ k', k' ≤ k_target → cf₂.getEntry k' (i / 2 ^ k') = cf₁.getEntry k' (i / 2 ^ k'))
    (hkn : k_n ≤ k_target) :
    cf₂.HasChain i v k_target fuel k_n := by
  induction fuel generalizing k_n with
  | zero => exact False.elim hchain
  | succ fuel ih =>
    simp only [CFArray.HasChain] at hchain ⊢
    by_cases hge : k_target ≤ k_n
    · simp only [hge, ↓reduceIte] at hchain ⊢
      rw [heq k_n hkn]; exact hchain
    · simp only [hge, ↓reduceIte] at hchain ⊢
      rw [hshift, heq k_n hkn]
      exact ⟨hchain.1, ih hchain.2 (min_le_left _ _)⟩

private theorem CFArray.findAux_of_hasChain {cf : CFArray} {i v k_target fuel k_n r d : ℕ}
    (hchain : cf.HasChain i v k_target fuel k_n)
    (hkn : cfJumpIter cf.shift r ≤ k_n)
    (hkt : k_target ≤ cfJumpIter cf.shift (r + d)) :
    (CFArray.findAux fuel k_n i cf).1 = v ∧
      (CFArray.findAux fuel k_n i cf).2 ≤ d + 1 := by
  induction d generalizing fuel k_n r with
  | zero =>
    simp only [Nat.add_zero] at hkt
    have hge : k_target ≤ k_n := le_trans hkt hkn
    cases fuel with
    | zero => exact False.elim hchain
    | succ f =>
      simp only [CFArray.HasChain, hge, ↓reduceIte] at hchain
      simp only [CFArray.findAux, hchain, ↓reduceIte, le_refl, and_self]
  | succ d ih =>
    cases fuel with
    | zero => exact False.elim hchain
    | succ f =>
      simp only [CFArray.HasChain] at hchain
      by_cases hge : k_target ≤ k_n
      · simp only [hge, ↓reduceIte] at hchain
        simp only [CFArray.findAux, hchain, ↓reduceIte]
        exact ⟨trivial, by omega⟩
      · simp only [hge, ↓reduceIte] at hchain
        simp only [CFArray.findAux, hchain.1, Bool.false_eq_true, ↓reduceIte]
        set nextK := cfNextLevel cf.shift k_target k_n
        by_cases hreach : k_target ≤ cfMaxFit cf.shift k_n
        · have hne : nextK = k_target := min_eq_left hreach
          have hch2 := hchain.2
          rw [hne] at hch2 ⊢
          cases f with
          | zero => exact False.elim hch2
          | succ f' =>
            simp only [CFArray.HasChain, le_refl, ↓reduceIte] at hch2
            simp only [CFArray.findAux, hch2, ↓reduceIte]
            exact ⟨trivial, by omega⟩
        · have hne : nextK = cfMaxFit cf.shift k_n := min_eq_right (Nat.le_of_not_ge hreach)
          have hge_next : cfJumpIter cf.shift (r + 1) ≤ nextK := by
            rw [hne, cfJumpIter]
            exact cfMaxFit_mono hkn
          have hkt' : k_target ≤ cfJumpIter cf.shift ((r + 1) + d) := by
            simpa only [Nat.add_assoc, Nat.add_comm 1 d] using hkt
          have hih := ih hchain.2 hge_next hkt'
          exact ⟨hih.1, by omega⟩

private theorem CFArray.buildLoop_spec {n shift maxVal m : ℕ} {A : ℕ → ℕ}
    (hsep : CFSeparated (2 ^ shift) n A) (hbound : ∀ i < n, A i ≤ maxVal) (hm : m ≤ n) :
    let res := CFArray.buildLoop A m (CFArray.init n shift maxVal) 0
    res.1.len = n ∧ res.1.shift = shift ∧ res.1.maxLevel = cfTargetLevel shift maxVal ∧
      res.1.HasValidShape ∧
      (∀ i < m, res.1.HasChain i (A i) (cfTargetLevel shift (A i))
        (cfTargetLevel shift maxVal + 2) 0) ∧
      res.2 ≤ ∑ i ∈ Finset.range m, (Nat.logStar (A i) + 1) := by
  induction m with
  | zero =>
    refine ⟨rfl, rfl, rfl, CFArray.hasValidShape_init n shift maxVal,
      fun i hi ↦ by omega, by simp only [CFArray.buildLoop, Finset.range_zero, Finset.sum_empty,
        le_refl]⟩
  | succ m ih =>
    have hih := ih (by omega)
    set res₁ := CFArray.buildLoop A m (CFArray.init n shift maxVal) 0
    set cf₁ := res₁.1
    set v := A m
    set k_t := cfTargetLevel shift v
    have hkt_le : k_t ≤ cf₁.maxLevel := by
      rw [hih.2.2.1]
      exact cfTargetLevel_mono (hbound m (by omega))
    have hfit := CFArray.fitAux_props (fuel := cf₁.maxLevel + 2) (k_n := 0) (k_target := k_t)
      (i := m) (v := v) (cf := cf₁) hih.2.2.2.1 (by rw [hih.1]; omega) hkt_le (Nat.zero_le _)
      (by rw [hih.2.1]; exact lt_two_pow_cfTargetLevel_add shift v) (by omega)
    have hst : (CFArray.fitAux (cf₁.maxLevel + 2) 0 k_t m v cf₁).2 ≤ Nat.logStar (A m) + 1 := by
      have hle_iter : k_t ≤ cfJumpIter cf₁.shift (0 + Nat.logStar (k_t + 1)) := by
        rw [Nat.zero_add]
        have h1 := Nat.le_twoTower_logStar (k_t + 1)
        have h2 := twoTower_le_cfJumpIter_add_one cf₁.shift (Nat.logStar (k_t + 1))
        omega
      have hst1 := CFArray.fitAux_steps_le_iter (fuel := cf₁.maxLevel + 2) (k_n := 0)
        (k_target := k_t) (i := m) (v := v) (r := 0) (d := Nat.logStar (k_t + 1))
        (cf := cf₁) (by simp only [cfJumpIter, le_refl]) hle_iter
      have hls : Nat.logStar (k_t + 1) ≤ Nat.logStar (A m) :=
        logStar_cfTargetLevel_add_one_le shift (A m)
      omega
    have hbuild_eq : CFArray.buildLoop A (m + 1) (CFArray.init n shift maxVal) 0 =
        ((CFArray.fitAux (cf₁.maxLevel + 2) 0 k_t m v cf₁).1,
          res₁.2 + (CFArray.fitAux (cf₁.maxLevel + 2) 0 k_t m v cf₁).2) := by
      simp only [CFArray.buildLoop, res₁, cf₁, k_t, v, hih.2.1]
    rw [hbuild_eq]
    refine ⟨hfit.1.trans hih.1, hfit.2.1.trans hih.2.1, hfit.2.2.1.trans hih.2.2.1,
      hfit.2.2.2.1, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
      · apply CFArray.hasChain_preserved hfit.2.1 (hih.2.2.2.2.1 i hilt) _ (Nat.zero_le _)
        intro k' hk'
        apply hfit.2.2.2.2.1
        by_cases hgt : k_t < k'
        · exact Or.inr (Or.inl hgt)
        · exact Or.inr (Or.inr (cf_slot_ne_of_separated hsep (by omega) (by omega)
            (by omega) hk' (by dsimp only [k_t, v] at hgt; omega)))
      · have hml : cf₁.maxLevel = cfTargetLevel shift maxVal := hih.2.2.1
        have hch := hfit.2.2.2.2.2
        rw [hml] at hch ⊢
        exact hch
    · rw [Finset.sum_range_succ]
      have h2 := hih.2.2.2.2.2
      omega

/-- **Correctness of `CFArray.find`** (`alg:find`, `main.tex:513-531`): for every `i < n`,
querying the built CF-Array returns the exact value `A i`. -/
theorem CFArray.find_eq {n shift maxVal : ℕ} {A : ℕ → ℕ}
    (hsep : CFSeparated (2 ^ shift) n A) (hbound : ∀ i < n, A i ≤ maxVal)
    {i : ℕ} (hi : i < n) :
    (CFArray.build n shift maxVal A).find i = A i := by
  have hspec := CFArray.buildLoop_spec hsep hbound le_rfl
  set cf := CFArray.build n shift maxVal A
  set k_t := cfTargetLevel shift (A i)
  have hle_iter : k_t ≤ cfJumpIter cf.shift (0 + Nat.logStar (k_t + 1)) := by
    rw [Nat.zero_add]
    have h1 := Nat.le_twoTower_logStar (k_t + 1)
    have h2 := twoTower_le_cfJumpIter_add_one cf.shift (Nat.logStar (k_t + 1))
    omega
  have hch : cf.HasChain i (A i) k_t (cf.maxLevel + 2) 0 := by
    simpa only [cf, CFArray.build, hspec.2.2.1] using hspec.2.2.2.2.1 i hi
  exact (CFArray.findAux_of_hasChain hch (by simp only [cfJumpIter, le_refl]) hle_iter).1

/-- **Worst-case `O(log*(A i))` query time of `CFArray.find`** (`main.tex:531`):
every query `i < n` executes at most `Nat.logStar (A i) + 1` array probes. -/
theorem CFArray.findSteps_le {n shift maxVal : ℕ} {A : ℕ → ℕ}
    (hsep : CFSeparated (2 ^ shift) n A) (hbound : ∀ i < n, A i ≤ maxVal)
    {i : ℕ} (hi : i < n) :
    (CFArray.build n shift maxVal A).findSteps i ≤ Nat.logStar (A i) + 1 := by
  have hspec := CFArray.buildLoop_spec hsep hbound le_rfl
  set cf := CFArray.build n shift maxVal A
  set k_t := cfTargetLevel shift (A i)
  have hle_iter : k_t ≤ cfJumpIter cf.shift (0 + Nat.logStar (k_t + 1)) := by
    rw [Nat.zero_add]
    have h1 := Nat.le_twoTower_logStar (k_t + 1)
    have h2 := twoTower_le_cfJumpIter_add_one cf.shift (Nat.logStar (k_t + 1))
    omega
  have hch : cf.HasChain i (A i) k_t (cf.maxLevel + 2) 0 := by
    simpa only [cf, CFArray.build, hspec.2.2.1] using hspec.2.2.2.2.1 i hi
  have hfind := (CFArray.findAux_of_hasChain hch (by simp only [cfJumpIter, le_refl]) hle_iter).2
  have hls : Nat.logStar (k_t + 1) ≤ Nat.logStar (A i) :=
    logStar_cfTargetLevel_add_one_le shift (A i)
  exact hfind.trans (by omega)

/-- **Payload bit-width soundness**: every entry stored at level `k` of `CFArray.build` satisfies
`val < 2 ^ (k + shift + 1)`, so it genuinely fits in `k + shift + 1` payload bits. -/
theorem CFArray.build_validPayloads {n shift maxVal : ℕ} {A : ℕ → ℕ}
    (hsep : CFSeparated (2 ^ shift) n A) (hbound : ∀ i < n, A i ≤ maxVal) :
    (CFArray.build n shift maxVal A).HasValidShape :=
  (CFArray.buildLoop_spec hsep hbound le_rfl).2.2.2.1

/-- **Linear construction time of `CFArray.build`** (`main.tex:531`): total `alg:fit` steps across
all `n` insertions are at most `(2 * 2 ^ shift + 2) * n + Nat.log 2 (maxVal + 1)`. -/
theorem CFArray.totalFitSteps_le {n shift maxVal : ℕ} {A : ℕ → ℕ}
    (hsep : CFSeparated (2 ^ shift) n A) (hbound : ∀ i < n, A i ≤ maxVal) :
    CFArray.totalFitSteps n shift maxVal A ≤
      (2 * 2 ^ shift + 2) * n + Nat.log 2 (maxVal + 1) := by
  have hspec := (CFArray.buildLoop_spec hsep hbound le_rfl).2.2.2.2.2
  have hpow_le_tower : ∀ k : ℕ, 2 ^ (k + 1) ≤ Nat.twoTower (k + 1) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.twoTower_succ]
      apply Nat.pow_le_pow_right Nat.two_pos
      have hk_le : k + 2 ≤ 2 ^ (k + 1) := by
        have := Nat.lt_two_pow_self (n := k + 1)
        omega
      exact hk_le.trans ih
  have hls_le_log : ∀ v : ℕ, Nat.logStar v ≤ Nat.log 2 (v + 1) + 1 := by
    intro v
    rw [Nat.logStar_le_iff]
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (v + 1)
    exact (by omega : v ≤ 2 ^ (Nat.log 2 (v + 1) + 1)).trans (hpow_le_tower (Nat.log 2 (v + 1)))
  have hsum_le : ∑ i ∈ Finset.range n, (Nat.logStar (A i) + 1) ≤
      ∑ i ∈ Finset.range n, Nat.log 2 (A i + 1) + 2 * n := by
    calc
      ∑ i ∈ Finset.range n, (Nat.logStar (A i) + 1)
        ≤ ∑ i ∈ Finset.range n, (Nat.log 2 (A i + 1) + 2) :=
          Finset.sum_le_sum fun i _ ↦ by have := hls_le_log (A i); omega
      _ = ∑ i ∈ Finset.range n, Nat.log 2 (A i + 1) + ∑ _i ∈ Finset.range n, 2 :=
          Finset.sum_add_distrib
      _ = ∑ i ∈ Finset.range n, Nat.log 2 (A i + 1) + 2 * n := by
          rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range, Nat.mul_comm]
  have hlogsum := sum_log_le_of_cfSeparated (Nat.pow_pos Nat.two_pos (n := shift)) hsep hbound
  calc
    CFArray.totalFitSteps n shift maxVal A
      ≤ ∑ i ∈ Finset.range n, (Nat.logStar (A i) + 1) := hspec
    _ ≤ ∑ i ∈ Finset.range n, Nat.log 2 (A i + 1) + 2 * n := hsum_le
    _ ≤ (2 * 2 ^ shift * n + Nat.log 2 (maxVal + 1)) + 2 * n := Nat.add_le_add_right hlogsum (2 * n)
    _ = (2 * 2 ^ shift + 2) * n + Nat.log 2 (maxVal + 1) := by ring

private theorem clog_le_self (m : ℕ) : Nat.clog 2 m ≤ m :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr Nat.lt_two_pow_self.le

private theorem clog_add_two_le (m : ℕ) : Nat.clog 2 (m + 2) ≤ Nat.log 2 m + 2 := by
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
  have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two m
  have hpow : 2 ≤ 2 ^ (Nat.log 2 m + 1) := by
    rw [Nat.pow_succ]
    have := Nat.one_le_two_pow (n := Nat.log 2 m)
    omega
  rw [Nat.pow_succ]
  omega

/-- **Exact bit-space bound for `CFArray`** (`main.tex:480`):
`bitSize ≤ (2 * shift + 11) * n + 2 * (maxLevel + shift + 3) ^ 2 + 4`. -/
theorem CFArray.bitSize_le {n shift maxVal : ℕ} {A : ℕ → ℕ}
    (hsep : CFSeparated (2 ^ shift) n A) (hbound : ∀ i < n, A i ≤ maxVal) :
    (CFArray.build n shift maxVal A).bitSize ≤
      (2 * shift + 11) * n + 2 * (cfTargetLevel shift maxVal + shift + 3) ^ 2 + 4 := by
  have hspec := CFArray.buildLoop_spec hsep hbound le_rfl
  set L := cfTargetLevel shift maxVal
  have hlen : (CFArray.build n shift maxVal A).len = n := hspec.1
  have hsh : (CFArray.build n shift maxVal A).shift = shift := hspec.2.1
  have hml : (CFArray.build n shift maxVal A).maxLevel = L := hspec.2.2.1
  rw [CFArray.bitSize, hlen, hsh, hml]
  have hcl_sh : Nat.clog 2 (shift + 2) ≤ shift + 2 := clog_add_two_le shift |>.trans (by
    have := Nat.log_le_self 2 shift; omega)
  have hcl_L : Nat.clog 2 (L + 2) ≤ L + 2 := clog_add_two_le L |>.trans (by
    have := Nat.log_le_self 2 L; omega)
  by_cases hn : n = 0
  · subst hn
    simp only [cfSlots, ↓reduceIte, Nat.zero_mul, Finset.sum_const_zero, Nat.add_zero]
    have hcl_2 : Nat.clog 2 (0 + 2) = 1 := by decide
    rw [hcl_2, Nat.mul_one]
    have hsq : 2 * L + shift + 6 ≤ 2 * (L + shift + 3) ^ 2 + 4 := by
      have hle : L + shift + 3 ≤ (L + shift + 3) ^ 2 := Nat.le_self_pow (by decide) _
      omega
    omega
  · simp only [cfSlots, hn, ↓reduceIte]
    have hsplit : ∑ k ∈ Finset.range (L + 1), ((n - 1) / 2 ^ k + 1) * (k + shift + 2) =
        ∑ k ∈ Finset.range (L + 1), ((n - 1) / 2 ^ k) * k +
        (shift + 2) * (∑ k ∈ Finset.range (L + 1), (n - 1) / 2 ^ k) +
        ∑ k ∈ Finset.range (L + 1), (k + shift + 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    have h1 := sum_div_two_pow_mul_le (n - 1) (L + 1)
    have h2 := sum_div_two_pow_le (n - 1) (L + 1)
    have h3 : ∑ k ∈ Finset.range (L + 1), (k + shift + 2) ≤ (L + shift + 2) ^ 2 := by
      calc
        ∑ k ∈ Finset.range (L + 1), (k + shift + 2)
          ≤ ∑ _k ∈ Finset.range (L + 1), (L + shift + 2) :=
            Finset.sum_le_sum fun k hk ↦ by have := Finset.mem_range.mp hk; omega
        _ = (L + 1) * (L + shift + 2) := by
            rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range]
        _ ≤ (L + shift + 2) * (L + shift + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = (L + shift + 2) ^ 2 := by ring
    have h2' : (shift + 2) * (∑ k ∈ Finset.range (L + 1), (n - 1) / 2 ^ k) ≤
        (shift + 2) * (2 * (n - 1)) := Nat.mul_le_mul_left _ h2
    have hlin : 2 * (n - 1) + (shift + 2) * (2 * (n - 1)) ≤ (2 * shift + 6) * n := by
      have : 2 * (n - 1) + (shift + 2) * (2 * (n - 1)) = (2 * shift + 6) * (n - 1) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
    have hcl_n : (L + 2) * Nat.clog 2 (n + 2) ≤ (L + 2) ^ 2 + (Nat.clog 2 (n + 2)) ^ 2 := by
      by_cases h : L + 2 ≤ Nat.clog 2 (n + 2)
      · have hm := Nat.mul_le_mul_right (Nat.clog 2 (n + 2)) h
        rw [← sq] at hm
        omega
      · have hm := Nat.mul_le_mul_left (L + 2) (Nat.le_of_not_ge h)
        rw [← sq] at hm
        omega
    have hcl_n_sq : (Nat.clog 2 (n + 2)) ^ 2 ≤ 5 * n + 4 := by
      have hle : Nat.clog 2 (n + 2) ≤ Nat.log 2 n + 2 := clog_add_two_le n
      exact (Nat.pow_le_pow_left hle 2).trans (log_add_two_sq_le n)
    have hsq_sum : (L + 2) ^ 2 + (L + shift + 2) ^ 2 + (shift + 2) + (L + 2) ≤
        2 * (L + shift + 3) ^ 2 := by
      have hle1 : (L + 2) ^ 2 ≤ (L + shift + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hle2 : (L + shift + 2) ^ 2 + 2 * (L + shift + 2) + 1 = (L + shift + 3) ^ 2 := by ring
      omega
    have hdist : (2 * shift + 6) * n + 5 * n = (2 * shift + 11) * n := by ring
    omega

/-- **Linear `O(n)` bit-space bound for `CFArray`** (`main.tex:467`) whenever `maxVal ≤ 2 * n`. -/
theorem CFArray.bitSize_linear_le {n shift maxVal : ℕ} {A : ℕ → ℕ}
    (hsep : CFSeparated (2 ^ shift) n A) (hbound : ∀ i < n, A i ≤ maxVal)
    (hmax : maxVal ≤ 2 * n) :
    (CFArray.build n shift maxVal A).bitSize ≤
      (2 * shift + 46) * n + 3 * shift ^ 2 + 18 := by
  have hL : cfTargetLevel shift maxVal ≤ Nat.log 2 (2 * n) := by
    have hmono := cfTargetLevel_mono (shift := shift) hmax
    have hle : cfTargetLevel shift (2 * n) ≤ Nat.log 2 (2 * n) := by
      simp only [cfTargetLevel]
      split_ifs <;> omega
    exact hmono.trans hle
  have hspec := CFArray.buildLoop_spec hsep hbound le_rfl
  set L := cfTargetLevel shift maxVal
  have hlen : (CFArray.build n shift maxVal A).len = n := hspec.1
  have hsh : (CFArray.build n shift maxVal A).shift = shift := hspec.2.1
  have hml : (CFArray.build n shift maxVal A).maxLevel = L := hspec.2.2.1
  rw [CFArray.bitSize, hlen, hsh, hml]
  have hcl_sh : Nat.clog 2 (shift + 2) ≤ shift ^ 2 + 2 := by
    have h0 : Nat.clog 2 (shift + 2) ≤ shift + 2 := (clog_add_two_le shift).trans (by
      have := Nat.log_le_self 2 shift; omega)
    have h1 : shift ≤ shift ^ 2 := Nat.le_self_pow (by decide) shift
    omega
  by_cases hn : n = 0
  · subst hn
    simp only [cfSlots, ↓reduceIte, Nat.zero_mul, Finset.sum_const_zero, Nat.add_zero]
    have hmax0 : maxVal = 0 := by omega
    have hL0 : L = 0 := by
      simp only [L, hmax0, cfTargetLevel]
      have hpow2 : 0 < 2 ^ (shift + 1) := Nat.pow_pos Nat.two_pos
      simp only [hpow2, ↓reduceIte]
    rw [hL0]
    have hcl_2 : Nat.clog 2 (0 + 2) = 1 := by decide
    rw [hcl_2]
    omega
  · simp only [cfSlots, hn, ↓reduceIte]
    have hsplit : ∑ k ∈ Finset.range (L + 1), ((n - 1) / 2 ^ k + 1) * (k + shift + 2) =
        ∑ k ∈ Finset.range (L + 1), ((n - 1) / 2 ^ k) * k +
        (shift + 2) * (∑ k ∈ Finset.range (L + 1), (n - 1) / 2 ^ k) +
        ∑ k ∈ Finset.range (L + 1), (k + shift + 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    have h1 := sum_div_two_pow_mul_le (n - 1) (L + 1)
    have h2 := sum_div_two_pow_le (n - 1) (L + 1)
    have h3 : ∑ k ∈ Finset.range (L + 1), (k + shift + 2) ≤ (L + shift + 2) ^ 2 := by
      calc
        ∑ k ∈ Finset.range (L + 1), (k + shift + 2)
          ≤ ∑ _k ∈ Finset.range (L + 1), (L + shift + 2) :=
            Finset.sum_le_sum fun k hk ↦ by have := Finset.mem_range.mp hk; omega
        _ = (L + 1) * (L + shift + 2) := by
            rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range]
        _ ≤ (L + shift + 2) * (L + shift + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = (L + shift + 2) ^ 2 := by ring
    have h2' : (shift + 2) * (∑ k ∈ Finset.range (L + 1), (n - 1) / 2 ^ k) ≤
        (shift + 2) * (2 * (n - 1)) := Nat.mul_le_mul_left _ h2
    have hlin : 2 * (n - 1) + (shift + 2) * (2 * (n - 1)) ≤ (2 * shift + 6) * n := by
      have : 2 * (n - 1) + (shift + 2) * (2 * (n - 1)) = (2 * shift + 6) * (n - 1) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
    have hlog2n : (Nat.log 2 (2 * n) + 2) ^ 2 ≤ 10 * n + 4 := by
      have := log_add_two_sq_le (2 * n); omega
    have hsq_L : (L + shift + 2) ^ 2 ≤ 2 * (Nat.log 2 (2 * n) + 2) ^ 2 + 2 * shift ^ 2 := by
      have hle1 : (L + shift + 2) ^ 2 ≤ ((Nat.log 2 (2 * n) + 2) + shift) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hcs : ∀ a b : ℕ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
        intro a b
        have : (a + b) ^ 2 + (if a ≤ b then b - a else a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
          split_ifs with h
          · zify [h]; ring
          · push Not at h; zify [le_of_lt h]; ring
        omega
      exact hle1.trans (hcs _ _)
    have hcl_n : Nat.clog 2 (n + 2) ≤ Nat.log 2 (2 * n) + 2 :=
      (clog_add_two_le n).trans (by
        have := Nat.log_mono_right (b := 2) (by omega : n ≤ 2 * n); omega)
    have hcl_L_le : Nat.clog 2 (L + 2) ≤ Nat.log 2 (2 * n) + 2 :=
      (clog_add_two_le L).trans (by
        have := Nat.log_le_self 2 L; omega)
    have hcl_n_mul : (L + 2) * Nat.clog 2 (n + 2) ≤ (Nat.log 2 (2 * n) + 2) ^ 2 := by
      have hL2 : L + 2 ≤ Nat.log 2 (2 * n) + 2 := by omega
      have hsq' : (Nat.log 2 (2 * n) + 2) ^ 2 = (Nat.log 2 (2 * n) + 2) * (Nat.log 2 (2 * n) + 2) :=
        by ring
      rw [hsq']
      exact Nat.mul_le_mul hL2 hcl_n
    have hcl_L_sq : Nat.clog 2 (L + 2) ≤ (Nat.log 2 (2 * n) + 2) ^ 2 :=
      hcl_L_le.trans (Nat.le_self_pow (by decide) _)
    have hdist : (2 * shift + 6) * n + 40 * n = (2 * shift + 46) * n := by ring
    omega

end Papers.arxiv_2410_09984
