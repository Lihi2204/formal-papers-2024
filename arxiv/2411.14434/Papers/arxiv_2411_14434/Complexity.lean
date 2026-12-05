module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Burge, Michel Barbeau, Joaquin
   Garcia-Alfaro, "Quantum CORDIC -- Arcsin on a Budget", arXiv:2411.14434v1,
   https://arxiv.org/abs/2411.14434. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2411_14434.DivMult
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis of Quantum CORDIC (Section 7)

Formalizes the time, gate, and space complexity analysis of Section 7 (`main.tex:501-522`,
`arXiv:2411.14434v1`) of Burge, Barbeau, and Garcia-Alfaro, *"Quantum CORDIC -- Arcsin on a
Budget"*:

1. Exact Section 7 algebraic identity and `< 14 n` upper bound (`main.tex:508-511`):
   `3 ∑_{i=1}^{⌊n/2⌋} (√5 n / φ^{2i} + 2) + ∑_{i=1}^n 6 < 14 n`.
2. Compiling counterexample showing that the paper's stated iteration bound
   `⌈√5 φ^{-m} n⌉` (`main.tex:506, 643`) is insufficient for `n`-bit `Mult`/`Div` precision at
   `n = 100, m = 20`, paired with a sharp sufficient iteration schedule `sufficientMultIters`
   that provably achieves `m · F[J] ≥ n` bits of accuracy while keeping the total number of
   additions strictly linear (`≤ 21 n`).
3. Asymptotic `O(n log n)` layer complexity and `O(n^2)` CNOT complexity (`main.tex:513-514`)
   using `Asymptotics.IsBigO`, together with the `5 n - 1` / `5 n` qubit space counts
   (`main.tex:401-408, 517-521`).

## Main definitions

* `Papers.arxiv_2411_14434.sufficientMultIters`: explicit even `J ≥ 2` guaranteeing
  `m · F[J] ≥ n` for `1 ≤ m`.
* `Papers.arxiv_2411_14434.totalCordicAdditions`: total addition count across `n` iterations
  of Algorithm 1 using `sufficientMultIters` for the 3 calls to `Mult` per step `i ≤ ⌊n/2⌋`
  plus 6 direct additions per step.
* `Papers.arxiv_2411_14434.cordicQubitCount`, `binaryToAmpQubitCount`: exact qubit register
  counts (`5 n - 1` and `5 n`).

## Main results

* `Papers.arxiv_2411_14434.section7_addition_sum_eq_even`,
  `section7_addition_sum_lt_14n`: exact identity and `< 14 n` bound of `main.tex:508-511`.
* `Papers.arxiv_2411_14434.mult_iter_formula_insufficient_counterexample`: counterexample to
  `⌈√5 φ^{-m} n⌉` achieving `n`-bit accuracy at `n = 100, m = 20`.
* `Papers.arxiv_2411_14434.sufficientMultIters_spec`,
  `totalCordicAdditions_le`: `n`-bit precision guarantee and linear `≤ 21 n` addition bound.
* `Papers.arxiv_2411_14434.cordic_layer_complexity_isBigO`,
  `cordic_cnot_complexity_isBigO`: `O(n log n)` layer and `O(n^2)` CNOT complexity.
* `Papers.arxiv_2411_14434.cordicQubitCount_eq`, `binaryToAmpQubitCount_eq`: exact qubit
  counts `5 n - 1` and `5 n`.
-/

public section

namespace Papers.arxiv_2411_14434

open Asymptotics Filter Finset Real

/-! ### Section 7 geometric sum identity and `< 14 n` bound (`main.tex:508-511`) -/

/-- Exact finite geometric sum `∑_{i=1}^k φ^{-2i} = (1 - φ^{-2k}) / φ`. -/
theorem sum_inv_goldenRatio_two_mul (k : ℕ) :
    ∑ i ∈ Icc 1 k, (Real.goldenRatio ^ (2 * i))⁻¹ =
      (1 - (Real.goldenRatio ^ (2 * k))⁻¹) / Real.goldenRatio := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi_ne : Real.goldenRatio ≠ 0 := hphi_pos.ne'
  have hphi_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  induction k with
  | zero => simp
  | succ m ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have hpow : Real.goldenRatio ^ (2 * (m + 1)) =
        Real.goldenRatio ^ (2 * m) * Real.goldenRatio ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hpow, hphi_sq]
    have hpm_ne : Real.goldenRatio ^ (2 * m) ≠ 0 := pow_ne_zero _ hphi_ne
    have h1_ne : Real.goldenRatio + 1 ≠ 0 := by linarith
    field_simp
    have hsq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination hphi_sq - (1 / 4 : ℝ) * hsq5

/-- Numerical bound `9 + 3 √5 / φ < 14` (`main.tex:510`). -/
theorem nine_add_three_sqrt_five_div_goldenRatio_lt_fourteen :
    9 + 3 * √5 / Real.goldenRatio < 14 := by
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsqrt5_gt : (2 : ℝ) < √5 := by
    have h4 : (2 : ℝ) ^ 2 < √5 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hphi_def : Real.goldenRatio = (1 + √5) / 2 := rfl
  have hdiv : 3 * √5 / Real.goldenRatio = (15 - 3 * √5) / 2 := by
    rw [div_eq_iff hphi_pos.ne', hphi_def]
    have hsq : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have h3s5 : 5 < 3 * √5 := by
    have h25 : (5 : ℝ) ^ 2 < (3 * √5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  linarith

/-- **Exact Section 7 display identity for even `n = 2 k` (`main.tex:509-510`)**:
`3 ∑_{i=1}^k (√5 (2k) / φ^{2i} + 2) + ∑_{i=1}^{2k} 6 = 9 (2k) + 3 √5 (2k) ∑_{i=1}^k φ^{-2i}`. -/
theorem section7_addition_sum_eq_even (k : ℕ) :
    3 * ∑ i ∈ Icc 1 k, (√5 * (2 * k : ℝ) / Real.goldenRatio ^ (2 * i) + 2) +
        ∑ _i ∈ Icc 1 (2 * k), (6 : ℝ) =
      9 * (2 * k : ℝ) +
        3 * √5 * (2 * k : ℝ) * ∑ i ∈ Icc 1 k, (Real.goldenRatio ^ (2 * i))⁻¹ := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Nat.card_Icc, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  have hpull : ∑ i ∈ Icc 1 k, √5 * (2 * (k : ℝ)) / Real.goldenRatio ^ (2 * i) =
      √5 * (2 * (k : ℝ)) * ∑ i ∈ Icc 1 k, (Real.goldenRatio ^ (2 * i))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ div_eq_mul_inv _ _
  rw [hpull]
  push_cast
  ring

/-- **Section 7 `< 14 n` addition-count inequality (`main.tex:508-511`)**:
for every `n ≥ 1`,
`3 ∑_{i=1}^{⌊n/2⌋} (√5 n / φ^{2i} + 2) + ∑_{i=1}^n 6 < 14 n`. -/
theorem section7_addition_sum_lt_14n {n : ℕ} (hn : 1 ≤ n) :
    3 * ∑ i ∈ Icc 1 (n / 2), (√5 * (n : ℝ) / Real.goldenRatio ^ (2 * i) + 2) +
        ∑ _i ∈ Icc 1 n, (6 : ℝ) <
      14 * (n : ℝ) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Nat.card_Icc, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  have hpull : ∑ i ∈ Icc 1 (n / 2), √5 * (n : ℝ) / Real.goldenRatio ^ (2 * i) =
      √5 * (n : ℝ) * ∑ i ∈ Icc 1 (n / 2), (Real.goldenRatio ^ (2 * i))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ div_eq_mul_inv _ _
  rw [hpull, sum_inv_goldenRatio_two_mul]
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hpow_pos : 0 < (Real.goldenRatio ^ (2 * (n / 2)))⁻¹ := by positivity
  have hsum_lt : (1 - (Real.goldenRatio ^ (2 * (n / 2)))⁻¹) / Real.goldenRatio <
      1 / Real.goldenRatio :=
    div_lt_div_of_pos_right (by linarith) hphi_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hhalf : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by
    have : (n / 2) * 2 ≤ n := Nat.div_mul_le_self n 2
    exact_mod_cast this
  have h9 := nine_add_three_sqrt_five_div_goldenRatio_lt_fourteen
  have hsqrt5_pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hterm : 3 * (√5 * (n : ℝ) * ((1 - (Real.goldenRatio ^ (2 * (n / 2)))⁻¹) /
      Real.goldenRatio)) < 3 * (√5 * (n : ℝ) * (1 / Real.goldenRatio)) := by
    have hcoeff : 0 < 3 * (√5 * (n : ℝ)) := by positivity
    nlinarith
  have hrew : 3 * (√5 * (n : ℝ) * (1 / Real.goldenRatio)) = (3 * √5 / Real.goldenRatio) * n := by
    ring
  nlinarith

/-! ### Iteration-count formalization note and linear-addition repair (`main.tex:506, 643`) -/

/-- **Counterexample to the iteration count `⌈√5 φ^{-m} n⌉` (`main.tex:506, 643`)**:
at `n = 100` and `m = 20`, `√5 · φ^{-20} · 100 < 1`, so `⌈√5 φ^{-20} · 100⌉ = 1`, yielding
only `m · F[1] = 20 < 100` bits of precision in `Div`/`Mult`. -/
theorem mult_iter_formula_insufficient_counterexample :
    √5 * (Real.goldenRatio ^ 20)⁻¹ * 100 < 1 ∧
    Nat.ceil (√5 * (Real.goldenRatio ^ 20)⁻¹ * 100) = 1 ∧
    20 * fib1 (Nat.ceil (√5 * (Real.goldenRatio ^ 20)⁻¹ * 100)) < 100 := by
  have hphi_gt : (3 / 2 : ℝ) < Real.goldenRatio := by
    have hphi_def : Real.goldenRatio = (1 + √5) / 2 := rfl
    have h2 : (2 : ℝ) < √5 := by
      have : (2 : ℝ) ^ 2 < √5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    linarith
  have hsqrt5_lt : √5 < 3 := by
    have : √5 ^ 2 < (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hpow : (300 : ℝ) < Real.goldenRatio ^ 20 := by
    have h1 : (3 / 2 : ℝ) ^ 20 < Real.goldenRatio ^ 20 :=
      pow_lt_pow_left₀ hphi_gt (by norm_num) (by norm_num)
    have h2 : (300 : ℝ) < (3 / 2 : ℝ) ^ 20 := by norm_num
    linarith
  have hlt1 : √5 * (Real.goldenRatio ^ 20)⁻¹ * 100 < 1 := by
    have hpos : 0 < Real.goldenRatio ^ 20 := by positivity
    rw [mul_comm √5, mul_assoc, ← div_eq_inv_mul, div_lt_one hpos]
    nlinarith
  have hpos_val : 0 < √5 * (Real.goldenRatio ^ 20)⁻¹ * 100 := by positivity
  have hceil : Nat.ceil (√5 * (Real.goldenRatio ^ 20)⁻¹ * 100) = 1 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by norm_num; linarith)
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos_val).ne'
  refine ⟨hlt1, hceil, ?_⟩
  rw [hceil, fib1_one]
  omega

/-- Elementary dyadic lower bound on even-indexed Fibonacci numbers: `2^t ≤ F[2 t]`. -/
theorem two_pow_le_fib1_two_mul (t : ℕ) : 2 ^ t ≤ fib1 (2 * t) := by
  induction t with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, fib1_add_two, pow_succ]
    have hle : fib1 (2 * r) ≤ fib1 (2 * r + 1) := fib1_le_fib1_succ (2 * r)
    omega

/-- Explicit even iteration schedule `J(m, n) ≥ 2` for `Div`/`Mult` with shift `m` and target
precision `n` bits: `J(m, n) = 2 · max 1 (clog 2 ⌈n / m⌉)`. -/
def sufficientMultIters (m n : ℕ) : ℕ :=
  2 * max 1 (Nat.clog 2 ((n + m - 1) / m))

/-- **Precision guarantee of `sufficientMultIters`**: for every `m ≥ 1` and `n : ℕ`,
`sufficientMultIters m n` is even, `≥ 2`, and achieves `n ≤ m · F[J]`, ensuring full `n`-bit
accuracy (`≤ 2^{-n}`) in `Div` (`divAlg_correct`) and `Mult` (`multAlg_correct`). -/
theorem sufficientMultIters_spec {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Even (sufficientMultIters m n) ∧
    2 ≤ sufficientMultIters m n ∧
    n ≤ m * fib1 (sufficientMultIters m n) := by
  set t := max 1 (Nat.clog 2 ((n + m - 1) / m))
  refine ⟨⟨t, by simp [sufficientMultIters, t, two_mul]⟩, ?_, ?_⟩
  · have ht : 1 ≤ t := le_max_left _ _
    simp only [sufficientMultIters]
    omega
  · have hclog : (n + m - 1) / m ≤ 2 ^ t := by
      calc
        (n + m - 1) / m ≤ 2 ^ Nat.clog 2 ((n + m - 1) / m) :=
          Nat.le_pow_clog (by omega) _
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hfib : 2 ^ t ≤ fib1 (2 * t) := two_pow_le_fib1_two_mul t
    have hceil : n ≤ m * ((n + m - 1) / m) := by
      have hdiv := Nat.div_add_mod (n + m - 1) m
      have hmod : (n + m - 1) % m < m := Nat.mod_lt _ (by omega)
      omega
    calc
      n ≤ m * ((n + m - 1) / m) := hceil
      _ ≤ m * 2 ^ t := Nat.mul_le_mul_left m hclog
      _ ≤ m * fib1 (2 * t) := Nat.mul_le_mul_left m hfib

/-- Total number of additions in `n` iterations of Algorithm 1 (skipping Line 10):
3 calls to `Mult` (each taking `J + 2` additions) for steps `i = 1, ..., ⌊n / 2⌋`,
plus 6 additions per step for `i = 1, ..., n` (`main.tex:505-512`). -/
def totalCordicAdditions (n : ℕ) : ℕ :=
  3 * ∑ i ∈ Icc 1 (n / 2), (sufficientMultIters (2 * i) n + 2) + 6 * n

private theorem sum_clog_ceil_div_le (n : ℕ) :
    ∑ i ∈ Icc 1 (n / 2), max 1 (Nat.clog 2 ((n + 2 * i - 1) / (2 * i))) ≤ 2 * n := by
  -- Express `max 1 c = 1 + (c - 1)` and double-count `(c - 1)` via dyadic levels `d ≥ 1`.
  have hdecomp : ∀ c : ℕ, max 1 c = 1 + (c - 1) := by intro c; omega
  simp_rw [hdecomp]
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul,
    mul_one]
  set B := Nat.clog 2 n + 1
  have hbound_c : ∀ i ∈ Icc 1 (n / 2),
      Nat.clog 2 ((n + 2 * i - 1) / (2 * i)) - 1 =
        ∑ d ∈ Icc 1 B, if d < Nat.clog 2 ((n + 2 * i - 1) / (2 * i)) then 1 else 0 := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hi2 : i ≤ n / 2 := (mem_Icc.mp hi).2
    have hq_le : (n + 2 * i - 1) / (2 * i) ≤ n := by
      apply Nat.div_le_of_le_mul
      have h2i : 2 * i ≤ n := by omega
      have hmul : 2 * n ≤ 2 * i * n := Nat.mul_le_mul_right n (by omega)
      omega
    have hc_le : Nat.clog 2 ((n + 2 * i - 1) / (2 * i)) ≤ B := by
      have := Nat.clog_mono_right 2 hq_le
      omega
    have hfilter : (Icc 1 B).filter (fun d ↦ d < Nat.clog 2 ((n + 2 * i - 1) / (2 * i))) =
        Icc 1 (Nat.clog 2 ((n + 2 * i - 1) / (2 * i)) - 1) := by
      ext d
      simp only [mem_filter, mem_Icc]
      omega
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega
  have hsum_swap :
      ∑ i ∈ Icc 1 (n / 2), (Nat.clog 2 ((n + 2 * i - 1) / (2 * i)) - 1) =
        ∑ d ∈ Icc 1 B,
          ∑ i ∈ Icc 1 (n / 2), if d < Nat.clog 2 ((n + 2 * i - 1) / (2 * i)) then 1 else 0 := by
    rw [Finset.sum_congr rfl hbound_c, Finset.sum_comm]
  rw [hsum_swap]
  have hlevel : ∀ d ∈ Icc 1 B,
      (∑ i ∈ Icc 1 (n / 2),
          if d < Nat.clog 2 ((n + 2 * i - 1) / (2 * i)) then 1 else 0) ≤ n / 2 ^ d := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hsub : (Icc 1 (n / 2)).filter
        (fun i ↦ d < Nat.clog 2 ((n + 2 * i - 1) / (2 * i))) ⊆ Icc 1 (n / 2 ^ d) := by
      intro i hi
      obtain ⟨hiIcc, hlt⟩ := mem_filter.mp hi
      have hi1 : 1 ≤ i := (mem_Icc.mp hiIcc).1
      have hpow_lt : 2 ^ d < (n + 2 * i - 1) / (2 * i) :=
        (Nat.lt_clog_iff_pow_lt (by omega)).mp hlt
      have hmul : 2 ^ d * (2 * i) < n + 2 * i := by
        have h1 : 2 ^ d + 1 ≤ (n + 2 * i - 1) / (2 * i) := hpow_lt
        have h2 : (2 ^ d + 1) * (2 * i) ≤ n + 2 * i - 1 := by
          calc
            (2 ^ d + 1) * (2 * i)
                ≤ ((n + 2 * i - 1) / (2 * i)) * (2 * i) := Nat.mul_le_mul_right _ h1
            _ ≤ n + 2 * i - 1 := Nat.div_mul_le_self _ _
        have h3 : (2 ^ d + 1) * (2 * i) = 2 ^ d * (2 * i) + 2 * i := by ring
        omega
      have hpow_i : i * 2 ^ d ≤ n := by
        have h2d : 2 ≤ 2 ^ d := by
          calc
            2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd1
        have h1 : 2 ^ d * (2 * i) = 2 * (i * 2 ^ d) := by ring
        have h2 : 2 * i ≤ i * 2 ^ d := by
          calc
            2 * i = i * 2 := Nat.mul_comm 2 i
            _ ≤ i * 2 ^ d := Nat.mul_le_mul_left i h2d
        omega
      rw [mem_Icc]
      exact ⟨hi1, (Nat.le_div_iff_mul_le (by positivity)).mpr hpow_i⟩
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    calc
      ((Icc 1 (n / 2)).filter _).card ≤ (Icc 1 (n / 2 ^ d)).card := Finset.card_le_card hsub
      _ = n / 2 ^ d := by simp [Nat.card_Icc]
  have hgeom_nat : ∀ k : ℕ, (∑ d ∈ Icc 1 k, n / 2 ^ d) ≤ n := by
    intro k
    have hreal : ((∑ d ∈ Icc 1 k, n / 2 ^ d : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hgs : ∑ d ∈ Icc 1 k, ((2 : ℝ) ^ d)⁻¹ = 1 - ((2 : ℝ) ^ k)⁻¹ := by
        induction k with
        | zero => simp
        | succ r ih =>
          have hIcc : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]
          field_simp
          ring
      have hle : ∑ d ∈ Icc 1 k, ((n / 2 ^ d : ℕ) : ℝ) ≤
          ∑ d ∈ Icc 1 k, (n : ℝ) * ((2 : ℝ) ^ d)⁻¹ := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [← div_eq_mul_inv]
        exact_mod_cast Nat.cast_div_le (α := ℝ) (m := n) (n := 2 ^ d)
      calc
        ∑ d ∈ Icc 1 k, ((n / 2 ^ d : ℕ) : ℝ)
            ≤ ∑ d ∈ Icc 1 k, (n : ℝ) * ((2 : ℝ) ^ d)⁻¹ := hle
        _ = (n : ℝ) * ∑ d ∈ Icc 1 k, ((2 : ℝ) ^ d)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ = (n : ℝ) * (1 - ((2 : ℝ) ^ k)⁻¹) := by rw [hgs]
        _ ≤ (n : ℝ) * 1 := by
              have : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
              nlinarith
        _ = (n : ℝ) := mul_one _
    exact_mod_cast hreal
  have htot : ∑ d ∈ Icc 1 B,
      ∑ i ∈ Icc 1 (n / 2), (if d < Nat.clog 2 ((n + 2 * i - 1) / (2 * i)) then 1 else 0) ≤ n :=
    (Finset.sum_le_sum hlevel).trans (hgeom_nat B)
  omega

/-- **Linear addition count (`O(n)`) with provably `n`-bit-accurate `Mult` schedule**:
for every `n : ℕ`, `totalCordicAdditions n ≤ 21 * n`. -/
theorem totalCordicAdditions_le (n : ℕ) : totalCordicAdditions n ≤ 21 * n := by
  unfold totalCordicAdditions sufficientMultIters
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    smul_eq_mul]
  have hclog := sum_clog_ceil_div_le n
  omega

/-! ### Asymptotic layer (`O(n log n)`), CNOT (`O(n^2)`), and space (`5 n - 1`) complexity -/

/-- **Layer complexity `O(n log n)` (`main.tex:513-514`)**:
combining `O(n)` total additions with any `O(log n)`-depth quantum adder (e.g. Takahashi et al.
2009) yields `O(n log n)` total circuit layers. -/
theorem cordic_layer_complexity_isBigO {addLayers : ℕ → ℝ}
    (hadd : addLayers =O[atTop] fun n : ℕ ↦ Real.log (n : ℝ)) :
    (fun n : ℕ ↦ (totalCordicAdditions n : ℝ) * addLayers n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  have hlin : (fun n : ℕ ↦ (totalCordicAdditions n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
    rw [isBigO_iff]
    refine ⟨21, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast totalCordicAdditions_le n
  exact hlin.mul hadd

/-- **CNOT complexity `O(n^2)` (`main.tex:354, 513-514`)**:
combining `O(n)` total additions using an `O(n)`-CNOT adder with `18 n` CNOTs per step for the
controlled swaps yields `O(n^2)` total CNOT gates. -/
theorem cordic_cnot_complexity_isBigO {addCnots : ℕ → ℝ}
    (hadd : addCnots =O[atTop] fun n : ℕ ↦ (n : ℝ)) :
    (fun n : ℕ ↦ (totalCordicAdditions n : ℝ) * addCnots n + 18 * (n : ℝ) ^ 2) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  have hlin : (fun n : ℕ ↦ (totalCordicAdditions n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
    rw [isBigO_iff]
    refine ⟨21, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast totalCordicAdditions_le n
  have hprod : (fun n : ℕ ↦ (totalCordicAdditions n : ℝ) * addCnots n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 := by
    have hmul := hlin.mul hadd
    simpa only [sq] using hmul
  have hswap : (fun n : ℕ ↦ 18 * (n : ℝ) ^ 2) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 :=
    (isBigO_refl _ _).const_mul_left 18
  exact hprod.add hswap

/-- Space complexity of Quantum CORDIC (without `ang` and `out`):
registers `x` (`n`), `y` (`n`), `t` (`n`), `mult` (`n`), and `d` (`n - 1`) (`main.tex:518-521`). -/
def cordicQubitCount (n : ℕ) : ℕ :=
  n + n + n + n + (n - 1)

/-- Space complexity of the full binary-to-amplitude state `|κ₀⟩` (`main.tex:401-408`), adding the
1-qubit `out` register. -/
def binaryToAmpQubitCount (n : ℕ) : ℕ :=
  cordicQubitCount n + 1

/-- **Minimum qubit count `5 n - 1` (`main.tex:521`)** for `n ≥ 1`. -/
theorem cordicQubitCount_eq {n : ℕ} (hn : 1 ≤ n) : cordicQubitCount n = 5 * n - 1 := by
  unfold cordicQubitCount
  omega

/-- **Full binary-to-amplitude qubit count `5 n` (`main.tex:401`)** for `n ≥ 1`. -/
theorem binaryToAmpQubitCount_eq {n : ℕ} (hn : 1 ≤ n) : binaryToAmpQubitCount n = 5 * n := by
  unfold binaryToAmpQubitCount cordicQubitCount
  omega

end Papers.arxiv_2411_14434

end
