module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Zakharov, "Most integers are not a
   sum of two palindromes", arXiv:2402.10808, https://arxiv.org/abs/2402.10808, DOI:
   https://doi.org/10.1017/S0305004124000276. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Palindrome
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Sort

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Symmetric Digit-Block Swaps, Repaired Proposition 1, and Sumset Compression

This module formalizes the additive-combinatorial core of Dmitrii Zakharov, *Most integers are not a
sum of two palindromes* (`arXiv:2402.10808`, `main.tex`, lines
170–226): the `(d + 2)`-digit swap gadgets `(a, b)` and `(a', b')`, the matched-block count
`S(p, q)` across `t = ⌊n / (3 (d + 2))⌋` aligned blocks, formal disproofs of both unguarded
Proposition 1 at `(g, n, d) = (2, 10, 1)` and the unguarded `2 ^ S(p, q)` multiplicity claim at
`(g, n, d, p, q) = (2, 11, 1, 1193, 513)` alongside their sharp lower-half-separated repairs, and
the unconditional exponential sumset compression bound for `P_n + P_{n - d}`.

## Main declarations

* `Papers.arxiv_2402_10808.zakharovBlockA`, `Papers.arxiv_2402_10808.zakharovBlockB`,
  `Papers.arxiv_2402_10808.zakharovBlockA'`, `Papers.arxiv_2402_10808.zakharovBlockB'`:
  `(d + 2)`-digit base-`g` swap gadgets satisfying `zakharovBlock_add_eq` and
  `zakharovBlock_digitRev_add_eq`.
* `Papers.arxiv_2402_10808.zakharovBlockCount`, `Papers.arxiv_2402_10808.zakharovMatchedIndices`,
  `Papers.arxiv_2402_10808.zakharovMatchCount`: block count `t = n / (3 * (d + 2))`, matched
  index finset in `[1, t]`, and count `S(p, q)`.
* `Papers.arxiv_2402_10808.zakharovMatchCount_two_ten_one_eq_zero`,
  `Papers.arxiv_2402_10808.prop1_unguarded_counterexample`: formal refutation of unguarded
  Proposition 1 at `(g, n, d) = (2, 10, 1)`.
* `Papers.arxiv_2402_10808.card_filter_zakharovMatchCount_le`,
  `Papers.arxiv_2402_10808.card_filter_zakharovMatchCount_le_of_eq_zero_or_three_le`: sharp repaired
  exponential lower tail bound under `2 * (d + 2) * (t + 1) ≤ n - d` (automatic for `t = 0` or
  `3 ≤ t`).
* `Papers.arxiv_2402_10808.zakharovSwapStep`, `Papers.arxiv_2402_10808.zakharovSwapPair`,
  `Papers.arxiv_2402_10808.two_pow_zakharovMatchCount_le_card_representations`,
  `two_pow_zakharovMatchCount_le_card_representations_of_eq_zero_or_three_le`,
  `Papers.arxiv_2402_10808.two_pow_zakharovMatchCount_unguarded_counterexample`: subset-indexed
  symmetric swaps yielding `2 ^ S(p, q)` distinct representations in `P_n ×ˢ P_{n - d}` under
  `2 * (d + 2) * (t + 1) ≤ n - d` (automatic for `t = 0` or `3 ≤ t`), and formal disproof of the
  unguarded claim at `(g, n, d, p, q) = (2, 11, 1, 1193, 513)`.
* `Papers.arxiv_2402_10808.card_add_basePalindromesOfLength_le`: unconditional sumset compression
  bound `#(P_n + P_{n - d}) ≤ 2 * exp(-n / (30 * (d + 2) * g ^ (2 * d + 4))) * #P_n * #P_{n - d}`.

## Source correspondence

* `main.tex` (lines 172–188, `\label{eq2}`): `zakharovBlockA`,
  `zakharovBlockB`, `zakharovBlockA'`, `zakharovBlockB'`, `zakharovBlockA'_eq_sum`,
  `zakharovBlockA_lt`, `zakharovBlockB_lt`, `zakharovBlockA'_lt`,
  `zakharovBlockB'_lt`, `zakharovBlockA'_ne_zakharovBlockA`, `digitRev_zakharovBlockA`,
  `digitRev_zakharovBlockB`, `digitRev_zakharovBlockA'`, `digitRev_zakharovBlockB'`,
  `zakharovBlock_add_eq`, `zakharovBlock_digitRev_add_eq`.
* `main.tex` (lines 191–198, `\label{eqp}`, `\label{eqq}`):
  `zakharovBlockCount`, `zakharovMatchedIndices`, `zakharovMatchCount`,
  `mem_zakharovMatchedIndices_iff_ofDigits`, `two_mul_zakharovBlockCount_add_one_le_sub`.
* `main.tex` (lines 200–209, `\label{prop1}`):
  `zakharovMatchCount_two_ten_one_eq_zero`, `prop1_unguarded_counterexample`,
  `card_filter_zakharovMatchCount_le`,
  `card_filter_zakharovMatchCount_le_of_eq_zero_or_three_le`.
* `main.tex` (lines 211–219, subset-swap multiplicity):
  `zakharovSwapStep`, `zakharovSwapPair`, `zakharovSwapPair_mem`,
  `zakharovSwapPair_add_eq`, `digitSlice_zakharovSwapPair_fst`,
  `injOn_zakharovSwapPair`, `two_pow_zakharovMatchCount_le_card_representations`,
  `two_pow_zakharovMatchCount_le_card_representations_of_eq_zero_or_three_le`,
  `two_pow_zakharovMatchCount_unguarded_counterexample`.
* `main.tex` (lines 220–226, sumset bound):
  `card_add_basePalindromesOfLength_le`.

## Formalization notes

* **Proposition 1 (`\label{prop1}`, lines 200–209) missing lower-half separation for `t ∈ {1, 2}`**:
  With `t = ⌊n / (3 (d + 2))⌋` unrestricted, the `t` slice indicators on
  `[(d + 2) j, (d + 2) j + d + 1]` are i.i.d. Bernoulli(`g ^ (-2 (d + 2))`) only when
  `2 * (d + 2) * (t + 1) ≤ n - d`. At `(g, n, d) = (2, 10, 1)` (`t = 1`), `[3, 5]` straddles
  `(4, 5)` in `P_{10}` (`p_4 = p_5` vs `a = (101)_2`), forcing `S(p, q) = 0` on all `256` pairs
  (`prop1_unguarded_counterexample`); repaired in `card_filter_zakharovMatchCount_le` and
  `card_filter_zakharovMatchCount_le_of_eq_zero_or_three_le`.
* **Subset-swap `2 ^ S(p, q)` multiplicity bound (lines 211–219) missing lower-half separation for
  `t ∈ {1, 2}`**: `(2, 10, 1)` has `S = 0`, whereas at `(g, n, d, p, q) = (2, 11, 1, 1193, 513)`
  (`t = 1`), `[3, 5]` fits in the lower half of `P_{11}` (`a = (101)_2`) and straddles `(4, 5)` in
  `P_{10}` (`b = (000)_2`), giving `S(1193, 513) = 1`, yet `[3, 5]` and its mirror `[4, 6]` in
  `P_{10}` overlap and `(1193, 513)` is the unique pair in `P_{11} ×ˢ P_{10}` summing to `1706`
  (`1 < 2 ^ 1`, `two_pow_zakharovMatchCount_unguarded_counterexample`). Repaired in
  `two_pow_zakharovMatchCount_le_card_representations` and
  `two_pow_zakharovMatchCount_le_card_representations_of_eq_zero_or_three_le`;
  `card_add_basePalindromesOfLength_le` remains unconditional (`80 ≤ t` for `n > 240 (d + 2)`).
-/

public section

namespace Papers.arxiv_2402_10808

open Nat Finset
open scoped Pointwise

/-! ### Zakharov's `(d + 2)`-Digit Swap Gadgets and Reversal Equations -/

/-- First source `(d + 2)`-digit block `a = g ^ (d + 1) + 1` (`1 0 ... 0 1` in base `g`). -/
def zakharovBlockA (g d : ℕ) : ℕ := g ^ (d + 1) + 1

theorem zakharovBlockA_def (g d : ℕ) : zakharovBlockA g d = g ^ (d + 1) + 1 := by rfl

/-- Second source `(d + 2)`-digit block `b = 0` (`0 0 ... 0 0` in base `g`). -/
def zakharovBlockB : ℕ := 0

theorem zakharovBlockB_def : zakharovBlockB = 0 := by rfl

/-- First replacement `(d + 2)`-digit block `a' = g ^ (d + 1) - g` (`0 (g-1) ... (g-1) 0`). -/
def zakharovBlockA' (g d : ℕ) : ℕ := g ^ (d + 1) - g

theorem zakharovBlockA'_def (g d : ℕ) : zakharovBlockA' g d = g ^ (d + 1) - g := by rfl

/-- Second replacement `(d + 2)`-digit block `b' = g + 1` (`0 ... 0 1 1` in base `g`). -/
def zakharovBlockB' (g : ℕ) : ℕ := g + 1

theorem zakharovBlockB'_def (g : ℕ) : zakharovBlockB' g = g + 1 := by rfl

private lemma self_le_pow {g k : ℕ} (hg : 1 ≤ g) (hk : 1 ≤ k) : g ≤ g ^ k := by
  simpa only [pow_one] using Nat.pow_le_pow_right hg hk

/-- Explicit radix-`g` geometric-sum representation `a' = ∑ i ∈ Icc 1 d, g ^ i * (g - 1)` for
`2 ≤ g`. -/
theorem zakharovBlockA'_eq_sum {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    zakharovBlockA' g d = ∑ i ∈ Icc 1 d, g ^ i * (g - 1) := by
  rw [zakharovBlockA'_def]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 d), ← ih, pow_succ g (d + 1), Nat.mul_sub]
    have hle := self_le_pow (by omega : 1 ≤ g) (Nat.le_add_left 1 d)
    have hmul_le : g ^ (d + 1) * 1 ≤ g ^ (d + 1) * g := Nat.mul_le_mul_left _ (by omega)
    omega

/-- For `2 ≤ g`, `zakharovBlockA g d` fits in `d + 2` base-`g` digits (`< g ^ (d + 2)`). -/
theorem zakharovBlockA_lt {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : zakharovBlockA g d < g ^ (d + 2) := by
  rw [zakharovBlockA_def]
  have h1 : 2 ≤ g ^ (d + 1) := hg.trans (self_le_pow (by omega) (Nat.le_add_left 1 d))
  calc g ^ (d + 1) + 1 < 2 * g ^ (d + 1) := by omega
    _ ≤ g * g ^ (d + 1) := Nat.mul_le_mul_right _ hg
    _ = g ^ (d + 2) := pow_succ'.symm

/-- For `2 ≤ g`, `zakharovBlockB` fits in `d + 2` base-`g` digits (`< g ^ (d + 2)`). -/
theorem zakharovBlockB_lt {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : zakharovBlockB < g ^ (d + 2) := by
  rw [zakharovBlockB_def]; exact pow_pos (Nat.zero_lt_of_lt hg) (d + 2)

/-- For `2 ≤ g`, `zakharovBlockA' g d` fits in `d + 2` base-`g` digits (`< g ^ (d + 2)`). -/
theorem zakharovBlockA'_lt {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : zakharovBlockA' g d < g ^ (d + 2) := by
  rw [zakharovBlockA'_def]; have hg0 := Nat.zero_lt_of_lt hg
  exact (Nat.sub_lt (pow_pos hg0 _) hg0).trans_le (Nat.pow_le_pow_right hg0 (Nat.le_succ _))

/-- For `2 ≤ g`, `zakharovBlockB' g` fits in `d + 2` base-`g` digits (`< g ^ (d + 2)`). -/
theorem zakharovBlockB'_lt {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : zakharovBlockB' g < g ^ (d + 2) := by
  rw [zakharovBlockB'_def]
  calc g + 1 < 2 * g := by omega
    _ ≤ g * g := Nat.mul_le_mul_right g hg
    _ = g ^ 2 := (sq g).symm
    _ ≤ g ^ (d + 2) := Nat.pow_le_pow_right (Nat.zero_lt_of_lt hg) (Nat.le_add_left 2 d)

/-- For `2 ≤ g`, `zakharovBlockA' g d` is distinct from `zakharovBlockA g d`. -/
theorem zakharovBlockA'_ne_zakharovBlockA {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    zakharovBlockA' g d ≠ zakharovBlockA g d := by
  rw [zakharovBlockA'_def, zakharovBlockA_def]
  have := Nat.sub_lt (pow_pos (Nat.zero_lt_of_lt hg) (d + 1)) (Nat.zero_lt_of_lt hg); omega

/-- Reversing `zakharovBlockA g d` across width `d + 2` leaves it fixed when `2 ≤ g`. -/
@[simp]
theorem digitRev_zakharovBlockA {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    digitRev g (d + 2) (zakharovBlockA g d) = zakharovBlockA g d := by
  rw [digitRev_def, zakharovBlockA_def, sum_range_succ, sum_range_succ']
  have hmid :
      ∑ k ∈ range d, ((g ^ (d + 1) + 1) / g ^ (d + 2 - 1 - (k + 1)) % g) * g ^ (k + 1) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkd : k < d := mem_range.mp hk
      have hpow : g ^ (d + 1) = g ^ (d - k) * (g ^ k * g) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      have h1lt := lt_of_lt_of_le (by omega : 1 < g) (self_le_pow (by omega) (by omega : 1 ≤ d - k))
      rw [show d + 2 - 1 - (k + 1) = d - k by omega, hpow, Nat.mul_comm (g ^ (d - k)), add_comm _ 1,
        add_mul_div_right _ _ (by omega : 0 < g ^ (d - k)), div_eq_of_lt h1lt, zero_add,
        Nat.mul_mod_left, zero_mul]
  have h0 : (g ^ (d + 1) + 1) / g ^ (d + 2 - 1 - 0) % g = 1 := by
    have h1lt := lt_of_lt_of_le (by omega : 1 < g) (self_le_pow (by omega) (Nat.le_add_left 1 d))
    rw [show d + 2 - 1 - 0 = d + 1 by omega, add_comm _ 1,
      Nat.add_div_right 1 (pow_pos (by omega : 0 < g) (d + 1)), div_eq_of_lt h1lt, zero_add,
      mod_eq_of_lt hg]
  have htop : (g ^ (d + 1) + 1) / g ^ (d + 2 - 1 - (d + 1)) % g = 1 := by
    rw [show d + 2 - 1 - (d + 1) = 0 by omega, pow_zero, Nat.div_one, pow_succ,
      Nat.mul_add_mod_self_right, mod_eq_of_lt hg]
  rw [hmid, h0, htop, pow_zero]; ring

/-- Reversing `zakharovBlockB` across width `d + 2` yields `0`. -/
@[simp]
theorem digitRev_zakharovBlockB (g d : ℕ) : digitRev g (d + 2) zakharovBlockB = 0 := by
  rw [zakharovBlockB_def, digitRev_zero_val]

/-- Reversing `zakharovBlockA' g d` across width `d + 2` leaves it fixed when `2 ≤ g`. -/
@[simp]
theorem digitRev_zakharovBlockA' {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    digitRev g (d + 2) (zakharovBlockA' g d) = zakharovBlockA' g d := by
  rw [digitRev_def, sum_range_succ, sum_range_succ']
  have h0 : zakharovBlockA' g d / g ^ (d + 2 - 1 - 0) % g = 0 := by
    rw [zakharovBlockA'_def, show d + 2 - 1 - 0 = d + 1 by omega,
      div_eq_of_lt (Nat.sub_lt (pow_pos (by omega) (d + 1)) (by omega)), zero_mod]
  have htop : zakharovBlockA' g d / g ^ (d + 2 - 1 - (d + 1)) % g = 0 := by
    rw [zakharovBlockA'_def, show d + 2 - 1 - (d + 1) = 0 by omega, pow_zero, Nat.div_one,
      pow_succ, show g ^ d * g - g = (g ^ d - 1) * g by rw [Nat.sub_mul, one_mul], Nat.mul_mod_left]
  have hmid :
      ∑ k ∈ range d, (zakharovBlockA' g d / g ^ (d + 2 - 1 - (k + 1)) % g) * g ^ (k + 1) =
        ∑ i ∈ Icc 1 d, g ^ i * (g - 1) := by
    have hdig : ∀ k ∈ range d,
        (zakharovBlockA' g d / g ^ (d + 2 - 1 - (k + 1)) % g) * g ^ (k + 1) =
          g ^ (k + 1) * (g - 1) := fun k hk ↦ by
      have hkd : k < d := mem_range.mp hk
      set P := g ^ (d - k); set Q := g ^ k
      have hP_pos : 0 < P := pow_pos (by omega) (d - k)
      have hgP : g ≤ P := self_le_pow (by omega) (by omega)
      have hQ1 : 1 ≤ Q := one_le_pow k g (by omega)
      have hPQ : g ^ (d + 1) = P * g * Q := by
        dsimp only [P, Q]; rw [← pow_succ, ← pow_add]; congr 1; omega
      have hdecomp : g ^ (d + 1) - g = (P - g) + ((g - 1) + g * (Q - 1)) * P := by
        have hgPQ : g ≤ P * g * Q := by
          simpa using Nat.mul_le_mul (Nat.mul_le_mul_right g (by omega : 1 ≤ P)) hQ1
        rw [hPQ]; zify [hgPQ, hgP, show 1 ≤ g by omega, hQ1]; ring
      rw [zakharovBlockA'_def, show d + 2 - 1 - (k + 1) = d - k by omega, hdecomp,
        add_mul_div_right _ _ hP_pos, div_eq_of_lt (Nat.sub_lt hP_pos (by omega)), zero_add,
        add_mul_mod_self_left, mod_eq_of_lt (by omega : g - 1 < g), Nat.mul_comm]
    rw [Finset.sum_congr rfl hdig]; clear h0 htop hdig
    induction d with
    | zero => simp
    | succ d ih => rw [sum_range_succ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 d), ih]
  rw [h0, htop, hmid, zakharovBlockA'_eq_sum hg d]; ring

/-- Reversing `zakharovBlockB' g` across width `d + 2` yields `g ^ (d + 1) + g ^ d` when `2 ≤ g`. -/
theorem digitRev_zakharovBlockB' {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    digitRev g (d + 2) (zakharovBlockB' g) = g ^ (d + 1) + g ^ d := by
  rw [digitRev_def, zakharovBlockB'_def, sum_range_succ, sum_range_succ]
  have hpre : ∑ i ∈ range d, ((g + 1) / g ^ (d + 2 - 1 - i) % g) * g ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hid : i < d := mem_range.mp hi
      have hlt : g + 1 < g ^ (d + 2 - 1 - i) := by
        calc g + 1 < 2 * g := by omega
          _ ≤ g * g := Nat.mul_le_mul_right g hg
          _ = g ^ 2 := (sq g).symm
          _ ≤ g ^ (d + 2 - 1 - i) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [div_eq_of_lt hlt, zero_mod, zero_mul]
  have hd : (g + 1) / g ^ (d + 2 - 1 - d) % g = 1 := by
    rw [show d + 2 - 1 - d = 1 by omega, pow_one, add_comm g 1,
      Nat.add_div_right 1 (by omega : 0 < g), div_eq_of_lt hg, zero_add, mod_eq_of_lt hg]
  have hd1 : (g + 1) / g ^ (d + 2 - 1 - (d + 1)) % g = 1 := by
    rw [show d + 2 - 1 - (d + 1) = 0 by omega, pow_zero, Nat.div_one, add_comm g 1,
      Nat.add_mod_right, mod_eq_of_lt hg]
  rw [hpre, hd, hd1]; ring

/-- Lower-half block-sum identity `a + b = a' + b'` for `1 ≤ g`. -/
theorem zakharovBlock_add_eq {g : ℕ} (hg : 1 ≤ g) (d : ℕ) :
    zakharovBlockA g d + zakharovBlockB = zakharovBlockA' g d + zakharovBlockB' g := by
  rw [zakharovBlockA_def, zakharovBlockB_def, zakharovBlockA'_def, zakharovBlockB'_def]
  have := self_le_pow hg (Nat.le_add_left 1 d); omega

/-- Upper-half mirrored block-sum identity `g ^ d * r(a) + r(b) = g ^ d * r(a') + r(b')` for
`2 ≤ g`. -/
theorem zakharovBlock_digitRev_add_eq {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    g ^ d * digitRev g (d + 2) (zakharovBlockA g d) + digitRev g (d + 2) zakharovBlockB =
      g ^ d * digitRev g (d + 2) (zakharovBlockA' g d) +
        digitRev g (d + 2) (zakharovBlockB' g) := by
  rw [digitRev_zakharovBlockA hg d, digitRev_zakharovBlockB, digitRev_zakharovBlockA' hg d,
    digitRev_zakharovBlockB' hg d, zakharovBlockA_def, zakharovBlockA'_def, Nat.mul_sub]
  have hle : g ≤ g ^ (d + 1) := self_le_pow (by omega) (Nat.le_add_left 1 d)
  have hpow : g ^ d * g = g ^ (d + 1) := (pow_succ g d).symm
  have hmul : g ^ (d + 1) ≤ g ^ d * g ^ (d + 1) := by rw [← hpow]; exact Nat.mul_le_mul_left _ hle
  rw [Nat.mul_add, Nat.mul_one, hpow]; omega

/-! ### Block Count `t` and the Matched-Block Statistic `S(p, q)` -/

/-- Number `t = ⌊n / (3 (d + 2))⌋` of candidate aligned `(d + 2)`-digit blocks in length `n`. -/
def zakharovBlockCount (n d : ℕ) : ℕ := n / (3 * (d + 2))

theorem zakharovBlockCount_def (n d : ℕ) : zakharovBlockCount n d = n / (3 * (d + 2)) := by rfl

/-- Subset of block indices `j ∈ [1, zakharovBlockCount n d]` at which `p` carries
`zakharovBlockA g d` and `q` carries `zakharovBlockB` on `[(d + 2) * j, (d + 2) * (j + 1))`. -/
def zakharovMatchedIndices (g n d p q : ℕ) : Finset ℕ :=
  (Icc 1 (zakharovBlockCount n d)).filter fun j ↦
    digitSlice g ((d + 2) * j) (d + 2) p = zakharovBlockA g d ∧
      digitSlice g ((d + 2) * j) (d + 2) q = zakharovBlockB

theorem zakharovMatchedIndices_def (g n d p q : ℕ) :
    zakharovMatchedIndices g n d p q = (Icc 1 (zakharovBlockCount n d)).filter fun j ↦
      digitSlice g ((d + 2) * j) (d + 2) p = zakharovBlockA g d ∧
        digitSlice g ((d + 2) * j) (d + 2) q = zakharovBlockB := by rfl

@[simp, grind =]
theorem mem_zakharovMatchedIndices {g n d p q j : ℕ} :
    j ∈ zakharovMatchedIndices g n d p q ↔ 1 ≤ j ∧ j ≤ zakharovBlockCount n d ∧
      digitSlice g ((d + 2) * j) (d + 2) p = zakharovBlockA g d ∧
      digitSlice g ((d + 2) * j) (d + 2) q = zakharovBlockB := by
  rw [zakharovMatchedIndices_def, mem_filter, mem_Icc, and_assoc]

/-- Number `S(p, q)` of matched `(d + 2)`-digit block indices `1 ≤ j ≤ zakharovBlockCount n d`. -/
def zakharovMatchCount (g n d p q : ℕ) : ℕ := #(zakharovMatchedIndices g n d p q)

theorem zakharovMatchCount_def (g n d p q : ℕ) :
    zakharovMatchCount g n d p q = #(zakharovMatchedIndices g n d p q) := by rfl

/-- Canonical `Nat.ofDigits` sublist characterization of `j ∈ zakharovMatchedIndices g n d p q`
when `p ∈ basePalindromesOfLength g n`, `q ∈ basePalindromesOfLength g (n - d)`, and
`(d + 2) * (j + 1) ≤ n - d`. -/
theorem mem_zakharovMatchedIndices_iff_ofDigits {g n d p q j : ℕ}
    (hp : p ∈ basePalindromesOfLength g n) (hq : q ∈ basePalindromesOfLength g (n - d))
    (hj : (d + 2) * (j + 1) ≤ n - d) :
    j ∈ zakharovMatchedIndices g n d p q ↔ 1 ≤ j ∧ j ≤ zakharovBlockCount n d ∧
      Nat.ofDigits g (((Nat.digits g p).drop ((d + 2) * j)).take (d + 2)) = zakharovBlockA g d ∧
      Nat.ofDigits g (((Nat.digits g q).drop ((d + 2) * j)).take (d + 2)) = zakharovBlockB := by
  have hg : 2 ≤ g := by
    by_contra hlt; exact notMem_empty p (basePalindromesOfLength_of_lt_two (not_le.mp hlt) n ▸ hp)
  have hnd : 1 ≤ n - d := by
    rcases Nat.eq_zero_or_pos (n - d) with h0 | hpos; · exact absurd (h0 ▸ hq) (by simp)
    exact hpos
  have hplen := ((mem_basePalindromesOfLength hg (by omega)).mp hp).1
  have hqlen := ((mem_basePalindromesOfLength hg hnd).mp hq).1
  rw [mem_zakharovMatchedIndices,
    digitSlice_eq_ofDigits_take_drop hg (by rw [hplen]; linarith [Nat.sub_le n d]),
    digitSlice_eq_ofDigits_take_drop hg (by rw [hqlen]; linarith)]

/-- Whenever `3 ≤ zakharovBlockCount n d`, all `zakharovBlockCount n d` candidate blocks lie
strictly inside the lower half of `n - d`: `2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d`. -/
theorem two_mul_zakharovBlockCount_add_one_le_sub {n d : ℕ} (ht : 3 ≤ zakharovBlockCount n d) :
    2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d := by
  rw [zakharovBlockCount_def] at ht ⊢; set t := n / (3 * (d + 2))
  have hn : 3 * (d + 2) * t ≤ n := Nat.mul_div_le n (3 * (d + 2))
  have h3 : 3 * (d + 2) ≤ (d + 2) * t := by rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left _ ht
  have : 3 * (d + 2) * t = 2 * (d + 2) * t + (d + 2) * t := by ring
  have : 2 * (d + 2) * (t + 1) + d = 2 * (d + 2) * t + (3 * d + 4) := by ring
  omega

/-! ### Disproof of Unguarded Proposition 1 and Sharp Repaired Tail Bound -/

/-- At `(g, n, d) = (2, 10, 1)`, every pair `(p, q) ∈ P_{10} × P_9` has `zakharovMatchCount = 0`
because the `j = 1` block `[3, 5]` straddles the binary palindrome reflection midpoint `(4, 5)` of
`p`, forcing `p_4 = p_5` whereas `zakharovBlockA 2 1 = 5` has bits `(1, 0, 1)`. -/
theorem zakharovMatchCount_two_ten_one_eq_zero {p q : ℕ}
    (hp : p ∈ basePalindromesOfLength 2 10) (hq : q ∈ basePalindromesOfLength 2 9) :
    zakharovMatchCount 2 10 1 p q = 0 := by
  rw [zakharovMatchCount_def, Finset.card_eq_zero, eq_empty_iff_forall_notMem]; intro j hj
  have hj1 : j = 1 := by
    have hmem := mem_zakharovMatchedIndices.mp hj; rw [zakharovBlockCount_def] at hmem; omega
  subst hj1
  have hof := (mem_zakharovMatchedIndices_iff_ofDigits (n := 10) (d := 1) hp hq (by decide)).mp hj
  have hplen := ((mem_basePalindromesOfLength (by decide) (by decide)).mp hp).1
  have hp_slice : digitSlice 2 3 3 p = 5 := by
    rw [digitSlice_eq_ofDigits_take_drop (by decide) (by omega), hof.2.2.1, zakharovBlockA_def]; rfl
  obtain ⟨_, _, hsym⟩ := (mem_basePalindromesOfLength_iff_digits_symm (by decide) (by decide)).mp hp
  have hd1 := div_pow_mod_digitSlice (by decide : 0 < 2) 3 3 p 1
  have hd2 := div_pow_mod_digitSlice (by decide : 0 < 2) 3 3 p 2
  rw [hp_slice] at hd1 hd2; have hp4 : p / 2 ^ 4 % 2 = 0 := by simpa using hd1.symm
  have hp5 : p / 2 ^ 5 % 2 = 1 := by simpa using hd2.symm
  have := hsym 4 (by decide); omega

/-- Concrete counterexample refuting the unguarded lower-tail inequality at
`(g, n, d) = (2, 10, 1)`: `2 ≤ g`, `d < n`, and `1 ≤ zakharovBlockCount 10 1` all hold, yet all
`#P_{10} * #P_9 = 256` pairs satisfy `S(p, q) = 0 ≤ t / (2 * g ^ (2 * d + 4))`, strictly exceeding
`exp(-t / (8 * g ^ (2 * d + 4))) * #P_{10} * #P_9`. -/
theorem prop1_unguarded_counterexample :
    2 ≤ (2 : ℕ) ∧ (1 : ℕ) < 10 ∧ 1 ≤ zakharovBlockCount 10 1 ∧
      ¬ ((#((basePalindromesOfLength 2 10 ×ˢ basePalindromesOfLength 2 9).filter fun pq ↦
          (zakharovMatchCount 2 10 1 pq.1 pq.2 : ℝ) ≤
            (zakharovBlockCount 10 1 : ℝ) / (2 * (2 : ℝ) ^ (2 * 1 + 4))) : ℝ) ≤
        Real.exp (-(zakharovBlockCount 10 1 : ℝ) / (8 * (2 : ℝ) ^ (2 * 1 + 4))) *
          (#(basePalindromesOfLength 2 10) : ℝ) * (#(basePalindromesOfLength 2 9) : ℝ)) := by
  refine ⟨le_rfl, by decide, by rw [zakharovBlockCount_def], ?_⟩
  have hfilt : ((basePalindromesOfLength 2 10 ×ˢ basePalindromesOfLength 2 9).filter fun pq ↦
      (zakharovMatchCount 2 10 1 pq.1 pq.2 : ℝ) ≤
        (zakharovBlockCount 10 1 : ℝ) / (2 * (2 : ℝ) ^ (2 * 1 + 4))) =
      basePalindromesOfLength 2 10 ×ˢ basePalindromesOfLength 2 9 :=
    Finset.filter_eq_self.mpr fun pq hpq ↦ by
      obtain ⟨hp, hq⟩ := mem_product.mp hpq
      rw [zakharovMatchCount_two_ten_one_eq_zero hp hq, Nat.cast_zero]; positivity
  rw [hfilt, card_product, Nat.cast_mul]
  have hp_pos : (0 : ℝ) < (#(basePalindromesOfLength 2 10) : ℝ) :=
    Nat.cast_pos.mpr (card_basePalindromesOfLength_pos (by decide) (by decide))
  have hq_pos : (0 : ℝ) < (#(basePalindromesOfLength 2 9) : ℝ) :=
    Nat.cast_pos.mpr (card_basePalindromesOfLength_pos (by decide) (by decide))
  have hexp_lt : Real.exp (-(zakharovBlockCount 10 1 : ℝ) / (8 * (2 : ℝ) ^ (2 * 1 + 4))) < 1 := by
    rw [show zakharovBlockCount 10 1 = 1 by rw [zakharovBlockCount_def], Nat.cast_one,
      Real.exp_lt_one_iff]; norm_num
  intro hle; linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hexp_lt hp_pos) hq_pos]

private def lowerBlockWindowEquiv {H w t : ℕ} (hw : 1 ≤ w) (hsep : w - 1 + w * t ≤ H) :
    Fin t × Fin w ≃ {k : Fin H // w - 1 ≤ k.val ∧ k.val < w - 1 + w * t} where
  toFun ji :=
    let v := w - 1 + (w * ji.1.val + ji.2.val)
    have hv : v < w - 1 + w * t := by
      have hj : w * (ji.1.val + 1) ≤ w * t := Nat.mul_le_mul_left w ji.1.isLt
      have hi := ji.2.isLt; have hmul : w * (ji.1.val + 1) = w * ji.1.val + w := by ring
      omega
    ⟨⟨v, lt_of_lt_of_le hv hsep⟩, ⟨Nat.le_add_right _ _, hv⟩⟩
  invFun k :=
    (⟨(k.1.val - (w - 1)) / w, Nat.div_lt_of_lt_mul (by have := k.2.2; omega)⟩,
     ⟨(k.1.val - (w - 1)) % w, mod_lt _ (by omega)⟩)
  left_inv ji := by
    have hsub : w - 1 + (w * ji.1.val + ji.2.val) - (w - 1) = ji.2.val + ji.1.val * w := by
      rw [Nat.add_sub_cancel_left]; ring
    ext <;> dsimp only <;> rw [hsub]
    · rw [add_mul_div_right _ _ (by omega : 0 < w), div_eq_of_lt ji.2.isLt, zero_add]
    · rw [add_mul_mod_self_right, mod_eq_of_lt ji.2.isLt]
  right_inv k := Subtype.ext <| Fin.ext <| by
    dsimp only; have := Nat.div_add_mod (k.1.val - (w - 1)) w; have := k.2.1; omega

private abbrev lowerBlockPalindromeRest (g m w t : ℕ) : Type :=
  Fin (g - 1) × ({k : Fin ((m - 1) / 2) // ¬ (w - 1 ≤ k.val ∧ k.val < w - 1 + w * t)} → Fin g)

private def lowerBlockPalindromeEquiv {g m w t : ℕ} (hg : 2 ≤ g) (hm : 1 ≤ m) (hw : 1 ≤ w)
    (hsep : 2 * w * (t + 1) ≤ m) :
    {p // p ∈ basePalindromesOfLength g m} ≃
      (Fin t → Fin (g ^ w)) × lowerBlockPalindromeRest g m w t :=
  have hg0 : 0 < g := by omega
  have hH : w - 1 + w * t ≤ (m - 1) / 2 := by
    have : 2 * (w * (t + 1)) ≤ m := by linarith
    have : w * (t + 1) = w + w * t := by ring
    omega
  let eSplit := (Equiv.arrowCongr (Equiv.sumCompl
      (fun k : Fin ((m - 1) / 2) ↦ w - 1 ≤ k.val ∧ k.val < w - 1 + w * t)).symm
    (Equiv.refl (Fin g))).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.arrowCongr (lowerBlockWindowEquiv hw hH).symm (Equiv.refl (Fin g)))
        (Equiv.refl _)))
  let eWord : (Fin w → Fin g) ≃ Fin (g ^ w) :=
    (Equiv.arrowCongr (Equiv.refl _) (finCongr (pow_one g).symm)).trans
      ((radixFieldEquiv hg0 1 w).symm.trans (finCongr (by rw [one_mul])))
  let eBlocks := (Equiv.curry (Fin t) (Fin w) (Fin g)).trans (Equiv.arrowCongr (Equiv.refl _) eWord)
  (basePalindromeHalfWordEquiv hg hm).trans ((Equiv.prodCongr (Equiv.refl _)
    (eSplit.trans (Equiv.prodCongr eBlocks (Equiv.refl _)))).trans
      ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr (Equiv.prodComm _ _)
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))))

private lemma fst_lowerBlockPalindromeEquiv_val {g m w t : ℕ} (hg : 2 ≤ g) (hm : 1 ≤ m)
    (hw : 1 ≤ w) (hsep : 2 * w * (t + 1) ≤ m)
    (p : {p // p ∈ basePalindromesOfLength g m}) (j : Fin t) :
    ((lowerBlockPalindromeEquiv hg hm hw hsep p).1 j).val =
      digitSlice g (w * (j.val + 1)) w p.val := by
  have hg0 : 0 < g := by omega
  have hH : w - 1 + w * t ≤ (m - 1) / 2 := by
    have : 2 * (w * (t + 1)) ≤ m := by linarith
    have : w * (t + 1) = w + w * t := by ring
    omega
  let tup : Fin w → Fin (g ^ 1) := fun r ↦ Fin.cast (pow_one g).symm
    ((basePalindromeHalfWordEquiv hg hm p).2 (lowerBlockWindowEquiv hw hH (j, r)).1)
  change ((radixFieldEquiv hg0 1 w).symm tup).val = _
  have hrhs_lt : digitSlice g (w * (j.val + 1)) w p.val < g ^ (1 * w) := by
    simpa only [one_mul] using digitSlice_lt hg0 (w * (j.val + 1)) w p.val
  suffices hFin : (radixFieldEquiv hg0 1 w).symm tup =
      ⟨digitSlice g (w * (j.val + 1)) w p.val, hrhs_lt⟩ from congrArg Fin.val hFin
  apply (radixFieldEquiv hg0 1 w).injective; ext i
  rw [congrArg (fun f ↦ (f i).val) ((radixFieldEquiv hg0 1 w).apply_symm_apply tup)]
  simp only [val_radixFieldEquiv_apply, radixField_def, one_mul, pow_one,
    div_pow_mod_digitSlice hg0 _ _ _ i.val, ite_eq_left i.isLt, tup, Fin.val_cast,
    snd_basePalindromeHalfWordEquiv_val]
  have hw_val : ((lowerBlockWindowEquiv hw hH (j, i)).1 : Fin ((m - 1) / 2)).val =
      w - 1 + (w * j.val + i.val) := rfl
  rw [hw_val, show w - 1 + (w * j.val + i.val) + 1 = w * (j.val + 1) + i.val by
    have : w * (j.val + 1) = w + w * j.val := by ring
    omega]

private lemma card_filter_hits_le {α : Type*} [Fintype α] [DecidableEq α] (t : ℕ) (target : α) :
    (#(Finset.univ.filter fun z : Fin t → α ↦
        (#(Finset.univ.filter fun j : Fin t ↦ z j = target) : ℝ) ≤
          (t : ℝ) / (2 * (Fintype.card α : ℝ))) : ℝ) ≤
      Real.exp (-(t : ℝ) / (8 * (Fintype.card α : ℝ))) * ((Fintype.card α : ℝ) ^ t) := by
  set M : ℝ := (Fintype.card α : ℝ)
  have hM_ge : 1 ≤ M := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨target⟩)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  set hits : (Fin t → α) → ℕ := fun z ↦ #(Finset.univ.filter fun j : Fin t ↦ z j = target)
  set F := Finset.univ.filter fun z : Fin t → α ↦ (hits z : ℝ) ≤ (t : ℝ) / (2 * M)
  set wt : α → ℝ := fun a ↦ if a = target then (1 / 2 : ℝ) else 1
  have hpow_eq : ∀ z : Fin t → α, (1 / 2 : ℝ) ^ hits z = ∏ j : Fin t, wt (z j) := fun z ↦ by
    rw [show hits z = ∑ j : Fin t, if z j = target then 1 else 0 by simp [hits],
      ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by by_cases h : z j = target <;> simp [wt, h]
  have hsum_wt : ∑ a : α, wt a = M - 1 / 2 := by
    have hpt : ∀ a : α, wt a = 1 + if a = target then (-1 / 2 : ℝ) else 0 := fun a ↦ by
      by_cases h : a = target
      · simp [wt, h]; ring
      · simp [wt, h]
    simp [hpt, Finset.sum_add_distrib, M]; ring
  have hmgf : ∑ z : Fin t → α, (1 / 2 : ℝ) ^ hits z = (M - 1 / 2) ^ t := by
    simp_rw [hpow_eq]; rw [(Fintype.prod_sum fun (_ : Fin t) (a : α) ↦ wt a).symm, hsum_wt,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set μ : ℝ := (t : ℝ) / M
  have hμ_nonneg : 0 ≤ μ := div_nonneg (Nat.cast_nonneg t) hM_pos.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpt_bound : ∀ z ∈ F,
      (1 : ℝ) ≤ Real.exp ((μ / 2) * Real.log 2) * (1 / 2 : ℝ) ^ hits z := fun z hz ↦ by
    have hz_le : (hits z : ℝ) ≤ μ / 2 := by
      simpa only [μ, div_div, mul_comm M 2] using (mem_filter.mp hz).2
    have hexp_le : (2 : ℝ) ^ hits z ≤ Real.exp ((μ / 2) * Real.log 2) := by
      rw [show (2 : ℝ) ^ hits z = Real.exp ((hits z : ℝ) * Real.log 2) by
        rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz_le hlog2_pos.le)
    calc (1 : ℝ) = (2 : ℝ) ^ hits z * (1 / 2 : ℝ) ^ hits z := by rw [← mul_pow]; norm_num
      _ ≤ Real.exp ((μ / 2) * Real.log 2) * (1 / 2 : ℝ) ^ hits z :=
            mul_le_mul_of_nonneg_right hexp_le (by positivity)
  have hF_le : (#F : ℝ) ≤ Real.exp ((μ / 2) * Real.log 2) * (M - 1 / 2) ^ t := by
    calc (#F : ℝ) = ∑ _z ∈ F, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ F, Real.exp ((μ / 2) * Real.log 2) * (1 / 2 : ℝ) ^ hits z :=
            Finset.sum_le_sum hpt_bound
      _ = Real.exp ((μ / 2) * Real.log 2) * ∑ z ∈ F, (1 / 2 : ℝ) ^ hits z :=
            (Finset.mul_sum F _ _).symm
      _ ≤ Real.exp ((μ / 2) * Real.log 2) * ∑ z : Fin t → α, (1 / 2 : ℝ) ^ hits z :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity) (Real.exp_nonneg _)
      _ = Real.exp ((μ / 2) * Real.log 2) * (M - 1 / 2) ^ t := by rw [hmgf]
  have hbase_le : (M - 1 / 2) ^ t ≤ Real.exp (-μ / 2) * M ^ t := by
    have hfac : M - 1 / 2 = (1 - 1 / (2 * M)) * M := by field_simp
    have hnonneg : 0 ≤ 1 - 1 / (2 * M) := by
      have hdiv : (1 : ℝ) / (2 * M) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have h1exp : 1 - 1 / (2 * M) ≤ Real.exp (-(1 / (2 * M))) := by
      linarith [Real.add_one_le_exp (-(1 / (2 * M)))]
    have hpow : (1 - 1 / (2 * M)) ^ t ≤ Real.exp (-μ / 2) := by
      calc (1 - 1 / (2 * M)) ^ t ≤ (Real.exp (-(1 / (2 * M)))) ^ t :=
              pow_le_pow_left₀ hnonneg h1exp t
        _ = Real.exp ((t : ℝ) * (-(1 / (2 * M)))) := (Real.exp_nat_mul _ t).symm
        _ = Real.exp (-μ / 2) := by congr 1; dsimp only [μ]; ring
    rw [hfac, mul_pow]; exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hM_pos.le t)
  have hlog_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  calc (#F : ℝ) ≤ Real.exp ((μ / 2) * Real.log 2) * (Real.exp (-μ / 2) * M ^ t) :=
          hF_le.trans (mul_le_mul_of_nonneg_left hbase_le (Real.exp_nonneg _))
    _ = Real.exp ((μ / 2) * Real.log 2 + -μ / 2) * M ^ t := by rw [← mul_assoc, ← Real.exp_add]
    _ ≤ Real.exp (-(t : ℝ) / (8 * M)) * M ^ t := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg hM_pos.le t)
          have hrw : -μ / 8 = -(t : ℝ) / (8 * M) := by dsimp only [μ]; ring
          nlinarith

private def prodMemEquiv {α β : Type*} (s : Finset α) (t : Finset β) :
    {pq // pq ∈ s ×ˢ t} ≃ {a // a ∈ s} × {b // b ∈ t} where
  toFun pq := (⟨pq.1.1, (mem_product.mp pq.2).1⟩, ⟨pq.1.2, (mem_product.mp pq.2).2⟩)
  invFun pq := ⟨(pq.1.1, pq.2.1), mem_product.mpr ⟨pq.1.2, pq.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def zipArrowProdEquiv {ι α₁ α₂ ρ₁ ρ₂ : Type*} :
    ((ι → α₁) × ρ₁) × ((ι → α₂) × ρ₂) ≃ (ι → α₁ × α₂) × (ρ₁ × ρ₂) where
  toFun x := (fun j ↦ (x.1.1 j, x.2.1 j), (x.1.2, x.2.2))
  invFun y := ((fun j ↦ (y.1 j).1, y.2.1), (fun j ↦ (y.1 j).2, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_filter_eq_mul_of_equiv {β γ ρ : Type*} [Fintype γ] [Fintype ρ]
    (S : Finset β) (P : β → Prop) [DecidablePred P] (Q : γ → Prop) [DecidablePred Q]
    (e : {x // x ∈ S} ≃ γ × ρ) (hPQ : ∀ x : {x // x ∈ S}, P x.1 ↔ Q (e x).1) :
    #(S.filter P) = #(Finset.univ.filter Q) * Fintype.card ρ := by
  let eFilt : {x // x ∈ S.filter P} ≃ {z // z ∈ Finset.univ.filter Q} × ρ :=
    { toFun := fun x ↦
        let hxS := (mem_filter.mp x.2).1
        (⟨(e ⟨x.1, hxS⟩).1, mem_filter.mpr ⟨mem_univ _, (hPQ ⟨x.1, hxS⟩).mp (mem_filter.mp x.2).2⟩⟩,
         (e ⟨x.1, hxS⟩).2)
      invFun := fun zr ↦
        let x := e.symm (zr.1.1, zr.2)
        ⟨x.1, mem_filter.mpr ⟨x.2, (hPQ x).mpr (by
          dsimp only [x]; rw [e.apply_symm_apply]; exact (mem_filter.mp zr.1.2).2)⟩⟩
      left_inv := fun x ↦ Subtype.ext
        (by dsimp only; exact congrArg Subtype.val (e.symm_apply_apply _))
      right_inv := fun zr ↦ Prod.ext (Subtype.ext (by simp [Subtype.coe_eta]))
        (by simp [Subtype.coe_eta]) }
  rw [← Fintype.card_coe, Fintype.card_congr eFilt, Fintype.card_prod, Fintype.card_coe]

/-- Sharp repaired exponential lower-tail bound for `zakharovMatchCount`: whenever `2 ≤ g`,
`d < n`, and the `t = zakharovBlockCount n d` candidate `(d + 2)`-digit blocks lie strictly inside
the lower half of `n - d` (`2 * (d + 2) * (t + 1) ≤ n - d`), the number of pairs
`(p, q) ∈ P_n ×ˢ P_{n - d}` with `S(p, q) ≤ t / (2 * g ^ (2 * d + 4))` is at most
`exp(-t / (8 * g ^ (2 * d + 4))) * #P_n * #P_{n - d}`. -/
theorem card_filter_zakharovMatchCount_le {g n d : ℕ} (hg : 2 ≤ g) (hd : d < n)
    (hsep : 2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d) :
    (#((basePalindromesOfLength g n ×ˢ basePalindromesOfLength g (n - d)).filter fun pq ↦
        (zakharovMatchCount g n d pq.1 pq.2 : ℝ) ≤
          (zakharovBlockCount n d : ℝ) / (2 * (g : ℝ) ^ (2 * d + 4))) : ℝ) ≤
      Real.exp (-(zakharovBlockCount n d : ℝ) / (8 * (g : ℝ) ^ (2 * d + 4))) *
        (#(basePalindromesOfLength g n) : ℝ) * (#(basePalindromesOfLength g (n - d)) : ℝ) := by
  set t := zakharovBlockCount n d; set w := d + 2; have hsep_n : 2 * w * (t + 1) ≤ n := by omega
  let e1 := lowerBlockPalindromeEquiv hg (by omega : 1 ≤ n) (by omega : 1 ≤ w) hsep_n
  let e2 := lowerBlockPalindromeEquiv hg (by omega : 1 ≤ n - d) (by omega : 1 ≤ w) hsep
  set α := Fin (g ^ w) × Fin (g ^ w)
  set Rest := lowerBlockPalindromeRest g n w t × lowerBlockPalindromeRest g (n - d) w t
  let eProd := (prodMemEquiv _ _).trans ((Equiv.prodCongr e1 e2).trans zipArrowProdEquiv)
  let target : α :=
    (⟨zakharovBlockA g d, zakharovBlockA_lt hg d⟩, ⟨zakharovBlockB, zakharovBlockB_lt hg d⟩)
  have hM_card : Fintype.card α = g ^ (2 * d + 4) := by
    simp only [α, Fintype.card_prod, Fintype.card_fin, ← pow_add]; congr 1; dsimp only [w]; omega
  have hmatch : ∀ pq :
      {pq // pq ∈ basePalindromesOfLength g n ×ˢ basePalindromesOfLength g (n - d)},
      zakharovMatchCount g n d pq.1.1 pq.1.2 =
        #(Finset.univ.filter fun j : Fin t ↦ (eProd pq).1 j = target) := fun pq ↦ by
    rw [zakharovMatchCount_def]
    let emb : Fin t ↪ ℕ := ⟨fun j ↦ j.val + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩
    have hmap : (Finset.univ.filter fun j : Fin t ↦ (eProd pq).1 j = target).map emb =
        zakharovMatchedIndices g n d pq.1.1 pq.1.2 := by
      ext k; simp only [mem_map, mem_filter, Finset.mem_univ, true_and, emb,
        mem_zakharovMatchedIndices]; refine ⟨?_, ?_⟩
      · rintro ⟨j, hjEq, rfl⟩
        have hfst : ((e1 ⟨pq.1.1, (mem_product.mp pq.2).1⟩).1 j).val = zakharovBlockA g d :=
          congrArg (fun x : α ↦ x.1.val) hjEq
        have hsnd : ((e2 ⟨pq.1.2, (mem_product.mp pq.2).2⟩).1 j).val = zakharovBlockB :=
          congrArg (fun x : α ↦ x.2.val) hjEq
        rw [fst_lowerBlockPalindromeEquiv_val] at hfst hsnd
        exact ⟨Nat.le_add_left 1 j.val, j.isLt, hfst, hsnd⟩
      · rintro ⟨hk1, hkt, hA, hB⟩
        refine ⟨⟨k - 1, by omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_), show k - 1 + 1 = k by omega⟩
        · change ((e1 ⟨pq.1.1, (mem_product.mp pq.2).1⟩).1 ⟨k - 1, _⟩).val = zakharovBlockA g d
          rwa [fst_lowerBlockPalindromeEquiv_val, show k - 1 + 1 = k by omega]
        · change ((e2 ⟨pq.1.2, (mem_product.mp pq.2).2⟩).1 ⟨k - 1, _⟩).val = zakharovBlockB
          rwa [fst_lowerBlockPalindromeEquiv_val, show k - 1 + 1 = k by omega]
    rw [← hmap, card_map]
  have hcard_tot : #(basePalindromesOfLength g n) * #(basePalindromesOfLength g (n - d)) =
      Fintype.card α ^ t * Fintype.card Rest := by
    have h1 := Fintype.card_congr eProd
    rwa [Fintype.card_coe, card_product, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      at h1
  have hcard_filt := card_filter_eq_mul_of_equiv
    (basePalindromesOfLength g n ×ˢ basePalindromesOfLength g (n - d))
    (fun pq ↦ (zakharovMatchCount g n d pq.1 pq.2 : ℝ) ≤ (t : ℝ) / (2 * (g : ℝ) ^ (2 * d + 4)))
    (fun z : Fin t → α ↦ (#(Finset.univ.filter fun j : Fin t ↦ z j = target) : ℝ) ≤
      (t : ℝ) / (2 * (Fintype.card α : ℝ))) eProd
    fun pq ↦ by simp only [hmatch pq, hM_card, Nat.cast_pow]
  have htail := card_filter_hits_le t target; rw [hM_card, Nat.cast_pow] at htail
  have hmul_tot :
      (#(basePalindromesOfLength g n) : ℝ) * (#(basePalindromesOfLength g (n - d)) : ℝ) =
        ((g : ℝ) ^ (2 * d + 4)) ^ t * (Fintype.card Rest : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, hM_card] using congrArg (Nat.cast (R := ℝ)) hcard_tot
  rw [hcard_filt, Nat.cast_mul, mul_assoc, hmul_tot, ← mul_assoc, hM_card, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg _)

/-- Whenever `zakharovBlockCount n d = 0` or `3 ≤ zakharovBlockCount n d`, the exponential
lower-tail bound for `zakharovMatchCount` holds automatically without an explicit separation
hypothesis. -/
theorem card_filter_zakharovMatchCount_le_of_eq_zero_or_three_le {g n d : ℕ}
    (hg : 2 ≤ g) (hd : d < n) (ht : zakharovBlockCount n d = 0 ∨ 3 ≤ zakharovBlockCount n d) :
    (#((basePalindromesOfLength g n ×ˢ basePalindromesOfLength g (n - d)).filter fun pq ↦
        (zakharovMatchCount g n d pq.1 pq.2 : ℝ) ≤
          (zakharovBlockCount n d : ℝ) / (2 * (g : ℝ) ^ (2 * d + 4))) : ℝ) ≤
      Real.exp (-(zakharovBlockCount n d : ℝ) / (8 * (g : ℝ) ^ (2 * d + 4))) *
        (#(basePalindromesOfLength g n) : ℝ) * (#(basePalindromesOfLength g (n - d)) : ℝ) := by
  rcases ht with h0 | h3
  · simp only [h0, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, one_mul]
    rw [← Nat.cast_mul, ← card_product]; exact_mod_cast Finset.card_filter_le _ _
  · exact card_filter_zakharovMatchCount_le hg hd (two_mul_zakharovBlockCount_add_one_le_sub h3)

/-! ### Subset-Swap Representation Multiplicity and Unconditional Sumset Compression -/

/-- Single-index symmetric swap replacing block `j` (and its mirror) of `pq.1` by
`zakharovBlockA' g d` in length `n` and block `j` (and its mirror) of `pq.2` by
`zakharovBlockB' g` in length `n - d`. -/
def zakharovSwapStep (g n d j : ℕ) (pq : ℕ × ℕ) : ℕ × ℕ :=
  (setSymmetricSlice g n ((d + 2) * j) (d + 2) pq.1 (zakharovBlockA' g d),
   setSymmetricSlice g (n - d) ((d + 2) * j) (d + 2) pq.2 (zakharovBlockB' g))

theorem zakharovSwapStep_def (g n d j : ℕ) (pq : ℕ × ℕ) :
    zakharovSwapStep g n d j pq =
      (setSymmetricSlice g n ((d + 2) * j) (d + 2) pq.1 (zakharovBlockA' g d),
       setSymmetricSlice g (n - d) ((d + 2) * j) (d + 2) pq.2 (zakharovBlockB' g)) := by rfl

/-- Subset-indexed symmetric swap folding `zakharovSwapStep` across the sorted elements of `J`. -/
def zakharovSwapPair (g n d p q : ℕ) (J : Finset ℕ) : ℕ × ℕ :=
  (J.sort (· ≤ ·)).foldl (fun pq j ↦ zakharovSwapStep g n d j pq) (p, q)

theorem zakharovSwapPair_def (g n d p q : ℕ) (J : Finset ℕ) :
    zakharovSwapPair g n d p q J =
      (J.sort (· ≤ ·)).foldl (fun pq j ↦ zakharovSwapStep g n d j pq) (p, q) := by rfl

@[simp, grind =]
theorem zakharovSwapPair_empty (g n d p q : ℕ) : zakharovSwapPair g n d p q ∅ = (p, q) := by
  simp [zakharovSwapPair_def]

private lemma zakharovSwapStep_spec {g n d j : ℕ} {pq : ℕ × ℕ} (hg : 2 ≤ g) (hd : d < n)
    (hsep : 2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d) (hj1 : 1 ≤ j)
    (hjt : j ≤ zakharovBlockCount n d) (hp : pq.1 ∈ basePalindromesOfLength g n)
    (hq : pq.2 ∈ basePalindromesOfLength g (n - d))
    (hA : digitSlice g ((d + 2) * j) (d + 2) pq.1 = zakharovBlockA g d)
    (hB : digitSlice g ((d + 2) * j) (d + 2) pq.2 = zakharovBlockB) :
    (zakharovSwapStep g n d j pq).1 ∈ basePalindromesOfLength g n ∧
      (zakharovSwapStep g n d j pq).2 ∈ basePalindromesOfLength g (n - d) ∧
      (zakharovSwapStep g n d j pq).1 + (zakharovSwapStep g n d j pq).2 = pq.1 + pq.2 ∧
      digitSlice g ((d + 2) * j) (d + 2) (zakharovSwapStep g n d j pq).1 = zakharovBlockA' g d ∧
      ∀ k, 1 ≤ k → k ≤ zakharovBlockCount n d → k ≠ j →
        digitSlice g ((d + 2) * k) (d + 2) (zakharovSwapStep g n d j pq).1 =
          digitSlice g ((d + 2) * k) (d + 2) pq.1 ∧
        digitSlice g ((d + 2) * k) (d + 2) (zakharovSwapStep g n d j pq).2 =
          digitSlice g ((d + 2) * k) (d + 2) pq.2 := by
  set w := d + 2; set s := w * j; have hg0 : 0 < g := by omega
  have hsep_assoc : 2 * (w * (zakharovBlockCount n d + 1)) ≤ n - d := by linarith
  have hs1 : 1 ≤ s := by have := Nat.mul_le_mul (by omega : 2 ≤ w) hj1; omega
  have hsw_nd : 2 * (s + w) ≤ n - d := by
    have := Nat.mul_le_mul_left w (Nat.add_le_add_right hjt 1)
    have : s + w = w * (j + 1) := by dsimp only [s]; ring
    omega
  have hsw_n : 2 * (s + w) ≤ n := by omega
  have hA'_lt := zakharovBlockA'_lt hg d; have hB'_lt := zakharovBlockB'_lt hg d
  have hp' : (zakharovSwapStep g n d j pq).1 ∈ basePalindromesOfLength g n :=
    setSymmetricSlice_mem_basePalindromesOfLength hg (by omega) hp hs1 hsw_n hA'_lt
  have hq' : (zakharovSwapStep g n d j pq).2 ∈ basePalindromesOfLength g (n - d) :=
    setSymmetricSlice_mem_basePalindromesOfLength hg (by omega) hq hs1 hsw_nd hB'_lt
  have hsum : (zakharovSwapStep g n d j pq).1 + (zakharovSwapStep g n d j pq).2 = pq.1 + pq.2 := by
    suffices hZ : (((zakharovSwapStep g n d j pq).1 + (zakharovSwapStep g n d j pq).2 : ℕ) : ℤ) =
        ((pq.1 + pq.2 : ℕ) : ℤ) from Nat.cast_injective hZ
    rw [Nat.cast_add, Nat.cast_add, zakharovSwapStep_def]; dsimp only
    rw [natCast_setSymmetricSlice hg (by omega) hp hsw_n hA'_lt,
      natCast_setSymmetricSlice hg (by omega) hq hsw_nd hB'_lt, hA, hB]
    have hlow : (zakharovBlockA' g d : ℤ) + (zakharovBlockB' g : ℤ) =
        (zakharovBlockA g d : ℤ) + (zakharovBlockB : ℤ) := by
      exact_mod_cast (zakharovBlock_add_eq (by omega) d).symm
    have hhigh : (g : ℤ) ^ d * (digitRev g w (zakharovBlockA' g d) : ℤ) +
        (digitRev g w (zakharovBlockB' g) : ℤ) = (g : ℤ) ^ d *
        (digitRev g w (zakharovBlockA g d) : ℤ) + (digitRev g w zakharovBlockB : ℤ) := by
      exact_mod_cast (zakharovBlock_digitRev_add_eq hg d).symm
    rw [show n - s - w = (n - d - s - w) + d by omega, pow_add]
    linear_combination (g : ℤ) ^ s * hlow + (g : ℤ) ^ (n - d - s - w) * hhigh
  refine ⟨hp', hq', hsum, digitSlice_setSymmetricSlice_self hg0 hsw_n hA'_lt, fun k _ hkt hkj ↦ ?_⟩
  have hdisj_low : s + w ≤ w * k ∨ w * k + w ≤ s := by
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · exact Or.inr (by rw [show w * k + w = w * (k + 1) by ring]; exact Nat.mul_le_mul_left w hlt)
    · exact Or.inl (by calc s + w = w * (j + 1) := by dsimp only [s]; ring
        _ ≤ w * k := Nat.mul_le_mul_left w hgt)
  have hkw_nd : w * k + w ≤ n - d - s - w := by
    have := Nat.mul_le_mul_left w hkt; have := Nat.mul_le_mul_left w hjt
    have : w * (zakharovBlockCount n d + 1) = w * zakharovBlockCount n d + w := by ring
    dsimp only [s] at *; omega
  exact ⟨digitSlice_setSymmetricSlice_of_disjoint hg0 hdisj_low
      (Or.inr (hkw_nd.trans (by omega : n - d - s - w ≤ n - s - w))),
    digitSlice_setSymmetricSlice_of_disjoint hg0 hdisj_low (Or.inr hkw_nd)⟩

private lemma foldl_zakharovSwapStep_spec {g n d : ℕ} (hg : 2 ≤ g) (hd : d < n)
    (hsep : 2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d)
    {M : Finset ℕ} (hM : ∀ k ∈ M, 1 ≤ k ∧ k ≤ zakharovBlockCount n d) :
    ∀ (L : List ℕ) (pq : ℕ × ℕ), L.Nodup → (∀ j ∈ L, j ∈ M) →
      pq.1 ∈ basePalindromesOfLength g n → pq.2 ∈ basePalindromesOfLength g (n - d) →
      (∀ j ∈ L, digitSlice g ((d + 2) * j) (d + 2) pq.1 = zakharovBlockA g d) →
      (∀ j ∈ L, digitSlice g ((d + 2) * j) (d + 2) pq.2 = zakharovBlockB) →
      let res := L.foldl (fun acc j ↦ zakharovSwapStep g n d j acc) pq
      res.1 ∈ basePalindromesOfLength g n ∧ res.2 ∈ basePalindromesOfLength g (n - d) ∧
        res.1 + res.2 = pq.1 + pq.2 ∧ ∀ k ∈ M, digitSlice g ((d + 2) * k) (d + 2) res.1 =
          if k ∈ L then zakharovBlockA' g d else digitSlice g ((d + 2) * k) (d + 2) pq.1 := by
  intro L; induction L with
  | nil => intro pq _ _ hp hq _ _; simp [hp, hq]
  | cons j tl ih =>
    intro pq hnd hsub hp hq hA hB
    obtain ⟨hj_not_tl, htl_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hj1, hjt⟩ := hM j (hsub j List.mem_cons_self)
    obtain ⟨hp1, hq1, hsum1, hself1, hother1⟩ := zakharovSwapStep_spec hg hd hsep hj1 hjt hp hq
      (hA j List.mem_cons_self) (hB j List.mem_cons_self)
    have hA_tl : ∀ j' ∈ tl, digitSlice g ((d + 2) * j') (d + 2)
        (zakharovSwapStep g n d j pq).1 = zakharovBlockA g d := fun j' hj' ↦ by
      obtain ⟨hk1, hkt⟩ := hM j' (hsub j' (List.mem_cons_of_mem j hj'))
      rw [(hother1 j' hk1 hkt fun hEq ↦ hj_not_tl (hEq ▸ hj')).1,
        hA j' (List.mem_cons_of_mem j hj')]
    have hB_tl : ∀ j' ∈ tl, digitSlice g ((d + 2) * j') (d + 2)
        (zakharovSwapStep g n d j pq).2 = zakharovBlockB := fun j' hj' ↦ by
      obtain ⟨hk1, hkt⟩ := hM j' (hsub j' (List.mem_cons_of_mem j hj'))
      rw [(hother1 j' hk1 hkt fun hEq ↦ hj_not_tl (hEq ▸ hj')).2,
        hB j' (List.mem_cons_of_mem j hj')]
    obtain ⟨hpres, hqres, hsum_tl, hslice_tl⟩ := ih (zakharovSwapStep g n d j pq) htl_nd
      (fun j' hj' ↦ hsub j' (List.mem_cons_of_mem j hj')) hp1 hq1 hA_tl hB_tl
    refine ⟨hpres, hqres, hsum_tl.trans hsum1, fun k hkM ↦ ?_⟩
    change digitSlice g ((d + 2) * k) (d + 2)
        (tl.foldl (fun acc i ↦ zakharovSwapStep g n d i acc) (zakharovSwapStep g n d j pq)).1 =
      if k ∈ j :: tl then zakharovBlockA' g d else digitSlice g ((d + 2) * k) (d + 2) pq.1
    rw [hslice_tl k hkM]
    by_cases hkj : k = j
    · subst hkj; simp [hj_not_tl, hself1]
    · obtain ⟨hk1, hkt⟩ := hM k hkM; simp [List.mem_cons, hkj, (hother1 k hk1 hkt hkj).1]

private lemma zakharovSwapPair_spec {g n d p q : ℕ} {J : Finset ℕ} (hg : 2 ≤ g) (hd : d < n)
    (hsep : 2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d)
    (hp : p ∈ basePalindromesOfLength g n) (hq : q ∈ basePalindromesOfLength g (n - d))
    (hJ : J ⊆ zakharovMatchedIndices g n d p q) :
    (zakharovSwapPair g n d p q J).1 ∈ basePalindromesOfLength g n ∧
      (zakharovSwapPair g n d p q J).2 ∈ basePalindromesOfLength g (n - d) ∧
      (zakharovSwapPair g n d p q J).1 + (zakharovSwapPair g n d p q J).2 = p + q ∧
      ∀ k ∈ zakharovMatchedIndices g n d p q,
        digitSlice g ((d + 2) * k) (d + 2) (zakharovSwapPair g n d p q J).1 =
          if k ∈ J then zakharovBlockA' g d else zakharovBlockA g d := by
  rw [zakharovSwapPair_def]
  obtain ⟨hp', hq', hsum, hslice⟩ := foldl_zakharovSwapStep_spec hg hd hsep
    (M := zakharovMatchedIndices g n d p q)
    (fun k hk ↦ ⟨(mem_zakharovMatchedIndices.mp hk).1, (mem_zakharovMatchedIndices.mp hk).2.1⟩)
    (J.sort (· ≤ ·)) (p, q) (J.sort_nodup (· ≤ ·))
    (fun j hj ↦ hJ ((Finset.mem_sort (· ≤ ·)).mp hj)) hp hq
    (fun j hj ↦ (mem_zakharovMatchedIndices.mp (hJ ((Finset.mem_sort (· ≤ ·)).mp hj))).2.2.1)
    (fun j hj ↦ (mem_zakharovMatchedIndices.mp (hJ ((Finset.mem_sort (· ≤ ·)).mp hj))).2.2.2)
  refine ⟨hp', hq', hsum, fun k hk ↦ ?_⟩
  have hk_slice := hslice k hk
  simp only [Finset.mem_sort (· ≤ ·), (mem_zakharovMatchedIndices.mp hk).2.2.1] at hk_slice
  exact hk_slice

/-- For every subset `J ⊆ zakharovMatchedIndices g n d p q`, `zakharovSwapPair g n d p q J` belongs
to `P_n × P_{n - d}` under `2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d`. -/
theorem zakharovSwapPair_mem {g n d p q : ℕ} {J : Finset ℕ} (hg : 2 ≤ g) (hd : d < n)
    (hsep : 2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d)
    (hp : p ∈ basePalindromesOfLength g n) (hq : q ∈ basePalindromesOfLength g (n - d))
    (hJ : J ⊆ zakharovMatchedIndices g n d p q) :
    (zakharovSwapPair g n d p q J).1 ∈ basePalindromesOfLength g n ∧
      (zakharovSwapPair g n d p q J).2 ∈ basePalindromesOfLength g (n - d) :=
  let h := zakharovSwapPair_spec hg hd hsep hp hq hJ; ⟨h.1, h.2.1⟩

/-- For every subset `J ⊆ zakharovMatchedIndices g n d p q`, `zakharovSwapPair g n d p q J`
preserves `p + q` under `2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d`. -/
theorem zakharovSwapPair_add_eq {g n d p q : ℕ} {J : Finset ℕ} (hg : 2 ≤ g) (hd : d < n)
    (hsep : 2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d)
    (hp : p ∈ basePalindromesOfLength g n) (hq : q ∈ basePalindromesOfLength g (n - d))
    (hJ : J ⊆ zakharovMatchedIndices g n d p q) :
    (zakharovSwapPair g n d p q J).1 + (zakharovSwapPair g n d p q J).2 = p + q :=
  (zakharovSwapPair_spec hg hd hsep hp hq hJ).2.2.1

/-- Reading block `k ∈ zakharovMatchedIndices g n d p q` of `(zakharovSwapPair g n d p q J).1`
recovers `zakharovBlockA' g d` if `k ∈ J` and `zakharovBlockA g d` if `k ∉ J`. -/
theorem digitSlice_zakharovSwapPair_fst {g n d p q k : ℕ} {J : Finset ℕ}
    (hg : 2 ≤ g) (hd : d < n) (hsep : 2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d)
    (hp : p ∈ basePalindromesOfLength g n) (hq : q ∈ basePalindromesOfLength g (n - d))
    (hJ : J ⊆ zakharovMatchedIndices g n d p q) (hk : k ∈ zakharovMatchedIndices g n d p q) :
    digitSlice g ((d + 2) * k) (d + 2) (zakharovSwapPair g n d p q J).1 =
      if k ∈ J then zakharovBlockA' g d else zakharovBlockA g d :=
  (zakharovSwapPair_spec hg hd hsep hp hq hJ).2.2.2 k hk

/-- Distinct subsets `J ⊆ zakharovMatchedIndices g n d p q` produce distinct swapped palindrome
pairs `zakharovSwapPair g n d p q J`. -/
theorem injOn_zakharovSwapPair {g n d p q : ℕ} (hg : 2 ≤ g) (hd : d < n)
    (hsep : 2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d)
    (hp : p ∈ basePalindromesOfLength g n) (hq : q ∈ basePalindromesOfLength g (n - d)) :
    Set.InjOn (zakharovSwapPair g n d p q)
      ((zakharovMatchedIndices g n d p q).powerset : Set (Finset ℕ)) := by
  intro J₁ hJ₁ J₂ hJ₂ hEq
  have hsub₁ := Finset.mem_powerset.mp (Finset.mem_coe.mp hJ₁)
  have hsub₂ := Finset.mem_powerset.mp (Finset.mem_coe.mp hJ₂)
  ext k; by_cases hk : k ∈ zakharovMatchedIndices g n d p q
  · have hd₁ := digitSlice_zakharovSwapPair_fst hg hd hsep hp hq hsub₁ hk
    have hd₂ := digitSlice_zakharovSwapPair_fst hg hd hsep hp hq hsub₂ hk
    rw [hEq] at hd₁; have := hd₁.symm.trans hd₂; have := zakharovBlockA'_ne_zakharovBlockA hg d
    by_cases hm₁ : k ∈ J₁ <;> by_cases hm₂ : k ∈ J₂ <;> simp_all
  · exact ⟨fun h₁ ↦ absurd (hsub₁ h₁) hk, fun h₂ ↦ absurd (hsub₂ h₂) hk⟩

/-- Every `(p, q) ∈ P_n ×ˢ P_{n - d}` generates at least `2 ^ S(p, q)` representations `p' + q' =
p + q` in `P_n ×ˢ P_{n - d}` under `2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d`. -/
theorem two_pow_zakharovMatchCount_le_card_representations {g n d p q : ℕ}
    (hg : 2 ≤ g) (hd : d < n) (hsep : 2 * (d + 2) * (zakharovBlockCount n d + 1) ≤ n - d)
    (hp : p ∈ basePalindromesOfLength g n) (hq : q ∈ basePalindromesOfLength g (n - d)) :
    2 ^ zakharovMatchCount g n d p q ≤
      #((basePalindromesOfLength g n ×ˢ basePalindromesOfLength g (n - d)).filter
        fun pq' ↦ pq'.1 + pq'.2 = p + q) := by
  set PSet := (zakharovMatchedIndices g n d p q).powerset
  have hcard : #(PSet.image (zakharovSwapPair g n d p q)) = 2 ^ zakharovMatchCount g n d p q := by
    rw [Finset.card_image_of_injOn (injOn_zakharovSwapPair hg hd hsep hp hq),
      Finset.card_powerset, zakharovMatchCount_def]
  rw [← hcard]; refine Finset.card_le_card fun pq' hpq' ↦ ?_
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hpq'; have hsub := Finset.mem_powerset.mp hJ
  obtain ⟨hp1, hq2⟩ := zakharovSwapPair_mem hg hd hsep hp hq hsub
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hp1, hq2⟩,
    zakharovSwapPair_add_eq hg hd hsep hp hq hsub⟩

/-- Whenever `zakharovBlockCount n d = 0` or `3 ≤ zakharovBlockCount n d`, every pair
`(p, q) ∈ P_n ×ˢ P_{n - d}` generates at least `2 ^ S(p, q)` representations `p' + q' = p + q` in
`P_n ×ˢ P_{n - d}` without an explicit separation hypothesis. -/
theorem two_pow_zakharovMatchCount_le_card_representations_of_eq_zero_or_three_le
    {g n d p q : ℕ} (hg : 2 ≤ g) (hd : d < n)
    (ht : zakharovBlockCount n d = 0 ∨ 3 ≤ zakharovBlockCount n d)
    (hp : p ∈ basePalindromesOfLength g n) (hq : q ∈ basePalindromesOfLength g (n - d)) :
    2 ^ zakharovMatchCount g n d p q ≤
      #((basePalindromesOfLength g n ×ˢ basePalindromesOfLength g (n - d)).filter
        fun pq' ↦ pq'.1 + pq'.2 = p + q) := by
  rcases ht with h0 | h3
  · simp only [zakharovMatchCount_def, zakharovMatchedIndices_def, h0,
      Icc_eq_empty_of_lt zero_lt_one, filter_empty, card_empty, pow_zero]
    exact Finset.one_le_card.mpr ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, rfl⟩⟩
  · exact two_pow_zakharovMatchCount_le_card_representations hg hd
      (two_mul_zakharovBlockCount_add_one_le_sub h3) hp hq

/-- Concrete counterexample refuting the unguarded `2 ^ S(p, q)` representation-multiplicity bound
at `(g, n, d, p, q) = (2, 11, 1, 1193, 513)`: `2 ≤ g`, `d < n`, `1193 ∈ P_{11}`, `513 ∈ P_{10}`,
and `zakharovMatchCount 2 11 1 1193 513 = 1` hold because block `[3, 5]` is `(1, 0, 1)` in `1193`
and `(0, 0, 0)` across `(4, 5)` in `513`, yet `(1193, 513)` is the unique pair in `P_{11} ×ˢ P_{10}`
summing to `1706` (`1 < 2 ^ 1`). -/
theorem two_pow_zakharovMatchCount_unguarded_counterexample :
    2 ≤ (2 : ℕ) ∧ (1 : ℕ) < 11 ∧
      1193 ∈ basePalindromesOfLength 2 11 ∧
      513 ∈ basePalindromesOfLength 2 10 ∧
      zakharovMatchCount 2 11 1 1193 513 = 1 ∧
      ¬ (2 ^ zakharovMatchCount 2 11 1 1193 513 ≤
        #((basePalindromesOfLength 2 11 ×ˢ basePalindromesOfLength 2 10).filter
          fun pq' ↦ pq'.1 + pq'.2 = 1193 + 513)) := by
  have hp : 1193 ∈ basePalindromesOfLength 2 11 := by
    rw [mem_basePalindromesOfLength_iff_digits_symm (by decide) (by decide)]; decide
  have hq : 513 ∈ basePalindromesOfLength 2 10 := by
    rw [mem_basePalindromesOfLength_iff_digits_symm (by decide) (by decide)]; decide
  have hS : zakharovMatchCount 2 11 1 1193 513 = 1 := by
    have hIcc : Icc 1 (zakharovBlockCount 11 1) = {1} := by rw [zakharovBlockCount_def]; decide
    rw [zakharovMatchCount_def, zakharovMatchedIndices_def, hIcc]
    simp only [digitSlice_def, zakharovBlockA_def, zakharovBlockB_def]; decide
  refine ⟨le_rfl, by decide, hp, hq, hS, ?_⟩
  have hF : ((basePalindromesOfLength 2 11 ×ˢ basePalindromesOfLength 2 10).filter
      fun pq' ↦ pq'.1 + pq'.2 = 1193 + 513) = {(1193, 513)} := by
    ext ⟨p', q'⟩; simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨⟨hp', hq'⟩, hsum⟩ ↦ ?_, fun ⟨hp', hq'⟩ ↦ ⟨⟨hp' ▸ hp, hq' ▸ hq⟩, by omega⟩⟩
    have expd {m x : ℕ} (hm : 1 ≤ m) (hx : x ∈ basePalindromesOfLength 2 m) :
        ∃ cf : Fin (2 - 1) × (Fin ((m - 1) / 2) → Fin 2),
          x = ∑ i ∈ range m, halfWordDigit cf.1 cf.2 i * 2 ^ i :=
      let e := basePalindromeHalfWordEquiv (by decide) hm
      ⟨e ⟨x, hx⟩, (congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩).symm).trans
        (val_basePalindromeHalfWordEquiv_symm (by decide) hm _)⟩
    obtain ⟨cf₁, hp'_eq⟩ := expd (by decide) hp'; obtain ⟨cf₂, hq'_eq⟩ := expd (by decide) hq'
    have sym {n : ℕ} (c : Fin (2 - 1)) (f : Fin ((n - 1) / 2) → Fin 2) (i j : ℕ)
        (hij : j = n - 1 - i) (hi : i < n) : halfWordDigit c f j = halfWordDigit c f i :=
      hij ▸ halfWordDigit_symm c f hi
    simp only [sum_range_succ, range_zero, sum_empty] at hp'_eq hq'_eq
    rw [sym cf₁.1 cf₁.2 0 10 rfl (by decide), sym cf₁.1 cf₁.2 1 9 rfl (by decide),
      sym cf₁.1 cf₁.2 2 8 rfl (by decide), sym cf₁.1 cf₁.2 3 7 rfl (by decide),
      sym cf₁.1 cf₁.2 4 6 rfl (by decide), halfWordDigit_zero,
      Nat.lt_one_iff.mp cf₁.1.isLt] at hp'_eq
    rw [sym cf₂.1 cf₂.2 0 9 rfl (by decide), sym cf₂.1 cf₂.2 1 8 rfl (by decide),
      sym cf₂.1 cf₂.2 2 7 rfl (by decide), sym cf₂.1 cf₂.2 3 6 rfl (by decide),
      sym cf₂.1 cf₂.2 4 5 rfl (by decide), halfWordDigit_zero,
      Nat.lt_one_iff.mp cf₂.1.isLt] at hq'_eq
    have hhi : halfWordDigit cf₁.1 cf₁.2 1 = 0 ∧ halfWordDigit cf₁.1 cf₁.2 2 = 0 ∧
        halfWordDigit cf₂.1 cf₂.2 1 = 0 := by omega
    rw [hhi.1, hhi.2.1] at hp'_eq; rw [hhi.2.2] at hq'_eq
    have hlt₁ := halfWordDigit_lt (by decide) cf₁.1 cf₁.2
    have hlt₂ := halfWordDigit_lt (by decide) cf₂.1 cf₂.2
    have ha₃ := hlt₁ 3; have ha₄ := hlt₁ 4; have ha₅ := hlt₁ 5
    have hb₂ := hlt₂ 2; have hb₃ := hlt₂ 3; have hb₄ := hlt₂ 4
    rcases (by omega : halfWordDigit cf₁.1 cf₁.2 3 = 0 ∨ halfWordDigit cf₁.1 cf₁.2 3 = 1) with
      h3 | h3 <;> rw [h3] at hp'_eq <;> omega
  rw [hS, hF, card_singleton]; decide

private lemma eight_mul_le_thirty_mul_zakharovBlockCount {n d : ℕ}
    (ht : 5 ≤ zakharovBlockCount n d) :
    8 * n ≤ 30 * (d + 2) * zakharovBlockCount n d := by
  rw [zakharovBlockCount_def] at ht ⊢
  have hmod := Nat.div_add_mod n (3 * (d + 2)); have hlt := mod_lt n (by omega : 0 < 3 * (d + 2))
  set t := n / (3 * (d + 2))
  have hn_lt : n < 3 * (d + 2) * (t + 1) := by
    have : 3 * (d + 2) * (t + 1) = 3 * (d + 2) * t + 3 * (d + 2) := by ring
    omega
  calc 8 * n ≤ 8 * (3 * (d + 2) * (t + 1)) := Nat.mul_le_mul_left 8 hn_lt.le
    _ = 6 * (d + 2) * (4 * (t + 1)) := by ring
    _ ≤ 6 * (d + 2) * (5 * t) := Nat.mul_le_mul_left _ (by omega)
    _ = 30 * (d + 2) * t := by ring

/-- Unconditional exponential sumset compression for fixed-length base-`g` palindromes: for every
radix `2 ≤ g` and all digit lengths `d < n`,
`#(P_n + P_{n - d}) ≤ 2 * exp(-n / (30 * (d + 2) * g ^ (2 * d + 4))) * #P_n * #P_{n - d}`. -/
theorem card_add_basePalindromesOfLength_le {g n d : ℕ} (hg : 2 ≤ g) (hd : d < n) :
    (#(basePalindromesOfLength g n + basePalindromesOfLength g (n - d)) : ℝ) ≤
      2 * Real.exp (-(n : ℝ) / (30 * ((d : ℝ) + 2) * (g : ℝ) ^ (2 * d + 4))) *
        (#(basePalindromesOfLength g n) : ℝ) * (#(basePalindromesOfLength g (n - d)) : ℝ) := by
  classical
  set P₁ := basePalindromesOfLength g n; set P₂ := basePalindromesOfLength g (n - d)
  set G : ℝ := (g : ℝ) ^ (2 * d + 4); set α : ℝ := (n : ℝ) / (30 * ((d : ℝ) + 2) * G); rw [neg_div]
  have hG_ge16 : 16 ≤ G := by
    have hnat : 16 ≤ g ^ (2 * d + 4) := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 4 ≤ 2 * d + 4)).trans (Nat.pow_le_pow_left hg _)
    simpa only [G, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hG_pos : 0 < G := by linarith
  have hden_pos : 0 < 30 * ((d : ℝ) + 2) * G := by positivity
  by_cases hα : α ≤ Real.log 2
  · have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-α) := by
      have hexp := Real.exp_le_exp.mpr (neg_le_neg hα)
      rwa [Real.exp_neg, Real.exp_log zero_lt_two, inv_eq_one_div] at hexp
    calc (#(P₁ + P₂) : ℝ) ≤ 1 * ((#P₁ : ℝ) * (#P₂ : ℝ)) := by
            rw [one_mul]; exact_mod_cast (Finset.card_add_le (s := P₁) (t := P₂))
      _ ≤ (2 * Real.exp (-α)) * ((#P₁ : ℝ) * (#P₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * Real.exp (-α) * (#P₁ : ℝ) * (#P₂ : ℝ) := by ring
  · have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn_real : 240 * ((d : ℝ) + 2) < (n : ℝ) := by
      have := (lt_div_iff₀ hden_pos).mp (hlog2_gt_half.trans (not_le.mp hα))
      nlinarith [show (0 : ℝ) < (d : ℝ) + 2 by positivity]
    set t := zakharovBlockCount n d; have hn_nat : 240 * (d + 2) < n := by exact_mod_cast hn_real
    have ht80 : 80 ≤ t := by
      dsimp only [t]; rw [zakharovBlockCount_def]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hsep := two_mul_zakharovBlockCount_add_one_le_sub (n := n) (d := d) (by omega)
    have hα_le : α ≤ (t : ℝ) / (8 * G) := by
      have : 8 * (n : ℝ) ≤ 30 * ((d : ℝ) + 2) * (t : ℝ) := by
        exact_mod_cast eight_mul_le_thirty_mul_zakharovBlockCount (n := n) (d := d) (by omega)
      rw [div_le_div_iff₀ hden_pos (by positivity)]; nlinarith
    have hexp_mono : Real.exp (-(t : ℝ) / (8 * G)) ≤ Real.exp (-α) := by
      rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg hα_le)
    set Rich := (P₁ ×ˢ P₂).filter fun pq ↦
      (t : ℝ) / (2 * G) < (zakharovMatchCount g n d pq.1 pq.2 : ℝ)
    set Poor := (P₁ ×ˢ P₂).filter fun pq ↦
      (zakharovMatchCount g n d pq.1 pq.2 : ℝ) ≤ (t : ℝ) / (2 * G)
    set S_hi := Rich.image fun pq ↦ pq.1 + pq.2; set S_lo := (P₁ + P₂) \ S_hi
    have hS_hi_sub : S_hi ⊆ P₁ + P₂ := fun s hs ↦ by
      obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hs
      obtain ⟨hp, hq⟩ := mem_product.mp (mem_filter.mp hpq).1; exact Finset.add_mem_add hp hq
    have hpart : #(P₁ + P₂) = #S_hi + #S_lo := by
      rw [Nat.add_comm #S_hi #S_lo, Finset.card_sdiff_add_card_eq_card hS_hi_sub]
    have hlo_sub : S_lo ⊆ Poor.image fun pq ↦ pq.1 + pq.2 := fun s hs ↦ by
      obtain ⟨hs_sum, hs_not_hi⟩ := mem_sdiff.mp hs
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hs_sum
      refine mem_image.mpr ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, ?_⟩, rfl⟩
      exact not_lt.mp fun hgt ↦ hs_not_hi (mem_image.mpr
        ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, hgt⟩, rfl⟩)
    have hlo_bound : (#S_lo : ℝ) ≤ Real.exp (-α) * (#P₁ : ℝ) * (#P₂ : ℝ) :=
      (Nat.cast_le.mpr ((Finset.card_le_card hlo_sub).trans Finset.card_image_le)).trans
        ((card_filter_zakharovMatchCount_le hg hd hsep).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_mono (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)))
    set Fiber : ℕ → Finset (ℕ × ℕ) := fun s ↦ (P₁ ×ˢ P₂).filter fun pq ↦ pq.1 + pq.2 = s
    have hfiber_ge : ∀ s ∈ S_hi, Real.exp ((t : ℝ) / (8 * G)) ≤ (#(Fiber s) : ℝ) := fun s hs ↦ by
      obtain ⟨pq, hpq, rfl⟩ := mem_image.mp hs; obtain ⟨hpq_prod, hgt⟩ := mem_filter.mp hpq
      obtain ⟨hp, hq⟩ := mem_product.mp hpq_prod
      have hmult_real :
          ((2 : ℝ) ^ zakharovMatchCount g n d pq.1 pq.2) ≤ (#(Fiber (pq.1 + pq.2)) : ℝ) := by
        exact_mod_cast two_pow_zakharovMatchCount_le_card_representations hg hd hsep hp hq
      have h2pow : (2 : ℝ) ^ zakharovMatchCount g n d pq.1 pq.2 =
          Real.exp ((zakharovMatchCount g n d pq.1 pq.2 : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
      have hexp_in : (t : ℝ) / (8 * G) ≤ (zakharovMatchCount g n d pq.1 pq.2 : ℝ) * Real.log 2 := by
        rw [show (t : ℝ) / (8 * G) = ((t : ℝ) / (2 * G)) * (1 / 4) by ring]
        exact mul_le_mul hgt.le (by linarith [Real.log_two_gt_d9]) (by norm_num)
          (le_trans (by positivity) hgt.le)
      exact (Real.exp_le_exp.mpr hexp_in).trans (h2pow.symm ▸ hmult_real)
    have hdisj : (S_hi : Set ℕ).PairwiseDisjoint Fiber := fun _ _ _ _ hne ↦
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    have hsum_fibers_nat : ∑ s ∈ S_hi, #(Fiber s) ≤ #P₁ * #P₂ := by
      rw [← Finset.card_biUnion hdisj, ← card_product]
      exact Finset.card_le_card fun _ h ↦ (mem_filter.mp (mem_biUnion.mp h).choose_spec.2).1
    have hhi_mul : (#S_hi : ℝ) * Real.exp ((t : ℝ) / (8 * G)) ≤ (#P₁ : ℝ) * (#P₂ : ℝ) := by
      calc (#S_hi : ℝ) * Real.exp ((t : ℝ) / (8 * G))
            = ∑ _s ∈ S_hi, Real.exp ((t : ℝ) / (8 * G)) := by simp
        _ ≤ ∑ s ∈ S_hi, (#(Fiber s) : ℝ) := Finset.sum_le_sum hfiber_ge
        _ = ((∑ s ∈ S_hi, #(Fiber s) : ℕ) : ℝ) := (Nat.cast_sum S_hi _).symm
        _ ≤ (#P₁ : ℝ) * (#P₂ : ℝ) := by exact_mod_cast hsum_fibers_nat
    have hhi_bound : (#S_hi : ℝ) ≤ Real.exp (-α) * (#P₁ : ℝ) * (#P₂ : ℝ) := by
      have h1 : (#S_hi : ℝ) =
          ((#S_hi : ℝ) * Real.exp ((t : ℝ) / (8 * G))) * Real.exp (-(t : ℝ) / (8 * G)) := by
        rw [mul_assoc, ← Real.exp_add, show (t : ℝ) / (8 * G) + -(t : ℝ) / (8 * G) = 0 by ring,
          Real.exp_zero, mul_one]
      calc (#S_hi : ℝ) ≤ ((#P₁ : ℝ) * (#P₂ : ℝ)) * Real.exp (-(t : ℝ) / (8 * G)) := by
            rw [h1]; exact mul_le_mul_of_nonneg_right hhi_mul (Real.exp_nonneg _)
        _ = Real.exp (-(t : ℝ) / (8 * G)) * (#P₁ : ℝ) * (#P₂ : ℝ) := by ring
        _ ≤ Real.exp (-α) * (#P₁ : ℝ) * (#P₂ : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hexp_mono (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    rw [hpart, Nat.cast_add]; linarith

end Papers.arxiv_2402_10808
end
