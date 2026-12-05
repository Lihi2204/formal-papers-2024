/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqi Hu, Changyu Ren, Ziyi Wang,
   "Newton-Maclaurin type inequalities for linear combinations of elementary symmetric
   functions", arXiv:2410.13913, https://arxiv.org/abs/2410.13913, DOI:
   https://doi.org/10.1017/prm.2025.26. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13913.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Combination Symmetric Mean Operators

This module defines the three-term symmetric mean operator $S_k(x)$, the general quadratic
linear-combination operator $S_k'(x)$, and the $(s + 1)$-term binomial symmetric mean operator
$S_{k; s}(x)$ from Shuqi Hu, Changyu Ren, and Ziyi Wang, *Newton-Maclaurin type inequalities for
linear combinations of elementary symmetric functions* (`arXiv:2410.13913`), together with their
Pascal recurrences, constant-shift representations, and collapsed root evaluations.

## Main declarations

* **Three-term symmetric mean $S_k(x)$**:
  `Papers.arxiv_2410_13913.threeTermMean`, `Papers.arxiv_2410_13913.threeTermMean_def`,
  `Papers.arxiv_2410_13913.threeTermMean_zero`, `Papers.arxiv_2410_13913.threeTermMean_one`,
  `Papers.arxiv_2410_13913.threeTermMean_of_two_le`,
  `Papers.arxiv_2410_13913.threeTermMean_symm`, `Papers.arxiv_2410_13913.threeTermMean_const`,
  `Papers.arxiv_2410_13913.threeTermMean_one_const`,
  `Papers.arxiv_2410_13913.threeTermMean_comp_equiv`,
  `Papers.arxiv_2410_13913.threeTermMean_zero_zero`.
* **General quadratic combination $S_k'(x)$**:
  `Papers.arxiv_2410_13913.quadSymmMean`, `Papers.arxiv_2410_13913.quadSymmMean_def`,
  `Papers.arxiv_2410_13913.quadSymmMean_zero`, `Papers.arxiv_2410_13913.quadSymmMean_one`,
  `Papers.arxiv_2410_13913.quadSymmMean_of_two_le`,
  `Papers.arxiv_2410_13913.quadSymmMean_eq_threeTermMean`,
  `Papers.arxiv_2410_13913.quadSymmMean_comp_equiv`.
* **Binomial $(s + 1)$-term symmetric mean $S_{k; s}(x)$**:
  `Papers.arxiv_2410_13913.binomSymmMean`, `Papers.arxiv_2410_13913.binomSymmMean_def`,
  `Papers.arxiv_2410_13913.binomSymmMean_eq_sum_range_min`,
  `Papers.arxiv_2410_13913.binomSymmMean_of_lt`, `Papers.arxiv_2410_13913.binomSymmMean_of_le`,
  `Papers.arxiv_2410_13913.binomSymmMean_zero_right`,
  `Papers.arxiv_2410_13913.binomSymmMean_zero_left`,
  `Papers.arxiv_2410_13913.binomSymmMean_zero_param`,
  `Papers.arxiv_2410_13913.binomSymmMean_one_left`,
  `Papers.arxiv_2410_13913.binomSymmMean_two_eq_threeTermMean`,
  `Papers.arxiv_2410_13913.binomSymmMean_succ_left`,
  `Papers.arxiv_2410_13913.threeTermMean_eq_binomSymmMean_one`,
  `Papers.arxiv_2410_13913.binomSymmMean_eq_sum_add_const`,
  `Papers.arxiv_2410_13913.binomSymmMean_self_eq_add_const`,
  `Papers.arxiv_2410_13913.binomSymmMean_const`,
  `Papers.arxiv_2410_13913.binomSymmMean_comp_equiv`,
  `Papers.arxiv_2410_13913.binomSymmMean_eq_of_compl_eq_neg`,
  `Papers.arxiv_2410_13913.threeTermMean_eq_of_single_not_neg_left`,
  `Papers.arxiv_2410_13913.threeTermMean_eq_of_single_not_neg_right`.

## Source correspondence

Read against `main.tex` (`arXiv:2410.13913`):

* Section 1 (`lines 219–223, 565–572`): three-term symmetric mean $S_k(x)$
  (`Papers.arxiv_2410_13913.threeTermMean`) and Remark 2 (`\label{r2}`, `lines 252–256`,
  `Papers.arxiv_2410_13913.binomSymmMean_two_eq_threeTermMean`,
  `Papers.arxiv_2410_13913.binomSymmMean_eq_of_compl_eq_neg`).
* Section 1 (`\label{e1.7}`, `lines 298–304, 330–334, 970–975`): $(s + 1)$-term binomial
  symmetric mean $S_{k; s}(x)$ (`Papers.arxiv_2410_13913.binomSymmMean`) and its collapsed
  $-\alpha$-root evaluation (`Papers.arxiv_2410_13913.binomSymmMean_eq_of_compl_eq_neg`,
  `lines 911–949`).
* Section 2 (`lines 603–610`): general quadratic combination $S_k'(x)$
  (`Papers.arxiv_2410_13913.quadSymmMean`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_13913

/-! ### 1. Three-term and general quadratic symmetric mean operators -/

/-- The three-term symmetric mean operator
$S_k(x) = E_k(x) + (\alpha + \beta) E_{k-1}(x) + \alpha\beta E_{k-2}(x)$, with boundary
conventions $E_0(x) = 1$ and $E_m(x) = 0$ for $m < 0$. -/
noncomputable def threeTermMean (α β : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if k = 0 then 1
  else if k = 1 then elemSymmMean 1 x + (α + β)
  else elemSymmMean k x + (α + β) * elemSymmMean (k - 1) x + α * β * elemSymmMean (k - 2) x

theorem threeTermMean_def (α β : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    threeTermMean α β k x =
      if k = 0 then 1
      else if k = 1 then elemSymmMean 1 x + (α + β)
      else elemSymmMean k x + (α + β) * elemSymmMean (k - 1) x +
        α * β * elemSymmMean (k - 2) x := by
  unfold threeTermMean; rfl

@[simp]
theorem threeTermMean_zero (α β : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    threeTermMean α β 0 x = 1 := by
  simp [threeTermMean_def]

@[simp]
theorem threeTermMean_one (α β : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    threeTermMean α β 1 x = elemSymmMean 1 x + (α + β) := by
  simp [threeTermMean_def]

/-- Expansion of `threeTermMean α β k x` for `2 ≤ k`. -/
theorem threeTermMean_of_two_le (α β : ℝ) {k n : ℕ} (hk : 2 ≤ k) (x : Fin n → ℝ) :
    threeTermMean α β k x =
      elemSymmMean k x + (α + β) * elemSymmMean (k - 1) x +
        α * β * elemSymmMean (k - 2) x := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [threeTermMean_def, hk0, hk1]

/-- Symmetry of `threeTermMean α β k x` in the parameters `α` and `β`. -/
theorem threeTermMean_symm (α β : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    threeTermMean α β k x = threeTermMean β α k x := by
  rw [threeTermMean_def, threeTermMean_def]
  split_ifs <;> ring

/-- Evaluation of `threeTermMean α β k` on a constant tuple `fun _ ↦ c` for `2 ≤ k ≤ n`. -/
theorem threeTermMean_const (α β : ℝ) {k n : ℕ} (hk₁ : 2 ≤ k) (hk₂ : k ≤ n) (c : ℝ) :
    threeTermMean α β k (fun _ : Fin n ↦ c) = (c + α) * (c + β) * c ^ (k - 2) := by
  rw [threeTermMean_of_two_le α β hk₁, elemSymmMean_const hk₂ c,
    elemSymmMean_const (by omega : k - 1 ≤ n) c, elemSymmMean_const (by omega : k - 2 ≤ n) c]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  ring

/-- Evaluation of `threeTermMean α β 1` on a constant tuple `fun _ ↦ c` for `1 ≤ n`. -/
theorem threeTermMean_one_const (α β : ℝ) {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    threeTermMean α β 1 (fun _ : Fin n ↦ c) = c + α + β := by
  rw [threeTermMean_one, elemSymmMean_const hn c, pow_one, add_assoc]

/-- Permutation invariance of `threeTermMean` under `e : Fin n ≃ Fin n`. -/
theorem threeTermMean_comp_equiv (α β : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ℝ)
    (e : Fin n ≃ Fin n) :
    threeTermMean α β k (x ∘ e) = threeTermMean α β k x := by
  simp [threeTermMean_def, elemSymmMean_comp_equiv]

@[simp]
theorem threeTermMean_zero_zero (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    threeTermMean 0 0 k x = elemSymmMean k x := by
  rw [threeTermMean_def]
  split_ifs with hk0 hk1
  · subst hk0; simp
  · subst hk1; simp
  · ring

/-- The general quadratic linear-combination symmetric mean operator
$S_k'(x) = E_k(x) + p E_{k-1}(x) + q E_{k-2}(x)$, with boundary conventions $E_0(x) = 1$ and
$E_m(x) = 0$ for $m < 0$. -/
noncomputable def quadSymmMean (p q : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if k = 0 then 1
  else if k = 1 then elemSymmMean 1 x + p
  else elemSymmMean k x + p * elemSymmMean (k - 1) x + q * elemSymmMean (k - 2) x

theorem quadSymmMean_def (p q : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    quadSymmMean p q k x =
      if k = 0 then 1
      else if k = 1 then elemSymmMean 1 x + p
      else elemSymmMean k x + p * elemSymmMean (k - 1) x + q * elemSymmMean (k - 2) x := by
  unfold quadSymmMean; rfl

@[simp]
theorem quadSymmMean_zero (p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    quadSymmMean p q 0 x = 1 := by
  simp [quadSymmMean_def]

@[simp]
theorem quadSymmMean_one (p q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    quadSymmMean p q 1 x = elemSymmMean 1 x + p := by
  simp [quadSymmMean_def]

/-- Expansion of `quadSymmMean p q k x` for `2 ≤ k`. -/
theorem quadSymmMean_of_two_le (p q : ℝ) {k n : ℕ} (hk : 2 ≤ k) (x : Fin n → ℝ) :
    quadSymmMean p q k x =
      elemSymmMean k x + p * elemSymmMean (k - 1) x + q * elemSymmMean (k - 2) x := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [quadSymmMean_def, hk0, hk1]

/-- Identification of `quadSymmMean (α + β) (α * β)` with `threeTermMean α β` when $t^2 + p t + q$
splits over `ℝ` with roots `-α` and `-β`. -/
theorem quadSymmMean_eq_threeTermMean (α β : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    quadSymmMean (α + β) (α * β) k x = threeTermMean α β k x := by
  rw [quadSymmMean_def, threeTermMean_def]

/-- Permutation invariance of `quadSymmMean` under `e : Fin n ≃ Fin n`. -/
theorem quadSymmMean_comp_equiv (p q : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ℝ)
    (e : Fin n ≃ Fin n) :
    quadSymmMean p q k (x ∘ e) = quadSymmMean p q k x := by
  simp [quadSymmMean_def, elemSymmMean_comp_equiv]

/-! ### 2. Binomial `(s + 1)`-term symmetric mean operator -/

/-- The `(s + 1)`-term binomial symmetric mean operator
$S_{k; s}(x) = \sum_{i = 0}^k \binom{s}{i} \alpha^i E_{k - i}(x)$ (where $\binom{s}{i} = 0$ for
$i > s$, matching the convention $E_m(x) = 0$ for $m < 0$). -/
noncomputable def binomSymmMean (α : ℝ) (s k : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (Nat.choose s i : ℝ) * α ^ i * elemSymmMean (k - i) x

theorem binomSymmMean_def (α : ℝ) (s k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    binomSymmMean α s k x =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose s i : ℝ) * α ^ i * elemSymmMean (k - i) x := by
  unfold binomSymmMean; rfl

/-- Summation of `binomSymmMean α s k x` truncated to `Finset.range (min s k + 1)`. -/
theorem binomSymmMean_eq_sum_range_min (α : ℝ) (s k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    binomSymmMean α s k x =
      ∑ i ∈ Finset.range (min s k + 1),
        (Nat.choose s i : ℝ) * α ^ i * elemSymmMean (k - i) x := by
  rw [binomSymmMean_def]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot ↦ ?_
  have hsi : s < i := by
    simp only [Finset.mem_range, not_lt] at hi hnot
    omega
  simp [Nat.choose_eq_zero_of_lt hsi]

/-- Evaluation of `binomSymmMean α s k x` as a `(k + 1)`-term sum when `k < s`. -/
theorem binomSymmMean_of_lt (α : ℝ) {s k n : ℕ} (hks : k < s) (x : Fin n → ℝ) :
    binomSymmMean α s k x =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose s i : ℝ) * α ^ i * elemSymmMean (k - i) x := by
  rw [binomSymmMean_eq_sum_range_min, min_eq_right hks.le]

/-- Evaluation of `binomSymmMean α s k x` as an `(s + 1)`-term sum when `s ≤ k`. -/
theorem binomSymmMean_of_le (α : ℝ) {s k n : ℕ} (hsk : s ≤ k) (x : Fin n → ℝ) :
    binomSymmMean α s k x =
      ∑ i ∈ Finset.range (s + 1), (Nat.choose s i : ℝ) * α ^ i * elemSymmMean (k - i) x := by
  rw [binomSymmMean_eq_sum_range_min, min_eq_left hsk]

@[simp]
theorem binomSymmMean_zero_right (α : ℝ) (s : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    binomSymmMean α s 0 x = 1 := by
  simp [binomSymmMean_def]

@[simp]
theorem binomSymmMean_zero_left (α : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    binomSymmMean α 0 k x = elemSymmMean k x := by
  rw [binomSymmMean_of_le α (Nat.zero_le k) x]
  simp

/-- At parameter `α = 0`, `binomSymmMean 0 s k x` reduces to `elemSymmMean k x`. -/
theorem binomSymmMean_zero_param (s k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    binomSymmMean 0 s k x = elemSymmMean k x := by
  rw [binomSymmMean_def, Finset.sum_range_succ']
  simp

/-- Two-term specialization `binomSymmMean α 1 k x = E_k(x) + α E_{k - 1}(x)` for `1 ≤ k`. -/
theorem binomSymmMean_one_left (α : ℝ) {k n : ℕ} (hk : 1 ≤ k) (x : Fin n → ℝ) :
    binomSymmMean α 1 k x = elemSymmMean k x + α * elemSymmMean (k - 1) x := by
  rw [binomSymmMean_of_le α hk x, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
    Nat.choose_self, pow_one]

/-- Coincidence of `binomSymmMean α 2 k x` with `threeTermMean α α k x` at equal parameters. -/
theorem binomSymmMean_two_eq_threeTermMean (α : ℝ) (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    binomSymmMean α 2 k x = threeTermMean α α k x := by
  rcases k with _ | _ | m
  · simp
  · rw [binomSymmMean_def, Finset.sum_range_succ, Finset.sum_range_one, threeTermMean_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
      Nat.choose_one_right, Nat.cast_ofNat, pow_one, Nat.sub_self, elemSymmMean_zero]
    ring
  · rw [binomSymmMean_of_le α (by omega : 2 ≤ m + 2) x,
      threeTermMean_of_two_le α α (by omega : 2 ≤ m + 2) x,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
      Nat.choose_one_right, Nat.cast_ofNat, pow_one, Nat.choose_self]
    ring

/-- Pascal recurrence for `binomSymmMean` in the binomial order `s` and degree `k`. -/
theorem binomSymmMean_succ_left (α : ℝ) (s k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    binomSymmMean α (s + 1) (k + 1) x =
      binomSymmMean α s (k + 1) x + α * binomSymmMean α s k x := by
  rw [binomSymmMean_def, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub]
  have hsplit :
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (s + 1) (j + 1) : ℝ) * α ^ (j + 1) * elemSymmMean (k - j) x =
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose s (j + 1) : ℝ) * α ^ (j + 1) * elemSymmMean (k - j) x) +
      α * binomSymmMean α s k x := by
    rw [binomSymmMean_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  rw [hsplit]
  have hfirst :
      binomSymmMean α s (k + 1) x =
        (∑ j ∈ Finset.range (k + 1),
          (Nat.choose s (j + 1) : ℝ) * α ^ (j + 1) * elemSymmMean (k - j) x) +
          elemSymmMean (k + 1) x := by
    rw [binomSymmMean_def, Finset.sum_range_succ']
    simp
  linarith

/-- Decomposition of `threeTermMean α β k x` in terms of `binomSymmMean α 1` for `2 ≤ k`. -/
theorem threeTermMean_eq_binomSymmMean_one (α β : ℝ) {k n : ℕ} (hk : 2 ≤ k) (x : Fin n → ℝ) :
    threeTermMean α β k x = binomSymmMean α 1 k x + β * binomSymmMean α 1 (k - 1) x := by
  rw [threeTermMean_of_two_le α β hk, binomSymmMean_one_left α (by omega : 1 ≤ k) x,
    binomSymmMean_one_left α (by omega : 1 ≤ k - 1) x, show k - 1 - 1 = k - 2 by omega]
  ring

/-- Shifted-mean representation of `binomSymmMean α s k x` for `s ≤ k ≤ n` in terms of
`elemSymmMean (s + m) (fun i ↦ x i + α)`. -/
theorem binomSymmMean_eq_sum_add_const (α : ℝ) {s k n : ℕ} (hsk : s ≤ k) (hkn : k ≤ n)
    (x : Fin n → ℝ) :
    binomSymmMean α s k x =
      ∑ m ∈ Finset.range (k - s + 1),
        (Nat.choose (k - s) m : ℝ) * (-α) ^ (k - s - m) *
          elemSymmMean (s + m) (fun i ↦ x i + α) := by
  induction s generalizing k with
  | zero =>
    simp only [binomSymmMean_zero_left, Nat.sub_zero, zero_add]
    have h := elemSymmMean_add_const hkn (fun i ↦ x i + α) (-α)
    have hx : (fun i ↦ x i + α + -α) = x := by
      ext i
      ring
    rw [hx] at h
    exact h
  | succ s ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hsk' : s ≤ k := by omega
    have hkn' : k ≤ n := by omega
    rw [binomSymmMean_succ_left, ih (by omega : s ≤ k + 1) hkn, ih hsk' hkn']
    set d : ℕ := k - s
    have hd1 : k + 1 - s = d + 1 := by omega
    have hd2 : k + 1 - (s + 1) = d := by omega
    rw [hd1, hd2]
    have hmul :
        α * ∑ m ∈ Finset.range (d + 1),
          (Nat.choose d m : ℝ) * (-α) ^ (d - m) * elemSymmMean (s + m) (fun i ↦ x i + α) =
        ∑ m ∈ Finset.range (d + 2),
          -((Nat.choose d m : ℝ) * (-α) ^ (d + 1 - m) *
            elemSymmMean (s + m) (fun i ↦ x i + α)) := by
      have hext :
          ∑ m ∈ Finset.range (d + 2),
            -((Nat.choose d m : ℝ) * (-α) ^ (d + 1 - m) *
              elemSymmMean (s + m) (fun i ↦ x i + α)) =
          ∑ m ∈ Finset.range (d + 1),
            -((Nat.choose d m : ℝ) * (-α) ^ (d + 1 - m) *
              elemSymmMean (s + m) (fun i ↦ x i + α)) := by
        rw [Finset.sum_range_succ]
        simp
      rw [hext, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hexp : d + 1 - m = d - m + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hmul, ← Finset.sum_add_distrib, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_zero,
      add_neg_cancel, Nat.succ_sub_succ_eq_sub]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hidx : s + (l + 1) = s + 1 + l := by omega
    rw [hidx, Nat.choose_succ_succ, Nat.cast_add]
    ring

/-- At `s = k` (`k ≤ n`), `binomSymmMean α k k x` coincides with the shifted mean
`elemSymmMean k (fun i ↦ x i + α)`. -/
theorem binomSymmMean_self_eq_add_const (α : ℝ) {k n : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    binomSymmMean α k k x = elemSymmMean k (fun i ↦ x i + α) := by
  rw [binomSymmMean_eq_sum_add_const α le_rfl hk x]
  simp

/-- Evaluation of `binomSymmMean α s k` on the constant tuple `fun _ ↦ c` for `s ≤ k ≤ n`. -/
theorem binomSymmMean_const (α : ℝ) {s k n : ℕ} (hsk : s ≤ k) (hkn : k ≤ n) (c : ℝ) :
    binomSymmMean α s k (fun _ : Fin n ↦ c) = (c + α) ^ s * c ^ (k - s) := by
  rw [binomSymmMean_of_le α hsk]
  have hcongr :
      ∑ i ∈ Finset.range (s + 1),
        (Nat.choose s i : ℝ) * α ^ i * elemSymmMean (k - i) (fun _ : Fin n ↦ c) =
      (∑ i ∈ Finset.range (s + 1), α ^ i * c ^ (s - i) * (Nat.choose s i : ℝ)) * c ^ (k - s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [elemSymmMean_const (by omega : k - i ≤ n) c]
    have hexp : k - i = s - i + (k - s) := by omega
    rw [hexp, pow_add]
    ring
  rw [hcongr, ← add_pow, add_comm α c]

/-- Permutation invariance of `binomSymmMean` under `e : Fin n ≃ Fin n`. -/
theorem binomSymmMean_comp_equiv (α : ℝ) (s k : ℕ) {n : ℕ} (x : Fin n → ℝ)
    (e : Fin n ≃ Fin n) :
    binomSymmMean α s k (x ∘ e) = binomSymmMean α s k x := by
  simp [binomSymmMean_def, elemSymmMean_comp_equiv]

/-- Collapsed evaluation of `binomSymmMean α s k x` (`s ≤ k ≤ n`) when `n - s` coordinates outside
a subset `T` of cardinality `s` equal `-α`. -/
theorem binomSymmMean_eq_of_compl_eq_neg (α : ℝ) {s k n : ℕ} (hsk : s ≤ k) (hkn : k ≤ n)
    {T : Finset (Fin n)} (hT : T.card = s) {x : Fin n → ℝ} (hx : ∀ i ∉ T, x i = -α) :
    binomSymmMean α s k x =
      (-α) ^ (k - s) * (∏ i ∈ T, (x i + α)) / (Nat.choose n s : ℝ) := by
  let y : Fin n → ℝ := fun i ↦ x i + α
  have hy : ∀ i ∉ T, y i = 0 := fun i hi ↦ by
    dsimp only [y]
    rw [hx i hi]
    ring
  rw [binomSymmMean_eq_sum_add_const α hsk hkn x, Finset.sum_range_succ']
  have hzero :
      ∑ l ∈ Finset.range (k - s),
        (Nat.choose (k - s) (l + 1) : ℝ) * (-α) ^ (k - s - (l + 1)) *
          elemSymmMean (s + (l + 1)) y = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hgt : T.card < s + (l + 1) := by omega
    rw [elemSymmMean_def, elemSymm_eq_esymmSum_of_compl_eq_zero _ T hy,
      Finset.esymmSum_of_gt T hgt, zero_div, mul_zero]
  change (∑ l ∈ Finset.range (k - s),
      (Nat.choose (k - s) (l + 1) : ℝ) * (-α) ^ (k - s - (l + 1)) *
        elemSymmMean (s + (l + 1)) y) +
    (Nat.choose (k - s) 0 : ℝ) * (-α) ^ (k - s - 0) * elemSymmMean (s + 0) y = _
  rw [hzero, zero_add]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_zero]
  rw [elemSymmMean_def, elemSymm_eq_esymmSum_of_compl_eq_zero s T hy, ← hT,
    Finset.esymmSum_card, mul_div_assoc]

/-- Evaluation of `threeTermMean α β k x` (`2 ≤ k ≤ n`) when all coordinates except `i₀` equal
`-α`. -/
theorem threeTermMean_eq_of_single_not_neg_left (α β : ℝ) {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (i₀ : Fin n) {x : Fin n → ℝ} (hx : ∀ i ≠ i₀, x i = -α) :
    threeTermMean α β k x = (-α) ^ (k - 2) * (β - α) * (x i₀ + α) / (n : ℝ) := by
  have hcard : ({i₀} : Finset (Fin n)).card = 1 := Finset.card_singleton i₀
  have hx' : ∀ i ∉ ({i₀} : Finset (Fin n)), x i = -α := fun i hi ↦
    hx i (Finset.notMem_singleton.mp hi)
  have h1 := binomSymmMean_eq_of_compl_eq_neg α (by omega : 1 ≤ k) hkn hcard hx'
  have h2 := binomSymmMean_eq_of_compl_eq_neg α (by omega : 1 ≤ k - 1) (by omega) hcard hx'
  rw [threeTermMean_eq_binomSymmMean_one α β hk x, h1, h2, Finset.prod_singleton,
    Nat.choose_one_right, show k - 1 = (k - 2) + 1 by omega, show k - 2 + 1 - 1 = k - 2 by omega,
    pow_succ]
  ring

/-- Evaluation of `threeTermMean α β k x` (`2 ≤ k ≤ n`) when all coordinates except `i₀` equal
`-β`. -/
theorem threeTermMean_eq_of_single_not_neg_right (α β : ℝ) {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (i₀ : Fin n) {x : Fin n → ℝ} (hx : ∀ i ≠ i₀, x i = -β) :
    threeTermMean α β k x = (-β) ^ (k - 2) * (α - β) * (x i₀ + β) / (n : ℝ) := by
  rw [threeTermMean_symm, threeTermMean_eq_of_single_not_neg_left β α hk hkn i₀ hx]

end Papers.arxiv_2410_13913

end
