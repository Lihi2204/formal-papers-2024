module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "$M$-ary partition
   polynomials", arXiv:2403.07477, https://arxiv.org/abs/2403.07477. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2403_07477.Basic

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Near-Diagonal Coefficients of $M$-ary Partition Polynomials

This module formalizes the near-diagonal generating power series and coefficient stabilization
theorem from Section 6 of Błażej Żmija, "$M$-ary partition polynomials" (`arXiv:2403.07477`):
for a fixed integer $k \in \mathbb{N}$, the generating series
$G_k(x) = \sum_{n=k}^{\infty} a_M(n - k, n) x^n$ satisfies an exact polynomial identity upon
multiplication by $1 - x$, from which the eventual constancy and explicit $M'$-ary sum formula for
$a_M(n - k, n)$ ($n \ge \frac{k m_1}{m_1 - 1}$) follow directly.

## Main declarations

- `Papers.«arxiv-2403.07477».maryNearDiagSeries`: the formal power series
  $G_k(x) = \sum_{n=0}^{\infty} a_M(n - k, n) x^n \in \mathbb{Z}\llbracket x \rrbracket$
  (with $0$ coefficient for $n < k$).
- `Papers.«arxiv-2403.07477».one_sub_X_mul_maryNearDiagSeries`: exact finite-polynomial identity
  $(1 - x) G_k(x) = \sum_{k \le n \le k m_1 / (m_1 - 1)} a_{M'}(n - k, n / m_1) x^n$.
- `Papers.«arxiv-2403.07477».maryNearDiagSeries_eq_mk_one_mul`: closed form
  $G_k(x) = (1 - x)^{-1} \sum_{k \le n \le k m_1 / (m_1 - 1)} a_{M'}(n - k, n / m_1) x^n$.
- `Papers.«arxiv-2403.07477».maryPartCount_sub_eq_sum`,
  `Papers.«arxiv-2403.07477».maryPartCount_sub_eq_sum_of_rat_le`,
  `Papers.«arxiv-2403.07477».maryPartCount_sub_eq_zero_of_lt`: explicit sum formula and vanishing
  threshold for near-diagonal coefficients $a_M(n - k, n)$.

## Source correspondence

Source file: `M-ary_partition_polynomials_arxiv.tex`
(`arXiv:2403.07477`, Section 6, lines 1181–1217):

- Definition of $G_k(x)$ and identity $(1 - x) G_k(x) = \cdots$: `maryNearDiagSeries`,
  `one_sub_X_mul_maryNearDiagSeries`, `maryNearDiagSeries_eq_mk_one_mul`.
- `\label{Thma(n-k,n)}`: `maryPartCount_sub_eq_sum`, `maryPartCount_sub_eq_sum_of_rat_le`,
  `maryPartCount_sub_eq_zero_of_lt`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_07477

/-! ### Near-Diagonal Generating Series $G_k(x)$ -/

/-- The near-diagonal generating power series
$G_k(x) = \sum_{n=0}^{\infty} a_M(n - k, n) x^n \in \mathbb{Z}\llbracket x \rrbracket$, with
coefficient $0$ for $n < k$ (matching the paper's convention $a_M(i, n) = 0$ for $i < 0$). -/
noncomputable def maryNearDiagSeries (M : MarySeq) (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if k ≤ n then (maryPartCount M (n - k) n : ℤ) else 0

/-- Definitional unfolding of `maryNearDiagSeries`. -/
theorem maryNearDiagSeries_def (M : MarySeq) (k : ℕ) :
    maryNearDiagSeries M k =
      PowerSeries.mk fun n ↦ if k ≤ n then (maryPartCount M (n - k) n : ℤ) else 0 :=
  (rfl)

/-- For every $n \in \mathbb{N}$, the $n$-th coefficient of `maryNearDiagSeries M k` is
$a_M(n - k, n)$ if $k \le n$ and $0$ otherwise. -/
@[simp, grind =]
theorem coeff_maryNearDiagSeries (M : MarySeq) (k n : ℕ) :
    (maryNearDiagSeries M k).coeff n =
      if k ≤ n then (maryPartCount M (n - k) n : ℤ) else 0 :=
  PowerSeries.coeff_mk n _

private theorem mk_one_mul_one_sub_X :
    (PowerSeries.mk 1 : PowerSeries ℤ) * (1 - PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
    simp

private theorem maryPartCount_tail_eq_zero_of_gt (M : MarySeq) (k : ℕ) {m : ℕ}
    (hm : k * M.seq 1 / (M.seq 1 - 1) < m) (hdvd : M.seq 1 ∣ m) :
    maryPartCount M.tail (m - k) (m / M.seq 1) = 0 := by
  have hm1 : 2 ≤ M.seq 1 := M.two_le_seq_one
  have hm_not : ¬ m ≤ k * M.seq 1 / (M.seq 1 - 1) := by omega
  rw [Nat.le_div_iff_mul_le (by omega : 0 < M.seq 1 - 1), not_le] at hm_not
  obtain ⟨q, rfl⟩ := hdvd
  have hq_mul : k * M.seq 1 < M.seq 1 * (q * (M.seq 1 - 1)) := by
    calc k * M.seq 1 < (M.seq 1 * q) * (M.seq 1 - 1) := hm_not
      _ = M.seq 1 * (q * (M.seq 1 - 1)) := by ring
  have hq_sub : k < q * (M.seq 1 - 1) := by nlinarith
  have hlt : M.seq 1 * q / M.seq 1 < M.seq 1 * q - k := by
    rw [Nat.mul_div_cancel_left q (M.seq_pos 1)]
    have hq_eq : q * (M.seq 1 - 1) = M.seq 1 * q - q := by
      rw [Nat.mul_sub_left_distrib, mul_one, mul_comm q (M.seq 1)]
    omega
  exact maryPartCount_eq_zero_of_lt hlt

private theorem coeff_maryNearDiagPoly (M : MarySeq) (k m : ℕ) :
    (∑ n ∈ Finset.range (k * M.seq 1 / (M.seq 1 - 1) + 1),
        if k ≤ n ∧ M.seq 1 ∣ n then
          (maryPartCount M.tail (n - k) (n / M.seq 1) : ℤ) • PowerSeries.X ^ n
        else 0).coeff m =
      if k ≤ m ∧ M.seq 1 ∣ m then
        (maryPartCount M.tail (m - k) (m / M.seq 1) : ℤ)
      else 0 := by
  rw [map_sum]
  have hterm :
      ∀ n ∈ Finset.range (k * M.seq 1 / (M.seq 1 - 1) + 1),
        (if k ≤ n ∧ M.seq 1 ∣ n then
            (maryPartCount M.tail (n - k) (n / M.seq 1) : ℤ) •
              (PowerSeries.X ^ n : PowerSeries ℤ)
          else 0).coeff m =
          if n = m then
            if k ≤ n ∧ M.seq 1 ∣ n then
              (maryPartCount M.tail (n - k) (n / M.seq 1) : ℤ)
            else 0
          else 0 := by
    intro n _
    split_ifs with hk hnm
    · subst hnm
      rw [map_zsmul, PowerSeries.coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        smul_eq_mul, mul_one]
    · rw [map_zsmul, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hnm), smul_eq_mul, mul_zero]
    · simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : m ∈ Finset.range (k * M.seq 1 / (M.seq 1 - 1) + 1)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
    rw [Finset.mem_range, not_lt] at hmem
    symm
    split_ifs with hcond
    · rw [maryPartCount_tail_eq_zero_of_gt M k hmem hcond.2, Nat.cast_zero]
    · rfl

/-- Exact finite-polynomial identity for $(1 - x) G_k(x)$:
$(1 - x) G_k(x) = \sum_{k \le n \le k m_1 / (m_1 - 1), \, m_1 \mid n}
a_{M'}(n - k, n / m_1) x^n$. -/
theorem one_sub_X_mul_maryNearDiagSeries (M : MarySeq) (k : ℕ) :
    (1 - PowerSeries.X) * maryNearDiagSeries M k =
      ∑ n ∈ Finset.range (k * M.seq 1 / (M.seq 1 - 1) + 1),
        if k ≤ n ∧ M.seq 1 ∣ n then
          (maryPartCount M.tail (n - k) (n / M.seq 1) : ℤ) • PowerSeries.X ^ n
        else 0 := by
  ext m
  rw [coeff_maryNearDiagPoly, sub_mul, one_mul, map_sub, coeff_maryNearDiagSeries]
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
      zero_mul, sub_zero]
    cases k with
    | zero => simp
    | succ k => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_maryNearDiagSeries]
    by_cases h1 : k ≤ m + 1
    · by_cases h2 : k ≤ m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        by_cases hdvd : M.seq 1 ∣ m + 1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, hdvd⟩ h)]
          obtain ⟨q, hq⟩ := hdvd
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hq
          have hrec := maryPartCount_succ_mul M (m - k) hq1
          have hsub1 : M.seq 1 * q - 1 = m := by omega
          have hsub2 : m - k + 1 = m + 1 - k := by omega
          have hdiv : (m + 1) / M.seq 1 = q := by
            rw [hq, Nat.mul_div_cancel_left q (M.seq_pos 1)]
          rw [hsub1, hsub2, ← hq] at hrec
          rw [hdiv, hrec, Nat.cast_add]
          ring
        · have hnd : ¬ (k ≤ m + 1 ∧ M.seq 1 ∣ m + 1) := fun h ↦ hdvd h.2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd)]
          have hrec := maryPartCount_succ_of_not_dvd M (m - k) hdvd
          have hsub2 : m - k + 1 = m + 1 - k := by omega
          rw [hsub2] at hrec
          rw [hrec, sub_self]
      · have hkm : k = m + 1 := by omega
        subst hkm
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2), sub_zero, Nat.sub_self,
          maryPartCount_zero_of_pos M (Nat.succ_pos m), Nat.cast_zero]
        symm
        split_ifs with hcond
        · obtain ⟨q, hq⟩ := hcond.2
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hq
          have hdiv : (m + 1) / M.seq 1 = q := by
            rw [hq, Nat.mul_div_cancel_left q (M.seq_pos 1)]
          rw [hdiv, maryPartCount_zero_of_pos M.tail hq1, Nat.cast_zero]
        · rfl
    · have h2 : ¬ k ≤ m := by omega
      have hnd : ¬ (k ≤ m + 1 ∧ M.seq 1 ∣ m + 1) := fun h ↦ h1 h.1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnd), sub_zero]

/-- Closed form of `maryNearDiagSeries` obtained by multiplying by $(1 - x)^{-1}$:
$G_k(x) = \frac{1}{1 - x} \sum_{k \le n \le k m_1 / (m_1 - 1), \, m_1 \mid n}
a_{M'}(n - k, n / m_1) x^n$. -/
theorem maryNearDiagSeries_eq_mk_one_mul (M : MarySeq) (k : ℕ) :
    maryNearDiagSeries M k =
      (PowerSeries.mk 1 : PowerSeries ℤ) *
        ∑ n ∈ Finset.range (k * M.seq 1 / (M.seq 1 - 1) + 1),
          if k ≤ n ∧ M.seq 1 ∣ n then
            (maryPartCount M.tail (n - k) (n / M.seq 1) : ℤ) • PowerSeries.X ^ n
          else 0 := by
  have h := congrArg ((PowerSeries.mk 1 : PowerSeries ℤ) * ·)
    (one_sub_X_mul_maryNearDiagSeries M k)
  rwa [← mul_assoc, mk_one_mul_one_sub_X, one_mul] at h

/-- Coefficient extraction from `maryNearDiagSeries_eq_mk_one_mul`:
for every $n \in \mathbb{N}$, the $n$-th coefficient of $G_k(x)$ equals the partial sum
$\sum_{j=0}^{n} a_{M'}(j - k, j / m_1)$ (restricted to $k \le j$ and $m_1 \mid j$). -/
theorem coeff_maryNearDiagSeries_eq_sum (M : MarySeq) (k n : ℕ) :
    (maryNearDiagSeries M k).coeff n =
      ∑ j ∈ Finset.range (n + 1),
        if k ≤ j ∧ M.seq 1 ∣ j then
          (maryPartCount M.tail (j - k) (j / M.seq 1) : ℤ)
        else 0 := by
  rw [maryNearDiagSeries_eq_mk_one_mul, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_mk, Pi.one_apply, mul_one, coeff_maryNearDiagPoly]

/-! ### Stabilization Formula for $a_M(n - k, n)$ -/

/-- **Theorem `\label{Thma(n-k,n)}` (Part 1)**: for every $M$, $k \in \mathbb{N}$, and $n \in
\mathbb{N}$ satisfying $k m_1 \le n (m_1 - 1)$, we have
$a_M(n - k, n) = \sum_{k / m_1 \le j \le k / (m_1 - 1)} a_{M'}(m_1 j - k, j)$. -/
theorem maryPartCount_sub_eq_sum (M : MarySeq) (k : ℕ) {n : ℕ}
    (hn : k * M.seq 1 ≤ n * (M.seq 1 - 1)) :
    maryPartCount M (n - k) n =
      ∑ j ∈ (Finset.range (k + 1)).filter
          (fun j ↦ k ≤ M.seq 1 * j ∧ j * (M.seq 1 - 1) ≤ k),
        maryPartCount M.tail (M.seq 1 * j - k) j := by
  have hm1 : 2 ≤ M.seq 1 := M.two_le_seq_one
  have hkn : k ≤ n := by
    have hmul : k * (M.seq 1 - 1) ≤ n * (M.seq 1 - 1) := by
      have : k * (M.seq 1 - 1) ≤ k * M.seq 1 := Nat.mul_le_mul_left k (by omega)
      exact this.trans hn
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hcoeff := coeff_maryNearDiagSeries_eq_sum M k n
  rw [coeff_maryNearDiagSeries, ite_eq_left_iff.mpr (fun h ↦ absurd hkn h)] at hcoeff
  have hB_le : k * M.seq 1 / (M.seq 1 - 1) ≤ n :=
    Nat.div_le_of_le_mul (by rwa [mul_comm (M.seq 1 - 1)])
  have htrunc :
      (∑ j ∈ Finset.range (n + 1),
          if k ≤ j ∧ M.seq 1 ∣ j then
            (maryPartCount M.tail (j - k) (j / M.seq 1) : ℤ)
          else 0) =
        ∑ j ∈ Finset.range (k * M.seq 1 / (M.seq 1 - 1) + 1),
          if k ≤ j ∧ M.seq 1 ∣ j then
            (maryPartCount M.tail (j - k) (j / M.seq 1) : ℤ)
          else 0 := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hB_le)) ?_
    intro j _ hj_not
    rw [Finset.mem_range, not_lt] at hj_not
    split_ifs with hcond
    · rw [maryPartCount_tail_eq_zero_of_gt M k hj_not hcond.2, Nat.cast_zero]
    · rfl
  rw [htrunc, ← Finset.sum_filter] at hcoeff
  have hbij :
      (∑ m ∈ (Finset.range (k * M.seq 1 / (M.seq 1 - 1) + 1)).filter
          (fun m ↦ k ≤ m ∧ M.seq 1 ∣ m),
          (maryPartCount M.tail (m - k) (m / M.seq 1) : ℤ)) =
        ∑ j ∈ (Finset.range (k + 1)).filter
            (fun j ↦ k ≤ M.seq 1 * j ∧ j * (M.seq 1 - 1) ≤ k),
          (maryPartCount M.tail (M.seq 1 * j - k) j : ℤ) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ M.seq 1 * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hm_le : M.seq 1 * j ≤ k * M.seq 1 / (M.seq 1 - 1) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < M.seq 1 - 1)]
        calc (M.seq 1 * j) * (M.seq 1 - 1)
            = M.seq 1 * (j * (M.seq 1 - 1)) := by ring
          _ ≤ M.seq 1 * k := Nat.mul_le_mul_left (M.seq 1) hj.2.2
          _ = k * M.seq 1 := mul_comm _ _
      exact ⟨by omega, hj.2.1, dvd_mul_right _ _⟩
    · intro j₁ _ j₂ _ h
      exact mul_left_cancel₀ M.seq_one_ne_zero h
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨j, rfl⟩ := hm.2.2
      have hm_le : M.seq 1 * j ≤ k * M.seq 1 / (M.seq 1 - 1) := by omega
      rw [Nat.le_div_iff_mul_le (by omega : 0 < M.seq 1 - 1)] at hm_le
      have hj_mul : M.seq 1 * (j * (M.seq 1 - 1)) ≤ M.seq 1 * k := by
        calc M.seq 1 * (j * (M.seq 1 - 1))
            = (M.seq 1 * j) * (M.seq 1 - 1) := by ring
          _ ≤ k * M.seq 1 := hm_le
          _ = M.seq 1 * k := mul_comm _ _
      have hj_le : j * (M.seq 1 - 1) ≤ k := Nat.le_of_mul_le_mul_left hj_mul (M.seq_pos 1)
      have hj_lt : j < k + 1 := by
        have : j ≤ j * (M.seq 1 - 1) := Nat.le_mul_of_pos_right j (by omega)
        omega
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hm.2.1, hj_le⟩, rfl⟩
    · intro j _
      rw [Nat.mul_div_cancel_left j (M.seq_pos 1)]
  rw [hbij, ← Nat.cast_sum] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- **Theorem `\label{Thma(n-k,n)}` (rational-threshold form)**: for every $M$, $k \in \mathbb{N}$,
and $n \in \mathbb{N}$ satisfying $\frac{k m_1}{m_1 - 1} \le n$, we have
$a_M(n - k, n) = \sum_{k / m_1 \le j \le k / (m_1 - 1)} a_{M'}(m_1 j - k, j)$. -/
theorem maryPartCount_sub_eq_sum_of_rat_le (M : MarySeq) (k : ℕ) {n : ℕ}
    (hn : (k : ℚ) * M.seq 1 / (M.seq 1 - 1) ≤ n) :
    maryPartCount M (n - k) n =
      ∑ j ∈ (Finset.range (k + 1)).filter
          (fun j ↦ k ≤ M.seq 1 * j ∧ j * (M.seq 1 - 1) ≤ k),
        maryPartCount M.tail (M.seq 1 * j - k) j := by
  have hm1 : 2 ≤ M.seq 1 := M.two_le_seq_one
  have hpos : (0 : ℚ) < (M.seq 1 : ℚ) - 1 := by
    have : (2 : ℚ) ≤ M.seq 1 := by exact_mod_cast hm1
    linarith
  have hq : (k : ℚ) * M.seq 1 ≤ (n : ℚ) * ((M.seq 1 - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact (div_le_iff₀ hpos).mp hn
  exact maryPartCount_sub_eq_sum M k (by exact_mod_cast hq)

/-- **Theorem `\label{Thma(n-k,n)}` (Part 2)**: if $1 \le k \le m_1 - 2$ and
$k m_1 \le n (m_1 - 1)$, then $a_M(n - k, n) = 0$. -/
theorem maryPartCount_sub_eq_zero_of_lt (M : MarySeq) {k n : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ M.seq 1 - 2) (hn : k * M.seq 1 ≤ n * (M.seq 1 - 1)) :
    maryPartCount M (n - k) n = 0 := by
  rw [maryPartCount_sub_eq_sum M k hn]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj
  have hlt : j * (M.seq 1 - 1) < M.seq 1 - 1 := by omega
  have hj0 : j = 0 := by
    cases j with
    | zero => rfl
    | succ j' =>
      have : M.seq 1 - 1 ≤ (j' + 1) * (M.seq 1 - 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos j')
      omega
  rw [hj0, mul_zero] at hj
  omega

/-! ### Concrete Non-Vacuity Computations -/

/-- For $m = 5$, $k = 2$, and $n = 10$, we have $1 \le 2 \le 5 - 2$ and $2 \cdot 5 \le 10 \cdot 4$,
so $a_5(8, 10) = 0$. -/
example : maryPartCount (MarySeq.const 5 (by decide)) (10 - 2) 10 = 0 :=
  maryPartCount_sub_eq_zero_of_lt (MarySeq.const 5 (by decide)) (by decide)
    (by simp) (by simp)

/-- For $m = 2$, $k = 3$, and $n = 6$, the near-diagonal coefficient stabilizes to
$a_2(3, 6) = 2$ (corresponding to $4 + 1 + 1$ and $2 + 2 + 2$). -/
example : maryPartCount (MarySeq.const 2 le_rfl) (6 - 3) 6 = 2 := by
  rw [maryPartCount_sub_eq_sum (MarySeq.const 2 le_rfl) 3 (by simp)]
  have hset :
      (Finset.range 4).filter
          (fun j ↦ 3 ≤ (MarySeq.const 2 le_rfl).seq 1 * j ∧
            j * ((MarySeq.const 2 le_rfl).seq 1 - 1) ≤ 3) = {2, 3} := by
    ext j
    simp only [MarySeq.const_seq_succ, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hset, Finset.sum_pair (by decide)]
  simp only [MarySeq.const_tail, MarySeq.const_seq_succ]
  have h21 : mryPartCount 2 le_rfl 1 (2 * 1) =
      mryPartCount 2 le_rfl 0 (2 * 1 - 1) + mryPartCount 2 le_rfl 1 1 :=
    mryPartCount_succ_mul 2 le_rfl 0 le_rfl
  have h2 : maryPartCount (MarySeq.const 2 le_rfl) (2 * 2 - 3) 2 = 1 := by
    rw [show 2 * 2 - 3 = 1 by decide, ← mryPartCount_def]
    simpa [mryPartCount_zero_of_pos 2 le_rfl one_pos] using h21
  have h3 : maryPartCount (MarySeq.const 2 le_rfl) (2 * 3 - 3) 3 = 1 := by
    rw [show 2 * 3 - 3 = 3 by decide, maryPartCount_self]
  rw [h2, h3]

end Papers.arxiv_2403_07477
