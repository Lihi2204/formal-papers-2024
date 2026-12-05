module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Karol Gryszka, "General
   convolution sums involving Fibonacci m-step numbers", arXiv:2403.19701 (v1),
   https://arxiv.org/abs/2403.19701. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19701.GeneratingFunctions

/-!
# Mixed Convolutions of Fibonacci $m$-Step Numbers

This module formalizes Section 2.1 of `arXiv:2403.19701v1` (*General convolution sums involving
Fibonacci $m$-step numbers* by Robert Frontczak and Karol Gryszka), establishing mixed
convolution identities between $F_n^{(m)}$ and $F_n^{(m+p)}$, their specializations to Fibonacci,
Tribonacci, Tetranacci, and Pentanacci numbers, and the partial sum formulas for Tribonacci and
general $m$-step Fibonacci numbers.

## Main declarations

* `Papers.arxiv_2403_19701.fibStep_succ_conv`, `fibStep_succ_conv_nat`: consecutive-step
  convolution $\sum_{j=0}^{n-m} F_j^{(m)} F_{n-m-j}^{(m+1)} = F_n^{(m+1)} - F_n^{(m)}$.
* `Papers.arxiv_2403_19701.fib_trib_conv`, `trib_tetra_conv`, `tetra_penta_conv`: specializations
  for $(F, T)$, $(T, Q)$, and $(Q, P)$.
* `Papers.arxiv_2403_19701.fibStep_add_conv`, `fibStep_add_conv_nat`: general step-gap
  convolution $\sum_{k=0}^{p-1} \sum_{j=0}^{n-m-k} F_j^{(m)} F_{n-m-k-j}^{(m+p)} =
  F_n^{(m+p)} - F_n^{(m)}$.
* `Papers.arxiv_2403_19701.fibStep_add_two_conv`: step-gap $2$ convolution
  $\sum_{j=0}^{n-m-1} F_j^{(m)} (F_{n-m-j}^{(m+2)} + F_{n-m-j-1}^{(m+2)}) =
  F_n^{(m+2)} - F_n^{(m)}$.
* `Papers.arxiv_2403_19701.tribonacci_partial_sum_sub`, `tribonacci_partial_sum_add`: Tribonacci
  partial sum identities $2 \sum_{j=0}^n T_j = T_{n+3} - T_{n+1} - 1 = T_{n+2} + T_n - 1$.
* `Papers.arxiv_2403_19701.fib_shift_tetra_conv`: shifted Fibonacci--Tetranacci convolution
  $\sum_{j=0}^n F_{j+2} Q_{n-j} = Q_{n+3} - F_{n+3}$.
* `Papers.arxiv_2403_19701.fibStep_sub_one_eq_double_partial_sum`, `fibStep_partial_sum`,
  `fibStep_partial_sum_rat`: partial sum identities for $F_n^{(m)}$.
* `Papers.arxiv_2403_19701.fib_tetra_conv`, `fib_penta_conv`, `penta_trib_conv`: remaining
  mixed convolutions for $(F, Q)$, $(F, P)$, and $(P, T)$.

## Source correspondence

From `main.tex` (`arXiv:2403.19701v1`), Section 2.1:
* Theorem `th:general_conv_m_step` (`eq:simplest_conv_sum_in_the_article`, lines 197--202):
  `fibStep_succ_conv` and `fibStep_succ_conv_nat`.
* Corollary `cor:convFT/TQ/QP` (`eq:T=F+FT`, `eq:Q=T+TQ`, `eq:P=Q+QP`, lines 234--241):
  `fib_trib_conv`, `trib_tetra_conv`, `tetra_penta_conv` (and `*_nat` forms).
* Theorem `thm:gen_m+p_conv` (`eq:sumF^mF^m+p=F^m+p-F^m`, lines 249--254):
  `fibStep_add_conv` and `fibStep_add_conv_nat`.
* Corollary `cor:Fm+2-Fm=mixed` (lines 268--273): `fibStep_add_two_conv`.
* Example `Tribonacci_sum` (lines 277--287): `tribonacci_partial_sum_sub`,
  `tribonacci_partial_sum_add`.
* Example `eq:FQ=Q-F` (lines 289--302): `fib_shift_tetra_conv`.
* Corollary `cor:F_1+p-1=partialsum` (`eq:Partial_sum_Fibonacci_m_step`, lines 306--311):
  `fibStep_sub_one_eq_double_partial_sum` and `fibStep_sub_one_eq_double_partial_sum_nat`.
* Theorem `partial_sum` (`eq:partial_sum_formuka`, lines 314--319): `fibStep_partial_sum`,
  `fibStep_partial_sum_rev`, and `fibStep_partial_sum_rat` (with corrected descending weights
  $m - 1 - k$ in place of $k$; see `partial_sum_paper_formula_counterexample`).
* Corollary `cor:conv_FQ_FP_TP` (`FQ=Q+Q-F`, `FP=P+P=F`, `PT=P+P-P-P-T-T+P+P`, lines 335--344):
  `fib_tetra_conv`, `fib_penta_conv`, `fib_penta_conv_rat`, `penta_trib_conv`,
  `penta_trib_conv_rat`.

## Formalization Notes

In `main.tex` (`arXiv:2403.19701v1`), Section 2.1, Theorem
`partial_sum` (`eq:partial_sum_formuka`, lines 316--325) writes
$\sum_{k=0}^n F_k^{(m)} = \frac{1}{m-1}\bigl(F_{n+m}^{(m)} - \sum_{k=1}^{m-2} k F_{n+k}^{(m)}
- 1\bigr)$ with ascending weight $k$. Reversing the order of summation in Corollary
`cor:F_1+p-1=partialsum` actually yields descending weight $m - 1 - k$ (equivalently
$\sum_{k=1}^{m-2} k F_{n+m-1-k}^{(m)}$). The two expressions agree for $m \in \{2, 3\}$ and at
$n = 0$, but differ for $m = 4, n = 1$ (`partial_sum_paper_formula_counterexample`).
-/

public section

namespace Papers.arxiv_2403_19701

open PowerSeries

private theorem coeff_zero_FSeries_mul (m₁ m₂ : ℕ) :
    coeff 0 (FSeries m₁ * FSeries m₂) = 0 := by
  simp [PowerSeries.coeff_mul, PowerSeries.coeff_fibStepGenSeries, Nat.fibStep_zero_right]

private theorem sum_Iic_mul_comm {R : Type*} [CommSemiring R] (f g : ℕ → R) (n : ℕ) :
    ∑ j ∈ Finset.Iic n, f j * g (n - j) = ∑ j ∈ Finset.Iic n, g j * f (n - j) := by
  refine Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_Iic] at hj ⊢
    omega
  · simp only [Finset.mem_Iic] at hj₁ hj₂
    omega
  · simp only [Finset.mem_Iic] at hi
    exact ⟨n - i, Finset.mem_Iic.mpr (by omega), by omega⟩
  · simp only [Finset.mem_Iic] at hj
    rw [show n - (n - j) = j by omega, mul_comm]

private theorem sum_Iic_succ_of_snd_zero {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R)
    (h0 : ∀ j, f j 0 = 0) (n : ℕ) :
    ∑ j ∈ Finset.Iic (n + 1), f j (n + 1 - j) = ∑ j ∈ Finset.Iic n, f j (n + 1 - j) := by
  have hIic : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert]
    omega
  rw [hIic, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega), Nat.sub_self, h0, zero_add]

private theorem sum_Iic_succ_of_fst_zero {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R)
    (h0 : ∀ k, f 0 k = 0) (n : ℕ) :
    ∑ j ∈ Finset.Iic (n + 1), f j (n + 1 - j) = ∑ j ∈ Finset.Iic n, f (j + 1) (n - j) := by
  have hIic : Finset.Iic (n + 1) = insert 0 (Finset.Icc 1 (n + 1)) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hIic, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), h0, zero_add]
  refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_Iic]
    omega
  · simp only [Finset.mem_Icc] at hj₁ hj₂
    omega
  · simp only [Finset.mem_Iic] at hi
    exact ⟨i + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
  · simp only [Finset.mem_Icc] at hj
    rw [show j - 1 + 1 = j by omega, show n + 1 - j = n - (j - 1) by omega]

/-! ### General consecutive-step and $(m, m+p)$ mixed convolutions -/

/-- Consecutive-step mixed convolution identity in `ℤ`: for `1 ≤ m` and `m ≤ n`,
`∑_{j=0}^{n-m} F_j^{(m)} F_{n-m-j}^{(m+1)} = F_n^{(m+1)} - F_n^{(m)}`. -/
theorem fibStep_succ_conv {m n : ℕ} (hm : 1 ≤ m) (_hn : m ≤ n) :
    ∑ j ∈ Finset.Iic (n - m), (fibStep m j : ℤ) * (fibStep (m + 1) (n - m - j) : ℤ) =
      (fibStep (m + 1) n : ℤ) - (fibStep m n : ℤ) := by
  have hcoeff := congrArg (coeff n) (FSeries_succ_sub_eq hm)
  rw [map_sub, PowerSeries.coeff_fibStepGenSeries, PowerSeries.coeff_fibStepGenSeries,
    mul_assoc, coeff_X_pow_mul_of_coeff_zero (coeff_zero_FSeries_mul m (m + 1)),
    coeff_mul_eq_sum_Iic] at hcoeff
  simpa only [PowerSeries.coeff_fibStepGenSeries] using hcoeff.symm

/-- Consecutive-step mixed convolution identity in `ℕ`: for `1 ≤ m` and `m ≤ n`,
`∑_{j=0}^{n-m} F_j^{(m)} F_{n-m-j}^{(m+1)} = F_n^{(m+1)} - F_n^{(m)}`. -/
theorem fibStep_succ_conv_nat {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) :
    ∑ j ∈ Finset.Iic (n - m), fibStep m j * fibStep (m + 1) (n - m - j) =
      fibStep (m + 1) n - fibStep m n := by
  have hz := fibStep_succ_conv hm hn
  zify
  have hle : (fibStep m n : ℤ) ≤ (fibStep (m + 1) n : ℤ) := by
    have hnonneg : (0 : ℤ) ≤ ∑ j ∈ Finset.Iic (n - m),
        (fibStep m j : ℤ) * (fibStep (m + 1) (n - m - j) : ℤ) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  rw [Nat.cast_sub (Int.ofNat_le.mp hle)]
  simpa using hz

/-- Mixed convolution of Fibonacci and Tribonacci numbers in `ℤ`:
`∑_{j=0}^n F_j T_{n-j} = T_{n+2} - F_{n+2}`. -/
theorem fib_trib_conv (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (trib (n - j) : ℤ) =
      (trib (n + 2) : ℤ) - (fib (n + 2) : ℤ) := by
  have h := fibStep_succ_conv (m := 2) (n := n + 2) (by omega) (by omega)
  simp only [Nat.add_sub_cancel, show 2 + 1 = 3 by omega, Nat.fibStep_two_left] at h
  simpa only [trib_def] using h

/-- Mixed convolution of Fibonacci and Tribonacci numbers in `ℕ`:
`∑_{j=0}^n F_j T_{n-j} = T_{n+2} - F_{n+2}`. -/
theorem fib_trib_conv_nat (n : ℕ) :
    ∑ j ∈ Finset.Iic n, fib j * trib (n - j) = trib (n + 2) - fib (n + 2) := by
  have h := fibStep_succ_conv_nat (m := 2) (n := n + 2) (by omega) (by omega)
  simp only [Nat.add_sub_cancel, show 2 + 1 = 3 by omega, Nat.fibStep_two_left] at h
  simpa only [trib_def] using h

/-- Mixed convolution of Tribonacci and Tetranacci numbers in `ℤ`:
`∑_{j=0}^n T_j Q_{n-j} = Q_{n+3} - T_{n+3}`. -/
theorem trib_tetra_conv (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (trib j : ℤ) * (tetra (n - j) : ℤ) =
      (tetra (n + 3) : ℤ) - (trib (n + 3) : ℤ) := by
  have h := fibStep_succ_conv (m := 3) (n := n + 3) (by omega) (by omega)
  simp only [Nat.add_sub_cancel, show 3 + 1 = 4 by omega] at h
  simpa only [trib_def, Nat.tetranacci_def] using h

/-- Mixed convolution of Tribonacci and Tetranacci numbers in `ℕ`:
`∑_{j=0}^n T_j Q_{n-j} = Q_{n+3} - T_{n+3}`. -/
theorem trib_tetra_conv_nat (n : ℕ) :
    ∑ j ∈ Finset.Iic n, trib j * tetra (n - j) = tetra (n + 3) - trib (n + 3) := by
  have h := fibStep_succ_conv_nat (m := 3) (n := n + 3) (by omega) (by omega)
  simp only [Nat.add_sub_cancel, show 3 + 1 = 4 by omega] at h
  simpa only [trib_def, Nat.tetranacci_def] using h

/-- Mixed convolution of Tetranacci and Pentanacci numbers in `ℤ`:
`∑_{j=0}^n Q_j P_{n-j} = P_{n+4} - Q_{n+4}`. -/
theorem tetra_penta_conv (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (tetra j : ℤ) * (penta (n - j) : ℤ) =
      (penta (n + 4) : ℤ) - (tetra (n + 4) : ℤ) := by
  have h := fibStep_succ_conv (m := 4) (n := n + 4) (by omega) (by omega)
  simp only [Nat.add_sub_cancel, show 4 + 1 = 5 by omega] at h
  simpa only [Nat.tetranacci_def, Nat.pentanacci_def] using h

/-- Mixed convolution of Tetranacci and Pentanacci numbers in `ℕ`:
`∑_{j=0}^n Q_j P_{n-j} = P_{n+4} - Q_{n+4}`. -/
theorem tetra_penta_conv_nat (n : ℕ) :
    ∑ j ∈ Finset.Iic n, tetra j * penta (n - j) = penta (n + 4) - tetra (n + 4) := by
  have h := fibStep_succ_conv_nat (m := 4) (n := n + 4) (by omega) (by omega)
  simp only [Nat.add_sub_cancel, show 4 + 1 = 5 by omega] at h
  simpa only [Nat.tetranacci_def, Nat.pentanacci_def] using h

/-- General $(m, m+p)$ mixed convolution identity in `ℤ`: for `1 ≤ m`, `p : ℕ`, and `m ≤ n`,
`∑_{k=0}^{p-1} ∑_{j=0}^{n-m-k} F_j^{(m)} F_{n-m-k-j}^{(m+p)} = F_n^{(m+p)} - F_n^{(m)}`. -/
theorem fibStep_add_conv {m : ℕ} (hm : 1 ≤ m) (p : ℕ) {n : ℕ} (_hn : m ≤ n) :
    ∑ k ∈ Finset.range p, ∑ j ∈ Finset.Iic (n - m - k),
        (fibStep m j : ℤ) * (fibStep (m + p) (n - m - k - j) : ℤ) =
      (fibStep (m + p) n : ℤ) - (fibStep m n : ℤ) := by
  have hcoeff := congrArg (coeff n) (FSeries_add_sub_eq hm p)
  rw [map_sub, PowerSeries.coeff_fibStepGenSeries, PowerSeries.coeff_fibStepGenSeries,
    mul_assoc, Finset.sum_mul, map_sum] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_X_pow_mul_of_coeff_zero (coeff_zero_FSeries_mul m (m + p)),
    coeff_mul_eq_sum_Iic, Nat.sub_sub]
  simp only [PowerSeries.coeff_fibStepGenSeries]

/-- General $(m, m+p)$ mixed convolution identity in `ℕ`: for `1 ≤ m`, `p : ℕ`, and `m ≤ n`,
`∑_{k=0}^{p-1} ∑_{j=0}^{n-m-k} F_j^{(m)} F_{n-m-k-j}^{(m+p)} = F_n^{(m+p)} - F_n^{(m)}`. -/
theorem fibStep_add_conv_nat {m : ℕ} (hm : 1 ≤ m) (p : ℕ) {n : ℕ} (hn : m ≤ n) :
    ∑ k ∈ Finset.range p, ∑ j ∈ Finset.Iic (n - m - k),
        fibStep m j * fibStep (m + p) (n - m - k - j) =
      fibStep (m + p) n - fibStep m n := by
  have hz := fibStep_add_conv hm p hn
  zify
  have hle : (fibStep m n : ℤ) ≤ (fibStep (m + p) n : ℤ) := by
    have hnonneg : (0 : ℤ) ≤ ∑ k ∈ Finset.range p, ∑ j ∈ Finset.Iic (n - m - k),
        (fibStep m j : ℤ) * (fibStep (m + p) (n - m - k - j) : ℤ) :=
      Finset.sum_nonneg fun k _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  rw [Nat.cast_sub (Int.ofNat_le.mp hle)]
  simpa using hz

/-- Step-gap $2$ mixed convolution identity in `ℤ`: for `1 ≤ m` and `m ≤ n`,
`∑_{j=0}^{n-m-1} F_j^{(m)} (F_{n-m-j}^{(m+2)} + F_{n-m-j-1}^{(m+2)}) = F_n^{(m+2)} - F_n^{(m)}`. -/
theorem fibStep_add_two_conv {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) :
    ∑ j ∈ Finset.Iic (n - m - 1),
        (fibStep m j : ℤ) *
          ((fibStep (m + 2) (n - m - j) : ℤ) + (fibStep (m + 2) (n - m - j - 1) : ℤ)) =
      (fibStep (m + 2) n : ℤ) - (fibStep m n : ℤ) := by
  have h := fibStep_add_conv hm 2 hn
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.sub_zero] at h
  have hfirst :
      ∑ j ∈ Finset.Iic (n - m), (fibStep m j : ℤ) * (fibStep (m + 2) (n - m - j) : ℤ) =
        ∑ j ∈ Finset.Iic (n - m - 1),
          (fibStep m j : ℤ) * (fibStep (m + 2) (n - m - j) : ℤ) := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · simp
    · set d := n - m - 1
      have hnm : n - m = d + 1 := by omega
      rw [hnm]
      exact sum_Iic_succ_of_snd_zero
        (fun j k ↦ (fibStep m j : ℤ) * (fibStep (m + 2) k : ℤ))
        (fun j ↦ by simp [Nat.fibStep_zero_right]) d
  rw [hfirst, ← Finset.sum_add_distrib] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_add, show n - m - 1 - j = n - m - j - 1 by omega]

/-! ### Tribonacci partial sum and shifted Fibonacci--Tetranacci convolution -/

/-- Tribonacci partial sum formula (difference form):
`2 * ∑_{j=0}^n T_j = T_{n+3} - T_{n+1} - 1`. -/
theorem tribonacci_partial_sum_sub (n : ℕ) :
    2 * ∑ j ∈ Finset.Iic n, (trib j : ℤ) = (trib (n + 3) : ℤ) - (trib (n + 1) : ℤ) - 1 := by
  have h := fibStep_add_two_conv (m := 1) (n := n + 3) (by omega) (by omega)
  have h1 : (fibStep 1 (n + 3) : ℤ) = 1 := by
    simp [Nat.fibStep_one_left]
  rw [show n + 3 - 1 - 1 = n + 1 by omega, h1] at h
  have hIic : Finset.Iic (n + 1) = insert 0 (Finset.Icc 1 (n + 1)) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hIic, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at h
  simp only [Nat.fibStep_zero_right, Nat.cast_zero, zero_mul, zero_add] at h
  have hsum :
      ∑ j ∈ Finset.Icc 1 (n + 1),
          (fibStep 1 j : ℤ) *
            ((fibStep (1 + 2) (n + 3 - 1 - j) : ℤ) +
              (fibStep (1 + 2) (n + 3 - 1 - j - 1) : ℤ)) =
        (∑ j ∈ Finset.Icc 1 (n + 1), (trib (n + 2 - j) : ℤ)) +
          ∑ j ∈ Finset.Icc 1 (n + 1), (trib (n + 1 - j) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hj1 : (fibStep 1 j : ℤ) = 1 := by
      simp [Nat.fibStep_one_left, show j ≠ 0 by omega]
    rw [hj1, one_mul, show n + 3 - 1 - j - 1 = n + 1 - j by omega,
      show n + 3 - 1 - j = n + 2 - j by omega]
  rw [hsum] at h
  have hs1 : ∑ j ∈ Finset.Icc 1 (n + 1), (trib (n + 2 - j) : ℤ) =
      (∑ k ∈ Finset.Iic n, (trib k : ℤ)) + (trib (n + 1) : ℤ) := by
    have hbij : ∑ j ∈ Finset.Icc 1 (n + 1), (trib (n + 2 - j) : ℤ) =
        ∑ k ∈ Finset.Icc 1 (n + 1), (trib k : ℤ) := by
      refine Finset.sum_bij (fun j _ ↦ n + 2 - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h' ↦ ?_)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Icc] at hj ⊢
        omega
      · simp only [Finset.mem_Icc] at hj₁ hj₂
        omega
      · simp only [Finset.mem_Icc] at hk
        exact ⟨n + 2 - k, Finset.mem_Icc.mpr (by omega), by omega⟩
    rw [hbij]
    have h0 : Finset.Iic (n + 1) = insert 0 (Finset.Icc 1 (n + 1)) := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
      omega
    have htop : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_insert]
      omega
    have heq : (∑ k ∈ Finset.Icc 1 (n + 1), (trib k : ℤ)) =
        ∑ k ∈ Finset.Iic (n + 1), (trib k : ℤ) := by
      rw [h0, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      simp
    rw [heq, htop, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega), add_comm]
  have hs2 : ∑ j ∈ Finset.Icc 1 (n + 1), (trib (n + 1 - j) : ℤ) =
      ∑ k ∈ Finset.Iic n, (trib k : ℤ) := by
    refine Finset.sum_bij (fun j _ ↦ n + 1 - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h' ↦ ?_)
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_Iic]
      omega
    · simp only [Finset.mem_Icc] at hj₁ hj₂
      omega
    · simp only [Finset.mem_Iic] at hk
      exact ⟨n + 1 - k, Finset.mem_Icc.mpr (by omega), by omega⟩
  rw [hs1, hs2] at h
  simp only [trib_def] at h ⊢
  linarith

/-- Tribonacci partial sum formula (sum form):
`2 * ∑_{j=0}^n T_j = T_{n+2} + T_n - 1`. -/
theorem tribonacci_partial_sum_add (n : ℕ) :
    2 * ∑ j ∈ Finset.Iic n, (trib j : ℤ) = (trib (n + 2) : ℤ) + (trib n : ℤ) - 1 := by
  have h := tribonacci_partial_sum_sub n
  have hrec : (trib (n + 3) : ℤ) = (trib (n + 2) : ℤ) + (trib (n + 1) : ℤ) + (trib n : ℤ) := by
    exact_mod_cast trib_add_three n
  linarith

/-- Shifted Fibonacci--Tetranacci convolution identity:
`∑_{j=0}^n F_{j+2} Q_{n-j} = Q_{n+3} - F_{n+3}`. -/
theorem fib_shift_tetra_conv (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (fib (j + 2) : ℤ) * (tetra (n - j) : ℤ) =
      (tetra (n + 3) : ℤ) - (fib (n + 3) : ℤ) := by
  have h := fibStep_add_two_conv (m := 2) (n := n + 3) (by omega) (by omega)
  simp only [show n + 3 - 2 = n + 1 by omega, show 2 + 2 = 4 by omega,
    Nat.fibStep_two_left] at h
  simp only [Nat.tetranacci_def]
  rcases n with _ | m
  · rw [← Nat.tetranacci_def]
    have hf3 : Nat.fib 3 = 2 := by decide
    simp [show Finset.Iic 0 = ({0} : Finset ℕ) by decide, hf3]
  · simp only [Nat.add_sub_cancel] at h
    rw [← h]
    have hsplit :
        ∑ j ∈ Finset.Iic (m + 1),
            (Nat.fib j : ℤ) *
              ((Nat.fibStep 4 (m + 1 + 1 - j) : ℤ) + (Nat.fibStep 4 (m + 1 + 1 - j - 1) : ℤ)) =
          (∑ j ∈ Finset.Iic (m + 1), (Nat.fib j : ℤ) * (Nat.fibStep 4 (m + 2 - j) : ℤ)) +
            ∑ j ∈ Finset.Iic (m + 1), (Nat.fib j : ℤ) * (Nat.fibStep 4 (m + 1 - j) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_add, show m + 1 + 1 - j = m + 2 - j by omega,
        show m + 1 + 1 - j - 1 = m + 1 - j by omega]
    have h1 :
        ∑ j ∈ Finset.Iic (m + 1), (Nat.fib j : ℤ) * (Nat.fibStep 4 (m + 2 - j) : ℤ) =
          ∑ j ∈ Finset.Iic m, (Nat.fib (j + 1) : ℤ) * (Nat.fibStep 4 (m + 1 - j) : ℤ) := by
      have hfst :=
        sum_Iic_succ_of_fst_zero (fun j k ↦ (Nat.fib j : ℤ) * (Nat.fibStep 4 (k + 1) : ℤ))
          (fun _ ↦ by simp) m
      refine Eq.trans ?_ (hfst.trans ?_)
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Iic] at hj
        rw [show m + 2 - j = m + 1 - j + 1 by omega]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Iic] at hj
        rw [show m - j + 1 = m + 1 - j by omega]
    rw [hsplit, h1,
      sum_Iic_succ_of_snd_zero (fun j k ↦ (Nat.fib j : ℤ) * (Nat.fibStep 4 k : ℤ))
        (fun _ ↦ by simp [Nat.fibStep_zero_right]) m,
      sum_Iic_succ_of_snd_zero (fun j k ↦ (Nat.fib (j + 2) : ℤ) * (Nat.fibStep 4 k : ℤ))
        (fun _ ↦ by simp [Nat.fibStep_zero_right]) m,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfib : (Nat.fib (j + 2) : ℤ) = (Nat.fib (j + 1) : ℤ) + (Nat.fib j : ℤ) := by
      have hf : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
      exact_mod_cast hf.trans (add_comm _ _)
    rw [hfib, add_mul]

/-! ### Partial sum formulas for $m$-step Fibonacci numbers -/

/-- Double-sum partial sum identity for $(p+1)$-step Fibonacci numbers in `ℤ`:
for `1 ≤ p` and `p ≤ n`,
`F_n^{(p+1)} - 1 = ∑_{k=0}^{p-1} ∑_{j=0}^{n-2-k} F_j^{(p+1)}`. -/
theorem fibStep_sub_one_eq_double_partial_sum {p n : ℕ} (hp : 1 ≤ p) (hn : p ≤ n) :
    (fibStep (p + 1) n : ℤ) - 1 =
      ∑ k ∈ Finset.range p, ∑ j ∈ Finset.Iic (n - 2 - k), (fibStep (p + 1) j : ℤ) := by
  have h := fibStep_add_conv (m := 1) (n := n) (le_refl 1) p (by omega)
  have h1 : (fibStep 1 n : ℤ) = 1 := by
    simp [Nat.fibStep_one_left, show n ≠ 0 by omega]
  rw [Nat.add_comm 1 p, h1] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_range] at hk
  rcases eq_or_lt_of_le (Nat.zero_le (n - 1 - k)) with hzero | hpos
  · have hnk1 : n - 1 - k = 0 := hzero.symm
    have hnk2 : n - 2 - k = 0 := by omega
    rw [hnk1, hnk2]
    simp [show Finset.Iic 0 = ({0} : Finset ℕ) by decide, Nat.fibStep_zero_right]
  · have hnk1 : n - 1 - k = (n - 2 - k) + 1 := by omega
    rw [hnk1]
    have hIic : Finset.Iic ((n - 2 - k) + 1) = insert 0 (Finset.Icc 1 ((n - 2 - k) + 1)) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIic, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [Nat.fibStep_zero_right, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun j _ ↦ (n - 2 - k) + 1 - j) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h' ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_Iic]
      omega
    · simp only [Finset.mem_Icc] at hj₁ hj₂
      omega
    · simp only [Finset.mem_Iic] at hi
      exact ⟨(n - 2 - k) + 1 - i, Finset.mem_Icc.mpr (by omega), by omega⟩
    · simp only [Finset.mem_Icc] at hj
      have hj1 : (fibStep 1 j : ℤ) = 1 := by
        simp [Nat.fibStep_one_left, show j ≠ 0 by omega]
      rw [hj1, one_mul]

/-- Double-sum partial sum identity for $(p+1)$-step Fibonacci numbers in `ℕ`:
for `1 ≤ p` and `p ≤ n`,
`F_n^{(p+1)} - 1 = ∑_{k=0}^{p-1} ∑_{j=0}^{n-2-k} F_j^{(p+1)}`. -/
theorem fibStep_sub_one_eq_double_partial_sum_nat {p n : ℕ} (hp : 1 ≤ p) (hn : p ≤ n) :
    fibStep (p + 1) n - 1 =
      ∑ k ∈ Finset.range p, ∑ j ∈ Finset.Iic (n - 2 - k), fibStep (p + 1) j := by
  have hz := fibStep_sub_one_eq_double_partial_sum hp hn
  zify
  have h1 : 1 ≤ fibStep (p + 1) n := by
    have hnonneg : (0 : ℤ) ≤ ∑ k ∈ Finset.range p,
        ∑ j ∈ Finset.Iic (n - 2 - k), (fibStep (p + 1) j : ℤ) :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  rw [Nat.cast_sub h1, Nat.cast_one]
  simpa using hz

private theorem sum_range_sum_Icc_tail (m n : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.range (m - 1), ∑ j ∈ Finset.Icc (n + 1) (n + m - 2 - k), (fibStep m j : ℤ) =
      ∑ r ∈ Finset.Icc 1 (m - 2), ((m - 1 - r : ℕ) : ℤ) * (fibStep m (n + r) : ℤ) := by
  have hrewrite :
      ∑ k ∈ Finset.range (m - 1), ∑ j ∈ Finset.Icc (n + 1) (n + m - 2 - k), (fibStep m j : ℤ) =
        ∑ k ∈ Finset.range (m - 1),
          ∑ r ∈ Finset.Icc 1 (m - 2),
            if k ≤ m - 2 - r then (fibStep m (n + r) : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_range] at hk
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ ↦ n + r) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      omega
    · simp only [Finset.mem_Icc] at hj
      refine ⟨j - n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by omega⟩, by omega⟩
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp only [Finset.mem_Icc] at hr
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilter : Finset.filter (fun k ↦ k ≤ m - 2 - r) (Finset.range (m - 1)) =
      Finset.range (m - 1 - r) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.card_range]

/-- Partial sum formula for $m$-step Fibonacci numbers in `ℤ`: for `2 ≤ m` and `n : ℕ`,
`(m - 1) * ∑_{k=0}^n F_k^{(m)} = F_{n+m}^{(m)} - ∑_{k=1}^{m-2} (m - 1 - k) F_{n+k}^{(m)} - 1`. -/
theorem fibStep_partial_sum {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ((m : ℤ) - 1) * ∑ k ∈ Finset.Iic n, (fibStep m k : ℤ) =
      (fibStep m (n + m) : ℤ) -
        (∑ k ∈ Finset.Icc 1 (m - 2), ((m - 1 - k : ℕ) : ℤ) * (fibStep m (n + k) : ℤ)) - 1 := by
  have h := fibStep_sub_one_eq_double_partial_sum (p := m - 1) (n := n + m) (by omega) (by omega)
  rw [show m - 1 + 1 = m by omega] at h
  have hsplit :
      ∑ k ∈ Finset.range (m - 1), ∑ j ∈ Finset.Iic (n + m - 2 - k), (fibStep m j : ℤ) =
        ((m : ℤ) - 1) * (∑ j ∈ Finset.Iic n, (fibStep m j : ℤ)) +
          ∑ k ∈ Finset.range (m - 1),
            ∑ j ∈ Finset.Icc (n + 1) (n + m - 2 - k), (fibStep m j : ℤ) := by
    have hinner : ∀ k ∈ Finset.range (m - 1),
        ∑ j ∈ Finset.Iic (n + m - 2 - k), (fibStep m j : ℤ) =
          (∑ j ∈ Finset.Iic n, (fibStep m j : ℤ)) +
            ∑ j ∈ Finset.Icc (n + 1) (n + m - 2 - k), (fibStep m j : ℤ) := by
      intro k hk
      simp only [Finset.mem_range] at hk
      have hdisj : Disjoint (Finset.Iic n) (Finset.Icc (n + 1) (n + m - 2 - k)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Iic, Finset.mem_Icc] at hj1 hj2
        omega
      have hunion :
          Finset.Iic (n + m - 2 - k) = Finset.Iic n ∪ Finset.Icc (n + 1) (n + m - 2 - k) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Icc]
        omega
      rw [hunion, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsplit, sum_range_sum_Icc_tail m n hm] at h
  linarith

/-- Reindexed partial sum formula for $m$-step Fibonacci numbers in `ℤ`: for `2 ≤ m` and `n : ℕ`,
`(m - 1) * ∑_{k=0}^n F_k^{(m)} = F_{n+m}^{(m)} - ∑_{k=1}^{m-2} k F_{n+m-1-k}^{(m)} - 1`. -/
theorem fibStep_partial_sum_rev {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ((m : ℤ) - 1) * ∑ k ∈ Finset.Iic n, (fibStep m k : ℤ) =
      (fibStep m (n + m) : ℤ) -
        (∑ k ∈ Finset.Icc 1 (m - 2), (k : ℤ) * (fibStep m (n + m - 1 - k) : ℤ)) - 1 := by
  rw [fibStep_partial_sum hm n]
  congr 2
  refine Finset.sum_bij (fun k _ ↦ m - 1 - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun r hr ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_Icc] at hk ⊢
    omega
  · simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  · simp only [Finset.mem_Icc] at hr
    exact ⟨m - 1 - r, Finset.mem_Icc.mpr (by omega), by omega⟩
  · simp only [Finset.mem_Icc] at hk
    rw [show n + m - 1 - (m - 1 - k) = n + k by omega]

/-- Rational division form of the partial sum formula for $m$-step Fibonacci numbers:
for `2 ≤ m` and `n : ℕ`,
`∑_{k=0}^n F_k^{(m)} = (F_{n+m}^{(m)} - ∑_{k=1}^{m-2} (m - 1 - k) F_{n+k}^{(m)} - 1) / (m - 1)`. -/
theorem fibStep_partial_sum_rat {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.Iic n, (fibStep m k : ℚ) =
      ((fibStep m (n + m) : ℚ) -
        (∑ k ∈ Finset.Icc 1 (m - 2), ((m - 1 - k : ℕ) : ℚ) * (fibStep m (n + k) : ℚ)) - 1) /
        ((m : ℚ) - 1) := by
  have hm0 : ((m : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ m := Nat.cast_le.mpr hm
    linarith
  have hz :
      (((m : ℤ) - 1) * ∑ k ∈ Finset.Iic n, (fibStep m k : ℤ) : ℚ) =
        (((fibStep m (n + m) : ℤ) -
          (∑ k ∈ Finset.Icc 1 (m - 2), ((m - 1 - k : ℕ) : ℤ) * (fibStep m (n + k) : ℤ)) - 1) :
          ℚ) := by
    exact_mod_cast fibStep_partial_sum hm n
  push_cast at hz
  rw [eq_div_iff hm0, mul_comm]
  exact hz

/-- Counterexample showing that the literal weight `k` in equation `eq:partial_sum_formuka`
(`m = 4, n = 1`) fails: `3 * (Q_0 + Q_1) = 3 ≠ 2 = Q_5 - (1 * Q_2 + 2 * Q_3) - 1`. -/
theorem partial_sum_paper_formula_counterexample :
    ((4 : ℤ) - 1) * ∑ k ∈ Finset.Iic 1, (fibStep 4 k : ℤ) ≠
      (fibStep 4 (1 + 4) : ℤ) -
        (∑ k ∈ Finset.Icc (1 : ℕ) (4 - 2), (k : ℤ) * (fibStep 4 (1 + k) : ℤ)) - 1 := by
  simp only [← Nat.tetranacci_def,
    show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide,
    show Finset.Icc (1 : ℕ) (4 - 2) = ({1, 2} : Finset ℕ) by decide]
  simp

/-! ### Remaining mixed convolutions for $2 \le m \le 5$ -/

/-- Mixed convolution of Fibonacci and Tetranacci numbers in `ℤ`:
`∑_{j=0}^n F_j Q_{n-j} = Q_{n+1} + Q_{n-1} - F_{n+1}`. -/
theorem fib_tetra_conv (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (tetra (n - j) : ℤ) =
      (tetra (n + 1) : ℤ) + (tetra (n - 1) : ℤ) - (fib (n + 1) : ℤ) := by
  rcases n with _ | _ | m
  · simp [show Finset.Iic 0 = ({0} : Finset ℕ) by decide]
  · simp [show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
  · have hIic : Finset.Iic (m + 2) = insert 0 (insert 1 (Finset.Icc 2 (m + 2))) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIic, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [Nat.fib_zero, Nat.fib_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
      zero_add, show m + 2 - 1 = m + 1 by omega]
    have hshift :
        ∑ j ∈ Finset.Icc 2 (m + 2), (fib j : ℤ) * (tetra (m + 2 - j) : ℤ) =
          ∑ i ∈ Finset.Iic m, (fib (i + 2) : ℤ) * (tetra (m - i) : ℤ) := by
      refine Finset.sum_bij (fun j _ ↦ j - 2) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h' ↦ ?_)
        (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_Iic]
        omega
      · simp only [Finset.mem_Icc] at hj₁ hj₂
        omega
      · simp only [Finset.mem_Iic] at hi
        exact ⟨i + 2, Finset.mem_Icc.mpr (by omega), by omega⟩
      · simp only [Finset.mem_Icc] at hj
        rw [show j - 2 + 2 = j by omega, show m + 2 - j = m - (j - 2) by omega]
    rw [hshift, fib_shift_tetra_conv m, show m + 2 + 1 = m + 3 by omega]
    ring

/-- Mixed convolution of Fibonacci and Pentanacci numbers in `ℤ`:
`2 * ∑_{j=0}^n F_j P_{n-j} = P_{n+2} + P_{n-1} - F_{n+2}`. -/
theorem fib_penta_conv (n : ℕ) :
    2 * ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (penta (n - j) : ℤ) =
      (penta (n + 2) : ℤ) + (penta (n - 1) : ℤ) - (fib (n + 2) : ℤ) := by
  rcases n with _ | _ | m
  · simp [show Finset.Iic 0 = ({0} : Finset ℕ) by decide]
  · have hf3 : fib 3 = 2 := by decide
    simp [show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide, hf3]
  · have h := fibStep_add_conv (m := 2) (n := m + 4) (by omega) 3 (by omega)
    simp only [show m + 4 - 2 = m + 2 by omega, show 2 + 3 = 5 by omega,
      Nat.fibStep_two_left] at h
    simp only [Nat.pentanacci_def]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_zero, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega] at h
    have hcomm0 :
        ∑ j ∈ Finset.Iic (m + 2), (Nat.fib j : ℤ) * (Nat.fibStep 5 (m + 2 - j) : ℤ) =
          ∑ j ∈ Finset.Iic (m + 2), (Nat.fibStep 5 j : ℤ) * (Nat.fib (m + 2 - j) : ℤ) :=
      sum_Iic_mul_comm (fun j ↦ (Nat.fib j : ℤ)) (fun j ↦ (Nat.fibStep 5 j : ℤ)) (m + 2)
    have hcomm1 :
        ∑ j ∈ Finset.Iic (m + 1), (Nat.fib j : ℤ) * (Nat.fibStep 5 (m + 1 - j) : ℤ) =
          ∑ j ∈ Finset.Iic (m + 1), (Nat.fibStep 5 j : ℤ) * (Nat.fib (m + 1 - j) : ℤ) :=
      sum_Iic_mul_comm (fun j ↦ (Nat.fib j : ℤ)) (fun j ↦ (Nat.fibStep 5 j : ℤ)) (m + 1)
    have hcomm2 :
        ∑ j ∈ Finset.Iic m, (Nat.fib j : ℤ) * (Nat.fibStep 5 (m - j) : ℤ) =
          ∑ j ∈ Finset.Iic m, (Nat.fibStep 5 j : ℤ) * (Nat.fib (m - j) : ℤ) :=
      sum_Iic_mul_comm (fun j ↦ (Nat.fib j : ℤ)) (fun j ↦ (Nat.fibStep 5 j : ℤ)) m
    rw [hcomm0, hcomm1, hcomm2] at h
    have ht0 :
        ∑ j ∈ Finset.Iic (m + 2), (Nat.fibStep 5 j : ℤ) * (Nat.fib (m + 2 - j) : ℤ) =
          (∑ j ∈ Finset.Iic m, (Nat.fibStep 5 j : ℤ) * (Nat.fib (m + 2 - j) : ℤ)) +
            (Nat.fibStep 5 (m + 1) : ℤ) := by
      have hIic1 : Finset.Iic (m + 2) = insert (m + 2) (Finset.Iic (m + 1)) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert]
        omega
      have hIic2 : Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert]
        omega
      rw [hIic1, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega),
        hIic2, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega)]
      simp only [Nat.sub_self, Nat.fib_zero, Nat.cast_zero, mul_zero, zero_add,
        show m + 2 - (m + 1) = 1 by omega, Nat.fib_one, Nat.cast_one, mul_one]
      ring
    have ht1 :
        ∑ j ∈ Finset.Iic (m + 1), (Nat.fibStep 5 j : ℤ) * (Nat.fib (m + 1 - j) : ℤ) =
          ∑ j ∈ Finset.Iic m, (Nat.fibStep 5 j : ℤ) * (Nat.fib (m + 1 - j) : ℤ) :=
      sum_Iic_succ_of_snd_zero (fun j k ↦ (Nat.fibStep 5 j : ℤ) * (Nat.fib k : ℤ))
        (fun _ ↦ by simp) m
    rw [ht0, ht1] at h
    have hcombine :
        (∑ j ∈ Finset.Iic m, (Nat.fibStep 5 j : ℤ) * (Nat.fib (m + 1 - j) : ℤ)) +
          (∑ j ∈ Finset.Iic m, (Nat.fibStep 5 j : ℤ) * (Nat.fib (m - j) : ℤ)) =
        ∑ j ∈ Finset.Iic m, (Nat.fibStep 5 j : ℤ) * (Nat.fib (m + 2 - j) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Iic] at hj
      have hfib :
          (Nat.fib (m + 2 - j) : ℤ) = (Nat.fib (m - j) : ℤ) + (Nat.fib (m + 1 - j) : ℤ) := by
        have hf : Nat.fib (m - j + 2) = Nat.fib (m - j) + Nat.fib (m - j + 1) := Nat.fib_add_two
        rw [show m - j + 2 = m + 2 - j by omega, show m - j + 1 = m + 1 - j by omega] at hf
        exact_mod_cast hf
      rw [hfib]
      ring
    rw [hcomm0, ht0]
    simp only [show m + 2 + 2 = m + 4 by omega, show m + 2 - 1 = m + 1 by omega]
    linarith

/-- Rational division form of the Fibonacci--Pentanacci convolution identity:
`∑_{j=0}^n F_j P_{n-j} = (P_{n+2} + P_{n-1} - F_{n+2}) / 2`. -/
theorem fib_penta_conv_rat (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (fib j : ℚ) * (penta (n - j) : ℚ) =
      ((penta (n + 2) : ℚ) + (penta (n - 1) : ℚ) - (fib (n + 2) : ℚ)) / 2 := by
  have hz :
      ((2 * ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (penta (n - j) : ℤ)) : ℚ) =
        (((penta (n + 2) : ℤ) + (penta (n - 1) : ℤ) - (fib (n + 2) : ℤ)) : ℚ) := by
    exact_mod_cast fib_penta_conv n
  push_cast at hz
  linarith

/-- Mixed convolution of Pentanacci and Tribonacci numbers in `ℤ`:
`2 * ∑_{j=0}^n P_j T_{n-j} = P_{n+3} + P_{n+1} + P_{n-1} - T_{n+3} - T_{n+1}`. -/
theorem penta_trib_conv (n : ℕ) :
    2 * ∑ j ∈ Finset.Iic n, (penta j : ℤ) * (trib (n - j) : ℤ) =
      (penta (n + 3) : ℤ) + (penta (n + 1) : ℤ) + (penta (n - 1) : ℤ) -
        (trib (n + 3) : ℤ) - (trib (n + 1) : ℤ) := by
  have hstep : ∀ r : ℕ,
      (Nat.fibStep 5 (r + 4) : ℤ) - (Nat.fibStep 3 (r + 4) : ℤ) =
        ∑ j ∈ Finset.Iic r,
          (Nat.fibStep 5 j : ℤ) *
            ((Nat.fibStep 3 (r + 1 - j) : ℤ) + (Nat.fibStep 3 (r - j) : ℤ)) := by
    intro r
    have h := fibStep_add_conv (m := 3) (n := r + 4) (by omega) 2 (by omega)
    simp only [show r + 4 - 3 = r + 1 by omega, show 3 + 2 = 5 by omega] at h
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_zero, show r + 1 - 1 = r by omega] at h
    rw [sum_Iic_mul_comm (fun j ↦ (Nat.fibStep 3 j : ℤ)) (fun k ↦ (Nat.fibStep 5 k : ℤ)) (r + 1),
      sum_Iic_mul_comm (fun j ↦ (Nat.fibStep 3 j : ℤ)) (fun k ↦ (Nat.fibStep 5 k : ℤ)) r,
      sum_Iic_succ_of_snd_zero (fun j k ↦ (Nat.fibStep 5 j : ℤ) * (Nat.fibStep 3 k : ℤ))
        (fun _ ↦ by simp [Nat.fibStep_zero_right]),
      ← Finset.sum_add_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rcases n with _ | _ | _ | r
  · simp [show Finset.Iic 0 = ({0} : Finset ℕ) by decide]
  · simp [show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
  · simp [show Finset.Iic 2 = ({0, 1, 2} : Finset ℕ) by decide]
  · simp only [Nat.pentanacci_def, trib_def]
    have h1 := hstep r
    have h2 := hstep (r + 2)
    have ht1 :
        ∑ j ∈ Finset.Iic (r + 2),
            (Nat.fibStep 5 j : ℤ) *
              ((Nat.fibStep 3 (r + 2 + 1 - j) : ℤ) + (Nat.fibStep 3 (r + 2 - j) : ℤ)) =
          (∑ j ∈ Finset.Iic r,
              (Nat.fibStep 5 j : ℤ) *
                ((Nat.fibStep 3 (r + 3 - j) : ℤ) + (Nat.fibStep 3 (r + 2 - j) : ℤ))) +
            2 * (Nat.fibStep 5 (r + 1) : ℤ) + (Nat.fibStep 5 (r + 2) : ℤ) := by
      have hIic1 : Finset.Iic (r + 2) = insert (r + 2) (Finset.Iic (r + 1)) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert]
        omega
      have hIic2 : Finset.Iic (r + 1) = insert (r + 1) (Finset.Iic r) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert]
        omega
      rw [hIic1, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega),
        hIic2, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega)]
      simp only [show r + 2 + 1 - (r + 2) = 1 by omega, Nat.sub_self,
        Nat.fibStep_zero_right, Nat.fibStep_one_right (by omega : 1 ≤ 3),
        Nat.cast_zero, Nat.cast_one,
        show r + 2 + 1 - (r + 1) = 2 by omega, show r + 2 - (r + 1) = 1 by omega]
      have h32 : (Nat.fibStep 3 2 : ℤ) = 1 := by
        rw [← trib_def, trib_two]
        rfl
      rw [h32]
      have hcongr :
          ∑ j ∈ Finset.Iic r,
              (Nat.fibStep 5 j : ℤ) *
                ((Nat.fibStep 3 (r + 2 + 1 - j) : ℤ) + (Nat.fibStep 3 (r + 2 - j) : ℤ)) =
            ∑ j ∈ Finset.Iic r,
              (Nat.fibStep 5 j : ℤ) *
                ((Nat.fibStep 3 (r + 3 - j) : ℤ) + (Nat.fibStep 3 (r + 2 - j) : ℤ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show r + 2 + 1 - j = r + 3 - j by omega]
      rw [hcongr]
      ring
    rw [ht1] at h2
    have hcomb :
        (∑ j ∈ Finset.Iic r,
            (Nat.fibStep 5 j : ℤ) *
              ((Nat.fibStep 3 (r + 3 - j) : ℤ) + (Nat.fibStep 3 (r + 2 - j) : ℤ))) +
          (∑ j ∈ Finset.Iic r,
            (Nat.fibStep 5 j : ℤ) *
              ((Nat.fibStep 3 (r + 1 - j) : ℤ) + (Nat.fibStep 3 (r - j) : ℤ))) =
        2 * ∑ j ∈ Finset.Iic r, (Nat.fibStep 5 j : ℤ) * (Nat.fibStep 3 (r + 3 - j) : ℤ) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Iic] at hj
      have htrib :
          (Nat.fibStep 3 (r + 3 - j) : ℤ) =
            (Nat.fibStep 3 (r + 2 - j) : ℤ) + (Nat.fibStep 3 (r + 1 - j) : ℤ) +
              (Nat.fibStep 3 (r - j) : ℤ) := by
        have ht := trib_add_three (r - j)
        simp only [trib_def] at ht
        rw [show r - j + 3 = r + 3 - j by omega, show r - j + 2 = r + 2 - j by omega,
          show r - j + 1 = r + 1 - j by omega] at ht
        exact_mod_cast ht
      rw [htrib]
      ring
    have hfull :
        ∑ j ∈ Finset.Iic (r + 3), (Nat.fibStep 5 j : ℤ) * (Nat.fibStep 3 (r + 3 - j) : ℤ) =
          (∑ j ∈ Finset.Iic r, (Nat.fibStep 5 j : ℤ) * (Nat.fibStep 3 (r + 3 - j) : ℤ)) +
            (Nat.fibStep 5 (r + 1) : ℤ) + (Nat.fibStep 5 (r + 2) : ℤ) := by
      have hIic1 : Finset.Iic (r + 3) = insert (r + 3) (Finset.Iic (r + 2)) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert]
        omega
      have hIic2 : Finset.Iic (r + 2) = insert (r + 2) (Finset.Iic (r + 1)) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert]
        omega
      have hIic3 : Finset.Iic (r + 1) = insert (r + 1) (Finset.Iic r) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert]
        omega
      rw [hIic1, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega),
        hIic2, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega),
        hIic3, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega)]
      simp only [Nat.sub_self, Nat.fibStep_zero_right, Nat.cast_zero, mul_zero, zero_add,
        show r + 3 - (r + 2) = 1 by omega, Nat.fibStep_one_right (by omega : 1 ≤ 3),
        Nat.cast_one, mul_one, show r + 3 - (r + 1) = 2 by omega]
      have h32 : (Nat.fibStep 3 2 : ℤ) = 1 := by
        rw [← trib_def, trib_two]
        rfl
      rw [h32]
      ring
    rw [hfull]
    simp only [show r + 3 + 3 = r + 2 + 4 by omega, show r + 3 + 1 = r + 4 by omega,
      show r + 3 - 1 = r + 2 by omega]
    linarith

/-- Rational division form of the Pentanacci--Tribonacci convolution identity:
`∑_{j=0}^n P_j T_{n-j} = (P_{n+3} + P_{n+1} + P_{n-1} - T_{n+3} - T_{n+1}) / 2`. -/
theorem penta_trib_conv_rat (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (penta j : ℚ) * (trib (n - j) : ℚ) =
      ((penta (n + 3) : ℚ) + (penta (n + 1) : ℚ) + (penta (n - 1) : ℚ) -
        (trib (n + 3) : ℚ) - (trib (n + 1) : ℚ)) / 2 := by
  have hz :
      ((2 * ∑ j ∈ Finset.Iic n, (penta j : ℤ) * (trib (n - j) : ℤ)) : ℚ) =
        (((penta (n + 3) : ℤ) + (penta (n + 1) : ℤ) + (penta (n - 1) : ℤ) -
          (trib (n + 3) : ℤ) - (trib (n + 1) : ℤ)) : ℚ) := by
    exact_mod_cast penta_trib_conv n
  push_cast at hz
  linarith

end Papers.arxiv_2403_19701
