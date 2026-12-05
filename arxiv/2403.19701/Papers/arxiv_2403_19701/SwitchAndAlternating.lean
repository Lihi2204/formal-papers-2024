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
# Switch-Effect, Powers-of-Two, Alternating, and Jacobsthal Convolutions

This module formalizes Sections 2.2 and 2.3 of `arXiv:2403.19701v1` (*General convolution sums
involving Fibonacci $m$-step numbers* by Robert Frontczak and Karol Gryszka):

* Section 2.2: The switch-effect convolution identity `main_thm3` and its Fibonacci, Tribonacci,
  Tetranacci, and Pentanacci corollaries `cor1_thm3` and `cor2_thm3_left` / `cor2_thm3_right`;
  the powers-of-two switch convolution `main_thm4` and its corollaries `cor1_thm4`--`cor4_thm4`;
  and the general powers-of-two $m$-step Fibonacci convolution `power2_conv`.
* Section 2.3: Alternating convolution identities `alternating_thm` (even step) and
  `alternating_thm2` (odd step) with their corollaries `cor1_alt_thm`, `cor1_alt_thm2`, and
  `cor2_alt_thm2`; and the Jacobsthal--Fibonacci $m$-step convolution `jacobsthal_thm` with its
  Tribonacci corollary `conv_jacobsthal_trib`.

## Main declarations

* `Papers.arxiv_2403_19701.main_thm3`, `cor1_thm3`, `cor2_thm3_left`, `cor2_thm3_right`:
  switch-effect convolution identities.
* `Papers.arxiv_2403_19701.main_thm4`, `cor1_thm4`, `cor2_thm4`, `cor3_thm4`, `cor4_thm4`,
  `power2_conv`: powers-of-two convolution identities.
* `Papers.arxiv_2403_19701.alternating_thm`, `cor1_alt_thm`, `alternating_thm2`,
  `cor1_alt_thm2`, `cor1_alt_thm2_rat`, `cor2_alt_thm2`, `cor2_alt_thm2_rat`: signed /
  alternating convolution identities.
* `Papers.arxiv_2403_19701.jacobsthal_thm`, `conv_jacobsthal_trib`,
  `conv_jacobsthal_trib_rat`: Jacobsthal--Fibonacci convolution identities.

## Source correspondence

From `main.tex` (`arXiv:2403.19701v1`):
* Section 2.2 (lines 386--547): `main_thm3`, `cor1_thm3`, `cor2_thm3_left`, `cor2_thm3_right`
  (`\eqref{eq:TQ-TP=TP-QP}`), `main_thm4`, `cor1_thm4` (`\eqref{eq:conv_2^j_F_n-j}`),
  `cor2_thm4`, `cor3_thm4` (`\eqref{eq:conv_2^j_T_n-j}`), `cor4_thm4`, and `power2_conv`.
* Section 2.3 (lines 554--684): `alternating_thm` (`\eqref{alternating_conv}`), `cor1_alt_thm`,
  `alternating_thm2` (`\eqref{alternating_conv2}`), `cor1_alt_thm2`, `cor2_alt_thm2`,
  `jacobsthal_thm` (`\eqref{Jacob1}`), and `conv_jacobsthal_trib` (`J+T-Conv`).

## Formalization Notes

* In Corollary `\label{cor4_thm4}` (line 506), the printed left-hand side writes
  `\sum_{j=0}^{n+2} T_j Q_{n-j}` instead of `\sum_{j=0}^{n+2} T_j Q_{n+2-j}` when substituting
  $n \mapsto n + 2$ into Theorem `\label{main_thm4}` at $m = 4$ (at $n = 0$, the printed LHS is
  $0$ while the RHS is $1$; see `cor4_thm4_literal_counterexample_zero`). `cor4_thm4` formalizes
  the corrected identity with `tetra (n + 2 - j)`.
-/

public section

namespace Papers.arxiv_2403_19701

open PowerSeries

/-! ### Private Helpers -/

private lemma fibStep_zero_r (m : ℕ) : fibStep m 0 = 0 := Nat.fibStep_zero_right m
private lemma fibStep_one_r {m : ℕ} (hm : 1 ≤ m) : fibStep m 1 = 1 := Nat.fibStep_one_right hm

private lemma fibStep_one_eq {n : ℕ} (hn : n ≠ 0) : fibStep 1 n = 1 := by
  change Nat.fibStep 1 n = 1
  rw [Nat.fibStep_one_left, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

private lemma trib_three : trib 3 = 2 := by
  have h := trib_add_three 0
  rw [trib_two, trib_one, trib_zero] at h
  exact h

private lemma tetra_three : tetra 3 = 2 := Nat.tetranacci_three
private lemma penta_three : penta 3 = 2 := Nat.pentanacci_three
private lemma penta_four : penta 4 = 4 := Nat.pentanacci_four

private lemma sum_Iic_zero {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ j ∈ Finset.Iic 0, f j = f 0 := by
  have h : Finset.Iic (0 : ℕ) = {0} := by ext j; simp
  rw [h, Finset.sum_singleton]

private lemma sum_Iic_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ j ∈ Finset.Iic (n + 1), f j = ∑ j ∈ Finset.Iic n, f j + f (n + 1) := by
  have h : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega), add_comm]

private lemma sum_Iic_succ' {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ (n : ℕ), ∑ j ∈ Finset.Iic (n + 1), f j = f 0 + ∑ j ∈ Finset.Iic n, f (j + 1)
  | 0 => by rw [sum_Iic_succ, sum_Iic_zero, sum_Iic_zero]
  | k + 1 => by
    rw [sum_Iic_succ f (k + 1), sum_Iic_succ' f k, sum_Iic_succ (fun j ↦ f (j + 1)) k, add_assoc]

private lemma sum_Iic_reflect {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ j ∈ Finset.Iic n, f (n - j) = ∑ j ∈ Finset.Iic n, f j := by
  refine Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Iic] at hj ⊢; omega
  · simp only [Finset.mem_Iic] at hj₁ hj₂; omega
  · simp only [Finset.mem_Iic] at hk
    exact ⟨n - k, Finset.mem_Iic.mpr (by omega), by omega⟩

private lemma sum_Iic_fibStep_one_mul (g : ℕ → ℤ) (hg0 : g 0 = 0) (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (fibStep 1 j : ℤ) * g (n - j) = ∑ j ∈ Finset.Iic (n - 1), g j := by
  rcases n with _ | m
  · rw [sum_Iic_zero, sum_Iic_zero, fibStep_zero_r, hg0, mul_zero]
  · rw [sum_Iic_succ', Nat.add_sub_cancel, fibStep_zero_r]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [← sum_Iic_reflect g m]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Iic] at hj
    rw [fibStep_one_eq (by omega), Nat.cast_one, one_mul, show m + 1 - (j + 1) = m - j by omega]

private lemma sum_Iic_mul_fibStep_one (f : ℕ → ℤ) (hf0 : f 0 = 0) (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (fibStep 1 (n - j) : ℤ) * f j = ∑ j ∈ Finset.Iic (n - 1), f j := by
  rw [← sum_Iic_reflect (fun j ↦ (fibStep 1 (n - j) : ℤ) * f j) n]
  have hcongr :
      ∑ j ∈ Finset.Iic n, (fibStep 1 (n - (n - j)) : ℤ) * f (n - j) =
        ∑ j ∈ Finset.Iic n, (fibStep 1 j : ℤ) * f (n - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Iic] at hj
    rw [show n - (n - j) = j by omega]
  rw [hcongr, sum_Iic_fibStep_one_mul f hf0]

private lemma coeff_pow2Gen_mul {f : PowerSeries ℤ} (hf : coeff 0 f = 0) {n : ℕ} (hn : 2 ≤ n) :
    coeff n (pow2Gen * f) = ∑ j ∈ Finset.Iic (n - 2), (2 : ℤ) ^ j * coeff (n - 1 - j) f := by
  rw [coeff_mul_eq_sum_Iic]
  have hn1 : Finset.Iic n = insert n (Finset.Iic (n - 1)) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
  rw [hn1, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega),
    Nat.sub_self, hf, mul_zero, zero_add, show n - 1 = (n - 2) + 1 by omega, sum_Iic_succ']
  simp only [coeff_pow2Gen, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Iic] at hj
  have hne : j + 1 ≠ 0 := by omega
  simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    show j + 1 - 1 = j by omega, show n - (j + 1) = n - 1 - j by omega,
    show n - 2 + 1 = n - 1 by omega]

private lemma sum_Iic_two_pow :
    ∀ (n : ℕ), ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j = (2 : ℤ) ^ (n + 1) - 1
  | 0 => by rw [sum_Iic_zero]; norm_num
  | k + 1 => by rw [sum_Iic_succ, sum_Iic_two_pow k, pow_succ]; ring

private lemma two_mul_sum_alt_fibStep_one :
    ∀ (n : ℕ),
      2 * ∑ j ∈ Finset.Iic n, (-1 : ℤ) ^ j * (fibStep 1 j : ℤ) = (-1 : ℤ) ^ n - 1
  | 0 => by rw [sum_Iic_zero, fibStep_zero_r]; simp
  | k + 1 => by
    rw [sum_Iic_succ, mul_add, two_mul_sum_alt_fibStep_one k, fibStep_one_eq (by omega)]
    simp only [Nat.cast_one, mul_one, pow_succ]; ring

/-! ### Section 2.2: Mixed Convolutions with the "Switch Effect" -/

/-- Switch-effect convolution identity (Theorem `main_thm3`, lines 386--392): for `3 ≤ m` and
`1 ≤ n`,
`∑_{j=0}^n F_j^{(m-2)} (F_{n-j}^{(m)} - F_{n-j}^{(m-1)}) =
  ∑_{j=0}^{n-1} F_j^{(m)} (F_{n-1-j}^{(m-1)} - F_{n-1-j}^{(m-2)})`. -/
theorem main_thm3 {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Iic n, (fibStep (m - 2) j : ℤ) *
        ((fibStep m (n - j) : ℤ) - (fibStep (m - 1) (n - j) : ℤ)) =
      ∑ j ∈ Finset.Iic (n - 1), (fibStep m j : ℤ) *
        ((fibStep (m - 1) (n - 1 - j) : ℤ) - (fibStep (m - 2) (n - 1 - j) : ℤ)) := by
  have hgf := congrArg (coeff n) (switch_genSeries hm)
  rw [mul_assoc, coeff_mul_eq_sum_Iic,
    show (X : PowerSeries ℤ) = (X : PowerSeries ℤ) ^ 1 by rw [pow_one],
    coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ by omega), coeff_mul_eq_sum_Iic] at hgf
  simpa [map_sub, PowerSeries.coeff_fibStepGenSeries] using hgf

/-- Partial sum formula for Fibonacci numbers (`\sum_{j=0}^n F_j = F_{n+2} - 1`, line 428). -/
theorem sum_fib_Iic :
    ∀ (n : ℕ), ∑ j ∈ Finset.Iic n, (fib j : ℤ) = (fib (n + 2) : ℤ) - 1
  | 0 => by rw [sum_Iic_zero]; simp
  | k + 1 => by
    rw [sum_Iic_succ, sum_fib_Iic k]
    have hrec : (fib (k + 3) : ℤ) = (fib (k + 2) : ℤ) + (fib (k + 1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := k + 1)).trans (Nat.add_comm _ _)
    linarith

/-- Partial sum formula for Tribonacci numbers (`2 \sum_{j=0}^n T_j = T_{n+3} - T_{n+1} - 1`,
line 284 / line 426). -/
theorem two_mul_sum_trib :
    ∀ (n : ℕ),
      2 * ∑ j ∈ Finset.Iic n, (trib j : ℤ) = (trib (n + 3) : ℤ) - (trib (n + 1) : ℤ) - 1
  | 0 => by rw [sum_Iic_zero, trib_three]; simp
  | k + 1 => by
    rw [sum_Iic_succ, mul_add, two_mul_sum_trib k]
    have hrec :
        (trib (k + 4) : ℤ) = (trib (k + 3) : ℤ) + (trib (k + 2) : ℤ) + (trib (k + 1) : ℤ) := by
      exact_mod_cast trib_add_three (k + 1)
    linarith

/-- Tribonacci--Fibonacci convolution identity (Corollary `cor1_thm3`, lines 412--417): for
`1 ≤ n`, `T_{n+1} - F_{n+1} = ∑_{j=0}^{n-1} T_j F_{n-1-j}`. -/
theorem cor1_thm3 {n : ℕ} (hn : 1 ≤ n) :
    (trib (n + 1) : ℤ) - (fib (n + 1) : ℤ) =
      ∑ j ∈ Finset.Iic (n - 1), (trib j : ℤ) * (fib (n - 1 - j) : ℤ) := by
  have h3 := main_thm3 (m := 3) (by omega) hn
  simp only [show 3 - 2 = 1 by omega, show 3 - 1 = 2 by omega,
    Nat.fibStep_two_left, ← trib_def] at h3
  have hlhs :
      ∑ j ∈ Finset.Iic n, (fibStep 1 j : ℤ) * ((trib (n - j) : ℤ) - (fib (n - j) : ℤ)) =
        ∑ j ∈ Finset.Iic (n - 1), ((trib j : ℤ) - (fib j : ℤ)) :=
    sum_Iic_fibStep_one_mul (fun k ↦ (trib k : ℤ) - (fib k : ℤ)) (by simp) n
  have hrhs_sub :
      ∑ j ∈ Finset.Iic (n - 1), (trib j : ℤ) * (fibStep 1 (n - 1 - j) : ℤ) =
        ∑ j ∈ Finset.Iic (n - 1 - 1), (trib j : ℤ) := by
    have h := sum_Iic_mul_fibStep_one (fun j ↦ (trib j : ℤ)) (by simp) (n - 1)
    simpa only [mul_comm] using h
  rw [hlhs, Finset.sum_sub_distrib] at h3
  have hrhs_split :
      ∑ j ∈ Finset.Iic (n - 1), (trib j : ℤ) *
          ((fib (n - 1 - j) : ℤ) - (fibStep 1 (n - 1 - j) : ℤ)) =
        (∑ j ∈ Finset.Iic (n - 1), (trib j : ℤ) * (fib (n - 1 - j) : ℤ)) -
          ∑ j ∈ Finset.Iic (n - 1 - 1), (trib j : ℤ) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hrhs_sub]
  rw [hrhs_split] at h3
  have h2t := two_mul_sum_trib (n - 1)
  have hf := sum_fib_Iic (n - 1)
  have h_add_prev :
      (∑ j ∈ Finset.Iic (n - 1), (trib j : ℤ)) +
        (∑ j ∈ Finset.Iic (n - 1 - 1), (trib j : ℤ)) =
      2 * (∑ j ∈ Finset.Iic (n - 1), (trib j : ℤ)) - (trib (n - 1) : ℤ) := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [sum_Iic_zero]; simp
    · rw [show n - 1 = (n - 2) + 1 by omega, sum_Iic_succ]
      simp only [show n - 2 + 1 - 1 = n - 2 by omega]; ring
  rw [show n - 1 + 3 = n + 2 by omega, show n - 1 + 1 = n by omega] at h2t
  rw [show n - 1 + 2 = n + 1 by omega] at hf
  have hrec :
      (trib (n + 2) : ℤ) =
        (trib (n + 1) : ℤ) + (trib n : ℤ) + (trib (n - 1) : ℤ) := by
    have hnat := trib_add_three (n - 1)
    rw [show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega,
      show n - 1 + 1 = n by omega] at hnat
    exact_mod_cast hnat
  linarith

/-- First switch identity of Corollary `cor2_thm3` (line 435): for `1 ≤ n`,
`∑_{j=0}^n F_j (T_{n-j} - Q_{n-j}) = ∑_{j=0}^{n-1} (F_j - T_j) Q_{n-1-j}`. -/
theorem cor2_thm3_left {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Iic n, (fib j : ℤ) * ((trib (n - j) : ℤ) - (tetra (n - j) : ℤ)) =
      ∑ j ∈ Finset.Iic (n - 1), ((fib j : ℤ) - (trib j : ℤ)) * (tetra (n - 1 - j) : ℤ) := by
  have h4 := main_thm3 (m := 4) (by omega) hn
  simp only [show 4 - 2 = 2 by omega, show 4 - 1 = 3 by omega,
    Nat.fibStep_two_left, ← trib_def, ← Nat.tetranacci_def] at h4
  calc
    ∑ j ∈ Finset.Iic n, (fib j : ℤ) * ((trib (n - j) : ℤ) - (tetra (n - j) : ℤ))
      = -(∑ j ∈ Finset.Iic n, (fib j : ℤ) * ((tetra (n - j) : ℤ) - (trib (n - j) : ℤ))) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = -(∑ j ∈ Finset.Iic (n - 1),
          (tetra j : ℤ) * ((trib (n - 1 - j) : ℤ) - (fib (n - 1 - j) : ℤ))) := by rw [h4]
    _ = -(∑ j ∈ Finset.Iic (n - 1),
          (tetra (n - 1 - j) : ℤ) * ((trib j : ℤ) - (fib j : ℤ))) := by
          rw [← sum_Iic_reflect
            (fun j ↦ (tetra j : ℤ) * ((trib (n - 1 - j) : ℤ) - (fib (n - 1 - j) : ℤ))) (n - 1)]
          congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_Iic] at hj; rw [show n - 1 - (n - 1 - j) = j by omega]
    _ = ∑ j ∈ Finset.Iic (n - 1), ((fib j : ℤ) - (trib j : ℤ)) * (tetra (n - 1 - j) : ℤ) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Second switch identity of Corollary `cor2_thm3` (`\eqref{eq:TQ-TP=TP-QP}`, line 439): for
`1 ≤ n`, `∑_{j=0}^n T_j (Q_{n-j} - P_{n-j}) = ∑_{j=0}^{n-1} (T_j - Q_j) P_{n-1-j}`. -/
theorem cor2_thm3_right {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Iic n, (trib j : ℤ) * ((tetra (n - j) : ℤ) - (penta (n - j) : ℤ)) =
      ∑ j ∈ Finset.Iic (n - 1), ((trib j : ℤ) - (tetra j : ℤ)) * (penta (n - 1 - j) : ℤ) := by
  have h5 := main_thm3 (m := 5) (by omega) hn
  simp only [show 5 - 2 = 3 by omega, show 5 - 1 = 4 by omega,
    ← trib_def, ← Nat.tetranacci_def, ← Nat.pentanacci_def] at h5
  calc
    ∑ j ∈ Finset.Iic n, (trib j : ℤ) * ((tetra (n - j) : ℤ) - (penta (n - j) : ℤ))
      = -(∑ j ∈ Finset.Iic n, (trib j : ℤ) * ((penta (n - j) : ℤ) - (tetra (n - j) : ℤ))) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = -(∑ j ∈ Finset.Iic (n - 1),
          (penta j : ℤ) * ((tetra (n - 1 - j) : ℤ) - (trib (n - 1 - j) : ℤ))) := by rw [h5]
    _ = -(∑ j ∈ Finset.Iic (n - 1),
          (penta (n - 1 - j) : ℤ) * ((tetra j : ℤ) - (trib j : ℤ))) := by
          rw [← sum_Iic_reflect
            (fun j ↦ (penta j : ℤ) * ((tetra (n - 1 - j) : ℤ) - (trib (n - 1 - j) : ℤ))) (n - 1)]
          congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_Iic] at hj; rw [show n - 1 - (n - 1 - j) = j by omega]
    _ = ∑ j ∈ Finset.Iic (n - 1), ((trib j : ℤ) - (tetra j : ℤ)) * (penta (n - 1 - j) : ℤ) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Powers-of-two switch convolution identity (Theorem `main_thm4`, lines 447--452): for
`2 ≤ m` and `2 ≤ n`,
`∑_{j=0}^n F_j^{(m-1)} F_{n-j}^{(m)} = ∑_{j=0}^{n-2} 2^j (F_{n-1-j}^{(m-1)} - F_{n-2-j}^{(m)})`. -/
theorem main_thm4 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Iic n, (fibStep (m - 1) j : ℤ) * (fibStep m (n - j) : ℤ) =
      ∑ j ∈ Finset.Iic (n - 2), (2 : ℤ) ^ j *
        ((fibStep (m - 1) (n - 1 - j) : ℤ) - (fibStep m (n - 2 - j) : ℤ)) := by
  have hgf := congrArg (coeff n) (power2_genSeries hm)
  have h0m1 : coeff 0 (FSeries (m - 1)) = 0 := by
    simp [PowerSeries.coeff_fibStepGenSeries, Nat.fibStep_zero_right]
  have h0m : coeff 0 (FSeries m) = 0 := by
    simp [PowerSeries.coeff_fibStepGenSeries, Nat.fibStep_zero_right]
  rw [map_add, mul_assoc,
    show (X : PowerSeries ℤ) = (X : PowerSeries ℤ) ^ 1 by rw [pow_one],
    coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ by omega), coeff_pow2Gen_mul h0m1 hn,
    mul_comm (FSeries m), coeff_mul_eq_sum_Iic] at hgf
  simp only [PowerSeries.coeff_fibStepGenSeries] at hgf
  have htail :
      coeff (n - 1) (pow2Gen * FSeries m) =
        ∑ j ∈ Finset.Iic (n - 2), (2 : ℤ) ^ j * (fibStep m (n - 2 - j) : ℤ) := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [coeff_mul_eq_sum_Iic, sum_Iic_succ, sum_Iic_zero, sum_Iic_zero]
      simp [coeff_pow2Gen, Nat.fibStep_zero_right]
    · rw [coeff_pow2Gen_mul h0m (show 2 ≤ n - 1 by omega)]
      simp only [PowerSeries.coeff_fibStepGenSeries, show n - 1 - 2 = n - 3 by omega,
        show n - 1 - 1 = n - 2 by omega]
      rw [show n - 2 = (n - 3) + 1 by omega, sum_Iic_succ]
      simp [Nat.fibStep_zero_right]
  rw [htail] at hgf
  have hsub :
      ∑ j ∈ Finset.Iic (n - 2), (2 : ℤ) ^ j *
          ((fibStep (m - 1) (n - 1 - j) : ℤ) - (fibStep m (n - 2 - j) : ℤ)) =
        (∑ j ∈ Finset.Iic (n - 2), (2 : ℤ) ^ j * (fibStep (m - 1) (n - 1 - j) : ℤ)) -
          ∑ j ∈ Finset.Iic (n - 2), (2 : ℤ) ^ j * (fibStep m (n - 2 - j) : ℤ) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
  linarith

/-- Powers-of-two convolution with Fibonacci numbers (Corollary `cor1_thm4`,
`\eqref{eq:conv_2^j_F_n-j}`, lines 473--478): for all `n : ℕ`,
`∑_{j=0}^n 2^j F_{n-j} = 2^{n+1} - F_{n+3}`. -/
theorem cor1_thm4 (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * (fib (n - j) : ℤ) =
      (2 : ℤ) ^ (n + 1) - (fib (n + 3) : ℤ) := by
  have h4 := main_thm4 (m := 2) (n := n + 2) (le_refl 2) (by omega)
  simp only [show 2 - 1 = 1 by omega, show n + 2 - 2 = n by omega,
    show n + 2 - 1 = n + 1 by omega, Nat.fibStep_two_left] at h4
  have hlhs :
      ∑ j ∈ Finset.Iic (n + 2), (fibStep 1 j : ℤ) * (fib (n + 2 - j) : ℤ) =
        ∑ j ∈ Finset.Iic (n + 1), (fib j : ℤ) :=
    sum_Iic_fibStep_one_mul (fun k ↦ (fib k : ℤ)) (by simp) (n + 2)
  have hrhs :
      ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * ((fibStep 1 (n + 1 - j) : ℤ) - (fib (n - j) : ℤ)) =
        (∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j) -
          ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * (fib (n - j) : ℤ) := by
    have h1 : ∀ j ∈ Finset.Iic n, (fibStep 1 (n + 1 - j) : ℤ) = 1 := by
      intro j hj; simp only [Finset.mem_Iic] at hj
      rw [fibStep_one_eq (by omega), Nat.cast_one]
    calc
      ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * ((fibStep 1 (n + 1 - j) : ℤ) - (fib (n - j) : ℤ))
        = ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * (1 - (fib (n - j) : ℤ)) := by
            refine Finset.sum_congr rfl fun j hj ↦ by rw [h1 j hj]
      _ = (∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j) -
            ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * (fib (n - j) : ℤ) := by
            simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib]
  rw [hlhs, hrhs, sum_fib_Iic (n + 1), sum_Iic_two_pow n] at h4
  linarith

/-- Powers-of-two convolution with shifted Fibonacci minus Tribonacci numbers (Corollary
`cor2_thm4`, lines 483--488): for all `n : ℕ`,
`∑_{j=0}^n 2^j (F_{n+1-j} - T_{n-j}) = T_{n+4} - F_{n+4}`. -/
theorem cor2_thm4 (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * ((fib (n + 1 - j) : ℤ) - (trib (n - j) : ℤ)) =
      (trib (n + 4) : ℤ) - (fib (n + 4) : ℤ) := by
  have h4 := main_thm4 (m := 3) (n := n + 2) (by omega) (by omega)
  simp only [show 3 - 1 = 2 by omega, show n + 2 - 2 = n by omega,
    show n + 2 - 1 = n + 1 by omega, Nat.fibStep_two_left, ← trib_def] at h4
  have hlhs :
      ∑ j ∈ Finset.Iic (n + 2), (fib j : ℤ) * (trib (n + 2 - j) : ℤ) =
        ∑ j ∈ Finset.Iic (n + 2), (trib j : ℤ) * (fib (n + 2 - j) : ℤ) := by
    rw [← sum_Iic_reflect (fun j ↦ (fib j : ℤ) * (trib (n + 2 - j) : ℤ)) (n + 2)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Iic] at hj
    rw [show n + 2 - (n + 2 - j) = j by omega]; ring
  have hc := cor1_thm3 (n := n + 3) (by omega)
  simp only [show n + 3 + 1 = n + 4 by omega, show n + 3 - 1 = n + 2 by omega] at hc
  linarith

/-- Powers-of-two convolution with Tribonacci numbers (Corollary `cor3_thm4`,
`\eqref{eq:conv_2^j_T_n-j}`, lines 493--498): for all `n : ℕ`,
`∑_{j=0}^n 2^j T_{n-j} = 2^{n+2} - T_{n+4}`. -/
theorem cor3_thm4 (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * (trib (n - j) : ℤ) =
      (2 : ℤ) ^ (n + 2) - (trib (n + 4) : ℤ) := by
  have h1 := cor1_thm4 (n + 1)
  rw [sum_Iic_succ] at h1
  simp only [Nat.sub_self, Nat.fib_zero, Nat.cast_zero, mul_zero, add_zero] at h1
  have h2 := cor2_thm4 n
  have hsplit :
      ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * ((fib (n + 1 - j) : ℤ) - (trib (n - j) : ℤ)) =
        (∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * (fib (n + 1 - j) : ℤ)) -
          ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * (trib (n - j) : ℤ) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
  linarith

/-- Tribonacci--Tetranacci convolution identity (Corollary `cor4_thm4`, lines 503--508, with the
corrected left-hand index `n + 2 - j`): for all `n : ℕ`,
`∑_{j=0}^{n+2} T_j Q_{n+2-j} = ∑_{j=0}^n 2^j (T_{n+1-j} - Q_{n-j})`. -/
theorem cor4_thm4 (n : ℕ) :
    ∑ j ∈ Finset.Iic (n + 2), (trib j : ℤ) * (tetra (n + 2 - j) : ℤ) =
      ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * ((trib (n + 1 - j) : ℤ) - (tetra (n - j) : ℤ)) := by
  have h4 := main_thm4 (m := 4) (n := n + 2) (by omega) (by omega)
  simpa only [show 4 - 1 = 3 by omega, show n + 2 - 2 = n by omega,
    show n + 2 - 1 = n + 1 by omega, ← trib_def, ← Nat.tetranacci_def] using h4

/-- Counterexample at `n = 0` showing that the literal left-hand subscript `Q_{n-j}` printed in
`main.tex` line 506 evaluates to `0` while the right-hand side evaluates to `1`. -/
theorem cor4_thm4_literal_counterexample_zero :
    ∑ j ∈ Finset.Iic (0 + 2), (trib j : ℤ) * (tetra (0 - j) : ℤ) ≠
      ∑ j ∈ Finset.Iic 0, (2 : ℤ) ^ j * ((trib (0 + 1 - j) : ℤ) - (tetra (0 - j) : ℤ)) := by
  rw [sum_Iic_succ, sum_Iic_succ, sum_Iic_zero, sum_Iic_zero]; simp

/-- General powers-of-two convolution with $m$-step Fibonacci numbers (Theorem `power2_conv`,
lines 524--529): for `1 ≤ m` and `n : ℕ`,
`∑_{j=0}^n 2^j F_{n-j}^{(m)} = 2^{n+m-1} - F_{n+1+m}^{(m)}`. -/
theorem power2_conv :
    ∀ (m n : ℕ), 1 ≤ m →
      ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * (fibStep m (n - j) : ℤ) =
        (2 : ℤ) ^ (n + m - 1) - (fibStep m (n + 1 + m) : ℤ)
  | 0, _, hm => by omega
  | 1, n, _ => by
    rcases n with _ | k
    · rw [sum_Iic_zero, fibStep_zero_r, fibStep_one_eq (by omega)]; simp
    · rw [sum_Iic_succ, Nat.sub_self, fibStep_zero_r]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hcongr :
          ∑ j ∈ Finset.Iic k, (2 : ℤ) ^ j * (fibStep 1 (k + 1 - j) : ℤ) =
            ∑ j ∈ Finset.Iic k, (2 : ℤ) ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Iic] at hj
        rw [fibStep_one_eq (by omega), Nat.cast_one, mul_one]
      rw [hcongr, sum_Iic_two_pow k, fibStep_one_eq (by omega)]
      simp only [Nat.cast_one, show k + 1 + 1 - 1 = k + 1 by omega]
  | 2, n, _ => by
    simpa only [Nat.fibStep_two_left, show n + 2 - 1 = n + 1 by omega,
      show n + 1 + 2 = n + 3 by omega] using cor1_thm4 n
  | k + 3, n, _ => by
    have ih := power2_conv (k + 2) (n + 1) (by omega)
    have h4 := main_thm4 (m := k + 3) (n := n + 2) (by omega) (by omega)
    simp only [show k + 3 - 1 = k + 2 by omega, show n + 2 - 2 = n by omega,
      show n + 2 - 1 = n + 1 by omega] at h4
    have hstep :=
      congrArg (coeff (n + 2 + (k + 2))) (FSeries_succ_sub_eq (show 1 ≤ k + 2 by omega))
    rw [map_sub, mul_assoc, coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ by omega),
      Nat.add_sub_cancel, coeff_mul_eq_sum_Iic] at hstep
    simp only [PowerSeries.coeff_fibStepGenSeries] at hstep
    have hsplit :
        ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j *
            ((fibStep (k + 2) (n + 1 - j) : ℤ) - (fibStep (k + 3) (n - j) : ℤ)) =
          (∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * (fibStep (k + 2) (n + 1 - j) : ℤ)) -
            ∑ j ∈ Finset.Iic n, (2 : ℤ) ^ j * (fibStep (k + 3) (n - j) : ℤ) := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
    rw [sum_Iic_succ, Nat.sub_self, fibStep_zero_r] at ih
    simp only [Nat.cast_zero, mul_zero, add_zero,
      show n + 1 + (k + 2) - 1 = n + (k + 3) - 1 by omega,
      show n + 1 + 1 + (k + 2) = n + 2 + (k + 2) by omega] at ih
    rw [show n + 1 + (k + 3) = n + 2 + (k + 2) by omega]
    linarith

/-! ### Section 2.3: Alternating and Jacobsthal Convolutions -/

/-- Even-step alternating convolution identity (Theorem `alternating_thm`,
`\eqref{alternating_conv}`, lines 554--560): for `2 ≤ m` and `2 * m - 1 ≤ n`,
`∑_{j=0}^{n-1} (-1)^j (F_j^{(2m)} - F_j^{(2m-2)}) =
  (-1)^{n+1} ∑_{j=0}^{n+1-2m} F_j^{(2m)} F_{n+1-2m-j}^{(2m-2)}`. -/
theorem alternating_thm {m n : ℕ} (hm : 2 ≤ m) (hn : 2 * m - 1 ≤ n) :
    ∑ j ∈ Finset.Iic (n - 1), (-1 : ℤ) ^ j *
        ((fibStep (2 * m) j : ℤ) - (fibStep (2 * m - 2) j : ℤ)) =
      (-1 : ℤ) ^ (n + 1) *
        ∑ j ∈ Finset.Iic (n + 1 - 2 * m),
          (fibStep (2 * m) j : ℤ) * (fibStep (2 * m - 2) (n + 1 - 2 * m - j) : ℤ) := by
  have hgf := congrArg (coeff n) (alternating_even_genSeries hm)
  rw [mul_assoc, coeff_mul_eq_sum_Iic,
    coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ by omega), coeff_mul_eq_sum_Iic] at hgf
  simp only [map_sub, coeff_rescale, PowerSeries.coeff_fibStepGenSeries,
    show n - (2 * m - 1) = n + 1 - 2 * m by omega] at hgf
  have hlhs :
      ∑ j ∈ Finset.Iic n,
          ((-1 : ℤ) ^ j * (fibStep (2 * m) j : ℤ) -
            (-1 : ℤ) ^ j * (fibStep (2 * m - 2) j : ℤ)) *
            (fibStep 1 (n - j) : ℤ) =
        ∑ j ∈ Finset.Iic (n - 1), (-1 : ℤ) ^ j *
          ((fibStep (2 * m) j : ℤ) - (fibStep (2 * m - 2) j : ℤ)) := by
    have h1 := sum_Iic_mul_fibStep_one
      (fun j ↦ (-1 : ℤ) ^ j * ((fibStep (2 * m) j : ℤ) - (fibStep (2 * m - 2) j : ℤ)))
      (by simp) n
    rw [← h1]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs :
      ∑ j ∈ Finset.Iic (n + 1 - 2 * m),
          ((-1 : ℤ) ^ j * (fibStep (2 * m) j : ℤ)) *
            ((-1 : ℤ) ^ (n + 1 - 2 * m - j) * (fibStep (2 * m - 2) (n + 1 - 2 * m - j) : ℤ)) =
        (-1 : ℤ) ^ (n + 1) *
          ∑ j ∈ Finset.Iic (n + 1 - 2 * m),
            (fibStep (2 * m) j : ℤ) * (fibStep (2 * m - 2) (n + 1 - 2 * m - j) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Iic] at hj
    have hsign : (-1 : ℤ) ^ j * (-1 : ℤ) ^ (n + 1 - 2 * m - j) = (-1 : ℤ) ^ (n + 1) := by
      rw [← pow_add, show j + (n + 1 - 2 * m - j) = n + 1 - 2 * m by omega]
      have hev : (-1 : ℤ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, two_mul m⟩
      calc (-1 : ℤ) ^ (n + 1 - 2 * m) = (-1 : ℤ) ^ (n + 1 - 2 * m) * (-1 : ℤ) ^ (2 * m) := by
            rw [hev, mul_one]
        _ = (-1 : ℤ) ^ (n + 1) := by rw [← pow_add, show n + 1 - 2 * m + 2 * m = n + 1 by omega]
    calc ((-1 : ℤ) ^ j * (fibStep (2 * m) j : ℤ)) *
          ((-1 : ℤ) ^ (n + 1 - 2 * m - j) * (fibStep (2 * m - 2) (n + 1 - 2 * m - j) : ℤ))
        = ((-1 : ℤ) ^ j * (-1 : ℤ) ^ (n + 1 - 2 * m - j)) *
            ((fibStep (2 * m) j : ℤ) * (fibStep (2 * m - 2) (n + 1 - 2 * m - j) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ (n + 1) *
            ((fibStep (2 * m) j : ℤ) * (fibStep (2 * m - 2) (n + 1 - 2 * m - j) : ℤ)) := by
          rw [hsign]
  rw [hlhs, hrhs] at hgf; exact hgf

/-- Alternating partial sum of Fibonacci numbers (`\sum_{j=0}^n (-1)^j F_j = (-1)^n F_{n-1} - 1`,
line 592, for `1 ≤ n`). -/
theorem sum_alt_fib :
    ∀ {n : ℕ}, 1 ≤ n →
      ∑ j ∈ Finset.Iic n, (-1 : ℤ) ^ j * (fib j : ℤ) = (-1 : ℤ) ^ n * (fib (n - 1) : ℤ) - 1
  | 0, hn => by omega
  | 1, _ => by rw [sum_Iic_succ, sum_Iic_zero]; simp
  | k + 2, _ => by
    rw [sum_Iic_succ, sum_alt_fib (show 1 ≤ k + 1 by omega),
      show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]
    have hrec : (fib (k + 2) : ℤ) = (fib (k + 1) : ℤ) + (fib k : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := k)).trans (Nat.add_comm _ _)
    rw [hrec, pow_succ]; ring

/-- Alternating partial sum of Tetranacci numbers
(`\sum_{j=0}^n (-1)^j Q_j = (-1)^n (Q_{n+3} - 2 Q_{n+2} + Q_{n+1} - Q_n) - 1`, line 596). -/
theorem sum_alt_tetra :
    ∀ (n : ℕ),
      ∑ j ∈ Finset.Iic n, (-1 : ℤ) ^ j * (tetra j : ℤ) =
        (-1 : ℤ) ^ n * ((tetra (n + 3) : ℤ) - 2 * (tetra (n + 2) : ℤ) +
          (tetra (n + 1) : ℤ) - (tetra n : ℤ)) - 1
  | 0 => by rw [sum_Iic_zero, tetra_three]; simp
  | k + 1 => by
    rw [sum_Iic_succ, sum_alt_tetra k]
    have hrec :
        (tetra (k + 4) : ℤ) =
          (tetra (k + 3) : ℤ) + (tetra (k + 2) : ℤ) + (tetra (k + 1) : ℤ) + (tetra k : ℤ) := by
      exact_mod_cast Nat.tetranacci_add_four k
    rw [hrec, pow_succ]; ring

/-- Fibonacci--Tetranacci convolution identity (Corollary `cor1_alt_thm`, lines 583--588): for
all `n : ℕ`, `∑_{j=0}^n F_j Q_{n-j} = Q_{n+1} + Q_{n-1} - F_{n+1}`. -/
theorem cor1_alt_thm (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (tetra (n - j) : ℤ) =
      (tetra (n + 1) : ℤ) + (tetra (n - 1) : ℤ) - (fib (n + 1) : ℤ) := by
  have halt := alternating_thm (m := 2) (n := n + 3) (le_refl 2) (by omega)
  simp only [show 2 * 2 = 4 by omega, show 4 - 2 = 2 by omega, show n + 3 - 1 = n + 2 by omega,
    show n + 3 + 1 = n + 4 by omega, show n + 4 - 4 = n by omega,
    Nat.fibStep_two_left, ← Nat.tetranacci_def] at halt
  have hlhs :
      ∑ j ∈ Finset.Iic (n + 2), (-1 : ℤ) ^ j * ((tetra j : ℤ) - (fib j : ℤ)) =
        (∑ j ∈ Finset.Iic (n + 2), (-1 : ℤ) ^ j * (tetra j : ℤ)) -
          ∑ j ∈ Finset.Iic (n + 2), (-1 : ℤ) ^ j * (fib j : ℤ) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
  rw [hlhs, sum_alt_tetra (n + 2), sum_alt_fib (show 1 ≤ n + 2 by omega)] at halt
  simp only [show n + 2 - 1 = n + 1 by omega] at halt
  have hrec1 :
      (tetra (n + 5) : ℤ) =
        (tetra (n + 4) : ℤ) + (tetra (n + 3) : ℤ) +
          (tetra (n + 2) : ℤ) + (tetra (n + 1) : ℤ) := by
    exact_mod_cast Nat.tetranacci_add_four (n + 1)
  have hrec2 :
      (tetra (n + 4) : ℤ) =
        (tetra (n + 3) : ℤ) + (tetra (n + 2) : ℤ) +
          (tetra (n + 1) : ℤ) + (tetra n : ℤ) := by
    exact_mod_cast Nat.tetranacci_add_four n
  have hrec3 :
      (tetra (n + 3) : ℤ) =
        (tetra (n + 2) : ℤ) + (tetra (n + 1) : ℤ) +
          (tetra n : ℤ) + (tetra (n - 1) : ℤ) := by
    rcases n with _ | k
    · rw [tetra_three]; simp
    · have hnat := Nat.tetranacci_add_four k
      simp only [show k + 4 = k + 1 + 3 by omega, show k + 3 = k + 1 + 2 by omega,
        show k + 2 = k + 1 + 1 by omega, show k + 1 - 1 = k by omega] at hnat ⊢
      exact_mod_cast hnat
  have hpow : (-1 : ℤ) ^ (n + 4) = (-1 : ℤ) ^ (n + 2) := by
    rw [show n + 4 = (n + 2) + 2 by omega, pow_add]; norm_num
  have hsq : (-1 : ℤ) ^ (n + 2) * (-1 : ℤ) ^ (n + 2) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨n + 2, rfl⟩
  have hrefl :
      ∑ j ∈ Finset.Iic n, (tetra j : ℤ) * (fib (n - j) : ℤ) =
        ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (tetra (n - j) : ℤ) := by
    rw [← sum_Iic_reflect (fun j ↦ (tetra j : ℤ) * (fib (n - j) : ℤ)) n]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Iic] at hj
    rw [show n - (n - j) = j by omega]; ring
  rw [hrefl, hpow] at halt
  have hmul := congrArg (fun x : ℤ ↦ (-1 : ℤ) ^ (n + 2) * x) halt
  calc
    ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (tetra (n - j) : ℤ)
      = ((-1 : ℤ) ^ (n + 2) * (-1 : ℤ) ^ (n + 2)) *
          ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (tetra (n - j) : ℤ) := by rw [hsq, one_mul]
    _ = (-1 : ℤ) ^ (n + 2) *
          ((-1 : ℤ) ^ (n + 2) * ∑ j ∈ Finset.Iic n, (fib j : ℤ) * (tetra (n - j) : ℤ)) := by
        ring
    _ = (-1 : ℤ) ^ (n + 2) *
          (((-1 : ℤ) ^ (n + 2) *
            ((tetra (n + 5) : ℤ) - 2 * (tetra (n + 4) : ℤ) +
              (tetra (n + 3) : ℤ) - (tetra (n + 2) : ℤ)) - 1) -
            ((-1 : ℤ) ^ (n + 2) * (fib (n + 1) : ℤ) - 1)) := hmul.symm
    _ = ((-1 : ℤ) ^ (n + 2) * (-1 : ℤ) ^ (n + 2)) *
          ((tetra (n + 5) : ℤ) - 2 * (tetra (n + 4) : ℤ) +
            (tetra (n + 3) : ℤ) - (tetra (n + 2) : ℤ) - (fib (n + 1) : ℤ)) := by ring
    _ = (tetra (n + 1) : ℤ) + (tetra (n - 1) : ℤ) - (fib (n + 1) : ℤ) := by
        rw [hsq]; linarith

/-- Odd-step alternating convolution identity (Theorem `alternating_thm2`,
`\eqref{alternating_conv2}`, lines 607--613): for `1 ≤ m` and `2 * m ≤ n`,
`∑_{j=0}^{n-1} (-1)^{j+1} (F_j^{(2m+1)} - F_j^{(2m-1)}) =
  (-1)^n ∑_{j=0}^{n-2m} F_j^{(2m+1)} F_{n-2m-j}^{(2m-1)}`. -/
theorem alternating_thm2 {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m ≤ n) :
    ∑ j ∈ Finset.Iic (n - 1), (-1 : ℤ) ^ (j + 1) *
        ((fibStep (2 * m + 1) j : ℤ) - (fibStep (2 * m - 1) j : ℤ)) =
      (-1 : ℤ) ^ n *
        ∑ j ∈ Finset.Iic (n - 2 * m),
          (fibStep (2 * m + 1) j : ℤ) * (fibStep (2 * m - 1) (n - 2 * m - j) : ℤ) := by
  have hgf := congrArg (coeff n) (alternating_odd_genSeries hm)
  rw [mul_assoc, coeff_mul_eq_sum_Iic,
    coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ by omega), coeff_mul_eq_sum_Iic] at hgf
  simp only [map_sub, coeff_rescale, PowerSeries.coeff_fibStepGenSeries] at hgf
  have hlhs :
      ∑ j ∈ Finset.Iic n,
          ((-1 : ℤ) ^ j * (fibStep (2 * m - 1) j : ℤ) -
            (-1 : ℤ) ^ j * (fibStep (2 * m + 1) j : ℤ)) *
            (fibStep 1 (n - j) : ℤ) =
        ∑ j ∈ Finset.Iic (n - 1), (-1 : ℤ) ^ (j + 1) *
          ((fibStep (2 * m + 1) j : ℤ) - (fibStep (2 * m - 1) j : ℤ)) := by
    have h1 := sum_Iic_mul_fibStep_one
      (fun j ↦ (-1 : ℤ) ^ (j + 1) *
        ((fibStep (2 * m + 1) j : ℤ) - (fibStep (2 * m - 1) j : ℤ)))
      (by simp) n
    rw [← h1]; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
  have hrhs :
      ∑ j ∈ Finset.Iic (n - 2 * m),
          ((-1 : ℤ) ^ j * (fibStep (2 * m - 1) j : ℤ)) *
            ((-1 : ℤ) ^ (n - 2 * m - j) * (fibStep (2 * m + 1) (n - 2 * m - j) : ℤ)) =
        (-1 : ℤ) ^ n *
          ∑ j ∈ Finset.Iic (n - 2 * m),
            (fibStep (2 * m + 1) j : ℤ) * (fibStep (2 * m - 1) (n - 2 * m - j) : ℤ) := by
    rw [← sum_Iic_reflect
      (fun j ↦ (fibStep (2 * m + 1) j : ℤ) * (fibStep (2 * m - 1) (n - 2 * m - j) : ℤ))
      (n - 2 * m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Iic] at hj
    have hsign : (-1 : ℤ) ^ j * (-1 : ℤ) ^ (n - 2 * m - j) = (-1 : ℤ) ^ n := by
      rw [← pow_add, show j + (n - 2 * m - j) = n - 2 * m by omega]
      have hev : (-1 : ℤ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, two_mul m⟩
      calc (-1 : ℤ) ^ (n - 2 * m) = (-1 : ℤ) ^ (n - 2 * m) * (-1 : ℤ) ^ (2 * m) := by
            rw [hev, mul_one]
        _ = (-1 : ℤ) ^ n := by rw [← pow_add, show n - 2 * m + 2 * m = n by omega]
    rw [show n - 2 * m - (n - 2 * m - j) = j by omega]
    calc ((-1 : ℤ) ^ j * (fibStep (2 * m - 1) j : ℤ)) *
          ((-1 : ℤ) ^ (n - 2 * m - j) * (fibStep (2 * m + 1) (n - 2 * m - j) : ℤ))
        = ((-1 : ℤ) ^ j * (-1 : ℤ) ^ (n - 2 * m - j)) *
            ((fibStep (2 * m + 1) (n - 2 * m - j) : ℤ) * (fibStep (2 * m - 1) j : ℤ)) := by ring
      _ = (-1 : ℤ) ^ n *
            ((fibStep (2 * m + 1) (n - 2 * m - j) : ℤ) * (fibStep (2 * m - 1) j : ℤ)) := by
          rw [hsign]
  rw [hlhs, hrhs] at hgf; exact hgf

/-- Alternating partial sum of Tribonacci numbers in `ℤ` (Corollary `cor1_alt_thm2`,
lines 627--632): for all `n : ℕ`,
`2 * ∑_{j=0}^n (-1)^j T_j = (-1)^n (T_{n+1} - T_{n-1}) - 1`. -/
theorem cor1_alt_thm2 (n : ℕ) :
    2 * ∑ j ∈ Finset.Iic n, (-1 : ℤ) ^ j * (trib j : ℤ) =
      (-1 : ℤ) ^ n * ((trib (n + 1) : ℤ) - (trib (n - 1) : ℤ)) - 1 := by
  rcases n with _ | k
  · rw [sum_Iic_zero]; simp
  · have halt := alternating_thm2 (m := 1) (n := k + 2) (le_refl 1) (by omega)
    simp only [show 2 * 1 + 1 = 3 by omega, show 2 * 1 - 1 = 1 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 * 1 = k by omega,
      ← trib_def] at halt
    have hlhs :
        ∑ j ∈ Finset.Iic (k + 1), (-1 : ℤ) ^ (j + 1) * ((trib j : ℤ) - (fibStep 1 j : ℤ)) =
          -(∑ j ∈ Finset.Iic (k + 1), (-1 : ℤ) ^ j * (trib j : ℤ)) +
            ∑ j ∈ Finset.Iic (k + 1), (-1 : ℤ) ^ j * (fibStep 1 j : ℤ) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ]; ring
    have hrhs :
        ∑ j ∈ Finset.Iic k, (trib j : ℤ) * (fibStep 1 (k - j) : ℤ) =
          ∑ j ∈ Finset.Iic (k - 1), (trib j : ℤ) := by
      have h := sum_Iic_mul_fibStep_one (fun j ↦ (trib j : ℤ)) (by simp) k
      simpa only [mul_comm] using h
    rw [hlhs, hrhs] at halt
    have hmul2 := congrArg (fun x : ℤ ↦ 2 * x) halt
    rw [mul_add, two_mul_sum_alt_fibStep_one (k + 1)] at hmul2
    have h2t :
        2 * ∑ j ∈ Finset.Iic (k - 1), (trib j : ℤ) =
          (trib (k + 2) : ℤ) - (trib k : ℤ) - 1 := by
      rcases k with _ | r
      · rw [sum_Iic_zero]; simp
      · have h := two_mul_sum_trib r
        simpa only [show r + 1 - 1 = r by omega, show r + 3 = r + 1 + 2 by omega] using h
    have hpow : (-1 : ℤ) ^ (k + 2) = -(-1 : ℤ) ^ (k + 1) := by rw [pow_succ]; ring
    rw [hpow] at hmul2
    have hexpand :
        2 * (-(-1 : ℤ) ^ (k + 1) * ∑ j ∈ Finset.Iic (k - 1), (trib j : ℤ)) =
          -(-1 : ℤ) ^ (k + 1) * (2 * ∑ j ∈ Finset.Iic (k - 1), (trib j : ℤ)) := by ring
    rw [hexpand, h2t] at hmul2
    simp only [show k + 1 + 1 = k + 2 by omega, Nat.add_sub_cancel]
    linarith

/-- Rational form of Corollary `cor1_alt_thm2` (lines 627--632): for all `n : ℕ`,
`∑_{j=0}^n (-1)^j T_j = ((-1)^n (T_{n+1} - T_{n-1}) - 1) / 2`. -/
theorem cor1_alt_thm2_rat (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (-1 : ℚ) ^ j * (trib j : ℚ) =
      ((-1 : ℚ) ^ n * ((trib (n + 1) : ℚ) - (trib (n - 1) : ℚ)) - 1) / 2 := by
  have h : (2 : ℚ) * ∑ j ∈ Finset.Iic n, (-1 : ℚ) ^ j * (trib j : ℚ) =
      (-1 : ℚ) ^ n * ((trib (n + 1) : ℚ) - (trib (n - 1) : ℚ)) - 1 := by
    exact_mod_cast cor1_alt_thm2 n
  linarith

/-- Alternating partial sum of Pentanacci numbers in `ℤ` (line 646): for all `n : ℕ`,
`2 * ∑_{j=0}^n (-1)^j P_j = (-1)^n (-P_{n+4} + 2 P_{n+3} - P_{n+2} + 2 P_{n+1} + P_n) - 1`. -/
theorem two_mul_sum_alt_penta :
    ∀ (n : ℕ),
      2 * ∑ j ∈ Finset.Iic n, (-1 : ℤ) ^ j * (penta j : ℤ) =
        (-1 : ℤ) ^ n * (-(penta (n + 4) : ℤ) + 2 * (penta (n + 3) : ℤ) -
          (penta (n + 2) : ℤ) + 2 * (penta (n + 1) : ℤ) + (penta n : ℤ)) - 1
  | 0 => by rw [sum_Iic_zero, penta_three, penta_four]; simp
  | k + 1 => by
    rw [sum_Iic_succ, mul_add, two_mul_sum_alt_penta k]
    have hrec :
        (penta (k + 5) : ℤ) =
          (penta (k + 4) : ℤ) + (penta (k + 3) : ℤ) +
            (penta (k + 2) : ℤ) + (penta (k + 1) : ℤ) + (penta k : ℤ) := by
      exact_mod_cast Nat.pentanacci_add_five k
    rw [hrec, pow_succ]; ring

/-- Pentanacci--Tribonacci convolution identity in `ℤ` (Corollary `cor2_alt_thm2`,
lines 637--642): for all `n : ℕ`,
`2 * ∑_{j=0}^n P_j T_{n-j} =
  -P_{n+7} + 2 P_{n+6} - P_{n+5} + 2 P_{n+4} + P_{n+3} - T_{n+4} + T_{n+2}`. -/
theorem cor2_alt_thm2 (n : ℕ) :
    2 * ∑ j ∈ Finset.Iic n, (penta j : ℤ) * (trib (n - j) : ℤ) =
      -(penta (n + 7) : ℤ) + 2 * (penta (n + 6) : ℤ) - (penta (n + 5) : ℤ) +
        2 * (penta (n + 4) : ℤ) + (penta (n + 3) : ℤ) -
        (trib (n + 4) : ℤ) + (trib (n + 2) : ℤ) := by
  have halt := alternating_thm2 (m := 2) (n := n + 4) (by omega) (by omega)
  simp only [show 2 * 2 + 1 = 5 by omega, show 2 * 2 - 1 = 3 by omega,
    show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 * 2 = n by omega,
    ← Nat.pentanacci_def, ← trib_def] at halt
  have hlhs :
      ∑ j ∈ Finset.Iic (n + 3), (-1 : ℤ) ^ (j + 1) * ((penta j : ℤ) - (trib j : ℤ)) =
        -(∑ j ∈ Finset.Iic (n + 3), (-1 : ℤ) ^ j * (penta j : ℤ)) +
          ∑ j ∈ Finset.Iic (n + 3), (-1 : ℤ) ^ j * (trib j : ℤ) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]; ring
  rw [hlhs] at halt
  have hmul2 := congrArg (fun x : ℤ ↦ 2 * x) halt
  have hp := two_mul_sum_alt_penta (n + 3)
  have ht := cor1_alt_thm2 (n + 3)
  simp only [show n + 3 + 4 = n + 7 by omega, show n + 3 + 3 = n + 6 by omega,
    show n + 3 + 2 = n + 5 by omega, show n + 3 + 1 = n + 4 by omega,
    show n + 3 - 1 = n + 2 by omega] at hp ht
  have hpow : (-1 : ℤ) ^ (n + 4) = -(-1 : ℤ) ^ (n + 3) := by rw [pow_succ]; ring
  have hsq : (-1 : ℤ) ^ (n + 3) * (-1 : ℤ) ^ (n + 3) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨n + 3, rfl⟩
  have hrew :
      2 * ((-1 : ℤ) ^ (n + 4) * ∑ j ∈ Finset.Iic n, (penta j : ℤ) * (trib (n - j) : ℤ)) =
        -(-1 : ℤ) ^ (n + 3) * (2 * ∑ j ∈ Finset.Iic n, (penta j : ℤ) * (trib (n - j) : ℤ)) := by
    rw [hpow]; ring
  rw [hrew] at hmul2
  have hstep :
      (-1 : ℤ) ^ (n + 3) * (2 * ∑ j ∈ Finset.Iic n, (penta j : ℤ) * (trib (n - j) : ℤ)) =
        (-1 : ℤ) ^ (n + 3) *
          (-(penta (n + 7) : ℤ) + 2 * (penta (n + 6) : ℤ) - (penta (n + 5) : ℤ) +
            2 * (penta (n + 4) : ℤ) + (penta (n + 3) : ℤ) -
            (trib (n + 4) : ℤ) + (trib (n + 2) : ℤ)) := by linarith
  have hfinal := congrArg (fun x : ℤ ↦ (-1 : ℤ) ^ (n + 3) * x) hstep
  calc
    2 * ∑ j ∈ Finset.Iic n, (penta j : ℤ) * (trib (n - j) : ℤ)
      = ((-1 : ℤ) ^ (n + 3) * (-1 : ℤ) ^ (n + 3)) *
          (2 * ∑ j ∈ Finset.Iic n, (penta j : ℤ) * (trib (n - j) : ℤ)) := by rw [hsq, one_mul]
    _ = (-1 : ℤ) ^ (n + 3) *
          ((-1 : ℤ) ^ (n + 3) * (2 * ∑ j ∈ Finset.Iic n, (penta j : ℤ) * (trib (n - j) : ℤ))) := by
        ring
    _ = (-1 : ℤ) ^ (n + 3) *
          ((-1 : ℤ) ^ (n + 3) *
            (-(penta (n + 7) : ℤ) + 2 * (penta (n + 6) : ℤ) - (penta (n + 5) : ℤ) +
              2 * (penta (n + 4) : ℤ) + (penta (n + 3) : ℤ) -
              (trib (n + 4) : ℤ) + (trib (n + 2) : ℤ))) := hfinal
    _ = ((-1 : ℤ) ^ (n + 3) * (-1 : ℤ) ^ (n + 3)) *
          (-(penta (n + 7) : ℤ) + 2 * (penta (n + 6) : ℤ) - (penta (n + 5) : ℤ) +
            2 * (penta (n + 4) : ℤ) + (penta (n + 3) : ℤ) -
            (trib (n + 4) : ℤ) + (trib (n + 2) : ℤ)) := by ring
    _ = -(penta (n + 7) : ℤ) + 2 * (penta (n + 6) : ℤ) - (penta (n + 5) : ℤ) +
          2 * (penta (n + 4) : ℤ) + (penta (n + 3) : ℤ) -
          (trib (n + 4) : ℤ) + (trib (n + 2) : ℤ) := by rw [hsq, one_mul]

/-- Rational form of Corollary `cor2_alt_thm2` (lines 637--642): for all `n : ℕ`,
`∑_{j=0}^n P_j T_{n-j} =
  (-P_{n+7} + 2 P_{n+6} - P_{n+5} + 2 P_{n+4} + P_{n+3} - T_{n+4} + T_{n+2}) / 2`. -/
theorem cor2_alt_thm2_rat (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (penta j : ℚ) * (trib (n - j) : ℚ) =
      (-(penta (n + 7) : ℚ) + 2 * (penta (n + 6) : ℚ) - (penta (n + 5) : ℚ) +
        2 * (penta (n + 4) : ℚ) + (penta (n + 3) : ℚ) -
        (trib (n + 4) : ℚ) + (trib (n + 2) : ℚ)) / 2 := by
  have h : (2 : ℚ) * ∑ j ∈ Finset.Iic n, (penta j : ℚ) * (trib (n - j) : ℚ) =
      -(penta (n + 7) : ℚ) + 2 * (penta (n + 6) : ℚ) - (penta (n + 5) : ℚ) +
        2 * (penta (n + 4) : ℚ) + (penta (n + 3) : ℚ) -
        (trib (n + 4) : ℚ) + (trib (n + 2) : ℚ) := by
    exact_mod_cast cor2_alt_thm2 n
  linarith

/-- Jacobsthal--Fibonacci $m$-step convolution identity (Theorem `Jacobsthal_thm`,
`\eqref{Jacob1}`, lines 654--660): for `3 ≤ m` and `2 ≤ n`,
`∑_{j=0}^n F_j^{(m)} F_{n-j}^{(m-2)} =
  J_{n-1} + ∑_{j=0}^{n-2} J_j (F_{n-j}^{(m-2)} - F_{n-2-j}^{(m)})`. -/
theorem jacobsthal_thm {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Iic n, (fibStep m j : ℤ) * (fibStep (m - 2) (n - j) : ℤ) =
      (jacobsthal (n - 1) : ℤ) +
        ∑ j ∈ Finset.Iic (n - 2), (jacobsthal j : ℤ) *
          ((fibStep (m - 2) (n - j) : ℤ) - (fibStep m (n - 2 - j) : ℤ)) := by
  have hgf := congrArg (coeff n) (jacobsthal_genSeries_rel hm)
  rw [mul_sub, map_sub, ← mul_assoc, mul_comm jacobsthalGen (X ^ 2), mul_assoc,
    coeff_mul_eq_sum_Iic, coeff_mul_eq_sum_Iic,
    coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ by omega), coeff_mul_eq_sum_Iic] at hgf
  simp only [PowerSeries.coeff_fibStepGenSeries, PowerSeries.coeff_jacobsthalGenSeries] at hgf
  have hsplit1 :
      ∑ j ∈ Finset.Iic n, (jacobsthal j : ℤ) * (fibStep (m - 2) (n - j) : ℤ) =
        (jacobsthal (n - 1) : ℤ) +
          ∑ j ∈ Finset.Iic (n - 2), (jacobsthal j : ℤ) * (fibStep (m - 2) (n - j) : ℤ) := by
    have hs1 : Finset.Iic n = insert n (Finset.Iic (n - 1)) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    have hs2 : Finset.Iic (n - 1) = insert (n - 1) (Finset.Iic (n - 2)) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [hs1, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega),
      hs2, Finset.sum_insert (by simp only [Finset.mem_Iic]; omega),
      Nat.sub_self, fibStep_zero_r, show n - (n - 1) = 1 by omega,
      fibStep_one_r (show 1 ≤ m - 2 by omega)]
    simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one]
  have hsplit2 :
      ∑ j ∈ Finset.Iic (n - 2), (jacobsthal j : ℤ) *
          ((fibStep (m - 2) (n - j) : ℤ) - (fibStep m (n - 2 - j) : ℤ)) =
        (∑ j ∈ Finset.Iic (n - 2), (jacobsthal j : ℤ) * (fibStep (m - 2) (n - j) : ℤ)) -
          ∑ j ∈ Finset.Iic (n - 2), (jacobsthal j : ℤ) * (fibStep m (n - 2 - j) : ℤ) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
  linarith

/-- Partial sum formula for Jacobsthal numbers (`2 \sum_{j=0}^n J_j = J_{n+2} - 1`, line 682). -/
theorem two_mul_sum_jacobsthal :
    ∀ (n : ℕ), 2 * ∑ j ∈ Finset.Iic n, (jacobsthal j : ℤ) = (jacobsthal (n + 2) : ℤ) - 1
  | 0 => by rw [sum_Iic_zero]; simp
  | k + 1 => by
    rw [sum_Iic_succ, mul_add, two_mul_sum_jacobsthal k]
    have hrec :
        (jacobsthal (k + 3) : ℤ) =
          (jacobsthal (k + 2) : ℤ) + 2 * (jacobsthal (k + 1) : ℤ) := by
      exact_mod_cast Nat.jacobsthal_add_two (k + 1)
    linarith

/-- Jacobsthal--Tribonacci convolution identity in `ℤ` (Corollary `J+T-Conv`, lines 673--678):
for all `n : ℕ`,
`2 * ∑_{j=0}^n J_j T_{n-j} = 2 J_{n+1} + (J_{n+2} - T_{n+3} - T_{n+1})`. -/
theorem conv_jacobsthal_trib (n : ℕ) :
    2 * ∑ j ∈ Finset.Iic n, (jacobsthal j : ℤ) * (trib (n - j) : ℤ) =
      2 * (jacobsthal (n + 1) : ℤ) +
        ((jacobsthal (n + 2) : ℤ) - (trib (n + 3) : ℤ) - (trib (n + 1) : ℤ)) := by
  have hj := jacobsthal_thm (m := 3) (n := n + 2) (le_refl 3) (by omega)
  simp only [show 3 - 2 = 1 by omega, show n + 2 - 1 = n + 1 by omega,
    show n + 2 - 2 = n by omega, ← trib_def] at hj
  have hlhs :
      ∑ j ∈ Finset.Iic (n + 2), (trib j : ℤ) * (fibStep 1 (n + 2 - j) : ℤ) =
        ∑ j ∈ Finset.Iic (n + 1), (trib j : ℤ) := by
    have h := sum_Iic_mul_fibStep_one (fun j ↦ (trib j : ℤ)) (by simp) (n + 2)
    simp only [show n + 2 - 1 = n + 1 by omega] at h
    simpa only [mul_comm] using h
  have hrhs :
      ∑ j ∈ Finset.Iic n, (jacobsthal j : ℤ) *
          ((fibStep 1 (n + 2 - j) : ℤ) - (trib (n - j) : ℤ)) =
        (∑ j ∈ Finset.Iic n, (jacobsthal j : ℤ)) -
          ∑ j ∈ Finset.Iic n, (jacobsthal j : ℤ) * (trib (n - j) : ℤ) := by
    have h1 : ∀ j ∈ Finset.Iic n, (fibStep 1 (n + 2 - j) : ℤ) = 1 := by
      intro j hj; simp only [Finset.mem_Iic] at hj
      rw [fibStep_one_eq (by omega), Nat.cast_one]
    calc
      ∑ j ∈ Finset.Iic n, (jacobsthal j : ℤ) *
          ((fibStep 1 (n + 2 - j) : ℤ) - (trib (n - j) : ℤ))
        = ∑ j ∈ Finset.Iic n, (jacobsthal j : ℤ) * (1 - (trib (n - j) : ℤ)) := by
            refine Finset.sum_congr rfl fun j hj ↦ by rw [h1 j hj]
      _ = (∑ j ∈ Finset.Iic n, (jacobsthal j : ℤ)) -
            ∑ j ∈ Finset.Iic n, (jacobsthal j : ℤ) * (trib (n - j) : ℤ) := by
            simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib]
  rw [hlhs, hrhs] at hj
  have h2t := two_mul_sum_trib (n + 1)
  have h2j := two_mul_sum_jacobsthal n
  have hrec :
      (trib (n + 4) : ℤ) =
        (trib (n + 3) : ℤ) + (trib (n + 2) : ℤ) + (trib (n + 1) : ℤ) := by
    exact_mod_cast trib_add_three (n + 1)
  rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 1 = n + 2 by omega] at h2t
  linarith

/-- Rational form of Corollary `J+T-Conv` (lines 673--678): for all `n : ℕ`,
`∑_{j=0}^n J_j T_{n-j} = J_{n+1} + (J_{n+2} - T_{n+3} - T_{n+1}) / 2`. -/
theorem conv_jacobsthal_trib_rat (n : ℕ) :
    ∑ j ∈ Finset.Iic n, (jacobsthal j : ℚ) * (trib (n - j) : ℚ) =
      (jacobsthal (n + 1) : ℚ) +
        ((jacobsthal (n + 2) : ℚ) - (trib (n + 3) : ℚ) - (trib (n + 1) : ℚ)) / 2 := by
  have h : (2 : ℚ) * ∑ j ∈ Finset.Iic n, (jacobsthal j : ℚ) * (trib (n - j) : ℚ) =
      2 * (jacobsthal (n + 1) : ℚ) +
        ((jacobsthal (n + 2) : ℚ) - (trib (n + 3) : ℚ) - (trib (n + 1) : ℚ)) := by
    exact_mod_cast conv_jacobsthal_trib n
  linarith

end Papers.arxiv_2403_19701
