module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Simple error bounds for an
   asymptotic expansion of the partition function", arXiv:2402.07115,
   https://arxiv.org/abs/2402.07115, DOI: https://doi.org/10.1007/s11139-024-00958-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07115.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2402_07115.CoefficientAsymptotics
import Papers.arxiv_2402_07115.GeneratingFunction
import Papers.arxiv_2402_07115.RademacherBound

/-!
# Main Remainder Bounds and Asymptotics for the Partition Function

This module establishes the main remainder bounds for O'Sullivan's asymptotic expansion of the
integer partition function $p(n)$, the Hardy--Ramanujan asymptotic equivalence, and the
$\mathcal{O}(n^{-N/2})$ decay of the truncated remainders $R_N(n)$.

## Main declarations

* `Papers.arxiv_2402_07115.abs_remainderRHat_le`: uniform exponential bound on the full-series
  remainder $\widehat{R}(n)$ for all $n \ge 1$.
* `Papers.arxiv_2402_07115.exists_theta_remainderR`: alternating-series remainder representation
  for the infinite asymptotic tail and $R_N(n)$ (`\eqref{eq9}`).
* `Papers.arxiv_2402_07115.remainderR_two_mul_bounds`,
  `Papers.arxiv_2402_07115.remainderR_two_mul_add_one_bounds`: sharp upper and lower bounds on
  $R_{2N}(n)$ and $R_{2N+1}(n)$ in terms of the first omitted coefficient.
* `Papers.arxiv_2402_07115.remainderR_two_mul_bounds_explicit`,
  `Papers.arxiv_2402_07115.remainderR_two_mul_add_one_bounds_explicit`: explicit upper and lower
  bounds on $R_{2N}(n)$ and $R_{2N+1}(n)$ without evaluating $c_{2N}$ or $c_{2N+1}$.
* `Papers.arxiv_2402_07115.remainderR_two_mul_bounds_of_nuExtended_le`,
  `Papers.arxiv_2402_07115.remainderR_two_mul_add_one_bounds_of_nuExtended_le`,
  `Papers.arxiv_2402_07115.remainderR_two_mul_bounds_of_nu_le`,
  `Papers.arxiv_2402_07115.remainderR_two_mul_add_one_bounds_of_nu_le`: purely algebraic-order
  bounds on $R_{2N}(n)$ and $R_{2N+1}(n)$ above the threshold $\nu_N(C)$ (both in
  domain-guarded form and unconditionally via `nuExtended`).
* `Papers.arxiv_2402_07115.neg_exp_neg_one_le_nuArg_four`, `Papers.arxiv_2402_07115.nu_four_eq`,
  `Papers.arxiv_2402_07115.remainderR_four_bounds_of_le`: evaluation $\nu_4(3.474) = 116$ and
  numerical bounds for $R_4(n)$ when $n \ge 116$.
* `Papers.arxiv_2402_07115.isEquivalent_card_partition`,
  `Papers.arxiv_2402_07115.remainderR_isBigO`:
  Hardy--Ramanujan asymptotic formula `\eqref{eq1}` and $R_N(n) = \mathcal{O}(n^{-N/2})$
  justification for `\eqref{eq4}`.

## Source correspondence

* `main.tex` (arXiv:2402.07115):
  - `\eqref{eq1}` (line 42): `Papers.arxiv_2402_07115.isEquivalent_card_partition`.
  - `\eqref{eq4}` (line 56): `Papers.arxiv_2402_07115.remainderR_isBigO`.
  - `\label{lemma3}` (lines 176--186): `Papers.arxiv_2402_07115.abs_remainderRHat_le`.
  - `\eqref{eq9}` (lines 238--243): `Papers.arxiv_2402_07115.exists_theta_remainderR`.
  - `\label{thm1}` (lines 72--81): `Papers.arxiv_2402_07115.remainderR_two_mul_bounds`,
    `Papers.arxiv_2402_07115.remainderR_two_mul_add_one_bounds`.
  - `\label{thm2}` (lines 85--94): `Papers.arxiv_2402_07115.remainderR_two_mul_bounds_explicit`,
    `Papers.arxiv_2402_07115.remainderR_two_mul_add_one_bounds_explicit`.
  - `\label{thm3}` (lines 116--126):
    `Papers.arxiv_2402_07115.remainderR_two_mul_bounds_of_nu_le`,
    `Papers.arxiv_2402_07115.remainderR_two_mul_add_one_bounds_of_nu_le`,
    `Papers.arxiv_2402_07115.remainderR_two_mul_bounds_of_nuExtended_le`,
    `Papers.arxiv_2402_07115.remainderR_two_mul_add_one_bounds_of_nuExtended_le`.
  - Remark corollary (lines 140--144): `Papers.arxiv_2402_07115.neg_exp_neg_one_le_nuArg_four`,
    `Papers.arxiv_2402_07115.nu_four_eq`,
    `Papers.arxiv_2402_07115.remainderR_four_bounds_of_le`.

## Formalization Notes

* For the threshold bounds, the real branch $W_{-1}$ requires `nuArg M C` to lie
  in $[-e^{-1}, 0)$. Both the domain-guarded statements assuming `-Real.exp (-1) ≤ nuArg M C` and
  unconditional statements using `nuExtended` are provided.
-/

public section

open Filter
open scoped Asymptotics Topology

namespace Papers.arxiv_2402_07115

/-! ### Private algebraic and alternating-series helpers -/

private lemma sqrt_24_mul_pow_two_mul (n N : ℕ) :
    (Real.sqrt (24 * (n : ℝ))) ^ (2 * N) = (Real.sqrt 24) ^ (2 * N) * (n : ℝ) ^ N := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.sqrt_mul (by norm_num), mul_pow, pow_mul (Real.sqrt (n : ℝ)) 2 N,
    Real.sq_sqrt hn_nn]

private lemma sqrt_24_mul_pow_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    (Real.sqrt (24 * (n : ℝ))) ^ (2 * N + 1) =
      (Real.sqrt 24) ^ (2 * N + 1) * (n : ℝ) ^ ((N : ℝ) + 1 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.sqrt_mul (by norm_num), mul_pow, pow_succ (Real.sqrt (n : ℝ)) (2 * N),
    pow_mul (Real.sqrt (n : ℝ)) 2 N, Real.sq_sqrt hn_pos.le, Real.rpow_add hn_pos,
    Real.rpow_natCast, Real.sqrt_eq_rpow (n : ℝ)]

private lemma alternating_tail_strict_bounds {a : ℕ → ℝ} (ha_anti : StrictAnti a)
    (hsum : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * a k) :
    0 < (∑' k : ℕ, (-1 : ℝ) ^ k * a k) ∧ (∑' k : ℕ, (-1 : ℝ) ^ k * a k) < a 0 := by
  have ht :
      Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * a i) Filter.atTop
        (𝓝 (∑' k : ℕ, (-1 : ℝ) ^ k * a k)) :=
    hsum.tendsto_sum_tsum_nat
  have hlo := ha_anti.antitone.alternating_series_le_tendsto ht 1
  have hhi := ha_anti.antitone.tendsto_le_alternating_series ht 1
  have h01 : a 1 < a 0 := ha_anti Nat.zero_lt_one
  have h12 : a 2 < a 1 := ha_anti (by omega : 1 < 2)
  have hlo_pos : 0 < ∑ i ∈ Finset.range (2 * 1), (-1 : ℝ) ^ i * a i := by
    simp only [Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, one_mul, pow_one, neg_one_mul]
    linarith
  have hhi_lt : ∑ i ∈ Finset.range (2 * 1 + 1), (-1 : ℝ) ^ i * a i < a 0 := by
    simp only [Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, one_mul, pow_one, neg_one_mul]
    norm_num
    linarith
  exact ⟨hlo_pos.trans_le hlo, hhi.trans_lt hhi_lt⟩

/-! ### Full-series remainder bound and alternating-series bounds -/

/-- Uniform exponential bound on the full-series remainder $\widehat{R}(n)$ for every positive
integer $n \ge 1$: $|\widehat{R}(n)| \le \exp(-\frac{\pi}{2}\sqrt{2n/3})$. -/
theorem abs_remainderRHat_le {n : ℕ} (hn : 1 ≤ n) :
    |remainderRHat n| ≤ Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
  have hlead : ∑' m : ℕ, coeffC m / (n : ℝ) ^ ((m : ℝ) / 2) = rademacherLead n := by
    rw [tsum_coeffC_div_rpow_eq hn, rademacherLead_def, mu_def]
  rw [remainderRHat_def, hlead]
  exact abs_leading_sub_rademacherLead_le hn

/-- Alternating-series representation of the infinite asymptotic tail and truncated remainder
$R_N(n)$ for all $N \in \mathbb{N}$ and $n \ge 1$: there exists $0 < \theta < 1$ such that both the
infinite series tail and $R_N(n) - \widehat{R}(n)$ equal $\theta c_N / n^{N/2}$. -/
theorem exists_theta_remainderR (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      (∑' m : ℕ, coeffC m / (n : ℝ) ^ ((m : ℝ) / 2) =
        (∑ m ∈ Finset.range N, coeffC m / (n : ℝ) ^ ((m : ℝ) / 2)) +
          θ * (coeffC N / (n : ℝ) ^ ((N : ℝ) / 2))) ∧
      remainderR N n = θ * (coeffC N / (n : ℝ) ^ ((N : ℝ) / 2)) + remainderRHat n := by
  have hsum := summable_coeffC_div_rpow hn
  have hsplit := hsum.sum_add_tsum_nat_add N
  have htail_sum :
      Summable fun k : ℕ ↦ coeffC (N + k) / (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2) := by
    have hs := (summable_nat_add_iff N).mpr hsum
    refine hs.congr fun k ↦ ?_
    rw [Nat.add_comm k N]
  let a : ℕ → ℝ := fun k ↦ |coeffC (N + k)| / (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ha_anti : StrictAnti a := by
    refine strictAnti_nat_of_succ_lt fun k ↦ ?_
    dsimp only [a]
    have hnum : |coeffC (N + (k + 1))| < |coeffC (N + k)| :=
      strictAnti_abs_coeffC (by omega : N + k < N + (k + 1))
    have hden_pos : 0 < (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2) := by positivity
    have hden_le :
        (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2) ≤ (n : ℝ) ^ (((N + (k + 1) : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
    calc
      |coeffC (N + (k + 1))| / (n : ℝ) ^ (((N + (k + 1) : ℕ) : ℝ) / 2)
        < |coeffC (N + k)| / (n : ℝ) ^ (((N + (k + 1) : ℕ) : ℝ) / 2) :=
          div_lt_div_of_pos_right hnum (by positivity)
      _ ≤ |coeffC (N + k)| / (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le
  have hterm_eq :
      ∀ k : ℕ, (-1 : ℝ) ^ k * a k =
        (-1 : ℝ) ^ N * (coeffC (N + k) / (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2)) := by
    intro k
    dsimp only [a]
    rw [abs_coeffC_eq, pow_add]
    have hsq : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℝ) ^ k * (((-1 : ℝ) ^ N * (-1 : ℝ) ^ k * coeffC (N + k)) /
          (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ N *
            (coeffC (N + k) / (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2)) := by ring
      _ = 1 * (-1 : ℝ) ^ N * (coeffC (N + k) / (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2)) := by
          rw [← mul_pow]; norm_num
      _ = (-1 : ℝ) ^ N * (coeffC (N + k) / (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2)) := by ring
  have hsum_alt : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * a k := by
    simpa only [← hterm_eq] using htail_sum.mul_left ((-1 : ℝ) ^ N)
  have hbounds := alternating_tail_strict_bounds ha_anti hsum_alt
  set tail : ℝ := ∑' k : ℕ, coeffC (N + k) / (n : ℝ) ^ (((N + k : ℕ) : ℝ) / 2)
  have htsum_alt : ∑' k : ℕ, (-1 : ℝ) ^ k * a k = (-1 : ℝ) ^ N * tail := by
    simp_rw [hterm_eq]
    exact tsum_mul_left
  rw [htsum_alt] at hbounds
  have ha0_eq : a 0 = (-1 : ℝ) ^ N * (coeffC N / (n : ℝ) ^ ((N : ℝ) / 2)) := by
    dsimp only [a]
    rw [Nat.add_zero, abs_coeffC_eq]
    ring
  have ha0_pos : 0 < a 0 := by
    rw [ha0_eq, show (-1 : ℝ) ^ N * (coeffC N / (n : ℝ) ^ ((N : ℝ) / 2)) =
      ((-1 : ℝ) ^ N * coeffC N) / (n : ℝ) ^ ((N : ℝ) / 2) by ring]
    exact div_pos (neg_one_pow_mul_coeffC_pos N) (by positivity)
  have hcoeff_ne : coeffC N / (n : ℝ) ^ ((N : ℝ) / 2) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at ha0_eq
    linarith
  refine ⟨tail / (coeffC N / (n : ℝ) ^ ((N : ℝ) / 2)), ?_, ?_, ?_, ?_⟩
  · rw [show tail / (coeffC N / (n : ℝ) ^ ((N : ℝ) / 2)) =
        ((-1 : ℝ) ^ N * tail) / a 0 by
      rw [ha0_eq]
      have hneg_ne : (-1 : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hneg_ne, hcoeff_ne]]
    exact div_pos hbounds.1 ha0_pos
  · rw [show tail / (coeffC N / (n : ℝ) ^ ((N : ℝ) / 2)) =
        ((-1 : ℝ) ^ N * tail) / a 0 by
      rw [ha0_eq]
      have hneg_ne : (-1 : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hneg_ne, hcoeff_ne]]
    exact (div_lt_one ha0_pos).mpr hbounds.2
  · rw [div_mul_cancel₀ _ hcoeff_ne, ← hsplit]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [Nat.add_comm k N]
  · rw [div_mul_cancel₀ _ hcoeff_ne, remainderR_eq_remainderRHat_add_tsum hn hsum, add_comm]

/-- Sharp upper and lower bounds on the even-index remainder $R_{2N}(n)$ in terms of the first
omitted term $c_{2N} / n^N$, for all $N \in \mathbb{N}$ and $n \ge 1$. -/
theorem remainderR_two_mul_bounds (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    -Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) < remainderR (2 * N) n ∧
      remainderR (2 * N) n <
        coeffC (2 * N) / (n : ℝ) ^ N +
          Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
  obtain ⟨θ, hθ0, hθ1, _, hR⟩ := exists_theta_remainderR (2 * N) hn
  have hhat := abs_le.mp (abs_remainderRHat_le hn)
  have hpow : (n : ℝ) ^ (((2 * N : ℕ) : ℝ) / 2) = (n : ℝ) ^ N := by
    have hexp : ((2 * N : ℕ) : ℝ) / 2 = (N : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [hpow] at hR
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm_pos : 0 < coeffC (2 * N) / (n : ℝ) ^ N :=
    div_pos (coeffC_two_mul_pos N) (pow_pos hn_pos N)
  have hmul_lo : 0 < θ * (coeffC (2 * N) / (n : ℝ) ^ N) := mul_pos hθ0 hterm_pos
  have hmul_hi : θ * (coeffC (2 * N) / (n : ℝ) ^ N) < coeffC (2 * N) / (n : ℝ) ^ N := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hθ1 hterm_pos
  exact ⟨by linarith [hhat.1], by linarith [hhat.2]⟩

/-- Sharp upper and lower bounds on the odd-index remainder $R_{2N+1}(n)$ in terms of the first
omitted term $c_{2N+1} / n^{N+1/2}$, for all $N \in \mathbb{N}$ and $n \ge 1$. -/
theorem remainderR_two_mul_add_one_bounds (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    coeffC (2 * N + 1) / (n : ℝ) ^ ((N : ℝ) + 1 / 2) -
        Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) < remainderR (2 * N + 1) n ∧
      remainderR (2 * N + 1) n <
        Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
  obtain ⟨θ, hθ0, hθ1, _, hR⟩ := exists_theta_remainderR (2 * N + 1) hn
  have hhat := abs_le.mp (abs_remainderRHat_le hn)
  have hexp : ((2 * N + 1 : ℕ) : ℝ) / 2 = (N : ℝ) + 1 / 2 := by push_cast; ring
  rw [hexp] at hR
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm_neg : coeffC (2 * N + 1) / (n : ℝ) ^ ((N : ℝ) + 1 / 2) < 0 :=
    div_neg_of_neg_of_pos (coeffC_two_mul_add_one_neg N) (Real.rpow_pos_of_pos hn_pos _)
  have hmul_hi : θ * (coeffC (2 * N + 1) / (n : ℝ) ^ ((N : ℝ) + 1 / 2)) < 0 :=
    mul_neg_of_pos_of_neg hθ0 hterm_neg
  have hmul_lo :
      coeffC (2 * N + 1) / (n : ℝ) ^ ((N : ℝ) + 1 / 2) <
        θ * (coeffC (2 * N + 1) / (n : ℝ) ^ ((N : ℝ) + 1 / 2)) := by
    have hneg : 0 < -(coeffC (2 * N + 1) / (n : ℝ) ^ ((N : ℝ) + 1 / 2)) := neg_pos.mpr hterm_neg
    have hlt := mul_lt_mul_of_pos_right hθ1 hneg
    linarith
  exact ⟨by linarith [hhat.1], by linarith [hhat.2]⟩

/-! ### Explicit coefficient-free bounds -/

/-- Explicit upper and lower bounds on the even-index remainder $R_{2N}(n)$ for all
$N \in \mathbb{N}$ and $n \ge 1$. -/
theorem remainderR_two_mul_bounds_explicit (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    -Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) < remainderR (2 * N) n ∧
      remainderR (2 * N) n <
        (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
          (Real.sqrt (2 * (N : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N)) *
          Real.sqrt (1 + 1 / (4 * (N : ℝ) + 1)) +
          Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
  have hthm1 := remainderR_two_mul_bounds N hn
  have hcoeff := coeffC_two_mul_le N
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv :
      coeffC (2 * N) / (n : ℝ) ^ N ≤
        (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
          (Real.sqrt (2 * (N : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N)) *
          Real.sqrt (1 + 1 / (4 * (N : ℝ) + 1)) := by
    have h1 := div_le_div_of_nonneg_right hcoeff (pow_nonneg hn_pos.le N)
    refine h1.trans_eq ?_
    rw [sqrt_24_mul_pow_two_mul n N]
    ring
  exact ⟨hthm1.1, hthm1.2.trans_le (add_le_add hdiv le_rfl)⟩

/-- Explicit upper and lower bounds on the odd-index remainder $R_{2N+1}(n)$ for all
$N \in \mathbb{N}$ and $n \ge 1$. -/
theorem remainderR_two_mul_add_one_bounds_explicit (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    -(6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
        (Real.sqrt (2 * (N : ℝ) + 2) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N + 1)) *
        Real.sqrt (1 - 1 / (4 * (N : ℝ) + 5)) -
        Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) < remainderR (2 * N + 1) n ∧
      remainderR (2 * N + 1) n <
        Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) := by
  have hthm1 := remainderR_two_mul_add_one_bounds N hn
  have hcoeff := neg_le_coeffC_two_mul_add_one N
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv :
      -(6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
        (Real.sqrt (2 * (N : ℝ) + 2) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N + 1)) *
        Real.sqrt (1 - 1 / (4 * (N : ℝ) + 5)) ≤
        coeffC (2 * N + 1) / (n : ℝ) ^ ((N : ℝ) + 1 / 2) := by
    have h1 := div_le_div_of_nonneg_right hcoeff (Real.rpow_nonneg hn_pos.le ((N : ℝ) + 1 / 2))
    refine le_trans (le_of_eq ?_) h1
    rw [sqrt_24_mul_pow_two_mul_add_one hn N]
    ring
  exact ⟨(sub_le_sub_right hdiv _).trans_lt hthm1.1, hthm1.2⟩

/-! ### Threshold bounds in terms of `nuExtended` and `nu` -/

/-- Algebraic-order bounds on the even-index remainder $R_{2N}(n)$ for $N \ge 1$, $C > 0$, and
$n \ge \mathrm{nuExtended}\ (2N)\ C$. -/
theorem remainderR_two_mul_bounds_of_nuExtended_le {N n : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hn : nuExtended (2 * N) C ≤ n) :
    -C * (Real.sqrt (2 * (N : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N)) <
        remainderR (2 * N) n ∧
      remainderR (2 * N) n <
        (C + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
          Real.sqrt (1 + 1 / (4 * (N : ℝ) + 1))) *
          (Real.sqrt (2 * (N : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N)) := by
  have h2N : 1 ≤ 2 * N := by omega
  have hn1 : 1 ≤ n := (one_le_nuExtended h2N hC).trans hn
  have hexp := exp_neg_le_of_nuExtended_le h2N hC hn1 hn
  have hcast : ((2 * N : ℕ) : ℝ) + 1 = 2 * (N : ℝ) + 1 := by push_cast; ring
  rw [hcast, mul_div_assoc C] at hexp
  have hexpl := remainderR_two_mul_bounds_explicit N hn1
  exact ⟨by linarith [hexpl.1], by linarith [hexpl.2]⟩

/-- Algebraic-order bounds on the odd-index remainder $R_{2N+1}(n)$ for $N \in \mathbb{N}$,
$C > 0$, and $n \ge \mathrm{nuExtended}\ (2N+1)\ C$. -/
theorem remainderR_two_mul_add_one_bounds_of_nuExtended_le (N : ℕ) {n : ℕ} {C : ℝ} (hC : 0 < C)
    (hn : nuExtended (2 * N + 1) C ≤ n) :
    -(C + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
        Real.sqrt (1 - 1 / (4 * (N : ℝ) + 5))) *
        (Real.sqrt (2 * (N : ℝ) + 2) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N + 1)) <
        remainderR (2 * N + 1) n ∧
      remainderR (2 * N + 1) n <
        C * (Real.sqrt (2 * (N : ℝ) + 2) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N + 1)) := by
  have h2N1 : 1 ≤ 2 * N + 1 := by omega
  have hn1 : 1 ≤ n := (one_le_nuExtended h2N1 hC).trans hn
  have hexp := exp_neg_le_of_nuExtended_le h2N1 hC hn1 hn
  have hcast : ((2 * N + 1 : ℕ) : ℝ) + 1 = 2 * (N : ℝ) + 2 := by push_cast; ring
  rw [hcast, mul_div_assoc C] at hexp
  have hexpl := remainderR_two_mul_add_one_bounds_explicit N hn1
  exact ⟨by linarith [hexpl.1], by linarith [hexpl.2]⟩

/-- Algebraic-order bounds on the even-index remainder $R_{2N}(n)$ for $N \ge 1$, $C > 0$,
$-e^{-1} \le \mathrm{nuArg}\ (2N)\ C$, and $n \ge \nu_{2N}(C)$. -/
theorem remainderR_two_mul_bounds_of_nu_le {N n : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C)
    (hdom : -Real.exp (-1) ≤ nuArg (2 * N) C) (hn : nu (2 * N) C ≤ n) :
    -C * (Real.sqrt (2 * (N : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N)) <
        remainderR (2 * N) n ∧
      remainderR (2 * N) n <
        (C + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
          Real.sqrt (1 + 1 / (4 * (N : ℝ) + 1))) *
          (Real.sqrt (2 * (N : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N)) := by
  rw [← nuExtended_of_mem_dom hdom] at hn
  exact remainderR_two_mul_bounds_of_nuExtended_le hN hC hn

/-- Algebraic-order bounds on the odd-index remainder $R_{2N+1}(n)$ for $N \in \mathbb{N}$,
$C > 0$, $-e^{-1} \le \mathrm{nuArg}\ (2N+1)\ C$, and $n \ge \nu_{2N+1}(C)$. -/
theorem remainderR_two_mul_add_one_bounds_of_nu_le (N : ℕ) {n : ℕ} {C : ℝ} (hC : 0 < C)
    (hdom : -Real.exp (-1) ≤ nuArg (2 * N + 1) C) (hn : nu (2 * N + 1) C ≤ n) :
    -(C + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
        Real.sqrt (1 - 1 / (4 * (N : ℝ) + 5))) *
        (Real.sqrt (2 * (N : ℝ) + 2) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N + 1)) <
        remainderR (2 * N + 1) n ∧
      remainderR (2 * N + 1) n <
        C * (Real.sqrt (2 * (N : ℝ) + 2) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * N + 1)) := by
  rw [← nuExtended_of_mem_dom hdom] at hn
  exact remainderR_two_mul_add_one_bounds_of_nuExtended_le N hC hn

/-! ### Explicit evaluation at `N = 4`, `C = 3.474` and numerical bounds for `R_4(n)` -/

/-- Domain membership of the Lambert $W_{-1}$ argument at $N = 4$ and $C = 3.474$. -/
theorem neg_exp_neg_one_le_nuArg_four : -Real.exp (-1) ≤ nuArg 4 (3.474 : ℝ) := by
  rw [nuArg_ge_neg_exp_neg_one_iff (N := 4) (by omega) (by norm_num : (0 : ℝ) < 3.474)]
  have hsqrt5 : Real.sqrt ((4 : ℝ) + 1) ≤ (2.2361 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hexp : Real.exp 1 ≤ (2.7183 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hprod : Real.pi * Real.exp 1 ≤ (3.1416 : ℝ) * 2.7183 :=
    mul_le_mul hpi hexp (Real.exp_pos 1).le (by norm_num)
  have hden_pos : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
  have hratio : (5.6 : ℝ) ≤ 12 * (4 : ℝ) / (Real.pi * Real.exp 1) := by
    rw [le_div_iff₀ hden_pos]
    nlinarith
  calc
    (3.474 : ℝ) * Real.sqrt ((4 : ℝ) + 1) ≤ 3.474 * 2.2361 := by gcongr
    _ ≤ (5.6 : ℝ) ^ 4 := by norm_num
    _ ≤ (12 * (4 : ℝ) / (Real.pi * Real.exp 1)) ^ 4 := pow_le_pow_left₀ (by norm_num) hratio 4

private lemma nu_four_le_116 : nu 4 (3.474 : ℝ) ≤ 116 := by
  have hC : (0 : ℝ) < 3.474 := by norm_num
  have hdom := neg_exp_neg_one_le_nuArg_four
  have hpi_lo : (3.141592 : ℝ) ≤ Real.pi := Real.pi_gt_d6.le
  have hsq232 : (8.793937 : ℝ) ≤ Real.sqrt (2 * ((116 : ℕ) : ℝ) / 3) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hw1 : -(Real.pi / (2 * ((4 : ℕ) : ℝ))) * Real.sqrt (2 * ((116 : ℕ) : ℝ) / 3) ≤ -1 := by
    rw [show (2 * ((4 : ℕ) : ℝ)) = 8 by norm_num]
    have hprod : (3.141592 : ℝ) / 8 * 8.793937 ≤
        (Real.pi / 8) * Real.sqrt (2 * ((116 : ℕ) : ℝ) / 3) := by
      gcongr
    linarith
  refine nu_le_of_exp_neg_le (N := 4) (n := 116) (by omega) hC (by omega) hdom hw1 ?_
  have hsq5 : (2.236067 : ℝ) ≤ Real.sqrt ((4 : ℝ) + 1) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hpow24 : (Real.sqrt (24 * ((116 : ℕ) : ℝ))) ^ 4 = (24 * 116 : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hX_lo : (13 : ℝ) + 0.813481 ≤ (Real.pi / 2) * Real.sqrt (2 * ((116 : ℕ) : ℝ) / 3) := by
    have hmul : (3.141592 / 2 : ℝ) * 8.793937 ≤
        (Real.pi / 2) * Real.sqrt (2 * ((116 : ℕ) : ℝ) / 3) := by gcongr
    linarith
  have hexp13 : (2.7182818283 : ℝ) ^ 13 ≤ Real.exp (13 : ℝ) := by
    rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 13
  have hexp_rem :
      ∑ m ∈ Finset.range 7, (0.813481 : ℝ) ^ m / (Nat.factorial m : ℝ) ≤
        Real.exp (0.813481 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 7
  have hexp_lo :
      (2.7182818283 : ℝ) ^ 13 *
          ∑ m ∈ Finset.range 7, (0.813481 : ℝ) ^ m / (Nat.factorial m : ℝ) ≤
        Real.exp ((Real.pi / 2) * Real.sqrt (2 * ((116 : ℕ) : ℝ) / 3)) := by
    calc
      (2.7182818283 : ℝ) ^ 13 *
          ∑ m ∈ Finset.range 7, (0.813481 : ℝ) ^ m / (Nat.factorial m : ℝ)
        ≤ Real.exp (13 : ℝ) * Real.exp (0.813481 : ℝ) := by
          refine mul_le_mul hexp13 hexp_rem ?_ (Real.exp_pos _).le
          exact Finset.sum_nonneg fun _ _ ↦ by positivity
      _ = Real.exp ((13 : ℝ) + 0.813481) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((Real.pi / 2) * Real.sqrt (2 * ((116 : ℕ) : ℝ) / 3)) :=
          Real.exp_le_exp.mpr hX_lo
  have hnum_cmp :
      (24 * 116 : ℝ) ^ 2 ≤
        (3.474 * 2.236067) *
          ((2.7182818283 : ℝ) ^ 13 *
            ∑ m ∈ Finset.range 7, (0.813481 : ℝ) ^ m / (Nat.factorial m : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hmul_le :
      (24 * 116 : ℝ) ^ 2 ≤
        (3.474 * Real.sqrt ((4 : ℝ) + 1)) *
          Real.exp ((Real.pi / 2) * Real.sqrt (2 * ((116 : ℕ) : ℝ) / 3)) := by
    calc
      (24 * 116 : ℝ) ^ 2 ≤
          (3.474 * 2.236067) *
            ((2.7182818283 : ℝ) ^ 13 *
              ∑ m ∈ Finset.range 7, (0.813481 : ℝ) ^ m / (Nat.factorial m : ℝ)) := hnum_cmp
      _ ≤ (3.474 * Real.sqrt ((4 : ℝ) + 1)) *
            Real.exp ((Real.pi / 2) * Real.sqrt (2 * ((116 : ℕ) : ℝ) / 3)) := by gcongr
  rw [hpow24, neg_mul, Real.exp_neg, le_div_iff₀ (by norm_num),
    inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma lt_nu_four_115 : 115 < nu 4 (3.474 : ℝ) := by
  have hC : (0 : ℝ) < 3.474 := by norm_num
  have hdom := neg_exp_neg_one_le_nuArg_four
  refine lt_nu_of_lt_exp_neg (N := 4) (n := 115) (by omega) hC (by omega) hdom ?_
  have hpi_hi : Real.pi ≤ (3.141593 : ℝ) := Real.pi_lt_d6.le
  have hsq230 : Real.sqrt (2 * ((115 : ℕ) : ℝ) / 3) ≤ (8.756 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq5 : Real.sqrt ((4 : ℝ) + 1) ≤ (2.236068 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpow24 : (Real.sqrt (24 * ((115 : ℕ) : ℝ))) ^ 4 = (24 * 115 : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hY_hi : (Real.pi / 2) * Real.sqrt (2 * ((115 : ℕ) : ℝ) / 3) ≤ (13 : ℝ) + 0.754 := by
    have hmul : (Real.pi / 2) * Real.sqrt (2 * ((115 : ℕ) : ℝ) / 3) ≤
        (3.141593 / 2 : ℝ) * 8.756 := by gcongr
    linarith
  have hexp13 : Real.exp (13 : ℝ) ≤ (2.7182818286 : ℝ) ^ 13 := by
    rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 13
  have hexp_rem :
      Real.exp (0.754 : ℝ) ≤
        (∑ m ∈ Finset.range 2, (0.754 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
          (0.754 : ℝ) ^ 2 * (2 + 1) / ((Nat.factorial 2 : ℝ) * 2) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 2)
  have hexp_hi :
      Real.exp ((Real.pi / 2) * Real.sqrt (2 * ((115 : ℕ) : ℝ) / 3)) ≤
        (2.7182818286 : ℝ) ^ 13 *
          ((∑ m ∈ Finset.range 2, (0.754 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
            (0.754 : ℝ) ^ 2 * (2 + 1) / ((Nat.factorial 2 : ℝ) * 2)) := by
    calc
      Real.exp ((Real.pi / 2) * Real.sqrt (2 * ((115 : ℕ) : ℝ) / 3))
        ≤ Real.exp ((13 : ℝ) + 0.754) := Real.exp_le_exp.mpr hY_hi
      _ = Real.exp (13 : ℝ) * Real.exp (0.754 : ℝ) := Real.exp_add _ _
      _ ≤ (2.7182818286 : ℝ) ^ 13 *
            ((∑ m ∈ Finset.range 2, (0.754 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
              (0.754 : ℝ) ^ 2 * (2 + 1) / ((Nat.factorial 2 : ℝ) * 2)) :=
          mul_le_mul hexp13 hexp_rem (Real.exp_pos _).le (by positivity)
  have hnum_cmp :
      (3.474 * 2.236068) *
          ((2.7182818286 : ℝ) ^ 13 *
            ((∑ m ∈ Finset.range 2, (0.754 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
              (0.754 : ℝ) ^ 2 * (2 + 1) / ((Nat.factorial 2 : ℝ) * 2))) <
        (24 * 115 : ℝ) ^ 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hmul_lt :
      (3.474 * Real.sqrt ((4 : ℝ) + 1)) *
          Real.exp ((Real.pi / 2) * Real.sqrt (2 * ((115 : ℕ) : ℝ) / 3)) <
        (24 * 115 : ℝ) ^ 2 := by
    calc
      (3.474 * Real.sqrt ((4 : ℝ) + 1)) *
          Real.exp ((Real.pi / 2) * Real.sqrt (2 * ((115 : ℕ) : ℝ) / 3))
        ≤ (3.474 * 2.236068) *
            ((2.7182818286 : ℝ) ^ 13 *
              ((∑ m ∈ Finset.range 2, (0.754 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
                (0.754 : ℝ) ^ 2 * (2 + 1) / ((Nat.factorial 2 : ℝ) * 2))) := by
          gcongr
      _ < (24 * 115 : ℝ) ^ 2 := hnum_cmp
  rw [hpow24, neg_mul, Real.exp_neg, div_lt_iff₀ (by norm_num),
    lt_inv_mul_iff₀ (Real.exp_pos _)]
  linarith

/-- Exact value of the Lambert $W_{-1}$ threshold at $N = 4$ and $C = 3.474$: $\nu_4(3.474) = 116$.
-/
theorem nu_four_eq : nu 4 (3.474 : ℝ) = 116 := by
  have h1 := nu_four_le_116
  have h2 := lt_nu_four_115
  omega

/-- Numerical bounds $-\frac{0.0135}{n^2} < R_4(n) < \frac{0.017}{n^2}$ for all $n \ge 116$. -/
theorem remainderR_four_bounds_of_le {n : ℕ} (hn : 116 ≤ n) :
    -(0.0135 : ℝ) / (n : ℝ) ^ 2 < remainderR 4 n ∧
      remainderR 4 n < (0.017 : ℝ) / (n : ℝ) ^ 2 := by
  have hn_nu : nu (2 * 2) (3.474 : ℝ) ≤ n := by
    simpa only [show 2 * 2 = 4 by decide, nu_four_eq] using hn
  have hthm3 := remainderR_two_mul_bounds_of_nu_le (N := 2) (by omega)
    (by norm_num : (0 : ℝ) < 3.474) neg_exp_neg_one_le_nuArg_four hn_nu
  have h4 : 2 * 2 = 4 := by decide
  rw [h4] at hthm3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow4 : (Real.sqrt (24 * (n : ℝ))) ^ 4 = 576 * (n : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  have hsq5 : Real.sqrt (2 * ((2 : ℕ) : ℝ) + 1) ≤ (2.2361 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq2 : Real.sqrt 2 ≤ (1.4143 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq10 : Real.sqrt (1 + 1 / (4 * ((2 : ℕ) : ℝ) + 1)) ≤ (3.1623 / 3 : ℝ) := by
    rw [show 1 + 1 / (4 * ((2 : ℕ) : ℝ) + 1) = (10 : ℝ) / 9 by norm_num,
      Real.sqrt_div (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hpi32 : (5.5679 : ℝ) ≤ Real.pi ^ ((3 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have hsq_pi : (1.7724 : ℝ) ≤ Real.sqrt Real.pi :=
      Real.le_sqrt_of_sq_le (by linarith)
    calc
      (5.5679 : ℝ) ≤ 3.1415 * 1.7724 := by norm_num
      _ ≤ Real.pi * Real.sqrt Real.pi := mul_le_mul hpi_lo hsq_pi (by norm_num) Real.pi_pos.le
  have hexp_hi : Real.exp (Real.pi / 6) ≤ (1.693 : ℝ) := by
    have harg : Real.pi / 6 ≤ (0.5236 : ℝ) := by linarith
    have hb := Real.exp_bound' (x := (0.5236 : ℝ)) (by norm_num) (by norm_num) (by decide : 0 < 3)
    have hnum :
        (∑ m ∈ Finset.range 3, (0.5236 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
            (0.5236 : ℝ) ^ 3 * (3 + 1) / ((Nat.factorial 3 : ℝ) * 3) ≤
          1.693 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact (Real.exp_le_exp.mpr harg).trans (hb.trans hnum)
  have hsinh_hi : Real.sinh (Real.pi / 6) ≤ (0.5512 : ℝ) := by
    rw [Real.sinh_eq, Real.exp_neg]
    have hexp_pos : 0 < Real.exp (Real.pi / 6) := Real.exp_pos _
    have hinv_le : (1.693 : ℝ)⁻¹ ≤ (Real.exp (Real.pi / 6))⁻¹ :=
      inv_anti₀ hexp_pos hexp_hi
    linarith
  have hlo_const : (3.474 : ℝ) * Real.sqrt (2 * ((2 : ℕ) : ℝ) + 1) / 576 < 0.0135 := by
    calc
      (3.474 : ℝ) * Real.sqrt (2 * ((2 : ℕ) : ℝ) + 1) / 576
        ≤ 3.474 * 2.2361 / 576 := by gcongr
      _ < 0.0135 := by norm_num
  have hhi_const :
      (3.474 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
          Real.sqrt (1 + 1 / (4 * ((2 : ℕ) : ℝ) + 1))) *
        Real.sqrt (2 * ((2 : ℕ) : ℝ) + 1) / 576 < 0.017 := by
    have hfrac : 6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2) ≤ 6 * 1.4143 / 5.5679 :=
      div_le_div₀ (by positivity) (by gcongr) (by norm_num) hpi32
    have hsinh_nn : 0 ≤ Real.sinh (Real.pi / 6) :=
      Real.sinh_nonneg_iff.mpr (by positivity [Real.pi_pos])
    have hmul1 :
        (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) ≤
          (6 * 1.4143 / 5.5679) * 0.5512 :=
      mul_le_mul hfrac hsinh_hi hsinh_nn (by norm_num)
    have hmul2 :
        (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
            Real.sqrt (1 + 1 / (4 * ((2 : ℕ) : ℝ) + 1)) ≤
          (6 * 1.4143 / 5.5679) * 0.5512 * (3.1623 / 3) :=
      mul_le_mul hmul1 hsq10 (Real.sqrt_nonneg _) (by positivity)
    have hbig :
        ((3.474 : ℝ) + (6 * 1.4143 / 5.5679) * 0.5512 * (3.1623 / 3)) * 2.2361 / 576 < 0.017 := by
      norm_num
    have htot :
        (3.474 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
            Real.sqrt (1 + 1 / (4 * ((2 : ℕ) : ℝ) + 1))) *
          Real.sqrt (2 * ((2 : ℕ) : ℝ) + 1) / 576 ≤
        ((3.474 : ℝ) + (6 * 1.4143 / 5.5679) * 0.5512 * (3.1623 / 3)) * 2.2361 / 576 := by
      gcongr
    exact htot.trans_lt hbig
  have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hlo_eq :
      -(3.474 : ℝ) * (Real.sqrt (2 * ((2 : ℕ) : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ 4) =
        -((3.474 : ℝ) * Real.sqrt (2 * ((2 : ℕ) : ℝ) + 1) / 576) / (n : ℝ) ^ 2 := by
    rw [hpow4]
    ring
  have hhi_eq :
      (3.474 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
          Real.sqrt (1 + 1 / (4 * ((2 : ℕ) : ℝ) + 1))) *
        (Real.sqrt (2 * ((2 : ℕ) : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ 4) =
        ((3.474 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
            Real.sqrt (1 + 1 / (4 * ((2 : ℕ) : ℝ) + 1))) *
          Real.sqrt (2 * ((2 : ℕ) : ℝ) + 1) / 576) / (n : ℝ) ^ 2 := by
    rw [hpow4]
    ring
  constructor
  · have hlt :
        -(0.0135 : ℝ) / (n : ℝ) ^ 2 <
          -((3.474 : ℝ) * Real.sqrt (2 * ((2 : ℕ) : ℝ) + 1) / 576) / (n : ℝ) ^ 2 := by
      rw [neg_div, neg_div]
      exact neg_lt_neg (div_lt_div_of_pos_right hlo_const hn2_pos)
    linarith [hthm3.1, hlo_eq]
  · have hlt := div_lt_div_of_pos_right hhi_const hn2_pos
    rw [hhi_eq] at hthm3
    exact hthm3.2.trans hlt

/-! ### Asymptotic order of `R_N(n)` and Hardy--Ramanujan equivalence -/

/-- Asymptotic order $R_N(n) = \mathcal{O}(n^{-N/2})$ as $n \to \infty$ for every
$N \in \mathbb{N}$. -/
theorem remainderR_isBigO (N : ℕ) :
    (fun n : ℕ ↦ remainderR N n) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(N : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hbd := remainderR_two_mul_bounds 0 hn
    rw [Nat.mul_zero, pow_zero, coeffC_zero, div_one] at hbd
    have hexp_le : Real.exp (-(Real.pi / 2) * Real.sqrt (2 * (n : ℝ) / 3)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (Real.sqrt_nonneg _))
    have habs : |remainderR 0 n| ≤ 2 := abs_le.mpr ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
    simpa only [Real.norm_eq_abs, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
      abs_one, mul_one] using habs
  · have hC : (0 : ℝ) < 1 := zero_lt_one
    rcases Nat.even_or_odd N with ⟨K, rfl⟩ | ⟨K, rfl⟩
    · rw [← two_mul]
      have hK : 1 ≤ K := by omega
      set A : ℝ :=
        (1 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
            Real.sqrt (1 + 1 / (4 * (K : ℝ) + 1))) *
          Real.sqrt (2 * (K : ℝ) + 1) / (Real.sqrt 24) ^ (2 * K)
      refine Asymptotics.IsBigO.of_bound A ?_
      filter_upwards [eventually_ge_atTop (nuExtended (2 * K) 1)] with n hn
      have hn1 : 1 ≤ n := (one_le_nuExtended (by omega : 1 ≤ 2 * K) hC).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hbd := remainderR_two_mul_bounds_of_nuExtended_le hK hC hn
      have h1_le :
          (1 : ℝ) ≤ 1 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
            Real.sqrt (1 + 1 / (4 * (K : ℝ) + 1)) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have hsinh : 0 ≤ Real.sinh (Real.pi / 6) := Real.sinh_nonneg_iff.mpr (by positivity)
        have hnn : 0 ≤ (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
            Real.sqrt (1 + 1 / (4 * (K : ℝ) + 1)) := by positivity
        linarith
      have hpow_eq :
          (Real.sqrt (24 * (n : ℝ))) ^ (2 * K) =
            (Real.sqrt 24) ^ (2 * K) * ((n : ℝ) ^ (-((2 * K : ℕ) : ℝ) / 2))⁻¹ := by
        rw [sqrt_24_mul_pow_two_mul n K, neg_div, Real.rpow_neg hn_pos.le, inv_inv]
        congr 1
        have hexp : ((2 * K : ℕ) : ℝ) / 2 = (K : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast]
      have hfac_nn :
          0 ≤ Real.sqrt (2 * (K : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * K) := by
        positivity
      have hlo :
          -((1 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
                Real.sqrt (1 + 1 / (4 * (K : ℝ) + 1))) *
              (Real.sqrt (2 * (K : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * K))) ≤
            remainderR (2 * K) n := by
        have hm := mul_le_mul_of_nonneg_right h1_le hfac_nn
        linarith [hbd.1]
      have habs :
          |remainderR (2 * K) n| ≤
            A * |(n : ℝ) ^ (-((2 * K : ℕ) : ℝ) / 2)| := by
        rw [abs_of_pos (Real.rpow_pos_of_pos hn_pos _), abs_le]
        have hAe :
            A * (n : ℝ) ^ (-((2 * K : ℕ) : ℝ) / 2) =
              (1 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
                  Real.sqrt (1 + 1 / (4 * (K : ℝ) + 1))) *
                (Real.sqrt (2 * (K : ℝ) + 1) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * K)) := by
          dsimp only [A]
          rw [hpow_eq]
          have hsq24 : (Real.sqrt 24) ^ (2 * K) ≠ 0 := by positivity
          have hrp : (n : ℝ) ^ (-((2 * K : ℕ) : ℝ) / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos hn_pos _).ne'
          field_simp [hsq24, hrp]
        rw [hAe]
        exact ⟨hlo, hbd.2.le⟩
      simpa only [Real.norm_eq_abs] using habs
    · set A : ℝ :=
        (1 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
            Real.sqrt (1 - 1 / (4 * (K : ℝ) + 5))) *
          Real.sqrt (2 * (K : ℝ) + 2) / (Real.sqrt 24) ^ (2 * K + 1)
      refine Asymptotics.IsBigO.of_bound A ?_
      filter_upwards [eventually_ge_atTop (nuExtended (2 * K + 1) 1)] with n hn
      have hn1 : 1 ≤ n := (one_le_nuExtended (by omega : 1 ≤ 2 * K + 1) hC).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hbd := remainderR_two_mul_add_one_bounds_of_nuExtended_le K hC hn
      have h1_le :
          (1 : ℝ) ≤ 1 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
            Real.sqrt (1 - 1 / (4 * (K : ℝ) + 5)) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have hcosh : 0 < Real.cosh (Real.pi / 6) := Real.cosh_pos _
        have hnn : 0 ≤ (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
            Real.sqrt (1 - 1 / (4 * (K : ℝ) + 5)) := by positivity
        linarith
      have hpow_eq :
          (Real.sqrt (24 * (n : ℝ))) ^ (2 * K + 1) =
            (Real.sqrt 24) ^ (2 * K + 1) * ((n : ℝ) ^ (-((2 * K + 1 : ℕ) : ℝ) / 2))⁻¹ := by
        rw [sqrt_24_mul_pow_two_mul_add_one hn1 K, neg_div, Real.rpow_neg hn_pos.le, inv_inv]
        congr 2
        push_cast
        ring
      have hfac_nn :
          0 ≤ Real.sqrt (2 * (K : ℝ) + 2) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * K + 1) := by
        positivity
      have hhi :
          remainderR (2 * K + 1) n ≤
            (1 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
                Real.sqrt (1 - 1 / (4 * (K : ℝ) + 5))) *
              (Real.sqrt (2 * (K : ℝ) + 2) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * K + 1)) := by
        have hm := mul_le_mul_of_nonneg_right h1_le hfac_nn
        linarith [hbd.2]
      have habs :
          |remainderR (2 * K + 1) n| ≤
            A * |(n : ℝ) ^ (-((2 * K + 1 : ℕ) : ℝ) / 2)| := by
        rw [abs_of_pos (Real.rpow_pos_of_pos hn_pos _), abs_le]
        have hAe :
            A * (n : ℝ) ^ (-((2 * K + 1 : ℕ) : ℝ) / 2) =
              (1 + (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
                  Real.sqrt (1 - 1 / (4 * (K : ℝ) + 5))) *
                (Real.sqrt (2 * (K : ℝ) + 2) / (Real.sqrt (24 * (n : ℝ))) ^ (2 * K + 1)) := by
          dsimp only [A]
          rw [hpow_eq]
          have hsq24 : (Real.sqrt 24) ^ (2 * K + 1) ≠ 0 := by positivity
          have hrp : (n : ℝ) ^ (-((2 * K + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos hn_pos _).ne'
          field_simp [hsq24, hrp]
        rw [hAe]
        exact ⟨by linarith [hbd.1], hhi⟩
      simpa only [Real.norm_eq_abs] using habs

/-- **Hardy--Ramanujan asymptotic equivalence** for the integer partition function:
$p(n) \sim \frac{\exp(\pi \sqrt{2n/3})}{4\sqrt{3}\,n}$ as $n \to \infty$. -/
theorem isEquivalent_card_partition :
    (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / (4 * Real.sqrt 3 * (n : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((1 : ℕ) : ℝ) / 2)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div, Nat.cast_one] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hrem0 : Tendsto (fun n : ℕ ↦ remainderR 1 n) Filter.atTop (𝓝 0) :=
    (remainderR_isBigO 1).trans_tendsto hrpow
  have hlim : Tendsto (fun n : ℕ ↦ 1 + remainderR 1 n) Filter.atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hrem0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard := card_partition_eq_leading_mul_add_remainderR (N := 1) hn
  rw [Finset.sum_range_one, Nat.cast_zero, zero_div, Real.rpow_zero, coeffC_zero, div_one] at hcard
  have hL_ne :
      Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / (4 * Real.sqrt 3 * (n : ℝ)) ≠ 0 := by
    positivity
  rw [Pi.div_apply, hcard, mul_div_cancel_left₀ _ hL_ne]

end Papers.arxiv_2402_07115

end
