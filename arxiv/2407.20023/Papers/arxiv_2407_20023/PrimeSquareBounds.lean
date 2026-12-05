module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tingyu Tao, "Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
Zeta Function", arXiv:2407.20023 (v1), https://arxiv.org/abs/2407.20023v1. Original paper
copyright (c) 2024 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2407_20023/README.md. -/

public import Papers.arxiv_2407_20023.Parameters

import Papers.arxiv_2407_20023.HarperSetup
import PaperLib.NumberTheory.ZetaMoments.HarperMoments
import PaperLib.NumberTheory.ZetaMoments.CosineDiagonal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Prime-Square Coupled Harper Moment Bounds (Lemmas 3 and 4)

Proofs of the coupled prime and prime-square exponential moment bounds over the well-behaved set
$\mathcal{T}_{k, T}$ (`IsHarperLemma1Params`) and the exceptional sets $\mathcal{S}_{k, T}(j)$
($1 \le j < \mathcal{I}$, `IsHarperLemma2Params`), together with specializations to
$(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$, from Tingyu Tao, *Optimization of the Implicit
Constant for Upper Bounds for Moments of the Riemann Zeta Function* (`arXiv:2407.20023v1`), with
the repaired $2k$ multiplier on the prime-square sum and explicit $e^{O(k^3)}$ growth in $D_1(k)$
and $D_2(k)$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_20023`:
- `harper_lemma3_weighted_param`, `harper_lemma3_weighted`: weighted prime-square coupled bound
  over $\mathcal{T}_{k, T}$ for any `IsHarperLemma1Params c₁ c₂ c₃` and $0 \le k_w \le k$
  ($k \ge 1$).
- `harper_lemma3_param`, `harper_lemma3`: **Lemma 3** (repaired with the $2k$ multiplier on
  $\sum_{p \le \log T}$) over $\mathcal{T}_{k, T}$ with explicit bound
  $C_1 e^{k^3} T (\log T)^{k^2}$.
- `harper_lemma4_weighted_param`, `harper_lemma4_weighted`: weighted prime-square coupled bound
  over $\mathcal{S}_{k, T}(j)$ for any `IsHarperLemma2Params c₁ c₂ c₃`, $0 \le k_w \le k$
  ($k \ge 1$), and $1 \le j < \mathcal{I}$.
- `harper_lemma4_param`, `harper_lemma4`: **Lemma 4** (repaired with the $2k$ multiplier on
  $\sum_{p \le \log T}$) over $\mathcal{S}_{k, T}(j)$ with explicit bound
  $C_2 e^{k^3} \exp(-\beta_{j+1}^{-1} \log(1 / \beta_{j+1}) / c_4) T (\log T)^{k^2}$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.20023v1`):
- Lines 125–130: `harper_lemma3_param`, `harper_lemma3`,
  `harper_lemma3_weighted_param`, `harper_lemma3_weighted`.
- Lines 132–140: `harper_lemma4_param`, `harper_lemma4`,
  `harper_lemma4_weighted_param`, `harper_lemma4_weighted`.

## Formalization Notes

In `main.tex` (`arXiv:2407.20023v1`) lines 128 and 136, the
prime-square sum $\sum_{p \le \log T} \frac{1/2}{p^{1 + 2it}}$ omits the outer $2k\,\mathrm{Re}$
multiplier required by lines 72, 146, and 149; constructive counterexamples appear in `Errata.lean`
and `ErrataPartition.lean`. This module proves the repaired statements with $2k\,\mathrm{Re}$
applied to the combined sum.
-/

@[expose] public section

open MeasureTheory AnalyticNumberTheory Finset

namespace Papers.arxiv_2407_20023

/-! ### Prime-Square Cosine Rewrite, Truncation, and Diagonal Helpers -/

private lemma primeSquareSum_re_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k_w t : ℝ) :
    k_w * (∑ p ∈ P, ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re =
      ∑ p ∈ P, (k_w / (2 * (p : ℝ))) * Real.cos (2 * t * Real.log (p : ℝ)) := by
  rw [Complex.re_sum, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp_prime := hP p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hcpow : (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I) =
      (p : ℂ) * Complex.exp ((2 * t * Real.log (p : ℝ) : ℝ) * Complex.I) := by
    rw [Complex.cpow_add _ _ hp_ne, Complex.cpow_one, Complex.cpow_def_of_ne_zero hp_ne,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    congr 2; push_cast; ring
  have hdiv : ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I) =
      ((1 / (2 * (p : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-((2 * t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [hcpow, div_mul_eq_div_div, div_eq_mul_inv, ← Complex.exp_neg, neg_mul]
    congr 1; push_cast; ring
  rw [hdiv, Complex.re_ofReal_mul, show -((2 * t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I =
      ((-(2 * t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

private lemma sum_Icc_one_div_sq_le_one (N : ℕ) :
    ∑ n ∈ Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  have htele : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Icc 2 m, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ)) = 1 - (1 : ℝ) / (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp), ih]
      push_cast; ring
  have hterm : ∀ n ∈ Icc 2 N,
      (1 : ℝ) / (n : ℝ) ^ 2 ≤ (1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ) := fun n hn ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [div_sub_div _ _ hn1_pos.ne' hn_pos.ne', one_mul, mul_one,
      show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hn1_pos hn_pos) (by nlinarith)
  by_cases hN : 1 ≤ N
  · calc ∑ n ∈ Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Icc 2 N, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ)) := sum_le_sum hterm
      _ = 1 - (1 : ℝ) / (N : ℝ) := htele N hN
      _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) by positivity]
  · have hN0 : N = 0 := by omega
    subst hN0; simp

private lemma sum_primesBelow_one_div_sq_le_one (N : ℕ) :
    ∑ p ∈ Nat.primesBelow N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hsub : Nat.primesBelow N ⊆ Icc 2 N := fun p hp ↦ by
    have h := Nat.mem_primesBelow.mp hp
    exact mem_Icc.mpr ⟨h.2.two_le, h.1.le⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_Icc_one_div_sq_le_one N)

private lemma primeSquare_diag_le {k_w : ℝ} (hk_w0 : 0 ≤ k_w) (P U : Finset ℕ)
    (N : ℕ) (hP_eq : P = Nat.primesBelow N)
    {a : ℕ → ℝ} (ha : ∀ p ∈ P, 0 ≤ a p ∧ a p ≤ k_w / Real.sqrt (p : ℝ)) :
    Real.exp (∑ p ∈ P, ((if p ∈ U then a p ^ 2 else 0) * (k_w / (2 * (p : ℝ))) +
        (k_w / (2 * (p : ℝ))) ^ 2)) ≤ Real.exp 1 * Real.exp (k_w ^ 3) := by
  have hterm : ∀ p ∈ P, ((if p ∈ U then a p ^ 2 else 0) * (k_w / (2 * (p : ℝ))) +
      (k_w / (2 * (p : ℝ))) ^ 2) ≤ (k_w ^ 3 + 1) * ((1 : ℝ) / (p : ℝ) ^ 2) := fun p hp ↦ by
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp (hP_eq ▸ hp)).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have ha_le : (if p ∈ U then a p ^ 2 else 0) ≤ k_w ^ 2 / (p : ℝ) := by
      split_ifs
      · have hsq := pow_le_pow_left₀ (ha p hp).1 (ha p hp).2 2
        rwa [div_pow, Real.sq_sqrt hp_pos.le] at hsq
      · positivity
    have hpoly : k_w ^ 3 / 2 + k_w ^ 2 / 4 ≤ k_w ^ 3 + 1 := by
      by_cases h2 : k_w ≤ 2
      · nlinarith [pow_nonneg hk_w0 3]
      · nlinarith
    calc (if p ∈ U then a p ^ 2 else 0) * (k_w / (2 * (p : ℝ))) + (k_w / (2 * (p : ℝ))) ^ 2
        ≤ (k_w ^ 2 / (p : ℝ)) * (k_w / (2 * (p : ℝ))) + (k_w / (2 * (p : ℝ))) ^ 2 := by gcongr
      _ = (k_w ^ 3 / 2 + k_w ^ 2 / 4) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
            field_simp [hp_pos.ne']; ring
      _ ≤ (k_w ^ 3 + 1) * ((1 : ℝ) / (p : ℝ) ^ 2) := by gcongr
  have hsum_le : ∑ p ∈ P, ((if p ∈ U then a p ^ 2 else 0) * (k_w / (2 * (p : ℝ))) +
        (k_w / (2 * (p : ℝ))) ^ 2) ≤ 1 + k_w ^ 3 := by
    calc ∑ p ∈ P, _ ≤ ∑ p ∈ P, (k_w ^ 3 + 1) * ((1 : ℝ) / (p : ℝ) ^ 2) := sum_le_sum hterm
      _ = (k_w ^ 3 + 1) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [← mul_sum]
      _ ≤ (k_w ^ 3 + 1) * 1 := by
            gcongr; rw [hP_eq]; exact sum_primesBelow_one_div_sq_le_one N
      _ = 1 + k_w ^ 3 := by ring
  exact (Real.exp_le_exp.mpr hsum_le).trans_eq (Real.exp_add 1 (k_w ^ 3))

private lemma primeSquare_truncExp_bound {k k_w T : ℝ} (hk : 1 ≤ k) (hk_w0 : 0 ≤ k_w)
    (hk_w : k_w ≤ k) (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T) (t : ℝ) :
    let P_sq := Nat.primesBelow (⌊Real.log T⌋₊ + 1)
    let R₀ := Nat.ceil (2 * k * Real.log (Real.log T))
    let b : ℕ → ℝ := fun p ↦ k_w / (2 * (p : ℝ))
    Real.exp (2 * k_w * (∑ p ∈ P_sq,
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
      2 * ‖truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2 := by
  intro P_sq R₀ b
  obtain ⟨_, _, hu_10_8, hlogT_exp8, _, _, _⟩ := harper_scale_setup hk hT_ge
  set u : ℝ := Real.log (Real.log T)
  have hu_pos : 0 < u := by linarith
  have hlogT_ge2 : 2 ≤ Real.log T :=
    (by linarith [Real.add_one_le_exp (10 ^ 8 : ℝ)] : (2 : ℝ) ≤ Real.exp (10 ^ 8 : ℝ)).trans
      hlogT_exp8
  have hsum_inv_le : ∑ p ∈ P_sq, (1 : ℝ) / (p : ℝ) ≤ u := by
    have hmert := sum_inv_primes_le hlogT_ge2
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have h15 : 15 / u ≤ 1 / 3 := by rw [div_le_iff₀ hu_pos]; linarith
    change ∑ p ∈ P_sq, (1 : ℝ) / (p : ℝ) ≤ u
    linarith [hmert, meisselMertensConstant_lt_two_thirds, hlogu, h15]
  have hP_prime : ∀ p ∈ P_sq, p.Prime := fun _ hp ↦ (Nat.mem_primesBelow.mp hp).2
  let S_real : ℝ := ∑ p ∈ P_sq, b p * Real.cos (2 * t * Real.log (p : ℝ))
  have hS_abs : |S_real| ≤ (R₀ : ℝ) / 4 := by
    have h1 : |S_real| ≤ ∑ p ∈ P_sq, |b p * Real.cos (2 * t * Real.log (p : ℝ))| :=
      abs_sum_le_sum_abs _ _
    have h2 : ∑ p ∈ P_sq, |b p * Real.cos (2 * t * Real.log (p : ℝ))| ≤
        (k_w / 2) * ∑ p ∈ P_sq, (1 : ℝ) / (p : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP_prime p hp).pos
      rw [abs_mul, abs_of_nonneg (show 0 ≤ b p by dsimp [b]; positivity)]
      calc b p * |Real.cos (2 * t * Real.log (p : ℝ))| ≤ b p * 1 := by
              gcongr; exact Real.abs_cos_le_one _
        _ = k_w / 2 * (1 / (p : ℝ)) := by dsimp [b]; ring
    have h3 : (k_w / 2) * u ≤ (R₀ : ℝ) / 4 := by
      have hceil : 2 * k * u ≤ (R₀ : ℝ) := Nat.le_ceil _
      nlinarith
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hsum_inv_le (by positivity)).trans h3))
  have hR₀_ge11 : 11 ≤ R₀ := by
    have h1 : ((11 : ℕ) : ℝ) ≤ 2 * k * u := by norm_num; nlinarith
    exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
  have htrunc := exp_two_mul_le_mul_norm_sq_truncExp_of_abs_le hR₀_ge11 hS_abs
  have hfac2 : 1 + 4 * (7 / 8 : ℝ) ^ R₀ ≤ 2 := by
    have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num) hR₀_ge11
    linarith [show (7 / 8 : ℝ) ^ 11 ≤ 1 / 4 by norm_num]
  have hcast : (S_real : ℂ) = ∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)) := by
    dsimp [S_real]; push_cast; rfl
  rw [mul_assoc, primeSquareSum_re_eq P_sq hP_prime k_w t]
  refine htrunc.trans ?_
  rw [hcast]
  exact mul_le_mul_of_nonneg_right hfac2 (sq_nonneg _)

private lemma primeSquare_sup_pow_le {k T : ℝ} (hk : 1 ≤ k)
    (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T) :
    (Nat.primesBelow (⌊Real.log T⌋₊ + 1)).sup id ^
        (2 * Nat.ceil (2 * k * Real.log (Real.log T))) ≤ Nat.ceil (T ^ (1 / 200 : ℝ)) := by
  obtain ⟨hT_gt_e, hloglog_ge, hu_10_8, hlogT_exp8, _, _, _⟩ := harper_scale_setup hk hT_ge
  have hT_pos : 0 < T := (Real.exp_pos 1).trans hT_gt_e
  have hlogT_pos : 0 < Real.log T := (Real.exp_pos _).trans_le hlogT_exp8
  set u : ℝ := Real.log (Real.log T)
  have hu_pos : 0 < u := by linarith
  set P_sq := Nat.primesBelow (⌊Real.log T⌋₊ + 1)
  set R₀ := Nat.ceil (2 * k * u)
  refine Nat.cast_le (α := ℝ).mp ?_
  have hsup_le : ((P_sq.sup id : ℕ) : ℝ) ≤ Real.log T := by
    by_cases hne : P_sq.Nonempty
    · obtain ⟨p, hp_mem, hp_sup⟩ := exists_mem_eq_sup _ hne id
      rw [hp_sup]
      exact (Nat.le_floor_iff hlogT_pos.le).mp
        (Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp_mem).1)
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp only [sup_empty, bot_eq_zero', Nat.cast_zero]; exact hlogT_pos.le
  have hR₀_le : (R₀ : ℝ) ≤ 3 * k * u := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * k * u)
    change (R₀ : ℝ) < 2 * k * u + 1 at hlt
    nlinarith
  have hk_le_u : 10000 * k ≤ u := by nlinarith
  have hexp_u_ge : u ^ 4 / 24 ≤ Real.log T := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 5
    have hterm : u ^ 4 / ((4 : ℕ).factorial : ℝ) ≤ ∑ i ∈ range 5, u ^ i / (i.factorial : ℝ) :=
      single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hu_pos.le i) (Nat.cast_nonneg _))
        (mem_range.mpr (by decide))
    norm_num [Nat.factorial] at hterm
    exact (hterm.trans hsum).trans_eq (Real.exp_log hlogT_pos)
  have hexp_bd : ((2 * R₀ : ℕ) : ℝ) * u ≤ (1 / 200 : ℝ) * Real.log T := by
    push_cast
    have h1 : 2 * (R₀ : ℝ) * u ≤ 6 * k * u ^ 2 := by nlinarith
    have h2 : 6 * k * u ^ 2 ≤ u ^ 3 / 1000 := by nlinarith [sq_nonneg u]
    have h3 : u ^ 3 / 1000 ≤ u ^ 4 / 4800 := by nlinarith [pow_nonneg hu_pos.le 3]
    linarith
  rw [Nat.cast_pow]
  calc ((P_sq.sup id : ℕ) : ℝ) ^ (2 * R₀) ≤ (Real.log T) ^ (2 * R₀) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hsup_le _
    _ = Real.exp (((2 * R₀ : ℕ) : ℝ) * u) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlogT_pos, mul_comm]
    _ ≤ Real.exp ((1 / 200 : ℝ) * Real.log T) := Real.exp_le_exp.mpr hexp_bd
    _ = T ^ (1 / 200 : ℝ) := by rw [Real.rpow_def_of_pos hT_pos, mul_comm]
    _ ≤ (Nat.ceil (T ^ (1 / 200 : ℝ)) : ℝ) := Nat.le_ceil _

private lemma continuous_truncExp_primeSquare (P : Finset ℕ) (R₀ : ℕ) (b : ℕ → ℝ) :
    Continuous (fun t : ℝ ↦
      ‖truncExp R₀ (∑ p ∈ P, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2) := by
  have harg : Continuous (fun t : ℝ ↦
      ∑ p ∈ P, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ))) :=
    continuous_finsetSum _ fun p _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))
  have hsum : (fun t : ℝ ↦
      truncExp R₀ (∑ p ∈ P, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))) =
      fun t : ℝ ↦ ∑ m ∈ range (R₀ + 1),
        (∑ p ∈ P, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ))) ^ m / (m.factorial : ℂ) := by
    ext t; rw [truncExp_def]
  have hcont : Continuous (fun t : ℝ ↦
      truncExp R₀ (∑ p ∈ P, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))) := by
    rw [hsum]; fun_prop
  exact (hcont.norm).pow 2

private lemma sum_range_eq_sum_Icc_sq (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, f (i + 1) = ∑ i ∈ Icc 1 n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
      ext x; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp), add_comm]

private lemma harper_sq_integrand_integrableOn_param (c₁ : ℝ) {k_w T : ℝ} (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦
      Real.exp (2 * k_w * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T n⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T n * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) * ((Real.log (T ^ harperBeta c₁ T n / (p : ℝ)) /
            Real.log (T ^ harperBeta c₁ T n) : ℝ) : ℂ)) +
        ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
          ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re))
      (Set.Icc T (2 * T)) := by
  have hsum1 : Continuous (fun t : ℝ ↦ ∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T n⌋₊ + 1),
      (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T n * Real.log T) : ℝ) : ℂ) +
        (t : ℂ) * Complex.I) * ((Real.log (T ^ harperBeta c₁ T n / (p : ℝ)) /
          Real.log (T ^ harperBeta c₁ T n) : ℝ) : ℂ)) := by
    refine continuous_finsetSum _ fun p hp ↦ ?_
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero
    have hexp : Continuous (fun t : ℝ ↦
        ((1 / 2 + 1 / (harperBeta c₁ T n * Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      fun_prop
    exact (continuous_const.div (hexp.const_cpow (Or.inl hp_ne))
      (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))).mul continuous_const
  have hsum2 : Continuous (fun t : ℝ ↦ ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
      ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)) := by
    refine continuous_finsetSum _ fun p hp ↦ ?_
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesBelow.mp hp).2.ne_zero
    have hexp : Continuous (fun t : ℝ ↦ (1 : ℂ) + 2 * (t : ℂ) * Complex.I) := by fun_prop
    exact continuous_const.div (hexp.const_cpow (Or.inl hp_ne))
      (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne))
  exact ((Real.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_re.comp (hsum1.add hsum2)))).continuousOn).integrableOn_Icc

/-! ### Lemma 3: Prime-Square Coupled Bound on $\mathcal{T}_{k, T}$ -/

/-- Parametric weighted prime-square coupled bound on $\mathcal{T}_{k, T}$ under
`IsHarperLemma1Params`, for any weight $0 \le k_w \le k$ ($k \ge 1$) and
$T \ge \exp(\exp((10000 k)^2))$. -/
theorem harper_lemma3_weighted_param {c₁ c₂ c₃ : ℝ} (hp : IsHarperLemma1Params c₁ c₂ c₃) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k k_w : ℝ, 1 ≤ k → 0 ≤ k_w → k_w ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        ∫ t in harperSetT c₁ c₂ c₃ k T,
          Real.exp (2 * k_w * ((∑ p ∈ Nat.primesBelow
            (⌊T ^ harperBeta c₁ T (harperIndex c₁ c₂ k T)⌋₊ + 1),
            (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T
              (harperIndex c₁ c₂ k T) * Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((Real.log (T ^ harperBeta c₁ T (harperIndex c₁ c₂ k T) / (p : ℝ)) /
                Real.log (T ^ harperBeta c₁ T (harperIndex c₁ c₂ k T)) : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
          C₁ * Real.exp (k_w ^ 3) * T * (Real.log T) ^ (k_w ^ 2) := by
  have hp' := hp
  obtain ⟨hc₁_gt1, hc₂_pos, hc₃_pos, _, _⟩ := hp'
  obtain ⟨C_trunc, hC_trunc_pos, htrunc⟩ := harper_prod_truncExp_bound_param hc₁_gt1 hc₃_pos
  refine ⟨2 * C_trunc * Real.exp 1 * (1 + 32 * Real.pi), by positivity,
    fun k k_w hk hk_w0 hk_w T hT_ge ↦ ?_⟩
  obtain ⟨hT_gt_e, _, _, hlogT_exp8, _, hT_pow_ge2⟩ := harper_scale_setup_param hc₁_gt1 hk hT_ge
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogT_pos : 0 < Real.log T := (Real.exp_pos _).trans_le hlogT_exp8
  set I : ℕ := harperIndex c₁ c₂ k T
  have hI1 : 1 ≤ I := one_le_harperIndex c₁ c₂ k T
  have hβI_le : harperBeta c₁ T I ≤ Real.exp (-1) := harperBeta_harperIndex_le_exp_neg_one hc₁_gt1
    hc₂_pos (mul_exp_neg_le_exp_neg_one_of_lemma1 hp) hk hT_ge
  have hβI_le1 : harperBeta c₁ T I ≤ 1 := hβI_le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  set n' : ℕ := harperTruncCutoff c₁ c₃ k T I
  have hn'_le : n' ≤ I := harperTruncCutoff_le c₁ c₃ k T I
  let r : ℕ → ℕ := fun i ↦ Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃))
  let a : ℕ → ℝ := fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T I then
      k_w * harperWeight (T ^ harperBeta c₁ T I) p / Real.sqrt (p : ℝ)
    else 0
  have ha_nn : ∀ p : ℕ, 0 ≤ a p := fun p ↦ by
    dsimp [a]; split_ifs with hp'
    · have hw := harperWeight_nonneg (by linarith [hT_pow_ge2 I hI1]) hp'.1 hp'.2; positivity
    · exact le_rfl
  set P_sq : Finset ℕ := Nat.primesBelow (⌊Real.log T⌋₊ + 1)
  have hP_prime : ∀ p ∈ P_sq, p.Prime := fun _ hp' ↦ (Nat.mem_primesBelow.mp hp').2
  set R₀ : ℕ := Nat.ceil (2 * k * Real.log (Real.log T))
  let b : ℕ → ℝ := fun p ↦ k_w / (2 * (p : ℝ))
  have hb_nn : ∀ p : ℕ, 0 ≤ b p := fun p ↦ by dsimp [b]; positivity
  let rhs : ℝ → ℝ := fun t ↦ (2 * C_trunc) *
      ((∏ i ∈ range n', ‖truncExp (r (i + 1))
        (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
        ‖truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2)
  have h_pt_le : ∀ t ∈ harperSetT c₁ c₂ c₃ k T,
      Real.exp (2 * k_w * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T I⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T I * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) * ((Real.log (T ^ harperBeta c₁ T I / (p : ℝ)) /
            Real.log (T ^ harperBeta c₁ T I) : ℝ) : ℂ)) +
        ∑ p ∈ P_sq, ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
        rhs t := fun t ht ↦ by
    rw [Complex.add_re, mul_add, Real.exp_add, ← sum_harperG_eq_primeSum hc₁_gt1 hT_gt_e I I t,
      Complex.re_sum]
    have h1 := htrunc hk hk_w0 hk_w hT_gt_e hβI_le1
      fun i hi ↦ (mem_harperSetT_iff.mp ht).2 i hi
    have h2 := primeSquare_truncExp_bound hk hk_w0 hk_w hT_ge t
    exact (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp [rhs]; ring)
  have hrhs_cont : Continuous rhs := continuous_const.mul
    ((continuous_finsetProd _ fun i _ ↦
        continuous_truncExp_cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) (r (i + 1)) a).mul
      (continuous_truncExp_primeSquare P_sq R₀ b))
  have hint_rhs_Icc : IntegrableOn rhs (Set.Icc T (2 * T)) :=
    hrhs_cont.continuousOn.integrableOn_Icc
  have hmono1 := setIntegral_mono_on
    ((harper_sq_integrand_integrableOn_param c₁ I).mono_set (harperSetT_subset_Icc c₁ c₂ c₃ k T))
    (hint_rhs_Icc.mono_set (harperSetT_subset_Icc c₁ c₂ c₃ k T))
    (measurableSet_harperSetT c₁ c₂ c₃ k T) h_pt_le
  have hmono2 := setIntegral_mono_set hint_rhs_Icc
    (Filter.Eventually.of_forall fun t ↦ by dsimp [rhs]; positivity)
    (Filter.Eventually.of_forall (harperSetT_subset_Icc c₁ c₂ c₃ k T))
  have hint_eq : ∫ t in Set.Icc T (2 * T), rhs t =
      (2 * C_trunc) * ∫ t in T..(2 * T),
        (∏ i ∈ range n', ‖truncExp (r (i + 1))
          (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
          ‖truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
    simp [rhs, intervalIntegral.integral_const_mul]
  set M : ℕ := Nat.ceil (T ^ (23 / 50 : ℝ))
  set M_sq : ℕ := Nat.ceil (T ^ (1 / 200 : ℝ))
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
  have hM_sq_pos : 0 < M_sq := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
  have hM_fac_le : T + 2 * Real.pi * ((M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2) ≤ (1 + 32 * Real.pi) * T := by
    have hM_le := harper_ceil_rpow_le hT_gt1 (by norm_num : (0 : ℝ) ≤ 23 / 50)
    have hMs_le := harper_ceil_rpow_le hT_gt1 (by norm_num : (0 : ℝ) ≤ 1 / 200)
    have hM2 : (M : ℝ) ^ 2 ≤ 4 * T ^ (23 / 25 : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
      rw [mul_pow, ← Real.rpow_natCast (T ^ (23 / 50 : ℝ)) 2, ← Real.rpow_mul hT_pos.le] at h1
      norm_num at h1; exact h1
    have hMs2 : (M_sq : ℝ) ^ 2 ≤ 4 * T ^ (1 / 100 : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg M_sq) hMs_le 2
      rw [mul_pow, ← Real.rpow_natCast (T ^ (1 / 200 : ℝ)) 2, ← Real.rpow_mul hT_pos.le] at h1
      norm_num at h1; exact h1
    have hT_le : T ^ (23 / 25 : ℝ) * T ^ (1 / 100 : ℝ) ≤ T := by
      rw [← Real.rpow_add hT_pos]; conv_rhs => rw [← Real.rpow_one T]
      exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
    have hprod_le : (M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2 ≤ 16 * T := by
      calc (M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2 ≤ (4 * T ^ (23 / 25 : ℝ)) * (4 * T ^ (1 / 100 : ℝ)) :=
            mul_le_mul hM2 hMs2 (sq_nonneg _) (by positivity)
        _ = 16 * (T ^ (23 / 25 : ℝ) * T ^ (1 / 100 : ℝ)) := by ring
        _ ≤ 16 * T := by gcongr
    nlinarith [Real.pi_pos]
  have ha_bd : ∀ p ∈ P_sq, 0 ≤ a p ∧ a p ≤ k_w / Real.sqrt (p : ℝ) := fun p hp' ↦ by
    refine ⟨ha_nn p, ?_⟩
    dsimp [a]; split_ifs with hcond
    · have hw1 := harperWeight_le_one (by linarith [hT_pow_ge2 I hI1]) hcond.1 hcond.2
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hk_w0 hw1) (Real.sqrt_nonneg _)
    · positivity
  have hmom_le : ∫ t in T..(2 * T),
        (∏ i ∈ range n', ‖truncExp (r (i + 1))
          (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
          ‖truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2 ≤
        (1 + 32 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) * (Real.exp 1 * Real.exp (k_w ^ 3)) := by
    by_cases hn'0 : n' = 0
    · have hmom := integral_prod_truncExp_cosPrimeSum_mul_sq_le
        (J := 0) (B := fun _ ↦ ∅) (fun _ _ _ h ↦ False.elim (notMem_empty _ h))
        (fun _ _ _ _ _ ↦ disjoint_empty_left _) (fun _ ↦ 0) ha_nn hM_pos
        (by simpa using Nat.succ_le_of_lt hM_pos)
        hP_prime R₀ hb_nn hM_sq_pos (primeSquare_sup_pow_le hk hT_ge) (T := T) hT_pos.le
      simp only [Nat.zero_add, range_one, prod_singleton, cosPrimeSum_def, sum_empty,
        Complex.ofReal_zero, truncExp_def, sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, norm_one, one_pow, one_mul, Real.exp_zero, mul_one] at hmom
      rw [hn'0]; simp only [range_zero, prod_empty, one_mul]
      have hsq_diag := primeSquare_diag_le hk_w0 P_sq ∅ (⌊Real.log T⌋₊ + 1) rfl ha_bd
      have hlogT_ge1 : 1 ≤ (Real.log T) ^ (k_w ^ 2) :=
        Real.one_le_rpow ((Real.one_le_exp (by positivity)).trans hlogT_exp8) (sq_nonneg k_w)
      have hfac := hM_fac_le.trans (le_mul_of_one_le_right (by positivity) hlogT_ge1)
      exact hmom.trans (mul_le_mul hfac hsq_diag (Real.exp_pos _).le (by positivity))
    · have hn'1 : 1 ≤ n' := by omega
      have hJ_eq : n' - 1 + 1 = n' := Nat.sub_add_cancel hn'1
      have hsum_deg_le' : ∑ i ∈ Icc 1 (n' - 1 + 1), harperBeta c₁ T i *
          (Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)) : ℝ) ≤ 23 / 50 := by
        rw [hJ_eq]
        exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn'_le) fun i _ _ ↦
          mul_nonneg (harperBeta_nonneg (by linarith) T i) (Nat.cast_nonneg _)).trans
            (harper_lemma1_deg_sum_le_param hp hk hT_ge)
      have hmom := integral_prod_truncExp_cosPrimeSum_mul_sq_le
        (J := n' - 1) (B := fun i ↦ harperBlockPrimes c₁ T (i + 1))
        (fun _ _ _ hp' ↦ prime_of_mem_harperBlockPrimes hp')
        (fun _ _ _ _ hij ↦ harperBlockPrimes_disjoint hc₁_gt1 hT_gt_e (by omega))
        (fun i ↦ r (i + 1)) ha_nn hM_pos
        (harper_prod_max_pow_le_param hc₁_gt1 hk hT_ge hsum_deg_le' (Nat.le_ceil _))
        hP_prime R₀ hb_nn hM_sq_pos (primeSquare_sup_pow_le hk hT_ge) (T := T) hT_pos.le
      rw [hJ_eq, sum_range_eq_sum_Icc_sq (fun i ↦ ∑ p ∈ harperBlockPrimes c₁ T i, a p ^ 2)] at hmom
      have hsq_diag := primeSquare_diag_le hk_w0 P_sq
        ((range n').biUnion (fun i ↦ harperBlockPrimes c₁ T (i + 1)))
        (⌊Real.log T⌋₊ + 1) rfl ha_bd
      have hmert_diag : Real.exp (∑ i ∈ Icc 1 n', ∑ p ∈ harperBlockPrimes c₁ T i, a p ^ 2) ≤
          (Real.log T) ^ (k_w ^ 2) :=
        (Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn'_le)
          fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
          (harper_diag_mertens_le_param hc₁_gt1 hk hT_ge hI1 hβI_le)
      exact hmom.trans (mul_le_mul (mul_le_mul hM_fac_le hmert_diag (Real.exp_pos _).le
        (by positivity)) hsq_diag (Real.exp_pos _).le
        (mul_nonneg (by positivity) (Real.rpow_nonneg hlogT_pos.le _)))
  calc ∫ t in harperSetT c₁ c₂ c₃ k T, _
      ≤ ∫ t in harperSetT c₁ c₂ c₃ k T, rhs t := hmono1
    _ ≤ ∫ t in Set.Icc T (2 * T), rhs t := hmono2
    _ = (2 * C_trunc) * ∫ t in T..(2 * T), _ := hint_eq
    _ ≤ (2 * C_trunc) * ((1 + 32 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) *
          (Real.exp 1 * Real.exp (k_w ^ 3))) := mul_le_mul_of_nonneg_left hmom_le (by positivity)
    _ = (2 * C_trunc * Real.exp 1 * (1 + 32 * Real.pi)) * Real.exp (k_w ^ 3) * T *
          (Real.log T) ^ (k_w ^ 2) := by ring

/-- Weighted prime-square coupled bound on $\mathcal{T}_{k, T}$ for
$(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$. -/
theorem harper_lemma3_weighted :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k k_w : ℝ, 1 ≤ k → 0 ≤ k_w → k_w ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        ∫ t in harperSetT taoC1 taoC2 taoC3 k T,
          Real.exp (2 * k_w * ((∑ p ∈ Nat.primesBelow
            (⌊T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)⌋₊ + 1),
            (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T
              (harperIndex taoC1 taoC2 k T) * Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) / (p : ℝ)) /
                Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)) : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
          C₁ * Real.exp (k_w ^ 3) * T * (Real.log T) ^ (k_w ^ 2) :=
  harper_lemma3_weighted_param isHarperLemma1Params_tao

/-- Parametric prime-square coupled bound on $\mathcal{T}_{k, T}$ under `IsHarperLemma1Params`
with the repaired $2 k$ factor on $\sum_{p \le \log T} \frac{1/2}{p^{1 + 2 i t}}$ and explicit
growth $D_1(k) = C_1 e^{k^3}$. -/
theorem harper_lemma3_param {c₁ c₂ c₃ : ℝ} (hp : IsHarperLemma1Params c₁ c₂ c₃) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℝ, 1 ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        ∫ t in harperSetT c₁ c₂ c₃ k T,
          Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow
            (⌊T ^ harperBeta c₁ T (harperIndex c₁ c₂ k T)⌋₊ + 1),
            (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T
              (harperIndex c₁ c₂ k T) * Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((Real.log (T ^ harperBeta c₁ T (harperIndex c₁ c₂ k T) / (p : ℝ)) /
                Real.log (T ^ harperBeta c₁ T (harperIndex c₁ c₂ k T)) : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
          C₁ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2) := by
  obtain ⟨C₁, hC₁, hbd⟩ := harper_lemma3_weighted_param hp
  exact ⟨C₁, hC₁, fun k hk T hT ↦ hbd k k hk (by linarith) le_rfl T hT⟩

/-- Prime-square coupled bound on $\mathcal{T}_{k, T}$ for
$(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$ with the repaired $2 k$ factor on
$\sum_{p \le \log T} \frac{1/2}{p^{1 + 2 i t}}$ and explicit growth $D_1(k) = C_1 e^{k^3}$. -/
theorem harper_lemma3 :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℝ, 1 ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        ∫ t in harperSetT taoC1 taoC2 taoC3 k T,
          Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow
            (⌊T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)⌋₊ + 1),
            (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T
              (harperIndex taoC1 taoC2 k T) * Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T) / (p : ℝ)) /
                Real.log (T ^ harperBeta taoC1 T (harperIndex taoC1 taoC2 k T)) : ℝ) : ℂ)) +
            ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
          C₁ * Real.exp (k ^ 3) * T * (Real.log T) ^ (k ^ 2) :=
  harper_lemma3_param isHarperLemma1Params_tao

/-! ### Lemma 4: Prime-Square Coupled Bound on $\mathcal{S}_{k, T}(j)$ -/

private lemma harper_lemma4_weighted_setIntegral_le {c₁ c₂ c₃ C_trunc : ℝ}
    (hc₁ : 1 < c₁) (hC_trunc_pos : 0 < C_trunc) {k k_w T : ℝ} (hk : 1 ≤ k) (hk_w0 : 0 ≤ k_w)
    (hk_w : k_w ≤ k) (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T)
    (hT_gt_e : Real.exp 1 < T) {j : ℕ} (hj1 : 1 ≤ j) (hjI : j < harperIndex c₁ c₂ k T)
    (htrunc : ∀ t : ℝ, (∀ i ∈ Icc 1 j, |(harperG c₁ T i j t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)) →
      Real.exp (2 * k_w * ∑ i ∈ Icc 1 j, (harperG c₁ T i j t).re) ≤
        C_trunc * ∏ i ∈ range (harperTruncCutoff c₁ c₃ k T j), ‖truncExp
          (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
          (cosPrimeSum (harperBlockPrimes c₁ T (i + 1))
            (fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T j then
              k_w * harperWeight (T ^ harperBeta c₁ T j) p / Real.sqrt (p : ℝ) else 0) t : ℂ)‖ ^ 2)
    (q : ℕ) :
    ∫ t in harperSetS c₁ c₂ c₃ k T j,
      Real.exp (2 * k_w * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T j⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) *
          ((Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) /
            Real.log (T ^ harperBeta c₁ T j) : ℝ) : ℂ)) +
        ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
          ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
    (2 * C_trunc) * ∑ l ∈ Icc (j + 1) (harperIndex c₁ c₂ k T),
      (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
      ∫ t in T..(2 * T),
        (∏ i ∈ range (harperTruncCutoff c₁ c₃ k T j),
          ‖truncExp (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
            (cosPrimeSum (harperBlockPrimes c₁ T (i + 1))
              (fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T j then
                k_w * harperWeight (T ^ harperBeta c₁ T j) p /
                  Real.sqrt (p : ℝ) else 0) t : ℂ)‖ ^ 2) *
          ‖truncExp (Nat.ceil (2 * k * Real.log (Real.log T)))
            (∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
              ((k_w / (2 * (p : ℝ)) : ℝ) : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2 *
          ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
            ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
              (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hβnext_pos : 0 < harperBeta c₁ T (j + 1) := harperBeta_pos hc₁_pos hT_gt_e (by omega)
  have hV_pos : 0 < (harperBeta c₁ T (j + 1)) ^ (-c₃) := Real.rpow_pos_of_pos hβnext_pos _
  have hBnext_prime : ∀ p ∈ harperBlockPrimes c₁ T (j + 1), p.Prime :=
    fun _ hp'' ↦ prime_of_mem_harperBlockPrimes hp''
  set n' : ℕ := harperTruncCutoff c₁ c₃ k T j
  let a : ℕ → ℝ := fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T j then
      k_w * harperWeight (T ^ harperBeta c₁ T j) p / Real.sqrt (p : ℝ) else 0
  let rhs : ℝ → ℝ := fun t ↦ (2 * C_trunc) * ∑ l ∈ Icc (j + 1) (harperIndex c₁ c₂ k T),
      (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
      (((∏ i ∈ range n', ‖truncExp (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
        (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
        ‖truncExp (Nat.ceil (2 * k * Real.log (Real.log T)))
          (∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
            ((k_w / (2 * (p : ℝ)) : ℝ) : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2) *
        ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
          ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
            (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q))
  have h_pt_le : ∀ t ∈ harperSetS c₁ c₂ c₃ k T j,
      Real.exp (2 * k_w * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T j⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) *
          ((Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) /
            Real.log (T ^ harperBeta c₁ T j) : ℝ) : ℂ)) +
        ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
          ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
        rhs t := fun t ht ↦ by
    obtain ⟨_, ht_good, l₀, hl₀_mem, hl₀_gt⟩ := mem_harperSetS_iff.mp ht
    rw [Complex.add_re, mul_add, Real.exp_add, ← sum_harperG_eq_primeSum hc₁ hT_gt_e j j t,
      Complex.re_sum]
    have hprod_le := htrunc t fun i hi ↦ ht_good i hi j (mem_Icc.mpr ⟨(mem_Icc.mp hi).2, hjI.le⟩)
    have hsq_le := primeSquare_truncExp_bound hk hk_w0 hk_w hT_ge t
    have hG_eq : harperG c₁ T (j + 1) l₀ t =
        ∑ p ∈ harperBlockPrimes c₁ T (j + 1),
          ((harperWeight (T ^ harperBeta c₁ T l₀) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
            (p : ℂ) ^ ((t : ℂ) * Complex.I) :=
      harperG_eq_sum_harperWeight_param c₁ hT_gt1 t
    have h1_le_term : 1 ≤ (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
        ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
          ((harperWeight (T ^ harperBeta c₁ T l₀) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
            (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) := by
      rw [← hG_eq]; have hdiv := one_le_pow₀ (n := 2 * q)
        ((one_le_div hV_pos).mpr (hl₀_gt.le.trans (Complex.abs_re_le_norm _)))
      rw [div_pow, div_eq_inv_mul] at hdiv; simpa only [one_div] using hdiv
    have h1_le_sum := h1_le_term.trans (single_le_sum (f := fun l ↦
      (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
        ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
          ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
            (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q))
      (fun l _ ↦ mul_nonneg (div_nonneg zero_le_one (pow_nonneg hV_pos.le (2 * q)))
        (pow_nonneg (norm_nonneg _) (2 * q))) hl₀_mem)
    have hbase := mul_le_mul hprod_le hsq_le (Real.exp_pos _).le (by positivity)
    have hprod_nn : 0 ≤ (C_trunc * ∏ i ∈ range n',
        ‖truncExp (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
          (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
        (2 * ‖truncExp (Nat.ceil (2 * k * Real.log (Real.log T)))
          (∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
            ((k_w / (2 * (p : ℝ)) : ℝ) : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2) :=
      mul_nonneg (mul_nonneg hC_trunc_pos.le (prod_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left h1_le_sum hprod_nn
    rw [mul_one] at hmul; refine hbase.trans (hmul.trans_eq ?_)
    dsimp [rhs]; rw [mul_sum, mul_sum]; refine sum_congr rfl fun l _ ↦ by ring
  have hcont_l : ∀ l : ℕ, Continuous (fun t : ℝ ↦
      (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
      (((∏ i ∈ range n', ‖truncExp (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
        (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
        ‖truncExp (Nat.ceil (2 * k * Real.log (Real.log T)))
          (∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
            ((k_w / (2 * (p : ℝ)) : ℝ) : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2) *
        ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
          ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
            (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q))) := fun l ↦
    continuous_const.mul (((continuous_finsetProd _ fun i _ ↦
      continuous_truncExp_cosPrimeSum (harperBlockPrimes c₁ T (i + 1))
        (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃))) a).mul
      (continuous_truncExp_primeSquare (Nat.primesBelow (⌊Real.log T⌋₊ + 1))
        (Nat.ceil (2 * k * Real.log (Real.log T))) _)).mul
      (((continuous_primePowSum (harperBlockPrimes c₁ T (j + 1)) hBnext_prime _).norm).pow (2 * q)))
  have hint_rhs_Icc : IntegrableOn rhs (Set.Icc T (2 * T)) := (continuous_const.mul
      (continuous_finsetSum _ fun l _ ↦ hcont_l l)).continuousOn.integrableOn_Icc
  have hmono1 := setIntegral_mono_on
    ((harper_sq_integrand_integrableOn_param c₁ j).mono_set (harperSetS_subset_Icc c₁ c₂ c₃ k T j))
    (hint_rhs_Icc.mono_set (harperSetS_subset_Icc c₁ c₂ c₃ k T j))
    (measurableSet_harperSetS c₁ c₂ c₃ k T j) h_pt_le
  have hmono2 := setIntegral_mono_set hint_rhs_Icc (Filter.Eventually.of_forall fun t ↦ by
      dsimp [rhs]; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity))
    (Filter.Eventually.of_forall (harperSetS_subset_Icc c₁ c₂ c₃ k T j))
  have hint_eq : ∫ t in Set.Icc T (2 * T), rhs t =
      (2 * C_trunc) * ∑ l ∈ Icc (j + 1) (harperIndex c₁ c₂ k T),
        (1 / ((harperBeta c₁ T (j + 1)) ^ (-c₃)) ^ (2 * q)) *
        ∫ t in T..(2 * T),
          (∏ i ∈ range n', ‖truncExp (Nat.ceil (4 * k * (harperBeta c₁ T (i + 1)) ^ (-c₃)))
            (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
            ‖truncExp (Nat.ceil (2 * k * Real.log (Real.log T)))
              (∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
                ((k_w / (2 * (p : ℝ)) : ℝ) : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2 *
            ‖∑ p ∈ harperBlockPrimes c₁ T (j + 1),
              ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ) /
                (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
    change ∫ t in T..(2 * T), (2 * C_trunc) * ∑ l ∈ Icc (j + 1) (harperIndex c₁ c₂ k T), _ = _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun l _ ↦ (hcont_l l).intervalIntegrable T (2 * T)]
    exact congrArg _ (sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _)
  exact (hmono1.trans hmono2).trans_eq hint_eq

private lemma harper_lemma4_block_setup {c₁ k T θ δ : ℝ} (hc₁ : 1 < c₁) (hk : 1 ≤ k)
    (hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T) (hθ_pos : 0 < θ) (hδ_pos : 0 < δ)
    (hδ_le : 2 * δ + 1 / 100 + θ ≤ 1) {j : ℕ} (hj1 : 1 ≤ j) :
    let βnext := harperBeta c₁ T (j + 1)
    let q := Nat.floor (θ / βnext)
    let M := Nat.ceil (T ^ δ)
    let M_sq := Nat.ceil (T ^ (1 / 200 : ℝ))
    let Mnext := Nat.ceil (T ^ θ)
    let Bnext := harperBlockPrimes c₁ T (j + 1)
    let P_sq := Nat.primesBelow (⌊Real.log T⌋₊ + 1)
    Bnext.sup id ^ q ≤ Mnext ∧
    T + 2 * Real.pi * ((M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2 * (Mnext : ℝ)) ≤ (1 + 64 * Real.pi) * T ∧
    ∑ p ∈ Bnext, (1 : ℝ) / (p : ℝ) ≤ Real.log c₁ + 1 / 100 ∧
    Disjoint Bnext P_sq := by
  intro βnext q M M_sq Mnext Bnext P_sq
  set βj : ℝ := harperBeta c₁ T j
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  obtain ⟨hT_gt_e, _, _, hlogT_exp8, hbeta1_logT, hT_pow_ge2⟩ :=
    harper_scale_setup_param hc₁ hk hT_ge
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogT_pos : 0 < Real.log T := (Real.exp_pos _).trans_le hlogT_exp8
  have hβ_mono := (harperBeta_strictMono hc₁ hT_gt_e).monotone
  have hβj_pos : 0 < βj := harperBeta_pos hc₁_pos hT_gt_e hj1
  have hβnext_pos : 0 < βnext := harperBeta_pos hc₁_pos hT_gt_e (by omega)
  have hq_le : (q : ℝ) ≤ θ / βnext := Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Nat.cast_le (α := ℝ).mp ?_
    have hsup_le : ((Bnext.sup id : ℕ) : ℝ) ≤ T ^ βnext := by
      by_cases hne : Bnext.Nonempty
      · obtain ⟨p, hp_mem, hp_sup⟩ := exists_mem_eq_sup _ hne id
        exact hp_sup ▸ ((mem_harperBlockPrimes_iff hT_pos.le).mp hp_mem).2.2
      · rw [not_nonempty_iff_eq_empty.mp hne]
        simp only [sup_empty, bot_eq_zero', Nat.cast_zero]; exact Real.rpow_nonneg hT_pos.le _
    rw [Nat.cast_pow]
    calc ((Bnext.sup id : ℕ) : ℝ) ^ q ≤ (T ^ βnext) ^ q :=
          pow_le_pow_left₀ (by positivity) hsup_le q
      _ = T ^ (βnext * (q : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
      _ ≤ T ^ θ := Real.rpow_le_rpow_of_exponent_le hT_gt1.le
          ((mul_le_mul_of_nonneg_left hq_le hβnext_pos.le).trans_eq
            (mul_div_cancel₀ _ hβnext_pos.ne'))
      _ ≤ (Mnext : ℝ) := Nat.le_ceil _
  · have hM_le := harper_ceil_rpow_le hT_gt1 hδ_pos.le
    have hMs_le := harper_ceil_rpow_le hT_gt1 (by norm_num : (0 : ℝ) ≤ 1 / 200)
    have hMn_le := harper_ceil_rpow_le hT_gt1 hθ_pos.le
    have hM2 : (M : ℝ) ^ 2 ≤ 4 * T ^ (2 * δ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
      rw [mul_pow, ← Real.rpow_natCast (T ^ δ) 2, ← Real.rpow_mul hT_pos.le,
        show δ * ((2 : ℕ) : ℝ) = 2 * δ by push_cast; ring,
        show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
      exact h1
    have hMs2 : (M_sq : ℝ) ^ 2 ≤ 4 * T ^ (1 / 100 : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg M_sq) hMs_le 2
      rw [mul_pow, ← Real.rpow_natCast (T ^ (1 / 200 : ℝ)) 2, ← Real.rpow_mul hT_pos.le] at h1
      norm_num at h1; exact h1
    have hT_le : T ^ (2 * δ) * T ^ (1 / 100 : ℝ) * T ^ θ ≤ T := by
      rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; conv_rhs => rw [← Real.rpow_one T]
      exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le hδ_le
    have hprod_le : (M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2 * (Mnext : ℝ) ≤ 32 * T := by
      calc (M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2 * (Mnext : ℝ)
          ≤ (4 * T ^ (2 * δ)) * (4 * T ^ (1 / 100 : ℝ)) * (2 * T ^ θ) :=
            mul_le_mul (mul_le_mul hM2 hMs2 (sq_nonneg _) (by positivity)) hMn_le
              (Nat.cast_nonneg Mnext) (by positivity)
        _ = 32 * (T ^ (2 * δ) * T ^ (1 / 100 : ℝ) * T ^ θ) := by ring
        _ ≤ 32 * T := by gcongr
    nlinarith [Real.pi_pos]
  · have hIoc := sum_inv_primes_Ioc_le (hT_pow_ge2 j hj1)
      (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (hβ_mono (by omega : j ≤ j + 1)))
    have hBnext_eq : Bnext =
        (Nat.primesBelow (⌊T ^ βnext⌋₊ + 1)).filter (fun p : ℕ ↦ T ^ βj < (p : ℝ)) := by
      dsimp [Bnext]; rw [harperBlockPrimes_def, Nat.add_sub_cancel]
    have hlog_ratio : Real.log (Real.log (T ^ βnext) / Real.log (T ^ βj)) = Real.log c₁ := by
      have hratio : βnext = c₁ * βj := harperBeta_ratio c₁ T hj1
      rw [Real.log_rpow hT_pos, Real.log_rpow hT_pos, hratio]
      congr 1; field_simp [hβj_pos.ne', hlogT_pos.ne']
    have h30_le : 30 / Real.log (T ^ βj) ≤ 1 / 100 := by
      rw [Real.log_rpow hT_pos]; have h1 : (10 ^ 7 : ℝ) ≤ βj * Real.log T :=
        hbeta1_logT.trans (mul_le_mul_of_nonneg_right (hβ_mono hj1) hlogT_pos.le)
      rw [div_le_div_iff₀ (mul_pos hβj_pos hlogT_pos) (by norm_num)]; linarith
    rw [← hBnext_eq] at hIoc; linarith [hIoc, hlog_ratio, h30_le]
  · rw [Finset.disjoint_left]; intro p hpB hpP
    have hp_gt : T ^ βj < (p : ℝ) := by
      have hm := (mem_harperBlockPrimes_iff hT_pos.le).mp hpB
      simpa [Nat.add_sub_cancel] using hm.2.1
    have hp_le : (p : ℝ) ≤ Real.log T :=
      (Nat.le_floor_iff hlogT_pos.le).mp (Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hpP).1)
    have hlog_le : Real.log T ≤ T ^ βj := by
      have hsq := (harper_log_sq_le_T_rpow_beta_param hc₁ hk hT_ge hj1).1
      have h1 : 1 ≤ Real.log T :=
        (by linarith [Real.add_one_le_exp (10 ^ 8 : ℝ)] : (1 : ℝ) ≤ Real.exp (10 ^ 8 : ℝ)).trans
          hlogT_exp8
      nlinarith
    linarith

/-- Parametric weighted prime-square coupled bound on $\mathcal{S}_{k, T}(j)$
($1 \le j < \mathcal{I}$) under `IsHarperLemma2Params`, for any weight $0 \le k_w \le k$
($k \ge 1$) and $T \ge \exp(\exp((10000 k)^2))$. -/
theorem harper_lemma4_weighted_param {c₁ c₂ c₃ : ℝ} (hp : IsHarperLemma2Params c₁ c₂ c₃) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ k k_w : ℝ, 1 ≤ k → 0 ≤ k_w → k_w ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        ∀ j ∈ Ico 1 (harperIndex c₁ c₂ k T),
          ∫ t in harperSetS c₁ c₂ c₃ k T j,
            Real.exp (2 * k_w * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T j⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j *
                Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                ((Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) /
                  Real.log (T ^ harperBeta c₁ T j) : ℝ) : ℂ)) +
              ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
                ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
            C₂ * Real.exp (k_w ^ 3) * Real.exp (-(harperBeta c₁ T (j + 1))⁻¹ *
              Real.log (1 / harperBeta c₁ T (j + 1)) / harperC4 c₁ c₃) *
              T * (Real.log T) ^ (k_w ^ 2) := by
  have hp' := hp
  obtain ⟨hc₁_gt1, hc₂_pos, hc₃_lo, hc₃_hi, _, θ, hθ_pos, hθ_lt, hgap, hdeg_all⟩ := hp'
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁_gt1
  have hlogc1_pos : 0 < Real.log c₁ := Real.log_pos hc₁_gt1
  obtain ⟨C_trunc, hC_trunc_pos, htrunc⟩ :=
    harper_prod_truncExp_bound_param hc₁_gt1 (by linarith : 0 < c₃)
  obtain ⟨C_tail, hC_tail_pos, htail_bd⟩ :=
    harper_tail_bound_param hc₁_gt1 hc₃_lo hc₃_hi hθ_pos hθ_lt hgap
  set δ : ℝ := (1 - θ) / 2 - 1 / 100
  have hδ_pos : 0 < δ := by
    have h1 := hdeg_all 1 le_rfl
    have ha_gt1 : 1 < harperParamA c₁ c₃ := by
      rw [harperParamA_def]; exact Real.one_lt_rpow hc₁_gt1 (by linarith)
    have ht1 : 0 < 1 * harperParamA c₁ c₃ / (harperParamA c₁ c₃ - 1) *
        Real.exp (-c₂ * 1 * (1 - c₃)) :=
      mul_pos (div_pos (by linarith) (by linarith)) (Real.exp_pos _)
    have ht2 : 0 < (c₁ / (c₁ - 1)) * Real.exp (-c₂ * 1) :=
      mul_pos (div_pos hc₁_pos (by linarith)) (Real.exp_pos _)
    linarith
  refine ⟨2 * C_trunc * Real.exp 1 * (1 + 64 * Real.pi) * (c₁ / Real.log c₁) * C_tail,
    by positivity, fun k k_w hk hk_w0 hk_w T hT_ge j hj ↦ ?_⟩
  obtain ⟨hT_gt_e, _, _, hlogT_exp8, _, hT_pow_ge2⟩ :=
    harper_scale_setup_param hc₁_gt1 hk hT_ge
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogT_pos : 0 < Real.log T := (Real.exp_pos _).trans_le hlogT_exp8
  set I : ℕ := harperIndex c₁ c₂ k T
  obtain ⟨hj1, hjI⟩ := mem_Ico.mp hj
  have hβ_mono := (harperBeta_strictMono hc₁_gt1 hT_gt_e).monotone
  have hβI_le : harperBeta c₁ T I ≤ Real.exp (-1) := harperBeta_harperIndex_le_exp_neg_one hc₁_gt1
    hc₂_pos (mul_exp_neg_le_exp_neg_one_of_lemma2 hp) hk hT_ge
  set βj : ℝ := harperBeta c₁ T j; set βnext : ℝ := harperBeta c₁ T (j + 1)
  have hβj_pos : 0 < βj := harperBeta_pos hc₁_pos hT_gt_e hj1
  have hβnext_pos : 0 < βnext := harperBeta_pos hc₁_pos hT_gt_e (by omega)
  have hβnext_le : βnext ≤ Real.exp (-1) := (hβ_mono (by omega : j + 1 ≤ I)).trans hβI_le
  have hβj_le : βj ≤ Real.exp (-1) := (hβ_mono hjI.le).trans hβI_le
  have hβj_le1 : βj ≤ 1 := hβj_le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  set V : ℝ := βnext ^ (-c₃); have hV_pos : 0 < V := Real.rpow_pos_of_pos hβnext_pos _
  set q : ℕ := Nat.floor (θ / βnext)
  set n' : ℕ := harperTruncCutoff c₁ c₃ k T j
  have hn'_le : n' ≤ j := harperTruncCutoff_le c₁ c₃ k T j
  let r : ℕ → ℕ := fun i ↦ Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃))
  let a : ℕ → ℝ := fun p ↦ if 1 ≤ p ∧ (p : ℝ) ≤ T ^ βj then
      k_w * harperWeight (T ^ βj) p / Real.sqrt (p : ℝ)
    else 0
  have ha_nn : ∀ p : ℕ, 0 ≤ a p := fun p ↦ by
    dsimp [a]; split_ifs with hp''
    · have hw := harperWeight_nonneg (by linarith [hT_pow_ge2 j hj1]) hp''.1 hp''.2; positivity
    · exact le_rfl
  set P_sq : Finset ℕ := Nat.primesBelow (⌊Real.log T⌋₊ + 1)
  have hP_prime : ∀ p ∈ P_sq, p.Prime := fun _ hp'' ↦ (Nat.mem_primesBelow.mp hp'').2
  set R₀ : ℕ := Nat.ceil (2 * k * Real.log (Real.log T))
  let b : ℕ → ℝ := fun p ↦ k_w / (2 * (p : ℝ))
  have hb_nn : ∀ p : ℕ, 0 ≤ b p := fun p ↦ by dsimp [b]; positivity
  let Bnext : Finset ℕ := harperBlockPrimes c₁ T (j + 1)
  have hBnext_prime : ∀ p ∈ Bnext, p.Prime := fun _ hp'' ↦ prime_of_mem_harperBlockPrimes hp''
  let c : ℕ → ℕ → ℂ := fun l p ↦
    ((harperWeight (T ^ harperBeta c₁ T l) p / Real.sqrt (p : ℝ) : ℝ) : ℂ)
  have hset_le := harper_lemma4_weighted_setIntegral_le (c₂ := c₂) (c₃ := c₃) hc₁_gt1 hC_trunc_pos
    hk hk_w0 hk_w hT_ge hT_gt_e hj1 hjI (fun t ht ↦ htrunc hk hk_w0 hk_w hT_gt_e hβj_le1 ht) q
  set M : ℕ := Nat.ceil (T ^ δ)
  set M_sq : ℕ := Nat.ceil (T ^ (1 / 200 : ℝ))
  set Mnext : ℕ := Nat.ceil (T ^ θ)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
  have hM_sq_pos : 0 < M_sq := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
  have hMnext_pos : 0 < Mnext := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hT_pos _)
  obtain ⟨hMnext_le, hM_fac_le, hBnext_sum_le, hBnext_disj_sq⟩ :=
    harper_lemma4_block_setup hc₁_gt1 hk hT_ge hθ_pos hδ_pos (by dsimp [δ]; linarith) hj1
  have ha_bd : ∀ p ∈ P_sq, 0 ≤ a p ∧ a p ≤ k_w / Real.sqrt (p : ℝ) := fun p hp' ↦ by
    refine ⟨ha_nn p, ?_⟩
    dsimp [a]; split_ifs with hcond
    · have hw1 := harperWeight_le_one (by linarith [hT_pow_ge2 j hj1]) hcond.1 hcond.2
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hk_w0 hw1) (Real.sqrt_nonneg _)
    · positivity
  have hsq_sup := primeSquare_sup_pow_le hk hT_ge
  have hbase_nn : 0 ≤ (1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) hT_pos.le) (Real.rpow_nonneg hlogT_pos.le _)
  have hC_nn : 0 ≤ (1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) *
      (Real.exp 1 * Real.exp (k_w ^ 3)) := mul_nonneg hbase_nn (by positivity)
  have hmom_l : ∀ l ∈ Icc (j + 1) I, ∫ t in T..(2 * T),
        (∏ i ∈ range n', ‖truncExp (r (i + 1))
          (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
          ‖truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2 *
          ‖∑ p ∈ Bnext, c l p / (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) ≤
        ((1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) * (Real.exp 1 * Real.exp (k_w ^ 3))) *
          (q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q := fun l hl ↦ by
    have hl_ge : j + 1 ≤ l := (mem_Icc.mp hl).1
    have hTl_gt1 : 1 < T ^ harperBeta c₁ T l := by linarith [hT_pow_ge2 l (by omega)]
    have hcl_sum : ∑ p ∈ Bnext, ‖c l p‖ ^ 2 ≤ Real.log c₁ + 1 / 100 := by
      refine (sum_le_sum fun p hp' ↦ ?_).trans hBnext_sum_le
      have hp_mem := (mem_harperBlockPrimes_iff hT_pos.le).mp hp'
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_mem.1.pos
      have hp_le_l := hp_mem.2.2.trans (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (hβ_mono hl_ge))
      have hw_nn := harperWeight_nonneg hTl_gt1 hp_mem.1.one_lt.le hp_le_l
      have hw_le1 := harperWeight_le_one hTl_gt1 hp_mem.1.one_lt.le hp_le_l
      dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hw_nn (Real.sqrt_nonneg _)),
        div_pow, Real.sq_sqrt hp_pos.le]
      exact div_le_div_of_nonneg_right (pow_le_one₀ hw_nn hw_le1) hp_pos.le
    have hcl_pow : (∑ p ∈ Bnext, ‖c l p‖ ^ 2) ^ q ≤ (Real.log c₁ + 1 / 100) ^ q :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _) hcl_sum q
    by_cases hn'0 : n' = 0
    · have hmom := integral_prod_truncExp_cosPrimeSum_mul_sq_mul_markov_le
        (J := 0) (B := fun _ ↦ ∅) (fun _ _ _ h ↦ False.elim (notMem_empty _ h))
        (fun _ _ _ _ _ ↦ disjoint_empty_left _) (fun _ ↦ 0) ha_nn hM_pos
        (by simpa using Nat.succ_le_of_lt hM_pos)
        hP_prime R₀ hb_nn hM_sq_pos hsq_sup
        hBnext_prime (by simpa using hBnext_disj_sq) (c l) q hMnext_pos hMnext_le hT_pos.le
      simp only [Nat.zero_add, range_one, prod_singleton, cosPrimeSum_def, sum_empty,
        Complex.ofReal_zero, truncExp_def, sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, norm_one, one_pow, one_mul, Real.exp_zero, mul_one] at hmom
      rw [hn'0]; simp only [range_zero, prod_empty, one_mul]
      have hsq_diag := primeSquare_diag_le hk_w0 P_sq ∅ (⌊Real.log T⌋₊ + 1) rfl ha_bd
      have hlogT_ge1 : 1 ≤ (Real.log T) ^ (k_w ^ 2) :=
        Real.one_le_rpow ((Real.one_le_exp (by positivity)).trans hlogT_exp8) (sq_nonneg k_w)
      have hfac_mom : (T + 2 * Real.pi * ((M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2 * (Mnext : ℝ))) *
            Real.exp (∑ p ∈ P_sq, ((if p ∈ (∅ : Finset ℕ) then a p ^ 2 else 0) * b p + b p ^ 2)) ≤
          (1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) * (Real.exp 1 * Real.exp (k_w ^ 3)) :=
        mul_le_mul (hM_fac_le.trans (le_mul_of_one_le_right (by positivity) hlogT_ge1))
          hsq_diag (Real.exp_pos _).le hbase_nn
      exact hmom.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac_mom (Nat.cast_nonneg _))
        hcl_pow (pow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) q)
        (mul_nonneg hC_nn (Nat.cast_nonneg _)))
    · have hn'1 : 1 ≤ n' := by omega
      have hJ_eq : n' - 1 + 1 = n' := Nat.sub_add_cancel hn'1
      have hdeg_sum_le : ∑ i ∈ Icc 1 (n' - 1 + 1), harperBeta c₁ T i *
          (Nat.ceil (4 * k * (harperBeta c₁ T i) ^ (-c₃)) : ℝ) ≤ δ := by
        rw [hJ_eq]
        exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn'_le) fun i _ _ ↦
          mul_nonneg (harperBeta_nonneg hc₁_pos.le T i) (Nat.cast_nonneg _)).trans
            (harper_lemma2_deg_sum_le_param hc₁_gt1 hc₃_hi (by linarith) hT_gt_e hj1 hjI
              (hdeg_all k hk))
      have hBnext_disj :
          Disjoint Bnext (((range n').biUnion (fun i ↦ harperBlockPrimes c₁ T (i + 1))) ∪ P_sq) :=
        Finset.disjoint_union_right.mpr ⟨(disjoint_biUnion_right Bnext (range n')
            (fun i ↦ harperBlockPrimes c₁ T (i + 1))).mpr fun i hi ↦
              harperBlockPrimes_disjoint hc₁_gt1 hT_gt_e (by rw [mem_range] at hi; omega),
          hBnext_disj_sq⟩
      have hmom := integral_prod_truncExp_cosPrimeSum_mul_sq_mul_markov_le
        (J := n' - 1) (B := fun i ↦ harperBlockPrimes c₁ T (i + 1))
        (fun _ _ _ hp' ↦ prime_of_mem_harperBlockPrimes hp')
        (fun _ _ _ _ him ↦ harperBlockPrimes_disjoint hc₁_gt1 hT_gt_e (by omega))
        (fun i ↦ r (i + 1)) ha_nn hM_pos
        (harper_prod_max_pow_le_param hc₁_gt1 hk hT_ge hdeg_sum_le (Nat.le_ceil _))
        hP_prime R₀ hb_nn hM_sq_pos hsq_sup
        hBnext_prime (hJ_eq ▸ hBnext_disj) (c l) q hMnext_pos hMnext_le hT_pos.le
      rw [hJ_eq] at hmom
      have hmert_diag : Real.exp (∑ i ∈ range n', ∑ p ∈ harperBlockPrimes c₁ T (i + 1), a p ^ 2) ≤
          (Real.log T) ^ (k_w ^ 2) := by
        rw [sum_range_eq_sum_Icc_sq (fun i ↦ ∑ p ∈ harperBlockPrimes c₁ T i, a p ^ 2)]
        exact (Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn'_le)
          fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
          (harper_diag_mertens_le_param hc₁_gt1 hk hT_ge hj1 hβj_le)
      have hsq_diag := primeSquare_diag_le hk_w0 P_sq
        ((range n').biUnion (fun i ↦ harperBlockPrimes c₁ T (i + 1)))
        (⌊Real.log T⌋₊ + 1) rfl ha_bd
      have hfac_mom :
          (T + 2 * Real.pi * ((M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2 * (Mnext : ℝ))) *
            Real.exp (∑ i ∈ range n', ∑ p ∈ harperBlockPrimes c₁ T (i + 1), a p ^ 2) *
            Real.exp (∑ p ∈ P_sq,
              ((if p ∈ (range n').biUnion (fun i ↦ harperBlockPrimes c₁ T (i + 1))
                then a p ^ 2 else 0) * b p + b p ^ 2)) ≤
            (1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) *
              (Real.exp 1 * Real.exp (k_w ^ 3)) :=
        mul_le_mul (mul_le_mul hM_fac_le hmert_diag (Real.exp_pos _).le (by positivity))
          hsq_diag (Real.exp_pos _).le hbase_nn
      exact hmom.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac_mom (Nat.cast_nonneg _))
        hcl_pow (pow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) q)
        (mul_nonneg hC_nn (Nat.cast_nonneg _)))
  have hsub_inv : ((I - j : ℕ) : ℝ) ≤ (c₁ / Real.log c₁) * (1 / βnext) := by
    have h1 := harperIndex_sub_le_inv_div (c₂ := c₂) (k := k) (j := j)
      hc₁_gt1 hT_gt_e (hβI_le.trans (Real.exp_le_one_iff.mpr (by norm_num))) hj1 (by omega)
    have hratio : βnext = c₁ * βj := harperBeta_ratio c₁ T hj1
    refine h1.trans_eq ?_; rw [hratio]; dsimp only [βj]
    have hβj_ne : harperBeta c₁ T j ≠ 0 := hβj_pos.ne'
    field_simp [hβj_ne, hc₁_pos.ne', hlogc1_pos.ne']
  have htail := htail_bd βnext hβnext_pos hβnext_le
  have hsum_Icc : ∑ l ∈ Icc (j + 1) I, (1 / V ^ (2 * q)) * ∫ t in T..(2 * T),
          (∏ i ∈ range n', ‖truncExp (r (i + 1))
            (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
            ‖truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2 *
            ‖∑ p ∈ Bnext, c l p / (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) ≤
        ((1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) * (Real.exp 1 * Real.exp (k_w ^ 3))) *
          ((c₁ / Real.log c₁) * C_tail *
            Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃)) := by
    have hl_le : ∀ l ∈ Icc (j + 1) I, (1 / V ^ (2 * q)) * ∫ t in T..(2 * T),
            (∏ i ∈ range n', ‖truncExp (r (i + 1))
              (cosPrimeSum (harperBlockPrimes c₁ T (i + 1)) a t : ℂ)‖ ^ 2) *
              ‖truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2 *
              ‖∑ p ∈ Bnext, c l p / (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) ≤
          ((1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) *
            (Real.exp 1 * Real.exp (k_w ^ 3))) *
            ((q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q)) := fun l hl ↦
      (mul_le_mul_of_nonneg_left (hmom_l l hl) (by positivity)).trans_eq (by ring)
    calc ∑ l ∈ Icc (j + 1) I, _
        ≤ ∑ _l ∈ Icc (j + 1) I, (((1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) *
            (Real.exp 1 * Real.exp (k_w ^ 3))) *
            ((q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q))) := sum_le_sum hl_le
      _ = ((1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) * (Real.exp 1 * Real.exp (k_w ^ 3))) *
            (((I - j : ℕ) : ℝ) *
              ((q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q))) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show I + 1 - (j + 1) = I - j by omega]; ring
      _ ≤ ((1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) * (Real.exp 1 * Real.exp (k_w ^ 3))) *
            (((c₁ / Real.log c₁) * (1 / βnext)) *
              ((q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q))) := by
          have hnn : 0 ≤ (q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q) := by
            positivity
          gcongr
      _ = ((1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) * (Real.exp 1 * Real.exp (k_w ^ 3))) *
            (c₁ / Real.log c₁) *
            ((1 / βnext) * ((q.factorial : ℝ) * (Real.log c₁ + 1 / 100) ^ q / V ^ (2 * q))) := by
          ring
      _ ≤ ((1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) * (Real.exp 1 * Real.exp (k_w ^ 3))) *
            (c₁ / Real.log c₁) *
            (C_tail * Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃)) :=
          mul_le_mul_of_nonneg_left htail (mul_nonneg hC_nn (by positivity))
      _ = _ := by ring
  calc ∫ t in harperSetS c₁ c₂ c₃ k T j, _
      ≤ (2 * C_trunc) * ∑ l ∈ Icc (j + 1) I, _ := hset_le
    _ ≤ (2 * C_trunc) * (((1 + 64 * Real.pi) * T * (Real.log T) ^ (k_w ^ 2) *
          (Real.exp 1 * Real.exp (k_w ^ 3))) *
          ((c₁ / Real.log c₁) * C_tail *
            Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃))) :=
        mul_le_mul_of_nonneg_left hsum_Icc (by positivity)
    _ = (2 * C_trunc * Real.exp 1 * (1 + 64 * Real.pi) * (c₁ / Real.log c₁) * C_tail) *
          Real.exp (k_w ^ 3) * Real.exp (-βnext⁻¹ * Real.log (1 / βnext) / harperC4 c₁ c₃) *
          T * (Real.log T) ^ (k_w ^ 2) := by ring

/-- Weighted prime-square coupled bound on $\mathcal{S}_{k, T}(j)$ ($1 \le j < \mathcal{I}$)
for $(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$. -/
theorem harper_lemma4_weighted :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ k k_w : ℝ, 1 ≤ k → 0 ≤ k_w → k_w ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        ∀ j ∈ Ico 1 (harperIndex taoC1 taoC2 k T),
          ∫ t in harperSetS taoC1 taoC2 taoC3 k T j,
            Real.exp (2 * k_w * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T j⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T j *
                Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                ((Real.log (T ^ harperBeta taoC1 T j / (p : ℝ)) /
                  Real.log (T ^ harperBeta taoC1 T j) : ℝ) : ℂ)) +
              ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
                ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
            C₂ * Real.exp (k_w ^ 3) * Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
              Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3) *
              T * (Real.log T) ^ (k_w ^ 2) :=
  harper_lemma4_weighted_param isHarperLemma2Params_tao

/-- Parametric prime-square coupled bound on $\mathcal{S}_{k, T}(j)$ ($1 \le j < \mathcal{I}$)
under `IsHarperLemma2Params` with the repaired $2 k$ factor on
$\sum_{p \le \log T} \frac{1/2}{p^{1 + 2 i t}}$ and explicit growth $D_2(k) = C_2 e^{k^3}$. -/
theorem harper_lemma4_param {c₁ c₂ c₃ : ℝ} (hp : IsHarperLemma2Params c₁ c₂ c₃) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ k : ℝ, 1 ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        ∀ j ∈ Ico 1 (harperIndex c₁ c₂ k T),
          ∫ t in harperSetS c₁ c₂ c₃ k T j,
            Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T j⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j *
                Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                ((Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) /
                  Real.log (T ^ harperBeta c₁ T j) : ℝ) : ℂ)) +
              ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
                ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
            C₂ * Real.exp (k ^ 3) * Real.exp (-(harperBeta c₁ T (j + 1))⁻¹ *
              Real.log (1 / harperBeta c₁ T (j + 1)) / harperC4 c₁ c₃) *
              T * (Real.log T) ^ (k ^ 2) := by
  obtain ⟨C₂, hC₂, hbd⟩ := harper_lemma4_weighted_param hp
  exact ⟨C₂, hC₂, fun k hk T hT j hj ↦ hbd k k hk (by linarith) le_rfl T hT j hj⟩

/-- Prime-square coupled bound on $\mathcal{S}_{k, T}(j)$ ($1 \le j < \mathcal{I}$) for
$(c_1, c_2, c_3) = (5 / 2, 93 / 5, 3 / 4)$ with the repaired $2 k$ factor on
$\sum_{p \le \log T} \frac{1/2}{p^{1 + 2 i t}}$ and explicit growth $D_2(k) = C_2 e^{k^3}$. -/
theorem harper_lemma4 :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ k : ℝ, 1 ≤ k →
      ∀ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T →
        ∀ j ∈ Ico 1 (harperIndex taoC1 taoC2 k T),
          ∫ t in harperSetS taoC1 taoC2 taoC3 k T j,
            Real.exp (2 * k * ((∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta taoC1 T j⌋₊ + 1),
              (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta taoC1 T j *
                Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                ((Real.log (T ^ harperBeta taoC1 T j / (p : ℝ)) /
                  Real.log (T ^ harperBeta taoC1 T j) : ℝ) : ℂ)) +
              ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
                ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re) ≤
            C₂ * Real.exp (k ^ 3) * Real.exp (-(harperBeta taoC1 T (j + 1))⁻¹ *
              Real.log (1 / harperBeta taoC1 T (j + 1)) / harperC4 taoC1 taoC3) *
              T * (Real.log T) ^ (k ^ 2) :=
  harper_lemma4_param isHarperLemma2Params_tao

end Papers.arxiv_2407_20023
