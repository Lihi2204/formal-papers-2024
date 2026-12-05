module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Blaser, Shangtong Zhang, "Asymptotic
   and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise",
   arXiv:2409.19546 (v1), https://arxiv.org/abs/2409.19546. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19546.Defs
public import Papers.arxiv_2409_19546.LearningRates
public import Papers.arxiv_2409_19546.InexactKMRate
public import Papers.arxiv_2409_19546.PoissonBounds
public import Papers.arxiv_2409_19546.MainConvergence

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite-Sample Convergence Rate for Markovian Nonexpansive Stochastic Approximation

Formalization of `thm:conv_rate` and its supporting expectation-rate lemmas from Section 4 and
Appendix C of Blaser–Zhang (`arXiv:2409.19546v1`).

## Main declarations

* `integral_barSum_poissonErr2_le_one_add_tauClock`, `integral_barSum_poissonErr2_le`,
  `integral_barSum_poissonErr3_le`: expectation bounds for the averaged Poisson remainders
  `\bar{\varepsilon}^{(2)}_n` (`lem: e2 rate`) and `\bar{\varepsilon}^{(3)}_n` (`lem: e3 rate`),
  complementing `integral_barSum_poissonMartingale_le` (`lem: M rate`).
* `omegaSeq`, `omegaSeq_le`: deterministic noise-tracker majorant `ω_n` and its
  `O(τ_n √α_{n+1})` order bound (`lem: E Un bound order`).
* `memLp_noiseTracker`, `integrable_norm_noiseTracker`, `integral_norm_noiseTracker_le`,
  `summable_skmStep_mul_integral_norm_noiseTracker`,
  `integrable_norm_sub_stationaryOp_skmIterate`: moment closure and `L¹` bounds on `U_n` and
  the residual `‖x_n - h(x_n)‖`.
* `conv_rate_tauClock_of_unichain`, `conv_rate_tauClock`, `conv_rate_rpow_of_unichain`,
  `conv_rate_rpow`, `conv_rate_log_of_unichain`, `conv_rate_log`: finite-sample `O(1 / √τ_n)`,
  polynomial `O(1 / √(n^{1-b}))` (`4/5 < b < 1`), and logarithmic `O(1 / √(log n))` (`b = 1`)
  expected residual convergence rates (`thm:conv_rate`), both with explicit constants and in
  `Asymptotics.IsBigO` form.

## Source correspondence

* `icml2025.tex`:
  - `lem: M rate` (`icml2025.tex:1659-1672`): `integral_barSum_poissonMartingale_le` (in
    `MainConvergence.lean`).
  - `lem: e2 rate` (`icml2025.tex:1674-1703`):
    `integral_barSum_poissonErr2_le_one_add_tauClock`, `integral_barSum_poissonErr2_le`.
  - `lem: e3 rate` (`icml2025.tex:1705-1725`): `integral_barSum_poissonErr3_le`.
  - `lem: E Un bound order` (`icml2025.tex:1727-1801`): `omegaSeq`, `omegaSeq_le`.
  - `thm:conv_rate` (`icml2025.tex:526-585`): `conv_rate_tauClock_of_unichain`,
    `conv_rate_tauClock`, `conv_rate_rpow_of_unichain`, `conv_rate_rpow`,
    `conv_rate_log_of_unichain`, `conv_rate_log`.

## Formalization Notes

* `icml2025.tex:1696`: writes `τ_0 ≐ 1` when bounding the `k = 0` boundary term of `lem: e2 rate`,
  whereas `eq:tau_n_def` defines `τ_0 = 0`; using `1 + τ_0 = 1` from `lem:v_norm` yields the
  bound `C * α_n * τ_n` for all `n ≥ 1` (and `C * (1 + τ_n)` for all `n : ℕ`).
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability Topology
open PaperLib
open scoped BigOperators Matrix

namespace Papers.arxiv_2409_19546

/-! ### Elementary Helpers -/

section Helpers

private lemma Icc_one_succ_cr (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma tauClock_skmStep_nonneg_cr {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) :
    0 ≤ tauClock (skmStep b) n :=
  tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0) n

private lemma tauClock_skmStep_pos_cr {b : ℝ} (hb0 : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    0 < tauClock (skmStep b) n :=
  tauClock_pos (fun _ hk ↦ skmStep_pos b (by omega)) (fun k _ ↦ skmStep_lt_one hb0 k) hn

private lemma tauClock_skmStep_mono_cr {b : ℝ} (hb0 : 0 ≤ b) :
    Monotone (tauClock (skmStep b)) :=
  tauClock_mono (skmStep_nonneg b) (skmStep_le_one hb0)

private lemma one_add_tauClock_le_mul_tauClock_cr {b : ℝ} (hb0 : 0 < b) {k m : ℕ}
    (hk : k ≤ m) (hm : 1 ≤ m) :
    1 + tauClock (skmStep b) k ≤
      ((tauClock (skmStep b) 1)⁻¹ + 1) * tauClock (skmStep b) m := by
  have hτ1 : 0 < tauClock (skmStep b) 1 := tauClock_skmStep_pos_cr hb0 le_rfl
  have h1τ : 1 ≤ (tauClock (skmStep b) 1)⁻¹ * tauClock (skmStep b) m := by
    rw [← inv_mul_cancel₀ hτ1.ne']
    exact mul_le_mul_of_nonneg_left (tauClock_skmStep_mono_cr hb0.le hm) (inv_nonneg.mpr hτ1.le)
  linarith [tauClock_skmStep_mono_cr hb0.le hk]

private lemma sum_Icc_sub_pred_cr (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (f k - f (k - 1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ_cr, Finset.sum_insert (by simp), Nat.succ_sub_one, ih]; ring

private lemma sum_Icc_smul_sub_succ_cr {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → ℝ) (u : ℕ → E) :
    ∀ {m j : ℕ}, 1 ≤ m → m ≤ j →
      ∑ k ∈ Finset.Icc m j, a k • (u (k - 1) - u k) =
        a (m - 1) • u (m - 1) - a j • u j -
          ∑ k ∈ Finset.Icc m j, (a (k - 1) - a k) • u (k - 1) := by
  intro m j hm hmj
  induction j, hmj using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton, smul_sub, sub_smul]; abel
  | succ j _ ih =>
    have hsplit : Finset.Icc m (j + 1) = insert (j + 1) (Finset.Icc m j) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    simp only [Nat.succ_sub_one, smul_sub, sub_smul]; abel

private lemma barSum_memLp_two_cr {F Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} (α : ℕ → ℝ) {u : ℕ → Ω → F}
    (hu_L2 : ∀ n ≥ 1, MemLp (u n) 2 μ) (m : ℕ) :
    MemLp (barSum α u m) 2 μ := by
  rw [show barSum α u m = fun ω ↦ ∑ k ∈ Finset.Icc 1 m, (alphaProd α k m • u k) ω from
    funext fun ω ↦ by simp [barSum_def]]
  exact memLp_finsetSum (Finset.Icc 1 m) fun k hk ↦
    (hu_L2 k (Finset.mem_Icc.mp hk).1).const_smul (alphaProd α k m)

private lemma sum_one_div_sqrt_le_cr (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, 1 / Real.sqrt j ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Icc_one_succ_cr, Finset.sum_insert (by simp)]
    have hprod : Real.sqrt m * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 / 2 :=
      (Real.sqrt_mul (Nat.cast_nonneg m) _).symm.trans_le
        (Real.sqrt_le_iff.mpr ⟨by positivity, by push_cast; nlinarith⟩)
    have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt m :=
      (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr (by nlinarith)
    linarith

private lemma skmStep_le_rpow_neg_cr {b : ℝ} (hb0 : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    skmStep b n ≤ (n : ℝ) ^ (-b) := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [skmStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn0,
    Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos b) (Real.rpow_le_rpow hn_pos.le (by linarith) hb0)

private lemma skmStep_div_sqrt_skmStep_succ_le_cr {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    skmStep b n / Real.sqrt (skmStep b (n + 1)) ≤ Real.sqrt 2 * (n : ℝ) ^ (-b / 2) := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnp2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hαn : skmStep b n = ((n : ℝ) + 1) ^ (-b) := by
    rw [skmStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
  have hsqrt_eq : Real.sqrt (skmStep b (n + 1)) = ((n : ℝ) + 2) ^ (-b / 2) := by
    rw [skmStep_succ, Real.sqrt_eq_rpow, ← Real.rpow_mul hnp2_pos.le]
    congr 1; ring
  have hratio_le : ((n : ℝ) + 2) ^ (b / 2) / ((n : ℝ) + 1) ^ (b / 2) ≤ Real.sqrt 2 := by
    rw [← Real.div_rpow hnp2_pos.le hnp1_pos.le, Real.sqrt_eq_rpow]
    have hbase1 : 1 ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
      rw [one_le_div hnp1_pos]; linarith
    have hbase2 : ((n : ℝ) + 2) / ((n : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ hnp1_pos]; linarith
    exact (Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith : b / 2 ≤ 1 / 2)).trans
      (Real.rpow_le_rpow (by positivity) hbase2 (by norm_num))
  have hpow_le : ((n : ℝ) + 1) ^ (-b / 2) ≤ (n : ℝ) ^ (-b / 2) :=
    Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (by linarith)
  have hsplit : ((n : ℝ) + 1) ^ (-b) / ((n : ℝ) + 2) ^ (-b / 2) =
      (((n : ℝ) + 2) ^ (b / 2) / ((n : ℝ) + 1) ^ (b / 2)) * ((n : ℝ) + 1) ^ (-b / 2) := by
    have hneg : (-b / 2 : ℝ) = -(b / 2) := by ring
    rw [Real.rpow_neg hnp1_pos.le, hneg, Real.rpow_neg hnp2_pos.le, Real.rpow_neg hnp1_pos.le]
    have hmul : ((n : ℝ) + 1) ^ b = ((n : ℝ) + 1) ^ (b / 2) * ((n : ℝ) + 1) ^ (b / 2) := by
      rw [← Real.rpow_add hnp1_pos]; congr 1; ring
    have h1ne : ((n : ℝ) + 1) ^ (b / 2) ≠ 0 := (Real.rpow_pos_of_pos hnp1_pos _).ne'
    have h2ne : ((n : ℝ) + 2) ^ (b / 2) ≠ 0 := (Real.rpow_pos_of_pos hnp2_pos _).ne'
    rw [hmul]; field_simp
  rw [hαn, hsqrt_eq, hsplit]
  exact (mul_le_mul hratio_le hpow_le (by positivity) (by positivity))

private lemma rpow_one_sub_div_two_le_tauClock_cr {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ K > 0, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ ((1 - b) / 2) ≤ K * tauClock (skmStep b) n := by
  have hb0 : 0 < b := by linarith
  rcases lt_or_eq_of_le hb1 with hb_lt | rfl
  · obtain ⟨c, hc, hτ_lo⟩ := rpow_le_tauClock_skmStep hb0
    refine ⟨c⁻¹, inv_pos.mpr hc, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hpow : (n : ℝ) ^ ((1 - b) / 2) ≤ (n : ℝ) ^ (1 - b) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (hτ_lo n hn) (inv_nonneg.mpr hc.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
    exact hpow.trans hmul
  · have hτ1 : 0 < tauClock (skmStep 1) 1 := tauClock_skmStep_pos_cr zero_lt_one le_rfl
    refine ⟨(tauClock (skmStep 1) 1)⁻¹, inv_pos.mpr hτ1, fun n hn ↦ ?_⟩
    have h1τ : 1 ≤ (tauClock (skmStep 1) 1)⁻¹ * tauClock (skmStep 1) n :=
      (inv_mul_cancel₀ hτ1.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (tauClock_skmStep_mono_cr zero_le_one hn)
          (inv_nonneg.mpr hτ1.le))
    simpa using h1τ

private lemma tauClock_skmStep_one_le_sixteen_rpow_cr {n : ℕ} (hn : 1 ≤ n) :
    tauClock (skmStep 1) n ≤ 16 * (n : ℝ) ^ (1 / 8 : ℝ) := by
  linarith [tauClock_skmStep_one_le_log_add_half hn,
    Real.log_le_rpow_div (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) < 1 / 8),
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num : (0 : ℝ) ≤ 1 / 8)]

private lemma tauClock_mul_sqrt_skmStep_le_div_sqrt_cr {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ K > 0, ∀ n ≥ 1,
      tauClock (skmStep b) n * Real.sqrt (skmStep b (n + 1)) ≤
        K / Real.sqrt (tauClock (skmStep b) n) := by
  have hb0 : 0 < b := by linarith
  have hsqrt_le : ∀ n ≥ 1, Real.sqrt (skmStep b (n + 1)) ≤ (n : ℝ) ^ (-b / 2) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle : skmStep b (n + 1) ≤ (n : ℝ) ^ (-b) := by
      rw [skmStep_succ, Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos b)
        (Real.rpow_le_rpow hn_pos.le (by linarith) hb0.le)
    refine (Real.sqrt_le_sqrt hle).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hτ32 : ∀ {c : ℝ} (hc0 : 0 < c) {n : ℕ}, 1 ≤ n →
      tauClock (skmStep c) n * Real.sqrt (tauClock (skmStep c) n) =
        tauClock (skmStep c) n ^ (3 / 2 : ℝ) := fun {c} hc0 {n} hn ↦ by
    have hτ_pos := tauClock_skmStep_pos_cr hc0 hn
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one (tauClock (skmStep c) n)]
    rw [← Real.rpow_add hτ_pos]; congr 1; norm_num
  rcases lt_or_eq_of_le hb1 with hb_lt | rfl
  · have hb1' : 0 < 1 - b := sub_pos.mpr hb_lt
    refine ⟨(1 - b) ^ (-(3 / 2 : ℝ)), by positivity, fun n hn ↦ ?_⟩
    have hτ_pos := tauClock_skmStep_pos_cr hb0 hn
    have hsqrt_pos := Real.sqrt_pos.mpr hτ_pos
    rw [le_div_iff₀ hsqrt_pos]
    have hτ_rpow := tauClock_skmStep_le_rpow hb0 hb_lt hn
    have hτ_pow : tauClock (skmStep b) n ^ (3 / 2 : ℝ) ≤
        (1 - b) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ ((3 - 3 * b) / 2) := by
      have h1 := Real.rpow_le_rpow (tauClock_skmStep_nonneg_cr hb0.le n) hτ_rpow
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      refine h1.trans_eq ?_
      rw [Real.div_rpow (by positivity) hb1'.le, ← Real.rpow_mul (Nat.cast_nonneg n),
        div_eq_mul_inv, Real.rpow_neg hb1'.le, mul_comm ((n : ℝ) ^ _)]
      congr 2; ring
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hpow_le : (n : ℝ) ^ ((3 - 3 * b) / 2) * (n : ℝ) ^ (-b / 2) ≤ 1 := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    calc tauClock (skmStep b) n * Real.sqrt (skmStep b (n + 1)) *
          Real.sqrt (tauClock (skmStep b) n)
        = (tauClock (skmStep b) n * Real.sqrt (tauClock (skmStep b) n)) *
            Real.sqrt (skmStep b (n + 1)) := by ring
      _ = tauClock (skmStep b) n ^ (3 / 2 : ℝ) * Real.sqrt (skmStep b (n + 1)) := by
            rw [hτ32 hb0 hn]
      _ ≤ ((1 - b) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ ((3 - 3 * b) / 2)) * (n : ℝ) ^ (-b / 2) :=
            mul_le_mul hτ_pow (hsqrt_le n hn) (Real.sqrt_nonneg _) (by positivity)
      _ = (1 - b) ^ (-(3 / 2 : ℝ)) * ((n : ℝ) ^ ((3 - 3 * b) / 2) * (n : ℝ) ^ (-b / 2)) := by
            ring
      _ ≤ (1 - b) ^ (-(3 / 2 : ℝ)) :=
            mul_le_of_le_one_right (by positivity) hpow_le
  · refine ⟨64, by norm_num, fun n hn ↦ ?_⟩
    have hτ_pos := tauClock_skmStep_pos_cr zero_lt_one hn
    have hsqrt_pos := Real.sqrt_pos.mpr hτ_pos
    rw [le_div_iff₀ hsqrt_pos]
    have hτ_pow : tauClock (skmStep 1) n ^ (3 / 2 : ℝ) ≤ 64 * (n : ℝ) ^ (3 / 16 : ℝ) := by
      have h1 := Real.rpow_le_rpow (tauClock_skmStep_nonneg_cr zero_le_one n)
        (tauClock_skmStep_one_le_sixteen_rpow_cr hn) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [Real.mul_rpow (by norm_num) (by positivity),
        show (16 : ℝ) ^ (3 / 2 : ℝ) = 64 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num,
        ← Real.rpow_mul (Nat.cast_nonneg n)] at h1
      refine h1.trans_eq ?_; congr 2; norm_num
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hpow_le : (n : ℝ) ^ (3 / 16 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    calc tauClock (skmStep 1) n * Real.sqrt (skmStep 1 (n + 1)) *
          Real.sqrt (tauClock (skmStep 1) n)
        = (tauClock (skmStep 1) n * Real.sqrt (tauClock (skmStep 1) n)) *
            Real.sqrt (skmStep 1 (n + 1)) := by ring
      _ = tauClock (skmStep 1) n ^ (3 / 2 : ℝ) * Real.sqrt (skmStep 1 (n + 1)) := by
            rw [hτ32 zero_lt_one hn]
      _ ≤ (64 * (n : ℝ) ^ (3 / 16 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / 2) :=
            mul_le_mul hτ_pow (hsqrt_le n hn) (Real.sqrt_nonneg _) (by positivity)
      _ = 64 * ((n : ℝ) ^ (3 / 16 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
      _ ≤ 64 := mul_le_of_le_one_right (by norm_num) hpow_le

private lemma norm_sum_Icc_smul_poissonErr2_le_cr {E Y Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) (ω : Ω)
    (a : ℕ → ℝ) {m j : ℕ} (hm : 1 ≤ m) (hmj : m ≤ j) :
    ‖∑ k ∈ Finset.Icc m j, a k • poissonErr2 ν x Y_seq k ω‖ ≤
      |a (m - 1)| * ‖ν (x (m - 1) ω) (Y_seq m ω)‖ +
        |a j| * ‖ν (x j ω) (Y_seq (j + 1) ω)‖ +
        ∑ k ∈ Finset.Icc m j, |a (k - 1) - a k| * ‖ν (x (k - 1) ω) (Y_seq k ω)‖ := by
  let u : ℕ → E := fun k ↦ ν (x k ω) (Y_seq (k + 1) ω)
  have heq : ∑ k ∈ Finset.Icc m j, a k • poissonErr2 ν x Y_seq k ω =
      ∑ k ∈ Finset.Icc m j, a k • (u (k - 1) - u k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [← Nat.sub_add_cancel (hm.trans (Finset.mem_Icc.mp hk).1), poissonErr2_succ]
      simp only [u, Nat.add_sub_cancel]
  rw [heq, sum_Icc_smul_sub_succ_cr a u hm hmj, sub_eq_add_neg, sub_eq_add_neg]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul, Real.norm_eq_abs]; simp only [u, Nat.sub_add_cancel hm]; exact le_rfl
  · rw [norm_neg, norm_smul, Real.norm_eq_abs]
  · rw [norm_neg]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    simp only [u, Nat.sub_add_cancel (hm.trans (Finset.mem_Icc.mp hk).1)]

private lemma integral_norm_poissonLift_skmIterate_eval_le {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, ‖poissonLift H hU.deviationMatrix
          (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω)‖ ∂μ ≤
        C * (1 + tauClock (skmStep b) n) := by
  have : Nonempty Y := hU.nonempty
  have hb0 : 0 < b := by linarith
  obtain ⟨Cν, hCν, C', hC', _, hgrowth⟩ := norm_poissonLift_le hU hH
  obtain ⟨B, hB, hB_bd⟩ := bdd_sum_skmStep_mul_integral_norm_e1 hb45 he₁_L2 he₁_sq
  set C₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖) *
    (1 - (2 : ℝ) ^ (-b))⁻¹
  have hC₁ : 0 ≤ C₁ := mul_nonneg (zero_le_sup'_norm_H_zero H)
    (inv_nonneg.mpr (sub_pos.mpr (by simpa [skmStep_succ] using skmStep_lt_one hb0 1)).le)
  set Ix₀ : ℝ := ∫ ω, ‖x₀ ω‖ ∂μ
  have hIx₀ : 0 ≤ Ix₀ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨Cν * (C' + Ix₀ + C₁ + B),
    mul_nonneg hCν.le (add_nonneg (add_nonneg (add_nonneg hC' hIx₀) hC₁) hB), fun n ↦ ?_⟩
  have hν_int : Integrable (fun ω ↦ ‖poissonLift H hU.deviationMatrix
      (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω)‖) μ :=
    ((memLp_poissonLift_skmIterate hU hH (skmStep b) hx₀_L2 hY_ae he₁_L2 n n).integrable
      one_le_two).norm
  have hx₀_int : Integrable (fun ω ↦ ‖x₀ ω‖) μ := (hx₀_L2.integrable one_le_two).norm
  have he_int : ∀ k ∈ Finset.Icc 1 n, Integrable (fun ω ↦ skmStep b k * ‖e₁ k ω‖) μ :=
    fun k hk ↦ ((he₁_L2 k (Finset.mem_Icc.mp hk).1).integrable one_le_two).norm.const_mul _
  have hrhs_int : Integrable (fun ω ↦ Cν * ((C' + C₁ * tauClock (skmStep b) n) +
      (‖x₀ ω‖ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖))) μ :=
    ((integrable_const _).add (hx₀_int.add (integrable_finsetSum _ he_int))).const_mul Cν
  have hint_mono := integral_mono hν_int hrhs_int fun ω ↦
    (hgrowth _ (Y_seq (n + 1) ω)).trans (mul_le_mul_of_nonneg_left (by
      have := norm_skmIterate_le_add_tauClock hH hb0 Y_seq e₁ x₀ n ω
      dsimp only [C₁]; linarith) hCν.le)
  have hsum_int : ∫ ω, (‖x₀ ω‖ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ∂μ =
      Ix₀ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ∫ ω, ‖e₁ k ω‖ ∂μ := by
    rw [integral_add hx₀_int (integrable_finsetSum _ he_int), integral_finsetSum _ he_int]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hrhs_eq : ∫ ω, Cν * ((C' + C₁ * tauClock (skmStep b) n) +
        (‖x₀ ω‖ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖)) ∂μ =
      Cν * ((C' + C₁ * tauClock (skmStep b) n) +
        (Ix₀ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ∫ ω, ‖e₁ k ω‖ ∂μ)) := by
    rw [integral_const_mul,
      integral_add (f := fun _ ↦ C' + C₁ * tauClock (skmStep b) n)
        (g := fun ω ↦ ‖x₀ ω‖ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖)
        (integrable_const _) (hx₀_int.add (integrable_finsetSum _ he_int)),
      integral_const, probReal_univ, one_smul, hsum_int]
  have hτ : 0 ≤ tauClock (skmStep b) n := tauClock_skmStep_nonneg_cr hb0.le n
  have hbound : C' + C₁ * tauClock (skmStep b) n +
        (Ix₀ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ∫ ω, ‖e₁ k ω‖ ∂μ) ≤
      (C' + Ix₀ + C₁ + B) * (1 + tauClock (skmStep b) n) := by
    have hle := hB_bd n; nlinarith
  exact (hint_mono.trans_eq hrhs_eq).trans
    ((mul_le_mul_of_nonneg_left hbound hCν.le).trans_eq (by ring))

end Helpers

/-! ### Averaged Remainder Rate Corollaries (`lem: e2 rate`, `lem: e3 rate`) -/

section RemainderRates

/-- Non-asymptotic `1 + τ_n` expectation bound for the averaged telescoping remainder
`\bar{\varepsilon}^{(2)}_n` (`lem: e2 rate`, `icml2025.tex:1674`). -/
theorem integral_barSum_poissonErr2_le_one_add_tauClock {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, ‖barSum (skmStep b)
          (poissonErr2 (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq) n ω‖ ∂μ ≤
        C * skmStep b n * (1 + tauClock (skmStep b) n) := by
  have hb0 : 0 < b := by linarith
  let α := skmStep b
  let x := skmIterate H α Y_seq e₁ x₀
  let ν := poissonLift H hU.deviationMatrix
  let e₂ := poissonErr2 ν x Y_seq
  obtain ⟨C₀, hC₀, hν_bd⟩ := integral_norm_poissonLift_skmIterate_eval_le
    hU hH hb45 Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 he₁_sq
  refine ⟨2 * C₀, mul_nonneg zero_le_two hC₀, fun
    | 0 => by simp [barSum_zero]
    | m + 1 => ?_⟩
  have hbar_int : Integrable (fun ω ↦ ‖barSum α e₂ (m + 1) ω‖) μ :=
    ((barSum_memLp_two_cr α (fun k hk ↦ by
      rw [← Nat.sub_add_cancel hk]
      exact memLp_poissonErr2 hU hH α hx₀_L2 hY_ae he₁_L2 (k - 1)) (m + 1)).integrable
      one_le_two).norm
  have hν_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖ν (x k ω) (Y_seq (k + 1) ω)‖) μ := fun k ↦
    ((memLp_poissonLift_skmIterate hU hH α hx₀_L2 hY_ae he₁_L2 k k).integrable one_le_two).norm
  let sum_fn : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 1 (m + 1),
    |alphaProd α (k - 1) (m + 1) - alphaProd α k (m + 1)| * ‖ν (x (k - 1) ω) (Y_seq k ω)‖
  have hsum_int : Integrable sum_fn μ := integrable_finsetSum _ fun k hk ↦ by
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hcongr := hν_int (k - 1)
    rw [show k - 1 + 1 = k by omega] at hcongr
    exact hcongr.const_mul _
  have hpt : ∀ ω, ‖barSum α e₂ (m + 1) ω‖ ≤
      α (m + 1) * ‖ν (x (m + 1) ω) (Y_seq (m + 2) ω)‖ + sum_fn ω := fun ω ↦ by
    have h1 := norm_sum_Icc_smul_poissonErr2_le_cr ν x Y_seq ω
      (fun k ↦ alphaProd α k (m + 1)) le_rfl (Nat.succ_pos m)
    rw [← barSum_def, Nat.sub_self, alphaProd_zero_left (skmStep_zero b), abs_zero, zero_mul,
      zero_add, alphaProd_self, abs_of_nonneg (skmStep_nonneg b (m + 1))] at h1
    exact h1
  have hint_le := integral_mono hbar_int (((hν_int (m + 1)).const_mul _).add hsum_int) hpt
  simp only [Pi.add_apply] at hint_le
  rw [integral_add ((hν_int (m + 1)).const_mul _) hsum_int, integral_const_mul,
    integral_finsetSum _ fun k hk ↦ by
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hcongr := hν_int (k - 1)
      rw [show k - 1 + 1 = k by omega] at hcongr
      exact hcongr.const_mul _] at hint_le
  have hsum_eq : ∑ k ∈ Finset.Icc 1 (m + 1),
      ∫ ω, |alphaProd α (k - 1) (m + 1) - alphaProd α k (m + 1)| *
        ‖ν (x (k - 1) ω) (Y_seq k ω)‖ ∂μ =
      ∑ k ∈ Finset.Icc 1 (m + 1), |alphaProd α (k - 1) (m + 1) - alphaProd α k (m + 1)| *
        ∫ ω, ‖ν (x (k - 1) ω) (Y_seq k ω)‖ ∂μ :=
    Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  rw [hsum_eq] at hint_le
  have hτ_mono := tauClock_skmStep_mono_cr hb0.le
  have hterm : ∀ k ∈ Finset.Icc 1 (m + 1),
      |alphaProd α (k - 1) (m + 1) - alphaProd α k (m + 1)| *
          ∫ ω, ‖ν (x (k - 1) ω) (Y_seq k ω)‖ ∂μ ≤
        (alphaProd α k (m + 1) - alphaProd α (k - 1) (m + 1)) *
          (C₀ * (1 + tauClock α (m + 1))) := fun k hk ↦ by
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkm := (Finset.mem_Icc.mp hk).2
    have hmono_k : alphaProd α (k - 1) (m + 1) ≤ alphaProd α k (m + 1) := by
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simp only [Nat.sub_self]; rw [alphaProd_zero_left (skmStep_zero b)]
        exact alphaProd_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) 1 (m + 1)
      · rw [← Nat.sub_add_cancel hk1]
        exact alphaProd_skmStep_mono_left hb0 hb1 (by omega : 1 ≤ k - 1) (by omega)
    rw [abs_of_nonpos (sub_nonpos.mpr hmono_k), neg_sub]
    have hk_bd := hν_bd (k - 1)
    rw [show k - 1 + 1 = k by omega] at hk_bd
    exact mul_le_mul_of_nonneg_left (hk_bd.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hτ_mono (by omega : k - 1 ≤ m + 1))) hC₀)) (sub_nonneg.mpr hmono_k)
  have htel := sum_Icc_sub_pred_cr (fun k ↦ alphaProd α k (m + 1)) (m + 1)
  rw [alphaProd_self, alphaProd_zero_left (skmStep_zero b), sub_zero] at htel
  have hsum_abs : ∑ k ∈ Finset.Icc 1 (m + 1),
      |alphaProd α (k - 1) (m + 1) - alphaProd α k (m + 1)| *
        ∫ ω, ‖ν (x (k - 1) ω) (Y_seq k ω)‖ ∂μ ≤
      C₀ * α (m + 1) * (1 + tauClock α (m + 1)) :=
    (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.sum_mul, htel]; ring)
  have hm1 := mul_le_mul_of_nonneg_left (hν_bd (m + 1)) (skmStep_nonneg b (m + 1))
  linarith [hint_le, hm1, hsum_abs]

/-- Non-asymptotic expectation bound for `\bar{\varepsilon}^{(2)}_n` (`lem: e2 rate`,
`icml2025.tex:1674-1703`): `E[‖\bar{\varepsilon}^{(2)}_n‖] ≤ C α_n τ_n` for all `n : ℕ`. -/
theorem integral_barSum_poissonErr2_le {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, ‖barSum (skmStep b)
          (poissonErr2 (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq) n ω‖ ∂μ ≤
        C * skmStep b n * tauClock (skmStep b) n := by
  have hb0 : 0 < b := by linarith
  obtain ⟨C₀, hC₀, hbd⟩ := integral_barSum_poissonErr2_le_one_add_tauClock
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 he₁_sq
  refine ⟨C₀ * ((tauClock (skmStep b) 1)⁻¹ + 1), mul_nonneg hC₀ (by
    have := tauClock_skmStep_nonneg_cr hb0.le 1; positivity), fun
    | 0 => by simp [barSum_zero]
    | m + 1 => (hbd (m + 1)).trans ((mul_le_mul_of_nonneg_left
        (one_add_tauClock_le_mul_tauClock_cr hb0 le_rfl (Nat.succ_pos m))
        (mul_nonneg hC₀ (skmStep_nonneg b (m + 1)))).trans_eq (by ring))⟩

/-- Non-asymptotic expectation bound for `\bar{\varepsilon}^{(3)}_n` (`lem: e3 rate`,
`icml2025.tex:1705-1725`): `E[‖\bar{\varepsilon}^{(3)}_n‖] ≤ C α_n ∑_{i=1}^n α_i τ_i`. -/
theorem integral_barSum_poissonErr3_le {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, ‖barSum (skmStep b)
          (poissonErr3 (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq) n ω‖ ∂μ ≤
        C * skmStep b n * ∑ i ∈ Finset.Icc 1 n, skmStep b i * tauClock (skmStep b) i := by
  have : Nonempty Y := hU.nonempty
  have hb0 : 0 < b := by linarith
  let α := skmStep b
  let x := skmIterate H α Y_seq e₁ x₀
  let ν := poissonLift H hU.deviationMatrix
  let e₃ := poissonErr3 ν x Y_seq
  obtain ⟨Cν, hCν, _, _, hν_lip, _⟩ := norm_poissonLift_le hU hH
  obtain ⟨B, hB, hB_bd⟩ := bdd_sum_skmStep_mul_integral_norm_e1 hb45 he₁_L2 he₁_sq
  obtain ⟨Ce1, hCe1, hCe1_bd⟩ := e1_first_moment_le_div_sqrt he₁_L2 he₁_sq
  set CH : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖)
  have hCH : 0 ≤ CH := zero_le_sup'_norm_H_zero H
  set C₁ : ℝ := CH * (1 - (2 : ℝ) ^ (-b))⁻¹
  have hC₁ : 0 ≤ C₁ := mul_nonneg hCH
    (inv_nonneg.mpr (sub_pos.mpr (by simpa [skmStep_succ] using skmStep_lt_one hb0 1)).le)
  set Ix₀ : ℝ := ∫ ω, ‖x₀ ω‖ ∂μ
  have hIx₀ : 0 ≤ Ix₀ := integral_nonneg fun _ ↦ norm_nonneg _
  set C₃ : ℝ := Cν * (CH + 2 * Ix₀ + 2 * B + Ce1 + 2 * C₁) *
    ((tauClock α 1)⁻¹ + 1)
  have hC₃ : 0 ≤ C₃ := mul_nonneg (mul_nonneg hCν.le (by positivity)) (by
    have := tauClock_skmStep_nonneg_cr hb0.le 1; positivity)
  have he₃_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖e₃ k ω‖) μ := fun k hk ↦ by
    rw [← Nat.sub_add_cancel hk]
    exact ((memLp_poissonErr3 hU hH α hx₀_L2 hY_ae he₁_L2 (k - 1)).integrable one_le_two).norm
  have he₃_bd : ∀ k ≥ 1, ∫ ω, ‖e₃ k ω‖ ∂μ ≤ C₃ * α k * tauClock α k := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hx₀_int : Integrable (fun ω ↦ ‖x₀ ω‖) μ := (hx₀_L2.integrable one_le_two).norm
    have he_sum_int : ∀ j ∈ Finset.Icc 1 m, Integrable (fun ω ↦ α j * ‖e₁ j ω‖) μ :=
      fun j hj ↦ ((he₁_L2 j (Finset.mem_Icc.mp hj).1).integrable one_le_two).norm.const_mul _
    have he1_int : Integrable (fun ω ↦ ‖e₁ (m + 1) ω‖) μ :=
      ((he₁_L2 (m + 1) (Nat.succ_pos m)).integrable one_le_two).norm
    let rhs_inner : Ω → ℝ := fun ω ↦
      ‖x₀ ω‖ + C₁ * tauClock α m + ∑ j ∈ Finset.Icc 1 m, α j * ‖e₁ j ω‖
    have hrhs_inner_int : Integrable rhs_inner μ :=
      (hx₀_int.add (integrable_const _)).add (integrable_finsetSum _ he_sum_int)
    have hrhs_int : Integrable (fun ω ↦
        Cν * α (m + 1) * (CH + 2 * rhs_inner ω + ‖e₁ (m + 1) ω‖)) μ :=
      (((integrable_const CH).add (hrhs_inner_int.const_mul 2)).add he1_int).const_mul _
    have hpt : ∀ ω, ‖e₃ (m + 1) ω‖ ≤
        Cν * α (m + 1) * (CH + 2 * rhs_inner ω + ‖e₁ (m + 1) ω‖) := fun ω ↦ by
      dsimp only [e₃]; rw [poissonErr3_succ]
      have hstep : x (m + 1) ω - x m ω =
          α (m + 1) • (H (x m ω) (Y_seq (m + 1) ω) - x m ω + e₁ (m + 1) ω) := by
        dsimp only [x]; rw [skmIterate_succ]; abel
      have hdiff : ‖x (m + 1) ω - x m ω‖ ≤ α (m + 1) * (CH + 2 * ‖x m ω‖ + ‖e₁ (m + 1) ω‖) := by
        rw [hstep, norm_smul, Real.norm_of_nonneg (skmStep_nonneg b (m + 1))]
        refine mul_le_mul_of_nonneg_left ?_ (skmStep_nonneg b (m + 1))
        have h1 := norm_add_le (H (x m ω) (Y_seq (m + 1) ω) - x m ω) (e₁ (m + 1) ω)
        have h2 := norm_sub_le (H (x m ω) (Y_seq (m + 1) ω)) (x m ω)
        have h3 := norm_H_le_const_add hH (x m ω) (Y_seq (m + 1) ω)
        dsimp only [CH] at *; linarith
      have hcomb : CH + 2 * ‖x m ω‖ + ‖e₁ (m + 1) ω‖ ≤
          CH + 2 * rhs_inner ω + ‖e₁ (m + 1) ω‖ := by
        have hx_bd := norm_skmIterate_le_add_tauClock hH hb0 Y_seq e₁ x₀ m ω
        dsimp only [rhs_inner, C₁, CH, α, x] at *; linarith
      exact (hν_lip (x (m + 1) ω) (x m ω) (Y_seq (m + 2) ω)).trans
        ((mul_le_mul_of_nonneg_left (hdiff.trans (mul_le_mul_of_nonneg_left hcomb
          (skmStep_nonneg b (m + 1)))) hCν.le).trans_eq (by ring))
    have hint := integral_mono (he₃_int (m + 1) (Nat.succ_pos m)) hrhs_int hpt
    have hsum_e1 : ∫ ω, (∑ j ∈ Finset.Icc 1 m, α j * ‖e₁ j ω‖) ∂μ =
        ∑ j ∈ Finset.Icc 1 m, α j * ∫ ω, ‖e₁ j ω‖ ∂μ := by
      rw [integral_finsetSum _ he_sum_int]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hx_exp_int : ∫ ω, rhs_inner ω ∂μ =
        Ix₀ + C₁ * tauClock α m + ∑ j ∈ Finset.Icc 1 m, α j * ∫ ω, ‖e₁ j ω‖ ∂μ := by
      rw [integral_add (f := fun ω ↦ ‖x₀ ω‖ + C₁ * tauClock α m)
          (g := fun ω ↦ ∑ j ∈ Finset.Icc 1 m, α j * ‖e₁ j ω‖)
          (hx₀_int.add (integrable_const _)) (integrable_finsetSum _ he_sum_int),
        integral_add (f := fun ω ↦ ‖x₀ ω‖) (g := fun _ ↦ C₁ * tauClock α m)
          hx₀_int (integrable_const _),
        integral_const, probReal_univ, one_smul, hsum_e1]
    have hrhs_eq : ∫ ω, Cν * α (m + 1) * (CH + 2 * rhs_inner ω + ‖e₁ (m + 1) ω‖) ∂μ =
        Cν * α (m + 1) * (CH + 2 * (Ix₀ + C₁ * tauClock α m +
          ∑ j ∈ Finset.Icc 1 m, α j * ∫ ω, ‖e₁ j ω‖ ∂μ) + ∫ ω, ‖e₁ (m + 1) ω‖ ∂μ) := by
      rw [integral_const_mul,
        integral_add (f := fun ω ↦ CH + 2 * rhs_inner ω) (g := fun ω ↦ ‖e₁ (m + 1) ω‖)
          ((integrable_const CH).add (hrhs_inner_int.const_mul 2)) he1_int,
        integral_add (f := fun _ ↦ CH) (g := fun ω ↦ 2 * rhs_inner ω)
          (integrable_const CH) (hrhs_inner_int.const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul, hx_exp_int]
    have he1_m1 : ∫ ω, ‖e₁ (m + 1) ω‖ ∂μ ≤ Ce1 := by
      have h1 := hCe1_bd (m + 1) (Nat.succ_pos m)
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos m
      exact h1.trans (div_le_self hCe1 hsqrt1)
    have hτ_m := tauClock_skmStep_nonneg_cr hb0.le m
    have hinner : CH + 2 * (Ix₀ + C₁ * tauClock α m +
          ∑ j ∈ Finset.Icc 1 m, α j * ∫ ω, ‖e₁ j ω‖ ∂μ) + ∫ ω, ‖e₁ (m + 1) ω‖ ∂μ ≤
        (CH + 2 * Ix₀ + 2 * B + Ce1 + 2 * C₁) * (1 + tauClock α m) := by
      have hB_m := hB_bd m
      nlinarith
    have h1τ := one_add_tauClock_le_mul_tauClock_cr hb0 (Nat.le_succ m) (Nat.succ_pos m)
    calc ∫ ω, ‖e₃ (m + 1) ω‖ ∂μ
        ≤ Cν * α (m + 1) * ((CH + 2 * Ix₀ + 2 * B + Ce1 + 2 * C₁) * (1 + tauClock α m)) := by
            linarith [hint, hrhs_eq, mul_le_mul_of_nonneg_left hinner
              (mul_nonneg hCν.le (skmStep_nonneg b (m + 1)))]
      _ ≤ Cν * α (m + 1) * ((CH + 2 * Ix₀ + 2 * B + Ce1 + 2 * C₁) *
            (((tauClock α 1)⁻¹ + 1) * tauClock α (m + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1τ (by positivity))
            (mul_nonneg hCν.le (skmStep_nonneg b (m + 1)))
      _ = C₃ * α (m + 1) * tauClock α (m + 1) := by dsimp only [C₃]; ring
  refine ⟨C₃, hC₃, fun
    | 0 => by simp [barSum_zero]
    | m + 1 => ?_⟩
  have hbar_int : Integrable (fun ω ↦ ‖barSum α e₃ (m + 1) ω‖) μ :=
    ((barSum_memLp_two_cr α (fun k hk ↦ by
      rw [← Nat.sub_add_cancel hk]
      exact memLp_poissonErr3 hU hH α hx₀_L2 hY_ae he₁_L2 (k - 1)) (m + 1)).integrable
      one_le_two).norm
  have hrhs_int : Integrable (fun ω ↦ ∑ i ∈ Finset.Icc 1 (m + 1),
      alphaProd α i (m + 1) * ‖e₃ i ω‖) μ :=
    integrable_finsetSum _ fun i hi ↦ (he₃_int i (Finset.mem_Icc.mp hi).1).const_mul _
  have hpt : ∀ ω, ‖barSum α e₃ (m + 1) ω‖ ≤
      ∑ i ∈ Finset.Icc 1 (m + 1), alphaProd α i (m + 1) * ‖e₃ i ω‖ := fun ω ↦ by
    rw [barSum_def]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [norm_smul,
      Real.norm_of_nonneg (alphaProd_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) i (m + 1))]
  have hint_le := integral_mono hbar_int hrhs_int hpt
  rw [integral_finsetSum _ fun i hi ↦ (he₃_int i (Finset.mem_Icc.mp hi).1).const_mul _] at hint_le
  have hsum_eq : ∑ i ∈ Finset.Icc 1 (m + 1), ∫ ω, alphaProd α i (m + 1) * ‖e₃ i ω‖ ∂μ =
      ∑ i ∈ Finset.Icc 1 (m + 1), alphaProd α i (m + 1) * ∫ ω, ‖e₃ i ω‖ ∂μ :=
    Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  rw [hsum_eq] at hint_le
  calc ∫ ω, ‖barSum α e₃ (m + 1) ω‖ ∂μ
      ≤ ∑ i ∈ Finset.Icc 1 (m + 1), alphaProd α i (m + 1) * ∫ ω, ‖e₃ i ω‖ ∂μ := hint_le
    _ ≤ ∑ i ∈ Finset.Icc 1 (m + 1), α (m + 1) * (C₃ * α i * tauClock α i) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul (alphaProd_skmStep_le_skmStep hb0 hb1
          (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
          (he₃_bd i (Finset.mem_Icc.mp hi).1) (integral_nonneg fun _ ↦ norm_nonneg _)
          (skmStep_nonneg b (m + 1))
    _ = C₃ * α (m + 1) * ∑ i ∈ Finset.Icc 1 (m + 1), α i * tauClock α i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

end RemainderRates

/-! ### Expected Noise Tracker Order Bound (`lem: E Un bound order`) -/

section NoiseTrackerMoments

/-- Deterministic majorant `ω_n` for `E[‖U_n‖]` (`eq: expected un bound`,
`icml2025.tex:565-567`, `1737`). -/
noncomputable def omegaSeq (b C_M C_e2 C_e3 : ℝ) (m₁ : ℕ → ℝ) (n : ℕ) : ℝ :=
  C_M * tauClock (skmStep b) n * Real.sqrt (skmStep b (n + 1)) +
    ∑ i ∈ Finset.Icc 1 n, alphaProd (skmStep b) i n * m₁ i +
    C_e2 * skmStep b n * tauClock (skmStep b) n +
    C_e3 * skmStep b n * ∑ i ∈ Finset.Icc 1 n, skmStep b i * tauClock (skmStep b) i

/-- Definitional equation for `omegaSeq`. -/
theorem omegaSeq_def (b C_M C_e2 C_e3 : ℝ) (m₁ : ℕ → ℝ) (n : ℕ) :
    omegaSeq b C_M C_e2 C_e3 m₁ n =
      C_M * tauClock (skmStep b) n * Real.sqrt (skmStep b (n + 1)) +
        ∑ i ∈ Finset.Icc 1 n, alphaProd (skmStep b) i n * m₁ i +
        C_e2 * skmStep b n * tauClock (skmStep b) n +
        C_e3 * skmStep b n * ∑ i ∈ Finset.Icc 1 n, skmStep b i * tauClock (skmStep b) i := by
  rfl

/-- `omegaSeq` vanishes at `n = 0`. -/
@[simp, grind =]
theorem omegaSeq_zero (b C_M C_e2 C_e3 : ℝ) (m₁ : ℕ → ℝ) :
    omegaSeq b C_M C_e2 C_e3 m₁ 0 = 0 := by
  simp [omegaSeq_def]

/-- Order bound `ω_n = O(τ_n √α_{n+1})` for `4 / 5 < b ≤ 1` (`lem: E Un bound order`,
`icml2025.tex:1727-1801`). -/
theorem omegaSeq_le {b C_M C_e2 C_e3 : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (hCM : 0 ≤ C_M) (hCe2 : 0 ≤ C_e2) (hCe3 : 0 ≤ C_e3) {m₁ : ℕ → ℝ}
    (hm₁_nn : ∀ i ≥ 1, 0 ≤ m₁ i) (hm₁_bd : ∃ C₁ ≥ 0, ∀ i ≥ 1, m₁ i ≤ C₁ / Real.sqrt i) :
    ∃ C > 0, ∀ n : ℕ,
      omegaSeq b C_M C_e2 C_e3 m₁ n ≤
        C * tauClock (skmStep b) n * Real.sqrt (skmStep b (n + 1)) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨C₁, hC₁, hm₁_le⟩ := hm₁_bd
  obtain ⟨K₂, hK₂, hK₂_bd⟩ := rpow_one_sub_div_two_le_tauClock_cr hb45 hb1
  let K₄ : ℝ := if b < 1 then (1 - (2 : ℝ) ^ (-b))⁻¹ * (1 - b)⁻¹ else 32
  have hK₄ : 0 < K₄ := by
    dsimp only [K₄]
    split_ifs with hlt
    · have h2 : 0 < 1 - (2 : ℝ) ^ (-b) :=
        sub_pos.mpr (by simpa [skmStep_succ] using skmStep_lt_one hb0 1)
      exact mul_pos (inv_pos.mpr h2) (inv_pos.mpr (sub_pos.mpr hlt))
    · norm_num
  let C : ℝ := C_M + 2 * Real.sqrt 2 * C₁ * K₂ + Real.sqrt 2 * C_e2 +
    Real.sqrt 2 * K₄ * C_e3 + 1
  refine ⟨C, by positivity, fun
    | 0 => by simp
    | n + 1 => ?_⟩
  set m := n + 1
  have hm1 : 1 ≤ m := Nat.succ_pos n
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
  have hτ_nn : 0 ≤ tauClock (skmStep b) m := tauClock_skmStep_nonneg_cr hb0.le m
  have hα_sqrt := skmStep_div_sqrt_skmStep_succ_le_cr hb0.le hb1 hm1
  have hsqrt_pos : 0 < Real.sqrt (skmStep b (m + 1)) :=
    Real.sqrt_pos.mpr (skmStep_pos b (Nat.succ_ne_zero m))
  have hα_mul : skmStep b m ≤ Real.sqrt 2 * (m : ℝ) ^ (-b / 2) * Real.sqrt (skmStep b (m + 1)) :=
    (div_le_iff₀ hsqrt_pos).mp hα_sqrt
  have hK1 : C_M * tauClock (skmStep b) m * Real.sqrt (skmStep b (m + 1)) ≤
      C_M * (tauClock (skmStep b) m * Real.sqrt (skmStep b (m + 1))) := by ring_nf; exact le_rfl
  have hK3 : C_e2 * skmStep b m * tauClock (skmStep b) m ≤
      (Real.sqrt 2 * C_e2) * (tauClock (skmStep b) m * Real.sqrt (skmStep b (m + 1))) := by
    have hmpow : (m : ℝ) ^ (-b / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
    have hα_le : skmStep b m ≤ Real.sqrt 2 * Real.sqrt (skmStep b (m + 1)) := by
      calc skmStep b m ≤ Real.sqrt 2 * (m : ℝ) ^ (-b / 2) * Real.sqrt (skmStep b (m + 1)) :=
            hα_mul
        _ ≤ Real.sqrt 2 * 1 * Real.sqrt (skmStep b (m + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmpow (by positivity))
              hsqrt_pos.le
        _ = Real.sqrt 2 * Real.sqrt (skmStep b (m + 1)) := by ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le hCe2) hτ_nn).trans_eq
      (by ring)
  have hK2 : ∑ i ∈ Finset.Icc 1 m, alphaProd (skmStep b) i m * m₁ i ≤
      (2 * Real.sqrt 2 * C₁ * K₂) *
        (tauClock (skmStep b) m * Real.sqrt (skmStep b (m + 1))) := by
    have hsum1 : ∑ i ∈ Finset.Icc 1 m, alphaProd (skmStep b) i m * m₁ i ≤
        skmStep b m * C₁ * ∑ i ∈ Finset.Icc 1 m, 1 / Real.sqrt i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 := (Finset.mem_Icc.mp hi).1
      exact (mul_le_mul (alphaProd_skmStep_le_skmStep hb0 hb1 hi1 (Finset.mem_Icc.mp hi).2)
        (hm₁_le i hi1) (hm₁_nn i hi1) (skmStep_nonneg b m)).trans_eq (by ring)
    have hsum2 : ∑ i ∈ Finset.Icc 1 m, alphaProd (skmStep b) i m * m₁ i ≤
        2 * C₁ * (skmStep b m * Real.sqrt m) :=
      hsum1.trans ((mul_le_mul_of_nonneg_left (sum_one_div_sqrt_le_cr m)
        (mul_nonneg (skmStep_nonneg b m) hC₁)).trans_eq (by ring))
    have hpow_eq : (m : ℝ) ^ (-b / 2) * Real.sqrt m = (m : ℝ) ^ ((1 - b) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]; congr 1; ring
    have hα_sqrtm : skmStep b m * Real.sqrt m ≤
        Real.sqrt 2 * K₂ * (tauClock (skmStep b) m * Real.sqrt (skmStep b (m + 1))) := by
      calc skmStep b m * Real.sqrt m
          ≤ (Real.sqrt 2 * (m : ℝ) ^ (-b / 2) * Real.sqrt (skmStep b (m + 1))) *
              Real.sqrt m := mul_le_mul_of_nonneg_right hα_mul (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 * ((m : ℝ) ^ (-b / 2) * Real.sqrt m) *
              Real.sqrt (skmStep b (m + 1)) := by ring
        _ = Real.sqrt 2 * (m : ℝ) ^ ((1 - b) / 2) * Real.sqrt (skmStep b (m + 1)) := by
              rw [hpow_eq]
        _ ≤ Real.sqrt 2 * (K₂ * tauClock (skmStep b) m) * Real.sqrt (skmStep b (m + 1)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hK₂_bd m hm1) (by positivity)) hsqrt_pos.le
        _ = Real.sqrt 2 * K₂ * (tauClock (skmStep b) m * Real.sqrt (skmStep b (m + 1))) := by
              ring
    exact hsum2.trans ((mul_le_mul_of_nonneg_left hα_sqrtm (by positivity)).trans_eq (by ring))
  have hK4 : C_e3 * skmStep b m * ∑ i ∈ Finset.Icc 1 m, skmStep b i * tauClock (skmStep b) i ≤
      (Real.sqrt 2 * K₄ * C_e3) *
        (tauClock (skmStep b) m * Real.sqrt (skmStep b (m + 1))) := by
    have hsum_i : ∑ i ∈ Finset.Icc 1 m, skmStep b i * tauClock (skmStep b) i ≤
        tauClock (skmStep b) m * ∑ i ∈ Finset.Icc 1 m, skmStep b i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ (mul_le_mul_of_nonneg_left
        (tauClock_skmStep_mono_cr hb0.le (Finset.mem_Icc.mp hi).2)
        (skmStep_nonneg b i)).trans_eq (mul_comm _ _)
    have hα_sum : skmStep b m * ∑ i ∈ Finset.Icc 1 m, skmStep b i ≤
        Real.sqrt 2 * K₄ * Real.sqrt (skmStep b (m + 1)) := by
      rcases lt_or_eq_of_le hb1 with hb_lt | rfl
      · have hK4_eq : K₄ = (1 - (2 : ℝ) ^ (-b))⁻¹ * (1 - b)⁻¹ := by
          dsimp only [K₄]; exact ite_eq_left_iff.mpr fun h ↦ absurd hb_lt h
        have hsum_α : ∑ i ∈ Finset.Icc 1 m, skmStep b i ≤ K₄ * (m : ℝ) ^ (1 - b) := by
          rw [hK4_eq, mul_assoc]
          exact (sum_skmStep_le_inv_one_sub_mul_tauClock hb0 m).trans
            (mul_le_mul_of_nonneg_left ((tauClock_skmStep_le_rpow hb0 hb_lt hm1).trans_eq
              (div_eq_inv_mul _ _)) (inv_nonneg.mpr (sub_pos.mpr (by
                simpa [skmStep_succ] using skmStep_lt_one hb0 1)).le))
        have hpow_le : (m : ℝ) ^ (-b / 2) * (m : ℝ) ^ (1 - b) ≤ 1 := by
          rw [← Real.rpow_add hm_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
        calc skmStep b m * ∑ i ∈ Finset.Icc 1 m, skmStep b i
            ≤ (Real.sqrt 2 * (m : ℝ) ^ (-b / 2) * Real.sqrt (skmStep b (m + 1))) *
                (K₄ * (m : ℝ) ^ (1 - b)) :=
              mul_le_mul hα_mul hsum_α (Finset.sum_nonneg fun _ _ ↦ skmStep_nonneg b _)
                (by positivity)
          _ = Real.sqrt 2 * K₄ * ((m : ℝ) ^ (-b / 2) * (m : ℝ) ^ (1 - b)) *
                Real.sqrt (skmStep b (m + 1)) := by ring
          _ ≤ Real.sqrt 2 * K₄ * 1 * Real.sqrt (skmStep b (m + 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity))
                hsqrt_pos.le
          _ = Real.sqrt 2 * K₄ * Real.sqrt (skmStep b (m + 1)) := by ring
      · have hK4_eq : K₄ = 32 := by dsimp only [K₄]; simp
        have hsum_α : ∑ i ∈ Finset.Icc 1 m, skmStep 1 i ≤ K₄ * (m : ℝ) ^ (1 / 8 : ℝ) := by
          rw [hK4_eq]
          linarith [sum_skmStep_le_two_mul_tauClock_one m,
            tauClock_skmStep_one_le_sixteen_rpow_cr hm1]
        have hpow_le : (m : ℝ) ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (1 / 8 : ℝ) ≤ 1 := by
          rw [← Real.rpow_add hm_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by norm_num)
        calc skmStep 1 m * ∑ i ∈ Finset.Icc 1 m, skmStep 1 i
            ≤ (Real.sqrt 2 * (m : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt (skmStep 1 (m + 1))) *
                (K₄ * (m : ℝ) ^ (1 / 8 : ℝ)) :=
              mul_le_mul hα_mul hsum_α (Finset.sum_nonneg fun _ _ ↦ skmStep_nonneg 1 _)
                (by positivity)
          _ = Real.sqrt 2 * K₄ * ((m : ℝ) ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (1 / 8 : ℝ)) *
                Real.sqrt (skmStep 1 (m + 1)) := by ring
          _ ≤ Real.sqrt 2 * K₄ * 1 * Real.sqrt (skmStep 1 (m + 1)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity))
                hsqrt_pos.le
          _ = Real.sqrt 2 * K₄ * Real.sqrt (skmStep 1 (m + 1)) := by ring
    calc C_e3 * skmStep b m * ∑ i ∈ Finset.Icc 1 m, skmStep b i * tauClock (skmStep b) i
        ≤ C_e3 * skmStep b m * (tauClock (skmStep b) m * ∑ i ∈ Finset.Icc 1 m, skmStep b i) :=
          mul_le_mul_of_nonneg_left hsum_i (mul_nonneg hCe3 (skmStep_nonneg b m))
      _ = C_e3 * tauClock (skmStep b) m * (skmStep b m * ∑ i ∈ Finset.Icc 1 m, skmStep b i) := by
          ring
      _ ≤ C_e3 * tauClock (skmStep b) m * (Real.sqrt 2 * K₄ * Real.sqrt (skmStep b (m + 1))) :=
          mul_le_mul_of_nonneg_left hα_sum (mul_nonneg hCe3 hτ_nn)
      _ = (Real.sqrt 2 * K₄ * C_e3) *
            (tauClock (skmStep b) m * Real.sqrt (skmStep b (m + 1))) := by ring
  rw [omegaSeq_def]
  have h1 := add_le_add (add_le_add (add_le_add hK1 hK2) hK3) hK4
  have h2 : (C_M + 2 * Real.sqrt 2 * C₁ * K₂ + Real.sqrt 2 * C_e2 + Real.sqrt 2 * K₄ * C_e3) *
      (tauClock (skmStep b) m * Real.sqrt (skmStep b (m + 1))) ≤
      C * (tauClock (skmStep b) m * Real.sqrt (skmStep b (m + 1))) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (mul_nonneg hτ_nn hsqrt_pos.le)
  exact h1.trans (by linarith [h2])

/-- `L^2(\mu)` membership of the noise tracker `U_n` for all `n : ℕ`. -/
theorem memLp_noiseTracker {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ) (n : ℕ) :
    MemLp (noiseTracker α
      (poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H α Y_seq e₁ x₀) Y_seq)
      (totalNonMartingale e₁
        (poissonErr2 (poissonLift H hU.deviationMatrix)
          (skmIterate H α Y_seq e₁ x₀) Y_seq)
        (poissonErr3 (poissonLift H hU.deviationMatrix)
          (skmIterate H α Y_seq e₁ x₀) Y_seq)) n) 2 μ := by
  let x := skmIterate H α Y_seq e₁ x₀
  let ν := poissonLift H hU.deviationMatrix
  let M := poissonMartingale P ν x Y_seq
  let e₂ := poissonErr2 ν x Y_seq
  let e₃ := poissonErr3 ν x Y_seq
  have hM_L2 : MemLp (barSum α M n) 2 μ := barSum_memLp_two_cr α (fun k hk ↦ by
    rw [← Nat.sub_add_cancel hk]; exact memLp_poissonMartingale hU hH α hx₀_L2 hY_ae he₁_L2 _) n
  have he1_L2 : MemLp (barSum α e₁ n) 2 μ := barSum_memLp_two_cr α he₁_L2 n
  have he2_L2 : MemLp (barSum α e₂ n) 2 μ := barSum_memLp_two_cr α (fun k hk ↦ by
    rw [← Nat.sub_add_cancel hk]; exact memLp_poissonErr2 hU hH α hx₀_L2 hY_ae he₁_L2 _) n
  have he3_L2 : MemLp (barSum α e₃ n) 2 μ := barSum_memLp_two_cr α (fun k hk ↦ by
    rw [← Nat.sub_add_cancel hk]; exact memLp_poissonErr3 hU hH α hx₀_L2 hY_ae he₁_L2 _) n
  have heq : noiseTracker α M (totalNonMartingale e₁ e₂ e₃) n =
      fun ω ↦ barSum α M n ω + barSum α e₁ n ω + barSum α e₂ n ω + barSum α e₃ n ω :=
    funext (noiseTracker_eq_barSum α M e₁ e₂ e₃ n)
  rw [heq]
  exact ((hM_L2.add he1_L2).add he2_L2).add he3_L2

/-- Integrability of `‖U_n‖` for all `n : ℕ`. -/
theorem integrable_norm_noiseTracker {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ) (n : ℕ) :
    Integrable (fun ω ↦ ‖noiseTracker α
      (poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H α Y_seq e₁ x₀) Y_seq)
      (totalNonMartingale e₁
        (poissonErr2 (poissonLift H hU.deviationMatrix)
          (skmIterate H α Y_seq e₁ x₀) Y_seq)
        (poissonErr3 (poissonLift H hU.deviationMatrix)
          (skmIterate H α Y_seq e₁ x₀) Y_seq)) n ω‖) μ :=
  ((memLp_noiseTracker hU hH α Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 n).integrable one_le_two).norm

/-- Expected noise-tracker decay bound `E[‖U_n‖] ≤ C τ_n √α_{n+1}` (`icml2025.tex:565-570`). -/
theorem integral_norm_noiseTracker_le {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    ∃ C > 0, ∀ n : ℕ,
      ∫ ω, ‖noiseTracker (skmStep b)
          (poissonMartingale P (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
          (totalNonMartingale e₁
            (poissonErr2 (poissonLift H hU.deviationMatrix)
              (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
            (poissonErr3 (poissonLift H hU.deviationMatrix)
              (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)) n ω‖ ∂μ ≤
        C * tauClock (skmStep b) n * Real.sqrt (skmStep b (n + 1)) := by
  have hb0 : 0 < b := by linarith
  have hY_ae : ∀ m, AEMeasurable (Y_seq (m + 1)) μ := fun m ↦
    ((hMC.adapted m).mono (𝒢.le m) le_rfl).aemeasurable
  let α := skmStep b
  let x := skmIterate H α Y_seq e₁ x₀
  let ν := poissonLift H hU.deviationMatrix
  let M := poissonMartingale P ν x Y_seq
  let e₂ := poissonErr2 ν x Y_seq
  let e₃ := poissonErr3 ν x Y_seq
  let U := noiseTracker α M (totalNonMartingale e₁ e₂ e₃)
  obtain ⟨C_M, hCM, hM_bd⟩ := integral_barSum_poissonMartingale_le
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC
  obtain ⟨C_e2, hCe2, he2_bd⟩ := integral_barSum_poissonErr2_le
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 he₁_sq
  obtain ⟨C_e3, hCe3, he3_bd⟩ := integral_barSum_poissonErr3_le
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 he₁_sq
  obtain ⟨C, hC, hω_bd⟩ := omegaSeq_le hb45 hb1 hCM hCe2 hCe3
    (m₁ := fun i ↦ ∫ ω, ‖e₁ i ω‖ ∂μ)
    (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (e1_first_moment_le_div_sqrt he₁_L2 he₁_sq)
  refine ⟨C, hC, fun n ↦ ?_⟩
  have hU_int := integrable_norm_noiseTracker hU hH α Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 n
  have hM_int : Integrable (fun ω ↦ ‖barSum α M n ω‖) μ :=
    ((barSum_memLp_two_cr α (fun k hk ↦ by
      rw [← Nat.sub_add_cancel hk]
      exact memLp_poissonMartingale hU hH α hx₀_L2 hY_ae he₁_L2 _) n).integrable one_le_two).norm
  have he1_int : Integrable (fun ω ↦ ‖barSum α e₁ n ω‖) μ :=
    ((barSum_memLp_two_cr α he₁_L2 n).integrable one_le_two).norm
  have he2_int : Integrable (fun ω ↦ ‖barSum α e₂ n ω‖) μ :=
    ((barSum_memLp_two_cr α (fun k hk ↦ by
      rw [← Nat.sub_add_cancel hk]
      exact memLp_poissonErr2 hU hH α hx₀_L2 hY_ae he₁_L2 _) n).integrable one_le_two).norm
  have he3_int : Integrable (fun ω ↦ ‖barSum α e₃ n ω‖) μ :=
    ((barSum_memLp_two_cr α (fun k hk ↦ by
      rw [← Nat.sub_add_cancel hk]
      exact memLp_poissonErr3 hU hH α hx₀_L2 hY_ae he₁_L2 _) n).integrable one_le_two).norm
  have hpt : ∀ ω, ‖U n ω‖ ≤ ‖barSum α M n ω‖ + ‖barSum α e₁ n ω‖ +
      ‖barSum α e₂ n ω‖ + ‖barSum α e₃ n ω‖ := fun ω ↦ by
    dsimp only [U]; rw [noiseTracker_eq_barSum]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have hint_tri := integral_mono hU_int (((hM_int.add he1_int).add he2_int).add he3_int) hpt
  simp only [Pi.add_apply] at hint_tri
  rw [integral_add (f := fun ω ↦ ‖barSum α M n ω‖ + ‖barSum α e₁ n ω‖ + ‖barSum α e₂ n ω‖)
      (g := fun ω ↦ ‖barSum α e₃ n ω‖) ((hM_int.add he1_int).add he2_int) he3_int,
    integral_add (f := fun ω ↦ ‖barSum α M n ω‖ + ‖barSum α e₁ n ω‖)
      (g := fun ω ↦ ‖barSum α e₂ n ω‖) (hM_int.add he1_int) he2_int,
    integral_add (f := fun ω ↦ ‖barSum α M n ω‖) (g := fun ω ↦ ‖barSum α e₁ n ω‖)
      hM_int he1_int] at hint_tri
  have he1_sum_int : ∫ ω, ‖barSum α e₁ n ω‖ ∂μ ≤
      ∑ i ∈ Finset.Icc 1 n, alphaProd α i n * ∫ ω, ‖e₁ i ω‖ ∂μ := by
    have hpt1 : ∀ ω, ‖barSum α e₁ n ω‖ ≤
        ∑ i ∈ Finset.Icc 1 n, alphaProd α i n * ‖e₁ i ω‖ := fun ω ↦ by
      rw [barSum_def]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [norm_smul,
        Real.norm_of_nonneg (alphaProd_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) i n)]
    have hrhs1 : Integrable (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, alphaProd α i n * ‖e₁ i ω‖) μ :=
      integrable_finsetSum _ fun i hi ↦
        ((he₁_L2 i (Finset.mem_Icc.mp hi).1).integrable one_le_two).norm.const_mul _
    have hm1 := integral_mono he1_int hrhs1 hpt1
    rw [integral_finsetSum _ fun i hi ↦
      ((he₁_L2 i (Finset.mem_Icc.mp hi).1).integrable one_le_two).norm.const_mul _] at hm1
    exact hm1.trans_eq (Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _)
  have hω_le : ∫ ω, ‖U n ω‖ ∂μ ≤
      omegaSeq b C_M C_e2 C_e3 (fun i ↦ ∫ ω, ‖e₁ i ω‖ ∂μ) n := by
    rw [omegaSeq_def]
    linarith [hint_tri, hM_bd n, he1_sum_int, he2_bd n, he3_bd n]
  exact hω_le.trans (hω_bd n)

/-- Summability of `α_{k+2} * E[‖U_{k+1}‖]` (`icml2025.tex:573-575`). -/
theorem summable_skmStep_mul_integral_norm_noiseTracker {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    Summable (fun k ↦ skmStep b (k + 2) * ∫ ω, ‖noiseTracker (skmStep b)
      (poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
      (totalNonMartingale e₁
        (poissonErr2 (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)
        (poissonErr3 (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq)) (k + 1) ω‖ ∂μ) := by
  obtain ⟨C, hC, hU_bd⟩ := integral_norm_noiseTracker_le
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC
  have hseries : Summable (fun k ↦
      skmStep b (k + 2) ^ (3 / 2 : ℝ) * tauClock (skmStep b) (k + 1)) := by
    have hs := (summable_nat_add_iff 2).mpr
      (summable_skmStep_rpow_three_halves_mul_tauClock_pred hb45 hb1)
    exact hs.congr fun k ↦ by rw [show k + 2 - 1 = k + 1 by omega]
  refine (hseries.mul_left C).of_nonneg_of_le (fun k ↦ mul_nonneg (skmStep_nonneg b (k + 2))
    (integral_nonneg fun _ ↦ norm_nonneg _)) fun k ↦ ?_
  have hrpow : skmStep b (k + 2) * Real.sqrt (skmStep b (k + 2)) =
      skmStep b (k + 2) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (skmStep_pos b (Nat.succ_ne_zero (k + 1))), Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left (hU_bd (k + 1)) (skmStep_nonneg b (k + 2))).trans_eq
    (by rw [← hrpow]; ring)

end NoiseTrackerMoments

/-! ### Expected Residual Convergence Rates (`thm:conv_rate`) -/

section MainRateTheorems

/-- Integrability of the stationary fixed-point residual `‖x_n - h(x_n)‖` for every `n : ℕ`. -/
theorem integrable_norm_sub_stationaryOp_skmIterate {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ) (n : ℕ) :
    Integrable (fun ω ↦ ‖skmIterate H α Y_seq e₁ x₀ n ω -
      stationaryOp H hU.stationary (skmIterate H α Y_seq e₁ x₀ n ω)‖) μ := by
  have : Nonempty Y := hU.nonempty
  set x := skmIterate H α Y_seq e₁ x₀
  set h := stationaryOp H hU.stationary
  have hx_L2 := memLp_skmIterate hH α hx₀_L2 hY_ae he₁_L2 n
  have hh_nonexp := stationaryOp_nonexpansive hH hU.isProbDist_stationary
  have hh_cont : Continuous h := Metric.continuous_iff.mpr fun u ε hε ↦
    ⟨ε, hε, fun v hv ↦ by rw [dist_eq_norm] at hv ⊢; exact (hh_nonexp v u).trans_lt hv⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖x n ω - h (x n ω)‖) μ :=
    (hx_L2.aestronglyMeasurable.sub
      (hh_cont.comp_aestronglyMeasurable hx_L2.aestronglyMeasurable)).norm
  have hdom : Integrable (fun ω ↦ 2 * ‖x n ω‖ + ‖h 0‖) μ :=
    ((hx_L2.integrable one_le_two).norm.const_mul 2).add (integrable_const _)
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have h1 := norm_sub_le (x n ω) (h (x n ω))
  have h2 : ‖h (x n ω)‖ ≤ ‖h (x n ω) - h 0‖ + ‖h 0‖ := by
    simpa using norm_add_le (h (x n ω) - h 0) (h 0)
  have h3 := hh_nonexp (x n ω) 0
  simp only [sub_zero] at h3
  linarith

private lemma inexactKM_dist_fixedPt_le_cr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    {α : ℕ → ℝ} {e z : ℕ → E} (hα0 : ∀ k ≥ 1, 0 ≤ α k) (hα1 : ∀ k ≥ 1, α k ≤ 1)
    (hstep : ∀ k, z (k + 1) = z k + α (k + 1) • (T (z k) - z k + e (k + 1)))
    {p : E} (hp : p ∈ Function.fixedPoints T) :
    ∀ n, ‖z n - p‖ ≤ ‖z 0 - p‖ + ∑ k ∈ Finset.Icc 1 n, α k * ‖e k‖ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hvec : z (n + 1) - p = (1 - α (n + 1)) • (z n - p) +
        α (n + 1) • (T (z n) - T p) + α (n + 1) • e (n + 1) := by
      rw [hstep n, Function.mem_fixedPoints_iff.mp hp]
      simp only [sub_smul, one_smul, smul_add, smul_sub]; abel
    have ha0 := hα0 (n + 1) (Nat.succ_pos n)
    have ha1 := hα1 (n + 1) (Nat.succ_pos n)
    have h1 := norm_add_le ((1 - α (n + 1)) • (z n - p) + α (n + 1) • (T (z n) - T p))
      (α (n + 1) • e (n + 1))
    have h2 := norm_add_le ((1 - α (n + 1)) • (z n - p)) (α (n + 1) • (T (z n) - T p))
    rw [norm_smul, Real.norm_of_nonneg ha0] at h1
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha1), norm_smul,
      Real.norm_of_nonneg ha0] at h2
    have hTnp := hT (z n) p
    rw [hvec, Icc_one_succ_cr, Finset.sum_insert (by simp)]
    nlinarith

private lemma isBigO_of_forall_ge_nonneg {f g : ℕ → ℝ} {N : ℕ} {C : ℝ}
    (hf : ∀ n ≥ N, 0 ≤ f n) (hg : ∀ n ≥ N, 0 ≤ g n)
    (hbd : ∀ n ≥ N, f n ≤ C * g n) : Asymptotics.IsBigO atTop f g := by
  refine Asymptotics.isBigO_iff.mpr ⟨C, (eventually_ge_atTop N).mono fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (hf n hn), Real.norm_of_nonneg (hg n hn)]
  exact hbd n hn

/-- Unichain finite-sample expected residual rate `O(1 / √τ_n)` (`thm:conv_rate`,
`icml2025.tex:526-585`). -/
theorem conv_rate_tauClock_of_unichain {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    (hfix : (Function.fixedPoints (stationaryOp H hU.stationary)).Nonempty)
    {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    (∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω -
          stationaryOp H hU.stationary (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω)‖ ∂μ ≤
        C / Real.sqrt (tauClock (skmStep b) n)) ∧
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ ∫ ω, ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω -
        stationaryOp H hU.stationary (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω)‖ ∂μ)
      (fun n : ℕ ↦ 1 / Real.sqrt (tauClock (skmStep b) n)) := by
  have hb0 : 0 < b := by linarith
  have hY_ae : ∀ m, AEMeasurable (Y_seq (m + 1)) μ := fun m ↦
    ((hMC.adapted m).mono (𝒢.le m) le_rfl).aemeasurable
  let α := skmStep b
  let ν := poissonLift H hU.deviationMatrix
  let x := skmIterate H α Y_seq e₁ x₀
  let M := poissonMartingale P ν x Y_seq
  let e₂ := poissonErr2 ν x Y_seq
  let e₃ := poissonErr3 ν x Y_seq
  let ξ := totalNonMartingale e₁ e₂ e₃
  let U := noiseTracker α M ξ
  let h := stationaryOp H hU.stationary
  let z : ℕ → Ω → E := fun n ω ↦ x n ω - U n ω
  let e : ℕ → Ω → E := fun n ω ↦ if n = 0 then 0 else h (x (n - 1) ω) - h (z (n - 1) ω)
  have hh_nonexp := stationaryOp_nonexpansive hH hU.isProbDist_stationary
  obtain ⟨p₀, hp₀⟩ := hfix
  have hU_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖U k ω‖) μ := fun k ↦
    integrable_norm_noiseTracker hU hH α Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 k
  obtain ⟨Cu, hCu, hU_bd⟩ := integral_norm_noiseTracker_le
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC
  obtain ⟨C₂, hC₂, hR2_bd⟩ := bravo_combo_sum_le hb45 hb1
    (fun k _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k _ ↦ hU_bd k)
  obtain ⟨K, hK, hR3_bd⟩ := tauClock_mul_sqrt_skmStep_le_div_sqrt_cr hb45 hb1
  have hsum_U := summable_skmStep_mul_integral_norm_noiseTracker
    hU hH hb45 hb1 Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC
  set S_U : ℝ := ∑' k : ℕ, α (k + 2) * ∫ ω, ‖U (k + 1) ω‖ ∂μ
  have hS_U : 0 ≤ S_U := tsum_nonneg fun k ↦ mul_nonneg (skmStep_nonneg b (k + 2))
    (integral_nonneg fun _ ↦ norm_nonneg _)
  have hx₀_p₀_int : Integrable (fun ω ↦ ‖x₀ ω - p₀‖) μ :=
    ((hx₀_L2.integrable one_le_two).sub (integrable_const p₀)).norm
  set Z : ℝ := 2 * (∫ ω, ‖x₀ ω - p₀‖ ∂μ) + S_U
  have hZ : 0 ≤ Z := add_nonneg (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ norm_nonneg _))
    hS_U
  set C : ℝ := Z / Real.sqrt Real.pi + C₂ + 2 * Cu * K + 1
  have hC : 0 < C := by positivity
  have hmain : ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖x n ω - h (x n ω)‖ ∂μ ≤ C / Real.sqrt (tauClock α n) := fun n hn ↦ by
    have hτn_pos : 0 < tauClock α n := tauClock_skmStep_pos_cr hb0 hn
    have hres_int := integrable_norm_sub_stationaryOp_skmIterate
      hU hH α Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 n
    let ζ_fn : Ω → ℝ := fun ω ↦ 2 * ‖x₀ ω - p₀‖ + ∑ k ∈ Finset.Icc 1 n, α k * ‖U (k - 1) ω‖
    let R2_fn : Ω → ℝ := fun ω ↦
      ∑ k ∈ Finset.Icc 2 n, 2 * α k * sigmaBound (tauClock α n - tauClock α k) * ‖U (k - 1) ω‖
    have hpt : ∀ ω, ‖x n ω - h (x n ω)‖ ≤
        ζ_fn ω * sigmaBound (tauClock α n) + R2_fn ω + 2 * ‖U n ω‖ := fun ω ↦ by
      have hz_ikm := skmIterate_sub_noiseTracker_eq_inexactKM (P := P) (d := hU.stationary)
        (H := H) (α := α) (Y_seq := Y_seq) (e₁ := e₁) (x₀ := x₀)
        (poissonLift_sub_markovLift hU H) ω
      have hstep : ∀ k, z (k + 1) ω =
          z k ω + α (k + 1) • (h (z k ω) - z k ω + e (k + 1) ω) := fun k ↦ by
        have hz1 : z (k + 1) ω = _ := hz_ikm (k + 1)
        have hz0 : z k ω = _ := hz_ikm k
        rw [hz1, Optimization.inexactKM_succ, ← hz0]
        simp only [e, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, sub_smul, one_smul,
          smul_add, smul_sub]; abel
      have he_le : ∀ k ≥ 1, ‖e k ω‖ ≤ ‖U (k - 1) ω‖ := fun k hk ↦ by
        dsimp only [e]; rw [ite_eq_right_iff.mpr (by omega)]
        exact (hh_nonexp (x (k - 1) ω) (z (k - 1) ω)).trans_eq (by dsimp only [z]; simp)
      have hζ : ∀ j ≤ n, ‖h (z j ω) - z 0 ω‖ ≤ ζ_fn ω := fun j hj ↦ by
        have hz_dist := inexactKM_dist_fixedPt_le_cr hh_nonexp (α := α)
          (e := fun k ↦ e k ω) (z := fun k ↦ z k ω)
          (fun k _ ↦ skmStep_nonneg b k) (fun k _ ↦ skmStep_le_one hb0.le k) hstep hp₀ j
        have hsum_j : ∑ k ∈ Finset.Icc 1 j, α k * ‖e k ω‖ ≤
            ∑ k ∈ Finset.Icc 1 n, α k * ‖U (k - 1) ω‖ :=
          (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (he_le k (Finset.mem_Icc.mp hk).1) (skmStep_nonneg b k)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj) fun k _ _ ↦
              mul_nonneg (skmStep_nonneg b k) (norm_nonneg _))
        have hz0 : z 0 ω = x₀ ω := by dsimp only [z, x, U]; simp
        have hp₀_eq : h p₀ = p₀ := Function.mem_fixedPoints_iff.mp hp₀
        have h1 : ‖h (z j ω) - z 0 ω‖ ≤ ‖h (z j ω) - h p₀‖ + ‖p₀ - x₀ ω‖ := by
          rw [hz0, show h (z j ω) - x₀ ω = (h (z j ω) - h p₀) + (p₀ - x₀ ω) by
            rw [hp₀_eq]; abel]
          exact norm_add_le _ _
        rw [norm_sub_rev p₀ (x₀ ω)] at h1
        have h2 := hh_nonexp (z j ω) p₀
        rw [hz0] at hz_dist
        dsimp only [ζ_fn]; linarith
      have hbravo := norm_sub_le_sigmaBound_of_inexactKM_step hh_nonexp (α := α)
        (e := fun k ↦ e k ω) (z := fun k ↦ z k ω)
        (fun k _ _ ↦ skmStep_nonneg b k) (fun k _ _ ↦ skmStep_le_one hb0.le k) hstep hζ
      have hsum_e : ∑ k ∈ Finset.Icc 1 n, 2 * α k * ‖e k ω‖ *
            sigmaBound (tauClock α n - tauClock α k) ≤ R2_fn ω := by
        have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hk1 : 2 * α 1 * ‖e 1 ω‖ * sigmaBound (tauClock α n - tauClock α 1) = 0 := by
          have : ‖e 1 ω‖ ≤ 0 := by simpa [U] using he_le 1 le_rfl
          simp [le_antisymm this (norm_nonneg _)]
        rw [hk1, zero_add]
        exact Finset.sum_le_sum fun k hk ↦ (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (he_le k (by have := (Finset.mem_Icc.mp hk).1; omega))
            (mul_nonneg zero_le_two (skmStep_nonneg b k))) (sigmaBound_nonneg _)).trans_eq
          (by ring)
      have htri : ‖x n ω - h (x n ω)‖ ≤ ‖z n ω - h (z n ω)‖ + 2 * ‖U n ω‖ := by
        have h1 : x n ω - h (x n ω) = (z n ω - h (z n ω)) + U n ω + (h (z n ω) - h (x n ω)) := by
          dsimp only [z]; abel
        have h2 := hh_nonexp (z n ω) (x n ω)
        rw [show z n ω - x n ω = -U n ω by dsimp only [z]; abel, norm_neg] at h2
        calc ‖x n ω - h (x n ω)‖
            ≤ ‖(z n ω - h (z n ω)) + U n ω‖ + ‖h (z n ω) - h (x n ω)‖ := by
              rw [h1]; exact norm_add_le _ _
          _ ≤ ‖z n ω - h (z n ω)‖ + ‖U n ω‖ + ‖U n ω‖ := add_le_add (norm_add_le _ _) h2
          _ = ‖z n ω - h (z n ω)‖ + 2 * ‖U n ω‖ := by ring
      linarith
    have hζ_int : Integrable ζ_fn μ :=
      (hx₀_p₀_int.const_mul 2).add (integrable_finsetSum _ fun k _ ↦ (hU_int (k - 1)).const_mul _)
    have hR2_int : Integrable R2_fn μ :=
      integrable_finsetSum _ fun k _ ↦ (hU_int (k - 1)).const_mul _
    have hrhs_int : Integrable (fun ω ↦
        ζ_fn ω * sigmaBound (tauClock α n) + R2_fn ω + 2 * ‖U n ω‖) μ :=
      ((hζ_int.mul_const _).add hR2_int).add ((hU_int n).const_mul 2)
    have hint_mono := integral_mono hres_int hrhs_int hpt
    have hζ_eq : ∫ ω, ζ_fn ω ∂μ =
        2 * (∫ ω, ‖x₀ ω - p₀‖ ∂μ) + ∑ k ∈ Finset.Icc 1 n, α k * ∫ ω, ‖U (k - 1) ω‖ ∂μ := by
      rw [integral_add (f := fun ω ↦ 2 * ‖x₀ ω - p₀‖)
          (g := fun ω ↦ ∑ k ∈ Finset.Icc 1 n, α k * ‖U (k - 1) ω‖) (hx₀_p₀_int.const_mul 2)
          (integrable_finsetSum _ fun k _ ↦ (hU_int (k - 1)).const_mul _),
        integral_const_mul, integral_finsetSum _ fun k _ ↦ (hU_int (k - 1)).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    have hsum_U_le : ∑ k ∈ Finset.Icc 1 n, α k * ∫ ω, ‖U (k - 1) ω‖ ∂μ ≤ S_U := by
      have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1z : α 1 * ∫ ω, ‖U 0 ω‖ ∂μ = 0 := by simp [U]
      rw [Nat.sub_self, h1z, zero_add]
      have hshift : ∑ k ∈ Finset.Icc 2 n, α k * ∫ ω, ‖U (k - 1) ω‖ ∂μ =
          ∑ j ∈ Finset.range (n - 1), α (j + 2) * ∫ ω, ‖U (j + 1) ω‖ ∂μ :=
        Finset.sum_bij (fun k _ ↦ k - 2)
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
          (fun j hj ↦ ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega,
            by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun k hk ↦ by
            have := (Finset.mem_Icc.mp hk).1
            rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega])
      rw [hshift]
      exact hsum_U.sum_le_tsum _ fun j _ ↦
        mul_nonneg (skmStep_nonneg b (j + 2)) (integral_nonneg fun _ ↦ norm_nonneg _)
    have hrhs_eval : ∫ ω, (ζ_fn ω * sigmaBound (tauClock α n) + R2_fn ω + 2 * ‖U n ω‖) ∂μ =
        (∫ ω, ζ_fn ω ∂μ) * sigmaBound (tauClock α n) +
          ∑ k ∈ Finset.Icc 2 n,
            2 * α k * sigmaBound (tauClock α n - tauClock α k) * (∫ ω, ‖U (k - 1) ω‖ ∂μ) +
          2 * ∫ ω, ‖U n ω‖ ∂μ := by
      rw [integral_add (f := fun ω ↦ ζ_fn ω * sigmaBound (tauClock α n) + R2_fn ω)
          (g := fun ω ↦ 2 * ‖U n ω‖) ((hζ_int.mul_const _).add hR2_int) ((hU_int n).const_mul 2),
        integral_add (f := fun ω ↦ ζ_fn ω * sigmaBound (tauClock α n))
          (g := R2_fn) (hζ_int.mul_const _) hR2_int,
        integral_mul_const, integral_const_mul,
        integral_finsetSum _ fun k _ ↦ (hU_int (k - 1)).const_mul _]
      congr 2; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    have hσ_le : sigmaBound (tauClock α n) ≤ (1 / Real.sqrt Real.pi) / Real.sqrt (tauClock α n) :=
      (sigmaBound_le_inv_sqrt hτn_pos).trans_eq (by
        rw [Real.sqrt_mul Real.pi_pos.le, one_div, one_div, mul_inv, div_eq_mul_inv])
    have hR1 : (∫ ω, ζ_fn ω ∂μ) * sigmaBound (tauClock α n) ≤
        (Z / Real.sqrt Real.pi) / Real.sqrt (tauClock α n) :=
      (mul_le_mul (by rw [hζ_eq]; exact add_le_add le_rfl hsum_U_le) hσ_le
        (sigmaBound_nonneg _) hZ).trans_eq (by ring)
    have hR2 : ∑ k ∈ Finset.Icc 2 n,
          2 * α k * sigmaBound (tauClock α n - tauClock α k) * (∫ ω, ‖U (k - 1) ω‖ ∂μ) ≤
        C₂ / Real.sqrt (tauClock α n) := hR2_bd n hn
    have hR3 : 2 * ∫ ω, ‖U n ω‖ ∂μ ≤ (2 * Cu * K) / Real.sqrt (tauClock α n) := by
      have h1 : 2 * ∫ ω, ‖U n ω‖ ∂μ ≤
          2 * Cu * (tauClock (skmStep b) n * Real.sqrt (skmStep b (n + 1))) :=
        (mul_le_mul_of_nonneg_left (hU_bd n) zero_le_two).trans_eq (by ring)
      exact h1.trans ((mul_le_mul_of_nonneg_left (hR3_bd n hn) (by positivity)).trans_eq (by ring))
    have hsum_bd :
        (Z / Real.sqrt Real.pi) / Real.sqrt (tauClock α n) + C₂ / Real.sqrt (tauClock α n) +
          (2 * Cu * K) / Real.sqrt (tauClock α n) ≤
        C / Real.sqrt (tauClock α n) := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (Real.sqrt_nonneg _)
    linarith [hint_mono, hrhs_eval, hR1, hR2, hR3, hsum_bd]
  refine ⟨⟨C, hC, hmain⟩, isBigO_of_forall_ge_nonneg (C := C) (N := 1)
    (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun _ _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _)) fun n hn ↦ ?_⟩
  simpa only [mul_one_div] using hmain n hn

/-- **Finite-sample convergence rate (`thm:conv_rate`, `icml2025.tex:526-585`)** in `O(1 / √τ_n)`
form. -/
theorem conv_rate_tauClock {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    (hfix : (Function.fixedPoints (stationaryOp H (hIrr.isUnichain hStoch).stationary)).Nonempty)
    {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hStoch.toRowStochastic) μ) :
    (∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω -
          stationaryOp H (hIrr.isUnichain hStoch).stationary
            (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω)‖ ∂μ ≤
        C / Real.sqrt (tauClock (skmStep b) n)) ∧
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ ∫ ω, ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω -
        stationaryOp H (hIrr.isUnichain hStoch).stationary
          (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω)‖ ∂μ)
      (fun n : ℕ ↦ 1 / Real.sqrt (tauClock (skmStep b) n)) :=
  conv_rate_tauClock_of_unichain (hIrr.isUnichain hStoch) hH hfix hb45 hb1
    Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC

/-- Unichain finite-sample polynomial residual rate `O(1 / √(n^{1-b}))` for `4 / 5 < b < 1`
(`thm:conv_rate`, `icml2025.tex:530`). -/
theorem conv_rate_rpow_of_unichain {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    (hfix : (Function.fixedPoints (stationaryOp H hU.stationary)).Nonempty)
    {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b < 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    (∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω -
          stationaryOp H hU.stationary (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω)‖ ∂μ ≤
        C / Real.sqrt ((n : ℝ) ^ (1 - b))) ∧
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ ∫ ω, ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω -
        stationaryOp H hU.stationary (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω)‖ ∂μ)
      (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) ^ (1 - b))) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨C₀, hC₀, hrate⟩ := (conv_rate_tauClock_of_unichain
    hU hH hfix hb45 hb1.le Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC).1
  obtain ⟨c, hc, hτ_lo⟩ := rpow_le_tauClock_skmStep hb0
  have hC_pos : 0 < C₀ / Real.sqrt c := div_pos hC₀ (Real.sqrt_pos.mpr hc)
  have hbd : ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω -
          stationaryOp H hU.stationary (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω)‖ ∂μ ≤
        (C₀ / Real.sqrt c) / Real.sqrt ((n : ℝ) ^ (1 - b)) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_le : Real.sqrt c * Real.sqrt ((n : ℝ) ^ (1 - b)) ≤
        Real.sqrt (tauClock (skmStep b) n) := by
      rw [← Real.sqrt_mul hc.le]
      exact Real.sqrt_le_sqrt (hτ_lo n hn)
    have hsqrt_prod_pos : 0 < Real.sqrt c * Real.sqrt ((n : ℝ) ^ (1 - b)) :=
      mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hn_pos (1 - b)))
    exact (hrate n hn).trans
      ((div_le_div_of_nonneg_left hC₀.le hsqrt_prod_pos hsqrt_le).trans_eq (by
        rw [div_div]))
  refine ⟨⟨C₀ / Real.sqrt c, hC_pos, hbd⟩,
    isBigO_of_forall_ge_nonneg (C := C₀ / Real.sqrt c) (N := 1)
      (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun _ _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _)) fun n hn ↦ ?_⟩
  simpa only [mul_one_div] using hbd n hn

/-- **Finite-sample polynomial convergence rate (`thm:conv_rate`, `icml2025.tex:530`)**:
`O(1 / √(n^{1-b}))` for `4 / 5 < b < 1`. -/
theorem conv_rate_rpow {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    (hfix : (Function.fixedPoints (stationaryOp H (hIrr.isUnichain hStoch).stationary)).Nonempty)
    {b : ℝ} (hb45 : 4 / 5 < b) (hb1 : b < 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hStoch.toRowStochastic) μ) :
    (∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω -
          stationaryOp H (hIrr.isUnichain hStoch).stationary
            (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω)‖ ∂μ ≤
        C / Real.sqrt ((n : ℝ) ^ (1 - b))) ∧
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ ∫ ω, ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω -
        stationaryOp H (hIrr.isUnichain hStoch).stationary
          (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω)‖ ∂μ)
      (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) ^ (1 - b))) :=
  conv_rate_rpow_of_unichain (hIrr.isUnichain hStoch) hH hfix hb45 hb1
    Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC

/-- Unichain finite-sample logarithmic residual rate `O(1 / √(log n))` for `b = 1`
(`thm:conv_rate`, `icml2025.tex:531`). -/
theorem conv_rate_log_of_unichain {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    (hfix : (Function.fixedPoints (stationaryOp H hU.stationary)).Nonempty)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    (∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∫ ω, ‖skmIterate H (skmStep 1) Y_seq e₁ x₀ n ω -
          stationaryOp H hU.stationary (skmIterate H (skmStep 1) Y_seq e₁ x₀ n ω)‖ ∂μ ≤
        C / Real.sqrt (Real.log n)) ∧
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ ∫ ω, ‖skmIterate H (skmStep 1) Y_seq e₁ x₀ n ω -
        stationaryOp H hU.stationary (skmIterate H (skmStep 1) Y_seq e₁ x₀ n ω)‖ ∂μ)
      (fun n : ℕ ↦ 1 / Real.sqrt (Real.log n)) := by
  obtain ⟨C₀, hC₀, hrate⟩ := (conv_rate_tauClock_of_unichain hU hH hfix
    (by norm_num : (4 / 5 : ℝ) < 1) le_rfl
    Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC).1
  obtain ⟨c, hc, hτ_lo⟩ := log_le_tauClock_skmStep_one
  have hC_pos : 0 < C₀ / Real.sqrt c := div_pos hC₀ (Real.sqrt_pos.mpr hc)
  have hbd : ∀ n : ℕ, 2 ≤ n →
      ∫ ω, ‖skmIterate H (skmStep 1) Y_seq e₁ x₀ n ω -
          stationaryOp H hU.stationary (skmIterate H (skmStep 1) Y_seq e₁ x₀ n ω)‖ ∂μ ≤
        (C₀ / Real.sqrt c) / Real.sqrt (Real.log n) := fun n hn ↦ by
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsqrt_le : Real.sqrt c * Real.sqrt (Real.log n) ≤
        Real.sqrt (tauClock (skmStep 1) n) := by
      rw [← Real.sqrt_mul hc.le]
      exact Real.sqrt_le_sqrt (hτ_lo n hn)
    have hsqrt_prod_pos : 0 < Real.sqrt c * Real.sqrt (Real.log n) :=
      mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hlog_pos)
    exact (hrate n (by omega)).trans
      ((div_le_div_of_nonneg_left hC₀.le hsqrt_prod_pos hsqrt_le).trans_eq (by rw [div_div]))
  refine ⟨⟨C₀ / Real.sqrt c, hC_pos, hbd⟩,
    isBigO_of_forall_ge_nonneg (C := C₀ / Real.sqrt c) (N := 2)
      (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun _ _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _)) fun n hn ↦ ?_⟩
  simpa only [mul_one_div] using hbd n hn

/-- **Finite-sample logarithmic convergence rate (`thm:conv_rate`, `icml2025.tex:531`)**:
`O(1 / √(log n))` for `b = 1`. -/
theorem conv_rate_log {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    (hfix : (Function.fixedPoints (stationaryOp H (hIrr.isUnichain hStoch).stationary)).Nonempty)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ))
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hStoch.toRowStochastic) μ) :
    (∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∫ ω, ‖skmIterate H (skmStep 1) Y_seq e₁ x₀ n ω -
          stationaryOp H (hIrr.isUnichain hStoch).stationary
            (skmIterate H (skmStep 1) Y_seq e₁ x₀ n ω)‖ ∂μ ≤
        C / Real.sqrt (Real.log n)) ∧
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ ∫ ω, ‖skmIterate H (skmStep 1) Y_seq e₁ x₀ n ω -
        stationaryOp H (hIrr.isUnichain hStoch).stationary
          (skmIterate H (skmStep 1) Y_seq e₁ x₀ n ω)‖ ∂μ)
      (fun n : ℕ ↦ 1 / Real.sqrt (Real.log n)) :=
  conv_rate_log_of_unichain (hIrr.isUnichain hStoch) hH hfix
    Y_seq e₁ x₀ hx₀_meas hx₀_L2 he₁_meas he₁_L2 he₁_sq hMC

end MainRateTheorems

end Papers.arxiv_2409_19546
