module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Analytic.PolyaVinogradov
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2409_13368.Defs

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Sieve.LinearFormSieve
import Mathlib.NumberTheory.Primorial

/-!
# Arithmetic Progression Lower Bounds and Selberg Sieve Upper Bounds for Goldbach Convolutions

Analytic and sieve ingredients for Section 5 of Thi Thu Nguyen, *Goldbach representations with
several primes* (`arXiv:2409.13368v1`), under standard Lean axioms:

1. **Part A (`exists_primorial_psiMod_lower_bound`, `exists_primorial_exceeds_linear`)**:
   Primorial `q = primorial ⌊log (log x)⌋₊` bounds via Mertens' second theorem and Siegel–Walfisz
   on `Chebyshev.psiMod`, plus linear-growth lower bounds for `primorial ⌊x⌋₊`.
2. **Part B (`exists_goldbachWeight_two_le`, `exists_goldbachWeight_three_le`,
   `exists_goldbachWeight_le_of_three_le`)**: Selberg sieve bound for `G_2` and `O_k(n^{k - 1})`
   bounds for `k ≥ 3`.

* **Source correspondence** (`arXiv:2409.13368v1`): Section 5 Siegel–Walfisz progression lower
  bound and Selberg sieve upper bounds for `G_k(n)` (`k ≥ 2`).
* **Source discrepancies**: Section 5 cites `∏_{p < x} p` and claims `G_k(n) = Ω(n^{k - 1} log
  log n)`
  for all `k ≥ 2`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_13368

open ArithmeticFunction Finset Real

/-! ### Part A: Arithmetic Progression Lower Bound and Primorial Growth -/

private lemma vonMangoldt_le_log_of_le {k N : ℕ} (hkN : k ≤ N) :
    vonMangoldt k ≤ Real.log N := by
  rcases k.eq_zero_or_pos with rfl | hk0
  · simp [Real.log_natCast_nonneg N]
  · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hkN))

private lemma sum_Icc_not_prime_vonMangoldt_le {n : ℕ} (hn1 : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, if ¬ k.Prime then vonMangoldt k else 0) ≤
      2 * Real.sqrt (n : ℝ) * Real.log n := by
  have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := by ext k; simp; omega
  rw [hIcc, ← Finset.sum_filter, ← Nat.floor_natCast (R := ℝ) n,
    ← Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hn1)

private lemma sqrt_le_self_of_one_le {y : ℝ} (hy : 1 ≤ y) : Real.sqrt y ≤ y :=
  le_of_pow_le_pow_left₀ two_ne_zero (zero_le_one.trans hy)
    (by rw [Real.sq_sqrt (zero_le_one.trans hy)]; nlinarith)

private lemma log_le_inv_rpow {c y : ℝ} (hc : 0 < c) (hy : 0 < y) : Real.log y ≤ c⁻¹ * y ^ c := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy c)
  rw [Real.log_rpow hy] at h1; exact (le_inv_mul_iff₀ hc).mpr (by linarith)

private lemma log_sq_le_sixteen_sqrt {y : ℝ} (hy : 1 ≤ y) :
    (Real.log y) ^ 2 ≤ 16 * Real.sqrt y := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have h1 := log_le_inv_rpow (by norm_num : (0 : ℝ) < 1 / 4) hy0; norm_num at h1
  refine (pow_le_pow_left₀ (Real.log_nonneg hy) h1 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (y ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]
  norm_num

private lemma log_sq_le_sixtyfour_rpow_quarter {y : ℝ} (hy : 1 ≤ y) :
    (Real.log y) ^ 2 ≤ 64 * y ^ (1 / 4 : ℝ) := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have h1 := log_le_inv_rpow (by norm_num : (0 : ℝ) < 1 / 8) hy0; norm_num at h1
  refine (pow_le_pow_left₀ (Real.log_nonneg hy) h1 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (y ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hy0.le]; norm_num

private lemma log_sq_mul_rpow_half_le {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x * (Real.log x) ^ 2 ≤ 64 * x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  calc Real.sqrt x * (Real.log x) ^ 2 ≤ x ^ (1 / 2 : ℝ) * (64 * x ^ (1 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (log_sq_le_sixtyfour_rpow_quarter hx) (by positivity)
    _ = 64 * x ^ (3 / 4 : ℝ) := by rw [mul_left_comm, ← Real.rpow_add hx0]; norm_num
    _ ≤ 64 * x := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hx (by norm_num))
        (by norm_num)

private lemma prod_primeFactors_inv_one_sub_inv_eq_div_totient {q : ℕ} (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))⁻¹) = (q : ℝ) / (q.totient : ℝ) := by
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [Finset.prod_inv_distrib, inv_eq_one_div,
    div_eq_div_iff (right_ne_zero_of_mul (htot ▸ htot_pos.ne')) htot_pos.ne',
    one_mul, htot, mul_comm]

private lemma totient_ratio_primorial_ge {u : ℝ} (hu : 4 ≤ u) :
    Real.exp (-|EulerProduct.meisselMertensConstant| - 16) * Real.log u ≤
      ((primorial ⌊u⌋₊ : ℝ) / ((primorial ⌊u⌋₊).totient : ℝ)) := by
  let M : ℕ := ⌊u⌋₊; let q : ℕ := primorial M
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_floor hu
  have hM_pos : (0 : ℝ) < M := by linarith
  have htot_eq : (q : ℝ) / (q.totient : ℝ) = ∏ p ∈ Nat.primesLE M, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [← prod_primeFactors_inv_one_sub_inv_eq_div_totient (primorial_pos M),
      primeFactors_primorial]
  have hlog_prod :
      EulerProduct.mertensSecondSum (M : ℝ) ≤ Real.log ((q : ℝ) / (q.totient : ℝ)) := by
    have hinv_ne : ∀ p ∈ Nat.primesLE M, (1 - 1 / (p : ℝ))⁻¹ ≠ 0 := fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
      exact inv_ne_zero (by linarith)
    rw [htot_eq, EulerProduct.mertensSecondSum_eq, Nat.floor_natCast, Real.log_prod hinv_ne]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
    rw [Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - 1 / (p : ℝ))]
  have hmert :=
    (abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (by linarith : (2 : ℝ) ≤ M))).1
  have hlogM_gt1 : 1 < Real.log (M : ℝ) := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < M)
  have h15 : 15 / Real.log (M : ℝ) ≤ 15 := div_le_self (by norm_num) hlogM_gt1.le
  have hlog_u_le : Real.log u ≤ 1 + Real.log (M : ℝ) :=
    (Real.log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one u] : u ≤ 2 * (M : ℝ))).trans
      (by rw [Real.log_mul two_ne_zero hM_pos.ne']; linarith [Real.log_two_lt_d9])
  have hlog_log_u : Real.log (Real.log u) ≤ 1 + Real.log (Real.log (M : ℝ)) :=
    (Real.log_le_log (Real.log_pos (by linarith))
      (by linarith : Real.log u ≤ 2 * Real.log (M : ℝ))).trans
      (by rw [Real.log_mul two_ne_zero (by linarith)]; linarith [Real.log_two_lt_d9])
  have hB := neg_abs_le EulerProduct.meisselMertensConstant
  have hq_ratio_pos : (0 : ℝ) < (q : ℝ) / (q.totient : ℝ) :=
    div_pos (by exact_mod_cast primorial_pos M)
      (by exact_mod_cast Nat.totient_pos.mpr (primorial_pos M))
  calc Real.exp (-|EulerProduct.meisselMertensConstant| - 16) * Real.log u
      = Real.exp (Real.log (Real.log u) + (-|EulerProduct.meisselMertensConstant| - 16)) := by
        rw [Real.exp_add, Real.exp_log (Real.log_pos (by linarith)), mul_comm]
    _ ≤ (q : ℝ) / (q.totient : ℝ) :=
        (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hq_ratio_pos)

/-- Primorial arithmetic progression lower bound: there exist `c > 0` and `X₀ ≥ 16` such that
for all `x ≥ X₀`, there is a squarefree modulus `q` with `1 ≤ q ≤ ⌊x⌋₊`,
`q ≤ (Real.log (2 * x)) ^ (2 : ℝ)`,
`c * Real.log (Real.log (Real.log x)) ≤ (q : ℝ) / (q.totient : ℝ)`, and
`Chebyshev.psiMod q (a : ZMod q) (2 * x) ≥ x / (2 * (q.totient : ℝ))` for every `a` coprime to
`q`. -/
theorem exists_primorial_psiMod_lower_bound :
    ∃ c > 0, ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ q : ℕ, Squarefree q ∧ 1 ≤ q ∧ q ≤ ⌊x⌋₊ ∧ (q : ℝ) ≤ (Real.log (2 * x)) ^ (2 : ℝ) ∧
        c * Real.log (Real.log (Real.log x)) ≤ (q : ℝ) / (q.totient : ℝ) ∧
        ∀ a : ℕ, Nat.Coprime a q →
          x / (2 * (q.totient : ℝ)) ≤ Chebyshev.psiMod q (a : ZMod q) (2 * x) := by
  obtain ⟨C, _, hSW⟩ := MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_psiMod 2
    (by norm_num)
  let c : ℝ := Real.exp (-|EulerProduct.meisselMertensConstant| - 16)
  let T : ℝ := max 4 ((2 * C) ^ 2); let X₀ : ℝ := max 2048 (Real.exp (Real.exp T))
  refine ⟨c, Real.exp_pos _, X₀, le_trans (by norm_num : (16 : ℝ) ≤ 2048) (le_max_left _ _),
    fun x hx ↦ ?_⟩
  have hx2048 : 2048 ≤ x := (le_max_left _ _).trans hx; let u : ℝ := Real.log (Real.log x)
  have hu_ge_T : T ≤ u := by
    have hlogx : Real.exp T ≤ Real.log x :=
      (Real.le_log_iff_exp_le (by linarith)).mpr ((le_max_right _ _).trans hx)
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos T) hlogx)).mpr hlogx
  have hu4 : 4 ≤ u := (le_max_left _ _).trans hu_ge_T; have hlogx_gt1 : 1 < Real.log x := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < x)
  have hlog2x_gt1 : 1 < Real.log (2 * x) :=
    hlogx_gt1.trans (Real.log_lt_log (by linarith) (by linarith))
  have hlog2x_pos : 0 < Real.log (2 * x) := zero_lt_one.trans hlog2x_gt1
  let M : ℕ := ⌊u⌋₊; let q : ℕ := primorial M; have hq_pos : 1 ≤ q := primorial_pos M
  have hq_le_rpow32 : (q : ℝ) ≤ (Real.log (2 * x)) ^ (3 / 2 : ℝ) := by
    have hq4 : (q : ℝ) ≤ (4 : ℝ) ^ M := by exact_mod_cast primorial_le_four_pow M
    have h4M : (4 : ℝ) ^ M ≤ Real.exp (u * Real.log 4) := by
      rw [← Real.rpow_natCast (4 : ℝ) M, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith : 0 ≤ u))
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)))
    have hlog4 : Real.log 4 ≤ 3 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have hrpow_le : (Real.log x) ^ Real.log 4 ≤ (Real.log (2 * x)) ^ (3 / 2 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le hlog4).trans
        (Real.rpow_le_rpow (by linarith) (Real.log_le_log (by linarith) (by linarith))
          (by norm_num))
    exact hq4.trans (h4M.trans ((Real.rpow_def_of_pos (zero_lt_one.trans hlogx_gt1) _).symm ▸
      hrpow_le))
  have hq_le_rpow2 : (q : ℝ) ≤ (Real.log (2 * x)) ^ (2 : ℝ) :=
    hq_le_rpow32.trans (Real.rpow_le_rpow_of_exponent_le hlog2x_gt1.le (by norm_num))
  have hlog2x_sq_le : (Real.log (2 * x)) ^ (2 : ℝ) ≤ x / 2 := by
    rw [Real.rpow_two]; have h1 := log_sq_le_sixteen_sqrt (by linarith : (1 : ℝ) ≤ 2 * x)
    have hsqrt : 16 * Real.sqrt (2 * x) ≤ x / 2 := le_of_pow_le_pow_left₀ two_ne_zero
      (by positivity) (by rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith)
    linarith
  refine ⟨q, squarefree_primorial M, hq_pos,
    Nat.le_floor (by linarith [hq_le_rpow2.trans hlog2x_sq_le]),
    hq_le_rpow2, totient_ratio_primorial_ge hu4, fun a ha ↦ ?_⟩
  let hnq : NeZero q := ⟨by omega⟩
  have hsw := (abs_le.mp (@hSW (2 * x) (by linarith) q hnq hq_le_rpow2 (a : ZMod q)
    ((ZMod.isUnit_iff_coprime a q).mpr ha))).1
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq_pos
  have hsqrt_log2x : 2 * C ≤ (Real.log (2 * x)) ^ (1 / 2 : ℝ) := by
    have h2C_le_u : (2 * C) ^ 2 ≤ Real.log (2 * x) := by
      have : (2 * C) ^ 2 ≤ u := (le_max_right _ _).trans hu_ge_T
      have hu_lt : u ≤ Real.log (2 * x) :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlogx_gt1)).trans
          (by linarith [Real.log_le_log (by linarith : (0 : ℝ) < x) (by linarith : x ≤ 2 * x)])
      linarith
    calc 2 * C = ((2 * C) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (2 * C) 2, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (Real.log (2 * x)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2C_le_u (by norm_num)
  have herr_le : C * (2 * x) / (Real.log (2 * x)) ^ (2 : ℝ) ≤ x / (q.totient : ℝ) := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlog2x_pos _) htot_pos,
      show (Real.log (2 * x)) ^ (2 : ℝ) =
        (Real.log (2 * x)) ^ (1 / 2 : ℝ) * (Real.log (2 * x)) ^ (3 / 2 : ℝ) by
        rw [← Real.rpow_add hlog2x_pos]; norm_num]
    calc C * (2 * x) * (q.totient : ℝ) = x * ((2 * C) * (q.totient : ℝ)) := by ring
      _ ≤ x * ((Real.log (2 * x)) ^ (1 / 2 : ℝ) * (Real.log (2 * x)) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsqrt_log2x
          ((Nat.cast_le.mpr (Nat.totient_le q)).trans hq_le_rpow32) htot_pos.le (by positivity))
          (by linarith)
  have hhalf : x / (2 * (q.totient : ℝ)) ≤ x / (q.totient : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) htot_pos]; nlinarith
  have h2div : 2 * x / (q.totient : ℝ) = x / (q.totient : ℝ) + x / (q.totient : ℝ) := by ring
  linarith

/-- For every `k : ℕ`, the full primorial `primorial ⌊x⌋₊` exceeds `2 * k * x` for all
sufficiently large `x : ℝ`. -/
theorem exists_primorial_exceeds_linear (k : ℕ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → 2 * (k : ℝ) * x < (primorial ⌊x⌋₊ : ℝ) := by
  let B : ℝ := max (2 ^ 48 : ℝ) ((192 * ((k : ℝ) + 1)) ^ 2)
  refine ⟨B, le_trans (by norm_num : (1 : ℝ) ≤ 2 ^ 48) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx48 : (2 ^ 48 : ℝ) ≤ x := (le_max_left _ _).trans hx; norm_num at hx48
  have hx_k : (192 * ((k : ℝ) + 1)) ^ 2 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  let y : ℝ := x / 16; have hy_pos : 0 < y := by dsimp only [y]; linarith
  have hsum := Real.sum_le_exp_of_nonneg hy_pos.le 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  simp only [Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one] at hsum
  have hy3 : y ^ 3 / 6 ≤ Real.exp y := by
    have : 0 ≤ 1 + y / 1 + y ^ 2 / (2 * 1) := (by positivity); linarith
  have hy_sixth : 2 * ((k : ℝ) + 1) ≤ y / 6 := by
    have h1 : 192 * ((k : ℝ) + 1) ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 192 * ((k : ℝ) + 1))]
      exact Real.sqrt_le_sqrt hx_k
    have h2 := sqrt_le_self_of_one_le hx1; dsimp only [y]; linarith
  have hx_le_y2 : x ≤ y ^ 2 := by dsimp only [y]; nlinarith
  have hsqrt_log : 2 * Real.sqrt x * Real.log x ≤ x / 16 := by
    have hlog := log_le_inv_rpow (by norm_num : (0 : ℝ) < 1 / 4) hx_pos; norm_num at hlog
    have h4 : (8 * x ^ (3 / 4 : ℝ)) ^ 4 ≤ (x / 16) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]
      norm_num; nlinarith [pow_pos hx_pos 3]
    have h8 : 8 * x ^ (3 / 4 : ℝ) ≤ x / 16 := le_of_pow_le_pow_left₀ (by decide) (by positivity) h4
    have hmul : 2 * Real.sqrt x * Real.log x ≤ 8 * x ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq
        (by rw [mul_mul_mul_comm, ← Real.rpow_add hx_pos]; norm_num)
    linarith
  have hlogx2 : Real.log (x + 2) ≤ x / 16 := by
    have h1 := log_le_inv_rpow (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < x + 2)
    norm_num at h1
    have h2 : (2 * (x + 2) ^ (1 / 2 : ℝ)) ^ 2 ≤ (x / 16) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((x + 2) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
      norm_num; nlinarith
    linarith [le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2]
  have htheta_ge : y ≤ Chebyshev.theta x := by
    dsimp only [y]; have hth := Chebyshev.theta_ge' hx1
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hmul := mul_le_mul_of_nonneg_left hlog2 (by linarith : 0 ≤ x - 1); linarith
  calc 2 * (k : ℝ) * x < 2 * ((k : ℝ) + 1) * x := by nlinarith
    _ ≤ (y / 6) * y ^ 2 := mul_le_mul hy_sixth hx_le_y2 hx_pos.le (by positivity)
    _ = y ^ 3 / 6 := by ring
    _ ≤ Real.exp y := hy3
    _ ≤ Real.exp (Chebyshev.theta x) := Real.exp_le_exp.mpr htheta_ge
    _ = (primorial ⌊x⌋₊ : ℝ) := by
        rw [Chebyshev.theta_eq_log_primorial]
        exact Real.exp_log (by exact_mod_cast primorial_pos _)

/-! ### Part B (Step 1): Two-Form Selberg Sieve Bound for `goldbachWeight 2` -/

private lemma one_div_succ_sq_le {x : ℝ} (hx : 0 < x) : 1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  have h1 : 1 / (x + 1) ^ 2 ≤ 1 / (x * (x + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h2 : 1 / (x * (x + 1)) = 1 / x - 1 / (x + 1) := by
    have hx0 : x ≠ 0 := hx.ne'; have hx1 : x + 1 ≠ 0 := (by linarith); field_simp; ring
  linarith

private lemma sum_Ioc_one_div_sq_le_inv {D N : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ Finset.Ioc D N, 1 / (d : ℝ) ^ 2) ≤ 1 / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  suffices h : ∀ M : ℕ, (∑ d ∈ Finset.Ioc D M, 1 / (d : ℝ) ^ 2) ≤
      1 / (D : ℝ) - 1 / (max (D : ℝ) (M : ℝ)) by
    have : 0 ≤ 1 / (max (D : ℝ) (N : ℝ)) := (by positivity); linarith [h N]
  intro M; induction M with
  | zero => simp
  | succ m ih =>
    by_cases hDm : m + 1 ≤ D
    · rw [Finset.Ioc_eq_empty (by omega : ¬ D < m + 1), max_eq_left (by exact_mod_cast hDm)]; simp
    · push Not at hDm
      have hsplit : Finset.Ioc D (m + 1) = insert (m + 1) (Finset.Ioc D m) := by ext; simp; omega
      rw [hsplit, Finset.sum_insert (by simp),
        max_eq_right (by exact_mod_cast (by omega : D ≤ m + 1))]
      rw [max_eq_right (by exact_mod_cast (by omega : D ≤ m))] at ih; push_cast
      linarith [one_div_succ_sq_le (by exact_mod_cast (by omega : 1 ≤ m) : (0 : ℝ) < m)]

private lemma sum_Icc_one_div_sq_le_two (N : ℕ) : (∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) ≤ 2 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by ext; simp; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, one_pow, div_one]
    linarith [sum_Ioc_one_div_sq_le_inv (N := N) le_rfl]

private lemma card_divisors_le_two_sqrt (d : ℕ) :
    (d.divisors.card : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  · let s : ℕ := ⌊Real.sqrt (d : ℝ)⌋₊
    have hsub : d.divisors ⊆ Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun a ↦ d / a) := by
      intro k hk; rcases Nat.mem_divisors.mp hk with ⟨hkd, _⟩
      have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkd hd; by_cases hks : k ≤ s
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hk1, hks⟩)
      · push Not at hks
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d / k, Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hd hkd) hk1, ?_⟩, Nat.div_div_self hkd (by omega)⟩)
        by_contra! hgt; have hmul : (s + 1) * (s + 1) ≤ k * (d / k) := Nat.mul_le_mul hks hgt
        rw [Nat.mul_div_cancel' hkd] at hmul
        have hreal : ((s : ℝ) + 1) ^ 2 ≤ (d : ℝ) := by rw [sq]; exact_mod_cast hmul
        have hsq : (d : ℝ) < ((s : ℝ) + 1) ^ 2 := by
          rw [← Real.sq_sqrt (Nat.cast_nonneg d)]; exact sq_lt_sq.mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity)]
            exact Nat.lt_floor_add_one _)
        linarith
    have hcard : (d.divisors.card : ℝ) ≤ 2 * (s : ℝ) := by
      have h1 : (Finset.Icc 1 s).card = s := by rw [Nat.card_Icc]; omega
      exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        ((Nat.add_le_add h1.le (Finset.card_image_le.trans h1.le)).trans_eq (by ring)))
    linarith [Nat.floor_le (Real.sqrt_nonneg (d : ℝ))]

private lemma div_totient_le_two_mul_prod_one_add_inv {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (q.totient : ℝ) ≤ 2 * ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ)) := by
  rw [← prod_primeFactors_inv_one_sub_inv_eq_div_totient hq]
  have hsplit : (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))⁻¹) =
      (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
        ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : 1 - 1 / (p : ℝ) ≠ 0 := by linarith [one_div_le_one_div_of_le two_pos hp2]
    have h2 : 1 - 1 / (p : ℝ) ^ 2 ≠ 0 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (by nlinarith : (4 : ℝ) ≤ p ^ 2)]
    rw [inv_eq_one_div, inv_eq_one_div, div_mul_eq_mul_div, div_eq_div_iff h1 h2]; ring
  rw [hsplit]; exact mul_le_mul_of_nonneg_right
    (Finset.prod_inv_one_sub_inv_sq_le_two fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma log_add_one_le_prod_primeFactors_subset_mul_coprime {m : ℕ} (hm : 1 ≤ m) (y : ℕ) :
    Real.log ((y : ℝ) + 1) ≤
      (∑ u ∈ (Finset.Icc 1 y).filter (fun u : ℕ ↦ u.primeFactors ⊆ m.primeFactors), (1 / (u : ℝ))) *
      ∑ a ∈ (Finset.Icc 1 y).filter (fun a : ℕ ↦ a.Coprime m), (1 / (a : ℝ)) := by
  classical
  let U := (Finset.Icc 1 y).filter (fun u : ℕ ↦ u.primeFactors ⊆ m.primeFactors)
  let A := (Finset.Icc 1 y).filter (fun a : ℕ ↦ a.Coprime m)
  let uOf : ℕ → ℕ := fun n ↦ ∏ p ∈ m.primeFactors, p ^ n.factorization p
  have hsub : Finset.Icc 1 y ⊆ (U ×ˢ A).image (fun p : ℕ × ℕ ↦ p.1 * p.2) := by
    intro n hn; rcases Finset.mem_Icc.mp hn with ⟨hn1, hny⟩; have hn0 : n ≠ 0 := by omega
    have hu_dvd : uOf n ∣ n := by
      have h1 : uOf n ∣ ∏ p ∈ n.primeFactors ∪ m.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right
      have h2 : (∏ p ∈ n.primeFactors ∪ m.primeFactors, p ^ n.factorization p) =
          ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        (Finset.prod_subset Finset.subset_union_left fun p _ hnot ↦ by
          rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]).symm
      rwa [h2, ← Nat.support_factorization, ← Finsupp.prod,
        Nat.prod_factorization_pow_eq_self hn0] at h1
    have ha_eq : uOf n * (n / uOf n) = n := Nat.mul_div_cancel' hu_dvd
    have ha_pos : 1 ≤ n / uOf n := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ha_eq; omega
    have hu_pf : (uOf n).primeFactors ⊆ m.primeFactors := fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      rcases (hp_pr.prime.dvd_finsetProd_iff (fun q ↦ q ^ n.factorization q)).mp
        (Nat.dvd_of_mem_primeFactors hp) with ⟨q, hqm, hpq⟩
      exact (((Nat.prime_of_mem_primeFactors hqm).dvd_iff_eq hp_pr.ne_one).mp
        (hp_pr.dvd_of_dvd_pow hpq)).symm ▸ hqm
    have ha_cop : (n / uOf n).Coprime m := Nat.coprime_of_dvd fun p hp hpa hpm ↦ by
      have hpe : p ^ n.factorization p ∣ uOf n :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
      have hpe1 : p ^ (n.factorization p + 1) ∣ n := by
        rw [pow_succ]; have hmul := mul_dvd_mul hpe hpa; rwa [ha_eq] at hmul
      have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hpe1; omega
    exact Finset.mem_image.mpr ⟨(uOf n, n / uOf n), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hu_dvd (by omega),
        (Nat.le_of_dvd (by omega) hu_dvd).trans hny⟩, hu_pf⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, (Nat.div_le_self n _).trans hny⟩,
        ha_cop⟩⟩, ha_eq⟩
  calc Real.log ((y : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 y, (n : ℝ)⁻¹ := Nat.log_one_add_le_sum_Icc_inv y
    _ ≤ ∑ p ∈ U ×ˢ A, ((p.1 * p.2 : ℕ) : ℝ)⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
    _ = (∑ u ∈ U, (1 / (u : ℝ))) * ∑ a ∈ A, (1 / (a : ℝ)) := by
        rw [Finset.sum_product]
        simp_rw [Nat.cast_mul, mul_inv, one_div, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma log_add_one_le_totient_ratio_mul_coprime_harmonic {m : ℕ} (hm : 1 ≤ m) (y : ℕ) :
    Real.log ((y : ℝ) + 1) ≤ ((m : ℝ) / (m.totient : ℝ)) *
      ∑ a ∈ (Finset.Icc 1 y).filter (fun a : ℕ ↦ a.Coprime m), (1 / (a : ℝ)) := by
  have hU_le : (∑ u ∈ (Finset.Icc 1 y).filter (fun u : ℕ ↦ u.primeFactors ⊆ m.primeFactors),
        (1 / (u : ℝ))) ≤ (m : ℝ) / (m.totient : ℝ) := by
    rw [← prod_primeFactors_inv_one_sub_inv_eq_div_totient hm]; simpa only [one_div] using
      Finset.sum_inv_primeFactors_subset_le (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) y
  exact (log_add_one_le_prod_primeFactors_subset_mul_coprime hm y).trans
    (mul_le_mul_of_nonneg_right hU_le (Finset.sum_nonneg fun _ _ ↦ by positivity))

private lemma sq_coprime_harmonic_le_sum_coprime_card_divisors_div (m y : ℕ) :
    (∑ a ∈ (Finset.Icc 1 y).filter (fun a : ℕ ↦ a.Coprime m), (1 / (a : ℝ))) ^ 2 ≤
      ∑ b ∈ (Finset.Icc 1 (y * y)).filter (fun b : ℕ ↦ b.Coprime m),
        (b.divisors.card : ℝ) / (b : ℝ) := by
  classical
  let A := (Finset.Icc 1 y).filter (fun a : ℕ ↦ a.Coprime m)
  let B := (Finset.Icc 1 (y * y)).filter (fun b : ℕ ↦ b.Coprime m)
  have hmaps : ∀ p ∈ A ×ˢ A, p.1 * p.2 ∈ B := fun ⟨a₁, a₂⟩ hp ↦ by
    rcases Finset.mem_filter.mp (Finset.mem_product.mp hp).1 with ⟨ha1, hc1⟩
    rcases Finset.mem_filter.mp (Finset.mem_product.mp hp).2 with ⟨ha2, hc2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos (Finset.mem_Icc.mp ha1).1 (Finset.mem_Icc.mp ha2).1,
       Nat.mul_le_mul (Finset.mem_Icc.mp ha1).2 (Finset.mem_Icc.mp ha2).2⟩, hc1.mul_left hc2⟩
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
  have hterm : ∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 * p.2 = b),
      (1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ)) =
      (((A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 * p.2 = b)).card : ℝ) / (b : ℝ) := by
    have hcongr : ∀ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 * p.2 = b),
        (1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ)) = 1 / (b : ℝ) := fun p hp ↦ by
      have heq : ((p.1 * p.2 : ℕ) : ℝ) = (b : ℝ) := congrArg Nat.cast (Finset.mem_filter.mp hp).2
      push_cast at heq; rw [one_div_mul_one_div, heq]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hterm]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg b)
  exact_mod_cast Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1)
    (fun p hp ↦ Nat.mem_divisors.mpr ⟨⟨p.2, Eq.symm (Finset.mem_filter.mp hp).2⟩, by omega⟩)
    (fun p₁ hp₁ p₂ hp₂ hfst ↦ by
      dsimp only at hfst; have h1 : p₁.1 * p₁.2 = b := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 * p₂.2 = b := (Finset.mem_filter.mp hp₂).2
      have hp1_pos : 0 < p₁.1 := (Finset.mem_Icc.mp
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1).1
      rw [← hfst] at h2; exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hp1_pos (h1.trans h2.symm)))

private lemma sum_range_inv_pow_succ_le {p : ℕ} (hp : p.Prime) (z : ℕ) :
    (∑ e ∈ Finset.range (z + 1), ((p : ℝ)⁻¹) ^ (e + 1)) ≤ 1 / ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : (∑ e ∈ Finset.range (z + 1), ((p : ℝ)⁻¹) ^ (e + 1)) =
      (p : ℝ)⁻¹ * (((p : ℝ)⁻¹) ^ (z + 1) - 1) / ((p : ℝ)⁻¹ - 1) := by
    simp_rw [pow_succ']; rw [← Finset.mul_sum, geom_sum_eq (inv_lt_one_of_one_lt₀ hp1).ne,
      mul_div_assoc]; ring
  rw [h1, div_le_iff_of_neg (sub_neg.mpr (inv_lt_one_of_one_lt₀ hp1)),
    div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)]
  have hpow_nn : 0 ≤ ((p : ℝ)⁻¹) ^ (z + 1) := (by positivity)
  have hprod : (p : ℝ)⁻¹ * ((p : ℝ) - 1) = 1 - (p : ℝ)⁻¹ := by
    rw [mul_sub, inv_mul_cancel₀ hp_pos.ne', mul_one]
  have hrew : (p : ℝ)⁻¹ * (((p : ℝ)⁻¹) ^ (z + 1) - 1) * ((p : ℝ) - 1) =
      (1 - (p : ℝ)⁻¹) * (((p : ℝ)⁻¹) ^ (z + 1) - 1) := by rw [mul_right_comm, hprod]
  rw [hrew]; nlinarith

private lemma sum_range_add_one_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (z : ℕ) :
    (∑ e ∈ Finset.range (z + 1), ((e + 1 : ℕ) : ℝ) * x ^ e) ≤ (1 - x)⁻¹ ^ 2 := by
  have hid : ∀ n : ℕ, (1 - x) ^ 2 * (∑ e ∈ Finset.range (n + 1), ((e + 1 : ℕ) : ℝ) * x ^ e) =
      1 - x ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * (1 - x)) := fun n ↦ by
    induction n with
    | zero => simp [Finset.range_one]; ring
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (sub_pos.mpr hx1) 2), mul_comm, hid z]
  have : 0 ≤ x ^ (z + 1) * (1 + ((z + 1 : ℕ) : ℝ) * (1 - x)) := by
    have : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le; positivity
  linarith

private lemma sum_range_add_two_mul_pow_succ_le {p : ℕ} (hp : 3 ≤ p) (z : ℕ) :
    (∑ e ∈ Finset.range (z + 1), ((e + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) ≤
      2 / ((p : ℝ) - 2) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [show (∑ e ∈ Finset.range (z + 1), ((e + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) =
      (∑ k ∈ Finset.range (z + 2), ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k) - 1 by
    rw [Finset.sum_range_succ' (fun k ↦ ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k) (z + 1)]
    simp only [zero_add, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_right]]
  refine (sub_le_sub_right
    (sum_range_add_one_mul_pow_le (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (z + 1))
    1).trans ?_
  have h1_sub_inv : (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 - 1 = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
    have h0 : (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0 := by
      linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'; have hp1_ne : (p : ℝ) - 1 ≠ 0 := (by linarith)
    field_simp; ring
  rw [h1_sub_inv, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]; nlinarith

private lemma sum_primeFactors_eq_le {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hf1 : f 1 ≤ 1)
    (hmul : ∀ p e v, p.Prime → ¬ p ∣ v → 1 ≤ v → f (p ^ (e + 1) * v) ≤ g p e * f v)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hw_nn : ∀ p ∈ S, 0 ≤ w p)
    (hgeom : ∀ p ∈ S, ∀ z, (∑ e ∈ Finset.range (z + 1), g p e) ≤ w p) (z : ℕ) :
    (∑ u ∈ (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors = S), f u) ≤ ∏ p ∈ S, w p := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors = ∅) ⊆ {1} := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huI, hpf⟩
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp huI).1; rw [Finset.mem_singleton]; by_contra hne
      obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hp_mem : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩
      rw [hpf] at hp_mem; exact Finset.notMem_empty p hp_mem
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf_nn _).trans
      (by rw [Finset.sum_singleton]; exact hf1)
  | cons p T hpT ih =>
    rw [Finset.prod_cons]; have hp : p.Prime := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    let F_T := (Finset.Icc 1 z).filter (fun v : ℕ ↦ v.primeFactors = T)
    have hsub : (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors = Finset.cons p T hpT) ⊆
        (Finset.range (z + 1) ×ˢ F_T).image (fun ev : ℕ × ℕ ↦ p ^ (ev.1 + 1) * ev.2) := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huI, hpf⟩
      rcases Finset.mem_Icc.mp huI with ⟨hu1, huz⟩; have hu0 : u ≠ 0 := by omega
      let e := u.factorization p - 1; have he1 : e + 1 = u.factorization p := Nat.sub_add_cancel
        (Nat.Prime.factorization_pos_of_dvd hp hu0
          (Nat.dvd_of_mem_primeFactors (hpf ▸ Finset.mem_cons_self p T)))
      have hdvd : p ^ (e + 1) ∣ u := he1 ▸ Nat.ordProj_dvd u p; let v := u / p ^ (e + 1)
      have huv : p ^ (e + 1) * v = u := Nat.mul_div_cancel' hdvd
      have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at huv; omega
      have hv_not_dvd : ¬ p ∣ v := by
        rw [show v = u / p ^ u.factorization p by dsimp only [v]; rw [he1]]
        exact Nat.not_dvd_ordCompl hp hu0
      refine Finset.mem_image.mpr ⟨(e, v), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv_pos,
          (Nat.le_mul_of_pos_left v (pow_pos hp.pos _)).trans (huv ▸ huz)⟩, ?_⟩⟩, huv⟩
      · have hlt1 : e + 1 < 2 ^ (e + 1) := Nat.lt_pow_self (by decide)
        have hle2 : 2 ^ (e + 1) ≤ p ^ (e + 1) := Nat.pow_le_pow_left hp.two_le _
        have hlez : p ^ (e + 1) ≤ z := (Nat.le_of_dvd hu1 hdvd).trans huz; omega
      · ext q; rw [Nat.mem_primeFactors]; refine ⟨fun ⟨hq_pr, hqv, _⟩ ↦ ?_, fun hqT ↦ ?_⟩
        · have hqu := Nat.mem_primeFactors.mpr ⟨hq_pr, hqv.trans (Nat.div_dvd_of_dvd hdvd), hu0⟩
          rw [hpf, Finset.mem_cons] at hqu; exact hqu.resolve_left fun hqp ↦ hv_not_dvd (hqp ▸ hqv)
        · have hq_pr := hT q hqT; have hqu : q ∈ u.primeFactors := hpf ▸ Finset.mem_cons_of_mem hqT
          have hq_cop : q.Coprime (p ^ (e + 1)) :=
            ((Nat.coprime_primes hq_pr hp).mpr fun hqp ↦ hpT (hqp ▸ hqT)).pow_right _
          exact ⟨hq_pr, hq_cop.dvd_of_dvd_mul_left (huv ▸ Nat.dvd_of_mem_primeFactors hqu),
            by omega⟩
    calc (∑ u ∈ (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors = Finset.cons p T hpT), f u)
        ≤ ∑ ev ∈ Finset.range (z + 1) ×ˢ F_T, f (p ^ (ev.1 + 1) * ev.2) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf_nn _).trans
            (Finset.sum_image_le_of_nonneg fun _ _ ↦ hf_nn _)
      _ ≤ (∑ e ∈ Finset.range (z + 1), g p e) * ∑ v ∈ F_T, f v := by
          rw [Finset.sum_product, Finset.sum_mul]; refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v hv ↦ ?_
          have hv1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
          exact hmul p e v hp (fun hdv ↦ hpT ((Finset.mem_filter.mp hv).2 ▸
            Nat.mem_primeFactors.mpr ⟨hp, hdv, Nat.pos_iff_ne_zero.mp hv1⟩)) hv1
      _ ≤ w p * ∏ q ∈ T, w q := mul_le_mul (hgeom p (Finset.mem_cons_self p T) z)
            (ih hT (fun q hq ↦ hw_nn q (Finset.mem_cons_of_mem hq))
              (fun q hq z' ↦ hgeom q (Finset.mem_cons_of_mem hq) z'))
            (Finset.sum_nonneg fun _ _ ↦ hf_nn _) (hw_nn p (Finset.mem_cons_self p T))

private lemma sum_primeFactors_eq_inv_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    (∑ u ∈ (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors = S), (1 / (u : ℝ))) ≤
      ∏ p ∈ S, (1 / ((p : ℝ) - 1)) := sum_primeFactors_eq_le (fun _ ↦ by positivity) (by norm_num)
    (fun p e v _ _ _ ↦ by push_cast; rw [one_div, one_div, mul_inv, inv_pow]) hS
    (fun p hp ↦ div_nonneg zero_le_one
      (sub_nonneg.mpr (one_le_two.trans (by exact_mod_cast (hS p hp).two_le))))
    (fun p hp z ↦ sum_range_inv_pow_succ_le (hS p hp) z) z

private lemma sum_primeFactors_eq_card_divisors_div_le {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (z : ℕ) :
    (∑ b ∈ (Finset.Icc 1 z).filter (fun b : ℕ ↦ b.primeFactors = S),
      (b.divisors.card : ℝ) / (b : ℝ)) ≤ ∏ p ∈ S, (2 / ((p : ℝ) - 2)) :=
  sum_primeFactors_eq_le (fun _ ↦ by positivity) (by norm_num) (fun p e v hp hnodvd _ ↦ by
      have h1 := ((hp.coprime_iff_not_dvd.mpr hnodvd).pow_left (e + 1)).card_divisors_mul
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range] at h1
      have hcard : ((p ^ (e + 1) * v).divisors.card : ℝ) =
          ((e + 1 + 1 : ℕ) : ℝ) * v.divisors.card := by exact_mod_cast h1
      rw [hcard]; push_cast; rw [inv_pow]; ring_nf; exact le_rfl) (fun p hp ↦ (hS p hp).1)
    (fun p hp ↦ div_nonneg zero_le_two
      (sub_nonneg.mpr (by exact_mod_cast (le_trans (by decide : (2 : ℕ) ≤ 3) (hS p hp).2))))
    (fun p hp z ↦ sum_range_add_two_mul_pow_succ_le (hS p hp).2 z) z

private lemma goldbachSolutionCount_of_prime {m p : ℕ} (hp : p.Prime) :
    Int.linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (-1 : ℤ)))
      (Fin.cons 0 (fun _ ↦ (m : ℤ))) p = if p ∣ m then 1 else 2 := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  have hset : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p ↦
      ∏ i : Fin 2, (((Fin.cons 1 (fun _ ↦ (-1 : ℤ)) : Fin 2 → ℤ) i : ZMod p) * x +
        ((Fin.cons 0 (fun _ ↦ (m : ℤ)) : Fin 2 → ℤ) i : ZMod p)) = 0) = {0, (m : ZMod p)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_two, Fin.cons_zero,
      Fin.cons_one, Int.cast_one, one_mul, Int.cast_zero, add_zero, Int.cast_neg,
      Int.cast_natCast, mul_eq_zero, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.imp_right fun hx ↦ by linear_combination -hx,
      fun h ↦ h.imp_right fun hx ↦ by rw [hx]; ring⟩
  rw [hset]; split_ifs with hpm
  · rw [(ZMod.natCast_eq_zero_iff m p).mpr hpm]; simp
  · exact Finset.card_pair (fun h0 ↦ hpm ((ZMod.natCast_eq_zero_iff m p).mp h0.symm))

private lemma prod_primes_mul {f : ℕ → ℕ} (hf1 : f 1 = 1)
    (hcop : ∀ a b, a.Coprime b → f (a * b) = f a * f b) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    f (∏ p ∈ S, p) = ∏ p ∈ S, f p := by
  induction S using Finset.cons_induction with
  | empty => simp [hf1]
  | cons p T hpT ih =>
    have hp := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    rw [Finset.prod_cons, hcop _ _ (Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hT q hq)).mpr fun h ↦ hpT (h ▸ hq)), Finset.prod_cons, ih hT]

private lemma goldbachSolutionCount_of_squarefree {m d : ℕ} (hd : Squarefree d) :
    Int.linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (-1 : ℤ)))
      (Fin.cons 0 (fun _ ↦ (m : ℤ))) d = ∏ p ∈ d.primeFactors, (if p ∣ m then 1 else 2) := by
  have key := prod_primes_mul (f := Int.linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (-1 : ℤ)))
      (Fin.cons 0 (fun _ ↦ (m : ℤ)))) (Int.linearFormSolutionCount_one _ _ _)
    (fun _ _ h ↦ Int.linearFormSolutionCount_mul_of_coprime _ _ _ h) d.primeFactors
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
  rw [Nat.prod_primeFactors_of_squarefree hd] at key
  exact key.trans (Finset.prod_congr rfl fun _ hp ↦
    goldbachSolutionCount_of_prime (Nat.prime_of_mem_primeFactors hp))

private lemma goldbachSolCount_pos (m p : ℕ) (hp : p.Prime) :
    0 < Int.linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (-1 : ℤ)))
      (Fin.cons 0 (fun _ ↦ (m : ℤ))) p := by
  rw [goldbachSolutionCount_of_prime hp]; split_ifs <;> decide

private lemma goldbachSolCount_lt {m : ℕ} (hm_even : 2 ∣ m) (p : ℕ) (hp : p.Prime) :
    Int.linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (-1 : ℤ)))
      (Fin.cons 0 (fun _ ↦ (m : ℤ))) p < p := by
  rw [goldbachSolutionCount_of_prime hp]; split_ifs with hpm
  · exact hp.one_lt
  · have hp_ne2 : p ≠ 2 := fun h2 ↦ hpm (h2 ▸ hm_even); have hp2 := hp.two_le; omega

private lemma floor_sqrt_sq_le (n : ℕ) : ⌊Real.sqrt (n : ℝ)⌋₊ * ⌊Real.sqrt (n : ℝ)⌋₊ ≤ n := by
  have h1 := _root_.mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg n))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at h1; exact_mod_cast h1

private lemma lt_floor_sqrt_add_one_sq (n : ℕ) : n < (⌊Real.sqrt (n : ℝ)⌋₊ + 1) ^ 2 := by
  have h1 := _root_.mul_self_lt_mul_self (Real.sqrt_nonneg n) (Nat.lt_floor_add_one _)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq] at h1; exact_mod_cast h1

private lemma prod_primes_dvd_primorial {S : Finset ℕ} {z : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ z) : (∏ p ∈ S, p) ∣ primorial z := by
  induction S using Finset.cons_induction with
  | empty => exact one_dvd _
  | cons p T hpT ih =>
    obtain ⟨hp, hpz⟩ := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, q.Prime ∧ q ≤ z := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    rw [Finset.prod_cons]; exact (Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hp
      (hT q hq).1).mpr fun heq ↦ hpT (heq ▸ hq)).mul_dvd_of_dvd_of_dvd
      (Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hpz, hp⟩)) (ih hT)

private lemma one_le_prod_one_add_inv (m : ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)) := by
  induction m.primeFactors using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact one_le_mul_of_one_le_of_one_le (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]) ih

private lemma goldbachSelbergSum_ge {m z : ℕ} (hm1 : 1 ≤ m) (hm_even : 2 ∣ m) :
    ((m.totient : ℝ) / (m : ℝ)) *
        (Real.log ((⌊Real.sqrt (⌊Real.sqrt (z : ℝ)⌋₊ : ℝ)⌋₊ : ℝ) + 1)) ^ 2 ≤
      (Int.linearFormsBoundingSieve 2 (Fin.cons 1 (fun _ ↦ (-1 : ℤ)))
        (Fin.cons 0 (fun _ ↦ (m : ℤ))) (m : ℝ) (primorial z) (squarefree_primorial z)
        (fun p hp _ ↦ goldbachSolCount_pos m p hp)
        (fun p hp _ ↦ goldbachSolCount_lt hm_even p hp)).selbergSum z := by
  classical
  let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ (-1 : ℤ)); let b₂ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ m)
  let P : ℕ := primorial z; have hP : Squarefree P := squarefree_primorial z
  let s := Int.linearFormsBoundingSieve 2 a₂ b₂ (m : ℝ) P hP
    (fun p hp _ ↦ goldbachSolCount_pos m p hp) (fun p hp _ ↦ goldbachSolCount_lt hm_even p hp)
  let z₀ : ℕ := ⌊Real.sqrt (z : ℝ)⌋₊; let y : ℕ := ⌊Real.sqrt (z₀ : ℝ)⌋₊
  have hy_cube_le_z : y * (y * y) ≤ z := (Nat.mul_le_mul ((Nat.le_mul_self y).trans
    (floor_sqrt_sq_le z₀)) (floor_sqrt_sq_le z₀)).trans (floor_sqrt_sq_le z)
  let U := (Finset.Icc 1 y).filter (fun u : ℕ ↦ u.primeFactors ⊆ m.primeFactors)
  let B := (Finset.Icc 1 (y * y)).filter (fun b : ℕ ↦ b.Coprime m)
  let rad : ℕ → ℕ := fun n ↦ ∏ p ∈ n.primeFactors, p
  let L : ℕ × ℕ → ℕ := fun ub ↦ rad ub.1 * rad ub.2
  have hL_maps : ∀ ub ∈ U ×ˢ B, L ub ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z) := fun ⟨u, b⟩ hub ↦ by
    rcases Finset.mem_filter.mp (Finset.mem_product.mp hub).1 with ⟨huI, hu_pf⟩
    rcases Finset.mem_filter.mp (Finset.mem_product.mp hub).2 with ⟨hbI, hb_cop⟩
    rcases Finset.mem_Icc.mp huI with ⟨hu1, huy⟩; rcases Finset.mem_Icc.mp hbI with ⟨hb1, hby2⟩
    have hdu := Nat.prod_primeFactors_dvd u; have hrb := Nat.prod_primeFactors_dvd b
    have hL_le_z : rad u * rad b ≤ z := (Nat.mul_le_mul (Nat.le_of_dvd (by omega) hdu)
      (Nat.le_of_dvd (by omega) hrb)).trans ((Nat.mul_le_mul huy hby2).trans hy_cube_le_z)
    have hrad_dvd_P : ∀ n : ℕ, rad n ≤ z → rad n ∣ P := fun n hnz ↦
      prod_primes_dvd_primorial fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.le_of_dvd (Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos)
          (Finset.dvd_prod_of_mem _ hp)).trans hnz⟩
    have hcop_rad : (rad u).Coprime (rad b) := Nat.Coprime.prod_left fun p hpu ↦
      Nat.Coprime.prod_right fun q hqb ↦ (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpu)
        (Nat.prime_of_mem_primeFactors hqb)).mpr fun hpq ↦
        (Nat.prime_of_mem_primeFactors hqb).not_dvd_one (hb_cop.gcd_eq_one ▸ Nat.dvd_gcd
          (Nat.dvd_of_mem_primeFactors hqb) (Nat.dvd_of_mem_primeFactors (hu_pf (hpq ▸ hpu))))
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hcop_rad.mul_dvd_of_dvd_of_dvd
      (hrad_dvd_P u ((Nat.le_mul_of_pos_right _ (Nat.pos_of_dvd_of_pos hrb (by omega))).trans
        hL_le_z)) (hrad_dvd_P b ((Nat.le_mul_of_pos_left _
        (Nat.pos_of_dvd_of_pos hdu (by omega))).trans hL_le_z)), hP.ne_zero⟩, hL_le_z⟩
  have hterms_eq : ∀ l ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z),
      s.selbergTerms l = (∏ p ∈ l.primeFactors ∩ m.primeFactors, (1 / ((p : ℝ) - 1))) *
        ∏ p ∈ l.primeFactors \ m.primeFactors, (2 / ((p : ℝ) - 2)) := fun l hl ↦ by
    have hl_sq := hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)
    rw [BoundingSieve.selbergTerms_apply]
    have hnu_l : s.nu l = ∏ p ∈ l.primeFactors, ((if p ∣ m then (1 : ℝ) else 2) / (p : ℝ)) := by
      have hl_cast : (l : ℝ) = ∏ p ∈ l.primeFactors, (p : ℝ) := by
        simpa only [Nat.cast_prod] using
          (congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hl_sq)).symm
      rw [Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply,
        ite_eq_right_iff.mpr (hl_sq.ne_zero · |>.elim), goldbachSolutionCount_of_squarefree hl_sq,
        Nat.cast_prod, hl_cast, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> simp
    have hnu_p : (∏ p ∈ l.primeFactors, (1 - s.nu p)⁻¹) =
        ∏ p ∈ l.primeFactors, (1 - (if p ∣ m then (1 : ℝ) else 2) / (p : ℝ))⁻¹ :=
      Finset.prod_congr rfl fun p hp ↦ by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        rw [Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply,
          ite_eq_right_iff.mpr (hp_pr.ne_zero · |>.elim), goldbachSolutionCount_of_prime hp_pr]
        congr 2; split_ifs <;> simp
    rw [hnu_l, hnu_p, ← Finset.prod_mul_distrib,
      ← Finset.prod_inter_mul_prod_sdiff l.primeFactors m.primeFactors]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp ↦ ?_)
      (Finset.prod_congr rfl fun p hp ↦ ?_)
    · have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
      have hpm := Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hp).2
      have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
      have : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp_pr.ne_one)
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hpm).elim)]; field_simp
    · have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have hpm : ¬ p ∣ m := fun hd ↦ (Finset.mem_sdiff.mp hp).2
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hd, by omega⟩)
      have : p ≠ 2 := fun h2 ↦ hpm (h2 ▸ hm_even); have := hp_pr.two_le
      have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
      have : (p : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 2))
      rw [ite_eq_right_iff.mpr (fun h ↦ (hpm h).elim)]; field_simp
  have hfiber : ∀ l ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z),
      (∑ ub ∈ (U ×ˢ B).filter (fun ub : ℕ × ℕ ↦ L ub = l),
        (1 / (ub.1 : ℝ)) * ((ub.2.divisors.card : ℝ) / (ub.2 : ℝ))) ≤
        s.selbergTerms l := fun l hl ↦ by
    let S₁ := l.primeFactors ∩ m.primeFactors; let S₂ := l.primeFactors \ m.primeFactors
    have hsub_fib : (U ×ˢ B).filter (fun ub : ℕ × ℕ ↦ L ub = l) ⊆
        (Finset.Icc 1 y).filter (fun u : ℕ ↦ u.primeFactors = S₁) ×ˢ
        (Finset.Icc 1 (y * y)).filter (fun b : ℕ ↦ b.primeFactors = S₂) := fun ⟨u, b⟩ hub ↦ by
      rcases Finset.mem_filter.mp hub with ⟨hub_prod, hL_eq⟩
      rcases Finset.mem_filter.mp (Finset.mem_product.mp hub_prod).1 with ⟨huI, hu_pf⟩
      rcases Finset.mem_filter.mp (Finset.mem_product.mp hub_prod).2 with ⟨hbI, hb_cop⟩
      have hu_pos : 1 ≤ u := (Finset.mem_Icc.mp huI).1
      have hb_pos : 1 ≤ b := (Finset.mem_Icc.mp hbI).1
      have hl_pf : l.primeFactors = u.primeFactors ∪ b.primeFactors := by
        rw [← hL_eq, Nat.primeFactors_mul
          (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd u) (by omega)).ne'
          (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd b) (by omega)).ne',
          Nat.primeFactors_prod fun _ hp ↦ Nat.prime_of_mem_primeFactors hp,
          Nat.primeFactors_prod fun _ hp ↦ Nat.prime_of_mem_primeFactors hp]
      have hdisj : Disjoint b.primeFactors m.primeFactors :=
        Finset.disjoint_left.mpr fun p hpb hpm ↦
          (Nat.prime_of_mem_primeFactors hpb).not_dvd_one (hb_cop.gcd_eq_one ▸ Nat.dvd_gcd
            (Nat.dvd_of_mem_primeFactors hpb) (Nat.dvd_of_mem_primeFactors hpm))
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨huI, by
          dsimp only [S₁]; rw [hl_pf, Finset.union_inter_distrib_right,
            Finset.inter_eq_left.mpr hu_pf, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
            Finset.union_empty]⟩, Finset.mem_filter.mpr ⟨hbI, by
          dsimp only [S₂]; rw [hl_pf, Finset.union_sdiff_distrib,
            Finset.sdiff_eq_empty_iff_subset.mpr hu_pf, Finset.empty_union,
            Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]⟩⟩
    calc (∑ ub ∈ (U ×ˢ B).filter (fun ub : ℕ × ℕ ↦ L ub = l),
          (1 / (ub.1 : ℝ)) * ((ub.2.divisors.card : ℝ) / (ub.2 : ℝ)))
        ≤ (∑ u ∈ (Finset.Icc 1 y).filter (fun u : ℕ ↦ u.primeFactors = S₁), (1 / (u : ℝ))) *
            ∑ b ∈ (Finset.Icc 1 (y * y)).filter (fun b : ℕ ↦ b.primeFactors = S₂),
              (b.divisors.card : ℝ) / (b : ℝ) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_fib fun _ _ _ ↦ by positivity).trans_eq (by
            rw [Finset.sum_product]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul])
      _ ≤ (∏ p ∈ S₁, (1 / ((p : ℝ) - 1))) * ∏ p ∈ S₂, (2 / ((p : ℝ) - 2)) := by
          refine mul_le_mul (sum_primeFactors_eq_inv_le (fun _ hp ↦ Nat.prime_of_mem_primeFactors
            (Finset.mem_inter.mp hp).1) y)
            (sum_primeFactors_eq_card_divisors_div_le (fun p hp ↦ ?_) (y * y))
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.prod_nonneg fun p hp ↦
              div_nonneg zero_le_one (sub_nonneg.mpr (one_le_two.trans (by exact_mod_cast
                (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le))))
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
          have hpm : ¬ p ∣ m := fun hd ↦ (Finset.mem_sdiff.mp hp).2
            (Nat.mem_primeFactors.mpr ⟨hp_pr, hd, by omega⟩)
          have : p ≠ 2 := fun h2 ↦ hpm (h2 ▸ hm_even); have := hp_pr.two_le; exact ⟨hp_pr, by omega⟩
      _ = s.selbergTerms l := (hterms_eq l hl).symm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have htot_pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm1
  let A := (Finset.Icc 1 y).filter (fun a : ℕ ↦ a.Coprime m)
  have hA_le : ((m.totient : ℝ) / (m : ℝ)) * Real.log ((y : ℝ) + 1) ≤ ∑ a ∈ A, (1 / (a : ℝ)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]; dsimp only [A]
    exact (mul_le_mul_of_nonneg_left (log_add_one_le_totient_ratio_mul_coprime_harmonic hm1 y)
      htot_pos.le).trans_eq (by field_simp)
  calc ((m.totient : ℝ) / (m : ℝ)) * (Real.log ((y : ℝ) + 1)) ^ 2
      = (((m.totient : ℝ) / (m : ℝ)) * Real.log ((y : ℝ) + 1)) * Real.log ((y : ℝ) + 1) := by ring
    _ ≤ (∑ u ∈ U, (1 / (u : ℝ))) * (∑ a ∈ A, (1 / (a : ℝ))) ^ 2 :=
        (mul_le_mul hA_le (log_add_one_le_prod_primeFactors_subset_mul_coprime hm1 y)
          (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y]))
          (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans_eq (by ring)
    _ ≤ (∑ u ∈ U, (1 / (u : ℝ))) * ∑ b ∈ B, (b.divisors.card : ℝ) / (b : ℝ) :=
        mul_le_mul_of_nonneg_left (sq_coprime_harmonic_le_sum_coprime_card_divisors_div m y)
          (Finset.sum_nonneg fun _ _ ↦ by positivity)
    _ = ∑ l ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z),
          ∑ ub ∈ (U ×ˢ B).filter (fun ub : ℕ × ℕ ↦ L ub = l),
            (1 / (ub.1 : ℝ)) * ((ub.2.divisors.card : ℝ) / (ub.2 : ℝ)) := by
        rw [show (∑ u ∈ U, (1 / (u : ℝ))) * ∑ b ∈ B, (b.divisors.card : ℝ) / (b : ℝ) =
            ∑ ub ∈ U ×ˢ B, (1 / (ub.1 : ℝ)) * ((ub.2.divisors.card : ℝ) / (ub.2 : ℝ)) by
          rw [Finset.sum_product]; simp_rw [Finset.sum_mul, Finset.mul_sum],
          ← Finset.sum_fiberwise_of_maps_to hL_maps]
    _ ≤ s.selbergSum z :=
        (Finset.sum_le_sum hfiber).trans_eq (BoundingSieve.selbergSum_def s z).symm

private lemma goldbachWeight_two_odd_le {m : ℕ} (hm2 : 2 ≤ m) (hodd : ¬ 2 ∣ m) :
    goldbachWeight 2 m ≤ 384 * (m : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hpow2 : ∀ a : ℕ, 2 ∣ a → vonMangoldt a ≠ 0 → a = 2 ^ (a.factorization 2) :=
    fun a h2a hne ↦ by
      obtain ⟨p, k, hp, _, hpk⟩ := vonMangoldt_ne_zero_iff.mp hne
      have hp2 : p = 2 := ((Nat.prime_iff.mpr hp).dvd_iff_eq (by decide)).mp
        (Nat.prime_two.dvd_of_dvd_pow (hpk ▸ h2a))
      rw [show a.factorization 2 = k by
        rw [← hpk, hp2, Nat.prime_two.factorization_pow, Finsupp.single_eq_same], ← hp2, hpk]
  have hcard_pow2 : ∀ (g : ℕ → ℕ), (∀ a ∈ Finset.range (m + 1), g a ≤ m) →
      Set.InjOn g (Finset.range (m + 1)) →
      ((Finset.range (m + 1)).filter (fun a : ℕ ↦ 2 ∣ g a ∧ vonMangoldt (g a) ≠ 0)).card ≤
        Nat.log 2 m + 1 := fun g hg_le hg_inj ↦
    (Finset.card_le_card_of_injOn (fun a : ℕ ↦ (g a).factorization 2) (fun a ha ↦ by
        rcases Finset.mem_filter.mp ha with ⟨ha_rng, h2g, hg_ne⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide)
          (hpow2 (g a) h2g hg_ne ▸ hg_le a ha_rng)))) (fun a₁ ha₁ a₂ ha₂ heq ↦ by
        rcases Finset.mem_filter.mp ha₁ with ⟨ha₁_r, h2g₁, hg₁_ne⟩
        rcases Finset.mem_filter.mp ha₂ with ⟨ha₂_r, h2g₂, hg₂_ne⟩; dsimp only at heq
        exact hg_inj ha₁_r ha₂_r
          (by rw [hpow2 (g a₁) h2g₁ hg₁_ne, hpow2 (g a₂) h2g₂ hg₂_ne, heq]))).trans
      (Finset.card_range _).le
  let S_even := (Finset.range (m + 1)).filter (fun a : ℕ ↦ 2 ∣ a ∧ vonMangoldt a ≠ 0)
  let S_odd := (Finset.range (m + 1)).filter (fun a : ℕ ↦ 2 ∣ m - a ∧ vonMangoldt (m - a) ≠ 0)
  have hsub : (Finset.range (m + 1)).filter (fun a ↦ vonMangoldt a * vonMangoldt (m - a) ≠ 0) ⊆
      S_even ∪ S_odd := fun a ha ↦ by
    rcases Finset.mem_filter.mp ha with ⟨ha_rng, hprod⟩
    have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_rng); by_cases h2a : 2 ∣ a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha_rng, h2a, left_ne_zero_of_mul hprod⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨ha_rng, by omega, right_ne_zero_of_mul hprod⟩)
  have hlog_nn : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hlog2_le : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ Nat.log 2 m ≤ m)
    rw [Real.log_pow] at hlog; nlinarith [Real.log_two_gt_d9]
  have hlog1 : 1 ≤ Real.log m := by
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    simpa [Real.log_exp] using
      (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < m)).le
  have hcard_union : ((S_even ∪ S_odd).card : ℝ) ≤ 6 * Real.log m := by
    have hnat : ((S_even ∪ S_odd).card : ℝ) ≤ ((Nat.log 2 m + 1 + (Nat.log 2 m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_union_le S_even S_odd).trans (Nat.add_le_add
        (hcard_pow2 id (fun _ ha ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) (fun _ _ _ _ h ↦ h))
        (hcard_pow2 (fun a ↦ m - a) (fun a _ ↦ Nat.sub_le m a) (fun a₁ ha₁ a₂ ha₂ heq ↦ by
          dsimp only at heq; have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
          have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂); omega))))
    push_cast at hnat; linarith
  have hlog3 : (Real.log m) ^ 3 ≤ 64 * (m : ℝ) := by
    have hlog4 : Real.log m ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h := log_le_inv_rpow (by norm_num : (0 : ℝ) < 1 / 4) hm_pos; norm_num at h; exact h
    have hmul :
        (16 * Real.sqrt (m : ℝ)) * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) = 64 * (m : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_mul_mul_comm, ← Real.rpow_add hm_pos]; norm_num
    exact ((mul_le_mul (log_sq_le_sixteen_sqrt hm1) hlog4 hlog_nn (by positivity)).trans_eq
      hmul).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_one_le hm1 (by norm_num : (3 / 4 : ℝ) ≤ 1)) (by norm_num))
  rw [goldbachWeight_succ]; simp_rw [goldbachWeight_one]
  rw [show ∑ a ∈ Finset.range (m + 1), vonMangoldt a * vonMangoldt (m - a) =
      ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ vonMangoldt a * vonMangoldt (m - a) ≠ 0),
        vonMangoldt a * vonMangoldt (m - a) by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_).symm
    simp only [Finset.mem_filter, not_and, Classical.not_not] at hnot; exact hnot ha]
  have hsum_card :
      (∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ vonMangoldt a * vonMangoldt (m - a) ≠ 0),
        vonMangoldt a * vonMangoldt (m - a)) ≤ ((S_even ∪ S_odd).card : ℝ) * (Real.log m) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      ((Finset.sum_le_card_nsmul _ _ ((Real.log m) ^ 2) fun a ha ↦ by
        have ha_rng : a ∈ Finset.range (m + 1) := by
          rcases Finset.mem_union.mp ha with h | h <;> exact (Finset.mem_filter.mp h).1
        rw [sq]; exact mul_le_mul (vonMangoldt_le_log_of_le
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_rng)))
          (vonMangoldt_le_log_of_le (Nat.sub_le m a)) vonMangoldt_nonneg
          hlog_nn).trans_eq (nsmul_eq_mul _ _))
  have hcard_mul : ((S_even ∪ S_odd).card : ℝ) * (Real.log m) ^ 2 ≤ 6 * (Real.log m) ^ 3 :=
    (mul_le_mul_of_nonneg_right hcard_union (sq_nonneg (Real.log m))).trans_eq (by ring)
  linarith

/-- Selberg upper-bound sieve estimate for `goldbachWeight 2`: there exists `C₂ > 0` such that
for all `m ≥ 2`, `goldbachWeight 2 m ≤ C₂ * (m : ℝ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ))`. -/
theorem exists_goldbachWeight_two_le : ∃ C₂ > 0, ∀ m : ℕ, 2 ≤ m →
      goldbachWeight 2 m ≤ C₂ * (m : ℝ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)) := by
  classical
  refine ⟨2048, by norm_num, fun m hm2 ↦ ?_⟩
  have hprod_ge1 := one_le_prod_one_add_inv m
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  by_cases hodd : ¬ 2 ∣ m
  · exact (goldbachWeight_two_odd_le hm2 hodd).trans (by
      have := le_mul_of_one_le_right (by positivity : 0 ≤ 384 * (m : ℝ)) hprod_ge1; linarith)
  · push Not at hodd
    have hlog_nn : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ (-1 : ℤ))
    let b₂ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ (m : ℤ)); let z : ℕ := ⌊(m : ℝ) ^ (1 / 4 : ℝ)⌋₊
    have hz1 : 1 ≤ z := Nat.le_floor
      (by simpa using Real.one_le_rpow hm1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
    have hz_le_rpow : (z : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    let P : ℕ := primorial z; have hP : Squarefree P := squarefree_primorial z
    let s := Int.linearFormsBoundingSieve 2 a₂ b₂ (m : ℝ) P hP
      (fun p hp _ ↦ goldbachSolCount_pos m p hp) (fun p hp _ ↦ goldbachSolCount_lt hodd p hp)
    let z₀ : ℕ := ⌊Real.sqrt (z : ℝ)⌋₊; let y : ℕ := ⌊Real.sqrt (z₀ : ℝ)⌋₊
    have hlog_y : Real.log m ≤ 16 * Real.log ((y : ℝ) + 1) := by
      have hz_le_y4 : (((z + 1 : ℕ) : ℝ)) ≤ (((y + 1) ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (lt_floor_sqrt_add_one_sq z)).trans
          ((Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_floor_sqrt_add_one_sq z₀)) 2).trans_eq
            (by ring))
      push_cast at hz_le_y4; have hm_lt_y16 : (m : ℝ) < ((y : ℝ) + 1) ^ 16 := by
        calc (m : ℝ) = ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
              rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hm_pos.le]
              norm_num
          _ < ((z : ℝ) + 1) ^ 4 :=
              pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (by positivity) (by decide)
          _ ≤ ((y : ℝ) + 1) ^ 16 := (pow_le_pow_left₀ (by positivity) hz_le_y4 4).trans_eq (by ring)
      have hlog := Real.log_lt_log hm_pos hm_lt_y16
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith
    have hS_pos : 0 < s.selbergSum z := zero_lt_one.trans_le (s.one_le_selbergSum hz1)
    have hS_ge := goldbachSelbergSum_ge (m := m) (z := z) (by omega) hodd
    have hmain_term : ((m : ℝ) / s.selbergSum z) * (Real.log m) ^ 2 ≤
        512 * (m : ℝ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)) := by
      have h1 : ((m : ℝ) / s.selbergSum z) * (Real.log m) ^ 2 ≤
          256 * ((m : ℝ) / (m.totient : ℝ)) * (m : ℝ) := by
        rw [mul_comm ((m : ℝ) / s.selbergSum z), ← mul_div_assoc, div_le_iff₀ hS_pos]
        calc (Real.log m) ^ 2 * (m : ℝ) ≤ 256 * ((m : ℝ) / (m.totient : ℝ)) * (m : ℝ) *
                (((m.totient : ℝ) / (m : ℝ)) * (Real.log ((y : ℝ) + 1)) ^ 2) :=
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog_nn hlog_y 2) hm_pos.le).trans_eq
                (by field_simp; ring)
          _ ≤ 256 * ((m : ℝ) / (m.totient : ℝ)) * (m : ℝ) * s.selbergSum z :=
              mul_le_mul_of_nonneg_left hS_ge (by positivity)
      exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_totient_le_two_mul_prod_one_add_inv (by omega)) (by norm_num)) hm_pos.le).trans_eq
        (by ring))
    let D_z := P.divisors.filter (fun d : ℕ ↦ d ≤ z)
    have hD_card : (D_z.card : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast (Finset.card_le_card (fun d hd ↦ Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1,
         (Finset.mem_filter.mp hd).2⟩ : D_z ⊆ Finset.Icc 1 z)).trans (by rw [Nat.card_Icc]; omega)
    have h2pow_div : ∀ d : ℕ, Squarefree d → 2 ^ d.primeFactors.card = d.divisors.card := by
      intro d hd; have key := prod_primes_mul (f := fun n : ℕ ↦ n.divisors.card) (by simp)
        (fun _ _ h ↦ h.card_divisors_mul) d.primeFactors
        (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
      rw [Nat.prod_primeFactors_of_squarefree hd] at key
      exact ((Finset.prod_const 2).symm.trans (Finset.prod_congr rfl fun p hp ↦ by
        rw [(Nat.prime_of_mem_primeFactors hp).divisors,
          Finset.card_pair (Nat.prime_of_mem_primeFactors hp).ne_one.symm])).trans key.symm
    have hrem_sum : (∑ d₁ ∈ D_z, ∑ d₂ ∈ D_z,
        (Int.linearFormSolutionCount 2 a₂ b₂ (d₁.lcm d₂) : ℝ)) ≤ 4 * (z : ℝ) ^ 3 := by
      have hc : ∀ d ∈ D_z, (d.divisors.card : ℝ) ≤ 2 * Real.sqrt (z : ℝ) := fun d hd ↦
        (card_divisors_le_two_sqrt d).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (by exact_mod_cast (Finset.mem_filter.mp hd).2)) (by norm_num))
      have hpt : ∀ d₁ ∈ D_z, ∀ d₂ ∈ D_z,
          (Int.linearFormSolutionCount 2 a₂ b₂ (d₁.lcm d₂) : ℝ) ≤ 4 * (z : ℝ) :=
        fun d₁ hd₁ d₂ hd₂ ↦ by
          have hd1_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
          have hd2_dvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
          have hsq₁ := hP.squarefree_of_dvd hd1_dvd; have hsq₂ := hP.squarefree_of_dvd hd2_dvd
          have hsq_l := hP.squarefree_of_dvd (Nat.lcm_dvd hd1_dvd hd2_dvd)
          have hpf_sub : (d₁.lcm d₂).primeFactors ⊆ d₁.primeFactors ∪ d₂.primeFactors :=
            fun p hp ↦ by
              have hp_pr := Nat.prime_of_mem_primeFactors hp
              rcases hp_pr.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hp).trans
                (Nat.lcm_dvd_mul d₁ d₂)) with hd1 | hd2
              · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp_pr, hd1, hsq₁.ne_zero⟩)
              · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_pr, hd2, hsq₂.ne_zero⟩)
          have hnat : Int.linearFormSolutionCount 2 a₂ b₂ (d₁.lcm d₂) ≤
              d₁.divisors.card * d₂.divisors.card := by
            rw [goldbachSolutionCount_of_squarefree hsq_l, ← h2pow_div d₁ hsq₁,
              ← h2pow_div d₂ hsq₂, ← pow_add]
            exact ((Finset.prod_le_prod
              (fun p _ ↦ show (if p ∣ m then 1 else 2) ≤ 2 by split_ifs <;> decide)).trans_eq
              (by simp only [Finset.prod_const])).trans (Nat.pow_le_pow_right (by decide)
                ((Finset.card_le_card hpf_sub).trans (Finset.card_union_le _ _)))
          exact ((Nat.cast_le.mpr hnat).trans (by
            push_cast; exact mul_le_mul (hc d₁ hd₁) (hc d₂ hd₂) (Nat.cast_nonneg _)
              (by positivity))).trans_eq
            (by rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg z)]; ring)
      have hinner : ∀ d₁ ∈ D_z,
          (∑ d₂ ∈ D_z, (Int.linearFormSolutionCount 2 a₂ b₂ (d₁.lcm d₂) : ℝ)) ≤
            (D_z.card : ℝ) * (4 * (z : ℝ)) := fun d₁ hd₁ ↦
        (Finset.sum_le_sum (hpt d₁ hd₁)).trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul])
      have houter : (∑ d₁ ∈ D_z, ∑ d₂ ∈ D_z,
          (Int.linearFormSolutionCount 2 a₂ b₂ (d₁.lcm d₂) : ℝ)) ≤
          (D_z.card : ℝ) * ((D_z.card : ℝ) * (4 * (z : ℝ))) :=
        (Finset.sum_le_sum hinner).trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul])
      exact houter.trans ((mul_le_mul hD_card (mul_le_mul_of_nonneg_right hD_card (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring))
    have hrem_bound : (2 * (z : ℝ) + 4 * (z : ℝ) ^ 3) * (Real.log m) ^ 2 ≤ 384 * (m : ℝ) := by
      have hz1_r : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      have hz_le_z3 : (z : ℝ) ≤ (z : ℝ) ^ 3 := by
        have : 0 ≤ ((z : ℝ) - 1) ^ 2 * ((z : ℝ) + 2) := (by positivity); linarith
      have hz3_le : (z : ℝ) ^ 3 ≤ (m : ℝ) ^ (3 / 4 : ℝ) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_rpow 3).trans_eq <| by
          rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hm_pos.le]; norm_num
      have h1 := mul_le_mul
        (by linarith : 2 * (z : ℝ) + 4 * (z : ℝ) ^ 3 ≤ 6 * (m : ℝ) ^ (3 / 4 : ℝ))
        (log_sq_le_sixtyfour_rpow_quarter hm1) (sq_nonneg _)
        (by positivity : 0 ≤ 6 * (m : ℝ) ^ (3 / 4 : ℝ))
      rw [mul_mul_mul_comm, ← Real.rpow_add hm_pos] at h1; norm_num at h1; exact h1
    have hsift := Int.linearFormsSiftedCount_le_div_selbergSum_add 2 a₂ b₂ (m : ℝ) P hP
      (fun p hp _ ↦ goldbachSolCount_pos m p hp) (fun p hp _ ↦ goldbachSolCount_lt hodd p hp) hz1
    rw [max_eq_left hm_pos.le] at hsift
    have hprime_sum : (∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ a.Prime ∧ (m - a).Prime),
        vonMangoldt a * vonMangoldt (m - a)) ≤
        896 * (m : ℝ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)) := by
      have ha_ne : ∀ i : Fin 2, a₂ i ≠ 0 := by
        dsimp only [a₂]; rw [Fin.forall_fin_two]; exact ⟨one_ne_zero, by norm_num⟩
      have hcard : ((((Finset.range (m + 1)).filter
          (fun a : ℕ ↦ a.Prime ∧ (m - a).Prime)).card : ℝ)) ≤
          2 * (z : ℝ) + (Int.linearFormsSiftedCount 2 a₂ b₂ (m : ℝ) P : ℝ) := by
        exact_mod_cast (Finset.card_le_card fun a ha ↦ by
          rcases Finset.mem_filter.mp ha with ⟨ha_rng, ha_pr, hma_pr⟩
          have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_rng)
          rw [Int.mem_linearFormsPrimeFinset_iff, Nat.floor_natCast, Fin.forall_fin_two]
          refine ⟨⟨ha_pr.one_le, ha_le⟩, ⟨a, ha_pr, by dsimp only [a₂, b₂]; simp⟩,
            ⟨m - a, hma_pr, ?_⟩⟩
          dsimp only [a₂, b₂]; simp only [Fin.cons_one, neg_mul, one_mul]; zify [ha_le]; ring).trans
          (Int.linearFormsPrimeCount_le_mul_add_siftedCount 2 ha_ne (m : ℝ) z)
      have h1 : (∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ a.Prime ∧ (m - a).Prime),
          vonMangoldt a * vonMangoldt (m - a)) ≤
          (((Finset.range (m + 1)).filter (fun a ↦ a.Prime ∧ (m - a).Prime)).card : ℝ) *
            (Real.log m) ^ 2 := (Finset.sum_le_card_nsmul _ _ ((Real.log m) ^ 2) fun a ha ↦ by
        rw [sq]; exact mul_le_mul (vonMangoldt_le_log_of_le
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)))
          (vonMangoldt_le_log_of_le (Nat.sub_le m a)) vonMangoldt_nonneg
          hlog_nn).trans_eq (nsmul_eq_mul _ _)
      have h2 : (((Finset.range (m + 1)).filter (fun a ↦ a.Prime ∧ (m - a).Prime)).card : ℝ) *
          (Real.log m) ^ 2 ≤ ((m : ℝ) / s.selbergSum z) * (Real.log m) ^ 2 +
            (2 * (z : ℝ) + 4 * (z : ℝ) ^ 3) * (Real.log m) ^ 2 :=
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans_eq (add_mul _ _ _)
      have h3 : 384 * (m : ℝ) ≤ 384 * (m : ℝ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hprod_ge1
      linarith
    have hnonprime_sum : (∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ (a.Prime ∧ (m - a).Prime)),
          vonMangoldt a * vonMangoldt (m - a)) ≤
        256 * (m : ℝ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)) := by
      have hpsi_theta : (∑ k ∈ Finset.range (m + 1), if ¬ k.Prime then vonMangoldt k else 0) ≤
          2 * Real.sqrt (m : ℝ) * Real.log m := by
        have hsplit0 : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by ext k; simp; omega
        rw [hsplit0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, ite_self, zero_add]
        exact sum_Icc_not_prime_vonMangoldt_le (by omega)
      have hsym := Finset.sum_range_reflect
        (fun k ↦ if ¬ k.Prime then Real.log m * vonMangoldt k else 0) (m + 1)
      simp only [Nat.add_sub_cancel] at hsym
      calc (∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ (a.Prime ∧ (m - a).Prime)),
            vonMangoldt a * vonMangoldt (m - a)) ≤ ∑ a ∈ Finset.range (m + 1),
              ((if ¬ a.Prime then vonMangoldt a * Real.log m else 0) +
                (if ¬ (m - a).Prime then Real.log m * vonMangoldt (m - a) else 0)) :=
            (Finset.sum_le_sum fun a ha ↦ by
              rcases Finset.mem_filter.mp ha with ⟨ha_rng, hnot⟩
              have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_rng)
              by_cases hap : a.Prime
              · have hmap : ¬ (m - a).Prime := fun h ↦ hnot ⟨hap, h⟩
                simp only [hap, hmap, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_add]
                exact mul_le_mul_of_nonneg_right (vonMangoldt_le_log_of_le ha_le)
                  vonMangoldt_nonneg
              · simp only [hap, not_false_eq_true, ↓reduceIte]
                have h1 := mul_le_mul_of_nonneg_left
                  (vonMangoldt_le_log_of_le (Nat.sub_le m a))
                  (vonMangoldt_nonneg (n := a))
                have h2 : 0 ≤ if ¬ (m - a).Prime then Real.log m * vonMangoldt (m - a) else 0 := by
                  split_ifs <;> positivity
                linarith).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ ↦ by split_ifs <;> positivity)
        _ = (∑ k ∈ Finset.range (m + 1), if ¬ k.Prime then vonMangoldt k else 0) *
              (2 * Real.log m) := by
            rw [Finset.sum_add_distrib, hsym, ← Finset.sum_add_distrib, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        _ ≤ 4 * (Real.sqrt (m : ℝ) * (Real.log m) ^ 2) :=
            (mul_le_mul_of_nonneg_right hpsi_theta (by positivity)).trans_eq (by ring)
        _ ≤ 256 * (m : ℝ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)) := by
            linarith [log_sq_mul_rpow_half_le hm1,
              (le_mul_of_one_le_right (by positivity) hprod_ge1 :
                256 * (m : ℝ) ≤ 256 * (m : ℝ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)))]
    have hsplit_sum := Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
      (fun a : ℕ ↦ a.Prime ∧ (m - a).Prime) (fun a : ℕ ↦ vonMangoldt a * vonMangoldt (m - a))
    rw [goldbachWeight_succ]; simp_rw [goldbachWeight_one]; rw [← hsplit_sum]
    linarith [(mul_le_mul_of_nonneg_right
      (by linarith : 1152 * (m : ℝ) ≤ 2048 * (m : ℝ)) (by positivity) :
      1152 * (m : ℝ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)) ≤
        2048 * (m : ℝ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ)))]

/-! ### Part B (Step 2): Convolution Upper Bounds for `goldbachWeight 3` and `k ≥ 3` -/

private lemma prod_one_add_inv_le_sum_divisors {m : ℕ} (hm : 1 ≤ m) :
    (∏ p ∈ m.primeFactors, (1 + 1 / (p : ℝ))) ≤ ∑ d ∈ m.divisors, (1 / (d : ℝ)) := by
  classical
  have hm0 : m ≠ 0 := by omega
  rw [Finset.prod_one_add]; let f : Finset ℕ → ℕ := fun S ↦ ∏ p ∈ S, p
  have hcongr : (∑ S ∈ m.primeFactors.powerset, ∏ p ∈ S, (1 / (p : ℝ))) =
      ∑ S ∈ m.primeFactors.powerset, (1 / (f S : ℝ)) := Finset.sum_congr rfl fun S _ ↦ by
    dsimp only [f]; simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]
  have himg : (∑ d ∈ m.primeFactors.powerset.image f, (1 / (d : ℝ))) =
      ∑ S ∈ m.primeFactors.powerset, (1 / (f S : ℝ)) := Finset.sum_image fun S₁ hS₁ S₂ hS₂ heq ↦ by
    have h1 := Nat.primeFactors_prod fun _ hp ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hp)
    have h2 := Nat.primeFactors_prod fun _ hp ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hp)
    dsimp only [f] at heq; rw [← h1, ← h2, heq]
  rw [hcongr, ← himg]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr
    fun S hS ↦ Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id
      (Finset.mem_powerset.mp hS)).trans (Nat.prod_primeFactors_dvd m), hm0⟩)
    fun _ _ _ ↦ by positivity

private lemma sum_Icc_one_div_mul_totient_le (D : ℕ) :
    (∑ d ∈ Finset.Icc 1 D, 1 / ((d : ℝ) * (d.totient : ℝ))) ≤ 8 := by
  classical
  have hpt : ∀ d ∈ Finset.Icc 1 D, 1 / ((d : ℝ) * (d.totient : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 D, if k ∣ d then 2 * ((1 / (k : ℝ)) * (1 / (d : ℝ) ^ 2)) else 0 := by
    intro d hd; rcases Finset.mem_Icc.mp hd with ⟨hd1, hdD⟩
    have hratio := (div_totient_le_two_mul_prod_one_add_inv hd1).trans
      (mul_le_mul_of_nonneg_left (prod_one_add_inv_le_sum_divisors hd1) (by norm_num))
    calc 1 / ((d : ℝ) * (d.totient : ℝ))
        ≤ (1 / (d : ℝ) ^ 2) * (2 * ∑ k ∈ d.divisors, (1 / (k : ℝ))) :=
          (by field_simp : 1 / ((d : ℝ) * (d.totient : ℝ)) =
            (1 / (d : ℝ) ^ 2) * ((d : ℝ) / (d.totient : ℝ))) ▸
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ∑ k ∈ Finset.Icc 1 D, if k ∣ d then 2 * ((1 / (k : ℝ)) * (1 / (d : ℝ) ^ 2)) else 0 := by
          rw [← Finset.sum_filter, show (Finset.Icc 1 D).filter (fun k : ℕ ↦ k ∣ d) = d.divisors by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨fun ⟨_, h⟩ ↦ ⟨h, by omega⟩, fun ⟨h, _⟩ ↦
              ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hdD⟩, h⟩⟩,
            Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinner : ∀ k ∈ Finset.Icc 1 D,
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d : ℕ ↦ k ∣ d), (1 / (d : ℝ) ^ 2)) ≤
        2 * (1 / (k : ℝ) ^ 2) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub : (Finset.Icc 1 D).filter (fun d : ℕ ↦ k ∣ d) ⊆
        (Finset.Icc 1 D).image (fun r : ℕ ↦ k * r) := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdI, hkd⟩; rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdD⟩
      exact Finset.mem_image.mpr ⟨d / k, Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hkd) hk1, (Nat.div_le_self d k).trans hdD⟩,
        Nat.mul_div_cancel' hkd⟩
    calc (∑ d ∈ (Finset.Icc 1 D).filter (fun d : ℕ ↦ k ∣ d), (1 / (d : ℝ) ^ 2))
        ≤ ∑ r ∈ Finset.Icc 1 D, (1 / ((k * r : ℕ) : ℝ) ^ 2) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
      _ ≤ 2 * (1 / (k : ℝ) ^ 2) := by
          rw [show (∑ r ∈ Finset.Icc 1 D, (1 / ((k * r : ℕ) : ℝ) ^ 2)) =
              (1 / (k : ℝ) ^ 2) * ∑ r ∈ Finset.Icc 1 D, (1 / (r : ℝ) ^ 2) by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; push_cast; field_simp]
          exact (mul_le_mul_of_nonneg_left (sum_Icc_one_div_sq_le_two D) (by positivity)).trans_eq
            (by ring)
  calc (∑ d ∈ Finset.Icc 1 D, 1 / ((d : ℝ) * (d.totient : ℝ)))
      ≤ 2 * ∑ k ∈ Finset.Icc 1 D, (1 / (k : ℝ)) *
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d : ℕ ↦ k ∣ d), (1 / (d : ℝ) ^ 2) :=
        (Finset.sum_le_sum hpt).trans_eq (by
          rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> ring)
    _ ≤ 4 * ∑ k ∈ Finset.Icc 1 D, (1 / (k : ℝ) ^ 2) := by
        rw [show (4 : ℝ) * ∑ k ∈ Finset.Icc 1 D, (1 / (k : ℝ) ^ 2) =
            2 * ∑ k ∈ Finset.Icc 1 D, (2 * (1 / (k : ℝ) ^ 2)) by rw [← Finset.mul_sum]; ring]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by norm_num)
        have hinv1 : 1 / (k : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast (Finset.mem_Icc.mp hk).1)).mpr
            (by exact_mod_cast (Finset.mem_Icc.mp hk).1)
        exact (mul_le_mul_of_nonneg_left (hinner k hk) (by positivity)).trans
          (mul_le_of_le_one_left (by positivity) hinv1)
    _ ≤ 8 := (mul_le_mul_of_nonneg_left (sum_Icc_one_div_sq_le_two D) (by norm_num)).trans_eq
        (by norm_num)

private lemma card_filter_sub_prime_le {d n : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : 1 < y)
    (hy_ge : ((n / d : ℕ) : ℝ) ≤ y) :
    (((Finset.Icc 1 (n / d)).filter (fun r : ℕ ↦ (n - d * r).Prime)).card : ℝ) ≤
      1 + 8 * ((d : ℝ) / (d.totient : ℝ)) * (y / Real.log y) := by
  classical
  let S := (Finset.Icc 1 (n / d)).filter (fun r : ℕ ↦ (n - d * r).Prime)
  let P_lin := Int.linearFormsPrimeFinset 1 (fun _ ↦ (d : ℤ)) (fun _ ↦ ((n % d : ℕ) : ℤ)) y
  have hdr_le : ∀ r : ℕ, r ≤ n / d → d * r ≤ n := fun r hrd ↦
    (Nat.mul_le_mul_left d hrd).trans ((mul_comm d (n / d)).le.trans (Nat.div_mul_le_self n d))
  have hmod_of : ∀ r : ℕ, r ≤ n / d → (n - d * r) % d = n % d := fun r hrd ↦ by
    have h1 := Nat.add_mul_mod_self_left (n - d * r) d r
    rw [Nat.sub_add_cancel (hdr_le r hrd)] at h1; exact h1.symm
  have hmaps : S.image (fun r : ℕ ↦ (n - d * r) / d) ⊆ insert 0 P_lin := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩; rcases Finset.mem_filter.mp hr with ⟨hrI, hrp⟩
    rcases ((n - d * r) / d).eq_zero_or_pos with h0 | hpos
    · exact Finset.mem_insert.mpr (Or.inl h0)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      rw [Int.mem_linearFormsPrimeFinset_iff, Fin.forall_fin_one]
      refine ⟨⟨hpos, (Nat.div_le_div_right (Nat.sub_le n (d * r))).trans (Nat.le_floor hy_ge)⟩,
        ⟨n - d * r, hrp, ?_⟩⟩
      exact_mod_cast (by rw [← hmod_of r (Finset.mem_Icc.mp hrI).2]; exact Nat.div_add_mod _ d :
        d * ((n - d * r) / d) + n % d = n - d * r)
  have hinj : Set.InjOn (fun r : ℕ ↦ (n - d * r) / d) (S : Set ℕ) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    dsimp only at heq; have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).2
    have hr2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).2
    have hsub_eq : n - d * r₁ = n - d * r₂ := by
      calc n - d * r₁ = d * ((n - d * r₁) / d) + (n - d * r₁) % d := (Nat.div_add_mod _ d).symm
        _ = d * ((n - d * r₂) / d) + (n - d * r₂) % d := by rw [heq, hmod_of r₁ hr1, hmod_of r₂ hr2]
        _ = n - d * r₂ := Nat.div_add_mod _ d
    have h1 := hdr_le r₁ hr1; have h2 := hdr_le r₂ hr2
    exact Nat.eq_of_mul_eq_mul_left hd (by omega)
  have hcard_le : S.card ≤ 1 + Int.linearFormsPrimeCount 1 (fun _ ↦ (d : ℤ))
      (fun _ ↦ ((n % d : ℕ) : ℤ)) y := by
    rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card hmaps).trans
      ((Finset.card_insert_le 0 P_lin).trans_eq (add_comm _ 1))
  exact (Nat.cast_le.mpr hcard_le).trans (by
    rw [Nat.cast_add, Nat.cast_one]; exact add_le_add_right
      (Int.linearFormsPrimeCount_one_le_mul_div_totient_mul_div_log hd ((n % d : ℕ) : ℤ) hy) 1)

private lemma sum_Icc_one_div_le_one_add_log {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ Finset.Icc 1 D, (1 / (d : ℝ))) ≤ 1 + Real.log (D : ℝ) := by
  induction D, hD using Nat.le_induction with
  | base => simp [Real.log_one]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]; push_cast
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpos1 hm_pos)
    rw [inv_div, Real.log_div hpos1.ne' hm_pos.ne'] at h1
    have h2 : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by field_simp; ring
    linarith

private lemma sum_Icc_sub_mul_le_sum_Icc {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ m, 0 ≤ f m)
    {d : ℕ} (hd : 1 ≤ d) (K n : ℕ) :
    (∑ r ∈ Finset.Icc 1 K, f (n - d * r)) ≤ ∑ m ∈ Finset.Icc 1 n, f m := by
  classical
  have hfilt : (∑ r ∈ Finset.Icc 1 K, f (n - d * r)) =
      ∑ r ∈ (Finset.Icc 1 K).filter (fun r : ℕ ↦ 1 ≤ n - d * r), f (n - d * r) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_).symm
    have h0 : n - d * r = 0 := by
      have h1 : ¬ 1 ≤ n - d * r := fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨hr, h1⟩); omega
    rw [h0, hf0]
  have himg : (∑ m ∈ ((Finset.Icc 1 K).filter (fun r : ℕ ↦ 1 ≤ n - d * r)).image
      (fun r ↦ n - d * r), f m) =
      ∑ r ∈ (Finset.Icc 1 K).filter (fun r : ℕ ↦ 1 ≤ n - d * r), f (n - d * r) :=
    Finset.sum_image fun r₁ hr₁ r₂ hr₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hr₁).2; have h2 := (Finset.mem_filter.mp hr₂).2
      exact Nat.eq_of_mul_eq_mul_left hd (by omega)
  rw [hfilt, ← himg]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr
    fun r hr ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hr).2, Nat.sub_le n (d * r)⟩)
    fun _ _ _ ↦ hf_nn _

/-- Unconditional ternary Goldbach convolution upper bound: there exists `C₃ > 0` such that
for all `n ≥ 1`, `goldbachWeight 3 n ≤ C₃ * (n : ℝ) ^ 2`. -/
theorem exists_goldbachWeight_three_le :
    ∃ C₃ > 0, ∀ n : ℕ, 1 ≤ n → goldbachWeight 3 n ≤ C₃ * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨C₂, hC₂_pos, hG₂⟩ := exists_goldbachWeight_two_le
  refine ⟨C₂ * 2048, by positivity, fun n hn1 ↦ ?_⟩; by_cases hn4 : n < 4
  · rw [show goldbachWeight 3 n = 0 by
      rw [goldbachWeight_succ]; refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); by_cases hm2 : m < 2
      · rw [goldbachWeight_eq_zero_of_lt hm2, zero_mul]
      · have hnm : n - m < 2 := by omega
        interval_cases h : n - m <;> simp]; positivity
  push Not at hn4; have hn_pos_r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hstep1 : goldbachWeight 3 n ≤ C₂ * (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, (1 / (d : ℝ)) *
      ∑ r ∈ Finset.Icc 1 (n / d), vonMangoldt (n - d * r) := by
    rw [goldbachWeight_succ, show ∑ m ∈ Finset.range (n + 1),
        goldbachWeight 2 m * vonMangoldt (n - m) =
        ∑ m ∈ Finset.Icc 2 n, goldbachWeight 2 m * vonMangoldt (n - m) by
      refine (Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)) fun m hm hnot ↦ ?_).symm
      have hm2 : m < 2 := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        simp only [Finset.mem_Icc] at hnot; omega
      rw [goldbachWeight_eq_zero_of_lt hm2, zero_mul]]
    have hrewrite : ∀ m ∈ Finset.Icc 2 n, (∑ d ∈ m.divisors, (1 / (d : ℝ))) * vonMangoldt (n - m) =
        ∑ d ∈ Finset.Icc 1 n, if d ∣ m then (1 / (d : ℝ)) * vonMangoldt (n - m) else 0 := by
      intro m hm; rcases Finset.mem_Icc.mp hm with ⟨hm2, hmn⟩
      rw [← Finset.sum_filter, show (Finset.Icc 1 n).filter (fun d : ℕ ↦ d ∣ m) = m.divisors by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, h⟩ ↦ ⟨h, by omega⟩, fun ⟨h, _⟩ ↦
          ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hmn⟩, h⟩⟩,
        Finset.sum_mul]
    calc ∑ m ∈ Finset.Icc 2 n, goldbachWeight 2 m * vonMangoldt (n - m) ≤ ∑ m ∈ Finset.Icc 2 n,
            C₂ * (n : ℝ) * ((∑ d ∈ m.divisors, (1 / (d : ℝ))) * vonMangoldt (n - m)) :=
          Finset.sum_le_sum fun m hm ↦ by
            rcases Finset.mem_Icc.mp hm with ⟨hm2, hmn⟩
            have h1 := (hG₂ m hm2).trans (mul_le_mul (mul_le_mul_of_nonneg_left
              (by exact_mod_cast hmn : (m : ℝ) ≤ n) hC₂_pos.le)
              (prod_one_add_inv_le_sum_divisors (by omega))
              (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
            exact (mul_le_mul_of_nonneg_right h1 vonMangoldt_nonneg).trans_eq (by ring)
      _ = C₂ * (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ (Finset.Icc 2 n).filter (fun m : ℕ ↦ d ∣ m),
              (1 / (d : ℝ)) * vonMangoldt (n - m) := by
          rw [← Finset.mul_sum, Finset.sum_congr rfl hrewrite, Finset.sum_comm]
          simp_rw [Finset.sum_filter]
      _ ≤ C₂ * (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, (1 / (d : ℝ)) *
            ∑ r ∈ Finset.Icc 1 (n / d), vonMangoldt (n - d * r) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd ↦ ?_) (by positivity)
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1; rw [Finset.mul_sum]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
            rcases Finset.mem_filter.mp hm with ⟨hmI, hdm⟩
            rcases Finset.mem_Icc.mp hmI with ⟨_, hmn⟩
            exact Finset.mem_image.mpr ⟨m / d, Finset.mem_Icc.mpr
              ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd1, Nat.div_le_div_right hmn⟩,
              Nat.mul_div_cancel' hdm⟩) fun _ _ _ ↦ by positivity).trans
            (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
  let D : ℕ := ⌊Real.sqrt (n : ℝ)⌋₊
  have hD2 : 2 ≤ D := Nat.le_floor <| by
    rw [Real.le_sqrt (by norm_num) hn_pos_r.le]; exact_mod_cast (by omega : 4 ≤ n)
  have hD_le_sqrt : (D : ℝ) ≤ Real.sqrt (n : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hD_le_n : D ≤ n := by exact_mod_cast hD_le_sqrt.trans (sqrt_le_self_of_one_le hn1_r)
  have hlarge_d : (∑ d ∈ Finset.Ioc D n, (1 / (d : ℝ)) *
      ∑ r ∈ Finset.Icc 1 (n / d), vonMangoldt (n - d * r)) ≤ 128 * (n : ℝ) := by
    have hD_ge : Real.sqrt (n : ℝ) ≤ 2 * (D : ℝ) := by
      have := Nat.lt_floor_add_one (Real.sqrt (n : ℝ)); have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
      linarith
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have hlog_sqrt : Real.log n ≤ 2 * Real.sqrt (n : ℝ) := by
      have h := log_le_inv_rpow (by norm_num : (0 : ℝ) < 1 / 2) hn_pos_r
      rw [Real.sqrt_eq_rpow]; norm_num at h ⊢; exact h
    have hterm_d : ∀ d ∈ Finset.Ioc D n, (1 / (d : ℝ)) *
        ∑ r ∈ Finset.Icc 1 (n / d), vonMangoldt (n - d * r) ≤
        ((n : ℝ) * Real.log n) * (1 / (d : ℝ) ^ 2) := fun d hd ↦ by
      have hd1 : 1 ≤ d := by have h := (Finset.mem_Ioc.mp hd).1; omega
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
      have hdiv_le : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
        (le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
      have hsum_r : (∑ r ∈ Finset.Icc 1 (n / d), vonMangoldt (n - d * r)) ≤
          ((n : ℝ) / (d : ℝ)) * Real.log n := ((Finset.sum_le_card_nsmul _ _ (Real.log n) fun r _ ↦
          vonMangoldt_le_log_of_le (Nat.sub_le n (d * r))).trans_eq
          (by rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel])).trans
          (mul_le_mul_of_nonneg_right hdiv_le hlog_nn)
      exact (mul_le_mul_of_nonneg_left hsum_r (by positivity)).trans_eq (by field_simp)
    have hsum_le : (∑ d ∈ Finset.Ioc D n, (1 / (d : ℝ)) *
        ∑ r ∈ Finset.Icc 1 (n / d), vonMangoldt (n - d * r)) ≤
        ((n : ℝ) * (2 * Real.sqrt (n : ℝ))) * (2 / Real.sqrt (n : ℝ)) :=
      (Finset.sum_le_sum hterm_d).trans <| by
        rw [← Finset.mul_sum]; exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_sqrt hn_pos_r.le)
          ((sum_Ioc_one_div_sq_le_inv (by omega)).trans
            (by rw [div_le_div_iff₀ hD_pos (Real.sqrt_pos.mpr hn_pos_r)]; linarith))
          (by positivity) (by positivity)
    have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos_r).ne'
    have hprod : ((n : ℝ) * (2 * Real.sqrt (n : ℝ))) * (2 / Real.sqrt (n : ℝ)) = 4 * (n : ℝ) := by
      field_simp; norm_num
    linarith
  have hsmall_d : (∑ d ∈ Finset.Icc 1 D, (1 / (d : ℝ)) *
      ∑ r ∈ Finset.Icc 1 (n / d), vonMangoldt (n - d * r)) ≤ 1600 * (n : ℝ) := by
    have hpt_d : ∀ d ∈ Finset.Icc 1 D, (1 / (d : ℝ)) *
        (∑ r ∈ Finset.Icc 1 (n / d), vonMangoldt (n - d * r)) ≤
          128 * (n : ℝ) * (1 / ((d : ℝ) * (d.totient : ℝ))) +
            (1 / (d : ℝ)) * (2 * Real.sqrt (n : ℝ) * Real.log n + Real.log n) := by
      intro d hd; rcases Finset.mem_Icc.mp hd with ⟨hd1, hdD⟩
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
      have hnonprime : (∑ r ∈ (Finset.Icc 1 (n / d)).filter (fun r : ℕ ↦ ¬ (n - d * r).Prime),
          vonMangoldt (n - d * r)) ≤ 2 * Real.sqrt (n : ℝ) * Real.log n := by
        rw [Finset.sum_filter]
        exact (sum_Icc_sub_mul_le_sum_Icc (f := fun m ↦ if ¬ m.Prime then vonMangoldt m else 0)
          (by simp) (fun _ ↦ by split_ifs <;> positivity) hd1 (n / d) n).trans
          (sum_Icc_not_prime_vonMangoldt_le hn1)
      have hprime : (∑ r ∈ (Finset.Icc 1 (n / d)).filter (fun r : ℕ ↦ (n - d * r).Prime),
          vonMangoldt (n - d * r)) ≤ 128 * (n : ℝ) * (1 / (d.totient : ℝ)) + Real.log n := by
        by_cases hcop : n.Coprime d
        · let y : ℝ := (n : ℝ) / (d : ℝ)
          have hy_ge_sqrt : Real.sqrt (n : ℝ) ≤ y := by
            dsimp only [y]; rw [le_div_iff₀ hd_pos]
            exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hdD).trans hD_le_sqrt)
              (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn_pos_r.le)
          have hy2 : 2 ≤ y := by
            have h2eq : (2 : ℝ) = Real.sqrt 4 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
            exact (h2eq.symm ▸ Real.sqrt_le_sqrt
              (by exact_mod_cast hn4 : (4 : ℝ) ≤ (n : ℝ))).trans hy_ge_sqrt
          have hy1 : 1 < y := by linarith
          have hlog_y : Real.log n / 2 ≤ Real.log y := by
            have h1 := Real.log_le_log (Real.sqrt_pos.mpr hn_pos_r) hy_ge_sqrt
            rwa [Real.log_sqrt hn_pos_r.le] at h1
          have hcard_p := card_filter_sub_prime_le hd1 hy1
            ((le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n d))
          have hdiv : Real.log n / Real.log y ≤ 2 := by
            rw [div_le_iff₀ (Real.log_pos hy1)]; linarith
          have h1 : (∑ r ∈ (Finset.Icc 1 (n / d)).filter (fun r : ℕ ↦ (n - d * r).Prime),
              vonMangoldt (n - d * r)) ≤ (((Finset.Icc 1 (n / d)).filter
                (fun r : ℕ ↦ (n - d * r).Prime)).card : ℝ) * Real.log n :=
            (Finset.sum_le_card_nsmul _ _ (Real.log n) fun r _ ↦
              vonMangoldt_le_log_of_le (Nat.sub_le n (d * r))).trans_eq (nsmul_eq_mul _ _)
          have h2 : (((Finset.Icc 1 (n / d)).filter (fun r : ℕ ↦ (n - d * r).Prime)).card : ℝ) *
              Real.log n ≤ Real.log n + 8 * ((d : ℝ) / (d.totient : ℝ)) * y *
                (Real.log n / Real.log y) :=
            (mul_le_mul_of_nonneg_right hcard_p hlog_nn).trans_eq (by ring)
          have h3 := mul_le_mul_of_nonneg_left hdiv
            (by positivity : 0 ≤ 8 * ((d : ℝ) / (d.totient : ℝ)) * y)
          have h4 : 8 * ((d : ℝ) / (d.totient : ℝ)) * y * 2 =
              16 * (n : ℝ) * (1 / (d.totient : ℝ)) := by dsimp only [y]; field_simp; ring
          have : 0 ≤ (n : ℝ) * (1 / (d.totient : ℝ)) := (by positivity); linarith
        · let g := n.gcd d; have hg2 : 2 ≤ g := by
            have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left (by omega); have hg1 : g ≠ 1 := hcop; omega
          have hsub1 : (Finset.Icc 1 (n / d)).filter (fun r : ℕ ↦ (n - d * r).Prime) ⊆
              {(n - g) / d} := fun r hr ↦ by
            rcases Finset.mem_filter.mp hr with ⟨hrI, hrp⟩; have hdr_le : d * r ≤ n :=
              (Nat.mul_le_mul_left d (Finset.mem_Icc.mp hrI).2).trans
                ((mul_comm d (n / d)).le.trans (Nat.div_mul_le_self n d))
            have h_eq_g : n - d * r = g := (hrp.dvd_iff_eq (by omega)).mp
              (Nat.dvd_sub (Nat.gcd_dvd_left n d) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right n d) r))
            rw [Finset.mem_singleton]; exact Nat.eq_div_of_mul_eq_right (by omega) (by omega)
          have h1 : (∑ r ∈ (Finset.Icc 1 (n / d)).filter (fun r : ℕ ↦ (n - d * r).Prime),
              vonMangoldt (n - d * r)) ≤ Real.log n :=
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ vonMangoldt_nonneg).trans
              (Finset.sum_le_sum fun r _ ↦
                vonMangoldt_le_log_of_le (Nat.sub_le n (d * r)))).trans_eq (by simp)
          linarith [show (0 : ℝ) ≤ 128 * (n : ℝ) * (1 / (d.totient : ℝ)) by positivity]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n / d))
        (fun r : ℕ ↦ (n - d * r).Prime)]
      exact (mul_le_mul_of_nonneg_left (add_le_add hprime hnonprime) (by positivity)).trans_eq
        (by simp only [one_div, mul_inv]; ring)
    have htail_small : (∑ d ∈ Finset.Icc 1 D, (1 / (d : ℝ))) *
        (2 * Real.sqrt (n : ℝ) * Real.log n + Real.log n) ≤ 576 * (n : ℝ) := by
      have hlog1 : 1 ≤ Real.log n := by
        have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        simpa [Real.log_exp] using
          (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < n)).le
      have h1 : (∑ d ∈ Finset.Icc 1 D, (1 / (d : ℝ))) ≤ 3 * Real.log n := by
        have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
        linarith [sum_Icc_one_div_le_one_add_log (by omega : 1 ≤ D),
          Real.log_le_log hD_pos (by exact_mod_cast hD_le_n : (D : ℝ) ≤ n)]
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos_r.le]; exact_mod_cast hn4
      have hlin : 2 * Real.sqrt (n : ℝ) * Real.log n + Real.log n ≤
          3 * (Real.sqrt (n : ℝ) * Real.log n) := by
        have := mul_le_mul_of_nonneg_right hsqrt2 hlog_nn; linarith
      have h2 : (∑ d ∈ Finset.Icc 1 D, (1 / (d : ℝ))) *
          (2 * Real.sqrt (n : ℝ) * Real.log n + Real.log n) ≤
          9 * (Real.sqrt (n : ℝ) * (Real.log n) ^ 2) :=
        (mul_le_mul h1 hlin (by positivity) (by positivity)).trans_eq (by ring)
      exact h2.trans ((mul_le_mul_of_nonneg_left (log_sq_mul_rpow_half_le hn1_r)
        (by norm_num)).trans_eq (by ring))
    have hsum1 : (∑ d ∈ Finset.Icc 1 D, (1 / (d : ℝ)) *
        ∑ r ∈ Finset.Icc 1 (n / d), vonMangoldt (n - d * r)) ≤ 128 * (n : ℝ) * 8 + 576 * (n : ℝ) :=
      (Finset.sum_le_sum hpt_d).trans <| by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (sum_Icc_one_div_mul_totient_le D)
          (by positivity)) htail_small
    linarith
  have hunion : Finset.Icc 1 n = Finset.Icc 1 D ∪ Finset.Ioc D n := by ext d; simp; omega
  rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun d h1 h2 ↦ by
    rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)] at hstep1
  exact (hstep1.trans (mul_le_mul_of_nonneg_left (add_le_add hsmall_d hlarge_d)
    (by positivity))).trans ((mul_le_mul_of_nonneg_left
      (by linarith : 1600 * (n : ℝ) + 128 * (n : ℝ) ≤ 2048 * (n : ℝ))
      (by positivity)).trans_eq (by ring))

/-- Unconditional `k`-fold Goldbach convolution upper bound (`k ≥ 3`): for every `k ≥ 3`,
there exists `C_k > 0` such that `goldbachWeight k n ≤ C_k * (n : ℝ) ^ (k - 1)` for `n ≥ 1`. -/
theorem exists_goldbachWeight_le_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → goldbachWeight k n ≤ C * (n : ℝ) ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => exact exists_goldbachWeight_three_le
  | succ m hm ih =>
    obtain ⟨C, hC_pos, hCm⟩ := ih
    refine ⟨C * (Real.log 4 + 4), by positivity, fun n hn1 ↦ ?_⟩; have hm1 : 1 ≤ m := by omega
    rw [goldbachWeight_succ, show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ,
      show ∑ r ∈ Finset.range (n + 1), goldbachWeight m r * vonMangoldt (n - r) =
        ∑ r ∈ Finset.Icc 1 n, goldbachWeight m r * vonMangoldt (n - r) by
      refine (Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)) fun r hr hnot ↦ ?_).symm
      have hr0 : r = 0 := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); simp at hnot; omega
      subst hr0; rw [goldbachWeight_zero_right hm1, zero_mul]]
    have hpsi_sum : (∑ r ∈ Finset.Icc 1 n, vonMangoldt (n - r)) ≤ (Real.log 4 + 4) * (n : ℝ) := by
      have h1 := sum_Icc_sub_mul_le_sum_Icc (ArithmeticFunction.map_zero (f := vonMangoldt))
        (fun _ ↦ vonMangoldt_nonneg) (le_refl 1) n n; simp only [one_mul] at h1
      have hpsi_eq : (∑ m ∈ Finset.Icc 1 n, vonMangoldt m) = Chebyshev.psi (n : ℝ) := by
        rw [Chebyshev.psi, Nat.floor_natCast, show Finset.Icc 1 n = Finset.Ioc 0 n by
          ext r; simp; omega]
      exact h1.trans (hpsi_eq.le.trans (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)))
    have hsum_le : (∑ r ∈ Finset.Icc 1 n, goldbachWeight m r * vonMangoldt (n - r)) ≤
        (C * (n : ℝ) ^ (m - 1)) * ∑ r ∈ Finset.Icc 1 n, vonMangoldt (n - r) :=
      (Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
        ((hCm r (Finset.mem_Icc.mp hr).1).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg r)
            (by exact_mod_cast (Finset.mem_Icc.mp hr).2 : (r : ℝ) ≤ n) _) hC_pos.le))
        vonMangoldt_nonneg).trans_eq (by rw [← Finset.mul_sum])
    exact hsum_le.trans ((mul_le_mul_of_nonneg_left hpsi_sum (by positivity)).trans_eq (by ring))

end Papers.arxiv_2409_13368
