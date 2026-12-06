module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Shifted Zeta Dirichlet Coefficients and Near-Diagonal Series Bounds

This module formalizes the Dirichlet series coefficients $D_y(n)$ of the shifted
logarithmic-derivative zeta product $\mathscr{D}_y(s) = (\zeta'/\zeta)(s)\zeta(s+iy)$, and the
near-diagonal series bound from W. D. Banks,
*Shifting the ordinates of zeros of the Riemann zeta function* (`arXiv:2405.11084v2`).

## Main declarations

* `shiftDirichletCoeff`: the Dirichlet coefficients $D_y(n) = -\sum_{ab=n} \Lambda(a) b^{-iy}$,
  with exact prime evaluation (`shiftDirichletCoeff_prime`), upper bound
  $\|D_y(n)\| \le \log n$ (`norm_shiftDirichletCoeff_le`), and phase identity
  (`shiftDirichletCoeff_mul_cpow_im`).
* `shiftZetaMeromorphic`: the meromorphic product $\mathscr{D}_y(s) = (\zeta'/\zeta)(s)\zeta(s+iy)$,
  identified for $\mathrm{Re}(s) > 1$ with the L-series of $D_y(n)$
  (`LSeries_shiftDirichletCoeff_eq`) and its conjugate (`LSeries_star_shiftDirichletCoeff_eq`).
* `series_bound_near_diagonal`: the sharp near-diagonal bound
  $\sum_{n \ne m} \|D_y(n)\| / (n^c |\log(m/n)|) \ll \log^2 m$ for integers $m \ge 10$ and
  $c = 1 + 1/\log m$, alongside `series_bound_near_diagonal_counterexample`.

## Source correspondence

* `\eqref{eq:Dyn lower bound}`: `shiftDirichletCoeff_prime`
* `\eqref{eq:Dyn upper bound}`: `norm_shiftDirichletCoeff_le`
* `\label{lem:series bound}` (`\eqref{eq:S}`): `series_bound_near_diagonal`

## Formalization Notes

* `\label{lem:series bound}` (`\eqref{eq:S}`, `arXiv:2405.11084v2`): The statement in the source
  permits arbitrary real $x \ge 10$, whereas the proof treats $x$ as an integer (matching the
  prime parameter $x$ in the main theorem). For non-integer $x \to m^+$ with $m \ge 10$ and
  $D_y(m) \ne 0$ (such as $y = 0$, $m = 10$), the $n = m$ term grows like $|x - m|^{-1}$ while
  $\log^2 x \to \log^2 m$. `series_bound_near_diagonal` states the sharp bound for integer
  $x = m \ge 10$, and `series_bound_near_diagonal_counterexample` refutes the real-$x$ statement.
-/

@[expose] public section

namespace Papers.arxiv_2405_11084

open Complex Filter Finset Topology
open scoped ArithmeticFunction.vonMangoldt LSeries.notation

/-! ### Dirichlet series coefficients $D_y(n)$ -/

/-- The $n$-th Dirichlet series coefficient $D_y(n) = -\sum_{ab=n} \Lambda(a) b^{-iy}$ of
$\mathscr{D}_y(s) = (\zeta'/\zeta)(s)\zeta(s+iy)$, set to $0$ at $n = 0$. -/
noncomputable def shiftDirichletCoeff (y : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else -∑ d ∈ n.divisors,
    (Λ d : ℂ) * ((n / d : ℕ) : ℂ) ^ (-(y : ℂ) * Complex.I)

lemma shiftDirichletCoeff_def (y : ℝ) (n : ℕ) :
    shiftDirichletCoeff y n =
      if n = 0 then 0
      else -∑ d ∈ n.divisors,
        (Λ d : ℂ) * ((n / d : ℕ) : ℂ) ^ (-(y : ℂ) * Complex.I) :=
  rfl

@[simp]
lemma shiftDirichletCoeff_zero (y : ℝ) : shiftDirichletCoeff y 0 = 0 :=
  ite_eq_left rfl

@[simp]
lemma shiftDirichletCoeff_one (y : ℝ) : shiftDirichletCoeff y 1 = 0 := by
  simp [shiftDirichletCoeff]

/-- Exact evaluation $D_y(p) = -\log p$ at every prime $p$. -/
theorem shiftDirichletCoeff_prime (y : ℝ) {p : ℕ} (hp : p.Prime) :
    shiftDirichletCoeff y p = -(Real.log p : ℂ) := by
  rw [shiftDirichletCoeff, ite_eq_right hp.ne_zero, hp.divisors,
    Finset.sum_pair hp.ne_one.symm]
  simp [ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.div_self hp.pos]

/-- Upper bound $\|D_y(n)\| \le \log n$ for every $n \ge 1$. -/
theorem norm_shiftDirichletCoeff_le (y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖shiftDirichletCoeff y n‖ ≤ Real.log n := by
  have hn0 : n ≠ 0 := by omega
  rw [shiftDirichletCoeff, ite_eq_right hn0, norm_neg]
  calc
    ‖∑ d ∈ n.divisors, (Λ d : ℂ) * ((n / d : ℕ) : ℂ) ^ (-(y : ℂ) * Complex.I)‖
      ≤ ∑ d ∈ n.divisors, ‖(Λ d : ℂ) * ((n / d : ℕ) : ℂ) ^ (-(y : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
    _ = ∑ d ∈ n.divisors, Λ d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hq_pos : 0 < n / d :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
            (Nat.pos_of_mem_divisors hd)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos hq_pos]
        simp
    _ = Real.log n := ArithmeticFunction.vonMangoldt_sum

/-- Phase identity $D_y(n) n^{iy} = -\sum_{d \mid n} \Lambda(d) d^{iy}$ for $n \ge 1$. -/
theorem shiftDirichletCoeff_mul_cpow_im (y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    shiftDirichletCoeff y n * (n : ℂ) ^ ((y : ℂ) * Complex.I) =
      -∑ d ∈ n.divisors, (Λ d : ℂ) * (d : ℂ) ^ ((y : ℂ) * Complex.I) := by
  have hn0 : n ≠ 0 := by omega
  rw [shiftDirichletCoeff, ite_eq_right hn0, neg_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hq_pos : 0 < n / d :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_mem_divisors hd)
  have hnq : ((n / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hmul : (n : ℂ) = (d : ℂ) * ((n / d : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
  calc
    (Λ d : ℂ) * ((n / d : ℕ) : ℂ) ^ (-(y : ℂ) * Complex.I) * (n : ℂ) ^ ((y : ℂ) * Complex.I)
      = (Λ d : ℂ) * ((n / d : ℕ) : ℂ) ^ (-(y : ℂ) * Complex.I) *
          ((d : ℂ) ^ ((y : ℂ) * Complex.I) * ((n / d : ℕ) : ℂ) ^ ((y : ℂ) * Complex.I)) := by
        rw [hmul, Complex.natCast_mul_natCast_cpow]
    _ = (Λ d : ℂ) * (d : ℂ) ^ ((y : ℂ) * Complex.I) *
          (((n / d : ℕ) : ℂ) ^ (-(y : ℂ) * Complex.I) *
            ((n / d : ℕ) : ℂ) ^ ((y : ℂ) * Complex.I)) := by ring
    _ = (Λ d : ℂ) * (d : ℂ) ^ ((y : ℂ) * Complex.I) * 1 := by
        rw [← Complex.cpow_add _ _ hnq,
          show -(y : ℂ) * Complex.I + (y : ℂ) * Complex.I = 0 by ring, Complex.cpow_zero]
    _ = (Λ d : ℂ) * (d : ℂ) ^ ((y : ℂ) * Complex.I) := mul_one _

/-! ### Meromorphic product $\mathscr{D}_y(s)$ and Dirichlet series identities -/

/-- The meromorphic function $\mathscr{D}_y(s) = (\zeta'/\zeta)(s)\zeta(s+iy)$. -/
noncomputable def shiftZetaMeromorphic (y : ℝ) (s : ℂ) : ℂ :=
  logDeriv riemannZeta s * riemannZeta (s + (y : ℂ) * Complex.I)

lemma shiftZetaMeromorphic_def (y : ℝ) (s : ℂ) :
    shiftZetaMeromorphic y s = logDeriv riemannZeta s * riemannZeta (s + (y : ℂ) * Complex.I) :=
  rfl

private noncomputable def imShiftSeq (y : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (n : ℂ) ^ (-(y : ℂ) * Complex.I)

private lemma neg_shiftDirichletCoeff_eq_convolution (y : ℝ) :
    (fun n ↦ -shiftDirichletCoeff y n) = (↗Λ : ℕ → ℂ) ⍟ imShiftSeq y := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.convolution_map_zero]
  · simp only [LSeries.convolution_def, shiftDirichletCoeff, ite_eq_right hn, neg_neg]
    symm
    refine (Nat.sum_divisorsAntidiagonal (fun a b ↦ (Λ a : ℂ) * imShiftSeq y b)).trans ?_
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hq_ne : n / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)).ne'
    simp [imShiftSeq, hq_ne]

private lemma term_neg_eq (f : ℕ → ℂ) (s : ℂ) :
    LSeries.term (fun n ↦ -f n) s = fun n ↦ -LSeries.term f s n := by
  ext n; by_cases hn : n = 0 <;> simp [LSeries.term, hn]; ring

private lemma term_imShiftSeq_eq (y : ℝ) (s : ℂ) :
    LSeries.term (imShiftSeq y) s = LSeries.term 1 (s + (y : ℂ) * Complex.I) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_real : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
    simp only [LSeries.term_of_ne_zero hn, imShiftSeq, ite_eq_right hn, Pi.one_apply]
    rw [← Complex.ofReal_natCast, ← Complex.cpow_sub _ _ hn_real,
      show -(y : ℂ) * Complex.I - s = -(s + (y : ℂ) * Complex.I) by ring,
      Complex.cpow_neg, one_div]

private lemma LSeriesSummable_imShiftSeq (y : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (imShiftSeq y) s := by
  rw [LSeriesSummable, term_imShiftSeq_eq]
  exact LSeriesSummable_one_iff.mpr (by simpa using hs)

private lemma LSeries_imShiftSeq_eq (y : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (imShiftSeq y) s = riemannZeta (s + (y : ℂ) * Complex.I) := by
  rw [LSeries, term_imShiftSeq_eq]
  exact LSeries_one_eq_riemannZeta (by simpa using hs)

private lemma LSeriesSummable_neg_shiftDirichletCoeff (y : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ -shiftDirichletCoeff y n) s := by
  rw [neg_shiftDirichletCoeff_eq_convolution]
  exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).convolution
    (LSeriesSummable_imShiftSeq y hs)

/-- Absolute convergence of the Dirichlet series $\sum_{n \ge 1} D_y(n) n^{-s}$ for
$\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_shiftDirichletCoeff (y : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (shiftDirichletCoeff y) s := by
  have h1 : shiftDirichletCoeff y = fun n ↦ -(-shiftDirichletCoeff y n) := by ext n; ring
  rw [h1, LSeriesSummable, term_neg_eq]
  exact (LSeriesSummable_neg_shiftDirichletCoeff y hs).neg

/-- Identity $\sum_{n \ge 1} D_y(n) n^{-s} = \mathscr{D}_y(s)$ on the half-plane
$\mathrm{Re}(s) > 1$. -/
theorem LSeries_shiftDirichletCoeff_eq (y : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (shiftDirichletCoeff y) s = shiftZetaMeromorphic y s := by
  have h1 : shiftDirichletCoeff y = fun n ↦ -(-shiftDirichletCoeff y n) := by ext n; ring
  rw [h1, LSeries, term_neg_eq, tsum_neg, ← LSeries, neg_shiftDirichletCoeff_eq_convolution,
    LSeries_convolution' (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
      (LSeriesSummable_imShiftSeq y hs),
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    LSeries_imShiftSeq_eq y hs, shiftZetaMeromorphic, logDeriv_apply]
  ring

private lemma star_shiftDirichletCoeff_eq (y : ℝ) (n : ℕ) :
    star (shiftDirichletCoeff y n) = shiftDirichletCoeff (-y) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [shiftDirichletCoeff, ite_eq_right hn, star_neg, star_sum, star_mul,
      Complex.star_def, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hq_pos : 0 < n / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)
    have hq_ne : ((n / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hlog : star (Complex.log ((n / d : ℕ) : ℂ)) = Complex.log ((n / d : ℕ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), Complex.star_def,
        Complex.conj_ofReal]
    rw [mul_comm]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
      ← Complex.exp_conj, map_mul, ← Complex.star_def, hlog]
    congr 1; simp [Complex.conj_I]

/-- Conjugate Dirichlet series identity
$\sum_{n \ge 1} \overline{D_y(n)} n^{-s} = (\zeta'/\zeta)(s)\zeta(s - iy)$ for
$\mathrm{Re}(s) > 1$. -/
theorem LSeries_star_shiftDirichletCoeff_eq (y : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ star (shiftDirichletCoeff y n)) s =
      logDeriv riemannZeta s * riemannZeta (s - (y : ℂ) * Complex.I) := by
  have hfun : (fun n ↦ star (shiftDirichletCoeff y n)) = shiftDirichletCoeff (-y) :=
    funext (star_shiftDirichletCoeff_eq y)
  rw [hfun, LSeries_shiftDirichletCoeff_eq (-y) hs, shiftZetaMeromorphic]
  push_cast; ring_nf

/-! ### Elementary analytic helper bounds -/

/-- Elementary bound $\exp(1/4) \le 4/3$. -/
lemma exp_quarter_le : Real.exp (1 / 4) ≤ 4 / 3 := by
  have h1 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
  linarith

/-- Lower bound $\log x > 2$ for every real $x \ge 10$. -/
lemma two_lt_log_of_ten_le {x : ℝ} (hx : 10 ≤ x) : 2 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have hexp2 : Real.exp 2 ≤ (4 / 3 : ℝ) ^ 8 := by
    rw [show (2 : ℝ) = (8 : ℕ) * (1 / 4 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_quarter_le 8
  linarith [show ((4 / 3 : ℝ) ^ 8) < 10 by norm_num]

private lemma harmonic_Icc_bound (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ ≤
          Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) :=
        Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
      have h2 : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Harmonic bound $\sum_{n \in s} 1 / f(n) \le 1 + \log N$ for any injection $f : s \to [1, N]$. -/
lemma sum_recip_sub_le {s : Finset ℕ} {f : ℕ → ℕ} {N : ℕ} (hN : 1 ≤ N)
    (hf_inj : Set.InjOn f s) (hf_mem : ∀ n ∈ s, f n ∈ Finset.Icc 1 N) :
    ∑ n ∈ s, (1 / (f n : ℝ)) ≤ 1 + Real.log N :=
  le_trans
    (Finset.sum_le_sum_of_injOn f hf_inj (Finset.image_subset_iff.mpr hf_mem)
      (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity))
    (harmonic_Icc_bound N hN)

private lemma dyadic_block_sum_le {eps : ℝ} (heps : 0 < eps) {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), Real.log n / (n : ℝ) ^ (1 + eps) ≤
      (2 * Real.log 2) * ((k : ℝ) * ((2 : ℝ) ^ (-eps)) ^ k) := by
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hblock_le : ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
      Real.log n / (n : ℝ) ^ (1 + eps) ≤
        (2 * Real.log 2) * ((k : ℝ) * ((2 : ℝ) ^ (-eps)) ^ k) / (2 ^ k : ℕ) := by
    intro n hn; rw [Finset.mem_Ico] at hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.two_pow_pos k) hn.1)
    have hlog : Real.log n ≤ 2 * (k : ℝ) * Real.log 2 := by
      calc
        Real.log n ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
          Real.log_le_log hn_pos (Nat.cast_le.mpr hn.2.le)
        _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ 2 * (k : ℝ) * Real.log 2 := by
          have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          push_cast; nlinarith
    have hpow : ((2 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ eps ≤ (n : ℝ) ^ (1 + eps) := by
      have hrpow := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hn.1 : ((2 : ℝ) ^ k) ≤ (n : ℝ)) (by linarith : (0 : ℝ) ≤ 1 + eps)
      rw [Real.rpow_add (by positivity), Real.rpow_one] at hrpow
      exact hrpow
    calc
      Real.log n / (n : ℝ) ^ (1 + eps)
        ≤ (2 * (k : ℝ) * Real.log 2) / (((2 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ eps) :=
          div_le_div₀ (by positivity) hlog (by positivity) hpow
      _ = (2 * Real.log 2) * ((k : ℝ) * ((2 : ℝ) ^ (-eps)) ^ k) / (2 ^ k : ℕ) := by
          have h1 : ((2 : ℝ) ^ k) ^ eps = (2 : ℝ) ^ ((k : ℝ) * eps) := by
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity)]
          have h2 : ((2 : ℝ) ^ (-eps)) ^ k = ((2 : ℝ) ^ ((k : ℝ) * eps))⁻¹ := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-eps)) k, ← Real.rpow_mul (by positivity),
              mul_comm (-eps), mul_neg, Real.rpow_neg (by positivity)]
          rw [h1, h2, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
  calc
    ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), Real.log n / (n : ℝ) ^ (1 + eps)
      ≤ ∑ _n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
          (2 * Real.log 2) * ((k : ℝ) * ((2 : ℝ) ^ (-eps)) ^ k) / (2 ^ k : ℕ) :=
        Finset.sum_le_sum hblock_le
    _ = (2 * Real.log 2) * ((k : ℝ) * ((2 : ℝ) ^ (-eps)) ^ k) := by
        rw [Finset.sum_const, Nat.card_Ico,
          show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega, nsmul_eq_mul,
          mul_div_cancel₀ _ h2k_pos.ne']

/-- Summability and upper bound $\sum_{n \ge 1} (\log n) / n^{1 + \varepsilon} \le
8 / (\varepsilon^2 \log 2)$ for $0 < \varepsilon \le 1$. -/
lemma log_div_rpow_summable_and_bound {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    Summable (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ (1 + eps)) ∧
      ∑' n : ℕ, Real.log n / (n : ℝ) ^ (1 + eps) ≤ 8 / (Real.log 2 * eps ^ 2) := by
  let a : ℕ → ℝ := fun n ↦ Real.log n / (n : ℝ) ^ (1 + eps)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦
    div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  let r : ℝ := (2 : ℝ) ^ (-eps)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hr_lt_one : r < 1 := by
    have hr_eq : r = Real.exp (-eps * Real.log 2) := by
      dsimp [r]; rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
    rw [hr_eq, Real.exp_lt_one_iff]
    nlinarith
  have h1_sub_r : (eps * Real.log 2) / 2 ≤ 1 - r := by
    have hr_eq : r = (Real.exp (eps * Real.log 2))⁻¹ := by
      dsimp [r]; rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]; ring_nf
    rw [hr_eq]
    have hpos1 : 0 < 1 + eps * Real.log 2 := by positivity
    have hinv : (Real.exp (eps * Real.log 2))⁻¹ ≤ (1 + eps * Real.log 2)⁻¹ :=
      inv_anti₀ hpos1 (by linarith [Real.add_one_le_exp (eps * Real.log 2)])
    have hprod0 : 0 ≤ eps * Real.log 2 := by positivity
    have hprod1 : eps * Real.log 2 ≤ 1 := by nlinarith
    have hfrac : (eps * Real.log 2) / 2 ≤ 1 - (1 + eps * Real.log 2)⁻¹ := by
      rw [le_sub_comm, inv_le_iff_one_le_mul₀' hpos1]
      nlinarith
    linarith
  have hgeom_bound : (2 * Real.log 2) * (r / (1 - r) ^ 2) ≤ 8 / (Real.log 2 * eps ^ 2) := by
    have hsq : ((eps * Real.log 2) / 2) ^ 2 ≤ (1 - r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1_sub_r 2
    calc
      (2 * Real.log 2) * (r / (1 - r) ^ 2)
        ≤ (2 * Real.log 2) * (1 / ((eps * Real.log 2) / 2) ^ 2) := by gcongr
      _ = 8 / (Real.log 2 * eps ^ 2) := by field_simp; ring
  have hpart : ∀ K : ℕ, ∑ n ∈ Finset.Ico 2 (2 ^ (K + 1)), a n =
      ∑ k ∈ Finset.Ico 1 (K + 1), ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), a n := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have h1 : 2 ≤ 2 ^ (K + 1) := le_self_pow₀ (by norm_num) (by omega)
      have h2 : 2 ^ (K + 1) ≤ 2 ^ (K + 1 + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega : K + 1 ≤ K + 1 + 1)
      rw [← Finset.sum_Ico_consecutive a h1 h2, ih,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ K + 1)]
  have hdyadic : ∀ K : ℕ,
      ∑ n ∈ Finset.range (2 ^ (K + 1)), a n ≤
        (2 * Real.log 2) * ∑ k ∈ Finset.range (K + 1), (k : ℝ) * r ^ k := by
    intro K
    have h2le : 2 ≤ 2 ^ (K + 1) := le_self_pow₀ (by norm_num) (by omega)
    rw [← Finset.sum_range_add_sum_Ico a h2le, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [a, Nat.cast_zero, Real.log_zero, zero_div, Nat.cast_one, Real.log_one, zero_add]
    rw [hpart K]
    calc
      ∑ k ∈ Finset.Ico 1 (K + 1), ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), a n
        ≤ ∑ k ∈ Finset.Ico 1 (K + 1), (2 * Real.log 2) * ((k : ℝ) * r ^ k) :=
          Finset.sum_le_sum fun k hk ↦ dyadic_block_sum_le heps0 (Finset.mem_Ico.mp hk).1
      _ ≤ ∑ k ∈ Finset.range (K + 1), (2 * Real.log 2) * ((k : ℝ) * r ^ k) := by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ K + 1)]; simp
      _ = (2 * Real.log 2) * ∑ k ∈ Finset.range (K + 1), (k : ℝ) * r ^ k := by
          rw [← Finset.mul_sum]
  have hrange : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n ≤ 8 / (Real.log 2 * eps ^ 2) := by
    intro N
    have hN_le : N ≤ 2 ^ (N + 1) := le_trans (Nat.le_succ N) (Nat.le_of_lt Nat.lt_two_pow_self)
    have hgeom_sum : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr_pos.le])).summable
    calc
      ∑ n ∈ Finset.range N, a n ≤ ∑ n ∈ Finset.range (2 ^ (N + 1)), a n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) (fun _ _ _ ↦ ha_nonneg _)
      _ ≤ (2 * Real.log 2) * ∑ k ∈ Finset.range (N + 1), (k : ℝ) * r ^ k := hdyadic N
      _ ≤ (2 * Real.log 2) * ∑' k : ℕ, (k : ℝ) * r ^ k := by
          gcongr; exact hgeom_sum.sum_le_tsum (Finset.range (N + 1)) (fun _ _ ↦ by positivity)
      _ = (2 * Real.log 2) * (r / (1 - r) ^ 2) := by
          rw [tsum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr_pos.le])]
      _ ≤ 8 / (Real.log 2 * eps ^ 2) := hgeom_bound
  have hsum : Summable a := summable_of_sum_range_le ha_nonneg hrange
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hrange⟩

/-! ### Lemma 2.2: Near-diagonal series bound -/

private lemma near_diag_left_sum_le {m : ℕ} (hm : 10 ≤ m) :
    ∑ n ∈ Finset.range (2 * m),
      (if (2 / 3 : ℝ) * m < (n : ℝ) ∧ n < m then
        (3 / 2 : ℝ) * Real.log m / ((m - n : ℕ) : ℝ) else 0) ≤
        3 * (Real.log m) ^ 2 := by
  classical
  have hlogm : 2 < Real.log m := two_lt_log_of_ten_le (Nat.cast_le.mpr hm)
  rw [← Finset.sum_filter]
  have hrec := sum_recip_sub_le
    (s := (Finset.range (2 * m)).filter (fun n : ℕ ↦ (2 / 3 : ℝ) * m < (n : ℝ) ∧ n < m))
    (f := fun n ↦ m - n) (by omega : 1 ≤ m)
    (fun n₁ hn₁ n₂ hn₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hn₁).2.2
      have h2 := (Finset.mem_filter.mp hn₂).2.2
      dsimp only at heq; omega)
    (fun n hn ↦ by
      have h1 := (Finset.mem_filter.mp hn).2.2
      rw [Finset.mem_Icc]; omega)
  calc
    ∑ n ∈ (Finset.range (2 * m)).filter (fun n : ℕ ↦ (2 / 3 : ℝ) * m < (n : ℝ) ∧ n < m),
        (3 / 2 : ℝ) * Real.log m / ((m - n : ℕ) : ℝ)
      = ((3 / 2 : ℝ) * Real.log m) *
          ∑ n ∈ (Finset.range (2 * m)).filter (fun n : ℕ ↦ (2 / 3 : ℝ) * m < (n : ℝ) ∧ n < m),
            (1 / ((m - n : ℕ) : ℝ)) := by
          simp_rw [div_eq_mul_inv, one_mul]; rw [← Finset.mul_sum]
    _ ≤ ((3 / 2 : ℝ) * Real.log m) * (1 + Real.log m) := by gcongr
    _ ≤ 3 * (Real.log m) ^ 2 := by nlinarith

private lemma near_diag_right_sum_le {m : ℕ} (hm : 10 ≤ m) :
    ∑ n ∈ Finset.range (2 * m),
      (if m < n ∧ (n : ℝ) < (4 / 3 : ℝ) * m then
        2 * Real.log m / ((n - m : ℕ) : ℝ) else 0) ≤
        4 * (Real.log m) ^ 2 := by
  classical
  have hlogm : 2 < Real.log m := two_lt_log_of_ten_le (Nat.cast_le.mpr hm)
  rw [← Finset.sum_filter]
  have hrec := sum_recip_sub_le
    (s := (Finset.range (2 * m)).filter (fun n : ℕ ↦ m < n ∧ (n : ℝ) < (4 / 3 : ℝ) * m))
    (f := fun n ↦ n - m) (by omega : 1 ≤ m)
    (fun n₁ hn₁ n₂ hn₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hn₁).2.1
      have h2 := (Finset.mem_filter.mp hn₂).2.1
      dsimp only at heq; omega)
    (fun n hn ↦ by
      have hr := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      have h1 := (Finset.mem_filter.mp hn).2.1
      rw [Finset.mem_Icc]; omega)
  calc
    ∑ n ∈ (Finset.range (2 * m)).filter (fun n : ℕ ↦ m < n ∧ (n : ℝ) < (4 / 3 : ℝ) * m),
        2 * Real.log m / ((n - m : ℕ) : ℝ)
      = (2 * Real.log m) *
          ∑ n ∈ (Finset.range (2 * m)).filter (fun n : ℕ ↦ m < n ∧ (n : ℝ) < (4 / 3 : ℝ) * m),
            (1 / ((n - m : ℕ) : ℝ)) := by
          simp_rw [div_eq_mul_inv, one_mul]; rw [← Finset.mul_sum]
    _ ≤ (2 * Real.log m) * (1 + Real.log m) := by gcongr
    _ ≤ 4 * (Real.log m) ^ 2 := by nlinarith

/-- Near-diagonal series bound for integer $m \ge 10$:
$\sum_{n \ne m} \|D_y(n)\| / (n^c |\log(m/n)|) \ll \log^2 m$ where $c = 1 + 1/\log m$. -/
theorem series_bound_near_diagonal :
    ∃ C > 0, ∀ (y : ℝ) (m : ℕ), 10 ≤ m →
      let x : ℝ := m
      let c := 1 + 1 / Real.log x
      Summable (fun n : ℕ ↦
        if n = 0 ∨ n = m then 0
        else ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log (x / n)|)) ∧
      ∑' n : ℕ,
        (if n = 0 ∨ n = m then 0
        else ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log (x / n)|)) ≤
          C * (Real.log x) ^ 2 := by
  let κ : ℝ := Real.log (4 / 3)
  have hκ_pos : 0 < κ := Real.log_pos (by norm_num)
  refine ⟨7 + 8 / (κ * Real.log 2), by positivity, fun y m hm ↦ ?_⟩
  dsimp only
  have hm_real : (10 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hlogm : 2 < Real.log m := two_lt_log_of_ten_le hm_real
  let eps : ℝ := 1 / Real.log m
  have heps0 : 0 < eps := by positivity
  have heps1 : eps ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  let c : ℝ := 1 + eps
  let f : ℕ → ℝ := fun n ↦
    if n = 0 ∨ n = m then 0
    else ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log ((m : ℝ) / n)|)
  let gL : ℕ → ℝ := fun n ↦
    if (2 / 3 : ℝ) * m < (n : ℝ) ∧ n < m then
      (3 / 2 : ℝ) * Real.log m / ((m - n : ℕ) : ℝ) else 0
  let gR : ℕ → ℝ := fun n ↦
    if m < n ∧ (n : ℝ) < (4 / 3 : ℝ) * m then 2 * Real.log m / ((n - m : ℕ) : ℝ) else 0
  let gF : ℕ → ℝ := fun n ↦ (1 / κ) * (Real.log n / (n : ℝ) ^ c)
  change Summable f ∧ ∑' n, f n ≤ (7 + 8 / (κ * Real.log 2)) * (Real.log m) ^ 2
  have hpt : ∀ n, f n ≤ gL n + gR n + gF n := by
    intro n
    have hgL0 : 0 ≤ gL n := by dsimp [gL]; split_ifs <;> positivity
    have hgR0 : 0 ≤ gR n := by dsimp [gR]; split_ifs <;> positivity
    have hgF0 : 0 ≤ gF n := by
      dsimp [gF]; exact mul_nonneg (by positivity)
        (div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n <;> simp [f, hgL0, hgR0, hgF0, add_nonneg]
    by_cases hnm : n = m
    · dsimp [f]; rw [ite_eq_left (Or.inr hnm)]; linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hD_le : ‖shiftDirichletCoeff y n‖ ≤ Real.log n := norm_shiftDirichletCoeff_le y (by omega)
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
    have hc1 : (1 : ℝ) ≤ c := by dsimp [c]; linarith
    have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ c := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hc1
    rw [show f n = ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log ((m : ℝ) / n)|) from
      ite_eq_right (by omega)]
    by_cases hleft : (2 / 3 : ℝ) * m < (n : ℝ) ∧ n < m
    · have hdiff_pos : (0 : ℝ) < (m - n : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlog_ge : ((m - n : ℕ) : ℝ) / m ≤ |Real.log ((m : ℝ) / n)| := by
        have h1 : 1 - ((m : ℝ) / n)⁻¹ ≤ Real.log ((m : ℝ) / n) :=
          Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) hn_pos)
        have h2 : 1 - ((m : ℝ) / n)⁻¹ = ((m - n : ℕ) : ℝ) / m := by
          rw [Nat.cast_sub hleft.2.le]; field_simp
        rw [abs_of_nonneg (by linarith [div_nonneg hdiff_pos.le (by linarith : (0 : ℝ) ≤ m)])]
        linarith
      have hlogn_le : Real.log n ≤ Real.log m :=
        Real.log_le_log hn_pos (Nat.cast_le.mpr hleft.2.le)
      have hbound : ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log ((m : ℝ) / n)|) ≤
          (3 / 2 : ℝ) * Real.log m / ((m - n : ℕ) : ℝ) := by
        calc
          ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log ((m : ℝ) / n)|)
            ≤ Real.log m / (((2 / 3 : ℝ) * m) * (((m - n : ℕ) : ℝ) / m)) :=
              div_le_div₀ (by linarith) (le_trans hD_le hlogn_le) (by positivity)
                (mul_le_mul (by linarith) hlog_ge (by positivity) (by positivity))
          _ = (3 / 2 : ℝ) * Real.log m / ((m - n : ℕ) : ℝ) := by field_simp
      rw [show gL n = _ from ite_eq_left hleft]; linarith
    by_cases hright : m < n ∧ (n : ℝ) < (4 / 3 : ℝ) * m
    · have hdiff_pos : (0 : ℝ) < (n - m : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlog_ge : ((n - m : ℕ) : ℝ) / n ≤ |Real.log ((m : ℝ) / n)| := by
        have h1 : 1 - ((n : ℝ) / m)⁻¹ ≤ Real.log ((n : ℝ) / m) :=
          Real.one_sub_inv_le_log_of_pos (div_pos hn_pos (by linarith))
        have h2 : 1 - ((n : ℝ) / m)⁻¹ = ((n - m : ℕ) : ℝ) / n := by
          rw [Nat.cast_sub hright.1.le]; field_simp
        rw [show Real.log ((m : ℝ) / n) = -Real.log ((n : ℝ) / m) by rw [← Real.log_inv, inv_div],
          abs_neg, abs_of_nonneg (by linarith [div_nonneg hdiff_pos.le hn_pos.le])]
        linarith
      have hlogn_le : Real.log n ≤ 2 * Real.log m := by
        calc
          Real.log n ≤ Real.log (2 * m) := Real.log_le_log hn_pos (by linarith)
          _ = Real.log 2 + Real.log m := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 2 * Real.log m := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hbound : ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log ((m : ℝ) / n)|) ≤
          2 * Real.log m / ((n - m : ℕ) : ℝ) := by
        calc
          ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log ((m : ℝ) / n)|)
            ≤ (2 * Real.log m) / ((n : ℝ) * (((n - m : ℕ) : ℝ) / n)) :=
              div_le_div₀ (by linarith) (le_trans hD_le hlogn_le) (by positivity)
                (mul_le_mul hpow_ge hlog_ge (by positivity) (Real.rpow_nonneg hn_pos.le _))
          _ = 2 * Real.log m / ((n - m : ℕ) : ℝ) := by field_simp
      rw [show gR n = _ from ite_eq_left hright]; linarith
    have hfar : (n : ℝ) ≤ (2 / 3 : ℝ) * m ∨ (4 / 3 : ℝ) * m ≤ (n : ℝ) := by
      rcases lt_or_gt_of_ne hnm with hlt | hgt
      · left; by_contra! h; exact hleft ⟨h, hlt⟩
      · right; by_contra! h; exact hright ⟨hgt, h⟩
    have habs_ge : κ ≤ |Real.log ((m : ℝ) / n)| := by
      rcases hfar with hle | hge
      · have hratio : (3 / 2 : ℝ) ≤ (m : ℝ) / n := by rw [le_div_iff₀ hn_pos]; linarith
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact le_trans (Real.log_le_log (by norm_num) (by norm_num : (4 / 3 : ℝ) ≤ 3 / 2))
          (Real.log_le_log (by norm_num) hratio)
      · have hratio : (4 / 3 : ℝ) ≤ (n : ℝ) / m := by rw [le_div_iff₀ (by linarith)]; linarith
        rw [show Real.log ((m : ℝ) / n) = -Real.log ((n : ℝ) / m) by rw [← Real.log_inv, inv_div],
          abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) hratio
    have hbound : ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log ((m : ℝ) / n)|) ≤ gF n := by
      calc
        ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log ((m : ℝ) / n)|)
          ≤ Real.log n / ((n : ℝ) ^ c * κ) :=
            div_le_div₀ (Real.log_natCast_nonneg n) hD_le (by positivity)
              (mul_le_mul_of_nonneg_left habs_ge (Real.rpow_nonneg hn_pos.le _))
        _ = gF n := by dsimp [gF]; ring
    linarith
  have hgL_supp : ∀ n ∉ Finset.range (2 * m), gL n = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; dsimp [gL]; exact ite_eq_right fun h ↦ by omega
  have hgR_supp : ∀ n ∉ Finset.range (2 * m), gR n = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; dsimp [gR]; refine ite_eq_right fun h ↦ ?_
    have : n < 2 * m := by exact_mod_cast (by linarith [h.2] : (n : ℝ) < 2 * (m : ℝ))
    omega
  have hgL_sum : Summable gL := summable_of_ne_finset_zero hgL_supp
  have hgR_sum : Summable gR := summable_of_ne_finset_zero hgR_supp
  obtain ⟨hbase_sum, hbase_le⟩ := log_div_rpow_summable_and_bound heps0 heps1
  have hgF_sum : Summable gF := hbase_sum.mul_left (1 / κ)
  have hf_sum : Summable f :=
    ((hgL_sum.add hgR_sum).add hgF_sum).of_nonneg_of_le
      (fun n ↦ by dsimp [f]; split_ifs <;> positivity) hpt
  refine ⟨hf_sum, ?_⟩
  have htsum_F : ∑' n, gF n ≤ (8 / (κ * Real.log 2)) * (Real.log m) ^ 2 := by
    dsimp [gF]; rw [tsum_mul_left]
    calc
      (1 / κ) * ∑' (n : ℕ), Real.log n / (n : ℝ) ^ c
        ≤ (1 / κ) * (8 / (Real.log 2 * eps ^ 2)) :=
          mul_le_mul_of_nonneg_left hbase_le (by positivity)
      _ = (8 / (κ * Real.log 2)) * (Real.log m) ^ 2 := by dsimp [eps]; field_simp
  have htsum_L : ∑' n, gL n ≤ 3 * (Real.log m) ^ 2 := by
    rw [tsum_eq_sum hgL_supp]; exact near_diag_left_sum_le hm
  have htsum_R : ∑' n, gR n ≤ 4 * (Real.log m) ^ 2 := by
    rw [tsum_eq_sum hgR_supp]; exact near_diag_right_sum_le hm
  calc
    ∑' n, f n ≤ ∑' n, (gL n + gR n + gF n) :=
      hf_sum.tsum_le_tsum hpt ((hgL_sum.add hgR_sum).add hgF_sum)
    _ = (∑' n, gL n + ∑' n, gR n) + ∑' n, gF n := by
        rw [(hgL_sum.add hgR_sum).tsum_add hgF_sum, hgL_sum.tsum_add hgR_sum]
    _ ≤ (3 * (Real.log m) ^ 2 + 4 * (Real.log m) ^ 2) +
          (8 / (κ * Real.log 2)) * (Real.log m) ^ 2 := by linarith
    _ = (7 + 8 / (κ * Real.log 2)) * (Real.log m) ^ 2 := by ring

/-- Counterexample showing that the literal real-$x$ inequality fails as $x \to 10^+$ when
$y = 0$. -/
theorem series_bound_near_diagonal_counterexample :
    ¬ ∃ C > 0, ∀ (y x : ℝ), 10 ≤ x →
      let c := 1 + 1 / Real.log x
      Summable (fun n : ℕ ↦
        if n = 0 ∨ (n : ℝ) = x then 0
        else ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log (x / n)|)) ∧
      ∑' n : ℕ,
        (if n = 0 ∨ (n : ℝ) = x then 0
        else ‖shiftDirichletCoeff y n‖ / ((n : ℝ) ^ c * |Real.log (x / n)|)) ≤
          C * (Real.log x) ^ 2 := by
  rintro ⟨C, hC, h⟩
  have hlog10 : 2 < Real.log 10 := two_lt_log_of_ten_le le_rfl
  have hlog11 : 0 < Real.log 11 := Real.log_pos (by norm_num)
  let eps : ℝ := min (1 / 2) (Real.log 10 / (20 * C * (Real.log 11) ^ 2))
  have heps_pos : 0 < eps := lt_min (by norm_num) (by positivity)
  let x : ℝ := 10 + eps
  have hx10 : 10 ≤ x := by dsimp [x]; linarith
  have hx11 : x ≤ 11 := by
    dsimp [x]; linarith [min_le_left (1 / 2) (Real.log 10 / (20 * C * (Real.log 11) ^ 2))]
  obtain ⟨hsum, hle⟩ := h 0 x hx10
  have hD10 : ‖shiftDirichletCoeff 0 10‖ = Real.log 10 := by
    have heq : shiftDirichletCoeff 0 10 = -(Real.log 10 : ℂ) := by
      rw [shiftDirichletCoeff, ite_eq_right (by norm_num)]
      simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one]
      congr 1
      exact_mod_cast (ArithmeticFunction.vonMangoldt_sum (n := 10))
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hterm10 : Real.log 10 / ((10 : ℝ) ^ (1 + 1 / Real.log x) * |Real.log (x / 10)|) ≤
      ∑' n : ℕ, (if n = 0 ∨ (n : ℝ) = x then 0
        else ‖shiftDirichletCoeff 0 n‖ /
          ((n : ℝ) ^ (1 + 1 / Real.log x) * |Real.log (x / n)|)) := by
    have h10 := hsum.le_tsum 10 (fun n _ ↦ by split_ifs <;> positivity)
    have hne : ¬((10 : ℕ) = 0 ∨ ((10 : ℕ) : ℝ) = x) := by
      push Not; exact ⟨by norm_num, by dsimp [x]; norm_num; linarith⟩
    rw [ite_eq_right hne] at h10
    simpa [hD10] using h10
  have hpow10 : (10 : ℝ) ^ (1 + 1 / Real.log x) ≤ 100 := by
    have hlogx : 2 < Real.log x := two_lt_log_of_ten_le hx10
    have hc_le : 1 + 1 / Real.log x ≤ 2 := by
      have : 1 / Real.log x ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    calc
      (10 : ℝ) ^ (1 + 1 / Real.log x) ≤ (10 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_le
      _ = 100 := by norm_num
  have hlog_ratio : |Real.log (x / 10)| ≤ eps / 10 := by
    rw [abs_of_nonneg (Real.log_nonneg (by dsimp [x]; linarith))]
    have h1 := Real.log_le_sub_one_of_pos (by dsimp [x]; linarith : (0 : ℝ) < x / 10)
    have h2 : x / 10 - 1 = eps / 10 := by dsimp [x]; ring
    linarith
  have hlogx_le : C * (Real.log x) ^ 2 ≤ C * (Real.log 11) ^ 2 := by
    have h1 : Real.log x ≤ Real.log 11 := Real.log_le_log (by linarith) hx11
    have h2 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) h1) hC.le
  have hcontra : Real.log 10 / (100 * (eps / 10)) ≤ C * (Real.log 11) ^ 2 := by
    have h1 : Real.log 10 / (100 * (eps / 10)) ≤
        Real.log 10 / ((10 : ℝ) ^ (1 + 1 / Real.log x) * |Real.log (x / 10)|) :=
      div_le_div_of_nonneg_left (by linarith)
        (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (abs_pos.mpr (ne_of_gt (Real.log_pos (by dsimp [x]; linarith)))))
        (mul_le_mul hpow10 hlog_ratio (abs_nonneg _) (by positivity))
    linarith
  rw [div_le_iff₀ (mul_pos (by norm_num) (div_pos heps_pos (by norm_num)))] at hcontra
  have h1 := mul_le_mul_of_nonneg_left
    (min_le_right (1 / 2) (Real.log 10 / (20 * C * (Real.log 11) ^ 2)))
    (by positivity : 0 ≤ 10 * C * (Real.log 11) ^ 2)
  have h2 : 10 * C * (Real.log 11) ^ 2 * (Real.log 10 / (20 * C * (Real.log 11) ^ 2)) =
      Real.log 10 / 2 := by field_simp; ring
  linarith

end Papers.arxiv_2405_11084
