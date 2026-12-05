module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_01877.GenAcsRecurrence
public import Papers.arxiv_2405_01877.PolynomialLimits

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Periodic Limit Theorems and Ceiling-Sum Evaluations for Generalized ACS Recurrences

This module formalizes the discrete Fourier expansion and periodic limit theorem for the
generalized Andrews--Crippa--Simon recurrence $t_\ell(a, q)$ from Section 3.2 of `arXiv:2405.01877`,
its $a = 0$ specialization recovering the periodic limit theorem of Bringmann and Jennings-Shaffer,
and the ceiling-sum corollary in removable-singularity, quotient, and $a = 0$ forms.

## Main declarations

- `periodicFourierCoeff`, `periodicFourierCoeff_def`, `periodic_eq_sum_fourier`: discrete Fourier
  coefficients and finite Fourier expansion of an $N$-periodic sequence.
- `tendsto_genAcsSeq_periodic`, `tendsto_acsSeq_periodic`: generalized periodic limit theorem and
  its $a = 0$ Bringmann--Jennings-Shaffer specialization.
- `sum_periodic_mul_ceil_eq`, `tendsto_genAcsSeq_periodic_ceil_prod`,
  `tendsto_genAcsSeq_periodic_ceil`, `tendsto_acsSeq_periodic_ceil`: ceiling-sum evaluation for
  periodic sequences in removable-singularity, quotient, and $a = 0$ forms.

## Source correspondence

Source paper: Agarwal--Bhoria--Eyyunni--Maji, `arXiv:2405.01877` (`main.tex`):
- Theorem `\label{limit formula for periodic sequence}` (`main.tex:691-706`, proof `1268-1305`) and
  `\label{Bringmann and Jennings-Shaffer's result with limit}` (`main.tex:663`):
  `periodicFourierCoeff`, `periodicFourierCoeff_def`, `periodic_eq_sum_fourier`,
  `tendsto_genAcsSeq_periodic`, `tendsto_acsSeq_periodic`.
- Corollary `\label{simpler version of limit value}` (`main.tex:709-715`, proof `1307-1315`):
  `sum_periodic_mul_ceil_eq`, `tendsto_genAcsSeq_periodic_ceil_prod`,
  `tendsto_genAcsSeq_periodic_ceil`, `tendsto_acsSeq_periodic_ceil`.

## Formalization notes

The periodic limit theorems hold without the auxiliary side condition $a f(1) = 0$ assumed
in `main.tex:696`, as the $a f(1) / (1 - a)$ shifts from telescoping and the generating function
cancel identically.
-/

public section

namespace Papers.arxiv_2405_01877

open Finset Filter Topology

/-! ### Private analytic helpers -/

section Helpers

private lemma norm_mul_pow_le {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) : ‖a * q ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma norm_qPochhammerInf_pow_succ_le {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (q ^ (n + 1)) q‖ ≤
      (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) := by
  have h1 : ‖1 - q ^ (n + 1)‖ ≤ 1 + ‖q‖ := by
    have hpow : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero n)
    exact (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖q ^ (n + 1)‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg q)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le)) (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (q ^ (n + 1))).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma norm_inv_qPochhammer_self_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤
      2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hqinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
  have hinv : (TauCeti.qPochhammer q q k)⁻¹ =
      TauCeti.qPochhammerInf (q ^ (k + 1)) q / TauCeti.qPochhammerInf q q := by
    rw [← pow_succ' q k] at hfac
    have h1 : TauCeti.qPochhammer q q k ≠ 0 := left_ne_zero_of_mul (hfac ▸ hqinf)
    have h2 : TauCeti.qPochhammerInf (q ^ (k + 1)) q ≠ 0 := right_ne_zero_of_mul (hfac ▸ hqinf)
    rw [hfac]; field_simp [h1, h2]
  rw [hinv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  exact (norm_qPochhammerInf_pow_succ_le hq k).trans (by gcongr; linarith)

private lemma summable_succ_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ k) * r ^ n := by
  rcases eq_or_ne r 0 with rfl | hr_ne
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn; simp [zero_pow hn]
  · have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    have h := (summable_pow_mul_geometric_of_norm_lt_one k hrn).comp_injective Nat.succ_injective
    have h1 : Summable fun n : ℕ ↦ r * (((n + 1 : ℝ) ^ k) * r ^ n) :=
      h.congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_succ, pow_succ']; ring
    exact (h1.mul_left r⁻¹).congr fun n ↦ by rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]

private lemma norm_one_sub_ge {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) : 1 - r ≤ ‖1 - w‖ := by
  have h := norm_sub_norm_le (1 : ℂ) w
  rw [norm_one] at h; linarith

private lemma divisorFrakS_zero_param (m : ℕ) (c q : ℂ) :
    divisorFrakS m 0 c q = divisorS m c q := by
  have h0 : divisorS m 0 q = 0 := by rw [divisorS_def]; simp [pow_succ]
  rw [divisorFrakS_def, zero_mul, divisorR_def, Complex.polylog_zero, h0, add_zero, sub_zero]

end Helpers

/-! ### Periodic sequence limit theorems -/

section PeriodicLimit

/-- Discrete Fourier coefficients $c_k = \frac{1}{N} \sum_{j = 1}^N f(j) \zeta_N^{(1 - j) k}$
for a sequence $f : \mathbb{N} \to \mathbb{C}$ of period $N$, where $\zeta_N = e^{2 \pi i / N}$. -/
noncomputable def periodicFourierCoeff (f : ℕ → ℂ) (N k : ℕ) : ℂ :=
  (1 / (N : ℂ)) * ∑ j ∈ Finset.Icc 1 N,
    f j * (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^ (((1 : ℤ) - (j : ℤ)) * (k : ℤ))

/-- Definitional expansion of `periodicFourierCoeff`. -/
theorem periodicFourierCoeff_def (f : ℕ → ℂ) (N k : ℕ) :
    periodicFourierCoeff f N k = (1 / (N : ℂ)) * ∑ j ∈ Finset.Icc 1 N,
      f j * (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^
        (((1 : ℤ) - (j : ℤ)) * (k : ℤ)) := by
  rw [periodicFourierCoeff]

private lemma zeta_pow_eq_one_iff {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^ m = 1 ↔ (N : ℤ) ∣ m := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (m : ℂ) / (N : ℂ) = (r : ℂ) := by
      apply mul_right_cancel₀ hpi
      calc (m : ℂ) / (N : ℂ) * (2 * Real.pi * Complex.I)
          = (m : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) := by ring
        _ = (r : ℂ) * (2 * Real.pi * Complex.I) := hr
    have heq : (m : ℂ) = (N : ℂ) * (r : ℂ) := by
      rw [div_eq_iff hN0] at hmul; rw [hmul, mul_comm]
    exact_mod_cast heq
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    push_cast; field_simp [hN0]

private lemma zeta_pow_nat_ne_one {N k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hk2 : k ≤ N - 1) :
    (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^ k ≠ 1 := by
  rw [← zpow_natCast, ne_eq, zeta_pow_eq_one_iff hN]
  intro hdvd
  have hle : (N : ℤ) ≤ (k : ℤ) := Int.le_of_dvd (by omega) hdvd
  omega

private lemma norm_zeta_pow (N k : ℕ) :
    ‖(Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^ k‖ = 1 := by
  rw [norm_pow, show 2 * (Real.pi : ℂ) * Complex.I / (N : ℂ) =
      (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma periodic_add_mul {f : ℕ → ℂ} {N : ℕ}
    (hper : ∀ n : ℕ, 1 ≤ n → f (n + N) = f n) (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    f (n + N * r) = f n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, ← add_assoc, hper (n + N * r) (by omega), ih]

/-- Finite discrete Fourier expansion of an $N$-periodic sequence: for $N \ge 1$ and
$f(n + N) = f(n)$ for all $n \ge 1$, every $n \ge 1$ satisfies
$$f(n) = \sum_{k = 0}^{N - 1} c_k \zeta_N^{(n - 1) k}.$$ -/
theorem periodic_eq_sum_fourier {f : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hper : ∀ n : ℕ, 1 ≤ n → f (n + N) = f n) {n : ℕ} (hn : 1 ≤ n) :
    f n = ∑ k ∈ Finset.range N,
      periodicFourierCoeff f N k *
        (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))) ^ ((n - 1) * k) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmod : ∃ r : ℕ, ∃ j₀ ∈ Finset.Icc 1 N, n = j₀ + N * r := by
    refine ⟨(n - 1) / N, (n - 1) % N + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have := Nat.mod_lt (n - 1) (by omega : 0 < N); omega
    · have hdm := Nat.div_add_mod (n - 1) N; omega
  obtain ⟨r, j₀, hj₀, hnr⟩ := hmod
  have hfn : f n = f j₀ := by rw [hnr]; exact periodic_add_mul hper j₀ (Finset.mem_Icc.mp hj₀).1 r
  have hgeom : ∀ j ∈ Finset.Icc 1 N,
      (∑ k ∈ Finset.range N, ζ ^ (((n : ℤ) - (j : ℤ)) * (k : ℤ))) =
        if j = j₀ then (N : ℂ) else 0 := by
    intro j hj
    have hdvd_iff : (N : ℤ) ∣ ((n : ℤ) - (j : ℤ)) ↔ j = j₀ := by
      have hj1 := Finset.mem_Icc.mp hj
      have hj01 := Finset.mem_Icc.mp hj₀
      have hdiff : (n : ℤ) - (j : ℤ) = ((j₀ : ℤ) - (j : ℤ)) + (N : ℤ) * (r : ℤ) := by
        rw [hnr]; push_cast; ring
      rw [hdiff, Int.dvd_add_left ⟨r, rfl⟩]
      constructor
      · intro h; by_contra hne
        have habs : |((j₀ : ℤ) - (j : ℤ))| < (N : ℤ) := by rw [abs_lt]; omega
        have hpos : 0 < |((j₀ : ℤ) - (j : ℤ))| := abs_pos.mpr (by omega)
        have hdvd_abs : (N : ℤ) ∣ |((j₀ : ℤ) - (j : ℤ))| := by
          rcases le_or_gt 0 ((j₀ : ℤ) - (j : ℤ)) with hnn | hneg
          · rwa [abs_of_nonneg hnn]
          · rw [abs_of_neg hneg]; exact dvd_neg.mpr h
        exact not_lt_of_ge (Int.le_of_dvd hpos hdvd_abs) habs
      · rintro rfl; simp
    let w : ℂ := ζ ^ ((n : ℤ) - (j : ℤ))
    have hsum_w : (∑ k ∈ Finset.range N, ζ ^ (((n : ℤ) - (j : ℤ)) * (k : ℤ))) =
        ∑ k ∈ Finset.range N, w ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [w]; rw [zpow_mul, zpow_natCast]
    rw [hsum_w]
    by_cases hjj : j = j₀
    · simp only [hjj, ↓reduceIte]
      have hw1 : w = 1 := (zeta_pow_eq_one_iff hN _).mpr (hdvd_iff.mpr hjj)
      simp [hw1]
    · simp only [hjj, ↓reduceIte]
      have hw1 : w ≠ 1 := fun h ↦ hjj (hdvd_iff.mp ((zeta_pow_eq_one_iff hN _).mp h))
      have hwN : w ^ N = 1 := by
        dsimp only [w]; rw [← zpow_natCast, ← zpow_mul]
        exact (zeta_pow_eq_one_iff hN _).mpr ⟨(n : ℤ) - (j : ℤ), by ring⟩
      have hgs := geom_sum_mul w N
      rw [hwN, sub_self] at hgs
      exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hw1)
  have h1 : (∑ k ∈ Finset.range N, periodicFourierCoeff f N k * ζ ^ ((n - 1) * k)) =
      (1 / (N : ℂ)) * ∑ j ∈ Finset.Icc 1 N,
        f j * ∑ k ∈ Finset.range N, ζ ^ (((n : ℤ) - (j : ℤ)) * (k : ℤ)) := by
    simp_rw [periodicFourierCoeff_def, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc]; congr 1
    rw [← mul_assoc (2 : ℂ) (Real.pi : ℂ) Complex.I]
    change ζ ^ (((1 : ℤ) - (j : ℤ)) * (k : ℤ)) * ζ ^ ((n - 1) * k) = _
    rw [← zpow_natCast ζ ((n - 1) * k), ← zpow_add₀ hζ0]
    congr 1
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [Nat.cast_mul, hn1]; ring
  rw [h1, Finset.sum_congr rfl fun j hj ↦ by rw [hgeom j hj]]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', hj₀, ↓reduceIte]
  rw [hfn]; field_simp [hN0]

private lemma periodic_inv_sub_eq {a q x : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    1 / (1 - x) + ∑' n : ℕ, prodSubPow a q (n + 1) /
        ((1 - x * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
        (TauCeti.qPochhammerInf (a * x) q / TauCeti.qPochhammerInf x q) := by
  let K : ℕ → ℕ → ℂ := fun n m ↦
    prodSubPow a q n / TauCeti.qPochhammer q q n * (q ^ m) ^ n * x ^ m
  obtain ⟨CA, ρ, hCA, hρ0, hρ1, hA⟩ := prodSubPow_norm_bound ha hq
  let Cq : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hK_sum : Summable (Function.uncurry K) := by
    have h1 := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (CA * Cq)
    have h2 := summable_geometric_of_lt_one (norm_nonneg x) hx
    refine (h1.mul_of_nonneg h2 (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).of_norm_bounded fun p ↦ ?_
    dsimp only [Function.uncurry, K]
    rw [norm_mul, norm_mul, div_eq_mul_inv, norm_mul, norm_pow, norm_pow, norm_pow]
    have hA1 : ‖prodSubPow a q p.1‖ * ‖(TauCeti.qPochhammer q q p.1)⁻¹‖ ≤ CA * Cq * ρ ^ p.1 := by
      calc ‖prodSubPow a q p.1‖ * ‖(TauCeti.qPochhammer q q p.1)⁻¹‖
          ≤ (CA * ρ ^ p.1) * Cq :=
            mul_le_mul (hA p.1) (norm_inv_qPochhammer_self_le hq p.1)
              (norm_nonneg _) (by positivity)
        _ = CA * Cq * ρ ^ p.1 := by ring
    calc ‖prodSubPow a q p.1‖ * ‖(TauCeti.qPochhammer q q p.1)⁻¹‖ *
            (‖q‖ ^ p.2) ^ p.1 * ‖x‖ ^ p.2
        ≤ (CA * Cq * ρ ^ p.1) * 1 * ‖x‖ ^ p.2 := by
          gcongr; rw [← pow_mul]; exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = CA * Cq * ρ ^ p.1 * ‖x‖ ^ p.2 := by ring
  have hrow : ∀ n : ℕ, (∑' m : ℕ, K n m) =
      prodSubPow a q n / ((1 - x * q ^ n) * TauCeti.qPochhammer q q n) := fun n ↦ by
    have hxn : ‖x * q ^ n‖ < 1 := (norm_mul_pow_le hq x n).trans_lt hx
    have hg := (hasSum_geometric_of_norm_lt_one hxn).mul_left
      (prodSubPow a q n / TauCeti.qPochhammer q q n)
    have heq : (∑' m : ℕ, K n m) =
        prodSubPow a q n / TauCeti.qPochhammer q q n * (1 - x * q ^ n)⁻¹ := by
      refine hg.tsum_eq.symm.trans (tsum_congr fun m ↦ ?_) |>.symm
      dsimp only [K]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m n]; ring
    rw [heq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hcol : ∀ m : ℕ, (∑' n : ℕ, K n m) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
        (TauCeti.qPochhammer a q m / TauCeti.qPochhammer q q m * x ^ m) := fun m ↦ by
    have hts := tsum_prodSubPow_mul_pow ha hq m
    rw [show (∑' n : ℕ, K n m) = (∑' n : ℕ, prodSubPow a q n / TauCeti.qPochhammer q q n *
          (q ^ m) ^ n) * x ^ m from by simp_rw [K, tsum_mul_right], hts.2]
    have ha_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
    have haqm_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      ((norm_mul_pow_le hq a m).trans_lt ha)
    have hqm_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m))
    have hfac1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q m
    have hfac2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a m
    have ham_ne : TauCeti.qPochhammer a q m ≠ 0 := left_ne_zero_of_mul (hfac2 ▸ ha_inf)
    rw [← pow_succ' q m] at hfac1
    rw [hfac1, hfac2]
    have hqqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
    field_simp [ha_inf, haqm_inf, hqm_inf, hqqm, ham_ne]
  have hsum_row : Summable fun n : ℕ ↦
      prodSubPow a q n / ((1 - x * q ^ n) * TauCeti.qPochhammer q q n) :=
    hK_sum.prod.congr fun n ↦ hrow n
  have htotal : (∑' n : ℕ, prodSubPow a q n / ((1 - x * q ^ n) * TauCeti.qPochhammer q q n)) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
        (TauCeti.qPochhammerInf (a * x) q / TauCeti.qPochhammerInf x q) := by
    rw [← tsum_congr hrow, ← hK_sum.tsum_comm, tsum_congr hcol, tsum_mul_left,
      QCalculus.tsum_qBinomial a hq hx]
  rw [hsum_row.tsum_eq_zero_add] at htotal
  simpa [prodSubPow_zero, TauCeti.qPochhammer_zero] using htotal

private lemma periodic_inv_sub_eq_of_le {a q x₀ : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    (hx0 : ‖x₀‖ ≤ 1) (hx1 : x₀ ≠ 1) :
    -∑' n : ℕ, prodSubPow a q (n + 1) /
        ((1 - x₀ * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)) =
      1 / (1 - x₀) - TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
        (TauCeti.qPochhammerInf (a * x₀) q / TauCeti.qPochhammerInf x₀ q) := by
  let t : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  let xm : ℕ → ℂ := fun m ↦ (t m : ℂ) * x₀
  have ht_pos : ∀ m : ℕ, 0 < t m := fun m ↦ by
    dsimp only [t]
    have h2 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlt : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr h2
    linarith
  have ht_lt : ∀ m : ℕ, t m < 1 := fun m ↦ by
    dsimp only [t]
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  have ht_lim : Tendsto t atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [t] using tendsto_const_nhds.sub h0
  have hxm_lim : Tendsto xm atTop (𝓝 x₀) := by
    simpa [xm] using (Complex.continuous_ofReal.tendsto 1 |>.comp ht_lim).mul_const x₀
  have hxm_lt : ∀ m : ℕ, ‖xm m‖ < 1 := fun m ↦ by
    dsimp only [xm]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht_pos m).le]
    exact (mul_le_of_le_one_right (ht_pos m).le hx0).trans_lt (ht_lt m)
  obtain ⟨CA, ρ, hCA, hρ0, hρ1, hA⟩ := prodSubPow_norm_bound ha hq
  let Cq : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hsum_lim : Tendsto
      (fun m : ℕ ↦ ∑' n : ℕ, prodSubPow a q (n + 1) /
        ((1 - xm m * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)))
      atTop
      (𝓝 (∑' n : ℕ, prodSubPow a q (n + 1) /
        ((1 - x₀ * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (CA * ρ * Cq / (1 - ‖q‖)))
      (fun n ↦ ?_) (Eventually.of_forall fun m n ↦ ?_)
    · have hne_q : 1 - x₀ * q ^ (n + 1) ≠ 0 := by
        have hlt : ‖x₀ * q ^ (n + 1)‖ < 1 := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _) hx0).trans_lt
            (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n))
        exact sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
      have hden : (1 - x₀ * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1) ≠ 0 :=
        mul_ne_zero hne_q (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1))
      exact tendsto_const_nhds.div
        ((tendsto_const_nhds.sub (hxm_lim.mul_const _)).mul_const _) hden
    · have hden : 1 - ‖q‖ ≤ ‖1 - xm m * q ^ (n + 1)‖ := by
        refine norm_one_sub_ge ?_
        rw [norm_mul, norm_pow]
        calc ‖xm m‖ * ‖q‖ ^ (n + 1)
            ≤ 1 * ‖q‖ := mul_le_mul (hxm_lt m).le
              (pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero n))
              (pow_nonneg (norm_nonneg q) _) zero_le_one
          _ = ‖q‖ := one_mul _
      rw [div_eq_mul_inv, mul_inv, ← mul_assoc, norm_mul, norm_mul, norm_inv]
      have h1 := mul_le_mul (hA (n + 1)) (norm_inv_qPochhammer_self_le hq (n + 1))
        (norm_nonneg _) (by positivity)
      have h2 : ‖1 - xm m * q ^ (n + 1)‖⁻¹ ≤ (1 - ‖q‖)⁻¹ :=
        inv_anti₀ (sub_pos.mpr hq) hden
      calc ‖prodSubPow a q (n + 1)‖ * ‖1 - xm m * q ^ (n + 1)‖⁻¹ *
              ‖(TauCeti.qPochhammer q q (n + 1))⁻¹‖
          = (‖prodSubPow a q (n + 1)‖ * ‖(TauCeti.qPochhammer q q (n + 1))⁻¹‖) *
              ‖1 - xm m * q ^ (n + 1)‖⁻¹ := by ring
        _ ≤ (CA * ρ ^ (n + 1) * Cq) * (1 - ‖q‖)⁻¹ :=
            mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        _ = CA * ρ * Cq / (1 - ‖q‖) * ρ ^ n := by rw [pow_succ]; ring
  have hlhs_lim : Tendsto
      (fun m : ℕ ↦ 1 / (1 - xm m) + ∑' n : ℕ, prodSubPow a q (n + 1) /
        ((1 - xm m * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)))
      atTop
      (𝓝 (1 / (1 - x₀) + ∑' n : ℕ, prodSubPow a q (n + 1) /
        ((1 - x₀ * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)))) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.sub hxm_lim)
      (sub_ne_zero.mpr hx1.symm)).add hsum_lim
  have hx0_inf_ne : TauCeti.qPochhammerInf x₀ q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun k ↦ ?_
    cases k with
    | zero => simpa using hx1
    | succ k =>
      have hlt : ‖x₀ * q ^ (k + 1)‖ < 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _) hx0).trans_lt
          (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k))
      exact fun h ↦ by rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hrhs_lim : Tendsto
      (fun m : ℕ ↦ TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
        (TauCeti.qPochhammerInf (a * xm m) q / TauCeti.qPochhammerInf (xm m) q))
      atTop
      (𝓝 (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
        (TauCeti.qPochhammerInf (a * x₀) q / TauCeti.qPochhammerInf x₀ q))) := by
    refine tendsto_const_nhds.mul ?_
    exact ((TauCeti.continuous_qPochhammerInf_left hq).tendsto (a * x₀) |>.comp
      (tendsto_const_nhds.mul hxm_lim)).div
      ((TauCeti.continuous_qPochhammerInf_left hq).tendsto x₀ |>.comp hxm_lim) hx0_inf_ne
  have heq : 1 / (1 - x₀) + ∑' n : ℕ, prodSubPow a q (n + 1) /
        ((1 - x₀ * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
        (TauCeti.qPochhammerInf (a * x₀) q / TauCeti.qPochhammerInf x₀ q) :=
    tendsto_nhds_unique hlhs_lim
      (hrhs_lim.congr fun m ↦ (periodic_inv_sub_eq ha hq (hxm_lt m)).symm)
  linear_combination -heq

private lemma periodic_bounded {f : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hper : ∀ n : ℕ, 1 ≤ n → f (n + N) = f n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C := by
  let C : ℝ := (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ fun j ↦ ‖f j‖
  refine ⟨C, le_trans (norm_nonneg (f 1)) (Finset.le_sup' (fun j ↦ ‖f j‖)
    (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)), fun n hn ↦ ?_⟩
  have hmod : ∃ r : ℕ, ∃ j₀ ∈ Finset.Icc 1 N, n = j₀ + N * r := by
    refine ⟨(n - 1) / N, (n - 1) % N + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have := Nat.mod_lt (n - 1) (by omega : 0 < N); omega
    · have hdm := Nat.div_add_mod (n - 1) N; omega
  obtain ⟨r, j₀, hj₀, rfl⟩ := hmod
  rw [periodic_add_mul hper j₀ (Finset.mem_Icc.mp hj₀).1 r]
  exact Finset.le_sup' (fun j ↦ ‖f j‖) hj₀

/-- Generalized Andrews--Crippa--Simon limit theorem for periodic sequences: for an $N$-periodic
sequence $f : \mathbb{N} \to \mathbb{C}$ ($N \ge 1$) and $a, q \in \mathbb{C}$ with
$\lVert a \rVert < 1$ and $\lVert q \rVert < 1$,
$$\lim_{\ell \to \infty} \left(\sum_{n = 1}^\ell f(n) - \frac{a}{1 - a} f(\ell + 1) -
  \frac{1 - a q^\ell}{1 - a} t_\ell(a, q)\right) =
  c_0 \mathfrak{S}_{0, a, 1}(q) + \sum_{k = 1}^{N - 1} \frac{c_k}{1 - \zeta_N^k} -
  \frac{(q; q)_\infty}{(a; q)_\infty} \sum_{k = 1}^{N - 1} c_k
    \frac{(a \zeta_N^k; q)_\infty}{(\zeta_N^k; q)_\infty},$$
where $\zeta_N = e^{2 \pi i / N}$ and
$c_k = \frac{1}{N} \sum_{j = 1}^N f(j) \zeta_N^{(1 - j) k}$. -/
theorem tendsto_genAcsSeq_periodic {f : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hper : ∀ n : ℕ, 1 ≤ n → f (n + N) = f n) {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    Tendsto
      (fun l : ℕ ↦
        (∑ n ∈ Finset.Icc 1 l, f n) - a / (1 - a) * f (l + 1) -
          (1 - a * q ^ l) / (1 - a) * genAcsSeq f a q l)
      atTop
      (𝓝 (periodicFourierCoeff f N 0 * divisorFrakS 0 a 1 q +
        ∑ k ∈ Finset.Icc 1 (N - 1), periodicFourierCoeff f N k / (1 - ζ ^ k) -
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
          ∑ k ∈ Finset.Icc 1 (N - 1), periodicFourierCoeff f N k *
            (TauCeti.qPochhammerInf (a * ζ ^ k) q / TauCeti.qPochhammerInf (ζ ^ k) q))) := by
  intro ζ
  obtain ⟨Cf, hCf0, hCf⟩ := periodic_bounded hN hper
  have hf_bd : ∃ C d, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ d :=
    ⟨Cf, 0, hCf0, fun n hn ↦ by simpa using hCf n hn⟩
  have hmain := tendsto_genAcsSeq_sub ha hq hf_bd
  have hgf : ∀ n : ℕ, (∑' m : ℕ, f (m + 1) * (q ^ (n + 1)) ^ m) =
      ∑ k ∈ Finset.range N, periodicFourierCoeff f N k / (1 - ζ ^ k * q ^ (n + 1)) := fun n ↦ by
    have hfn : ∀ m : ℕ, f (m + 1) * (q ^ (n + 1)) ^ m =
        ∑ k ∈ Finset.range N, periodicFourierCoeff f N k * (ζ ^ k * q ^ (n + 1)) ^ m := fun m ↦ by
      rw [periodic_eq_sum_fourier hN hper (Nat.succ_pos m), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change periodicFourierCoeff f N k * ζ ^ ((m + 1 - 1) * k) * (q ^ (n + 1)) ^ m = _
      rw [Nat.add_sub_cancel, mul_pow, ← pow_mul, mul_comm m k]; ring
    have hs_k : ∀ k ∈ Finset.range N,
        Summable fun m : ℕ ↦ periodicFourierCoeff f N k * (ζ ^ k * q ^ (n + 1)) ^ m := fun k _ ↦ by
      have hlt : ‖ζ ^ k * q ^ (n + 1)‖ < 1 := by
        rw [norm_mul, norm_zeta_pow, one_mul, norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      exact (summable_geometric_of_norm_lt_one hlt).mul_left _
    simp_rw [hfn]
    rw [Summable.tsum_finsetSum hs_k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt : ‖ζ ^ k * q ^ (n + 1)‖ < 1 := by
      rw [norm_mul, norm_zeta_pow, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hlt, div_eq_mul_inv]
  obtain ⟨CA, ρ, hCA, hρ0, hρ1, hA⟩ := prodSubPow_norm_bound ha hq
  let Cq : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hs_n : ∀ k : ℕ, Summable fun n : ℕ ↦
      prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
        (periodicFourierCoeff f N k / (1 - ζ ^ k * q ^ (n + 1))) := fun k ↦
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left
      (CA * ρ * Cq * ‖periodicFourierCoeff f N k‖ / (1 - ‖q‖))) fun n ↦ by
        have hden : 1 - ‖q‖ ≤ ‖1 - ζ ^ k * q ^ (n + 1)‖ := by
          refine norm_one_sub_ge ?_
          rw [norm_mul, norm_zeta_pow, one_mul, norm_pow]
          exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero n)
        rw [norm_mul, div_eq_mul_inv, norm_mul, norm_div]
        have h1 := mul_le_mul (hA (n + 1)) (norm_inv_qPochhammer_self_le hq (n + 1))
          (norm_nonneg _) (by positivity)
        have h2 : ‖periodicFourierCoeff f N k‖ / ‖1 - ζ ^ k * q ^ (n + 1)‖ ≤
            ‖periodicFourierCoeff f N k‖ / (1 - ‖q‖) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hq) hden
        calc ‖prodSubPow a q (n + 1)‖ * ‖(TauCeti.qPochhammer q q (n + 1))⁻¹‖ *
                (‖periodicFourierCoeff f N k‖ / ‖1 - ζ ^ k * q ^ (n + 1)‖)
            ≤ (CA * ρ ^ (n + 1) * Cq) * (‖periodicFourierCoeff f N k‖ / (1 - ‖q‖)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = CA * ρ * Cq * ‖periodicFourierCoeff f N k‖ / (1 - ‖q‖) * ρ ^ n := by
              rw [pow_succ]; ring
  have hrw : (-∑' n : ℕ, prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
        ∑' m : ℕ, f (m + 1) * (q ^ (n + 1)) ^ m) =
      periodicFourierCoeff f N 0 * divisorFrakS 0 a 1 q +
        ∑ k ∈ Finset.Icc 1 (N - 1), periodicFourierCoeff f N k / (1 - ζ ^ k) -
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
          ∑ k ∈ Finset.Icc 1 (N - 1), periodicFourierCoeff f N k *
            (TauCeti.qPochhammerInf (a * ζ ^ k) q / TauCeti.qPochhammerInf (ζ ^ k) q) := by
    have hlhs1 : (-∑' n : ℕ, prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
          ∑' m : ℕ, f (m + 1) * (q ^ (n + 1)) ^ m) =
        ∑ k ∈ Finset.range N, -∑' n : ℕ,
          prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
            (periodicFourierCoeff f N k / (1 - ζ ^ k * q ^ (n + 1))) := by
      simp_rw [hgf, Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun k _ ↦ hs_n k, ← Finset.sum_neg_distrib]
    rw [hlhs1]
    have hsplit : (∑ k ∈ Finset.range N, -∑' n : ℕ,
          prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
            (periodicFourierCoeff f N k / (1 - ζ ^ k * q ^ (n + 1)))) =
        (-∑' n : ℕ, prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
            (periodicFourierCoeff f N 0 / (1 - ζ ^ 0 * q ^ (n + 1)))) +
        ∑ k ∈ Finset.Icc 1 (N - 1), -∑' n : ℕ,
          prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
            (periodicFourierCoeff f N k / (1 - ζ ^ k * q ^ (n + 1))) := by
      have hN1 : Finset.range N = Finset.range ((N - 1) + 1) := by congr 1; omega
      rw [hN1, Finset.sum_range_succ', add_comm]
      congr 1
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      have hsub : Order.succ (N - 1) - 1 = N - 1 := by simp [Order.succ_eq_add_one]
      rw [hsub]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [show 1 + k = k + 1 by omega]
    rw [hsplit]
    have h0 : (-∑' n : ℕ, prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
          (periodicFourierCoeff f N 0 / (1 - ζ ^ 0 * q ^ (n + 1)))) =
        periodicFourierCoeff f N 0 * divisorFrakS 0 a 1 q := by
      rw [← guptaKumarSeries_one_eq_divisorFrakS ha hq, guptaKumarSeries_def, mul_neg, neg_inj,
        ← tsum_mul_left]
      exact tsum_congr fun n ↦ by
        rw [pow_zero, one_mul, pow_one, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
    have hpos : (∑ k ∈ Finset.Icc 1 (N - 1), -∑' n : ℕ,
          prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
            (periodicFourierCoeff f N k / (1 - ζ ^ k * q ^ (n + 1)))) =
        (∑ k ∈ Finset.Icc 1 (N - 1), periodicFourierCoeff f N k / (1 - ζ ^ k)) -
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
          ∑ k ∈ Finset.Icc 1 (N - 1), periodicFourierCoeff f N k *
            (TauCeti.qPochhammerInf (a * ζ ^ k) q / TauCeti.qPochhammerInf (ζ ^ k) q) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hk2 := (Finset.mem_Icc.mp hk).2
      have hterm : (-∑' n : ℕ, prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
            (periodicFourierCoeff f N k / (1 - ζ ^ k * q ^ (n + 1)))) =
          periodicFourierCoeff f N k *
            (-∑' n : ℕ, prodSubPow a q (n + 1) /
              ((1 - ζ ^ k * q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) := by
        rw [mul_neg, neg_inj, ← tsum_mul_left]
        exact tsum_congr fun n ↦ by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      rw [hterm, periodic_inv_sub_eq_of_le ha hq (le_of_eq (norm_zeta_pow N k))
        (zeta_pow_nat_ne_one hN hk1 hk2)]
      ring
    rw [h0, hpos]; ring
  rwa [hrw] at hmain

/-- Bringmann--Jennings-Shaffer limit theorem for periodic sequences ($a = 0$ specialization): for
an $N$-periodic sequence $f : \mathbb{N} \to \mathbb{C}$ ($N \ge 1$) and $\lVert q \rVert < 1$,
$$\lim_{n \to \infty} \left(\sum_{i = 1}^n f(i) - t_n(q)\right) =
  c_0 S_{0, 1}(q) - (q; q)_\infty \sum_{k = 1}^{N - 1} \frac{c_k}{(\zeta_N^k; q)_\infty} +
  \sum_{k = 1}^{N - 1} \frac{c_k}{1 - \zeta_N^k}.$$ -/
theorem tendsto_acsSeq_periodic {f : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hper : ∀ n : ℕ, 1 ≤ n → f (n + N) = f n) {q : ℂ} (hq : ‖q‖ < 1) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, f i) - acsSeq f q n)
      atTop
      (𝓝 (periodicFourierCoeff f N 0 * divisorS 0 1 q -
        TauCeti.qPochhammerInf q q *
          ∑ k ∈ Finset.Icc 1 (N - 1),
            periodicFourierCoeff f N k / TauCeti.qPochhammerInf (ζ ^ k) q +
        ∑ k ∈ Finset.Icc 1 (N - 1), periodicFourierCoeff f N k / (1 - ζ ^ k))) := by
  intro ζ
  have h := tendsto_genAcsSeq_periodic hN hper (a := 0) (by simp) hq
  have hlim : periodicFourierCoeff f N 0 * divisorFrakS 0 0 1 q +
        ∑ k ∈ Finset.Icc 1 (N - 1), periodicFourierCoeff f N k / (1 - ζ ^ k) -
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf 0 q *
          ∑ k ∈ Finset.Icc 1 (N - 1), periodicFourierCoeff f N k *
            (TauCeti.qPochhammerInf (0 * ζ ^ k) q / TauCeti.qPochhammerInf (ζ ^ k) q) =
      periodicFourierCoeff f N 0 * divisorS 0 1 q -
        TauCeti.qPochhammerInf q q *
          ∑ k ∈ Finset.Icc 1 (N - 1),
            periodicFourierCoeff f N k / TauCeti.qPochhammerInf (ζ ^ k) q +
        ∑ k ∈ Finset.Icc 1 (N - 1), periodicFourierCoeff f N k / (1 - ζ ^ k) := by
    simp only [divisorFrakS_zero_param, zero_mul, TauCeti.qPochhammerInf_zero_left, div_one,
      mul_one_div]
    ring
  rw [← hlim]
  simpa only [zero_div, zero_mul, sub_zero, div_one, one_mul, genAcsSeq_zero_left] using h

end PeriodicLimit

/-! ### Ceiling-sum representation for periodic sequences -/

section CeilingLimit

private lemma ceil_sub_div_eq_natDiv {N j n : ℕ} (hN : 1 ≤ N) (hj2 : j ≤ N) :
    ⌈((n : ℝ) + 1 - (j : ℝ)) / (N : ℝ)⌉ = (((n + N - j) / N : ℕ) : ℤ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set m : ℕ := n + N - j
  have hm_cast : ((n : ℝ) + 1 - (j : ℝ)) = (m : ℝ) + 1 - (N : ℝ) := by
    have hnat : m + j = n + N := by omega
    have hr : (m : ℝ) + (j : ℝ) = (n : ℝ) + (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hdm : N * (m / N) + m % N = m := Nat.div_add_mod m N
  have hrm : m % N < N := Nat.mod_lt m (by omega)
  have hdmR : (N : ℝ) * ((m / N : ℕ) : ℝ) + ((m % N : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hdm
  have hrmR : ((m % N : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : m % N + 1 ≤ N)
  rw [Int.ceil_eq_iff, hm_cast, Int.cast_natCast]
  constructor
  · rw [lt_div_iff₀ hNpos]; linarith [Nat.cast_nonneg (α := ℝ) (m % N)]
  · rw [div_le_iff₀ hNpos]; linarith

/-- Combinatorial identity expressing the periodic ceiling sum as a partial sum: for $N \ge 1$,
any $N$-periodic sequence $f : \mathbb{N} \to \mathbb{C}$, and any $n \in \mathbb{N}$,
$$\sum_{j = 1}^N f(j) \left\lceil \frac{n + 1 - j}{N} \right\rceil
  = \sum_{m = 0}^{n - 1} f(m + 1).$$ -/
theorem sum_periodic_mul_ceil_eq {f : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hper : ∀ n : ℕ, 1 ≤ n → f (n + N) = f n) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, f j * (⌈((n : ℝ) + 1 - (j : ℝ)) / (N : ℝ)⌉ : ℂ)) =
      ∑ m ∈ Finset.range n, f (m + 1) := by
  have hrewrite : ∀ m : ℕ,
      (∑ j ∈ Finset.Icc 1 N, f j * (⌈((m : ℝ) + 1 - (j : ℝ)) / (N : ℝ)⌉ : ℂ)) =
        ∑ j ∈ Finset.Icc 1 N, f j * (((m + N - j) / N : ℕ) : ℂ) := fun m ↦
    Finset.sum_congr rfl fun j hj ↦ by
      rw [ceil_sub_div_eq_natDiv hN (Finset.mem_Icc.mp hj).2, Int.cast_natCast]
  rw [hrewrite n]
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hj2 := (Finset.mem_Icc.mp hj).2
    rw [zero_add, Nat.div_eq_of_lt (by omega : N - j < N), Nat.cast_zero, mul_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    let j₀ : ℕ := n % N + 1
    have hj₀ : j₀ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by
      have := Nat.mod_lt n (by omega : 0 < N); omega⟩
    have hstep : ∀ j ∈ Finset.Icc 1 N,
        f j * (((n + 1 + N - j) / N : ℕ) : ℂ) =
          f j * (((n + N - j) / N : ℕ) : ℂ) + if j = j₀ then f j else 0 := fun j hj ↦ by
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hj2 := (Finset.mem_Icc.mp hj).2
      have hsucc : n + 1 + N - j = (n + N - j) + 1 := by omega
      have hdvd_iff : N ∣ ((n + N - j) + 1) ↔ j = j₀ := by
        have hsum : (n + N - j) + 1 = N * (n / N) + (j₀ + N - j) := by
          have hdm := Nat.div_add_mod n N
          have hlt := Nat.mod_lt n (by omega : 0 < N)
          dsimp only [j₀]; omega
        rw [hsum, Nat.dvd_add_right ⟨n / N, rfl⟩]
        have hlt0 : 0 < j₀ + N - j := by
          have := (Finset.mem_Icc.mp hj₀).1; omega
        have hlt2 : j₀ + N - j < 2 * N := by
          have := (Finset.mem_Icc.mp hj₀).2; omega
        constructor
        · rintro ⟨k, hk⟩
          have hk1 : k = 1 := by nlinarith
          subst hk1; omega
        · rintro rfl; exact ⟨1, by omega⟩
      rw [hsucc, Nat.succ_div]
      simp only [hdvd_iff]
      by_cases hjj : j = j₀
      · simp only [hjj, ↓reduceIte, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      · simp only [hjj, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [hj₀, ↓reduceIte]
    congr 1
    have hdecomp : n + 1 = j₀ + N * (n / N) := by
      dsimp only [j₀]; have hdm := Nat.div_add_mod n N; omega
    rw [hdecomp, periodic_add_mul hper j₀ (Finset.mem_Icc.mp hj₀).1 (n / N)]

private lemma prod_sub_qPochhammer_partial_sum {a q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1),
        (∏ j ∈ Finset.range n, (q - a * q ^ j)) / TauCeti.qPochhammer q q n) =
      TauCeti.qPochhammer a q m / TauCeti.qPochhammer q q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hprod : (∏ j ∈ Finset.range (m + 1), (q - a * q ^ j)) =
        (q - a) * q ^ m * TauCeti.qPochhammer a q m := by
      rw [Finset.prod_range_succ', pow_zero, mul_one, TauCeti.qPochhammer_def,
        show q ^ m = ∏ _j ∈ Finset.range m, q by simp, mul_assoc (q - a),
        ← Finset.prod_mul_distrib, mul_comm (q - a)]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [pow_succ' q j]; ring
    have hqqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
    have h1q : 1 - q ^ (m + 1) ≠ 0 := by
      have hlt : ‖q ^ (m + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
      exact sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    rw [hprod, TauCeti.qPochhammer_succ a q m, TauCeti.qPochhammer_succ q q m, ← pow_succ' q m]
    field_simp [hqqm, h1q]; ring

private lemma hasSum_prod_sub_qPochhammer {a q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (∏ j ∈ Finset.range n, (q - a * q ^ j)) / TauCeti.qPochhammer q q n)
      (TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf q q) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hfin : HasSum
        (fun n : ℕ ↦ (∏ j ∈ Finset.range n, ((0 : ℂ) - a * 0 ^ j)) / TauCeti.qPochhammer 0 0 n)
        (∑ n ∈ ({0, 1} : Finset ℕ),
          (∏ j ∈ Finset.range n, ((0 : ℂ) - a * 0 ^ j)) / TauCeti.qPochhammer 0 0 n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [Finset.prod_eq_zero (i := 1) (Finset.mem_range.mpr (by omega)) (by simp), zero_div]
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hfin
    simpa [TauCeti.qPochhammerInf_zero_right, sub_eq_add_neg] using hfin
  · have hqbin := QCalculus.hasSum_qBinomial (a / q) hq hq
    rw [show a / q * q = a by field_simp [hq0]] at hqbin
    refine hqbin.congr_fun fun n ↦ ?_
    have hprod : (∏ j ∈ Finset.range n, (q - a * q ^ j)) =
        q ^ n * TauCeti.qPochhammer (a / q) q n := by
      rw [TauCeti.qPochhammer_def, show q ^ n = ∏ _j ∈ Finset.range n, q by simp,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hq0]
    rw [hprod]; ring

private lemma prod_sub_qPochhammer_norm_le {a q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖(∏ j ∈ Finset.range n, (q - a * q ^ j)) / TauCeti.qPochhammer q q n‖ ≤
      (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) *
        (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
        ‖q‖ ^ (n - 1) := by
  have hprod_le : ‖∏ j ∈ Finset.range n, (q - a * q ^ j)‖ ≤
      (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) * ‖q‖ ^ (n - 1) := by
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, norm_one, Nat.zero_sub, pow_zero, mul_one]
      have h1 : (1 : ℝ) ≤ 1 + ‖a‖ := le_add_of_nonneg_right (norm_nonneg a)
      have h2 : (1 : ℝ) ≤ Real.exp (‖a‖ / (1 - ‖q‖)) :=
        Real.one_le_exp (div_nonneg (norm_nonneg a) (sub_pos.mpr hq).le)
      nlinarith
    | succ m =>
      rw [Finset.prod_range_succ', pow_zero, mul_one, norm_mul, Nat.add_sub_cancel]
      have hfirst : ‖q - a‖ ≤ 1 + ‖a‖ :=
        (norm_sub_le q a).trans (by linarith)
      have hrest : ‖∏ j ∈ Finset.range m, (q - a * q ^ (j + 1))‖ ≤
          Real.exp (‖a‖ / (1 - ‖q‖)) * ‖q‖ ^ m := by
        have hfac : (∏ j ∈ Finset.range m, (q - a * q ^ (j + 1))) =
            q ^ m * TauCeti.qPochhammer a q m := by
          rw [TauCeti.qPochhammer_def, show q ^ m = ∏ _j ∈ Finset.range m, q by simp,
            ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ' q j]; ring
        rw [hfac, norm_mul, norm_pow, mul_comm (‖q‖ ^ m)]
        exact mul_le_mul_of_nonneg_right (QCalculus.norm_qPochhammer_le_exp a hq m)
          (pow_nonneg (norm_nonneg q) m)
      calc ‖∏ j ∈ Finset.range m, (q - a * q ^ (j + 1))‖ * ‖q - a‖
          ≤ (Real.exp (‖a‖ / (1 - ‖q‖)) * ‖q‖ ^ m) * (1 + ‖a‖) :=
            mul_le_mul hrest hfirst (norm_nonneg _) (by positivity)
        _ = (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) * ‖q‖ ^ m := by ring
  rw [div_eq_mul_inv, norm_mul]
  calc ‖∏ j ∈ Finset.range n, (q - a * q ^ j)‖ * ‖(TauCeti.qPochhammer q q n)⁻¹‖
      ≤ ((1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) * ‖q‖ ^ (n - 1)) *
          (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) :=
        mul_le_mul hprod_le (norm_inv_qPochhammer_self_le hq n) (norm_nonneg _) (by positivity)
    _ = (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) *
          (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
          ‖q‖ ^ (n - 1) := by ring

/-- Removable-singularity ceiling-sum form of the periodic limit theorem, valid for all
$a, q \in \mathbb{C}$ with $\lVert a \rVert < 1$ and $\lVert q \rVert < 1$ (including $q = 0$):
$$\lim_{\ell \to \infty} \left(\sum_{n = 1}^\ell f(n) - \frac{a}{1 - a} f(\ell + 1) -
  \frac{1 - a q^\ell}{1 - a} t_\ell(a, q)\right) =
  \frac{(q; q)_\infty}{(a; q)_\infty} \sum_{n = 0}^\infty
    \frac{\prod_{k = 0}^{n - 1} (q - a q^k)}{(q; q)_n}
    \sum_{j = 1}^N f(j) \left\lceil \frac{n + 1 - j}{N} \right\rceil.$$ -/
theorem tendsto_genAcsSeq_periodic_ceil_prod {f : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hper : ∀ n : ℕ, 1 ≤ n → f (n + N) = f n) {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    Tendsto
      (fun l : ℕ ↦
        (∑ n ∈ Finset.Icc 1 l, f n) - a / (1 - a) * f (l + 1) -
          (1 - a * q ^ l) / (1 - a) * genAcsSeq f a q l)
      atTop
      (𝓝 (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
        ∑' n : ℕ, (∏ k ∈ Finset.range n, (q - a * q ^ k)) / TauCeti.qPochhammer q q n *
          ∑ j ∈ Finset.Icc 1 N, f j * (⌈((n : ℝ) + 1 - (j : ℝ)) / (N : ℝ)⌉ : ℂ))) := by
  obtain ⟨Cf, hCf0, hCf⟩ := periodic_bounded hN hper
  have hf_bd : ∃ C d, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ d :=
    ⟨Cf, 0, hCf0, fun n hn ↦ by simpa using hCf n hn⟩
  have hmain := tendsto_genAcsSeq_sub_qPochhammer ha hq hf_bd
  let w : ℕ → ℂ := fun n ↦
    (∏ k ∈ Finset.range n, (q - a * q ^ k)) / TauCeti.qPochhammer q q n
  let K : ℕ → ℕ → ℂ := fun n m ↦ if m < n then w n * f (m + 1) else 0
  let B : ℝ := (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) *
    (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
  have hK_sum : Summable (Function.uncurry K) := by
    have hs_n : Summable fun n : ℕ ↦ (n : ℝ) * (B * Cf * ‖q‖ ^ (n - 1)) := by
      rw [← summable_nat_add_iff 1]
      exact ((summable_succ_pow_mul_geom (norm_nonneg q) hq 1).mul_left (B * Cf)).congr fun n ↦ by
        simp only [Nat.cast_add, Nat.cast_one, pow_one, Nat.add_sub_cancel]; ring
    have hK_norm : Summable fun p : ℕ × ℕ ↦ ‖Function.uncurry K p‖ := by
      rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
      refine ⟨fun n ↦ summable_of_ne_finset_zero (s := Finset.range n) fun m hm ↦ ?_, ?_⟩
      · simp only [Finset.mem_range, not_lt] at hm
        simp [Function.uncurry, K, not_lt.mpr hm]
      · refine hs_n.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
        rw [tsum_eq_sum (s := Finset.range n) fun m hm ↦ by
          simp only [Finset.mem_range, not_lt] at hm
          simp [Function.uncurry, K, not_lt.mpr hm]]
        calc (∑ m ∈ Finset.range n, ‖Function.uncurry K (n, m)‖)
            ≤ ∑ _m ∈ Finset.range n, B * Cf * ‖q‖ ^ (n - 1) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              simp only [Function.uncurry, K, Finset.mem_range.mp hm, ↓reduceIte, norm_mul]
              calc ‖w n‖ * ‖f (m + 1)‖
                  ≤ (B * ‖q‖ ^ (n - 1)) * Cf :=
                    mul_le_mul (prod_sub_qPochhammer_norm_le hq n) (hCf (m + 1) (Nat.succ_pos m))
                      (norm_nonneg _) (by positivity)
                _ = B * Cf * ‖q‖ ^ (n - 1) := by ring
          _ = (n : ℝ) * (B * Cf * ‖q‖ ^ (n - 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact hK_norm.of_norm
  have hrow : ∀ n : ℕ, (∑' m : ℕ, K n m) =
      w n * ∑ j ∈ Finset.Icc 1 N, f j * (⌈((n : ℝ) + 1 - (j : ℝ)) / (N : ℝ)⌉ : ℂ) := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range n) fun m hm ↦ by
      simp only [Finset.mem_range, not_lt] at hm; simp [K, not_lt.mpr hm]]
    rw [sum_periodic_mul_ceil_eq hN hper n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm ↦ by simp [K, Finset.mem_range.mp hm]
  have hcol : ∀ m : ℕ, TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q * (∑' n : ℕ, K n m) =
      f (m + 1) * (1 - TauCeti.qPochhammerInf (q ^ (m + 1)) q /
        TauCeti.qPochhammerInf (a * q ^ m) q) := fun m ↦ by
    have hw_hs := hasSum_prod_sub_qPochhammer (a := a) hq
    have htail : (∑' n : ℕ, K n m) = f (m + 1) *
        (TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf q q -
          TauCeti.qPochhammer a q m / TauCeti.qPochhammer q q m) := by
      have hts := hw_hs.summable.sum_add_tsum_nat_add (m + 1)
      rw [hw_hs.tsum_eq, prod_sub_qPochhammer_partial_sum hq m] at hts
      have hK_eq : (∑' n : ℕ, K n m) = ∑' n : ℕ, w (n + (m + 1)) * f (m + 1) := by
        have hsum_k : Summable fun n : ℕ ↦ K n m := hK_sum.prod_symm.prod_factor m
        rw [← hsum_k.sum_add_tsum_nat_add (m + 1)]
        have hzero : (∑ n ∈ Finset.range (m + 1), K n m) = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            simp [K, not_lt.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
        rw [hzero, zero_add]
        exact tsum_congr fun n ↦ by simp [K, show m < n + (m + 1) by omega]
      rw [hK_eq, tsum_mul_right]
      have hsub : (∑' n : ℕ, w (n + (m + 1))) =
          TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf q q -
            TauCeti.qPochhammer a q m / TauCeti.qPochhammer q q m :=
        eq_sub_of_add_eq' hts
      rw [hsub]; ring
    rw [htail]
    have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have ha_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
    have haqm_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      ((norm_mul_pow_le hq a m).trans_lt ha)
    have hqqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
    have hfac1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q m
    have hfac2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a m
    rw [← pow_succ' q m] at hfac1
    rw [hfac1, hfac2]
    have ham_ne : TauCeti.qPochhammer a q m ≠ 0 := left_ne_zero_of_mul (hfac2 ▸ ha_inf)
    have hqm1_ne : TauCeti.qPochhammerInf (q ^ (m + 1)) q ≠ 0 :=
      right_ne_zero_of_mul (hfac1 ▸ hq_inf)
    field_simp [hqqm, ham_ne, haqm_inf, hqm1_ne]
  have hrw : (∑' m : ℕ, f (m + 1) *
        (1 - TauCeti.qPochhammerInf (q ^ (m + 1)) q / TauCeti.qPochhammerInf (a * q ^ m) q)) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
        ∑' n : ℕ, w n *
          ∑ j ∈ Finset.Icc 1 N, f j * (⌈((n : ℝ) + 1 - (j : ℝ)) / (N : ℝ)⌉ : ℂ) := by
    rw [← tsum_congr hcol, tsum_mul_left, hK_sum.tsum_comm, tsum_congr hrow]
  rwa [hrw] at hmain

/-- Ceiling-sum form of the periodic limit theorem: for an $N$-periodic sequence
$f : \mathbb{N} \to \mathbb{C}$ ($N \ge 1$) and $a, q \in \mathbb{C}$ with $\lVert a \rVert < 1$,
$\lVert q \rVert < 1$, and $q \ne 0$,
$$\lim_{\ell \to \infty} \left(\sum_{n = 1}^\ell f(n) - \frac{a}{1 - a} f(\ell + 1) -
  \frac{1 - a q^\ell}{1 - a} t_\ell(a, q)\right) =
  \frac{(q; q)_\infty}{(a; q)_\infty} \sum_{n = 0}^\infty \frac{(a / q; q)_n q^n}{(q; q)_n}
    \sum_{j = 1}^N f(j) \left\lceil \frac{n + 1 - j}{N} \right\rceil.$$ -/
theorem tendsto_genAcsSeq_periodic_ceil {f : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hper : ∀ n : ℕ, 1 ≤ n → f (n + N) = f n) {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    Tendsto
      (fun l : ℕ ↦
        (∑ n ∈ Finset.Icc 1 l, f n) - a / (1 - a) * f (l + 1) -
          (1 - a * q ^ l) / (1 - a) * genAcsSeq f a q l)
      atTop
      (𝓝 (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q *
        ∑' n : ℕ, TauCeti.qPochhammer (a / q) q n * q ^ n / TauCeti.qPochhammer q q n *
          ∑ j ∈ Finset.Icc 1 N, f j * (⌈((n : ℝ) + 1 - (j : ℝ)) / (N : ℝ)⌉ : ℂ))) := by
  have h := tendsto_genAcsSeq_periodic_ceil_prod hN hper ha hq
  have hterm : ∀ n : ℕ, (∏ k ∈ Finset.range n, (q - a * q ^ k)) =
      TauCeti.qPochhammer (a / q) q n * q ^ n := fun n ↦ by
    rw [TauCeti.qPochhammer_def, show q ^ n = ∏ _k ∈ Finset.range n, q by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by field_simp [hq0]
  simpa only [hterm] using h

/-- Classical ($a = 0$) ceiling-sum form of the periodic limit theorem: for an $N$-periodic sequence
$f : \mathbb{N} \to \mathbb{C}$ ($N \ge 1$) and $\lVert q \rVert < 1$,
$$\lim_{\ell \to \infty} \left(\sum_{n = 1}^\ell f(n) - t_\ell(q)\right) =
  (q; q)_\infty \sum_{n = 0}^\infty \frac{q^n}{(q; q)_n}
    \sum_{j = 1}^N f(j) \left\lceil \frac{n + 1 - j}{N} \right\rceil.$$ -/
theorem tendsto_acsSeq_periodic_ceil {f : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hper : ∀ n : ℕ, 1 ≤ n → f (n + N) = f n) {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto
      (fun l : ℕ ↦ (∑ n ∈ Finset.Icc 1 l, f n) - acsSeq f q l)
      atTop
      (𝓝 (TauCeti.qPochhammerInf q q *
        ∑' n : ℕ, q ^ n / TauCeti.qPochhammer q q n *
          ∑ j ∈ Finset.Icc 1 N, f j * (⌈((n : ℝ) + 1 - (j : ℝ)) / (N : ℝ)⌉ : ℂ))) := by
  have h := tendsto_genAcsSeq_periodic_ceil_prod hN hper (a := 0) (by simp) hq
  simpa [genAcsSeq_zero_left, TauCeti.qPochhammerInf_zero_left] using h

end CeilingLimit

end Papers.arxiv_2405_01877
