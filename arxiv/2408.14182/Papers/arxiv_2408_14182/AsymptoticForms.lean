module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Grunwald, Grzegorz Serafin, "Explicit
   bounds for Bell numbers and their ratios", arXiv:2408.14182,
   https://arxiv.org/abs/2408.14182, DOI: https://doi.org/10.1016/j.jmaa.2025.129527. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14182.Preliminaries

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Integral Representations, Comparison, and Consecutive Ratios of Asymptotic Forms

This module establishes the definite-integral representations, mutual comparison bounds, and
consecutive-term ratio bounds for the two saddle-point asymptotic approximations $E_n$
(`bellAsympE`) and $E_n^*$ (`bellAsympEStar`) to the Bell numbers from `arXiv:2408.14182`:

* Definite-integral representation of $E_n^*$ in terms of $\int_0^n W_0(x)\,dx$
  (`bellAsympEStar_eq_exp_integral_div`).
* Definite-integral representation of $E_n$ in terms of $n!$ and $\int_0^{n+1} W_0(x)\,dx$
  (`bellAsympE_eq_factorial_mul_exp_integral_div`).
* Two-sided multiplicative comparison $(1 - \frac{1}{2n}) E_n^* \le E_n \le E_n^*$ for all
  $n \ge 1$ (`one_sub_inv_two_mul_bellAsympEStar_le_bellAsympE`,
  `bellAsympE_le_bellAsympEStar`, `bellAsympE_bounds_bellAsympEStar`).
* Two-sided absolute error bounds $-\frac{1}{W_0(n)} \le \frac{E_n}{E_{n-1}} - e^{W_0(n)} \le 0$ on
  the ratio of consecutive $E_n$ values for all $n \ge 1$
  (`neg_inv_lambertW_le_bellAsympE_div_sub_exp`, `bellAsympE_div_sub_exp_le_zero`,
  `bellAsympE_div_sub_exp_bounds`).

## Main declarations

* `bellAsympEStar_eq_exp_integral_div`: integral representation
  $E_n^* = \frac{\exp(\int_0^n W_0(x)\,dx)}{\sqrt{1 + W_0(n)}}$.
* `bellAsympE_eq_factorial_mul_exp_integral_div`: integral representation
  $E_n = \frac{n! \exp(\int_0^{n+1} W_0(x)\,dx - (n+1)(\ln(n+1) - 1) - \frac{1}{2} W_0(n+1))}
  {\sqrt{2\pi(1 + 1 / W_0(n+1))}}$.
* `one_sub_inv_two_mul_bellAsympEStar_le_bellAsympE`, `bellAsympE_le_bellAsympEStar`,
  `bellAsympE_bounds_bellAsympEStar`: sharp comparison bounds between $E_n$ and $E_n^*$ for
  $n \ge 1$.
* `neg_inv_lambertW_le_bellAsympE_div_sub_exp`, `bellAsympE_div_sub_exp_le_zero`,
  `bellAsympE_div_sub_exp_bounds`: consecutive ratio bounds for $E_n / E_{n-1} - e^{W_0(n)}$
  for $n \ge 1$.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`):
  - Introduction, unlabelled integral exponent identity (line 199):
    `bellAsympEStar_eq_exp_integral_div`.
  - `\label{eq:aux2}` and Section 5 integral rewrite (lines 765, 924):
    `bellAsympE_eq_factorial_mul_exp_integral_div`.
  - `\label{lem:EE}` (lines 758–784):
    `one_sub_inv_two_mul_bellAsympEStar_le_bellAsympE`,
    `bellAsympE_le_bellAsympEStar`, `bellAsympE_bounds_bellAsympEStar`.
  - `\label{lem:E/E}` (lines 918–960):
    `neg_inv_lambertW_le_bellAsympE_div_sub_exp`,
    `bellAsympE_div_sub_exp_le_zero`, `bellAsympE_div_sub_exp_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14182

open Filter MeasureTheory Real Set
open scoped Interval Topology

/-! ### Integral representations of $E_n^*$ and $E_n$ -/

/-- Definite-integral representation of the Stirling-reduced Bell asymptotic form $E_n^*$:
for every $n \in \mathbb{N}$,
$E_n^* = \frac{\exp(\int_0^n W_0(x)\,dx)}{\sqrt{1 + W_0(n)}}$. -/
theorem bellAsympEStar_eq_exp_integral_div (n : ℕ) :
    bellAsympEStar n =
      Real.exp (∫ x in (0 : ℝ)..(n : ℝ), Real.lambertW x) /
        Real.sqrt (1 + Real.lambertW (n : ℝ)) := by
  rw [bellAsympEStar_def, integral_lambertW (Nat.cast_nonneg n)]
  congr 2
  ring

/-- Definite-integral representation of the saddle-point Bell asymptotic form $E_n$:
for every $n \in \mathbb{N}$,
$E_n = \frac{n! \exp(\int_0^{n+1} W_0(x)\,dx - (n+1)(\ln(n+1) - 1) - \frac{1}{2} W_0(n+1))}
{\sqrt{2\pi (1 + 1 / W_0(n+1))}}$. -/
theorem bellAsympE_eq_factorial_mul_exp_integral_div (n : ℕ) :
    bellAsympE n =
      (n.factorial : ℝ) *
          Real.exp ((∫ x in (0 : ℝ)..((n : ℝ) + 1), Real.lambertW x) -
            ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - 1) -
            1 / 2 * Real.lambertW ((n : ℝ) + 1)) /
        Real.sqrt (2 * Real.pi * (1 + 1 / Real.lambertW ((n : ℝ) + 1))) := by
  have hx_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [bellAsympE_def, integral_lambertW hx_pos.le]
  set x : ℝ := (n : ℝ) + 1
  set R : ℝ := lambertW x
  have hx_ge : -exp (-1) ≤ x := by linarith [exp_pos (-1)]
  have hR_pos : 0 < R := lambertW_pos hx_pos
  have hmul : R * exp R = x := lambertW_mul_exp hx_ge
  have hlog : log x = R + log R := (lambertW_add_log_eq_log hx_pos).symm
  have hexp_eq :
      exp ((exp R + x * R - x - 1) - x * (log x - 1) - 1 / 2 * R) =
        exp (exp R - 1) / (R ^ n * (R * exp (R / 2))) := by
    have hlin : (exp R + x * R - x - 1) - x * (log x - 1) - 1 / 2 * R =
        (exp R - 1) - ((n : ℝ) * log R + (log R + R / 2)) := by
      rw [hlog]
      dsimp only [x]
      ring
    have hpow_n : exp ((n : ℝ) * log R) = R ^ n := by
      rw [show (n : ℝ) * log R = (n : ℕ) * log R by rfl, exp_nat_mul, exp_log hR_pos]
    rw [hlin, exp_sub, exp_add, exp_add, hpow_n, exp_log hR_pos]
  have hrad_eq :
      R * exp (R / 2) * sqrt (2 * Real.pi * (1 + 1 / R)) =
        sqrt (2 * Real.pi * x * (R + 1)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hexp2 : exp (R / 2) ^ 2 = exp R := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    have h1R : 1 + 1 / R = (R + 1) / R := by field_simp [hR_pos.ne']
    rw [mul_pow, mul_pow, hexp2, sq_sqrt (by positivity), sq_sqrt (by positivity), h1R]
    calc
      R ^ 2 * exp R * (2 * Real.pi * ((R + 1) / R))
          = 2 * Real.pi * (R * exp R) * (R + 1) := by field_simp [hR_pos.ne']
      _ = 2 * Real.pi * x * (R + 1) := by rw [hmul]
  rw [hexp_eq, mul_div_assoc', div_div, mul_assoc (R ^ n), hrad_eq]

/-! ### Private analytic and integral helpers -/

private lemma integral_sub_right_unit (a c : ℝ) :
    (∫ t in a..(a + 1), c * (a + 1 - t)) = c / 2 := by
  let F : ℝ → ℝ := fun t ↦ -c * (t - (a + 1)) ^ 2 / 2
  have hderiv : ∀ t ∈ uIcc a (a + 1), HasDerivAt F (c * (a + 1 - t)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ u - (a + 1)) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (a + 1)
    exact (((h1.pow 2).const_mul (-c)).div_const 2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ c * (a + 1 - t)) volume a (a + 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ c * (a + 1 - t)).intervalIntegrable a (a + 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

private lemma integral_sub_left_half (a c : ℝ) :
    (∫ t in a..(a + 1 / 2), c * (t - a)) = c / 8 := by
  let F : ℝ → ℝ := fun t ↦ c * (t - a) ^ 2 / 2
  have hderiv : ∀ t ∈ uIcc a (a + 1 / 2), HasDerivAt F (c * (t - a)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ u - a) 1 t := by
      simpa using (hasDerivAt_id t).sub_const a
    exact (((h1.pow 2).const_mul c).div_const 2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ c * (t - a)) volume a (a + 1 / 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ c * (t - a)).intervalIntegrable a (a + 1 / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

private lemma half_add_le_integral_lambertW {a : ℝ} (ha : 0 ≤ a) :
    (lambertW a + lambertW (a + 1)) / 2 ≤ ∫ t in a..(a + 1), lambertW t := by
  have hneg : -exp (-1) ≤ 0 := (neg_lt_zero.mpr (exp_pos (-1))).le
  have ha_mem : a ∈ Ici (-exp (-1)) := hneg.trans ha
  have ha1_mem : a + 1 ∈ Ici (-exp (-1)) := hneg.trans (by linarith)
  set d : ℝ := lambertW (a + 1) - lambertW a
  let L : ℝ → ℝ := fun t ↦ lambertW (a + 1) + (-d) * (a + 1 - t)
  have hL_le : ∀ t ∈ Icc a (a + 1), L t ≤ lambertW t := by
    intro t ht
    have hu : 0 ≤ a + 1 - t := by linarith [ht.2]
    have hv : 0 ≤ t - a := by linarith [ht.1]
    have huv : (a + 1 - t) + (t - a) = 1 := by ring
    have hconc := concaveOn_lambertW.2 ha_mem ha1_mem hu hv huv
    have hpt : (a + 1 - t) • a + (t - a) • (a + 1) = t := by
      simp only [smul_eq_mul]
      ring
    rw [hpt] at hconc
    simp only [smul_eq_mul] at hconc
    have hlin : L t = (a + 1 - t) * lambertW a + (t - a) * lambertW (a + 1) := by
      dsimp only [L, d]
      ring
    exact hlin.trans_le hconc
  have hintL : IntervalIntegrable L volume a (a + 1) :=
    (by fun_prop : Continuous L).intervalIntegrable a (a + 1)
  have hintW : IntervalIntegrable lambertW volume a (a + 1) :=
    intervalIntegrable_lambertW ha_mem ha1_mem
  have hmono := intervalIntegral.integral_mono_on (by linarith) hintL hintW hL_le
  have hintL_eval : (∫ t in a..(a + 1), L t) = (lambertW a + lambertW (a + 1)) / 2 := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ lambertW (a + 1)) volume a (a + 1) :=
      continuous_const.intervalIntegrable a (a + 1)
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (-d) * (a + 1 - t)) volume a (a + 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ (-d) * (a + 1 - t)).intervalIntegrable a (a + 1)
    change (∫ t in a..(a + 1), (lambertW (a + 1) + (-d) * (a + 1 - t))) = _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      integral_sub_right_unit a (-d)]
    simp only [smul_eq_mul]
    dsimp only [d]
    ring
  linarith

private lemma integral_lambertW_sub_le_neg_half_deriv {a : ℝ} (ha : 0 < a) :
    (∫ t in a..(a + 1), lambertW t) - lambertW (a + 1) ≤ -deriv lambertW (a + 1) / 2 := by
  have hneg : -exp (-1) < 0 := neg_lt_zero.mpr (exp_pos (-1))
  have ha_gt : -exp (-1) < a := hneg.trans ha
  have ha1_gt : -exp (-1) < a + 1 := by linarith
  set m : ℝ := deriv lambertW (a + 1)
  let g : ℝ → ℝ := fun t ↦ lambertW t - m * (t - (a + 1))
  have hg_deriv : ∀ t : ℝ, -exp (-1) < t → HasDerivAt g (deriv lambertW t - m) t := by
    intro t ht
    have hW : HasDerivAt lambertW (deriv lambertW t) t := (hasDerivAt_lambertW ht).deriv ▸
      hasDerivAt_lambertW ht
    have hlin : HasDerivAt (fun u : ℝ ↦ m * (u - (a + 1))) m t := by
      simpa using ((hasDerivAt_id t).sub_const (a + 1)).const_mul m
    exact hW.sub hlin
  have hg_mono : MonotoneOn g (Icc a (a + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a (a + 1)) ?_ ?_ ?_
    · intro t ht
      exact (hg_deriv t (ha_gt.trans_le ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t (ha_gt.trans ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg_deriv t (ha_gt.trans ht.1)).deriv]
      have hanti : m ≤ deriv lambertW t :=
        strictAntiOn_deriv_lambertW.antitoneOn (ha_gt.trans ht.1) ha1_gt ht.2.le
      linarith
  let U : ℝ → ℝ := fun t ↦ lambertW (a + 1) + (-m) * (a + 1 - t)
  have hle_U : ∀ t ∈ Icc a (a + 1), lambertW t ≤ U t := by
    intro t ht
    have hgm : g t ≤ g (a + 1) := hg_mono ht ⟨by linarith, le_rfl⟩ ht.2
    dsimp only [g, U] at hgm ⊢
    linarith
  have hintW : IntervalIntegrable lambertW volume a (a + 1) :=
    intervalIntegrable_lambertW ha_gt.le ha1_gt.le
  have hintU : IntervalIntegrable U volume a (a + 1) :=
    (by fun_prop : Continuous U).intervalIntegrable a (a + 1)
  have hmono := intervalIntegral.integral_mono_on (by linarith) hintW hintU hle_U
  have hintU_eval : (∫ t in a..(a + 1), U t) = lambertW (a + 1) - m / 2 := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ lambertW (a + 1)) volume a (a + 1) :=
      continuous_const.intervalIntegrable a (a + 1)
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (-m) * (a + 1 - t)) volume a (a + 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ (-m) * (a + 1 - t)).intervalIntegrable a (a + 1)
    change (∫ t in a..(a + 1), (lambertW (a + 1) + (-m) * (a + 1 - t))) = _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      integral_sub_right_unit a (-m)]
    simp only [smul_eq_mul]
    ring
  linarith

private lemma integral_lambertW_sub_half_add_le {a : ℝ} (ha : 0 < a) :
    (∫ t in a..(a + 1), lambertW t) - (lambertW a + lambertW (a + 1)) / 2 ≤
      deriv lambertW a / 8 := by
  have hneg : -exp (-1) ≤ 0 := (neg_lt_zero.mpr (exp_pos (-1))).le
  have ha_mem : a ∈ Ici (-exp (-1)) := hneg.trans ha.le
  have ha_mid_mem : a + 1 / 2 ∈ Ici (-exp (-1)) := hneg.trans (by linarith)
  have ha1_mem : a + 1 ∈ Ici (-exp (-1)) := hneg.trans (by linarith)
  have hint1 : IntervalIntegrable lambertW volume a (a + 1 / 2) :=
    intervalIntegrable_lambertW ha_mem ha_mid_mem
  have hint2 : IntervalIntegrable lambertW volume (a + 1 / 2) (a + 1) :=
    intervalIntegrable_lambertW ha_mid_mem ha1_mem
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  set m : ℝ := deriv lambertW a
  let U1 : ℝ → ℝ := fun t ↦ lambertW a + m * (t - a)
  have hle1 : ∀ t ∈ Icc a (a + 1 / 2), lambertW t ≤ U1 t := by
    intro t ht
    have hsub := lambertW_sub_le_deriv_mul ha ht.1
    dsimp only [U1, m]
    linarith
  have hintU1 : IntervalIntegrable U1 volume a (a + 1 / 2) :=
    (by fun_prop : Continuous U1).intervalIntegrable a (a + 1 / 2)
  have hbound1 := intervalIntegral.integral_mono_on (by linarith) hint1 hintU1 hle1
  have heval1 : (∫ t in a..(a + 1 / 2), U1 t) = lambertW a / 2 + m / 8 := by
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ lambertW a) volume a (a + 1 / 2) :=
      continuous_const.intervalIntegrable a (a + 1 / 2)
    have hc2 : IntervalIntegrable (fun t : ℝ ↦ m * (t - a)) volume a (a + 1 / 2) :=
      (by fun_prop : Continuous fun t : ℝ ↦ m * (t - a)).intervalIntegrable a (a + 1 / 2)
    change (∫ t in a..(a + 1 / 2), (lambertW a + m * (t - a))) = _
    rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const,
      integral_sub_left_half a m]
    simp only [smul_eq_mul]
    ring
  have hle2 : ∀ t ∈ Icc (a + 1 / 2) (a + 1), lambertW t ≤ lambertW (a + 1) := by
    intro t ht
    exact lambertW_monoOn (ha_mem.trans (by linarith [ht.1])) ha1_mem ht.2
  have hbound2 := intervalIntegral.integral_mono_on (by linarith) hint2
    (continuous_const.intervalIntegrable (a + 1 / 2) (a + 1)) hle2
  rw [intervalIntegral.integral_const] at hbound2
  simp only [smul_eq_mul] at hbound2
  linarith

private lemma lambertW_add_one_sub_le_div_mul {x : ℝ} (hx : 0 < x) :
    lambertW (x + 1) - lambertW x ≤ lambertW x / (x * (1 + lambertW x)) := by
  have hx_gt : -exp (-1) < x := (neg_lt_zero.mpr (exp_pos (-1))).trans hx
  calc
    lambertW (x + 1) - lambertW x ≤ deriv lambertW x * ((x + 1) - x) :=
      lambertW_sub_le_deriv_mul hx (by linarith)
    _ = lambertW x / (x * (1 + lambertW x)) := by
      rw [(hasDerivAt_lambertW_of_ne_zero hx_gt hx.ne').deriv]
      ring

private lemma two_mul_div_two_add_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ log (1 + u) := by
  let f : ℝ → ℝ := fun t ↦ log (1 + t) - 2 * t / (2 + t)
  have hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < 2 + t := by linarith
    have hd_log : HasDerivAt (fun s : ℝ ↦ log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1.ne'
    have hd_num : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd_den : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (2 : ℝ)
    have hd_rat : HasDerivAt (fun s : ℝ ↦ 2 * s / (2 + s))
        ((2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2) t :=
      hd_num.div hd_den h2.ne'
    refine (hd_log.sub hd_rat).congr_deriv ?_
    field_simp [h1.ne', h2.ne']
    ring
  have hf_mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      exact (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hf_deriv t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hf_deriv t ht.le).deriv]
      have ht_nn : 0 ≤ t := ht.le
      positivity
  have hf0 : f 0 ≤ f u := hf_mono self_mem_Ici hu hu
  dsimp only [f] at hf0
  simp only [add_zero, log_one, mul_zero, zero_div, sub_zero] at hf0
  linarith

private lemma factorial_le_stirling_mul_exp {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤
      sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / exp 1) ^ m * exp (1 / (12 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : ℕ → ℝ := fun k ↦ log (Stirling.stirlingSeq (m + k))
  let g : ℕ → ℝ := fun k ↦ 1 / (12 * ((m : ℝ) + (k : ℝ)))
  have hstep : ∀ k : ℕ, f k - f (k + 1) ≤ g k - g (k + 1) := by
    intro k
    have hs := Stirling.log_stirlingSeq_sdiff_le (m + k)
    have hmk_pos : (0 : ℝ) < (m : ℝ) + (k : ℝ) := by positivity
    have hmk1_pos : (0 : ℝ) < (m : ℝ) + (k : ℝ) + 1 := by positivity
    have hgeq : 1 / (12 * ((m + k : ℕ) : ℝ) * (((m + k : ℕ) : ℝ) + 1)) = g k - g (k + 1) := by
      dsimp only [g]
      push_cast
      field_simp [hmk_pos.ne', hmk1_pos.ne']
      ring
    simpa only [f, Nat.add_assoc, hgeq] using hs
  have hbound : ∀ N : ℕ, f 0 - f N ≤ 1 / (12 * (m : ℝ)) := by
    intro N
    have hsum : ∑ k ∈ Finset.range N, (f k - f (k + 1)) ≤
        ∑ k ∈ Finset.range N, (g k - g (k + 1)) :=
      Finset.sum_le_sum fun k _ ↦ hstep k
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    have hgN : 0 ≤ g N := by
      dsimp only [g]
      positivity
    have hg0 : g 0 = 1 / (12 * (m : ℝ)) := by simp only [g, Nat.cast_zero, add_zero]
    linarith
  have htend_seq : Tendsto (fun N : ℕ ↦ Stirling.stirlingSeq (m + N)) atTop (𝓝 (sqrt Real.pi)) :=
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat m)).congr fun N ↦ by
      simp only [Function.comp_apply, Nat.add_comm]
  have hpi_sqrt_pos : 0 < sqrt Real.pi := sqrt_pos.mpr Real.pi_pos
  have htend_f : Tendsto f atTop (𝓝 (log (sqrt Real.pi))) :=
    htend_seq.log hpi_sqrt_pos.ne'
  have hlim_le : f 0 - log (sqrt Real.pi) ≤ 1 / (12 * (m : ℝ)) :=
    le_of_tendsto (tendsto_const_nhds.sub htend_f) (Eventually.of_forall hbound)
  have hseq_pos : 0 < Stirling.stirlingSeq m := by
    rw [← Nat.sub_add_cancel hm]
    exact Stirling.stirlingSeq'_pos (m - 1)
  have hf0_eq : f 0 = log (Stirling.stirlingSeq m) := by simp only [f, add_zero]
  have hexp := exp_le_exp.mpr (show log (Stirling.stirlingSeq m) ≤
    log (sqrt Real.pi) + 1 / (12 * (m : ℝ)) by linarith)
  rw [exp_log hseq_pos, exp_add, exp_log hpi_sqrt_pos] at hexp
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hexp
  have hsqrt_eq : sqrt (2 * Real.pi * (m : ℝ)) = sqrt Real.pi * sqrt (2 * (m : ℝ)) := by
    rw [← sqrt_mul Real.pi_pos.le]
    ring_nf
  rw [hsqrt_eq]
  linarith

/-! ### Comparison between $E_n$ and $E_n^*$ -/

private lemma bellAsympE_div_bellAsympEStar_eq (n : ℕ) :
    bellAsympE n / bellAsympEStar n =
      (((n + 1).factorial : ℝ) /
          (sqrt (2 * Real.pi * ((n : ℝ) + 1)) * (((n : ℝ) + 1) / exp 1) ^ (n + 1))) *
        sqrt ((1 + lambertW (n : ℝ)) / (1 + lambertW ((n : ℝ) + 1))) *
        exp ((∫ x in (n : ℝ)..((n : ℝ) + 1), lambertW x) - lambertW ((n : ℝ) + 1)) := by
  rw [bellAsympE_def, bellAsympEStar_eq_exp_integral_div]
  have hneg : -exp (-1) ≤ 0 := (neg_lt_zero.mpr (exp_pos (-1))).le
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hx_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hint0 : IntervalIntegrable lambertW volume 0 (n : ℝ) :=
    intervalIntegrable_lambertW hneg (hneg.trans hn_nn)
  have hint1 : IntervalIntegrable lambertW volume (n : ℝ) ((n : ℝ) + 1) :=
    intervalIntegrable_lambertW (hneg.trans hn_nn) (hneg.trans hx_pos.le)
  have hint_sum :
      (∫ x in (0 : ℝ)..(n : ℝ), lambertW x) + (∫ x in (n : ℝ)..((n : ℝ) + 1), lambertW x) =
        exp (lambertW ((n : ℝ) + 1)) + ((n : ℝ) + 1) * lambertW ((n : ℝ) + 1) -
          ((n : ℝ) + 1) - 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint0 hint1,
      integral_lambertW hx_pos.le]
  set x : ℝ := (n : ℝ) + 1
  set R : ℝ := lambertW x
  set w : ℝ := lambertW (n : ℝ)
  set I0 : ℝ := ∫ t in (0 : ℝ)..(n : ℝ), lambertW t
  set I1 : ℝ := ∫ t in (n : ℝ)..x, lambertW t
  have hR_pos : 0 < R := lambertW_pos hx_pos
  have hw_nn : 0 ≤ w := lambertW_nonneg hn_nn
  have hmul : R * exp R = x := lambertW_mul_exp (hneg.trans hx_pos.le)
  have hexp_I : exp I0 * exp (I1 - R) * exp x = exp (exp R - 1) * exp ((n : ℝ) * R) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    have hsum : I0 + I1 = exp R + x * R - x - 1 := hint_sum
    dsimp only [x] at hsum ⊢
    linarith
  have hpow_R : R ^ n * exp ((n : ℝ) * R) = x ^ n := by
    have hexp_n : exp ((n : ℝ) * R) = exp R ^ n := by
      rw [← exp_nat_mul]
    rw [hexp_n, ← mul_pow, hmul]
  have hpow_x : (x / exp 1) ^ (n + 1) = x * x ^ n / exp x := by
    have hexp_x : exp 1 ^ (n + 1) = exp x := by
      rw [← exp_nat_mul]
      congr 1
      dsimp only [x]
      push_cast
      ring
    rw [div_pow, pow_succ', hexp_x]
  have hfac : ((n + 1).factorial : ℝ) = x * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    dsimp only [x]
    push_cast
    ring
  have hsqrt_prod : sqrt (2 * Real.pi * x * (R + 1)) = sqrt (2 * Real.pi * x) * sqrt (1 + R) := by
    rw [sqrt_mul (by positivity), add_comm R 1]
  have hsqrt_div : sqrt ((1 + w) / (1 + R)) = sqrt (1 + w) / sqrt (1 + R) :=
    sqrt_div (by linarith) (1 + R)
  have hrad_x : 0 < sqrt (2 * Real.pi * x) := sqrt_pos.mpr (by positivity)
  have hrad_R : 0 < sqrt (1 + R) := sqrt_pos.mpr (by linarith)
  have hrad_w : 0 < sqrt (1 + w) := sqrt_pos.mpr (by linarith)
  rw [hfac, hpow_x, hsqrt_prod, hsqrt_div]
  field_simp [hR_pos.ne', hrad_x.ne', hrad_R.ne', hrad_w.ne', (exp_pos I0).ne',
    hx_pos.ne', (exp_pos x).ne']
  calc
    exp (exp R - 1) * x ^ n = exp (exp R - 1) * (R ^ n * exp ((n : ℝ) * R)) := by rw [hpow_R]
    _ = (exp I0 * exp (I1 - R) * exp x) * R ^ n := by
      linear_combination -R ^ n * hexp_I
    _ = R ^ n * exp I0 * exp x * exp (I1 - R) := by ring

/-- Lower comparison bound between the Bell asymptotic forms $E_n$ and $E_n^*$:
for every $n \ge 1$, $(1 - \frac{1}{2n}) E_n^* \le E_n$. -/
theorem one_sub_inv_two_mul_bellAsympEStar_le_bellAsympE {n : ℕ} (hn : 1 ≤ n) :
    (1 - 1 / (2 * (n : ℝ))) * bellAsympEStar n ≤ bellAsympE n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEStar_pos : 0 < bellAsympEStar n := bellAsympEStar_pos n
  rw [← le_div_iff₀ hEStar_pos, bellAsympE_div_bellAsympEStar_eq]
  set x : ℝ := (n : ℝ) + 1
  set R : ℝ := lambertW x
  set w : ℝ := lambertW (n : ℝ)
  set d : ℝ := R - w
  have hneg : -exp (-1) ≤ 0 := (neg_lt_zero.mpr (exp_pos (-1))).le
  have hw_pos : 0 < w := lambertW_pos hn_pos
  have hd_nn : 0 ≤ d := sub_nonneg.mpr
    (lambertW_monoOn (hneg.trans hn_pos.le) (hneg.trans (by positivity)) (by linarith))
  have hS_ge_one :
      1 ≤ ((n + 1).factorial : ℝ) /
        (sqrt (2 * Real.pi * x) * (x / exp 1) ^ (n + 1)) := by
    have hst := Stirling.le_factorial_stirling (n + 1)
    have hcast : ((n + 1 : ℕ) : ℝ) = x := by
      dsimp only [x]
      push_cast
      rfl
    rw [hcast] at hst
    rwa [one_le_div (by positivity)]
  have hrad_ge : exp (-d / (2 * (1 + w))) ≤ sqrt ((1 + w) / (1 + R)) := by
    have h1w : 0 < 1 + w := by linarith
    have h1R : 0 < 1 + R := by linarith
    rw [← sq_le_sq₀ (exp_nonneg _) (sqrt_nonneg _), sq_sqrt (by positivity)]
    have hexp_sq : exp (-d / (2 * (1 + w))) ^ 2 = exp (-(d / (1 + w))) := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      field_simp [h1w.ne']
    rw [hexp_sq, exp_neg, inv_eq_one_div]
    have hratio : (1 + R) / (1 + w) = 1 + d / (1 + w) := by
      dsimp only [d]
      field_simp [h1w.ne']
      ring
    have hle_exp : (1 + R) / (1 + w) ≤ exp (d / (1 + w)) := by
      rw [hratio]
      linarith [add_one_le_exp (d / (1 + w))]
    have hinv := one_div_le_one_div_of_le (by positivity) hle_exp
    simpa only [one_div_div] using hinv
  have hint_ge : -d / 2 ≤ (∫ t in (n : ℝ)..x, lambertW t) - R := by
    have htrap := half_add_le_integral_lambertW hn_pos.le
    dsimp only [x, R, w, d] at htrap ⊢
    linarith
  have hd_le : d ≤ w / ((n : ℝ) * (1 + w)) := lambertW_add_one_sub_le_div_mul hn_pos
  have hexp_arg_ge : -1 / (2 * (n : ℝ)) ≤ -d * (2 + w) / (2 * (1 + w)) := by
    have h1w : 0 < 1 + w := by linarith
    have hmul_le : d * (2 + w) / (2 * (1 + w)) ≤
        (w / ((n : ℝ) * (1 + w))) * (2 + w) / (2 * (1 + w)) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd_le (by positivity)) (by positivity)
    have hsimp : (w / ((n : ℝ) * (1 + w))) * (2 + w) / (2 * (1 + w)) =
        w * (2 + w) / (2 * (n : ℝ) * (1 + w) ^ 2) := by
      field_simp [hn_pos.ne', h1w.ne']
    have hlt_half : w * (2 + w) / (2 * (n : ℝ) * (1 + w) ^ 2) < 1 / (2 * (n : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpoly : w * (2 + w) < (1 + w) ^ 2 := by nlinarith
      nlinarith
    have hcomb : d * (2 + w) / (2 * (1 + w)) < 1 / (2 * (n : ℝ)) :=
      (hmul_le.trans_eq hsimp).trans_lt hlt_half
    have hneg1 : -1 / (2 * (n : ℝ)) = -(1 / (2 * (n : ℝ))) := neg_div _ _
    have hneg2 : -d * (2 + w) / (2 * (1 + w)) = -(d * (2 + w) / (2 * (1 + w))) := by ring
    linarith
  calc
    1 - 1 / (2 * (n : ℝ)) ≤ exp (-1 / (2 * (n : ℝ))) := by
      have hneg1 : -1 / (2 * (n : ℝ)) = -(1 / (2 * (n : ℝ))) := neg_div _ _
      linarith [add_one_le_exp (-1 / (2 * (n : ℝ)))]
    _ ≤ exp (-d * (2 + w) / (2 * (1 + w))) := exp_le_exp.mpr hexp_arg_ge
    _ = 1 * exp (-d / (2 * (1 + w))) * exp (-d / 2) := by
      rw [one_mul, ← exp_add]
      congr 1
      have h1w : (1 + w) ≠ 0 := by linarith
      field_simp [h1w]
      ring
    _ ≤ (((n + 1).factorial : ℝ) / (sqrt (2 * Real.pi * x) * (x / exp 1) ^ (n + 1))) *
          sqrt ((1 + w) / (1 + R)) *
          exp ((∫ t in (n : ℝ)..x, lambertW t) - R) := by
      refine mul_le_mul (mul_le_mul hS_ge_one hrad_ge (exp_nonneg _) (by positivity))
        (exp_le_exp.mpr hint_ge) (exp_nonneg _) (by positivity)

/-- Upper comparison bound between the Bell asymptotic forms $E_n$ and $E_n^*$:
for every $n \ge 1$, $E_n \le E_n^*$. -/
theorem bellAsympE_le_bellAsympEStar {n : ℕ} (hn : 1 ≤ n) :
    bellAsympE n ≤ bellAsympEStar n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEStar_pos : 0 < bellAsympEStar n := bellAsympEStar_pos n
  rw [← div_le_one hEStar_pos, bellAsympE_div_bellAsympEStar_eq]
  set x : ℝ := (n : ℝ) + 1
  set R : ℝ := lambertW x
  set w : ℝ := lambertW (n : ℝ)
  have hneg : -exp (-1) < 0 := neg_lt_zero.mpr (exp_pos (-1))
  have hx_pos : 0 < x := by linarith
  have hx_gt : -exp (-1) < x := hneg.trans hx_pos
  have hw_nn : 0 ≤ w := lambertW_nonneg hn_pos.le
  have h1_lt_x : 1 < x := by
    dsimp only [x]
    linarith
  have hR_gt_half : (1 / 2 : ℝ) < R :=
    one_half_lt_lambertW_one.trans
      (lambertW_strictMonoOn (hneg.le.trans zero_le_one) hx_gt.le h1_lt_x)
  have hS_le :
      ((n + 1).factorial : ℝ) / (sqrt (2 * Real.pi * x) * (x / exp 1) ^ (n + 1)) ≤
        exp (1 / (12 * x)) := by
    have hrob := factorial_le_stirling_mul_exp (m := n + 1) (by omega)
    have hcast : ((n + 1 : ℕ) : ℝ) = x := by
      dsimp only [x]
      push_cast
      rfl
    rw [hcast] at hrob
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hrad_le_one : sqrt ((1 + w) / (1 + R)) ≤ 1 := by
    have hw_le_R : w ≤ R :=
      lambertW_monoOn (hneg.le.trans hn_pos.le) hx_gt.le (by dsimp only [x]; linarith)
    rw [sqrt_le_one, div_le_one (by linarith)]
    linarith
  have hderiv_gt : 1 / (3 * x) < deriv lambertW x := by
    rw [(hasDerivAt_lambertW_of_ne_zero hx_gt hx_pos.ne').deriv]
    change 1 / (3 * x) < R / (x * (1 + R))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hint_le : (∫ t in (n : ℝ)..x, lambertW t) - R ≤ -1 / (6 * x) := by
    have h1 := integral_lambertW_sub_le_neg_half_deriv hn_pos
    change (∫ t in (n : ℝ)..x, lambertW t) - R ≤ -deriv lambertW x / 2 at h1
    have hneg1 : -deriv lambertW x / 2 = -(deriv lambertW x / 2) := neg_div _ _
    have hneg2 : -1 / (6 * x) = -(1 / (3 * x)) / 2 := by
      field_simp [hx_pos.ne']
      ring
    linarith
  calc
    (((n + 1).factorial : ℝ) / (sqrt (2 * Real.pi * x) * (x / exp 1) ^ (n + 1))) *
        sqrt ((1 + w) / (1 + R)) *
        exp ((∫ t in (n : ℝ)..x, lambertW t) - R)
        ≤ exp (1 / (12 * x)) * 1 * exp (-1 / (6 * x)) := by
      refine mul_le_mul (mul_le_mul hS_le hrad_le_one (sqrt_nonneg _) (exp_nonneg _))
        (exp_le_exp.mpr hint_le) (exp_nonneg _) (by positivity)
    _ = exp (-1 / (12 * x)) := by
      rw [mul_one, ← exp_add]
      congr 1
      field_simp [hx_pos.ne']
      ring
    _ ≤ 1 := exp_le_one_iff.mpr (by
      rw [neg_div]
      exact neg_nonpos.mpr (by positivity))

/-- Two-sided comparison bounds between the Bell asymptotic forms $E_n$ and $E_n^*$:
for every $n \ge 1$, $(1 - \frac{1}{2n}) E_n^* \le E_n \le E_n^*$. -/
theorem bellAsympE_bounds_bellAsympEStar {n : ℕ} (hn : 1 ≤ n) :
    (1 - 1 / (2 * (n : ℝ))) * bellAsympEStar n ≤ bellAsympE n ∧
      bellAsympE n ≤ bellAsympEStar n :=
  ⟨one_sub_inv_two_mul_bellAsympEStar_le_bellAsympE hn, bellAsympE_le_bellAsympEStar hn⟩

/-! ### Consecutive ratio bounds for $E_n / E_{n-1}$ -/

private lemma bellAsympE_div_pred_eq {n : ℕ} (hn : 1 ≤ n) :
    bellAsympE n / bellAsympE (n - 1) =
      exp (lambertW (n : ℝ)) *
        sqrt ((1 + 1 / lambertW (n : ℝ)) / (1 + 1 / lambertW ((n : ℝ) + 1))) *
        exp (((∫ x in (n : ℝ)..((n : ℝ) + 1), lambertW x) -
            (lambertW (n : ℝ) + lambertW ((n : ℝ) + 1)) / 2) +
          (1 - ((n : ℝ) + 1) * log (1 + 1 / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hneg : -exp (-1) ≤ 0 := (neg_lt_zero.mpr (exp_pos (-1))).le
  rw [bellAsympE_eq_factorial_mul_exp_integral_div n,
    bellAsympE_eq_factorial_mul_exp_integral_div (n - 1)]
  have hpred_add : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  rw [hpred_add]
  have hfac : (n.factorial : ℝ) = exp (log (n : ℝ)) * ((n - 1).factorial : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.factorial_succ]
    rw [exp_log hn_pos]
    push_cast
    linear_combination ((n - 1).factorial : ℝ) * hpred_add
  have hint0 : IntervalIntegrable lambertW volume 0 (n : ℝ) :=
    intervalIntegrable_lambertW hneg (hneg.trans hn_pos.le)
  have hint1 : IntervalIntegrable lambertW volume (n : ℝ) ((n : ℝ) + 1) :=
    intervalIntegrable_lambertW (hneg.trans hn_pos.le) (hneg.trans hx_pos.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint1]
  have hlog_step : log (1 + 1 / (n : ℝ)) = log ((n : ℝ) + 1) - log (n : ℝ) := by
    rw [show 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) by field_simp [hn_pos.ne'],
      log_div hx_pos.ne' hn_pos.ne']
  set w0 : ℝ := lambertW (n : ℝ)
  set w1 : ℝ := lambertW ((n : ℝ) + 1)
  set I0 : ℝ := ∫ x in (0 : ℝ)..(n : ℝ), lambertW x
  set I1 : ℝ := ∫ x in (n : ℝ)..((n : ℝ) + 1), lambertW x
  have hw0_pos : 0 < w0 := lambertW_pos hn_pos
  have hw1_pos : 0 < w1 := lambertW_pos hx_pos
  have hrad0 : 0 < sqrt (2 * Real.pi * (1 + 1 / w0)) := sqrt_pos.mpr (by positivity)
  have hrad1 : 0 < sqrt (2 * Real.pi * (1 + 1 / w1)) := sqrt_pos.mpr (by positivity)
  have hrad_ratio :
      sqrt ((1 + 1 / w0) / (1 + 1 / w1)) =
        sqrt (2 * Real.pi * (1 + 1 / w0)) / sqrt (2 * Real.pi * (1 + 1 / w1)) := by
    rw [← sqrt_div (by positivity), mul_div_mul_left _ _ (by positivity)]
  have hfac_pred : (((n - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  rw [hfac, hlog_step, hrad_ratio]
  set E_num : ℝ :=
    (I0 + I1) - ((n : ℝ) + 1) * (log ((n : ℝ) + 1) - 1) - 1 / 2 * w1
  set E_den : ℝ := I0 - (n : ℝ) * (log (n : ℝ) - 1) - 1 / 2 * w0
  set E_rem : ℝ :=
    (I1 - (w0 + w1) / 2) + (1 - ((n : ℝ) + 1) * (log ((n : ℝ) + 1) - log (n : ℝ)))
  have hexp_rel : exp (log (n : ℝ)) * exp E_num = exp w0 * exp E_rem * exp E_den := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    dsimp only [E_num, E_den, E_rem]
    ring
  field_simp [hrad0.ne', hrad1.ne', hfac_pred, (exp_pos E_den).ne']
  rw [hexp_rel]
  ring

/-- Lower bound on the consecutive ratio error $\frac{E_n}{E_{n-1}} - e^{W_0(n)}$:
for every $n \ge 1$, $-\frac{1}{W_0(n)} \le \frac{E_n}{E_{n-1}} - e^{W_0(n)}$. -/
theorem neg_inv_lambertW_le_bellAsympE_div_sub_exp {n : ℕ} (hn : 1 ≤ n) :
    -1 / Real.lambertW (n : ℝ) ≤
      bellAsympE n / bellAsympE (n - 1) - Real.exp (Real.lambertW (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hneg : -exp (-1) ≤ 0 := (neg_lt_zero.mpr (exp_pos (-1))).le
  rw [bellAsympE_div_pred_eq hn]
  set w0 : ℝ := lambertW (n : ℝ)
  set w1 : ℝ := lambertW ((n : ℝ) + 1)
  have hw0_pos : 0 < w0 := lambertW_pos hn_pos
  have hw1_pos : 0 < w1 := lambertW_pos hx_pos
  have hw0_le_w1 : w0 ≤ w1 :=
    lambertW_monoOn (hneg.trans hn_pos.le) (hneg.trans hx_pos.le) (by linarith)
  have hrad_ge_one : 1 ≤ sqrt ((1 + 1 / w0) / (1 + 1 / w1)) := by
    rw [one_le_sqrt, one_le_div (by positivity)]
    have hinv : 1 / w1 ≤ 1 / w0 := one_div_le_one_div_of_le hw0_pos hw0_le_w1
    linarith
  have htrap_nn :
      0 ≤ (∫ x in (n : ℝ)..((n : ℝ) + 1), lambertW x) - (w0 + w1) / 2 := by
    have h := half_add_le_integral_lambertW hn_pos.le
    dsimp only [w0, w1] at h ⊢
    linarith
  have hlog_ge : -1 / (n : ℝ) ≤ 1 - ((n : ℝ) + 1) * log (1 + 1 / (n : ℝ)) := by
    have hlog_le : log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) :=
      log_le_sub_one_of_pos (by positivity) |>.trans_eq (by ring)
    have hmul_le : ((n : ℝ) + 1) * log (1 + 1 / (n : ℝ)) ≤ 1 + 1 / (n : ℝ) := by
      calc
        ((n : ℝ) + 1) * log (1 + 1 / (n : ℝ)) ≤ ((n : ℝ) + 1) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le hx_pos.le
        _ = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    have hneg_n : -1 / (n : ℝ) = -(1 / (n : ℝ)) := neg_div _ _
    linarith
  set Δ : ℝ :=
    ((∫ x in (n : ℝ)..((n : ℝ) + 1), lambertW x) - (w0 + w1) / 2) +
      (1 - ((n : ℝ) + 1) * log (1 + 1 / (n : ℝ)))
  have hΔ_ge : -1 / (n : ℝ) ≤ Δ := by
    dsimp only [Δ]
    linarith
  have hneg_n : -1 / (n : ℝ) = -(1 / (n : ℝ)) := neg_div _ _
  have hexp_ge : 1 - 1 / (n : ℝ) ≤ sqrt ((1 + 1 / w0) / (1 + 1 / w1)) * exp Δ := by
    calc
      1 - 1 / (n : ℝ) ≤ exp (-1 / (n : ℝ)) := by linarith [add_one_le_exp (-1 / (n : ℝ))]
      _ ≤ exp Δ := exp_le_exp.mpr hΔ_ge
      _ = 1 * exp Δ := (one_mul _).symm
      _ ≤ sqrt ((1 + 1 / w0) / (1 + 1 / w1)) * exp Δ :=
        mul_le_mul_of_nonneg_right hrad_ge_one (exp_nonneg _)
  have hmul_w0 : w0 * exp w0 = (n : ℝ) := lambertW_mul_exp (hneg.trans hn_pos.le)
  have hinv_eq : -1 / w0 = exp w0 * (-1 / (n : ℝ)) := by
    field_simp [hw0_pos.ne', hn_pos.ne']
    linarith
  rw [hinv_eq]
  have hfactor :
      exp w0 * sqrt ((1 + 1 / w0) / (1 + 1 / w1)) * exp Δ - exp w0 =
        exp w0 * (sqrt ((1 + 1 / w0) / (1 + 1 / w1)) * exp Δ - 1) := by ring
  rw [hfactor]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_nonneg w0)

/-- Upper bound on the consecutive ratio error $\frac{E_n}{E_{n-1}} - e^{W_0(n)}$:
for every $n \ge 1$, $\frac{E_n}{E_{n-1}} - e^{W_0(n)} \le 0$. -/
theorem bellAsympE_div_sub_exp_le_zero {n : ℕ} (hn : 1 ≤ n) :
    bellAsympE n / bellAsympE (n - 1) - Real.exp (Real.lambertW (n : ℝ)) ≤ 0 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hneg : -exp (-1) < 0 := neg_lt_zero.mpr (exp_pos (-1))
  rw [bellAsympE_div_pred_eq hn]
  set w0 : ℝ := lambertW (n : ℝ)
  set w1 : ℝ := lambertW ((n : ℝ) + 1)
  have hw0_gt_half : (1 / 2 : ℝ) < w0 :=
    one_half_lt_lambertW_one.trans_le
      (lambertW_monoOn (hneg.le.trans zero_le_one) (hneg.le.trans hn_pos.le) hn1)
  have hw0_pos : 0 < w0 := by linarith
  have hw0_le_w1 : w0 ≤ w1 :=
    lambertW_monoOn (hneg.le.trans hn_pos.le) (hneg.le.trans hx_pos.le) (by linarith)
  have hw1_pos : 0 < w1 := hw0_pos.trans_le hw0_le_w1
  have hrad_sq_le :
      (1 + 1 / w0) / (1 + 1 / w1) ≤ exp (1 / ((n : ℝ) * (1 + w0) ^ 2)) := by
    have h1w0 : 0 < 1 + w0 := by linarith
    have h1w1 : 0 < 1 + w1 := by linarith
    have h1_div_w1 : 1 + 1 / w1 ≠ 0 := by positivity
    have hrew : (1 + 1 / w0) / (1 + 1 / w1) = 1 + (w1 - w0) / (w0 * (1 + w1)) := by
      field_simp [hw0_pos.ne', hw1_pos.ne', h1w1.ne', h1_div_w1]
      ring
    have hdiff_le : w1 - w0 ≤ w0 / ((n : ℝ) * (1 + w0)) :=
      lambertW_add_one_sub_le_div_mul hn_pos
    have hfrac_le : (w1 - w0) / (w0 * (1 + w1)) ≤ 1 / ((n : ℝ) * (1 + w0) ^ 2) := by
      calc
        (w1 - w0) / (w0 * (1 + w1))
            ≤ (w0 / ((n : ℝ) * (1 + w0))) / (w0 * (1 + w1)) :=
          div_le_div_of_nonneg_right hdiff_le (by positivity)
        _ = 1 / ((n : ℝ) * (1 + w0) * (1 + w1)) := by
          field_simp [hw0_pos.ne', hn_pos.ne', h1w0.ne', h1w1.ne']
        _ ≤ 1 / ((n : ℝ) * (1 + w0) ^ 2) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hrew]
    exact (add_le_add_right hfrac_le 1).trans (by
      linarith [add_one_le_exp (1 / ((n : ℝ) * (1 + w0) ^ 2))])
  have htrap_le :
      (∫ x in (n : ℝ)..((n : ℝ) + 1), lambertW x) - (w0 + w1) / 2 ≤
        w0 / (8 * (n : ℝ) * (1 + w0)) := by
    have h1 := integral_lambertW_sub_half_add_le hn_pos
    have hd : deriv lambertW (n : ℝ) = w0 / ((n : ℝ) * (1 + w0)) :=
      (hasDerivAt_lambertW_of_ne_zero (hneg.trans hn_pos) hn_pos.ne').deriv
    rw [hd] at h1
    dsimp only [w0, w1] at h1 ⊢
    calc
      (∫ x in (n : ℝ)..((n : ℝ) + 1), lambertW x) - (w0 + w1) / 2
          ≤ (w0 / ((n : ℝ) * (1 + w0))) / 8 := h1
      _ = w0 / (8 * (n : ℝ) * (1 + w0)) := by
        rw [div_div]
        congr 1
        ring
  have hlog_le : 1 - ((n : ℝ) + 1) * log (1 + 1 / (n : ℝ)) ≤ -1 / (2 * (n : ℝ) + 1) := by
    have hpade := two_mul_div_two_add_le_log_one_add (u := 1 / (n : ℝ)) (by positivity)
    have hpade_simp : 2 * (1 / (n : ℝ)) / (2 + 1 / (n : ℝ)) = 2 / (2 * (n : ℝ) + 1) := by
      have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn_pos.ne', h2n1]
    rw [hpade_simp] at hpade
    have hmul_ge : ((n : ℝ) + 1) * (2 / (2 * (n : ℝ) + 1)) ≤
        ((n : ℝ) + 1) * log (1 + 1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hpade hx_pos.le
    have h1_sub : 1 - ((n : ℝ) + 1) * (2 / (2 * (n : ℝ) + 1)) = -1 / (2 * (n : ℝ) + 1) := by
      have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h2n1]
      ring
    linarith
  set Δ : ℝ :=
    ((∫ x in (n : ℝ)..((n : ℝ) + 1), lambertW x) - (w0 + w1) / 2) +
      (1 - ((n : ℝ) + 1) * log (1 + 1 / (n : ℝ)))
  have htot_nonpos : 1 / ((n : ℝ) * (1 + w0) ^ 2) + 2 * Δ ≤ 0 := by
    have h1w0 : 0 < 1 + w0 := by linarith
    have hstep1 : 1 / ((n : ℝ) * (1 + w0) ^ 2) + 2 * Δ ≤
        (w0 ^ 2 + w0 + 4) / (4 * (n : ℝ) * (1 + w0) ^ 2) - 2 / (2 * (n : ℝ) + 1) := by
      have hlin : 1 / ((n : ℝ) * (1 + w0) ^ 2) +
          2 * (w0 / (8 * (n : ℝ) * (1 + w0)) + (-1 / (2 * (n : ℝ) + 1))) =
          (w0 ^ 2 + w0 + 4) / (4 * (n : ℝ) * (1 + w0) ^ 2) - 2 / (2 * (n : ℝ) + 1) := by
        have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn_pos.ne', h1w0.ne', h2n1]
        ring
      dsimp only [Δ]
      linarith
    have hrat_w0 : (w0 ^ 2 + w0 + 4) / (4 * (1 + w0) ^ 2) ≤ 19 / 36 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hid : 36 * (19 * (4 * (1 + w0) ^ 2) - 36 * (w0 ^ 2 + w0 + 4)) =
          144 * (2 * w0 - 1) * (5 * w0 + 17) := by ring
      have hpos : 0 < 144 * (2 * w0 - 1) * (5 * w0 + 17) :=
        mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
      linarith
    have hstep2 : (w0 ^ 2 + w0 + 4) / (4 * (n : ℝ) * (1 + w0) ^ 2) ≤ 19 / (36 * (n : ℝ)) := by
      have hrew1 : (w0 ^ 2 + w0 + 4) / (4 * (n : ℝ) * (1 + w0) ^ 2) =
          ((w0 ^ 2 + w0 + 4) / (4 * (1 + w0) ^ 2)) / (n : ℝ) := by
        rw [div_div]
        congr 1
        ring
      have hrew2 : 19 / (36 * (n : ℝ)) = (19 / 36 : ℝ) / (n : ℝ) := by
        rw [div_div]
      rw [hrew1, hrew2]
      exact div_le_div_of_nonneg_right hrat_w0 hn_pos.le
    have hstep3 : 19 / (36 * (n : ℝ)) - 2 / (2 * (n : ℝ) + 1) ≤ 0 := by
      have hdiff : 19 / (36 * (n : ℝ)) - 2 / (2 * (n : ℝ) + 1) =
          (19 - 34 * (n : ℝ)) / (36 * (n : ℝ) * (2 * (n : ℝ) + 1)) := by
        have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn_pos.ne', h2n1]
        ring
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have hprod_le_one : sqrt ((1 + 1 / w0) / (1 + 1 / w1)) * exp Δ ≤ 1 := by
    rw [← sq_le_sq₀ (by positivity) zero_le_one, one_pow, mul_pow, sq_sqrt (by positivity)]
    have hexp2 : exp Δ ^ 2 = exp (2 * Δ) := by
      rw [← exp_nat_mul]
      rfl
    rw [hexp2]
    calc
      (1 + 1 / w0) / (1 + 1 / w1) * exp (2 * Δ)
          ≤ exp (1 / ((n : ℝ) * (1 + w0) ^ 2)) * exp (2 * Δ) :=
        mul_le_mul_of_nonneg_right hrad_sq_le (exp_nonneg _)
      _ = exp (1 / ((n : ℝ) * (1 + w0) ^ 2) + 2 * Δ) := (exp_add _ _).symm
      _ ≤ 1 := exp_le_one_iff.mpr htot_nonpos
  have hfactor :
      exp w0 * sqrt ((1 + 1 / w0) / (1 + 1 / w1)) * exp Δ - exp w0 =
        exp w0 * (sqrt ((1 + 1 / w0) / (1 + 1 / w1)) * exp Δ - 1) := by ring
  rw [hfactor]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_nonneg w0) (by linarith)

/-- Two-sided bounds on the consecutive ratio error $\frac{E_n}{E_{n-1}} - e^{W_0(n)}$:
for every $n \ge 1$, $-\frac{1}{W_0(n)} \le \frac{E_n}{E_{n-1}} - e^{W_0(n)} \le 0$. -/
theorem bellAsympE_div_sub_exp_bounds {n : ℕ} (hn : 1 ≤ n) :
    -1 / Real.lambertW (n : ℝ) ≤
        bellAsympE n / bellAsympE (n - 1) - Real.exp (Real.lambertW (n : ℝ)) ∧
      bellAsympE n / bellAsympE (n - 1) - Real.exp (Real.lambertW (n : ℝ)) ≤ 0 :=
  ⟨neg_inv_lambertW_le_bellAsympE_div_sub_exp hn, bellAsympE_div_sub_exp_le_zero hn⟩

end Papers.arxiv_2408_14182
