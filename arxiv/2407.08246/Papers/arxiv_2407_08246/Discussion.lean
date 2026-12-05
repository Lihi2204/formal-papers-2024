module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, "Explicit estimates for the
   Stirling numbers of the second kind", arXiv:2407.08246v1, https://arxiv.org/abs/2407.08246v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2407_08246.Central
public import Papers.arxiv_2407_08246.NonCentral

import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Asymptotic Discussion and Regime Analysis for Stirling Numbers of the Second Kind

This module formalizes Section 5 ("Discussion") of José A. Adell's preprint *Explicit estimates
for the Stirling numbers of the second kind* (`arXiv:2407.08246`), establishing integral-comparison
enclosures for the saddle-point equation and partial variance, asymptotic order comparisons across
all four growth regimes of $(m, n)$, exact non-vacuity parameter witnesses, and counterexamples to
the source discrepancies in Section 5, in Lean with standard Lean axioms.

## Main declarations

- Integral enclosures for the saddle-point mean and partial variance:
  `adellMean_div_eq`, `adellMean_div_eq_of_eq`, `adellMean_div_eq_adellQParam`,
  `lemma9_mean_bounds_general`, `lemma9_mean_bounds`, `lemma9_mean_bounds_adellQParam`,
  `lemma9_sigmaPrevSq_bounds`, `lemma9_sigmaPrevSq_bounds_adellQParam`.
- Bounded-$m$ non-central estimate:
  `abs_factorial_mul_stirlingSecond_div_pow_sub_one_le`,
  `isBigO_factorial_mul_stirlingSecond_div_pow_sub_one`,
  `tendsto_factorial_mul_stirlingSecond_div_pow_of_le`.
- Asymptotic order relation $\sim$:
  `adellTheta`, `adellTheta_def`, `adellTheta_iff_isTheta`.
- Case 1 ($n - m \le m^\alpha$ and $n - m = o(\sqrt{m})$):
  `tendsto_nu_div_tau_div_sqrt`, `isTheta_nu_div_tau_sqrt`, `isLittleO_rpow_nu_div_tau`,
  `case1_noncentral_small_estimate`, `isLittleO_sub_sqrt_iff`, `case1_exact_expansion`,
  `case1_moser_wyman_term_isBigO`.
- Case 2 ($n - m \ge m \log(m R_m)$, $R_m \to \infty$) and lower-bound counterexample:
  `case2_noncentral_large_estimate`, `case2_lower_bound_counterexample`.

(Cases 3 and 4 and the joint intended-domain witnesses are continued in
`Papers.«arxiv-2407.08246».DiscussionCase3`, `Papers.«arxiv-2407.08246».DiscussionLowEnd`, and
`Papers.«arxiv-2407.08246».DiscussionCase4`.)

## Source correspondence

Source file: `AdellARXIV2024.tex` (Section 5, lines 552–633):
- Lemma `\label{l9}` and equations `(5.30)`–`(5.32)`:
  `adellMean_div_eq`, `adellMean_div_eq_of_eq`, `adellMean_div_eq_adellQParam`,
  `lemma9_mean_bounds_general`, `lemma9_mean_bounds`, `lemma9_mean_bounds_adellQParam`,
  `lemma9_sigmaPrevSq_bounds`, `lemma9_sigmaPrevSq_bounds_adellQParam`.
- Bounded-$m$ estimate `(5.33)` (lines 597–601):
  `abs_factorial_mul_stirlingSecond_div_pow_sub_one_le`,
  `isBigO_factorial_mul_stirlingSecond_div_pow_sub_one`,
  `tendsto_factorial_mul_stirlingSecond_div_pow_of_le`.
- Asymptotic order notation $x_m \sim y_m$ (lines 603–606):
  `adellTheta`, `adellTheta_iff_isTheta`.
- Case 1 and `(5.33.3)` (lines 610–626):
  `tendsto_nu_div_tau_div_sqrt`, `isTheta_nu_div_tau_sqrt`, `isLittleO_rpow_nu_div_tau`,
  `case1_noncentral_small_estimate`, `isLittleO_sub_sqrt_iff`, `case1_exact_expansion`,
  `case1_moser_wyman_term_isBigO`.
- Case 2 and `(5.33.2)` (lines 628–632):
  `case2_noncentral_large_estimate`, `case2_lower_bound_counterexample`.

## Formalization notes

1. In Case 2 (`arXiv:2407.08246`, line 632), under $n - m \ge m \log(m R_m)$ with
   $R_m \to \infty$, the text states that $(m / (n - m H_m))^2$ has order "at least
   $(\log R_m)^{-2}$". Since $H_m < 1 + \log m$, one has $n - m H_m > m \log R_m$, which yields
   the reverse upper bound $(m / (n - m H_m))^2 \le (\log R_m)^{-2}$
   (`case2_noncentral_large_estimate`). For $R_m = m$ and $n_m = m^2 + m$, the ratio
   $(m / (n_m - m H_m))^2 / (\log R_m)^{-2}$ tends to $0$ (`case2_lower_bound_counterexample`).
2. Minor proof typo in Lemma `\label{l9}` (`arXiv:2407.08246`, line 591): the upper integral
   $\int_1^m g(x)\,\mathrm{d}x$ evaluates to
   $\frac{m(m-1)}{(m-q)p} + \frac{m}{q}\log\bigl(1 - q\frac{m-1}{m-q}\bigr)$, printed with
   $n(m-1)$ in place of $m(m-1)$; statement `(5.31)` is unaffected (`lemma9_sigmaPrevSq_bounds`).
-/

@[expose] public section

namespace Papers.arxiv_2407_08246

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

/-! ### Lemma 9: Integral Enclosures for the Mean and Partial Variance -/

section Lemma9

private lemma sum_Ico_one_to_m_eq_sum_fin {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Ico 1 m, f j) = ∑ j : Fin (m - 1), f (j.1 + 1) := by
  refine Finset.sum_bij (fun j _ ↦ ⟨j - 1, by
    simp only [Finset.mem_Ico] at *
    omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    simp only [Finset.mem_Ico] at ha hb
    have hval : a - 1 = b - 1 := congrArg Fin.val hab
    omega
  · intro j _
    refine ⟨j.1 + 1, Finset.mem_Ico.2 ⟨Nat.le_add_left 1 j.1, by omega⟩, ?_⟩
    ext
    simp
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    have heq : j - 1 + 1 = j := by omega
    rw [heq]

/-- Decomposition of the saddle-point mean ratio `(adellMean q m + m) / m` for `m ≥ 1` and
`q ∈ (0, 1)`. -/
theorem adellMean_div_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) :
    (adellMean q m + (m : ℝ)) / (m : ℝ) =
      1 / ((m : ℝ) * (1 - q)) +
        (1 / (m : ℝ)) * ∑ j ∈ Finset.Ico 1 m, (1 - q * (j : ℝ) / (m : ℝ))⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hp_ne : 1 - q ≠ 0 := (sub_pos.2 hq.2).ne'
  have hterm (j : Fin (m - 1)) :
      (q * adellVQ m j) / (1 - q * adellVQ m j) =
        (1 - q * ((j.1 + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ - 1 := by
    have hv := adellVQ_mem_Ioo m j
    have hlt : q * adellVQ m j < 1 :=
      (mul_le_mul_of_nonneg_left hv.2.le hq.1.le).trans_lt (by simpa using hq.2)
    have hne : 1 - q * adellVQ m j ≠ 0 := (sub_pos.2 hlt).ne'
    rw [adellVQ_def] at hne
    have hne' : 1 - q * ((j.1 : ℝ) + 1) / (m : ℝ) ≠ 0 := by
      simpa only [mul_div_assoc'] using hne
    rw [adellVQ_def]
    push_cast
    rw [mul_div_assoc']
    calc
      q * ((j.1 : ℝ) + 1) / (m : ℝ) / (1 - q * ((j.1 : ℝ) + 1) / (m : ℝ))
          = (1 - (1 - q * ((j.1 : ℝ) + 1) / (m : ℝ))) / (1 - q * ((j.1 : ℝ) + 1) / (m : ℝ)) := by
            ring
      _ = (1 - q * ((j.1 : ℝ) + 1) / (m : ℝ))⁻¹ - 1 := by
            rw [sub_div, div_self hne', one_div]
  have hlast : q / (1 - q) = (1 - q)⁻¹ - 1 := by
    field_simp [hp_ne]
    ring
  rw [adellMean_eq_sum_add hm]
  simp_rw [hterm, hlast, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum_ico :
      (∑ j : Fin (m - 1), (1 - q * ((j.1 + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹) =
        ∑ j ∈ Finset.Ico 1 m, (1 - q * (j : ℝ) / (m : ℝ))⁻¹ :=
    (sum_Ico_one_to_m_eq_sum_fin hm (fun j ↦ (1 - q * (j : ℝ) / (m : ℝ))⁻¹)).symm
  rw [hsum_ico, Nat.cast_sub hm, Nat.cast_one]
  field_simp [hm_ne, hp_ne]
  ring

/-- Ratio identity for `n / m` when `adellMean q m = n - m` with `m ≥ 1` and `q ∈ (0, 1)`. -/
theorem adellMean_div_eq_of_eq {m n : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hmean : adellMean q m = (n - m : ℝ)) :
    (n : ℝ) / (m : ℝ) =
      1 / ((m : ℝ) * (1 - q)) +
        (1 / (m : ℝ)) * ∑ j ∈ Finset.Ico 1 m, (1 - q * (j : ℝ) / (m : ℝ))⁻¹ := by
  have h := adellMean_div_eq hq hm
  rw [hmean, sub_add_cancel] at h
  exact h

/-- Ratio identity for `n / m` specialized at `q = adellQParam n m` for `1 ≤ m < n`. -/
theorem adellMean_div_eq_adellQParam {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    let q := adellQParam n m
    (n : ℝ) / (m : ℝ) =
      1 / ((m : ℝ) * (1 - q)) +
        (1 / (m : ℝ)) * ∑ j ∈ Finset.Ico 1 m, (1 - q * (j : ℝ) / (m : ℝ))⁻¹ :=
  adellMean_div_eq_of_eq hm (adellQParam_mem_Ioo hm hmn) (adellMean_adellQParam hm hmn)

private lemma one_sub_mul_div_pos_of_mem_Icc {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ}
    (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (m : ℝ)) :
    0 < 1 - q * x / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hle : q * x / (m : ℝ) ≤ q := by
    rw [div_le_iff₀ hm_pos]
    exact mul_le_mul_of_nonneg_left hx.2 hq.1.le
  linarith [hq.2]

private lemma monotoneOn_inv_one_sub {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ}
    (hm : 1 ≤ m) :
    MonotoneOn (fun x : ℝ ↦ (1 - q * x / (m : ℝ))⁻¹) (Set.Icc (0 : ℝ) (m : ℝ)) := by
  intro x hx y hy hxy
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hpos_y : 0 < 1 - q * y / (m : ℝ) := one_sub_mul_div_pos_of_mem_Icc hq hm hy
  have hle : 1 - q * y / (m : ℝ) ≤ 1 - q * x / (m : ℝ) := by
    have hmul : q * x / (m : ℝ) ≤ q * y / (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hq.1.le) hm_pos.le
    linarith
  exact inv_anti₀ hpos_y hle

private lemma integral_inv_one_sub {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (m : ℝ)) (hb : b ∈ Set.Icc (0 : ℝ) (m : ℝ))
    (hab : a ≤ b) :
    ∫ x in a..b, (1 - q * x / (m : ℝ))⁻¹ =
      -((m : ℝ) / q) * Real.log (1 - q * b / (m : ℝ)) -
        (-((m : ℝ) / q) * Real.log (1 - q * a / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let F : ℝ → ℝ := fun x ↦ -((m : ℝ) / q) * Real.log (1 - q * x / (m : ℝ))
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (1 - q * x / (m : ℝ))⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) (m : ℝ) := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    have hpos := one_sub_mul_div_pos_of_mem_Icc hq hm hx_mem
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - q * t / (m : ℝ)) (-(q / (m : ℝ))) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (q / (m : ℝ)) * t) (q / (m : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (q / (m : ℝ))
      have h2 := h1.const_sub 1
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      ring
    have hlog := (hlin.log hpos.ne').const_mul (-((m : ℝ) / q))
    refine hlog.congr_deriv ?_
    field_simp [hq.1.ne', hm_pos.ne', hpos.ne']
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 - q * x / (m : ℝ))⁻¹) (Set.uIcc a b) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    exact (one_sub_mul_div_pos_of_mem_Icc hq hm ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- General two-sided enclosure for `(adellMean q m + m) / m` valid for `1 ≤ m` and
`q ∈ (0, 1)`. -/
theorem lemma9_mean_bounds_general {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let p := 1 - q
    1 / ((m : ℝ) * p) - (1 / q) * Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ)) ≤
        (adellMean q m + (m : ℝ)) / (m : ℝ) ∧
      (adellMean q m + (m : ℝ)) / (m : ℝ) ≤
        1 / ((m : ℝ) * p) - (1 / q) * Real.log (1 - q) := by
  intro p
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmono := monotoneOn_inv_one_sub hq hm
  let f : ℝ → ℝ := fun x ↦ (1 - q * x / (m : ℝ))⁻¹
  have hsum_lo :
      -((m : ℝ) / q) * Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ)) ≤
        ∑ j ∈ Finset.Ico 1 m, f (j : ℝ) := by
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hmono_sub : MonotoneOn f (Set.Icc ((0 : ℕ) : ℝ) ((m - 1 : ℕ) : ℝ)) :=
      hmono.mono (Set.Icc_subset_Icc (by simp) hm1_le)
    have hint := hmono_sub.integral_le_sum_Ico (Nat.zero_le (m - 1))
    have hsum_shift :
        (∑ i ∈ Finset.Ico 0 (m - 1), f ((i + 1 : ℕ) : ℝ)) =
          ∑ j ∈ Finset.Ico 1 m, f (j : ℝ) := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_)
        (fun a _ b _ h ↦ by omega) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Ico] at hi ⊢
        omega
      · simp only [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩, by omega⟩
    have hint_eval := integral_inv_one_sub hq hm ⟨le_rfl, hm_pos.le⟩
      ⟨Nat.cast_nonneg (m - 1), hm1_le⟩ (Nat.cast_nonneg (m - 1))
    simp only [mul_zero, zero_div, sub_zero, Real.log_one] at hint_eval
    rw [Nat.cast_sub hm, Nat.cast_one] at hint_eval
    rw [← hsum_shift]
    have hint_eval' :
        ∫ (x : ℝ) in ((0 : ℕ) : ℝ)..((m - 1 : ℕ) : ℝ), f x =
          -((m : ℝ) / q) * Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ)) := by
      simpa only [Nat.cast_zero, Nat.cast_sub hm, Nat.cast_one] using hint_eval
    exact hint_eval'.symm.trans_le hint
  have hsum_hi :
      ∑ j ∈ Finset.Ico 1 m, f (j : ℝ) ≤ -((m : ℝ) / q) * Real.log (1 - q) := by
    have hmono_sub : MonotoneOn f (Set.Icc ((1 : ℕ) : ℝ) ((m : ℕ) : ℝ)) :=
      hmono.mono (Set.Icc_subset_Icc (by simp) le_rfl)
    have hint := hmono_sub.sum_le_integral_Ico hm
    have hint_eval := integral_inv_one_sub hq hm ⟨zero_le_one, hm_ge1⟩ ⟨hm_pos.le, le_rfl⟩
      (by exact_mod_cast hm)
    simp only [mul_one] at hint_eval
    have hdiv_m : q * (m : ℝ) / (m : ℝ) = q := by field_simp [hm_pos.ne']
    rw [hdiv_m] at hint_eval
    have h1qm_pos : 0 < 1 - q / (m : ℝ) := by
      have hdiv : q / (m : ℝ) ≤ q := div_le_self hq.1.le hm_ge1
      linarith [hq.2]
    have h_upper :
        -((m : ℝ) / q) * Real.log (1 - q) - -((m : ℝ) / q) * Real.log (1 - q / (m : ℝ)) ≤
          -((m : ℝ) / q) * Real.log (1 - q) := by
      have hnonneg : 0 ≤ -Real.log (1 - q / (m : ℝ)) :=
        neg_nonneg.2 (Real.log_nonpos h1qm_pos.le (by linarith [div_nonneg hq.1.le hm_pos.le]))
      have hmq_nonneg : 0 ≤ (m : ℝ) / q := div_nonneg hm_pos.le hq.1.le
      nlinarith
    have hint_eval' :
        ∫ (x : ℝ) in ((1 : ℕ) : ℝ)..((m : ℕ) : ℝ), f x =
          -((m : ℝ) / q) * Real.log (1 - q) - -((m : ℝ) / q) * Real.log (1 - q / (m : ℝ)) := by
      simpa only [Nat.cast_one] using hint_eval
    exact hint.trans (hint_eval'.le.trans h_upper)
  rw [adellMean_div_eq hq hm]
  have h1m_pos : 0 ≤ (1 / (m : ℝ)) := by positivity
  have hmul_lo := mul_le_mul_of_nonneg_left hsum_lo h1m_pos
  have hmul_hi := mul_le_mul_of_nonneg_left hsum_hi h1m_pos
  have heq_lo :
      (1 / (m : ℝ)) * (-((m : ℝ) / q) * Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ))) =
        -(1 / q) * Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ)) := by
    field_simp [hm_pos.ne', hq.1.ne']
  have heq_hi :
      (1 / (m : ℝ)) * (-((m : ℝ) / q) * Real.log (1 - q)) = -(1 / q) * Real.log (1 - q) := by
    field_simp [hm_pos.ne', hq.1.ne']
  constructor <;> dsimp only [f] at hmul_lo hmul_hi <;> linarith

/-- Integral-comparison bounds for the normalized saddle-point ratio: for `1 ≤ m`, `q ∈ (0, 1)`
with `adellMean q m = n - m`, and `p = 1 - q`,
`1 / (m * p) - (1 / q) * log (1 - q * (m - 1) / m) ≤ n / m` and
`n / m ≤ 1 / (m * p) - (1 / q) * log (1 - q)`. -/
theorem lemma9_mean_bounds {m n : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hmean : adellMean q m = (n - m : ℝ)) :
    let p := 1 - q
    1 / ((m : ℝ) * p) - (1 / q) * Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ)) ≤
        (n : ℝ) / (m : ℝ) ∧
      (n : ℝ) / (m : ℝ) ≤ 1 / ((m : ℝ) * p) - (1 / q) * Real.log (1 - q) := by
  have h := lemma9_mean_bounds_general hm hq
  rw [hmean, sub_add_cancel] at h
  exact h

/-- Integral-comparison bounds for `n / m` specialized at `q = adellQParam n m` for
`1 ≤ m < n`. -/
theorem lemma9_mean_bounds_adellQParam {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    let q := adellQParam n m
    let p := 1 - q
    1 / ((m : ℝ) * p) - (1 / q) * Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ)) ≤
        (n : ℝ) / (m : ℝ) ∧
      (n : ℝ) / (m : ℝ) ≤ 1 / ((m : ℝ) * p) - (1 / q) * Real.log (1 - q) :=
  lemma9_mean_bounds hm (adellQParam_mem_Ioo hm hmn) (adellMean_adellQParam hm hmn)

private lemma monotoneOn_sigma_integrand {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ}
    (hm : 1 ≤ m) :
    MonotoneOn (fun x : ℝ ↦ (q * x / (m : ℝ)) / (1 - q * x / (m : ℝ)) ^ 2)
      (Set.Icc (0 : ℝ) (m : ℝ)) := by
  intro x hx y hy hxy
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hpos_x : 0 < 1 - q * x / (m : ℝ) := one_sub_mul_div_pos_of_mem_Icc hq hm hx
  have hpos_y : 0 < 1 - q * y / (m : ℝ) := one_sub_mul_div_pos_of_mem_Icc hq hm hy
  have hnum_x : 0 ≤ q * x / (m : ℝ) := div_nonneg (mul_nonneg hq.1.le hx.1) hm_pos.le
  have hnum : q * x / (m : ℝ) ≤ q * y / (m : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hq.1.le) hm_pos.le
  have hden : (1 - q * y / (m : ℝ)) ^ 2 ≤ (1 - q * x / (m : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  calc
    (q * x / (m : ℝ)) / (1 - q * x / (m : ℝ)) ^ 2
        ≤ (q * x / (m : ℝ)) / (1 - q * y / (m : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left hnum_x (sq_pos_of_pos hpos_y) hden
    _ ≤ (q * y / (m : ℝ)) / (1 - q * y / (m : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_pos_of_pos hpos_y).le

private lemma integral_sigma_integrand {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (m : ℝ)) (hb : b ∈ Set.Icc (0 : ℝ) (m : ℝ))
    (hab : a ≤ b) :
    ∫ x in a..b, (q * x / (m : ℝ)) / (1 - q * x / (m : ℝ)) ^ 2 =
      ((m : ℝ) / q) * ((1 - q * b / (m : ℝ))⁻¹ + Real.log (1 - q * b / (m : ℝ))) -
        ((m : ℝ) / q) * ((1 - q * a / (m : ℝ))⁻¹ + Real.log (1 - q * a / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let G : ℝ → ℝ :=
    fun x ↦ ((m : ℝ) / q) * ((1 - q * x / (m : ℝ))⁻¹ + Real.log (1 - q * x / (m : ℝ)))
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt G ((q * x / (m : ℝ)) / (1 - q * x / (m : ℝ)) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) (m : ℝ) := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    have hpos := one_sub_mul_div_pos_of_mem_Icc hq hm hx_mem
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - q * t / (m : ℝ)) (-(q / (m : ℝ))) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (q / (m : ℝ)) * t) (q / (m : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (q / (m : ℝ))
      have h2 := h1.const_sub 1
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      ring
    have hinv := hlin.inv hpos.ne'
    have hlog := hlin.log hpos.ne'
    have hadd := (hinv.add hlog).const_mul ((m : ℝ) / q)
    refine hadd.congr_deriv ?_
    field_simp [hq.1.ne', hm_pos.ne', hpos.ne']
    ring
  have hcont : ContinuousOn (fun x : ℝ ↦ (q * x / (m : ℝ)) / (1 - q * x / (m : ℝ)) ^ 2)
      (Set.uIcc a b) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) (m : ℝ) := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    exact pow_ne_zero 2 (one_sub_mul_div_pos_of_mem_Icc hq hm hx_mem).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Integral-comparison bounds for the partial variance `adellSigmaPrevSq`: for `1 ≤ m`,
`q ∈ (0, 1)`, and `p = 1 - q`,
`m * (m - 1) / (m * p + q) + (m / q) * log (((m - 1) * p + 1) / m) ≤ adellSigmaPrevSq q m` and
`adellSigmaPrevSq q m ≤ m / p + (m / q) * log (m * p / (m - q))`. -/
theorem lemma9_sigmaPrevSq_bounds {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let p := 1 - q
    (m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p + q) +
        ((m : ℝ) / q) * Real.log ((((m : ℝ) - 1) * p + 1) / (m : ℝ)) ≤
        adellSigmaPrevSq q m ∧
      adellSigmaPrevSq q m ≤
        (m : ℝ) / p + ((m : ℝ) / q) * Real.log ((m : ℝ) * p / ((m : ℝ) - q)) := by
  intro p
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp_pos : 0 < p := sub_pos.2 hq.2
  have hmq_pos : 0 < (m : ℝ) - q := by linarith [hq.2]
  have hmpq_pos : 0 < (m : ℝ) * p + q := by
    dsimp only [p]
    have : 0 ≤ (m : ℝ) * (1 - q) := mul_nonneg hm_pos.le (sub_pos.2 hq.2).le
    linarith [hq.1]
  have hsum_eq :
      adellSigmaPrevSq q m =
        ∑ j ∈ Finset.Ico 1 m, (q * (j : ℝ) / (m : ℝ)) / (1 - q * (j : ℝ) / (m : ℝ)) ^ 2 := by
    rw [adellSigmaPrevSq_def, sum_Ico_one_to_m_eq_sum_fin hm
      (fun j ↦ (q * (j : ℝ) / (m : ℝ)) / (1 - q * (j : ℝ) / (m : ℝ)) ^ 2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adellVQ_def]
    push_cast
    rw [mul_div_assoc']
  let g : ℝ → ℝ := fun x ↦ (q * x / (m : ℝ)) / (1 - q * x / (m : ℝ)) ^ 2
  have hmono := monotoneOn_sigma_integrand hq hm
  have h_lo :
      (m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p + q) +
          ((m : ℝ) / q) * Real.log ((((m : ℝ) - 1) * p + 1) / (m : ℝ)) ≤
        ∑ j ∈ Finset.Ico 1 m, g (j : ℝ) := by
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hmono_sub : MonotoneOn g (Set.Icc ((0 : ℕ) : ℝ) ((m - 1 : ℕ) : ℝ)) :=
      hmono.mono (Set.Icc_subset_Icc (by simp) hm1_le)
    have hint := hmono_sub.integral_le_sum_Ico (Nat.zero_le (m - 1))
    have hsum_shift :
        (∑ i ∈ Finset.Ico 0 (m - 1), g ((i + 1 : ℕ) : ℝ)) =
          ∑ j ∈ Finset.Ico 1 m, g (j : ℝ) := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_)
        (fun a _ b _ h ↦ by omega) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Ico] at hi ⊢
        omega
      · simp only [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩, by omega⟩
    have hint_eval := integral_sigma_integrand hq hm ⟨le_rfl, hm_pos.le⟩
      ⟨Nat.cast_nonneg (m - 1), hm1_le⟩ (Nat.cast_nonneg (m - 1))
    simp only [mul_zero, zero_div, sub_zero, inv_one, Real.log_one, add_zero, mul_one] at hint_eval
    rw [Nat.cast_sub hm, Nat.cast_one] at hint_eval
    have harg_eq : 1 - q * ((m : ℝ) - 1) / (m : ℝ) = (((m : ℝ) - 1) * p + 1) / (m : ℝ) := by
      dsimp only [p]
      field_simp [hm_pos.ne']
      ring
    have hmpq_eq : ((m : ℝ) - 1) * p + 1 = (m : ℝ) * p + q := by
      dsimp only [p]
      ring
    have halg :
        ((m : ℝ) / q) * ((1 - q * ((m : ℝ) - 1) / (m : ℝ))⁻¹ +
            Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ))) - (m : ℝ) / q =
          (m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p + q) +
            ((m : ℝ) / q) * Real.log ((((m : ℝ) - 1) * p + 1) / (m : ℝ)) := by
      rw [harg_eq, hmpq_eq]
      have h_id : ((m : ℝ) / q) * ((((m : ℝ) * p + q) / (m : ℝ))⁻¹) - (m : ℝ) / q =
          (m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p + q) := by
        have hmpq_div_ne : ((m : ℝ) * p + q) / (m : ℝ) ≠ 0 :=
          (div_pos hmpq_pos hm_pos).ne'
        rw [inv_div]
        field_simp [hm_pos.ne', hq.1.ne', hmpq_pos.ne']
        dsimp only [p]
        ring
      linarith
    rw [← hsum_shift]
    have hint_eval' :
        ∫ (x : ℝ) in ((0 : ℕ) : ℝ)..((m - 1 : ℕ) : ℝ), g x =
          ((m : ℝ) / q) * ((1 - q * ((m : ℝ) - 1) / (m : ℝ))⁻¹ +
            Real.log (1 - q * ((m : ℝ) - 1) / (m : ℝ))) - (m : ℝ) / q := by
      simpa only [Nat.cast_zero, Nat.cast_sub hm, Nat.cast_one] using hint_eval
    exact halg.symm.trans_le (hint_eval'.symm.trans_le hint)
  have h_hi :
      ∑ j ∈ Finset.Ico 1 m, g (j : ℝ) ≤
        (m : ℝ) / p + ((m : ℝ) / q) * Real.log ((m : ℝ) * p / ((m : ℝ) - q)) := by
    have hmono_sub : MonotoneOn g (Set.Icc ((1 : ℕ) : ℝ) ((m : ℕ) : ℝ)) :=
      hmono.mono (Set.Icc_subset_Icc (by simp) le_rfl)
    have hint := hmono_sub.sum_le_integral_Ico hm
    have hint_eval := integral_sigma_integrand hq hm ⟨zero_le_one, hm_ge1⟩ ⟨hm_pos.le, le_rfl⟩
      (by exact_mod_cast hm)
    simp only [mul_one] at hint_eval
    have hdiv_m : q * (m : ℝ) / (m : ℝ) = q := by field_simp [hm_pos.ne']
    have h_ratio_eq :
        ((m : ℝ) / q) * ((1 - q)⁻¹ + Real.log (1 - q)) -
            ((m : ℝ) / q) * ((1 - q / (m : ℝ))⁻¹ + Real.log (1 - q / (m : ℝ))) =
          (m : ℝ) * ((m : ℝ) - 1) / (((m : ℝ) - q) * p) +
            ((m : ℝ) / q) * Real.log ((m : ℝ) * p / ((m : ℝ) - q)) := by
      have h1qm_pos : 0 < 1 - q / (m : ℝ) := by
        have hdiv : q / (m : ℝ) ≤ q := div_le_self hq.1.le hm_ge1
        linarith [hq.2]
      have hlog_sub : Real.log (1 - q) - Real.log (1 - q / (m : ℝ)) =
          Real.log ((m : ℝ) * p / ((m : ℝ) - q)) := by
        rw [← Real.log_div hp_pos.ne' h1qm_pos.ne']
        congr 1
        dsimp only [p]
        field_simp [hm_pos.ne', hmq_pos.ne']
      have h_alg : ((m : ℝ) / q) * (1 - q)⁻¹ - ((m : ℝ) / q) * (1 - q / (m : ℝ))⁻¹ =
          (m : ℝ) * ((m : ℝ) - 1) / (((m : ℝ) - q) * p) := by
        have h1q_ne : 1 - q ≠ 0 := hp_pos.ne'
        have h1qm_ne : 1 - q / (m : ℝ) ≠ 0 := h1qm_pos.ne'
        field_simp [hm_pos.ne', hq.1.ne', h1q_ne, h1qm_ne, hmq_pos.ne']
        dsimp only [p]
        ring
      have hmul_log :
          ((m : ℝ) / q) * Real.log (1 - q) - ((m : ℝ) / q) * Real.log (1 - q / (m : ℝ)) =
            ((m : ℝ) / q) * Real.log ((m : ℝ) * p / ((m : ℝ) - q)) := by
        rw [← mul_sub, hlog_sub]
      linarith
    have h_lead_le : (m : ℝ) * ((m : ℝ) - 1) / (((m : ℝ) - q) * p) ≤ (m : ℝ) / p := by
      rw [div_le_div_iff₀ (mul_pos hmq_pos hp_pos) hp_pos]
      have h1 : (m : ℝ) - 1 ≤ (m : ℝ) - q := by linarith [hq.2]
      nlinarith [mul_nonneg hm_pos.le hp_pos.le]
    rw [hdiv_m, h_ratio_eq] at hint_eval
    have hint_eval' :
        ∫ (x : ℝ) in ((1 : ℕ) : ℝ)..((m : ℕ) : ℝ), g x =
          (m : ℝ) * ((m : ℝ) - 1) / (((m : ℝ) - q) * p) +
            ((m : ℝ) / q) * Real.log ((m : ℝ) * p / ((m : ℝ) - q)) := by
      simpa only [Nat.cast_one] using hint_eval
    exact hint.trans (hint_eval'.le.trans (by linarith))
  rw [hsum_eq]
  exact ⟨h_lo, h_hi⟩

/-- Integral-comparison bounds for `adellSigmaPrevSq` specialized at `q = adellQParam n m` for
`1 ≤ m < n`. -/
theorem lemma9_sigmaPrevSq_bounds_adellQParam {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    let q := adellQParam n m
    let p := 1 - q
    (m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p + q) +
        ((m : ℝ) / q) * Real.log ((((m : ℝ) - 1) * p + 1) / (m : ℝ)) ≤
        adellSigmaPrevSq q m ∧
      adellSigmaPrevSq q m ≤
        (m : ℝ) / p + ((m : ℝ) / q) * Real.log ((m : ℝ) * p / ((m : ℝ) - q)) :=
  lemma9_sigmaPrevSq_bounds hm (adellQParam_mem_Ioo hm hmn)

end Lemma9

/-! ### Bounded-$m$ Non-Central Estimate -/

section BoundedM

/-- Explicit non-central bound for $\left|\frac{m!}{m^n} S(n, m) - 1\right|$ when $m \ge 2$ and
$n \ge m H_m$. -/
theorem abs_factorial_mul_stirlingSecond_div_pow_sub_one_le {m n : ℕ} (hm : 2 ≤ m)
    (hn : (m : ℝ) * (harmonic m : ℝ) ≤ (n : ℝ)) :
    |(m.factorial : ℝ) / (m : ℝ) ^ n * (n.stirlingSecond m : ℝ) - 1| ≤
      ((m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ)) /
        ((n : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ n := pow_pos hm_pos n
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.2 m.factorial_pos
  have h4 := stirlingSecond_noncentral_large_estimate hm hn
  have hmul_le : (m.factorial : ℝ) / (m : ℝ) ^ n * (n.stirlingSecond m : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h4.2 (div_nonneg hfac_pos.le hm_pow_pos.le)
    have heq : (m.factorial : ℝ) / (m : ℝ) ^ n * ((m : ℝ) ^ n / (m.factorial : ℝ)) = 1 := by
      field_simp [hm_pow_pos.ne', hfac_pos.ne']
    linarith
  have hmul_ge :
      1 - ((m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ)) /
          ((n : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2 ≤
        (m.factorial : ℝ) / (m : ℝ) ^ n * (n.stirlingSecond m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left h4.1 (div_nonneg hfac_pos.le hm_pow_pos.le)
    have heq : (m.factorial : ℝ) / (m : ℝ) ^ n * ((m : ℝ) ^ n / (m.factorial : ℝ)) = 1 := by
      field_simp [hm_pow_pos.ne', hfac_pos.ne']
    calc
      1 - ((m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ)) /
            ((n : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2
          = (m.factorial : ℝ) / (m : ℝ) ^ n * ((m : ℝ) ^ n / (m.factorial : ℝ)) *
              (1 - ((m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ)) /
                ((n : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2) := by
            rw [heq, one_mul]
      _ = (m.factorial : ℝ) / (m : ℝ) ^ n * (((m : ℝ) ^ n / (m.factorial : ℝ)) *
              (1 - ((m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ)) /
                ((n : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2)) := by ring
      _ ≤ (m.factorial : ℝ) / (m : ℝ) ^ n * (n.stirlingSecond m : ℝ) := h
  rw [abs_of_nonpos (sub_nonpos.2 hmul_le)]
  linarith

/-- For fixed $m \ge 2$, the relative error $\frac{m!}{m^n} S(n, m) - 1$ is $O(1 / n^2)$ as
$n \to \infty$. -/
theorem isBigO_factorial_mul_stirlingSecond_div_pow_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (fun n : ℕ ↦ (m.factorial : ℝ) / (m : ℝ) ^ n * (n.stirlingSecond m : ℝ) - 1)
      =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  let A : ℝ := (m : ℝ) * (harmonic m : ℝ)
  let B : ℝ := (m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - A
  have hB_nonneg : 0 ≤ B := by
    have hvar := variance_cast_adellVProdMeasure m
    linarith [variance_nonneg (fun ω : Fin (m - 1) → ℕ ↦ (geomSum ω : ℝ)) (adellVProdMeasure m)]
  refine IsBigO.of_bound (4 * B + 1) ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * A) + 1)] with n hn
  have hA_nonneg : 0 ≤ A := by
    have hhm : (0 : ℝ) ≤ (harmonic m : ℝ) := by
      rw [← Real.sum_Icc_one_div_eq_harmonic]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    exact mul_nonneg (Nat.cast_nonneg m) hhm
  have hn_ge : 2 * A + 1 ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (2 * A) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.le_ceil (2 * A)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hAn : A ≤ (n : ℝ) := by linarith
  have hden : (n : ℝ) / 2 ≤ (n : ℝ) - A + 1 := by linarith
  have hbd := abs_factorial_mul_stirlingSecond_div_pow_sub_one_le hm hAn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc
    |(m.factorial : ℝ) / (m : ℝ) ^ n * (n.stirlingSecond m : ℝ) - 1|
        ≤ B / ((n : ℝ) - A + 1) ^ 2 := hbd
    _ ≤ B / ((n : ℝ) / 2) ^ 2 :=
        div_le_div_of_nonneg_left hB_nonneg (by positivity) (sq_le_sq' (by linarith) hden)
    _ = 4 * B * ((1 : ℝ) / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']; ring
    _ ≤ (4 * B + 1) * ((1 : ℝ) / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- For fixed $m \ge 2$, $\frac{m!}{m^n} S(n, m) \to 1$ as $n \to \infty$ (matching
`Nat.tendsto_factorial_mul_stirlingSecond_div_pow`). -/
theorem tendsto_factorial_mul_stirlingSecond_div_pow_of_le {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto (fun n : ℕ ↦ (m.factorial : ℝ) / (m : ℝ) ^ n * (n.stirlingSecond m : ℝ))
      Filter.atTop (𝓝 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hsub : Filter.Tendsto
      (fun n : ℕ ↦ (m.factorial : ℝ) / (m : ℝ) ^ n * (n.stirlingSecond m : ℝ) - 1)
      Filter.atTop (𝓝 0) :=
    (isBigO_factorial_mul_stirlingSecond_div_pow_sub_one hm).trans_tendsto h0
  simpa using hsub.add_const 1

end BoundedM

/-! ### Asymptotic Order Notation -/

section AsymptoticOrder

/-- Adell's asymptotic order relation $x_m \sim y_m$: $y_m > 0$ eventually and
$0 < \varliminf_{m\to\infty} (x_m / y_m) \le \varlimsup_{m\to\infty} (x_m / y_m) < \infty$
(expressed in `EReal` so unboundedness is faithfully distinguished). -/
def adellTheta (x y : ℕ → ℝ) : Prop :=
  (∀ᶠ m in Filter.atTop, 0 < y m) ∧
    (0 < Filter.liminf (fun m ↦ ((x m / y m : ℝ) : EReal)) Filter.atTop) ∧
    (Filter.limsup (fun m ↦ ((x m / y m : ℝ) : EReal)) Filter.atTop < ⊤)

/-- Definitional unfolding of `adellTheta`. -/
theorem adellTheta_def (x y : ℕ → ℝ) :
    adellTheta x y ↔
      (∀ᶠ m in Filter.atTop, 0 < y m) ∧
        (0 < Filter.liminf (fun m ↦ ((x m / y m : ℝ) : EReal)) Filter.atTop) ∧
        (Filter.limsup (fun m ↦ ((x m / y m : ℝ) : EReal)) Filter.atTop < ⊤) :=
  Iff.rfl

/-- For eventually positive sequences, Adell's `liminf`/`limsup` relation `adellTheta x y` is
equivalent to Mathlib's `x =Θ[Filter.atTop] y`. -/
theorem adellTheta_iff_isTheta {x y : ℕ → ℝ} (hx : ∀ᶠ m in Filter.atTop, 0 < x m)
    (hy : ∀ᶠ m in Filter.atTop, 0 < y m) :
    adellTheta x y ↔ x =Θ[Filter.atTop] y := by
  constructor
  · rintro ⟨_, hli, hls⟩
    obtain ⟨c, hc0, hc_lt⟩ := EReal.exists_between_coe_real hli
    have hc_real : 0 < c := by exact_mod_cast hc0
    obtain ⟨C, hls_lt, _⟩ := EReal.exists_between_coe_real hls
    have hev_lo : ∀ᶠ m in Filter.atTop, (c : EReal) < ((x m / y m : ℝ) : EReal) :=
      eventually_lt_of_lt_liminf hc_lt
    have hev_hi : ∀ᶠ m in Filter.atTop, ((x m / y m : ℝ) : EReal) < (C : EReal) :=
      eventually_lt_of_limsup_lt hls_lt
    have hxy : x =O[Filter.atTop] y := by
      refine IsBigO.of_bound (max C 1) ?_
      filter_upwards [hx, hy, hev_hi] with m hxm hym hlt
      have hdiv : x m / y m < C := by exact_mod_cast hlt
      rw [Real.norm_of_nonneg hxm.le, Real.norm_of_nonneg hym.le]
      have hle : x m ≤ C * y m := (div_lt_iff₀ hym).1 hdiv |>.le
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hym.le)
    have hyx : y =O[Filter.atTop] x := by
      refine IsBigO.of_bound c⁻¹ ?_
      filter_upwards [hx, hy, hev_lo] with m hxm hym hlt
      have hdiv : c < x m / y m := by exact_mod_cast hlt
      rw [Real.norm_of_nonneg hym.le, Real.norm_of_nonneg hxm.le]
      have hc_mul : c * y m ≤ x m := (lt_div_iff₀ hym).1 hdiv |>.le
      calc
        y m = c⁻¹ * (c * y m) := by field_simp [hc_real.ne']
        _ ≤ c⁻¹ * x m := mul_le_mul_of_nonneg_left hc_mul (inv_nonneg.2 hc_real.le)
    exact ⟨hxy, hyx⟩
  · intro hθ
    obtain ⟨C, hC⟩ := hθ.1.bound
    obtain ⟨c, hc⟩ := hθ.2.bound
    have hc_pos : 0 < max c 1 := by positivity
    have hev_bound :
        ∀ᶠ m in Filter.atTop,
          (((max c 1)⁻¹ : ℝ) : EReal) ≤ ((x m / y m : ℝ) : EReal) ∧
            ((x m / y m : ℝ) : EReal) ≤ ((max C 1 : ℝ) : EReal) := by
      filter_upwards [hx, hy, hC, hc] with m hxm hym hCm hcm
      rw [Real.norm_of_nonneg hxm.le, Real.norm_of_nonneg hym.le] at hCm hcm
      have hhi : x m / y m ≤ max C 1 :=
        (div_le_iff₀ hym).2 (hCm.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hym.le))
      have hlo_mul : y m ≤ max c 1 * x m :=
        hcm.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) hxm.le)
      have hlo : (max c 1)⁻¹ ≤ x m / y m := by
        rw [le_div_iff₀ hym, inv_mul_le_iff₀ hc_pos]
        linarith
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    refine ⟨hy, ?_, ?_⟩
    · have hle := Filter.le_liminf_of_le (u := fun m ↦ ((x m / y m : ℝ) : EReal))
        (a := (((max c 1)⁻¹ : ℝ) : EReal))
        (h := hev_bound.mono fun _ hm ↦ hm.1)
      have hpos : (0 : EReal) < (((max c 1)⁻¹ : ℝ) : EReal) := by
        exact_mod_cast inv_pos.2 hc_pos
      exact hpos.trans_le hle
    · have hle := Filter.limsup_le_of_le (u := fun m ↦ ((x m / y m : ℝ) : EReal))
        (a := ((max C 1 : ℝ) : EReal))
        (h := hev_bound.mono fun _ hm ↦ hm.2)
      exact hle.trans_lt (EReal.coe_lt_top (max C 1))

end AsymptoticOrder

/-! ### Case 1: Small Non-Central Regime $n - m \le m^\alpha$ and $n - m = o(\sqrt{m})$ -/

section Case1

private lemma isBigO_of_tendsto_div {f g : ℕ → ℝ} {L : ℝ}
    (hg : ∀ᶠ m in Filter.atTop, g m ≠ 0)
    (hlim : Filter.Tendsto (fun m ↦ f m / g m) Filter.atTop (𝓝 L)) :
    f =O[Filter.atTop] g := by
  refine IsBigO.of_bound (|L| + 1) ?_
  have hev := (hlim.sub_const L).abs.eventually (Iio_mem_nhds (by simp : |L - L| < 1))
  filter_upwards [hg, hev] with m hgm hlt
  have hdiv : |f m / g m| ≤ |L| + 1 := by
    have h1 := abs_sub_abs_le_abs_sub (f m / g m) L
    have hlt' : |f m / g m - L| < 1 := hlt
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← div_le_iff₀ (abs_pos.2 hgm), ← abs_div]
  exact hdiv

/-- Exact limit $\frac{\nu_m / \tau_m}{\sqrt{m}} \to \frac{\sqrt{3}}{2}$ as $m \to \infty$. -/
theorem tendsto_nu_div_tau_div_sqrt :
    Filter.Tendsto (fun m : ℕ ↦ (nu m / tau m) / Real.sqrt (m : ℝ))
      Filter.atTop (𝓝 (Real.sqrt 3 / 2)) := by
  have hsq_lim :
      Filter.Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) * (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)))
        Filter.atTop (𝓝 (3 / 4 : ℝ)) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrat : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (2 * (m : ℝ) + 1))
        Filter.atTop (𝓝 (1 / 2)) := by
      have heq : ∀ᶠ m : ℕ in Filter.atTop,
          (1 + (m : ℝ)⁻¹) / (2 + (m : ℝ)⁻¹) = ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hm_ne]
      have hlim : Filter.Tendsto (fun m : ℕ ↦ (1 + (m : ℝ)⁻¹) / (2 + (m : ℝ)⁻¹))
          Filter.atTop (𝓝 ((1 + 0) / (2 + 0))) :=
        (tendsto_const_nhds.add hinv).div (tendsto_const_nhds.add hinv) (by norm_num)
      norm_num at hlim
      exact hlim.congr' heq
    have hmul : Filter.Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) * (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)))
        Filter.atTop (𝓝 ((3 / 2 : ℝ) * (1 / 2))) := hrat.const_mul (3 / 2 : ℝ)
    simpa only [show (3 / 2 : ℝ) * (1 / 2 : ℝ) = 3 / 4 by norm_num] using hmul
  have hsqrt_lim := hsq_lim.sqrt
  have heq :
      ∀ᶠ m : ℕ in Filter.atTop,
        Real.sqrt ((3 / 2 : ℝ) * (((m : ℝ) + 1) / (2 * (m : ℝ) + 1))) =
          (nu m / tau m) / Real.sqrt (m : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hnu_pos : 0 < nu m := nu_pos hm
    have htau_pos : 0 < tau m := tau_pos hm
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_pos
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow, tau_sq,
      Real.sq_sqrt hm_pos.le, nu_def, tauSq_def]
    field_simp [hm_pos.ne']
    ring
  have hsqrt_val : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt_val] at hsqrt_lim
  exact hsqrt_lim.congr' heq

/-- Asymptotic order $\nu_m / \tau_m \sim \sqrt{m}$ as $m \to \infty$. -/
theorem isTheta_nu_div_tau_sqrt :
    (fun m : ℕ ↦ nu m / tau m) =Θ[Filter.atTop] (fun m : ℕ ↦ Real.sqrt (m : ℝ)) := by
  have hlim := tendsto_nu_div_tau_div_sqrt
  have hne : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  have hinv_lim :
      Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ) / (nu m / tau m))
        Filter.atTop (𝓝 (Real.sqrt 3 / 2)⁻¹) := by
    refine (hlim.inv₀ hne).congr' ?_
    filter_upwards with m
    rw [inv_div]
  have hsqrt_ne : ∀ᶠ m : ℕ in Filter.atTop, Real.sqrt (m : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (Real.sqrt_pos.2 (Nat.cast_pos.2 hm)).ne'
  have hnt_ne : ∀ᶠ m : ℕ in Filter.atTop, nu m / tau m ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (div_pos (nu_pos hm) (tau_pos hm)).ne'
  exact ⟨isBigO_of_tendsto_div hsqrt_ne hlim, isBigO_of_tendsto_div hnt_ne hinv_lim⟩

/-- For $\alpha < 1 / 2$, $m^\alpha = o(\nu_m / \tau_m)$ as $m \to \infty$. -/
theorem isLittleO_rpow_nu_div_tau {α : ℝ} (hα : α < 1 / 2) :
    (fun m : ℕ ↦ (m : ℝ) ^ α) =o[Filter.atTop] (fun m : ℕ ↦ nu m / tau m) := by
  have hrpow : (fun m : ℕ ↦ (m : ℝ) ^ α) =o[Filter.atTop] (fun m : ℕ ↦ Real.sqrt (m : ℝ)) := by
    rw [isLittleO_iff_tendsto' ?_]
    · have h0 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 2 - α))) Filter.atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - α)).comp tendsto_natCast_atTop_atTop
      refine h0.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hm_pos, show -(1 / 2 - α) = α - 1 / 2 by ring]
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm h0
      exact absurd h0 (Real.sqrt_pos.2 (Nat.cast_pos.2 hm)).ne'
  exact hrpow.trans_isTheta isTheta_nu_div_tau_sqrt.symm

/-- Small-$(n - m)$ non-central regime: if $\alpha < 1 / 2$ and $3 \le n_m - m \le m^\alpha$
eventually, then `stirlingSecond_noncentral_small_estimate` applies eventually, the remainder
term is $O(((n_m - m) / \sqrt{m})^3)$, and the upper bound has exact order
$((n_m - m) / \sqrt{m})^3$. -/
theorem case1_noncentral_small_estimate {α : ℝ} (hα : α < 1 / 2) (n : ℕ → ℕ)
    (hlo : ∀ᶠ m in Filter.atTop, 3 ≤ n m - m)
    (hhi : ∀ᶠ m in Filter.atTop, (n m - m : ℝ) ≤ (m : ℝ) ^ α) :
    (∀ᶠ m in Filter.atTop,
      |((n m - m).factorial : ℝ) / nu m ^ (n m - m) * ((n m).stirlingSecond m : ℝ) - 1 -
          ((Nat.choose (n m - m) 2 : ℕ) : ℝ) * (tauSq m / nu m ^ 2)| ≤
        2 * Real.exp (1 / 4) * (2 * (n m - m : ℝ) * tau m / nu m) ^ 3) ∧
      ((fun m : ℕ ↦
          ((n m - m).factorial : ℝ) / nu m ^ (n m - m) * ((n m).stirlingSecond m : ℝ) - 1 -
            ((Nat.choose (n m - m) 2 : ℕ) : ℝ) * (tauSq m / nu m ^ 2))
        =O[Filter.atTop] (fun m : ℕ ↦ ((n m - m : ℝ) / Real.sqrt (m : ℝ)) ^ 3)) ∧
      ((fun m : ℕ ↦ 2 * Real.exp (1 / 4) * (2 * (n m - m : ℝ) * tau m / nu m) ^ 3)
        =Θ[Filter.atTop] (fun m : ℕ ↦ ((n m - m : ℝ) / Real.sqrt (m : ℝ)) ^ 3)) := by
  have ho := isLittleO_rpow_nu_div_tau hα
  have hcond : ∀ᶠ m in Filter.atTop, (n m - m : ℝ) ≤ nu m / (2 * tau m) := by
    have hbd := ho.bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [Filter.eventually_ge_atTop 1, hlo, hhi, hbd] with m hm _ hmhi hnorm
    have hnu_pos : 0 < nu m := nu_pos hm
    have htau_pos : 0 < tau m := tau_pos hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le α),
      Real.norm_of_nonneg (div_nonneg hnu_pos.le htau_pos.le)] at hnorm
    calc
      (n m - m : ℝ) ≤ (m : ℝ) ^ α := hmhi
      _ ≤ (1 / 2) * (nu m / tau m) := hnorm
      _ = nu m / (2 * tau m) := by ring
  have hev_est : ∀ᶠ m in Filter.atTop,
      |((n m - m).factorial : ℝ) / nu m ^ (n m - m) * ((n m).stirlingSecond m : ℝ) - 1 -
          ((Nat.choose (n m - m) 2 : ℕ) : ℝ) * (tauSq m / nu m ^ 2)| ≤
        2 * Real.exp (1 / 4) * (2 * (n m - m : ℝ) * tau m / nu m) ^ 3 := by
    filter_upwards [hlo, hcond] with m hm3 hmc
    exact stirlingSecond_noncentral_small_estimate hm3 hmc
  have hθ_ratio :
      (fun m : ℕ ↦ (n m - m : ℝ) * tau m / nu m) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (n m - m : ℝ) / Real.sqrt (m : ℝ)) := by
    have hinv := isTheta_nu_div_tau_sqrt.symm.inv
    have hmul := (isTheta_refl (fun m : ℕ ↦ (n m - m : ℝ)) Filter.atTop).mul hinv
    have hfun1 : (fun m : ℕ ↦ (n m - m : ℝ) * (Real.sqrt (m : ℝ))⁻¹) =
        fun m : ℕ ↦ (n m - m : ℝ) / Real.sqrt (m : ℝ) := by
      ext m; ring
    have hfun2 : (fun m : ℕ ↦ (n m - m : ℝ) * (nu m / tau m)⁻¹) =
        fun m : ℕ ↦ (n m - m : ℝ) * tau m / nu m := by
      ext m; rw [inv_div]; ring
    exact ⟨hmul.2.congr' (EventuallyEq.of_eq hfun2) (EventuallyEq.of_eq hfun1),
      hmul.1.congr' (EventuallyEq.of_eq hfun1) (EventuallyEq.of_eq hfun2)⟩
  have hθ_cube :
      (fun m : ℕ ↦ 2 * Real.exp (1 / 4) * (2 * (n m - m : ℝ) * tau m / nu m) ^ 3)
        =Θ[Filter.atTop] (fun m : ℕ ↦ ((n m - m : ℝ) / Real.sqrt (m : ℝ)) ^ 3) := by
    have hpow := (hθ_ratio.pow 3).const_mul_left (show (2 * Real.exp (1 / 4) * 2 ^ 3 : ℝ) ≠ 0 by
      positivity)
    have hfun : (fun m : ℕ ↦ 2 * Real.exp (1 / 4) * 2 ^ 3 *
        ((n m - m : ℝ) * tau m / nu m) ^ 3) =
        fun m : ℕ ↦ 2 * Real.exp (1 / 4) * (2 * (n m - m : ℝ) * tau m / nu m) ^ 3 := by
      ext m; ring
    exact ⟨hpow.1.congr' (EventuallyEq.of_eq hfun) EventuallyEq.rfl,
      hpow.2.congr' EventuallyEq.rfl (EventuallyEq.of_eq hfun)⟩
  have hbigO :
      (fun m : ℕ ↦
          ((n m - m).factorial : ℝ) / nu m ^ (n m - m) * ((n m).stirlingSecond m : ℝ) - 1 -
            ((Nat.choose (n m - m) 2 : ℕ) : ℝ) * (tauSq m / nu m ^ 2))
        =O[Filter.atTop] (fun m : ℕ ↦ ((n m - m : ℝ) / Real.sqrt (m : ℝ)) ^ 3) := by
    have h1 :
        (fun m : ℕ ↦
            ((n m - m).factorial : ℝ) / nu m ^ (n m - m) * ((n m).stirlingSecond m : ℝ) - 1 -
              ((Nat.choose (n m - m) 2 : ℕ) : ℝ) * (tauSq m / nu m ^ 2))
          =O[Filter.atTop]
            (fun m : ℕ ↦ 2 * Real.exp (1 / 4) * (2 * (n m - m : ℝ) * tau m / nu m) ^ 3) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 1, hlo, hev_est] with m hm hm3 hbd
      have hmn : m ≤ n m := by omega
      have hsub : 0 ≤ (n m : ℝ) - (m : ℝ) := sub_nonneg.2 (by exact_mod_cast hmn)
      have htau := (tau_pos hm).le
      have hnu := (nu_pos hm).le
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul]
      exact hbd
    exact h1.trans hθ_cube.isBigO
  exact ⟨hev_est, hbigO, hθ_cube⟩

/-- Equivalence of $n_m - m = o(\sqrt{m})$ and $n_m - m = o(\sqrt{n_m})$ when $m \le n_m$
eventually. -/
theorem isLittleO_sub_sqrt_iff {n : ℕ → ℕ} (hmn : ∀ᶠ m in Filter.atTop, m ≤ n m) :
    (fun m : ℕ ↦ (n m - m : ℝ)) =o[Filter.atTop] (fun m : ℕ ↦ Real.sqrt (m : ℝ)) ↔
      (fun m : ℕ ↦ (n m - m : ℝ)) =o[Filter.atTop] (fun m : ℕ ↦ Real.sqrt (n m : ℝ)) := by
  constructor
  · intro ho
    refine ho.trans_isBigO (IsBigO.of_bound 1 ?_)
    filter_upwards [hmn] with m hm
    rw [one_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  · intro ho
    have hbd := ho.bound (by norm_num : (0 : ℝ) < 1 / 2)
    have hle_two : ∀ᶠ m in Filter.atTop, Real.sqrt (n m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1, hmn, hbd] with m hm hm_le hnorm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hsub_nonneg : 0 ≤ (n m : ℝ) - (m : ℝ) := sub_nonneg.2 (by exact_mod_cast hm_le)
      rw [Real.norm_of_nonneg hsub_nonneg, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnorm
      have hsq : ((n m : ℝ) - (m : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * (n m : ℝ) := by
        have h := pow_le_pow_left₀ hsub_nonneg hnorm 2
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
        linarith
      have hn_le : (n m : ℝ) ≤ 4 * (m : ℝ) := by
        by_cases h1 : (n m : ℝ) - (m : ℝ) ≤ 1
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        · have h1' : 1 ≤ (n m : ℝ) - (m : ℝ) := le_of_not_ge h1
          have hlin : (n m : ℝ) - (m : ℝ) ≤ ((n m : ℝ) - (m : ℝ)) ^ 2 :=
            le_self_pow₀ h1' (by norm_num)
          linarith
      calc
        Real.sqrt (n m : ℝ) ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt hn_le
        _ = 2 * Real.sqrt (m : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    refine ho.trans_isBigO (IsBigO.of_bound 2 ?_)
    filter_upwards [hle_two] with m hm
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hm

/-- Exact finite moment expansion of $\frac{(n - m)!}{\nu_m^{n - m}} S(n, m)$ into leading
terms and standardized exponential-sum moments $\mathbb{E}[Z_m^j]$ for $1 \le m$ and
$2 \le n - m$. -/
theorem case1_exact_expansion {m n : ℕ} (hm : 1 ≤ m) (hnm : 2 ≤ n - m) :
    ((n - m).factorial : ℝ) / nu m ^ (n - m) * (n.stirlingSecond m : ℝ) =
      1 + ((Nat.choose (n - m) 2 : ℕ) : ℝ) * (tauSq m / nu m ^ 2) +
        ∑ j ∈ Finset.Icc 3 (n - m),
          ((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
            ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m := by
  linarith [factorial_mul_stirlingSecond_div_nu_pow_sub_eq_sum hm hnm]

/-- Each $j$-th term in `case1_exact_expansion`, including the standardized moment
$\mathbb{E}[Z_m^j]$, has order $O(((n_m - m) / \sqrt{m})^j)$ and vanishes as $m \to \infty$
when $j \ge 1$ and $n_m - m = o(\sqrt{m})$ (with the same bounds for its binomial/ratio
prefactor). -/
theorem case1_moser_wyman_term_isBigO (j : ℕ) (n : ℕ → ℕ) (hmn : ∀ᶠ m in Filter.atTop, m ≤ n m) :
    ((fun m : ℕ ↦
        ((Nat.choose (n m - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
          ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m)
        =O[Filter.atTop] (fun m : ℕ ↦ ((n m - m : ℝ) / Real.sqrt (m : ℝ)) ^ j)) ∧
      (1 ≤ j →
        (fun m : ℕ ↦ (n m - m : ℝ)) =o[Filter.atTop] (fun m : ℕ ↦ Real.sqrt (m : ℝ)) →
        (fun m : ℕ ↦
          ((Nat.choose (n m - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
            ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m)
          =o[Filter.atTop] (fun _ ↦ (1 : ℝ))) ∧
      ((fun m : ℕ ↦ ((Nat.choose (n m - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j)
        =O[Filter.atTop] (fun m : ℕ ↦ ((n m - m : ℝ) / Real.sqrt (m : ℝ)) ^ j)) ∧
      (1 ≤ j →
        (fun m : ℕ ↦ (n m - m : ℝ)) =o[Filter.atTop] (fun m : ℕ ↦ Real.sqrt (m : ℝ)) →
        (fun m : ℕ ↦ ((Nat.choose (n m - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j)
          =o[Filter.atTop] (fun _ ↦ (1 : ℝ))) := by
  have hθ :
      (fun m : ℕ ↦ (n m - m : ℝ) * (tau m / nu m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (n m - m : ℝ) / Real.sqrt (m : ℝ)) := by
    have hinv := isTheta_nu_div_tau_sqrt.symm.inv
    have hmul := (isTheta_refl (fun m : ℕ ↦ (n m - m : ℝ)) Filter.atTop).mul hinv
    have hfun1 : (fun m : ℕ ↦ (n m - m : ℝ) * (Real.sqrt (m : ℝ))⁻¹) =
        fun m : ℕ ↦ (n m - m : ℝ) / Real.sqrt (m : ℝ) := by
      ext m; ring
    have hfun2 : (fun m : ℕ ↦ (n m - m : ℝ) * (nu m / tau m)⁻¹) =
        fun m : ℕ ↦ (n m - m : ℝ) * (tau m / nu m) := by
      ext m; rw [inv_div]
    exact ⟨hmul.2.congr' (EventuallyEq.of_eq hfun2) (EventuallyEq.of_eq hfun1),
      hmul.1.congr' (EventuallyEq.of_eq hfun1) (EventuallyEq.of_eq hfun2)⟩
  have hbigO_base :
      (fun m : ℕ ↦ ((Nat.choose (n m - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j)
        =O[Filter.atTop] (fun m : ℕ ↦ ((n m - m : ℝ) * (tau m / nu m)) ^ j) := by
    refine IsBigO.of_bound ((j.factorial : ℝ)⁻¹) ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hmn] with m hm hm_le
    have htau := (tau_pos hm).le
    have hnu := (nu_pos hm).le
    have hsub : 0 ≤ (n m : ℝ) - (m : ℝ) := sub_nonneg.2 (by exact_mod_cast hm_le)
    have hch :
        ((Nat.choose (n m - m) j : ℕ) : ℝ) ≤ (n m - m : ℝ) ^ j / (j.factorial : ℝ) := by
      have h0 :
          ((Nat.choose (n m - m) j : ℕ) : ℝ) ≤ ((n m - m : ℕ) : ℝ) ^ j / (j.factorial : ℝ) := by
        exact_mod_cast Nat.choose_le_pow_div j (n m - m)
      rwa [Nat.cast_sub hm_le] at h0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_pow]
    calc
      ((Nat.choose (n m - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j
          ≤ ((n m - m : ℝ) ^ j / (j.factorial : ℝ)) * (tau m / nu m) ^ j :=
        mul_le_mul_of_nonneg_right hch (by positivity)
      _ = (j.factorial : ℝ)⁻¹ * ((n m - m : ℝ) ^ j * (tau m / nu m) ^ j) := by ring
  have hbigO := hbigO_base.trans (hθ.pow j).isBigO
  have hmom_bigO :
      (fun m : ℕ ↦ ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m) =O[Filter.atTop]
        (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound ((j.factorial : ℝ) * 2 ^ (j + 1) * Real.exp (1 / 4)) ?_
    filter_upwards with m
    rw [Real.norm_eq_abs, norm_one, mul_one]
    exact abs_integral_pow_standardizedExpWeightedSum_le m j
  have hfull_bigO :
      (fun m : ℕ ↦
          ((Nat.choose (n m - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
            ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m)
        =O[Filter.atTop] (fun m ↦ ((n m - m : ℝ) / Real.sqrt (m : ℝ)) ^ j) := by
    simpa only [mul_one] using hbigO.mul hmom_bigO
  have hpow :
      1 ≤ j → (fun m : ℕ ↦ (n m - m : ℝ)) =o[Filter.atTop] (fun m : ℕ ↦ Real.sqrt (m : ℝ)) →
        (fun m : ℕ ↦ ((n m - m : ℝ) / Real.sqrt (m : ℝ)) ^ j) =o[Filter.atTop]
          (fun _ ↦ (1 : ℝ)) := by
    intro hj ho
    have hdiv : (fun m : ℕ ↦ (n m - m : ℝ) / Real.sqrt (m : ℝ)) =o[Filter.atTop]
        (fun _ ↦ (1 : ℝ)) := by
      rw [isLittleO_iff_tendsto (fun m h0 ↦ absurd h0 one_ne_zero)]
      simpa only [div_one] using ho.tendsto_div_nhds_zero
    have hj_pos : 0 < j := by omega
    simpa only [one_pow] using hdiv.pow hj_pos
  exact ⟨hfull_bigO, fun hj ho ↦ hfull_bigO.trans_isLittleO (hpow hj ho),
    hbigO, fun hj ho ↦ hbigO.trans_isLittleO (hpow hj ho)⟩

end Case1

/-! ### Case 2: Large Non-Central Regime $n - m \ge m \log(m R_m)$ -/

section Case2

private lemma genHarmonic_two_le_two (m : ℕ) : Harmonic.genHarmonic m 2 ≤ 2 := by
  have hmain : ∀ k : ℕ, 1 ≤ k →
      ∑ i ∈ Finset.range k, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (k : ℝ) := by
    intro k hk
    induction hk with
    | refl => norm_num
    | @step k hk ih =>
      rw [Finset.sum_range_succ]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hstep : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
        rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne']
        have hnum : 1 * ((k : ℝ) + 1) - (k : ℝ) * 1 = 1 := by ring
        rw [hnum]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      push_cast
      linarith
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Harmonic.genHarmonic_natCast_eq_sum_range]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hle := hmain m hm
    have hinv_pos : 0 < 1 / (m : ℝ) := by positivity
    linarith

/-- Large-$(n - m)$ non-central regime: if $R_m \to \infty$ and $n_m - m \ge m \log(m R_m)$
eventually, then eventually $n_m > m H_m$, the squared ratio $(m / (n_m - m H_m))^2$ is
strictly less than $(\log R_m)^{-2}$ (opposite to a lower bound of order $(\log R_m)^{-2}$),
and `abs_factorial_mul_stirlingSecond_div_pow_sub_one_le` gives
$\left|\frac{m!}{m^{n_m}} S(n_m, m) - 1\right| \le 2 (\log R_m)^{-2}$. -/
theorem case2_noncentral_large_estimate {R : ℕ → ℝ}
    (hR : Filter.Tendsto R Filter.atTop Filter.atTop) {n : ℕ → ℕ}
    (hn : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) * Real.log ((m : ℝ) * R m) ≤ (n m : ℝ) - (m : ℝ)) :
    (∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) * (harmonic m : ℝ) < (n m : ℝ)) ∧
      (∀ᶠ m : ℕ in Filter.atTop,
        ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 < (Real.log (R m))⁻¹ ^ 2) ∧
      (∀ᶠ m : ℕ in Filter.atTop,
        |(m.factorial : ℝ) / (m : ℝ) ^ n m * ((n m).stirlingSecond m : ℝ) - 1| ≤
          2 * (Real.log (R m))⁻¹ ^ 2) := by
  have hlogR : ∀ᶠ m : ℕ in Filter.atTop, 1 < Real.log (R m) := by
    have hgt := hR.eventually_gt_atTop (Real.exp 1)
    filter_upwards [hgt] with m hm
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hm
  have hR_pos : ∀ᶠ m : ℕ in Filter.atTop, 1 < R m := hR.eventually_gt_atTop 1
  have hgap : ∀ᶠ m : ℕ in Filter.atTop,
      (m : ℝ) * Real.log (R m) < (n m : ℝ) - (m : ℝ) * (harmonic m : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, hR_pos, hn] with m hm hRm hnm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hharm := Real.harmonic_lt_one_add_log hm
    have hlog_mul : Real.log ((m : ℝ) * R m) = Real.log (m : ℝ) + Real.log (R m) :=
      Real.log_mul hm_pos.ne' (by linarith)
    rw [hlog_mul] at hnm
    nlinarith
  have hmn : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) * (harmonic m : ℝ) < (n m : ℝ) := by
    filter_upwards [hgap, hlogR, Filter.eventually_ge_atTop 2] with m hg hl hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hpos : 0 < (m : ℝ) * Real.log (R m) := mul_pos hm_pos (by linarith)
    linarith
  have hsq_lt : ∀ᶠ m : ℕ in Filter.atTop,
      ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 < (Real.log (R m))⁻¹ ^ 2 := by
    filter_upwards [hgap, hlogR, Filter.eventually_ge_atTop 2] with m hg hl hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hl_pos : 0 < Real.log (R m) := by linarith
    have hden_pos : 0 < (n m : ℝ) - (m : ℝ) * (harmonic m : ℝ) := by nlinarith
    have hlt1 : (m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ)) < (Real.log (R m))⁻¹ := by
      rw [div_lt_iff₀ hden_pos, mul_comm, ← div_eq_mul_inv, lt_div_iff₀ hl_pos]
      exact hg
    have hratio_nonneg : 0 ≤ (m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ)) :=
      div_nonneg hm_pos.le hden_pos.le
    exact sq_lt_sq' (by linarith [inv_pos.2 hl_pos]) hlt1
  have hbd : ∀ᶠ m : ℕ in Filter.atTop,
      |(m.factorial : ℝ) / (m : ℝ) ^ n m * ((n m).stirlingSecond m : ℝ) - 1| ≤
        2 * (Real.log (R m))⁻¹ ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2, hmn, hsq_lt] with m hm hlt hsq
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hharm_nonneg : (0 : ℝ) ≤ (harmonic m : ℝ) := by
      rw [← Real.sum_Icc_one_div_eq_harmonic]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have h1 : |(m.factorial : ℝ) / (m : ℝ) ^ n m * ((n m).stirlingSecond m : ℝ) - 1| ≤
        ((m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ)) /
          ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2 :=
      abs_factorial_mul_stirlingSecond_div_pow_sub_one_le hm hlt.le
    have hden_pos : 0 < (n m : ℝ) - (m : ℝ) * (harmonic m : ℝ) := sub_pos.2 hlt
    have hnum_le : (m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ) ≤
        2 * (m : ℝ) ^ 2 := by
      have hg := genHarmonic_two_le_two m
      nlinarith [sq_nonneg (m : ℝ), mul_nonneg hm_pos.le hharm_nonneg]
    have hden_le : ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ)) ^ 2 ≤
        ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    calc
      |(m.factorial : ℝ) / (m : ℝ) ^ n m * ((n m).stirlingSecond m : ℝ) - 1|
          ≤ ((m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ)) /
              ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2 := h1
      _ ≤ (2 * (m : ℝ) ^ 2) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ)) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hden_pos) hden_le
      _ = 2 * ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 := by
          rw [div_pow]; ring
      _ ≤ 2 * (Real.log (R m))⁻¹ ^ 2 := by gcongr
  exact ⟨hmn, hsq_lt, hbd⟩

/-- Sequence counterexample in the large-$(n - m)$ non-central regime: taking $R_m = m$ and
$n_m = m^2 + m$ satisfies $R_m \to \infty$ and $n_m - m \ge m \log(m R_m)$ eventually, yet
$\left(\frac{m}{n_m - m H_m}\right)^2 / (\log R_m)^{-2} \to 0$, disproving a lower bound of
order $(\log R_m)^{-2}$. -/
theorem case2_lower_bound_counterexample :
    let R : ℕ → ℝ := fun m ↦ (m : ℝ)
    let n : ℕ → ℕ := fun m ↦ m ^ 2 + m
    Filter.Tendsto R Filter.atTop Filter.atTop ∧
      (∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) * Real.log ((m : ℝ) * R m) ≤ (n m : ℝ) - (m : ℝ)) ∧
      Filter.Tendsto
        (fun m : ℕ ↦
          ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 / (Real.log (R m))⁻¹ ^ 2)
        Filter.atTop (𝓝 0) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in Filter.atTop,
        c * (Real.log (R m))⁻¹ ^ 2 ≤
          ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 := by
  intro R n
  have hR : Filter.Tendsto R Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  have hlog_le : ∀ m : ℕ, 2 ≤ m → Real.log ((m : ℝ) * (m : ℝ)) ≤ (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hsqrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hm_pos)
    rw [Real.log_sqrt hm_pos.le] at hsqrt
    have hmul : Real.log ((m : ℝ) * (m : ℝ)) = 2 * Real.log (m : ℝ) := by
      rw [Real.log_mul hm_pos.ne' hm_pos.ne']; ring
    have h4 : (4 : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) + 4 := by
      nlinarith [sq_nonneg (Real.sqrt (m : ℝ) - 2), Real.sq_sqrt hm_pos.le]
    linarith
  have hn_cond :
      ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) * Real.log ((m : ℝ) * R m) ≤ (n m : ℝ) - (m : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have h1 := hlog_le m hm
    have heq : (n m : ℝ) - (m : ℝ) = (m : ℝ) * (m : ℝ) := by
      dsimp only [n]; push_cast; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
  have hlim_ratio :
      Filter.Tendsto
        (fun m : ℕ ↦
          ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 / (Real.log (R m))⁻¹ ^ 2)
        Filter.atTop (𝓝 0) := by
    have h_ub : ∀ᶠ m : ℕ in Filter.atTop,
        ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 / (Real.log (R m))⁻¹ ^ 2 ≤
          16 / (m : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 10] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
      have hharm : (harmonic m : ℝ) < 1 + Real.log (m : ℝ) :=
        Real.harmonic_lt_one_add_log (by omega)
      have hlog_lt : Real.log (m : ℝ) ≤ (m : ℝ) / 2 := by
        have hsqrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hm_pos)
        rw [Real.log_sqrt hm_pos.le] at hsqrt
        have hsq : 4 * Real.sqrt (m : ℝ) ≤ (m : ℝ) + 4 := by
          nlinarith [sq_nonneg (Real.sqrt (m : ℝ) - 2), Real.sq_sqrt hm_pos.le]
        linarith
      have hden_ge : (m : ℝ) ^ 2 / 2 ≤ (n m : ℝ) - (m : ℝ) * (harmonic m : ℝ) := by
        have heq : (n m : ℝ) = (m : ℝ) ^ 2 + (m : ℝ) := by dsimp only [n]; push_cast; ring
        rw [heq]
        nlinarith
      have hden_pos : 0 < (n m : ℝ) - (m : ℝ) * (harmonic m : ℝ) := by
        have : (0 : ℝ) < (m : ℝ) ^ 2 / 2 := by positivity
        linarith
      have hratio_le : (m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ)) ≤ 2 / (m : ℝ) := by
        rw [div_le_div_iff₀ hden_pos hm_pos]
        linarith
      have hlog_m_le : Real.log (R m) ≤ 2 * Real.sqrt (m : ℝ) := by
        dsimp only [R]
        have hsqrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hm_pos)
        rw [Real.log_sqrt hm_pos.le] at hsqrt
        linarith
      have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      have hlog_pos : 0 < Real.log (R m) := Real.log_pos hm1
      have hsq1 : ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 ≤ 4 / (m : ℝ) ^ 2 := by
        calc
          ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 ≤ (2 / (m : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith [div_nonneg hm_pos.le hden_pos.le, div_pos two_pos hm_pos])
              hratio_le
          _ = 4 / (m : ℝ) ^ 2 := by ring
      have hsq2 : (Real.log (R m)) ^ 2 ≤ 4 * (m : ℝ) := by
        calc
          (Real.log (R m)) ^ 2 ≤ (2 * Real.sqrt (m : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith) hlog_m_le
          _ = 4 * (Real.sqrt (m : ℝ)) ^ 2 := by ring
          _ = 4 * (m : ℝ) := by rw [Real.sq_sqrt hm_pos.le]
      calc
        ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 / (Real.log (R m))⁻¹ ^ 2
            = ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 * (Real.log (R m)) ^ 2 := by
              rw [inv_pow, div_inv_eq_mul]
        _ ≤ (4 / (m : ℝ) ^ 2) * (4 * (m : ℝ)) :=
            mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)
        _ = 16 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
    have h16_lim : Filter.Tendsto (fun m : ℕ ↦ (16 : ℝ) / (m : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h16_lim
      (Filter.Eventually.of_forall fun _ ↦ by positivity) h_ub
  refine ⟨hR, hn_cond, hlim_ratio, ?_⟩
  rintro ⟨c, hc_pos, hce⟩
  have hge_c : ∀ᶠ m : ℕ in Filter.atTop,
      c ≤ ((m : ℝ) / ((n m : ℝ) - (m : ℝ) * (harmonic m : ℝ))) ^ 2 / (Real.log (R m))⁻¹ ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2, hce] with m hm hle
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hlog_pos : 0 < Real.log (R m) := Real.log_pos hm1
    have hinv_pos : 0 < (Real.log (R m))⁻¹ ^ 2 := by positivity
    exact (le_div_iff₀ hinv_pos).2 hle
  have hlim_ge : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_ratio hge_c
  linarith

end Case2

end

end Papers.arxiv_2407_08246
