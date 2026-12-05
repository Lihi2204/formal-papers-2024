module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora A. F. Albanez, Maicon Jose
   Benvenutti, Samuel Little, Jing Tian, "Parameter Analysis in Continuous Data Assimilation for
   Various Turbulence Models", arXiv:2409.03042 (v1), https://arxiv.org/abs/2409.03042. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integral and Differential Gronwall Inequalities

This module formalizes the integral-average Gronwall inequality (`Lemma \ref{Gronwall}`,
`09-03.tex:327-342` and Appendix `09-03.tex:943-965`) together with the constant-forcing
differential Gronwall decay estimate used in `Lemma \ref{lem1}` (`09-03.tex:371-379`).

## Main declarations

* `Papers.«arxiv-2409.03042».gronwall_integral_bound`: if $\xi'(t) + C\xi(t) \le \beta(t)$ for
  all $t \ge t_0$ with $\beta \ge 0$ locally integrable and
  $\sup_{t \ge t_0} \int_t^{t+T} \beta(s)\,ds \le M$, then
  $\xi(t) \le e^{-C(t - t_0)}\xi(t_0) + M \frac{e^{2CT}}{e^{CT} - 1}$ for all $t \ge t_0$.
* `Papers.«arxiv-2409.03042».differential_gronwall_decay`: constant-source Gronwall decay
  $\xi(t) \le e^{-C(t - t_0)}\xi(t_0) + B / C$.

## Source correspondence

* `Lemma \ref{Gronwall}` (`09-03.tex:327-342`, Appendix `09-03.tex:943-965`):
  `gronwall_integral_bound`.
* `Lemma \ref{lem1}` (`09-03.tex:371-379`): `differential_gronwall_decay`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_03042

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval

private lemma hasDerivAt_exp_mul_shift (C t : ℝ) (ξ ξ' : ℝ → ℝ) {s : ℝ}
    (hξ : HasDerivAt ξ (ξ' s) s) :
    HasDerivAt (fun r ↦ Real.exp (C * (r - t)) * ξ r)
      (Real.exp (C * (s - t)) * (ξ' s + C * ξ s)) s := by
  have hexp : HasDerivAt (fun r ↦ Real.exp (C * (r - t))) (Real.exp (C * (s - t)) * C) s := by
    have hlin : HasDerivAt (fun r ↦ C * (r - t)) C s := by
      simpa using ((hasDerivAt_id s).sub_const t).const_mul C
    exact (Real.hasDerivAt_exp (C * (s - t))).comp s hlin
  convert hexp.mul hξ using 1
  ring

private lemma intervalIntegral_split_nat (f : ℝ → ℝ) (t₀ T : ℝ) (n : ℕ)
    (hf : ∀ k < n, IntervalIntegrable f volume
      (t₀ + (k : ℝ) * T) (t₀ + ((k + 1 : ℕ) : ℝ) * T)) :
    ∫ s in t₀..(t₀ + (n : ℝ) * T), f s =
      ∑ k ∈ Finset.range n,
        ∫ s in (t₀ + (k : ℝ) * T)..(t₀ + ((k + 1 : ℕ) : ℝ) * T), f s := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_int : IntervalIntegrable f volume t₀ (t₀ + (m : ℝ) * T) := by
      clear ih
      induction m with
      | zero => simp
      | succ p ihp =>
        have hp := ihp fun k hk ↦ hf k (by omega)
        have hlast := hf p (by omega)
        exact hp.trans hlast
    have hlast := hf m (Nat.lt_succ_self m)
    rw [← intervalIntegral.integral_add_adjacent_intervals hm_int hlast,
      ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk), Finset.sum_range_succ]

private lemma gronwall_exp_integral_step {t₀ C : ℝ} {ξ ξ' β : ℝ → ℝ}
    (hξ_deriv : ∀ t ≥ t₀, HasDerivAt ξ (ξ' t) t)
    (hξ'_int : ∀ a b, t₀ ≤ a → a ≤ b → IntervalIntegrable ξ' volume a b)
    (hβ_int : ∀ a b, t₀ ≤ a → a ≤ b → IntervalIntegrable β volume a b)
    (hineq : ∀ t ≥ t₀, ξ' t + C * ξ t ≤ β t) {t : ℝ} (ht : t₀ ≤ t) :
    ξ t ≤ Real.exp (-C * (t - t₀)) * ξ t₀ +
      ∫ s in t₀..t, Real.exp (C * (s - t)) * β s := by
  have hξ_cont : ContinuousOn ξ (Ici t₀) := fun s hs ↦
    (hξ_deriv s hs).continuousAt.continuousWithinAt
  have hd : ∀ s ∈ uIcc t₀ t,
      HasDerivAt (fun r ↦ Real.exp (C * (r - t)) * ξ r)
        (Real.exp (C * (s - t)) * (ξ' s + C * ξ s)) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact hasDerivAt_exp_mul_shift C t ξ ξ' (hξ_deriv s hs.1)
  have hcont_exp : Continuous (fun s ↦ Real.exp (C * (s - t))) := by fun_prop
  have hint_lhs : IntervalIntegrable
      (fun s ↦ Real.exp (C * (s - t)) * (ξ' s + C * ξ s)) volume t₀ t := by
    have hξ_int : IntervalIntegrable (fun s ↦ C * ξ s) volume t₀ t :=
      (hξ_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable.const_mul
        C
    exact ((hξ'_int t₀ t le_rfl ht).add hξ_int).continuousOn_mul hcont_exp.continuousOn
  have hint_rhs : IntervalIntegrable
      (fun s ↦ Real.exp (C * (s - t)) * β s) volume t₀ t :=
    (hβ_int t₀ t le_rfl ht).continuousOn_mul hcont_exp.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_lhs
  have hmono : ∫ s in t₀..t, Real.exp (C * (s - t)) * (ξ' s + C * ξ s) ≤
      ∫ s in t₀..t, Real.exp (C * (s - t)) * β s := by
    refine intervalIntegral.integral_mono_on ht hint_lhs hint_rhs fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left (hineq s hs.1) (Real.exp_nonneg _)
  have h0 : Real.exp (C * (t - t)) * ξ t = ξ t := by simp
  have h1 : Real.exp (C * (t₀ - t)) = Real.exp (-C * (t - t₀)) := by
    rw [show C * (t₀ - t) = -C * (t - t₀) by ring]
  rw [h0, h1] at hftc
  linarith

/-- Integral-average Gronwall inequality (`Lemma \ref{Gronwall}`, `09-03.tex:327-342`).
If $\xi'(t) + C\xi(t) \le \beta(t)$ for all $t \ge t_0$ with $\beta \ge 0$ locally integrable and
$\int_t^{t+T} \beta(s)\,ds \le M$ for all $t \ge t_0$, then
$\xi(t) \le e^{-C(t - t_0)}\xi(t_0) + M \frac{e^{2CT}}{e^{CT} - 1}$ for all $t \ge t_0$. -/
theorem gronwall_integral_bound {t₀ C M T : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hT : 0 < T)
    {ξ ξ' β : ℝ → ℝ}
    (hξ_deriv : ∀ t ≥ t₀, HasDerivAt ξ (ξ' t) t)
    (hξ'_int : ∀ a b, t₀ ≤ a → a ≤ b → IntervalIntegrable ξ' volume a b)
    (hβ_nonneg : ∀ t ≥ t₀, 0 ≤ β t)
    (hβ_int : ∀ a b, t₀ ≤ a → a ≤ b → IntervalIntegrable β volume a b)
    (hβ_sup : ∀ t ≥ t₀, ∫ s in t..(t + T), β s ≤ M)
    (hineq : ∀ t ≥ t₀, ξ' t + C * ξ t ≤ β t) :
    ∀ t ≥ t₀, ξ t ≤ Real.exp (-C * (t - t₀)) * ξ t₀ +
      M * (Real.exp (2 * C * T) / (Real.exp (C * T) - 1)) := by
  intro t ht
  have hbase := gronwall_exp_integral_step hξ_deriv hξ'_int hβ_int hineq ht
  set k₀ : ℕ := ⌊(t - t₀) / T⌋₊ + 1
  have hq_nonneg : 0 ≤ (t - t₀) / T := div_nonneg (sub_nonneg.mpr ht) hT.le
  have hk_low : t₀ + ((k₀ - 1 : ℕ) : ℝ) * T ≤ t := by
    have hfl : (⌊(t - t₀) / T⌋₊ : ℝ) ≤ (t - t₀) / T := Nat.floor_le hq_nonneg
    have hmul := (le_div_iff₀ hT).mp hfl
    have hk_eq : ((k₀ - 1 : ℕ) : ℝ) = (⌊(t - t₀) / T⌋₊ : ℝ) := by simp [k₀]
    rw [hk_eq]
    linarith
  have hk_high : t ≤ t₀ + (k₀ : ℝ) * T := by
    have hfl : (t - t₀) / T < (k₀ : ℝ) := by
      simpa [k₀, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((t - t₀) / T)
    have hmul := (div_lt_iff₀ hT).mp hfl
    linarith
  have hcont_exp : Continuous (fun s ↦ Real.exp (C * (s - t))) := by fun_prop
  have h_ext_int : ∀ a b, t₀ ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ Real.exp (C * (s - t)) * β s) volume a b := fun a b ha hab ↦
    (hβ_int a b ha hab).continuousOn_mul hcont_exp.continuousOn
  have hint_le_k0 : ∫ s in t₀..t, Real.exp (C * (s - t)) * β s ≤
      ∫ s in t₀..(t₀ + (k₀ : ℝ) * T), Real.exp (C * (s - t)) * β s := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (h_ext_int t₀ t le_rfl ht) (h_ext_int t (t₀ + (k₀ : ℝ) * T) ht hk_high)
    have htail_nonneg : 0 ≤ ∫ s in t..(t₀ + (k₀ : ℝ) * T), Real.exp (C * (s - t)) * β s := by
      refine intervalIntegral.integral_nonneg hk_high fun s hs ↦ ?_
      exact mul_nonneg (Real.exp_nonneg _) (hβ_nonneg s (ht.trans hs.1))
    linarith
  have hsplit := intervalIntegral_split_nat (fun s ↦ Real.exp (C * (s - t)) * β s) t₀ T k₀
    fun k _ ↦ h_ext_int (t₀ + (k : ℝ) * T) (t₀ + ((k + 1 : ℕ) : ℝ) * T)
      (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hT.le])
      (by push_cast; linarith)
  have hterm_le : ∀ k ∈ Finset.range k₀,
      ∫ s in (t₀ + (k : ℝ) * T)..(t₀ + ((k + 1 : ℕ) : ℝ) * T),
        Real.exp (C * (s - t)) * β s ≤
      M * Real.exp (C * (((k + 2 : ℝ) - (k₀ : ℝ)) * T)) := by
    intro k hk
    have ha : t₀ ≤ t₀ + (k : ℝ) * T := by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hT.le]
    have hab : t₀ + (k : ℝ) * T ≤ t₀ + ((k + 1 : ℕ) : ℝ) * T := by push_cast; linarith
    have hexp_bound : ∀ s ∈ Icc (t₀ + (k : ℝ) * T) (t₀ + ((k + 1 : ℕ) : ℝ) * T),
        Real.exp (C * (s - t)) * β s ≤
          Real.exp (C * (((k + 2 : ℝ) - (k₀ : ℝ)) * T)) * β s := by
      intro s hs
      have hk_sub : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
        rw [Nat.cast_sub (by simp [k₀]), Nat.cast_one]
      have hs_sub : s - t ≤ ((k + 2 : ℝ) - (k₀ : ℝ)) * T := by
        have hs_hi : s ≤ t₀ + ((k : ℝ) + 1) * T := by simpa [Nat.cast_add, Nat.cast_one] using hs.2
        rw [hk_sub] at hk_low
        linarith
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_sub hC.le))
        (hβ_nonneg s (ha.trans hs.1))
    have hmono := intervalIntegral.integral_mono_on hab
      (h_ext_int _ _ ha hab)
      ((hβ_int _ _ ha hab).const_mul _) hexp_bound
    rw [intervalIntegral.integral_const_mul] at hmono
    have hshift : t₀ + ((k + 1 : ℕ) : ℝ) * T = (t₀ + (k : ℝ) * T) + T := by
      push_cast; ring
    have hsup := hβ_sup (t₀ + (k : ℝ) * T) ha
    rw [← hshift] at hsup
    calc ∫ s in (t₀ + (k : ℝ) * T)..(t₀ + ((k + 1 : ℕ) : ℝ) * T),
          Real.exp (C * (s - t)) * β s
        ≤ Real.exp (C * (((k + 2 : ℝ) - (k₀ : ℝ)) * T)) *
            ∫ s in (t₀ + (k : ℝ) * T)..(t₀ + ((k + 1 : ℕ) : ℝ) * T), β s := hmono
      _ ≤ Real.exp (C * (((k + 2 : ℝ) - (k₀ : ℝ)) * T)) * M :=
            mul_le_mul_of_nonneg_left hsup (Real.exp_nonneg _)
      _ = M * Real.exp (C * (((k + 2 : ℝ) - (k₀ : ℝ)) * T)) := mul_comm _ _
  have hsum_le : ∑ k ∈ Finset.range k₀,
      ∫ s in (t₀ + (k : ℝ) * T)..(t₀ + ((k + 1 : ℕ) : ℝ) * T),
        Real.exp (C * (s - t)) * β s ≤
      M * (Real.exp (2 * C * T) / (Real.exp (C * T) - 1)) := by
    have h1 := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM)
    set r : ℝ := Real.exp (C * T)
    have hr_gt : 1 < r := Real.one_lt_exp_iff.mpr (mul_pos hC hT)
    have hr_sub : 0 < r - 1 := sub_pos.mpr hr_gt
    have hrew : ∀ k : ℕ, Real.exp (C * (((k + 2 : ℝ) - (k₀ : ℝ)) * T)) =
        Real.exp (C * ((2 - (k₀ : ℝ)) * T)) * r ^ k := fun k ↦ by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    have hgeom : (∑ k ∈ Finset.range k₀, r ^ k) = (r ^ k₀ - 1) / (r - 1) := by
      rw [eq_div_iff hr_sub.ne']
      induction k₀ with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
    simp_rw [hrew, ← Finset.mul_sum, hgeom]
    have hprod : Real.exp (C * ((2 - (k₀ : ℝ)) * T)) * (r ^ k₀ - 1) =
        Real.exp (2 * C * T) - Real.exp (C * ((2 - (k₀ : ℝ)) * T)) := by
      have hrk : r ^ k₀ = Real.exp ((k₀ : ℝ) * (C * T)) := by
        rw [← Real.exp_nat_mul]
      rw [hrk, mul_sub, mul_one, ← Real.exp_add]
      rw [show 2 * C * T = C * ((2 - (k₀ : ℝ)) * T) + (k₀ : ℝ) * (C * T) by ring]
    rw [mul_div_assoc', hprod, div_le_div_iff_of_pos_right hr_sub]
    linarith [Real.exp_pos (C * ((2 - (k₀ : ℝ)) * T))]
  linarith

/-- Constant-source differential Gronwall decay inequality (`09-03.tex:371-379`). -/
theorem differential_gronwall_decay {t₀ C B : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    {ξ ξ' : ℝ → ℝ}
    (hξ_deriv : ∀ t ≥ t₀, HasDerivAt ξ (ξ' t) t)
    (hξ'_int : ∀ a b, t₀ ≤ a → a ≤ b → IntervalIntegrable ξ' volume a b)
    (hineq : ∀ t ≥ t₀, ξ' t + C * ξ t ≤ B) :
    ∀ t ≥ t₀, ξ t ≤ Real.exp (-C * (t - t₀)) * ξ t₀ + B / C := by
  intro t ht
  have hbase := gronwall_exp_integral_step hξ_deriv hξ'_int
    (fun _ _ _ _ ↦ intervalIntegrable_const) hineq ht
  have hcont_exp : Continuous (fun s ↦ Real.exp (C * (s - t))) := by fun_prop
  have hd : ∀ s ∈ uIcc t₀ t,
      HasDerivAt (fun r ↦ (B / C) * Real.exp (C * (r - t)))
        (Real.exp (C * (s - t)) * B) s := by
    intro s _
    have hexp : HasDerivAt (fun r ↦ Real.exp (C * (r - t))) (Real.exp (C * (s - t)) * C) s := by
      have hlin : HasDerivAt (fun r ↦ C * (r - t)) C s := by
        simpa using ((hasDerivAt_id s).sub_const t).const_mul C
      exact (Real.hasDerivAt_exp (C * (s - t))).comp s hlin
    convert hexp.const_mul (B / C) using 1
    field_simp [hC.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const.continuousOn_mul hcont_exp.continuousOn)
  rw [hftc] at hbase
  have hpos : 0 ≤ (B / C) * Real.exp (C * (t₀ - t)) :=
    mul_nonneg (div_nonneg hB hC.le) (Real.exp_nonneg _)
  have ht0 : Real.exp (C * (t - t)) = 1 := by simp
  have h1 : Real.exp (C * (t₀ - t)) = Real.exp (-C * (t - t₀)) := by
    rw [show C * (t₀ - t) = -C * (t - t₀) by ring]
  rw [ht0, mul_one, h1] at hbase
  rw [h1] at hpos
  linarith

end Papers.arxiv_2409_03042
