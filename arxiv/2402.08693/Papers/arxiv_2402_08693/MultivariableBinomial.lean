module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu, "Accelerating the
   Hypergeometric Function with the Beta Integral to Derive New Infinite Series for $\pi$ and
   Values of the Gamma Function", arXiv:2402.08693, https://arxiv.org/abs/2402.08693v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08693.BetaAcceleration

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Multivariable Acceleration and Central Binomial Series Identities

This module formalizes Section 3 of `main.tex` ("Multivariable
Values of P(x) and Q(x) for Infinite Series", equations (3.1)–(3.9)): the seed integral and
series for $(w - x(1-x))^{-1}$, cubic and quintic polynomial-division acceleration seeds,
repaired generating-function and trisection identities (equations (3.4) and (3.5)) with explicit
counterexamples to the unamended source formulas, and closed-form evaluations of accelerated
$\binom{6n}{3n}$ and $\binom{10n}{5n}$ central binomial series (equations (3.6), (3.7), and (3.9)).

## Main declarations

- `hasSum_inv_pow_centralBinom`, `tsum_inv_pow_centralBinom`, `integral_inv_sub_mul_one_sub`, and
  `integral_inv_sub_mul_one_sub_eq_tsum`: equations (3.1) and (3.2).
- `integral_cubic_accel_seed`: cubic polynomial-division acceleration seed (equation (3.3)).
- `eq_3_4_counterexample` and `tsum_pow_div_centralBinom_repaired`: counterexample at $w = 0$
  and repaired central binomial generating function (equation (3.4)).
- `eq_3_5_counterexample` and `tsum_centralBinom_trisection_repaired`: counterexample at
  $w = 1/2, r = 0$ and repaired trisection identity (equation (3.5)).
- `tsum_centralBinom_6n_identity` and `tsum_centralBinom_6n_closed_form`: equations (3.6) and
  (3.7).
- `integral_quintic_accel_seed`, `tsum_centralBinom_10n_identity`, and
  `tsum_centralBinom_10n_closed_form`: equations (3.8) and (3.9).

## Source correspondence

- `main.tex` (`arXiv:2402.08693`, CC BY 4.0): Section 3,
  equations (3.1)–(3.9).

## Formalization Notes

- Equation (3.4) (`main.tex`, line 306) prints leading rational
  term $w^2 / (4 - w^2)$ instead of $4 / (4 - w^2)$ (`eq_3_4_counterexample`).
- Equation (3.5) (`main.tex`, line 321) prints leading term
  $2 w^2$ instead of $2 w$ (`eq_3_5_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2402_08693

open Filter MeasureTheory Set
open scoped Topology Nat

/-! ### Central Binomial Helpers and Power-Series Differentiation -/

private lemma centralBinom_mul_factorial_sq (n : ℕ) :
    (Nat.centralBinom n : ℝ) * (n ! : ℝ) ^ 2 = ((2 * n)! : ℝ) := by
  have hnat : Nat.centralBinom n * (n !) ^ 2 = (2 * n)! := by
    rw [sq, ← mul_assoc, Nat.centralBinom_eq_two_mul_choose]
    have hsub : 2 * n - n = n := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    rwa [hsub] at h
  exact_mod_cast hnat

private lemma inv_centralBinom_pos (n : ℕ) : 0 < 1 / (Nat.centralBinom n : ℝ) := by
  have hcb : (0 : ℝ) < (Nat.centralBinom n : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  exact one_div_pos.mpr hcb

private lemma inv_centralBinom_le (n : ℕ) :
    1 / (Nat.centralBinom n : ℝ) ≤ (2 * (n : ℝ) + 1) / (4 : ℝ) ^ n := by
  have hnat : 4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n :=
    Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  have hreal : (4 : ℝ) ^ n ≤ (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast hnat
  have hcb : (0 : ℝ) < (Nat.centralBinom n : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have h4 : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) n
  rw [div_le_div_iff₀ hcb h4]
  linarith

private lemma centralBinom_succ_cast (n : ℕ) :
    (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
  have hnat : Nat.centralBinom (n + 1) * (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n := by
    have hpos : 0 < (n + 1) * (n ! * n !) :=
      Nat.mul_pos (Nat.succ_pos n) (Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos n))
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    have h1 : Nat.centralBinom (n + 1) * (n + 1) * ((n + 1) * (n ! * n !)) =
        Nat.centralBinom (n + 1) * ((n + 1)! * (n + 1)!) := by
      rw [Nat.factorial_succ]
      ring
    have h2 : Nat.centralBinom (n + 1) * ((n + 1)! * (n + 1)!) = (2 * (n + 1))! := by
      rw [Nat.centralBinom_eq_two_mul_choose, ← mul_assoc]
      have hsub : 2 * (n + 1) - (n + 1) = n + 1 := by omega
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n + 1 ≤ 2 * (n + 1))
      rwa [hsub] at h
    have h3 : (2 * (n + 1))! = 2 * (2 * n + 1) * ((n + 1) * (2 * n)!) := by
      have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2n, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have h4 : (2 * n)! = Nat.centralBinom n * (n ! * n !) := by
      rw [Nat.centralBinom_eq_two_mul_choose, ← mul_assoc]
      have hsub : 2 * n - n = n := by omega
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      rw [hsub] at h
      exact h.symm
    rw [h1, h2, h3, h4]
    ring
  exact_mod_cast hnat

private lemma centralBinom_add_one (k : ℕ) :
    (Nat.centralBinom (k + 1) : ℝ) =
      (2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) * (Nat.centralBinom k : ℝ) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hk1]
  exact centralBinom_succ_cast k

private lemma centralBinom_add_two (k : ℕ) :
    (Nat.centralBinom (k + 2) : ℝ) =
      (4 * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1) / (((k : ℝ) + 2) * ((k : ℝ) + 1))) *
        (Nat.centralBinom k : ℝ) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h1 := centralBinom_add_one (k + 1)
  have h2 := centralBinom_add_one k
  push_cast at h1
  rw [h1, h2]
  field_simp [hk1, hk2]
  ring

private lemma centralBinom_add_three (k : ℕ) :
    (Nat.centralBinom (k + 3) : ℝ) =
      (8 * (2 * (k : ℝ) + 5) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1) /
          (((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1))) *
        (Nat.centralBinom k : ℝ) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  have h1 := centralBinom_add_one (k + 2)
  have h2 := centralBinom_add_two k
  push_cast at h1
  rw [h1, h2]
  field_simp [hk1, hk2, hk3]
  ring

private lemma centralBinom_add_four (k : ℕ) :
    (Nat.centralBinom (k + 4) : ℝ) =
      (16 * (2 * (k : ℝ) + 7) * (2 * (k : ℝ) + 5) * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1) /
          (((k : ℝ) + 4) * ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1))) *
        (Nat.centralBinom k : ℝ) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
  have h1 := centralBinom_add_one (k + 3)
  have h2 := centralBinom_add_three k
  push_cast at h1
  rw [h1, h2]
  field_simp [hk1, hk2, hk3, hk4]
  ring

private lemma summable_succ_pow_mul_geometric (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * q ^ n) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hsum := summable_pow_mul_geometric_of_norm_lt_one k hnorm
  have hshift := (summable_nat_add_iff 1).mpr hsum
  by_cases hq : q = 0
  · subst hq
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp at hn
    simp [hn]
  · refine (hshift.mul_right q⁻¹).congr fun n ↦ ?_
    push_cast
    rw [pow_succ]
    field_simp [hq]

private lemma summable_powerSeries_of_bound {c : ℕ → ℝ} {C : ℝ} {k : ℕ}
    (hc : ∀ n : ℕ, |c n| ≤ C * (((n : ℝ) + 1) ^ k / (4 : ℝ) ^ n))
    {u : ℝ} (hu : |u| < 4) :
    Summable (fun n : ℕ ↦ c n * u ^ n) := by
  have hC : 0 ≤ C := by
    have h0 := hc 0
    simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, div_one, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have hq0 : 0 ≤ |u| / 4 := by positivity
  have hq1 : |u| / 4 < 1 := (div_lt_one (by norm_num)).mpr hu
  refine Summable.of_norm_bounded
    (g := fun n : ℕ ↦ C * (((n : ℝ) + 1) ^ k * (|u| / 4) ^ n))
    ((summable_succ_pow_mul_geometric k hq0 hq1).mul_left C) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_pow]
  have hcn := hc n
  have hun : 0 ≤ |u| ^ n := by positivity
  calc
    |c n| * |u| ^ n ≤ C * (((n : ℝ) + 1) ^ k / (4 : ℝ) ^ n) * |u| ^ n := by gcongr
    _ = C * (((n : ℝ) + 1) ^ k * (|u| ^ n / (4 : ℝ) ^ n)) := by ring

private lemma hasDerivAt_powerSeries_of_bound {c : ℕ → ℝ} {C : ℝ} {k : ℕ}
    (hc : ∀ n : ℕ, |c n| ≤ C * (((n : ℝ) + 1) ^ k / (4 : ℝ) ^ n))
    {u : ℝ} (hu : |u| < 4) :
    HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ, c n * x ^ n)
      (∑' n : ℕ, c (n + 1) * (((n : ℝ) + 1) * u ^ n)) u := by
  have hC : 0 ≤ C := by
    have h0 := hc 0
    simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, div_one, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  set R : ℝ := (|u| + 4) / 2
  have hR0 : 0 < R := by
    have : 0 ≤ |u| := abs_nonneg u
    dsimp only [R]; linarith
  have huR : |u| < R := by dsimp only [R]; linarith
  have hR4 : R < 4 := by dsimp only [R]; linarith
  have hq0 : 0 ≤ R / 4 := by positivity
  have hq1 : R / 4 < 1 := (div_lt_one (by norm_num)).mpr hR4
  let U : ℕ → ℝ := fun n ↦ (C / R) * (((n : ℝ) + 1) ^ (k + 1) * (R / 4) ^ n)
  have hU : Summable U := (summable_succ_pow_mul_geometric (k + 1) hq0 hq1).mul_left _
  have hg_deriv : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-R) R →
      HasDerivAt (fun x : ℝ ↦ c n * x ^ n) (c n * ((n : ℝ) * y ^ (n - 1))) y := by
    intro n y _
    exact (hasDerivAt_pow n y).const_mul (c n)
  have hg'_bound : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-R) R →
      ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ U n := by
    intro n y hy
    rcases n with _ | n
    · simp only [Nat.cast_zero, zero_mul, mul_zero, norm_zero]
      dsimp only [U]
      positivity
    · have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have hcn := hc (n + 1)
      have hn1_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg (n + 1)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hn1_nonneg]
      simp only [Nat.add_sub_cancel]
      have hy_pow : |y| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg y) hyR n
      have hstep1 : |c (n + 1)| * (((n + 1 : ℕ) : ℝ) * |y| ^ n) ≤
          (C * ((((n + 1 : ℕ) : ℝ) + 1) ^ k / (4 : ℝ) ^ (n + 1))) *
            (((n + 1 : ℕ) : ℝ) * R ^ n) := by
        gcongr
      have hstep2 : (C * ((((n + 1 : ℕ) : ℝ) + 1) ^ k / (4 : ℝ) ^ (n + 1))) *
          (((n + 1 : ℕ) : ℝ) * R ^ n) ≤ U (n + 1) := by
        push_cast
        have hle : ((n : ℝ) + 1) ≤ (n : ℝ) + 1 + 1 := by linarith
        have hstep_mono :
            C * (((n : ℝ) + 1 + 1) ^ k / (4 : ℝ) ^ (n + 1)) * (((n : ℝ) + 1) * R ^ n) ≤
              C * (((n : ℝ) + 1 + 1) ^ k / (4 : ℝ) ^ (n + 1)) *
                (((n : ℝ) + 1 + 1) * R ^ n) := by gcongr
        have heq : C * (((n : ℝ) + 1 + 1) ^ k / (4 : ℝ) ^ (n + 1)) *
              (((n : ℝ) + 1 + 1) * R ^ n) = U (n + 1) := by
          dsimp only [U]
          push_cast
          have hR_div : (R / 4) ^ (n + 1) = R ^ n * (R / 4) / 4 ^ n := by
            rw [pow_succ, div_pow]
            ring
          rw [hR_div, pow_succ ((n : ℝ) + 1 + 1), pow_succ (4 : ℝ)]
          field_simp [hR0.ne']
        rwa [heq] at hstep_mono
      exact le_trans hstep1 hstep2
  have hsum0 : Summable (fun n : ℕ ↦ c n * (0 : ℝ) ^ n) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp at hn
    simp [hn]
  have hu_mem : u ∈ Ioo (-R) R := abs_lt.mp huR
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR0⟩
  have hd := hasDerivAt_tsum_of_isPreconnected hU isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound h0_mem hsum0 hu_mem
  have hsummable_g' : Summable (fun n : ℕ ↦ c n * ((n : ℝ) * u ^ (n - 1))) := by
    refine Summable.of_norm_bounded hU fun n ↦ hg'_bound n u hu_mem
  rw [hsummable_g'.tsum_eq_zero_add] at hd
  simpa using hd

private lemma tsum_trisect {f : ℕ → ℝ} (hf : Summable f) :
    ∑' m : ℕ, f m = ∑' n : ℕ, (f (3 * n) + f (3 * n + 1) + f (3 * n + 2)) := by
  have h0 : Summable (fun n : ℕ ↦ f (3 * n)) :=
    hf.comp_injective fun a b h ↦ by omega
  have h1 : Summable (fun n : ℕ ↦ f (3 * n + 1)) :=
    hf.comp_injective fun a b h ↦ by omega
  have h2 : Summable (fun n : ℕ ↦ f (3 * n + 2)) :=
    hf.comp_injective fun a b h ↦ by omega
  have hg : Summable (fun n : ℕ ↦ f (3 * n) + f (3 * n + 1) + f (3 * n + 2)) :=
    (h0.add h1).add h2
  have hfin : ∀ N : ℕ,
      ∑ m ∈ Finset.range (3 * N), f m =
        ∑ n ∈ Finset.range N, (f (3 * n) + f (3 * n + 1) + f (3 * n + 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h3 : 3 * (N + 1) = (3 * N + 2) + 1 := by omega
      rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      ring
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (3 * N), f m) atTop (𝓝 (∑' m : ℕ, f m)) :=
    hf.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (fun N ↦ by omega : ∀ N : ℕ, N ≤ 3 * N) tendsto_id)
  have ht2 : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (f (3 * n) + f (3 * n + 1) + f (3 * n + 2)))
      atTop (𝓝 (∑' n : ℕ, (f (3 * n) + f (3 * n + 1) + f (3 * n + 2)))) :=
    hg.hasSum.tendsto_sum_nat
  simp_rw [hfin] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma tsum_quintisect {f : ℕ → ℝ} (hf : Summable f) :
    ∑' m : ℕ, f m =
      ∑' n : ℕ, (f (5 * n) + f (5 * n + 1) + f (5 * n + 2) + f (5 * n + 3) + f (5 * n + 4)) := by
  have h0 : Summable (fun n : ℕ ↦ f (5 * n)) :=
    hf.comp_injective fun a b h ↦ by omega
  have h1 : Summable (fun n : ℕ ↦ f (5 * n + 1)) :=
    hf.comp_injective fun a b h ↦ by omega
  have h2 : Summable (fun n : ℕ ↦ f (5 * n + 2)) :=
    hf.comp_injective fun a b h ↦ by omega
  have h3 : Summable (fun n : ℕ ↦ f (5 * n + 3)) :=
    hf.comp_injective fun a b h ↦ by omega
  have h4 : Summable (fun n : ℕ ↦ f (5 * n + 4)) :=
    hf.comp_injective fun a b h ↦ by omega
  have hg : Summable (fun n : ℕ ↦
      f (5 * n) + f (5 * n + 1) + f (5 * n + 2) + f (5 * n + 3) + f (5 * n + 4)) :=
    (((h0.add h1).add h2).add h3).add h4
  have hfin : ∀ N : ℕ,
      ∑ m ∈ Finset.range (5 * N), f m =
        ∑ n ∈ Finset.range N,
          (f (5 * n) + f (5 * n + 1) + f (5 * n + 2) + f (5 * n + 3) + f (5 * n + 4)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h5 : 5 * (N + 1) = (5 * N + 4) + 1 := by omega
      rw [h5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (5 * N), f m) atTop (𝓝 (∑' m : ℕ, f m)) :=
    hf.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (fun N ↦ by omega : ∀ N : ℕ, N ≤ 5 * N) tendsto_id)
  have ht2 : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (f (5 * n) + f (5 * n + 1) + f (5 * n + 2) + f (5 * n + 3) + f (5 * n + 4)))
      atTop (𝓝 (∑' n : ℕ,
        (f (5 * n) + f (5 * n + 1) + f (5 * n + 2) + f (5 * n + 3) + f (5 * n + 4)))) :=
    hg.hasSum.tendsto_sum_nat
  simp_rw [hfin] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-! ### Seed Integral and Central Binomial Series (Equations 3.1, 3.2, 3.3) -/

/-- Equation (3.2) integral evaluation: for `1 / 4 < w`,
$$\int_{0}^{1} \frac{1}{w - x(1 - x)}\,dx =
\frac{4 \tan^{-1}(1 / \sqrt{4w - 1})}{\sqrt{4w - 1}}.$$ -/
theorem integral_inv_sub_mul_one_sub {w : ℝ} (hw : 1 / 4 < w) :
    ∫ x : ℝ in (0 : ℝ)..1, 1 / (w - x * (1 - x)) =
      4 * Real.arctan (1 / Real.sqrt (4 * w - 1)) / Real.sqrt (4 * w - 1) := by
  have h4w : 0 < 4 * w - 1 := by linarith
  have hs0 : 0 < Real.sqrt (4 * w - 1) := Real.sqrt_pos.mpr h4w
  have hs_sq : Real.sqrt (4 * w - 1) ^ 2 = 4 * w - 1 := Real.sq_sqrt h4w.le
  let F : ℝ → ℝ := fun x ↦ (2 / Real.sqrt (4 * w - 1)) *
    Real.arctan ((2 * x - 1) / Real.sqrt (4 * w - 1))
  have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (1 / (w - x * (1 - x))) x := by
    intro x _
    have hinner : HasDerivAt (fun t : ℝ ↦ (2 * t - 1) / Real.sqrt (4 * w - 1))
        (2 / Real.sqrt (4 * w - 1)) x := by
      simpa using ((hasDerivAt_id x).const_mul 2 |>.sub_const 1).div_const (Real.sqrt (4 * w - 1))
    have hatan := (Real.hasDerivAt_arctan ((2 * x - 1) / Real.sqrt (4 * w - 1))).comp x hinner
    have hmul := hatan.const_mul (2 / Real.sqrt (4 * w - 1))
    convert hmul using 1
    · rfl
    · have hden : w - x * (1 - x) ≠ 0 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hden2 : 1 + ((2 * x - 1) / Real.sqrt (4 * w - 1)) ^ 2 ≠ 0 := by positivity
      have h4w' : w * 4 - 1 ≠ 0 := by linarith
      have hs_sq' : Real.sqrt (w * 4 - 1) ^ 2 = w * 4 - 1 := Real.sq_sqrt (by linarith)
      field_simp [hs0.ne', hden, hden2]
      rw [hs_sq']
      field_simp [h4w']
      ring
  have hint_able : IntervalIntegrable (fun x : ℝ ↦ 1 / (w - x * (1 - x))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun x _ ↦ ?_
    have hden : w - x * (1 - x) ≠ 0 := by nlinarith [sq_nonneg (x - 1 / 2)]
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_able]
  dsimp [F]
  have h0 : (2 * (0 : ℝ) - 1) / Real.sqrt (4 * w - 1) = -(1 / Real.sqrt (4 * w - 1)) := by ring
  have h1 : (2 * (1 : ℝ) - 1) / Real.sqrt (4 * w - 1) = 1 / Real.sqrt (4 * w - 1) := by ring
  rw [h0, h1, Real.arctan_neg]
  ring

/-- `HasSum` form of equation (3.1)–(3.2): for `1 / 4 < w`,
$$\sum_{n=0}^{\infty} \frac{1}{w^{n+1}\binom{2n}{n}(2n+1)} =
\frac{4 \tan^{-1}(1 / \sqrt{4w - 1})}{\sqrt{4w - 1}}.$$ -/
theorem hasSum_inv_pow_centralBinom {w : ℝ} (hw : 1 / 4 < w) :
    HasSum (fun n : ℕ ↦ 1 / (w ^ (n + 1) * (Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)))
      (4 * Real.arctan (1 / Real.sqrt (4 * w - 1)) / Real.sqrt (4 * w - 1)) := by
  have hw0 : 0 < w := by linarith
  have h4w : 0 < 4 * w - 1 := by linarith
  have hs0 : 0 < Real.sqrt (4 * w - 1) := Real.sqrt_pos.mpr h4w
  have hr : (4 * w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 1 * (1 - x) ^ 1 ≤ (4 * w)⁻¹ * |w| := by
    intro x _
    rw [abs_of_pos hw0]
    have hinv : (4 * w)⁻¹ * w = 1 / 4 := by field_simp [hw0.ne']
    rw [hinv, pow_one, pow_one]
    nlinarith [sq_nonneg (x - 1 / 2)]
  have h13 := hasSum_beta_geometric_series (a := 0) (b := 0) (z := w) (r := (4 * w)⁻¹)
    (by norm_num) (by norm_num) hw0.ne' hr 1 1 hbound
  have h13' := h13.mul_left w⁻¹
  have hint_val :
      ∫ x : ℝ in (0 : ℝ)..1, x ^ (0 : ℝ) * (1 - x) ^ (0 : ℝ) / (w - x ^ 1 * (1 - x) ^ 1) =
      4 * Real.arctan (1 / Real.sqrt (4 * w - 1)) / Real.sqrt (4 * w - 1) := by
    have hcongr : ∫ x : ℝ in (0 : ℝ)..1,
        x ^ (0 : ℝ) * (1 - x) ^ (0 : ℝ) / (w - x ^ 1 * (1 - x) ^ 1) =
        ∫ x : ℝ in (0 : ℝ)..1, 1 / (w - x * (1 - x)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp
    rw [hcongr, integral_inv_sub_mul_one_sub hw]
  rw [hint_val] at h13'
  convert h13' using 1
  · ext n
    simp only [one_mul]
    norm_num
    have hpoch2 : (ascPochhammer ℝ (2 * n)).eval 2 = ((2 * n + 1)! : ℝ) := by
      have h1 : (ascPochhammer ℝ (2 * n + 1)).eval 1 =
          1 * (ascPochhammer ℝ (2 * n)).eval (1 + 1) := by
        rw [Nat.add_comm, ← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp]
        simp [ascPochhammer_one]
      have h2eq : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h2eq, one_mul] at h1
      rw [← h1]
      exact ascPochhammer_eval_one_eq_factorial (2 * n + 1)
    change (2 * (n : ℝ) + 1)⁻¹ * ((Nat.centralBinom n : ℝ)⁻¹ * (w ^ (n + 1))⁻¹) =
      w⁻¹ * ((n ! : ℝ) * (n ! : ℝ) / ((ascPochhammer ℝ (2 * n)).eval 2 * w ^ n))
    rw [hpoch2, Nat.factorial_succ]
    push_cast
    rw [← centralBinom_mul_factorial_sq n]
    have hcb : (Nat.centralBinom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hw0.ne', hcb, hfac, h2n1]
  · simp only [zero_add, Real.Gamma_one, Real.Gamma_two]
    field_simp [hw0.ne', hs0.ne']

/-- Equation (3.1)–(3.2) series evaluation: for `1 / 4 < w`,
$$\sum_{n=0}^{\infty} \frac{1}{w^{n+1}\binom{2n}{n}(2n+1)} =
\frac{4 \tan^{-1}(1 / \sqrt{4w - 1})}{\sqrt{4w - 1}}.$$ -/
theorem tsum_inv_pow_centralBinom {w : ℝ} (hw : 1 / 4 < w) :
    ∑' n : ℕ, 1 / (w ^ (n + 1) * (Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) =
      4 * Real.arctan (1 / Real.sqrt (4 * w - 1)) / Real.sqrt (4 * w - 1) :=
  (hasSum_inv_pow_centralBinom hw).tsum_eq

/-- Equation (3.1): equality of the seed integral and central binomial series for `1 / 4 < w`. -/
theorem integral_inv_sub_mul_one_sub_eq_tsum {w : ℝ} (hw : 1 / 4 < w) :
    ∫ x : ℝ in (0 : ℝ)..1, 1 / (w - x * (1 - x)) =
      ∑' n : ℕ, 1 / (w ^ (n + 1) * (Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) := by
  rw [integral_inv_sub_mul_one_sub hw, tsum_inv_pow_centralBinom hw]

/-- Equation (3.3): cubic polynomial-division acceleration seed for `1 / 4 < w`,
$$\int_{0}^{1} \frac{x^{4}-2x^{3}+(1-w)x^{2}+xw+w^{2}}{w^{3}-x^{3}(1-x)^{3}}\,dx =
\int_{0}^{1} \frac{1}{w - x(1 - x)}\,dx.$$ -/
theorem integral_cubic_accel_seed {w : ℝ} (hw : 1 / 4 < w) :
    ∫ x : ℝ in (0 : ℝ)..1,
        (x ^ 4 - 2 * x ^ 3 + (1 - w) * x ^ 2 + x * w + w ^ 2) /
          (w ^ 3 - x ^ 3 * (1 - x) ^ 3) =
      ∫ x : ℝ in (0 : ℝ)..1, 1 / (w - x * (1 - x)) := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  have hx0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hxw : x * (1 - x) < w := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hden1 : w - x * (1 - x) ≠ 0 := by linarith
  have hden2 : w ^ 3 - x ^ 3 * (1 - x) ^ 3 ≠ 0 := by
    have hpow : (x * (1 - x)) ^ 3 < w ^ 3 := pow_lt_pow_left₀ hxw hx0 (by decide)
    have hrew : x ^ 3 * (1 - x) ^ 3 = (x * (1 - x)) ^ 3 := by ring
    linarith
  field_simp [hden1, hden2]
  ring

/-! ### Repaired Equation (3.4), Counterexample, and Generating-Function Moments -/

private lemma tsum_odd_pow_div_centralBinom {w : ℝ} (hw : |w| < 2) :
    ∑' n : ℕ, w ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) =
      4 * Real.arctan (w / Real.sqrt (4 - w ^ 2)) / Real.sqrt (4 - w ^ 2) := by
  by_cases hw0 : w = 0
  · subst hw0
    simp
  · have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw0
    have hw2_lt : w ^ 2 < 4 := by
      have hsq : |w| ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hw (abs_nonneg w) (by decide)
      rw [sq_abs] at hsq
      linarith
    have h4w2 : 0 < 4 - w ^ 2 := by linarith
    have hs4w2 : 0 < Real.sqrt (4 - w ^ 2) := Real.sqrt_pos.mpr h4w2
    have hinv_gt : 1 / 4 < (w ^ 2)⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by norm_num) hw2]
      exact hw2_lt
    have h31 := tsum_inv_pow_centralBinom hinv_gt
    have h31_div := congrArg (fun t : ℝ ↦ w⁻¹ * t) h31
    rw [← tsum_mul_left] at h31_div
    have hlhs : (∑' n : ℕ,
        w⁻¹ * (1 / ((w ^ 2)⁻¹ ^ (n + 1) * (Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)))) =
        ∑' n : ℕ, w ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)) := by
      refine tsum_congr fun n ↦ ?_
      rw [inv_pow, ← pow_mul]
      have hexp : w ^ (2 * (n + 1)) = w * w ^ (2 * n + 1) := by
        have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [this, pow_succ']
      rw [hexp]
      have hcb : (Nat.centralBinom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
      have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hw0, hcb, h2n1]
    rw [hlhs] at h31_div
    rw [h31_div]
    have hrad : 4 * (w ^ 2)⁻¹ - 1 = (4 - w ^ 2) / w ^ 2 := by field_simp [hw0]
    rw [hrad, Real.sqrt_div h4w2.le, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hw0 with hw_neg | hw_pos
    · rw [abs_of_neg hw_neg]
      have harg : 1 / (Real.sqrt (4 - w ^ 2) / -w) = -(w / Real.sqrt (4 - w ^ 2)) := by
        field_simp [hw0, hs4w2.ne']
      rw [harg, Real.arctan_neg]
      field_simp [hw0, hs4w2.ne']
    · rw [abs_of_pos hw_pos]
      have harg : 1 / (Real.sqrt (4 - w ^ 2) / w) = w / Real.sqrt (4 - w ^ 2) := by
        field_simp [hw0, hs4w2.ne']
      rw [harg]
      field_simp [hw0, hs4w2.ne']

/-- Repaired equation (3.4): for `|w| < 2`,
$$\sum_{n=0}^{\infty} \frac{w^{2n}}{\binom{2n}{n}} =
\frac{4}{4 - w^{2}} + \frac{4 w \tan^{-1}(w / \sqrt{4 - w^{2}})}{(4 - w^{2})^{3/2}}.$$ -/
theorem tsum_pow_div_centralBinom_repaired {w : ℝ} (hw : |w| < 2) :
    ∑' n : ℕ, w ^ (2 * n) / (Nat.centralBinom n : ℝ) =
      4 / (4 - w ^ 2) +
        4 * w * Real.arctan (w / Real.sqrt (4 - w ^ 2)) / (4 - w ^ 2) ^ ((3 : ℝ) / 2) := by
  have hw2 : w ^ 2 < 4 := by
    have hsq : |w| ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hw (abs_nonneg w) (by decide)
    rw [sq_abs] at hsq
    linarith
  have h4w2 : 0 < 4 - w ^ 2 := by linarith
  have hs : 0 < Real.sqrt (4 - w ^ 2) := Real.sqrt_pos.mpr h4w2
  have hs_sq : Real.sqrt (4 - w ^ 2) ^ 2 = 4 - w ^ 2 := Real.sq_sqrt h4w2.le
  have h32 : (4 - w ^ 2) ^ ((3 : ℝ) / 2) = (4 - w ^ 2) * Real.sqrt (4 - w ^ 2) := by
    have hexp : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_add h4w2, Real.rpow_one, Real.sqrt_eq_rpow]
  set R : ℝ := (|w| + 2) / 2
  have hR0 : 0 < R := by
    have : 0 ≤ |w| := abs_nonneg w
    dsimp only [R]; linarith
  have hwR : |w| < R := by dsimp only [R]; linarith
  have hR2 : R < 2 := by dsimp only [R]; linarith
  have hR2_lt4 : R ^ 2 < 4 := by nlinarith [sq_nonneg R]
  have hq0 : 0 ≤ R ^ 2 / 4 := by positivity
  have hq1 : R ^ 2 / 4 < 1 := (div_lt_one (by norm_num)).mpr hR2_lt4
  let U : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 1) * (R ^ 2 / 4) ^ n
  have hU : Summable U := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hq0] : ‖R ^ 2 / 4‖ < 1)
    have h0 := summable_geometric_of_lt_one hq0 hq1
    refine ((h1.mul_left 2).add h0).congr fun n ↦ ?_
    dsimp only [U]; simp only [pow_one]; ring
  have hg_deriv : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo (-R) R →
      HasDerivAt (fun x : ℝ ↦ x ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1)))
        (t ^ (2 * n) / (Nat.centralBinom n : ℝ)) t := by
    intro n t _
    have hp := (hasDerivAt_pow (2 * n + 1) t).div_const
      ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1))
    convert hp using 1
    have hcb : (Nat.centralBinom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hcb, h2n1]
  have hg'_bound : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo (-R) R →
      ‖t ^ (2 * n) / (Nat.centralBinom n : ℝ)‖ ≤ U n := by
    intro n t ht
    have htR : |t| ≤ R := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hcb_pos : (0 : ℝ) < (Nat.centralBinom n : ℝ) :=
      Nat.cast_pos.mpr (Nat.centralBinom_pos n)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hcb_pos, div_eq_mul_inv]
    have hle := inv_centralBinom_le n
    rw [one_div] at hle
    have hpow : |t| ^ (2 * n) ≤ (R ^ 2) ^ n := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg |t|) (by nlinarith [abs_nonneg t]) n
    dsimp only [U]
    rw [div_pow]
    calc
      |t| ^ (2 * n) * (Nat.centralBinom n : ℝ)⁻¹
        ≤ (R ^ 2) ^ n * ((2 * (n : ℝ) + 1) / (4 : ℝ) ^ n) := by gcongr
      _ = (2 * (n : ℝ) + 1) * ((R ^ 2) ^ n / (4 : ℝ) ^ n) := by ring
  have hsum0 : Summable
      (fun n : ℕ ↦ (0 : ℝ) ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1))) := by
    have hzero : (fun n : ℕ ↦
        (0 : ℝ) ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1))) = fun _ ↦ 0 := by
      ext n
      rw [zero_pow (by omega : 2 * n + 1 ≠ 0), zero_div]
    rw [hzero]
    exact summable_zero
  have hw_mem : w ∈ Ioo (-R) R := abs_lt.mp hwR
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR0⟩
  have hd_lhs := hasDerivAt_tsum_of_isPreconnected hU isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound h0_mem hsum0 hw_mem
  have hd_rhs : HasDerivAt
      (fun t : ℝ ↦ 4 * Real.arctan (t / Real.sqrt (4 - t ^ 2)) / Real.sqrt (4 - t ^ 2))
      (4 / (4 - w ^ 2) +
        4 * w * Real.arctan (w / Real.sqrt (4 - w ^ 2)) / ((4 - w ^ 2) * Real.sqrt (4 - w ^ 2)))
      w := by
    have h4t2_fn : HasDerivAt (fun t : ℝ ↦ 4 - t ^ 2) (-(2 * w)) w := by
      simpa using (hasDerivAt_pow 2 w).const_sub (4 : ℝ)
    have hs_fn : HasDerivAt (fun t : ℝ ↦ Real.sqrt (4 - t ^ 2))
        (-(2 * w) / (2 * Real.sqrt (4 - w ^ 2))) w :=
      h4t2_fn.sqrt h4w2.ne'
    have harg_fn : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (4 - t ^ 2))
        ((1 * Real.sqrt (4 - w ^ 2) - w * (-(2 * w) / (2 * Real.sqrt (4 - w ^ 2)))) /
          Real.sqrt (4 - w ^ 2) ^ 2) w :=
      (hasDerivAt_id w).div hs_fn hs.ne'
    have hatan_fn :=
      ((Real.hasDerivAt_arctan (w / Real.sqrt (4 - w ^ 2))).comp w harg_fn).const_mul 4
    have hquot := hatan_fn.div hs_fn hs.ne'
    convert hquot using 1
    · rfl
    · have hden2 : 1 + (w / Real.sqrt (4 - w ^ 2)) ^ 2 ≠ 0 := by positivity
      dsimp only [Function.comp_apply]
      field_simp [hs.ne', h4w2.ne', hden2]
      rw [hs_sq]
      ring
  have hev :
      (fun t : ℝ ↦ 4 * Real.arctan (t / Real.sqrt (4 - t ^ 2)) / Real.sqrt (4 - t ^ 2)) =ᶠ[𝓝 w]
      (fun t : ℝ ↦ ∑' n : ℕ, t ^ (2 * n + 1) / ((Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1))) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hw] with t ht
    exact (tsum_odd_pow_div_centralBinom ht).symm
  rw [h32]
  exact (hd_lhs.congr_of_eventuallyEq hev).unique hd_rhs

/-- Counterexample showing that the unamended source equation (3.4) fails at `w = 0`:
the true left-hand side equals `1` whereas the printed right-hand side evaluates to `0`. -/
theorem eq_3_4_counterexample :
    ¬ (∀ w : ℝ, |w| < 2 →
      ∑' n : ℕ, w ^ (2 * n) / (Nat.centralBinom n : ℝ) =
        w ^ 2 / (4 - w ^ 2) +
          4 * w * Real.arctan (w / Real.sqrt (4 - w ^ 2)) /
            (4 - w ^ 2) ^ ((3 : ℝ) / 2)) := by
  intro h
  have h0 := h 0 (by norm_num)
  have hlhs : ∑' n : ℕ, (0 : ℝ) ^ (2 * n) / (Nat.centralBinom n : ℝ) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have : 2 * n ≠ 0 := by omega
      simp [this]
  rw [hlhs] at h0
  norm_num at h0

/-! ### Generating-Function ODE and Higher Moments at `u = 1` -/

private noncomputable def centralBinomGF0 (u : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / (Nat.centralBinom n : ℝ)) * u ^ n

private noncomputable def centralBinomGF1 (u : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)) * u ^ n

private noncomputable def centralBinomGF2 (u : ℝ) : ℝ :=
  ∑' n : ℕ,
    (1 / (Nat.centralBinom (n + 2) : ℝ) * (((n : ℝ) + 2) * ((n : ℝ) + 1))) * u ^ n

private noncomputable def centralBinomGF3 (u : ℝ) : ℝ :=
  ∑' n : ℕ,
    (1 / (Nat.centralBinom (n + 3) : ℝ) *
      (((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1))) * u ^ n

private noncomputable def centralBinomGF4 (u : ℝ) : ℝ :=
  ∑' n : ℕ,
    (1 / (Nat.centralBinom (n + 4) : ℝ) *
      (((n : ℝ) + 4) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1))) * u ^ n

private lemma inv_centralBinom_add_le (j n : ℕ) :
    1 / (Nat.centralBinom (n + j) : ℝ) ≤ 2 * (((n : ℝ) + 1) ^ 1 / (4 : ℝ) ^ n) := by
  have hmono : (Nat.centralBinom n : ℝ) ≤ (Nat.centralBinom (n + j) : ℝ) :=
    Nat.cast_le.mpr (Nat.centralBinom_strictMono.monotone (Nat.le_add_right n j))
  have hcb_pos : (0 : ℝ) < (Nat.centralBinom n : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  have h1 : 1 / (Nat.centralBinom (n + j) : ℝ) ≤ 1 / (Nat.centralBinom n : ℝ) :=
    one_div_le_one_div_of_le hcb_pos hmono
  have h2 := inv_centralBinom_le n
  have h4n : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) n
  calc
    1 / (Nat.centralBinom (n + j) : ℝ) ≤ 1 / (Nat.centralBinom n : ℝ) := h1
    _ ≤ (2 * (n : ℝ) + 1) / (4 : ℝ) ^ n := h2
    _ ≤ 2 * (((n : ℝ) + 1) ^ 1 / (4 : ℝ) ^ n) := by
        rw [pow_one, mul_div_assoc', div_le_div_iff_of_pos_right h4n]
        linarith

private lemma hasDerivAt_centralBinomGF0 {u : ℝ} (hu : |u| < 4) :
    HasDerivAt centralBinomGF0 (centralBinomGF1 u) u := by
  have hc : ∀ n : ℕ,
      |1 / (Nat.centralBinom n : ℝ)| ≤ 2 * (((n : ℝ) + 1) ^ 1 / (4 : ℝ) ^ n) := by
    intro n
    rw [abs_of_pos (inv_centralBinom_pos n)]
    simpa using inv_centralBinom_add_le 0 n
  change HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ, (1 / (Nat.centralBinom n : ℝ)) * x ^ n)
    (∑' n : ℕ, (1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)) * u ^ n) u
  convert hasDerivAt_powerSeries_of_bound hc hu using 1
  refine tsum_congr fun n ↦ by ring

private lemma hasDerivAt_centralBinomGF1 {u : ℝ} (hu : |u| < 4) :
    HasDerivAt centralBinomGF1 (centralBinomGF2 u) u := by
  have hc : ∀ n : ℕ,
      |1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)| ≤
        2 * (((n : ℝ) + 1) ^ 2 / (4 : ℝ) ^ n) := by
    intro n
    rw [abs_of_pos (mul_pos (inv_centralBinom_pos _) (by positivity))]
    have h1 := inv_centralBinom_add_le 1 n
    calc
      1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)
        ≤ 2 * (((n : ℝ) + 1) ^ 1 / (4 : ℝ) ^ n) * ((n : ℝ) + 1) := by gcongr
      _ = 2 * (((n : ℝ) + 1) ^ 2 / (4 : ℝ) ^ n) := by ring
  change HasDerivAt
    (fun x : ℝ ↦ ∑' n : ℕ, (1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)) * x ^ n)
    (∑' n : ℕ, (1 / (Nat.centralBinom (n + 2) : ℝ) * (((n : ℝ) + 2) * ((n : ℝ) + 1))) * u ^ n) u
  convert hasDerivAt_powerSeries_of_bound hc hu using 1
  refine tsum_congr fun n ↦ by push_cast; ring

private lemma hasDerivAt_centralBinomGF2 {u : ℝ} (hu : |u| < 4) :
    HasDerivAt centralBinomGF2 (centralBinomGF3 u) u := by
  have hc : ∀ n : ℕ,
      |1 / (Nat.centralBinom (n + 2) : ℝ) * (((n : ℝ) + 2) * ((n : ℝ) + 1))| ≤
        4 * (((n : ℝ) + 1) ^ 3 / (4 : ℝ) ^ n) := by
    intro n
    rw [abs_of_pos (mul_pos (inv_centralBinom_pos _) (by positivity))]
    have h1 := inv_centralBinom_add_le 2 n
    have hle2 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      1 / (Nat.centralBinom (n + 2) : ℝ) * (((n : ℝ) + 2) * ((n : ℝ) + 1))
        ≤ 2 * (((n : ℝ) + 1) ^ 1 / (4 : ℝ) ^ n) * (2 * ((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
          gcongr
      _ = 4 * (((n : ℝ) + 1) ^ 3 / (4 : ℝ) ^ n) := by ring
  change HasDerivAt
    (fun x : ℝ ↦ ∑' n : ℕ,
      (1 / (Nat.centralBinom (n + 2) : ℝ) * (((n : ℝ) + 2) * ((n : ℝ) + 1))) * x ^ n)
    (∑' n : ℕ,
      (1 / (Nat.centralBinom (n + 3) : ℝ) *
        (((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1))) * u ^ n) u
  convert hasDerivAt_powerSeries_of_bound hc hu using 1
  refine tsum_congr fun n ↦ by push_cast; ring

private lemma hasDerivAt_centralBinomGF3 {u : ℝ} (hu : |u| < 4) :
    HasDerivAt centralBinomGF3 (centralBinomGF4 u) u := by
  have hc : ∀ n : ℕ,
      |1 / (Nat.centralBinom (n + 3) : ℝ) *
          (((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1))| ≤
        24 * (((n : ℝ) + 1) ^ 4 / (4 : ℝ) ^ n) := by
    intro n
    rw [abs_of_pos (mul_pos (inv_centralBinom_pos _) (by positivity))]
    have h1 := inv_centralBinom_add_le 3 n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hle2 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
    have hle3 : (n : ℝ) + 3 ≤ 3 * ((n : ℝ) + 1) := by linarith
    calc
      1 / (Nat.centralBinom (n + 3) : ℝ) * (((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1))
        ≤ 2 * (((n : ℝ) + 1) ^ 1 / (4 : ℝ) ^ n) *
            (3 * ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1)) := by gcongr
      _ = 12 * (((n : ℝ) + 1) ^ 4 / (4 : ℝ) ^ n) := by ring
      _ ≤ 24 * (((n : ℝ) + 1) ^ 4 / (4 : ℝ) ^ n) := by
          have : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 / (4 : ℝ) ^ n := by positivity
          linarith
  change HasDerivAt
    (fun x : ℝ ↦ ∑' n : ℕ,
      (1 / (Nat.centralBinom (n + 3) : ℝ) *
        (((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1))) * x ^ n)
    (∑' n : ℕ,
      (1 / (Nat.centralBinom (n + 4) : ℝ) *
        (((n : ℝ) + 4) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1))) * u ^ n) u
  convert hasDerivAt_powerSeries_of_bound hc hu using 1
  refine tsum_congr fun n ↦ by push_cast; ring

private lemma summable_centralBinomGF0 {u : ℝ} (hu : |u| < 4) :
    Summable (fun n : ℕ ↦ (1 / (Nat.centralBinom n : ℝ)) * u ^ n) := by
  refine summable_powerSeries_of_bound (C := 2) (k := 1) (fun n ↦ ?_) hu
  rw [abs_of_pos (inv_centralBinom_pos n)]
  simpa using inv_centralBinom_add_le 0 n

private lemma summable_centralBinomGF1 {u : ℝ} (hu : |u| < 4) :
    Summable (fun n : ℕ ↦ (1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)) * u ^ n) := by
  refine summable_powerSeries_of_bound (C := 2) (k := 2) (fun n ↦ ?_) hu
  rw [abs_of_pos (mul_pos (inv_centralBinom_pos _) (by positivity))]
  have h1 := inv_centralBinom_add_le 1 n
  calc
    1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)
      ≤ 2 * (((n : ℝ) + 1) ^ 1 / (4 : ℝ) ^ n) * ((n : ℝ) + 1) := by gcongr
    _ = 2 * (((n : ℝ) + 1) ^ 2 / (4 : ℝ) ^ n) := by ring

private lemma centralBinomGF0_ode {u : ℝ} (hu : |u| < 4) :
    (4 - u) * u * centralBinomGF1 u = (u + 2) * centralBinomGF0 u - 2 := by
  have hs0 := summable_centralBinomGF0 hu
  have hs1 := summable_centralBinomGF1 hu
  have hs_n0 : Summable (fun n : ℕ ↦ (1 / (Nat.centralBinom n : ℝ) * (n : ℝ)) * u ^ n) := by
    refine summable_powerSeries_of_bound (C := 2) (k := 2) (fun n ↦ ?_) hu
    rw [abs_of_nonneg (mul_nonneg (inv_centralBinom_pos _).le (Nat.cast_nonneg n))]
    have h1 : 1 / (Nat.centralBinom n : ℝ) ≤ 2 * (((n : ℝ) + 1) ^ 1 / (4 : ℝ) ^ n) := by
      simpa using inv_centralBinom_add_le 0 n
    have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    calc
      1 / (Nat.centralBinom n : ℝ) * (n : ℝ)
        ≤ 2 * (((n : ℝ) + 1) ^ 1 / (4 : ℝ) ^ n) * ((n : ℝ) + 1) := by gcongr
      _ = 2 * (((n : ℝ) + 1) ^ 2 / (4 : ℝ) ^ n) := by ring
  have hs_n : Summable (fun n : ℕ ↦ (1 / (Nat.centralBinom n : ℝ) * (n : ℝ)) * u ^ (n + 1)) := by
    refine (hs_n0.mul_left u).congr fun n ↦ ?_
    rw [pow_succ']; ring
  have h_uG1 : u * centralBinomGF1 u =
      ∑' n : ℕ, (1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)) * u ^ (n + 1) := by
    dsimp [centralBinomGF1]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ']; ring
  have h_u2G1 : u ^ 2 * centralBinomGF1 u =
      ∑' n : ℕ, (1 / (Nat.centralBinom n : ℝ) * (n : ℝ)) * u ^ (n + 1) := by
    rw [hs_n.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    dsimp [centralBinomGF1]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    push_cast
    rw [pow_succ', pow_succ']; ring
  have h_uG0 : u * centralBinomGF0 u =
      ∑' n : ℕ, (1 / (Nat.centralBinom n : ℝ)) * u ^ (n + 1) := by
    dsimp [centralBinomGF0]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ']; ring
  have h_2G0 : 2 * centralBinomGF0 u - 2 =
      ∑' n : ℕ, (2 / (Nat.centralBinom (n + 1) : ℝ)) * u ^ (n + 1) := by
    dsimp [centralBinomGF0]
    rw [hs0.tsum_eq_zero_add]
    simp only [Nat.centralBinom_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    rw [mul_add, ← tsum_mul_left]
    have hring : 2 * (1 : ℝ) +
        (∑' n : ℕ, 2 * (1 / (Nat.centralBinom (n + 1) : ℝ) * u ^ (n + 1))) - 2 =
        ∑' n : ℕ, 2 * (1 / (Nat.centralBinom (n + 1) : ℝ) * u ^ (n + 1)) := by ring
    rw [hring]
    refine tsum_congr fun n ↦ by ring
  have hs_4uG1 : Summable
      (fun n : ℕ ↦ 4 * ((1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)) * u ^ (n + 1))) := by
    refine (hs1.mul_left (4 * u)).congr fun n ↦ ?_
    rw [pow_succ']; ring
  have hs_uG0 : Summable (fun n : ℕ ↦ (1 / (Nat.centralBinom n : ℝ)) * u ^ (n + 1)) := by
    refine (hs0.mul_left u).congr fun n ↦ ?_
    rw [pow_succ']; ring
  have hs_2G0 : Summable (fun n : ℕ ↦ (2 / (Nat.centralBinom (n + 1) : ℝ)) * u ^ (n + 1)) := by
    have hshift := (summable_nat_add_iff 1).mpr hs0
    refine (hshift.mul_left 2).congr fun n ↦ by ring
  have h_diff_lhs : (4 - u) * u * centralBinomGF1 u =
      4 * (u * centralBinomGF1 u) - u ^ 2 * centralBinomGF1 u := by ring
  have h_diff_rhs : (u + 2) * centralBinomGF0 u - 2 =
      u * centralBinomGF0 u + (2 * centralBinomGF0 u - 2) := by ring
  rw [h_diff_lhs, h_diff_rhs, h_uG1, h_u2G1, h_uG0, h_2G0, ← tsum_mul_left,
    ← hs_4uG1.tsum_sub hs_n, ← hs_uG0.tsum_add hs_2G0]
  refine tsum_congr fun n ↦ ?_
  have hcb : (Nat.centralBinom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
  have hcb1 : (Nat.centralBinom (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero (n + 1))
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsucc := centralBinom_succ_cast n
  rw [pow_succ']
  have hcoeff : 4 * (1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)) -
      1 / (Nat.centralBinom n : ℝ) * (n : ℝ) =
      1 / (Nat.centralBinom n : ℝ) + 2 / (Nat.centralBinom (n + 1) : ℝ) := by
    have h1 : 4 * (1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)) -
        2 / (Nat.centralBinom (n + 1) : ℝ) =
        (4 * (n : ℝ) + 2) / (Nat.centralBinom (n + 1) : ℝ) := by ring
    have h2 : ((n : ℝ) + 1) / (Nat.centralBinom n : ℝ) =
        (4 * (n : ℝ) + 2) / (Nat.centralBinom (n + 1) : ℝ) := by
      rw [div_eq_div_iff hcb hcb1]
      linarith [hsucc]
    have h3 : 1 / (Nat.centralBinom n : ℝ) * (n : ℝ) + 1 / (Nat.centralBinom n : ℝ) =
        ((n : ℝ) + 1) / (Nat.centralBinom n : ℝ) := by ring
    linarith
  calc
    4 * (1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1) * (u * u ^ n)) -
        1 / (Nat.centralBinom n : ℝ) * (n : ℝ) * (u * u ^ n)
      = (4 * (1 / (Nat.centralBinom (n + 1) : ℝ) * ((n : ℝ) + 1)) -
          1 / (Nat.centralBinom n : ℝ) * (n : ℝ)) * (u * u ^ n) := by ring
    _ = (1 / (Nat.centralBinom n : ℝ) + 2 / (Nat.centralBinom (n + 1) : ℝ)) * (u * u ^ n) := by
        rw [hcoeff]
    _ = 1 / (Nat.centralBinom n : ℝ) * (u * u ^ n) +
          2 / (Nat.centralBinom (n + 1) : ℝ) * (u * u ^ n) := by ring

private lemma centralBinomGF1_ode {u : ℝ} (hu : |u| < 4) :
    (4 - u) * u * centralBinomGF2 u = centralBinomGF0 u + (3 * u - 2) * centralBinomGF1 u := by
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ (4 - t) * t * centralBinomGF1 t)
      (((0 - 1) * u + (4 - u) * 1) * centralBinomGF1 u + (4 - u) * u * centralBinomGF2 u) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (4 - t) * t) ((0 - 1) * u + (4 - u) * 1) u :=
      ((hasDerivAt_const u 4).sub (hasDerivAt_id u)).mul (hasDerivAt_id u)
    exact h1.mul (hasDerivAt_centralBinomGF1 hu)
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ (t + 2) * centralBinomGF0 t - 2)
      ((1 + 0) * centralBinomGF0 u + (u + 2) * centralBinomGF1 u) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 2) (1 + 0) u :=
      (hasDerivAt_id u).add (hasDerivAt_const u 2)
    simpa using (h1.mul (hasDerivAt_centralBinomGF0 hu)).sub_const 2
  have hev : (fun t : ℝ ↦ (4 - t) * t * centralBinomGF1 t) =ᶠ[𝓝 u]
      (fun t : ℝ ↦ (t + 2) * centralBinomGF0 t - 2) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with t ht
    exact centralBinomGF0_ode ht
  have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  linarith

private lemma centralBinomGF2_ode {u : ℝ} (hu : |u| < 4) :
    (4 - u) * u * centralBinomGF3 u = 4 * centralBinomGF1 u + (5 * u - 6) * centralBinomGF2 u := by
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ (4 - t) * t * centralBinomGF2 t)
      (((0 - 1) * u + (4 - u) * 1) * centralBinomGF2 u + (4 - u) * u * centralBinomGF3 u) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (4 - t) * t) ((0 - 1) * u + (4 - u) * 1) u :=
      ((hasDerivAt_const u 4).sub (hasDerivAt_id u)).mul (hasDerivAt_id u)
    exact h1.mul (hasDerivAt_centralBinomGF2 hu)
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ centralBinomGF0 t + (3 * t - 2) * centralBinomGF1 t)
      (centralBinomGF1 u + (3 * 1 * centralBinomGF1 u + (3 * u - 2) * centralBinomGF2 u)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t - 2) (3 * 1) u := by
      simpa using ((hasDerivAt_id u).const_mul 3).sub_const 2
    exact (hasDerivAt_centralBinomGF0 hu).add (h1.mul (hasDerivAt_centralBinomGF1 hu))
  have hev : (fun t : ℝ ↦ (4 - t) * t * centralBinomGF2 t) =ᶠ[𝓝 u]
      (fun t : ℝ ↦ centralBinomGF0 t + (3 * t - 2) * centralBinomGF1 t) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with t ht
    exact centralBinomGF1_ode ht
  have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  linarith

private lemma centralBinomGF3_ode {u : ℝ} (hu : |u| < 4) :
    (4 - u) * u * centralBinomGF4 u =
      9 * centralBinomGF2 u + (7 * u - 10) * centralBinomGF3 u := by
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ (4 - t) * t * centralBinomGF3 t)
      (((0 - 1) * u + (4 - u) * 1) * centralBinomGF3 u + (4 - u) * u * centralBinomGF4 u) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (4 - t) * t) ((0 - 1) * u + (4 - u) * 1) u :=
      ((hasDerivAt_const u 4).sub (hasDerivAt_id u)).mul (hasDerivAt_id u)
    exact h1.mul (hasDerivAt_centralBinomGF3 hu)
  have hd_rhs : HasDerivAt
      (fun t : ℝ ↦ 4 * centralBinomGF1 t + (5 * t - 6) * centralBinomGF2 t)
      (4 * centralBinomGF2 u +
        (5 * 1 * centralBinomGF2 u + (5 * u - 6) * centralBinomGF3 u)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 5 * t - 6) (5 * 1) u := by
      simpa using ((hasDerivAt_id u).const_mul 5).sub_const 6
    exact ((hasDerivAt_centralBinomGF1 hu).const_mul 4).add
      (h1.mul (hasDerivAt_centralBinomGF2 hu))
  have hev : (fun t : ℝ ↦ (4 - t) * t * centralBinomGF3 t) =ᶠ[𝓝 u]
      (fun t : ℝ ↦ 4 * centralBinomGF1 t + (5 * t - 6) * centralBinomGF2 t) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with t ht
    exact centralBinomGF2_ode ht
  have huniq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  linarith

private lemma centralBinomGF0_one :
    centralBinomGF0 1 = 4 / 3 + 2 * Real.pi * Real.sqrt 3 / 27 := by
  have h := tsum_pow_div_centralBinom_repaired (w := 1) (by norm_num)
  have hgf : centralBinomGF0 1 = ∑' n : ℕ, (1 : ℝ) ^ (2 * n) / (Nat.centralBinom n : ℝ) := by
    dsimp [centralBinomGF0]
    refine tsum_congr fun n ↦ by simp
  rw [hgf, h]
  have hatan : Real.arctan (1 / Real.sqrt (4 - (1 : ℝ) ^ 2)) = Real.pi / 6 := by
    have hsub : (4 : ℝ) - 1 ^ 2 = 3 := by norm_num
    rw [hsub, one_div, Real.arctan_inv_of_pos (Real.sqrt_pos.mpr (by norm_num)),
      Real.arctan_sqrt_three]
    ring
  have hpow32 : ((4 : ℝ) - 1 ^ 2) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
    have hsub : (4 : ℝ) - 1 ^ 2 = 3 := by norm_num
    have hexp : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsub, hexp, Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hatan, hpow32]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs3]
  ring_nf
  rw [hs3_sq]
  ring

private lemma centralBinomGF1_one :
    centralBinomGF1 1 = 2 / 3 + 2 * Real.pi * Real.sqrt 3 / 27 := by
  have h := centralBinomGF0_ode (u := 1) (by norm_num)
  rw [centralBinomGF0_one] at h
  linarith

private lemma centralBinomGF2_one :
    centralBinomGF2 1 = 2 / 3 + 4 * Real.pi * Real.sqrt 3 / 81 := by
  have h := centralBinomGF1_ode (u := 1) (by norm_num)
  rw [centralBinomGF0_one, centralBinomGF1_one] at h
  linarith

private lemma centralBinomGF3_one :
    centralBinomGF3 1 = 2 / 3 + 20 * Real.pi * Real.sqrt 3 / 243 := by
  have h := centralBinomGF2_ode (u := 1) (by norm_num)
  rw [centralBinomGF1_one, centralBinomGF2_one] at h
  linarith

private lemma centralBinomGF4_one :
    centralBinomGF4 1 = 4 / 3 + 16 * Real.pi * Real.sqrt 3 / 243 := by
  have h := centralBinomGF3_ode (u := 1) (by norm_num)
  rw [centralBinomGF2_one, centralBinomGF3_one] at h
  linarith

private lemma summable_nat_pow_div_centralBinom (k : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k / (Nat.centralBinom n : ℝ)) := by
  have hsum := summable_succ_pow_mul_geometric (k + 1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)
  refine Summable.of_norm_bounded
    (g := fun n : ℕ ↦ 2 * (((n : ℝ) + 1) ^ (k + 1) * (1 / 4 : ℝ) ^ n))
    (hsum.mul_left 2) fun n ↦ ?_
  have hcb_pos : (0 : ℝ) < (Nat.centralBinom n : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hle := inv_centralBinom_add_le 0 n
  rw [Nat.add_zero, one_div] at hle
  have hpow_le : (n : ℝ) ^ k ≤ ((n : ℝ) + 1) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k
  calc
    (n : ℝ) ^ k / (Nat.centralBinom n : ℝ)
      = (Nat.centralBinom n : ℝ)⁻¹ * (n : ℝ) ^ k := by ring
    _ ≤ (2 * (((n : ℝ) + 1) ^ 1 / (4 : ℝ) ^ n)) * ((n : ℝ) + 1) ^ k := by gcongr
    _ = 2 * (((n : ℝ) + 1) ^ (k + 1) * (1 / 4 : ℝ) ^ n) := by
        rw [pow_succ', one_div, inv_pow]; ring

/-- Closed-form evaluation of $\sum_{n=0}^{\infty} 1 / \binom{2n}{n}$. -/
theorem tsum_inv_centralBinom_one :
    ∑' n : ℕ, 1 / (Nat.centralBinom n : ℝ) = 4 / 3 + 2 * Real.pi * Real.sqrt 3 / 27 := by
  have h := centralBinomGF0_one
  dsimp [centralBinomGF0] at h
  simpa using h

/-- Closed-form evaluation of $\sum_{n=0}^{\infty} n / \binom{2n}{n}$. -/
theorem tsum_nat_div_centralBinom_one :
    ∑' n : ℕ, (n : ℝ) / (Nat.centralBinom n : ℝ) = 2 / 3 + 2 * Real.pi * Real.sqrt 3 / 27 := by
  have h := centralBinomGF1_one
  dsimp [centralBinomGF1] at h
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) / (Nat.centralBinom n : ℝ)) := by
    simpa using summable_nat_pow_div_centralBinom 1
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_div, zero_add]
  convert h using 1
  refine tsum_congr fun n ↦ by push_cast; ring

/-- Closed-form evaluation of $\sum_{n=0}^{\infty} n^{2} / \binom{2n}{n}$. -/
theorem tsum_nat_sq_div_centralBinom_one :
    ∑' n : ℕ, (n : ℝ) ^ 2 / (Nat.centralBinom n : ℝ) =
      4 / 3 + 10 * Real.pi * Real.sqrt 3 / 81 := by
  have h := centralBinomGF2_one
  dsimp [centralBinomGF2] at h
  have hs2 := summable_nat_pow_div_centralBinom 2
  have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) / (Nat.centralBinom n : ℝ)) := by
    simpa using summable_nat_pow_div_centralBinom 1
  have hs_fall : Summable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) / (Nat.centralBinom n : ℝ)) := by
    refine (hs2.sub hs1).congr fun n ↦ by ring
  have hfall : ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) / (Nat.centralBinom n : ℝ) =
      2 / 3 + 4 * Real.pi * Real.sqrt 3 / 81 := by
    rw [hs_fall.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_fall).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.cast_one, sub_self, mul_zero]
    convert h using 1
    refine tsum_congr fun n ↦ by push_cast; ring
  have hsplit : ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) / (Nat.centralBinom n : ℝ) =
      (∑' n : ℕ, (n : ℝ) ^ 2 / (Nat.centralBinom n : ℝ)) -
        ∑' n : ℕ, (n : ℝ) / (Nat.centralBinom n : ℝ) := by
    rw [← hs2.tsum_sub hs1]
    refine tsum_congr fun n ↦ by ring
  rw [hsplit, tsum_nat_div_centralBinom_one] at hfall
  linarith

private lemma tsum_falling3_div_centralBinom_one :
    ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (Nat.centralBinom n : ℝ) =
      2 / 3 + 20 * Real.pi * Real.sqrt 3 / 243 := by
  have h := centralBinomGF3_one
  dsimp [centralBinomGF3] at h
  have hs : Summable
      (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (Nat.centralBinom n : ℝ)) := by
    refine (((summable_nat_pow_div_centralBinom 3).sub
      ((summable_nat_pow_div_centralBinom 2).mul_left 3)).add
      ((summable_nat_pow_div_centralBinom 1).mul_left 2)).congr fun n ↦ by ring
  rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add,
    ((summable_nat_add_iff 2).mpr hs).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.cast_one, sub_self, mul_zero,
    Nat.cast_ofNat]
  convert h using 1
  refine tsum_congr fun n ↦ by push_cast; ring

private lemma tsum_falling4_div_centralBinom_one :
    ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) /
        (Nat.centralBinom n : ℝ) =
      4 / 3 + 16 * Real.pi * Real.sqrt 3 / 243 := by
  have h := centralBinomGF4_one
  dsimp [centralBinomGF4] at h
  have hs : Summable (fun n : ℕ ↦
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (Nat.centralBinom n : ℝ)) := by
    refine ((((summable_nat_pow_div_centralBinom 4).sub
      ((summable_nat_pow_div_centralBinom 3).mul_left 6)).add
      ((summable_nat_pow_div_centralBinom 2).mul_left 11)).sub
      ((summable_nat_pow_div_centralBinom 1).mul_left 6)).congr fun n ↦ by ring
  rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add,
    ((summable_nat_add_iff 2).mpr hs).tsum_eq_zero_add,
    ((summable_nat_add_iff 3).mpr hs).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.cast_one, sub_self, mul_zero,
    Nat.cast_ofNat]
  convert h using 1
  refine tsum_congr fun n ↦ by push_cast; ring

/-! ### Repaired Trisection Identity (Equation 3.5) and Counterexample -/

/-- Repaired equation (3.5): for `|w| < 4` and `r : ℕ`,
$$4 \sum_{n=1}^{\infty} \frac{w^{n}}{\binom{2n}{n} n^{r}} =
2 w + \frac{2 w^{2}}{3 \cdot 2^{r}} +
\sum_{n=1}^{\infty} \frac{w^{3n}}{\binom{6n}{3n}}
\left(\frac{w^{2}(9n^{2}+9n+2)}{(3n+2)^{r}(6n+3)(6n+1)} +
\frac{2w(3n+1)}{(6n+1)(3n+1)^{r}} + \frac{4}{(3n)^{r}}\right).$$ -/
theorem tsum_centralBinom_trisection_repaired {w : ℝ} (hw : |w| < 4) (r : ℕ) :
    4 * ∑' n : ℕ,
        w ^ (n + 1) / ((Nat.centralBinom (n + 1) : ℝ) * ((n + 1 : ℝ) ^ r)) =
      2 * w + 2 * w ^ 2 / (3 * (2 : ℝ) ^ r) +
        ∑' n : ℕ,
          (w ^ (3 * (n + 1)) / (Nat.centralBinom (3 * (n + 1)) : ℝ)) *
            (w ^ 2 * (9 * (n + 1 : ℝ) ^ 2 + 9 * (n + 1) + 2) /
                ((3 * (n + 1) + 2 : ℝ) ^ r * (6 * (n + 1) + 3) * (6 * (n + 1) + 1)) +
              2 * w * (3 * (n + 1) + 1) /
                ((6 * (n + 1) + 1) * (3 * (n + 1) + 1 : ℝ) ^ r) +
              4 / (3 * (n + 1) : ℝ) ^ r) := by
  let g : ℕ → ℝ := fun m ↦
    if m = 0 then 0 else 4 * (w ^ m / ((Nat.centralBinom m : ℝ) * ((m : ℝ) ^ r)))
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded
      (g := fun m : ℕ ↦ 4 * ((1 / (Nat.centralBinom m : ℝ)) * |w| ^ m))
      ((summable_centralBinomGF0 (by rwa [abs_abs])).mul_left 4) fun m ↦ ?_
    rcases m with _ | m
    · simp [g]
    · simp only [g, Nat.succ_ne_zero, ↓reduceIte, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_div, abs_pow]
      have hcb_pos : (0 : ℝ) < (Nat.centralBinom (m + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.centralBinom_pos (m + 1))
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hmr_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ r := pow_pos hm_pos r
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ r := one_le_pow₀ (by push_cast; linarith)
      rw [abs_of_pos hcb_pos, abs_of_pos hm_pos]
      have hdiv : |w| ^ (m + 1) / ((Nat.centralBinom (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ r)) ≤
          (1 / (Nat.centralBinom (m + 1) : ℝ)) * |w| ^ (m + 1) := by
        rw [div_le_iff₀ (mul_pos hcb_pos hmr_pos)]
        calc
          |w| ^ (m + 1) = (1 / (Nat.centralBinom (m + 1) : ℝ)) * |w| ^ (m + 1) *
              ((Nat.centralBinom (m + 1) : ℝ) * 1) := by field_simp [hcb_pos.ne']
          _ ≤ (1 / (Nat.centralBinom (m + 1) : ℝ)) * |w| ^ (m + 1) *
              ((Nat.centralBinom (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ r)) := by gcongr
      linarith
  have hlhs : 4 * ∑' n : ℕ,
      w ^ (n + 1) / ((Nat.centralBinom (n + 1) : ℝ) * ((n + 1 : ℝ) ^ r)) = ∑' m : ℕ, g m := by
    rw [hg_sum.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [g, ↓reduceIte, Nat.succ_ne_zero, zero_add]
    refine tsum_congr fun n ↦ by push_cast; ring
  have hsplit3 := hg_sum.sum_add_tsum_nat_add 3
  rw [hlhs, ← hsplit3]
  have hhead : ∑ m ∈ Finset.range 3, g m = 2 * w + 2 * w ^ 2 / (3 * (2 : ℝ) ^ r) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [g, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, Nat.cast_one, one_pow,
      Nat.cast_ofNat]
    have hcb1 : (Nat.centralBinom 1 : ℝ) = 2 := by norm_num [Nat.centralBinom]
    have hcb2_nat : Nat.centralBinom 2 = 6 := by decide
    have hcb2 : (Nat.centralBinom 2 : ℝ) = 6 := by exact_mod_cast hcb2_nat
    rw [hcb1, hcb2]
    field_simp
    ring
  rw [hhead]
  congr 1
  have hshift_sum : Summable (fun k : ℕ ↦ g (k + 3)) := (summable_nat_add_iff 3).mpr hg_sum
  rw [tsum_trisect hshift_sum]
  refine tsum_congr fun n ↦ ?_
  have hidx0 : 3 * n + 3 = 3 * (n + 1) := by omega
  have hidx1 : (3 * n + 1) + 3 = 3 * (n + 1) + 1 := by omega
  have hidx2 : (3 * n + 2) + 3 = 3 * (n + 1) + 2 := by omega
  rw [hidx0, hidx1, hidx2]
  simp only [g, Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or, ↓reduceIte, Nat.succ_ne_zero]
  set m : ℕ := 3 * (n + 1)
  have hm_cast : (m : ℝ) = 3 * ((n : ℝ) + 1) := by dsimp only [m]; push_cast; ring
  have hcb_m : (Nat.centralBinom m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have h1 := centralBinom_add_one m
  have h2 := centralBinom_add_two m
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have h2m3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  have hmr : (m : ℝ) ^ r ≠ 0 := by dsimp only [m]; positivity
  have hm1r : ((m : ℝ) + 1) ^ r ≠ 0 := by positivity
  have hm2r : ((m : ℝ) + 2) ^ r ≠ 0 := by positivity
  have hpow1 : w ^ (m + 1) = w ^ m * w := by rw [pow_succ]
  have hpow2 : w ^ (m + 2) = w ^ m * w ^ 2 := by rw [pow_succ, pow_succ]; ring
  push_cast
  rw [hpow1, hpow2, h1, h2, hm_cast]
  field_simp [hcb_m, hm1, hm2, h2m1, h2m3, hmr, hm1r, hm2r]
  ring

/-- Counterexample showing that the unamended source equation (3.5) fails at `w = 1 / 2, r = 0`:
the printed leading term `2 w^2` instead of `2 w` causes a discrepancy of `-1 / 2`. -/
theorem eq_3_5_counterexample :
    ¬ (∀ (w : ℝ) (r : ℕ), |w| < 4 →
      4 * ∑' n : ℕ,
          w ^ (n + 1) / ((Nat.centralBinom (n + 1) : ℝ) * ((n + 1 : ℝ) ^ r)) =
        2 * w ^ 2 + 2 * w ^ 2 / (3 * (2 : ℝ) ^ r) +
          ∑' n : ℕ,
            (w ^ (3 * (n + 1)) / (Nat.centralBinom (3 * (n + 1)) : ℝ)) *
              (w ^ 2 * (9 * (n + 1 : ℝ) ^ 2 + 9 * (n + 1) + 2) /
                  ((3 * (n + 1) + 2 : ℝ) ^ r * (6 * (n + 1) + 3) * (6 * (n + 1) + 1)) +
                2 * w * (3 * (n + 1) + 1) /
                  ((6 * (n + 1) + 1) * (3 * (n + 1) + 1 : ℝ) ^ r) +
                4 / (3 * (n + 1) : ℝ) ^ r)) := by
  intro h
  have hbad := h (1 / 2) 0 (by norm_num)
  have hgood := tsum_centralBinom_trisection_repaired (w := 1 / 2) (by norm_num) 0
  linarith

/-! ### Accelerated Central Binomial Series for $\binom{6n}{3n}$ and $\binom{10n}{5n}$
(Equations 3.6–3.9) -/

/-- Equation (3.6): trisection identity relating the accelerated $\binom{6n}{3n}$ series to
moments of $1 / \binom{2n}{n}$. -/
theorem tsum_centralBinom_6n_identity :
    3 * ∑' n : ℕ,
        (63 * (n + 1 : ℝ) ^ 2 - 27 * (n + 1) + 4) /
          (Nat.centralBinom (3 * (n + 1)) : ℝ) =
      16 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2 / (Nat.centralBinom (n + 1) : ℝ)) -
        32 * ∑' n : ℕ, ((n + 1 : ℝ) / (Nat.centralBinom (n + 1) : ℝ)) +
        12 * ∑' n : ℕ, (1 / (Nat.centralBinom (n + 1) : ℝ)) := by
  let f : ℕ → ℝ := fun m ↦
    (16 * (m : ℝ) ^ 2 - 32 * (m : ℝ) + 12) / (Nat.centralBinom m : ℝ)
  have hf_sum : Summable f := by
    refine (((summable_nat_pow_div_centralBinom 2).mul_left 16).sub
      ((summable_nat_pow_div_centralBinom 1).mul_left 32)).add
      ((summable_nat_pow_div_centralBinom 0).mul_left 12) |>.congr fun m ↦ ?_
    dsimp only [f]; simp only [pow_zero]; ring
  have hrhs : 16 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2 / (Nat.centralBinom (n + 1) : ℝ)) -
      32 * ∑' n : ℕ, ((n + 1 : ℝ) / (Nat.centralBinom (n + 1) : ℝ)) +
      12 * ∑' n : ℕ, (1 / (Nat.centralBinom (n + 1) : ℝ)) =
      ∑' n : ℕ, f (n + 1) := by
    have hs2 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2 / (Nat.centralBinom (n + 1) : ℝ))) := by
      refine ((summable_nat_add_iff 1).mpr (summable_nat_pow_div_centralBinom 2)).congr
        fun n ↦ ?_
      push_cast; ring
    have hs1 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) / (Nat.centralBinom (n + 1) : ℝ))) := by
      refine ((summable_nat_add_iff 1).mpr (summable_nat_pow_div_centralBinom 1)).congr
        fun n ↦ ?_
      push_cast; ring
    have hs0 : Summable (fun n : ℕ ↦ (1 / (Nat.centralBinom (n + 1) : ℝ))) := by
      refine ((summable_nat_add_iff 1).mpr (summable_nat_pow_div_centralBinom 0)).congr
        fun n ↦ ?_
      push_cast; ring
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs2.mul_left 16).tsum_sub (hs1.mul_left 32),
      ← ((hs2.mul_left 16).sub (hs1.mul_left 32)).tsum_add (hs0.mul_left 12)]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]; push_cast; ring
  rw [hrhs]
  have hshift_sum : Summable (fun n : ℕ ↦ f (n + 1)) := (summable_nat_add_iff 1).mpr hf_sum
  have hsplit2 := hshift_sum.sum_add_tsum_nat_add 2
  rw [← hsplit2]
  have hhead : ∑ m ∈ Finset.range 2, f (m + 1) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    dsimp only [f]
    have hcb1 : (Nat.centralBinom 1 : ℝ) = 2 := by norm_num [Nat.centralBinom]
    have hcb2_nat : Nat.centralBinom 2 = 6 := by decide
    have hcb2 : (Nat.centralBinom 2 : ℝ) = 6 := by exact_mod_cast hcb2_nat
    norm_num [hcb1, hcb2]
  rw [hhead, zero_add]
  have hshift3 : Summable (fun n : ℕ ↦ f ((n + 2) + 1)) :=
    (summable_nat_add_iff 2).mpr hshift_sum
  rw [tsum_trisect hshift3, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hidx0 : (3 * n + 2) + 1 = 3 * (n + 1) := by omega
  have hidx2 : 3 * n + 2 + 2 + 1 = 3 * (n + 1) + 2 := by omega
  rw [hidx0, hidx2]
  dsimp only [f]
  set m : ℕ := 3 * (n + 1)
  have hm_cast : (m : ℝ) = 3 * ((n : ℝ) + 1) := by dsimp only [m]; push_cast; ring
  have hcb_m : (Nat.centralBinom m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have h1 := centralBinom_add_one m
  have h2 := centralBinom_add_two m
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have h2m3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  push_cast
  rw [h1, h2, hm_cast]
  field_simp [hcb_m, hm1, hm2, h2m1, h2m3]
  ring

/-- Equation (3.7): closed-form evaluation
$$3 \sum_{n=1}^{\infty} \frac{63 n^{2} - 27 n + 4}{\binom{6n}{3n}} =
\frac{40 \pi \sqrt{3}}{81} + 4.$$ -/
theorem tsum_centralBinom_6n_closed_form :
    3 * ∑' n : ℕ,
        (63 * (n + 1 : ℝ) ^ 2 - 27 * (n + 1) + 4) /
          (Nat.centralBinom (3 * (n + 1)) : ℝ) =
      40 * Real.pi * Real.sqrt 3 / 81 + 4 := by
  rw [tsum_centralBinom_6n_identity]
  have hs0 : ∑' n : ℕ, (1 / (Nat.centralBinom (n + 1) : ℝ)) =
      1 / 3 + 2 * Real.pi * Real.sqrt 3 / 27 := by
    have h := tsum_inv_centralBinom_one
    have hsum0 : Summable (fun n : ℕ ↦ 1 / (Nat.centralBinom n : ℝ)) := by
      simpa using summable_nat_pow_div_centralBinom 0
    rw [hsum0.tsum_eq_zero_add] at h
    simp only [Nat.centralBinom_zero, Nat.cast_one, div_one] at h
    linarith
  have hs1 : ∑' n : ℕ, ((n + 1 : ℝ) / (Nat.centralBinom (n + 1) : ℝ)) =
      2 / 3 + 2 * Real.pi * Real.sqrt 3 / 27 := by
    have h := tsum_nat_div_centralBinom_one
    have hsum1 : Summable (fun n : ℕ ↦ (n : ℝ) / (Nat.centralBinom n : ℝ)) := by
      simpa using summable_nat_pow_div_centralBinom 1
    rw [hsum1.tsum_eq_zero_add] at h
    simp only [Nat.cast_zero, zero_div, zero_add] at h
    convert h using 1
    refine tsum_congr fun n ↦ by push_cast; ring
  have hs2 : ∑' n : ℕ, ((n + 1 : ℝ) ^ 2 / (Nat.centralBinom (n + 1) : ℝ)) =
      4 / 3 + 10 * Real.pi * Real.sqrt 3 / 81 := by
    have h := tsum_nat_sq_div_centralBinom_one
    rw [(summable_nat_pow_div_centralBinom 2).tsum_eq_zero_add] at h
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_add] at h
    convert h using 1
    refine tsum_congr fun n ↦ by push_cast; ring
  rw [hs0, hs1, hs2]
  ring

/-- Equation (3.8): quintic polynomial-division acceleration seed for `1 / 4 < w`,
$$\int_{0}^{1} \frac{Q_{5}(x, w)}{w^{5} - x^{5}(1 - x)^{5}}\,dx =
\int_{0}^{1} \frac{1}{w - x(1 - x)}\,dx.$$ -/
theorem integral_quintic_accel_seed {w : ℝ} (hw : 1 / 4 < w) :
    ∫ x : ℝ in (0 : ℝ)..1,
        (x ^ 8 - 4 * x ^ 7 + (6 - w) * x ^ 6 + (3 * w - 4) * x ^ 5 +
          (w ^ 2 - 3 * w + 1) * x ^ 4 + (w - 2 * w ^ 2) * x ^ 3 +
          (w ^ 2 - w ^ 3) * x ^ 2 + w ^ 3 * x + w ^ 4) /
          (w ^ 5 - x ^ 5 * (1 - x) ^ 5) =
      ∫ x : ℝ in (0 : ℝ)..1, 1 / (w - x * (1 - x)) := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  have hx0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hxw : x * (1 - x) < w := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hden1 : w - x * (1 - x) ≠ 0 := by linarith
  have hden2 : w ^ 5 - x ^ 5 * (1 - x) ^ 5 ≠ 0 := by
    have hpow : (x * (1 - x)) ^ 5 < w ^ 5 := pow_lt_pow_left₀ hxw hx0 (by decide)
    have hrew : x ^ 5 * (1 - x) ^ 5 = (x * (1 - x)) ^ 5 := by ring
    linarith
  field_simp [hden1, hden2]
  ring

/-- Equation (3.9), first equality: quintisection identity relating the accelerated
$\binom{10n}{5n}$ series to moments of $1 / \binom{2n}{n}$. -/
theorem tsum_centralBinom_10n_identity :
    ∑' n : ℕ,
        (213125 * (n : ℝ) ^ 4 - 278000 * n ^ 3 + 139975 * n ^ 2 - 26800 * n + 1596) /
          (Nat.centralBinom (5 * n) : ℝ) =
      16 * ∑' n : ℕ,
        (16 * (n : ℝ) ^ 4 - 128 * n ^ 3 + 344 * n ^ 2 - 352 * n + 105) /
          (Nat.centralBinom n : ℝ) := by
  let f : ℕ → ℝ := fun m ↦
    16 * ((16 * (m : ℝ) ^ 4 - 128 * (m : ℝ) ^ 3 + 344 * (m : ℝ) ^ 2 - 352 * (m : ℝ) + 105) /
      (Nat.centralBinom m : ℝ))
  have hf_sum : Summable f := by
    have hs4 := (summable_nat_pow_div_centralBinom 4).mul_left 16
    have hs3 := (summable_nat_pow_div_centralBinom 3).mul_left 128
    have hs2 := (summable_nat_pow_div_centralBinom 2).mul_left 344
    have hs1 := (summable_nat_pow_div_centralBinom 1).mul_left 352
    have hs0 := (summable_nat_pow_div_centralBinom 0).mul_left 105
    refine ((((hs4.sub hs3).add hs2).sub hs1).add hs0).mul_left 16 |>.congr fun m ↦ ?_
    dsimp only [f]; simp only [pow_zero]; ring
  have hrhs : 16 * ∑' n : ℕ,
      (16 * (n : ℝ) ^ 4 - 128 * n ^ 3 + 344 * n ^ 2 - 352 * n + 105) /
        (Nat.centralBinom n : ℝ) = ∑' m : ℕ, f m := by
    dsimp only [f]; rw [tsum_mul_left]
  rw [hrhs, tsum_quintisect hf_sum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [f]
  set m : ℕ := 5 * n
  have hm_cast : (m : ℝ) = 5 * (n : ℝ) := by dsimp only [m]; push_cast; ring
  have hcb_m : (Nat.centralBinom m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have h1 := centralBinom_add_one m
  have h2 := centralBinom_add_two m
  have h3 := centralBinom_add_three m
  have h4 := centralBinom_add_four m
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
  have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have h2m3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  have h2m5 : 2 * (m : ℝ) + 5 ≠ 0 := by positivity
  have h2m7 : 2 * (m : ℝ) + 7 ≠ 0 := by positivity
  push_cast
  rw [h1, h2, h3, h4, hm_cast]
  field_simp [hcb_m, hm1, hm2, hm3, hm4, h2m1, h2m3, h2m5, h2m7]
  ring

/-- Equation (3.9), closed-form evaluation:
$$\sum_{n=0}^{\infty} \frac{213125 n^{4} - 278000 n^{3} + 139975 n^{2} - 26800 n + 1596}
{\binom{10n}{5n}} = \frac{1120 \pi \sqrt{3}}{81} + 1728.$$ -/
theorem tsum_centralBinom_10n_closed_form :
    ∑' n : ℕ,
        (213125 * (n : ℝ) ^ 4 - 278000 * n ^ 3 + 139975 * n ^ 2 - 26800 * n + 1596) /
          (Nat.centralBinom (5 * n) : ℝ) =
      1120 * Real.pi * Real.sqrt 3 / 81 + 1728 := by
  rw [tsum_centralBinom_10n_identity]
  have hs_fall1 : ∑' n : ℕ, (n : ℝ) / (Nat.centralBinom n : ℝ) =
      2 / 3 + 2 * Real.pi * Real.sqrt 3 / 27 := tsum_nat_div_centralBinom_one
  have hs_fall2 : ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) / (Nat.centralBinom n : ℝ) =
      2 / 3 + 4 * Real.pi * Real.sqrt 3 / 81 := by
    have h := centralBinomGF2_one
    dsimp [centralBinomGF2] at h
    have hs : Summable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) / (Nat.centralBinom n : ℝ)) := by
      refine ((summable_nat_pow_div_centralBinom 2).sub
        (summable_nat_pow_div_centralBinom 1)).congr fun n ↦ by ring
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.cast_one, sub_self, mul_zero]
    convert h using 1
    refine tsum_congr fun n ↦ by push_cast; ring
  have hs_f4 : Summable (fun n : ℕ ↦
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (Nat.centralBinom n : ℝ)) := by
    refine ((((summable_nat_pow_div_centralBinom 4).sub
      ((summable_nat_pow_div_centralBinom 3).mul_left 6)).add
      ((summable_nat_pow_div_centralBinom 2).mul_left 11)).sub
      ((summable_nat_pow_div_centralBinom 1).mul_left 6)).congr fun n ↦ by ring
  have hs_f3 : Summable
      (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (Nat.centralBinom n : ℝ)) := by
    refine (((summable_nat_pow_div_centralBinom 3).sub
      ((summable_nat_pow_div_centralBinom 2).mul_left 3)).add
      ((summable_nat_pow_div_centralBinom 1).mul_left 2)).congr fun n ↦ by ring
  have hs_f2 : Summable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) / (Nat.centralBinom n : ℝ)) := by
    refine ((summable_nat_pow_div_centralBinom 2).sub
      (summable_nat_pow_div_centralBinom 1)).congr fun n ↦ by ring
  have hs_f1 : Summable (fun n : ℕ ↦ (n : ℝ) / (Nat.centralBinom n : ℝ)) := by
    simpa using summable_nat_pow_div_centralBinom 1
  have hs_f0 : Summable (fun n : ℕ ↦ 1 / (Nat.centralBinom n : ℝ)) := by
    simpa using summable_nat_pow_div_centralBinom 0
  have hdecomp : ∑' n : ℕ,
      (16 * (n : ℝ) ^ 4 - 128 * n ^ 3 + 344 * n ^ 2 - 352 * n + 105) /
        (Nat.centralBinom n : ℝ) =
      16 * (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) /
          (Nat.centralBinom n : ℝ)) -
        32 * (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (Nat.centralBinom n : ℝ)) +
        72 * (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) / (Nat.centralBinom n : ℝ)) -
        120 * (∑' n : ℕ, (n : ℝ) / (Nat.centralBinom n : ℝ)) +
        105 * (∑' n : ℕ, 1 / (Nat.centralBinom n : ℝ)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs_f4.mul_left 16).tsum_sub (hs_f3.mul_left 32),
      ← ((hs_f4.mul_left 16).sub (hs_f3.mul_left 32)).tsum_add (hs_f2.mul_left 72),
      ← (((hs_f4.mul_left 16).sub (hs_f3.mul_left 32)).add (hs_f2.mul_left 72)).tsum_sub
        (hs_f1.mul_left 120),
      ← ((((hs_f4.mul_left 16).sub (hs_f3.mul_left 32)).add (hs_f2.mul_left 72)).sub
        (hs_f1.mul_left 120)).tsum_add (hs_f0.mul_left 105)]
    refine tsum_congr fun n ↦ by ring
  rw [hdecomp, tsum_falling4_div_centralBinom_one, tsum_falling3_div_centralBinom_one,
    hs_fall2, hs_fall1, tsum_inv_centralBinom_one]
  ring

end Papers.arxiv_2402_08693
