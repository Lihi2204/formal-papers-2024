module

/- Source paper attribution (adapted work):
Title: On other two representations of the C-recursive integer sequences by terms in modular
arithmetic
Authors: Mihai Prunescu
Source: arXiv:2406.06436, https://arxiv.org/abs/2406.06436
Copyright: Copyright (c) 2024 Mihai Prunescu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2406_06436.Decomposition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential Growth Inequalities for C-Recursive Sequences

This module formalizes exponential upper bounds `|s n| < c ^ (n + 1)` and `‖s n‖ < b ^ (n / 3)`
for C-finite and C-recursive sequences, the real power comparison estimate
`c ^ (n + 1) < b ^ (n / s)`, the counterexample refuting the `n = 0` case of the `n / 3` bound,
and the `b ^ (k / 3)` bounds on the coefficients of `remPoly`.

## Main declarations

* `abs_lt_pow_succ_of_bound`: explicit integer bound `|s n| < c ^ (n + 1)` from coefficient and
  initial-value bounds.
* `exists_norm_lt_pow_succ_of_isCFinite`, `exists_norm_lt_pow_succ`,
  `exists_abs_lt_pow_succ_int`: existence of `c ≥ 1` with `‖s n‖ < (c : ℝ) ^ (n + 1)`.
* `rpow_add_one_lt_rpow_div`, `pow_succ_lt_rpow_div`: real power inequality
  `c ^ (n + 1) < b ^ (n / s)` for `s ≥ 1`, `b > c ^ (2 * s) > 1`, and `n ≥ 1`.
* `exists_norm_lt_rpow_div_three_of_isCFinite`, `exists_norm_lt_rpow_div_three`: repaired `n / 3`
  exponential growth bound for `n ≥ 1`.
* `counterexample_lemman3_at_zero`: refutation of the `n = 0` case on `s ≡ 1`.
* `exists_abs_coeff_remPoly_lt_rpow_div_three`, `exists_coeff_remPoly_abs_lt_rpow_div_three`:
  `b ^ (k / 3)` bounds on the coefficients of `remPoly` for `k ≥ d - 1`.

## Source correspondence

* Section 3 (`arXiv:2406.06436`, `LemmaGeneralInequality`, `Lemman/s`, `Lemman/3`,
  `Lemmacoeffinequalities`): `exists_norm_lt_pow_succ_of_isCFinite`,
  `exists_norm_lt_pow_succ`, `exists_abs_lt_pow_succ_int`, `rpow_add_one_lt_rpow_div`,
  `pow_succ_lt_rpow_div`, `exists_norm_lt_rpow_div_three`, `counterexample_lemman3_at_zero`,
  `exists_abs_coeff_remPoly_lt_rpow_div_three`, `exists_coeff_remPoly_abs_lt_rpow_div_three`.
* Section 6 (`arXiv:2406.06436`, `TheoremIntegers` explicit bound): `abs_lt_pow_succ_of_bound`.

## Formalization notes

* `Lemman/3` (`arXiv:2406.06436`, Section 3) states `|s(n)| < b^{n/3}` for all `n ≥ 0`. At
  `n = 0`, `b^{0/3} = 1`, which fails for the constant C-recursive sequence `s ≡ 1`
  (`counterexample_lemman3_at_zero`). The bound holds for all `1 ≤ n`
  (`exists_norm_lt_rpow_div_three`).
-/

@[expose] public section

namespace Papers.arxiv_2406_06436

open Finset Filter Polynomial Topology LinearRecurrence

section GrowthBounds

/-- Explicit exponential growth bound for integer homogeneous linear recurrences: if `s : ℕ → ℤ`
satisfies `IsHomogRecurrence d α s` and `c : ℤ` satisfies `(d : ℤ) * ∑ j : Fin d, |α j| < c`
together with initial bounds `|s j| < c ^ ((j : ℕ) + 1)` for all `j : Fin d`, then
`|s n| < c ^ (n + 1)` for every `n : ℕ`. -/
theorem abs_lt_pow_succ_of_bound {d : ℕ} {α : Fin d → ℤ} {s : ℕ → ℤ}
    (hrec : IsHomogRecurrence d α s) {c : ℤ} (hα : (d : ℤ) * ∑ j : Fin d, |α j| < c)
    (hinit : ∀ j : Fin d, |s j| < c ^ ((j : ℕ) + 1)) (n : ℕ) :
    |s n| < c ^ (n + 1) := by
  have hsum_nonneg : 0 ≤ ∑ j : Fin d, |α j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (α j)
  have hc_pos : 0 < c := by nlinarith [Nat.cast_nonneg (α := ℤ) d, hsum_nonneg]
  have hc1 : 1 ≤ c := by omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n d with hnd | hdn
    · exact hinit ⟨n, hnd⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hdn
      have hrec_m := (isHomogRecurrence_iff d α s).mp hrec m
      have hs_eq : s (m + d) = -∑ j : Fin d, α j * s (m + (d - 1 - (j : ℕ))) :=
        eq_neg_of_add_eq_zero_left hrec_m
      have htri :
          |s (m + d)| ≤ ∑ j : Fin d, |α j| * |s (m + (d - 1 - (j : ℕ)))| := by
        rw [hs_eq, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      have hterm :
          ∑ j : Fin d, |α j| * |s (m + (d - 1 - (j : ℕ)))| ≤
            (∑ j : Fin d, |α j|) * c ^ (m + d) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_lt : (j : ℕ) < d := j.isLt
        have hm_lt : m + (d - 1 - (j : ℕ)) < m + d := by omega
        have hih := ih (m + (d - 1 - (j : ℕ))) hm_lt
        have hpow : c ^ (m + (d - 1 - (j : ℕ)) + 1) ≤ c ^ (m + d) :=
          pow_le_pow_right₀ hc1 (by omega)
        exact mul_le_mul_of_nonneg_left (hih.le.trans hpow) (abs_nonneg (α j))
      have hsum_lt : ∑ j : Fin d, |α j| < c := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp [hc_pos]
        · have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
          have hmul : ∑ j : Fin d, |α j| ≤ (d : ℤ) * ∑ j : Fin d, |α j| := by
            nlinarith [hsum_nonneg]
          exact hmul.trans_lt hα
      have hpow_pos : 0 < c ^ (m + d) := pow_pos hc_pos (m + d)
      calc
        |s (m + d)| ≤ ∑ j : Fin d, |α j| * |s (m + (d - 1 - (j : ℕ)))| := htri
        _ ≤ (∑ j : Fin d, |α j|) * c ^ (m + d) := hterm
        _ < c * c ^ (m + d) := mul_lt_mul_of_pos_right hsum_lt hpow_pos
        _ = c ^ (m + d + 1) := by rw [pow_succ']

/-- Every C-finite complex sequence `s : ℕ → ℂ` satisfies `‖s n‖ < (c : ℝ) ^ (n + 1)` for some
integer `c ≥ 1` and all `n : ℕ`. -/
theorem exists_norm_lt_pow_succ_of_isCFinite {s : ℕ → ℂ} (hs : IsCFinite s) :
    ∃ c : ℤ, 1 ≤ c ∧ ∀ n : ℕ, ‖s n‖ < (c : ℝ) ^ (n + 1) := by
  rw [isCFinite_iff] at hs
  obtain ⟨E, hE⟩ := hs
  let M : ℝ := max 1 ((∑ i : Fin E.order, ‖E.coeffs i‖) + ∑ i : Fin E.order, ‖s i‖)
  obtain ⟨c₀, hc₀⟩ := exists_nat_gt M
  have h1_lt : (1 : ℝ) < (c₀ : ℝ) := (le_max_left _ _).trans_lt hc₀
  have hc1 : (1 : ℤ) ≤ (c₀ : ℤ) := by exact_mod_cast h1_lt.le
  refine ⟨(c₀ : ℤ), hc1, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n E.order with hn | hn
    · have hsingle : ‖s n‖ ≤ ∑ i : Fin E.order, ‖s (i : ℕ)‖ :=
        Finset.single_le_sum (f := fun i : Fin E.order ↦ ‖s (i : ℕ)‖)
          (fun i _ ↦ norm_nonneg _) (Finset.mem_univ ⟨n, hn⟩)
      have hcoeff_nonneg : 0 ≤ ∑ i : Fin E.order, ‖E.coeffs i‖ :=
        Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      have hs_lt : ‖s n‖ < (c₀ : ℝ) := by
        calc
          ‖s n‖ ≤ ∑ i : Fin E.order, ‖s i‖ := hsingle
          _ ≤ (∑ i : Fin E.order, ‖E.coeffs i‖) + ∑ i : Fin E.order, ‖s i‖ := by linarith
          _ ≤ M := le_max_right _ _
          _ < (c₀ : ℝ) := hc₀
      have hpow : (c₀ : ℝ) ≤ ((c₀ : ℤ) : ℝ) ^ (n + 1) := by
        simpa using le_self_pow₀ h1_lt.le (Nat.succ_ne_zero n)
      exact hs_lt.trans_le hpow
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hEm : s (m + E.order) = ∑ i : Fin E.order, E.coeffs i * s (m + (i : ℕ)) := hE m
      have htri :
          ‖s (m + E.order)‖ ≤ ∑ i : Fin E.order, ‖E.coeffs i‖ * ‖s (m + (i : ℕ))‖ := by
        rw [hEm]
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun i _ ↦ norm_mul _ _
      have hterm :
          ∑ i : Fin E.order, ‖E.coeffs i‖ * ‖s (m + (i : ℕ))‖ ≤
            (∑ i : Fin E.order, ‖E.coeffs i‖) * ((c₀ : ℤ) : ℝ) ^ (m + E.order) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi_lt : (i : ℕ) < E.order := i.isLt
        have hm_lt : m + (i : ℕ) < m + E.order := by omega
        have hih := ih (m + (i : ℕ)) hm_lt
        have hpow : ((c₀ : ℤ) : ℝ) ^ (m + (i : ℕ) + 1) ≤ ((c₀ : ℤ) : ℝ) ^ (m + E.order) :=
          pow_le_pow_right₀ (by exact_mod_cast h1_lt.le) (by omega)
        exact mul_le_mul_of_nonneg_left (hih.le.trans hpow) (norm_nonneg _)
      have hsum_nonneg : 0 ≤ ∑ i : Fin E.order, ‖s i‖ :=
        Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      have hcoeff_lt : ∑ i : Fin E.order, ‖E.coeffs i‖ < ((c₀ : ℤ) : ℝ) := by
        calc
          ∑ i : Fin E.order, ‖E.coeffs i‖
            ≤ (∑ i : Fin E.order, ‖E.coeffs i‖) + ∑ i : Fin E.order, ‖s i‖ := by linarith
          _ ≤ M := le_max_right _ _
          _ < (c₀ : ℝ) := hc₀
          _ = ((c₀ : ℤ) : ℝ) := by simp
      have hpow_pos : (0 : ℝ) < ((c₀ : ℤ) : ℝ) ^ (m + E.order) :=
        pow_pos (by exact_mod_cast zero_lt_one.trans h1_lt) _
      calc
        ‖s (m + E.order)‖
          ≤ ∑ i : Fin E.order, ‖E.coeffs i‖ * ‖s (m + (i : ℕ))‖ := htri
        _ ≤ (∑ i : Fin E.order, ‖E.coeffs i‖) * ((c₀ : ℤ) : ℝ) ^ (m + E.order) := hterm
        _ < ((c₀ : ℤ) : ℝ) * ((c₀ : ℤ) : ℝ) ^ (m + E.order) :=
            mul_lt_mul_of_pos_right hcoeff_lt hpow_pos
        _ = ((c₀ : ℤ) : ℝ) ^ (m + E.order + 1) := by rw [pow_succ']

/-- Every C-recursive complex sequence `s : ℕ → ℂ` satisfies `‖s n‖ < (c : ℝ) ^ (n + 1)` for
some integer `c ≥ 1` and all `n : ℕ`. -/
theorem exists_norm_lt_pow_succ {s : ℕ → ℂ} (hs : IsCRecursive s) :
    ∃ c : ℤ, 1 ≤ c ∧ ∀ n : ℕ, ‖s n‖ < (c : ℝ) ^ (n + 1) :=
  exists_norm_lt_pow_succ_of_isCFinite hs.isCFinite

/-- Every C-recursive integer sequence `s : ℕ → ℤ` satisfies `|s n| < c ^ (n + 1)` for some
integer `c ≥ 1` and all `n : ℕ`. -/
theorem exists_abs_lt_pow_succ_int {s : ℕ → ℤ} (hs : IsCRecursive s) :
    ∃ c : ℤ, 1 ≤ c ∧ ∀ n : ℕ, |s n| < c ^ (n + 1) := by
  obtain ⟨d, _, α, _, hrec⟩ := hs
  let c : ℤ := (d : ℤ) * ∑ j : Fin d, |α j| + ∑ j : Fin d, |s (j : ℕ)| + 1
  have hα_nonneg : 0 ≤ (d : ℤ) * ∑ j : Fin d, |α j| :=
    mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun j _ ↦ abs_nonneg (α j))
  have hs_nonneg : 0 ≤ ∑ j : Fin d, |s (j : ℕ)| :=
    Finset.sum_nonneg fun j _ ↦ abs_nonneg (s (j : ℕ))
  have hc1 : 1 ≤ c := by dsimp [c]; linarith
  have hα : (d : ℤ) * ∑ j : Fin d, |α j| < c := by dsimp [c]; linarith
  have hinit : ∀ j : Fin d, |s (j : ℕ)| < c ^ ((j : ℕ) + 1) := fun j ↦ by
    have hj_le : |s (j : ℕ)| ≤ ∑ k : Fin d, |s (k : ℕ)| :=
      Finset.single_le_sum (f := fun k : Fin d ↦ |s (k : ℕ)|)
        (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hlt_c : |s (j : ℕ)| < c := by dsimp [c]; linarith
    have hc_pow : c ≤ c ^ ((j : ℕ) + 1) := le_self_pow₀ hc1 (Nat.succ_ne_zero _)
    exact hlt_c.trans_le hc_pow
  exact ⟨c, hc1, abs_lt_pow_succ_of_bound hrec hα hinit⟩

end GrowthBounds

section PowerInequalities

/-- If `s ≥ 1`, `c ≥ 0`, and `b > c ^ (2 * s) > 1`, then `c ^ ((n : ℝ) + 1) < b ^ ((n : ℝ) / s)`
for every natural number `n ≥ 1`. -/
theorem rpow_add_one_lt_rpow_div {b c s : ℝ} (hs : 1 ≤ s) (hc0 : 0 ≤ c) (hc : 1 < c ^ (2 * s))
    (hb : c ^ (2 * s) < b) (n : ℕ) (hn : 1 ≤ n) :
    c ^ ((n : ℝ) + 1) < b ^ ((n : ℝ) / s) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have h2s : 0 < 2 * s := by positivity
  have h1b : 1 < b := hc.trans hb
  have hexp_pos : 0 < ((n : ℝ) + 1) / (2 * s) := by positivity
  have hrew : c ^ ((n : ℝ) + 1) = (c ^ (2 * s)) ^ (((n : ℝ) + 1) / (2 * s)) := by
    rw [← Real.rpow_mul hc0]
    congr 1
    field_simp
  have hlt :
      (c ^ (2 * s)) ^ (((n : ℝ) + 1) / (2 * s)) < b ^ (((n : ℝ) + 1) / (2 * s)) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg hc0 _) hb hexp_pos
  have hexp_le : ((n : ℝ) + 1) / (2 * s) ≤ (n : ℝ) / s := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ h2s hs0]
    nlinarith
  have hle : b ^ (((n : ℝ) + 1) / (2 * s)) ≤ b ^ ((n : ℝ) / s) :=
    Real.rpow_le_rpow_of_exponent_le h1b.le hexp_le
  exact hrew ▸ hlt.trans_le hle

/-- Natural-exponent variant of `rpow_add_one_lt_rpow_div`: if `s ≥ 1`, `c ≥ 0`,
and `b > c ^ (2 * s) > 1`, then `(c : ℝ) ^ (n + 1) < b ^ ((n : ℝ) / s)` for every `n ≥ 1`. -/
theorem pow_succ_lt_rpow_div {b c s : ℝ} (hs : 1 ≤ s) (hc0 : 0 ≤ c) (hc : 1 < c ^ (2 * s))
    (hb : c ^ (2 * s) < b) (n : ℕ) (hn : 1 ≤ n) :
    (c : ℝ) ^ (n + 1) < b ^ ((n : ℝ) / s) := by
  have h := rpow_add_one_lt_rpow_div hs hc0 hc hb n hn
  rwa [← Nat.cast_add_one, Real.rpow_natCast] at h

/-- Every C-finite complex sequence `s : ℕ → ℂ` satisfies `‖s n‖ < (b : ℝ) ^ ((n : ℝ) / 3)` for
some `b ≥ 1` and all `n ≥ 1`. -/
theorem exists_norm_lt_rpow_div_three_of_isCFinite {s : ℕ → ℂ} (hs : IsCFinite s) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ n : ℕ, 1 ≤ n → ‖s n‖ < (b : ℝ) ^ ((n : ℝ) / 3) := by
  obtain ⟨c, hc1, hc⟩ := exists_norm_lt_pow_succ_of_isCFinite hs
  let c' : ℤ := c + 1
  have hc'2 : 2 ≤ c' := by dsimp [c']; omega
  have hc'0 : 0 ≤ (c' : ℝ) := by exact_mod_cast (by omega : 0 ≤ c')
  have hc'1 : (1 : ℝ) < (c' : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < c')
  have hc'_pow : 1 < (c' : ℝ) ^ (2 * (3 : ℝ)) := Real.one_lt_rpow hc'1 (by norm_num)
  let b : ℕ := c'.natAbs ^ 6 + 1
  have hb1 : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hc'_eq : (c' : ℝ) = (c'.natAbs : ℝ) := by
    have hnn : 0 ≤ c' := by omega
    exact congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hnn).symm
  have hb_gt : (c' : ℝ) ^ (2 * (3 : ℝ)) < (b : ℝ) := by
    have h6 : (2 * (3 : ℝ)) = ((6 : ℕ) : ℝ) := by norm_num
    rw [h6, Real.rpow_natCast, hc'_eq]
    exact_mod_cast Nat.lt_succ_self (c'.natAbs ^ 6)
  refine ⟨b, hb1, fun n hn ↦ ?_⟩
  have hsn : ‖s n‖ < (c' : ℝ) ^ (n + 1) := by
    have hle : (c : ℝ) ^ (n + 1) ≤ (c' : ℝ) ^ (n + 1) :=
      pow_le_pow_left₀ (by exact_mod_cast (by omega : 0 ≤ c))
        (by exact_mod_cast (by omega : c ≤ c')) (n + 1)
    exact (hc n).trans_le hle
  exact hsn.trans (pow_succ_lt_rpow_div (by norm_num) hc'0 hc'_pow hb_gt n hn)

/-- Repaired `Lemman/3`: every C-recursive complex sequence `s : ℕ → ℂ` satisfies
`‖s n‖ < (b : ℝ) ^ ((n : ℝ) / 3)` for some `b ≥ 1` and all `n ≥ 1`. (This fails at `n = 0` in
general; see `counterexample_lemman3_at_zero`.) -/
theorem exists_norm_lt_rpow_div_three {s : ℕ → ℂ} (hs : IsCRecursive s) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ n : ℕ, 1 ≤ n → ‖s n‖ < (b : ℝ) ^ ((n : ℝ) / 3) :=
  exists_norm_lt_rpow_div_three_of_isCFinite hs.isCFinite

/-- Counterexample showing that the bound `‖s n‖ < (b : ℝ) ^ ((n : ℝ) / 3)` fails at `n = 0`
for the constant C-recursive sequence `s ≡ 1`. -/
theorem counterexample_lemman3_at_zero :
    IsCRecursive (fun _ : ℕ ↦ (1 : ℂ)) ∧
      ¬ ∃ b : ℕ, 1 ≤ b ∧ ∀ n : ℕ, ‖(1 : ℂ)‖ < (b : ℝ) ^ ((n : ℝ) / 3) := by
  refine ⟨⟨1, Nat.zero_lt_one, fun _ ↦ -1, by norm_num, fun n ↦ by simp⟩, ?_⟩
  rintro ⟨b, _, hb⟩
  have h0 := hb 0
  simp at h0

/-- Exponential bound for the remainder polynomial coefficients `C_k(X)` of a natural-number
homogeneous linear recurrence of order `d ≥ 2`: there exists `b ≥ 2` such that
`(s n : ℝ) < (b : ℝ) ^ ((n : ℝ) / 3)` for all `n ≥ 1` and
`|((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)| < (b : ℝ) ^ ((k : ℝ) / 3)` for all
`k ≥ d - 1` and `i < d`. -/
theorem exists_abs_coeff_remPoly_lt_rpow_div_three {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℤ}
    {s : ℕ → ℕ} (hrec : IsHomogRecurrence d α (fun n ↦ (s n : ℤ))) :
    ∃ b : ℕ, 2 ≤ b ∧ (∀ n : ℕ, 1 ≤ n → (s n : ℝ) < (b : ℝ) ^ ((n : ℝ) / 3)) ∧
      ∀ k : ℕ, d - 1 ≤ k → ∀ i : ℕ, i < d →
        |((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)| < (b : ℝ) ^ ((k : ℝ) / 3) := by
  let sC : ℕ → ℂ := fun n ↦ (s n : ℂ)
  have hrecC : IsHomogRecurrence d (Int.castRingHom ℂ ∘ α) sC := by
    simpa [sC, Function.comp_def] using hrec.map (Int.castRingHom ℂ)
  have hcf : IsCFinite sC := ((isHomogRecurrence_iff_isSolution _ _ _).mp hrecC).isCFinite
  obtain ⟨b₀, _, hb₀⟩ := exists_norm_lt_rpow_div_three_of_isCFinite hcf
  let M : ℕ := s 0 + (∑ j : Fin d, (α j).natAbs) + 1
  let b₁ : ℕ := max b₀ (M ^ 3 + 1)
  have hb₁_ge2 : 2 ≤ b₁ := by
    have hM : 1 ≤ M := Nat.le_add_left 1 _
    have hM3 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM
    exact (Nat.succ_le_succ hM3).trans (le_max_right _ _)
  have hb₁_ge1 : (1 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ b₁)
  have hb₁_gt1 : (1 : ℝ) < (b₁ : ℝ) := by exact_mod_cast (by omega : 1 < b₁)
  have hM_lt : (M : ℝ) < (b₁ : ℝ) ^ ((1 : ℝ) / 3) := by
    have hM3_lt : (M : ℝ) ^ 3 < (b₁ : ℝ) := by
      exact_mod_cast (Nat.lt_succ_self (M ^ 3)).trans_le (le_max_right b₀ (M ^ 3 + 1))
    have hM_eq : (M : ℝ) = ((M : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
      norm_num
    rw [hM_eq]
    exact Real.rpow_lt_rpow (by positivity) hM3_lt (by norm_num)
  have hs_bound_b1 : ∀ n : ℕ, 1 ≤ n → (s n : ℝ) < (b₁ : ℝ) ^ ((n : ℝ) / 3) := by
    intro n hn
    have hlt := hb₀ n hn
    have hnorm : ‖sC n‖ = (s n : ℝ) := Complex.norm_natCast (s n)
    rw [hnorm] at hlt
    have hle : (b₀ : ℝ) ^ ((n : ℝ) / 3) ≤ (b₁ : ℝ) ^ ((n : ℝ) / 3) := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg b₀) ?_ (by positivity)
      exact_mod_cast le_max_left b₀ (M ^ 3 + 1)
    exact hlt.trans_le hle
  have hs0_lt : (s 0 : ℝ) < (b₁ : ℝ) ^ ((1 : ℝ) / 3) := by
    have hs0_lt_M : (s 0 : ℝ) < (M : ℝ) := by
      exact_mod_cast (by omega : s 0 < s 0 + (∑ j : Fin d, (α j).natAbs) + 1)
    exact hs0_lt_M.trans hM_lt
  have hα_lt : ∑ j : Fin d, |(α j : ℝ)| < (b₁ : ℝ) ^ ((1 : ℝ) / 3) := by
    have hsum_eq : ∑ j : Fin d, |(α j : ℝ)| = ((∑ j : Fin d, (α j).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hsum_lt_M : ∑ j : Fin d, |(α j : ℝ)| < (M : ℝ) := by
      rw [hsum_eq]
      exact_mod_cast (by omega : (∑ j : Fin d, (α j).natAbs) < M)
    exact hsum_lt_M.trans hM_lt
  let b : ℕ := b₁ ^ 2 + 1
  have hb_ge2 : 2 ≤ b := by
    have h2 : 4 ≤ b₁ ^ 2 := by nlinarith
    omega
  have hb1_le_b : b₁ ≤ b := by
    have hb1_sq : b₁ ≤ b₁ ^ 2 := by nlinarith
    omega
  refine ⟨b, hb_ge2, fun n hn ↦ ?_, fun k hk i hid ↦ ?_⟩
  · have hle : (b₁ : ℝ) ^ ((n : ℝ) / 3) ≤ (b : ℝ) ^ ((n : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg b₁) (by exact_mod_cast hb1_le_b) (by positivity)
    exact (hs_bound_b1 n hn).trans_le hle
  · have hk1 : 1 ≤ k := by omega
    have hik : i ≤ k := by omega
    have hsm_lt : ∀ m : ℕ, m ≤ k → (s m : ℝ) < (b₁ : ℝ) ^ ((k : ℝ) / 3) := by
      intro m hmk
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hle : (b₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ (b₁ : ℝ) ^ ((k : ℝ) / 3) := by
          refine Real.rpow_le_rpow_of_exponent_le hb₁_ge1 ?_
          have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        exact hs0_lt.trans_le hle
      · have hle : (b₁ : ℝ) ^ ((m : ℝ) / 3) ≤ (b₁ : ℝ) ^ ((k : ℝ) / 3) := by
          refine Real.rpow_le_rpow_of_exponent_le hb₁_ge1 ?_
          have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
          linarith
        exact (hs_bound_b1 m hm_pos).trans_le hle
    have hcoeff := coeff_remPoly_eq_sum α (fun m ↦ (s m : ℤ)) hid hik
    have hcast :
        ((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ) =
          ∑ j ∈ Finset.range (i + 1),
            (α ⟨d - 1 - j, by omega⟩ : ℝ) * (s (k - (i - j)) : ℝ) := by
      rw [hcoeff]
      push_cast
      rfl
    have htri :
        |((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)| ≤
          ∑ j ∈ Finset.range (i + 1),
            |(α ⟨d - 1 - j, by omega⟩ : ℝ)| * (s (k - (i - j)) : ℝ) := by
      rw [hcast]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul]
      congr 1
      exact abs_of_nonneg (Nat.cast_nonneg _)
    have hsum_le :
        ∑ j ∈ Finset.range (i + 1),
            |(α ⟨d - 1 - j, by omega⟩ : ℝ)| * (s (k - (i - j)) : ℝ) ≤
          (∑ j ∈ Finset.range (i + 1), |(α ⟨d - 1 - j, by omega⟩ : ℝ)|) *
            (b₁ : ℝ) ^ ((k : ℝ) / 3) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub_le : k - (i - j) ≤ k := Nat.sub_le k (i - j)
      exact mul_le_mul_of_nonneg_left (hsm_lt _ hsub_le).le (abs_nonneg _)
    have hsub_α :
        ∑ j ∈ Finset.range (i + 1), |(α ⟨d - 1 - j, by omega⟩ : ℝ)| ≤
          ∑ u : Fin d, |(α u : ℝ)| := by
      let f : Fin (i + 1) → Fin d := fun j ↦ ⟨d - 1 - (j : ℕ), by omega⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have ha : (a : ℕ) < i + 1 := a.isLt
        have hb : (b : ℕ) < i + 1 := b.isLt
        have hval := congrArg Fin.val hab
        dsimp [f] at hval
        exact Fin.ext (by omega)
      calc
        ∑ j ∈ Finset.range (i + 1), |(α ⟨d - 1 - j, by omega⟩ : ℝ)|
          = ∑ j : Fin (i + 1), |(α (f j) : ℝ)| := by
              rw [← Fin.sum_univ_eq_sum_range]
        _ = ∑ u ∈ Finset.univ.image f, |(α u : ℝ)| := by
              rw [Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
        _ ≤ ∑ u : Fin d, |(α u : ℝ)| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    have hpow_pos : (0 : ℝ) < (b₁ : ℝ) ^ ((k : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
    have hlt_b1 :
        |((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)| <
          ((b₁ : ℝ) ^ ((1 : ℝ) / 3)) ^ (k + 1) := by
      have hmul_lt :
          (∑ u : Fin d, |(α u : ℝ)|) * (b₁ : ℝ) ^ ((k : ℝ) / 3) <
            (b₁ : ℝ) ^ ((1 : ℝ) / 3) * (b₁ : ℝ) ^ ((k : ℝ) / 3) :=
        mul_lt_mul_of_pos_right hα_lt hpow_pos
      have hrhs_eq :
          (b₁ : ℝ) ^ ((1 : ℝ) / 3) * (b₁ : ℝ) ^ ((k : ℝ) / 3) =
            ((b₁ : ℝ) ^ ((1 : ℝ) / 3)) ^ (k + 1) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        ring
      calc
        |((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)|
          ≤ ∑ j ∈ Finset.range (i + 1),
              |(α ⟨d - 1 - j, by omega⟩ : ℝ)| * (s (k - (i - j)) : ℝ) := htri
        _ ≤ (∑ j ∈ Finset.range (i + 1), |(α ⟨d - 1 - j, by omega⟩ : ℝ)|) *
              (b₁ : ℝ) ^ ((k : ℝ) / 3) := hsum_le
        _ ≤ (∑ u : Fin d, |(α u : ℝ)|) * (b₁ : ℝ) ^ ((k : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hsub_α hpow_pos.le
        _ < (b₁ : ℝ) ^ ((1 : ℝ) / 3) * (b₁ : ℝ) ^ ((k : ℝ) / 3) := hmul_lt
        _ = ((b₁ : ℝ) ^ ((1 : ℝ) / 3)) ^ (k + 1) := hrhs_eq
    have hc1_nonneg : 0 ≤ (b₁ : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hc1_sq : ((b₁ : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 * (1 : ℝ)) = (b₁ : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      ring
    have hc1_gt : 1 < ((b₁ : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 * (1 : ℝ)) := by
      rw [hc1_sq]
      exact Real.one_lt_rpow hb₁_gt1 (by norm_num)
    have hb_gt_sq :
        ((b₁ : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 * (1 : ℝ)) < (b : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [hc1_sq]
      have h23 : (b₁ : ℝ) ^ ((2 : ℝ) / 3) = ((b₁ ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        norm_num
      rw [h23]
      exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.lt_succ_self (b₁ ^ 2))
        (by norm_num)
    have hstep := pow_succ_lt_rpow_div le_rfl hc1_nonneg hc1_gt hb_gt_sq k hk1
    have hrhs_b : ((b : ℝ) ^ ((1 : ℝ) / 3)) ^ ((k : ℝ) / 1) = (b : ℝ) ^ ((k : ℝ) / 3) := by
      rw [div_one, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      ring
    rw [hrhs_b] at hstep
    exact hlt_b1.trans hstep

/-- Standalone remainder-coefficient bound corresponding to `Lemmacoeffinequalities`: for any
natural-number sequence `s` satisfying a homogeneous linear recurrence of order `d ≥ 2` over `ℤ`,
there exists `b : ℕ` such that
`|((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)| < (b : ℝ) ^ ((k : ℝ) / 3)` for all
`k ≥ d - 1` and `i < d`. -/
theorem exists_coeff_remPoly_abs_lt_rpow_div_three {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℤ}
    {s : ℕ → ℕ} (hrec : IsHomogRecurrence d α (fun n ↦ (s n : ℤ))) :
    ∃ b : ℕ, ∀ k : ℕ, d - 1 ≤ k → ∀ i : ℕ, i < d →
      |((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)| < (b : ℝ) ^ ((k : ℝ) / 3) := by
  obtain ⟨b, _, _, hb⟩ := exists_abs_coeff_remPoly_lt_rpow_div_three hd hrec
  exact ⟨b, hb⟩

end PowerInequalities

end Papers.arxiv_2406_06436

end
