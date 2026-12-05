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
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Modular Quotient and Remainder Extraction Lemmas

This module formalizes exact ceiling/floor halving identities and bounded integer, rational, and
real modular quotient and double-remainder extraction lemmas for C-recursive sequences.

## Main declarations

* `natCeil_div_two_eq`, `natFloor_div_two_eq`: exact formulas for `Nat.ceil ((n : ℝ) / 2)` and
  `Nat.floor ((n : ℝ) / 2)`.
* `remDiv_eq_of_bounds`, `floor_remDiv_eq_of_bounds`: modular quotient extraction lemmas for
  integer and real-floor division.
* `remRem_eq_of_bounds`, `rat_remRem_eq_of_bounds`, `real_remRem_eq_of_bounds`: modular
  remainder–remainder extraction lemmas over `ℤ`, `ℚ`, and `ℝ`.
* `modDiv_eq_of_bounds`, `floor_modDiv_eq_of_bounds`, `modMod_eq_of_bounds`,
  `real_modMod_eq_of_bounds`: bounded extraction lemmas for C-recursive sequences evaluated at
  `x : ℤ`.

## Source correspondence

* Sections 4–5 (`arXiv:2406.06436`): modular extraction primitives underlying `Theoremmoddivrep`
  and `Theoremmodmodrep`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06436

open Finset Polynomial

section ModularHelpers

/-- Exact formula for `Nat.ceil ((n : ℝ) / 2)`. -/
theorem natCeil_div_two_eq (n : ℕ) : Nat.ceil ((n : ℝ) / 2) = (n + 1) / 2 := by
  rcases n with _ | n
  · simp
  · have hne : (n + 1 + 1) / 2 ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hne]
    have hlo : 2 * ((n + 1 + 1) / 2 - 1) < n + 1 := by omega
    have hhi : n + 1 ≤ 2 * ((n + 1 + 1) / 2) := by omega
    have hloR : (2 : ℝ) * (((n + 1 + 1) / 2 - 1 : ℕ) : ℝ) < (n : ℝ) + 1 := by exact_mod_cast hlo
    have hhiR : (n : ℝ) + 1 ≤ (2 : ℝ) * (((n + 1 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast
    constructor <;> linarith

/-- Exact formula for `Nat.floor ((n : ℝ) / 2)`. -/
theorem natFloor_div_two_eq (n : ℕ) : Nat.floor ((n : ℝ) / 2) = n / 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have hlo : 2 * (n / 2) ≤ n := by omega
  have hhi : n < 2 * (n / 2 + 1) := by omega
  have hloR : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hhiR : (n : ℝ) < (2 : ℝ) * (((n / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hhi
  constructor <;> linarith

/-- Extracts the integer quotient `q` from a modular residue `t % B = M % B` when `0 ≤ M < B` and
`M = q * D + r` with `0 ≤ r < D`. -/
theorem remDiv_eq_of_bounds {t B M q D r : ℤ} (hmod : t % B = M % B)
    (hM0 : 0 ≤ M) (hMB : M < B) (hM : M = q * D + r) (hr0 : 0 ≤ r) (hrD : r < D) :
    (t % B) / D = q := by
  have hD0 : D ≠ 0 := by omega
  have hrem : t % B = r + D * q := by
    calc
      t % B = M % B := hmod
      _ = M := Int.emod_eq_of_lt hM0 hMB
      _ = r + D * q := by rw [hM]; ring
  rw [hrem, Int.add_mul_ediv_left r q hD0, Int.ediv_eq_zero_of_lt hr0 hrD, zero_add]

/-- Real-floor quotient extraction corresponding to `remDiv_eq_of_bounds`. -/
theorem floor_remDiv_eq_of_bounds {t B M q D r : ℤ} (hmod : t % B = M % B)
    (hM0 : 0 ≤ M) (hMB : M < B) (hM : M = q * D + r) (hr0 : 0 ≤ r) (hrD : r < D) :
    ⌊((t % B : ℤ) : ℝ) / (D : ℝ)⌋ = q := by
  have hD_nonneg : 0 ≤ D := by omega
  rw [Int.floor_div_cast_of_nonneg hD_nonneg, Int.floor_intCast]
  exact remDiv_eq_of_bounds hmod hM0 hMB hM hr0 hrD

private lemma remRem_eq_mul_of_bounds {t B M k q D Q : ℤ} (hmod : t % B = M % B)
    (hM0 : 0 ≤ M) (hMB : M < B) (hM : M = k * q + D * Q)
    (hk0 : 0 < k) (hq0 : 0 ≤ q) (hkqD : k * q < D) :
    (t % B) % D = k * q := by
  have hkq0 : 0 ≤ k * q := mul_nonneg hk0.le hq0
  calc
    (t % B) % D = (M % B) % D := by rw [hmod]
    _ = M % D := by rw [Int.emod_eq_of_lt hM0 hMB]
    _ = (k * q + D * Q) % D := by rw [hM]
    _ = (k * q) % D := Int.add_mul_emod_self_left (k * q) D Q
    _ = k * q := Int.emod_eq_of_lt hkq0 hkqD

/-- Extracts the integer quotient `q` from a double modular residue `(t % B) % D` when
`t % B = M % B`, `0 ≤ M < B`, `M = k * q + D * Q`, `0 < k`, `0 ≤ q`, and `k * q < D`. -/
theorem remRem_eq_of_bounds {t B M k q D Q : ℤ} (hmod : t % B = M % B)
    (hM0 : 0 ≤ M) (hMB : M < B) (hM : M = k * q + D * Q)
    (hk0 : 0 < k) (hq0 : 0 ≤ q) (hkqD : k * q < D) :
    ((t % B) % D) / k = q := by
  rw [remRem_eq_mul_of_bounds hmod hM0 hMB hM hk0 hq0 hkqD]
  exact Int.mul_ediv_cancel_left q hk0.ne'

/-- Exact rational division variant of `remRem_eq_of_bounds`. -/
theorem rat_remRem_eq_of_bounds {t B M k q D Q : ℤ} (hmod : t % B = M % B)
    (hM0 : 0 ≤ M) (hMB : M < B) (hM : M = k * q + D * Q)
    (hk0 : 0 < k) (hq0 : 0 ≤ q) (hkqD : k * q < D) :
    (((t % B) % D : ℤ) : ℚ) / (k : ℚ) = (q : ℚ) := by
  rw [remRem_eq_mul_of_bounds hmod hM0 hMB hM hk0 hq0 hkqD]
  push_cast
  exact mul_div_cancel_left₀ (q : ℚ) (Int.cast_ne_zero.mpr hk0.ne')

/-- Exact real division variant of `remRem_eq_of_bounds`. -/
theorem real_remRem_eq_of_bounds {t B M k q D Q : ℤ} (hmod : t % B = M % B)
    (hM0 : 0 ≤ M) (hMB : M < B) (hM : M = k * q + D * Q)
    (hk0 : 0 < k) (hq0 : 0 ≤ q) (hkqD : k * q < D) :
    (((t % B) % D : ℤ) : ℝ) / (k : ℝ) = (q : ℝ) := by
  rw [remRem_eq_mul_of_bounds hmod hM0 hMB hM hk0 hq0 hkqD]
  push_cast
  exact mul_div_cancel_left₀ (q : ℝ) (Int.cast_ne_zero.mpr hk0.ne')

end ModularHelpers

section RecurrenceExtraction

/-- Reusable remainder–quotient extraction lemma for an integer recurrence
`IsHomogRecurrence d α s` evaluated at `x : ℤ` with correction term `corr : ℤ`. -/
theorem modDiv_eq_of_bounds {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ) {s : ℕ → ℤ}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) (corr x : ℤ)
    (hr0 : 0 ≤ corr - ∑ i ∈ Finset.range (d - 1), (remPoly d α s k).coeff i * x ^ i)
    (hrx : corr - ∑ i ∈ Finset.range (d - 1), (remPoly d α s k).coeff i * x ^ i <
      x ^ (d - 1))
    (hM0 : 0 ≤ corr - (remPoly d α s k).eval x)
    (hMB : corr - (remPoly d α s k).eval x < (recurrencePoly d α).eval x) :
    ((corr + x ^ (k + 1) * (numPoly d α s).eval x) % (recurrencePoly d α).eval x) /
      x ^ (d - 1) = s (k + 1) := by
  have hmod := neg_remPoly_eval_add_emod_eq hd hs hk corr x
  have hM_eq : corr - (remPoly d α s k).eval x =
      s (k + 1) * x ^ (d - 1) +
        (corr - ∑ i ∈ Finset.range (d - 1), (remPoly d α s k).coeff i * x ^ i) := by
    linarith [neg_eval_remPoly hd hs hk x]
  exact remDiv_eq_of_bounds hmod hM0 hMB hM_eq hr0 hrx

/-- Real-floor variant of `modDiv_eq_of_bounds`. -/
theorem floor_modDiv_eq_of_bounds {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ) {s : ℕ → ℤ}
    (hs : IsHomogRecurrence d α s) {k : ℕ} (hk : d - 1 ≤ k) (corr x : ℤ)
    (hr0 : 0 ≤ corr - ∑ i ∈ Finset.range (d - 1), (remPoly d α s k).coeff i * x ^ i)
    (hrx : corr - ∑ i ∈ Finset.range (d - 1), (remPoly d α s k).coeff i * x ^ i <
      x ^ (d - 1))
    (hM0 : 0 ≤ corr - (remPoly d α s k).eval x)
    (hMB : corr - (remPoly d α s k).eval x < (recurrencePoly d α).eval x) :
    ⌊(((corr + x ^ (k + 1) * (numPoly d α s).eval x) % (recurrencePoly d α).eval x : ℤ) : ℝ) /
        ((x : ℝ) ^ (d - 1))⌋ = s (k + 1) := by
  have hmod := neg_remPoly_eval_add_emod_eq hd hs hk corr x
  have hM_eq : corr - (remPoly d α s k).eval x =
      s (k + 1) * x ^ (d - 1) +
        (corr - ∑ i ∈ Finset.range (d - 1), (remPoly d α s k).coeff i * x ^ i) := by
    linarith [neg_eval_remPoly hd hs hk x]
  have hfl := floor_remDiv_eq_of_bounds hmod hM0 hMB hM_eq hr0 hrx
  simpa using hfl

private lemma sign_mul_self_eq_abs (a : ℤ) : Int.sign a * a = |a| := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Int.sign_eq_neg_one_of_neg ha, neg_one_mul, abs_of_neg ha]
  · simp
  · rw [Int.sign_eq_one_of_pos ha, one_mul, abs_of_pos ha]

/-- Reusable remainder–remainder extraction lemma for any integer recurrence
`IsHomogRecurrence d α s` evaluated at `x : ℤ` with correction multiple `x * q₀`. -/
theorem modMod_eq_of_bounds {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ)
    (hα : α ⟨d - 1, by omega⟩ ≠ 0) {s : ℕ → ℤ} (hs : IsHomogRecurrence d α s)
    {k : ℕ} (hk : d - 1 ≤ k) (q₀ x : ℤ) (hsk0 : 0 ≤ s k)
    (hskx : |α ⟨d - 1, by omega⟩| * s k < x)
    (hM0 : 0 ≤ x * q₀ + Int.sign (α ⟨d - 1, by omega⟩) * (remPoly d α s k).eval x)
    (hMB : x * q₀ + Int.sign (α ⟨d - 1, by omega⟩) * (remPoly d α s k).eval x <
      (recurrencePoly d α).eval x) :
    (((x * q₀ - Int.sign (α ⟨d - 1, by omega⟩) * (x ^ (k + 1) * (numPoly d α s).eval x)) %
        (recurrencePoly d α).eval x) % x) / |α ⟨d - 1, by omega⟩| = s k := by
  have hd0 : 0 < d := by omega
  have hmod := emod_recurrencePoly_sub_eq hd hs hk (x * q₀) (Int.sign (α ⟨d - 1, by omega⟩)) x
  set σ : ℤ := Int.sign (α ⟨d - 1, by omega⟩)
  set Q : ℤ := q₀ + σ * ∑ i ∈ Finset.range (d - 1), (remPoly d α s k).coeff (i + 1) * x ^ i
  have hM_eq : x * q₀ + σ * (remPoly d α s k).eval x =
      |α ⟨d - 1, by omega⟩| * s k + x * Q := by
    have hev := eval_remPoly_eq_add_mul_sum hd0 α s k x
    have hmul : σ * (α ⟨d - 1, by omega⟩ * s k) = |α ⟨d - 1, by omega⟩| * s k := by
      rw [← mul_assoc, sign_mul_self_eq_abs]
    rw [hev]
    dsimp [Q]
    linarith [hmul]
  exact remRem_eq_of_bounds hmod hM0 hMB hM_eq (abs_pos.mpr hα) hsk0 hskx

/-- Real division variant of `modMod_eq_of_bounds`. -/
theorem real_modMod_eq_of_bounds {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ)
    (hα : α ⟨d - 1, by omega⟩ ≠ 0) {s : ℕ → ℤ} (hs : IsHomogRecurrence d α s)
    {k : ℕ} (hk : d - 1 ≤ k) (q₀ x : ℤ) (hsk0 : 0 ≤ s k)
    (hskx : |α ⟨d - 1, by omega⟩| * s k < x)
    (hM0 : 0 ≤ x * q₀ + Int.sign (α ⟨d - 1, by omega⟩) * (remPoly d α s k).eval x)
    (hMB : x * q₀ + Int.sign (α ⟨d - 1, by omega⟩) * (remPoly d α s k).eval x <
      (recurrencePoly d α).eval x) :
    1 / |(α ⟨d - 1, by omega⟩ : ℝ)| *
      ((((x * q₀ - Int.sign (α ⟨d - 1, by omega⟩) * (x ^ (k + 1) * (numPoly d α s).eval x)) %
          (recurrencePoly d α).eval x) % x : ℤ) : ℝ) = (s k : ℝ) := by
  have hd0 : 0 < d := by omega
  have hmod := emod_recurrencePoly_sub_eq hd hs hk (x * q₀) (Int.sign (α ⟨d - 1, by omega⟩)) x
  set σ : ℤ := Int.sign (α ⟨d - 1, by omega⟩)
  set Q : ℤ := q₀ + σ * ∑ i ∈ Finset.range (d - 1), (remPoly d α s k).coeff (i + 1) * x ^ i
  have hM_eq : x * q₀ + σ * (remPoly d α s k).eval x =
      |α ⟨d - 1, by omega⟩| * s k + x * Q := by
    have hev := eval_remPoly_eq_add_mul_sum hd0 α s k x
    have hmul : σ * (α ⟨d - 1, by omega⟩ * s k) = |α ⟨d - 1, by omega⟩| * s k := by
      rw [← mul_assoc, sign_mul_self_eq_abs]
    rw [hev]
    dsimp [Q]
    linarith [hmul]
  have hreal := real_remRem_eq_of_bounds hmod hM0 hMB hM_eq (abs_pos.mpr hα) hsk0 hskx
  rw [one_div_mul_eq_div]
  simpa only [Int.cast_abs] using hreal

end RecurrenceExtraction

end Papers.arxiv_2406_06436

end
