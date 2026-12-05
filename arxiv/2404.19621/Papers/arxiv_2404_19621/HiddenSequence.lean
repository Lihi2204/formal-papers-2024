module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiying Dong, "Fibonacci and Lucas
   Sequences in Aperiodic Monotile Supertiles", arXiv:2404.19621,
   https://arxiv.org/abs/2404.19621. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19621.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Even-Indexed Fibonacci/Lucas Identities, Hidden Sequence `Gₙ`, and Angle Limits

Mathematical machinery for the closed-form solution of `v_{n+2} = 3 v_{n+1} - v_n`, even-indexed
Fibonacci and Lucas identities, the hidden integer sequence `Gₙ`, step-angle difference formulas,
and asymptotic limits in Shiying Dong, *Fibonacci and Lucas Sequences in Aperiodic Monotile
Supertiles* (`arXiv:2404.19621`).

## Main declarations

* `goldenRatio_sq_eq`, `goldenRatio_inv_sq_eq`, `goldenConj_sq_eq`,
  `charPoly_root_goldenRatio_sq`, `charPoly_root_goldenRatio_inv_sq`,
  `goldenRatio_two_mul_add_two`, `goldenRatio_inv_two_mul_add_two`,
  `goldenRatio_neg_two_mul_add_two`: characteristic roots `φ^2`, `φ^{-2}` of `λ^2 - 3 λ + 1 = 0`.
* `fib_two_mul_recurrence`, `fib_two_mul_cast_recurrence`, `lucas_two_mul_recurrence`,
  `lucas_two_mul_cast_recurrence`, `coe_lucas_eq_goldenRatio`,
  `coe_fib_two_mul_eq_goldenRatio`, `coe_lucas_two_mul_eq_goldenRatio`, `binet_complex_eq`,
  `binet_hat_complex_eq`: recurrences and Binet identities for `F_{2n}` and `L_{2n}`.
* `fib_two_mul_lucas_cross`, `lucas_two_mul_mul_prev`, `five_mul_fib_two_mul_mul_prev`,
  `lucas_four_mul_add_two_recurrence`: determinant and product identities.
* `fifteen_dvd_eight_mul_lucas_add_twentyone`, `fifteen_mul_hiddenSeq`, `hiddenSeq_pos`,
  `hiddenSeq_one`, `hiddenSeq_two`, `hiddenSeq_recurrence`, `hiddenSeq_first_thirteen`:
  integrality, recurrence, positivity, and first `13` values of `Gₙ = (8 L_{4n-2} + 21) / 15`.
* `arccot_sqrt_fifteen_eq_arcsin`, `arctan_scaled_fib_div_lucas_sub`,
  `arctan_fib_div_sqrt_three_lucas_sub`, `tendsto_goldenRatio_neg_two_mul`,
  `tendsto_fib_div_lucas_two_mul`, `tendsto_arctan_scaled_fib_div_lucas`,
  `tendsto_arctan_fib_div_sqrt_three_lucas`, `tendsto_hiddenSeq_ratio`: step-angle identities and
  asymptotic limits as `n → ∞`.

## Source correspondence

* `rotatinghat.tex`: Sections *A Hidden Sequence*,
  *General Aperiodic Monotiles*, and *Conclusions* (`eqn:3`, `eqn:theta`, `eqn:5`, `eqn:4`).
-/

namespace Papers.arxiv_2404_19621

public section

/-! ### Characteristic roots of `λ^2 - 3 * λ + 1 = 0` -/

/-- Exact radical form `φ^2 = (3 + √5) / 2` for the square of the golden ratio. -/
theorem goldenRatio_sq_eq : Real.goldenRatio ^ 2 = (3 + Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.goldenRatio]
  linear_combination (1 / 4 : ℝ) * h5

/-- Exact radical form `φ^{-2} = (3 - √5) / 2` for the reciprocal square of the golden ratio. -/
theorem goldenRatio_inv_sq_eq : (Real.goldenRatio ^ 2)⁻¹ = (3 - Real.sqrt 5) / 2 := by
  apply inv_eq_of_mul_eq_one_left
  rw [goldenRatio_sq_eq]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination -(1 / 4 : ℝ) * h5

/-- Equality `ψ^2 = φ^{-2}` linking the conjugate golden ratio squared to `φ^{-2}`. -/
theorem goldenConj_sq_eq : Real.goldenConj ^ 2 = (Real.goldenRatio ^ 2)⁻¹ := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [goldenRatio_inv_sq_eq, Real.goldenConj]
  linear_combination (1 / 4 : ℝ) * h5

/-- `φ^2` is a root of the characteristic polynomial `λ^2 - 3 * λ + 1 = 0`. -/
theorem charPoly_root_goldenRatio_sq :
    (Real.goldenRatio ^ 2) ^ 2 - 3 * Real.goldenRatio ^ 2 + 1 = 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [goldenRatio_sq_eq]
  linear_combination (1 / 4 : ℝ) * h5

/-- `φ^{-2}` is a root of the characteristic polynomial `λ^2 - 3 * λ + 1 = 0`. -/
theorem charPoly_root_goldenRatio_inv_sq :
    ((Real.goldenRatio ^ 2)⁻¹) ^ 2 - 3 * (Real.goldenRatio ^ 2)⁻¹ + 1 = 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [goldenRatio_inv_sq_eq]
  linear_combination (1 / 4 : ℝ) * h5

/-- Powers `φ^{2n}` satisfy `φ^{2(n+2)} = 3 φ^{2(n+1)} - φ^{2n}`. -/
theorem goldenRatio_two_mul_add_two (n : ℕ) :
    Real.goldenRatio ^ (2 * (n + 2)) =
      3 * Real.goldenRatio ^ (2 * (n + 1)) - Real.goldenRatio ^ (2 * n) := by
  linear_combination Real.goldenRatio ^ (2 * n) * charPoly_root_goldenRatio_sq

/-- Inverse powers `(φ⁻¹)^{2n}` satisfy
`(φ⁻¹)^{2(n+2)} = 3 (φ⁻¹)^{2(n+1)} - (φ⁻¹)^{2n}`. -/
theorem goldenRatio_inv_two_mul_add_two (n : ℕ) :
    Real.goldenRatio⁻¹ ^ (2 * (n + 2)) =
      3 * Real.goldenRatio⁻¹ ^ (2 * (n + 1)) - Real.goldenRatio⁻¹ ^ (2 * n) := by
  have hroot : (Real.goldenRatio⁻¹ ^ 2) ^ 2 - 3 * Real.goldenRatio⁻¹ ^ 2 + 1 = 0 := by
    rw [inv_pow]; exact charPoly_root_goldenRatio_inv_sq
  linear_combination Real.goldenRatio⁻¹ ^ (2 * n) * hroot

private theorem goldenRatio_inv_pow_two_mul_eq_zpow (n : ℕ) :
    Real.goldenRatio⁻¹ ^ (2 * n) = Real.goldenRatio ^ (-(2 * n : ℤ)) := by
  rw [zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, inv_pow]

private theorem goldenConj_pow_two_mul_eq_zpow (n : ℕ) :
    Real.goldenConj ^ (2 * n) = Real.goldenRatio ^ (-(2 * n : ℤ)) := by
  have hconj : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
  rw [hconj, pow_mul, neg_sq, ← pow_mul, goldenRatio_inv_pow_two_mul_eq_zpow]

/-- Integer-exponent powers `φ^{-(2n)}` satisfy `φ^{-(2(n+2))} = 3 φ^{-(2(n+1))} - φ^{-2n}`. -/
theorem goldenRatio_neg_two_mul_add_two (n : ℕ) :
    Real.goldenRatio ^ (-(2 * (n + 2) : ℤ)) =
      3 * Real.goldenRatio ^ (-(2 * (n + 1) : ℤ)) - Real.goldenRatio ^ (-(2 * n : ℤ)) := by
  have h := goldenRatio_inv_two_mul_add_two n
  simp only [goldenRatio_inv_pow_two_mul_eq_zpow] at h
  simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h

/-! ### Even-indexed Fibonacci and Lucas recurrences and Binet identities -/

/-- Even-indexed Fibonacci recurrence in any ring: `F_{2(n+2)} = 3 F_{2(n+1)} - F_{2n}`. -/
theorem fib_two_mul_cast_recurrence {R : Type*} [Ring R] (n : ℕ) :
    (Nat.fib (2 * (n + 2)) : R) = 3 * Nat.fib (2 * (n + 1)) - Nat.fib (2 * n) := by
  have h1 : Nat.fib (2 * n + 2) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := Nat.fib_add_two
  have h2 : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := Nat.fib_add_two
  have h3 : Nat.fib (2 * n + 4) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := Nat.fib_add_two
  have hz : (Nat.fib (2 * (n + 2)) : ℤ) = 3 * Nat.fib (2 * (n + 1)) - Nat.fib (2 * n) := by
    rw [show 2 * (n + 2) = 2 * n + 4 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]; omega
  simpa using congrArg (Int.cast (R := R)) hz

/-- Even-indexed Fibonacci recurrence in `ℕ`: `F_{2(n+2)} = 3 F_{2(n+1)} - F_{2n}`. -/
theorem fib_two_mul_recurrence (n : ℕ) :
    Nat.fib (2 * (n + 2)) = 3 * Nat.fib (2 * (n + 1)) - Nat.fib (2 * n) := by
  have hz := fib_two_mul_cast_recurrence (R := ℤ) n
  have hm : Nat.fib (2 * n) ≤ Nat.fib (2 * (n + 1)) := Nat.fib_mono (by omega)
  omega

/-- General `ℤ`-valued step-four recurrence `L_{m+4} = 3 L_{m+2} - L_m` for Lucas numbers. -/
private theorem lucas_add_four_int (m : ℕ) :
    (Nat.lucas (m + 4) : ℤ) = 3 * Nat.lucas (m + 2) - Nat.lucas m := by
  have h1 : (Nat.lucas (m + 2) : ℤ) = Nat.lucas m + Nat.lucas (m + 1) := by
    exact_mod_cast Nat.lucas_add_two m
  have h2 : (Nat.lucas (m + 3) : ℤ) = Nat.lucas (m + 1) + Nat.lucas (m + 2) := by
    rw [show m + 3 = m + 1 + 2 by omega]; exact_mod_cast Nat.lucas_add_two (m + 1)
  have h3 : (Nat.lucas (m + 4) : ℤ) = Nat.lucas (m + 2) + Nat.lucas (m + 3) := by
    rw [show m + 4 = m + 2 + 2 by omega]; exact_mod_cast Nat.lucas_add_two (m + 2)
  linarith

/-- Even-indexed Lucas recurrence in any ring: `L_{2(n+2)} = 3 L_{2(n+1)} - L_{2n}`. -/
theorem lucas_two_mul_cast_recurrence {R : Type*} [Ring R] (n : ℕ) :
    (Nat.lucas (2 * (n + 2)) : R) = 3 * Nat.lucas (2 * (n + 1)) - Nat.lucas (2 * n) := by
  have hz : (Nat.lucas (2 * (n + 2)) : ℤ) = 3 * Nat.lucas (2 * (n + 1)) - Nat.lucas (2 * n) := by
    rw [show 2 * (n + 2) = 2 * n + 4 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]
    exact lucas_add_four_int (2 * n)
  simpa using congrArg (Int.cast (R := R)) hz

/-- Even-indexed Lucas recurrence in `ℕ`: `L_{2(n+2)} = 3 L_{2(n+1)} - L_{2n}`. -/
theorem lucas_two_mul_recurrence (n : ℕ) :
    Nat.lucas (2 * (n + 2)) = 3 * Nat.lucas (2 * (n + 1)) - Nat.lucas (2 * n) := by
  have hz := lucas_two_mul_cast_recurrence (R := ℤ) n
  have hpos : 0 < Nat.lucas (2 * (n + 2)) := Nat.lucas_pos _
  omega

/-- Binet's formula for Lucas numbers: `(L_n : ℝ) = φ^n + ψ^n`. -/
theorem coe_lucas_eq_goldenRatio (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  have hlin : (Nat.lucas n : ℝ) = 2 * (Nat.fib (n + 1) : ℝ) - (Nat.fib n : ℝ) := by
    have hreal : (2 * Nat.fib (n + 1) : ℝ) = (Nat.fib n + Nat.lucas n : ℕ) := by
      exact_mod_cast Nat.two_mul_fib_succ n
    push_cast at hreal; linarith
  have h5ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hp : 2 * Real.goldenRatio - 1 = Real.sqrt 5 := by rw [Real.goldenRatio]; ring
  have hq : 2 * Real.goldenConj - 1 = -Real.sqrt 5 := by rw [Real.goldenConj]; ring
  rw [hlin, Real.coe_fib_eq, Real.coe_fib_eq, pow_succ', pow_succ']
  field_simp [h5ne]
  linear_combination Real.goldenRatio ^ n * hp - Real.goldenConj ^ n * hq

/-- Binet's formula for even-indexed Fibonacci numbers:
`(F_{2n} : ℝ) = (φ^{2n} - φ^{-2n}) / √5`. -/
theorem coe_fib_two_mul_eq_goldenRatio (n : ℕ) :
    (Nat.fib (2 * n) : ℝ) =
      (Real.goldenRatio ^ (2 * n) - Real.goldenRatio ^ (-(2 * n : ℤ))) / Real.sqrt 5 := by
  rw [Real.coe_fib_eq, goldenConj_pow_two_mul_eq_zpow]

/-- Binet's formula for even-indexed Lucas numbers: `(L_{2n} : ℝ) = φ^{2n} + φ^{-2n}`. -/
theorem coe_lucas_two_mul_eq_goldenRatio (n : ℕ) :
    (Nat.lucas (2 * n) : ℝ) = Real.goldenRatio ^ (2 * n) + Real.goldenRatio ^ (-(2 * n : ℤ)) := by
  rw [coe_lucas_eq_goldenRatio, goldenConj_pow_two_mul_eq_zpow]

/-- Complex Binet combination for arbitrary real parameters `(s, t)`:
`(s / √5 + t i) φ^{2n} + (-s / √5 + t i) φ^{-2n} = F_{2n} s + L_{2n} t i`. -/
theorem binet_complex_eq (s t : ℝ) (n : ℕ) :
    ((s : ℂ) / Real.sqrt 5 + t * Complex.I) * (Real.goldenRatio : ℂ) ^ (2 * n) +
      (-(s / Real.sqrt 5) + t * Complex.I) * (Real.goldenRatio : ℂ) ^ (-(2 * n : ℤ)) =
      (Nat.fib (2 * n) : ℝ) * s + ((Nat.lucas (2 * n) : ℝ) * t) * Complex.I := by
  have hp : ((Real.goldenRatio ^ (2 * n) : ℝ) : ℂ) = (Real.goldenRatio : ℂ) ^ (2 * n) := by
    rw [Complex.ofReal_pow]
  have hq :
      ((Real.goldenRatio ^ (-(2 * n : ℤ)) : ℝ) : ℂ) =
        (Real.goldenRatio : ℂ) ^ (-(2 * n : ℤ)) := by
    rw [← goldenRatio_inv_pow_two_mul_eq_zpow, Complex.ofReal_pow, Complex.ofReal_inv,
      zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, inv_pow]
  have hF := congrArg Complex.ofReal (coe_fib_two_mul_eq_goldenRatio n)
  have hL := congrArg Complex.ofReal (coe_lucas_two_mul_eq_goldenRatio n)
  rw [hF, hL]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, hp, hq]
  ring

/-- Complex Binet identity for the hat specialization `s = 1, t = √3`:
`(1 / √5 + √3 i) φ^{2n} + (-1 / √5 + √3 i) φ^{-2n} = F_{2n} + √3 L_{2n} i`. -/
theorem binet_hat_complex_eq (n : ℕ) :
    (1 / Real.sqrt 5 + Real.sqrt 3 * Complex.I) * (Real.goldenRatio : ℂ) ^ (2 * n) +
      (-(1 / Real.sqrt 5) + Real.sqrt 3 * Complex.I) * (Real.goldenRatio : ℂ) ^ (-(2 * n : ℤ)) =
      (Nat.fib (2 * n) : ℂ) + (Real.sqrt 3 * Nat.lucas (2 * n) : ℝ) * Complex.I := by
  have h := binet_complex_eq 1 (Real.sqrt 3) n
  simp only [Complex.ofReal_one, Complex.ofReal_mul, mul_one] at h ⊢
  simpa [mul_comm (Real.sqrt 3 : ℂ)] using h

/-! ### Cross-determinant, product, and index-`4n + 2` Lucas identities -/

/-- Determinant identity `F_{2(n+1)} L_{2n} - F_{2n} L_{2(n+1)} = 2` in `ℤ`. -/
theorem fib_two_mul_lucas_cross (n : ℕ) :
    (Nat.fib (2 * (n + 1)) : ℤ) * Nat.lucas (2 * n) -
      (Nat.fib (2 * n) : ℤ) * Nat.lucas (2 * (n + 1)) = 2 := by
  induction n with
  | zero => simp [Nat.fib_two]
  | succ n ih =>
    rw [fib_two_mul_cast_recurrence (R := ℤ) n, lucas_two_mul_cast_recurrence (R := ℤ) n]
    linarith

/-- Determinant identity `F_{2(n+1)} L_{2n} - F_{2n} L_{2(n+1)} = 2` in `ℝ`. -/
theorem fib_two_mul_lucas_cross_real (n : ℕ) :
    (Nat.fib (2 * (n + 1)) : ℝ) * Nat.lucas (2 * n) -
      (Nat.fib (2 * n) : ℝ) * Nat.lucas (2 * (n + 1)) = 2 := by
  exact_mod_cast fib_two_mul_lucas_cross n

/-- Helper: `φ^2 + ψ^2 = 3`. -/
private theorem goldenRatio_sq_add_goldenConj_sq :
    Real.goldenRatio ^ 2 + Real.goldenConj ^ 2 = 3 := by
  rw [Real.goldenRatio_sq, Real.goldenConj_sq]
  linarith [Real.goldenRatio_add_goldenConj]

private theorem goldenRatio_mul_conj_pow_two_mul (n : ℕ) :
    (Real.goldenRatio * Real.goldenConj) ^ (2 * n) *
      (Real.goldenRatio ^ 2 + Real.goldenConj ^ 2) = 3 := by
  rw [Real.goldenRatio_mul_goldenConj, pow_mul, neg_one_sq, one_pow, one_mul]
  exact goldenRatio_sq_add_goldenConj_sq

private theorem pow_four_mul_add_two_split (x : ℝ) (n : ℕ) :
    x ^ (4 * n + 2) = x ^ (2 * n) * x ^ (2 * n) * x ^ 2 ∧
      x ^ (2 * (n + 1)) = x ^ (2 * n) * x ^ 2 :=
  ⟨by ring, by ring⟩

/-- Product identity `L_{2(n+1)} L_{2n} = L_{4n+2} + 3` in `ℤ`. -/
theorem lucas_two_mul_mul_prev (n : ℕ) :
    (Nat.lucas (2 * (n + 1)) : ℤ) * Nat.lucas (2 * n) = Nat.lucas (4 * n + 2) + 3 := by
  have hreal :
      (Nat.lucas (2 * (n + 1)) : ℝ) * Nat.lucas (2 * n) = (Nat.lucas (4 * n + 2) : ℝ) + 3 := by
    rw [coe_lucas_eq_goldenRatio, coe_lucas_eq_goldenRatio, coe_lucas_eq_goldenRatio]
    rcases pow_four_mul_add_two_split Real.goldenRatio n with ⟨h4p, h2p⟩
    rcases pow_four_mul_add_two_split Real.goldenConj n with ⟨h4q, h2q⟩
    calc
      (Real.goldenRatio ^ (2 * (n + 1)) + Real.goldenConj ^ (2 * (n + 1))) *
          (Real.goldenRatio ^ (2 * n) + Real.goldenConj ^ (2 * n))
        = Real.goldenRatio ^ (4 * n + 2) + Real.goldenConj ^ (4 * n + 2) +
            (Real.goldenRatio * Real.goldenConj) ^ (2 * n) *
              (Real.goldenRatio ^ 2 + Real.goldenConj ^ 2) := by
          rw [h4p, h4q, h2p, h2q, mul_pow]; ring
      _ = Real.goldenRatio ^ (4 * n + 2) + Real.goldenConj ^ (4 * n + 2) + 3 := by
          rw [goldenRatio_mul_conj_pow_two_mul]
  exact_mod_cast hreal

/-- Product identity `5 F_{2(n+1)} F_{2n} = L_{4n+2} - 3` in `ℤ`. -/
theorem five_mul_fib_two_mul_mul_prev (n : ℕ) :
    5 * ((Nat.fib (2 * (n + 1)) : ℤ) * Nat.fib (2 * n)) = Nat.lucas (4 * n + 2) - 3 := by
  have hreal :
      5 * ((Nat.fib (2 * (n + 1)) : ℝ) * Nat.fib (2 * n)) = (Nat.lucas (4 * n + 2) : ℝ) - 3 := by
    rw [Real.coe_fib_eq, Real.coe_fib_eq, coe_lucas_eq_goldenRatio]
    have h5ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rcases pow_four_mul_add_two_split Real.goldenRatio n with ⟨h4p, h2p⟩
    rcases pow_four_mul_add_two_split Real.goldenConj n with ⟨h4q, h2q⟩
    field_simp [h5ne]
    calc
      5 * (Real.goldenRatio ^ (2 * (n + 1)) - Real.goldenConj ^ (2 * (n + 1))) *
          (Real.goldenRatio ^ (2 * n) - Real.goldenConj ^ (2 * n))
        = Real.sqrt 5 ^ 2 * (Real.goldenRatio ^ (4 * n + 2) + Real.goldenConj ^ (4 * n + 2) -
            (Real.goldenRatio * Real.goldenConj) ^ (2 * n) *
              (Real.goldenRatio ^ 2 + Real.goldenConj ^ 2)) := by
          rw [Real.sq_sqrt (by norm_num), h4p, h4q, h2p, h2q, mul_pow]; ring
      _ = Real.sqrt 5 ^ 2 *
            (Real.goldenRatio ^ (4 * n + 2) + Real.goldenConj ^ (4 * n + 2) - 3) := by
          rw [goldenRatio_mul_conj_pow_two_mul]
  exact_mod_cast hreal

/-- Step-four Lucas recurrence in any ring: `L_{4(n+2)+2} = 7 L_{4(n+1)+2} - L_{4n+2}`. -/
theorem lucas_four_mul_add_two_cast_recurrence {R : Type*} [Ring R] (n : ℕ) :
    (Nat.lucas (4 * (n + 2) + 2) : R) =
      7 * Nat.lucas (4 * (n + 1) + 2) - Nat.lucas (4 * n + 2) := by
  have h1 := lucas_add_four_int (4 * n + 2)
  have h2 := lucas_add_four_int (4 * n + 4)
  have h3 := lucas_add_four_int (4 * n + 6)
  rw [show 4 * n + 2 + 4 = 4 * n + 6 by omega, show 4 * n + 2 + 2 = 4 * n + 4 by omega] at h1
  rw [show 4 * n + 4 + 4 = 4 * n + 8 by omega, show 4 * n + 4 + 2 = 4 * n + 6 by omega] at h2
  rw [show 4 * n + 6 + 4 = 4 * n + 10 by omega, show 4 * n + 6 + 2 = 4 * n + 8 by omega] at h3
  have hz : (Nat.lucas (4 * (n + 2) + 2) : ℤ) =
      7 * Nat.lucas (4 * (n + 1) + 2) - Nat.lucas (4 * n + 2) := by
    rw [show 4 * (n + 2) + 2 = 4 * n + 10 by omega, show 4 * (n + 1) + 2 = 4 * n + 6 by omega]
    linarith
  simpa using congrArg (Int.cast (R := R)) hz

/-- Step-four Lucas recurrence in `ℕ`: `L_{4(n+2)+2} = 7 L_{4(n+1)+2} - L_{4n+2}`. -/
theorem lucas_four_mul_add_two_recurrence (n : ℕ) :
    Nat.lucas (4 * (n + 2) + 2) = 7 * Nat.lucas (4 * (n + 1) + 2) - Nat.lucas (4 * n + 2) := by
  have hz := lucas_four_mul_add_two_cast_recurrence (R := ℤ) n
  have hpos : 0 < Nat.lucas (4 * (n + 2) + 2) := Nat.lucas_pos _
  omega

/-! ### Hidden integer sequence `Gₙ` (`eqn:4`) -/

private theorem lucas_six : Nat.lucas 6 = 18 := by simp

/-- For every `n : ℕ`, `L_{4n+2} ≡ 3 (mod 15)`. -/
theorem lucas_four_mul_add_two_mod_fifteen (n : ℕ) : Nat.lucas (4 * n + 2) % 15 = 3 := by
  have hz : (Nat.lucas (4 * n + 2) : ℤ) % 15 = 3 := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => rw [show 4 * 1 + 2 = 6 by omega, lucas_six]; norm_num
    | more k ih0 ih1 => rw [lucas_four_mul_add_two_cast_recurrence (R := ℤ) k]; omega
  omega

/-- Divisibility `15 ∣ 8 L_{4n-2} + 21` for all `n ≥ 1`, proving integrality of `Gₙ`. -/
theorem fifteen_dvd_eight_mul_lucas_add_twentyone {n : ℕ} (hn : 1 ≤ n) :
    15 ∣ 8 * Nat.lucas (4 * n - 2) + 21 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 4 * (k + 1) - 2 = 4 * k + 2 by omega]
  have hmod := lucas_four_mul_add_two_mod_fifteen k
  omega

/-- Exact identity `15 * Gₙ = 8 L_{4n-2} + 21` for all `n ≥ 1`. -/
theorem fifteen_mul_hiddenSeq {n : ℕ} (hn : 1 ≤ n) :
    15 * hiddenSeq n = 8 * Nat.lucas (4 * n - 2) + 21 := by
  rw [hiddenSeq_def]
  exact Nat.mul_div_cancel' (fifteen_dvd_eight_mul_lucas_add_twentyone hn)

/-- Shifted identity `15 * G_{n+1} = 8 L_{4n+2} + 21` for all `n : ℕ`. -/
theorem fifteen_mul_hiddenSeq_succ (n : ℕ) :
    15 * hiddenSeq (n + 1) = 8 * Nat.lucas (4 * n + 2) + 21 := by
  have h := fifteen_mul_hiddenSeq (show 1 ≤ n + 1 by omega)
  rwa [show 4 * (n + 1) - 2 = 4 * n + 2 by omega] at h

/-- Strict positivity `0 < Gₙ` for all `n ≥ 1`. -/
theorem hiddenSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < hiddenSeq n := by
  have h := fifteen_mul_hiddenSeq hn
  omega

/-- Initial value `G₁ = 3`. -/
theorem hiddenSeq_one : hiddenSeq 1 = 3 := by
  have h := fifteen_mul_hiddenSeq_succ 0
  simp only [Nat.zero_add, mul_zero, Nat.lucas_two] at h
  omega

/-- Initial value `G₂ = 11`. -/
theorem hiddenSeq_two : hiddenSeq 2 = 11 := by
  have h := fifteen_mul_hiddenSeq_succ 1
  rw [show 1 + 1 = 2 by omega, show 4 * 1 + 2 = 6 by omega, lucas_six] at h
  omega

/-- Shifted recurrence for `Gₙ` in any ring: `G_{n+3} = 7 G_{n+2} - G_{n+1} - 7`. -/
theorem hiddenSeq_add_three_cast {R : Type*} [Ring R] (n : ℕ) :
    (hiddenSeq (n + 3) : R) = 7 * hiddenSeq (n + 2) - hiddenSeq (n + 1) - 7 := by
  have h1z : (15 : ℤ) * hiddenSeq (n + 1) = 8 * Nat.lucas (4 * n + 2) + 21 := by
    exact_mod_cast fifteen_mul_hiddenSeq_succ n
  have h2z : (15 : ℤ) * hiddenSeq (n + 2) = 8 * Nat.lucas (4 * (n + 1) + 2) + 21 := by
    exact_mod_cast fifteen_mul_hiddenSeq_succ (n + 1)
  have h3z : (15 : ℤ) * hiddenSeq (n + 3) = 8 * Nat.lucas (4 * (n + 2) + 2) + 21 := by
    exact_mod_cast fifteen_mul_hiddenSeq_succ (n + 2)
  have hLz := lucas_four_mul_add_two_cast_recurrence (R := ℤ) n
  have hmul : (15 : ℤ) * hiddenSeq (n + 3) =
      15 * (7 * hiddenSeq (n + 2) - hiddenSeq (n + 1) - 7) := by linarith
  have hz : (hiddenSeq (n + 3) : ℤ) = 7 * hiddenSeq (n + 2) - hiddenSeq (n + 1) - 7 :=
    mul_left_cancel₀ (by norm_num) hmul
  simpa using congrArg (Int.cast (R := R)) hz

/-- Shifted recurrence for `Gₙ` in `ℕ`: `G_{n+3} = 7 G_{n+2} - G_{n+1} - 7`. -/
theorem hiddenSeq_add_three (n : ℕ) :
    hiddenSeq (n + 3) = 7 * hiddenSeq (n + 2) - hiddenSeq (n + 1) - 7 := by
  have hz := hiddenSeq_add_three_cast (R := ℤ) n
  have hpos : 0 < hiddenSeq (n + 3) := hiddenSeq_pos (by omega)
  omega

/-- Recurrence relation `Gₙ = 7 G_{n-1} - G_{n-2} - 7` for `n ≥ 3` in `ℕ`. -/
theorem hiddenSeq_recurrence {n : ℕ} (hn : 3 ≤ n) :
    hiddenSeq n = 7 * hiddenSeq (n - 1) - hiddenSeq (n - 2) - 7 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] using
    hiddenSeq_add_three k

/-- Recurrence relation `Gₙ = 7 G_{n-1} - G_{n-2} - 7` for `n ≥ 3` in any ring. -/
theorem hiddenSeq_recurrence_cast {R : Type*} [Ring R] {n : ℕ} (hn : 3 ≤ n) :
    (hiddenSeq n : R) = 7 * hiddenSeq (n - 1) - hiddenSeq (n - 2) - 7 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] using
    hiddenSeq_add_three_cast (R := R) k

private def gSeq : ℕ → ℕ
  | 0 => 3
  | 1 => 11
  | n + 2 => 7 * gSeq (n + 1) - gSeq n - 7

private theorem hiddenSeq_succ_eq_gSeq (n : ℕ) : hiddenSeq (n + 1) = gSeq n := by
  induction n using Nat.twoStepInduction with
  | zero => exact hiddenSeq_one
  | one => exact hiddenSeq_two
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 = k + 3 by rfl, hiddenSeq_add_three, ih0, ih1]
    rfl

/-- Verification of the first thirteen terms `G₁, ..., G₁₃` of the hidden sequence
`Gₙ = (8 L_{4n-2} + 21) / 15`. -/
theorem hiddenSeq_first_thirteen :
    (List.range 13).map (fun i ↦ hiddenSeq (i + 1)) =
      [3, 11, 67, 451, 3083, 21123, 144771, 992267, 6801091, 46615363,
        319506443, 2189929731, 15010001667] := by
  have hmap : (List.range 13).map (fun i ↦ hiddenSeq (i + 1)) = (List.range 13).map gSeq :=
    List.map_congr_left fun i _ ↦ hiddenSeq_succ_eq_gSeq i
  rw [hmap]
  decide

/-! ### Angle identities and golden-ratio asymptotics -/

/-- Exact trigonometric identity `arccot (√15) = arcsin (1 / 4)`. -/
theorem arccot_sqrt_fifteen_eq_arcsin : arccot (Real.sqrt 15) = Real.arcsin (1 / 4) := by
  have h15pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  rw [arccot_pos_eq_arctan_inv h15pos, Real.arcsin_eq_arctan ⟨by norm_num, by norm_num⟩]
  congr 1
  have hsq : Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) = Real.sqrt 15 / 4 := by
    rw [show (1 - (1 / 4 : ℝ) ^ 2 : ℝ) = 15 / 4 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hsq]; field_simp [h15pos.ne']

/-- Equivalence between the golden-ratio angle ratio and the Fibonacci-Lucas angle ratio. -/
theorem goldenRatio_angle_ratio_eq (n : ℕ) :
    (Real.goldenRatio ^ (2 * n) - Real.goldenRatio ^ (-(2 * n : ℤ))) /
        (Real.sqrt 15 * (Real.goldenRatio ^ (2 * n) + Real.goldenRatio ^ (-(2 * n : ℤ)))) =
      (Nat.fib (2 * n) : ℝ) / (Real.sqrt 3 * Nat.lucas (2 * n)) := by
  have h15 : Real.sqrt 15 = Real.sqrt 5 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h5ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hLpos : 0 < Real.goldenRatio ^ (2 * n) + Real.goldenRatio ^ (-(2 * n : ℤ)) := by
    positivity [Real.goldenRatio_pos]
  rw [coe_fib_two_mul_eq_goldenRatio, coe_lucas_two_mul_eq_goldenRatio, h15]
  field_simp [h5ne, h3ne, hLpos.ne']

/-- General step-angle difference identity for `Tile(a, b)`:
`arctan (F_{2(n+1)} s / (L_{2(n+1)} t)) - arctan (F_{2n} s / (L_{2n} t))`
`= arctan ((10 s t) / ((5 t^2 + s^2) L_{4n+2} + 3 (5 t^2 - s^2)))`. -/
theorem arctan_scaled_fib_div_lucas_sub {s t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    Real.arctan ((Nat.fib (2 * (n + 1)) : ℝ) * s / ((Nat.lucas (2 * (n + 1)) : ℝ) * t)) -
        Real.arctan ((Nat.fib (2 * n) : ℝ) * s / ((Nat.lucas (2 * n) : ℝ) * t)) =
      Real.arctan
        ((10 * s * t) /
          ((5 * t ^ 2 + s ^ 2) * Nat.lucas (4 * n + 2) + 3 * (5 * t ^ 2 - s ^ 2))) := by
  set x : ℝ := (Nat.fib (2 * (n + 1)) : ℝ) * s / ((Nat.lucas (2 * (n + 1)) : ℝ) * t)
  set y : ℝ := (Nat.fib (2 * n) : ℝ) * s / ((Nat.lucas (2 * n) : ℝ) * t)
  have hL1 : (0 : ℝ) < Nat.lucas (2 * (n + 1)) := Nat.cast_pos.mpr (Nat.lucas_pos _)
  have hL0 : (0 : ℝ) < Nat.lucas (2 * n) := Nat.cast_pos.mpr (Nat.lucas_pos _)
  have hxy_nonneg : 0 ≤ x * y := by
    have hmul :
        x * y = (((Nat.fib (2 * (n + 1)) : ℝ) * Nat.fib (2 * n)) * s ^ 2) /
          (((Nat.lucas (2 * (n + 1)) : ℝ) * Nat.lucas (2 * n)) * t ^ 2) := by
      simp only [x, y]; ring
    rw [hmul]; positivity
  rw [sub_eq_add_neg, ← Real.arctan_neg y, Real.arctan_add (by linarith)]
  congr 1
  have hcross := fib_two_mul_lucas_cross_real n
  have hLL :
      (Nat.lucas (2 * (n + 1)) : ℝ) * Nat.lucas (2 * n) = (Nat.lucas (4 * n + 2) : ℝ) + 3 := by
    exact_mod_cast lucas_two_mul_mul_prev n
  have hFF :
      5 * ((Nat.fib (2 * (n + 1)) : ℝ) * Nat.fib (2 * n)) = (Nat.lucas (4 * n + 2) : ℝ) - 3 := by
    exact_mod_cast five_mul_fib_two_mul_mul_prev n
  have hden_eq :
      (5 * t ^ 2 + s ^ 2) * (Nat.lucas (4 * n + 2) : ℝ) + 3 * (5 * t ^ 2 - s ^ 2) =
        5 * ((Nat.lucas (2 * (n + 1)) : ℝ) * Nat.lucas (2 * n) * t ^ 2 +
          (Nat.fib (2 * (n + 1)) : ℝ) * Nat.fib (2 * n) * s ^ 2) := by
    linear_combination -5 * t ^ 2 * hLL - s ^ 2 * hFF
  have hden5_pos :
      0 < (Nat.lucas (2 * (n + 1)) : ℝ) * Nat.lucas (2 * n) * t ^ 2 +
        (Nat.fib (2 * (n + 1)) : ℝ) * Nat.fib (2 * n) * s ^ 2 := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht; positivity
  have hsub_eq :
      x + -y = (2 * s * t) / ((Nat.lucas (2 * (n + 1)) : ℝ) * Nat.lucas (2 * n) * t ^ 2) := by
    simp only [x, y]; field_simp [hL1.ne', hL0.ne', ht]; linear_combination s * hcross
  have hadd_eq :
      1 - x * -y =
        ((Nat.lucas (2 * (n + 1)) : ℝ) * Nat.lucas (2 * n) * t ^ 2 +
          (Nat.fib (2 * (n + 1)) : ℝ) * Nat.fib (2 * n) * s ^ 2) /
          ((Nat.lucas (2 * (n + 1)) : ℝ) * Nat.lucas (2 * n) * t ^ 2) := by
    simp only [x, y]; field_simp [hL1.ne', hL0.ne', ht]; ring
  rw [hsub_eq, hadd_eq, hden_eq]
  field_simp [hL1.ne', hL0.ne', ht, hden5_pos.ne']; ring

/-- Hat step-angle difference identity:
`arctan (F_{2(n+1)} / (√3 L_{2(n+1)})) - arctan (F_{2n} / (√3 L_{2n})) = arccot (√3 G_{n+1})`. -/
theorem arctan_fib_div_sqrt_three_lucas_sub (n : ℕ) :
    Real.arctan ((Nat.fib (2 * (n + 1)) : ℝ) / (Real.sqrt 3 * Nat.lucas (2 * (n + 1)))) -
        Real.arctan ((Nat.fib (2 * n) : ℝ) / (Real.sqrt 3 * Nat.lucas (2 * n))) =
      arccot (Real.sqrt 3 * hiddenSeq (n + 1)) := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hstep := arctan_scaled_fib_div_lucas_sub (s := 1) (t := Real.sqrt 3) h3pos.ne' n
  rw [show (Nat.fib (2 * (n + 1)) : ℝ) * 1 / ((Nat.lucas (2 * (n + 1)) : ℝ) * Real.sqrt 3) =
      (Nat.fib (2 * (n + 1)) : ℝ) / (Real.sqrt 3 * Nat.lucas (2 * (n + 1))) by ring,
    show (Nat.fib (2 * n) : ℝ) * 1 / ((Nat.lucas (2 * n) : ℝ) * Real.sqrt 3) =
      (Nat.fib (2 * n) : ℝ) / (Real.sqrt 3 * Nat.lucas (2 * n)) by ring] at hstep
  rw [hstep]
  have hGpos : (0 : ℝ) < hiddenSeq (n + 1) := Nat.cast_pos.mpr (hiddenSeq_pos (by omega))
  rw [arccot_pos_eq_arctan_inv (mul_pos h3pos hGpos)]
  congr 1
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hGreal : (15 : ℝ) * hiddenSeq (n + 1) = 8 * (Nat.lucas (4 * n + 2) : ℝ) + 21 := by
    exact_mod_cast fifteen_mul_hiddenSeq_succ n
  calc
    10 * 1 * Real.sqrt 3 /
        ((5 * Real.sqrt 3 ^ 2 + 1 ^ 2) * (Nat.lucas (4 * n + 2) : ℝ) +
          3 * (5 * Real.sqrt 3 ^ 2 - 1 ^ 2))
      = 10 * Real.sqrt 3 / (2 * (8 * (Nat.lucas (4 * n + 2) : ℝ) + 21)) := by rw [h3sq]; ring
    _ = 10 * Real.sqrt 3 / (2 * (15 * (hiddenSeq (n + 1) : ℝ))) := by rw [← hGreal]
    _ = (Real.sqrt 3 * (hiddenSeq (n + 1) : ℝ))⁻¹ := by
        field_simp [h3pos.ne', hGpos.ne']; rw [h3sq]; norm_num

/-- Limit `φ^{-2n} → 0` as `n → ∞`. -/
theorem tendsto_goldenRatio_neg_two_mul :
    Filter.Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ (-(2 * n : ℤ))) Filter.atTop (nhds 0) := by
  have hbase_nonneg : 0 ≤ (Real.goldenRatio ^ 2)⁻¹ := by positivity [Real.goldenRatio_pos]
  have hsq_gt : 1 < Real.goldenRatio ^ 2 := by have h1 := Real.one_lt_goldenRatio; nlinarith
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg (inv_lt_one_of_one_lt₀ hsq_gt)
  refine ht.congr (fun n ↦ ?_)
  rw [inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

private theorem tendsto_goldenRatio_neg_linear (a b : ℕ) (ha : 1 ≤ a) :
    Filter.Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ (-(2 * (a * n + b) : ℤ)))
      Filter.atTop (nhds 0) := by
  have hidx : Filter.Tendsto (fun n : ℕ ↦ a * n + b) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by nlinarith⟩
  refine (tendsto_goldenRatio_neg_two_mul.comp hidx).congr (fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [show (-(2 * ((a * n + b : ℕ) : ℤ))) = -(2 * (a * (n : ℤ) + b)) by push_cast; ring]

/-- Limit `F_{2n} / L_{2n} → 1 / √5` as `n → ∞`. -/
theorem tendsto_fib_div_lucas_two_mul :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (2 * n) : ℝ) / Nat.lucas (2 * n))
      Filter.atTop (nhds (1 / Real.sqrt 5)) := by
  have hrewrite :
      (fun n : ℕ ↦ (Nat.fib (2 * n) : ℝ) / Nat.lucas (2 * n)) =
        fun n : ℕ ↦
          ((1 - Real.goldenRatio ^ (-(4 * n : ℤ))) / Real.sqrt 5) /
            (1 + Real.goldenRatio ^ (-(4 * n : ℤ))) := by
    ext n
    rw [coe_fib_two_mul_eq_goldenRatio, coe_lucas_two_mul_eq_goldenRatio]
    have hpne : Real.goldenRatio ^ (2 * n) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
    have hpow :
        Real.goldenRatio ^ (-(2 * n : ℤ)) / Real.goldenRatio ^ (2 * n) =
          Real.goldenRatio ^ (-(4 * n : ℤ)) := by
      rw [← zpow_natCast Real.goldenRatio (2 * n), ← zpow_sub₀ Real.goldenRatio_ne_zero]
      congr 1; omega
    rw [← hpow]; field_simp [hpne]
  rw [hrewrite]
  have h4 :
      Filter.Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ (-(4 * n : ℤ))) Filter.atTop (nhds 0) := by
    refine (tendsto_goldenRatio_neg_linear 2 0 (by omega)).congr (fun n ↦ ?_)
    congr 1; push_cast; ring
  have hnum :
      Filter.Tendsto (fun n : ℕ ↦ (1 - Real.goldenRatio ^ (-(4 * n : ℤ))) / Real.sqrt 5)
        Filter.atTop (nhds ((1 - 0) / Real.sqrt 5)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h4).div_const (Real.sqrt 5)
  have hden :
      Filter.Tendsto (fun n : ℕ ↦ 1 + Real.goldenRatio ^ (-(4 * n : ℤ)))
        Filter.atTop (nhds (1 + 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).add h4
  have hdiv := hnum.div hden (by norm_num)
  rw [sub_zero, add_zero, div_one] at hdiv
  exact hdiv.congr (fun _ ↦ rfl)

/-- General total-rotation limit `arctan (F_{2n} s / (L_{2n} t)) → arctan (s / (√5 t))`. -/
theorem tendsto_arctan_scaled_fib_div_lucas (s t : ℝ) :
    Filter.Tendsto
        (fun n : ℕ ↦
          Real.arctan ((Nat.fib (2 * n) : ℝ) * s / ((Nat.lucas (2 * n) : ℝ) * t)))
        Filter.atTop (nhds (Real.arctan (s / (Real.sqrt 5 * t)))) := by
  have hmul := tendsto_fib_div_lucas_two_mul.mul_const (s / t)
  rw [show (1 / Real.sqrt 5) * (s / t) = s / (Real.sqrt 5 * t) by ring] at hmul
  have harg := hmul.congr (fun n ↦ by
    ring : ∀ n, ((Nat.fib (2 * n) : ℝ) / Nat.lucas (2 * n)) * (s / t) =
      (Nat.fib (2 * n) : ℝ) * s / ((Nat.lucas (2 * n) : ℝ) * t))
  exact (Real.continuous_arctan.tendsto _).comp harg

/-- Total rotation limit for the hat tile:
`arctan (F_{2n} / (√3 L_{2n})) → arccot (√15)` as `n → ∞`. -/
theorem tendsto_arctan_fib_div_sqrt_three_lucas :
    Filter.Tendsto
        (fun n : ℕ ↦ Real.arctan ((Nat.fib (2 * n) : ℝ) / (Real.sqrt 3 * Nat.lucas (2 * n))))
        Filter.atTop (nhds (arccot (Real.sqrt 15))) := by
  have hlim := tendsto_arctan_scaled_fib_div_lucas 1 (Real.sqrt 3)
  have h15 : Real.sqrt 5 * Real.sqrt 3 = Real.sqrt 15 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h15pos : (0 : ℝ) < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  rw [h15, one_div, ← arccot_pos_eq_arctan_inv h15pos] at hlim
  refine hlim.congr (fun n ↦ ?_)
  congr 1; ring

private theorem coe_lucas_two_mul_zpow (m : ℕ) :
    (Nat.lucas (2 * m) : ℝ) =
      Real.goldenRatio ^ (2 * (m : ℤ)) + Real.goldenRatio ^ (-(2 * (m : ℤ))) := by
  rw [coe_lucas_two_mul_eq_goldenRatio, ← zpow_natCast]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

/-- Ratio limit `Gₙ / G_{n+1} → φ^{-4}` as `n → ∞`. -/
theorem tendsto_hiddenSeq_ratio :
    Filter.Tendsto (fun n : ℕ ↦ (hiddenSeq n : ℝ) / hiddenSeq (n + 1))
      Filter.atTop (nhds (Real.goldenRatio ^ (-4 : ℤ))) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hrewrite :
      (fun k : ℕ ↦ (hiddenSeq (k + 1) : ℝ) / hiddenSeq (k + 1 + 1)) =
        fun k : ℕ ↦
          (8 * Real.goldenRatio ^ (-4 : ℤ) + 8 * Real.goldenRatio ^ (-(8 * k + 8 : ℤ)) +
              21 * Real.goldenRatio ^ (-(4 * k + 6 : ℤ))) /
            (8 + 8 * Real.goldenRatio ^ (-(8 * k + 12 : ℤ)) +
              21 * Real.goldenRatio ^ (-(4 * k + 6 : ℤ))) := by
    ext k
    have h15_1 : (15 : ℝ) * hiddenSeq (k + 1) = 8 * (Nat.lucas (4 * k + 2) : ℝ) + 21 := by
      exact_mod_cast fifteen_mul_hiddenSeq_succ k
    have h15_2 : (15 : ℝ) * hiddenSeq (k + 1 + 1) = 8 * (Nat.lucas (4 * k + 6) : ℝ) + 21 := by
      have h := fifteen_mul_hiddenSeq_succ (k + 1)
      rw [show 4 * (k + 1) + 2 = 4 * k + 6 by omega] at h; exact_mod_cast h
    have hL1 := coe_lucas_two_mul_zpow (2 * k + 1)
    have hL2 := coe_lucas_two_mul_zpow (2 * k + 3)
    rw [show 2 * (2 * k + 1) = 4 * k + 2 by omega] at hL1
    rw [show 2 * (2 * k + 3) = 4 * k + 6 by omega] at hL2
    have hG2_ne : (hiddenSeq (k + 1 + 1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (hiddenSeq_pos (by omega))).ne'
    have hpne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
    have hpow_ne : Real.goldenRatio ^ (4 * k + 6 : ℤ) ≠ 0 := zpow_ne_zero _ hpne
    rw [show (hiddenSeq (k + 1) : ℝ) / hiddenSeq (k + 1 + 1) =
        (8 * (Nat.lucas (4 * k + 2) : ℝ) + 21) / (8 * (Nat.lucas (4 * k + 6) : ℝ) + 21) by
      rw [← h15_1, ← h15_2]; field_simp [hG2_ne], hL1, hL2]
    rw [show 2 * ((2 * k + 1 : ℕ) : ℤ) = (4 * k + 2 : ℤ) by push_cast; ring,
      show 2 * ((2 * k + 3 : ℕ) : ℤ) = (4 * k + 6 : ℤ) by push_cast; ring]
    have ha : Real.goldenRatio ^ (4 * k + 2 : ℤ) / Real.goldenRatio ^ (4 * k + 6 : ℤ) =
        Real.goldenRatio ^ (-4 : ℤ) := by rw [← zpow_sub₀ hpne]; congr 1; omega
    have hb : Real.goldenRatio ^ (-(4 * k + 2 : ℤ)) / Real.goldenRatio ^ (4 * k + 6 : ℤ) =
        Real.goldenRatio ^ (-(8 * k + 8 : ℤ)) := by rw [← zpow_sub₀ hpne]; congr 1; omega
    have hc : Real.goldenRatio ^ (-(4 * k + 6 : ℤ)) / Real.goldenRatio ^ (4 * k + 6 : ℤ) =
        Real.goldenRatio ^ (-(8 * k + 12 : ℤ)) := by rw [← zpow_sub₀ hpne]; congr 1; omega
    have hd : (1 : ℝ) / Real.goldenRatio ^ (4 * k + 6 : ℤ) =
        Real.goldenRatio ^ (-(4 * k + 6 : ℤ)) := by rw [one_div, ← zpow_neg]
    calc
      (8 * (Real.goldenRatio ^ (4 * k + 2 : ℤ) + Real.goldenRatio ^ (-(4 * k + 2 : ℤ))) + 21) /
          (8 * (Real.goldenRatio ^ (4 * k + 6 : ℤ) + Real.goldenRatio ^ (-(4 * k + 6 : ℤ))) + 21)
        = (8 * (Real.goldenRatio ^ (4 * k + 2 : ℤ) / Real.goldenRatio ^ (4 * k + 6 : ℤ)) +
              8 * (Real.goldenRatio ^ (-(4 * k + 2 : ℤ)) / Real.goldenRatio ^ (4 * k + 6 : ℤ)) +
              21 * ((1 : ℝ) / Real.goldenRatio ^ (4 * k + 6 : ℤ))) /
            (8 * (Real.goldenRatio ^ (4 * k + 6 : ℤ) / Real.goldenRatio ^ (4 * k + 6 : ℤ)) +
              8 * (Real.goldenRatio ^ (-(4 * k + 6 : ℤ)) / Real.goldenRatio ^ (4 * k + 6 : ℤ)) +
              21 * ((1 : ℝ) / Real.goldenRatio ^ (4 * k + 6 : ℤ))) := by field_simp [hpow_ne]
      _ = _ := by rw [ha, hb, hc, hd, div_self hpow_ne, mul_one]
  rw [hrewrite]
  have h1 : Filter.Tendsto (fun k : ℕ ↦ Real.goldenRatio ^ (-(8 * k + 8 : ℤ)))
      Filter.atTop (nhds 0) :=
    (tendsto_goldenRatio_neg_linear 4 4 (by omega)).congr fun k ↦ by congr 1; push_cast; ring
  have h2 : Filter.Tendsto (fun k : ℕ ↦ Real.goldenRatio ^ (-(4 * k + 6 : ℤ)))
      Filter.atTop (nhds 0) :=
    (tendsto_goldenRatio_neg_linear 2 3 (by omega)).congr fun k ↦ by congr 1; push_cast; ring
  have h3 : Filter.Tendsto (fun k : ℕ ↦ Real.goldenRatio ^ (-(8 * k + 12 : ℤ)))
      Filter.atTop (nhds 0) :=
    (tendsto_goldenRatio_neg_linear 4 6 (by omega)).congr fun k ↦ by congr 1; push_cast; ring
  have hdiv :=
    (((tendsto_const_nhds (x := 8 * Real.goldenRatio ^ (-4 : ℤ))).add
      (h1.const_mul 8)).add (h2.const_mul 21)).div
      (((tendsto_const_nhds (x := (8 : ℝ))).add (h3.const_mul 8)).add (h2.const_mul 21))
      (by norm_num)
  rw [show (8 * Real.goldenRatio ^ (-4 : ℤ) + 8 * 0 + 21 * 0) / (8 + 8 * 0 + 21 * 0) =
      Real.goldenRatio ^ (-4 : ℤ) by ring] at hdiv
  exact hdiv.congr (fun _ ↦ rfl)

end

end Papers.arxiv_2404_19621
