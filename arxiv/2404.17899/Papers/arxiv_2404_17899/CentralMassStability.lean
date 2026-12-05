module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna-Monika Muscas, Daniel Pasca, Cristina
   Stoica, "Stability of the regular $n$-gon rotating equilibria with logarithm interaction",
   arXiv:2404.17899, https://arxiv.org/abs/2404.17899. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17899.Linearization
public import Papers.arxiv_2404_17899.BiquadraticStability

/-!
# Linear Stability Classification for the Regular $n$-Ring with a Central Mass

This module formalizes Section 4 ("Stability for the regular $n$-ring with a central mass") of
`arXiv:2404.17899` (`main.tex:817-998`), evaluating the mode-wise quartic characteristic
polynomials `modeCharPoly r ω μ n j` across all Fourier modes `j : Fin n` and establishing the
complete linear stability classification for `centralLinearizationMatrix r ω μ n`.

## Main declarations

- **Mode-wise biquadratic structure**: `modeConstCoeffP`, `modeCharPoly_eq_biquadraticPoly`,
  `modeCoeffC_eq_quadratic`.
- **Mode $j = 0$ analysis**: `modeCoeffC_zero`,
  `modeConstCoeffP_zero`, `modeCharPoly_zero_eq`, `modeCharPoly_zero_isRoot_zero`,
  `modeCharPoly_zero_isRoot_pos_imag`, `modeCharPoly_zero_isRoot_neg_imag`,
  `modeCharPoly_zero_allRootsPurelyImaginary`.
- **Modes $j = 1$ and $j = n - 1$ (`\label{s10}`–`\label{s16}`)**:
  `modeCoeffC_one`, `modeCoeffC_pred`, `modeConstCoeffP_two_one`,
  `modeCharPoly_two_one_not_allRootsPurelyImaginary`, `modeConstCoeffP_fundamental`,
  `modeCharPoly_fundamental_allRootsPurelyImaginary_iff`, `central_mass_three_stable_iff`,
  `central_mass_three_stable_unit_iff`.
- **Intermediate modes $2 \le j \le n - 2$ (`\label{s2}`–`\label{s7}`)**:
  `modeConstCoeffP_intermediate`, `modeCharPoly_intermediate_allRootsPurelyImaginary_iff`,
  `all_intermediate_modes_stable_of_le_nine`, `all_intermediate_modes_stable_even_iff`,
  `all_intermediate_modes_stable_odd_iff`.
- **Complete stability classification and joint witnesses**:
  `isSpectrallyLinearlyStable_centralLinearizationMatrix_iff_forall_modes`,
  `central_mass_unstable_two`, `central_mass_stable_four_to_nine_iff`,
  `central_mass_stable_four_to_nine_lt_one_iff`, `central_mass_stable_even_ge_ten_iff`,
  `central_mass_stable_odd_ge_eleven_iff`, `central_mass_stability_classification`,
  `central_mass_stability_classification_lt_one`, and concrete stability/instability witnesses.

## Source correspondence

Anchored to `main.tex` (Section 4):

- `main.tex:819-825`: `modeConstCoeffP`, `modeCharPoly_eq_biquadraticPoly`.
- `\label{s8}`, `\label{s9}` (`main.tex:827-839`): `modeCoeffC_zero`, `modeConstCoeffP_zero`,
  `modeCharPoly_zero_eq`, `modeCharPoly_zero_isRoot_zero`, `modeCharPoly_zero_isRoot_pos_imag`,
  `modeCharPoly_zero_isRoot_neg_imag`, `modeCharPoly_zero_allRootsPurelyImaginary`.
- `\label{s10}`–`\label{s16}`, `\label{coro2}` (`main.tex:840-887`):
  `modeCoeffC_one`, `modeCoeffC_pred`, `modeConstCoeffP_two_one`,
  `modeCharPoly_two_one_not_allRootsPurelyImaginary`, `modeConstCoeffP_fundamental`,
  `modeCharPoly_fundamental_allRootsPurelyImaginary_iff`, `central_mass_three_stable_iff`,
  `central_mass_three_stable_unit_iff`.
- `\label{s2}`–`\label{s7}`, `\label{s54}`–`\label{s57}` (`main.tex:891-983`):
  `modeCoeffC_eq_quadratic`, `modeConstCoeffP_intermediate`,
  `modeCharPoly_intermediate_allRootsPurelyImaginary_iff`,
  `all_intermediate_modes_stable_of_le_nine`, `all_intermediate_modes_stable_even_iff`,
  `all_intermediate_modes_stable_odd_iff`.
- `\label{th: main}` (`main.tex:986-997`): `central_mass_stability_classification`,
  `central_mass_stability_classification_lt_one`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2404_17899

public section

/-! ### Mode-wise biquadratic structure and equilibrium algebraic helpers -/

/-- Constant term `P_j` of the mode-`j` quartic characteristic polynomial
`λ^4 + 2 ω^2 λ^2 + P_j = 0`. -/
@[expose] noncomputable def modeConstCoeffP (r ω μ : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  ω ^ 4 -
    ((1 / r ^ 2 - centralLinCoeffA ω μ n) +
      (μ / r ^ 2) * ((if j.val = 1 then (n : ℝ) else 0) + modeCoeffC n j.val)) *
    ((1 / r ^ 2 - centralLinCoeffA ω μ n) +
      (μ / r ^ 2) * ((if j.val = n - 1 then (n : ℝ) else 0) + modeCoeffC n j.val))

/-- Definitional unfolding of `modeConstCoeffP`. -/
theorem modeConstCoeffP_def (r ω μ : ℝ) (n : ℕ) (j : Fin n) :
    modeConstCoeffP r ω μ n j =
      ω ^ 4 -
        ((1 / r ^ 2 - centralLinCoeffA ω μ n) +
          (μ / r ^ 2) * ((if j.val = 1 then (n : ℝ) else 0) + modeCoeffC n j.val)) *
        ((1 / r ^ 2 - centralLinCoeffA ω μ n) +
          (μ / r ^ 2) * ((if j.val = n - 1 then (n : ℝ) else 0) + modeCoeffC n j.val)) :=
  rfl

@[simp, grind =]
theorem modeConstCoeffP_apply (r ω μ : ℝ) (n : ℕ) (j : Fin n) :
    modeConstCoeffP r ω μ n j =
      ω ^ 4 -
        ((1 / r ^ 2 - centralLinCoeffA ω μ n) +
          (μ / r ^ 2) * ((if j.val = 1 then (n : ℝ) else 0) + modeCoeffC n j.val)) *
        ((1 / r ^ 2 - centralLinCoeffA ω μ n) +
          (μ / r ^ 2) * ((if j.val = n - 1 then (n : ℝ) else 0) + modeCoeffC n j.val)) :=
  rfl

/-- Every mode characteristic polynomial `modeCharPoly r ω μ n j` is a real biquadratic polynomial
`biquadraticPoly (2 * ω ^ 2) (modeConstCoeffP r ω μ n j)`. -/
theorem modeCharPoly_eq_biquadraticPoly (r ω μ : ℝ) (n : ℕ) (j : Fin n) :
    modeCharPoly r ω μ n j = biquadraticPoly (2 * ω ^ 2) (modeConstCoeffP r ω μ n j) := by
  rw [modeCharPoly_def, biquadraticPoly_def, modeConstCoeffP_def]
  have h1 : (if j.val = 1 then (n : ℂ) else 0) = ((if j.val = 1 then (n : ℝ) else 0 : ℝ) : ℂ) := by
    split_ifs <;> simp
  have h2 : (if j.val = n - 1 then (n : ℂ) else 0) =
      ((if j.val = n - 1 then (n : ℝ) else 0 : ℝ) : ℂ) := by
    split_ifs <;> simp
  rw [h1, h2]
  push_cast
  rfl

/-- Closed-form quadratic evaluation of `modeCoeffC n j.val` for `1 ≤ n` and `j : Fin n`. -/
theorem modeCoeffC_eq_quadratic {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    modeCoeffC n j.val = ((n : ℝ) ^ 2 - 6 * n * j.val + 6 * (j.val : ℝ) ^ 2 - 1) / 12 := by
  rw [modeCoeffC_def, PaperLib.Real.fourierCosecantSqSum_eq hn j.isLt.le]
  ring

private lemma denom_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    0 < 2 + μ * ((n : ℝ) - 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  nlinarith

private lemma omega_sq_pos_of_angVelSq {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0) (hμ : 0 < μ)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    0 < ω ^ 2 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hden : 0 < 2 + μ * ((n : ℝ) - 1) := denom_pos_of_two_le hn hμ
  nlinarith

private lemma omega_fourth_pos_of_angVelSq {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0)
    (hμ : 0 < μ) (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    0 < ω ^ 4 := by
  have hω2 := omega_sq_pos_of_angVelSq hn hr hμ hrel
  have hpow : ω ^ 4 = (ω ^ 2) ^ 2 := by ring
  rw [hpow]
  exact sq_pos_of_pos hω2

private lemma offDiag_factor_eq_of_angVelSq {n : ℕ} {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) (C : ℝ) :
    (1 / r ^ 2 - centralLinCoeffA ω μ n) + (μ / r ^ 2) * C =
      ω ^ 2 * (12 - μ * ((n : ℝ) - 1) * ((n : ℝ) - 5) + 12 * μ * C) /
        (6 * (2 + μ * ((n : ℝ) - 1))) := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hinv : 1 / r ^ 2 = 2 * ω ^ 2 / (2 + μ * ((n : ℝ) - 1)) := by
    field_simp [hr2, hden]; linarith
  have hmul : (μ / r ^ 2) * C = μ * C * (1 / r ^ 2) := by ring
  rw [centralLinCoeffA_def, hmul, hinv]
  field_simp [hden]; ring

/-! ### Analysis for mode $j = 0$ -/

/-- Evaluation `C_0 = (n^2 - 1) / 12` at mode `j = 0` for `1 ≤ n`. -/
theorem modeCoeffC_zero {n : ℕ} (hn : 1 ≤ n) :
    modeCoeffC n 0 = ((n : ℝ) ^ 2 - 1) / 12 := by
  rw [modeCoeffC_def, PaperLib.Real.fourierCosecantSqSum_zero_right hn]; ring

/-- Vanishing of the constant coefficient `P_0 = 0` at mode `j = 0` for `2 ≤ n`. -/
theorem modeConstCoeffP_zero {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    modeConstCoeffP r ω μ n ⟨0, by omega⟩ = 0 := by
  have h1 : ¬ ((0 : ℕ) = 1) := by omega
  have h2 : ¬ ((0 : ℕ) = n - 1) := by omega
  have hfac :
      (1 / r ^ 2 - centralLinCoeffA ω μ n) + (μ / r ^ 2) * modeCoeffC n 0 = ω ^ 2 := by
    rw [offDiag_factor_eq_of_angVelSq hr hden hrel, modeCoeffC_zero (by omega)]
    field_simp [hden]; ring
  simp only [modeConstCoeffP_apply, h1, h2, ↓reduceIte, zero_add, hfac]; ring

/-- Explicit biquadratic form `λ^4 + 2 ω^2 λ^2` of the mode `j = 0` characteristic polynomial
(`main.tex:834-838`). -/
theorem modeCharPoly_zero_eq {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    modeCharPoly r ω μ n ⟨0, by omega⟩ = biquadraticPoly (2 * ω ^ 2) 0 := by
  rw [modeCharPoly_eq_biquadraticPoly, modeConstCoeffP_zero hn hr hden hrel]

/-- `λ = 0` is a root of the mode `j = 0` characteristic polynomial (`main.tex:838`). -/
theorem modeCharPoly_zero_isRoot_zero {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    (modeCharPoly r ω μ n ⟨0, by omega⟩).IsRoot 0 := by
  rw [modeCharPoly_zero_eq hn hr hden hrel, biquadraticPoly_isRoot_iff]; simp

/-- `λ = i ω √2` is a root of the mode `j = 0` characteristic polynomial (`main.tex:838`). -/
theorem modeCharPoly_zero_isRoot_pos_imag {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    (modeCharPoly r ω μ n ⟨0, by omega⟩).IsRoot (Complex.I * ω * Real.sqrt 2) := by
  rw [modeCharPoly_zero_eq hn hr hden hrel, biquadraticPoly_isRoot_iff]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = ((Complex.I : ℂ) ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hI2]
      _ = 1 := by norm_num
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
    calc ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [hs2]
      _ = 4 := by norm_num
  simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow, mul_pow, hI2, hI4, hs2, hs4]
  ring

/-- `λ = -i ω √2` is a root of the mode `j = 0` characteristic polynomial (`main.tex:838`). -/
theorem modeCharPoly_zero_isRoot_neg_imag {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    (modeCharPoly r ω μ n ⟨0, by omega⟩).IsRoot (-Complex.I * ω * Real.sqrt 2) := by
  have hpos := modeCharPoly_zero_isRoot_pos_imag hn hr hden hrel
  rw [modeCharPoly_zero_eq hn hr hden hrel, biquadraticPoly_isRoot_iff] at hpos ⊢
  convert hpos using 1; ring

/-- Mode `j = 0` always has purely imaginary roots for `2 ≤ n`. -/
theorem modeCharPoly_zero_allRootsPurelyImaginary {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    AllRootsPurelyImaginary (modeCharPoly r ω μ n ⟨0, by omega⟩) := by
  rw [modeCharPoly_zero_eq hn hr hden hrel, biquadratic_allRootsPurelyImaginary_iff]
  refine ⟨by positivity, le_rfl, ?_⟩
  have hdisc : (2 * ω ^ 2) ^ 2 - 4 * (0 : ℝ) = 4 * (ω ^ 2) ^ 2 := by ring
  rw [hdisc]; positivity

/-! ### Analysis for modes $j = 1$ and $j = n - 1$ (`\label{s10}`–`\label{s16}`) -/

/-- Evaluation `C_1 = (n - 1)(n - 5) / 12` at mode `j = 1` for `1 ≤ n`. -/
theorem modeCoeffC_one {n : ℕ} (hn : 1 ≤ n) :
    modeCoeffC n 1 = ((n : ℝ) - 1) * ((n : ℝ) - 5) / 12 := by
  rw [modeCoeffC_def, PaperLib.Real.fourierCosecantSqSum_one hn]; ring

/-- Evaluation `C_{n-1} = (n - 1)(n - 5) / 12` at mode `j = n - 1` for `2 ≤ n`. -/
theorem modeCoeffC_pred {n : ℕ} (hn : 2 ≤ n) :
    modeCoeffC n (n - 1) = ((n : ℝ) - 1) * ((n : ℝ) - 5) / 12 := by
  rw [modeCoeffC_def, PaperLib.Real.fourierCosecantSqSum_pred hn]; ring

/-- At `n = 2`, mode `j = 1 = n - 1` has `P_1 = -3 μ (4 + 5 μ) ω^4 / (2 + μ)^2`. -/
theorem modeConstCoeffP_two_one {r ω μ : ℝ} (hr : r ≠ 0) (hden : 2 + μ ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ / 2) :
    modeConstCoeffP r ω μ 2 ⟨1, by decide⟩ = -(3 * μ * (4 + 5 * μ) * ω ^ 4) / (2 + μ) ^ 2 := by
  have hden' : 2 + μ * ((2 : ℕ) - 1 : ℝ) ≠ 0 := by norm_num; exact hden
  have hrel' : r ^ 2 * ω ^ 2 = 1 + μ * ((2 : ℕ) - 1 : ℝ) / 2 := by norm_num; exact hrel
  have hc1 : modeCoeffC 2 1 = -1 / 4 := by rw [modeCoeffC_one (by decide)]; norm_num
  have hfac1 : (1 / r ^ 2 - centralLinCoeffA ω μ 2) + (μ / r ^ 2) * modeCoeffC 2 1 =
      2 * ω ^ 2 / (2 + μ) := by
    have hnorm : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [offDiag_factor_eq_of_angVelSq hr hden' hrel', hc1, hnorm]
    field_simp [hden]; ring
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hinv : 1 / r ^ 2 = 2 * ω ^ 2 / (2 + μ) := by field_simp [hr2, hden]; linarith
  have hfac2 : (1 / r ^ 2 - centralLinCoeffA ω μ 2) + (μ / r ^ 2) * ((2 : ℝ) + modeCoeffC 2 1) =
      2 * (1 + 2 * μ) * ω ^ 2 / (2 + μ) := by
    have hsplit : (1 / r ^ 2 - centralLinCoeffA ω μ 2) + (μ / r ^ 2) * ((2 : ℝ) + modeCoeffC 2 1) =
        ((1 / r ^ 2 - centralLinCoeffA ω μ 2) + (μ / r ^ 2) * modeCoeffC 2 1) +
          2 * μ * (1 / r ^ 2) := by ring
    rw [hsplit, hfac1, hinv]; field_simp [hden]
  simp only [modeConstCoeffP_apply, ↓reduceIte, Nat.cast_ofNat, hfac2]
  field_simp [hden]; ring

/-- For `n = 2` and any `μ > 0` (in particular `μ ∈ (0, 1)`, Remark `\label{coro1}`), mode `j = 1`
has `P_1 < 0` and therefore fails to have purely imaginary roots. -/
theorem modeCharPoly_two_one_not_allRootsPurelyImaginary {r ω μ : ℝ} (hr : r ≠ 0) (hμ : 0 < μ)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ / 2) :
    ¬ AllRootsPurelyImaginary (modeCharPoly r ω μ 2 ⟨1, by decide⟩) := by
  have hden : 2 + μ ≠ 0 := by linarith
  have hrel' : r ^ 2 * ω ^ 2 = 1 + μ * ((2 : ℕ) - 1 : ℝ) / 2 := by norm_num; exact hrel
  have hω4 : 0 < ω ^ 4 := omega_fourth_pos_of_angVelSq (by decide : 2 ≤ 2) hr hμ hrel'
  have hP_neg : modeConstCoeffP r ω μ 2 ⟨1, by decide⟩ < 0 := by
    rw [modeConstCoeffP_two_one hr hden hrel]
    have hnum : 0 < 3 * μ * (4 + 5 * μ) * ω ^ 4 := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_pos (by linarith))
  rw [modeCharPoly_eq_biquadraticPoly, biquadratic_allRootsPurelyImaginary_iff]
  rintro ⟨_, hP_nonneg, _⟩; linarith

/-- For `3 ≤ n` and `j ∈ {1, n - 1}`, `P_j = ω^4 * μ * (μ * (n - 1)^2 - 4) / (2 + μ * (n -
1))^2`. -/
theorem modeConstCoeffP_fundamental {n : ℕ} (hn : 3 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2)
    {j : Fin n} (hj : j.val = 1 ∨ j.val = n - 1) :
    modeConstCoeffP r ω μ n j =
      ω ^ 4 * μ * (μ * ((n : ℝ) - 1) ^ 2 - 4) / (2 + μ * ((n : ℝ) - 1)) ^ 2 := by
  have hc : modeCoeffC n j.val = ((n : ℝ) - 1) * ((n : ℝ) - 5) / 12 := by
    rcases hj with hj1 | hjp
    · rw [hj1]; exact modeCoeffC_one (by omega)
    · rw [hjp]; exact modeCoeffC_pred (by omega)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hinv : 1 / r ^ 2 = 2 * ω ^ 2 / (2 + μ * ((n : ℝ) - 1)) := by
    field_simp [hr2, hden]
    linarith
  have hbase : (1 / r ^ 2 - centralLinCoeffA ω μ n) + (μ / r ^ 2) * modeCoeffC n j.val =
      2 * ω ^ 2 / (2 + μ * ((n : ℝ) - 1)) := by
    rw [offDiag_factor_eq_of_angVelSq hr hden hrel, hc]
    field_simp [hden]
    ring
  have hprod :
      ((1 / r ^ 2 - centralLinCoeffA ω μ n) +
        (μ / r ^ 2) * ((if j.val = 1 then (n : ℝ) else 0) + modeCoeffC n j.val)) *
      ((1 / r ^ 2 - centralLinCoeffA ω μ n) +
        (μ / r ^ 2) * ((if j.val = n - 1 then (n : ℝ) else 0) + modeCoeffC n j.val)) =
      4 * ω ^ 4 * (μ * n + 1) / (2 + μ * ((n : ℝ) - 1)) ^ 2 := by
    have hsplit1 :
        (1 / r ^ 2 - centralLinCoeffA ω μ n) +
          (μ / r ^ 2) * ((if j.val = 1 then (n : ℝ) else 0) + modeCoeffC n j.val) =
        ((1 / r ^ 2 - centralLinCoeffA ω μ n) + (μ / r ^ 2) * modeCoeffC n j.val) +
          μ * (1 / r ^ 2) * (if j.val = 1 then (n : ℝ) else 0) := by ring
    have hsplit2 :
        (1 / r ^ 2 - centralLinCoeffA ω μ n) +
          (μ / r ^ 2) * ((if j.val = n - 1 then (n : ℝ) else 0) + modeCoeffC n j.val) =
        ((1 / r ^ 2 - centralLinCoeffA ω μ n) + (μ / r ^ 2) * modeCoeffC n j.val) +
          μ * (1 / r ^ 2) * (if j.val = n - 1 then (n : ℝ) else 0) := by ring
    rw [hsplit1, hsplit2, hbase, hinv]
    split_ifs with h1 h2
    · exfalso; omega
    · field_simp [hden]; ring
    · field_simp [hden]; ring
    · exfalso; omega
  rw [modeConstCoeffP_apply, hprod]
  field_simp [hden]
  ring

/-- For `3 ≤ n`, `μ > 0`, and `j ∈ {1, n - 1}`, mode `j` has purely imaginary roots if and only if
`4 / (n - 1)^2 ≤ μ` (`main.tex:861`). -/
theorem modeCharPoly_fundamental_allRootsPurelyImaginary_iff {n : ℕ} (hn : 3 ≤ n) {r ω μ : ℝ}
    (hr : r ≠ 0) (hμ : 0 < μ) (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2)
    {j : Fin n} (hj : j.val = 1 ∨ j.val = n - 1) :
    AllRootsPurelyImaginary (modeCharPoly r ω μ n j) ↔ 4 / ((n : ℝ) - 1) ^ 2 ≤ μ := by
  have hden_pos : 0 < 2 + μ * ((n : ℝ) - 1) := denom_pos_of_two_le (by omega) hμ
  have hden : 2 + μ * ((n : ℝ) - 1) ≠ 0 := hden_pos.ne'
  have hω4 : 0 < ω ^ 4 := omega_fourth_pos_of_angVelSq (by omega) hr hμ hrel
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hn1_sq_pos : 0 < ((n : ℝ) - 1) ^ 2 := sq_pos_of_pos hn1_pos
  have hP := modeConstCoeffP_fundamental hn hr hden hrel hj
  have hdisc : 0 ≤ (2 * ω ^ 2) ^ 2 - 4 * modeConstCoeffP r ω μ n j := by
    rw [hP]
    have hid :
        (2 * ω ^ 2) ^ 2 -
          4 * (ω ^ 4 * μ * (μ * ((n : ℝ) - 1) ^ 2 - 4) / (2 + μ * ((n : ℝ) - 1)) ^ 2) =
        16 * ω ^ 4 * (μ * n + 1) / (2 + μ * ((n : ℝ) - 1)) ^ 2 := by
      field_simp [hden]; ring
    rw [hid]; positivity
  rw [modeCharPoly_eq_biquadraticPoly,
    biquadratic_allRootsPurelyImaginary_of_nonneg (by positivity) hdisc, hP]
  constructor
  · intro hnonneg
    have hnum_nonneg : 0 ≤ ω ^ 4 * μ * (μ * ((n : ℝ) - 1) ^ 2 - 4) := by
      by_contra hlt; push Not at hlt
      have hdiv_neg := div_neg_of_neg_of_pos hlt (sq_pos_of_pos hden_pos)
      linarith
    have hfac_nonneg : 0 ≤ μ * ((n : ℝ) - 1) ^ 2 - 4 := by nlinarith [mul_pos hω4 hμ]
    rw [div_le_iff₀ hn1_sq_pos]; linarith
  · intro hmu
    have hfac_nonneg : 0 ≤ μ * ((n : ℝ) - 1) ^ 2 - 4 := by
      have hmul := (div_le_iff₀ hn1_sq_pos).mp hmu; linarith
    exact div_nonneg (mul_nonneg (mul_nonneg hω4.le hμ.le) hfac_nonneg) (sq_nonneg _)

/-! ### Analysis for intermediate modes $2 \le j \le n - 2$ (`\label{s2}`–`\label{s7}`) -/

/-- Closed-form factorization of `P_j` for intermediate modes `2 ≤ j ≤ n - 2`. -/
theorem modeConstCoeffP_intermediate {n : ℕ} (hn : 4 ≤ n) {r ω μ : ℝ} (hr : r ≠ 0)
    (hden : 2 + μ * ((n : ℝ) - 1) ≠ 0)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2)
    {j : Fin n} (hj2 : 2 ≤ j.val) (hjn2 : j.val ≤ n - 2) :
    modeConstCoeffP r ω μ n j =
      ω ^ 4 * ((μ : ℝ) * j.val * ((n : ℝ) - j.val) *
        (μ * ((j.val : ℝ) ^ 2 - (j.val : ℝ) * n + 2 * ((n : ℝ) - 1)) + 4)) /
        (μ * ((n : ℝ) - 1) + 2) ^ 2 := by
  have hj_ne1 : ¬ (j.val = 1) := by omega
  have hj_nep : ¬ (j.val = n - 1) := by omega
  have hden' : μ * ((n : ℝ) - 1) + 2 ≠ 0 := fun h0 ↦ hden (by linarith)
  have hfac :
      (1 / r ^ 2 - centralLinCoeffA ω μ n) + (μ / r ^ 2) * modeCoeffC n j.val =
        ω ^ 2 * (12 - μ * ((n : ℝ) - 1) * ((n : ℝ) - 5) +
          μ * ((n : ℝ) ^ 2 - 6 * n * j.val + 6 * (j.val : ℝ) ^ 2 - 1)) /
          (6 * (2 + μ * ((n : ℝ) - 1))) := by
    rw [offDiag_factor_eq_of_angVelSq hr hden hrel, modeCoeffC_eq_quadratic (by omega) j]
    field_simp [hden]
  simp only [modeConstCoeffP_apply, hj_ne1, hj_nep, ↓reduceIte, zero_add, hfac]
  field_simp [hden, hden']; ring

/-- For `4 ≤ n`, `μ > 0`, and an intermediate mode `2 ≤ j ≤ n - 2`, mode `j` has purely imaginary
roots iff `0 ≤ μ * (j^2 - j * n + 2 * (n - 1)) + 4` (`main.tex:970`). -/
theorem modeCharPoly_intermediate_allRootsPurelyImaginary_iff {n : ℕ} (hn : 4 ≤ n) {r ω μ : ℝ}
    (hr : r ≠ 0) (hμ : 0 < μ) (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2)
    {j : Fin n} (hj2 : 2 ≤ j.val) (hjn2 : j.val ≤ n - 2) :
    AllRootsPurelyImaginary (modeCharPoly r ω μ n j) ↔
      0 ≤ μ * ((j.val : ℝ) ^ 2 - (j.val : ℝ) * n + 2 * ((n : ℝ) - 1)) + 4 := by
  have hden_pos : 0 < 2 + μ * ((n : ℝ) - 1) := denom_pos_of_two_le (by omega) hμ
  have hden : 2 + μ * ((n : ℝ) - 1) ≠ 0 := hden_pos.ne'
  have hω4 : 0 < ω ^ 4 := omega_fourth_pos_of_angVelSq (by omega) hr hμ hrel
  have hj_ne1 : ¬ (j.val = 1) := by omega
  have hj_nep : ¬ (j.val = n - 1) := by omega
  have hdisc : 0 ≤ (2 * ω ^ 2) ^ 2 - 4 * modeConstCoeffP r ω μ n j := by
    simp only [modeConstCoeffP_apply, hj_ne1, hj_nep, ↓reduceIte, zero_add]
    have hid :
        (2 * ω ^ 2) ^ 2 -
          4 * (ω ^ 4 -
            ((1 / r ^ 2 - centralLinCoeffA ω μ n) + (μ / r ^ 2) * modeCoeffC n j.val) *
            ((1 / r ^ 2 - centralLinCoeffA ω μ n) + (μ / r ^ 2) * modeCoeffC n j.val)) =
        4 * ((1 / r ^ 2 - centralLinCoeffA ω μ n) + (μ / r ^ 2) * modeCoeffC n j.val) ^ 2 := by
      ring
    rw [hid]; positivity
  have hj_pos : (0 : ℝ) < j.val := Nat.cast_pos.mpr (by omega)
  have hnj_pos : (0 : ℝ) < (n : ℝ) - j.val := by
    have : (j.val : ℝ) < n := Nat.cast_lt.mpr j.isLt; linarith
  have hpref_pos : 0 < ω ^ 4 * ((μ : ℝ) * j.val * ((n : ℝ) - j.val)) := by positivity
  have hden2_pos : 0 < (μ * ((n : ℝ) - 1) + 2) ^ 2 := sq_pos_of_pos (by linarith)
  set Q : ℝ := μ * ((j.val : ℝ) ^ 2 - (j.val : ℝ) * n + 2 * ((n : ℝ) - 1)) + 4
  rw [modeCharPoly_eq_biquadraticPoly,
    biquadratic_allRootsPurelyImaginary_of_nonneg (by positivity) hdisc,
    modeConstCoeffP_intermediate hn hr hden hrel hj2 hjn2]
  have hnum_eq :
      ω ^ 4 * ((μ : ℝ) * j.val * ((n : ℝ) - j.val) * Q) =
        (ω ^ 4 * ((μ : ℝ) * j.val * ((n : ℝ) - j.val))) * Q := by ring
  rw [hnum_eq]
  constructor
  · intro hnonneg
    by_contra hlt; push Not at hlt
    have := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpref_pos hlt) hden2_pos
    linarith
  · intro hq
    exact div_nonneg (mul_nonneg hpref_pos.le hq) hden2_pos.le

private lemma modeQuad_ge_neg_four_of_le_nine {n : ℕ} (hn4 : 4 ≤ n) (hn9 : n ≤ 9) (j : ℕ) :
    (-4 : ℝ) ≤ (j : ℝ) ^ 2 - (j : ℝ) * n + 2 * ((n : ℝ) - 1) := by
  have hcast :
      (((j : ℤ) ^ 2 - (j : ℤ) * (n : ℤ) + 2 * ((n : ℤ) - 1) : ℤ) : ℝ) =
        (j : ℝ) ^ 2 - (j : ℝ) * n + 2 * ((n : ℝ) - 1) := by
    push_cast; ring
  rw [← hcast]
  have hint : (-4 : ℤ) ≤ (j : ℤ) ^ 2 - (j : ℤ) * (n : ℤ) + 2 * ((n : ℤ) - 1) := by
    interval_cases n <;> norm_num <;>
      nlinarith [sq_nonneg ((j : ℤ) - 2), sq_nonneg ((j : ℤ) - 3), sq_nonneg ((j : ℤ) - 4)]
  exact_mod_cast hint

/-- For `4 ≤ n ≤ 9` and `0 < μ ≤ 1`, every intermediate mode `2 ≤ j ≤ n - 2` has purely imaginary
roots (`main.tex:975-980`). -/
theorem all_intermediate_modes_stable_of_le_nine {n : ℕ} (hn4 : 4 ≤ n) (hn9 : n ≤ 9) {r ω μ : ℝ}
    (hr : r ≠ 0) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2)
    (j : Fin n) (hj2 : 2 ≤ j.val) (hjn2 : j.val ≤ n - 2) :
    AllRootsPurelyImaginary (modeCharPoly r ω μ n j) := by
  rw [modeCharPoly_intermediate_allRootsPurelyImaginary_iff hn4 hr hμ0 hrel hj2 hjn2]
  have hq := modeQuad_ge_neg_four_of_le_nine hn4 hn9 j.val
  nlinarith

/-- For even `n ≥ 10` and `μ > 0`, all intermediate modes `2 ≤ j ≤ n - 2` have purely imaginary
roots iff `μ ≤ 16 / (n^2 - 8n + 8)` (`main.tex:978`). -/
theorem all_intermediate_modes_stable_even_iff {n : ℕ} (hn : 10 ≤ n) (heven : Even n)
    {r ω μ : ℝ} (hr : r ≠ 0) (hμ : 0 < μ)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    (∀ j : Fin n, 2 ≤ j.val → j.val ≤ n - 2 →
      AllRootsPurelyImaginary (modeCharPoly r ω μ n j)) ↔
      μ ≤ 16 / ((n : ℝ) ^ 2 - 8 * n + 8) := by
  rcases heven with ⟨k, rfl⟩
  have hk5 : 5 ≤ k := by omega
  have hden_pos : (0 : ℝ) < ((k + k : ℕ) : ℝ) ^ 2 - 8 * ((k + k : ℕ) : ℝ) + 8 := by
    have hk_r : (5 : ℝ) ≤ k := Nat.cast_le.mpr hk5; push_cast; nlinarith
  let j0 : Fin (k + k) := ⟨k, by omega⟩
  have hj0_2 : 2 ≤ j0.val := by simp [j0]; omega
  have hj0_n2 : j0.val ≤ k + k - 2 := by simp [j0]; omega
  constructor
  · intro hall
    have h0 := (modeCharPoly_intermediate_allRootsPurelyImaginary_iff (by omega) hr hμ hrel hj0_2
      hj0_n2).mp (hall j0 hj0_2 hj0_n2)
    have hval : ((j0.val : ℝ) ^ 2 - (j0.val : ℝ) * ((k + k : ℕ) : ℝ) +
        2 * (((k + k : ℕ) : ℝ) - 1)) =
      -((((k + k : ℕ) : ℝ) ^ 2 - 8 * ((k + k : ℕ) : ℝ) + 8) / 4) := by
      simp only [j0]; push_cast; ring
    rw [hval] at h0; rw [le_div_iff₀ hden_pos]; linarith
  · intro hmu j hj2 hjn2
    rw [modeCharPoly_intermediate_allRootsPurelyImaginary_iff (by omega) hr hμ hrel hj2 hjn2]
    have hmin :
        -((((k + k : ℕ) : ℝ) ^ 2 - 8 * ((k + k : ℕ) : ℝ) + 8) / 4) ≤
          (j.val : ℝ) ^ 2 - (j.val : ℝ) * ((k + k : ℕ) : ℝ) + 2 * (((k + k : ℕ) : ℝ) - 1) := by
      have hsq : 0 ≤ ((j.val : ℝ) - k) ^ 2 := sq_nonneg _; push_cast at hsq ⊢; linarith
    have hmul := (le_div_iff₀ hden_pos).mp hmu
    nlinarith

/-- For odd `n ≥ 11` and `μ > 0`, all intermediate modes `2 ≤ j ≤ n - 2` have purely imaginary
roots iff `μ ≤ 16 / ((n - 1)(n - 7))` (`main.tex:980`). -/
theorem all_intermediate_modes_stable_odd_iff {n : ℕ} (hn : 11 ≤ n) (hodd : Odd n)
    {r ω μ : ℝ} (hr : r ≠ 0) (hμ : 0 < μ)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    (∀ j : Fin n, 2 ≤ j.val → j.val ≤ n - 2 →
      AllRootsPurelyImaginary (modeCharPoly r ω μ n j)) ↔
      μ ≤ 16 / ((((n : ℝ) - 1) * ((n : ℝ) - 7))) := by
  rcases hodd with ⟨k, rfl⟩
  have hk5 : 5 ≤ k := by omega
  have hden_pos : (0 : ℝ) < (((2 * k + 1 : ℕ) : ℝ) - 1) * (((2 * k + 1 : ℕ) : ℝ) - 7) := by
    have hk_r : (5 : ℝ) ≤ k := Nat.cast_le.mpr hk5; push_cast; nlinarith
  let j0 : Fin (2 * k + 1) := ⟨k, by omega⟩
  have hj0_2 : 2 ≤ j0.val := by simp [j0]; omega
  have hj0_n2 : j0.val ≤ 2 * k + 1 - 2 := by simp [j0]; omega
  constructor
  · intro hall
    have h0 := (modeCharPoly_intermediate_allRootsPurelyImaginary_iff (by omega) hr hμ hrel hj0_2
      hj0_n2).mp (hall j0 hj0_2 hj0_n2)
    have hval : ((j0.val : ℝ) ^ 2 - (j0.val : ℝ) * ((2 * k + 1 : ℕ) : ℝ) +
        2 * (((2 * k + 1 : ℕ) : ℝ) - 1)) =
      -(((((2 * k + 1 : ℕ) : ℝ) - 1) * (((2 * k + 1 : ℕ) : ℝ) - 7)) / 4) := by
      simp only [j0]; push_cast; ring
    rw [hval] at h0; rw [le_div_iff₀ hden_pos]; linarith
  · intro hmu j hj2 hjn2
    rw [modeCharPoly_intermediate_allRootsPurelyImaginary_iff (by omega) hr hμ hrel hj2 hjn2]
    have hodd_sq : (1 : ℝ) ≤ (2 * (j.val : ℝ) - (2 * (k : ℝ) + 1)) ^ 2 := by
      have hint : (1 : ℤ) ≤ (2 * (j.val : ℤ) - (2 * (k : ℤ) + 1)) ^ 2 := by
        set d : ℤ := (j.val : ℤ) - (k : ℤ)
        have hid : (2 * (j.val : ℤ) - (2 * (k : ℤ) + 1)) ^ 2 = 4 * (d ^ 2 - d) + 1 := by
          dsimp only [d]; ring
        have hd : 0 ≤ d ^ 2 - d := by rcases le_or_gt d 0 with h | h <;> nlinarith
        linarith
      exact_mod_cast hint
    have hmin :
        -(((((2 * k + 1 : ℕ) : ℝ) - 1) * (((2 * k + 1 : ℕ) : ℝ) - 7)) / 4) ≤
          (j.val : ℝ) ^ 2 - (j.val : ℝ) * ((2 * k + 1 : ℕ) : ℝ) +
            2 * (((2 * k + 1 : ℕ) : ℝ) - 1) := by
      push_cast; nlinarith
    have hmul := (le_div_iff₀ hden_pos).mp hmu
    nlinarith

/-! ### Complete linear stability classification and witnesses -/

/-- For `2 ≤ n`, `centralLinearizationMatrix r ω μ n` is spectrally linearly stable iff every
Fourier mode `j : Fin n` has `AllRootsPurelyImaginary (modeCharPoly r ω μ n j)`. -/
theorem isSpectrallyLinearlyStable_centralLinearizationMatrix_iff_forall_modes {n : ℕ}
    (hn : 2 ≤ n) (r ω μ : ℝ) :
    IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔
      ∀ j : Fin n, AllRootsPurelyImaginary (modeCharPoly r ω μ n j) := by
  rw [isSpectrallyLinearlyStable_iff, charpoly_centralLinearizationMatrix hn,
    allRootsPurelyImaginary_prod_iff]
  simp

/-- Bullet 1 of `\label{th: main}` (`main.tex:990`): for `n = 2` and any `μ > 0`, the regular
2-ring with a central mass is linearly unstable. -/
theorem central_mass_unstable_two {r ω μ : ℝ} (hr : r ≠ 0) (hμ : 0 < μ)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ / 2) :
    ¬ IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ 2) := by
  rw [isSpectrallyLinearlyStable_centralLinearizationMatrix_iff_forall_modes (by decide)]
  intro hall
  exact modeCharPoly_two_one_not_allRootsPurelyImaginary hr hμ hrel (hall ⟨1, by decide⟩)

/-- Remark `\label{coro2}` and Bullet 2 of `\label{th: main}` (`main.tex:884, 991`): for `n = 3`
and `μ > 0`, linear stability holds iff `1 ≤ μ`; under `0 < μ ≤ 1`, linear stability holds iff
`μ = 1`. -/
theorem central_mass_three_stable_iff {r ω μ : ℝ} (hr : r ≠ 0) (hμ : 0 < μ)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ) :
    IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ 3) ↔ 1 ≤ μ := by
  have hrel' : r ^ 2 * ω ^ 2 = 1 + μ * ((3 : ℕ) - 1 : ℝ) / 2 := by norm_num; exact hrel
  have hden : 2 + μ * ((3 : ℕ) - 1 : ℝ) ≠ 0 := (denom_pos_of_two_le (by decide) hμ).ne'
  rw [isSpectrallyLinearlyStable_centralLinearizationMatrix_iff_forall_modes (by decide)]
  constructor
  · intro hall
    have h1 :=
      (modeCharPoly_fundamental_allRootsPurelyImaginary_iff (by decide : 3 ≤ 3) hr hμ hrel'
        (j := ⟨1, by decide⟩) (Or.inl rfl)).mp (hall ⟨1, by decide⟩)
    norm_num at h1
    exact h1
  · intro hmu j
    fin_cases j
    · exact modeCharPoly_zero_allRootsPurelyImaginary (by decide : 2 ≤ 3) hr hden hrel'
    · exact (modeCharPoly_fundamental_allRootsPurelyImaginary_iff (by decide : 3 ≤ 3) hr hμ hrel'
        (j := ⟨1, by decide⟩) (Or.inl rfl)).mpr (by norm_num; exact hmu)
    · exact (modeCharPoly_fundamental_allRootsPurelyImaginary_iff (by decide : 3 ≤ 3) hr hμ hrel'
        (j := ⟨2, by decide⟩) (Or.inr rfl)).mpr (by norm_num; exact hmu)

/-- Specialization of `central_mass_three_stable_iff` to `0 < μ ≤ 1`. -/
theorem central_mass_three_stable_unit_iff {r ω μ : ℝ} (hr : r ≠ 0) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ) :
    IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ 3) ↔ μ = 1 := by
  rw [central_mass_three_stable_iff hr hμ0 hrel]
  exact ⟨fun h ↦ le_antisymm hμ1 h, fun h ↦ h ▸ le_rfl⟩

/-- Bullet 3 of `\label{th: main}` (`main.tex:993`): for `4 ≤ n ≤ 9` and `0 < μ ≤ 1`, linear
stability holds iff `4 / (n - 1)^2 ≤ μ`. -/
theorem central_mass_stable_four_to_nine_iff {n : ℕ} (hn4 : 4 ≤ n) (hn9 : n ≤ 9) {r ω μ : ℝ}
    (hr : r ≠ 0) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔
      4 / ((n : ℝ) - 1) ^ 2 ≤ μ := by
  have hden : 2 + μ * ((n : ℝ) - 1) ≠ 0 := (denom_pos_of_two_le (by omega) hμ0).ne'
  rw [isSpectrallyLinearlyStable_centralLinearizationMatrix_iff_forall_modes (by omega)]
  constructor
  · intro hall
    exact (modeCharPoly_fundamental_allRootsPurelyImaginary_iff (by omega) hr hμ0 hrel
      (j := ⟨1, by omega⟩) (Or.inl rfl)).mp (hall ⟨1, by omega⟩)
  · intro hmu j
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]
      exact modeCharPoly_zero_allRootsPurelyImaginary (by omega) hr hden hrel
    · by_cases hjf : j.val = 1 ∨ j.val = n - 1
      · exact (modeCharPoly_fundamental_allRootsPurelyImaginary_iff (by omega) hr hμ0 hrel
          hjf).mpr hmu
      · exact all_intermediate_modes_stable_of_le_nine hn4 hn9 hr hμ0 hμ1 hrel j
          (by omega) (by omega)

/-- Variant of `central_mass_stable_four_to_nine_iff` on `μ ∈ (0, 1)`, matching the half-open
interval `μ ∈ [4/(n-1)^2, 1)` stated in `main.tex:993`. -/
theorem central_mass_stable_four_to_nine_lt_one_iff {n : ℕ} (hn4 : 4 ≤ n) (hn9 : n ≤ 9)
    {r ω μ : ℝ} (hr : r ≠ 0) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔
      4 / ((n : ℝ) - 1) ^ 2 ≤ μ ∧ μ < 1 := by
  rw [central_mass_stable_four_to_nine_iff hn4 hn9 hr hμ0 hμ1.le hrel]
  exact ⟨fun h ↦ ⟨h, hμ1⟩, fun h ↦ h.1⟩

/-- Bullet 4 of `\label{th: main}` (`main.tex:994`): for even `n ≥ 10` and `μ > 0`, linear
stability holds iff `4 / (n - 1)^2 ≤ μ ≤ 16 / (n^2 - 8n + 8)`. -/
theorem central_mass_stable_even_ge_ten_iff {n : ℕ} (hn : 10 ≤ n) (heven : Even n) {r ω μ : ℝ}
    (hr : r ≠ 0) (hμ : 0 < μ) (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔
      4 / ((n : ℝ) - 1) ^ 2 ≤ μ ∧ μ ≤ 16 / ((n : ℝ) ^ 2 - 8 * n + 8) := by
  have hden : 2 + μ * ((n : ℝ) - 1) ≠ 0 := (denom_pos_of_two_le (by omega) hμ).ne'
  rw [isSpectrallyLinearlyStable_centralLinearizationMatrix_iff_forall_modes (by omega)]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · exact (modeCharPoly_fundamental_allRootsPurelyImaginary_iff (by omega) hr hμ hrel
        (j := ⟨1, by omega⟩) (Or.inl rfl)).mp (hall ⟨1, by omega⟩)
    · exact (all_intermediate_modes_stable_even_iff hn heven hr hμ hrel).mp
        (fun j _ _ ↦ hall j)
  · rintro ⟨hlow, hhigh⟩ j
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]
      exact modeCharPoly_zero_allRootsPurelyImaginary (by omega) hr hden hrel
    · by_cases hjf : j.val = 1 ∨ j.val = n - 1
      · exact (modeCharPoly_fundamental_allRootsPurelyImaginary_iff (by omega) hr hμ hrel
          hjf).mpr hlow
      · exact (all_intermediate_modes_stable_even_iff hn heven hr hμ hrel).mpr hhigh j
          (by omega) (by omega)

/-- Bullet 5 of `\label{th: main}` (`main.tex:995`): for odd `n ≥ 11` and `μ > 0`, linear
stability holds iff `4 / (n - 1)^2 ≤ μ ≤ 16 / ((n - 1)(n - 7))`. -/
theorem central_mass_stable_odd_ge_eleven_iff {n : ℕ} (hn : 11 ≤ n) (hodd : Odd n) {r ω μ : ℝ}
    (hr : r ≠ 0) (hμ : 0 < μ) (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔
      4 / ((n : ℝ) - 1) ^ 2 ≤ μ ∧ μ ≤ 16 / (((n : ℝ) - 1) * ((n : ℝ) - 7)) := by
  have hden : 2 + μ * ((n : ℝ) - 1) ≠ 0 := (denom_pos_of_two_le (by omega) hμ).ne'
  rw [isSpectrallyLinearlyStable_centralLinearizationMatrix_iff_forall_modes (by omega)]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · exact (modeCharPoly_fundamental_allRootsPurelyImaginary_iff (by omega) hr hμ hrel
        (j := ⟨1, by omega⟩) (Or.inl rfl)).mp (hall ⟨1, by omega⟩)
    · exact (all_intermediate_modes_stable_odd_iff hn hodd hr hμ hrel).mp
        (fun j _ _ ↦ hall j)
  · rintro ⟨hlow, hhigh⟩ j
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]
      exact modeCharPoly_zero_allRootsPurelyImaginary (by omega) hr hden hrel
    · by_cases hjf : j.val = 1 ∨ j.val = n - 1
      · exact (modeCharPoly_fundamental_allRootsPurelyImaginary_iff (by omega) hr hμ hrel
          hjf).mpr hlow
      · exact (all_intermediate_modes_stable_odd_iff hn hodd hr hμ hrel).mpr hhigh j
          (by omega) (by omega)

/-- Complete linear stability classification for the regular $n$-ring with a central mass
(`\label{th: main}`, `main.tex:986-997`) over `0 < μ ≤ 1`. -/
theorem central_mass_stability_classification {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : 0 < r)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    (n = 2 → ¬ IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n)) ∧
    (n = 3 → (IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔ μ = 1)) ∧
    (4 ≤ n ∧ n ≤ 9 → (IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔
      4 / ((n : ℝ) - 1) ^ 2 ≤ μ ∧ μ ≤ 1)) ∧
    (10 ≤ n ∧ Even n → (IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔
      4 / ((n : ℝ) - 1) ^ 2 ≤ μ ∧ μ ≤ 16 / ((n : ℝ) ^ 2 - 8 * n + 8))) ∧
    (11 ≤ n ∧ Odd n → (IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔
      4 / ((n : ℝ) - 1) ^ 2 ≤ μ ∧ μ ≤ 16 / (((n : ℝ) - 1) * ((n : ℝ) - 7)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact central_mass_unstable_two hr.ne' hμ0 (by norm_num at hrel; exact hrel)
  · rintro rfl
    exact central_mass_three_stable_unit_iff hr.ne' hμ0 hμ1 (by norm_num at hrel; exact hrel)
  · rintro ⟨hn4, hn9⟩
    rw [central_mass_stable_four_to_nine_iff hn4 hn9 hr.ne' hμ0 hμ1 hrel]
    exact ⟨fun h ↦ ⟨h, hμ1⟩, fun h ↦ h.1⟩
  · rintro ⟨hn10, heven⟩; exact central_mass_stable_even_ge_ten_iff hn10 heven hr.ne' hμ0 hrel
  · rintro ⟨hn11, hodd⟩; exact central_mass_stable_odd_ge_eleven_iff hn11 hodd hr.ne' hμ0 hrel

/-- Complete linear stability classification (`\label{th: main}`, `main.tex:986-997`) restricted
to `0 < μ < 1`, matching `μ ∈ [4/(n-1)^2, 1)` in `main.tex:993`. -/
theorem central_mass_stability_classification_lt_one {n : ℕ} (hn : 2 ≤ n) {r ω μ : ℝ} (hr : 0 < r)
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hrel : r ^ 2 * ω ^ 2 = 1 + μ * ((n : ℝ) - 1) / 2) :
    (n = 2 → ¬ IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n)) ∧
    (n = 3 → ¬ IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n)) ∧
    (4 ≤ n ∧ n ≤ 9 → (IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔
      4 / ((n : ℝ) - 1) ^ 2 ≤ μ ∧ μ < 1)) ∧
    (10 ≤ n ∧ Even n → (IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔
      4 / ((n : ℝ) - 1) ^ 2 ≤ μ ∧ μ ≤ 16 / ((n : ℝ) ^ 2 - 8 * n + 8))) ∧
    (11 ≤ n ∧ Odd n → (IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ n) ↔
      4 / ((n : ℝ) - 1) ^ 2 ≤ μ ∧ μ ≤ 16 / (((n : ℝ) - 1) * ((n : ℝ) - 7)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact central_mass_unstable_two hr.ne' hμ0 (by norm_num at hrel; exact hrel)
  · rintro rfl
    rw [central_mass_three_stable_iff hr.ne' hμ0 (by norm_num at hrel; exact hrel)]
    linarith
  · rintro ⟨hn4, hn9⟩
    exact central_mass_stable_four_to_nine_lt_one_iff hn4 hn9 hr.ne' hμ0 hμ1 hrel
  · rintro ⟨hn10, heven⟩; exact central_mass_stable_even_ge_ten_iff hn10 heven hr.ne' hμ0 hrel
  · rintro ⟨hn11, hodd⟩; exact central_mass_stable_odd_ge_eleven_iff hn11 hodd hr.ne' hμ0 hrel

/-! ### Concrete joint-satisfiability witnesses across all regimes -/

/-- Joint witness (`n = 2`, `r = 1`, `μ = 1 / 2`, `ω = Real.sqrt (5 / 4)`): the regular 2-ring
solves the logarithmic 3-body equations and is linearly unstable. -/
theorem witness_central_ring_two_unstable :
    ∃ r ω μ : ℝ, 0 < r ∧ 0 < μ ∧ μ < 1 ∧
      IsLogNBodySolution 2 μ (ngonRelativeEquilibrium r ω 2) ∧
      ¬ IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ 2) := by
  have hsq : Real.sqrt (5 / 4) ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
  refine ⟨1, Real.sqrt (5 / 4), 1 / 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isLogNBodySolution_ngonRelativeEquilibrium_iff (by decide) (by norm_num)]
    nlinarith
  · exact central_mass_unstable_two (by norm_num) (by norm_num) (by nlinarith)

/-- Joint witness (`n = 3`, `r = 1`, `μ = 1`, `ω = Real.sqrt 2`): the equilateral triangle with
equal central mass solves the logarithmic 4-body equations and is linearly stable. -/
theorem witness_central_ring_three_stable :
    ∃ r ω μ : ℝ, 0 < r ∧ 0 < μ ∧ μ ≤ 1 ∧
      IsLogNBodySolution 3 μ (ngonRelativeEquilibrium r ω 3) ∧
      IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ 3) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨1, Real.sqrt 2, 1, by norm_num, by norm_num, le_rfl, ?_, ?_⟩
  · rw [isLogNBodySolution_ngonRelativeEquilibrium_iff (by decide) (by norm_num)]
    nlinarith
  · exact (central_mass_three_stable_iff (by norm_num) (by norm_num) (by nlinarith)).mpr le_rfl

/-- Joint witness (`n = 4`, `r = 1`, `μ = 1 / 2`, `ω = Real.sqrt (7 / 4)`): the regular square
with central mass solves the logarithmic 5-body equations and is linearly stable. -/
theorem witness_central_ring_four_stable :
    ∃ r ω μ : ℝ, 0 < r ∧ 0 < μ ∧ μ < 1 ∧
      IsLogNBodySolution 4 μ (ngonRelativeEquilibrium r ω 4) ∧
      IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ 4) := by
  have hsq : Real.sqrt (7 / 4) ^ 2 = 7 / 4 := Real.sq_sqrt (by norm_num)
  refine ⟨1, Real.sqrt (7 / 4), 1 / 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isLogNBodySolution_ngonRelativeEquilibrium_iff (by decide) (by norm_num)]
    nlinarith
  · exact (central_mass_stable_four_to_nine_iff (by decide) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by nlinarith)).mpr (by norm_num)

/-- Joint witness (`n = 10`, `r = 1`, `μ = 1 / 4`, `ω = Real.sqrt (17 / 8)`): the regular 10-gon
with central mass solves the logarithmic 11-body equations and is linearly stable. -/
theorem witness_central_ring_ten_stable :
    ∃ r ω μ : ℝ, 0 < r ∧ 0 < μ ∧ μ < 1 ∧
      IsLogNBodySolution 10 μ (ngonRelativeEquilibrium r ω 10) ∧
      IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ 10) := by
  have hsq : Real.sqrt (17 / 8) ^ 2 = 17 / 8 := Real.sq_sqrt (by norm_num)
  refine ⟨1, Real.sqrt (17 / 8), 1 / 4, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isLogNBodySolution_ngonRelativeEquilibrium_iff (by decide) (by norm_num)]
    nlinarith
  · exact (central_mass_stable_even_ge_ten_iff (by decide) (by decide) (by norm_num)
      (by norm_num) (by nlinarith)).mpr (by norm_num)

/-- Joint witness (`n = 11`, `r = 1`, `μ = 1 / 5`, `ω = Real.sqrt 2`): the regular 11-gon with
central mass solves the logarithmic 12-body equations and is linearly stable. -/
theorem witness_central_ring_eleven_stable :
    ∃ r ω μ : ℝ, 0 < r ∧ 0 < μ ∧ μ < 1 ∧
      IsLogNBodySolution 11 μ (ngonRelativeEquilibrium r ω 11) ∧
      IsSpectrallyLinearlyStable (centralLinearizationMatrix r ω μ 11) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨1, Real.sqrt 2, 1 / 5, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isLogNBodySolution_ngonRelativeEquilibrium_iff (by decide) (by norm_num)]
    nlinarith
  · exact (central_mass_stable_odd_ge_eleven_iff (by decide) (by decide) (by norm_num)
      (by norm_num) (by nlinarith)).mpr (by norm_num)

end

end Papers.arxiv_2404_17899
