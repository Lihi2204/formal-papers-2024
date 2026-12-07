module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Monteverdi, Elizabeth
   Winstanley, "Some addition theorems for spin-weighted spherical harmonics", arXiv:2410.23201
   (v2), https://arxiv.org/abs/2410.23201v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23201.RaisingLowering
public import Papers.arxiv_2410_23201.WignerAddition

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formalization Notes Counterexamples for `arXiv:2410.23201v2`

Formalizes explicit counterexamples on genuine `swsh` and `eulerAngles` carriers refuting the
sign and phase discrepancies in `swsh.tex` (`arXiv:2410.23201v2`),
under standard Lean axioms. Every counterexample states the standing quantum-number admissibility
and regular spherical-coordinate assumptions explicitly, including `sin θ ≠ 0`, `sin θ' ≠ 0`, and
`sin (φ - φ') ≠ 0` so the Euler-angle identities (`\label{eq:alpha}`–`\label{eq:gamma}`,
eqs. `(3.7a)`–`(3.7c)`) hold verbatim.

## Main declarations

* `Papers.arxiv_2410_23201.erratum_eq_swshaddition_counterexample`
* `Papers.arxiv_2410_23201.erratum_eq_addition1_counterexample`
* `Papers.arxiv_2410_23201.erratum_eq_addition2_counterexample`
* `Papers.arxiv_2410_23201.erratum_eq_addition3_counterexample`
* `Papers.arxiv_2410_23201.erratum_eq_addition4_counterexample`
* `Papers.arxiv_2410_23201.erratum_eq_addition5_counterexample`
* `Papers.arxiv_2410_23201.erratum_eq_de_counterexample`
* `Papers.arxiv_2410_23201.erratum_eq_coincidence5_sin_counterexample`
* `Papers.arxiv_2410_23201.erratum_eq_coincidence5_cos_counterexample`
* `Papers.arxiv_2410_23201.erratum_eq_spin5_counterexample`

## Source correspondence

* `swsh.tex` (`arXiv:2410.23201v2`):
  - Section III, Proposition 6 (`\label{thm:addition}`, eq. `(3.8)`):
    `erratum_eq_swshaddition_counterexample`.
  - Section IV, Proposition 9 (`\label{results}`, `\label{eq:addition1}`–`\label{eq:addition5}`,
    eqs. `(4.1a)`–`(4.1e)`): `erratum_eq_addition1_counterexample` through
    `erratum_eq_addition5_counterexample`.
  - Section IV, Remark (`\label{eq:de}`, eq. `(4.2)`): `erratum_eq_de_counterexample`.
  - Section IV, Corollary 10 (`\label{coincidence}`, eq. `(4.3e)`):
    `erratum_eq_coincidence5_sin_counterexample`, `erratum_eq_coincidence5_cos_counterexample`.
  - Section IV, Corollary 11 (`\label{QFTresults}`, eq. `(4.4e)`):
    `erratum_eq_spin5_counterexample`.

## Formalization Notes

* Each theorem in this module refutes one of the printed formulas listed in
  `README.md#formalization-notes` on an
  admissible integer-spin configuration with regular spherical coordinates; the sharp repaired
  theorems are proved in `WignerAddition.lean`, `RaisingLowering.lean`, `AdditionTheorems.lean`,
  and `CoincidenceTheorems.lean`.
-/

noncomputable section

open scoped Real

namespace Papers.arxiv_2410_23201

public section

-- ## Admissibility and elementary `ℓ = 1` evaluations

private lemma admissible_one_zero : SpinHalfInt.Admissible 1 0 := by
  rw [SpinHalfInt.admissible_iff]; exact ⟨by decide, by simp, by decide, by decide⟩

private lemma admissible_one_one : SpinHalfInt.Admissible 1 1 := by
  rw [SpinHalfInt.admissible_iff]; exact ⟨by decide, by simp, by decide, by decide⟩

private lemma admissible_one_neg_one : SpinHalfInt.Admissible 1 (-1) := admissible_one_one.neg

private lemma negOnePow_one : negOnePow 1 = -1 := by
  have h := negOnePow_add_one 0; rwa [zero_add, negOnePow_zero] at h

private lemma negOnePow_neg_one : negOnePow (-1) = -1 := by
  have h := negOnePow_neg_mul_self 1; rw [negOnePow_one] at h; linear_combination -h

private lemma c1_real_ne_zero :
    (Real.sqrt ((2 * (1 : ℝ) + 1) / (4 * Real.pi)) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))

private lemma sqrt2_div_two_sq_complex :
    (Real.sqrt 2 : ℂ) / 2 * ((Real.sqrt 2 : ℂ) / 2) = 1 / 2 := by
  rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma three_div_eight_pi_ne_neg :
    (((3 : ℝ) / (8 * Real.pi) : ℝ) : ℂ) ≠ -(((3 : ℝ) / (8 * Real.pi) : ℝ) : ℂ) := by
  intro h
  have hR : (3 : ℝ) / (8 * Real.pi) = -(3 / (8 * Real.pi)) :=
    Complex.ofReal_injective (by simpa using h)
  have hpos : (0 : ℝ) < 3 / (8 * Real.pi) := by positivity
  linarith

private lemma sin_eq_two_sin_cos_half (β : ℝ) :
    Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
  have h := Real.sin_two_mul (β / 2); rwa [show 2 * (β / 2) = β by ring] at h

private lemma wignerSmallD_one_neg_one_zero (β : ℝ) :
    wignerSmallD 1 (-1) 0 β = Real.sqrt 2 / 2 * Real.sin β := by
  have hadm : SpinHalfInt.Admissible 1 (-1) ∧ SpinHalfInt.Admissible 1 0 :=
    ⟨admissible_one_neg_one, admissible_one_zero⟩
  rw [wignerSmallD_def, ite_eq_left_iff.mpr (fun h ↦ absurd hadm h)]; dsimp only
  rw [show ((1 : SpinHalfInt) + -1).natPart = 0 from rfl,
    show ((1 : SpinHalfInt) - -1).natPart = 2 from rfl,
    show ((1 : SpinHalfInt) + 0).natPart = 1 from rfl,
    show ((1 : SpinHalfInt) - 0).natPart = 1 from rfl, Finset.sum_range_one]
  simp only [Nat.zero_le, and_self, ↓reduceIte, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul, add_zero, zero_add,
    pow_zero, div_one, pow_one, Nat.sub_zero]
  rw [sin_eq_two_sin_cos_half β]; ring

private lemma wignerSmallD_one_zero_neg_one (β : ℝ) :
    wignerSmallD 1 0 (-1) β = -(Real.sqrt 2 / 2) * Real.sin β := by
  have hadm : SpinHalfInt.Admissible 1 0 ∧ SpinHalfInt.Admissible 1 (-1) :=
    ⟨admissible_one_zero, admissible_one_neg_one⟩
  rw [wignerSmallD_def, ite_eq_left_iff.mpr (fun h ↦ absurd hadm h)]; dsimp only
  rw [show ((1 : SpinHalfInt) + 0).natPart = 1 from rfl,
    show ((1 : SpinHalfInt) - 0).natPart = 1 from rfl,
    show ((1 : SpinHalfInt) + -1).natPart = 0 from rfl,
    show ((1 : SpinHalfInt) - -1).natPart = 2 from rfl,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.one_le_ofNat, and_self, ↓reduceIte, Nat.sub_zero, add_zero, zero_add,
    pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, mul_one, one_mul, nonpos_iff_eq_zero, one_ne_zero, false_and, neg_mul]
  rw [sin_eq_two_sin_cos_half β]; ring

private lemma wignerSmallD_one_zero_one (β : ℝ) :
    wignerSmallD 1 0 1 β = Real.sqrt 2 / 2 * Real.sin β := by
  have h := wignerSmallD_neg admissible_one_zero admissible_one_neg_one β
  rw [neg_zero, neg_neg, show ((0 : SpinHalfInt) - -1).intPart = 1 from rfl, zpow_one,
    wignerSmallD_one_zero_neg_one] at h
  linarith

private lemma wignerSmallD_one_zero_zero (β : ℝ) :
    wignerSmallD 1 0 0 β = Real.cos β := by
  have hadm : SpinHalfInt.Admissible 1 0 ∧ SpinHalfInt.Admissible 1 0 :=
    ⟨admissible_one_zero, admissible_one_zero⟩
  rw [wignerSmallD_def, ite_eq_left_iff.mpr (fun h ↦ absurd hadm h)]; dsimp only
  rw [show ((1 : SpinHalfInt) + 0).natPart = 1 from rfl,
    show ((1 : SpinHalfInt) - 0).natPart = 1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_le, le_refl, and_self, ↓reduceIte, Nat.sub_zero, Nat.sub_self, add_zero,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, Real.sqrt_one, one_mul,
    pow_one, pow_zero, div_one, neg_mul]
  have hcos : Real.cos β = Real.cos (β / 2) ^ 2 - Real.sin (β / 2) ^ 2 := by
    have h := Real.cos_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h; linarith [Real.sin_sq_add_cos_sq (β / 2)]
  rw [hcos, show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num]; ring

private lemma swsh_zero_one_neg_one (β γ : ℝ) :
    swsh 0 1 (-1) β γ =
      (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (-Complex.I * γ) * ((Real.sqrt 2 / 2 * Real.sin β : ℝ) : ℂ) := by
  rw [swsh_eq_mul_wignerSmallD, negOnePow_zero, one_mul, neg_zero,
    wignerSmallD_one_neg_one_zero, show (-1 : SpinHalfInt) = -(1 : SpinHalfInt) from rfl,
    SpinHalfInt.coe_neg, SpinHalfInt.coe_one, Complex.ofReal_neg, Complex.ofReal_one]
  ring

private lemma swsh_one_one_zero (β γ : ℝ) :
    swsh 1 1 0 β γ =
      (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt 2 / 2 * Real.sin β : ℝ) : ℂ) := by
  rw [swsh_eq_mul_wignerSmallD, negOnePow_one, SpinHalfInt.coe_zero,
    wignerSmallD_one_zero_neg_one]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_mul, Complex.ofReal_neg]; ring

private lemma swsh_neg_one_one_zero (β γ : ℝ) :
    swsh (-1) 1 0 β γ =
      -(Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt 2 / 2 * Real.sin β : ℝ) : ℂ) := by
  rw [swsh_eq_mul_wignerSmallD, negOnePow_neg_one, SpinHalfInt.coe_zero, neg_neg,
    wignerSmallD_one_zero_one]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.ofReal_mul]; ring

private lemma swsh_zero_one_zero (β γ : ℝ) :
    swsh 0 1 0 β γ =
      (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (Real.cos β : ℂ) := by
  rw [swsh_eq_mul_wignerSmallD, negOnePow_zero, one_mul, neg_zero, SpinHalfInt.coe_zero,
    wignerSmallD_one_zero_zero]
  simp

-- ## Coordinate checks and Euler-angle evaluation at `(π/4, π/2, π/4, 0)`

private lemma pi_div_four_mem_Ioo : Real.pi / 4 ∈ Set.Ioo 0 Real.pi :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

private lemma pi_div_two_mem_Ioo : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

private lemma pi_div_two_mem_Ico : Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

private lemma zero_mem_Ico_two_pi : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨le_rfl, by positivity⟩

private lemma sin_pi_div_four_ne_zero : Real.sin (Real.pi / 4) ≠ 0 := by
  rw [Real.sin_pi_div_four]; positivity

private lemma cos_pi_div_four_ne_zero : Real.cos (Real.pi / 4) ≠ 0 := by
  rw [Real.cos_pi_div_four]; positivity

private lemma sin_pi_div_two_ne_zero : Real.sin (Real.pi / 2) ≠ 0 := by
  rw [Real.sin_pi_div_two]; norm_num

private lemma sin_pi_div_two_sub_zero_ne_zero : Real.sin (Real.pi / 2 - 0) ≠ 0 := by
  rw [sub_zero]; exact sin_pi_div_two_ne_zero

private lemma cos_beta_p0 :
    Real.cos (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.1 = 1 / 2 := by
  rw [cos_eulerAngles_beta, sub_zero, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Real.cos_pi_div_two]
  ring_nf; norm_num

private lemma sin_beta_ne_zero_p0 :
    Real.sin (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.1 ≠ 0 := by
  intro h
  have h1 := Real.sin_sq_add_cos_sq (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.1
  rw [h, cos_beta_p0] at h1; norm_num at h1

private lemma c1_sq_sin_beta_p0_ne_zero :
    (Real.sqrt ((2 * (1 : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
      ((Real.sqrt ((2 * (1 : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt 2 / 2 *
          Real.sin (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.1 : ℝ) : ℂ)) ≠
      0 := by
  intro h0
  rcases mul_eq_zero.mp h0 with hc | hrest
  · exact c1_real_ne_zero hc
  · rcases mul_eq_zero.mp hrest with hc | hsin0
    · exact c1_real_ne_zero hc
    · rw [Complex.ofReal_eq_zero] at hsin0
      rcases mul_eq_zero.mp hsin0 with hsq | hsin
      · exact Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2) (by linarith)
      · exact sin_beta_ne_zero_p0 hsin

private lemma swsh_zero_one_neg_one_p0_ne_zero :
    (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
      swsh 0 1 (-1) (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.1
        (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.2 ≠ 0 := by
  rw [swsh_zero_one_neg_one, SpinHalfInt.coe_one]
  intro h0
  rcases mul_eq_zero.mp h0 with hc | hrest
  · exact c1_real_ne_zero hc
  · rcases mul_eq_zero.mp hrest with hce | hsin0
    · rcases mul_eq_zero.mp hce with hc | hexp
      · exact c1_real_ne_zero hc
      · exact Complex.exp_ne_zero _ hexp
    · exact c1_sq_sin_beta_p0_ne_zero (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ hsin0))

private lemma cos_alpha_ne_zero_p0 :
    Real.cos (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).1 ≠ 0 := by
  have hcot := cot_eulerAngles_alpha sin_pi_div_four_ne_zero sin_pi_div_four_ne_zero
    sin_pi_div_two_sub_zero_ne_zero
  rw [Real.cot_eq_cos_div_sin] at hcot
  intro hc
  rw [hc, zero_div] at hcot
  have hcot2 : Real.cot (Real.pi / 2 - 0) = 0 := by
    rw [sub_zero, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  have hcot1 : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  rw [hcot2, mul_zero, zero_sub, hcot1, one_mul, Real.sin_pi_div_four, sub_zero,
    Real.sin_pi_div_two, inv_one, mul_one] at hcot
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

private lemma gamma_eq_alpha_add_pi_p0 :
    (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.2 =
      (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).1 + Real.pi := by
  set H : Matrix (Fin 2) (Fin 2) ℂ :=
    (relRot (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0 : Matrix (Fin 2) (Fin 2) ℂ)
  have hsc1 : (Real.cos (Real.pi / 8) : ℂ) ^ 2 + (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 8)
  have hsc_diff : (Real.cos (Real.pi / 8) : ℂ) ^ 2 - (Real.sin (Real.pi / 8) : ℂ) ^ 2 =
      (Real.sqrt 2 : ℂ) / 2 := by
    have h2 : Real.cos (Real.pi / 4) =
        Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi / 8)
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
    rw [Real.cos_pi_div_four] at h2; exact_mod_cast h2.symm
  have h2sc : 2 * (Real.sin (Real.pi / 8) : ℂ) * (Real.cos (Real.pi / 8) : ℂ) =
      (Real.sqrt 2 : ℂ) / 2 := by
    have h := Real.sin_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
    exact_mod_cast h.symm
  have hexp_p : Complex.exp (((Real.pi : ℂ) / 2 - 0) / 2 * Complex.I) =
      (Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I := by
    rw [sub_zero, show (Real.pi : ℂ) / 2 / 2 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hexp_m : Complex.exp (-(((Real.pi : ℂ) / 2 - 0) / 2 * Complex.I)) =
      (Real.sqrt 2 : ℂ) / 2 - (Real.sqrt 2 : ℂ) / 2 * Complex.I := by
    rw [← neg_mul, sub_zero,
      show -((Real.pi : ℂ) / 2 / 2) = ((-(Real.pi / 4) : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have h00_val : H 0 0 = (Real.sqrt 2 : ℂ) / 2 + (1 / 2 : ℂ) * Complex.I := by
    dsimp only [H]; rw [relRot_def]
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_rotY_apply_zero_zero,
      coe_rotY_apply_zero_one, coe_rotY_apply_one_zero, coe_rotZ_apply_zero_zero,
      coe_rotZ_apply_zero_one, coe_rotZ_apply_one_zero, coe_rotZ_apply_one_one,
      mul_zero, add_zero, zero_add]
    push_cast; simp only [neg_div, Complex.cos_neg, Complex.sin_neg, neg_neg]
    rw [show (Real.pi : ℂ) / 4 / 2 = ((Real.pi / 8 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hexp_p, hexp_m]
    linear_combination (Real.sqrt 2 : ℂ) / 2 * hsc1 +
      (Real.sqrt 2 : ℂ) / 2 * Complex.I * hsc_diff + Complex.I * sqrt2_div_two_sq_complex
  have h01_val : -(H 0 1) = (1 / 2 : ℂ) * Complex.I := by
    dsimp only [H]; rw [relRot_def]
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_rotY_apply_zero_zero,
      coe_rotY_apply_zero_one, coe_rotY_apply_one_one, coe_rotZ_apply_zero_zero,
      coe_rotZ_apply_zero_one, coe_rotZ_apply_one_zero, coe_rotZ_apply_one_one,
      mul_zero, add_zero, zero_add]
    push_cast; simp only [neg_div, Complex.cos_neg, Complex.sin_neg, neg_neg]
    rw [show (Real.pi : ℂ) / 4 / 2 = ((Real.pi / 8 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hexp_p, hexp_m]
    linear_combination (Real.sqrt 2 : ℂ) / 2 * Complex.I * h2sc +
      Complex.I * sqrt2_div_two_sq_complex
  have h00_ne : H 0 0 ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; rw [h00_val] at him; simp at him
  have h01_ne : H 0 1 ≠ 0 := fun h ↦ by
    have hn : -(H 0 1) = 0 := by rw [h, neg_zero]
    rw [h01_val] at hn; have him := congrArg Complex.im hn; simp at him
  have harg2 : Complex.arg (-(H 0 1)) = Real.pi / 2 := by
    rw [h01_val, Complex.arg_eq_pi_div_two_iff]; norm_num
  rw [eulerAngles_def]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01_ne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h00_ne)]
  dsimp only; rw [harg2]; ring

-- ## Direct `ℓ = 1` two-point and coincidence sum lemmas

private lemma swsh_deriv_theta_one_one (m : SpinHalfInt) (hm : SpinHalfInt.Admissible 1 m)
    (θ φ : ℝ) :
    deriv (fun t ↦ swsh 1 1 m t φ) θ = (Real.sqrt 2 / 2 : ℂ) * swsh 0 1 m θ φ := by
  rw [deriv_theta_swsh_eq_ladder admissible_one_one hm θ φ]
  simp only [SpinHalfInt.coe_one, sub_self, zero_mul, Real.sqrt_zero, Complex.ofReal_zero,
    zero_sub]
  rw [show (1 + 1 : ℝ) * (0 + 1) = 2 by norm_num]; ring

private lemma swsh_deriv_star_theta_one_one (m : SpinHalfInt) (hm : SpinHalfInt.Admissible 1 m)
    (θ φ : ℝ) :
    deriv (fun t ↦ star (swsh 1 1 m t φ)) θ =
      (Real.sqrt 2 / 2 : ℂ) * star (swsh 0 1 m θ φ) := by
  rw [deriv_star_swsh_theta, swsh_deriv_theta_one_one m hm θ φ, star_mul']
  have hc : star ((Real.sqrt 2 : ℂ) / 2) = (Real.sqrt 2 : ℂ) / 2 := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_div, Complex.star_def, Complex.conj_ofReal]
  rw [hc, mul_comm]

private lemma swsh_mul_one_one (m : SpinHalfInt) (hm : SpinHalfInt.Admissible 1 m) (θ φ : ℝ) :
    (m : ℂ) * swsh 1 1 m θ φ =
      (Real.sqrt 2 / 2 : ℂ) * (Real.sin θ : ℂ) * swsh 0 1 m θ φ -
        (Real.cos θ : ℂ) * swsh 1 1 m θ φ := by
  rw [mul_swsh_eq_ladder admissible_one_one hm θ φ]
  simp only [SpinHalfInt.coe_one, sub_self, zero_mul, Real.sqrt_zero, Complex.ofReal_zero,
    zero_add, Complex.ofReal_one]
  rw [show (1 + 1 : ℝ) * 1 = 2 by norm_num]; ring

private lemma swsh_star_mul_one_one (m : SpinHalfInt) (hm : SpinHalfInt.Admissible 1 m)
    (θ φ : ℝ) :
    (m : ℂ) * star (swsh 1 1 m θ φ) =
      (Real.sqrt 2 / 2 : ℂ) * (Real.sin θ : ℂ) * star (swsh 0 1 m θ φ) -
        (Real.cos θ : ℂ) * star (swsh 1 1 m θ φ) := by
  have h := congrArg star (swsh_mul_one_one m hm θ φ)
  simp only [star_mul', star_sub, Complex.star_def, Complex.conj_ofReal, map_div₀, map_ofNat] at h
  exact h

private lemma swsh_deriv_theta_zero_one (m : SpinHalfInt) (hm : SpinHalfInt.Admissible 1 m)
    (θ φ : ℝ) :
    deriv (fun t ↦ swsh 0 1 m t φ) θ =
      -(Real.sqrt 2 / 2 : ℂ) * (swsh 1 1 m θ φ - swsh (-1) 1 m θ φ) := by
  rw [deriv_theta_swsh_eq_ladder admissible_one_zero hm θ φ]
  simp only [SpinHalfInt.coe_one, SpinHalfInt.coe_zero, sub_zero, zero_add, add_zero, zero_sub]
  rw [show (1 : ℝ) * (1 + 1) = 2 by norm_num]; ring

private lemma swsh_addition_zero_one (θ φ θ' φ' : ℝ) :
    ∑ m ∈ azimRange 1, swsh 0 1 m θ φ * star (swsh 1 1 m θ' φ') =
      -((Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          swsh 0 1 (-1) (eulerAngles θ φ θ' φ').2.1 (eulerAngles θ φ θ' φ').2.2) := by
  have h := swsh_addition_theorem admissible_one_zero admissible_one_one θ φ θ' φ'
  dsimp only at h; rw [negOnePow_one, SpinHalfInt.coe_zero] at h
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h
  linear_combination -h

private lemma swsh_addition_zero_zero (θ φ θ' φ' : ℝ) :
    ∑ m ∈ azimRange 1, swsh 0 1 m θ φ * star (swsh 0 1 m θ' φ') =
      (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        swsh 0 1 0 (eulerAngles θ φ θ' φ').2.1 (eulerAngles θ φ θ' φ').2.2 := by
  have h := swsh_addition_theorem admissible_one_zero admissible_one_zero θ φ θ' φ'
  dsimp only at h; rw [negOnePow_zero, one_mul, SpinHalfInt.coe_zero, neg_zero] at h
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h; exact h

private lemma swsh_addition_one_zero (θ φ θ' φ' : ℝ) :
    ∑ m ∈ azimRange 1, swsh 1 1 m θ φ * star (swsh 0 1 m θ' φ') =
      (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (-Complex.I * ((1 : SpinHalfInt) : ℝ) * (eulerAngles θ φ θ' φ').1) *
        swsh 1 1 0 (eulerAngles θ φ θ' φ').2.1 (eulerAngles θ φ θ' φ').2.2 := by
  have h := swsh_addition_theorem admissible_one_one admissible_one_zero θ φ θ' φ'
  dsimp only at h; rw [negOnePow_zero, one_mul, neg_zero] at h; exact h

private lemma swsh_addition_neg_one_zero (θ φ θ' φ' : ℝ) :
    ∑ m ∈ azimRange 1, swsh (-1) 1 m θ φ * star (swsh 0 1 m θ' φ') =
      (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (-Complex.I * ((-1 : SpinHalfInt) : ℝ) * (eulerAngles θ φ θ' φ').1) *
        swsh (-1) 1 0 (eulerAngles θ φ θ' φ').2.1 (eulerAngles θ φ θ' φ').2.2 := by
  have h := swsh_addition_theorem admissible_one_neg_one admissible_one_zero θ φ θ' φ'
  dsimp only at h; rw [negOnePow_zero, one_mul, neg_zero] at h; exact h

private lemma swsh_addition_one_one (θ φ θ' φ' : ℝ) :
    ∑ m ∈ azimRange 1, swsh 1 1 m θ φ * star (swsh 1 1 m θ' φ') =
      -((Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          Complex.exp (-Complex.I * ((1 : SpinHalfInt) : ℝ) * (eulerAngles θ φ θ' φ').1) *
          swsh 1 1 (-1) (eulerAngles θ φ θ' φ').2.1 (eulerAngles θ φ θ' φ').2.2) := by
  have h := swsh_addition_theorem admissible_one_one admissible_one_one θ φ θ' φ'
  dsimp only at h; rw [negOnePow_one] at h; linear_combination -h

private lemma coincidence_sum_one_one_pi_div_two :
    ∑ m ∈ azimRange 1,
        (m : ℂ) * deriv (fun t ↦ swsh 1 1 m t 0) (Real.pi / 2) *
          star (swsh 1 1 m (Real.pi / 2) 0) =
      (((3 : ℝ) / (8 * Real.pi) : ℝ) : ℂ) := by
  have hterm : ∀ m ∈ azimRange 1,
      (m : ℂ) * deriv (fun t ↦ swsh 1 1 m t 0) (Real.pi / 2) *
          star (swsh 1 1 m (Real.pi / 2) 0) =
        (1 / 2 : ℂ) * (swsh 0 1 m (Real.pi / 2) 0 * star (swsh 0 1 m (Real.pi / 2) 0)) := by
    intro m hm
    have hadm := (mem_azimRange_iff admissible_one_zero.nonneg).mp hm
    have hmul := swsh_star_mul_one_one m hadm (Real.pi / 2) 0
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two, Complex.ofReal_one, Complex.ofReal_zero,
      mul_one, zero_mul, sub_zero] at hmul
    rw [swsh_deriv_theta_one_one m hadm (Real.pi / 2) 0]
    linear_combination (swsh 0 1 m (Real.pi / 2) 0 * (Real.sqrt 2 / 2 : ℂ)) * hmul +
      swsh 0 1 m (Real.pi / 2) 0 * star (swsh 0 1 m (Real.pi / 2) 0) *
        sqrt2_div_two_sq_complex
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    swsh_coincidence_sum admissible_one_zero admissible_one_zero (Real.pi / 2) 0,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), SpinHalfInt.coe_one]
  push_cast; ring

-- ## Standing-assumption proofs at `ℓ = 1`, `(π/4, π/2, π/4, 0)`

private lemma twoPoint_standing_zero_one :
    SpinHalfInt.Admissible 1 0 ∧ SpinHalfInt.Admissible 1 1 ∧ (0 : SpinHalfInt) < 1 ∧
      (1 : SpinHalfInt).IsInt ∧ (0 : SpinHalfInt).IsInt ∧ SpinHalfInt.IsInt (0 - 1) ∧
      Real.pi / 4 ∈ Set.Ioo 0 Real.pi ∧ Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin (Real.pi / 4) ≠ 0 ∧
      Real.sin (Real.pi / 2 - 0) ≠ 0 :=
  ⟨admissible_one_zero, admissible_one_one, by decide, SpinHalfInt.isInt_one,
    SpinHalfInt.isInt_zero, SpinHalfInt.isInt_sub SpinHalfInt.isInt_zero SpinHalfInt.isInt_one,
    pi_div_four_mem_Ioo, pi_div_two_mem_Ico, zero_mem_Ico_two_pi, sin_pi_div_four_ne_zero,
    sin_pi_div_two_sub_zero_ne_zero⟩

private lemma twoPoint_standing_one_one :
    SpinHalfInt.Admissible 1 1 ∧ (0 : SpinHalfInt) < 1 ∧ (1 : SpinHalfInt).IsInt ∧
      Real.pi / 4 ∈ Set.Ioo 0 Real.pi ∧ Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin (Real.pi / 4) ≠ 0 ∧
      Real.sin (Real.pi / 2 - 0) ≠ 0 :=
  ⟨admissible_one_one, by decide, SpinHalfInt.isInt_one,
    pi_div_four_mem_Ioo, pi_div_two_mem_Ico, zero_mem_Ico_two_pi, sin_pi_div_four_ne_zero,
    sin_pi_div_two_sub_zero_ne_zero⟩

-- ## Source Discrepancy Counterexamples

/-- Counterexample showing that the two-point spin-weighted spherical harmonic addition formula
with phase `(-1)^s` on the left-hand side (rather than `(-1)^{s'}`) fails at `ℓ = 1`, `s = 0`,
`s' = 1`, `θ = π/4`, `φ = π/2`, `θ' = π/4`, `φ' = 0`. -/
theorem erratum_eq_swshaddition_counterexample :
    let (α, β, γ) := eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0
    SpinHalfInt.Admissible 1 0 ∧ SpinHalfInt.Admissible 1 1 ∧ (0 : SpinHalfInt) < 1 ∧
      (1 : SpinHalfInt).IsInt ∧ (0 : SpinHalfInt).IsInt ∧ SpinHalfInt.IsInt (0 - 1) ∧
      Real.pi / 4 ∈ Set.Ioo 0 Real.pi ∧ Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin (Real.pi / 4) ≠ 0 ∧
      Real.sin (Real.pi / 2 - 0) ≠ 0 ∧
      negOnePow 0 *
          ∑ m ∈ azimRange 1,
            swsh 0 1 m (Real.pi / 4) (Real.pi / 2) * star (swsh 1 1 m (Real.pi / 4) 0) ≠
        (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          Complex.exp (-Complex.I * ((0 : SpinHalfInt) : ℝ) * α) * swsh 0 1 (-1) β γ := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := twoPoint_standing_zero_one
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  rw [negOnePow_zero, one_mul, swsh_addition_zero_one, SpinHalfInt.coe_zero]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  intro heq
  apply swsh_zero_one_neg_one_p0_ne_zero
  linear_combination -heq / 2

/-- Counterexample showing that the single-$\partial_\theta$ two-point addition formula with
prefactor `+(1/2)` on the right-hand side (rather than `-(1/2)` with `(-1)^{s'}` on the left)
fails at `ℓ = 1`, `s = 1`, `s' = 1`, `θ = π/4`, `φ = π/2`, `θ' = π/4`, `φ' = 0`. -/
theorem erratum_eq_addition1_counterexample :
    SpinHalfInt.Admissible 1 1 ∧ (0 : SpinHalfInt) < 1 ∧ (1 : SpinHalfInt).IsInt ∧
      Real.pi / 4 ∈ Set.Ioo 0 Real.pi ∧ Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin (Real.pi / 4) ≠ 0 ∧
      Real.sin (Real.pi / 2 - 0) ≠ 0 ∧
      (let (α, β, γ) := eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0
      negOnePow 1 *
          ∑ m ∈ azimRange 1,
            deriv (fun t ↦ swsh 1 1 m t (Real.pi / 2)) (Real.pi / 4) *
              star (swsh 1 1 m (Real.pi / 4) 0) ≠
        (1 / 2 : ℂ) * (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          ((Real.sqrt ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1)) : ℂ) *
              Complex.exp (-Complex.I * ((1 + 1 : SpinHalfInt) : ℝ) * α) *
              swsh (1 + 1) 1 (-1) β γ -
            (Real.sqrt ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1)) : ℂ) *
              Complex.exp (-Complex.I * ((1 - 1 : SpinHalfInt) : ℝ) * α) *
              swsh (1 - 1) 1 (-1) β γ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := twoPoint_standing_one_one
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  dsimp only
  have hsum :
      ∑ m ∈ azimRange 1,
          deriv (fun t ↦ swsh 1 1 m t (Real.pi / 2)) (Real.pi / 4) *
            star (swsh 1 1 m (Real.pi / 4) 0) =
        (Real.sqrt 2 / 2 : ℂ) *
          ∑ m ∈ azimRange 1, swsh 0 1 m (Real.pi / 4) (Real.pi / 2) *
            star (swsh 1 1 m (Real.pi / 4) 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hadm := (mem_azimRange_iff admissible_one_zero.nonneg).mp hm
    rw [swsh_deriv_theta_one_one m hadm (Real.pi / 4) (Real.pi / 2)]; ring
  rw [hsum, swsh_addition_zero_one, negOnePow_one]
  intro heq
  simp only [SpinHalfInt.coe_one, SpinHalfInt.coe_zero, sub_self, mul_zero, zero_mul,
    Real.sqrt_zero, Complex.ofReal_zero, zero_sub, zero_add, Complex.exp_zero, mul_one] at heq
  rw [show (1 + 1 : ℝ) = 2 by norm_num] at heq
  have h0 : (Real.sqrt 2 : ℂ) *
      ((Real.sqrt ((2 + 1 : ℝ) / (4 * Real.pi)) : ℂ) *
        swsh 0 1 (-1) (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.1
          (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.2) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp h0 with hsq | hprod
  · rw [Complex.ofReal_eq_zero] at hsq; exact Real.sqrt_ne_zero'.mpr (by norm_num) hsq
  · rw [show (2 + 1 : ℝ) = 2 * ((1 : SpinHalfInt) : ℝ) + 1 by
      rw [SpinHalfInt.coe_one]; norm_num] at hprod
    exact swsh_zero_one_neg_one_p0_ne_zero hprod

/-- Counterexample showing that the linear-$m$ two-point addition formula with prefactor `-(1/2)`
and `+2 s ... cos θ` inside the bracket (rather than `+(1/2)` and `-2 s ... cos θ` with `(-1)^{s'}`
on the left) fails at `ℓ = 1`, `s = 1`, `s' = 1`, `θ = π/4`, `φ = π/2`, `θ' = π/4`, `φ' = 0`. -/
theorem erratum_eq_addition2_counterexample :
    SpinHalfInt.Admissible 1 1 ∧ (0 : SpinHalfInt) < 1 ∧ (1 : SpinHalfInt).IsInt ∧
      Real.pi / 4 ∈ Set.Ioo 0 Real.pi ∧ Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin (Real.pi / 4) ≠ 0 ∧
      Real.sin (Real.pi / 2 - 0) ≠ 0 ∧
      (let (α, β, γ) := eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0
      negOnePow 1 *
          ∑ m ∈ azimRange 1,
            (m : ℂ) * swsh 1 1 m (Real.pi / 4) (Real.pi / 2) *
              star (swsh 1 1 m (Real.pi / 4) 0) ≠
        -(1 / 2 : ℂ) * (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          ((Real.sqrt ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1)) : ℂ) *
              Complex.exp (-Complex.I * ((1 + 1 : SpinHalfInt) : ℝ) * α) *
              swsh (1 + 1) 1 (-1) β γ * (Real.sin (Real.pi / 4) : ℂ) +
            (Real.sqrt ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1)) : ℂ) *
              Complex.exp (-Complex.I * ((1 - 1 : SpinHalfInt) : ℝ) * α) *
              swsh (1 - 1) 1 (-1) β γ * (Real.sin (Real.pi / 4) : ℂ) +
            2 * ((1 : SpinHalfInt) : ℂ) *
              Complex.exp (-Complex.I * ((1 : SpinHalfInt) : ℝ) * α) *
              swsh 1 1 (-1) β γ * (Real.cos (Real.pi / 4) : ℂ))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := twoPoint_standing_one_one
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  dsimp only
  have hsum :
      ∑ m ∈ azimRange 1,
          (m : ℂ) * swsh 1 1 m (Real.pi / 4) (Real.pi / 2) *
            star (swsh 1 1 m (Real.pi / 4) 0) =
        (Real.sqrt 2 / 2 : ℂ) * (Real.sin (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1, swsh 0 1 m (Real.pi / 4) (Real.pi / 2) *
              star (swsh 1 1 m (Real.pi / 4) 0) -
          (Real.cos (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1, swsh 1 1 m (Real.pi / 4) (Real.pi / 2) *
              star (swsh 1 1 m (Real.pi / 4) 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hadm := (mem_azimRange_iff admissible_one_zero.nonneg).mp hm
    calc (m : ℂ) * swsh 1 1 m (Real.pi / 4) (Real.pi / 2) * star (swsh 1 1 m (Real.pi / 4) 0)
        = ((m : ℂ) * swsh 1 1 m (Real.pi / 4) (Real.pi / 2)) *
            star (swsh 1 1 m (Real.pi / 4) 0) := rfl
      _ = _ := by rw [swsh_mul_one_one m hadm (Real.pi / 4) (Real.pi / 2)]; ring
  rw [hsum, swsh_addition_zero_one, swsh_addition_one_one, negOnePow_one]
  intro heq
  simp only [SpinHalfInt.coe_one, SpinHalfInt.coe_zero, sub_self, zero_mul, Real.sqrt_zero,
    Complex.ofReal_zero, zero_add, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_one] at heq
  rw [show (1 + 1 : ℝ) = 2 by norm_num] at heq
  have h0 : (Real.sqrt 2 : ℂ) * (Real.sin (Real.pi / 4) : ℂ) *
      ((Real.sqrt ((2 + 1 : ℝ) / (4 * Real.pi)) : ℂ) *
        swsh 0 1 (-1) (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.1
          (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.2) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp h0 with hs | hprod
  · rcases mul_eq_zero.mp hs with hsq | hsin4
    · rw [Complex.ofReal_eq_zero] at hsq; exact Real.sqrt_ne_zero'.mpr (by norm_num) hsq
    · rw [Complex.ofReal_eq_zero] at hsin4; exact sin_pi_div_four_ne_zero hsin4
  · rw [show (2 + 1 : ℝ) = 2 * ((1 : SpinHalfInt) : ℝ) + 1 by
      rw [SpinHalfInt.coe_one]; norm_num] at hprod
    exact swsh_zero_one_neg_one_p0_ne_zero hprod

/-- Counterexample showing that the mixed-$\partial_\theta\partial_{\theta'}$ two-point addition
formula with phase `(-1)^s` on the left-hand side (rather than `(-1)^{s'}`) fails when `s - s'` is
odd, evaluated at `ℓ = 1`, `s = 0`, `s' = 1`, `θ = π/4`, `φ = π/2`, `θ' = π/4`, `φ' = 0`. -/
theorem erratum_eq_addition3_counterexample :
    let (α, β, γ) := eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0
    SpinHalfInt.Admissible 1 0 ∧ SpinHalfInt.Admissible 1 1 ∧ (0 : SpinHalfInt) < 1 ∧
      (1 : SpinHalfInt).IsInt ∧ (0 : SpinHalfInt).IsInt ∧ SpinHalfInt.IsInt (0 - 1) ∧
      Real.pi / 4 ∈ Set.Ioo 0 Real.pi ∧ Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin (Real.pi / 4) ≠ 0 ∧
      Real.sin (Real.pi / 2 - 0) ≠ 0 ∧
      negOnePow 0 *
          ∑ m ∈ azimRange 1,
            deriv (fun t ↦ swsh 0 1 m t (Real.pi / 2)) (Real.pi / 4) *
              deriv (fun t' ↦ star (swsh 1 1 m t' 0)) (Real.pi / 4) ≠
        -(1 / 4 : ℂ) * (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          ((Real.sqrt ((((1 : SpinHalfInt) : ℝ) - ((0 : SpinHalfInt) : ℝ)) *
                (((1 : SpinHalfInt) : ℝ) + ((0 : SpinHalfInt) : ℝ) + 1) *
                ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                  (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
              Complex.exp (-Complex.I * ((0 + 1 : SpinHalfInt) : ℝ) * α) *
              swsh (0 + 1) 1 (-1 - 1) β γ -
            (Real.sqrt ((((1 : SpinHalfInt) : ℝ) - ((0 : SpinHalfInt) : ℝ)) *
                (((1 : SpinHalfInt) : ℝ) + ((0 : SpinHalfInt) : ℝ) + 1) *
                ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                  (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
              Complex.exp (-Complex.I * ((0 + 1 : SpinHalfInt) : ℝ) * α) *
              swsh (0 + 1) 1 (-1 + 1) β γ -
            (Real.sqrt ((((1 : SpinHalfInt) : ℝ) + ((0 : SpinHalfInt) : ℝ)) *
                (((1 : SpinHalfInt) : ℝ) - ((0 : SpinHalfInt) : ℝ) + 1) *
                ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                  (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
              Complex.exp (-Complex.I * ((0 - 1 : SpinHalfInt) : ℝ) * α) *
              swsh (0 - 1) 1 (-1 - 1) β γ +
            (Real.sqrt ((((1 : SpinHalfInt) : ℝ) + ((0 : SpinHalfInt) : ℝ)) *
                (((1 : SpinHalfInt) : ℝ) - ((0 : SpinHalfInt) : ℝ) + 1) *
                ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                  (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
              Complex.exp (-Complex.I * ((0 - 1 : SpinHalfInt) : ℝ) * α) *
              swsh (0 - 1) 1 (-1 + 1) β γ) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := twoPoint_standing_zero_one
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  have hsum :
      ∑ m ∈ azimRange 1,
          deriv (fun t ↦ swsh 0 1 m t (Real.pi / 2)) (Real.pi / 4) *
            deriv (fun t' ↦ star (swsh 1 1 m t' 0)) (Real.pi / 4) =
        -(1 / 2 : ℂ) *
          (∑ m ∈ azimRange 1,
              swsh 1 1 m (Real.pi / 4) (Real.pi / 2) * star (swsh 0 1 m (Real.pi / 4) 0) -
            ∑ m ∈ azimRange 1,
              swsh (-1) 1 m (Real.pi / 4) (Real.pi / 2) * star (swsh 0 1 m (Real.pi / 4) 0)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hadm := (mem_azimRange_iff admissible_one_zero.nonneg).mp hm
    rw [swsh_deriv_theta_zero_one m hadm (Real.pi / 4) (Real.pi / 2),
      swsh_deriv_star_theta_one_one m hadm (Real.pi / 4) 0]
    linear_combination -(swsh 1 1 m (Real.pi / 4) (Real.pi / 2) *
        star (swsh 0 1 m (Real.pi / 4) 0) -
      swsh (-1) 1 m (Real.pi / 4) (Real.pi / 2) * star (swsh 0 1 m (Real.pi / 4) 0)) *
      sqrt2_div_two_sq_complex
  rw [negOnePow_zero, one_mul, hsum, swsh_addition_one_zero, swsh_addition_neg_one_zero]
  intro heq
  rw [show (0 : SpinHalfInt) + 1 = 1 from zero_add 1,
    show (0 : SpinHalfInt) - 1 = -1 from zero_sub 1,
    show (-1 : SpinHalfInt) + 1 = 0 from neg_add_cancel 1] at heq
  simp only [SpinHalfInt.coe_one, SpinHalfInt.coe_zero, sub_self, mul_zero, zero_mul,
    Real.sqrt_zero, Complex.ofReal_zero, sub_zero, zero_add, zero_sub,
    swsh_one_one_zero, swsh_neg_one_one_zero, Complex.ofReal_one] at heq
  rw [show (1 : ℝ) * (1 + 0 + 1) * ((1 + 1) * 1) = 4 by norm_num,
    show (1 + 0 : ℝ) * (1 + 1) * ((1 + 1) * 1) = 4 by norm_num,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at heq
  set α := (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).1
  set β := (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.1
  have hcos_exp : Complex.exp (-Complex.I * 1 * α) +
      Complex.exp (-Complex.I * ((-1 : SpinHalfInt) : ℝ) * α) = 2 * (Real.cos α : ℂ) := by
    have hp : Complex.exp (-Complex.I * 1 * (α : ℂ)) =
        (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
      rw [show -Complex.I * 1 * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hm : Complex.exp (-Complex.I * (((-1 : SpinHalfInt) : ℝ) : ℂ) * (α : ℂ)) =
        (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
      rw [SpinHalfInt.coe_neg, SpinHalfInt.coe_one,
        show -Complex.I * (((-(1 : ℝ) : ℝ) : ℂ)) * (α : ℂ) = (α : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hp, hm]; ring
  have h0 : (Real.sqrt ((2 * (1 : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
      ((Real.sqrt ((2 * (1 : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt 2 / 2 * Real.sin β : ℝ) : ℂ)) *
      (2 * (Real.cos α : ℂ)) = 0 := by
    simp only [Complex.ofReal_ofNat] at heq
    rw [← hcos_exp]; linear_combination -heq
  rcases mul_eq_zero.mp h0 with h1 | h2c
  · exact c1_sq_sin_beta_p0_ne_zero h1
  · rcases mul_eq_zero.mp h2c with h2 | hca
    · norm_num at h2
    · exact cos_alpha_ne_zero_p0 (Complex.ofReal_eq_zero.mp hca)

/-- Counterexample showing that the quadratic-$m^2$ two-point addition formula with cross-term
signs `-(s'/2) sin θ cos θ'` and `+(s/2) cos θ sin θ'` inside `-√((2ℓ+1)/(4π)) { ... }` (rather
than `+(s'/2) sin θ cos θ'` and `-(s/2) cos θ sin θ'` with `(-1)^{s'}` on the left) fails at
`ℓ = 1`, `s = 1`, `s' = 1`, `θ = π/4`, `φ = π/2`, `θ' = π/4`, `φ' = 0`. -/
theorem erratum_eq_addition4_counterexample :
    let (α, β, γ) := eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0
    SpinHalfInt.Admissible 1 1 ∧ (0 : SpinHalfInt) < 1 ∧ (1 : SpinHalfInt).IsInt ∧
      Real.pi / 4 ∈ Set.Ioo 0 Real.pi ∧ Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin (Real.pi / 4) ≠ 0 ∧
      Real.sin (Real.pi / 2 - 0) ≠ 0 ∧
      negOnePow 1 *
          ∑ m ∈ azimRange 1,
            (m : ℂ) ^ 2 * swsh 1 1 m (Real.pi / 4) (Real.pi / 2) *
              star (swsh 1 1 m (Real.pi / 4) 0) ≠
        -(Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          ((1 / 4 : ℂ) * (Real.sin (Real.pi / 4) : ℂ) * (Real.sin (Real.pi / 4) : ℂ) *
              ((Real.sqrt ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1) *
                    ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                      (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
                  Complex.exp (-Complex.I * ((1 + 1 : SpinHalfInt) : ℝ) * α) *
                  swsh (1 + 1) 1 (-1 - 1) β γ +
                (Real.sqrt ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1) *
                    ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                      (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
                  Complex.exp (-Complex.I * ((1 + 1 : SpinHalfInt) : ℝ) * α) *
                  swsh (1 + 1) 1 (-1 + 1) β γ +
                (Real.sqrt ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1) *
                    ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                      (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
                  Complex.exp (-Complex.I * ((1 - 1 : SpinHalfInt) : ℝ) * α) *
                  swsh (1 - 1) 1 (-1 - 1) β γ +
                (Real.sqrt ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1) *
                    ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                      (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
                  Complex.exp (-Complex.I * ((1 - 1 : SpinHalfInt) : ℝ) * α) *
                  swsh (1 - 1) 1 (-1 + 1) β γ) -
            (((1 : SpinHalfInt) : ℂ) / 2) *
              (Real.sin (Real.pi / 4) : ℂ) * (Real.cos (Real.pi / 4) : ℂ) *
              ((Real.sqrt ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1)) : ℂ) *
                  Complex.exp (-Complex.I * ((1 + 1 : SpinHalfInt) : ℝ) * α) *
                  swsh (1 + 1) 1 (-1) β γ +
                (Real.sqrt ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1)) : ℂ) *
                  Complex.exp (-Complex.I * ((1 - 1 : SpinHalfInt) : ℝ) * α) *
                  swsh (1 - 1) 1 (-1) β γ) +
            (((1 : SpinHalfInt) : ℂ) / 2) *
              (Real.cos (Real.pi / 4) : ℂ) * (Real.sin (Real.pi / 4) : ℂ) *
              ((Real.sqrt ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1)) : ℂ) *
                  Complex.exp (-Complex.I * ((1 : SpinHalfInt) : ℝ) * α) *
                  swsh 1 1 (-1 - 1) β γ +
                (Real.sqrt ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1)) : ℂ) *
                  Complex.exp (-Complex.I * ((1 : SpinHalfInt) : ℝ) * α) *
                  swsh 1 1 (-1 + 1) β γ) -
            ((1 : SpinHalfInt) : ℂ) * ((1 : SpinHalfInt) : ℂ) *
              Complex.exp (-Complex.I * ((1 : SpinHalfInt) : ℝ) * α) *
              swsh 1 1 (-1) β γ * (Real.cos (Real.pi / 4) : ℂ) * (Real.cos (Real.pi / 4) : ℂ)) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := twoPoint_standing_one_one
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  have hsum :
      ∑ m ∈ azimRange 1,
          (m : ℂ) ^ 2 * swsh 1 1 m (Real.pi / 4) (Real.pi / 2) *
            star (swsh 1 1 m (Real.pi / 4) 0) =
        (1 / 2 : ℂ) * (Real.sin (Real.pi / 4) : ℂ) * (Real.sin (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1, swsh 0 1 m (Real.pi / 4) (Real.pi / 2) *
              star (swsh 0 1 m (Real.pi / 4) 0) -
          (Real.sqrt 2 / 2 : ℂ) * (Real.sin (Real.pi / 4) : ℂ) * (Real.cos (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1, swsh 0 1 m (Real.pi / 4) (Real.pi / 2) *
              star (swsh 1 1 m (Real.pi / 4) 0) -
          (Real.sqrt 2 / 2 : ℂ) * (Real.cos (Real.pi / 4) : ℂ) * (Real.sin (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1, swsh 1 1 m (Real.pi / 4) (Real.pi / 2) *
              star (swsh 0 1 m (Real.pi / 4) 0) +
          (Real.cos (Real.pi / 4) : ℂ) * (Real.cos (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1, swsh 1 1 m (Real.pi / 4) (Real.pi / 2) *
              star (swsh 1 1 m (Real.pi / 4) 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hadm := (mem_azimRange_iff admissible_one_zero.nonneg).mp hm
    have hm1 := swsh_mul_one_one m hadm (Real.pi / 4) (Real.pi / 2)
    have hm2 := swsh_star_mul_one_one m hadm (Real.pi / 4) 0
    calc (m : ℂ) ^ 2 * swsh 1 1 m (Real.pi / 4) (Real.pi / 2) * star (swsh 1 1 m (Real.pi / 4) 0)
        = ((m : ℂ) * swsh 1 1 m (Real.pi / 4) (Real.pi / 2)) *
            ((m : ℂ) * star (swsh 1 1 m (Real.pi / 4) 0)) := by ring
      _ = _ := by
          rw [hm1, hm2]
          linear_combination (Real.sin (Real.pi / 4) : ℂ) * (Real.sin (Real.pi / 4) : ℂ) *
            (swsh 0 1 m (Real.pi / 4) (Real.pi / 2) * star (swsh 0 1 m (Real.pi / 4) 0)) *
            sqrt2_div_two_sq_complex
  rw [hsum, swsh_addition_zero_zero, swsh_addition_zero_one, swsh_addition_one_zero,
    swsh_addition_one_one, negOnePow_one]
  intro heq
  rw [show (1 : SpinHalfInt) - 1 = 0 from sub_self 1,
    show (-1 : SpinHalfInt) + 1 = 0 from neg_add_cancel 1] at heq
  simp only [SpinHalfInt.coe_one, SpinHalfInt.coe_zero, sub_self, mul_zero, zero_mul,
    Real.sqrt_zero, Complex.ofReal_zero, zero_add, Complex.exp_zero, mul_one,
    Complex.ofReal_one, Real.sin_pi_div_four, Real.cos_pi_div_four] at heq
  rw [show (1 + 1 : ℝ) * (1 + 1) = 4 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at heq
  set α := (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).1
  set β := (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.1
  set γ := (eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0).2.2
  have hdiff : (Real.sqrt ((2 + 1 : ℝ) / (4 * Real.pi)) : ℂ) *
      ((Real.sqrt 2 / 2 : ℂ) * (swsh 0 1 (-1) β γ -
        Complex.exp (-Complex.I * α) * swsh 1 1 0 β γ)) = 0 := by
    have heq' : (Real.sqrt ((2 + 1 : ℝ) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt 2 / 2 : ℂ) * ((Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2 : ℂ)) *
          (swsh 0 1 (-1) β γ - Complex.exp (-Complex.I * α) * swsh 1 1 0 β γ)) = 0 := by
      simp only [Complex.ofReal_ofNat, Complex.ofReal_div] at heq
      linear_combination -heq / 2
    rw [sqrt2_div_two_sq_complex] at heq'
    linear_combination 2 * heq'
  rw [swsh_zero_one_neg_one, swsh_one_one_zero, SpinHalfInt.coe_one] at hdiff
  have hga : γ = α + Real.pi := gamma_eq_alpha_add_pi_p0
  have hexp_ga : Complex.exp (-Complex.I * γ) = -Complex.exp (-Complex.I * α) := by
    rw [hga, show -Complex.I * ((α + Real.pi : ℝ) : ℂ) =
      (-Complex.I * (α : ℂ)) + -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  rw [hexp_ga] at hdiff
  have hfactor : (Real.sqrt ((2 * (1 : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
      ((Real.sqrt ((2 * (1 : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt 2 / 2 * Real.sin β : ℝ) : ℂ)) *
      (Real.sqrt 2 : ℂ) * Complex.exp (-Complex.I * α) = 0 := by
    rw [show (2 : ℝ) * 1 + 1 = 2 + 1 by norm_num] at hdiff ⊢
    linear_combination -hdiff
  rcases mul_eq_zero.mp hfactor with h1 | hexp
  · rcases mul_eq_zero.mp h1 with h2 | hsq2
    · exact c1_sq_sin_beta_p0_ne_zero h2
    · rw [Complex.ofReal_eq_zero] at hsq2; exact Real.sqrt_ne_zero'.mpr (by norm_num) hsq2
  · exact Complex.exp_ne_zero _ hexp

/-- Counterexample showing that the mixed-$m\,\partial_\theta$ two-point addition formula with
overall prefactor `-(1/4)` and `-2 s' [...] cos θ'` (rather than `+(1/4)` and `+2 s' [...] cos θ'`
with `(-1)^{s'}` on the left) fails at `ℓ = 1`, `s = 1`, `s' = 1`, `θ = π/4`, `φ = π/2`,
`θ' = π/4`, `φ' = 0`. -/
theorem erratum_eq_addition5_counterexample :
    let (α, β, γ) := eulerAngles (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) 0
    SpinHalfInt.Admissible 1 1 ∧ (0 : SpinHalfInt) < 1 ∧ (1 : SpinHalfInt).IsInt ∧
      Real.pi / 4 ∈ Set.Ioo 0 Real.pi ∧ Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin (Real.pi / 4) ≠ 0 ∧
      Real.sin (Real.pi / 2 - 0) ≠ 0 ∧
      negOnePow 1 *
          ∑ m ∈ azimRange 1,
            (m : ℂ) * deriv (fun t ↦ swsh 1 1 m t (Real.pi / 2)) (Real.pi / 4) *
              star (swsh 1 1 m (Real.pi / 4) 0) ≠
        -(1 / 4 : ℂ) * (Real.sqrt ((2 * ((1 : SpinHalfInt) : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          (((Real.sqrt ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                  (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1) *
                  ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
                Complex.exp (-Complex.I * ((1 + 1 : SpinHalfInt) : ℝ) * α) *
                swsh (1 + 1) 1 (-1 - 1) β γ -
              (Real.sqrt ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                  (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1) *
                  ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
                Complex.exp (-Complex.I * ((1 - 1 : SpinHalfInt) : ℝ) * α) *
                swsh (1 - 1) 1 (-1 - 1) β γ +
              (Real.sqrt ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                  (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1) *
                  ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
                Complex.exp (-Complex.I * ((1 + 1 : SpinHalfInt) : ℝ) * α) *
                swsh (1 + 1) 1 (-1 + 1) β γ -
              (Real.sqrt ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                  (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1) *
                  ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1))) : ℂ) *
                Complex.exp (-Complex.I * ((1 - 1 : SpinHalfInt) : ℝ) * α) *
                swsh (1 - 1) 1 (-1 + 1) β γ) * (Real.sin (Real.pi / 4) : ℂ) -
            2 * ((1 : SpinHalfInt) : ℂ) *
              ((Real.sqrt ((((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ) + 1)) : ℂ) *
                  Complex.exp (-Complex.I * ((1 + 1 : SpinHalfInt) : ℝ) * α) *
                  swsh (1 + 1) 1 (-1) β γ -
                (Real.sqrt ((((1 : SpinHalfInt) : ℝ) + ((1 : SpinHalfInt) : ℝ)) *
                    (((1 : SpinHalfInt) : ℝ) - ((1 : SpinHalfInt) : ℝ) + 1)) : ℂ) *
                  Complex.exp (-Complex.I * ((1 - 1 : SpinHalfInt) : ℝ) * α) *
                  swsh (1 - 1) 1 (-1) β γ) * (Real.cos (Real.pi / 4) : ℂ)) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := twoPoint_standing_one_one
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  have hsum :
      ∑ m ∈ azimRange 1,
          (m : ℂ) * deriv (fun t ↦ swsh 1 1 m t (Real.pi / 2)) (Real.pi / 4) *
            star (swsh 1 1 m (Real.pi / 4) 0) =
        (1 / 2 : ℂ) * (Real.sin (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1, swsh 0 1 m (Real.pi / 4) (Real.pi / 2) *
              star (swsh 0 1 m (Real.pi / 4) 0) -
          (Real.sqrt 2 / 2 : ℂ) * (Real.cos (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1, swsh 0 1 m (Real.pi / 4) (Real.pi / 2) *
              star (swsh 1 1 m (Real.pi / 4) 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hadm := (mem_azimRange_iff admissible_one_zero.nonneg).mp hm
    have hd := swsh_deriv_theta_one_one m hadm (Real.pi / 4) (Real.pi / 2)
    have hm' := swsh_star_mul_one_one m hadm (Real.pi / 4) 0
    calc (m : ℂ) * deriv (fun t ↦ swsh 1 1 m t (Real.pi / 2)) (Real.pi / 4) *
          star (swsh 1 1 m (Real.pi / 4) 0)
        = deriv (fun t ↦ swsh 1 1 m t (Real.pi / 2)) (Real.pi / 4) *
            ((m : ℂ) * star (swsh 1 1 m (Real.pi / 4) 0)) := by ring
      _ = _ := by
          rw [hd, hm']
          linear_combination (Real.sin (Real.pi / 4) : ℂ) *
            (swsh 0 1 m (Real.pi / 4) (Real.pi / 2) * star (swsh 0 1 m (Real.pi / 4) 0)) *
            sqrt2_div_two_sq_complex
  rw [hsum, swsh_addition_zero_zero, swsh_addition_zero_one, negOnePow_one]
  intro heq
  rw [show (1 : SpinHalfInt) - 1 = 0 from sub_self 1,
    show (-1 : SpinHalfInt) + 1 = 0 from neg_add_cancel 1] at heq
  simp only [SpinHalfInt.coe_one, SpinHalfInt.coe_zero, sub_self, mul_zero, zero_mul,
    Real.sqrt_zero, Complex.ofReal_zero, zero_sub, zero_add, Complex.exp_zero, mul_one,
    Complex.ofReal_one, swsh_zero_one_zero, cos_beta_p0] at heq
  rw [show (1 + 1 : ℝ) * (1 + 1) = 4 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at heq
  have h0 : (Real.sin (Real.pi / 4) : ℂ) *
      ((Real.sqrt ((2 + 1 : ℝ) / (4 * Real.pi)) : ℂ) *
        ((Real.sqrt ((2 + 1 : ℝ) / (4 * Real.pi)) : ℂ) *
          ((1 / 2 : ℝ) : ℂ))) = 0 := by
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one] at heq ⊢
    linear_combination -heq
  rcases mul_eq_zero.mp h0 with hsin4 | hrest
  · exact sin_pi_div_four_ne_zero (Complex.ofReal_eq_zero.mp hsin4)
  · rcases mul_eq_zero.mp hrest with hc | hrest2
    · rw [show (2 + 1 : ℝ) = 2 * (1 : ℝ) + 1 by norm_num] at hc; exact c1_real_ne_zero hc
    · rcases mul_eq_zero.mp hrest2 with hc | hhalf
      · rw [show (2 + 1 : ℝ) = 2 * (1 : ℝ) + 1 by norm_num] at hc; exact c1_real_ne_zero hc
      · norm_num at hhalf

/-- Counterexample showing that the second-order Sturm–Liouville differential equation for
spin-weighted spherical harmonics with eigenvalue `+ℓ(ℓ + 1)` on the right-hand side (rather than
`-ℓ(ℓ + 1)`) fails at `ℓ = 1`, `s = 0`, `m = 0`, `θ = π/4`, `φ = 0`. -/
theorem erratum_eq_de_counterexample :
    let ℓ : SpinHalfInt := 1
    let s : SpinHalfInt := 0
    let m : SpinHalfInt := 0
    let θ : ℝ := Real.pi / 4
    let φ : ℝ := 0
    SpinHalfInt.Admissible ℓ s ∧ SpinHalfInt.Admissible ℓ m ∧
      0 < ℓ ∧ ℓ.IsInt ∧ s.IsInt ∧ m.IsInt ∧
      θ ∈ Set.Ioo 0 Real.pi ∧ φ ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin θ ≠ 0 ∧
      (1 / (Real.sin θ : ℂ)) *
          deriv (fun t ↦ (Real.sin t : ℂ) * deriv (fun u ↦ swsh s ℓ m u φ) t) θ -
        (1 / ((Real.sin θ : ℂ) ^ 2)) *
          (((s : ℂ) ^ 2) * swsh s ℓ m θ φ -
            2 * Complex.I * (s : ℂ) * (Real.cos θ : ℂ) * deriv (fun p ↦ swsh s ℓ m θ p) φ -
            deriv (fun p ↦ deriv (fun q ↦ swsh s ℓ m θ q) p) φ) ≠
        (((ℓ : ℝ) * ((ℓ : ℝ) + 1) : ℝ) : ℂ) * swsh s ℓ m θ φ := by
  dsimp only
  refine ⟨admissible_one_zero, admissible_one_zero, by decide, SpinHalfInt.isInt_one,
    SpinHalfInt.isInt_zero, SpinHalfInt.isInt_zero, pi_div_four_mem_Ioo, zero_mem_Ico_two_pi,
    sin_pi_div_four_ne_zero, ?_⟩
  rw [swsh_differential_equation admissible_one_zero admissible_one_zero
    sin_pi_div_four_ne_zero 0, swsh_zero_one_zero, SpinHalfInt.coe_one]
  intro heq
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one] at heq
  have h0 : (Real.sqrt ((2 * (1 : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
      (Real.cos (Real.pi / 4) : ℂ) = 0 := by
    linear_combination -heq / 4
  rcases mul_eq_zero.mp h0 with hc | hcos4
  · exact c1_real_ne_zero hc
  · exact cos_pi_div_four_ne_zero (Complex.ofReal_eq_zero.mp hcos4)

/-- Counterexample showing that the `sin θ` coefficient `-2 s δ_{s,s'}` (rather than
`+2 s δ_{s,s'}`) in the mixed-$m\,\partial_\theta$ coincidence formula fails at `ℓ = 1`, `s = 1`,
`s' = 1`, `θ = π/2`, `φ = 0`. -/
theorem erratum_eq_coincidence5_sin_counterexample :
    let ℓ : SpinHalfInt := 1
    let s : SpinHalfInt := 1
    let s' : SpinHalfInt := 1
    let θ : ℝ := Real.pi / 2
    let φ : ℝ := 0
    SpinHalfInt.Admissible ℓ s ∧ SpinHalfInt.Admissible ℓ s' ∧
      0 < ℓ ∧ ℓ.IsInt ∧ s.IsInt ∧ s'.IsInt ∧ SpinHalfInt.IsInt (s - s') ∧
      θ ∈ Set.Ioo 0 Real.pi ∧ φ ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin θ ≠ 0 ∧
      ∑ m ∈ azimRange ℓ,
          (m : ℂ) * deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s' ℓ m θ φ) ≠
        (((2 * (ℓ : ℝ) + 1) / (16 * Real.pi) : ℝ) : ℂ) *
          ((-2 * (s : ℂ) * (if s = s' then (1 : ℂ) else 0) -
              (Real.sqrt (((ℓ : ℝ) - (s' : ℝ) - 1) * ((ℓ : ℝ) - (s' : ℝ)) *
                  ((ℓ : ℝ) + (s' : ℝ) + 1) * ((ℓ : ℝ) + (s' : ℝ) + 2)) : ℂ) *
                (if s = s' + SpinHalfInt.ofInt 2 then (1 : ℂ) else 0) +
              (Real.sqrt (((ℓ : ℝ) - (s : ℝ) - 1) * ((ℓ : ℝ) - (s : ℝ)) *
                  ((ℓ : ℝ) + (s : ℝ) + 1) * ((ℓ : ℝ) + (s : ℝ) + 2)) : ℂ) *
                (if s + SpinHalfInt.ofInt 2 = s' then (1 : ℂ) else 0)) * (Real.sin θ : ℂ) -
            2 * (s' : ℂ) *
              ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
                  (if s + 1 = s' then (1 : ℂ) else 0) -
                (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                  (if s = s' + 1 then (1 : ℂ) else 0)) * (Real.cos θ : ℂ)) := by
  dsimp only
  refine ⟨admissible_one_one, admissible_one_one, by decide, SpinHalfInt.isInt_one,
    SpinHalfInt.isInt_one, SpinHalfInt.isInt_one,
    SpinHalfInt.isInt_sub SpinHalfInt.isInt_one SpinHalfInt.isInt_one,
    pi_div_two_mem_Ioo, zero_mem_Ico_two_pi, sin_pi_div_two_ne_zero, ?_⟩
  rw [coincidence_sum_one_one_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_two,
    SpinHalfInt.coe_one]
  have h12 : (1 : SpinHalfInt) ≠ 1 + SpinHalfInt.ofInt 2 := by decide
  have h21 : (1 : SpinHalfInt) + SpinHalfInt.ofInt 2 ≠ 1 := by decide
  simp only [↓reduceIte, h12, h21, Complex.ofReal_one, Complex.ofReal_zero]
  intro heq
  apply three_div_eight_pi_ne_neg
  push_cast at heq ⊢; linear_combination heq

/-- Counterexample showing that the `cos θ` coefficient `-2 s'` (rather than `+2 s'`) in the
mixed-$m\,\partial_\theta$ coincidence formula fails at `ℓ = 1`, `s = 0`, `s' = 1`, `θ = π/4`,
`φ = 0`. -/
theorem erratum_eq_coincidence5_cos_counterexample :
    let ℓ : SpinHalfInt := 1
    let s : SpinHalfInt := 0
    let s' : SpinHalfInt := 1
    let θ : ℝ := Real.pi / 4
    let φ : ℝ := 0
    SpinHalfInt.Admissible ℓ s ∧ SpinHalfInt.Admissible ℓ s' ∧
      0 < ℓ ∧ ℓ.IsInt ∧ s.IsInt ∧ s'.IsInt ∧ SpinHalfInt.IsInt (s - s') ∧
      θ ∈ Set.Ioo 0 Real.pi ∧ φ ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin θ ≠ 0 ∧
      ∑ m ∈ azimRange ℓ,
          (m : ℂ) * deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s' ℓ m θ φ) ≠
        (((2 * (ℓ : ℝ) + 1) / (16 * Real.pi) : ℝ) : ℂ) *
          ((-2 * (s : ℂ) * (if s = s' then (1 : ℂ) else 0) -
              (Real.sqrt (((ℓ : ℝ) - (s' : ℝ) - 1) * ((ℓ : ℝ) - (s' : ℝ)) *
                  ((ℓ : ℝ) + (s' : ℝ) + 1) * ((ℓ : ℝ) + (s' : ℝ) + 2)) : ℂ) *
                (if s = s' + SpinHalfInt.ofInt 2 then (1 : ℂ) else 0) +
              (Real.sqrt (((ℓ : ℝ) - (s : ℝ) - 1) * ((ℓ : ℝ) - (s : ℝ)) *
                  ((ℓ : ℝ) + (s : ℝ) + 1) * ((ℓ : ℝ) + (s : ℝ) + 2)) : ℂ) *
                (if s + SpinHalfInt.ofInt 2 = s' then (1 : ℂ) else 0)) * (Real.sin θ : ℂ) -
            2 * (s' : ℂ) *
              ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
                  (if s + 1 = s' then (1 : ℂ) else 0) -
                (Real.sqrt (((ℓ : ℝ) - (s' : ℝ)) * ((ℓ : ℝ) + (s' : ℝ) + 1)) : ℂ) *
                  (if s = s' + 1 then (1 : ℂ) else 0)) * (Real.cos θ : ℂ)) := by
  dsimp only
  refine ⟨admissible_one_zero, admissible_one_one, by decide, SpinHalfInt.isInt_one,
    SpinHalfInt.isInt_zero, SpinHalfInt.isInt_one,
    SpinHalfInt.isInt_sub SpinHalfInt.isInt_zero SpinHalfInt.isInt_one,
    pi_div_four_mem_Ioo, zero_mem_Ico_two_pi, sin_pi_div_four_ne_zero, ?_⟩
  have hsum :
      ∑ m ∈ azimRange 1,
          (m : ℂ) * deriv (fun t ↦ swsh 0 1 m t 0) (Real.pi / 4) *
            star (swsh 1 1 m (Real.pi / 4) 0) =
        -(1 / 2 : ℂ) * (Real.sin (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1, swsh 1 1 m (Real.pi / 4) 0 * star (swsh 0 1 m (Real.pi / 4) 0) +
          (1 / 2 : ℂ) * (Real.sin (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1,
              swsh (-1) 1 m (Real.pi / 4) 0 * star (swsh 0 1 m (Real.pi / 4) 0) +
          (Real.sqrt 2 / 2 : ℂ) * (Real.cos (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1, swsh 1 1 m (Real.pi / 4) 0 * star (swsh 1 1 m (Real.pi / 4) 0) -
          (Real.sqrt 2 / 2 : ℂ) * (Real.cos (Real.pi / 4) : ℂ) *
            ∑ m ∈ azimRange 1,
              swsh (-1) 1 m (Real.pi / 4) 0 * star (swsh 1 1 m (Real.pi / 4) 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hadm := (mem_azimRange_iff admissible_one_zero.nonneg).mp hm
    have hd := swsh_deriv_theta_zero_one m hadm (Real.pi / 4) 0
    have hm' := swsh_star_mul_one_one m hadm (Real.pi / 4) 0
    calc (m : ℂ) * deriv (fun t ↦ swsh 0 1 m t 0) (Real.pi / 4) *
          star (swsh 1 1 m (Real.pi / 4) 0)
        = deriv (fun t ↦ swsh 0 1 m t 0) (Real.pi / 4) *
            ((m : ℂ) * star (swsh 1 1 m (Real.pi / 4) 0)) := by ring
      _ = _ := by
          rw [hd, hm']
          linear_combination -(Real.sin (Real.pi / 4) : ℂ) *
            (swsh 1 1 m (Real.pi / 4) 0 * star (swsh 0 1 m (Real.pi / 4) 0) -
              swsh (-1) 1 m (Real.pi / 4) 0 * star (swsh 0 1 m (Real.pi / 4) 0)) *
            sqrt2_div_two_sq_complex
  rw [hsum,
    swsh_coincidence_sum admissible_one_one admissible_one_zero (Real.pi / 4) 0,
    swsh_coincidence_sum admissible_one_neg_one admissible_one_zero (Real.pi / 4) 0,
    swsh_coincidence_sum admissible_one_one admissible_one_one (Real.pi / 4) 0,
    swsh_coincidence_sum admissible_one_neg_one admissible_one_one (Real.pi / 4) 0]
  have h10 : (1 : SpinHalfInt) ≠ 0 := by decide
  have hm10 : (-1 : SpinHalfInt) ≠ 0 := by decide
  have hm11 : (-1 : SpinHalfInt) ≠ 1 := by decide
  have h01 : (0 : SpinHalfInt) ≠ 1 := by decide
  have h03 : (0 : SpinHalfInt) ≠ 1 + SpinHalfInt.ofInt 2 := by decide
  have h21 : SpinHalfInt.ofInt 2 ≠ 1 := by decide
  have h02 : (0 : SpinHalfInt) ≠ 1 + 1 := by decide
  simp only [h10, hm10, hm11, h01, h03, h21, h02, zero_add, ↓reduceIte,
    SpinHalfInt.coe_one, SpinHalfInt.coe_zero, Real.cos_pi_div_four]
  rw [show ((1 : ℝ) - 0) * (1 + 0 + 1) = 2 by norm_num]
  intro heq
  apply three_div_eight_pi_ne_neg
  have hsq := sqrt2_div_two_sq_complex
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  calc (((3 : ℝ) / (8 * Real.pi) : ℝ) : ℂ)
      = (Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2 : ℂ) *
          (((3 : ℝ) / (4 * Real.pi) : ℝ) : ℂ) := by
        rw [hsq]; push_cast; ring
    _ = -(1 / 4 : ℂ) * (((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
          (((3 : ℝ) / (4 * Real.pi) : ℝ) : ℂ)) := by
        push_cast at heq ⊢; linear_combination heq
    _ = -(((3 : ℝ) / (8 * Real.pi) : ℝ) : ℂ) := by
        rw [h2]; push_cast; ring

/-- Counterexample showing that the equal-spin mixed-$m\,\partial_\theta$ coincidence formula with
right-hand side `-(2ℓ + 1) s / (8π) sin θ` (rather than `+(2ℓ + 1) s / (8π) sin θ`) fails at
`ℓ = 1`, `s = 1`, `θ = π/2`, `φ = 0`. -/
theorem erratum_eq_spin5_counterexample :
    let ℓ : SpinHalfInt := 1
    let s : SpinHalfInt := 1
    let θ : ℝ := Real.pi / 2
    let φ : ℝ := 0
    SpinHalfInt.Admissible ℓ s ∧ 0 < ℓ ∧ ℓ.IsInt ∧ s.IsInt ∧
      θ ∈ Set.Ioo 0 Real.pi ∧ φ ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin θ ≠ 0 ∧
      ∑ m ∈ azimRange ℓ,
          (m : ℂ) * deriv (fun t ↦ swsh s ℓ m t φ) θ * star (swsh s ℓ m θ φ) ≠
        -((((2 * (ℓ : ℝ) + 1) * (s : ℝ)) / (8 * Real.pi) : ℝ) : ℂ) * (Real.sin θ : ℂ) := by
  dsimp only
  refine ⟨admissible_one_one, by decide, SpinHalfInt.isInt_one, SpinHalfInt.isInt_one,
    pi_div_two_mem_Ioo, zero_mem_Ico_two_pi, sin_pi_div_two_ne_zero, ?_⟩
  rw [coincidence_sum_one_one_pi_div_two, Real.sin_pi_div_two, SpinHalfInt.coe_one]
  intro heq
  apply three_div_eight_pi_ne_neg
  push_cast at heq ⊢; linear_combination heq

end

end Papers.arxiv_2410_23201
