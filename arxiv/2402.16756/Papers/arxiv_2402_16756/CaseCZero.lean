module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Daniels, Nghiem V. Nguyen, "Exact
   Jacobi elliptic solutions of the $abcd$-system", arXiv:2402.16756,
   https://arxiv.org/abs/2402.16756. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16756.PolynomialReduction

import Mathlib.Tactic

/-!
# Exact Jacobi Elliptic Solutions for $c = 0$

This module formalizes the two exact periodic and solitary traveling-wave families of the
Boussinesq $abcd$-system in the case $c = 0$, together with their non-vacuity parameter checks and
a counterexample showing that the printed $-32$ leading numerator coefficient in $j_0$ for the
first family must be $-8$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_16756.soln421J`, `Papers.arxiv_2402_16756.soln421K`: coefficient sequences
  for the fourth-degree cnoidal solution family when $4b - d \ne 0$.
* `Papers.arxiv_2402_16756.soln421_isAbcdOdeSolution`,
  `Papers.arxiv_2402_16756.soln421_isAbcdPdeSolution`,
  `Papers.arxiv_2402_16756.soln421_periodic`: ODE, PDE, and periodicity theorems for the
  fourth-degree $c = 0$ family.
* `Papers.arxiv_2402_16756.soln421PrintedJ0`, `Papers.arxiv_2402_16756.soln421PrintedJ`,
  `Papers.arxiv_2402_16756.soln421_printed_counterexample`: counterexample verifying that the
  printed $-32$ coefficient violates the first traveling-wave coefficient equation at admissible
  parameters.
* `Papers.arxiv_2402_16756.fig421a_valid`, `Papers.arxiv_2402_16756.fig421b_valid`:
  concrete non-vacuity checks for the fourth-degree $c = 0$ family.
* `Papers.arxiv_2402_16756.soln422J`, `Papers.arxiv_2402_16756.soln422K`,
  `Papers.arxiv_2402_16756.soln422_isAbcdOdeSolution`,
  `Papers.arxiv_2402_16756.soln422_isAbcdPdeSolution`,
  `Papers.arxiv_2402_16756.soln422_periodic`, `Papers.arxiv_2402_16756.fig422a_valid`,
  `Papers.arxiv_2402_16756.fig422b_valid`: coefficient sequences, ODE/PDE/periodicity theorems,
  and non-vacuity checks for the second-degree $c = 0$ family when $b - 2d \ne 0$.

## Source correspondence

* Section 4.2 (`\label{soln:4.2.1}` and `\label{soln:4.2.2}`, `abcdsystem.tex` lines 1246–1336):
  - `soln421J`, `soln421K`, `soln421_isAbcdOdeSolution`, `soln421_isAbcdPdeSolution`,
    `soln421_periodic`: exact solution family \eqref{soln:4.2.1} when $4b - d \ne 0$.
  - `fig421a_valid`, `fig421b_valid`: parameter captions of Figures \ref{4.2.1a} and \ref{4.2.1b}.
  - `soln422J`, `soln422K`, `soln422_isAbcdOdeSolution`, `soln422_isAbcdPdeSolution`,
    `soln422_periodic`: exact solution family \eqref{soln:4.2.2} when $b - 2d \ne 0$.
  - `fig422a_valid`, `fig422b_valid`: parameter captions of Figures \ref{4.2.2a} and \ref{4.2.2b}.

## Formalization Notes

* In equation \eqref{soln:4.2.1} (`abcdsystem.tex` line 1255), the leading numerator term in $j_0$
  is printed as $-32\,b\,\lambda^4\sigma^4(4b-d)^2(5b-3d)(11m^4-11m^2-4)$; substituting into the
  reduced coefficient system \eqref{coeffs 2 red} shows the unique coefficient making
  $\bar{h}_{1,1} = 0$ is $-8$, and `soln421_printed_counterexample` proves that $-32$ fails at
  the exact parameters of Figure \ref{4.2.1a}.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_16756

open TauCeti.Real Finset

/-! ### Fourth-degree $c = 0$ family (`4 * b - d ≠ 0`) -/

/-- Surface-elevation cnoidal coefficient sequence for the fourth-degree $c = 0$ traveling-wave
family when `4 * b - d ≠ 0`, using the exact `-8` leading numerator coefficient in `j₀`. -/
def soln421J (a b d lam m sig : ℝ) : ℕ → ℝ
  | 0 => (-8 * b * lam ^ 4 * sig ^ 4 * (4 * b - d) ^ 2 * (5 * b - 3 * d) *
        (11 * m ^ 4 - 11 * m ^ 2 - 4) +
      3 * sig ^ 2 * (4 * b - d) * (3 * d - 4 * b * (3 + 5 * a * lam ^ 2 * (2 * m ^ 2 - 1))) +
      9 * a ^ 2) / (9 * sig ^ 2 * (4 * b - d) ^ 2)
  | 2 => 20 * b * lam ^ 2 * m ^ 2 *
      (3 * a + 4 * lam ^ 2 * sig ^ 2 * (4 * b - d) * (5 * b - 3 * d) * (2 * m ^ 2 - 1)) /
      (3 * (4 * b - d))
  | 4 => -40 * b * lam ^ 4 * m ^ 4 * sig ^ 2 * (5 * b - 3 * d)
  | _ => 0

/-- Horizontal-velocity cnoidal coefficient sequence for the fourth-degree $c = 0$ traveling-wave
family when `4 * b - d ≠ 0`. -/
def soln421K (a b d lam m sig : ℝ) : ℕ → ℝ
  | 0 => (-3 * a + sig ^ 2 * (4 * b - d) * (3 - 20 * b * lam ^ 2 * (2 * m ^ 2 - 1))) /
      (3 * sig * (4 * b - d))
  | 2 => 20 * b * lam ^ 2 * m ^ 2 * sig
  | _ => 0

/-- Evaluation of `soln421J` at index `0`. -/
@[simp]
theorem soln421J_zero (a b d lam m sig : ℝ) :
    soln421J a b d lam m sig 0 =
      (-8 * b * lam ^ 4 * sig ^ 4 * (4 * b - d) ^ 2 * (5 * b - 3 * d) *
          (11 * m ^ 4 - 11 * m ^ 2 - 4) +
        3 * sig ^ 2 * (4 * b - d) * (3 * d - 4 * b * (3 + 5 * a * lam ^ 2 * (2 * m ^ 2 - 1))) +
        9 * a ^ 2) / (9 * sig ^ 2 * (4 * b - d) ^ 2) :=
  rfl

/-- Evaluation of `soln421J` at index `1`. -/
@[simp]
theorem soln421J_one (a b d lam m sig : ℝ) : soln421J a b d lam m sig 1 = 0 :=
  rfl

/-- Evaluation of `soln421J` at index `2`. -/
@[simp]
theorem soln421J_two (a b d lam m sig : ℝ) :
    soln421J a b d lam m sig 2 =
      20 * b * lam ^ 2 * m ^ 2 *
        (3 * a + 4 * lam ^ 2 * sig ^ 2 * (4 * b - d) * (5 * b - 3 * d) * (2 * m ^ 2 - 1)) /
        (3 * (4 * b - d)) :=
  rfl

/-- Evaluation of `soln421J` at index `3`. -/
@[simp]
theorem soln421J_three (a b d lam m sig : ℝ) : soln421J a b d lam m sig 3 = 0 :=
  rfl

/-- Evaluation of `soln421J` at index `4`. -/
@[simp]
theorem soln421J_four (a b d lam m sig : ℝ) :
    soln421J a b d lam m sig 4 = -40 * b * lam ^ 4 * m ^ 4 * sig ^ 2 * (5 * b - 3 * d) :=
  rfl

/-- Vanishing of `soln421J` at indices `r + 5`. -/
@[simp]
theorem soln421J_add_five (a b d lam m sig : ℝ) (r : ℕ) :
    soln421J a b d lam m sig (r + 5) = 0 :=
  rfl

/-- Evaluation of `soln421K` at index `0`. -/
@[simp]
theorem soln421K_zero (a b d lam m sig : ℝ) :
    soln421K a b d lam m sig 0 =
      (-3 * a + sig ^ 2 * (4 * b - d) * (3 - 20 * b * lam ^ 2 * (2 * m ^ 2 - 1))) /
        (3 * sig * (4 * b - d)) :=
  rfl

/-- Evaluation of `soln421K` at index `1`. -/
@[simp]
theorem soln421K_one (a b d lam m sig : ℝ) : soln421K a b d lam m sig 1 = 0 :=
  rfl

/-- Evaluation of `soln421K` at index `2`. -/
@[simp]
theorem soln421K_two (a b d lam m sig : ℝ) :
    soln421K a b d lam m sig 2 = 20 * b * lam ^ 2 * m ^ 2 * sig :=
  rfl

/-- Evaluation of `soln421K` at index `3`. -/
@[simp]
theorem soln421K_three (a b d lam m sig : ℝ) : soln421K a b d lam m sig 3 = 0 :=
  rfl

/-- Evaluation of `soln421K` at index `4`. -/
@[simp]
theorem soln421K_four (a b d lam m sig : ℝ) : soln421K a b d lam m sig 4 = 0 :=
  rfl

/-- Vanishing of `soln421K` at indices `r + 3`. -/
@[simp]
theorem soln421K_add_three (a b d lam m sig : ℝ) (r : ℕ) :
    soln421K a b d lam m sig (r + 3) = 0 :=
  rfl

/-- Degree-four and degree-two `cnoidalEval` agree on `soln421K`. -/
@[simp]
theorem cnoidalEval_soln421K_four (a b d lam m sig : ℝ) :
    cnoidalEval (soln421K a b d lam m sig) 4 lam m =
      cnoidalEval (soln421K a b d lam m sig) 2 lam m := by
  ext ξ
  simp [cnoidalEval_succ]

/-- The fourth-degree $c = 0$ cnoidal family solves the traveling-wave $abcd$-ODE system
whenever `4 * b - d ≠ 0`, `0 < lam`, `sig ≠ 0`, and `m ∈ (0, 1]`. -/
theorem soln421_isAbcdOdeSolution {a b d lam m sig : ℝ}
    (hbd : 4 * b - d ≠ 0) (hlam : 0 < lam) (hsig : sig ≠ 0) (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    IsAbcdOdeSolution a b 0 d sig
      (cnoidalEval (soln421J a b d lam m sig) 4 lam m)
      (cnoidalEval (soln421K a b d lam m sig) 4 lam m) := by
  have hm_sq : m ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2]
  have hbd' : b * 4 - d ≠ 0 := fun h ↦ hbd (by linear_combination h)
  refine (isAbcdOdeSolution_cnoidalEval_iff hlam.ne' hm_sq _ _ 4).mpr fun q hq ↦ ?_
  by_cases hq1 : q = 1
  · subst hq1
    rw [abcdCoeff1_four_even_one _ _ (soln421K_one a b d lam m sig) (soln421K_four a b d lam m sig),
      abcdCoeff2_four_even_one _ _ (soln421K_one a b d lam m sig) (soln421K_four a b d lam m sig)]
    simp only [soln421J_zero, soln421J_two, soln421J_four, soln421K_zero, soln421K_two]
    constructor <;> field
  · by_cases hq3 : q = 3
    · subst hq3
      rw [abcdCoeff1_four_even_three _ _ (soln421K_one a b d lam m sig)
          (soln421K_three a b d lam m sig) (soln421K_four a b d lam m sig),
        abcdCoeff2_four_even_three _ _ (soln421K_one a b d lam m sig)
          (soln421K_three a b d lam m sig) (soln421K_four a b d lam m sig)]
      simp only [soln421J_two, soln421J_four, soln421K_zero, soln421K_two]
      constructor <;> field
    · by_cases hq5 : q = 5
      · subst hq5
        rw [abcdCoeff1_four_even_five _ _ (soln421K_one a b d lam m sig)
          (soln421K_three a b d lam m sig) (soln421K_four a b d lam m sig)]
        simp only [soln421J_four, soln421K_two]
        refine ⟨by ring, ?_⟩
        simp only [abcdCoeff2_def, quadCoeff_def, thirdDerivCoeff_def, sum_range_succ]
        norm_num
      · exact abcdCoeff_four_even_other_eq_zero _ _
          (soln421J_one a b d lam m sig) (soln421J_three a b d lam m sig)
          (soln421K_one a b d lam m sig) (soln421K_three a b d lam m sig)
          (soln421K_four a b d lam m sig) a b d lam m sig hq hq1 hq3 hq5

/-- The fourth-degree $c = 0$ traveling-wave family solves the Boussinesq $abcd$-PDE system on
`ℝ × ℝ` whenever `4 * b - d ≠ 0`, `0 < lam`, `sig ≠ 0`, and `m ∈ (0, 1]`. -/
theorem soln421_isAbcdPdeSolution {a b d lam m sig : ℝ}
    (hbd : 4 * b - d ≠ 0) (hlam : 0 < lam) (hsig : sig ≠ 0) (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    IsAbcdPdeSolution a b 0 d
      (fun x t ↦ cnoidalEval (soln421J a b d lam m sig) 4 lam m (x - sig * t))
      (fun x t ↦ cnoidalEval (soln421K a b d lam m sig) 4 lam m (x - sig * t)) :=
  isAbcdPdeSolution_of_isAbcdOdeSolution (soln421_isAbcdOdeSolution hbd hlam hsig hm)

/-- Both components of the fourth-degree $c = 0$ traveling-wave family are periodic in `ξ` with
period `4 * legendreK m / lam` when `0 < lam` and `m ∈ (0, 1)`. -/
theorem soln421_periodic {a b d lam m sig : ℝ}
    (hlam : 0 < lam) (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    Function.Periodic (cnoidalEval (soln421J a b d lam m sig) 4 lam m) (4 * legendreK m / lam) ∧
      Function.Periodic (cnoidalEval (soln421K a b d lam m sig) 4 lam m)
        (4 * legendreK m / lam) := by
  have hm_sq : m ^ 2 < 1 := by nlinarith [hm.1, hm.2]
  exact ⟨cnoidalEval_periodic hm_sq hlam.ne' _ 4, cnoidalEval_periodic hm_sq hlam.ne' _ 4⟩

/-! ### Counterexample for the misprinted `-32` leading coefficient in `j₀` -/

/-- Constant-term elevation coefficient with the misprinted `-32` leading numerator coefficient
for the fourth-degree $c = 0$ traveling-wave family. -/
def soln421PrintedJ0 (a b d lam m sig : ℝ) : ℝ :=
  (-32 * b * lam ^ 4 * sig ^ 4 * (4 * b - d) ^ 2 * (5 * b - 3 * d) *
      (11 * m ^ 4 - 11 * m ^ 2 - 4) +
    3 * sig ^ 2 * (4 * b - d) * (3 * d - 4 * b * (3 + 5 * a * lam ^ 2 * (2 * m ^ 2 - 1))) +
    9 * a ^ 2) / (9 * sig ^ 2 * (4 * b - d) ^ 2)

/-- Elevation cnoidal coefficient sequence obtained by replacing `soln421J a b d lam m sig 0` with
`soln421PrintedJ0 a b d lam m sig`. -/
def soln421PrintedJ (a b d lam m sig : ℝ) : ℕ → ℝ
  | 0 => soln421PrintedJ0 a b d lam m sig
  | r => soln421J a b d lam m sig r

/-- Evaluation of `soln421PrintedJ` at index `0`. -/
@[simp]
theorem soln421PrintedJ_zero (a b d lam m sig : ℝ) :
    soln421PrintedJ a b d lam m sig 0 = soln421PrintedJ0 a b d lam m sig :=
  rfl

/-- Evaluation of `soln421PrintedJ` at positive indices `r + 1`. -/
@[simp]
theorem soln421PrintedJ_succ (a b d lam m sig : ℝ) (r : ℕ) :
    soln421PrintedJ a b d lam m sig (r + 1) = soln421J a b d lam m sig (r + 1) :=
  rfl

private lemma isAbcdParams_one_neg_one_zero_third : IsAbcdParams 1 (-1) 0 (1 / 3) := by
  refine ⟨√(1 / 3), ⟨Real.sqrt_nonneg _, ?_⟩, ?_, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-- At the admissible parameters `a = 1`, `b = -1`, `c = 0`, `d = 1 / 3`, `lam = 1 / 2`,
`m = 1 / 2`, and `sig = -2`, replacing `j₀` by `soln421PrintedJ0` leaves `abcdCoeff1 ... 1`
nonzero and fails to solve the traveling-wave $abcd$-ODE system. -/
theorem soln421_printed_counterexample :
    IsAbcdParams 1 (-1) 0 (1 / 3) ∧
      (4 * (-1 : ℝ) - 1 / 3 ≠ 0 ∧ (0 : ℝ) < 1 / 2 ∧ (-2 : ℝ) ≠ 0 ∧
        (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) ∧
      abcdCoeff1 (soln421PrintedJ 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2))
        (soln421K 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2)) 4 1 (-1) (1 / 2) (1 / 2) (-2) 1 ≠ 0 ∧
      ¬ IsAbcdOdeSolution 1 (-1) 0 (1 / 3) (-2)
        (cnoidalEval (soln421PrintedJ 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2)) 4 (1 / 2) (1 / 2))
        (cnoidalEval (soln421K 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2)) 4 (1 / 2) (1 / 2)) := by
  have hcoeff1 :
      abcdCoeff1 (soln421PrintedJ 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2))
        (soln421K 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2)) 4 1 (-1) (1 / 2) (1 / 2) (-2) 1 ≠ 0 := by
    rw [abcdCoeff1_four_even_one _ _
      (soln421K_one 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2))
      (soln421K_four 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2))]
    simp only [soln421PrintedJ_zero, soln421PrintedJ0, soln421PrintedJ_succ,
      soln421K_zero, soln421K_two]
    norm_num
  refine ⟨isAbcdParams_one_neg_one_zero_third, by norm_num, hcoeff1, fun hode ↦ ?_⟩
  have hzero :=
    (isAbcdOdeSolution_cnoidalEval_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (by norm_num : ((1 / 2 : ℝ)) ^ 2 ≤ 1) _ _ 4).mp hode 1 (by decide)
  exact hcoeff1 hzero.1

/-! ### Non-vacuity checks for the fourth-degree $c = 0$ family -/

/-- Non-vacuity and parameter admissibility check for the fourth-degree $c = 0$ family at
`lam = 1 / 2`, `m = 1 / 2`, `sig = -2`, `a = 1`, `b = -1`, and `d = 1 / 3`. -/
theorem fig421a_valid :
    IsAbcdParams 1 (-1) 0 (1 / 3) ∧
      (4 * (-1 : ℝ) - 1 / 3 ≠ 0 ∧ (0 : ℝ) < 1 / 2 ∧ (-2 : ℝ) ≠ 0 ∧
        (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) ∧
      IsAbcdOdeSolution 1 (-1) 0 (1 / 3) (-2)
        (cnoidalEval (soln421J 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2)) 4 (1 / 2) (1 / 2))
        (cnoidalEval (soln421K 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2)) 4 (1 / 2) (1 / 2)) ∧
      IsAbcdPdeSolution 1 (-1) 0 (1 / 3)
        (fun x t ↦ cnoidalEval (soln421J 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2))
          4 (1 / 2) (1 / 2) (x - (-2) * t))
        (fun x t ↦ cnoidalEval (soln421K 1 (-1) (1 / 3) (1 / 2) (1 / 2) (-2))
          4 (1 / 2) (1 / 2) (x - (-2) * t)) := by
  have hhyp : 4 * (-1 : ℝ) - 1 / 3 ≠ 0 ∧ (0 : ℝ) < 1 / 2 ∧ (-2 : ℝ) ≠ 0 ∧
      (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
    norm_num
  exact ⟨isAbcdParams_one_neg_one_zero_third, hhyp,
    soln421_isAbcdOdeSolution hhyp.1 hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2,
    soln421_isAbcdPdeSolution hhyp.1 hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2⟩

/-- Non-vacuity and coupled-BBM admissibility check for the fourth-degree $c = 0$ family at
`lam = 1`, `m = 9 / 10`, `sig = 1`, `a = 0`, `b = 1 / 6`, and `d = 1 / 6`. -/
theorem fig421b_valid :
    IsAbcdParams 0 (1 / 6) 0 (1 / 6) ∧
      (4 * (1 / 6 : ℝ) - 1 / 6 ≠ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧
        (9 / 10 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) ∧
      IsAbcdOdeSolution 0 (1 / 6) 0 (1 / 6) 1
        (cnoidalEval (soln421J 0 (1 / 6) (1 / 6) 1 (9 / 10) 1) 4 1 (9 / 10))
        (cnoidalEval (soln421K 0 (1 / 6) (1 / 6) 1 (9 / 10) 1) 4 1 (9 / 10)) ∧
      IsAbcdPdeSolution 0 (1 / 6) 0 (1 / 6)
        (fun x t ↦ cnoidalEval (soln421J 0 (1 / 6) (1 / 6) 1 (9 / 10) 1)
          4 1 (9 / 10) (x - 1 * t))
        (fun x t ↦ cnoidalEval (soln421K 0 (1 / 6) (1 / 6) 1 (9 / 10) 1)
          4 1 (9 / 10) (x - 1 * t)) := by
  have hhyp : 4 * (1 / 6 : ℝ) - 1 / 6 ≠ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧
      (9 / 10 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
    norm_num
  exact ⟨coupledBBM_isAbcdParams, hhyp,
    soln421_isAbcdOdeSolution hhyp.1 hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2,
    soln421_isAbcdPdeSolution hhyp.1 hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2⟩

/-! ### Second-degree $c = 0$ family (`b - 2 * d ≠ 0`) -/

/-- Surface-elevation cnoidal coefficient sequence for the second-degree $c = 0$ traveling-wave
family when `b - 2 * d ≠ 0`. -/
def soln422J (a b d lam m sig : ℝ) : ℕ → ℝ
  | 0 => (a ^ 2 - sig ^ 2 * (b - 2 * d) *
        (b - 2 * d * (1 + 2 * a * lam ^ 2 * (2 * m ^ 2 - 1)))) /
      (sig ^ 2 * (b - 2 * d) ^ 2)
  | 2 => -12 * a * d * lam ^ 2 * m ^ 2 / (b - 2 * d)
  | _ => 0

/-- Horizontal-velocity cnoidal coefficient sequence for the second-degree $c = 0$ traveling-wave
family when `b - 2 * d ≠ 0`. -/
def soln422K (a b d lam m sig : ℝ) : ℕ → ℝ
  | 0 => (a + sig ^ 2 * (b - 2 * d) * (1 - 4 * d * lam ^ 2 * (2 * m ^ 2 - 1))) /
      (sig * (b - 2 * d))
  | 2 => 12 * d * lam ^ 2 * m ^ 2 * sig
  | _ => 0

/-- Evaluation of `soln422J` at index `0`. -/
@[simp]
theorem soln422J_zero (a b d lam m sig : ℝ) :
    soln422J a b d lam m sig 0 =
      (a ^ 2 - sig ^ 2 * (b - 2 * d) *
          (b - 2 * d * (1 + 2 * a * lam ^ 2 * (2 * m ^ 2 - 1)))) /
        (sig ^ 2 * (b - 2 * d) ^ 2) :=
  rfl

/-- Evaluation of `soln422J` at index `1`. -/
@[simp]
theorem soln422J_one (a b d lam m sig : ℝ) : soln422J a b d lam m sig 1 = 0 :=
  rfl

/-- Evaluation of `soln422J` at index `2`. -/
@[simp]
theorem soln422J_two (a b d lam m sig : ℝ) :
    soln422J a b d lam m sig 2 = -12 * a * d * lam ^ 2 * m ^ 2 / (b - 2 * d) :=
  rfl

/-- Vanishing of `soln422J` at indices `r + 3`. -/
@[simp]
theorem soln422J_add_three (a b d lam m sig : ℝ) (r : ℕ) :
    soln422J a b d lam m sig (r + 3) = 0 :=
  rfl

/-- Evaluation of `soln422K` at index `0`. -/
@[simp]
theorem soln422K_zero (a b d lam m sig : ℝ) :
    soln422K a b d lam m sig 0 =
      (a + sig ^ 2 * (b - 2 * d) * (1 - 4 * d * lam ^ 2 * (2 * m ^ 2 - 1))) /
        (sig * (b - 2 * d)) :=
  rfl

/-- Evaluation of `soln422K` at index `1`. -/
@[simp]
theorem soln422K_one (a b d lam m sig : ℝ) : soln422K a b d lam m sig 1 = 0 :=
  rfl

/-- Evaluation of `soln422K` at index `2`. -/
@[simp]
theorem soln422K_two (a b d lam m sig : ℝ) :
    soln422K a b d lam m sig 2 = 12 * d * lam ^ 2 * m ^ 2 * sig :=
  rfl

/-- Vanishing of `soln422K` at indices `r + 3`. -/
@[simp]
theorem soln422K_add_three (a b d lam m sig : ℝ) (r : ℕ) :
    soln422K a b d lam m sig (r + 3) = 0 :=
  rfl

/-- The second-degree $c = 0$ cnoidal family solves the traveling-wave $abcd$-ODE system
whenever `b - 2 * d ≠ 0`, `0 < lam`, `sig ≠ 0`, and `m ∈ (0, 1]`. -/
theorem soln422_isAbcdOdeSolution {a b d lam m sig : ℝ}
    (hbd : b - 2 * d ≠ 0) (hlam : 0 < lam) (hsig : sig ≠ 0) (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    IsAbcdOdeSolution a b 0 d sig
      (cnoidalEval (soln422J a b d lam m sig) 2 lam m)
      (cnoidalEval (soln422K a b d lam m sig) 2 lam m) := by
  have hm_sq : m ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2]
  have hbd' : b - d * 2 ≠ 0 := fun h ↦ hbd (by linear_combination h)
  refine (isAbcdOdeSolution_cnoidalEval_iff hlam.ne' hm_sq _ _ 2).mpr fun q hq ↦ ?_
  interval_cases q
  · rw [abcdCoeff1_two_zero, abcdCoeff2_two_zero]
    simp [soln422J_one, soln422K_one]
  · rw [abcdCoeff1_two_one, abcdCoeff2_two_one]
    simp only [soln422J_zero, soln422J_one, soln422J_two,
      soln422K_zero, soln422K_one, soln422K_two]
    constructor <;> field
  · rw [abcdCoeff1_two_two, abcdCoeff2_two_two]
    simp [soln422J_one, soln422K_one]
  · rw [abcdCoeff1_two_three, abcdCoeff2_two_three]
    simp only [soln422J_two, soln422K_two]
    constructor <;> field
  · simp only [abcdCoeff1_def, abcdCoeff2_def, quadCoeff_def, thirdDerivCoeff_def, sum_range_succ]
    norm_num

/-- The second-degree $c = 0$ traveling-wave family solves the Boussinesq $abcd$-PDE system on
`ℝ × ℝ` whenever `b - 2 * d ≠ 0`, `0 < lam`, `sig ≠ 0`, and `m ∈ (0, 1]`. -/
theorem soln422_isAbcdPdeSolution {a b d lam m sig : ℝ}
    (hbd : b - 2 * d ≠ 0) (hlam : 0 < lam) (hsig : sig ≠ 0) (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    IsAbcdPdeSolution a b 0 d
      (fun x t ↦ cnoidalEval (soln422J a b d lam m sig) 2 lam m (x - sig * t))
      (fun x t ↦ cnoidalEval (soln422K a b d lam m sig) 2 lam m (x - sig * t)) :=
  isAbcdPdeSolution_of_isAbcdOdeSolution (soln422_isAbcdOdeSolution hbd hlam hsig hm)

/-- Both components of the second-degree $c = 0$ traveling-wave family are periodic in `ξ` with
period `4 * legendreK m / lam` when `0 < lam` and `m ∈ (0, 1)`. -/
theorem soln422_periodic {a b d lam m sig : ℝ}
    (hlam : 0 < lam) (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    Function.Periodic (cnoidalEval (soln422J a b d lam m sig) 2 lam m) (4 * legendreK m / lam) ∧
      Function.Periodic (cnoidalEval (soln422K a b d lam m sig) 2 lam m)
        (4 * legendreK m / lam) := by
  have hm_sq : m ^ 2 < 1 := by nlinarith [hm.1, hm.2]
  exact ⟨cnoidalEval_periodic hm_sq hlam.ne' _ 2, cnoidalEval_periodic hm_sq hlam.ne' _ 2⟩

/-! ### Non-vacuity checks for the second-degree $c = 0$ family -/

/-- Non-vacuity check for the second-degree $c = 0$ family at `lam = 1`, `m = 1 / √2`, `sig = -1`,
`a = -11 / 3`, `b = 2`, and `d = 2`. -/
theorem fig422a_valid :
    ((-11 / 3 : ℝ) + 2 + 0 + 2 = 1 / 3) ∧
      ((2 : ℝ) - 2 * 2 ≠ 0 ∧ (0 : ℝ) < 1 ∧ (-1 : ℝ) ≠ 0 ∧
        (1 / √2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) ∧
      IsAbcdOdeSolution (-11 / 3) 2 0 2 (-1)
        (cnoidalEval (soln422J (-11 / 3) 2 2 1 (1 / √2) (-1)) 2 1 (1 / √2))
        (cnoidalEval (soln422K (-11 / 3) 2 2 1 (1 / √2) (-1)) 2 1 (1 / √2)) ∧
      IsAbcdPdeSolution (-11 / 3) 2 0 2
        (fun x t ↦ cnoidalEval (soln422J (-11 / 3) 2 2 1 (1 / √2) (-1))
          2 1 (1 / √2) (x - (-1) * t))
        (fun x t ↦ cnoidalEval (soln422K (-11 / 3) 2 2 1 (1 / √2) (-1))
          2 1 (1 / √2) (x - (-1) * t)) := by
  have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm_mem : (1 / √2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hsqrt_pos, ((div_lt_one hsqrt_pos).mpr hsqrt_gt).le⟩
  have hhyp : (2 : ℝ) - 2 * 2 ≠ 0 ∧ (0 : ℝ) < 1 ∧ (-1 : ℝ) ≠ 0 ∧
      (1 / √2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by norm_num, by norm_num, by norm_num, hm_mem⟩
  exact ⟨by norm_num, hhyp,
    soln422_isAbcdOdeSolution hhyp.1 hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2,
    soln422_isAbcdPdeSolution hhyp.1 hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2⟩

/-- Non-vacuity check for the second-degree $c = 0$ family at `lam = 2`, `m = 3 / 4`,
`sig = 1 / 8`, `a = 0`, `b = -5 / 3`, and `d = 2`. -/
theorem fig422b_valid :
    ((0 : ℝ) + (-5 / 3) + 0 + 2 = 1 / 3) ∧
      ((-5 / 3 : ℝ) - 2 * 2 ≠ 0 ∧ (0 : ℝ) < 2 ∧ (1 / 8 : ℝ) ≠ 0 ∧
        (3 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) ∧
      IsAbcdOdeSolution 0 (-5 / 3) 0 2 (1 / 8)
        (cnoidalEval (soln422J 0 (-5 / 3) 2 2 (3 / 4) (1 / 8)) 2 2 (3 / 4))
        (cnoidalEval (soln422K 0 (-5 / 3) 2 2 (3 / 4) (1 / 8)) 2 2 (3 / 4)) ∧
      IsAbcdPdeSolution 0 (-5 / 3) 0 2
        (fun x t ↦ cnoidalEval (soln422J 0 (-5 / 3) 2 2 (3 / 4) (1 / 8))
          2 2 (3 / 4) (x - (1 / 8) * t))
        (fun x t ↦ cnoidalEval (soln422K 0 (-5 / 3) 2 2 (3 / 4) (1 / 8))
          2 2 (3 / 4) (x - (1 / 8) * t)) := by
  have hhyp : (-5 / 3 : ℝ) - 2 * 2 ≠ 0 ∧ (0 : ℝ) < 2 ∧ (1 / 8 : ℝ) ≠ 0 ∧
      (3 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
    norm_num
  exact ⟨by norm_num, hhyp,
    soln422_isAbcdOdeSolution hhyp.1 hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2,
    soln422_isAbcdPdeSolution hhyp.1 hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2⟩

end Papers.arxiv_2402_16756

end
