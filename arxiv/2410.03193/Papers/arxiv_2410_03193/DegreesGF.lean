module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.Degrees
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic

/-!
# Bivariate Degree Generating Functions and Table 2 for Horadam Cubes

This module formalizes the bivariate generating functions, the coupled $\Delta^0(x, y)$ functional
systems, and the concrete degree tables from Section 6 of Luka Podrug, *"Horadam cubes"*
(`arXiv:2410.03193v1`), under standard Lean axioms:

* the bivariate degree generating functions `degreeGF` ($\Delta(x, y)$) and `degreeZeroGF`
  ($\Delta^0(x, y)$) in `PowerSeries (Polynomial ℤ)`, with denominators `degreeGFDenomTwoLe`
  ($a \ge 2$) and `degreeGFDenomOne` ($a = 1$);
* the coupled $\Delta^0$ systems (`degreeGF_system_two_le`, `degreeGF_system_one`), deriving
  Equations (6.3) and (6.4) both from the coupled systems (`denom_mul_degreeGF_two_le_of_system`,
  `denom_mul_degreeGF_one_of_system`) and via `PowerSeries.invOfUnit`
  (`degreeGF_two_le_eq_invOfUnit`, `degreeGF_one_eq_mul_invOfUnit`);
* literal field-inverse (`⁻¹`) generating functions in `PowerSeries (RatFunc ℚ)`
  (`degreeGFRatFunc_two_le_eq_inv`, `degreeGFRatFunc_one_eq_mul_inv`);
* explicit verification of Table 2 (`table2_one_two`, `table2_two_two`, `table2_three_two`) for
  $(a, b) \in \{(1, 2), (2, 2), (3, 2)\}$ and $n = 1, \dots, 5$.

## Main declarations

* `Papers.arxiv_2410_03193.degreeGF`, `Papers.arxiv_2410_03193.degreeZeroGF`,
  `Papers.arxiv_2410_03193.degreeGFDenomTwoLe`, `Papers.arxiv_2410_03193.degreeGFDenomOne`
* `Papers.arxiv_2410_03193.degreeGF_system_two_le`,
  `Papers.arxiv_2410_03193.denom_mul_degreeGF_two_le`,
  `Papers.arxiv_2410_03193.degreeGF_two_le_eq_invOfUnit`
* `Papers.arxiv_2410_03193.degreeGF_system_one`,
  `Papers.arxiv_2410_03193.denom_mul_degreeGF_one`,
  `Papers.arxiv_2410_03193.degreeGF_one_eq_mul_invOfUnit`
* `Papers.arxiv_2410_03193.degreeGFRatFunc`,
  `Papers.arxiv_2410_03193.degreeGFRatFunc_two_le_eq_inv`,
  `Papers.arxiv_2410_03193.degreeGFRatFunc_one_eq_mul_inv`
* `Papers.arxiv_2410_03193.table2_one_two`, `Papers.arxiv_2410_03193.table2_two_two`,
  `Papers.arxiv_2410_03193.table2_three_two`

## Source correspondence

Corresponds to Section 6 lines 887–960 of `main.tex`
(`arXiv:2410.03193v1`), including Equations
`\label{eq: Horadam_generating dunction_distribution of degrees a>=2}` (6.3),
`\label{eq: Horadam_generating dunction_distribution of degrees a=1}` (6.4), the $\Delta^0(x, y)$
systems, and Table `\label{table:Horadam_distribution of degrees}` (Table 2).

## Formalization notes

* In `main.tex` line 932 (Table 2, $a = 1, b = 2$, row $n = 1$), $\Delta_{1,1}$ is misprinted as
  $1$; the true values are $\Delta_{1,0} = 1$ and $\Delta_{1,1} = 0$ (`table2_one_two`).
-/

public section

namespace Papers.arxiv_2410_03193

/-! ### 1. Bivariate generating function definitions -/

/-- Bivariate degree generating function $\Delta(x, y) = \sum_{n \ge 0} \Delta_n(y) x^n$
in `PowerSeries (Polynomial ℤ)`, where `Polynomial.X` stands for $y$ and `PowerSeries.X`
stands for $x$. -/
noncomputable def degreeGF (a b : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ degreePoly a b n

/-- Definitional unfolding of `degreeGF`. -/
theorem degreeGF_def (a b : ℕ) :
    degreeGF a b = PowerSeries.mk fun n ↦ degreePoly a b n := by
  rfl

/-- The `n`-th coefficient of `degreeGF a b` is `degreePoly a b n`. -/
@[simp, grind =]
theorem coeff_degreeGF (a b n : ℕ) :
    PowerSeries.coeff n (degreeGF a b) = degreePoly a b n := by
  rw [degreeGF_def, PowerSeries.coeff_mk]

/-- Bivariate partial degree generating function $\Delta^0(x, y) = \sum_{n \ge 1} \Delta^0_n(y) x^n$
counting vertices starting with `0` not followed by `a ≤ l`. -/
noncomputable def degreeZeroGF (a b : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ degreeZeroPoly a b n

/-- Definitional unfolding of `degreeZeroGF`. -/
theorem degreeZeroGF_def (a b : ℕ) :
    degreeZeroGF a b = PowerSeries.mk fun n ↦ degreeZeroPoly a b n := by
  rfl

/-- The `n`-th coefficient of `degreeZeroGF a b` is `degreeZeroPoly a b n`. -/
@[simp, grind =]
theorem coeff_degreeZeroGF (a b n : ℕ) :
    PowerSeries.coeff n (degreeZeroGF a b) = degreeZeroPoly a b n := by
  rw [degreeZeroGF_def, PowerSeries.coeff_mk]

/-- Denominator power series for Equation (6.3) ($a \ge 2, b \ge 1$):
$1 - (2y + (a - 2)y^2)x - (y + (b - 2)y^2 + y^3)x^2$. -/
noncomputable def degreeGFDenomTwoLe (a b : ℕ) : PowerSeries (Polynomial ℤ) :=
  1 - PowerSeries.C (2 * Polynomial.X + Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2) *
        PowerSeries.X -
    PowerSeries.C (Polynomial.X + Polynomial.C ((b : ℤ) - 2) * Polynomial.X ^ 2 +
        Polynomial.X ^ 3) * PowerSeries.X ^ 2

/-- Definitional unfolding of `degreeGFDenomTwoLe`. -/
theorem degreeGFDenomTwoLe_def (a b : ℕ) :
    degreeGFDenomTwoLe a b =
      1 - PowerSeries.C (2 * Polynomial.X + Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2) *
            PowerSeries.X -
        PowerSeries.C (Polynomial.X + Polynomial.C ((b : ℤ) - 2) * Polynomial.X ^ 2 +
            Polynomial.X ^ 3) * PowerSeries.X ^ 2 := by
  rfl

/-- The constant coefficient in `x` of `degreeGFDenomTwoLe a b` is `1`. -/
@[simp, grind =]
theorem constantCoeff_degreeGFDenomTwoLe (a b : ℕ) :
    PowerSeries.constantCoeff (degreeGFDenomTwoLe a b) = 1 := by
  rw [degreeGFDenomTwoLe_def]
  simp

/-- Denominator power series for Equation (6.4) ($a = 1, b \ge 1$):
$1 - y x - (y + (b - 1)y^2)x^2 - (y + (b - 2)y^2 - (b - 1)y^3)x^3$. -/
noncomputable def degreeGFDenomOne (b : ℕ) : PowerSeries (Polynomial ℤ) :=
  1 - PowerSeries.C Polynomial.X * PowerSeries.X -
    PowerSeries.C (Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2) *
      PowerSeries.X ^ 2 -
    PowerSeries.C (Polynomial.X + Polynomial.C ((b : ℤ) - 2) * Polynomial.X ^ 2 -
        Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 3) * PowerSeries.X ^ 3

/-- Definitional unfolding of `degreeGFDenomOne`. -/
theorem degreeGFDenomOne_def (b : ℕ) :
    degreeGFDenomOne b =
      1 - PowerSeries.C Polynomial.X * PowerSeries.X -
        PowerSeries.C (Polynomial.X + Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2) *
          PowerSeries.X ^ 2 -
        PowerSeries.C (Polynomial.X + Polynomial.C ((b : ℤ) - 2) * Polynomial.X ^ 2 -
            Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 3) * PowerSeries.X ^ 3 := by
  rfl

/-- The constant coefficient in `x` of `degreeGFDenomOne b` is `1`. -/
@[simp, grind =]
theorem constantCoeff_degreeGFDenomOne (b : ℕ) :
    PowerSeries.constantCoeff (degreeGFDenomOne b) = 1 := by
  rw [degreeGFDenomOne_def]
  simp

/-! ### 2. Coupled $\Delta^0$ system and Equation (6.3) for $a \ge 2, b \ge 1$ -/

private lemma degreeZeroGF_eq_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    degreeZeroGF a b =
      PowerSeries.C Polynomial.X * (PowerSeries.X * degreeGF a b) +
        PowerSeries.C (Polynomial.X ^ 3 - Polynomial.X ^ 2) *
          (PowerSeries.X * (PowerSeries.X * degreeGF a b)) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_degreeZeroGF, LinearMap.map_add, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | m
  · simp only [degreeZeroPoly_zero, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
  · simp only [degreeZeroPoly_one_of_two_le ha b, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, coeff_degreeGF, degreePoly_zero, mul_one, mul_zero, add_zero]
  · simp only [PowerSeries.coeff_succ_X_mul, coeff_degreeGF]
    exact degreeZeroPoly_two_le_succ ha hb m

/-- Coupled $\Delta^0(x, y)$ functional system (`main.tex` lines 908–909) for $a \ge 2, b \ge 1$. -/
theorem degreeGF_system_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    degreeGF a b =
      1 + degreeZeroGF a b +
        (PowerSeries.C (Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2 + Polynomial.X) *
            PowerSeries.X +
          PowerSeries.C (Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 + Polynomial.X) *
            PowerSeries.X ^ 2) * degreeGF a b ∧
      degreeZeroGF a b =
        PowerSeries.C Polynomial.X * PowerSeries.X *
          (1 + degreeZeroGF a b +
            (PowerSeries.C (Polynomial.C ((a : ℤ) - 1) * Polynomial.X ^ 2) * PowerSeries.X +
              PowerSeries.C (Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 + Polynomial.X) *
                PowerSeries.X ^ 2) * degreeGF a b) := by
  have h1 :
      degreeGF a b =
        1 + degreeZeroGF a b +
          (PowerSeries.C (Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2 + Polynomial.X) *
              PowerSeries.X +
            PowerSeries.C (Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 + Polynomial.X) *
              PowerSeries.X ^ 2) * degreeGF a b := by
    have hexp :
        (PowerSeries.C (Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2 + Polynomial.X) *
              PowerSeries.X +
            PowerSeries.C (Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 + Polynomial.X) *
              PowerSeries.X ^ 2) * degreeGF a b =
          PowerSeries.C (Polynomial.C ((a : ℤ) - 2) * Polynomial.X ^ 2 + Polynomial.X) *
              (PowerSeries.X * degreeGF a b) +
            PowerSeries.C (Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 + Polynomial.X) *
              (PowerSeries.X * (PowerSeries.X * degreeGF a b)) := by
      ring
    apply PowerSeries.ext
    intro n
    rw [hexp]
    simp only [coeff_degreeGF, LinearMap.map_add, PowerSeries.coeff_one, coeff_degreeZeroGF,
      PowerSeries.coeff_C_mul]
    rcases n with _ | _ | m
    · simp only [↓reduceIte, degreePoly_zero, degreeZeroPoly_zero, PowerSeries.coeff_zero_X_mul,
        mul_zero, add_zero]
    · simp only [one_ne_zero, ↓reduceIte, zero_add,
        degreeZeroPoly_one_of_two_le ha b, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul, coeff_degreeGF, degreePoly_zero, mul_one, mul_zero, add_zero,
        degreePoly_one_of_two_le ha b]
      ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
        PowerSeries.coeff_succ_X_mul, coeff_degreeGF]
      rw [show m + 1 + 1 = m + 2 from rfl, degreePoly_recurrence_two_le ha hb m,
        degreeZeroPoly_two_le_succ ha hb m]
      simp only [map_sub, map_natCast, map_ofNat, map_one]
      ring
  refine ⟨h1, ?_⟩
  have hzero := degreeZeroGF_eq_two_le ha hb
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one]
    at h1 hzero ⊢
  linear_combination hzero + PowerSeries.C Polynomial.X * PowerSeries.X * h1

/-- Derivation of Equation (6.3) directly from the coupled $\Delta^0$ system
`degreeGF_system_two_le`. -/
theorem denom_mul_degreeGF_two_le_of_system {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    degreeGFDenomTwoLe a b * degreeGF a b = 1 := by
  obtain ⟨h1, h2⟩ := degreeGF_system_two_le ha hb
  rw [degreeGFDenomTwoLe_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one] at h1 h2 ⊢
  linear_combination h1 + h2 - PowerSeries.C Polynomial.X * PowerSeries.X * h1

/-- Polynomial-denominator identity for Equation (6.3) ($a \ge 2, b \ge 1$):
`degreeGFDenomTwoLe a b * degreeGF a b = 1`. -/
theorem denom_mul_degreeGF_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    degreeGFDenomTwoLe a b * degreeGF a b = 1 :=
  denom_mul_degreeGF_two_le_of_system ha hb

/-- Generating-function inversion for Equation (6.3) ($a \ge 2, b \ge 1$) in
`PowerSeries (Polynomial ℤ)`. -/
theorem degreeGF_two_le_eq_invOfUnit {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    degreeGF a b = PowerSeries.invOfUnit (degreeGFDenomTwoLe a b) 1 := by
  have hinv :
      PowerSeries.invOfUnit (degreeGFDenomTwoLe a b) 1 * degreeGFDenomTwoLe a b = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (constantCoeff_degreeGFDenomTwoLe a b)
  calc
    degreeGF a b = 1 * degreeGF a b := (one_mul _).symm
    _ = (PowerSeries.invOfUnit (degreeGFDenomTwoLe a b) 1 * degreeGFDenomTwoLe a b) *
          degreeGF a b := by rw [hinv]
    _ = PowerSeries.invOfUnit (degreeGFDenomTwoLe a b) 1 *
          (degreeGFDenomTwoLe a b * degreeGF a b) := mul_assoc _ _ _
    _ = PowerSeries.invOfUnit (degreeGFDenomTwoLe a b) 1 := by
      rw [denom_mul_degreeGF_two_le ha hb, mul_one]

/-! ### 3. Coupled $\Delta^0$ system and Equation (6.4) for $a = 1, b \ge 1$ -/

/-- Coupled $\Delta^0(x, y)$ functional system (`main.tex` lines 918–919) for $a = 1, b \ge 1$. -/
theorem degreeGF_system_one {b : ℕ} (hb : 1 ≤ b) :
    degreeGF 1 b =
      1 + degreeZeroGF 1 b +
        PowerSeries.C (Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 + Polynomial.X) *
          PowerSeries.X ^ 2 * degreeGF 1 b ∧
      degreeZeroGF 1 b =
        PowerSeries.X *
          (1 + PowerSeries.C Polynomial.X * degreeZeroGF 1 b +
            PowerSeries.C (Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 + Polynomial.X) *
              PowerSeries.X ^ 2 * degreeGF 1 b) := by
  constructor
  · have hexp :
        PowerSeries.C (Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 + Polynomial.X) *
            PowerSeries.X ^ 2 * degreeGF 1 b =
          PowerSeries.C (Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 + Polynomial.X) *
            (PowerSeries.X * (PowerSeries.X * degreeGF 1 b)) := by
      ring
    apply PowerSeries.ext
    intro n
    rw [hexp]
    simp only [coeff_degreeGF, LinearMap.map_add, PowerSeries.coeff_one, coeff_degreeZeroGF,
      PowerSeries.coeff_C_mul]
    rcases n with _ | _ | m
    · simp only [↓reduceIte, degreePoly_zero, degreeZeroPoly_zero, PowerSeries.coeff_zero_X_mul,
        mul_zero, add_zero]
    · simp only [one_ne_zero, ↓reduceIte, zero_add,
        degreePoly_one_of_one, degreeZeroPoly_one_of_one, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
        PowerSeries.coeff_succ_X_mul, coeff_degreeGF]
      rw [show m + 1 + 1 = m + 2 from rfl, degreePoly_one_split hb m]
      ring
  · have hexp :
        PowerSeries.X *
            (1 + PowerSeries.C Polynomial.X * degreeZeroGF 1 b +
              PowerSeries.C (Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 + Polynomial.X) *
                PowerSeries.X ^ 2 * degreeGF 1 b) =
          PowerSeries.X +
            PowerSeries.C Polynomial.X * (PowerSeries.X * degreeZeroGF 1 b) +
            PowerSeries.C (Polynomial.C ((b : ℤ) - 1) * Polynomial.X ^ 2 + Polynomial.X) *
              (PowerSeries.X * (PowerSeries.X * (PowerSeries.X * degreeGF 1 b))) := by
      ring
    apply PowerSeries.ext
    intro n
    rw [hexp]
    simp only [coeff_degreeZeroGF, LinearMap.map_add, PowerSeries.coeff_X,
      PowerSeries.coeff_C_mul]
    rcases n with _ | _ | _ | m
    · simp only [zero_ne_one, ↓reduceIte, degreeZeroPoly_zero, PowerSeries.coeff_zero_X_mul,
        mul_zero, add_zero]
    · simp only [zero_add, ↓reduceIte, degreeZeroPoly_one_of_one, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul, coeff_degreeZeroGF, degreeZeroPoly_zero, mul_zero, add_zero]
    · have h2 : degreeZeroPoly 1 b 2 = Polynomial.X := by
        have hsplit := degreePoly_one_split hb 0
        rw [degreePoly_two_of_one hb, degreePoly_zero, mul_one] at hsplit
        linear_combination -hsplit
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, coeff_degreeZeroGF,
        degreeZeroPoly_one_of_one, mul_one, mul_zero, zero_add, add_zero]
      rw [show 1 + 1 = 2 from rfl, h2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
      simp only [PowerSeries.coeff_succ_X_mul, coeff_degreeZeroGF, coeff_degreeGF, zero_add]
      rw [show m + 1 + 1 + 1 = m + 3 from rfl, degreeZeroPoly_one_step hb m]
      ring

/-- Derivation of Equation (6.4) directly from the coupled $\Delta^0$ system
`degreeGF_system_one`. -/
theorem denom_mul_degreeGF_one_of_system {b : ℕ} (hb : 1 ≤ b) :
    degreeGFDenomOne b * degreeGF 1 b = 1 - PowerSeries.C (Polynomial.X - 1) * PowerSeries.X := by
  obtain ⟨h1, h2⟩ := degreeGF_system_one hb
  rw [degreeGFDenomOne_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one] at h1 h2 ⊢
  linear_combination (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * h1 + h2

/-- Polynomial-denominator identity for Equation (6.4) ($a = 1, b \ge 1$):
`degreeGFDenomOne b * degreeGF 1 b = 1 - C (Y - 1) * X`. -/
theorem denom_mul_degreeGF_one {b : ℕ} (hb : 1 ≤ b) :
    degreeGFDenomOne b * degreeGF 1 b = 1 - PowerSeries.C (Polynomial.X - 1) * PowerSeries.X :=
  denom_mul_degreeGF_one_of_system hb

/-- Generating-function formula for Equation (6.4) ($a = 1, b \ge 1$) via
`PowerSeries.invOfUnit` in `PowerSeries (Polynomial ℤ)`. -/
theorem degreeGF_one_eq_mul_invOfUnit {b : ℕ} (hb : 1 ≤ b) :
    degreeGF 1 b =
      (1 - PowerSeries.C (Polynomial.X - 1) * PowerSeries.X) *
        PowerSeries.invOfUnit (degreeGFDenomOne b) 1 := by
  have hinv : degreeGFDenomOne b * PowerSeries.invOfUnit (degreeGFDenomOne b) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_degreeGFDenomOne b)
  calc
    degreeGF 1 b = degreeGF 1 b * 1 := (mul_one _).symm
    _ = degreeGF 1 b * (degreeGFDenomOne b * PowerSeries.invOfUnit (degreeGFDenomOne b) 1) := by
      rw [hinv]
    _ = (degreeGFDenomOne b * degreeGF 1 b) * PowerSeries.invOfUnit (degreeGFDenomOne b) 1 := by
      ring
    _ = (1 - PowerSeries.C (Polynomial.X - 1) * PowerSeries.X) *
          PowerSeries.invOfUnit (degreeGFDenomOne b) 1 := by
      rw [denom_mul_degreeGF_one hb]

/-! ### 4. Field-inverse (`⁻¹`) bivariate generating functions in `PowerSeries (RatFunc ℚ)` -/

/-- Ring homomorphism embedding `Polynomial ℤ` into `RatFunc ℚ`. -/
noncomputable def polyIntToRatFunc : Polynomial ℤ →+* RatFunc ℚ :=
  (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- Definitional unfolding of `polyIntToRatFunc`. -/
theorem polyIntToRatFunc_def :
    polyIntToRatFunc =
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
        (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
  rfl

/-- Image of `Polynomial.X` under `polyIntToRatFunc` is `RatFunc.X`. -/
@[simp, grind =]
theorem polyIntToRatFunc_X : polyIntToRatFunc Polynomial.X = RatFunc.X := by
  change algebraMap (Polynomial ℚ) (RatFunc ℚ)
    (Polynomial.map (Int.castRingHom ℚ) Polynomial.X) = RatFunc.X
  rw [Polynomial.map_X, RatFunc.algebraMap_X]

/-- Image of `Polynomial.C z` under `polyIntToRatFunc` is `RatFunc.C (z : ℚ)`. -/
@[grind =]
theorem polyIntToRatFunc_C (z : ℤ) :
    polyIntToRatFunc (Polynomial.C z) = RatFunc.C (z : ℚ) := by
  change algebraMap (Polynomial ℚ) (RatFunc ℚ)
    (Polynomial.map (Int.castRingHom ℚ) (Polynomial.C z)) = RatFunc.C (z : ℚ)
  rw [Polynomial.map_C, eq_intCast, RatFunc.algebraMap_C]

/-- Bivariate degree generating function $\Delta(x, y)$ viewed in `PowerSeries (RatFunc ℚ)`. -/
noncomputable def degreeGFRatFunc (a b : ℕ) : PowerSeries (RatFunc ℚ) :=
  PowerSeries.map polyIntToRatFunc (degreeGF a b)

/-- Definitional unfolding of `degreeGFRatFunc`. -/
theorem degreeGFRatFunc_def (a b : ℕ) :
    degreeGFRatFunc a b = PowerSeries.map polyIntToRatFunc (degreeGF a b) := by
  rfl

/-- The `n`-th coefficient of `degreeGFRatFunc a b` is `polyIntToRatFunc (degreePoly a b n)`. -/
@[simp, grind =]
theorem coeff_degreeGFRatFunc (a b n : ℕ) :
    PowerSeries.coeff n (degreeGFRatFunc a b) = polyIntToRatFunc (degreePoly a b n) := by
  rw [degreeGFRatFunc_def, PowerSeries.coeff_map, coeff_degreeGF]

/-- Equation (6.3) ($a \ge 2, b \ge 1$) with literal field inverse `⁻¹` in
`PowerSeries (RatFunc ℚ)`. -/
theorem degreeGFRatFunc_two_le_eq_inv {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    degreeGFRatFunc a b =
      (1 - PowerSeries.C (2 * RatFunc.X + RatFunc.C ((a : ℚ) - 2) * RatFunc.X ^ 2) *
            PowerSeries.X -
          PowerSeries.C (RatFunc.X + RatFunc.C ((b : ℚ) - 2) * RatFunc.X ^ 2 +
              RatFunc.X ^ 3) * PowerSeries.X ^ 2)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr ?_
  · simp only [map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X, mul_zero,
      zero_pow (by decide : 2 ≠ 0), sub_zero, ne_eq, one_ne_zero, not_false_eq_true]
  · rw [mul_comm]
    have hmap := congrArg (PowerSeries.map polyIntToRatFunc) (denom_mul_degreeGF_two_le ha hb)
    rw [map_mul, degreeGFDenomTwoLe_def] at hmap
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, map_natCast,
      PowerSeries.map_C, PowerSeries.map_X, polyIntToRatFunc_X] at hmap ⊢
    exact hmap

/-- Equation (6.4) ($a = 1, b \ge 1$) with literal field inverse `⁻¹` in
`PowerSeries (RatFunc ℚ)`. -/
theorem degreeGFRatFunc_one_eq_mul_inv {b : ℕ} (hb : 1 ≤ b) :
    degreeGFRatFunc 1 b =
      (1 - PowerSeries.C (RatFunc.X - 1) * PowerSeries.X) *
        (1 - PowerSeries.C RatFunc.X * PowerSeries.X -
          PowerSeries.C (RatFunc.X + RatFunc.C ((b : ℚ) - 1) * RatFunc.X ^ 2) *
            PowerSeries.X ^ 2 -
          PowerSeries.C (RatFunc.X + RatFunc.C ((b : ℚ) - 2) * RatFunc.X ^ 2 -
              RatFunc.C ((b : ℚ) - 1) * RatFunc.X ^ 3) * PowerSeries.X ^ 3)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr ?_
  · simp only [map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X, mul_zero,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), sub_zero, ne_eq, one_ne_zero,
      not_false_eq_true]
  · rw [mul_comm]
    have hmap := congrArg (PowerSeries.map polyIntToRatFunc) (denom_mul_degreeGF_one hb)
    rw [map_mul, degreeGFDenomOne_def] at hmap
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, map_natCast,
      PowerSeries.map_C, PowerSeries.map_X, polyIntToRatFunc_X] at hmap ⊢
    exact hmap

/-! ### 5. Table 2 verification for $(1, 2), (2, 2), (3, 2)$ and $n = 1, \dots, 5$ -/

/-- Exact degree polynomials and Table 2 counts for $\Pi^{1,2}_n$ ($n = 1, \dots, 5$).
Note that row $n = 1$ in `main.tex` line 932 misprints $\Delta_{1,1} = 1$; the true values are
$\Delta_{1,0} = 1$ and $\Delta_{1,1} = 0$. -/
theorem table2_one_two :
    (degreePoly 1 2 1 = 1 ∧
      degreePoly 1 2 2 = 2 * Polynomial.X + Polynomial.X ^ 2 ∧
      degreePoly 1 2 3 = 2 * Polynomial.X + 3 * Polynomial.X ^ 2 ∧
      degreePoly 1 2 4 =
        Polynomial.X + 4 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 + Polynomial.X ^ 4 ∧
      degreePoly 1 2 5 =
        5 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 4) ∧
    (degreeCount 1 2 1 0 = 1 ∧ degreeCount 1 2 1 1 = 0 ∧ degreeCount 1 2 1 2 = 0) ∧
    (degreeCount 1 2 2 1 = 2 ∧ degreeCount 1 2 2 2 = 1 ∧ degreeCount 1 2 2 3 = 0) ∧
    (degreeCount 1 2 3 1 = 2 ∧ degreeCount 1 2 3 2 = 3 ∧ degreeCount 1 2 3 3 = 0) ∧
    (degreeCount 1 2 4 1 = 1 ∧ degreeCount 1 2 4 2 = 4 ∧ degreeCount 1 2 4 3 = 5 ∧
      degreeCount 1 2 4 4 = 1 ∧ degreeCount 1 2 4 5 = 0) ∧
    (degreeCount 1 2 5 1 = 0 ∧ degreeCount 1 2 5 2 = 5 ∧ degreeCount 1 2 5 3 = 10 ∧
      degreeCount 1 2 5 4 = 6 ∧ degreeCount 1 2 5 5 = 0) := by
  have hp0 : degreePoly 1 2 0 = 1 := degreePoly_zero 1 2
  have hp1 : degreePoly 1 2 1 = 1 := degreePoly_one_of_one 2
  have hp2 : degreePoly 1 2 2 = 2 * Polynomial.X + Polynomial.X ^ 2 := by
    rw [degreePoly_two_of_one (b := 2) (by decide)]
    norm_num
  have hp3 : degreePoly 1 2 3 = 2 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
    rw [degreePoly_recurrence_one (b := 2) (by decide) 0, hp0, hp1, hp2]
    norm_num
    ring
  have hp4 : degreePoly 1 2 4 =
      Polynomial.X + 4 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [degreePoly_recurrence_one (b := 2) (by decide) 1, hp1, hp2, hp3]
    norm_num
    ring
  have hp5 : degreePoly 1 2 5 =
      5 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 4 := by
    rw [degreePoly_recurrence_one (b := 2) (by decide) 2, hp2, hp3, hp4]
    norm_num
    ring
  refine ⟨⟨hp1, hp2, hp3, hp4, hp5⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp1, Polynomial.coeff_one]; norm_num
  · refine ⟨?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp2]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow]
        norm_num
  · refine ⟨?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp3]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow]
        norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp4]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow]
        norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp5]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
        norm_num

/-- Exact degree polynomials and Table 2 counts for $\Pi^{2,2}_n$ ($n = 1, \dots, 5$). -/
theorem table2_two_two :
    (degreePoly 2 2 1 = 2 * Polynomial.X ∧
      degreePoly 2 2 2 = Polynomial.X + 4 * Polynomial.X ^ 2 + Polynomial.X ^ 3 ∧
      degreePoly 2 2 3 = 4 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 ∧
      degreePoly 2 2 4 =
        Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 + 18 * Polynomial.X ^ 4 +
          12 * Polynomial.X ^ 5 + Polynomial.X ^ 6 ∧
      degreePoly 2 2 5 =
        6 * Polynomial.X ^ 3 + 32 * Polynomial.X ^ 4 + 44 * Polynomial.X ^ 5 +
          32 * Polynomial.X ^ 6 + 6 * Polynomial.X ^ 7) ∧
    (degreeCount 2 2 1 1 = 2 ∧ degreeCount 2 2 1 2 = 0) ∧
    (degreeCount 2 2 2 1 = 1 ∧ degreeCount 2 2 2 2 = 4 ∧ degreeCount 2 2 2 3 = 1 ∧
      degreeCount 2 2 2 4 = 0) ∧
    (degreeCount 2 2 3 1 = 0 ∧ degreeCount 2 2 3 2 = 4 ∧ degreeCount 2 2 3 3 = 8 ∧
      degreeCount 2 2 3 4 = 4 ∧ degreeCount 2 2 3 5 = 0) ∧
    (degreeCount 2 2 4 1 = 0 ∧ degreeCount 2 2 4 2 = 1 ∧ degreeCount 2 2 4 3 = 12 ∧
      degreeCount 2 2 4 4 = 18 ∧ degreeCount 2 2 4 5 = 12 ∧ degreeCount 2 2 4 6 = 1 ∧
      degreeCount 2 2 4 7 = 0) ∧
    (degreeCount 2 2 5 1 = 0 ∧ degreeCount 2 2 5 2 = 0 ∧ degreeCount 2 2 5 3 = 6 ∧
      degreeCount 2 2 5 4 = 32 ∧ degreeCount 2 2 5 5 = 44 ∧ degreeCount 2 2 5 6 = 32 ∧
      degreeCount 2 2 5 7 = 6 ∧ degreeCount 2 2 5 8 = 0) := by
  have hp0 : degreePoly 2 2 0 = 1 := degreePoly_zero 2 2
  have hp1 : degreePoly 2 2 1 = 2 * Polynomial.X := by
    rw [degreePoly_one_of_two_le (a := 2) le_rfl 2]
    norm_num
  have hp2 : degreePoly 2 2 2 = Polynomial.X + 4 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    rw [degreePoly_recurrence_two_le (a := 2) (b := 2) le_rfl (by decide) 0, hp0, hp1]
    norm_num
    ring
  have hp3 : degreePoly 2 2 3 =
      4 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 := by
    rw [degreePoly_recurrence_two_le (a := 2) (b := 2) le_rfl (by decide) 1, hp1, hp2]
    norm_num
    ring
  have hp4 : degreePoly 2 2 4 =
      Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 + 18 * Polynomial.X ^ 4 +
        12 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
    rw [degreePoly_recurrence_two_le (a := 2) (b := 2) le_rfl (by decide) 2, hp2, hp3]
    norm_num
    ring
  have hp5 : degreePoly 2 2 5 =
      6 * Polynomial.X ^ 3 + 32 * Polynomial.X ^ 4 + 44 * Polynomial.X ^ 5 +
        32 * Polynomial.X ^ 6 + 6 * Polynomial.X ^ 7 := by
    rw [degreePoly_recurrence_two_le (a := 2) (b := 2) le_rfl (by decide) 3, hp3, hp4]
    norm_num
    ring
  refine ⟨⟨hp1, hp2, hp3, hp4, hp5⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp1]
        simp only [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X]
        norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp2]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow]
        norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp3]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
        norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp4]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
        norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp5]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
        norm_num

/-- Exact degree polynomials and Table 2 counts for $\Pi^{3,2}_n$ ($n = 1, \dots, 5$). -/
theorem table2_three_two :
    (degreePoly 3 2 1 = 2 * Polynomial.X + Polynomial.X ^ 2 ∧
      degreePoly 3 2 2 =
        Polynomial.X + 4 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 + Polynomial.X ^ 4 ∧
      degreePoly 3 2 3 =
        4 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 + 16 * Polynomial.X ^ 4 +
          8 * Polynomial.X ^ 5 + Polynomial.X ^ 6 ∧
      degreePoly 3 2 4 =
        Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 + 30 * Polynomial.X ^ 4 +
          47 * Polynomial.X ^ 5 + 37 * Polynomial.X ^ 6 + 11 * Polynomial.X ^ 7 +
          Polynomial.X ^ 8 ∧
      degreePoly 3 2 5 =
        6 * Polynomial.X ^ 3 + 35 * Polynomial.X ^ 4 + 92 * Polynomial.X ^ 5 +
          142 * Polynomial.X ^ 6 + 138 * Polynomial.X ^ 7 + 67 * Polynomial.X ^ 8 +
          14 * Polynomial.X ^ 9 + Polynomial.X ^ 10) ∧
    (degreeCount 3 2 1 1 = 2 ∧ degreeCount 3 2 1 2 = 1 ∧ degreeCount 3 2 1 3 = 0) ∧
    (degreeCount 3 2 2 1 = 1 ∧ degreeCount 3 2 2 2 = 4 ∧ degreeCount 3 2 2 3 = 5 ∧
      degreeCount 3 2 2 4 = 1 ∧ degreeCount 3 2 2 5 = 0) ∧
    (degreeCount 3 2 3 1 = 0 ∧ degreeCount 3 2 3 2 = 4 ∧ degreeCount 3 2 3 3 = 10 ∧
      degreeCount 3 2 3 4 = 16 ∧ degreeCount 3 2 3 5 = 8 ∧ degreeCount 3 2 3 6 = 1 ∧
      degreeCount 3 2 3 7 = 0) ∧
    (degreeCount 3 2 4 1 = 0 ∧ degreeCount 3 2 4 2 = 1 ∧ degreeCount 3 2 4 3 = 12 ∧
      degreeCount 3 2 4 4 = 30 ∧ degreeCount 3 2 4 5 = 47 ∧ degreeCount 3 2 4 6 = 37 ∧
      degreeCount 3 2 4 7 = 11 ∧ degreeCount 3 2 4 8 = 1 ∧ degreeCount 3 2 4 9 = 0) ∧
    (degreeCount 3 2 5 1 = 0 ∧ degreeCount 3 2 5 2 = 0 ∧ degreeCount 3 2 5 3 = 6 ∧
      degreeCount 3 2 5 4 = 35 ∧ degreeCount 3 2 5 5 = 92 ∧ degreeCount 3 2 5 6 = 142 ∧
      degreeCount 3 2 5 7 = 138 ∧ degreeCount 3 2 5 8 = 67 ∧ degreeCount 3 2 5 9 = 14 ∧
      degreeCount 3 2 5 10 = 1) := by
  have hp0 : degreePoly 3 2 0 = 1 := degreePoly_zero 3 2
  have hp1 : degreePoly 3 2 1 = 2 * Polynomial.X + Polynomial.X ^ 2 := by
    rw [degreePoly_one_of_two_le (a := 3) (by decide) 2]
    norm_num
  have hp2 : degreePoly 3 2 2 =
      Polynomial.X + 4 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [degreePoly_recurrence_two_le (a := 3) (b := 2) (by decide) (by decide) 0, hp0, hp1]
    norm_num
    ring
  have hp3 : degreePoly 3 2 3 =
      4 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 + 16 * Polynomial.X ^ 4 +
        8 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
    rw [degreePoly_recurrence_two_le (a := 3) (b := 2) (by decide) (by decide) 1, hp1, hp2]
    norm_num
    ring
  have hp4 : degreePoly 3 2 4 =
      Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 + 30 * Polynomial.X ^ 4 +
        47 * Polynomial.X ^ 5 + 37 * Polynomial.X ^ 6 + 11 * Polynomial.X ^ 7 +
        Polynomial.X ^ 8 := by
    rw [degreePoly_recurrence_two_le (a := 3) (b := 2) (by decide) (by decide) 2, hp2, hp3]
    norm_num
    ring
  have hp5 : degreePoly 3 2 5 =
      6 * Polynomial.X ^ 3 + 35 * Polynomial.X ^ 4 + 92 * Polynomial.X ^ 5 +
        142 * Polynomial.X ^ 6 + 138 * Polynomial.X ^ 7 + 67 * Polynomial.X ^ 8 +
        14 * Polynomial.X ^ 9 + Polynomial.X ^ 10 := by
    rw [degreePoly_recurrence_two_le (a := 3) (b := 2) (by decide) (by decide) 3, hp3, hp4]
    norm_num
    ring
  refine ⟨⟨hp1, hp2, hp3, hp4, hp5⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp1]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow]
        norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp2]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow]
        norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp3]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
        norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp4]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
        norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [← Int.ofNat_inj, ← coeff_degreePoly, hp5]
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
        norm_num

end Papers.arxiv_2410_03193
