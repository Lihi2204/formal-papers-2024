module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Bahar Doğan Yazıcı, Murat
   Tosun, "Generalized Tribonacci Hyperbolic Spinors", arXiv:2405.13184 (v1),
   https://arxiv.org/abs/2405.13184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13184.Defs
public import Papers.arxiv_2405_13184.Identities
public import Papers.arxiv_2405_13184.Generating
public import Papers.arxiv_2405_13184.Binet
public import Papers.arxiv_2405_13184.Determinants
public import PaperLib.Analysis.Real.CardanoCubic

import Mathlib.Tactic.FinCases

/-!
# Jacobsthal–Padovan Hyperbolic Spinors (Corollary `\ref{cor1}`)

This module formalizes Corollary `\ref{cor1}` (`main.tex:1275–1388`) of
*Generalized Tribonacci Hyperbolic Spinors* (`arXiv:2405.13184v1`) under standard Lean axioms,
specializing the generalized Tribonacci hyperbolic spinors to `(r, s, t, a, b, c) =
(0, 1, 2, 1, 1, 1)`:

0. **Initial values (`main.tex:1279–1292`)**: defines `jacPadSpinor` (`\breve{\upsilon}_n`) and
   verifies `jacPadSpinor_zero`, `jacPadSpinor_one`, and `jacPadSpinor_two`.
1. **Recurrence relation (Bullet 1, `main.tex:1295–1298`)**: proves `ῠ_{n+3} = ῠ_{n+1} + 2 • ῠ_n`
   (`jacPadSpinor_add_three`) and the `n ≥ 3` form (`jacPadSpinor_recurrence_ge_three`).
2. **Generating function (Bullet 2, `main.tex:1299–1305`)**: proves both the formal
   `(SplitComplex R)⟦X⟧` identities and the real-analytic `HasSum`/`tsum` identities for
   `|x| < 1 / 3`, and gives counterexamples `not_cor1_gf_denom` and `not_cor1_gf_second_comp`
   refuting the two literal printing errors in `main.tex:1301–1303`.
3. **Binet formula & Cardano roots (Bullet 3, `main.tex:1306–1319`)**: defines the explicit
   Cardano roots `jacPadXi`, `jacPadGamma`, `jacPadSigma1`, `jacPadCSigma1`, `jacPadCSigma2`,
   `jacPadCSigma3`, links `jacPadSigma1` to `Real.cardanoRoot (-1) (-2)`, factors the
   characteristic cubic, proves pairwise distinctness, computes `genTribPhi σⱼ σₖ 1 1 1 =
   (σᵢ + 1) * σᵢ`, and establishes `jacPadSpinor_binet`.
4. **Exponential generating function (Bullet 4, `main.tex:1321–1326`)**: establishes the formal
   and analytic EGF identities and refutes the third-term `σ₂` typo in `main.tex:1324`
   (`not_cor1_egf_literal_sigma2`).
5. **Poisson generating function (Bullet 5, `main.tex:1327–1332`)**: establishes the formal and
   analytic PGF identities and refutes the third-term `σ₂` typo in `main.tex:1330`
   (`not_cor1_pgf_literal_sigma2`).
6. **Summation formulas (Bullet 6, `main.tex:1333–1342`)**: proves all three summation formulas in
   both division-free `CommRing` form (`2 • ∑ = ...`) and `[Field R]` (`(2 : R)⁻¹ • ...`) form.
7. **Companion matrix power (Bullet 7, `main.tex:1343–1358`)**: proves the matrix-power formula
   with `genTribMatrix 0 1 2 ^ n`.
8. **Determinant formulas (Bullet 8, `main.tex:1359–1387`)**: proves the first determinant
   unconditionally for all `n : ℕ`, `k : Fin 2` (`det_jacPadDet1Mat`), proves the second
   determinant on component `k = 0` (`det_jacPadDet2Mat`, `det_jacPadDet2Mat_real`), proves
   non-invertibility of `ῠ₀ 1 = -1 + j` over `ℝ` (`not_isUnit_jacPadSpinor_zero_one`), and
   refutes the literal `1` entry at `(3, 4)` in `main.tex:1381` (`not_cor1_det2_literal_entry_one`).

## Main declarations

* `Papers.arxiv_2405_13184.jacPadSpinor`, `Papers.arxiv_2405_13184.jacPadSpinor_zero`,
  `Papers.arxiv_2405_13184.jacPadSpinor_one`, `Papers.arxiv_2405_13184.jacPadSpinor_two`:
  Jacobsthal–Padovan hyperbolic spinor sequence and initial values.
* `Papers.arxiv_2405_13184.jacPadSpinor_add_three`,
  `Papers.arxiv_2405_13184.jacPadSpinor_recurrence_ge_three`: recurrence relation.
* `Papers.arxiv_2405_13184.jacPadSpinorGF`, `isUnit_jacPadDenomSeries`,
  `Papers.arxiv_2405_13184.denom_mul_jacPadSpinorGF`,
  `Papers.arxiv_2405_13184.hasSum_jacPadSpinor_re_mul_pow`,
  `Papers.arxiv_2405_13184.hasSum_jacPadSpinor_im_mul_pow`,
  `Papers.arxiv_2405_13184.not_cor1_gf_denom`,
  `Papers.arxiv_2405_13184.not_cor1_gf_second_comp`: formal and analytic generating functions
  plus counterexamples.
* `Papers.arxiv_2405_13184.jacPadXi`, `Papers.arxiv_2405_13184.jacPadGamma`,
  `Papers.arxiv_2405_13184.jacPadSigma1`, `Papers.arxiv_2405_13184.jacPadCSigma1`,
  `Papers.arxiv_2405_13184.jacPadCSigma2`, `Papers.arxiv_2405_13184.jacPadCSigma3`,
  `Papers.arxiv_2405_13184.jacPadSpinor_binet`: Cardano roots and Binet formula.
* `Papers.arxiv_2405_13184.jacPadSpinorEGF`, `Papers.arxiv_2405_13184.jacPadSpinorEGF_eq`,
  `Papers.arxiv_2405_13184.mk_tsum_jacPadSpinor_egf`,
  `Papers.arxiv_2405_13184.not_cor1_egf_literal_sigma2`: EGF and counterexample.
* `Papers.arxiv_2405_13184.jacPadSpinorPGF_eq`,
  `Papers.arxiv_2405_13184.mk_tsum_jacPadSpinor_pgf`,
  `Papers.arxiv_2405_13184.not_cor1_pgf_literal_sigma2`: PGF and counterexample.
* `Papers.arxiv_2405_13184.sum_jacPadSpinor_mul`,
  `Papers.arxiv_2405_13184.sum_even_jacPadSpinor_mul`,
  `Papers.arxiv_2405_13184.sum_odd_jacPadSpinor_mul`,
  `Papers.arxiv_2405_13184.sum_jacPadSpinor`, `Papers.arxiv_2405_13184.sum_even_jacPadSpinor`,
  `Papers.arxiv_2405_13184.sum_odd_jacPadSpinor`: summation identities.
* `Papers.arxiv_2405_13184.jacPadSpinor_matrix_pow_comp`,
  `Papers.arxiv_2405_13184.jacPadSpinor_matrix_pow`: companion matrix power identities.
* `Papers.arxiv_2405_13184.det_jacPadDet1Mat`, `Papers.arxiv_2405_13184.det_jacPadDet2Mat`,
  `Papers.arxiv_2405_13184.det_jacPadDet2Mat_real`,
  `Papers.arxiv_2405_13184.not_isUnit_jacPadSpinor_zero_one`,
  `Papers.arxiv_2405_13184.jacPadDet2LiteralMat`,
  `Papers.arxiv_2405_13184.not_cor1_det2_literal_entry_one`: determinant identities and
  counterexamples.

## Source correspondence

* Section 3, Corollary 3.1 (`main.tex:1275–1388`).

## Formalization notes

* `main.tex:1301`: Bullet 2 middle fraction prints denominator `1 - x^2 - x^3` instead of
  `1 - x^2 - 2x^3` (`not_cor1_gf_denom`).
* `main.tex:1303`: Bullet 2 right-hand vector prints `-1 - x - 2x^2 + (1 + 3x) j` in component 1,
  omitting `+ 2x^2` on `j` (`not_cor1_gf_second_comp`).
* `main.tex:1317`: Bullet 3 prints `\varrho_3` instead of `\sigma_3`.
* `main.tex:1324`: Bullet 4 EGF prints `(\sigma_3 + 1) \sigma_2` instead of
  `(\sigma_3 + 1) \sigma_3` in the third term (`not_cor1_egf_literal_sigma2`).
* `main.tex:1330`: Bullet 5 PGF prints `(\sigma_3 + 1) \sigma_2` instead of
  `(\sigma_3 + 1) \sigma_3` in the third term (`not_cor1_pgf_literal_sigma2`).
* `main.tex:1376`: Bullet 8 second determinant writes `1 / \breve{\upsilon}_0`, which does not
  exist on component `k = 1` because `ῠ₀ 1 = -1 + j` is a nonzero zero-divisor
  (`not_isUnit_jacPadSpinor_zero_one`); it holds on component `k = 0` (`ῠ₀ 0 = 1 + 3j` has
  inverse `-1/8 + 3/8 j`).
* `main.tex:1381`: Bullet 8 second determinant writes `1` instead of `t = 2` in row `n - 1`,
  column `n` (`not_cor1_det2_literal_entry_one`).
-/

public section

namespace Papers.arxiv_2405_13184

open Polynomial Finset
open scoped Matrix PowerSeries QuadraticAlgebra

section InitialAndRecurrence

variable {R : Type*} [CommRing R]

/-- The `n`-th Jacobsthal–Padovan hyperbolic spinor
`\breve{\upsilon}_n = genTribSpinor 0 1 2 1 1 1 n` (`main.tex:1278`). -/
def jacPadSpinor (n : ℕ) : Fin 2 → SplitComplex R :=
  genTribSpinor 0 1 2 1 1 1 n

/-- Definitional expansion of `jacPadSpinor`. -/
theorem jacPadSpinor_def (n : ℕ) :
    (jacPadSpinor n : Fin 2 → SplitComplex R) = genTribSpinor 0 1 2 1 1 1 n := by rfl

/-- Component `0` of `jacPadSpinor n`. -/
@[simp, grind =]
theorem jacPadSpinor_zero_comp (n : ℕ) :
    (jacPadSpinor n : Fin 2 → SplitComplex R) 0 =
      ⟨genTribSeq 0 1 2 1 1 1 n, genTribSeq 0 1 2 1 1 1 (n + 3)⟩ := by
  rw [jacPadSpinor_def, genTribSpinor_zero_comp]

/-- Component `1` of `jacPadSpinor n`. -/
@[simp, grind =]
theorem jacPadSpinor_one_comp (n : ℕ) :
    (jacPadSpinor n : Fin 2 → SplitComplex R) 1 =
      ⟨-genTribSeq 0 1 2 1 1 1 (n + 1), genTribSeq 0 1 2 1 1 1 (n + 2)⟩ := by
  rw [jacPadSpinor_def, genTribSpinor_one_comp]

/-- Initial value `\breve{\upsilon}_0 = [1 + 3j, -1 + j]` (`main.tex:1280–1283`). -/
theorem jacPadSpinor_zero :
    (jacPadSpinor 0 : Fin 2 → SplitComplex R) = ![⟨1, 3⟩, ⟨-1, 1⟩] := by
  rw [jacPadSpinor_def, genTribSpinor_zero]
  funext k
  fin_cases k <;> ext <;> simp
  ring

/-- Initial value `\breve{\upsilon}_1 = [1 + 3j, -1 + 3j]` (`main.tex:1284–1287`). -/
theorem jacPadSpinor_one :
    (jacPadSpinor 1 : Fin 2 → SplitComplex R) = ![⟨1, 3⟩, ⟨-1, 3⟩] := by
  rw [jacPadSpinor_def, genTribSpinor_one]
  funext k
  fin_cases k <;> ext <;> simp
  all_goals ring

/-- Initial value `\breve{\upsilon}_2 = [1 + 5j, -3 + 3j]` (`main.tex:1288–1291`). -/
theorem jacPadSpinor_two :
    (jacPadSpinor 2 : Fin 2 → SplitComplex R) = ![⟨1, 5⟩, ⟨-3, 3⟩] := by
  rw [jacPadSpinor_def, genTribSpinor_two]
  funext k
  fin_cases k <;> ext <;> simp
  all_goals ring

/-- **Corollary `\ref{cor1}`, Bullet 1 (`main.tex:1295–1298`, shifted form)**:
`\breve{\upsilon}_{n+3} = \breve{\upsilon}_{n+1} + 2 \breve{\upsilon}_n` for all `n : ℕ`. -/
theorem jacPadSpinor_add_three (n : ℕ) :
    (jacPadSpinor (n + 3) : Fin 2 → SplitComplex R) =
      jacPadSpinor (n + 1) + (2 : R) • jacPadSpinor n := by
  simpa [jacPadSpinor_def] using genTribSpinor_add_three (0 : R) 1 2 1 1 1 n

/-- **Corollary `\ref{cor1}`, Bullet 1 (`main.tex:1297`, `n ≥ 3` form)**:
`\breve{\upsilon}_n = \breve{\upsilon}_{n-2} + 2 \breve{\upsilon}_{n-3}` whenever `3 ≤ n`. -/
theorem jacPadSpinor_recurrence_ge_three {n : ℕ} (hn : 3 ≤ n) :
    (jacPadSpinor n : Fin 2 → SplitComplex R) =
      jacPadSpinor (n - 2) + (2 : R) • jacPadSpinor (n - 3) := by
  simpa [jacPadSpinor_def] using genTribSpinor_recurrence_ge_three (0 : R) 1 2 1 1 1 hn

/-- Value `\breve{\upsilon}_3 = [3 + 9j, -3 + 5j]`. -/
theorem jacPadSpinor_three :
    (jacPadSpinor 3 : Fin 2 → SplitComplex R) = ![⟨3, 9⟩, ⟨-3, 5⟩] := by
  rw [jacPadSpinor_add_three 0, jacPadSpinor_one, jacPadSpinor_zero]
  funext k
  fin_cases k <;> ext <;> simp
  all_goals ring

/-- Value `\breve{\upsilon}_4 = [3 + 11j, -5 + 9j]`. -/
theorem jacPadSpinor_four :
    (jacPadSpinor 4 : Fin 2 → SplitComplex R) = ![⟨3, 11⟩, ⟨-5, 9⟩] := by
  rw [jacPadSpinor_add_three 1, jacPadSpinor_two, jacPadSpinor_one]
  funext k
  fin_cases k <;> ext <;> simp
  all_goals ring

end InitialAndRecurrence

section GeneratingFunction

section FormalGF

variable {R : Type*} [CommRing R]

/-- Componentwise formal generating function `∑_{n ≥ 0} (\breve{\upsilon}_n k) X^n` in
`(SplitComplex R)⟦X⟧`. -/
noncomputable def jacPadSpinorGF (k : Fin 2) : (SplitComplex R)⟦X⟧ :=
  genTribSpinorGF 0 1 2 1 1 1 k

/-- Definitional expansion of `jacPadSpinorGF`. -/
theorem jacPadSpinorGF_def (k : Fin 2) :
    (jacPadSpinorGF k : (SplitComplex R)⟦X⟧) = genTribSpinorGF 0 1 2 1 1 1 k := by rfl

/-- The `n`-th coefficient of `jacPadSpinorGF k` is `jacPadSpinor n k`. -/
@[simp, grind =]
theorem coeff_jacPadSpinorGF (k : Fin 2) (n : ℕ) :
    PowerSeries.coeff n (jacPadSpinorGF k : (SplitComplex R)⟦X⟧) = jacPadSpinor n k := by
  rw [jacPadSpinorGF_def, coeff_genTribSpinorGF, jacPadSpinor_def]

/-- The formal power series `1 - X^2 - 2 X^3` is a unit in `(SplitComplex R)⟦X⟧`. -/
theorem isUnit_jacPadDenomSeries :
    IsUnit (1 - PowerSeries.X ^ 2 - PowerSeries.C (2 : SplitComplex R) * PowerSeries.X ^ 3) := by
  simpa using isUnit_genTribDenomSeries (0 : SplitComplex R) 1 2

/-- **Corollary `\ref{cor1}`, Bullet 2 (`main.tex:1299–1305`, formal multiplication form)**:
`(1 - X^2 - 2 X^3) * jacPadSpinorGF k` equals the repaired degree-2 polynomial numerator. -/
theorem denom_mul_jacPadSpinorGF (k : Fin 2) :
    (1 - PowerSeries.X ^ 2 - PowerSeries.C (2 : SplitComplex R) * PowerSeries.X ^ 3) *
        jacPadSpinorGF k =
      PowerSeries.C (![⟨1, 3⟩, ⟨-1, 1⟩] k : SplitComplex R) +
        PowerSeries.C (![⟨1, 3⟩, ⟨-1, 3⟩] k : SplitComplex R) * PowerSeries.X +
        PowerSeries.C (![⟨0, 2⟩, ⟨-2, 2⟩] k : SplitComplex R) * PowerSeries.X ^ 2 := by
  have h := denom_mul_genTribSpinorGF (0 : R) 1 2 1 1 1 k
  have h0 : (genTribSpinor (0 : R) 1 2 1 1 1 0) = ![⟨1, 3⟩, ⟨-1, 1⟩] := jacPadSpinor_zero
  have h1 : (genTribSpinor (0 : R) 1 2 1 1 1 1 - (0 : R) • genTribSpinor 0 1 2 1 1 1 0) =
      ![⟨1, 3⟩, ⟨-1, 3⟩] := by
    rw [zero_smul, sub_zero]
    exact jacPadSpinor_one
  have h2 : (genTribSpinor (0 : R) 1 2 1 1 1 2 - (0 : R) • genTribSpinor 0 1 2 1 1 1 1 -
      (1 : R) • genTribSpinor 0 1 2 1 1 1 0) = ![⟨0, 2⟩, ⟨-2, 2⟩] := by
    rw [genTribSpinor_gf_coeff_two]
    funext i
    fin_cases i <;> ext <;> simp
  rw [h2, h1, h0] at h
  have htwo : algebraMap R (SplitComplex R) 2 = 2 := map_ofNat _ 2
  rw [htwo] at h
  simpa [jacPadSpinorGF_def] using h

/-- Explicit `j`-form of `denom_mul_jacPadSpinorGF` on component `k = 0`:
`1 + X + (3 + 3X + 2X^2) j`. -/
theorem denom_mul_jacPadSpinorGF_zero :
    (1 - PowerSeries.X ^ 2 - PowerSeries.C (2 : SplitComplex R) * PowerSeries.X ^ 3) *
        jacPadSpinorGF 0 =
      1 + PowerSeries.X +
        (PowerSeries.C 3 + PowerSeries.C 3 * PowerSeries.X +
          PowerSeries.C 2 * PowerSeries.X ^ 2) * PowerSeries.C (hypJ : SplitComplex R) := by
  rw [denom_mul_jacPadSpinorGF 0]
  have c0 : PowerSeries.C (⟨1, 3⟩ : SplitComplex R) =
      1 + PowerSeries.C 3 * PowerSeries.C (hypJ : SplitComplex R) := by
    rw [← map_one PowerSeries.C, ← map_mul, ← map_add]
    congr 1
    ext <;> simp [hypJ_def]
  have c2 : PowerSeries.C (⟨0, 2⟩ : SplitComplex R) =
      PowerSeries.C 2 * PowerSeries.C (hypJ : SplitComplex R) := by
    rw [← map_mul]
    congr 1
    ext <;> simp [hypJ_def]
  simp only [Matrix.cons_val_zero]
  rw [c0, c2]
  ring

/-- Explicit `j`-form of `denom_mul_jacPadSpinorGF` on component `k = 1` (repaired):
`-1 - X - 2X^2 + (1 + 3X + 2X^2) j`. -/
theorem denom_mul_jacPadSpinorGF_one :
    (1 - PowerSeries.X ^ 2 - PowerSeries.C (2 : SplitComplex R) * PowerSeries.X ^ 3) *
        jacPadSpinorGF 1 =
      (-1 - PowerSeries.X - PowerSeries.C 2 * PowerSeries.X ^ 2) +
        (1 + PowerSeries.C 3 * PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2) *
          PowerSeries.C (hypJ : SplitComplex R) := by
  rw [denom_mul_jacPadSpinorGF 1]
  have c0 : PowerSeries.C (⟨-1, 1⟩ : SplitComplex R) =
      -1 + PowerSeries.C (hypJ : SplitComplex R) := by
    rw [← map_one PowerSeries.C, ← map_neg, ← map_add]
    congr 1
    ext <;> simp [hypJ_def]
  have c1 : PowerSeries.C (⟨-1, 3⟩ : SplitComplex R) =
      -1 + PowerSeries.C 3 * PowerSeries.C (hypJ : SplitComplex R) := by
    rw [← map_one PowerSeries.C, ← map_neg, ← map_mul, ← map_add]
    congr 1
    ext <;> simp [hypJ_def]
  have c2 : PowerSeries.C (⟨-2, 2⟩ : SplitComplex R) =
      -PowerSeries.C 2 + PowerSeries.C 2 * PowerSeries.C (hypJ : SplitComplex R) := by
    rw [← map_neg, ← map_mul, ← map_add]
    congr 1
    ext <;> simp [hypJ_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [c0, c1, c2]
  ring

/-- **Corollary `\ref{cor1}`, Bullet 2 (`main.tex:1299–1305`, inverse-unit form)**:
rational generating function of `jacPadSpinorGF` in `(SplitComplex R)⟦X⟧`. -/
theorem jacPadSpinorGF_eq_numerator_mul_inv (k : Fin 2) :
    (jacPadSpinorGF k : (SplitComplex R)⟦X⟧) =
      (PowerSeries.C (![⟨1, 3⟩, ⟨-1, 1⟩] k : SplitComplex R) +
          PowerSeries.C (![⟨1, 3⟩, ⟨-1, 3⟩] k : SplitComplex R) * PowerSeries.X +
          PowerSeries.C (![⟨0, 2⟩, ⟨-2, 2⟩] k : SplitComplex R) * PowerSeries.X ^ 2) *
        (isUnit_jacPadDenomSeries (R := R)).unit⁻¹.val := by
  have hmul := denom_mul_jacPadSpinorGF (R := R) k
  have hspec := (isUnit_jacPadDenomSeries (R := R)).unit_spec
  calc (jacPadSpinorGF k : (SplitComplex R)⟦X⟧)
      = 1 * jacPadSpinorGF k := (one_mul _).symm
    _ = ((isUnit_jacPadDenomSeries (R := R)).unit⁻¹.val *
          (isUnit_jacPadDenomSeries (R := R)).unit.val) * jacPadSpinorGF k := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = (isUnit_jacPadDenomSeries (R := R)).unit⁻¹.val *
          ((1 - PowerSeries.X ^ 2 - PowerSeries.C (2 : SplitComplex R) * PowerSeries.X ^ 3) *
            jacPadSpinorGF k) := by
          rw [hspec, mul_assoc]
    _ = (PowerSeries.C (![⟨1, 3⟩, ⟨-1, 1⟩] k : SplitComplex R) +
            PowerSeries.C (![⟨1, 3⟩, ⟨-1, 3⟩] k : SplitComplex R) * PowerSeries.X +
            PowerSeries.C (![⟨0, 2⟩, ⟨-2, 2⟩] k : SplitComplex R) * PowerSeries.X ^ 2) *
          (isUnit_jacPadDenomSeries (R := R)).unit⁻¹.val := by
          rw [hmul, mul_comm]

end FormalGF

section AnalyticGF

private lemma mul_three_lt_one_of_abs_lt {x : ℝ} (hx : |x| < 1 / 3) :
    |x| * max 1 (|(0 : ℝ)| + |1| + |2|) < 1 := by
  have hmax : max (1 : ℝ) (|(0 : ℝ)| + |1| + |2|) = 3 := by norm_num
  rw [hmax]
  linarith

private lemma jacPadDenom_ne_zero_of_abs_lt {x : ℝ} (hx : |x| < 1 / 3) :
    1 - x ^ 2 - 2 * x ^ 3 ≠ 0 := by
  have h := genTribDenom_ne_zero_of_mul_lt_one (mul_three_lt_one_of_abs_lt hx)
  simpa using h

/-- **Corollary `\ref{cor1}`, Bullet 2 (real-part analytic `HasSum`, `|x| < 1 / 3`)**. -/
theorem hasSum_jacPadSpinor_re_mul_pow {x : ℝ} (hx : |x| < 1 / 3) (k : Fin 2) :
    HasSum (fun n : ℕ ↦ (jacPadSpinor (R := ℝ) n k).re * x ^ n)
      (![1 + x, -1 - x - 2 * x ^ 2] k / (1 - x ^ 2 - 2 * x ^ 3)) := by
  have h := hasSum_genTribSpinor_re_mul_pow
    (summable_genTribSeq_mul_pow_of_mul_lt_one (a := 1) (b := 1) (c := 1)
      (mul_three_lt_one_of_abs_lt hx))
    (genTribDenom_ne_zero_of_mul_lt_one (mul_three_lt_one_of_abs_lt hx)) k
  have h0 : (genTribSpinor (0 : ℝ) 1 2 1 1 1 0) = ![⟨1, 3⟩, ⟨-1, 1⟩] := jacPadSpinor_zero
  have h1 : (genTribSpinor (0 : ℝ) 1 2 1 1 1 1) = ![⟨1, 3⟩, ⟨-1, 3⟩] := jacPadSpinor_one
  have h2 : (genTribSpinor (0 : ℝ) 1 2 1 1 1 2) = ![⟨1, 5⟩, ⟨-3, 3⟩] := jacPadSpinor_two
  rw [h0, h1, h2] at h
  simp only [jacPadSpinor_def]
  convert h using 1
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im, mul_zero, add_zero, QuadraticAlgebra.re_add,
    QuadraticAlgebra.re_smul, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, QuadraticAlgebra.re_sub]
  rw [← div_eq_mul_inv]
  fin_cases k
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, mul_one, sub_zero, sub_self, mul_zero, add_zero, zero_mul, one_mul]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, mul_one, neg_zero, sub_zero,
      sub_neg_eq_add, zero_mul, one_mul]
    ring

/-- **Corollary `\ref{cor1}`, Bullet 2 (imaginary-part analytic `HasSum`, `|x| < 1 / 3`)**. -/
theorem hasSum_jacPadSpinor_im_mul_pow {x : ℝ} (hx : |x| < 1 / 3) (k : Fin 2) :
    HasSum (fun n : ℕ ↦ (jacPadSpinor (R := ℝ) n k).im * x ^ n)
      (![3 + 3 * x + 2 * x ^ 2, 1 + 3 * x + 2 * x ^ 2] k / (1 - x ^ 2 - 2 * x ^ 3)) := by
  have h := hasSum_genTribSpinor_im_mul_pow
    (summable_genTribSeq_mul_pow_of_mul_lt_one (a := 1) (b := 1) (c := 1)
      (mul_three_lt_one_of_abs_lt hx))
    (genTribDenom_ne_zero_of_mul_lt_one (mul_three_lt_one_of_abs_lt hx)) k
  have h0 : (genTribSpinor (0 : ℝ) 1 2 1 1 1 0) = ![⟨1, 3⟩, ⟨-1, 1⟩] := jacPadSpinor_zero
  have h1 : (genTribSpinor (0 : ℝ) 1 2 1 1 1 1) = ![⟨1, 3⟩, ⟨-1, 3⟩] := jacPadSpinor_one
  have h2 : (genTribSpinor (0 : ℝ) 1 2 1 1 1 2) = ![⟨1, 5⟩, ⟨-3, 3⟩] := jacPadSpinor_two
  rw [h0, h1, h2] at h
  simp only [jacPadSpinor_def]
  convert h using 1
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im, mul_zero, zero_mul, add_zero, zero_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
    QuadraticAlgebra.im_sub]
  rw [← div_eq_mul_inv]
  fin_cases k
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, sub_zero, one_mul]
    ring
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, mul_one, one_mul]
    ring

/-- **Corollary `\ref{cor1}`, Bullet 2 (real-part analytic `tsum`, `|x| < 1 / 3`)**. -/
theorem tsum_jacPadSpinor_re_mul_pow {x : ℝ} (hx : |x| < 1 / 3) (k : Fin 2) :
    ∑' n : ℕ, (jacPadSpinor (R := ℝ) n k).re * x ^ n =
      ![1 + x, -1 - x - 2 * x ^ 2] k / (1 - x ^ 2 - 2 * x ^ 3) :=
  (hasSum_jacPadSpinor_re_mul_pow hx k).tsum_eq

/-- **Corollary `\ref{cor1}`, Bullet 2 (imaginary-part analytic `tsum`, `|x| < 1 / 3`)**. -/
theorem tsum_jacPadSpinor_im_mul_pow {x : ℝ} (hx : |x| < 1 / 3) (k : Fin 2) :
    ∑' n : ℕ, (jacPadSpinor (R := ℝ) n k).im * x ^ n =
      ![3 + 3 * x + 2 * x ^ 2, 1 + 3 * x + 2 * x ^ 2] k / (1 - x ^ 2 - 2 * x ^ 3) :=
  (hasSum_jacPadSpinor_im_mul_pow hx k).tsum_eq

/-- Counterexample refuting Bullet 2's denominator `1 - x^2 - x^3` in `main.tex:1301`:
at `x = 1 / 4` and `k = 0`, the true real part is `40 / 29` while the literal denominator gives
`80 / 59`. -/
theorem not_cor1_gf_denom :
    ¬ (∀ x : ℝ, |x| < 1 / 3 → 1 - x ^ 2 - x ^ 3 ≠ 0 →
      (⟨∑' n : ℕ, (jacPadSpinor (R := ℝ) n 0).re * x ^ n,
        ∑' n : ℕ, (jacPadSpinor (R := ℝ) n 0).im * x ^ n⟩ : SplitComplex ℝ) =
        (jacPadSpinor (R := ℝ) 0 0 + x • jacPadSpinor (R := ℝ) 1 0 +
          x ^ 2 • (jacPadSpinor (R := ℝ) 2 0 - jacPadSpinor (R := ℝ) 0 0)) *
          algebraMap ℝ (SplitComplex ℝ) (1 - x ^ 2 - x ^ 3)⁻¹) := by
  intro h
  have h4 := h (1 / 4) (by norm_num) (by norm_num)
  have hre := congrArg QuadraticAlgebra.re h4
  rw [tsum_jacPadSpinor_re_mul_pow (by norm_num : |(1 / 4 : ℝ)| < 1 / 3) 0] at hre
  simp at hre
  norm_num at hre

/-- Counterexample refuting Bullet 2's second-component numerator `-1 - x - 2x^2 + (1 + 3x) j` in
`main.tex:1303`: at `x = 1 / 4` and `k = 1`, the true `j`-part is `60 / 29` while the literal
formula gives `56 / 29`. -/
theorem not_cor1_gf_second_comp :
    ¬ (∀ x : ℝ, |x| < 1 / 3 → 1 - x ^ 2 - 2 * x ^ 3 ≠ 0 →
      (⟨∑' n : ℕ, (jacPadSpinor (R := ℝ) n 1).re * x ^ n,
        ∑' n : ℕ, (jacPadSpinor (R := ℝ) n 1).im * x ^ n⟩ : SplitComplex ℝ) =
        ⟨(-1 - x - 2 * x ^ 2) / (1 - x ^ 2 - 2 * x ^ 3),
          (1 + 3 * x) / (1 - x ^ 2 - 2 * x ^ 3)⟩) := by
  intro h
  have h4 := h (1 / 4) (by norm_num) (by norm_num)
  have him := congrArg QuadraticAlgebra.im h4
  rw [tsum_jacPadSpinor_im_mul_pow (by norm_num : |(1 / 4 : ℝ)| < 1 / 3) 1] at him
  norm_num at him

end AnalyticGF

end GeneratingFunction

section BinetFormula

/-- First Cardano radical `ξ = (1 + √78 / 9)^{1/3}` (`main.tex:1315`). -/
noncomputable def jacPadXi : ℝ :=
  Real.signedCbrt (1 + √78 / 9)

/-- Definitional expansion of `jacPadXi`. -/
theorem jacPadXi_def : jacPadXi = Real.signedCbrt (1 + √78 / 9) := by rfl

/-- Second Cardano radical `γ = (1 - √78 / 9)^{1/3}` (`main.tex:1315`). -/
noncomputable def jacPadGamma : ℝ :=
  Real.signedCbrt (1 - √78 / 9)

/-- Definitional expansion of `jacPadGamma`. -/
theorem jacPadGamma_def : jacPadGamma = Real.signedCbrt (1 - √78 / 9) := by rfl

/-- Real characteristic root `σ₁ = ξ + γ` of `X^3 - X - 2` (`main.tex:1315`). -/
noncomputable def jacPadSigma1 : ℝ :=
  jacPadXi + jacPadGamma

/-- Definitional expansion of `jacPadSigma1`. -/
theorem jacPadSigma1_def : jacPadSigma1 = jacPadXi + jacPadGamma := by rfl

/-- Primitive cube root of unity `ε = (-1 + i √3) / 2` in `ℂ` (`main.tex:1316`). -/
noncomputable def jacPadEps : ℂ :=
  (-1 + Complex.I * √3) / 2

/-- Definitional expansion of `jacPadEps`. -/
theorem jacPadEps_def : jacPadEps = (-1 + Complex.I * √3) / 2 := by rfl

/-- Complex embedding `σ₁ : ℂ` of `jacPadSigma1` (`main.tex:1315`). -/
noncomputable def jacPadCSigma1 : ℂ :=
  (jacPadSigma1 : ℂ)

/-- Definitional expansion of `jacPadCSigma1`. -/
theorem jacPadCSigma1_def : jacPadCSigma1 = (jacPadSigma1 : ℂ) := by rfl

/-- Second characteristic root `σ₂ = ε ξ + ε² γ` in `ℂ` (`main.tex:1316`). -/
noncomputable def jacPadCSigma2 : ℂ :=
  jacPadEps * jacPadXi + jacPadEps ^ 2 * jacPadGamma

/-- Definitional expansion of `jacPadCSigma2`. -/
theorem jacPadCSigma2_def :
    jacPadCSigma2 = jacPadEps * jacPadXi + jacPadEps ^ 2 * jacPadGamma := by rfl

/-- Third characteristic root `σ₃ = ε² ξ + ε γ` in `ℂ` (`main.tex:1317`, where `main.tex`
misprints `\varrho_3`). -/
noncomputable def jacPadCSigma3 : ℂ :=
  jacPadEps ^ 2 * jacPadXi + jacPadEps * jacPadGamma

/-- Definitional expansion of `jacPadCSigma3`. -/
theorem jacPadCSigma3_def :
    jacPadCSigma3 = jacPadEps ^ 2 * jacPadXi + jacPadEps * jacPadGamma := by rfl

private lemma sqrt78_pos : 0 < √78 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt78_lt_nine : √78 < 9 := by
  have h : √78 < √(9 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa using h

/-- `jacPadXi` is strictly positive. -/
theorem jacPadXi_pos : 0 < jacPadXi := by
  rw [jacPadXi_def, Real.signedCbrt_pos_iff]
  linarith [sqrt78_pos]

/-- `jacPadGamma` is strictly positive (since `√78 < 9`). -/
theorem jacPadGamma_pos : 0 < jacPadGamma := by
  rw [jacPadGamma_def, Real.signedCbrt_pos_iff]
  linarith [sqrt78_lt_nine]

/-- Strict ordering `jacPadGamma < jacPadXi`. -/
theorem jacPadGamma_lt_jacPadXi : jacPadGamma < jacPadXi := by
  rw [jacPadGamma_def, jacPadXi_def, Real.signedCbrt_lt_signedCbrt_iff]
  linarith [sqrt78_pos]

/-- `jacPadXi` equals the real power `(1 + √78 / 9) ^ ((1 : ℝ) / 3)`. -/
theorem jacPadXi_eq_rpow : jacPadXi = (1 + √78 / 9) ^ ((1 : ℝ) / 3) := by
  rw [jacPadXi_def]
  exact Real.signedCbrt_of_nonneg (by linarith [sqrt78_pos])

/-- `jacPadGamma` equals the real power `(1 - √78 / 9) ^ ((1 : ℝ) / 3)`. -/
theorem jacPadGamma_eq_rpow : jacPadGamma = (1 - √78 / 9) ^ ((1 : ℝ) / 3) := by
  rw [jacPadGamma_def]
  exact Real.signedCbrt_of_nonneg (by linarith [sqrt78_lt_nine])

/-- Cube identity `jacPadXi ^ 3 = 1 + √78 / 9`. -/
theorem jacPadXi_pow_three : jacPadXi ^ 3 = 1 + √78 / 9 := by
  rw [jacPadXi_def, Real.signedCbrt_pow_three]

/-- Cube identity `jacPadGamma ^ 3 = 1 - √78 / 9`. -/
theorem jacPadGamma_pow_three : jacPadGamma ^ 3 = 1 - √78 / 9 := by
  rw [jacPadGamma_def, Real.signedCbrt_pow_three]

/-- Product identity `jacPadXi * jacPadGamma = 1 / 3`. -/
theorem jacPadXi_mul_jacPadGamma : jacPadXi * jacPadGamma = 1 / 3 := by
  rw [jacPadXi_def, jacPadGamma_def, ← Real.signedCbrt_mul]
  have hsq : √78 ^ 2 = 78 := Real.sq_sqrt (by norm_num)
  have hprod : (1 + √78 / 9) * (1 - √78 / 9) = (1 / 3 : ℝ) ^ 3 := by
    calc (1 + √78 / 9) * (1 - √78 / 9)
        = 1 - √78 ^ 2 / 81 := by ring
      _ = 1 - 78 / 81 := by rw [hsq]
      _ = (1 / 3 : ℝ) ^ 3 := by norm_num
  rw [hprod, Real.signedCbrt_cube]

/-- Identification `jacPadSigma1 = Real.cardanoRoot (-1) (-2)`. -/
theorem jacPadSigma1_eq_cardanoRoot : jacPadSigma1 = Real.cardanoRoot (-1) (-2) := by
  have hrad : Real.depressedCubicRadicand (-1) (-2) = (√78 / 9) ^ 2 := by
    rw [Real.depressedCubicRadicand_def]
    have hsq : √78 ^ 2 = 78 := Real.sq_sqrt (by norm_num)
    calc (-2 : ℝ) ^ 2 / 4 + (-1 : ℝ) ^ 3 / 27
        = 1 - 1 / 27 := by norm_num
      _ = 78 / 81 := by norm_num
      _ = √78 ^ 2 / 81 := by rw [hsq]
      _ = (√78 / 9) ^ 2 := by ring
  have hsqrt : √(Real.depressedCubicRadicand (-1) (-2)) = √78 / 9 := by
    rw [hrad, Real.sqrt_sq (by linarith [sqrt78_pos])]
  rw [Real.cardanoRoot_def, hsqrt, jacPadSigma1_def, jacPadXi_def, jacPadGamma_def]
  norm_num

/-- `jacPadSigma1` satisfies the characteristic cubic `σ₁^3 - σ₁ - 2 = 0`. -/
theorem jacPadSigma1_cubic : jacPadSigma1 ^ 3 - jacPadSigma1 - 2 = 0 := by
  have hΔ : Real.depressedCubicDiscriminant (-1) (-2) ≤ 0 := by
    rw [Real.depressedCubicDiscriminant_def]
    norm_num
  have hroot := Real.depressedCubic_cardanoRoot hΔ
  rw [← jacPadSigma1_eq_cardanoRoot, Real.depressedCubic_def] at hroot
  linarith

/-- Primitive cube root identity `jacPadEps ^ 2 + jacPadEps + 1 = 0`. -/
theorem jacPadEps_sq_add : jacPadEps ^ 2 + jacPadEps + 1 = 0 := by
  rw [jacPadEps_def]
  have hsq : ((√3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc ((-1 + Complex.I * √3) / 2) ^ 2 + (-1 + Complex.I * √3) / 2 + 1
      = (1 - 2 * Complex.I * √3 + Complex.I ^ 2 * (√3 : ℂ) ^ 2 -
          2 + 2 * Complex.I * √3 + 4) / 4 := by ring
    _ = 0 := by rw [Complex.I_sq, hsq]; ring

/-- Characteristic cubic factorization over `ℂ`:
`(genTribRec 0 1 2).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)`. -/
theorem charPoly_jacPadRec_eq_prod :
    (genTribRec (0 : ℂ) 1 2).charPoly =
      (X - C jacPadCSigma1) * (X - C jacPadCSigma2) * (X - C jacPadCSigma3) := by
  have hξ : (jacPadXi : ℂ) ^ 3 =
      (0 : ℂ) ^ 3 / 27 + 0 * 1 / 6 + 2 / 2 + (√78 / 9 : ℂ) := by
    have hr := jacPadXi_pow_three
    have hc := congrArg ((↑) : ℝ → ℂ) hr
    push_cast at hc
    convert hc using 1
    ring
  have hγ : (jacPadGamma : ℂ) ^ 3 =
      (0 : ℂ) ^ 3 / 27 + 0 * 1 / 6 + 2 / 2 - (√78 / 9 : ℂ) := by
    have hr := jacPadGamma_pow_three
    have hc := congrArg ((↑) : ℝ → ℂ) hr
    push_cast at hc
    convert hc using 1
    ring
  have hξγ : (jacPadXi : ℂ) * (jacPadGamma : ℂ) = (0 : ℂ) ^ 2 / 9 + 1 / 3 := by
    have hr := jacPadXi_mul_jacPadGamma
    have hc := congrArg ((↑) : ℝ → ℂ) hr
    push_cast at hc
    convert hc using 1
    ring
  have hfact := cardano_cubic_factorization hξ hγ hξγ jacPadEps_sq_add
  dsimp only at hfact
  have hs1 : jacPadCSigma1 = (0 : ℂ) / 3 + jacPadXi + jacPadGamma := by
    rw [jacPadCSigma1_def, jacPadSigma1_def]
    push_cast
    ring
  have hs2 : jacPadCSigma2 =
      (0 : ℂ) / 3 + jacPadEps * jacPadXi + jacPadEps ^ 2 * jacPadGamma := by
    rw [jacPadCSigma2_def]
    ring
  have hs3 : jacPadCSigma3 =
      (0 : ℂ) / 3 + jacPadEps ^ 2 * jacPadXi + jacPadEps * jacPadGamma := by
    rw [jacPadCSigma3_def]
    ring
  rw [charPoly_genTribRec, hs1, hs2, hs3, hfact]

/-- Pairwise distinctness of the three complex roots `jacPadCSigma1`, `jacPadCSigma2`,
`jacPadCSigma3`, proved via their imaginary parts. -/
theorem jacPadCSigma_ne :
    jacPadCSigma1 ≠ jacPadCSigma2 ∧
      jacPadCSigma1 ≠ jacPadCSigma3 ∧
      jacPadCSigma2 ≠ jacPadCSigma3 := by
  have him1 : jacPadCSigma1.im = 0 := by
    rw [jacPadCSigma1_def]
    exact Complex.ofReal_im _
  have heps_re : jacPadEps.re = -1 / 2 := by
    rw [jacPadEps_def]
    simp [Complex.div_ofNat_re]
  have heps_im : jacPadEps.im = √3 / 2 := by
    rw [jacPadEps_def]
    simp [Complex.div_ofNat_im]
  have heps2_im : (jacPadEps ^ 2).im = -√3 / 2 := by
    rw [sq, Complex.mul_im, heps_re, heps_im]
    ring
  have him2 : jacPadCSigma2.im = (√3 / 2) * (jacPadXi - jacPadGamma) := by
    rw [jacPadCSigma2_def, Complex.add_im, Complex.mul_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      heps_im, heps2_im]
    ring
  have him3 : jacPadCSigma3.im = -(√3 / 2) * (jacPadXi - jacPadGamma) := by
    rw [jacPadCSigma3_def, Complex.add_im, Complex.mul_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      heps2_im, heps_im]
    ring
  have hsqrt3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hdiff : 0 < jacPadXi - jacPadGamma := sub_pos.mpr jacPadGamma_lt_jacPadXi
  have him2_pos : 0 < jacPadCSigma2.im := by
    rw [him2]
    positivity
  have him3_neg : jacPadCSigma3.im < 0 := by
    rw [him3]
    nlinarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg Complex.im h
    linarith
  · have := congrArg Complex.im h
    linarith
  · have := congrArg Complex.im h
    linarith

/-- Cubic root equations `σᵢ ^ 3 = σᵢ + 2` for `jacPadCSigma1`, `jacPadCSigma2`,
`jacPadCSigma3`. -/
theorem jacPadCSigma_pow_three :
    jacPadCSigma1 ^ 3 = jacPadCSigma1 + 2 ∧
      jacPadCSigma2 ^ 3 = jacPadCSigma2 + 2 ∧
      jacPadCSigma3 ^ 3 = jacPadCSigma3 + 2 := by
  simpa using pow_three_eq_of_charPoly_genTribRec charPoly_jacPadRec_eq_prod

/-- Algebraic identity `genTribPhi σ₂ σ₃ 1 1 1 = (σ₁ + 1) * σ₁` whenever
`(genTribRec 0 1 2).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)`. -/
theorem jacPadPhi_eq {K : Type*} [CommRing K] {σ₁ σ₂ σ₃ : K}
    (hchar : (genTribRec (0 : K) 1 2).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)) :
    genTribPhi σ₂ σ₃ (1 : K) 1 1 = (σ₁ + 1) * σ₁ := by
  rw [genTribPhi_eq_gf_eval hchar]
  ring

private lemma jacPadPhi_one :
    genTribPhi jacPadCSigma2 jacPadCSigma3 (1 : ℂ) 1 1 =
      (jacPadCSigma1 + 1) * jacPadCSigma1 :=
  jacPadPhi_eq charPoly_jacPadRec_eq_prod

private lemma jacPadPhi_two :
    genTribPhi jacPadCSigma1 jacPadCSigma3 (1 : ℂ) 1 1 =
      (jacPadCSigma2 + 1) * jacPadCSigma2 :=
  jacPadPhi_eq (by rw [charPoly_jacPadRec_eq_prod]; ring)

private lemma jacPadPhi_three :
    genTribPhi jacPadCSigma1 jacPadCSigma2 (1 : ℂ) 1 1 =
      (jacPadCSigma3 + 1) * jacPadCSigma3 :=
  jacPadPhi_eq (by rw [charPoly_jacPadRec_eq_prod]; ring)

/-- Abstract field-level Binet formula for `jacPadSpinor` given any factored characteristic cubic
`(genTribRec 0 1 2).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃)` with distinct roots. -/
theorem jacPadSpinor_binet_of_charPoly {K : Type*} [Field K] {σ₁ σ₂ σ₃ : K}
    (hchar : (genTribRec (0 : K) 1 2).charPoly = (X - C σ₁) * (X - C σ₂) * (X - C σ₃))
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃) (n : ℕ) :
    (jacPadSpinor n : Fin 2 → SplitComplex K) =
      ((σ₁ + 1) * σ₁ ^ (n + 1) / ((σ₁ - σ₂) * (σ₁ - σ₃))) • binetZeta σ₁ +
        ((σ₂ + 1) * σ₂ ^ (n + 1) / ((σ₂ - σ₁) * (σ₂ - σ₃))) • binetZeta σ₂ +
        ((σ₃ + 1) * σ₃ ^ (n + 1) / ((σ₃ - σ₁) * (σ₃ - σ₂))) • binetZeta σ₃ := by
  have hbin := genTribSpinor_binet (0 : K) 1 2 1 1 1 hchar h12 h13 h23 n
  have hchar2 : (genTribRec (0 : K) 1 2).charPoly =
      (X - C σ₂) * (X - C σ₁) * (X - C σ₃) := by
    rw [hchar]
    ring
  have hchar3 : (genTribRec (0 : K) 1 2).charPoly =
      (X - C σ₃) * (X - C σ₁) * (X - C σ₂) := by
    rw [hchar]
    ring
  have hp1 := jacPadPhi_eq hchar
  have hp2 := jacPadPhi_eq hchar2
  have hp3 := jacPadPhi_eq hchar3
  rw [jacPadSpinor_def, hbin, hp1, hp2, hp3]
  simp only [pow_succ']
  congr 2
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring

/-- **Corollary `\ref{cor1}`, Bullet 3 (`main.tex:1306–1319`)**:
explicit Binet formula for `jacPadSpinor (R := ℂ) n` in terms of `jacPadCSigma1`,
`jacPadCSigma2`, `jacPadCSigma3`, and `binetZeta`. -/
theorem jacPadSpinor_binet (n : ℕ) :
    jacPadSpinor (R := ℂ) n =
      ((jacPadCSigma1 + 1) * jacPadCSigma1 ^ (n + 1) /
          ((jacPadCSigma1 - jacPadCSigma2) * (jacPadCSigma1 - jacPadCSigma3))) •
        binetZeta jacPadCSigma1 +
      ((jacPadCSigma2 + 1) * jacPadCSigma2 ^ (n + 1) /
          ((jacPadCSigma2 - jacPadCSigma1) * (jacPadCSigma2 - jacPadCSigma3))) •
        binetZeta jacPadCSigma2 +
      ((jacPadCSigma3 + 1) * jacPadCSigma3 ^ (n + 1) /
          ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2))) •
        binetZeta jacPadCSigma3 :=
  jacPadSpinor_binet_of_charPoly charPoly_jacPadRec_eq_prod
    jacPadCSigma_ne.1 jacPadCSigma_ne.2.1 jacPadCSigma_ne.2.2 n

end BinetFormula

section ExponentialGeneratingFunction

/-- Componentwise formal exponential generating function `∑_{n ≥ 0} (\breve{\upsilon}_n k / n!) X^n`
in `(SplitComplex R)⟦X⟧`. -/
noncomputable def jacPadSpinorEGF {R : Type*} [CommRing R] [Inv (SplitComplex R)]
    (k : Fin 2) : (SplitComplex R)⟦X⟧ :=
  genTribSpinorEGF 0 1 2 1 1 1 k

/-- Definitional expansion of `jacPadSpinorEGF`. -/
theorem jacPadSpinorEGF_def {R : Type*} [CommRing R] [Inv (SplitComplex R)] (k : Fin 2) :
    (jacPadSpinorEGF k : (SplitComplex R)⟦X⟧) = genTribSpinorEGF 0 1 2 1 1 1 k := by rfl

/-- The `n`-th coefficient of `jacPadSpinorEGF k` is
`(n.factorial : SplitComplex R)⁻¹ * jacPadSpinor n k`. -/
@[simp, grind =]
theorem coeff_jacPadSpinorEGF {R : Type*} [CommRing R] [Inv (SplitComplex R)]
    (k : Fin 2) (n : ℕ) :
    PowerSeries.coeff n (jacPadSpinorEGF k : (SplitComplex R)⟦X⟧) =
      (n.factorial : SplitComplex R)⁻¹ * jacPadSpinor n k := by
  rw [jacPadSpinorEGF_def, coeff_genTribSpinorEGF, jacPadSpinor_def]

/-- **Corollary `\ref{cor1}`, Bullet 4 (`main.tex:1321–1326`, formal power-series EGF)**:
formal EGF identity in `(SplitComplex ℂ)⟦X⟧`. -/
theorem jacPadSpinorEGF_eq (k : Fin 2) :
    (jacPadSpinorEGF k : (SplitComplex ℂ)⟦X⟧) =
      PowerSeries.C
          (((jacPadCSigma1 + 1) * jacPadCSigma1 /
              ((jacPadCSigma1 - jacPadCSigma2) * (jacPadCSigma1 - jacPadCSigma3))) •
            binetZeta jacPadCSigma1 k) *
        PowerSeries.rescale (algebraMap ℂ (SplitComplex ℂ) jacPadCSigma1)
          (PowerSeries.exp (SplitComplex ℂ)) +
      PowerSeries.C
          (((jacPadCSigma2 + 1) * jacPadCSigma2 /
              ((jacPadCSigma2 - jacPadCSigma1) * (jacPadCSigma2 - jacPadCSigma3))) •
            binetZeta jacPadCSigma2 k) *
        PowerSeries.rescale (algebraMap ℂ (SplitComplex ℂ) jacPadCSigma2)
          (PowerSeries.exp (SplitComplex ℂ)) +
      PowerSeries.C
          (((jacPadCSigma3 + 1) * jacPadCSigma3 /
              ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2))) •
            binetZeta jacPadCSigma3 k) *
        PowerSeries.rescale (algebraMap ℂ (SplitComplex ℂ) jacPadCSigma3)
          (PowerSeries.exp (SplitComplex ℂ)) := by
  have hegf := genTribSpinorEGF_eq (0 : ℂ) 1 2 1 1 1 charPoly_jacPadRec_eq_prod
    jacPadCSigma_ne.1 jacPadCSigma_ne.2.1 jacPadCSigma_ne.2.2 k
  rw [jacPadPhi_one, jacPadPhi_two, jacPadPhi_three] at hegf
  simpa [jacPadSpinorEGF_def] using hegf

/-- **Corollary `\ref{cor1}`, Bullet 4 (real-part analytic `HasSum` EGF)** over `ℂ`. -/
theorem hasSum_jacPadSpinor_re_egf (y : ℂ) (k : Fin 2) :
    HasSum (fun n : ℕ ↦ (jacPadSpinor (R := ℂ) n k).re * (y ^ n / (n.factorial : ℂ)))
      ((((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
          ((jacPadCSigma1 - jacPadCSigma2) * (jacPadCSigma1 - jacPadCSigma3))) •
        binetZeta jacPadCSigma1 +
        ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
          ((jacPadCSigma2 - jacPadCSigma1) * (jacPadCSigma2 - jacPadCSigma3))) •
        binetZeta jacPadCSigma2 +
        ((jacPadCSigma3 + 1) * jacPadCSigma3 * Complex.exp (jacPadCSigma3 * y) /
          ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2))) •
        binetZeta jacPadCSigma3) k).re := by
  have h := hasSum_genTribSpinor_re_egf (0 : ℂ) 1 2 1 1 1 charPoly_jacPadRec_eq_prod
    jacPadCSigma_ne.1 jacPadCSigma_ne.2.1 jacPadCSigma_ne.2.2 y k
  rw [jacPadPhi_one, jacPadPhi_two, jacPadPhi_three] at h
  simpa [jacPadSpinor_def] using h

/-- **Corollary `\ref{cor1}`, Bullet 4 (imaginary-part analytic `HasSum` EGF)** over `ℂ`. -/
theorem hasSum_jacPadSpinor_im_egf (y : ℂ) (k : Fin 2) :
    HasSum (fun n : ℕ ↦ (jacPadSpinor (R := ℂ) n k).im * (y ^ n / (n.factorial : ℂ)))
      ((((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
          ((jacPadCSigma1 - jacPadCSigma2) * (jacPadCSigma1 - jacPadCSigma3))) •
        binetZeta jacPadCSigma1 +
        ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
          ((jacPadCSigma2 - jacPadCSigma1) * (jacPadCSigma2 - jacPadCSigma3))) •
        binetZeta jacPadCSigma2 +
        ((jacPadCSigma3 + 1) * jacPadCSigma3 * Complex.exp (jacPadCSigma3 * y) /
          ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2))) •
        binetZeta jacPadCSigma3) k).im := by
  have h := hasSum_genTribSpinor_im_egf (0 : ℂ) 1 2 1 1 1 charPoly_jacPadRec_eq_prod
    jacPadCSigma_ne.1 jacPadCSigma_ne.2.1 jacPadCSigma_ne.2.2 y k
  rw [jacPadPhi_one, jacPadPhi_two, jacPadPhi_three] at h
  simpa [jacPadSpinor_def] using h

/-- Analytic `tsum` EGF identity for the real part of `jacPadSpinor`. -/
theorem tsum_jacPadSpinor_re_egf (y : ℂ) (k : Fin 2) :
    (∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).re * (y ^ n / (n.factorial : ℂ))) =
      ((((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
          ((jacPadCSigma1 - jacPadCSigma2) * (jacPadCSigma1 - jacPadCSigma3))) •
        binetZeta jacPadCSigma1 +
        ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
          ((jacPadCSigma2 - jacPadCSigma1) * (jacPadCSigma2 - jacPadCSigma3))) •
        binetZeta jacPadCSigma2 +
        ((jacPadCSigma3 + 1) * jacPadCSigma3 * Complex.exp (jacPadCSigma3 * y) /
          ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2))) •
        binetZeta jacPadCSigma3) k).re :=
  (hasSum_jacPadSpinor_re_egf y k).tsum_eq

/-- Analytic `tsum` EGF identity for the imaginary part of `jacPadSpinor`. -/
theorem tsum_jacPadSpinor_im_egf (y : ℂ) (k : Fin 2) :
    (∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).im * (y ^ n / (n.factorial : ℂ))) =
      ((((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
          ((jacPadCSigma1 - jacPadCSigma2) * (jacPadCSigma1 - jacPadCSigma3))) •
        binetZeta jacPadCSigma1 +
        ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
          ((jacPadCSigma2 - jacPadCSigma1) * (jacPadCSigma2 - jacPadCSigma3))) •
        binetZeta jacPadCSigma2 +
        ((jacPadCSigma3 + 1) * jacPadCSigma3 * Complex.exp (jacPadCSigma3 * y) /
          ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2))) •
        binetZeta jacPadCSigma3) k).im :=
  (hasSum_jacPadSpinor_im_egf y k).tsum_eq

/-- Combined `SplitComplex ℂ` componentwise `tsum` equality for the EGF of `jacPadSpinor`. -/
theorem mk_tsum_jacPadSpinor_egf (y : ℂ) (k : Fin 2) :
    (⟨∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).re * (y ^ n / (n.factorial : ℂ)),
        ∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).im * (y ^ n / (n.factorial : ℂ))⟩ :
        SplitComplex ℂ) =
      (((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
          ((jacPadCSigma1 - jacPadCSigma2) * (jacPadCSigma1 - jacPadCSigma3))) •
        binetZeta jacPadCSigma1 +
        ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
          ((jacPadCSigma2 - jacPadCSigma1) * (jacPadCSigma2 - jacPadCSigma3))) •
        binetZeta jacPadCSigma2 +
        ((jacPadCSigma3 + 1) * jacPadCSigma3 * Complex.exp (jacPadCSigma3 * y) /
          ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2))) •
        binetZeta jacPadCSigma3) k := by
  ext
  · exact tsum_jacPadSpinor_re_egf y k
  · exact tsum_jacPadSpinor_im_egf y k

/-- Counterexample refuting Bullet 4's literal third-term factor `(σ₃ + 1) σ₂` in
`main.tex:1324`: at `y = 0` and `k = 0`, subtracting the literal formula from
`mk_tsum_jacPadSpinor_egf` yields `(σ₃ + 1) / (σ₃ - σ₁) = 0` in `ℂ`, contradicting
`σ₃^3 = σ₃ + 2`. -/
theorem not_cor1_egf_literal_sigma2 :
    ¬ (∀ y : ℂ, ∀ k : Fin 2,
      (⟨∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).re * (y ^ n / (n.factorial : ℂ)),
        ∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).im * (y ^ n / (n.factorial : ℂ))⟩ :
        SplitComplex ℂ) =
        (((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
            ((jacPadCSigma1 - jacPadCSigma2) * (jacPadCSigma1 - jacPadCSigma3))) •
          binetZeta jacPadCSigma1 +
        ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
            ((jacPadCSigma2 - jacPadCSigma1) * (jacPadCSigma2 - jacPadCSigma3))) •
          binetZeta jacPadCSigma2 +
        ((jacPadCSigma3 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma3 * y) /
            ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2))) •
          binetZeta jacPadCSigma3) k) := by
  intro h
  have hlit := congrArg QuadraticAlgebra.re (h 0 0)
  have htrue := congrArg QuadraticAlgebra.re (mk_tsum_jacPadSpinor_egf 0 0)
  have heq := htrue.symm.trans hlit
  simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
    smul_eq_mul, binetZeta_zero, mul_one, mul_zero, Complex.exp_zero] at heq
  have h31 : jacPadCSigma3 - jacPadCSigma1 ≠ 0 := sub_ne_zero.mpr jacPadCSigma_ne.2.1.symm
  have h32 : jacPadCSigma3 - jacPadCSigma2 ≠ 0 := sub_ne_zero.mpr jacPadCSigma_ne.2.2.symm
  have hnum : (jacPadCSigma3 + 1) * (jacPadCSigma3 - jacPadCSigma2) = 0 := by
    have hdiff : ((jacPadCSigma3 + 1) * jacPadCSigma3 /
          ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2)) -
        (jacPadCSigma3 + 1) * jacPadCSigma2 /
          ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2))) = 0 := by
      linear_combination heq
    have hfrac : (jacPadCSigma3 + 1) * (jacPadCSigma3 - jacPadCSigma2) /
        ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2)) = 0 := by
      linear_combination hdiff
    exact (div_eq_zero_iff.mp hfrac).resolve_right (mul_ne_zero h31 h32)
  have hs3 : jacPadCSigma3 + 1 = 0 := (mul_eq_zero.mp hnum).resolve_right h32
  have hcub := jacPadCSigma_pow_three.2.2
  have hs3eq : jacPadCSigma3 = -1 := eq_neg_of_add_eq_zero_left hs3
  rw [hs3eq] at hcub
  norm_num at hcub

end ExponentialGeneratingFunction

section PoissonGeneratingFunction

/-- **Corollary `\ref{cor1}`, Bullet 5 (`main.tex:1327–1332`, formal power-series PGF)** in
`(SplitComplex ℂ)⟦X⟧`. -/
theorem jacPadSpinorPGF_eq (k : Fin 2) :
    PowerSeries.rescale (-1 : SplitComplex ℂ) (PowerSeries.exp (SplitComplex ℂ)) *
        jacPadSpinorEGF k =
      PowerSeries.C
          (((jacPadCSigma1 + 1) * jacPadCSigma1 /
              ((jacPadCSigma1 - jacPadCSigma2) * (jacPadCSigma1 - jacPadCSigma3))) •
            binetZeta jacPadCSigma1 k) *
        PowerSeries.rescale (algebraMap ℂ (SplitComplex ℂ) (jacPadCSigma1 - 1))
          (PowerSeries.exp (SplitComplex ℂ)) +
      PowerSeries.C
          (((jacPadCSigma2 + 1) * jacPadCSigma2 /
              ((jacPadCSigma2 - jacPadCSigma1) * (jacPadCSigma2 - jacPadCSigma3))) •
            binetZeta jacPadCSigma2 k) *
        PowerSeries.rescale (algebraMap ℂ (SplitComplex ℂ) (jacPadCSigma2 - 1))
          (PowerSeries.exp (SplitComplex ℂ)) +
      PowerSeries.C
          (((jacPadCSigma3 + 1) * jacPadCSigma3 /
              ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2))) •
            binetZeta jacPadCSigma3 k) *
        PowerSeries.rescale (algebraMap ℂ (SplitComplex ℂ) (jacPadCSigma3 - 1))
          (PowerSeries.exp (SplitComplex ℂ)) := by
  have hpgf := genTribSpinorPGF_eq (0 : ℂ) 1 2 1 1 1 charPoly_jacPadRec_eq_prod
    jacPadCSigma_ne.1 jacPadCSigma_ne.2.1 jacPadCSigma_ne.2.2 k
  rw [jacPadPhi_one, jacPadPhi_two, jacPadPhi_three] at hpgf
  simpa [jacPadSpinorEGF_def] using hpgf

/-- Inverse-unit exponential form of the formal PGF in `(SplitComplex ℂ)⟦X⟧`. -/
theorem jacPadSpinorPGF_eq_mul_inv_exp (k : Fin 2) :
    (PowerSeries.isUnit_exp (SplitComplex ℂ)).unit⁻¹.val * jacPadSpinorEGF k =
      PowerSeries.C
          (((jacPadCSigma1 + 1) * jacPadCSigma1 /
              ((jacPadCSigma1 - jacPadCSigma2) * (jacPadCSigma1 - jacPadCSigma3))) •
            binetZeta jacPadCSigma1 k) *
        PowerSeries.rescale (algebraMap ℂ (SplitComplex ℂ) (jacPadCSigma1 - 1))
          (PowerSeries.exp (SplitComplex ℂ)) +
      PowerSeries.C
          (((jacPadCSigma2 + 1) * jacPadCSigma2 /
              ((jacPadCSigma2 - jacPadCSigma1) * (jacPadCSigma2 - jacPadCSigma3))) •
            binetZeta jacPadCSigma2 k) *
        PowerSeries.rescale (algebraMap ℂ (SplitComplex ℂ) (jacPadCSigma2 - 1))
          (PowerSeries.exp (SplitComplex ℂ)) +
      PowerSeries.C
          (((jacPadCSigma3 + 1) * jacPadCSigma3 /
              ((jacPadCSigma3 - jacPadCSigma1) * (jacPadCSigma3 - jacPadCSigma2))) •
            binetZeta jacPadCSigma3 k) *
        PowerSeries.rescale (algebraMap ℂ (SplitComplex ℂ) (jacPadCSigma3 - 1))
          (PowerSeries.exp (SplitComplex ℂ)) := by
  have hpgf := genTribSpinorPGF_eq_mul_inv_exp (0 : ℂ) 1 2 1 1 1 charPoly_jacPadRec_eq_prod
    jacPadCSigma_ne.1 jacPadCSigma_ne.2.1 jacPadCSigma_ne.2.2 k
  rw [jacPadPhi_one, jacPadPhi_two, jacPadPhi_three] at hpgf
  simpa [jacPadSpinorEGF_def] using hpgf

/-- **Corollary `\ref{cor1}`, Bullet 5 (real-part analytic `HasSum` PGF)** over `ℂ`. -/
theorem hasSum_jacPadSpinor_re_pgf (y : ℂ) (k : Fin 2) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-y) * ((jacPadSpinor (R := ℂ) n k).re * (y ^ n / (n.factorial : ℂ))))
      ((((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
            (Complex.exp y * ((jacPadCSigma1 - jacPadCSigma2) *
              (jacPadCSigma1 - jacPadCSigma3)))) • binetZeta jacPadCSigma1 +
          ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
            (Complex.exp y * ((jacPadCSigma2 - jacPadCSigma1) *
              (jacPadCSigma2 - jacPadCSigma3)))) • binetZeta jacPadCSigma2 +
          ((jacPadCSigma3 + 1) * jacPadCSigma3 * Complex.exp (jacPadCSigma3 * y) /
            (Complex.exp y * ((jacPadCSigma3 - jacPadCSigma1) *
              (jacPadCSigma3 - jacPadCSigma2)))) • binetZeta jacPadCSigma3) k).re := by
  have h := (hasSum_jacPadSpinor_re_egf y k).mul_left (Complex.exp (-y))
  convert h using 1
  simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
    smul_eq_mul, Complex.exp_neg, div_eq_mul_inv, mul_inv_rev]
  ring

/-- **Corollary `\ref{cor1}`, Bullet 5 (imaginary-part analytic `HasSum` PGF)** over `ℂ`. -/
theorem hasSum_jacPadSpinor_im_pgf (y : ℂ) (k : Fin 2) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-y) * ((jacPadSpinor (R := ℂ) n k).im * (y ^ n / (n.factorial : ℂ))))
      ((((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
            (Complex.exp y * ((jacPadCSigma1 - jacPadCSigma2) *
              (jacPadCSigma1 - jacPadCSigma3)))) • binetZeta jacPadCSigma1 +
          ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
            (Complex.exp y * ((jacPadCSigma2 - jacPadCSigma1) *
              (jacPadCSigma2 - jacPadCSigma3)))) • binetZeta jacPadCSigma2 +
          ((jacPadCSigma3 + 1) * jacPadCSigma3 * Complex.exp (jacPadCSigma3 * y) /
            (Complex.exp y * ((jacPadCSigma3 - jacPadCSigma1) *
              (jacPadCSigma3 - jacPadCSigma2)))) • binetZeta jacPadCSigma3) k).im := by
  have h := (hasSum_jacPadSpinor_im_egf y k).mul_left (Complex.exp (-y))
  convert h using 1
  simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
    smul_eq_mul, Complex.exp_neg, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Analytic `tsum` PGF identity (`e^{-y} * ∑' n, ... = ... / e^y`) for the real part of
`jacPadSpinor`. -/
theorem tsum_jacPadSpinor_re_pgf (y : ℂ) (k : Fin 2) :
    Complex.exp (-y) *
        (∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).re * (y ^ n / (n.factorial : ℂ))) =
      ((((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
            (Complex.exp y * ((jacPadCSigma1 - jacPadCSigma2) *
              (jacPadCSigma1 - jacPadCSigma3)))) • binetZeta jacPadCSigma1 +
          ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
            (Complex.exp y * ((jacPadCSigma2 - jacPadCSigma1) *
              (jacPadCSigma2 - jacPadCSigma3)))) • binetZeta jacPadCSigma2 +
          ((jacPadCSigma3 + 1) * jacPadCSigma3 * Complex.exp (jacPadCSigma3 * y) /
            (Complex.exp y * ((jacPadCSigma3 - jacPadCSigma1) *
              (jacPadCSigma3 - jacPadCSigma2)))) • binetZeta jacPadCSigma3) k).re := by
  rw [← tsum_mul_left]
  exact (hasSum_jacPadSpinor_re_pgf y k).tsum_eq

/-- Analytic `tsum` PGF identity (`e^{-y} * ∑' n, ... = ... / e^y`) for the imaginary part of
`jacPadSpinor`. -/
theorem tsum_jacPadSpinor_im_pgf (y : ℂ) (k : Fin 2) :
    Complex.exp (-y) *
        (∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).im * (y ^ n / (n.factorial : ℂ))) =
      ((((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
            (Complex.exp y * ((jacPadCSigma1 - jacPadCSigma2) *
              (jacPadCSigma1 - jacPadCSigma3)))) • binetZeta jacPadCSigma1 +
          ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
            (Complex.exp y * ((jacPadCSigma2 - jacPadCSigma1) *
              (jacPadCSigma2 - jacPadCSigma3)))) • binetZeta jacPadCSigma2 +
          ((jacPadCSigma3 + 1) * jacPadCSigma3 * Complex.exp (jacPadCSigma3 * y) /
            (Complex.exp y * ((jacPadCSigma3 - jacPadCSigma1) *
              (jacPadCSigma3 - jacPadCSigma2)))) • binetZeta jacPadCSigma3) k).im := by
  rw [← tsum_mul_left]
  exact (hasSum_jacPadSpinor_im_pgf y k).tsum_eq

/-- Combined `SplitComplex ℂ` componentwise `tsum` equality for the PGF of `jacPadSpinor`. -/
theorem mk_tsum_jacPadSpinor_pgf (y : ℂ) (k : Fin 2) :
    (⟨Complex.exp (-y) *
          (∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).re * (y ^ n / (n.factorial : ℂ))),
        Complex.exp (-y) *
          (∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).im * (y ^ n / (n.factorial : ℂ)))⟩ :
        SplitComplex ℂ) =
      (((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
            (Complex.exp y * ((jacPadCSigma1 - jacPadCSigma2) *
              (jacPadCSigma1 - jacPadCSigma3)))) • binetZeta jacPadCSigma1 +
          ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
            (Complex.exp y * ((jacPadCSigma2 - jacPadCSigma1) *
              (jacPadCSigma2 - jacPadCSigma3)))) • binetZeta jacPadCSigma2 +
          ((jacPadCSigma3 + 1) * jacPadCSigma3 * Complex.exp (jacPadCSigma3 * y) /
            (Complex.exp y * ((jacPadCSigma3 - jacPadCSigma1) *
              (jacPadCSigma3 - jacPadCSigma2)))) • binetZeta jacPadCSigma3) k := by
  ext
  · exact tsum_jacPadSpinor_re_pgf y k
  · exact tsum_jacPadSpinor_im_pgf y k

/-- Counterexample refuting Bullet 5's literal third-term factor `(σ₃ + 1) σ₂` in
`main.tex:1330`: multiplying both sides by `e^y` reduces directly to
`not_cor1_egf_literal_sigma2`. -/
theorem not_cor1_pgf_literal_sigma2 :
    ¬ (∀ y : ℂ, ∀ k : Fin 2,
      (⟨Complex.exp (-y) *
            (∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).re * (y ^ n / (n.factorial : ℂ))),
          Complex.exp (-y) *
            (∑' n : ℕ, (jacPadSpinor (R := ℂ) n k).im * (y ^ n / (n.factorial : ℂ)))⟩ :
          SplitComplex ℂ) =
        (((jacPadCSigma1 + 1) * jacPadCSigma1 * Complex.exp (jacPadCSigma1 * y) /
              (Complex.exp y * ((jacPadCSigma1 - jacPadCSigma2) *
                (jacPadCSigma1 - jacPadCSigma3)))) • binetZeta jacPadCSigma1 +
            ((jacPadCSigma2 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma2 * y) /
              (Complex.exp y * ((jacPadCSigma2 - jacPadCSigma1) *
                (jacPadCSigma2 - jacPadCSigma3)))) • binetZeta jacPadCSigma2 +
            ((jacPadCSigma3 + 1) * jacPadCSigma2 * Complex.exp (jacPadCSigma3 * y) /
              (Complex.exp y * ((jacPadCSigma3 - jacPadCSigma1) *
                (jacPadCSigma3 - jacPadCSigma2)))) • binetZeta jacPadCSigma3) k) := by
  intro h
  apply not_cor1_egf_literal_sigma2
  intro y k
  have hp := h y k
  have he0 : Complex.exp y ≠ 0 := Complex.exp_ne_zero y
  have hexp_mul : Complex.exp y * Complex.exp (-y) = 1 := by
    rw [Complex.exp_neg, mul_inv_cancel₀ he0]
  ext
  · have hre := congrArg (fun z : SplitComplex ℂ ↦ Complex.exp y * z.re) hp
    dsimp only at hre
    rw [← mul_assoc, hexp_mul, one_mul] at hre
    rw [hre]
    simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
      smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
    field_simp [he0]
  · have him := congrArg (fun z : SplitComplex ℂ ↦ Complex.exp y * z.im) hp
    dsimp only at him
    rw [← mul_assoc, hexp_mul, one_mul] at him
    rw [him]
    simp only [Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
      smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
    field_simp [he0]

end PoissonGeneratingFunction

section SummationFormulas

/-- **Corollary `\ref{cor1}`, Bullet 6 (`main.tex:1336`, multiplication form)**:
`2 • ∑_{n=0}^m ῠ_n = ῠ_{m+3} + ῠ_{m+2} - ῠ₂ - ῠ₁` over any `CommRing R` and all `m : ℕ`. -/
theorem sum_jacPadSpinor_mul {R : Type*} [CommRing R] (m : ℕ) :
    (2 : R) • ∑ n ∈ range (m + 1), (jacPadSpinor n : Fin 2 → SplitComplex R) =
      jacPadSpinor (m + 3) + jacPadSpinor (m + 2) - jacPadSpinor 2 - jacPadSpinor 1 := by
  have h := sum_genTribSpinor_mul (0 : R) 1 2 1 1 1 m
  simp only [zero_add, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_sub, neg_smul,
    ← jacPadSpinor_def] at h
  have h2 : (1 + 2 - 1 : R) = 2 := by ring
  rw [h2] at h
  rw [h]
  ext k <;> simp <;> ring

/-- **Corollary `\ref{cor1}`, Bullet 6 (`main.tex:1338`, even-index multiplication form)**:
`2 • ∑_{n=0}^m ῠ_{2n} = ῠ_{2m+1} + 2 • ῠ_{2m} - ῠ₁` over any `CommRing R` and all `m : ℕ`. -/
theorem sum_even_jacPadSpinor_mul {R : Type*} [CommRing R] (m : ℕ) :
    (2 : R) • ∑ n ∈ range (m + 1), (jacPadSpinor (2 * n) : Fin 2 → SplitComplex R) =
      jacPadSpinor (2 * m + 1) + (2 : R) • jacPadSpinor (2 * m) - jacPadSpinor 1 := by
  have h := sum_even_genTribSpinor_mul_of_s_eq_one (0 : R) 1 2 1 1 1 rfl m
  simp only [zero_add, zero_smul, add_zero, ← jacPadSpinor_def] at h
  exact h

/-- **Corollary `\ref{cor1}`, Bullet 6 (`main.tex:1340`, odd-index multiplication form)**:
`2 • ∑_{n=0}^m ῠ_{2n+1} = ῠ_{2m+2} + 2 • ῠ_{2m+1} - ῠ₂` over any `CommRing R` and all
`m : ℕ`. -/
theorem sum_odd_jacPadSpinor_mul {R : Type*} [CommRing R] (m : ℕ) :
    (2 : R) • ∑ n ∈ range (m + 1), (jacPadSpinor (2 * n + 1) : Fin 2 → SplitComplex R) =
      jacPadSpinor (2 * m + 2) + (2 : R) • jacPadSpinor (2 * m + 1) - jacPadSpinor 2 := by
  have h := sum_odd_genTribSpinor_mul_of_s_eq_one (0 : R) 1 2 1 1 1 rfl m
  simp only [zero_add, zero_smul, add_zero, ← jacPadSpinor_def] at h
  exact h

/-- **Corollary `\ref{cor1}`, Bullet 6 (`main.tex:1336`, division form)**:
`∑_{n=0}^m ῠ_n = 2⁻¹ • (ῠ_{m+3} + ῠ_{m+2} - ῠ₂ - ῠ₁)` over a field `R` with `(2 : R) ≠ 0`. -/
theorem sum_jacPadSpinor {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) (m : ℕ) :
    ∑ n ∈ range (m + 1), (jacPadSpinor n : Fin 2 → SplitComplex R) =
      (2 : R)⁻¹ • (jacPadSpinor (m + 3) + jacPadSpinor (m + 2) -
        jacPadSpinor 2 - jacPadSpinor 1) := by
  rw [← sum_jacPadSpinor_mul, inv_smul_smul₀ h2]

/-- **Corollary `\ref{cor1}`, Bullet 6 (`main.tex:1338`, even-index division form)**:
`∑_{n=0}^m ῠ_{2n} = 2⁻¹ • (ῠ_{2m+1} + 2 • ῠ_{2m} - ῠ₁)` over a field `R` with `(2 : R) ≠ 0`. -/
theorem sum_even_jacPadSpinor {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) (m : ℕ) :
    ∑ n ∈ range (m + 1), (jacPadSpinor (2 * n) : Fin 2 → SplitComplex R) =
      (2 : R)⁻¹ • (jacPadSpinor (2 * m + 1) + (2 : R) • jacPadSpinor (2 * m) -
        jacPadSpinor 1) := by
  rw [← sum_even_jacPadSpinor_mul, inv_smul_smul₀ h2]

/-- **Corollary `\ref{cor1}`, Bullet 6 (`main.tex:1340`, odd-index division form)**:
`∑_{n=0}^m ῠ_{2n+1} = 2⁻¹ • (ῠ_{2m+2} + 2 • ῠ_{2m+1} - ῠ₂)` over a field `R` with
`(2 : R) ≠ 0`. -/
theorem sum_odd_jacPadSpinor {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) (m : ℕ) :
    ∑ n ∈ range (m + 1), (jacPadSpinor (2 * n + 1) : Fin 2 → SplitComplex R) =
      (2 : R)⁻¹ • (jacPadSpinor (2 * m + 2) + (2 : R) • jacPadSpinor (2 * m + 1) -
        jacPadSpinor 2) := by
  rw [← sum_odd_jacPadSpinor_mul, inv_smul_smul₀ h2]

end SummationFormulas

section CompanionMatrix

/-- Explicit entries `[[0, 1, 2], [1, 0, 0], [0, 1, 0]]` of `genTribMatrix (0 : R) 1 2`. -/
theorem genTribMatrix_jacPad_eq {R : Type*} [Zero R] [One R] [OfNat R 2] :
    genTribMatrix (0 : R) 1 2 = ![![0, 1, 2], ![1, 0, 0], ![0, 1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Corollary `\ref{cor1}`, Bullet 7 (componentwise `mulVec` form, `main.tex:1343–1358`)**:
for all `n : ℕ` and `k : Fin 2`, `((genTribMatrix 0 1 2).map _ ^ n)` sends
`![ῠ₂ k, ῠ₁ k, ῠ₀ k]` to `![ῠ_{n+2} k, ῠ_{n+1} k, ῠ_n k]`. -/
theorem jacPadSpinor_matrix_pow_comp {R : Type*} [CommRing R] (n : ℕ) (k : Fin 2) :
    ((genTribMatrix (0 : R) 1 2).map (algebraMap R (SplitComplex R)) ^ n) *ᵥ
        ![jacPadSpinor 2 k, jacPadSpinor 1 k, jacPadSpinor 0 k] =
      ![jacPadSpinor (n + 2) k, jacPadSpinor (n + 1) k, jacPadSpinor n k] :=
  genTribSpinor_matrix_pow_comp (0 : R) 1 2 1 1 1 n k

/-- **Corollary `\ref{cor1}`, Bullet 7 (spinor-tuple form, `main.tex:1343–1358`)**:
for all `n : ℕ`, `genTribMatrix 0 1 2 ^ n` acts on `![ῠ₂, ῠ₁, ῠ₀]` to yield
`![ῠ_{n+2}, ῠ_{n+1}, ῠ_n]`. -/
theorem jacPadSpinor_matrix_pow {R : Type*} [CommRing R] (n : ℕ) :
    spinorMatAction (genTribMatrix (0 : R) 1 2 ^ n)
        ![(jacPadSpinor 2 : Fin 2 → SplitComplex R), jacPadSpinor 1, jacPadSpinor 0] =
      ![jacPadSpinor (n + 2), jacPadSpinor (n + 1), jacPadSpinor n] :=
  genTribSpinor_matrix_pow (0 : R) 1 2 1 1 1 n

end CompanionMatrix

section Determinants

/-- **Corollary `\ref{cor1}`, Bullet 8 (first determinant, `main.tex:1360–1371`)**:
for every `n : ℕ` and `k : Fin 2` over any commutative ring `R`,
`(genTribDet1Mat 0 1 2 1 1 1 n k).det = jacPadSpinor n k`. -/
theorem det_jacPadDet1Mat {R : Type*} [CommRing R] (n : ℕ) (k : Fin 2) :
    (genTribDet1Mat (0 : R) 1 2 1 1 1 n k).det = jacPadSpinor n k :=
  det_genTribDet1Mat 0 1 2 1 1 1 n k

/-- Over any commutative ring `R` in which `-8` is a unit, component `0` of the initial spinor
`jacPadSpinor 0 0 = 1 + 3j` is a unit in `SplitComplex R`. -/
theorem isUnit_jacPadSpinor_zero_zero {R : Type*} [CommRing R] (h8 : IsUnit (-8 : R)) :
    IsUnit (jacPadSpinor (R := R) 0 0) := by
  have h00 : jacPadSpinor (R := R) 0 0 = ⟨1, 3⟩ := by
    rw [jacPadSpinor_zero]
    rfl
  have h13 : (1 : R) ^ 2 - (3 : R) ^ 2 = -8 := by ring
  rw [h00, SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit]
  dsimp only
  rw [h13]
  exact h8

/-- Explicit inverse of `jacPadSpinor (R := ℝ) 0 0 = 1 + 3j` in `SplitComplex ℝ`:
`(1 + 3j) * (-1/8 + 3/8 j) = 1`. -/
theorem jacPadSpinor_zero_zero_mul_inv_real :
    jacPadSpinor (R := ℝ) 0 0 * ⟨-1 / 8, 3 / 8⟩ = 1 := by
  have h00 : jacPadSpinor (R := ℝ) 0 0 = ⟨1, 3⟩ := by
    rw [jacPadSpinor_zero]
    rfl
  rw [h00]
  ext <;> simp <;> norm_num

/-- **Corollary `\ref{cor1}`, Bullet 8 (second determinant on component `k = 0`, explicit-inverse
form, `main.tex:1372–1386`)**: whenever `2 * tInv = 1` and `ῠ₀ 0 * φ0Inv = 1`, the
`(n + 1) × (n + 1)` determinant equals `jacPadSpinor n 0`. -/
theorem det_jacPadDet2Mat_of_mul_eq_one {R : Type*} [CommRing R] {tInv φ0Inv : SplitComplex R}
    (ht : algebraMap R (SplitComplex R) 2 * tInv = 1)
    (hφ : jacPadSpinor (R := R) 0 0 * φ0Inv = 1) (n : ℕ) :
    (genTribDet2Mat (0 : R) 1 2 1 1 1 tInv φ0Inv n 0).det = jacPadSpinor n 0 :=
  det_genTribDet2Mat_of_mul_eq_one 0 1 2 1 1 1 tInv φ0Inv n 0 ht hφ

/-- **Corollary `\ref{cor1}`, Bullet 8 (second determinant on component `k = 0`, unit form,
`main.tex:1372–1386`)**: over any commutative ring `R` with `IsUnit (2 : R)` and `IsUnit (-8 : R)`,
`(genTribDet2Mat ... n 0).det = jacPadSpinor n 0`. -/
theorem det_jacPadDet2Mat {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) (h8 : IsUnit (-8 : R))
    (n : ℕ) :
    (genTribDet2Mat (0 : R) 1 2 1 1 1 (h2.map (algebraMap R (SplitComplex R))).unit⁻¹.val
        (isUnit_jacPadSpinor_zero_zero h8).unit⁻¹.val n 0).det =
      jacPadSpinor n 0 :=
  det_genTribDet2Mat 0 1 2 1 1 1 n 0 h2 (isUnit_jacPadSpinor_zero_zero h8)

/-- **Corollary `\ref{cor1}`, Bullet 8 (second determinant over `ℝ` on component `k = 0`,
`main.tex:1372–1386`)**: using `1 / 2` and `-1/8 + 3/8 j` explicitly. -/
theorem det_jacPadDet2Mat_real (n : ℕ) :
    (genTribDet2Mat (0 : ℝ) 1 2 1 1 1 (algebraMap ℝ (SplitComplex ℝ) (1 / 2))
        ⟨-1 / 8, 3 / 8⟩ n 0).det = jacPadSpinor n 0 := by
  refine det_jacPadDet2Mat_of_mul_eq_one ?_ jacPadSpinor_zero_zero_mul_inv_real n
  rw [← map_mul]
  norm_num

/-- **Counterexample to Bullet 8's `1 / ῠ₀` on component `k = 1` (`main.tex:1376`)**:
over `ℝ`, `jacPadSpinor 0 1 = -1 + j` is nonzero yet fails to be a unit in `SplitComplex ℝ` because
its split-complex norm is `(-1)^2 - 1^2 = 0`. -/
theorem not_isUnit_jacPadSpinor_zero_one :
    jacPadSpinor (R := ℝ) 0 1 ≠ 0 ∧ ¬ IsUnit (jacPadSpinor (R := ℝ) 0 1) := by
  have h01 : jacPadSpinor (R := ℝ) 0 1 = ⟨-1, 1⟩ := by
    rw [jacPadSpinor_zero]
    rfl
  refine ⟨?_, ?_⟩
  · rw [h01]
    intro h
    have hre := congrArg QuadraticAlgebra.re h
    norm_num at hre
  · rw [h01, SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit]
    norm_num

/-- The literal `5 × 5` matrix printed in `main.tex:1374–1383` at `n = 4`, `k = 0` over `ℝ`,
obtained from `genTribDet2Mat 0 1 2 1 1 1 (1 / 2) ⟨-1/8, 3/8⟩ 4 0` by replacing entry `(3, 4)`
(`t = 2`) with `1` as printed in `main.tex:1381`. -/
noncomputable def jacPadDet2LiteralMat : Matrix (Fin 5) (Fin 5) (SplitComplex ℝ) :=
  Matrix.of fun i j ↦
    if i = 3 ∧ j = 4 then 1
    else genTribDet2Mat (0 : ℝ) 1 2 1 1 1
      (algebraMap ℝ (SplitComplex ℝ) (1 / 2)) ⟨-1 / 8, 3 / 8⟩ 4 0 i j

/-- Definitional expansion of `jacPadDet2LiteralMat`. -/
theorem jacPadDet2LiteralMat_def :
    jacPadDet2LiteralMat =
      Matrix.of fun i j ↦
        if i = 3 ∧ j = 4 then 1
        else genTribDet2Mat (0 : ℝ) 1 2 1 1 1
          (algebraMap ℝ (SplitComplex ℝ) (1 / 2)) ⟨-1 / 8, 3 / 8⟩ 4 0 i j := by rfl

/-- Entrywise evaluation of `jacPadDet2LiteralMat`. -/
@[simp, grind =]
theorem jacPadDet2LiteralMat_apply (i j : Fin 5) :
    jacPadDet2LiteralMat i j =
      if i = 3 ∧ j = 4 then 1
      else genTribDet2Mat (0 : ℝ) 1 2 1 1 1
        (algebraMap ℝ (SplitComplex ℝ) (1 / 2)) ⟨-1 / 8, 3 / 8⟩ 4 0 i j := by rfl

/-- **Counterexample to Bullet 8's literal superdiagonal `1` in row `n - 1`, column `n`
(`main.tex:1381`)**: at `n = 4`, `k = 0` over `ℝ`, column `4` of the true matrix is `2` times
column `4` of `jacPadDet2LiteralMat`, so `jacPadSpinor 4 0 = 2 * jacPadDet2LiteralMat.det`,
refuting `jacPadDet2LiteralMat.det = jacPadSpinor 4 0` (`.re` is `3 / 2` versus `3`). -/
theorem not_cor1_det2_literal_entry_one :
    jacPadDet2LiteralMat.det ≠ jacPadSpinor (R := ℝ) 4 0 := by
  have hcol :
      genTribDet2Mat (0 : ℝ) 1 2 1 1 1 (algebraMap ℝ (SplitComplex ℝ) (1 / 2))
          ⟨-1 / 8, 3 / 8⟩ 4 0 =
        jacPadDet2LiteralMat.updateCol 4
          ((2 : SplitComplex ℝ) • fun i ↦ jacPadDet2LiteralMat i 4) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.updateCol_apply]
    fin_cases j
    · simp [jacPadDet2LiteralMat_apply]
    · simp [jacPadDet2LiteralMat_apply]
    · simp [jacPadDet2LiteralMat_apply]
    · simp [jacPadDet2LiteralMat_apply]
    · fin_cases i
      · simp [jacPadDet2LiteralMat_apply, genTribDet2Mat_apply]
      · simp [jacPadDet2LiteralMat_apply, genTribDet2Mat_apply]
      · simp [jacPadDet2LiteralMat_apply, genTribDet2Mat_apply]
      · simp [jacPadDet2LiteralMat_apply, genTribDet2Mat_apply, map_ofNat]
      · simp [jacPadDet2LiteralMat_apply, genTribDet2Mat_apply]
  have hdet_mul :
      (genTribDet2Mat (0 : ℝ) 1 2 1 1 1 (algebraMap ℝ (SplitComplex ℝ) (1 / 2))
          ⟨-1 / 8, 3 / 8⟩ 4 0).det =
        2 * jacPadDet2LiteralMat.det := by
    rw [hcol, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
  rw [det_jacPadDet2Mat_real 4] at hdet_mul
  intro hlit
  rw [hlit, jacPadSpinor_four] at hdet_mul
  have hre := congrArg QuadraticAlgebra.re hdet_mul
  simp at hre

end Determinants

end Papers.arxiv_2405_13184
