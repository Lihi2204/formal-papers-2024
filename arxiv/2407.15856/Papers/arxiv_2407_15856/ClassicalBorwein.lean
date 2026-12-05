module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Gonzalo Cao Labora, "An
   approach to Borwein integrals from the point of view of residue theory", arXiv:2407.15856
   (v1), https://arxiv.org/abs/2407.15856v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BorweinIntegral
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_15856.ContourResidue
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Borwein Integrals (`n ≤ 7`) and Breakdown at `n = 8`

This module formalizes Subsections 2.4 and 2.5 of Daniel Cao Labora and Gonzalo Cao Labora,
*"An approach to Borwein integrals from the point of view of residue theory"*
(`arXiv:2407.15856v1`).

## Main declarations

* `Papers.arxiv_2407_15856.classicalFreq`, `Papers.arxiv_2407_15856.classicalFreqVec`:
  classical Borwein frequencies `1 / (2 * j + 1)`.
* `Papers.arxiv_2407_15856.classicalBorweinIntegrand`,
  `Papers.arxiv_2407_15856.classicalBorweinIntegral`: integrand
  `∏ j < n, Real.sinc (x / (2 * j + 1))` and Lebesgue integral `I_n`.
* `Papers.arxiv_2407_15856.lambdaSigma`, `Papers.arxiv_2407_15856.mathcalS`,
  `Papers.arxiv_2407_15856.mathcalP`: signed frequency sums `λ_σ`, dominant-sign sum `mathcalS`,
  and weak-composition index set `mathcalP` of `n`-tuples summing to `n - 1`.
* `Papers.arxiv_2407_15856.residue_sum_eq_In1`,
  `Papers.arxiv_2407_15856.tendsto_classicalBorweinIntegrand_eq_In1`,
  `Papers.arxiv_2407_15856.classicalBorweinIntegral_eq_In1`,
  `Papers.arxiv_2407_15856.tendsto_classicalBorweinIntegrand_eq_In2`,
  `Papers.arxiv_2407_15856.classicalBorweinIntegral_eq_In2`: exact residue and `mathcalS`
  representations of `I_n`.
* `Papers.arxiv_2407_15856.mathcalS_eq_multinomial`,
  `Papers.arxiv_2407_15856.mathcalS_eq_sum_mathcalP`,
  `Papers.arxiv_2407_15856.symmetrization_equality`,
  `Papers.arxiv_2407_15856.mathcalS_eq`: multinomial expansion of `mathcalS`, symmetrization
  factorization over `{±1}^{n-1}`, and closed-form evaluation `2^(n - 1) * (n - 1)! / (2n - 1)!!`.
* `Papers.arxiv_2407_15856.classicalBorwein_one`,
  `Papers.arxiv_2407_15856.classicalBorwein_improper_le_seven`,
  `Papers.arxiv_2407_15856.classicalBorwein_le_seven`: classical Borwein theorem `I_n = π` for
  `1 ≤ n ≤ 7` (improper limit for `n = 1`, Lebesgue and improper integrals for `2 ≤ n ≤ 7`).
* `Papers.arxiv_2407_15856.pi8_identity`, `Papers.arxiv_2407_15856.lambdaStar8`,
  `Papers.arxiv_2407_15856.lambdaStar8_neg`,
  `Papers.arxiv_2407_15856.classicalBorweinIntegral_eight`,
  `Papers.arxiv_2407_15856.classicalBorweinIntegral_eight_lt_pi`: breakdown identity for all
  `n ≥ 1`, sign reversal `λ* < 0`, exact rational value of `I_8 / π`, and `I_8 < π`.

## Source correspondence

* Section 1 & Subsection 2.4 (`arXiv:2407.15856v1`, pp. 2, 4–6):
  - `classicalFreq`, `classicalBorweinIntegrand`, `classicalBorweinIntegral`: classical Borwein
    integrals `I_n`.
  - Eqs. (2.2)–(2.3) (`\eqref{eq:In1}`, `\eqref{eq:In2}`): `residue_sum_eq_In1`,
    `tendsto_classicalBorweinIntegrand_eq_In1`, `classicalBorweinIntegral_eq_In1`,
    `tendsto_classicalBorweinIntegrand_eq_In2`, `classicalBorweinIntegral_eq_In2`.
  - Eqs. (2.4)–(2.6) (`\eqref{eq:S}`, `\eqref{eq:S2}`, `\eqref{eq:symmetrization_equality}`):
    `mathcalS_eq_multinomial`, `mathcalS_eq_sum_mathcalP`, `symmetrization_equality`,
    `mathcalS_eq`.
  - Classical Borwein theorem (`I_n = π` for `1 ≤ n ≤ 7`): `classicalBorwein_one`,
    `classicalBorwein_improper_le_seven`, `classicalBorwein_le_seven`.
* Subsection 2.5 (`arXiv:2407.15856v1`, pp. 6–7):
  - Eq. (2.7) (`\eqref{pi8}`): `pi8_identity`.
  - Breakdown at `n = 8`: `lambdaStar8_eq`, `lambdaStar8_neg`,
    `classicalBorweinIntegral_eight_eq_abs`, `classicalBorweinIntegral_eight`,
    `classicalBorweinIntegral_eight_lt_pi`.

## Formalization Notes

None in Subsections 2.4–2.5.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Interval Nat Real

namespace Papers.arxiv_2407_15856

/-! ### Classical Borwein Frequencies, Integrands, and Integrals -/

/-- The `j`-th classical Borwein frequency `1 / (2 * j + 1)` (0-indexed so `j = 0` gives `1`). -/
noncomputable def classicalFreq (j : ℕ) : ℝ :=
  1 / (2 * (j : ℝ) + 1)

/-- Definitional unfolding of `classicalFreq`. -/
theorem classicalFreq_def (j : ℕ) : classicalFreq j = 1 / (2 * (j : ℝ) + 1) :=
  rfl

/-- Leading classical Borwein frequency at `j = 0`. -/
@[simp]
theorem classicalFreq_zero : classicalFreq 0 = 1 := by
  simp [classicalFreq]

/-- Every classical Borwein frequency `classicalFreq j` is strictly positive. -/
theorem classicalFreq_pos (j : ℕ) : 0 < classicalFreq j := by
  rw [classicalFreq]
  positivity

/-- The finite tuple `Fin n → ℝ` of classical Borwein frequencies `j ↦ 1 / (2 * j + 1)`. -/
noncomputable def classicalFreqVec (n : ℕ) : Fin n → ℝ :=
  fun j ↦ classicalFreq j

/-- Definitional unfolding of `classicalFreqVec`. -/
theorem classicalFreqVec_def (n : ℕ) (j : Fin n) :
    classicalFreqVec n j = classicalFreq j :=
  rfl

/-- Every entry of `classicalFreqVec n` is strictly positive. -/
theorem classicalFreqVec_pos (n : ℕ) (j : Fin n) : 0 < classicalFreqVec n j :=
  classicalFreq_pos j

/-- Product of the first `n` classical Borwein frequencies equals
`(Nat.doubleFactorial (2 * n - 1))⁻¹`. -/
theorem prod_classicalFreqVec (n : ℕ) :
    (∏ j : Fin n, classicalFreqVec n j) = (Nat.doubleFactorial (2 * n - 1) : ℝ)⁻¹ := by
  rw [doubleFactorial_odd_eq_prod]
  push_cast
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [classicalFreqVec, classicalFreq, one_div]

/-- The classical Borwein sinc-product integrand `∏ j < n, Real.sinc (x / (2 * j + 1))`. -/
noncomputable def classicalBorweinIntegrand (n : ℕ) (x : ℝ) : ℝ :=
  ∏ j : Fin n, Real.sinc (classicalFreq j * x)

/-- Definitional unfolding of `classicalBorweinIntegrand`. -/
theorem classicalBorweinIntegrand_def (n : ℕ) (x : ℝ) :
    classicalBorweinIntegrand n x = ∏ j : Fin n, Real.sinc (classicalFreq j * x) :=
  rfl

/-- Compatibility of `classicalBorweinIntegrand` with `classicalFreqVec`. -/
theorem classicalBorweinIntegrand_eq_prod_vec (n : ℕ) (x : ℝ) :
    classicalBorweinIntegrand n x = ∏ j : Fin n, Real.sinc (classicalFreqVec n j * x) :=
  rfl

/-- For `n ≥ 2`, `classicalBorweinIntegrand n` is Lebesgue integrable on `ℝ`. -/
theorem integrable_classicalBorweinIntegrand {n : ℕ} (hn : 2 ≤ n) :
    Integrable (classicalBorweinIntegrand n) :=
  Real.integrable_prod_sinc hn (classicalFreqVec n) (classicalFreqVec_pos n)

/-- The `n`-th classical Borwein integral `I_n = ∫_{-∞}^∞ ∏ j < n, Real.sinc (x / (2 * j + 1)) dx`.
For `n ≥ 2` this is a genuine Lebesgue integral; for `n = 1` (`Real.sinc` not Lebesgue integrable),
its symmetric improper integral is evaluated in `classicalBorwein_one`. -/
noncomputable def classicalBorweinIntegral (n : ℕ) : ℝ :=
  ∫ x : ℝ, classicalBorweinIntegrand n x

/-- Definitional unfolding of `classicalBorweinIntegral`. -/
theorem classicalBorweinIntegral_def (n : ℕ) :
    classicalBorweinIntegral n = ∫ x : ℝ, classicalBorweinIntegrand n x :=
  rfl

/-! ### Signed Frequencies and Exact Residue Formulas -/

/-- Signed frequency sum `λ_σ = ∑ j < n, σ_j / (2 * j + 1)` for `σ : Fin n → Bool`. -/
noncomputable def lambdaSigma {n : ℕ} (σ : Fin n → Bool) : ℝ :=
  Real.borweinFreq (classicalFreqVec n) σ

/-- Definitional unfolding of `lambdaSigma`. -/
theorem lambdaSigma_def {n : ℕ} (σ : Fin n → Bool) :
    lambdaSigma σ = ∑ j : Fin n, Real.signWeight (σ j) * classicalFreq j :=
  rfl

/-- Negating all signs negates `lambdaSigma`. -/
@[simp]
theorem lambdaSigma_not {n : ℕ} (σ : Fin n → Bool) :
    lambdaSigma (fun j ↦ !(σ j)) = -lambdaSigma σ :=
  Real.borweinFreq_not (classicalFreqVec n) σ

/-- Exact residue identity for `1 ≤ n`:
`2πi ∑_{λ_σ > 0} Res(((2n - 1)!! / (2i)^n) * exp (λ_σ * i * z) / z^n * ∏ j, σ_j, 0) =`
`π ∑_{λ_σ > 0} ((2n - 1)!! / (n - 1)!) * (λ_σ / 2)^(n - 1) * ∏ j, σ_j`. -/
theorem residue_sum_eq_In1 {n : ℕ} (hn : 1 ≤ n) :
    2 * (Real.pi : ℂ) * Complex.I *
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ 0 < lambdaSigma σ),
          TauCeti.Contour.residue
            (fun z : ℂ ↦
              ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
                Complex.exp ((lambdaSigma σ : ℂ) * Complex.I * z) / z ^ n *
                (Real.borweinParity σ : ℂ)) 0) =
      ((Real.pi *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ 0 < lambdaSigma σ),
          (Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ) *
            (lambdaSigma σ / 2) ^ (n - 1) * Real.borweinParity σ : ℝ) : ℂ) := by
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [residue_oddDoubleFactorial_exp_mul_zpow_zero_mul (lambdaSigma σ : ℂ)
    (Real.borweinParity σ : ℂ) n hn]
  have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  calc
    2 * (Real.pi : ℂ) * Complex.I *
        ((2 * Complex.I)⁻¹ *
          ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (Nat.factorial (n - 1) : ℂ)) *
          ((lambdaSigma σ : ℂ) / 2) ^ (n - 1) * (Real.borweinParity σ : ℂ))
        = (Real.pi : ℂ) * ((2 * Complex.I) * (2 * Complex.I)⁻¹) *
            ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (Nat.factorial (n - 1) : ℂ)) *
            ((lambdaSigma σ : ℂ) / 2) ^ (n - 1) * (Real.borweinParity σ : ℂ) := by ring
    _ = (Real.pi : ℂ) *
          ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (Nat.factorial (n - 1) : ℂ) *
            ((lambdaSigma σ : ℂ) / 2) ^ (n - 1) * (Real.borweinParity σ : ℂ)) := by
          rw [mul_inv_cancel₀ h2I, mul_one]
          ring

private lemma doubleFactorial_odd_cast_ne_zero (n : ℕ) :
    (Nat.doubleFactorial (2 * n - 1) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * n - 1)).ne'

private theorem borweinIntegralValue_classicalFreqVec (n : ℕ) :
    Real.borweinIntegralValue (classicalFreqVec n) =
      Real.pi *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ 0 < lambdaSigma σ),
          (Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ) *
            (lambdaSigma σ / 2) ^ (n - 1) * Real.borweinParity σ := by
  rw [Real.borweinIntegralValue_def, prod_classicalFreqVec]
  rw [← Finset.sum_filter (p := fun σ : Fin n → Bool ↦ 0 < Real.borweinFreq (classicalFreqVec n) σ)]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hfact : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) two_ne_zero
  rw [lambdaSigma, div_pow]
  field_simp [doubleFactorial_odd_cast_ne_zero n, hfact, h2]

/-- **Improper-integral formula for `I_n` (`n ≥ 1`)**:
`∫_{-R}^R ∏ j < n, sinc(x / (2j + 1)) dx →`
`π ∑_{λ_σ > 0} ((2n - 1)!! / (n - 1)!) * (λ_σ / 2)^(n - 1) * ∏ j, σ_j`. -/
theorem tendsto_classicalBorweinIntegrand_eq_In1 {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, classicalBorweinIntegrand n x) atTop
      (𝓝 (Real.pi *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ 0 < lambdaSigma σ),
          (Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ) *
            (lambdaSigma σ / 2) ^ (n - 1) * Real.borweinParity σ)) := by
  rw [← borweinIntegralValue_classicalFreqVec n]
  exact Real.tendsto_integral_prod_sinc_atTop hn (classicalFreqVec n) (classicalFreqVec_pos n)

/-- **Improper-integral residue formula for `I_n` (`n ≥ 1`)**:
`∫_{-R}^R ∏ j < n, sinc(x / (2j + 1)) dx →`
`2πi ∑_{λ_σ > 0} Res(((2n - 1)!! / (2i)^n) * exp (λ_σ * i * z) / z^n * ∏ j, σ_j, 0)`. -/
theorem tendsto_classicalBorweinIntegrand_eq_residue_In1 {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun R : ℝ ↦ ((∫ x in (-R)..R, classicalBorweinIntegrand n x : ℝ) : ℂ)) atTop
      (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ 0 < lambdaSigma σ),
          TauCeti.Contour.residue
            (fun z : ℂ ↦
              ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
                Complex.exp ((lambdaSigma σ : ℂ) * Complex.I * z) / z ^ n *
                (Real.borweinParity σ : ℂ)) 0)) := by
  rw [residue_sum_eq_In1 hn]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_classicalBorweinIntegrand_eq_In1 hn)

/-- **Lebesgue-integral formula for `I_n` (`n ≥ 2`)**:
`I_n = π ∑_{λ_σ > 0} ((2n - 1)!! / (n - 1)!) * (λ_σ / 2)^(n - 1) * ∏ j, σ_j`. -/
theorem classicalBorweinIntegral_eq_In1 {n : ℕ} (hn : 2 ≤ n) :
    classicalBorweinIntegral n =
      Real.pi *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ 0 < lambdaSigma σ),
          (Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ) *
            (lambdaSigma σ / 2) ^ (n - 1) * Real.borweinParity σ := by
  have hcongr :
      classicalBorweinIntegrand n = fun x : ℝ ↦ ∏ j : Fin n, Real.sinc (classicalFreqVec n j * x) :=
    rfl
  rw [classicalBorweinIntegral, hcongr,
    Real.integral_prod_sinc hn (classicalFreqVec n) (classicalFreqVec_pos n),
    borweinIntegralValue_classicalFreqVec n]

/-- **Lebesgue-integral residue formula for `I_n` (`n ≥ 2`)**:
`(I_n : ℂ) =`
`2πi ∑_{λ_σ > 0} Res(((2n - 1)!! / (2i)^n) * exp (λ_σ * i * z) / z^n * ∏ j, σ_j, 0)`. -/
theorem classicalBorweinIntegral_eq_residue_In1 {n : ℕ} (hn : 2 ≤ n) :
    ((classicalBorweinIntegral n : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ 0 < lambdaSigma σ),
          TauCeti.Contour.residue
            (fun z : ℂ ↦
              ((Nat.doubleFactorial (2 * n - 1) : ℂ) / (2 * Complex.I) ^ n) *
                Complex.exp ((lambdaSigma σ : ℂ) * Complex.I * z) / z ^ n *
                (Real.borweinParity σ : ℂ)) 0 := by
  rw [residue_sum_eq_In1 (by omega), classicalBorweinIntegral_eq_In1 hn]

/-! ### Dominant-Sign Sum `mathcalS` and Reduction for `n ≤ 7` -/

/-- The dominant-sign sum
`mathcalS(n) = ∑_{σ₀ = 1} (∑ j < n, σ_j / (2 * j + 1))^(n - 1) * ∏ j < n, σ_j`. -/
noncomputable def mathcalS (n : ℕ) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ ∀ h : 0 < n, σ ⟨0, h⟩ = true),
    lambdaSigma σ ^ (n - 1) * Real.borweinParity σ

/-- Definitional unfolding of `mathcalS`. -/
theorem mathcalS_def (n : ℕ) :
    mathcalS n =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ ∀ h : 0 < n, σ ⟨0, h⟩ = true),
        lambdaSigma σ ^ (n - 1) * Real.borweinParity σ :=
  rfl

/-- For `n ≥ 1`, `mathcalS n` filters over `σ ⟨0, hn⟩ = true`. -/
theorem mathcalS_eq_filter {n : ℕ} (hn : 1 ≤ n) :
    mathcalS n =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ ⟨0, hn⟩ = true),
        lambdaSigma σ ^ (n - 1) * Real.borweinParity σ := by
  rw [mathcalS]
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h hn, fun h _ ↦ h⟩

private theorem abs_sum_tail_classicalFreq_lt_one {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (σ : Fin n → Bool) :
    |∑ j ∈ Finset.univ.erase (⟨0, hn1⟩ : Fin n), Real.signWeight (σ j) * classicalFreq j| < 1 := by
  let j0 : Fin n := ⟨0, hn1⟩
  let S : Finset (Fin n) := Finset.univ.erase j0
  have habs_sw : ∀ b : Bool, |Real.signWeight b| = 1 := fun b ↦ by cases b <;> simp
  have habs :
      |∑ j ∈ S, Real.signWeight (σ j) * classicalFreq j| ≤
        ∑ j ∈ S, classicalFreq j := by
    calc
      |∑ j ∈ S, Real.signWeight (σ j) * classicalFreq j|
          ≤ ∑ j ∈ S, |Real.signWeight (σ j) * classicalFreq j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ S, classicalFreq j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, habs_sw (σ j), one_mul, abs_of_pos (classicalFreq_pos j)]
  have himage :
      (∑ j ∈ S, classicalFreq j) =
        ∑ k ∈ S.image Fin.val, classicalFreq k := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Fin.ext hab
  have hsub : S.image Fin.val ⊆ Finset.Ico 1 7 := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    have hj0 : j ≠ j0 := (Finset.mem_erase.mp hj).1
    have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
    exact Finset.mem_Ico.mpr ⟨hj_pos, lt_of_lt_of_le j.isLt hn7⟩
  have hsum_le :
      (∑ k ∈ S.image Fin.val, classicalFreq k) ≤
        ∑ k ∈ Finset.Ico 1 7, classicalFreq k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (classicalFreq_pos k).le
  have hnum : (∑ k ∈ Finset.Ico 1 7, classicalFreq k) < 1 := by
    simp only [classicalFreq]
    norm_num [Finset.sum_Ico_succ_top]
  linarith

/-- For `1 ≤ n ≤ 7`, `0 < lambdaSigma σ` holds if and only if the leading sign is `true`
(`σ ⟨0, hn1⟩ = true`). -/
theorem zero_lt_lambdaSigma_iff_of_le_seven {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (σ : Fin n → Bool) :
    0 < lambdaSigma σ ↔ σ ⟨0, hn1⟩ = true := by
  have hsplit : lambdaSigma σ =
      Real.signWeight (σ ⟨0, hn1⟩) * classicalFreq 0 +
        ∑ j ∈ Finset.univ.erase (⟨0, hn1⟩ : Fin n), Real.signWeight (σ j) * classicalFreq j := by
    rw [lambdaSigma_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))]
  have htail := abs_sum_tail_classicalFreq_lt_one hn1 hn7 σ
  obtain ⟨hle, hlt⟩ := abs_lt.mp htail
  rw [hsplit, classicalFreq_zero]
  cases hσ0 : σ ⟨0, hn1⟩
  · simp only [Real.signWeight_false, neg_mul, one_mul, Bool.false_eq_true, iff_false, not_lt]
    linarith
  · simp only [Real.signWeight_true, one_mul, iff_true]
    linarith

/-- **Improper-integral `mathcalS`-representation for `1 ≤ n ≤ 7`**:
`∫_{-R}^R ∏ j < n, sinc(x / (2j + 1)) dx →`
`(π / 2^(n - 1)) * ((2n - 1)!! / (n - 1)!) * mathcalS n`. -/
theorem tendsto_classicalBorweinIntegrand_eq_In2 {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, classicalBorweinIntegrand n x) atTop
      (𝓝 (Real.pi / (2 : ℝ) ^ (n - 1) *
        ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ)) * mathcalS n)) := by
  have hlim := tendsto_classicalBorweinIntegrand_eq_In1 hn1
  have hfilt :
      Finset.univ.filter (fun σ : Fin n → Bool ↦ 0 < lambdaSigma σ) =
        Finset.univ.filter (fun σ : Fin n → Bool ↦ σ ⟨0, hn1⟩ = true) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact zero_lt_lambdaSigma_iff_of_le_seven hn1 hn7 σ
  have hval :
      (Real.pi *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ 0 < lambdaSigma σ),
          (Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ) *
            (lambdaSigma σ / 2) ^ (n - 1) * Real.borweinParity σ) =
      Real.pi / (2 : ℝ) ^ (n - 1) *
        ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ)) * mathcalS n := by
    rw [hfilt, mathcalS_eq_filter hn1]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [div_pow]
    ring
  rwa [hval] at hlim

/-- **Lebesgue-integral `mathcalS`-representation for `2 ≤ n ≤ 7`**:
`I_n = (π / 2^(n - 1)) * ((2n - 1)!! / (n - 1)!) * mathcalS n`. -/
theorem classicalBorweinIntegral_eq_In2 {n : ℕ} (hn2 : 2 ≤ n) (hn7 : n ≤ 7) :
    classicalBorweinIntegral n =
      Real.pi / (2 : ℝ) ^ (n - 1) *
        ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ)) * mathcalS n :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral (integrable_classicalBorweinIntegrand hn2)
      tendsto_neg_atTop_atBot tendsto_id)
    (tendsto_classicalBorweinIntegrand_eq_In2 (by omega) hn7)

/-! ### Multinomial Expansion and Symmetrization Evaluation of `mathcalS` -/

/-- Weak compositions `mathcalP n` of `n - 1` into `n` nonnegative integer parts:
`p : Fin n → ℕ` with `∑ j : Fin n, p j = n - 1`. -/
def mathcalP (n : ℕ) : Finset (Fin n → ℕ) :=
  Finset.univ.piAntidiag (n - 1)

/-- Definitional unfolding of `mathcalP`. -/
theorem mathcalP_def (n : ℕ) :
    mathcalP n = Finset.univ.piAntidiag (n - 1) :=
  rfl

/-- Membership characterization for `mathcalP n`. -/
@[simp]
theorem mem_mathcalP_iff {n : ℕ} (p : Fin n → ℕ) :
    p ∈ mathcalP n ↔ ∑ j : Fin n, p j = n - 1 := by
  simp [mathcalP]

/-- **Multinomial expansion of `mathcalS`**:
`mathcalS n =`
`∑_{σ₀ = 1} (∑_{p ∈ mathcalP n} multinomial(p) * ∏ j, (σ_j / (2j + 1))^(p j)) * ∏ j, σ_j`. -/
theorem mathcalS_eq_multinomial (n : ℕ) :
    mathcalS n =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ ∀ h : 0 < n, σ ⟨0, h⟩ = true),
        (∑ p ∈ mathcalP n,
          (Nat.multinomial Finset.univ p : ℝ) *
            ∏ j : Fin n, (Real.signWeight (σ j) * classicalFreq j) ^ p j) *
        Real.borweinParity σ := by
  rw [mathcalS]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [lambdaSigma_def, Finset.sum_pow_eq_sum_piAntidiag]
  push_cast [mathcalP]
  rfl

/-- **Grouped multinomial expansion of `mathcalS`** for `1 ≤ n`:
`mathcalS n = ∑_{p ∈ mathcalP n} multinomial(p) * (∏ j, (2j + 1)^(-p j)) *`
`∑_{σ₀ = 1} ∏_{j > 0} σ_j^(p j + 1)`. -/
theorem mathcalS_eq_sum_mathcalP {n : ℕ} (hn : 1 ≤ n) :
    mathcalS n =
      ∑ p ∈ mathcalP n,
        (Nat.multinomial Finset.univ p : ℝ) *
          (∏ j : Fin n, classicalFreq j ^ p j) *
          (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ ⟨0, hn⟩ = true),
            ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), Real.signWeight (σ j) ^ (p j + 1)) := by
  rw [mathcalS_eq_multinomial]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hfilt :
      Finset.univ.filter (fun σ : Fin n → Bool ↦ ∀ h : 0 < n, σ ⟨0, h⟩ = true) =
        Finset.univ.filter (fun σ : Fin n → Bool ↦ σ ⟨0, hn⟩ = true) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h hn, fun h _ ↦ h⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσ0 : σ ⟨0, hn⟩ = true := (Finset.mem_filter.mp hσ).2
  have hprod_split :
      (∏ j : Fin n, (Real.signWeight (σ j) * classicalFreq j) ^ p j) * Real.borweinParity σ =
        (∏ j : Fin n, classicalFreq j ^ p j) *
          ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), Real.signWeight (σ j) ^ (p j + 1) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Real.borweinParity_def]
    have hpow_add :
        (∏ j : Fin n, Real.signWeight (σ j) ^ p j) * (∏ j : Fin n, Real.signWeight (σ j)) =
          ∏ j : Fin n, Real.signWeight (σ j) ^ (p j + 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [pow_succ]
    have herase :
        (∏ j : Fin n, Real.signWeight (σ j) ^ (p j + 1)) =
          ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), Real.signWeight (σ j) ^ (p j + 1) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin n ↦ Real.signWeight (σ j) ^ (p j + 1)) (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
        hσ0, Real.signWeight_true, one_pow, one_mul]
    calc
      (∏ j : Fin n, Real.signWeight (σ j) ^ p j) * (∏ j : Fin n, classicalFreq j ^ p j) *
          ∏ j : Fin n, Real.signWeight (σ j)
          = (∏ j : Fin n, classicalFreq j ^ p j) *
              ((∏ j : Fin n, Real.signWeight (σ j) ^ p j) *
                ∏ j : Fin n, Real.signWeight (σ j)) := by
            ring
      _ = (∏ j : Fin n, classicalFreq j ^ p j) *
            ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), Real.signWeight (σ j) ^ (p j + 1) := by
          rw [hpow_add, herase]
  rw [mul_assoc, hprod_split, ← mul_assoc]

/-- **Symmetrization equality**: for `1 ≤ n` and any `p : Fin n → ℕ`,
`∑_{σ₀ = 1} ∏_{j > 0} σ_j^(p j + 1) = ∏_{j > 0} ∑_{b ∈ {±1}} b^(p j + 1) =`
`∏_{j > 0} 2 · 𝟙_{Odd (p j)}`. -/
theorem symmetrization_equality {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℕ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ ⟨0, hn⟩ = true),
        ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), Real.signWeight (σ j) ^ (p j + 1)) =
      (∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ∑ b : Bool, Real.signWeight b ^ (p j + 1)) ∧
    (∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ∑ b : Bool, Real.signWeight b ^ (p j + 1)) =
      (∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (2 : ℝ) * (if Odd (p j) then 1 else 0)) := by
  let j0 : Fin n := ⟨0, hn⟩
  have hsecond :
      (∏ j ∈ Finset.univ.erase j0, ∑ b : Bool, Real.signWeight b ^ (p j + 1)) =
        ∏ j ∈ Finset.univ.erase j0, (2 : ℝ) * (if Odd (p j) then 1 else 0) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.sum_signWeight_pow_succ]
    split_ifs <;> ring
  have hprod_ite :
      (∏ j ∈ Finset.univ.erase j0, (2 : ℝ) * (if Odd (p j) then 1 else 0)) =
        if ∀ j ∈ Finset.univ.erase j0, Odd (p j) then (2 : ℝ) ^ (n - 1) else 0 := by
    split_ifs with hall
    · have hconst :
          (∏ j ∈ Finset.univ.erase j0, (2 : ℝ) * (if Odd (p j) then 1 else 0)) =
            ∏ _ ∈ Finset.univ.erase j0, (2 : ℝ) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [hall j hj]
      rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin]
    · push Not at hall
      obtain ⟨j₁, hj₁mem, hj₁not⟩ := hall
      exact Finset.prod_eq_zero hj₁mem (by simp [hj₁not])
  have hfirst :
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ j0 = true),
          ∏ j ∈ Finset.univ.erase j0, Real.signWeight (σ j) ^ (p j + 1)) =
        if ∀ j ∈ Finset.univ.erase j0, Odd (p j) then (2 : ℝ) ^ (n - 1) else 0 := by
    have hcongr :
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ j0 = true),
            ∏ j ∈ Finset.univ.erase j0, Real.signWeight (σ j) ^ (p j + 1)) =
          ∑ σ ∈ Finset.univ.filter
              (fun σ : Fin n → Bool ↦ ∀ j ∈ ({j0} : Finset (Fin n)), σ j = true),
            ∏ j : Fin n, Real.signWeight (σ j) ^ (p j + 1) := by
      have hfilt :
          Finset.univ.filter (fun σ : Fin n → Bool ↦ σ j0 = true) =
            Finset.univ.filter
              (fun σ : Fin n → Bool ↦ ∀ j ∈ ({j0} : Finset (Fin n)), σ j = true) := by
        ext σ
        simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hσ0 : σ j0 = true := by simpa using (Finset.mem_filter.mp hσ).2
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin n ↦ Real.signWeight (σ j) ^ (p j + 1)) (Finset.mem_univ j0),
        hσ0, Real.signWeight_true, one_pow, one_mul]
    rw [hcongr, Real.sum_borweinParity_mul_pow_eq_ite_odd n {j0} p]
    simp only [Finset.card_singleton, Finset.mem_singleton]
    congr 1
    ext
    simp [Finset.mem_erase]
  exact ⟨hfirst.trans (hsecond.trans hprod_ite).symm, hsecond⟩

/-- **Exact closed-form evaluation of `mathcalS n`** for `1 ≤ n`:
`mathcalS n = 2^(n - 1) * (n - 1)! / (2n - 1)!!`. -/
theorem mathcalS_eq {n : ℕ} (hn : 1 ≤ n) :
    mathcalS n =
      (2 : ℝ) ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) / (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  rw [mathcalS_eq_sum_mathcalP hn]
  let j0 : Fin n := ⟨0, hn⟩
  let p₀ : Fin n → ℕ := fun j ↦ if j = j0 then 0 else 1
  have hp₀_mem : p₀ ∈ mathcalP n := by
    rw [mem_mathcalP_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have h0 : p₀ j0 = 0 := by simp [p₀]
    have htail : (∑ j ∈ Finset.univ.erase j0, p₀ j) = n - 1 := by
      have hc : (∑ j ∈ Finset.univ.erase j0, p₀ j) =
          ∑ _ ∈ Finset.univ.erase j0, (1 : ℕ) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [p₀, (Finset.mem_erase.mp hj).1]
      rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hiff : ∀ p ∈ mathcalP n,
      (∀ j ∈ Finset.univ.erase j0, Odd (p j)) ↔ p = p₀ := by
    intro p hp
    constructor
    · intro hodd
      have hp_sum : p j0 + ∑ j ∈ Finset.univ.erase j0, p j = n - 1 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        exact (mem_mathcalP_iff p).mp hp
      have hge1 : ∀ j ∈ Finset.univ.erase j0, 1 ≤ p j := by
        intro j hj
        obtain ⟨k, hk⟩ := hodd j hj
        omega
      have hsum_ge : n - 1 ≤ ∑ j ∈ Finset.univ.erase j0, p j := by
        have h1 : (∑ _ ∈ Finset.univ.erase j0, (1 : ℕ)) ≤
            ∑ j ∈ Finset.univ.erase j0, p j :=
          Finset.sum_le_sum hge1
        rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
      have hp0_eq : p j0 = 0 := by omega
      have hsum_eq : ∑ j ∈ Finset.univ.erase j0, p j =
          ∑ _ ∈ Finset.univ.erase j0, (1 : ℕ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      have hp_tail : ∀ j ∈ Finset.univ.erase j0, p j = 1 := by
        intro j hj
        by_contra hne
        have hgt : 1 < p j := lt_of_le_of_ne (hge1 j hj) (Ne.symm hne)
        have hstrict :
            (∑ _ ∈ Finset.univ.erase j0, (1 : ℕ)) <
              ∑ x ∈ Finset.univ.erase j0, p x :=
          Finset.sum_lt_sum hge1 ⟨j, hj, hgt⟩
        omega
      ext j
      by_cases hj : j = j0
      · subst hj
        simp [p₀, hp0_eq]
      · simp [p₀, hj, hp_tail j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
    · rintro rfl j hj
      simp [p₀, (Finset.mem_erase.mp hj).1]
  have hterm_congr :
      (∑ p ∈ mathcalP n,
        (Nat.multinomial Finset.univ p : ℝ) *
          (∏ j : Fin n, classicalFreq j ^ p j) *
          (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ j0 = true),
            ∏ j ∈ Finset.univ.erase j0, Real.signWeight (σ j) ^ (p j + 1))) =
      ∑ p ∈ mathcalP n,
        if p = p₀ then
          (Nat.multinomial Finset.univ p₀ : ℝ) *
            (∏ j : Fin n, classicalFreq j ^ p₀ j) * (2 : ℝ) ^ (n - 1)
        else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨h1, h2⟩ := symmetrization_equality hn p
    change (Nat.multinomial Finset.univ p : ℝ) *
        (∏ j : Fin n, classicalFreq j ^ p j) *
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ ⟨0, hn⟩ = true),
          ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), Real.signWeight (σ j) ^ (p j + 1)) = _
    rw [h1, h2]
    by_cases hpp₀ : p = p₀
    · have hodd : ∀ j ∈ Finset.univ.erase j0, Odd (p j) := (hiff p hp).mpr hpp₀
      have hprod2 :
          (∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (2 : ℝ) * (if Odd (p j) then 1 else 0)) =
            (2 : ℝ) ^ (n - 1) := by
        have hc :
            (∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (2 : ℝ) * (if Odd (p j) then 1 else 0)) =
              ∏ _ ∈ Finset.univ.erase j0, (2 : ℝ) :=
          Finset.prod_congr rfl fun j hj ↦ by simp [hodd j hj]
        rw [hc, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
          Finset.card_univ, Fintype.card_fin]
      rw [hprod2]
      simp only [hpp₀, ↓reduceIte]
    · simp only [hpp₀, ↓reduceIte]
      have hnodd : ¬ ∀ j ∈ Finset.univ.erase j0, Odd (p j) :=
        fun h ↦ hpp₀ ((hiff p hp).mp h)
      push Not at hnodd
      obtain ⟨j₁, hj₁mem, hj₁not⟩ := hnodd
      have hj₁mem' : j₁ ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n) := hj₁mem
      have hprod0 :
          (∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (2 : ℝ) * (if Odd (p j) then 1 else 0)) =
            0 :=
        Finset.prod_eq_zero hj₁mem' (by simp [hj₁not])
      rw [hprod0, mul_zero]
  change (∑ p ∈ mathcalP n,
      (Nat.multinomial Finset.univ p : ℝ) *
        (∏ j : Fin n, classicalFreq j ^ p j) *
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ j0 = true),
          ∏ j ∈ Finset.univ.erase j0, Real.signWeight (σ j) ^ (p j + 1))) = _
  rw [hterm_congr, Finset.sum_ite_eq']
  simp only [hp₀_mem, ↓reduceIte]
  have hmult : Nat.multinomial Finset.univ p₀ = Nat.factorial (n - 1) := by
    rw [Nat.multinomial, (mem_mathcalP_iff p₀).mp hp₀_mem]
    have hprod_fact : ∏ j : Fin n, Nat.factorial (p₀ j) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        by_cases hj : j = j0 <;> simp [p₀, hj]
    rw [hprod_fact, Nat.div_one]
  have hfreq_prod :
      (∏ j : Fin n, classicalFreq j ^ p₀ j) = (Nat.doubleFactorial (2 * n - 1) : ℝ)⁻¹ := by
    rw [← prod_classicalFreqVec n]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = j0
    · subst hj
      simp [p₀, j0, classicalFreqVec]
    · simp [p₀, hj, classicalFreqVec]
  rw [hmult, hfreq_prod]
  ring

/-! ### The Classical Borwein Theorem (`1 ≤ n ≤ 7`) -/

/-- **Classical Borwein Theorem (improper integral for all `1 ≤ n ≤ 7`)**:
`∫_{-R}^R ∏ j < n, Real.sinc (x / (2 * j + 1)) dx → π` as `R → ∞`. -/
theorem classicalBorwein_improper_le_seven {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, classicalBorweinIntegrand n x) atTop (𝓝 Real.pi) := by
  have hlim := tendsto_classicalBorweinIntegrand_eq_In2 hn1 hn7
  have hfact : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) two_ne_zero
  have hval :
      Real.pi / (2 : ℝ) ^ (n - 1) *
          ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ)) * mathcalS n =
        Real.pi := by
    rw [mathcalS_eq hn1]
    field_simp [doubleFactorial_odd_cast_ne_zero n, hfact, h2]
  rwa [hval] at hlim

/-- **First Classical Borwein Integral (`n = 1`)**:
`∫_{-R}^R Real.sinc x dx → π` as `R → ∞`. -/
theorem classicalBorwein_one :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, classicalBorweinIntegrand 1 x) atTop (𝓝 Real.pi) :=
  classicalBorwein_improper_le_seven le_rfl (by norm_num)

/-- **Classical Borwein Theorem (Lebesgue integral for `2 ≤ n ≤ 7`)**:
`∫_{-∞}^∞ ∏ j < n, Real.sinc (x / (2 * j + 1)) dx = π`. -/
theorem classicalBorwein_le_seven {n : ℕ} (hn2 : 2 ≤ n) (hn7 : n ≤ 7) :
    classicalBorweinIntegral n = Real.pi :=
  tendsto_nhds_unique
    (intervalIntegral_tendsto_integral (integrable_classicalBorweinIntegrand hn2)
      tendsto_neg_atTop_atBot tendsto_id)
    (classicalBorwein_improper_le_seven (by omega) hn7)

/-! ### Breakdown at `n = 8` -/

/-- **General `π` identity for all `n ≥ 1`**:
`π = π ∑_{σ₀ = 1} ((2n - 1)!! / (n - 1)!) * (λ_σ / 2)^(n - 1) * ∏ j, σ_j`.
This holds for every `n ≥ 1`, including `n ≥ 8`, where `λ_σ` can become negative
despite `σ₀ = 1`. -/
theorem pi8_identity {n : ℕ} (hn : 1 ≤ n) :
    Real.pi =
      Real.pi *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ ⟨0, hn⟩ = true),
          (Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ) *
            (lambdaSigma σ / 2) ^ (n - 1) * Real.borweinParity σ := by
  have hfact : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) two_ne_zero
  have hsum :
      (Real.pi *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ ⟨0, hn⟩ = true),
          (Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ) *
            (lambdaSigma σ / 2) ^ (n - 1) * Real.borweinParity σ) =
      Real.pi / (2 : ℝ) ^ (n - 1) *
        ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.factorial (n - 1) : ℝ)) * mathcalS n := by
    rw [mathcalS_eq_filter hn]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [div_pow]
    ring
  rw [hsum, mathcalS_eq hn]
  field_simp [doubleFactorial_odd_cast_ne_zero n, hfact, h2]

/-- The critical signed frequency at `n = 8`:
`λ* = 1 - 1/3 - 1/5 - 1/7 - 1/9 - 1/11 - 1/13 - 1/15`. -/
noncomputable def lambdaStar8 : ℝ :=
  1 - 1 / 3 - 1 / 5 - 1 / 7 - 1 / 9 - 1 / 11 - 1 / 13 - 1 / 15

/-- Definitional unfolding of `lambdaStar8`. -/
theorem lambdaStar8_def :
    lambdaStar8 = 1 - 1 / 3 - 1 / 5 - 1 / 7 - 1 / 9 - 1 / 11 - 1 / 13 - 1 / 15 :=
  rfl

/-- Exact reduced fraction `lambdaStar8 = -982 / 45045`. -/
theorem lambdaStar8_eq : lambdaStar8 = -982 / 45045 := by
  rw [lambdaStar8]
  norm_num

/-- Sign reversal at `n = 8`: `lambdaStar8 < 0`. -/
theorem lambdaStar8_neg : lambdaStar8 < 0 := by
  rw [lambdaStar8_eq]
  norm_num

private def sigmaStar8 : Fin 8 → Bool :=
  fun j ↦ decide (j = 0)

private theorem lambdaSigma_sigmaStar8 : lambdaSigma sigmaStar8 = lambdaStar8 := by
  rw [lambdaSigma_def, Fin.sum_univ_eight]
  simp only [sigmaStar8, decide_true, Real.signWeight_true, one_mul,
    show ¬ ((1 : Fin 8) = 0) by decide, show ¬ ((2 : Fin 8) = 0) by decide,
    show ¬ ((3 : Fin 8) = 0) by decide, show ¬ ((4 : Fin 8) = 0) by decide,
    show ¬ ((5 : Fin 8) = 0) by decide, show ¬ ((6 : Fin 8) = 0) by decide,
    show ¬ ((7 : Fin 8) = 0) by decide,
    decide_false, Real.signWeight_false, neg_mul, classicalFreq, lambdaStar8]
  norm_num

private theorem borweinParity_sigmaStar8 : Real.borweinParity sigmaStar8 = -1 := by
  rw [Real.borweinParity_def, Fin.prod_univ_eight]
  simp only [sigmaStar8, decide_true, Real.signWeight_true,
    show ¬ ((1 : Fin 8) = 0) by decide, show ¬ ((2 : Fin 8) = 0) by decide,
    show ¬ ((3 : Fin 8) = 0) by decide, show ¬ ((4 : Fin 8) = 0) by decide,
    show ¬ ((5 : Fin 8) = 0) by decide, show ¬ ((6 : Fin 8) = 0) by decide,
    show ¬ ((7 : Fin 8) = 0) by decide,
    decide_false, Real.signWeight_false]
  norm_num

private theorem borweinParity_not_sigmaStar8 :
    Real.borweinParity (fun j ↦ !(sigmaStar8 j)) = -1 := by
  rw [Real.borweinParity_not, borweinParity_sigmaStar8]
  norm_num

private theorem lambdaSigma_pos_of_true_ne_sigmaStar8 {σ : Fin 8 → Bool}
    (h0 : σ 0 = true) (hne : σ ≠ sigmaStar8) : 0 < lambdaSigma σ := by
  have hex : ∃ k : Fin 8, k ≠ 0 ∧ σ k = true := by
    by_contra h
    push Not at h
    apply hne
    ext j
    by_cases hj : j = 0
    · subst hj
      simp [sigmaStar8, h0]
    · have hjf : σ j = false := Bool.eq_false_iff.mpr (h j hj)
      simp [sigmaStar8, hj, hjf]
  obtain ⟨k, hk0, hk_true⟩ := hex
  have hdiff : lambdaSigma σ - lambdaSigma sigmaStar8 =
      ∑ j : Fin 8,
        (Real.signWeight (σ j) - Real.signWeight (sigmaStar8 j)) * classicalFreq j := by
    rw [lambdaSigma_def, lambdaSigma_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 8)),
      0 ≤ (Real.signWeight (σ j) - Real.signWeight (sigmaStar8 j)) * classicalFreq j := by
    intro j _
    by_cases hj : j = 0
    · subst hj
      simp [sigmaStar8, h0]
    · have hstar : sigmaStar8 j = false := by simp [sigmaStar8, hj]
      rw [hstar, Real.signWeight_false]
      cases σ j
      · simp
      · rw [Real.signWeight_true]
        have h2 : (1 : ℝ) - -1 = 2 := by norm_num
        rw [h2]
        exact (mul_pos (by norm_num) (classicalFreq_pos j)).le
  have hk_term :
      (2 : ℝ) / 15 ≤
        (Real.signWeight (σ k) - Real.signWeight (sigmaStar8 k)) * classicalFreq k := by
    have hstar : sigmaStar8 k = false := by simp [sigmaStar8, hk0]
    rw [hk_true, hstar, Real.signWeight_true, Real.signWeight_false, sub_neg_eq_add,
      one_add_one_eq_two, classicalFreq]
    have hk_le : (k : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    rw [mul_one_div, div_le_div_iff₀ (by norm_num) hpos]
    linarith
  have hk_le_sum :
      (Real.signWeight (σ k) - Real.signWeight (sigmaStar8 k)) * classicalFreq k ≤
        ∑ j : Fin 8, (Real.signWeight (σ j) - Real.signWeight (sigmaStar8 j)) * classicalFreq j :=
    Finset.single_le_sum hnonneg (Finset.mem_univ k)
  rw [← hdiff, lambdaSigma_sigmaStar8, lambdaStar8_eq] at hk_le_sum
  linarith

private theorem zero_lt_lambdaSigma_eight_iff (σ : Fin 8 → Bool) :
    0 < lambdaSigma σ ↔
      (σ 0 = true ∧ σ ≠ sigmaStar8) ∨ σ = (fun j ↦ !(sigmaStar8 j)) := by
  constructor
  · intro hpos
    cases h0 : σ 0
    · right
      by_contra hne
      let τ : Fin 8 → Bool := fun j ↦ !(σ j)
      have hτ0 : τ 0 = true := by simp [τ, h0]
      have hτne : τ ≠ sigmaStar8 := by
        intro h
        apply hne
        ext j
        have hj := congr_fun h j
        simp only [τ, Bool.not_eq_eq_eq_not] at hj
        exact hj
      have hτpos := lambdaSigma_pos_of_true_ne_sigmaStar8 hτ0 hτne
      have hneg : lambdaSigma σ = -lambdaSigma τ := by
        have hσ_eq : σ = fun j ↦ !(τ j) := by ext j; simp [τ]
        conv_lhs => rw [hσ_eq]
        exact lambdaSigma_not τ
      linarith
    · left
      refine ⟨rfl, fun heq ↦ ?_⟩
      rw [heq, lambdaSigma_sigmaStar8] at hpos
      linarith [lambdaStar8_neg]
  · rintro (⟨h0, hne⟩ | rfl)
    · exact lambdaSigma_pos_of_true_ne_sigmaStar8 h0 hne
    · rw [lambdaSigma_not, lambdaSigma_sigmaStar8]
      linarith [lambdaStar8_neg]

/-- **Breakdown formula for `I_8` in terms of `|lambdaStar8|`**:
`I_8 = π * (1 - (1 / 2^6) * (15!! / 7!) * |λ*|^7)`. -/
theorem classicalBorweinIntegral_eight_eq_abs :
    classicalBorweinIntegral 8 =
      Real.pi *
        (1 - (2 : ℝ)⁻¹ ^ 6 * ((Nat.doubleFactorial (2 * 8 - 1) : ℝ) / (Nat.factorial 7 : ℝ)) *
          |lambdaStar8| ^ 7) := by
  let term : (Fin 8 → Bool) → ℝ := fun σ ↦
    (Nat.doubleFactorial (2 * 8 - 1) : ℝ) / (Nat.factorial 7 : ℝ) *
      (lambdaSigma σ / 2) ^ 7 * Real.borweinParity σ
  let Ftrue : Finset (Fin 8 → Bool) :=
    Finset.univ.filter (fun σ : Fin 8 → Bool ↦ σ ⟨0, by omega⟩ = true)
  let Fpos : Finset (Fin 8 → Bool) :=
    Finset.univ.filter (fun σ : Fin 8 → Bool ↦ 0 < lambdaSigma σ)
  let notSigmaStar8 : Fin 8 → Bool := fun j ↦ !(sigmaStar8 j)
  have hstar_mem : sigmaStar8 ∈ Ftrue := by
    simp [Ftrue, sigmaStar8]
  have hnstar_not_mem : notSigmaStar8 ∉ Ftrue := by
    simp [Ftrue, notSigmaStar8, sigmaStar8]
  have hnstar_not_mem_erase : notSigmaStar8 ∉ Ftrue.erase sigmaStar8 :=
    fun h ↦ hnstar_not_mem (Finset.erase_subset _ _ h)
  have hFpos_eq : Fpos = insert notSigmaStar8 (Ftrue.erase sigmaStar8) := by
    ext σ
    simp only [Fpos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, Ftrue, Fin.mk_zero]
    rw [zero_lt_lambdaSigma_eight_iff]
    dsimp only [notSigmaStar8]
    by_cases h1 : σ = sigmaStar8
    · subst h1
      simp [sigmaStar8]
    · by_cases h2 : σ = (fun j ↦ !(sigmaStar8 j))
      · subst h2
        simp [sigmaStar8]
      · simp [h1, h2]
  have hsum_Fpos :
      (∑ σ ∈ Fpos, term σ) =
        (∑ σ ∈ Ftrue, term σ) - term sigmaStar8 + term notSigmaStar8 := by
    rw [hFpos_eq, Finset.sum_insert hnstar_not_mem_erase,
      ← Finset.add_sum_erase Ftrue term hstar_mem]
    ring
  have hpi8 : Real.pi * ∑ σ ∈ Ftrue, term σ = Real.pi :=
    (pi8_identity (n := 8) (by omega)).symm
  have hI8 : classicalBorweinIntegral 8 = Real.pi * ∑ σ ∈ Fpos, term σ :=
    classicalBorweinIntegral_eq_In1 (n := 8) (by omega)
  have hdiff_terms :
      -term sigmaStar8 + term notSigmaStar8 =
        -((2 : ℝ)⁻¹ ^ 6 * ((Nat.doubleFactorial (2 * 8 - 1) : ℝ) / (Nat.factorial 7 : ℝ)) *
          |lambdaStar8| ^ 7) := by
    simp only [term, notSigmaStar8, lambdaSigma_not, lambdaSigma_sigmaStar8,
      borweinParity_sigmaStar8, borweinParity_not_sigmaStar8]
    rw [abs_of_neg lambdaStar8_neg]
    ring
  have hcomb :
      Real.pi - Real.pi * term sigmaStar8 + Real.pi * term notSigmaStar8 =
        Real.pi * (1 + (-term sigmaStar8 + term notSigmaStar8)) := by
    ring
  rw [hI8, hsum_Fpos, mul_add, mul_sub, hpi8, hcomb, hdiff_terms]
  ring

/-- **Exact rational formula for `I_8`**:
`I_8 = π * (1 - 6879714958723010531 / 467807924720320453655260875000)`. -/
theorem classicalBorweinIntegral_eight :
    classicalBorweinIntegral 8 =
      Real.pi * (1 - 6879714958723010531 / 467807924720320453655260875000) := by
  rw [classicalBorweinIntegral_eight_eq_abs, lambdaStar8_eq]
  congr 1
  have hodd8 : Nat.doubleFactorial (2 * 8 - 1) = 2027025 := by decide
  have hfact7 : Nat.factorial 7 = 5040 := by decide
  rw [hodd8, hfact7]
  norm_num

/-- **Strict breakdown of the classical Borwein pattern at `n = 8`**:
`I_8 < π`. -/
theorem classicalBorweinIntegral_eight_lt_pi :
    classicalBorweinIntegral 8 < Real.pi := by
  rw [classicalBorweinIntegral_eight]
  nlinarith [Real.pi_pos]

end Papers.arxiv_2407_15856
