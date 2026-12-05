module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul G. Beckman, Michael O’Neil, "A
   Nonuniform Fast Hankel Transform", arXiv:2411.09583, https://arxiv.org/abs/2411.09583, DOI:
   https://doi.org/10.1137/25m1796758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselApproximation.HankelRemainder
public import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2411_09583.WimpLocalExpansion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hankel Asymptotic Expansion, Type-III NUDFT Factorization, and Cutoff Selection

Rearranged Hankel asymptotic expansion (`eq:asy-error`), Type-III nonuniform DFT diagonal-scaled
block matrix-vector product `D_ω F D_r` with uniform error bound, counterexample to the
missing square at factor `4ν² - 3²` in `src/approx.tex`, heuristic asymptotic term count
`eq:num-asy-terms`, unique crossover point `z_{ν,ε}^M`, minimal local Wimp order `L_{ν,ε}^M`,
and complementary `ε`-accuracy across both local and asymptotic regimes.

## Main declarations

* `hankelAsyApprox`, `hankelAsyApprox_eq_hankelCosApprox`, `hankelErrorBound`, `eq_asy_error`:
  Complex-exponential rearrangement of the `2M`-term Hankel expansion and remainder bound.
* `paperLine137HankelCoeff`, `erratum_hankelCoeff_line137_counterexample`: Erratum counterexample
  for the missing exponent in `4ν² - 3²`.
* `typeIIINudftMatrix`, `diagPowVec`, `hankelAsyBlockMatVec`, `hankelAsyBlockMatVec_eq_sum`,
  `hankelAsyBlockMatVec_error_le`: Type-III NUDFT block matvec formula and error bound.
* `asyNumTerms`, `hankelCoeff_int_ne_zero`, `existsUnique_hankelErrorBound_eq`,
  `hankelCrossoverPoint`, `wimpNumTermsForZ`, `wimpNumTerms`, `lem_wimp_lt_eps`,
  `combined_besselJ_approx_lt_eps`: Cutoff selection and unified `ε`-accuracy guarantee.

## Source correspondence

* `src/approx.tex` Sections 3.2–3.3 (lines 122–209) of `arXiv:2411.09583`.
-/

namespace Papers.arxiv_2411_09583

open scoped Topology Matrix

public section

/-! ## Hankel Asymptotic Rearrangement and Remainder Bound (`eq:asy-error`) -/

/-- Rearranged `2M`-term Hankel asymptotic approximation to `J_ν(ω r)` separated in `ω` and
`r`. -/
noncomputable def hankelAsyApprox (ν : ℝ) (M : ℕ) (ω r : ℝ) : ℝ :=
  let φ : ℝ := -(2 * ν + 1) * Real.pi / 4
  Real.sqrt (2 / Real.pi) * ∑ ℓ ∈ Finset.range M,
    ((-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) / ω ^ (2 * (ℓ : ℝ) + 1 / 2) *
        (Complex.exp (Complex.I * ((ω * r + φ : ℝ) : ℂ)) /
          ((r ^ (2 * (ℓ : ℝ) + 1 / 2) : ℝ) : ℂ)).re -
      (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) / ω ^ (2 * (ℓ : ℝ) + 3 / 2) *
        (Complex.exp (Complex.I * ((ω * r + φ : ℝ) : ℂ)) /
          ((r ^ (2 * (ℓ : ℝ) + 3 / 2) : ℝ) : ℂ)).im)

theorem hankelAsyApprox_def (ν : ℝ) (M : ℕ) (ω r : ℝ) :
    hankelAsyApprox ν M ω r =
      let φ : ℝ := -(2 * ν + 1) * Real.pi / 4
      Real.sqrt (2 / Real.pi) * ∑ ℓ ∈ Finset.range M,
        ((-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) / ω ^ (2 * (ℓ : ℝ) + 1 / 2) *
            (Complex.exp (Complex.I * ((ω * r + φ : ℝ) : ℂ)) /
              ((r ^ (2 * (ℓ : ℝ) + 1 / 2) : ℝ) : ℂ)).re -
          (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) / ω ^ (2 * (ℓ : ℝ) + 3 / 2) *
            (Complex.exp (Complex.I * ((ω * r + φ : ℝ) : ℂ)) /
              ((r ^ (2 * (ℓ : ℝ) + 3 / 2) : ℝ) : ℂ)).im) := by
  rfl

private lemma complex_div_ofReal_re (z : ℂ) (c : ℝ) : (z / (c : ℂ)).re = z.re / c := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

private lemma complex_div_ofReal_im (z : ℂ) (c : ℝ) : (z / (c : ℂ)).im = z.im / c := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]

private lemma complex_exp_I_mul_ofReal_re (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma complex_exp_I_mul_ofReal_im (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]

private lemma rpow_nat_add_half {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ ((k : ℝ) + 1 / 2) = x ^ k * Real.sqrt x := by
  rw [Real.rpow_add hx, Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- Exact equivalence of `hankelAsyApprox ν M ω r` and `Real.hankelCosApprox ν M (ω * r)` for
positive `ω` and `r`. -/
theorem hankelAsyApprox_eq_hankelCosApprox (ν : ℝ) (M : ℕ) {ω r : ℝ} (hω : 0 < ω)
    (hr : 0 < r) :
    hankelAsyApprox ν M ω r = Real.hankelCosApprox ν M (ω * r) := by
  have hwr : 0 < ω * r := mul_pos hω hr
  have hphase : ω * r + -(2 * ν + 1) * Real.pi / 4 = Real.hankelPhase ν (ω * r) := by
    rw [Real.hankelPhase_def]; ring
  rw [hankelAsyApprox_def, Real.hankelCosApprox_def, Real.hankelEvenPoly_def,
    Real.hankelOddPoly_def]
  dsimp only
  rw [hphase]
  have heven : ∀ ℓ : ℕ,
      (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) / ω ^ (2 * (ℓ : ℝ) + 1 / 2) *
          (Complex.exp (Complex.I * (Real.hankelPhase ν (ω * r) : ℂ)) /
            ((r ^ (2 * (ℓ : ℝ) + 1 / 2) : ℝ) : ℂ)).re =
        (Real.sqrt (ω * r))⁻¹ * (Real.cos (Real.hankelPhase ν (ω * r)) *
          ((-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) * ((ω * r) ^ (2 * ℓ))⁻¹)) := by
    intro ℓ
    rw [complex_div_ofReal_re, complex_exp_I_mul_ofReal_re]
    have hpow : ω ^ (2 * (ℓ : ℝ) + 1 / 2) * r ^ (2 * (ℓ : ℝ) + 1 / 2) =
        (ω * r) ^ (2 * ℓ) * Real.sqrt (ω * r) := by
      rw [← Real.mul_rpow hω.le hr.le, show 2 * (ℓ : ℝ) + 1 / 2 = ((2 * ℓ : ℕ) : ℝ) + 1 / 2
        by push_cast; ring, rpow_nat_add_half hwr]
    have hωp : ω ^ (2 * (ℓ : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
    have hrp : r ^ (2 * (ℓ : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hsq : Real.sqrt (ω * r) ≠ 0 := (Real.sqrt_pos.mpr hwr).ne'
    have hpow_ne : (ω * r) ^ (2 * ℓ) ≠ 0 := (pow_pos hwr _).ne'
    calc (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) / ω ^ (2 * (ℓ : ℝ) + 1 / 2) *
            (Real.cos (Real.hankelPhase ν (ω * r)) / r ^ (2 * (ℓ : ℝ) + 1 / 2))
        = (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) * Real.cos (Real.hankelPhase ν (ω * r)) /
            (ω ^ (2 * (ℓ : ℝ) + 1 / 2) * r ^ (2 * (ℓ : ℝ) + 1 / 2)) := by
          field_simp [hωp, hrp]
      _ = (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) * Real.cos (Real.hankelPhase ν (ω * r)) /
            ((ω * r) ^ (2 * ℓ) * Real.sqrt (ω * r)) := by rw [hpow]
      _ = (Real.sqrt (ω * r))⁻¹ * (Real.cos (Real.hankelPhase ν (ω * r)) *
            ((-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) * ((ω * r) ^ (2 * ℓ))⁻¹)) := by
          field_simp [hsq, hpow_ne]
  have hodd : ∀ ℓ : ℕ,
      (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) / ω ^ (2 * (ℓ : ℝ) + 3 / 2) *
          (Complex.exp (Complex.I * (Real.hankelPhase ν (ω * r) : ℂ)) /
            ((r ^ (2 * (ℓ : ℝ) + 3 / 2) : ℝ) : ℂ)).im =
        (Real.sqrt (ω * r))⁻¹ * (Real.sin (Real.hankelPhase ν (ω * r)) *
          ((-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) * ((ω * r) ^ (2 * ℓ + 1))⁻¹)) := by
    intro ℓ
    rw [complex_div_ofReal_im, complex_exp_I_mul_ofReal_im]
    have hpow : ω ^ (2 * (ℓ : ℝ) + 3 / 2) * r ^ (2 * (ℓ : ℝ) + 3 / 2) =
        (ω * r) ^ (2 * ℓ + 1) * Real.sqrt (ω * r) := by
      rw [← Real.mul_rpow hω.le hr.le, show 2 * (ℓ : ℝ) + 3 / 2 = ((2 * ℓ + 1 : ℕ) : ℝ) + 1 / 2
        by push_cast; ring, rpow_nat_add_half hwr]
    have hωp : ω ^ (2 * (ℓ : ℝ) + 3 / 2) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
    have hrp : r ^ (2 * (ℓ : ℝ) + 3 / 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hsq : Real.sqrt (ω * r) ≠ 0 := (Real.sqrt_pos.mpr hwr).ne'
    have hpow_ne : (ω * r) ^ (2 * ℓ + 1) ≠ 0 := (pow_pos hwr _).ne'
    calc (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) / ω ^ (2 * (ℓ : ℝ) + 3 / 2) *
            (Real.sin (Real.hankelPhase ν (ω * r)) / r ^ (2 * (ℓ : ℝ) + 3 / 2))
        = (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) *
            Real.sin (Real.hankelPhase ν (ω * r)) /
            (ω ^ (2 * (ℓ : ℝ) + 3 / 2) * r ^ (2 * (ℓ : ℝ) + 3 / 2)) := by
          field_simp [hωp, hrp]
      _ = (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) *
            Real.sin (Real.hankelPhase ν (ω * r)) /
            ((ω * r) ^ (2 * ℓ + 1) * Real.sqrt (ω * r)) := by rw [hpow]
      _ = (Real.sqrt (ω * r))⁻¹ * (Real.sin (Real.hankelPhase ν (ω * r)) *
            ((-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) * ((ω * r) ^ (2 * ℓ + 1))⁻¹)) := by
          field_simp [hsq, hpow_ne]
  calc Real.sqrt (2 / Real.pi) * ∑ ℓ ∈ Finset.range M,
          ((-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) / ω ^ (2 * (ℓ : ℝ) + 1 / 2) *
              (Complex.exp (Complex.I * (Real.hankelPhase ν (ω * r) : ℂ)) /
                ((r ^ (2 * (ℓ : ℝ) + 1 / 2) : ℝ) : ℂ)).re -
            (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) / ω ^ (2 * (ℓ : ℝ) + 3 / 2) *
              (Complex.exp (Complex.I * (Real.hankelPhase ν (ω * r) : ℂ)) /
                ((r ^ (2 * (ℓ : ℝ) + 3 / 2) : ℝ) : ℂ)).im)
      = Real.sqrt (2 / Real.pi) * ∑ ℓ ∈ Finset.range M,
          ((Real.sqrt (ω * r))⁻¹ * (Real.cos (Real.hankelPhase ν (ω * r)) *
              ((-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) * ((ω * r) ^ (2 * ℓ))⁻¹)) -
            (Real.sqrt (ω * r))⁻¹ * (Real.sin (Real.hankelPhase ν (ω * r)) *
              ((-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) * ((ω * r) ^ (2 * ℓ + 1))⁻¹))) := by
        congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [heven ℓ, hodd ℓ]
    _ = (Real.sqrt (2 / Real.pi) * (Real.sqrt (ω * r))⁻¹) *
          (Real.cos (Real.hankelPhase ν (ω * r)) * ∑ ℓ ∈ Finset.range M,
              (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) * ((ω * r) ^ (2 * ℓ))⁻¹ -
            Real.sin (Real.hankelPhase ν (ω * r)) * ∑ ℓ ∈ Finset.range M,
              (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) * ((ω * r) ^ (2 * ℓ + 1))⁻¹) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← mul_sub]; ring
    _ = Real.sqrt (2 / (Real.pi * (ω * r))) * _ := by
        congr 1
        rw [Real.sqrt_div (by norm_num) (Real.pi * (ω * r)),
          Real.sqrt_div (by norm_num) Real.pi,
          Real.sqrt_mul Real.pi_pos.le, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

/-- Asymptotic remainder error bound `B_asy(z)` for the `2M`-term Hankel expansion. -/
noncomputable def hankelErrorBound (ν : ℝ) (M : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) *
    (|Real.hankelCoeff ν (2 * M)| / z ^ ((2 * M : ℕ) + (1 / 2 : ℝ)) +
      |Real.hankelCoeff ν (2 * M + 1)| / z ^ ((2 * M : ℕ) + (3 / 2 : ℝ)))

theorem hankelErrorBound_def (ν : ℝ) (M : ℕ) (z : ℝ) :
    hankelErrorBound ν M z =
      Real.sqrt (2 / Real.pi) *
        (|Real.hankelCoeff ν (2 * M)| / z ^ ((2 * M : ℕ) + (1 / 2 : ℝ)) +
          |Real.hankelCoeff ν (2 * M + 1)| / z ^ ((2 * M : ℕ) + (3 / 2 : ℝ))) := by rfl

private lemma hankelErrorBound_eq_cos_bound (ν : ℝ) (M : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.sqrt (2 / (Real.pi * x)) *
        (|Real.hankelCoeff ν (2 * M)| * (x ^ (2 * M))⁻¹ +
          |Real.hankelCoeff ν (2 * M + 1)| * (x ^ (2 * M + 1))⁻¹) =
      hankelErrorBound ν M x := by
  rw [hankelErrorBound_def]
  have hx1 : x ^ ((2 * M : ℕ) + (1 / 2 : ℝ)) = x ^ (2 * M) * Real.sqrt x :=
    rpow_nat_add_half hx (2 * M)
  have hx2 : x ^ ((2 * M : ℕ) + (3 / 2 : ℝ)) = x ^ (2 * M + 1) * Real.sqrt x := by
    rw [show ((2 * M : ℕ) : ℝ) + (3 / 2 : ℝ) = ((2 * M + 1 : ℕ) : ℝ) + 1 / 2 by
      push_cast; ring]
    exact rpow_nat_add_half hx (2 * M + 1)
  have hsq : Real.sqrt (2 / (Real.pi * x)) = Real.sqrt (2 / Real.pi) * (Real.sqrt x)⁻¹ := by
    rw [Real.sqrt_div (by norm_num) (Real.pi * x), Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_div (by norm_num) Real.pi, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [hsq, hx1, hx2, mul_assoc]
  congr 1
  have h1 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h2 : x ^ (2 * M) ≠ 0 := (pow_pos hx _).ne'
  have h3 : x ^ (2 * M + 1) ≠ 0 := (pow_pos hx _).ne'
  field_simp [h1, h2, h3]

/-- Asymptotic remainder bound (`eq:asy-error`): for `-1/2 < ν` or `ν ∈ ℤ`, `0 < ω`, `0 < r`,
and `0 < z ≤ ω * r`, `|J_ν(ω r) - hankelAsyApprox ν M ω r| ≤ B_asy(ω r) ≤ B_asy(z)`. -/
theorem eq_asy_error (M : ℕ) {ν ω r z : ℝ} (hν : -1 / 2 < ν ∨ ∃ k : ℤ, ν = (k : ℝ))
    (hω : 0 < ω) (hr : 0 < r) (hz : 0 < z) (hzw : z ≤ ω * r) :
    |Real.besselJ ν (ω * r) - hankelAsyApprox ν M ω r| ≤ hankelErrorBound ν M (ω * r) ∧
      hankelErrorBound ν M (ω * r) ≤ hankelErrorBound ν M z := by
  have hwr : 0 < ω * r := mul_pos hω hr
  constructor
  · rw [hankelAsyApprox_eq_hankelCosApprox ν M hω hr, ← hankelErrorBound_eq_cos_bound ν M hwr]
    exact Real.abs_besselJ_sub_hankelCosApprox_bound M hν hwr
  · rw [hankelErrorBound_def, hankelErrorBound_def]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.sqrt_nonneg _)
    · exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hz _)
        (Real.rpow_le_rpow hz.le hzw (by positivity))
    · exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hz _)
        (Real.rpow_le_rpow hz.le hzw (by positivity))

/-! ## Erratum Witness (`src/approx.tex` Line 137) -/

/-- Erroneous Hankel coefficient formula from `src/approx.tex` line 137 with `4ν² - 3` instead of
`4ν² - 3²` at factor `j = 1`. -/
noncomputable def paperLine137HankelCoeff (ν : ℝ) (ℓ : ℕ) : ℝ :=
  (∏ j ∈ Finset.range ℓ,
      if j = 1 then 4 * ν ^ 2 - 3 else 4 * ν ^ 2 - (2 * (j : ℝ) + 1) ^ 2) /
    ((Nat.factorial ℓ : ℝ) * 8 ^ ℓ)

theorem paperLine137HankelCoeff_def (ν : ℝ) (ℓ : ℕ) :
    paperLine137HankelCoeff ν ℓ =
      (∏ j ∈ Finset.range ℓ,
          if j = 1 then 4 * ν ^ 2 - 3 else 4 * ν ^ 2 - (2 * (j : ℝ) + 1) ^ 2) /
        ((Nat.factorial ℓ : ℝ) * 8 ^ ℓ) := by rfl

/-- Counterexample to `paperLine137HankelCoeff`: at `ν = 0`, `paperLine137HankelCoeff 0 2 = 3 / 128`
whereas `Real.hankelCoeff 0 2 = 9 / 128`, and for `M = 1` at `x = 20π + π / 4`, the erroneous
bound strictly underestimates `|J_0(x) - hankelCosApprox 0 1 x|`. -/
theorem erratum_hankelCoeff_line137_counterexample :
    paperLine137HankelCoeff 0 2 = 3 / 128 ∧
      Real.hankelCoeff 0 2 = 9 / 128 ∧
      let x : ℝ := 2 * Real.pi * 10 + Real.pi / 4
      Real.sqrt (2 / (Real.pi * x)) *
          (|paperLine137HankelCoeff 0 2| / x ^ 2 + |Real.hankelCoeff 0 3| / x ^ 3) <
        |Real.besselJ 0 x - Real.hankelCosApprox 0 1 x| := by
  have hp2 : paperLine137HankelCoeff 0 2 = 3 / 128 := by
    rw [paperLine137HankelCoeff_def, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have ha1 : Real.hankelCoeff 0 1 = -1 / 8 := Real.hankelCoeff_zero_one
  have ha2 : Real.hankelCoeff 0 2 = 9 / 128 := by rw [Real.hankelCoeff_succ, ha1]; norm_num
  have ha3 : Real.hankelCoeff 0 3 = -75 / 1024 := by rw [Real.hankelCoeff_succ, ha2]; norm_num
  have ha4 : Real.hankelCoeff 0 4 = 3675 / 32768 := by rw [Real.hankelCoeff_succ, ha3]; norm_num
  have ha5 : Real.hankelCoeff 0 5 = -59535 / 262144 := by rw [Real.hankelCoeff_succ, ha4]; norm_num
  refine ⟨hp2, ha2, ?_⟩
  dsimp only
  let x : ℝ := 2 * Real.pi * 10 + Real.pi / 4
  change Real.sqrt (2 / (Real.pi * x)) *
      (|paperLine137HankelCoeff 0 2| / x ^ 2 + |Real.hankelCoeff 0 3| / x ^ 3) <
    |Real.besselJ 0 x - Real.hankelCosApprox 0 1 x|
  have hx60 : (60 : ℝ) < x := by dsimp only [x]; linarith [Real.pi_gt_three]
  have hx0 : 0 < x := by linarith
  have hc_pos : 0 < Real.sqrt (2 / (Real.pi * x)) := Real.sqrt_pos.mpr (by positivity)
  have hphase : Real.hankelPhase 0 x = (10 : ℕ) * (2 * Real.pi) := by
    dsimp only [x]; rw [Real.hankelPhase_def]; push_cast; ring
  have hsin : Real.sin ((10 : ℕ) * (2 * Real.pi)) = 0 := by
    rw [show ((10 : ℕ) : ℝ) * (2 * Real.pi) = ((20 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 20
  have hdiff_approx : Real.hankelCosApprox 0 2 x - Real.hankelCosApprox 0 1 x =
      Real.sqrt (2 / (Real.pi * x)) * (-(9 / 128) / x ^ 2) := by
    rw [Real.hankelCosApprox_def, Real.hankelCosApprox_def, hphase,
      Real.cos_nat_mul_two_pi, hsin, Real.hankelEvenPoly_succ, ha2]
    ring
  have hrem2 := Real.abs_besselJ_sub_hankelCosApprox_bound 2
    (Or.inl (by norm_num : (-1 : ℝ) / 2 < 0)) hx0
  rw [show 2 * 2 = 4 by rfl, show 2 * 2 + 1 = 5 by rfl, ha4, ha5] at hrem2
  have hrev : |Real.hankelCosApprox 0 2 x - Real.hankelCosApprox 0 1 x| -
      |Real.besselJ 0 x - Real.hankelCosApprox 0 2 x| ≤
      |Real.besselJ 0 x - Real.hankelCosApprox 0 1 x| := by
    have := abs_sub_le (Real.hankelCosApprox 0 2 x) (Real.besselJ 0 x)
      (Real.hankelCosApprox 0 1 x)
    rw [abs_sub_comm (Real.hankelCosApprox 0 2 x) (Real.besselJ 0 x)] at this
    linarith
  have habs_diff : |Real.hankelCosApprox 0 2 x - Real.hankelCosApprox 0 1 x| =
      Real.sqrt (2 / (Real.pi * x)) * ((9 / 128) / x ^ 2) := by
    rw [hdiff_approx, abs_mul, abs_of_pos hc_pos, neg_div, abs_neg,
      abs_of_nonneg (by positivity)]
  have hmargin : (3 / 128 : ℝ) / x ^ 2 + (75 / 1024 : ℝ) / x ^ 3 <
      (9 / 128 : ℝ) / x ^ 2 - (3675 / 32768 : ℝ) / x ^ 4 - (59535 / 262144 : ℝ) / x ^ 5 := by
    have hx3 : 60 * x ^ 2 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
    have hx4 : 3600 * x ^ 2 ≤ x ^ 4 := by nlinarith [sq_nonneg x]
    have hx5 : 216000 * x ^ 2 ≤ x ^ 5 := by nlinarith [sq_nonneg x]
    have h1 : (75 / 1024 : ℝ) / x ^ 3 ≤ (75 / 1024 : ℝ) / (60 * x ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hx3
    have h2 : (3675 / 32768 : ℝ) / x ^ 4 ≤ (3675 / 32768 : ℝ) / (3600 * x ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hx4
    have h3 : (59535 / 262144 : ℝ) / x ^ 5 ≤ (59535 / 262144 : ℝ) / (216000 * x ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hx5
    have hcoeff : (3 / 128 : ℝ) + (75 / 1024 : ℝ) / 60 + (3675 / 32768 : ℝ) / 3600 +
        (59535 / 262144 : ℝ) / 216000 < 9 / 128 := by norm_num
    have hdiv : ((3 / 128 : ℝ) + (75 / 1024 : ℝ) / 60 + (3675 / 32768 : ℝ) / 3600 +
        (59535 / 262144 : ℝ) / 216000) / x ^ 2 < (9 / 128 : ℝ) / x ^ 2 :=
      div_lt_div_of_pos_right hcoeff (by positivity)
    linarith [show ((3 / 128 : ℝ) + (75 / 1024 : ℝ) / 60 + (3675 / 32768 : ℝ) / 3600 +
        (59535 / 262144 : ℝ) / 216000) / x ^ 2 =
        (3 / 128 : ℝ) / x ^ 2 + (75 / 1024 : ℝ) / (60 * x ^ 2) +
          (3675 / 32768 : ℝ) / (3600 * x ^ 2) + (59535 / 262144 : ℝ) / (216000 * x ^ 2)
      by ring]
  have hmul_lt := mul_lt_mul_of_pos_left hmargin hc_pos
  have hrem2' : |Real.besselJ 0 x - Real.hankelCosApprox 0 2 x| ≤
      Real.sqrt (2 / (Real.pi * x)) *
        ((3675 / 32768 : ℝ) / x ^ 4 + (59535 / 262144 : ℝ) / x ^ 5) := by
    refine hrem2.trans_eq ?_
    congr 1; norm_num [div_eq_mul_inv]
  rw [hp2, ha3]
  norm_num at hmul_lt habs_diff hrem2' ⊢
  linarith

/-! ## Type-III NUDFT Block Evaluation (`D_ω F D_r`) -/

/-- Type-III nonuniform DFT matrix `F(j, k) = exp(i * ω_b j * r_b k)`. -/
noncomputable def typeIIINudftMatrix {m_b n_b : ℕ} (ω_b : Fin m_b → ℝ)
    (r_b : Fin n_b → ℝ) : Matrix (Fin m_b) (Fin n_b) ℂ :=
  Matrix.of fun j k ↦ Complex.exp (Complex.I * ((ω_b j * r_b k : ℝ) : ℂ))

theorem typeIIINudftMatrix_apply {m_b n_b : ℕ} (ω_b : Fin m_b → ℝ) (r_b : Fin n_b → ℝ)
    (j : Fin m_b) (k : Fin n_b) :
    typeIIINudftMatrix ω_b r_b j k = Complex.exp (Complex.I * ((ω_b j * r_b k : ℝ) : ℂ)) := by
  rfl

/-- Diagonal power vector `i ↦ (x i ^ p : ℂ)`. -/
noncomputable def diagPowVec {k : ℕ} (x : Fin k → ℝ) (p : ℝ) : Fin k → ℂ :=
  fun i ↦ ((x i ^ p : ℝ) : ℂ)

theorem diagPowVec_apply {k : ℕ} (x : Fin k → ℝ) (p : ℝ) (i : Fin k) :
    diagPowVec x p i = ((x i ^ p : ℝ) : ℂ) := by rfl

/-- Asymptotic block matrix-vector evaluation using `2M` Type-III NUFFTs and diagonal scalings
`D_ω` and `D_r`. -/
noncomputable def hankelAsyBlockMatVec {m_b n_b : ℕ} (ν : ℝ) (M : ℕ) (ω_b : Fin m_b → ℝ)
    (r_b : Fin n_b → ℝ) (x : Fin n_b → ℝ) : Fin m_b → ℝ :=
  let F := typeIIINudftMatrix ω_b r_b
  let ephi : ℂ := Complex.exp (Complex.I * ((-(2 * ν + 1) * Real.pi / 4 : ℝ) : ℂ))
  let xc : Fin n_b → ℂ := fun k ↦ (x k : ℂ)
  fun j ↦ Real.sqrt (2 / Real.pi) * ∑ ℓ ∈ Finset.range M, (-1 : ℝ) ^ ℓ *
    (Real.hankelCoeff ν (2 * ℓ) *
        ((Matrix.diagonal (diagPowVec ω_b (-(2 * (ℓ : ℝ) + 1 / 2))) *ᵥ
          fun j' ↦ (((ephi • (F *ᵥ (Matrix.diagonal
            (diagPowVec r_b (-(2 * (ℓ : ℝ) + 1 / 2))) *ᵥ xc))) j').re : ℂ)) j).re -
      Real.hankelCoeff ν (2 * ℓ + 1) *
        ((Matrix.diagonal (diagPowVec ω_b (-(2 * (ℓ : ℝ) + 3 / 2))) *ᵥ
          fun j' ↦ (((ephi • (F *ᵥ (Matrix.diagonal
            (diagPowVec r_b (-(2 * (ℓ : ℝ) + 3 / 2))) *ᵥ xc))) j').im : ℂ)) j).re)

theorem hankelAsyBlockMatVec_def {m_b n_b : ℕ} (ν : ℝ) (M : ℕ) (ω_b : Fin m_b → ℝ)
    (r_b : Fin n_b → ℝ) (x : Fin n_b → ℝ) :
    hankelAsyBlockMatVec ν M ω_b r_b x =
      let F := typeIIINudftMatrix ω_b r_b
      let ephi : ℂ := Complex.exp (Complex.I * ((-(2 * ν + 1) * Real.pi / 4 : ℝ) : ℂ))
      let xc : Fin n_b → ℂ := fun k ↦ (x k : ℂ)
      fun j ↦ Real.sqrt (2 / Real.pi) * ∑ ℓ ∈ Finset.range M, (-1 : ℝ) ^ ℓ *
        (Real.hankelCoeff ν (2 * ℓ) *
            ((Matrix.diagonal (diagPowVec ω_b (-(2 * (ℓ : ℝ) + 1 / 2))) *ᵥ
              fun j' ↦ (((ephi • (F *ᵥ (Matrix.diagonal
                (diagPowVec r_b (-(2 * (ℓ : ℝ) + 1 / 2))) *ᵥ xc))) j').re : ℂ)) j).re -
          Real.hankelCoeff ν (2 * ℓ + 1) *
            ((Matrix.diagonal (diagPowVec ω_b (-(2 * (ℓ : ℝ) + 3 / 2))) *ᵥ
              fun j' ↦ (((ephi • (F *ᵥ (Matrix.diagonal
                (diagPowVec r_b (-(2 * (ℓ : ℝ) + 3 / 2))) *ᵥ xc))) j').im : ℂ)) j).re) := by
  rfl

/-- Exact equality between `hankelAsyBlockMatVec` and entrywise `hankelAsyApprox` summation
when all nodes `ω_b j` and `r_b k` are positive. -/
theorem hankelAsyBlockMatVec_eq_sum {m_b n_b : ℕ} (ν : ℝ) (M : ℕ) {ω_b : Fin m_b → ℝ}
    {r_b : Fin n_b → ℝ} (hω : ∀ j, 0 < ω_b j) (hr : ∀ k, 0 < r_b k) (x : Fin n_b → ℝ)
    (j : Fin m_b) :
    hankelAsyBlockMatVec ν M ω_b r_b x j =
      ∑ k : Fin n_b, hankelAsyApprox ν M (ω_b j) (r_b k) * x k := by
  let φ : ℝ := -(2 * ν + 1) * Real.pi / 4
  let ephi : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hF_re : ∀ (p : ℝ) (j : Fin m_b),
      ((ephi • (typeIIINudftMatrix ω_b r_b *ᵥ
          (Matrix.diagonal (diagPowVec r_b (-p)) *ᵥ fun k ↦ (x k : ℂ)))) j).re =
        ∑ k : Fin n_b,
          (Complex.exp (Complex.I * ((ω_b j * r_b k + φ : ℝ) : ℂ)) /
            ((r_b k ^ p : ℝ) : ℂ)).re * x k := fun p j ↦ by
    have hdiag : Matrix.diagonal (diagPowVec r_b (-p)) *ᵥ (fun k ↦ (x k : ℂ)) =
        fun k ↦ diagPowVec r_b (-p) k * (x k : ℂ) := by
      ext k; exact Matrix.mulVec_diagonal _ _ k
    rw [hdiag]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      diagPowVec_apply, typeIIINudftMatrix_apply, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul_exp : ephi * (Complex.exp (Complex.I * ((ω_b j * r_b k : ℝ) : ℂ)) *
        (((r_b k ^ (-p) : ℝ) : ℂ) * (x k : ℂ))) =
        (Complex.exp (Complex.I * ((ω_b j * r_b k + φ : ℝ) : ℂ)) /
          ((r_b k ^ p : ℝ) : ℂ)) * (x k : ℂ) := by
      rw [Real.rpow_neg (hr k).le, Complex.ofReal_inv, div_eq_mul_inv]
      dsimp only [ephi]
      rw [show Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * ((ω_b j * r_b k : ℝ) : ℂ)) *
            ((↑(r_b k ^ p) : ℂ)⁻¹ * (x k : ℂ))) =
          (Complex.exp (Complex.I * (φ : ℂ)) *
            Complex.exp (Complex.I * ((ω_b j * r_b k : ℝ) : ℂ))) *
            (↑(r_b k ^ p) : ℂ)⁻¹ * (x k : ℂ) by ring,
        ← Complex.exp_add,
        show Complex.I * (φ : ℂ) + Complex.I * ((ω_b j * r_b k : ℝ) : ℂ) =
          Complex.I * ((ω_b j * r_b k + φ : ℝ) : ℂ) by push_cast; ring]
    rw [hmul_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hF_im : ∀ (p : ℝ) (j : Fin m_b),
      ((ephi • (typeIIINudftMatrix ω_b r_b *ᵥ
          (Matrix.diagonal (diagPowVec r_b (-p)) *ᵥ fun k ↦ (x k : ℂ)))) j).im =
        ∑ k : Fin n_b,
          (Complex.exp (Complex.I * ((ω_b j * r_b k + φ : ℝ) : ℂ)) /
            ((r_b k ^ p : ℝ) : ℂ)).im * x k := fun p j ↦ by
    have hdiag : Matrix.diagonal (diagPowVec r_b (-p)) *ᵥ (fun k ↦ (x k : ℂ)) =
        fun k ↦ diagPowVec r_b (-p) k * (x k : ℂ) := by
      ext k; exact Matrix.mulVec_diagonal _ _ k
    rw [hdiag]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      diagPowVec_apply, typeIIINudftMatrix_apply, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul_exp : ephi * (Complex.exp (Complex.I * ((ω_b j * r_b k : ℝ) : ℂ)) *
        (((r_b k ^ (-p) : ℝ) : ℂ) * (x k : ℂ))) =
        (Complex.exp (Complex.I * ((ω_b j * r_b k + φ : ℝ) : ℂ)) /
          ((r_b k ^ p : ℝ) : ℂ)) * (x k : ℂ) := by
      rw [Real.rpow_neg (hr k).le, Complex.ofReal_inv, div_eq_mul_inv]
      dsimp only [ephi]
      rw [show Complex.exp (Complex.I * (φ : ℂ)) *
          (Complex.exp (Complex.I * ((ω_b j * r_b k : ℝ) : ℂ)) *
            ((↑(r_b k ^ p) : ℂ)⁻¹ * (x k : ℂ))) =
          (Complex.exp (Complex.I * (φ : ℂ)) *
            Complex.exp (Complex.I * ((ω_b j * r_b k : ℝ) : ℂ))) *
            (↑(r_b k ^ p) : ℂ)⁻¹ * (x k : ℂ) by ring,
        ← Complex.exp_add,
        show Complex.I * (φ : ℂ) + Complex.I * ((ω_b j * r_b k : ℝ) : ℂ) =
          Complex.I * ((ω_b j * r_b k + φ : ℝ) : ℂ) by push_cast; ring]
    rw [hmul_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hankelAsyBlockMatVec_def]
  dsimp only
  simp only [Matrix.mulVec_diagonal, diagPowVec_apply]
  have hω_neg : ∀ p : ℝ, (ω_b j ^ (-p) : ℝ) = (ω_b j ^ p)⁻¹ := fun p ↦ Real.rpow_neg (hω j).le p
  have hterm : ∀ ℓ : ℕ,
      (-1 : ℝ) ^ ℓ * (Real.hankelCoeff ν (2 * ℓ) *
          (((ω_b j ^ (-(2 * (ℓ : ℝ) + 1 / 2)) : ℝ) : ℂ) *
            (((ephi • (typeIIINudftMatrix ω_b r_b *ᵥ
              (Matrix.diagonal (diagPowVec r_b (-(2 * (ℓ : ℝ) + 1 / 2))) *ᵥ
                fun k ↦ (x k : ℂ)))) j).re : ℂ)).re -
        Real.hankelCoeff ν (2 * ℓ + 1) *
          (((ω_b j ^ (-(2 * (ℓ : ℝ) + 3 / 2)) : ℝ) : ℂ) *
            (((ephi • (typeIIINudftMatrix ω_b r_b *ᵥ
              (Matrix.diagonal (diagPowVec r_b (-(2 * (ℓ : ℝ) + 3 / 2))) *ᵥ
                fun k ↦ (x k : ℂ)))) j).im : ℂ)).re) =
        ∑ k : Fin n_b,
          ((-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) / ω_b j ^ (2 * (ℓ : ℝ) + 1 / 2) *
              (Complex.exp (Complex.I * ((ω_b j * r_b k + φ : ℝ) : ℂ)) /
                ((r_b k ^ (2 * (ℓ : ℝ) + 1 / 2) : ℝ) : ℂ)).re -
            (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) / ω_b j ^ (2 * (ℓ : ℝ) + 3 / 2) *
              (Complex.exp (Complex.I * ((ω_b j * r_b k + φ : ℝ) : ℂ)) /
                ((r_b k ^ (2 * (ℓ : ℝ) + 3 / 2) : ℝ) : ℂ)).im) * x k := by
    intro ℓ
    rw [← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      hω_neg (2 * (ℓ : ℝ) + 1 / 2), hω_neg (2 * (ℓ : ℝ) + 3 / 2),
      hF_re (2 * (ℓ : ℝ) + 1 / 2) j, hF_im (2 * (ℓ : ℝ) + 3 / 2) j]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  calc Real.sqrt (2 / Real.pi) * ∑ ℓ ∈ Finset.range M, _
      = Real.sqrt (2 / Real.pi) * ∑ ℓ ∈ Finset.range M, ∑ k : Fin n_b,
          ((-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ) / ω_b j ^ (2 * (ℓ : ℝ) + 1 / 2) *
              (Complex.exp (Complex.I * ((ω_b j * r_b k + φ : ℝ) : ℂ)) /
                ((r_b k ^ (2 * (ℓ : ℝ) + 1 / 2) : ℝ) : ℂ)).re -
            (-1 : ℝ) ^ ℓ * Real.hankelCoeff ν (2 * ℓ + 1) / ω_b j ^ (2 * (ℓ : ℝ) + 3 / 2) *
              (Complex.exp (Complex.I * ((ω_b j * r_b k + φ : ℝ) : ℂ)) /
                ((r_b k ^ (2 * (ℓ : ℝ) + 3 / 2) : ℝ) : ℂ)).im) * x k := by
        congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ
    _ = ∑ k : Fin n_b, hankelAsyApprox ν M (ω_b j) (r_b k) * x k := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hankelAsyApprox_def, ← Finset.sum_mul]
        dsimp only [φ]
        ring

/-- Uniform block matrix-vector error bound for `hankelAsyBlockMatVec`. -/
theorem hankelAsyBlockMatVec_error_le {m_b n_b : ℕ} {ν : ℝ} (M : ℕ)
    (hν : -1 / 2 < ν ∨ ∃ k : ℤ, ν = (k : ℝ)) {ω_b : Fin m_b → ℝ} {r_b : Fin n_b → ℝ}
    (hω : ∀ j, 0 < ω_b j) (hr : ∀ k, 0 < r_b k) {z : ℝ} (hz : 0 < z)
    (hzw : ∀ j k, z ≤ ω_b j * r_b k) (x : Fin n_b → ℝ) (j : Fin m_b) :
    |hankelAsyBlockMatVec ν M ω_b r_b x j -
        ∑ k : Fin n_b, Real.besselJ ν (ω_b j * r_b k) * x k| ≤
      hankelErrorBound ν M z * ∑ k : Fin n_b, |x k| := by
  rw [hankelAsyBlockMatVec_eq_sum ν M hω hr, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← sub_mul, abs_mul]
  have h := eq_asy_error M hν (hω j) (hr k) hz (hzw j k)
  exact mul_le_mul_of_nonneg_right
    (by rw [abs_sub_comm]; exact h.1.trans h.2) (abs_nonneg _)

/-! ## Parameter Selection, Crossover Point, and Combined Accuracy (§3.3) -/

/-- Heuristic number of asymptotic Hankel expansion terms (`eq:num-asy-terms`). -/
noncomputable def asyNumTerms (ν ε : ℝ) : ℕ :=
  min (Int.toNat ⌊1 + ν / 5 - Real.logb 10 ε / 4⌋) 20

theorem asyNumTerms_def (ν ε : ℝ) :
    asyNumTerms ν ε = min (Int.toNat ⌊1 + ν / 5 - Real.logb 10 ε / 4⌋) 20 := by rfl

theorem asyNumTerms_le_twenty (ν ε : ℝ) : asyNumTerms ν ε ≤ 20 := by
  rw [asyNumTerms_def]; exact min_le_right _ _

theorem one_le_asyNumTerms {ν ε : ℝ} (hν : 0 ≤ ν) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ asyNumTerms ν ε := by
  rw [asyNumTerms_def]
  have hlog : Real.logb 10 ε ≤ 0 := by
    rw [Real.logb]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hε0.le hε1)
      (Real.log_pos (by norm_num)).le
  have h1 : (1 : ℝ) ≤ 1 + ν / 5 - Real.logb 10 ε / 4 := by linarith
  have h2 : (1 : ℤ) ≤ ⌊1 + ν / 5 - Real.logb 10 ε / 4⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  exact le_min (by omega) (by omega)

/-- Nonvanishing of all Hankel coefficients `a_k(ν)` for integer order `ν : ℤ`. -/
theorem hankelCoeff_int_ne_zero (ν : ℤ) : ∀ k : ℕ, Real.hankelCoeff (ν : ℝ) k ≠ 0
  | 0 => by rw [Real.hankelCoeff_zero]; norm_num
  | k + 1 => by
    rw [Real.hankelCoeff_succ]
    have ih := hankelCoeff_int_ne_zero ν k
    have hnum_int : 4 * ν ^ 2 - (2 * (k : ℤ) + 1) ^ 2 ≠ 0 := by
      intro heq
      have hodd : (4 * ν ^ 2 - (2 * (k : ℤ) + 1) ^ 2) % 2 = 0 := by rw [heq]; norm_num
      have hcalc : (4 * ν ^ 2 - (2 * (k : ℤ) + 1) ^ 2) % 2 = 1 := by ring_nf; omega
      omega
    have hnum : 4 * (ν : ℝ) ^ 2 - (2 * (k : ℝ) + 1) ^ 2 ≠ 0 := by exact_mod_cast hnum_int
    have hden : (8 * ((k : ℝ) + 1)) ≠ 0 := by positivity
    exact div_ne_zero (mul_ne_zero ih hnum) hden

/-- Strict antitonicity of `hankelErrorBound (ν : ℝ) M` on `(0, ∞)` for integer `ν : ℤ`. -/
theorem strictAntiOn_hankelErrorBound (ν : ℤ) (M : ℕ) :
    StrictAntiOn (hankelErrorBound (ν : ℝ) M) (Set.Ioi 0) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [hankelErrorBound_def, hankelErrorBound_def]
  have hc0 : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have ha1 : 0 < |Real.hankelCoeff (ν : ℝ) (2 * M)| :=
    abs_pos.mpr (hankelCoeff_int_ne_zero ν (2 * M))
  have ha2 : 0 < |Real.hankelCoeff (ν : ℝ) (2 * M + 1)| :=
    abs_pos.mpr (hankelCoeff_int_ne_zero ν (2 * M + 1))
  have hr1 : z₁ ^ ((2 * M : ℕ) + (1 / 2 : ℝ)) < z₂ ^ ((2 * M : ℕ) + (1 / 2 : ℝ)) :=
    Real.rpow_lt_rpow hz₁.le hlt (by positivity)
  have hr2 : z₁ ^ ((2 * M : ℕ) + (3 / 2 : ℝ)) < z₂ ^ ((2 * M : ℕ) + (3 / 2 : ℝ)) :=
    Real.rpow_lt_rpow hz₁.le hlt (by positivity)
  refine mul_lt_mul_of_pos_left (add_lt_add ?_ ?_) hc0
  · exact div_lt_div_of_pos_left ha1 (Real.rpow_pos_of_pos hz₁ _) hr1
  · exact div_lt_div_of_pos_left ha2 (Real.rpow_pos_of_pos hz₁ _) hr2

/-- Continuity of `hankelErrorBound ν M` on `(0, ∞)`. -/
theorem continuousOn_hankelErrorBound (ν : ℝ) (M : ℕ) :
    ContinuousOn (hankelErrorBound ν M) (Set.Ioi 0) := by
  rw [show hankelErrorBound ν M = fun z : ℝ ↦ Real.sqrt (2 / Real.pi) *
      (|Real.hankelCoeff ν (2 * M)| / z ^ ((2 * M : ℕ) + (1 / 2 : ℝ)) +
        |Real.hankelCoeff ν (2 * M + 1)| / z ^ ((2 * M : ℕ) + (3 / 2 : ℝ))) from
    funext (hankelErrorBound_def ν M)]
  intro z hz
  have hz0 : 0 < z := hz
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.mul continuousAt_const (ContinuousAt.add ?_ ?_)
  · exact ContinuousAt.div continuousAt_const
      (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hz0.ne'))
      (Real.rpow_pos_of_pos hz0 _).ne'
  · exact ContinuousAt.div continuousAt_const
      (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hz0.ne'))
      (Real.rpow_pos_of_pos hz0 _).ne'

/-- Divergence `hankelErrorBound (ν : ℝ) M z → +∞` as `z → 0⁺` for integer `ν : ℤ`. -/
theorem tendsto_hankelErrorBound_nhdsGT_zero (ν : ℤ) (M : ℕ) :
    Filter.Tendsto (hankelErrorBound (ν : ℝ) M) (𝓝[>] 0) Filter.atTop := by
  have hc : 0 < Real.sqrt (2 / Real.pi) * |Real.hankelCoeff (ν : ℝ) (2 * M)| :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (abs_pos.mpr (hankelCoeff_int_ne_zero ν (2 * M)))
  let p : ℝ := (2 * M : ℕ) + (1 / 2 : ℝ)
  have hp : 0 < p := by dsimp only [p]; positivity
  have hpow : Filter.Tendsto (fun z : ℝ ↦ z ^ p) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc_at : ContinuousAt (fun z : ℝ ↦ z ^ p) 0 :=
        continuousAt_id.rpow_const (Or.inr hp.le)
      simpa only [Real.zero_rpow hp.ne'] using hc_at.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun z hz ↦ Real.rpow_pos_of_pos hz p
  have hinv : Filter.Tendsto (fun z : ℝ ↦ (z ^ p)⁻¹) (𝓝[>] 0) Filter.atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero hpow
  have hlead : Filter.Tendsto
      (fun z : ℝ ↦ Real.sqrt (2 / Real.pi) * |Real.hankelCoeff (ν : ℝ) (2 * M)| * (z ^ p)⁻¹)
      (𝓝[>] 0) Filter.atTop := hinv.const_mul_atTop hc
  refine Filter.tendsto_atTop_mono' (𝓝[>] 0) (eventually_nhdsWithin_of_forall fun z hz ↦ ?_) hlead
  have hz0 : 0 < z := hz
  rw [hankelErrorBound_def]
  have h2 : 0 ≤ |Real.hankelCoeff (ν : ℝ) (2 * M + 1)| / z ^ ((2 * M : ℕ) + (3 / 2 : ℝ)) := by
    positivity
  calc Real.sqrt (2 / Real.pi) * |Real.hankelCoeff (ν : ℝ) (2 * M)| * (z ^ p)⁻¹
      = Real.sqrt (2 / Real.pi) * (|Real.hankelCoeff (ν : ℝ) (2 * M)| / z ^ p) := by
        rw [div_eq_mul_inv (|Real.hankelCoeff (ν : ℝ) (2 * M)|) (z ^ p), mul_assoc]
    _ ≤ Real.sqrt (2 / Real.pi) * (|Real.hankelCoeff (ν : ℝ) (2 * M)| / z ^ p +
          |Real.hankelCoeff (ν : ℝ) (2 * M + 1)| / z ^ ((2 * M : ℕ) + (3 / 2 : ℝ))) := by
        gcongr; linarith

/-- Decay `hankelErrorBound ν M z → 0` as `z → ∞`. -/
theorem tendsto_hankelErrorBound_atTop (ν : ℝ) (M : ℕ) :
    Filter.Tendsto (hankelErrorBound ν M) Filter.atTop (𝓝 0) := by
  have hp1 : (0 : ℝ) < (2 * M : ℕ) + (1 / 2 : ℝ) := by positivity
  have hp2 : (0 : ℝ) < (2 * M : ℕ) + (3 / 2 : ℝ) := by positivity
  have h1 : Filter.Tendsto (fun z : ℝ ↦ |Real.hankelCoeff ν (2 * M)| /
      z ^ ((2 * M : ℕ) + (1 / 2 : ℝ))) Filter.atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_rpow_atTop hp1).inv_tendsto_atTop.const_mul |Real.hankelCoeff ν (2 * M)|
  have h2 : Filter.Tendsto (fun z : ℝ ↦ |Real.hankelCoeff ν (2 * M + 1)| /
      z ^ ((2 * M : ℕ) + (3 / 2 : ℝ))) Filter.atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_rpow_atTop hp2).inv_tendsto_atTop.const_mul |Real.hankelCoeff ν (2 * M + 1)|
  have hsum : Filter.Tendsto (hankelErrorBound ν M) Filter.atTop
      (𝓝 (Real.sqrt (2 / Real.pi) * (0 + 0))) := by
    rw [show hankelErrorBound ν M = fun z : ℝ ↦ Real.sqrt (2 / Real.pi) *
        (|Real.hankelCoeff ν (2 * M)| / z ^ ((2 * M : ℕ) + (1 / 2 : ℝ)) +
          |Real.hankelCoeff ν (2 * M + 1)| / z ^ ((2 * M : ℕ) + (3 / 2 : ℝ))) from
      funext (hankelErrorBound_def ν M)]
    exact (h1.add h2).const_mul (Real.sqrt (2 / Real.pi))
  simpa only [add_zero, mul_zero] using hsum

/-- Existence and uniqueness of the crossover point `z > 0` satisfying `B_asy(z) = ε`. -/
theorem existsUnique_hankelErrorBound_eq (ν : ℤ) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃! z : ℝ, 0 < z ∧ hankelErrorBound (ν : ℝ) M z = ε := by
  have ha_ev : ∀ᶠ z in 𝓝[>] 0, ε < hankelErrorBound (ν : ℝ) M z :=
    (tendsto_hankelErrorBound_nhdsGT_zero ν M).eventually (Filter.eventually_gt_atTop ε)
  rcases (ha_ev.and self_mem_nhdsWithin).exists with ⟨a, haε, ha0⟩
  have ha0' : (0 : ℝ) < a := ha0
  have hb_ev : ∀ᶠ z in Filter.atTop, a < z ∧ hankelErrorBound (ν : ℝ) M z < ε :=
    (Filter.eventually_gt_atTop a).and
      ((tendsto_hankelErrorBound_atTop (ν : ℝ) M).eventually (Iio_mem_nhds hε))
  rcases hb_ev.exists with ⟨b, hab, hbε⟩
  have hcont : ContinuousOn (hankelErrorBound (ν : ℝ) M) (Set.Icc a b) :=
    (continuousOn_hankelErrorBound (ν : ℝ) M).mono fun x hx ↦ lt_of_lt_of_le ha0' hx.1
  have hivt := intermediate_value_Icc' hab.le hcont
  rcases hivt ⟨hbε.le, haε.le⟩ with ⟨z, hz_mem, hz_eq⟩
  refine ⟨z, ⟨lt_of_lt_of_le ha0' hz_mem.1, hz_eq⟩, fun w ⟨hw0, hw_eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hwz | hzw
  · exact (strictAntiOn_hankelErrorBound ν M hw0 (lt_of_lt_of_le ha0' hz_mem.1) hwz).ne
      (hz_eq.trans hw_eq.symm)
  · exact (strictAntiOn_hankelErrorBound ν M (lt_of_lt_of_le ha0' hz_mem.1) hw0 hzw).ne
      (hw_eq.trans hz_eq.symm)

/-- Unique positive crossover point `z_{ν,ε}^M` solving `B_asy(z) = ε`. -/
noncomputable def hankelCrossoverPoint (ν : ℤ) (M : ℕ) (ε : ℝ) : ℝ := by
  classical
  exact if hε : 0 < ε then
    Classical.choose (existsUnique_hankelErrorBound_eq ν M hε).exists
  else 0

theorem hankelCrossoverPoint_pos (ν : ℤ) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < hankelCrossoverPoint ν M ε := by
  classical
  simp only [hankelCrossoverPoint, hε, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_hankelErrorBound_eq ν M hε).exists).1

theorem hankelCrossoverPoint_spec (ν : ℤ) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    hankelErrorBound (ν : ℝ) M (hankelCrossoverPoint ν M ε) = ε := by
  classical
  simp only [hankelCrossoverPoint, hε, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_hankelErrorBound_eq ν M hε).exists).2

theorem hankelCrossoverPoint_unique (ν : ℤ) (M : ℕ) {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z)
    (heq : hankelErrorBound (ν : ℝ) M z = ε) :
    z = hankelCrossoverPoint ν M ε :=
  (existsUnique_hankelErrorBound_eq ν M hε).unique ⟨hz, heq⟩
    ⟨hankelCrossoverPoint_pos ν M hε, hankelCrossoverPoint_spec ν M hε⟩

/-- Asymptotic `ε`-accuracy above `z_{ν,ε}^M`: if `0 ≤ ω, 0 ≤ r` and
`hankelCrossoverPoint ν M ε < ω * r`, then `|J_ν(ω r) - hankelAsyApprox ν M ω r| < ε`. -/
theorem abs_besselJ_sub_hankelAsyApprox_lt_of_gt (ν : ℤ) (M : ℕ) {ε ω r : ℝ} (hε : 0 < ε)
    (hω : 0 ≤ ω) (hr : 0 ≤ r) (hgt : hankelCrossoverPoint ν M ε < ω * r) :
    |Real.besselJ (ν : ℝ) (ω * r) - hankelAsyApprox (ν : ℝ) M ω r| < ε := by
  have hz0 : 0 < hankelCrossoverPoint ν M ε := hankelCrossoverPoint_pos ν M hε
  have hwr0 : 0 < ω * r := hz0.trans hgt
  have hω0 : 0 < ω := lt_of_le_of_ne hω fun h ↦ by simp [← h] at hwr0
  have hr0 : 0 < r := lt_of_le_of_ne hr fun h ↦ by simp [← h] at hwr0
  have herr := (eq_asy_error M (Or.inr ⟨ν, rfl⟩) hω0 hr0 hz0 hgt.le).1
  have hlt : hankelErrorBound (ν : ℝ) M (ω * r) <
      hankelErrorBound (ν : ℝ) M (hankelCrossoverPoint ν M ε) :=
    strictAntiOn_hankelErrorBound ν M hz0 hwr0 hgt
  rw [hankelCrossoverPoint_spec ν M hε] at hlt
  exact herr.trans_lt hlt

/-- Minimal Wimp truncation order `L` ensuring `z < 2L + 2 + ν` and `wimpErrorBound ν L z < ε`. -/
noncomputable def wimpNumTermsForZ (ν : ℕ) (ε z : ℝ) : ℕ := by
  classical
  exact if h : 0 < z ∧ 0 < ε then Nat.find (exists_wimpErrorBound_lt ν h.1 h.2) else 0

theorem wimpNumTermsForZ_spec (ν : ℕ) {ε z : ℝ} (hz : 0 < z) (hε : 0 < ε) :
    z < 2 * wimpNumTermsForZ ν ε z + 2 + ν ∧
      wimpErrorBound ν (wimpNumTermsForZ ν ε z) z < ε := by
  classical
  simp only [wimpNumTermsForZ, hz, hε, and_self, ↓reduceDIte]
  exact Nat.find_spec (exists_wimpErrorBound_lt ν hz hε)

theorem wimpNumTermsForZ_minimal (ν : ℕ) {ε z : ℝ} (hz : 0 < z) (hε : 0 < ε) {L : ℕ}
    (hL : L < wimpNumTermsForZ ν ε z) :
    ¬ (z < 2 * L + 2 + ν ∧ wimpErrorBound ν L z < ε) := by
  classical
  simp only [wimpNumTermsForZ, hz, hε, and_self, ↓reduceDIte] at hL
  exact Nat.find_min (exists_wimpErrorBound_lt ν hz hε) hL

/-- Minimal local Wimp expansion order `L_{ν,ε}^M` associated with `z_{ν,ε}^M`. -/
noncomputable def wimpNumTerms (ν : ℤ) (M : ℕ) (ε : ℝ) : ℕ :=
  wimpNumTermsForZ ν.natAbs ε (hankelCrossoverPoint ν M ε)

theorem wimpNumTerms_spec (ν : ℤ) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    hankelCrossoverPoint ν M ε < 2 * wimpNumTerms ν M ε + 2 + ν.natAbs ∧
      wimpErrorBound ν.natAbs (wimpNumTerms ν M ε) (hankelCrossoverPoint ν M ε) < ε :=
  wimpNumTermsForZ_spec ν.natAbs (hankelCrossoverPoint_pos ν M hε) hε

theorem wimpNumTerms_minimal (ν : ℤ) (M : ℕ) {ε : ℝ} (hε : 0 < ε) {L : ℕ}
    (hL : L < wimpNumTerms ν M ε) :
    ¬ (hankelCrossoverPoint ν M ε < 2 * L + 2 + ν.natAbs ∧
      wimpErrorBound ν.natAbs L (hankelCrossoverPoint ν M ε) < ε) :=
  wimpNumTermsForZ_minimal ν.natAbs (hankelCrossoverPoint_pos ν M hε) hε hL

/-- Local `ε`-accuracy up to the crossover point `z_{ν,ε}^M`, handling `R = 0` or `Ω = 0`
degeneracies cleanly. -/
theorem lem_wimp_lt_eps (ν : ℤ) (M : ℕ) {ε Ω R ω r : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (hΩR : Ω * R ≤ hankelCrossoverPoint ν M ε) (hω : ω ∈ Set.Icc 0 Ω) (hr : r ∈ Set.Icc 0 R) :
    |Real.besselJ (ν : ℝ) (ω * r) - wimpTruncAt ν (wimpNumTerms ν M ε) ω R r| < ε := by
  have hspec := wimpNumTerms_spec ν M hε
  have hle := lem_wimp_le_of_mul_le ν (wimpNumTerms ν M ε) hR (hankelCrossoverPoint_pos ν M hε)
    hΩR hspec.1 hω hr
  exact hle.trans_lt hspec.2

/-- Complementary `ε`-accuracy across both regimes: `wimpTruncAt` achieves `< ε` whenever
`Ω * R ≤ z_{ν,ε}^M`, and `hankelAsyApprox` achieves `< ε` whenever `z_{ν,ε}^M < ω * r`. -/
theorem combined_besselJ_approx_lt_eps (ν : ℤ) (M : ℕ) {ε Ω R ω r : ℝ} (hε : 0 < ε)
    (hR : 0 ≤ R) (hω : ω ∈ Set.Icc 0 Ω) (hr : r ∈ Set.Icc 0 R) :
    (Ω * R ≤ hankelCrossoverPoint ν M ε →
        |Real.besselJ (ν : ℝ) (ω * r) - wimpTruncAt ν (wimpNumTerms ν M ε) ω R r| < ε) ∧
      (hankelCrossoverPoint ν M ε < ω * r →
        |Real.besselJ (ν : ℝ) (ω * r) - hankelAsyApprox (ν : ℝ) M ω r| < ε) :=
  ⟨fun hle ↦ lem_wimp_lt_eps ν M hε hR hle hω hr,
    fun hgt ↦ abs_besselJ_sub_hankelAsyApprox_lt_of_gt ν M hε hω.1 hr.1 hgt⟩

end

end Papers.arxiv_2411_09583
