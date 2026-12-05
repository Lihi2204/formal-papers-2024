module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Stability of stationary states for mean field models with
   multichromatic interaction potentials", arXiv:2406.04884 (v1),
   https://arxiv.org/abs/2406.04884v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2406_04884.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2406_04884.GroundState
import Papers.arxiv_2406_04884.KuramotoPerturb
import Papers.arxiv_2406_04884.TrigIntegrals

/-!
# Perturbation Theory for the Bichromatic Potential

Formalization of Section 4.3 of Bertoli–Goddard–Pavliotis: the quadratic exponential truncation
of the coupled self-consistency equations for `W(x) = -cos(x) - (1/2) cos(2x)`, asymptotic
expansions of `r₁(β)` and `r₂(β)` in `η = ε^{1/4}` near `β_c = 2`, second-order
Rayleigh–Schrödinger eigenvalue perturbation theory for the stated operator, and formal
verification of the ground-state potential sign discrepancy on line 1327 together with the
repaired `E_2` formula.

## Main declarations

- `bichromatic_trunc_Z`, `bichromatic_trunc_N1`, `bichromatic_trunc_N2`,
  `bichromatic_r1_r2_relation`
- `bichromaticR2_asymp`, `bichromaticR1_asymp`, `bichromatic_trig_identity_paper`,
  `bichromatic_trig_identity_true`
- `bichromatic_E1_eq_zero`, `bichromatic_order_one_eigenvalue`,
  `bichromaticPsi1_solves_ode`, `bichromaticPsi1_solves_order_one`,
  `bichromatic_inner_H1_psi1`, `bichromatic_inner_H2Paper_psi0`,
  `bichromatic_E2_paper_one`, `bichromatic_E2_paper_ne_one`,
  `bichromatic_order_two_eigenvalue_paper`
- `groundStatePotential_bichromatic`, `bichromatic_line1327_counterexample`,
  `bichromatic_E2_true`, `bichromatic_order_two_eigenvalue_true`,
  `bichromaticPaperOp_asymp`, `bichromaticTrueOp_asymp`, `bichromaticTrueOp_shift_asymp`

## Source correspondence

- `main.tex` (`arXiv:2406.04884v1`):
  Section 4.3 (Eqs. `(stationarydistcos2x)`, `(e:sc1)`, `(e:sc2)`, `(e:r1r2approx)`,
  lines 1193–1442).

## Formalization Notes

- Section 4.3, line 1327: the ground-state potential carries `-(β/2) U''` rather than
  `+(β/2) U''`; for `W(x) = -cos(x) - (1/2) cos(2x)`, flipping this sign breaks
  `H(ρ_∞^{1/2}) = 0` and changes `E_2` at `n = 1` from `(1/3) √(3/2)` to `-(5/3) √(3/2)`.
-/

@[expose] public section

namespace Papers.arxiv_2406_04884

open Real MeasureTheory Filter Asymptotics
open scoped Topology

/-! ### Quadratic truncation of the coupled self-consistency equations -/

/-- Quadratic exponential truncation integrand `1 + β g + (β² / 2) g²` for
`g(x) = r₁ cos(x) + (r₂ / 2) cos(2 x)`. -/
noncomputable def bichromaticTruncPoly (β r₁ r₂ x : ℝ) : ℝ :=
  let g := r₁ * Real.cos x + (r₂ / 2) * Real.cos (2 * x)
  1 + β * g + β ^ 2 / 2 * g ^ 2

private lemma integral_add_six {f₁ f₂ f₃ f₄ f₅ f₆ : ℝ → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃)
    (h₄ : Continuous f₄) (h₅ : Continuous f₅) (h₆ : Continuous f₆) :
    (∫ x in (0 : ℝ)..(2 * π), f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x) =
      (∫ x in (0 : ℝ)..(2 * π), f₁ x) + (∫ x in (0 : ℝ)..(2 * π), f₂ x) +
      (∫ x in (0 : ℝ)..(2 * π), f₃ x) + (∫ x in (0 : ℝ)..(2 * π), f₄ x) +
      (∫ x in (0 : ℝ)..(2 * π), f₅ x) + (∫ x in (0 : ℝ)..(2 * π), f₆ x) := by
  have i1 := h₁.intervalIntegrable (μ := volume) 0 (2 * π)
  have i2 := h₂.intervalIntegrable (μ := volume) 0 (2 * π)
  have i3 := h₃.intervalIntegrable (μ := volume) 0 (2 * π)
  have i4 := h₄.intervalIntegrable (μ := volume) 0 (2 * π)
  have i5 := h₅.intervalIntegrable (μ := volume) 0 (2 * π)
  have i6 := h₆.intervalIntegrable (μ := volume) 0 (2 * π)
  rw [intervalIntegral.integral_add ((((i1.add i2).add i3).add i4).add i5) i6,
    intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
    intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2]

/-- Truncated partition integral for the bichromatic potential:
`∫_0^{2π} (1 + β g + (β²/2) g²) dx = 2π + (β²/2) π (r₁² + r₂²/4)`. -/
theorem bichromatic_trunc_Z (β r₁ r₂ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), bichromaticTruncPoly β r₁ r₂ x =
      2 * π + β ^ 2 / 2 * π * (r₁ ^ 2 + r₂ ^ 2 / 4) := by
  have hEq : (fun x : ℝ ↦ bichromaticTruncPoly β r₁ r₂ x) =
      fun x ↦ (1 : ℝ) + (β * r₁) * Real.cos (((1 : ℕ) : ℝ) * x) +
        (β * r₂ / 2) * Real.cos (((2 : ℕ) : ℝ) * x) +
        (β ^ 2 / 2 * r₁ ^ 2) * Real.cos (((1 : ℕ) : ℝ) * x) ^ 2 +
        (β ^ 2 / 2 * r₁ * r₂) *
          (Real.cos (((1 : ℕ) : ℝ) * x) * Real.cos (((2 : ℕ) : ℝ) * x)) +
        (β ^ 2 / 8 * r₂ ^ 2) * Real.cos (((2 : ℕ) : ℝ) * x) ^ 2 := by
    ext x; unfold bichromaticTruncPoly; simp; ring
  rw [hEq, integral_add_six (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_const_mul]
  rw [integral_cos_nat_mul Nat.one_ne_zero, integral_cos_nat_mul (by decide),
    integral_cos_sq_nat_mul Nat.one_ne_zero, integral_cos_mul_cos 1 2,
    integral_cos_sq_nat_mul (by decide)]
  simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
  ring

/-- Truncated first cosine moment integral for the bichromatic potential:
`∫_0^{2π} cos(x) (1 + β g + (β²/2) g²) dx = β π r₁ + (β²/4) π r₁ r₂`. -/
theorem bichromatic_trunc_N1 (β r₁ r₂ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos x * bichromaticTruncPoly β r₁ r₂ x =
      β * π * r₁ + β ^ 2 / 4 * π * r₁ * r₂ := by
  have hEq : (fun x : ℝ ↦ Real.cos x * bichromaticTruncPoly β r₁ r₂ x) =
      fun x ↦ Real.cos (((1 : ℕ) : ℝ) * x) +
        (β * r₁) * Real.cos (((1 : ℕ) : ℝ) * x) ^ 2 +
        (β * r₂ / 2) * (Real.cos (((1 : ℕ) : ℝ) * x) * Real.cos (((2 : ℕ) : ℝ) * x)) +
        (β ^ 2 / 2 * r₁ ^ 2) * Real.cos (((1 : ℕ) : ℝ) * x) ^ 3 +
        (β ^ 2 / 2 * r₁ * r₂) *
          (Real.cos (((1 : ℕ) : ℝ) * x) ^ 2 * Real.cos (((2 : ℕ) : ℝ) * x)) +
        (β ^ 2 / 8 * r₂ ^ 2) *
          (Real.cos (((2 : ℕ) : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x)) := by
    ext x; unfold bichromaticTruncPoly; simp; ring
  rw [hEq, integral_add_six (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_cos_nat_mul Nat.one_ne_zero, integral_cos_sq_nat_mul Nat.one_ne_zero,
    integral_cos_mul_cos 1 2, integral_cos_cube_nat_mul Nat.one_ne_zero,
    integral_cos_sq_mul_cos (by decide), integral_cos_sq_mul_cos Nat.one_ne_zero]
  simp only [show (1 : ℕ) ≠ 2 by decide, show 2 * 1 = 2 by decide, show 2 * 2 ≠ 1 by decide,
    ↓reduceIte]
  ring

/-- Truncated second cosine moment integral for the bichromatic potential:
`∫_0^{2π} cos(2x) (1 + β g + (β²/2) g²) dx = (β/2) π r₂ + (β²/4) π r₁²`. -/
theorem bichromatic_trunc_N2 (β r₁ r₂ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos (2 * x) * bichromaticTruncPoly β r₁ r₂ x =
      β / 2 * π * r₂ + β ^ 2 / 4 * π * r₁ ^ 2 := by
  have hEq : (fun x : ℝ ↦ Real.cos (2 * x) * bichromaticTruncPoly β r₁ r₂ x) =
      fun x ↦ Real.cos (((2 : ℕ) : ℝ) * x) +
        (β * r₁) * (Real.cos (((1 : ℕ) : ℝ) * x) * Real.cos (((2 : ℕ) : ℝ) * x)) +
        (β * r₂ / 2) * Real.cos (((2 : ℕ) : ℝ) * x) ^ 2 +
        (β ^ 2 / 2 * r₁ ^ 2) *
          (Real.cos (((1 : ℕ) : ℝ) * x) ^ 2 * Real.cos (((2 : ℕ) : ℝ) * x)) +
        (β ^ 2 / 2 * r₁ * r₂) *
          (Real.cos (((2 : ℕ) : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x)) +
        (β ^ 2 / 8 * r₂ ^ 2) * Real.cos (((2 : ℕ) : ℝ) * x) ^ 3 := by
    ext x; unfold bichromaticTruncPoly; simp; ring
  rw [hEq, integral_add_six (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_cos_nat_mul (by decide), integral_cos_mul_cos 1 2,
    integral_cos_sq_nat_mul (by decide), integral_cos_sq_mul_cos (by decide),
    integral_cos_sq_mul_cos Nat.one_ne_zero, integral_cos_cube_nat_mul (by decide)]
  simp only [show (1 : ℕ) ≠ 2 by decide, show 2 * 1 = 2 by decide, show 2 * 2 ≠ 1 by decide,
    ↓reduceIte]
  ring

/-- Analytical relation `(e:r1r2approx)` derived from the quadratic exponential truncation of
the coupled bichromatic self-consistency equations: for `β ≠ 0` and `r₁ ≠ 0`,
`r₁² = r₂ (r₂ + 2 / β)`. -/
theorem bichromatic_r1_r2_relation {β r₁ r₂ : ℝ} (hβ : β ≠ 0) (hr₁ : r₁ ≠ 0)
    (h1 : r₁ * (∫ x in (0 : ℝ)..(2 * π), bichromaticTruncPoly β r₁ r₂ x) =
      ∫ x in (0 : ℝ)..(2 * π), Real.cos x * bichromaticTruncPoly β r₁ r₂ x)
    (h2 : r₂ * (∫ x in (0 : ℝ)..(2 * π), bichromaticTruncPoly β r₁ r₂ x) =
      ∫ x in (0 : ℝ)..(2 * π), Real.cos (2 * x) * bichromaticTruncPoly β r₁ r₂ x) :
    r₁ ^ 2 = r₂ * (r₂ + 2 / β) := by
  rw [bichromatic_trunc_Z, bichromatic_trunc_N1] at h1
  rw [bichromatic_trunc_Z, bichromatic_trunc_N2] at h2
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  set Z := 2 + β ^ 2 / 2 * (r₁ ^ 2 + r₂ ^ 2 / 4)
  have hZ1 : r₁ * Z = β * r₁ + β ^ 2 / 4 * r₁ * r₂ := by
    have hmul : π * (r₁ * Z - (β * r₁ + β ^ 2 / 4 * r₁ * r₂)) = 0 := by
      simp only [Z]; linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hpi]
  have hZ2 : r₂ * Z = β / 2 * r₂ + β ^ 2 / 4 * r₁ ^ 2 := by
    have hmul : π * (r₂ * Z - (β / 2 * r₂ + β ^ 2 / 4 * r₁ ^ 2)) = 0 := by
      simp only [Z]; linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hpi]
  have hZeq : Z = β + β ^ 2 / 4 * r₂ := by
    have hmul : r₁ * (Z - (β + β ^ 2 / 4 * r₂)) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hr₁]
  rw [hZeq] at hZ2
  have hmul : β * (β * r₁ ^ 2 - r₂ * (β * r₂ + 2)) = 0 := by linarith
  have hrel : β * r₁ ^ 2 - r₂ * (β * r₂ + 2) = 0 := (mul_eq_zero.mp hmul).resolve_left hβ
  field_simp [hβ]
  linarith

/-! ### Asymptotics in `η = ε^{1/4}` near `β_c = 2` -/

/-- Approximating function `r₂(β) = √(3/2 - 3/β)` from Section 4.3. -/
noncomputable def bichromaticR2 (β : ℝ) : ℝ :=
  Real.sqrt (3 / 2 - 3 / β)

/-- Approximating function `r₁(β) = √(r₂(β) (r₂(β) + 2/β))` from Section 4.3. -/
noncomputable def bichromaticR1 (β : ℝ) : ℝ :=
  Real.sqrt (bichromaticR2 β * (bichromaticR2 β + 2 / β))

/-- Asymptotic expansion `r₂(2(1 + η⁴)) = √(3/2) η² + O(η⁶)` as `η → 0⁺`. -/
theorem bichromaticR2_asymp :
    (fun η : ℝ ↦ bichromaticR2 (2 * (1 + η ^ 4)) - Real.sqrt (3 / 2) * η ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 6) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt (3 / 2), Filter.eventually_of_mem self_mem_nhdsWithin fun η (hη : 0 < η) ↦ ?_⟩
  have h1 : 0 < 1 + η ^ 4 := by positivity
  have hfrac : 3 / 2 - 3 / (2 * (1 + η ^ 4)) = (3 / 2) * (η ^ 4 / (1 + η ^ 4)) := by
    field_simp [h1.ne']; ring
  have hr2 : bichromaticR2 (2 * (1 + η ^ 4)) =
      Real.sqrt (3 / 2) * η ^ 2 / Real.sqrt (1 + η ^ 4) := by
    unfold bichromaticR2
    rw [hfrac, Real.sqrt_mul (by norm_num), Real.sqrt_div (pow_nonneg hη.le 4) (1 + η ^ 4),
      show η ^ 4 = (η ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg η), mul_div_assoc]
  have hdiff : bichromaticR2 (2 * (1 + η ^ 4)) - Real.sqrt (3 / 2) * η ^ 2 =
      -(Real.sqrt (3 / 2) * η ^ 6 / (Real.sqrt (1 + η ^ 4) * (1 + Real.sqrt (1 + η ^ 4)))) := by
    rw [hr2]
    have hs : 0 < Real.sqrt (1 + η ^ 4) := Real.sqrt_pos.mpr h1
    have hs1 : 0 < 1 + Real.sqrt (1 + η ^ 4) := by positivity
    rw [eq_neg_iff_add_eq_zero]
    field_simp [hs.ne', hs1.ne']
    have hsq : Real.sqrt (1 + η ^ 4) ^ 2 = 1 + η ^ 4 := Real.sq_sqrt h1.le
    linear_combination -(Real.sqrt (3 / 2) * η ^ 2) * hsq
  rw [hdiff, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs,
    abs_of_pos (div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos hη 6))
      (mul_pos (Real.sqrt_pos.mpr h1) (by positivity))),
    abs_of_pos (pow_pos hη 6)]
  have hge1 : 1 ≤ Real.sqrt (1 + η ^ 4) := by
    nth_rw 1 [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [pow_nonneg hη.le 4])
  have hden : 1 ≤ Real.sqrt (1 + η ^ 4) * (1 + Real.sqrt (1 + η ^ 4)) := by nlinarith
  exact div_le_self (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hη.le 6)) hden

/-- Asymptotic expansion `r₁(2(1 + η⁴)) = (3/2)^{1/4} η + O(η³)` as `η → 0⁺`. -/
theorem bichromaticR1_asymp :
    (fun η : ℝ ↦ bichromaticR1 (2 * (1 + η ^ 4)) - (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η)
      =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, ?_⟩
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  refine Filter.eventually_of_mem hmem fun η ⟨hη0, hη1⟩ ↦ ?_
  have h1 : 0 < 1 + η ^ 4 := by positivity
  have hc0 : (0 : ℝ) < (3 / 2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hc_sq : ((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (3 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hfrac : 3 / 2 - 3 / (2 * (1 + η ^ 4)) = (3 / 2) * (η ^ 4 / (1 + η ^ 4)) := by
    field_simp [h1.ne']; ring
  have hr2 : bichromaticR2 (2 * (1 + η ^ 4)) =
      Real.sqrt (3 / 2) * η ^ 2 / Real.sqrt (1 + η ^ 4) := by
    unfold bichromaticR2
    rw [hfrac, Real.sqrt_mul (by norm_num), Real.sqrt_div (pow_nonneg hη0.le 4) (1 + η ^ 4),
      show η ^ 4 = (η ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg η), mul_div_assoc]
  set R := bichromaticR2 (2 * (1 + η ^ 4))
  have hR_pos : 0 < R := by rw [hr2]; positivity
  have hR_le : R ≤ Real.sqrt (3 / 2) * η ^ 2 := by
    rw [hr2]
    have hge1 : 1 ≤ Real.sqrt (1 + η ^ 4) := by
      nth_rw 1 [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [pow_nonneg hη0.le 4])
    exact div_le_self (by positivity) hge1
  have harg_nonneg : 0 ≤ R * (R + 2 / (2 * (1 + η ^ 4))) := by positivity
  have hdiff : bichromaticR1 (2 * (1 + η ^ 4)) - (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η =
      (R * (R + 1 / (1 + η ^ 4)) - Real.sqrt (3 / 2) * η ^ 2) /
        (bichromaticR1 (2 * (1 + η ^ 4)) + (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η) := by
    have hden_pos : 0 < bichromaticR1 (2 * (1 + η ^ 4)) + (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η := by
      unfold bichromaticR1; positivity
    rw [eq_div_iff hden_pos.ne']
    have hsq1 : bichromaticR1 (2 * (1 + η ^ 4)) ^ 2 = R * (R + 1 / (1 + η ^ 4)) := by
      unfold bichromaticR1
      rw [Real.sq_sqrt harg_nonneg]
      have : 2 / (2 * (1 + η ^ 4)) = 1 / (1 + η ^ 4) := by field_simp [h1.ne']
      rw [this]
    have hsq2 : ((3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η) ^ 2 = Real.sqrt (3 / 2) * η ^ 2 := by
      rw [mul_pow, hc_sq]
    linear_combination hsq1 - hsq2
  have hden_ge : (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η ≤
      bichromaticR1 (2 * (1 + η ^ 4)) + (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η := by
    unfold bichromaticR1; linarith [Real.sqrt_nonneg (R * (R + 2 / (2 * (1 + η ^ 4))))]
  have hnum_abs : |R * (R + 1 / (1 + η ^ 4)) - Real.sqrt (3 / 2) * η ^ 2| ≤
      3 * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η ^ 4 := by
    have hnum_upper : R * (R + 1 / (1 + η ^ 4)) - Real.sqrt (3 / 2) * η ^ 2 ≤ R ^ 2 := by
      have hdiv : 1 / (1 + η ^ 4) ≤ 1 := div_le_one_of_le₀ (by linarith [pow_nonneg hη0.le 4]) h1.le
      have h1' : R * (1 / (1 + η ^ 4)) ≤ R := by
        simpa using mul_le_mul_of_nonneg_left hdiv hR_pos.le
      have hring : R * (R + 1 / (1 + η ^ 4)) = R ^ 2 + R * (1 / (1 + η ^ 4)) := by ring
      linarith only [h1', hR_le, hring]
    have hR2_le : R ^ 2 ≤ (3 / 2 : ℝ) * η ^ 4 := by
      have hsq : R ^ 2 ≤ (Real.sqrt (3 / 2) * η ^ 2) ^ 2 :=
        pow_le_pow_left₀ hR_pos.le hR_le 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
      linarith only [hsq]
    have hnum_lower :
        -(Real.sqrt (3 / 2) * η ^ 2 * (1 - 1 / ((1 + η ^ 4) * Real.sqrt (1 + η ^ 4)))) ≤
          R * (R + 1 / (1 + η ^ 4)) - Real.sqrt (3 / 2) * η ^ 2 := by
      have hterm : R * (1 / (1 + η ^ 4)) =
          Real.sqrt (3 / 2) * η ^ 2 * (1 / ((1 + η ^ 4) * Real.sqrt (1 + η ^ 4))) := by
        rw [hr2]; field_simp [h1.ne', (Real.sqrt_pos.mpr h1).ne']
      have hexp : R * (R + 1 / (1 + η ^ 4)) - Real.sqrt (3 / 2) * η ^ 2 =
          R ^ 2 - Real.sqrt (3 / 2) * η ^ 2 * (1 - 1 / ((1 + η ^ 4) * Real.sqrt (1 + η ^ 4))) := by
        linear_combination hterm
      linarith only [hexp, sq_nonneg R]
    have h1sub : 1 - 1 / ((1 + η ^ 4) * Real.sqrt (1 + η ^ 4)) ≤ 2 * η ^ 4 := by
      have hden_p : 0 < (1 + η ^ 4) * Real.sqrt (1 + η ^ 4) := mul_pos h1 (Real.sqrt_pos.mpr h1)
      have hmul_ineq : (1 + η ^ 4) * Real.sqrt (1 + η ^ 4) - 1 ≤
          2 * η ^ 4 * ((1 + η ^ 4) * Real.sqrt (1 + η ^ 4)) := by
        have hge1 : 1 ≤ Real.sqrt (1 + η ^ 4) := by
          nth_rw 1 [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [pow_nonneg hη0.le 4])
        have hη4 : 0 ≤ η ^ 4 := pow_nonneg hη0.le 4
        have hs_half : Real.sqrt (1 + η ^ 4) ≤ 1 + η ^ 4 / 2 := by
          have hsq : 1 + η ^ 4 ≤ (1 + η ^ 4 / 2) ^ 2 := by nlinarith only [hη4]
          calc Real.sqrt (1 + η ^ 4) ≤ Real.sqrt ((1 + η ^ 4 / 2) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 1 + η ^ 4 / 2 := Real.sqrt_sq (by linarith only [hη4])
        have hprod1 : (1 + η ^ 4) * Real.sqrt (1 + η ^ 4) ≤ (1 + η ^ 4) * (1 + η ^ 4 / 2) :=
          mul_le_mul_of_nonneg_left hs_half h1.le
        have hprod2 : 1 + η ^ 4 ≤ (1 + η ^ 4) * Real.sqrt (1 + η ^ 4) := by
          simpa using mul_le_mul_of_nonneg_left hge1 h1.le
        nlinarith only [hprod1, hprod2, hη4]
      have hdiv : 1 - 2 * η ^ 4 ≤ 1 / ((1 + η ^ 4) * Real.sqrt (1 + η ^ 4)) := by
        rw [le_div_iff₀ hden_p]; linarith only [hmul_ineq]
      linarith only [hdiv]
    have hc_ge1 : 1 ≤ (3 / 2 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hc_le : (3 / 2 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
      calc (3 / 2 : ℝ) ^ (1 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 / 2 := Real.rpow_one _
    have h2sqrt : 2 * Real.sqrt (3 / 2) ≤ 3 * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← hc_sq]; nlinarith only [hc0, hc_le]
    have hη2_le : η ^ 2 ≤ 1 := by nlinarith only [hη0, hη1]
    have hη6_le : η ^ 6 ≤ η ^ 4 := by
      have hmul : η ^ 4 * η ^ 2 ≤ η ^ 4 * 1 :=
        mul_le_mul_of_nonneg_left hη2_le (pow_nonneg hη0.le 4)
      linarith only [hmul, show η ^ 6 = η ^ 4 * η ^ 2 by ring]
    rw [abs_le]
    constructor
    · have hlow1 : -(Real.sqrt (3 / 2) * η ^ 2 * (2 * η ^ 4)) ≤
          -(Real.sqrt (3 / 2) * η ^ 2 * (1 - 1 / ((1 + η ^ 4) * Real.sqrt (1 + η ^ 4)))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left h1sub (by positivity))
      have hstep : 2 * Real.sqrt (3 / 2) * η ^ 6 ≤ 3 * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η ^ 4 :=
        calc 2 * Real.sqrt (3 / 2) * η ^ 6
            ≤ 2 * Real.sqrt (3 / 2) * η ^ 4 :=
              mul_le_mul_of_nonneg_left hη6_le (by positivity)
          _ ≤ 3 * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η ^ 4 :=
              mul_le_mul_of_nonneg_right h2sqrt (pow_nonneg hη0.le 4)
      have hlow2 : -(3 * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η ^ 4) ≤
          -(Real.sqrt (3 / 2) * η ^ 2 * (2 * η ^ 4)) := by
        rw [show Real.sqrt (3 / 2) * η ^ 2 * (2 * η ^ 4) = 2 * Real.sqrt (3 / 2) * η ^ 6 by ring]
        exact neg_le_neg hstep
      exact hlow2.trans (hlow1.trans hnum_lower)
    · have hup : (3 / 2 : ℝ) * η ^ 4 ≤ 3 * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith only [hc_ge1]) (pow_nonneg hη0.le 4)
      exact hnum_upper.trans (hR2_le.trans hup)
  rw [hdiff, Real.norm_eq_abs, abs_div, Real.norm_eq_abs, abs_of_pos (pow_pos hη0 3)]
  have hden_pos : 0 < bichromaticR1 (2 * (1 + η ^ 4)) + (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η := by
    unfold bichromaticR1; positivity
  rw [abs_of_pos hden_pos]
  calc |R * (R + 1 / (1 + η ^ 4)) - Real.sqrt (3 / 2) * η ^ 2| /
        (bichromaticR1 (2 * (1 + η ^ 4)) + (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η)
      ≤ (3 * (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η ^ 4) / ((3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η) :=
        div_le_div₀ (by positivity) hnum_abs (mul_pos hc0 hη0) hden_ge
    _ = 3 * η ^ 3 := by field_simp [hc0.ne', hη0.ne']

/-! ### Perturbation operators and eigenvalue corrections (Section 4.3) -/

/-- Trigonometric identity from Section 4.3 (line 1352):
`sin²(x) + 2 cos(2x) = (1/2) (1 + 3 cos(2x))`. -/
theorem bichromatic_trig_identity_paper (x : ℝ) :
    Real.sin x ^ 2 + 2 * Real.cos (2 * x) = (1 / 2) * (1 + 3 * Real.cos (2 * x)) := by
  have h := Real.cos_two_mul' x
  have hsc := Real.sin_sq_add_cos_sq x
  linarith

/-- Trigonometric identity for the true ground-state sign:
`sin²(x) - 2 cos(2x) = (1/2) (1 - 5 cos(2x))`. -/
theorem bichromatic_trig_identity_true (x : ℝ) :
    Real.sin x ^ 2 - 2 * Real.cos (2 * x) = (1 / 2) * (1 - 5 * Real.cos (2 * x)) := by
  have h := Real.cos_two_mul' x
  have hsc := Real.sin_sq_add_cos_sq x
  linarith

/-- First-order bichromatic perturbation operator `H_1 f(x) = -(3/2)^{1/4} cos(x) f(x)`. -/
noncomputable def bichromaticH1 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) * Real.cos x * f x

/-- Second-order bichromatic perturbation operator as stated in Section 4.3 (line 1352):
`H_2 f(x) = -(1/2) √(3/2) (1 + 3 cos(2x)) f(x)`. -/
noncomputable def bichromaticH2Paper (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 2) * Real.sqrt (3 / 2) * (1 + 3 * Real.cos (2 * x)) * f x

/-- Second-order bichromatic perturbation operator arising from the true ground-state potential
`Φ = (β²/4)(U')² - (β/2) U''`:
`H_2^{true} f(x) = -(1/2) √(3/2) (1 - 5 cos(2x)) f(x)`. -/
noncomputable def bichromaticH2True (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 2) * Real.sqrt (3 / 2) * (1 - 5 * Real.cos (2 * x)) * f x

/-- First-order bichromatic perturbation correction vanishes: `E_1 = 0` for all `n : ℕ`. -/
theorem bichromatic_E1_eq_zero (n : ℕ) :
    l2Inner (evenMode n) (bichromaticH1 (evenMode n)) = 0 := by
  unfold bichromaticH1
  simp only [l2Inner_def, evenMode_apply]
  have hEq : (fun x : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((n : ℝ) * x) *
      (-((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) * Real.cos x *
        ((Real.sqrt π)⁻¹ * Real.cos ((n : ℝ) * x)))) =
      fun x ↦ -((3 / 2 : ℝ) ^ (1 / 4 : ℝ) * ((Real.sqrt π)⁻¹) ^ 2) *
        (Real.cos ((n : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x)) := by
    ext x; simp; ring
  rw [hEq, intervalIntegral.integral_const_mul, integral_cos_sq_mul_cos Nat.one_ne_zero]
  have h2n : 2 * n ≠ 1 := by omega
  simp [h2n]

/-- Explicit periodic solution `ψ_1` to the first-order bichromatic ODE
`ψ_1'' + n² ψ_1 = (3/2)^{1/4} π^{-1/2} cos(x) cos(n x)`. -/
noncomputable def bichromaticPsi1 (n : ℕ) (C₁ C₂ x : ℝ) : ℝ :=
  ((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) * ((4 * (n : ℝ) ^ 2 - 1) * Real.sqrt π)⁻¹ *
      (2 * (n : ℝ) * Real.sin x * Real.sin ((n : ℝ) * x) + Real.cos x * Real.cos ((n : ℝ) * x)) +
    C₂ * Real.sin ((n : ℝ) * x) + C₁ * Real.cos ((n : ℝ) * x)

/-- Verification that `bichromaticPsi1 n C₁ C₂` solves the first-order bichromatic ODE. -/
theorem bichromaticPsi1_solves_ode {n : ℕ} (hn : n ≠ 0) (C₁ C₂ x : ℝ) :
    iteratedDeriv 2 (bichromaticPsi1 n C₁ C₂) x + (n : ℝ) ^ 2 * bichromaticPsi1 n C₁ C₂ x =
      (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt π)⁻¹ * Real.cos x * Real.cos ((n : ℝ) * x) := by
  set a : ℝ := ((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) * ((4 * (n : ℝ) ^ 2 - 1) * Real.sqrt π)⁻¹
  have hden : (4 * (n : ℝ) ^ 2 - 1) ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith
  have hd1 : deriv (bichromaticPsi1 n C₁ C₂) = fun t ↦
      a * ((n : ℝ) * Real.cos t * Real.sin ((n : ℝ) * t) +
        (2 * (n : ℝ) ^ 2 - 1) * Real.sin t * Real.cos ((n : ℝ) * t)) +
      C₂ * (n : ℝ) * Real.cos ((n : ℝ) * t) - C₁ * (n : ℝ) * Real.sin ((n : ℝ) * t) := by
    ext t
    have hsn : HasDerivAt (fun y ↦ Real.sin ((n : ℝ) * y))
        (Real.cos ((n : ℝ) * t) * (n : ℝ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (n : ℝ))
    have hcn : HasDerivAt (fun y ↦ Real.cos ((n : ℝ) * y))
        (-Real.sin ((n : ℝ) * t) * (n : ℝ)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos ((n : ℝ) * t)).comp t
        ((hasDerivAt_id t).const_mul (n : ℝ))
    have ht1 := (((Real.hasDerivAt_sin t).const_mul (2 * (n : ℝ))).fun_mul hsn).fun_add
      ((Real.hasDerivAt_cos t).fun_mul hcn)
    have htot := ((ht1.const_mul a).fun_add (hsn.const_mul C₂)).fun_add (hcn.const_mul C₁)
    change deriv (fun y ↦ a * (2 * (n : ℝ) * Real.sin y * Real.sin ((n : ℝ) * y) +
      Real.cos y * Real.cos ((n : ℝ) * y)) +
      C₂ * Real.sin ((n : ℝ) * y) + C₁ * Real.cos ((n : ℝ) * y)) t = _
    rw [htot.deriv]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hsn : HasDerivAt (fun y ↦ Real.sin ((n : ℝ) * y))
      (Real.cos ((n : ℝ) * x) * (n : ℝ)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (n : ℝ))
  have hcn : HasDerivAt (fun y ↦ Real.cos ((n : ℝ) * y))
      (-Real.sin ((n : ℝ) * x) * (n : ℝ)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos ((n : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (n : ℝ))
  have ht2 := (((Real.hasDerivAt_cos x).const_mul (n : ℝ)).fun_mul hsn).fun_add
    (((Real.hasDerivAt_sin x).const_mul (2 * (n : ℝ) ^ 2 - 1)).fun_mul hcn)
  have htot2 := ((ht2.const_mul a).fun_add (hcn.const_mul (C₂ * (n : ℝ)))).fun_sub
    (hsn.const_mul (C₁ * (n : ℝ)))
  rw [htot2.deriv]
  unfold bichromaticPsi1
  have ha : a * (4 * (n : ℝ) ^ 2 - 1) = (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt π)⁻¹ := by
    simp only [a, mul_inv]; field_simp [hden]
  calc _ = (a * (4 * (n : ℝ) ^ 2 - 1)) * (Real.cos x * Real.cos ((n : ℝ) * x)) := by ring
    _ = (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt π)⁻¹ * Real.cos x * Real.cos ((n : ℝ) * x) := by
          rw [ha]; ring

/-- Second-order bichromatic inner product `⟨ψ_0^{(n)}, H_1 ψ_1⟩`. -/
theorem bichromatic_inner_H1_psi1 {n : ℕ} (hn : n ≠ 0) (C₁ C₂ : ℝ) :
    l2Inner (evenMode n) (bichromaticH1 (bichromaticPsi1 n C₁ C₂)) =
      Real.sqrt (3 / 2) *
        (if n = 1 then -(5 / 12 : ℝ) else -(1 / (2 * (4 * (n : ℝ) ^ 2 - 1)))) := by
  set c : ℝ := (3 / 2 : ℝ) ^ (1 / 4 : ℝ)
  set a : ℝ := c * ((4 * (n : ℝ) ^ 2 - 1) * Real.sqrt π)⁻¹
  unfold bichromaticH1 bichromaticPsi1
  simp only [l2Inner_def, evenMode_apply]
  have hEq : (fun x : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((n : ℝ) * x) *
      (-c * Real.cos x * (a * (2 * (n : ℝ) * Real.sin x * Real.sin ((n : ℝ) * x) +
        Real.cos x * Real.cos ((n : ℝ) * x)) +
        C₂ * Real.sin ((n : ℝ) * x) + C₁ * Real.cos ((n : ℝ) * x)))) =
      fun x ↦ (-((Real.sqrt π)⁻¹ * c * a * (2 * (n : ℝ)))) *
          (Real.cos ((n : ℝ) * x) * Real.cos (((1 : ℕ) : ℝ) * x) *
            Real.sin ((n : ℝ) * x) * Real.sin (((1 : ℕ) : ℝ) * x)) +
        (-((Real.sqrt π)⁻¹ * c * a)) *
          (Real.cos ((n : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x) ^ 2) +
        (-((Real.sqrt π)⁻¹ * c * C₂)) *
          (Real.cos ((n : ℝ) * x) * Real.cos (((1 : ℕ) : ℝ) * x) * Real.sin ((n : ℝ) * x)) +
        (-((Real.sqrt π)⁻¹ * c * C₁)) *
          (Real.cos ((n : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x)) := by
    ext x; simp; ring
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * c * a * (2 * (n : ℝ)))) *
        (Real.cos ((n : ℝ) * x) * Real.cos (((1 : ℕ) : ℝ) * x) *
          Real.sin ((n : ℝ) * x) * Real.sin (((1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * c * a)) *
        (Real.cos ((n : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x) ^ 2)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi3 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * c * C₂)) *
        (Real.cos ((n : ℝ) * x) * Real.cos (((1 : ℕ) : ℝ) * x) * Real.sin ((n : ℝ) * x)))
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi4 : IntervalIntegrable
      (fun x : ℝ ↦ (-((Real.sqrt π)⁻¹ * c * C₁)) *
        (Real.cos ((n : ℝ) * x) ^ 2 * Real.cos (((1 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hEq, intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2]
  simp only [intervalIntegral.integral_const_mul]
  rw [integral_cos_cos_sin_sin hn, integral_cos_sq_mul_cos_sq hn Nat.one_ne_zero,
    integral_cos_mul_cos_mul_sin, integral_cos_sq_mul_cos Nat.one_ne_zero]
  have h2n : 2 * n ≠ 1 := by omega
  simp only [h2n, ↓reduceIte, mul_zero, add_zero]
  have hc_sq : c * c = Real.sqrt (3 / 2) := by
    simp only [c, Real.sqrt_eq_rpow, ← Real.rpow_add (show (0 : ℝ) < 3 / 2 by norm_num)]
    norm_num
  have hsqrt0 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hca : (Real.sqrt π)⁻¹ * c * a * π = Real.sqrt (3 / 2) * (4 * (n : ℝ) ^ 2 - 1)⁻¹ := by
    simp only [a, mul_inv]
    have hinv : (Real.sqrt π)⁻¹ * (Real.sqrt π)⁻¹ * π = 1 := by
      field_simp [hsqrt0]; rw [Real.sq_sqrt Real.pi_pos.le]
    calc (Real.sqrt π)⁻¹ * c * (c * ((4 * (n : ℝ) ^ 2 - 1)⁻¹ * (Real.sqrt π)⁻¹)) * π
        = (c * c) * (4 * (n : ℝ) ^ 2 - 1)⁻¹ * ((Real.sqrt π)⁻¹ * (Real.sqrt π)⁻¹ * π) := by ring
      _ = Real.sqrt (3 / 2) * (4 * (n : ℝ) ^ 2 - 1)⁻¹ := by rw [hc_sq, hinv, mul_one]
  by_cases hn1 : n = 1
  · subst hn1
    simp only [↓reduceIte, Nat.cast_one]
    have hca1 : (Real.sqrt π)⁻¹ * c * a * π = Real.sqrt (3 / 2) * (3 : ℝ)⁻¹ := by
      rw [hca]; norm_num
    calc -((Real.sqrt π)⁻¹ * c * a * (2 * 1)) * (π / 4) +
          -((Real.sqrt π)⁻¹ * c * a) * (3 * π / 4)
        = -(5 / 4 : ℝ) * ((Real.sqrt π)⁻¹ * c * a * π) := by ring
      _ = Real.sqrt (3 / 2) * -(5 / 12 : ℝ) := by rw [hca1]; ring
  · simp only [hn1, ↓reduceIte, mul_zero, zero_add]
    have hden : 4 * (n : ℝ) ^ 2 - 1 ≠ 0 := by
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      nlinarith
    calc -((Real.sqrt π)⁻¹ * c * a) * (π / 2)
        = -(1 / 2 : ℝ) * ((Real.sqrt π)⁻¹ * c * a * π) := by ring
      _ = Real.sqrt (3 / 2) * -(1 / (2 * (4 * (n : ℝ) ^ 2 - 1))) := by
            rw [hca]; field_simp [hden]

/-- Second-order bichromatic inner product `⟨ψ_0^{(n)}, H_2^{paper} ψ_0^{(n)}⟩`:
equals `-(5/4) √(3/2)` if `n = 1` and `-(1/2) √(3/2)` if `n ≥ 2`. -/
theorem bichromatic_inner_H2Paper_psi0 {n : ℕ} (hn : n ≠ 0) :
    l2Inner (evenMode n) (bichromaticH2Paper (evenMode n)) =
      if n = 1 then -(5 / 4 : ℝ) * Real.sqrt (3 / 2)
      else -(1 / 2 : ℝ) * Real.sqrt (3 / 2) := by
  unfold bichromaticH2Paper
  simp only [l2Inner_def, evenMode_apply]
  have hEq : (fun x : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((n : ℝ) * x) *
      (-(1 / 2) * Real.sqrt (3 / 2) * (1 + 3 * Real.cos (2 * x)) *
        ((Real.sqrt π)⁻¹ * Real.cos ((n : ℝ) * x)))) =
      fun x ↦ (-(1 / 2) * Real.sqrt (3 / 2) * ((Real.sqrt π)⁻¹) ^ 2) *
          Real.cos ((n : ℝ) * x) ^ 2 +
        (-(3 / 2) * Real.sqrt (3 / 2) * ((Real.sqrt π)⁻¹) ^ 2) *
          (Real.cos ((n : ℝ) * x) ^ 2 * Real.cos (((2 : ℕ) : ℝ) * x)) := by
    ext x; simp; ring
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ (-(1 / 2) * Real.sqrt (3 / 2) * ((Real.sqrt π)⁻¹) ^ 2) *
        Real.cos ((n : ℝ) * x) ^ 2) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ (-(3 / 2) * Real.sqrt (3 / 2) * ((Real.sqrt π)⁻¹) ^ 2) *
        (Real.cos ((n : ℝ) * x) ^ 2 * Real.cos (((2 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hEq, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq_nat_mul hn, integral_cos_sq_mul_cos (by decide),
    inv_pow, Real.sq_sqrt Real.pi_pos.le]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  by_cases hn1 : n = 1
  · subst hn1
    simp only [↓reduceIte, show 2 * 1 = 2 by decide]
    field_simp [hpi]; ring
  · have h2n : 2 * n ≠ 2 := by omega
    simp only [hn1, h2n, ↓reduceIte, mul_zero, add_zero]
    field_simp [hpi]

/-- Exact radical identity linking the two forms of `E_2` at `n = 1` in Section 4.3:
`-(36^{1/4} / 12) - (3/2) √(3/2) = -(5/3) √(3/2)`. -/
theorem bichromatic_E2_paper_one_radical :
    -((36 : ℝ) ^ (1 / 4 : ℝ) / 12) - (3 / 2) * Real.sqrt (3 / 2) =
      -(5 / 3) * Real.sqrt (3 / 2) := by
  have h36 : (36 : ℝ) ^ (1 / 4 : ℝ) = 2 * Real.sqrt (3 / 2) := by
    have hpos1 : 0 ≤ (36 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hpos2 : 0 ≤ 2 * Real.sqrt (3 / 2) := by positivity
    have hsq1 : ((36 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have : (36 : ℝ) ^ ((1 / 4 : ℝ) * (2 : ℕ)) = Real.sqrt 36 := by
        rw [Real.sqrt_eq_rpow]; norm_num
      rw [this, show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq2 : (2 * Real.sqrt (3 / 2)) ^ 2 = 6 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [hsq1, hsq2]
  rw [h36]; ring

/-- Second-order bichromatic eigenvalue correction at `n = 1` for the stated operator in
Section 4.3 (line 1426): `E_2 = -36^{1/4} / 12 - (3/2) √(3/2) = -(5/3) √(3/2)`. -/
theorem bichromatic_E2_paper_one (C₁ C₂ : ℝ) :
    l2Inner (evenMode 1)
        (fun x ↦ bichromaticH1 (bichromaticPsi1 1 C₁ C₂) x + bichromaticH2Paper (evenMode 1) x) =
      -((36 : ℝ) ^ (1 / 4 : ℝ) / 12) - (3 / 2) * Real.sqrt (3 / 2) := by
  have hadd : l2Inner (evenMode 1)
      (fun x ↦ bichromaticH1 (bichromaticPsi1 1 C₁ C₂) x + bichromaticH2Paper (evenMode 1) x) =
      l2Inner (evenMode 1) (bichromaticH1 (bichromaticPsi1 1 C₁ C₂)) +
        l2Inner (evenMode 1) (bichromaticH2Paper (evenMode 1)) := by
    simp only [l2Inner_def]
    have h1 : (fun x ↦ evenMode 1 x *
        (bichromaticH1 (bichromaticPsi1 1 C₁ C₂) x + bichromaticH2Paper (evenMode 1) x)) =
        fun x ↦ evenMode 1 x * bichromaticH1 (bichromaticPsi1 1 C₁ C₂) x +
          evenMode 1 x * bichromaticH2Paper (evenMode 1) x := by ext x; ring
    have hc1 : Continuous (fun x ↦ evenMode 1 x * bichromaticH1 (bichromaticPsi1 1 C₁ C₂) x) := by
      unfold bichromaticH1 bichromaticPsi1; simp only [evenMode_apply]; fun_prop
    have hc2 : Continuous (fun x ↦ evenMode 1 x * bichromaticH2Paper (evenMode 1) x) := by
      unfold bichromaticH2Paper; simp only [evenMode_apply]; fun_prop
    rw [h1, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  rw [hadd, bichromatic_inner_H1_psi1 Nat.one_ne_zero C₁ C₂,
    bichromatic_inner_H2Paper_psi0 Nat.one_ne_zero, bichromatic_E2_paper_one_radical]
  simp only [↓reduceIte]
  ring

/-- Second-order bichromatic eigenvalue correction for `n ≥ 2` in Section 4.3 (line 1430):
`E_2 = -(1/2) √(3/2) (1 / (4 n² - 1) + 1)`. -/
theorem bichromatic_E2_paper_ne_one {n : ℕ} (hn : n ≠ 0) (hn1 : n ≠ 1) (C₁ C₂ : ℝ) :
    l2Inner (evenMode n)
        (fun x ↦ bichromaticH1 (bichromaticPsi1 n C₁ C₂) x + bichromaticH2Paper (evenMode n) x) =
      -(1 / 2) * Real.sqrt (3 / 2) * (1 / (4 * (n : ℝ) ^ 2 - 1) + 1) := by
  have hadd : l2Inner (evenMode n)
      (fun x ↦ bichromaticH1 (bichromaticPsi1 n C₁ C₂) x + bichromaticH2Paper (evenMode n) x) =
      l2Inner (evenMode n) (bichromaticH1 (bichromaticPsi1 n C₁ C₂)) +
        l2Inner (evenMode n) (bichromaticH2Paper (evenMode n)) := by
    simp only [l2Inner_def]
    have h1 : (fun x ↦ evenMode n x *
        (bichromaticH1 (bichromaticPsi1 n C₁ C₂) x + bichromaticH2Paper (evenMode n) x)) =
        fun x ↦ evenMode n x * bichromaticH1 (bichromaticPsi1 n C₁ C₂) x +
          evenMode n x * bichromaticH2Paper (evenMode n) x := by ext x; ring
    have hc1 : Continuous (fun x ↦ evenMode n x * bichromaticH1 (bichromaticPsi1 n C₁ C₂) x) := by
      unfold bichromaticH1 bichromaticPsi1; simp only [evenMode_apply]; fun_prop
    have hc2 : Continuous (fun x ↦ evenMode n x * bichromaticH2Paper (evenMode n) x) := by
      unfold bichromaticH2Paper; simp only [evenMode_apply]; fun_prop
    rw [h1, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  rw [hadd, bichromatic_inner_H1_psi1 hn C₁ C₂, bichromatic_inner_H2Paper_psi0 hn]
  simp only [hn1, ↓reduceIte]
  have hden : 4 * (n : ℝ) ^ 2 - 1 ≠ 0 := by
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith
  field_simp [hden]; ring

/-! ### Ground-state potential sign discrepancy in Section 4.3 (line 1327) -/

/-- Exact ground-state Schrödinger potential for the bichromatic effective potential
`U(x) = -r₁ cos(x) - (r₂/2) cos(2x)`:
`Φ(x) = (β²/4) (r₁ sin(x) + r₂ sin(2x))² - (β/2) (r₁ cos(x) + 2 r₂ cos(2x))`. -/
theorem groundStatePotential_bichromatic (β r₁ r₂ x : ℝ) :
    groundStatePotential β (fun t ↦ -r₁ * Real.cos t - r₂ / 2 * Real.cos (2 * t)) x =
      β ^ 2 / 4 * (r₁ * Real.sin x + r₂ * Real.sin (2 * x)) ^ 2 -
        β / 2 * (r₁ * Real.cos x + 2 * r₂ * Real.cos (2 * x)) := by
  have hd1 : ∀ t, deriv (fun s ↦ -r₁ * Real.cos s - r₂ / 2 * Real.cos (2 * s)) t =
      r₁ * Real.sin t + r₂ * Real.sin (2 * t) := fun t ↦ by
    have h1 := (Real.hasDerivAt_cos t).const_mul (-r₁)
    have h2 : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (2 * t)).comp t
        ((hasDerivAt_id t).const_mul 2)
    rw [(h1.fun_sub (h2.const_mul (r₂ / 2))).deriv]; ring
  have hd2 : iteratedDeriv 2 (fun t ↦ -r₁ * Real.cos t - r₂ / 2 * Real.cos (2 * t)) x =
      r₁ * Real.cos x + 2 * r₂ * Real.cos (2 * x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
    have h1 := (Real.hasDerivAt_sin x).const_mul r₁
    have h2 : HasDerivAt (fun s ↦ Real.sin (2 * s)) (Real.cos (2 * x) * 2) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * x)).comp x
        ((hasDerivAt_id x).const_mul 2)
    rw [(h1.fun_add (h2.const_mul r₂)).deriv]; ring
  rw [groundStatePotential_apply, hd1 x, hd2]

/-- Potential written on line 1327 of `main.tex` (with `+ (β/2) U''` instead of `- (β/2) U''`). -/
noncomputable def bichromaticPaperPotential1327 (β r₁ r₂ x : ℝ) : ℝ :=
  β ^ 2 / 4 * (r₁ * Real.sin x + r₂ * Real.sin (2 * x)) ^ 2 +
    β / 2 * (r₁ * Real.cos x + 2 * r₂ * Real.cos (2 * x))

/-- Counterexample to the sign on line 1327: for `β > 0, r₁ > 0, r₂ > 0`, the potential
`bichromaticPaperPotential1327` fails the ground-state property `H(exp(-β U / 2)) = 0` at
`x = 0` (yielding `-β (r₁ + 2 r₂) exp(β (r₁ + r₂ / 2) / 2) ≠ 0`). -/
theorem bichromatic_line1327_counterexample {β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) :
    schrodingerOp (bichromaticPaperPotential1327 β r₁ r₂)
      (fun t ↦ Real.exp (-β * (-r₁ * Real.cos t - r₂ / 2 * Real.cos (2 * t)) / 2)) 0 ≠ 0 := by
  set U : ℝ → ℝ := fun t ↦ -r₁ * Real.cos t - r₂ / 2 * Real.cos (2 * t)
  set g : ℝ → ℝ := fun t ↦ Real.exp (-β * U t / 2)
  have hU1 : ∀ t, HasDerivAt U (r₁ * Real.sin t + r₂ * Real.sin (2 * t)) t := fun t ↦ by
    have h1 := (Real.hasDerivAt_cos t).const_mul (-r₁)
    have h2 : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (2 * t)).comp t
        ((hasDerivAt_id t).const_mul 2)
    convert h1.fun_sub (h2.const_mul (r₂ / 2)) using 1; ring
  have hg1 : ∀ t, HasDerivAt g (-(β / 2) * (r₁ * Real.sin t + r₂ * Real.sin (2 * t)) * g t) t := by
    intro t
    have h1 := (Real.hasDerivAt_exp (-β * U t / 2)).comp t
      (((hU1 t).const_mul (-β)).div_const 2)
    change HasDerivAt (Real.exp ∘ fun s ↦ -β * U s / 2) _ t
    convert h1 using 1
    simp only [g]; ring
  have hdg : deriv g = fun t ↦ -(β / 2) * (r₁ * Real.sin t + r₂ * Real.sin (2 * t)) * g t := by
    ext t; exact (hg1 t).deriv
  have hg2_at0 : iteratedDeriv 2 g 0 = -(β / 2) * (r₁ + 2 * r₂) * g 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdg]
    have h1 := (Real.hasDerivAt_sin 0).const_mul r₁
    have h2 : HasDerivAt (fun s ↦ Real.sin (2 * s)) (Real.cos (2 * 0) * 2) 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * (0 : ℝ))).comp 0
        ((hasDerivAt_id 0).const_mul 2)
    have hprod := ((h1.fun_add (h2.const_mul r₂)).const_mul (-(β / 2))).fun_mul (hg1 0)
    rw [hprod.deriv]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero]
    ring
  rw [schrodingerOp_apply]
  unfold bichromaticPaperPotential1327
  rw [hg2_at0]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero]
  have hg0_pos : 0 < g 0 := Real.exp_pos _
  have hne : -(β * (r₁ + 2 * r₂) * g 0) ≠ 0 := neg_ne_zero.mpr (by positivity)
  convert hne using 1
  ring

/-- Repaired second-order bichromatic eigenvalue correction `E_2^{true}` using the true
ground-state operator `H_2^{true}`: equals `(1/3) √(3/2)` for `n = 1` and
`-(1/2) √(3/2) (1 / (4 n² - 1) + 1)` for `n ≥ 2`. -/
theorem bichromatic_E2_true {n : ℕ} (hn : n ≠ 0) (C₁ C₂ : ℝ) :
    l2Inner (evenMode n)
        (fun x ↦ bichromaticH1 (bichromaticPsi1 n C₁ C₂) x + bichromaticH2True (evenMode n) x) =
      if n = 1 then (1 / 3 : ℝ) * Real.sqrt (3 / 2)
      else -(1 / 2 : ℝ) * Real.sqrt (3 / 2) * (1 / (4 * (n : ℝ) ^ 2 - 1) + 1) := by
  have hH2 : l2Inner (evenMode n) (bichromaticH2True (evenMode n)) =
      if n = 1 then (3 / 4 : ℝ) * Real.sqrt (3 / 2)
      else -(1 / 2 : ℝ) * Real.sqrt (3 / 2) := by
    unfold bichromaticH2True
    simp only [l2Inner_def, evenMode_apply]
    have hEq : (fun x : ℝ ↦ (Real.sqrt π)⁻¹ * Real.cos ((n : ℝ) * x) *
        (-(1 / 2) * Real.sqrt (3 / 2) * (1 - 5 * Real.cos (2 * x)) *
          ((Real.sqrt π)⁻¹ * Real.cos ((n : ℝ) * x)))) =
        fun x ↦ (-(1 / 2) * Real.sqrt (3 / 2) * ((Real.sqrt π)⁻¹) ^ 2) *
            Real.cos ((n : ℝ) * x) ^ 2 +
          ((5 / 2) * Real.sqrt (3 / 2) * ((Real.sqrt π)⁻¹) ^ 2) *
            (Real.cos ((n : ℝ) * x) ^ 2 * Real.cos (((2 : ℕ) : ℝ) * x)) := by
      ext x; simp; ring
    have hi1 : IntervalIntegrable
        (fun x : ℝ ↦ (-(1 / 2) * Real.sqrt (3 / 2) * ((Real.sqrt π)⁻¹) ^ 2) *
          Real.cos ((n : ℝ) * x) ^ 2) volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable
        (fun x : ℝ ↦ ((5 / 2) * Real.sqrt (3 / 2) * ((Real.sqrt π)⁻¹) ^ 2) *
          (Real.cos ((n : ℝ) * x) ^ 2 * Real.cos (((2 : ℕ) : ℝ) * x))) volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [hEq, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_sq_nat_mul hn, integral_cos_sq_mul_cos (by decide),
      inv_pow, Real.sq_sqrt Real.pi_pos.le]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    by_cases hn1 : n = 1
    · subst hn1
      simp only [↓reduceIte, show 2 * 1 = 2 by decide]
      field_simp [hpi]; ring
    · have h2n : 2 * n ≠ 2 := by omega
      simp only [hn1, h2n, ↓reduceIte, mul_zero, add_zero]
      field_simp [hpi]
  have hadd : l2Inner (evenMode n)
      (fun x ↦ bichromaticH1 (bichromaticPsi1 n C₁ C₂) x + bichromaticH2True (evenMode n) x) =
      l2Inner (evenMode n) (bichromaticH1 (bichromaticPsi1 n C₁ C₂)) +
        l2Inner (evenMode n) (bichromaticH2True (evenMode n)) := by
    simp only [l2Inner_def]
    have h1 : (fun x ↦ evenMode n x *
        (bichromaticH1 (bichromaticPsi1 n C₁ C₂) x + bichromaticH2True (evenMode n) x)) =
        fun x ↦ evenMode n x * bichromaticH1 (bichromaticPsi1 n C₁ C₂) x +
          evenMode n x * bichromaticH2True (evenMode n) x := by ext x; ring
    have hc1 : Continuous (fun x ↦ evenMode n x * bichromaticH1 (bichromaticPsi1 n C₁ C₂) x) := by
      unfold bichromaticH1 bichromaticPsi1; simp only [evenMode_apply]; fun_prop
    have hc2 : Continuous (fun x ↦ evenMode n x * bichromaticH2True (evenMode n) x) := by
      unfold bichromaticH2True; simp only [evenMode_apply]; fun_prop
    rw [h1, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  rw [hadd, bichromatic_inner_H1_psi1 hn C₁ C₂, hH2]
  have hden : 4 * (n : ℝ) ^ 2 - 1 ≠ 0 := by
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith
  split_ifs
  · ring
  · field_simp [hden]; ring

/-! ### Combined `O(η³)` Schrödinger operator asymptotic expansions -/

private lemma pow_isBigO_pow_nhdsGT_zero {m n : ℕ} (h : n ≤ m) :
    (fun η : ℝ ↦ η ^ m) =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun η ⟨hη0, hη1⟩ ↦ ?_⟩
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (pow_pos hη0 m), abs_of_pos (pow_pos hη0 n)]
  exact pow_le_pow_of_le_one hη0.le hη1.le h

private lemma bichromatic_quad_coeff_asymp :
    ((fun η : ℝ ↦
        (1 + η ^ 4) ^ 2 * bichromaticR1 (2 * (1 + η ^ 4)) ^ 2 - Real.sqrt (3 / 2) * η ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3)) ∧
    ((fun η : ℝ ↦
        (1 + η ^ 4) ^ 2 *
          (2 * bichromaticR1 (2 * (1 + η ^ 4)) * bichromaticR2 (2 * (1 + η ^ 4))))
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3)) ∧
    ((fun η : ℝ ↦
        (1 + η ^ 4) ^ 2 * bichromaticR2 (2 * (1 + η ^ 4)) ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3)) ∧
    ((fun η : ℝ ↦
        (1 + η ^ 4) * bichromaticR1 (2 * (1 + η ^ 4)) - (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η)
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3)) ∧
    ((fun η : ℝ ↦
        2 * (1 + η ^ 4) * bichromaticR2 (2 * (1 + η ^ 4)) - 2 * Real.sqrt (3 / 2) * η ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3)) := by
  set c : ℝ := (3 / 2 : ℝ) ^ (1 / 4 : ℝ)
  set s : ℝ := Real.sqrt (3 / 2)
  have hc_sq : c ^ 2 = s := by
    simp only [c, s, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  have hr1_diff : (fun η : ℝ ↦ bichromaticR1 (2 * (1 + η ^ 4)) - c * η)
      =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := bichromaticR1_asymp
  have hr2_diff : (fun η : ℝ ↦ bichromaticR2 (2 * (1 + η ^ 4)) - s * η ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 6) := bichromaticR2_asymp
  have h1_O : (fun η : ℝ ↦ (1 : ℝ) + η ^ 4) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa using (Asymptotics.isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] (0 : ℝ))).add
      (pow_isBigO_pow_nhdsGT_zero (m := 4) (n := 0) (by omega))
  have h1sq_O : (fun η : ℝ ↦ (1 + η ^ 4) ^ 2) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa [sq] using h1_O.mul h1_O
  have hr1_O : (fun η : ℝ ↦ bichromaticR1 (2 * (1 + η ^ 4)))
      =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 1) := by
    have hlin : (fun η : ℝ ↦ c * η) =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 1) := by
      simpa using (Asymptotics.isBigO_refl (fun η : ℝ ↦ η) (𝓝[>] (0 : ℝ))).const_mul_left c
    have hsum := (hr1_diff.trans (pow_isBigO_pow_nhdsGT_zero (by omega))).add hlin
    simpa [sub_add_cancel] using hsum
  have hr2_O : (fun η : ℝ ↦ bichromaticR2 (2 * (1 + η ^ 4)))
      =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 2) := by
    have hquad : (fun η : ℝ ↦ s * η ^ 2) =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 2) :=
      (Asymptotics.isBigO_refl (fun η : ℝ ↦ η ^ 2) (𝓝[>] (0 : ℝ))).const_mul_left s
    have hsum := (hr2_diff.trans (pow_isBigO_pow_nhdsGT_zero (by omega))).add hquad
    simpa [sub_add_cancel] using hsum
  have hA : (fun η : ℝ ↦ (1 + η ^ 4) ^ 2 * bichromaticR1 (2 * (1 + η ^ 4)) ^ 2 - s * η ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
    have hsplit : (fun η : ℝ ↦ (1 + η ^ 4) ^ 2 * bichromaticR1 (2 * (1 + η ^ 4)) ^ 2 - s * η ^ 2) =
        fun η ↦ (2 * η ^ 4 + η ^ 8) * bichromaticR1 (2 * (1 + η ^ 4)) ^ 2 +
          (bichromaticR1 (2 * (1 + η ^ 4)) - c * η) *
            (bichromaticR1 (2 * (1 + η ^ 4)) + c * η) := by
      ext η; rw [← hc_sq]; ring
    rw [hsplit]
    have hpoly : (fun η : ℝ ↦ 2 * η ^ 4 + η ^ 8) =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 4) :=
      ((Asymptotics.isBigO_refl _ _).const_mul_left 2).add
        (pow_isBigO_pow_nhdsGT_zero (by omega))
    have hr1sq : (fun η : ℝ ↦ bichromaticR1 (2 * (1 + η ^ 4)) ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 2) := by
      simpa [sq, pow_two] using hr1_O.mul hr1_O
    have ht1 : (fun η : ℝ ↦ (2 * η ^ 4 + η ^ 8) * bichromaticR1 (2 * (1 + η ^ 4)) ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
      have hm := hpoly.mul hr1sq
      exact (hm.congr_right (g₂ := fun η : ℝ ↦ η ^ 6) fun η ↦ by ring).trans
        (pow_isBigO_pow_nhdsGT_zero (by omega))
    have hsum_r1 : (fun η : ℝ ↦ bichromaticR1 (2 * (1 + η ^ 4)) + c * η)
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 1) :=
      hr1_O.add (by simpa using (Asymptotics.isBigO_refl (fun η : ℝ ↦ η) _).const_mul_left c)
    have ht2 : (fun η : ℝ ↦ (bichromaticR1 (2 * (1 + η ^ 4)) - c * η) *
          (bichromaticR1 (2 * (1 + η ^ 4)) + c * η))
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
      have hm := hr1_diff.mul hsum_r1
      exact (hm.congr_right (g₂ := fun η : ℝ ↦ η ^ 4) fun η ↦ by ring).trans
        (pow_isBigO_pow_nhdsGT_zero (by omega))
    exact ht1.add ht2
  have hB : (fun η : ℝ ↦ (1 + η ^ 4) ^ 2 *
        (2 * bichromaticR1 (2 * (1 + η ^ 4)) * bichromaticR2 (2 * (1 + η ^ 4))))
      =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
    have hm1 := (hr1_O.const_mul_left 2).mul hr2_O
    have hm2 := h1sq_O.mul hm1
    exact hm2.congr_right fun η ↦ by ring
  have hC : (fun η : ℝ ↦ (1 + η ^ 4) ^ 2 * bichromaticR2 (2 * (1 + η ^ 4)) ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
    have hr2sq : (fun η : ℝ ↦ bichromaticR2 (2 * (1 + η ^ 4)) ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 4) := by
      have hm := hr2_O.mul hr2_O
      exact hm.congr (fun η ↦ by ring) (fun η ↦ by ring)
    have hm := h1sq_O.mul hr2sq
    exact (hm.congr_right (g₂ := fun η : ℝ ↦ η ^ 4) fun η ↦ by ring).trans
      (pow_isBigO_pow_nhdsGT_zero (by omega))
  have hD : (fun η : ℝ ↦ (1 + η ^ 4) * bichromaticR1 (2 * (1 + η ^ 4)) - c * η)
      =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
    have hsplit : (fun η : ℝ ↦ (1 + η ^ 4) * bichromaticR1 (2 * (1 + η ^ 4)) - c * η) =
        fun η ↦ η ^ 4 * bichromaticR1 (2 * (1 + η ^ 4)) +
          (bichromaticR1 (2 * (1 + η ^ 4)) - c * η) := by ext η; ring
    rw [hsplit]
    have ht1 : (fun η : ℝ ↦ η ^ 4 * bichromaticR1 (2 * (1 + η ^ 4)))
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
      have hm := (Asymptotics.isBigO_refl (fun η : ℝ ↦ η ^ 4) (𝓝[>] (0 : ℝ))).mul hr1_O
      exact (hm.congr_right (g₂ := fun η : ℝ ↦ η ^ 5) fun η ↦ by ring).trans
        (pow_isBigO_pow_nhdsGT_zero (by omega))
    exact ht1.add hr1_diff
  have hE : (fun η : ℝ ↦ 2 * (1 + η ^ 4) * bichromaticR2 (2 * (1 + η ^ 4)) - 2 * s * η ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
    have hsplit : (fun η : ℝ ↦ 2 * (1 + η ^ 4) * bichromaticR2 (2 * (1 + η ^ 4)) - 2 * s * η ^ 2) =
        fun η ↦ 2 * (η ^ 4 * bichromaticR2 (2 * (1 + η ^ 4))) +
          2 * (bichromaticR2 (2 * (1 + η ^ 4)) - s * η ^ 2) := by ext η; ring
    rw [hsplit]
    have ht1 : (fun η : ℝ ↦ 2 * (η ^ 4 * bichromaticR2 (2 * (1 + η ^ 4))))
        =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
      have hm := (Asymptotics.isBigO_refl (fun η : ℝ ↦ η ^ 4) (𝓝[>] (0 : ℝ))).mul hr2_O
      exact ((hm.congr_right (g₂ := fun η : ℝ ↦ η ^ 6) fun η ↦ by ring).const_mul_left 2).trans
        (pow_isBigO_pow_nhdsGT_zero (by omega))
    exact ht1.add ((hr2_diff.const_mul_left 2).trans (pow_isBigO_pow_nhdsGT_zero (by omega)))
  exact ⟨hA, hB, hC, hD, hE⟩

/-- Combined `O(η³)` operator asymptotic expansion for the printed bichromatic Schrödinger operator
of Section 4.3 (lines 1327–1353):
`H_paper f = H_0 f + η H_1 f + η² H_2^{paper} f + O(η³)` as `η → 0⁺`. -/
theorem bichromaticPaperOp_asymp (f : ℝ → ℝ) (x : ℝ) :
    (fun η : ℝ ↦
      schrodingerOp
        (bichromaticPaperPotential1327 (2 * (1 + η ^ 4))
          (bichromaticR1 (2 * (1 + η ^ 4))) (bichromaticR2 (2 * (1 + η ^ 4)))) f x -
      (iteratedDeriv 2 f x + η * bichromaticH1 f x + η ^ 2 * bichromaticH2Paper f x))
    =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
  obtain ⟨hA, hB, hC, hD, hE⟩ := bichromatic_quad_coeff_asymp
  have hsplit : (fun η : ℝ ↦
      schrodingerOp
        (bichromaticPaperPotential1327 (2 * (1 + η ^ 4))
          (bichromaticR1 (2 * (1 + η ^ 4))) (bichromaticR2 (2 * (1 + η ^ 4)))) f x -
      (iteratedDeriv 2 f x + η * bichromaticH1 f x + η ^ 2 * bichromaticH2Paper f x)) =
      fun η ↦ (-(f x * Real.sin x ^ 2)) *
          ((1 + η ^ 4) ^ 2 * bichromaticR1 (2 * (1 + η ^ 4)) ^ 2 - Real.sqrt (3 / 2) * η ^ 2) +
        (-(f x * Real.sin x * Real.sin (2 * x))) *
          ((1 + η ^ 4) ^ 2 *
            (2 * bichromaticR1 (2 * (1 + η ^ 4)) * bichromaticR2 (2 * (1 + η ^ 4)))) +
        (-(f x * Real.sin (2 * x) ^ 2)) *
          ((1 + η ^ 4) ^ 2 * bichromaticR2 (2 * (1 + η ^ 4)) ^ 2) +
        (-(f x * Real.cos x)) *
          ((1 + η ^ 4) * bichromaticR1 (2 * (1 + η ^ 4)) - (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η) +
        (-(f x * Real.cos (2 * x))) *
          (2 * (1 + η ^ 4) * bichromaticR2 (2 * (1 + η ^ 4)) - 2 * Real.sqrt (3 / 2) * η ^ 2) := by
    ext η
    rw [schrodingerOp_apply]
    unfold bichromaticPaperPotential1327 bichromaticH1 bichromaticH2Paper
    have htrig := bichromatic_trig_identity_paper x
    linear_combination -Real.sqrt (3 / 2) * f x * η ^ 2 * htrig
  rw [hsplit]
  exact ((((hA.const_mul_left _).add (hB.const_mul_left _)).add (hC.const_mul_left _)).add
    (hD.const_mul_left _)).add (hE.const_mul_left _)

/-- Combined `O(η³)` operator asymptotic expansion for the true ground-state bichromatic
Schrödinger operator (`Φ = (β²/4)(U')² - (β/2) U''`):
`H_true f = H_0 f - η H_1 f + η² H_2^{true} f + O(η³)` as `η → 0⁺`. -/
theorem bichromaticTrueOp_asymp (f : ℝ → ℝ) (x : ℝ) :
    (fun η : ℝ ↦
      schrodingerOp
        (groundStatePotential (2 * (1 + η ^ 4))
          (fun y ↦ -(bichromaticR1 (2 * (1 + η ^ 4))) * Real.cos y -
            bichromaticR2 (2 * (1 + η ^ 4)) / 2 * Real.cos (2 * y))) f x -
      (iteratedDeriv 2 f x - η * bichromaticH1 f x + η ^ 2 * bichromaticH2True f x))
    =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
  obtain ⟨hA, hB, hC, hD, hE⟩ := bichromatic_quad_coeff_asymp
  have hsplit : (fun η : ℝ ↦
      schrodingerOp
        (groundStatePotential (2 * (1 + η ^ 4))
          (fun y ↦ -(bichromaticR1 (2 * (1 + η ^ 4))) * Real.cos y -
            bichromaticR2 (2 * (1 + η ^ 4)) / 2 * Real.cos (2 * y))) f x -
      (iteratedDeriv 2 f x - η * bichromaticH1 f x + η ^ 2 * bichromaticH2True f x)) =
      fun η ↦ (-(f x * Real.sin x ^ 2)) *
          ((1 + η ^ 4) ^ 2 * bichromaticR1 (2 * (1 + η ^ 4)) ^ 2 - Real.sqrt (3 / 2) * η ^ 2) +
        (-(f x * Real.sin x * Real.sin (2 * x))) *
          ((1 + η ^ 4) ^ 2 *
            (2 * bichromaticR1 (2 * (1 + η ^ 4)) * bichromaticR2 (2 * (1 + η ^ 4)))) +
        (-(f x * Real.sin (2 * x) ^ 2)) *
          ((1 + η ^ 4) ^ 2 * bichromaticR2 (2 * (1 + η ^ 4)) ^ 2) +
        (f x * Real.cos x) *
          ((1 + η ^ 4) * bichromaticR1 (2 * (1 + η ^ 4)) - (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * η) +
        (f x * Real.cos (2 * x)) *
          (2 * (1 + η ^ 4) * bichromaticR2 (2 * (1 + η ^ 4)) - 2 * Real.sqrt (3 / 2) * η ^ 2) := by
    ext η
    rw [schrodingerOp_apply, groundStatePotential_bichromatic]
    unfold bichromaticH1 bichromaticH2True
    have htrig := bichromatic_trig_identity_true x
    linear_combination -Real.sqrt (3 / 2) * f x * η ^ 2 * htrig
  rw [hsplit]
  exact ((((hA.const_mul_left _).add (hB.const_mul_left _)).add (hC.const_mul_left _)).add
    (hD.const_mul_left _)).add (hE.const_mul_left _)

/-- Shifted (`x ↦ x + π`) `O(η³)` operator asymptotic expansion for the true ground-state
bichromatic Schrödinger operator: the `π`-shift flips `cos x` to `-cos x` (restoring `+η H_1`)
while leaving `sin² x` and `cos(2x)` (hence `H_2^{true}`) invariant. -/
theorem bichromaticTrueOp_shift_asymp (f : ℝ → ℝ) (x : ℝ) :
    (fun η : ℝ ↦
      schrodingerOp
        (fun y ↦ groundStatePotential (2 * (1 + η ^ 4))
          (fun t ↦ -(bichromaticR1 (2 * (1 + η ^ 4))) * Real.cos t -
            bichromaticR2 (2 * (1 + η ^ 4)) / 2 * Real.cos (2 * t)) (y + π)) f x -
      (iteratedDeriv 2 f x + η * bichromaticH1 f x + η ^ 2 * bichromaticH2True f x))
    =O[𝓝[>] (0 : ℝ)] (fun η : ℝ ↦ η ^ 3) := by
  have hEq : (fun η : ℝ ↦
      schrodingerOp
        (fun y ↦ groundStatePotential (2 * (1 + η ^ 4))
          (fun t ↦ -(bichromaticR1 (2 * (1 + η ^ 4))) * Real.cos t -
            bichromaticR2 (2 * (1 + η ^ 4)) / 2 * Real.cos (2 * t)) (y + π)) f x -
      (iteratedDeriv 2 f x + η * bichromaticH1 f x + η ^ 2 * bichromaticH2True f x)) =
      fun η : ℝ ↦
        schrodingerOp
          (groundStatePotential (2 * (1 + η ^ 4))
            (fun y ↦ -(bichromaticR1 (2 * (1 + η ^ 4))) * Real.cos y -
              bichromaticR2 (2 * (1 + η ^ 4)) / 2 * Real.cos (2 * y))) (fun _ ↦ f x) (x + π) -
        (iteratedDeriv 2 (fun _ ↦ f x) (x + π) -
          η * bichromaticH1 (fun _ ↦ f x) (x + π) +
          η ^ 2 * bichromaticH2True (fun _ ↦ f x) (x + π)) := by
    ext η
    simp only [schrodingerOp_apply, bichromaticH1, bichromaticH2True, Real.cos_add_pi,
      show 2 * (x + π) = 2 * x + 2 * π by ring, Real.cos_add_two_pi]
    ring
  rw [hEq]
  exact bichromaticTrueOp_asymp (fun _ ↦ f x) (x + π)

/-! ### Rayleigh–Schrödinger eigenvalue projection wiring -/

/-- Any `C²` `2π`-periodic solution `(ψ₁, E₁)` of the first-order bichromatic
Rayleigh–Schrödinger equation around `evenMode n` (`n ≠ 0`) satisfies `E₁ = 0`. -/
theorem bichromatic_order_one_eigenvalue {n : ℕ} (hn : n ≠ 0) {E₁ : ℝ} {ψ₁ : ℝ → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₁per : Function.Periodic ψ₁ (2 * π))
    (hord1 : ∀ x,
      iteratedDeriv 2 ψ₁ x + bichromaticH1 (evenMode n) x =
        -((n : ℝ) ^ 2) * ψ₁ x + E₁ * evenMode n x) :
    E₁ = 0 := by
  have hproj := perturbation_order_one_proj (contDiff_evenMode n) (evenMode_periodic n)
    hψ₁ hψ₁per (by unfold bichromaticH1; simp only [evenMode_apply]; fun_prop)
    (iteratedDeriv_two_evenMode n) (l2Inner_evenMode_self hn) hord1
  rw [hproj, bichromatic_E1_eq_zero]

/-- The explicit first-order bichromatic solution `bichromaticPsi1 n C₁ C₂` is smooth (`C^∞`). -/
theorem contDiff_bichromaticPsi1 {k : WithTop ℕ∞} (n : ℕ) (C₁ C₂ : ℝ) :
    ContDiff ℝ k (bichromaticPsi1 n C₁ C₂) := by
  unfold bichromaticPsi1
  fun_prop

/-- The explicit first-order bichromatic solution `bichromaticPsi1 n C₁ C₂` is `2π`-periodic. -/
theorem bichromaticPsi1_periodic (n : ℕ) (C₁ C₂ : ℝ) :
    Function.Periodic (bichromaticPsi1 n C₁ C₂) (2 * π) := by
  intro x
  unfold bichromaticPsi1
  have hn2pi : (n : ℝ) * (x + 2 * π) = (n : ℝ) * x + (n : ℝ) * (2 * π) := by ring
  rw [Real.sin_add_two_pi, Real.cos_add_two_pi, hn2pi,
    Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

/-- For `n ≠ 0`, `bichromaticPsi1 n C₁ C₂` solves the first-order bichromatic
Rayleigh–Schrödinger equation around `evenMode n` with `E₁ = 0`. -/
theorem bichromaticPsi1_solves_order_one {n : ℕ} (hn : n ≠ 0) (C₁ C₂ x : ℝ) :
    iteratedDeriv 2 (bichromaticPsi1 n C₁ C₂) x + bichromaticH1 (evenMode n) x =
      -((n : ℝ) ^ 2) * bichromaticPsi1 n C₁ C₂ x := by
  have hode := bichromaticPsi1_solves_ode hn C₁ C₂ x
  unfold bichromaticH1
  rw [evenMode_apply]
  linarith

/-- Any `C²` `2π`-periodic solutions `ψ₁, ψ₂` of the first- and second-order Rayleigh–Schrödinger
equations for `bichromaticH1` and `bichromaticH2Paper` around `evenMode n` (`n ≠ 0`) satisfy
`E₁ = 0` and `E₂ = -36^{1/4} / 12 - (3/2) √(3/2)` if `n = 1` or
`E₂ = -(1/2) √(3/2) (1 / (4 n² - 1) + 1)` if `n ≠ 1`. -/
theorem bichromatic_order_two_eigenvalue_paper {n : ℕ} (hn : n ≠ 0)
    {E₁ E₂ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₁per : Function.Periodic ψ₁ (2 * π))
    (hψ₂ : ContDiff ℝ 2 ψ₂) (hψ₂per : Function.Periodic ψ₂ (2 * π))
    (hord1 : ∀ x,
      iteratedDeriv 2 ψ₁ x + bichromaticH1 (evenMode n) x =
        -((n : ℝ) ^ 2) * ψ₁ x + E₁ * evenMode n x)
    (hord2 : ∀ x,
      iteratedDeriv 2 ψ₂ x + bichromaticH1 ψ₁ x + bichromaticH2Paper (evenMode n) x =
        -((n : ℝ) ^ 2) * ψ₂ x + E₁ * ψ₁ x + E₂ * evenMode n x) :
    E₁ = 0 ∧
      E₂ = if n = 1 then -((36 : ℝ) ^ (1 / 4 : ℝ) / 12) - (3 / 2) * Real.sqrt (3 / 2)
        else -(1 / 2) * Real.sqrt (3 / 2) * (1 / (4 * (n : ℝ) ^ 2 - 1) + 1) := by
  have hE1 : E₁ = 0 := bichromatic_order_one_eigenvalue hn hψ₁ hψ₁per hord1
  refine ⟨hE1, ?_⟩
  have hord1' : ∀ x,
      iteratedDeriv 2 ψ₁ x + (-((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) * Real.cos x) * evenMode n x =
        -((n : ℝ) ^ 2) * ψ₁ x := fun x ↦ by
    have h := hord1 x
    unfold bichromaticH1 at h
    rw [hE1] at h
    linarith
  have hord2' : ∀ x,
      iteratedDeriv 2 ψ₂ x + bichromaticH1 ψ₁ x + bichromaticH2Paper (evenMode n) x =
        -((n : ℝ) ^ 2) * ψ₂ x + E₂ * evenMode n x := fun x ↦ by
    have h := hord2 x
    rw [hE1] at h
    linarith
  have hφ₁_ord1' : ∀ x,
      iteratedDeriv 2 (bichromaticPsi1 n 0 0) x +
          (-((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) * Real.cos x) * evenMode n x =
        -((n : ℝ) ^ 2) * bichromaticPsi1 n 0 0 x := fun x ↦ by
    simpa [bichromaticH1] using bichromaticPsi1_solves_order_one hn 0 0 x
  have hH1_cont : Continuous (fun x ↦ bichromaticH1 ψ₁ x) := by
    unfold bichromaticH1
    exact Continuous.mul (by fun_prop) hψ₁.continuous
  have hH1_φcont : Continuous (fun x ↦ bichromaticH1 (bichromaticPsi1 n 0 0) x) := by
    unfold bichromaticH1
    exact Continuous.mul (by fun_prop) (contDiff_bichromaticPsi1 (k := 0) n 0 0).continuous
  have hH2_cont : Continuous (fun x ↦ bichromaticH2Paper (evenMode n) x) := by
    unfold bichromaticH2Paper; simp only [evenMode_apply]; fun_prop
  have hE2_proj : E₂ = l2Inner (evenMode n)
      (fun x ↦ bichromaticH1 ψ₁ x + bichromaticH2Paper (evenMode n) x) :=
    perturbation_order_two_proj (contDiff_evenMode n) (evenMode_periodic n)
      hψ₂ hψ₂per hH1_cont hH2_cont
      (iteratedDeriv_two_evenMode n) (l2Inner_evenMode_self hn) hord2'
  have hH1_eq : l2Inner (evenMode n) (bichromaticH1 ψ₁) =
      l2Inner (evenMode n) (bichromaticH1 (bichromaticPsi1 n 0 0)) :=
    l2Inner_mul_perturbation_order_one_eq hψ₁ hψ₁per
      (contDiff_bichromaticPsi1 n 0 0) (bichromaticPsi1_periodic n 0 0) hord1' hφ₁_ord1'
  rw [hE2_proj,
    l2Inner_add_right (continuous_evenMode n) hH1_cont hH2_cont,
    hH1_eq,
    ← l2Inner_add_right (continuous_evenMode n) hH1_φcont hH2_cont]
  by_cases hn1 : n = 1
  · subst hn1
    simp only [↓reduceIte]
    exact bichromatic_E2_paper_one 0 0
  · simp only [hn1, ↓reduceIte]
    exact bichromatic_E2_paper_ne_one hn hn1 0 0

/-- Any `C²` `2π`-periodic solutions `ψ₁, ψ₂` of the first- and second-order Rayleigh–Schrödinger
equations for `bichromaticH1` and the sign-corrected operator `bichromaticH2True` around
`evenMode n` (`n ≠ 0`) satisfy `E₁ = 0` and `E₂ = (1/3) √(3/2)` if `n = 1` or
`E₂ = -(1/2) √(3/2) (1 / (4 n² - 1) + 1)` if `n ≠ 1`. -/
theorem bichromatic_order_two_eigenvalue_true {n : ℕ} (hn : n ≠ 0)
    {E₁ E₂ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₁per : Function.Periodic ψ₁ (2 * π))
    (hψ₂ : ContDiff ℝ 2 ψ₂) (hψ₂per : Function.Periodic ψ₂ (2 * π))
    (hord1 : ∀ x,
      iteratedDeriv 2 ψ₁ x + bichromaticH1 (evenMode n) x =
        -((n : ℝ) ^ 2) * ψ₁ x + E₁ * evenMode n x)
    (hord2 : ∀ x,
      iteratedDeriv 2 ψ₂ x + bichromaticH1 ψ₁ x + bichromaticH2True (evenMode n) x =
        -((n : ℝ) ^ 2) * ψ₂ x + E₁ * ψ₁ x + E₂ * evenMode n x) :
    E₁ = 0 ∧
      E₂ = if n = 1 then (1 / 3 : ℝ) * Real.sqrt (3 / 2)
        else -(1 / 2) * Real.sqrt (3 / 2) * (1 / (4 * (n : ℝ) ^ 2 - 1) + 1) := by
  have hE1 : E₁ = 0 := bichromatic_order_one_eigenvalue hn hψ₁ hψ₁per hord1
  refine ⟨hE1, ?_⟩
  have hord1' : ∀ x,
      iteratedDeriv 2 ψ₁ x + (-((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) * Real.cos x) * evenMode n x =
        -((n : ℝ) ^ 2) * ψ₁ x := fun x ↦ by
    have h := hord1 x
    unfold bichromaticH1 at h
    rw [hE1] at h
    linarith
  have hord2' : ∀ x,
      iteratedDeriv 2 ψ₂ x + bichromaticH1 ψ₁ x + bichromaticH2True (evenMode n) x =
        -((n : ℝ) ^ 2) * ψ₂ x + E₂ * evenMode n x := fun x ↦ by
    have h := hord2 x
    rw [hE1] at h
    linarith
  have hφ₁_ord1' : ∀ x,
      iteratedDeriv 2 (bichromaticPsi1 n 0 0) x +
          (-((3 / 2 : ℝ) ^ (1 / 4 : ℝ)) * Real.cos x) * evenMode n x =
        -((n : ℝ) ^ 2) * bichromaticPsi1 n 0 0 x := fun x ↦ by
    simpa [bichromaticH1] using bichromaticPsi1_solves_order_one hn 0 0 x
  have hH1_cont : Continuous (fun x ↦ bichromaticH1 ψ₁ x) := by
    unfold bichromaticH1
    exact Continuous.mul (by fun_prop) hψ₁.continuous
  have hH1_φcont : Continuous (fun x ↦ bichromaticH1 (bichromaticPsi1 n 0 0) x) := by
    unfold bichromaticH1
    exact Continuous.mul (by fun_prop) (contDiff_bichromaticPsi1 (k := 0) n 0 0).continuous
  have hH2_cont : Continuous (fun x ↦ bichromaticH2True (evenMode n) x) := by
    unfold bichromaticH2True; simp only [evenMode_apply]; fun_prop
  have hE2_proj : E₂ = l2Inner (evenMode n)
      (fun x ↦ bichromaticH1 ψ₁ x + bichromaticH2True (evenMode n) x) :=
    perturbation_order_two_proj (contDiff_evenMode n) (evenMode_periodic n)
      hψ₂ hψ₂per hH1_cont hH2_cont
      (iteratedDeriv_two_evenMode n) (l2Inner_evenMode_self hn) hord2'
  have hH1_eq : l2Inner (evenMode n) (bichromaticH1 ψ₁) =
      l2Inner (evenMode n) (bichromaticH1 (bichromaticPsi1 n 0 0)) :=
    l2Inner_mul_perturbation_order_one_eq hψ₁ hψ₁per
      (contDiff_bichromaticPsi1 n 0 0) (bichromaticPsi1_periodic n 0 0) hord1' hφ₁_ord1'
  rw [hE2_proj,
    l2Inner_add_right (continuous_evenMode n) hH1_cont hH2_cont,
    hH1_eq,
    ← l2Inner_add_right (continuous_evenMode n) hH1_φcont hH2_cont,
    bichromatic_E2_true hn 0 0]

end Papers.arxiv_2406_04884
