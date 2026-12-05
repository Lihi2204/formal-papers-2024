module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Chen and Honghu Liu,
   "Minimum Reduced-Order Models via Causal Inference", arXiv:2407.00271 (v2),
   https://arxiv.org/abs/2407.00271v2.
   Original paper copyright (c) 2024 Nan Chen and Honghu Liu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2407_00271.KSEOperators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Triple-Product Coefficients of the 1D KSE Fourier Basis

This module computes the exact `L²([0, L])` Galerkin triple-product interaction coefficients of
the quadratic advection nonlinearity `B(u, v) = -γ u v_x` and its symmetrization
`B_sym(u, v) = (B(u, v) + B(v, u)) / 2` in the Fourier sine/cosine eigenbasis `e_n^ℓ`:

1. Raw (`Dynamics.KSE.kseTripleCoeff`) and symmetrized (`Dynamics.KSE.kseTripleCoeffSym`)
   triple-product coefficients and their symmetry / averaging relation.
2. Exact parity-vanishing laws (`kseTripleCoeff_000`, `kseTripleCoeff_011`, `kseTripleCoeff_101`,
   `kseTripleCoeff_110`) and nonvanishing raw wavenumber formulas (`kseTripleCoeff_010`,
   `kseTripleCoeff_100`, `kseTripleCoeff_001`, `kseTripleCoeff_111`).
3. Closed-form symmetrized formulas (`kseTripleCoeffSym_010`, `kseTripleCoeffSym_100`,
   `kseTripleCoeffSym_diag`) matching the resonant sum/difference wavenumber selection rules,
   together with concrete counterexamples showing that the unsymmetrized operator `B` differs
   from the symmetrized formulas (`kseTripleCoeff_010_ne_100_swap`,
   `kseTripleCoeff_010_ne_sparse2_formula`, `kseTripleCoeff_010_ne_sparse2_sum_formula`,
   `kseTripleCoeff_001_ne_sparse3_formula`).

## Main declarations

- `Dynamics.KSE.kseTripleCoeff`, `Dynamics.KSE.kseTripleCoeffSym`,
  `Dynamics.KSE.kseTripleCoeffSym_eq`, `Dynamics.KSE.kseTripleCoeffSym_comm`.
- `Dynamics.KSE.kseTripleCoeff_000`, `Dynamics.KSE.kseTripleCoeff_011`,
  `Dynamics.KSE.kseTripleCoeff_101`, `Dynamics.KSE.kseTripleCoeff_110`,
  `Dynamics.KSE.kseTripleCoeff_010`, `Dynamics.KSE.kseTripleCoeff_100`,
  `Dynamics.KSE.kseTripleCoeff_001`, `Dynamics.KSE.kseTripleCoeff_111`.
- `Dynamics.KSE.kseTripleCoeffSym_010`, `Dynamics.KSE.kseTripleCoeffSym_100`,
  `Dynamics.KSE.kseTripleCoeffSym_diag`.
- `Dynamics.KSE.kseTripleCoeff_010_ne_100_swap`,
  `Dynamics.KSE.kseTripleCoeff_010_ne_sparse2_formula`,
  `Dynamics.KSE.kseTripleCoeff_010_ne_sparse2_sum_formula`,
  `Dynamics.KSE.kseTripleCoeff_001_ne_sparse3_formula`.

## Source correspondence

Formalizes Section 3.1.1 (`Sec_Galerkin_eigen`) of Nan Chen and Honghu Liu, "Minimum
Reduced-Order Models via Causal Inference", `arXiv:2407.00271v2`: equations `Sparse1`, `Sparse2`,
and `Sparse3`.

## Formalization Notes

In `arXiv:2407.00271v2`, equations `Sparse2` and `Sparse3` list the symmetrized quadratic
interaction coefficients `⟨B_sym(e_p^{ℓ₁}, e_q^{ℓ₂}), e_n^ℓ⟩` while writing them with the
unsymmetrized bilinear operator `B(u, v) = -γ u v_x`. For the unsymmetrized operator `B`,
`⟨B(e_1^0, e_2^1), e_1^0⟩ ≠ ⟨B(e_2^1, e_1^0), e_1^0⟩` (`kseTripleCoeff_010_ne_100_swap`), and
the raw coefficients differ from the printed expressions (`kseTripleCoeff_010_ne_sparse2_formula`,
`kseTripleCoeff_010_ne_sparse2_sum_formula`, `kseTripleCoeff_001_ne_sparse3_formula`). The sharp
formulas hold verbatim for `kseTripleCoeffSym` (`kseTripleCoeffSym_010`, `kseTripleCoeffSym_100`,
`kseTripleCoeffSym_diag`).
-/

@[expose] public section

namespace Dynamics.KSE

/-- Raw nonlinear triple-product interaction coefficient `⟨B(e_m^{ℓ₁}, e_k^{ℓ₂}), e_n^ℓ⟩`. -/
noncomputable def kseTripleCoeff (p : KSEParams) (ℓ₁ ℓ₂ ℓ : Fin 2) (m k n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..p.L,
    kseQuadB p.γ (kseMode p.L m ℓ₁) (kseMode p.L k ℓ₂) x * kseMode p.L n ℓ x

/-- Definitional unfolding of `kseTripleCoeff`. -/
theorem kseTripleCoeff_def (p : KSEParams) (ℓ₁ ℓ₂ ℓ : Fin 2) (m k n : ℕ) :
    kseTripleCoeff p ℓ₁ ℓ₂ ℓ m k n =
      ∫ x in (0 : ℝ)..p.L,
        kseQuadB p.γ (kseMode p.L m ℓ₁) (kseMode p.L k ℓ₂) x * kseMode p.L n ℓ x := rfl

/-- Symmetrized nonlinear triple-product coefficient `⟨B_sym(e_m^{ℓ₁}, e_k^{ℓ₂}), e_n^ℓ⟩`. -/
noncomputable def kseTripleCoeffSym (p : KSEParams) (ℓ₁ ℓ₂ ℓ : Fin 2) (m k n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..p.L,
    kseQuadBSym p.γ (kseMode p.L m ℓ₁) (kseMode p.L k ℓ₂) x * kseMode p.L n ℓ x

/-- Definitional unfolding of `kseTripleCoeffSym`. -/
theorem kseTripleCoeffSym_def (p : KSEParams) (ℓ₁ ℓ₂ ℓ : Fin 2) (m k n : ℕ) :
    kseTripleCoeffSym p ℓ₁ ℓ₂ ℓ m k n =
      ∫ x in (0 : ℝ)..p.L,
        kseQuadBSym p.γ (kseMode p.L m ℓ₁) (kseMode p.L k ℓ₂) x * kseMode p.L n ℓ x := rfl

/-- Unfolding `kseTripleCoeffSym` as the average of `kseTripleCoeff` and its swapped pair. -/
theorem kseTripleCoeffSym_eq (p : KSEParams) (ℓ₁ ℓ₂ ℓ : Fin 2) (m k n : ℕ) :
    kseTripleCoeffSym p ℓ₁ ℓ₂ ℓ m k n =
      (kseTripleCoeff p ℓ₁ ℓ₂ ℓ m k n + kseTripleCoeff p ℓ₂ ℓ₁ ℓ k m n) / 2 := by
  simp only [kseTripleCoeffSym_def, kseTripleCoeff_def, kseQuadBSym_def]
  have h1 : Continuous (fun x ↦
      kseQuadB p.γ (kseMode p.L m ℓ₁) (kseMode p.L k ℓ₂) x * kseMode p.L n ℓ x) := by
    have hc1 := (contDiff_kseMode p.L m ℓ₁).continuous
    have hc2 : Continuous (deriv (kseMode p.L k ℓ₂)) :=
      ((contDiff_kseMode p.L k ℓ₂).of_le le_top |>.iterate_deriv' 1 1).continuous
    have hc3 := (contDiff_kseMode p.L n ℓ).continuous
    simp only [kseQuadB_def]
    fun_prop
  have h2 : Continuous (fun x ↦
      kseQuadB p.γ (kseMode p.L k ℓ₂) (kseMode p.L m ℓ₁) x * kseMode p.L n ℓ x) := by
    have hc1 := (contDiff_kseMode p.L k ℓ₂).continuous
    have hc2 : Continuous (deriv (kseMode p.L m ℓ₁)) :=
      ((contDiff_kseMode p.L m ℓ₁).of_le le_top |>.iterate_deriv' 1 1).continuous
    have hc3 := (contDiff_kseMode p.L n ℓ).continuous
    simp only [kseQuadB_def]
    fun_prop
  have hrew : (fun x ↦ (kseQuadB p.γ (kseMode p.L m ℓ₁) (kseMode p.L k ℓ₂) x +
      kseQuadB p.γ (kseMode p.L k ℓ₂) (kseMode p.L m ℓ₁) x) / 2 * kseMode p.L n ℓ x) =
      fun x ↦ (1 / 2 : ℝ) *
        (kseQuadB p.γ (kseMode p.L m ℓ₁) (kseMode p.L k ℓ₂) x * kseMode p.L n ℓ x +
          kseQuadB p.γ (kseMode p.L k ℓ₂) (kseMode p.L m ℓ₁) x * kseMode p.L n ℓ x) := by
    ext x; ring
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  ring

/-- Symmetry of `kseTripleCoeffSym` in its first two mode arguments. -/
theorem kseTripleCoeffSym_comm (p : KSEParams) (ℓ₁ ℓ₂ ℓ : Fin 2) (m k n : ℕ) :
    kseTripleCoeffSym p ℓ₁ ℓ₂ ℓ m k n = kseTripleCoeffSym p ℓ₂ ℓ₁ ℓ k m n := by
  rw [kseTripleCoeffSym_eq, kseTripleCoeffSym_eq, add_comm]

private lemma kse_prefactor_eq (p : KSEParams) (k : ℕ) :
    p.γ * (2 * Real.pi * k / p.L) * (Real.sqrt (2 / p.L)) ^ 3 * (p.L / 4) =
      2 * (k : ℝ) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2))) := by
  have hL : 0 < p.L := p.hL
  have hL0 : p.L ≠ 0 := hL.ne'
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqL : (Real.sqrt p.L) ^ 2 = p.L := Real.sq_sqrt hL.le
  have hsqrt_div : Real.sqrt (2 / p.L) = Real.sqrt 2 / Real.sqrt p.L :=
    Real.sqrt_div (by norm_num) p.L
  have hrpow : p.L ^ ((3 : ℝ) / 2) = p.L * Real.sqrt p.L := by
    have h32 : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [h32, Real.rpow_add hL, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hsqrt_div, hrpow]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsL : Real.sqrt p.L ≠ 0 := by positivity
  have hpow4 : (Real.sqrt 2) ^ 4 = 4 := by
    calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [hsq2]
      _ = 4 := by norm_num
  field_simp
  calc p.γ * (k : ℝ) * p.L * (Real.sqrt 2) ^ 4
      = p.γ * (k : ℝ) * p.L * 4 := by rw [hpow4]
    _ = p.γ * (k : ℝ) * (Real.sqrt p.L) ^ 2 * 4 := by rw [hsqL]

/-- Positivity of the geometric-physical scaling factor `γ π / (√2 L^{3/2})`. -/
theorem kse_scale_pos (p : KSEParams) :
    0 < p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)) := by
  have hγ : 0 < p.γ := p.hγ
  have hL : 0 < p.L := p.hL
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma integral_four_sin_zero {L : ℝ} (hL : L ≠ 0) (c₁ c₂ c₃ c₄ : ℝ)
    (r₁ r₂ r₃ r₄ : ℤ) :
    ∫ x in (0 : ℝ)..L,
      (c₁ * Real.sin (2 * Real.pi * (r₁ : ℝ) * x / L) +
        c₂ * Real.sin (2 * Real.pi * (r₂ : ℝ) * x / L) +
        c₃ * Real.sin (2 * Real.pi * (r₃ : ℝ) * x / L) +
        c₄ * Real.sin (2 * Real.pi * (r₄ : ℝ) * x / L)) = 0 := by
  have hi : ∀ (c : ℝ) (r : ℤ),
      IntervalIntegrable (fun x ↦ c * Real.sin (2 * Real.pi * (r : ℝ) * x / L))
        MeasureTheory.volume 0 L :=
    fun c r ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hi c₁ r₁).add (hi c₂ r₂) |>.add (hi c₃ r₃)) (hi c₄ r₄),
    intervalIntegral.integral_add ((hi c₁ r₁).add (hi c₂ r₂)) (hi c₃ r₃),
    intervalIntegral.integral_add (hi c₁ r₁) (hi c₂ r₂)]
  simp only [intervalIntegral.integral_const_mul, integral_sin_two_pi_int hL]
  ring

private lemma integral_four_cos {L : ℝ} (hL : L ≠ 0) (c₁ c₂ c₃ c₄ : ℝ)
    (r₁ r₂ r₃ r₄ : ℤ) :
    ∫ x in (0 : ℝ)..L,
      (c₁ * Real.cos (2 * Real.pi * (r₁ : ℝ) * x / L) +
        c₂ * Real.cos (2 * Real.pi * (r₂ : ℝ) * x / L) +
        c₃ * Real.cos (2 * Real.pi * (r₃ : ℝ) * x / L) +
        c₄ * Real.cos (2 * Real.pi * (r₄ : ℝ) * x / L)) =
      L * ((if r₁ = 0 then c₁ else 0) + (if r₂ = 0 then c₂ else 0) +
        (if r₃ = 0 then c₃ else 0) + (if r₄ = 0 then c₄ else 0)) := by
  have hi : ∀ (c : ℝ) (r : ℤ),
      IntervalIntegrable (fun x ↦ c * Real.cos (2 * Real.pi * (r : ℝ) * x / L))
        MeasureTheory.volume 0 L :=
    fun c r ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hi c₁ r₁).add (hi c₂ r₂) |>.add (hi c₃ r₃)) (hi c₄ r₄),
    intervalIntegral.integral_add ((hi c₁ r₁).add (hi c₂ r₂)) (hi c₃ r₃),
    intervalIntegral.integral_add (hi c₁ r₁) (hi c₂ r₂)]
  simp only [intervalIntegral.integral_const_mul, integral_cos_two_pi_int hL]
  split_ifs <;> ring

private lemma trig_angle_split (L x : ℝ) (m k n : ℕ) :
    2 * Real.pi * ((m : ℤ) + k + n : ℤ) * x / L =
      2 * Real.pi * m * x / L + 2 * Real.pi * k * x / L + 2 * Real.pi * n * x / L ∧
    2 * Real.pi * ((m : ℤ) + k - n : ℤ) * x / L =
      2 * Real.pi * m * x / L + 2 * Real.pi * k * x / L - 2 * Real.pi * n * x / L ∧
    2 * Real.pi * ((m : ℤ) - k + n : ℤ) * x / L =
      2 * Real.pi * m * x / L - 2 * Real.pi * k * x / L + 2 * Real.pi * n * x / L ∧
    2 * Real.pi * ((m : ℤ) - k - n : ℤ) * x / L =
      2 * Real.pi * m * x / L - 2 * Real.pi * k * x / L - 2 * Real.pi * n * x / L := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · push_cast; ring

private lemma trig_triple_sin_zero {L : ℝ} (hL : L ≠ 0) (m k n : ℕ) (a b c : ℝ) :
    ∫ x in (0 : ℝ)..L,
      a * Real.cos (2 * Real.pi * m * x / L) *
        (b * Real.sin (2 * Real.pi * k * x / L)) *
        (c * Real.cos (2 * Real.pi * n * x / L)) = 0 := by
  have hrew : (fun x ↦ a * Real.cos (2 * Real.pi * m * x / L) *
      (b * Real.sin (2 * Real.pi * k * x / L)) * (c * Real.cos (2 * Real.pi * n * x / L))) =
      fun x ↦ (a * b * c / 4) *
        (1 * Real.sin (2 * Real.pi * ((m : ℤ) + k + n : ℤ) * x / L) +
          1 * Real.sin (2 * Real.pi * ((m : ℤ) + k - n : ℤ) * x / L) +
          (-1) * Real.sin (2 * Real.pi * ((m : ℤ) - k + n : ℤ) * x / L) +
          (-1) * Real.sin (2 * Real.pi * ((m : ℤ) - k - n : ℤ) * x / L)) := by
    ext x
    obtain ⟨h1, h2, h3, h4⟩ := trig_angle_split L x m k n
    rw [h1, h2, h3, h4]
    simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_four_sin_zero hL, mul_zero]

private lemma trig_triple_sin_sin_sin_zero {L : ℝ} (hL : L ≠ 0) (m k n : ℕ) (a b c : ℝ) :
    ∫ x in (0 : ℝ)..L,
      a * Real.sin (2 * Real.pi * m * x / L) *
        (b * Real.sin (2 * Real.pi * k * x / L)) *
        (c * Real.sin (2 * Real.pi * n * x / L)) = 0 := by
  have hrew : (fun x ↦ a * Real.sin (2 * Real.pi * m * x / L) *
      (b * Real.sin (2 * Real.pi * k * x / L)) * (c * Real.sin (2 * Real.pi * n * x / L))) =
      fun x ↦ (a * b * c / 4) *
        ((-1) * Real.sin (2 * Real.pi * ((m : ℤ) + k + n : ℤ) * x / L) +
          1 * Real.sin (2 * Real.pi * ((m : ℤ) + k - n : ℤ) * x / L) +
          1 * Real.sin (2 * Real.pi * ((m : ℤ) - k + n : ℤ) * x / L) +
          (-1) * Real.sin (2 * Real.pi * ((m : ℤ) - k - n : ℤ) * x / L)) := by
    ext x
    obtain ⟨h1, h2, h3, h4⟩ := trig_angle_split L x m k n
    rw [h1, h2, h3, h4]
    simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_four_sin_zero hL, mul_zero]

private lemma integral_cos_cos_cos {L : ℝ} (hL : L ≠ 0) {m k n : ℕ}
    (hm : m ≠ 0) (hk : k ≠ 0) (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..L,
      Real.cos (2 * Real.pi * m * x / L) * Real.cos (2 * Real.pi * k * x / L) *
        Real.cos (2 * Real.pi * n * x / L) =
      if n = m + k ∨ m = k + n ∨ k = m + n then L / 4 else 0 := by
  have hrew : (fun x ↦ Real.cos (2 * Real.pi * m * x / L) * Real.cos (2 * Real.pi * k * x / L) *
      Real.cos (2 * Real.pi * n * x / L)) =
      fun x ↦ (1 / 4 : ℝ) *
        (1 * Real.cos (2 * Real.pi * ((m : ℤ) + k + n : ℤ) * x / L) +
          1 * Real.cos (2 * Real.pi * ((m : ℤ) + k - n : ℤ) * x / L) +
          1 * Real.cos (2 * Real.pi * ((m : ℤ) - k + n : ℤ) * x / L) +
          1 * Real.cos (2 * Real.pi * ((m : ℤ) - k - n : ℤ) * x / L)) := by
    ext x
    obtain ⟨h1, h2, h3, h4⟩ := trig_angle_split L x m k n
    rw [h1, h2, h3, h4]
    simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_four_cos hL]
  have h1 : ((m : ℤ) + k + n : ℤ) ≠ 0 := by omega
  have h2 : (((m : ℤ) + k - n : ℤ) = 0) ↔ n = m + k := by omega
  have h3 : (((m : ℤ) - k + n : ℤ) = 0) ↔ k = m + n := by omega
  have h4 : (((m : ℤ) - k - n : ℤ) = 0) ↔ m = k + n := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4]
  by_cases hA : n = m + k
  · have hB : ¬ k = m + n := by omega
    have hC : ¬ m = k + n := by omega
    rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hC, ite_eq_left (Or.inl hA)]
    ring
  · by_cases hB : k = m + n
    · have hC : ¬ m = k + n := by omega
      rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right hC, ite_eq_left (Or.inr (Or.inr hB))]
      ring
    · by_cases hC : m = k + n
      · rw [ite_eq_right hA, ite_eq_right hB, ite_eq_left hC, ite_eq_left (Or.inr (Or.inl hC))]
        ring
      · have hno : ¬ (n = m + k ∨ m = k + n ∨ k = m + n) := by tauto
        rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_right hno]
        ring

private lemma integral_sin_sin_cos {L : ℝ} (hL : L ≠ 0) {m k n : ℕ}
    (hm : m ≠ 0) (hk : k ≠ 0) (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..L,
      Real.sin (2 * Real.pi * m * x / L) * Real.sin (2 * Real.pi * k * x / L) *
        Real.cos (2 * Real.pi * n * x / L) =
      if n = m + k then -(L / 4)
      else if m = k + n ∨ k = m + n then L / 4
      else 0 := by
  have hrew : (fun x ↦ Real.sin (2 * Real.pi * m * x / L) * Real.sin (2 * Real.pi * k * x / L) *
      Real.cos (2 * Real.pi * n * x / L)) =
      fun x ↦ (1 / 4 : ℝ) *
        ((-1) * Real.cos (2 * Real.pi * ((m : ℤ) + k + n : ℤ) * x / L) +
          (-1) * Real.cos (2 * Real.pi * ((m : ℤ) + k - n : ℤ) * x / L) +
          1 * Real.cos (2 * Real.pi * ((m : ℤ) - k + n : ℤ) * x / L) +
          1 * Real.cos (2 * Real.pi * ((m : ℤ) - k - n : ℤ) * x / L)) := by
    ext x
    obtain ⟨h1, h2, h3, h4⟩ := trig_angle_split L x m k n
    rw [h1, h2, h3, h4]
    simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_four_cos hL]
  have h1 : ((m : ℤ) + k + n : ℤ) ≠ 0 := by omega
  have h2 : (((m : ℤ) + k - n : ℤ) = 0) ↔ n = m + k := by omega
  have h3 : (((m : ℤ) - k + n : ℤ) = 0) ↔ k = m + n := by omega
  have h4 : (((m : ℤ) - k - n : ℤ) = 0) ↔ m = k + n := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4]
  by_cases hA : n = m + k
  · have hB : ¬ k = m + n := by omega
    have hC : ¬ m = k + n := by omega
    rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hC, ite_eq_left hA]
    ring
  · by_cases hB : k = m + n
    · have hC : ¬ m = k + n := by omega
      rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right hC, ite_eq_right hA,
        ite_eq_left (Or.inr hB)]
      ring
    · by_cases hC : m = k + n
      · rw [ite_eq_right hA, ite_eq_right hB, ite_eq_left hC, ite_eq_right hA,
          ite_eq_left (Or.inl hC)]
        ring
      · have hno : ¬ (m = k + n ∨ k = m + n) := by tauto
        rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_right hA, ite_eq_right hno]
        ring

/-- Parity vanishing `⟨B(e_m^0, e_k^0), e_n^0⟩ = 0` for all `m, k, n`. -/
theorem kseTripleCoeff_000 (p : KSEParams) (m k n : ℕ) :
    kseTripleCoeff p 0 0 0 m k n = 0 := by
  simp only [kseTripleCoeff_def, kseQuadB_def, deriv_kseMode_zero, kseMode_zero_apply,
    kseMode_one_apply]
  have h := trig_triple_sin_zero p.hL.ne' m k n
    (-p.γ * Real.sqrt (2 / p.L)) (-(2 * Real.pi * k / p.L) * Real.sqrt (2 / p.L))
    (Real.sqrt (2 / p.L))
  convert h using 2
  ext x; ring

/-- Parity vanishing `⟨B(e_m^0, e_k^1), e_n^1⟩ = 0` for all `m, k, n`. -/
theorem kseTripleCoeff_011 (p : KSEParams) (m k n : ℕ) :
    kseTripleCoeff p 0 1 1 m k n = 0 := by
  simp only [kseTripleCoeff_def, kseQuadB_def, deriv_kseMode_one, kseMode_zero_apply,
    kseMode_one_apply]
  have h := trig_triple_sin_zero p.hL.ne' m n k
    (-p.γ * Real.sqrt (2 / p.L)) (Real.sqrt (2 / p.L))
    ((2 * Real.pi * k / p.L) * Real.sqrt (2 / p.L))
  convert h using 2
  ext x; ring

/-- Parity vanishing `⟨B(e_m^1, e_k^0), e_n^1⟩ = 0` for all `m, k, n`. -/
theorem kseTripleCoeff_101 (p : KSEParams) (m k n : ℕ) :
    kseTripleCoeff p 1 0 1 m k n = 0 := by
  simp only [kseTripleCoeff_def, kseQuadB_def, deriv_kseMode_zero, kseMode_one_apply]
  have h := trig_triple_sin_sin_sin_zero p.hL.ne' m k n
    (-p.γ * Real.sqrt (2 / p.L)) (-(2 * Real.pi * k / p.L) * Real.sqrt (2 / p.L))
    (Real.sqrt (2 / p.L))
  convert h using 2
  ext x; ring

/-- Parity vanishing `⟨B(e_m^1, e_k^1), e_n^0⟩ = 0` for all `m, k, n`. -/
theorem kseTripleCoeff_110 (p : KSEParams) (m k n : ℕ) :
    kseTripleCoeff p 1 1 0 m k n = 0 := by
  simp only [kseTripleCoeff_def, kseQuadB_def, deriv_kseMode_one, kseMode_zero_apply,
    kseMode_one_apply]
  have h := trig_triple_sin_zero p.hL.ne' k m n
    ((2 * Real.pi * k / p.L) * Real.sqrt (2 / p.L)) (-p.γ * Real.sqrt (2 / p.L))
    (Real.sqrt (2 / p.L))
  convert h using 2
  ext x; ring

/-- Exact raw triple-product coefficient `⟨B(e_m^0, e_k^1), e_n^0⟩` for positive wavenumbers. -/
theorem kseTripleCoeff_010 (p : KSEParams) {m k n : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (hn : n ≠ 0) :
    kseTripleCoeff p 0 1 0 m k n =
      if n = m + k ∨ m = k + n ∨ k = m + n then
        -(2 * (k : ℝ)) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else 0 := by
  simp only [kseTripleCoeff_def, kseQuadB_def, deriv_kseMode_one, kseMode_zero_apply]
  have hrew : (fun x ↦ -p.γ * (Real.sqrt (2 / p.L) * Real.cos (2 * Real.pi * m * x / p.L)) *
      ((2 * Real.pi * k / p.L) * (Real.sqrt (2 / p.L) * Real.cos (2 * Real.pi * k * x / p.L))) *
      (Real.sqrt (2 / p.L) * Real.cos (2 * Real.pi * n * x / p.L))) =
      fun x ↦ (-(p.γ * (2 * Real.pi * k / p.L) * (Real.sqrt (2 / p.L)) ^ 3)) *
        (Real.cos (2 * Real.pi * m * x / p.L) * Real.cos (2 * Real.pi * k * x / p.L) *
          Real.cos (2 * Real.pi * n * x / p.L)) := by
    ext x; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_cos_cos_cos p.hL.ne' hm hk hn]
  have hpre := kse_prefactor_eq p k
  split_ifs
  · linarith
  · ring

/-- Exact raw triple-product coefficient `⟨B(e_m^1, e_k^0), e_n^0⟩` for positive wavenumbers. -/
theorem kseTripleCoeff_100 (p : KSEParams) {m k n : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (hn : n ≠ 0) :
    kseTripleCoeff p 1 0 0 m k n =
      if n = m + k then
        -(2 * (k : ℝ)) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else if m = k + n ∨ k = m + n then
        2 * (k : ℝ) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else 0 := by
  simp only [kseTripleCoeff_def, kseQuadB_def, deriv_kseMode_zero, kseMode_zero_apply,
    kseMode_one_apply]
  have hrew : (fun x ↦ -p.γ * (Real.sqrt (2 / p.L) * Real.sin (2 * Real.pi * m * x / p.L)) *
      (-(2 * Real.pi * k / p.L) * (Real.sqrt (2 / p.L) * Real.sin (2 * Real.pi * k * x / p.L))) *
      (Real.sqrt (2 / p.L) * Real.cos (2 * Real.pi * n * x / p.L))) =
      fun x ↦ (p.γ * (2 * Real.pi * k / p.L) * (Real.sqrt (2 / p.L)) ^ 3) *
        (Real.sin (2 * Real.pi * m * x / p.L) * Real.sin (2 * Real.pi * k * x / p.L) *
          Real.cos (2 * Real.pi * n * x / p.L)) := by
    ext x; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_sin_sin_cos p.hL.ne' hm hk hn]
  have hpre := kse_prefactor_eq p k
  split_ifs
  · linarith
  · linarith
  · ring

/-- Exact raw triple-product coefficient `⟨B(e_m^0, e_k^0), e_n^1⟩` for positive wavenumbers. -/
theorem kseTripleCoeff_001 (p : KSEParams) {m k n : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (hn : n ≠ 0) :
    kseTripleCoeff p 0 0 1 m k n =
      if n = m + k ∨ k = m + n then
        2 * (k : ℝ) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else if m = k + n then
        -(2 * (k : ℝ)) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else 0 := by
  simp only [kseTripleCoeff_def, kseQuadB_def, deriv_kseMode_zero, kseMode_zero_apply,
    kseMode_one_apply]
  have hrew : (fun x ↦ -p.γ * (Real.sqrt (2 / p.L) * Real.cos (2 * Real.pi * m * x / p.L)) *
      (-(2 * Real.pi * k / p.L) * (Real.sqrt (2 / p.L) * Real.sin (2 * Real.pi * k * x / p.L))) *
      (Real.sqrt (2 / p.L) * Real.sin (2 * Real.pi * n * x / p.L))) =
      fun x ↦ (p.γ * (2 * Real.pi * k / p.L) * (Real.sqrt (2 / p.L)) ^ 3) *
        (Real.sin (2 * Real.pi * k * x / p.L) * Real.sin (2 * Real.pi * n * x / p.L) *
          Real.cos (2 * Real.pi * m * x / p.L)) := by
    ext x; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_sin_sin_cos p.hL.ne' hk hn hm]
  have hpre := kse_prefactor_eq p k
  have h1 : (k = n + m ∨ n = k + m) ↔ (n = m + k ∨ k = m + n) := by omega
  by_cases hA : m = k + n
  · have hno : ¬ (n = m + k ∨ k = m + n) := by omega
    rw [ite_eq_left hA, ite_eq_right hno, ite_eq_left hA]
    linarith
  · simp only [hA, ↓reduceIte, h1]
    split_ifs
    · linarith
    · ring

/-- Exact raw triple-product coefficient `⟨B(e_m^1, e_k^1), e_n^1⟩` for positive wavenumbers. -/
theorem kseTripleCoeff_111 (p : KSEParams) {m k n : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (hn : n ≠ 0) :
    kseTripleCoeff p 1 1 1 m k n =
      if n = m + k ∨ m = k + n then
        -(2 * (k : ℝ)) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else if k = m + n then
        2 * (k : ℝ) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else 0 := by
  simp only [kseTripleCoeff_def, kseQuadB_def, deriv_kseMode_one, kseMode_zero_apply,
    kseMode_one_apply]
  have hrew : (fun x ↦ -p.γ * (Real.sqrt (2 / p.L) * Real.sin (2 * Real.pi * m * x / p.L)) *
      ((2 * Real.pi * k / p.L) * (Real.sqrt (2 / p.L) * Real.cos (2 * Real.pi * k * x / p.L))) *
      (Real.sqrt (2 / p.L) * Real.sin (2 * Real.pi * n * x / p.L))) =
      fun x ↦ (-(p.γ * (2 * Real.pi * k / p.L) * (Real.sqrt (2 / p.L)) ^ 3)) *
        (Real.sin (2 * Real.pi * m * x / p.L) * Real.sin (2 * Real.pi * n * x / p.L) *
          Real.cos (2 * Real.pi * k * x / p.L)) := by
    ext x; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_sin_sin_cos p.hL.ne' hm hn hk]
  have hpre := kse_prefactor_eq p k
  have h1 : (m = n + k ∨ n = m + k) ↔ (n = m + k ∨ m = k + n) := by omega
  by_cases hA : k = m + n
  · have hno : ¬ (n = m + k ∨ m = k + n) := by omega
    rw [ite_eq_left hA, ite_eq_right hno, ite_eq_left hA]
    linarith
  · simp only [hA, ↓reduceIte, h1]
    split_ifs
    · linarith
    · ring

/-- Exact symmetrized `(0, 1, 0)` triple-product coefficient: equals `-γ π n / (√2 L^{3/2})`
if `n = m + k`, `γ π (m - k) / (√2 L^{3/2})` if `m = k + n ∨ k = m + n`, and `0` otherwise. -/
theorem kseTripleCoeffSym_010 (p : KSEParams) {m k n : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (hn : n ≠ 0) :
    kseTripleCoeffSym p 0 1 0 m k n =
      if n = m + k then
        -(n : ℝ) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else if m = k + n ∨ k = m + n then
        ((m : ℝ) - k) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else 0 := by
  rw [kseTripleCoeffSym_eq, kseTripleCoeff_010 p hm hk hn, kseTripleCoeff_100 p hk hm hn]
  by_cases hA : n = m + k
  · have h1 : n = k + m := by omega
    have h2 : n = m + k ∨ m = k + n ∨ k = m + n := Or.inl hA
    rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left hA]
    have hcast : (n : ℝ) = (m : ℝ) + (k : ℝ) := by exact_mod_cast hA
    rw [hcast]; ring
  · have h1 : ¬ n = k + m := by omega
    by_cases hB : m = k + n ∨ k = m + n
    · have h2 : n = m + k ∨ m = k + n ∨ k = m + n := Or.inr hB
      have h3 : k = m + n ∨ m = k + n := hB.symm
      rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h3,
        ite_eq_right hA, ite_eq_left hB]
      ring
    · have h2 : ¬ (n = m + k ∨ m = k + n ∨ k = m + n) := by tauto
      have h3 : ¬ (k = m + n ∨ m = k + n) := by tauto
      rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h3,
        ite_eq_right hA, ite_eq_right hB]
      ring

/-- Exact symmetrized `(1, 0, 0)` triple-product coefficient, obtained from `(0, 1, 0)` by
swapping the first two arguments. -/
theorem kseTripleCoeffSym_100 (p : KSEParams) {m k n : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (hn : n ≠ 0) :
    kseTripleCoeffSym p 1 0 0 m k n =
      if n = m + k then
        -(n : ℝ) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else if m = k + n ∨ k = m + n then
        ((k : ℝ) - m) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else 0 := by
  rw [kseTripleCoeffSym_comm, kseTripleCoeffSym_010 p hk hm hn]
  have h1 : (n = k + m) ↔ (n = m + k) := by omega
  have h2 : (k = m + n ∨ m = k + n) ↔ (m = k + n ∨ k = m + n) := or_comm
  simp only [h1, h2]

/-- Exact symmetrized diagonal-parity `(ℓ, ℓ, 1)` triple-product coefficient: equals
`(-1)^ℓ γ π n / (√2 L^{3/2})` if `n = m + k`, `γ π n / (√2 L^{3/2})` if `m = k + n ∨ k = m + n`,
and `0` otherwise. -/
theorem kseTripleCoeffSym_diag (p : KSEParams) (ℓ : Fin 2) {m k n : ℕ}
    (hm : m ≠ 0) (hk : k ≠ 0) (hn : n ≠ 0) :
    kseTripleCoeffSym p ℓ ℓ 1 m k n =
      if n = m + k then
        (-1 : ℝ) ^ (ℓ : ℕ) * (n : ℝ) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else if m = k + n ∨ k = m + n then
        (n : ℝ) * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))
      else 0 := by
  fin_cases ℓ
  · change kseTripleCoeffSym p 0 0 1 m k n = _
    simp only [pow_zero, one_mul]
    rw [kseTripleCoeffSym_eq, kseTripleCoeff_001 p hm hk hn, kseTripleCoeff_001 p hk hm hn]
    by_cases hA : n = m + k
    · have h1 : n = m + k ∨ k = m + n := Or.inl hA
      have h2 : n = k + m ∨ m = k + n := Or.inl (by omega)
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hA]
      have hcast : (n : ℝ) = (m : ℝ) + (k : ℝ) := by exact_mod_cast hA
      rw [hcast]; ring
    · by_cases hB : m = k + n
      · have h1 : ¬ (n = m + k ∨ k = m + n) := by omega
        have h2 : n = k + m ∨ m = k + n := Or.inr hB
        have h3 : m = k + n ∨ k = m + n := Or.inl hB
        rw [ite_eq_right h1, ite_eq_left hB, ite_eq_left h2,
          ite_eq_right hA, ite_eq_left h3]
        have hcast : (m : ℝ) = (k : ℝ) + (n : ℝ) := by exact_mod_cast hB
        rw [hcast]; ring
      · by_cases hC : k = m + n
        · have h1 : n = m + k ∨ k = m + n := Or.inr hC
          have h2 : ¬ (n = k + m ∨ m = k + n) := by omega
          have h3 : m = k + n ∨ k = m + n := Or.inr hC
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left hC,
            ite_eq_right hA, ite_eq_left h3]
          have hcast : (k : ℝ) = (m : ℝ) + (n : ℝ) := by exact_mod_cast hC
          rw [hcast]; ring
        · have h1 : ¬ (n = m + k ∨ k = m + n) := by tauto
          have h2 : ¬ (n = k + m ∨ m = k + n) := by omega
          have h3 : ¬ (m = k + n ∨ k = m + n) := by tauto
          rw [ite_eq_right h1, ite_eq_right hB, ite_eq_right h2,
            ite_eq_right hC, ite_eq_right hA, ite_eq_right h3]
          ring
  · change kseTripleCoeffSym p 1 1 1 m k n = _
    simp only [pow_one]
    rw [kseTripleCoeffSym_eq, kseTripleCoeff_111 p hm hk hn, kseTripleCoeff_111 p hk hm hn]
    by_cases hA : n = m + k
    · have h1 : n = m + k ∨ m = k + n := Or.inl hA
      have h2 : n = k + m ∨ k = m + n := Or.inl (by omega)
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hA]
      have hcast : (n : ℝ) = (m : ℝ) + (k : ℝ) := by exact_mod_cast hA
      rw [hcast]; ring
    · by_cases hB : m = k + n
      · have h1 : n = m + k ∨ m = k + n := Or.inr hB
        have h2 : ¬ (n = k + m ∨ k = m + n) := by omega
        have h3 : m = k + n ∨ k = m + n := Or.inl hB
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left hB,
          ite_eq_right hA, ite_eq_left h3]
        have hcast : (m : ℝ) = (k : ℝ) + (n : ℝ) := by exact_mod_cast hB
        rw [hcast]; ring
      · by_cases hC : k = m + n
        · have h1 : ¬ (n = m + k ∨ m = k + n) := by omega
          have h2 : n = k + m ∨ k = m + n := Or.inr hC
          have h3 : m = k + n ∨ k = m + n := Or.inr hC
          rw [ite_eq_right h1, ite_eq_left hC, ite_eq_left h2,
            ite_eq_right hA, ite_eq_left h3]
          have hcast : (k : ℝ) = (m : ℝ) + (n : ℝ) := by exact_mod_cast hC
          rw [hcast]; ring
        · have h1 : ¬ (n = m + k ∨ m = k + n) := by tauto
          have h2 : ¬ (n = k + m ∨ k = m + n) := by omega
          have h3 : ¬ (m = k + n ∨ k = m + n) := by tauto
          rw [ite_eq_right h1, ite_eq_right hC, ite_eq_right h2,
            ite_eq_right hB, ite_eq_right hA, ite_eq_right h3]
          ring

/-- Counterexample showing the unsymmetrized operator `B(u, v) = -γ u v_x` does not satisfy
`⟨B(e_p^0, e_q^1), e_n^0⟩ = ⟨B(e_q^1, e_p^0), e_n^0⟩` for any `p : KSEParams`. -/
theorem kseTripleCoeff_010_ne_100_swap (p : KSEParams) :
    kseTripleCoeff p 0 1 0 1 2 1 ≠ kseTripleCoeff p 1 0 0 2 1 1 := by
  rw [kseTripleCoeff_010 p (by norm_num) (by norm_num) (by norm_num),
    kseTripleCoeff_100 p (by norm_num) (by norm_num) (by norm_num)]
  have hc := kse_scale_pos p
  norm_num
  linarith

/-- Counterexample showing raw `⟨B(e_1^0, e_2^1), e_1^0⟩` differs from the symmetrized
difference-mode formula `γ π (1 - 2) / (√2 L^{3/2})` for every `p : KSEParams`. -/
theorem kseTripleCoeff_010_ne_sparse2_formula (p : KSEParams) :
    kseTripleCoeff p 0 1 0 1 2 1 ≠
      p.γ * Real.pi * ((1 : ℝ) - 2) / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)) := by
  rw [kseTripleCoeff_010 p (by norm_num) (by norm_num) (by norm_num)]
  have hc := kse_scale_pos p
  norm_num
  intro h
  have h1 : -(4 * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))) =
      -(p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2))) := by
    linarith [show -(p.γ * Real.pi) / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)) =
        -(p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2))) by ring]
  linarith

/-- Counterexample showing raw `⟨B(e_1^0, e_2^1), e_3^0⟩` differs from the symmetrized
sum-mode formula `-3 γ π / (√2 L^{3/2})` for every `p : KSEParams`. -/
theorem kseTripleCoeff_010_ne_sparse2_sum_formula (p : KSEParams) :
    kseTripleCoeff p 0 1 0 1 2 3 ≠
      -(p.γ * Real.pi * 3 / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2))) := by
  rw [kseTripleCoeff_010 p (by norm_num) (by norm_num) (by norm_num)]
  have hc := kse_scale_pos p
  norm_num
  intro h
  have h1 : -(4 * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))) =
      -(3 * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)))) := by
    linarith [show p.γ * Real.pi * 3 / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)) =
        3 * (p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2))) by ring]
  linarith

/-- Counterexample showing raw `⟨B(e_1^0, e_2^0), e_1^1⟩` differs from the symmetrized
formula `γ π · 1 / (√2 L^{3/2})` for every `p : KSEParams`. -/
theorem kseTripleCoeff_001_ne_sparse3_formula (p : KSEParams) :
    kseTripleCoeff p 0 0 1 1 2 1 ≠
      p.γ * Real.pi * 1 / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)) := by
  rw [kseTripleCoeff_001 p (by norm_num) (by norm_num) (by norm_num)]
  have hc := kse_scale_pos p
  norm_num
  linarith

end Dynamics.KSE

end
