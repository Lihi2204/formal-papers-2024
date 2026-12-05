module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sebastiani, Marius Alexander
   Schmidt, "On the GREM approximation of TAP free energies", arXiv:2401.13507 (v1),
   https://arxiv.org/abs/2401.13507v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13507.ParisiMeasure

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Continuity, Coercivity, and Minimizer Existence for the Parisi Functional

Lipschitz bounds, Jensen lower bound, coercive blow-up at the zero boundary of `parisiSimplex`,
joint continuity, and existence of a global minimizer `(q̄, m̄)` on `[inf φ, sup φ] × Δ` for
`parisiValue` in Section 4 of Sebastiani and Schmidt, *On the GREM approximation of TAP free
energies* (`arXiv:2401.13507v1`).

## Main declarations

* `abs_parisiAux_q_sub_le`, `abs_parisiAux_m_sub_le`: uniform Lipschitz stability bounds on
  `parisiAux` with respect to `q` and positive weights `m`.
* `jensen_parisiAux_le`, `parisiValue_lower_bound`: Jensen inequality for `parisiAux` and
  coercive lower bound on `parisiValue`.
* `continuousOn_parisiAux_q`, `continuous_parisiAux_q`, `continuousOn_parisiAux_m`,
  `continuousOn_parisiValue`, `exists_isMinOn_parisiValue`: continuity of `parisiAux`/`parisiValue`
  and attainment of a global minimizer `(q̄, m̄)` on `[inf φ, sup φ] × Δ`.

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - Section 4 (`main.tex:444-458`): `jensen_parisiAux_le`, `parisiValue_lower_bound`,
    `exists_isMinOn_parisiValue`.

## Formalization Notes

See `README.md#formalization-notes` for the sign typo in the lower bound display at
`main.tex:453` (`+ sup |...|` vs `- sup |...|` in `parisiValue_lower_bound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_13507

/-! ### 1. Measurability and Lipschitz Stability for `parisiAux` -/

section Stability

private lemma measurable_update_pi_right {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    Measurable (fun y : ℝ ↦ Function.update x k y) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simp only [Function.update_self]
    exact measurable_id
  · simpa only [Function.update_of_ne hjk] using measurable_const

private lemma measurable_update_pi_pair {n : ℕ} (k : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × ℝ ↦ Function.update p.1 k p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simpa only [Function.update_self] using measurable_snd
  · simpa only [Function.update_of_ne hjk, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_fst

private lemma abs_log_integral_exp_sub_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v)
    {Bu Bv δ : ℝ} (hBu : ∀ y, |u y| ≤ Bu) (hBv : ∀ y, |v y| ≤ Bv)
    (hdiff : ∀ y, |u y - v y| ≤ δ) :
    |Real.log (∫ y, Real.exp (u y) ∂ν) - Real.log (∫ y, Real.exp (v y) ∂ν)| ≤ δ := by
  have hu_int : Integrable (fun y ↦ Real.exp (u y)) ν :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hu).aestronglyMeasurable
      (Real.exp Bu) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (abs_le.mp (hBu y)).2)
  have hv_int : Integrable (fun y ↦ Real.exp (v y)) ν :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hv).aestronglyMeasurable
      (Real.exp Bv) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (abs_le.mp (hBv y)).2)
  have hu_pos : 0 < ∫ y, Real.exp (u y) ∂ν := by
    have hlow : Real.exp (-Bu) ≤ ∫ y, Real.exp (u y) ∂ν := by
      rw [← show ∫ _, Real.exp (-Bu) ∂ν = Real.exp (-Bu) by simp]
      exact integral_mono (integrable_const _) hu_int fun y ↦
        Real.exp_le_exp.mpr (abs_le.mp (hBu y)).1
    exact lt_of_lt_of_le (Real.exp_pos _) hlow
  have hv_pos : 0 < ∫ y, Real.exp (v y) ∂ν := by
    have hlow : Real.exp (-Bv) ≤ ∫ y, Real.exp (v y) ∂ν := by
      rw [← show ∫ _, Real.exp (-Bv) ∂ν = Real.exp (-Bv) by simp]
      exact integral_mono (integrable_const _) hv_int fun y ↦
        Real.exp_le_exp.mpr (abs_le.mp (hBv y)).1
    exact lt_of_lt_of_le (Real.exp_pos _) hlow
  have h1 : ∫ y, Real.exp (u y) ∂ν ≤ Real.exp δ * ∫ y, Real.exp (v y) ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono hu_int (hv_int.const_mul _) fun y ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff y)).2])
  have h2 : ∫ y, Real.exp (v y) ∂ν ≤ Real.exp δ * ∫ y, Real.exp (u y) ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono hv_int (hu_int.const_mul _) fun y ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff y)).1])
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hlog := Real.log_le_log hv_pos h2
    rw [Real.log_mul (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp] at hlog
    linarith
  · have hlog := Real.log_le_log hu_pos h1
    rw [Real.log_mul (Real.exp_pos _).ne' hv_pos.ne', Real.log_exp] at hlog
    linarith

private lemma abs_parisiAux_q_sub_le_aux {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q₁ q₂ : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ k : Fin n, 0 < m k) :
    ∀ (d k : ℕ), n - k = d → ∀ x : Fin n → ℝ,
      |parisiAux Φ φ f μ q₁ m k x - parisiAux Φ φ f μ q₂ m k x| ≤
        Cφ * |deriv Φ q₁ - deriv Φ q₂| := by
  intro d
  induction d with
  | zero =>
    intro k hk x
    have hnk : n ≤ k := Nat.sub_eq_zero_iff_le.mp hk
    rw [parisiAux_of_le Φ φ f μ q₁ m hnk x, parisiAux_of_le Φ φ f μ q₂ m hnk x]
    have heq : (deriv Φ q₁ * φ x + f x) - (deriv Φ q₂ * φ x + f x) =
        φ x * (deriv Φ q₁ - deriv Φ q₂) := by ring
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hφ_bdd x) (abs_nonneg _)
  | succ d ih =>
    intro k hk x
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    have hm₀ : 0 < m k₀ := hm_pos k₀
    have hk1₁ := measurable_parisiAux Φ hφ_meas hf_meas μ q₁ m (k + 1)
    have hk1₂ := measurable_parisiAux Φ hφ_meas hf_meas μ q₂ m (k + 1)
    set u : ℝ → ℝ := fun y ↦ m k₀ * parisiAux Φ φ f μ q₁ m (k + 1) (Function.update x k₀ y)
    set v : ℝ → ℝ := fun y ↦ m k₀ * parisiAux Φ φ f μ q₂ m (k + 1) (Function.update x k₀ y)
    have hu_meas : Measurable u :=
      (hk1₁.comp (measurable_update_pi_right x k₀)).const_mul _
    have hv_meas : Measurable v :=
      (hk1₂.comp (measurable_update_pi_right x k₀)).const_mul _
    have hBu : ∀ y, |u y| ≤ m k₀ * (|deriv Φ q₁| * Cφ + Cf) := fun y ↦ by
      rw [abs_mul, abs_of_pos hm₀]
      exact mul_le_mul_of_nonneg_left
        (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q₁ hm_pos (k + 1) _) hm₀.le
    have hBv : ∀ y, |v y| ≤ m k₀ * (|deriv Φ q₂| * Cφ + Cf) := fun y ↦ by
      rw [abs_mul, abs_of_pos hm₀]
      exact mul_le_mul_of_nonneg_left
        (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q₂ hm_pos (k + 1) _) hm₀.le
    have hdiff : ∀ y, |u y - v y| ≤ m k₀ * (Cφ * |deriv Φ q₁ - deriv Φ q₂|) := fun y ↦ by
      rw [show u y - v y = m k₀ * (parisiAux Φ φ f μ q₁ m (k + 1) (Function.update x k₀ y) -
          parisiAux Φ φ f μ q₂ m (k + 1) (Function.update x k₀ y)) by ring,
        abs_mul, abs_of_pos hm₀]
      exact mul_le_mul_of_nonneg_left (ih (k + 1) (by omega) _) hm₀.le
    have hlog := abs_log_integral_exp_sub_le (μ k₀ : Measure ℝ) hu_meas hv_meas hBu hBv hdiff
    rw [parisiAux_lt Φ φ f μ q₁ m hkn x, parisiAux_lt Φ φ f μ q₂ m hkn x, ← mul_sub,
      abs_mul, abs_of_pos (inv_pos.mpr hm₀)]
    calc (m k₀)⁻¹ * |Real.log (∫ y, Real.exp (u y) ∂(μ k₀ : Measure ℝ)) -
            Real.log (∫ y, Real.exp (v y) ∂(μ k₀ : Measure ℝ))|
        ≤ (m k₀)⁻¹ * (m k₀ * (Cφ * |deriv Φ q₁ - deriv Φ q₂|)) :=
          mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hm₀).le
      _ = Cφ * |deriv Φ q₁ - deriv Φ q₂| := by field_simp

/-- Uniform Lipschitz bound on `parisiAux` with respect to `q` via `deriv Φ`. -/
theorem abs_parisiAux_q_sub_le {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q₁ q₂ : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ k : Fin n, 0 < m k) (k : ℕ) (x : Fin n → ℝ) :
    |parisiAux Φ φ f μ q₁ m k x - parisiAux Φ φ f μ q₂ m k x| ≤
      Cφ * |deriv Φ q₁ - deriv Φ q₂| := by
  by_cases hkn : k < n
  · exact abs_parisiAux_q_sub_le_aux Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q₁ q₂ hm_pos
      (n - k) k rfl x
  · exact abs_parisiAux_q_sub_le_aux Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q₁ q₂ hm_pos
      0 k (Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hkn)) x

private lemma abs_parisiAux_m_sub_le_aux {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m₁ m₂ : Fin n → ℝ}
    (hm₁_pos : ∀ j : Fin n, 0 < m₁ j) (hm₂_pos : ∀ j : Fin n, 0 < m₂ j) :
    ∀ (d k : ℕ), n - k = d → ∀ x : Fin n → ℝ,
      |parisiAux Φ φ f μ q m₁ k x - parisiAux Φ φ f μ q m₂ k x| ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1),
          (2 * (|deriv Φ q| * Cφ + Cf) / m₁ j) * |m₁ j - m₂ j| := by
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hφ_bdd 0)))
    ((abs_nonneg _).trans (hf_bdd 0))
  intro d
  induction d with
  | zero =>
    intro k hk x
    have hnk : n ≤ k := Nat.sub_eq_zero_iff_le.mp hk
    rw [parisiAux_of_le Φ φ f μ q m₁ hnk x, parisiAux_of_le Φ φ f μ q m₂ hnk x, sub_self, abs_zero]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (mul_nonneg zero_le_two hB0)
      (hm₁_pos j).le) (abs_nonneg _)
  | succ d ih =>
    intro k hk x
    have hkn : k < n := by omega
    set k₀ : Fin n := ⟨k, hkn⟩
    have hm₁₀ : 0 < m₁ k₀ := hm₁_pos k₀
    have hm₂₀ : 0 < m₂ k₀ := hm₂_pos k₀
    have hk1₁ := measurable_parisiAux Φ hφ_meas hf_meas μ q m₁ (k + 1)
    have hk1₂ := measurable_parisiAux Φ hφ_meas hf_meas μ q m₂ (k + 1)
    set u₁ : ℝ → ℝ := fun y ↦ m₁ k₀ * parisiAux Φ φ f μ q m₁ (k + 1) (Function.update x k₀ y)
    set u₁₂ : ℝ → ℝ := fun y ↦ m₁ k₀ * parisiAux Φ φ f μ q m₂ (k + 1) (Function.update x k₀ y)
    set u₂ : ℝ → ℝ := fun y ↦ m₂ k₀ * parisiAux Φ φ f μ q m₂ (k + 1) (Function.update x k₀ y)
    have hu₁_meas : Measurable u₁ := (hk1₁.comp (measurable_update_pi_right x k₀)).const_mul _
    have hu₁₂_meas : Measurable u₁₂ := (hk1₂.comp (measurable_update_pi_right x k₀)).const_mul _
    have hu₂_meas : Measurable u₂ := (hk1₂.comp (measurable_update_pi_right x k₀)).const_mul _
    have hB₁ : ∀ y, |u₁ y| ≤ m₁ k₀ * B := fun y ↦ by
      rw [abs_mul, abs_of_pos hm₁₀]
      exact mul_le_mul_of_nonneg_left
        (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₁_pos (k + 1) _) hm₁₀.le
    have hB₁₂ : ∀ y, |u₁₂ y| ≤ m₁ k₀ * B := fun y ↦ by
      rw [abs_mul, abs_of_pos hm₁₀]
      exact mul_le_mul_of_nonneg_left
        (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₂_pos (k + 1) _) hm₁₀.le
    have hB₂ : ∀ y, |u₂ y| ≤ m₂ k₀ * B := fun y ↦ by
      rw [abs_mul, abs_of_pos hm₂₀]
      exact mul_le_mul_of_nonneg_left
        (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₂_pos (k + 1) _) hm₂₀.le
    set S₁ : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k + 1 ≤ j.1),
      (2 * B / m₁ j) * |m₁ j - m₂ j|
    have hdiff1 : ∀ y, |u₁ y - u₁₂ y| ≤ m₁ k₀ * S₁ := fun y ↦ by
      rw [show u₁ y - u₁₂ y = m₁ k₀ * (parisiAux Φ φ f μ q m₁ (k + 1) (Function.update x k₀ y) -
          parisiAux Φ φ f μ q m₂ (k + 1) (Function.update x k₀ y)) by ring,
        abs_mul, abs_of_pos hm₁₀]
      exact mul_le_mul_of_nonneg_left (ih (k + 1) (by omega) _) hm₁₀.le
    have hdiff2 : ∀ y, |u₁₂ y - u₂ y| ≤ |m₁ k₀ - m₂ k₀| * B := fun y ↦ by
      rw [show u₁₂ y - u₂ y = (m₁ k₀ - m₂ k₀) *
          parisiAux Φ φ f μ q m₂ (k + 1) (Function.update x k₀ y) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₂_pos (k + 1) _) (abs_nonneg _)
    have hlog1 := abs_log_integral_exp_sub_le (μ k₀ : Measure ℝ) hu₁_meas hu₁₂_meas hB₁ hB₁₂ hdiff1
    have hlog2 := abs_log_integral_exp_sub_le (μ k₀ : Measure ℝ) hu₁₂_meas hu₂_meas hB₁₂ hB₂ hdiff2
    set L₁ := Real.log (∫ y, Real.exp (u₁ y) ∂(μ k₀ : Measure ℝ))
    set L₁₂ := Real.log (∫ y, Real.exp (u₁₂ y) ∂(μ k₀ : Measure ℝ))
    set L₂ := Real.log (∫ y, Real.exp (u₂ y) ∂(μ k₀ : Measure ℝ))
    have hL₂_bdd : |L₂| ≤ m₂ k₀ * B := by
      have h0 := abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₂_pos k x
      rw [parisiAux_lt Φ φ f μ q m₂ hkn x, abs_mul, abs_of_pos (inv_pos.mpr hm₂₀)] at h0
      have h := mul_le_mul_of_nonneg_left h0 hm₂₀.le
      have hne : m₂ k₀ ≠ 0 := hm₂₀.ne'
      calc |L₂| = m₂ k₀ * ((m₂ k₀)⁻¹ * |L₂|) := by field_simp
        _ ≤ m₂ k₀ * B := h
    have hterm1 : |(m₁ k₀)⁻¹ * L₁ - (m₁ k₀)⁻¹ * L₁₂| ≤ S₁ := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hm₁₀)]
      calc (m₁ k₀)⁻¹ * |L₁ - L₁₂| ≤ (m₁ k₀)⁻¹ * (m₁ k₀ * S₁) :=
            mul_le_mul_of_nonneg_left hlog1 (inv_pos.mpr hm₁₀).le
        _ = S₁ := by have hne := hm₁₀.ne'; field_simp
    have hterm2 : |(m₁ k₀)⁻¹ * L₁₂ - (m₂ k₀)⁻¹ * L₂| ≤ (2 * B / m₁ k₀) * |m₁ k₀ - m₂ k₀| := by
      have hid : (m₁ k₀)⁻¹ * L₁₂ - (m₂ k₀)⁻¹ * L₂ =
          (m₁ k₀)⁻¹ * (L₁₂ - L₂) + ((m₁ k₀)⁻¹ - (m₂ k₀)⁻¹) * L₂ := by ring
      rw [hid]
      have ha : |(m₁ k₀)⁻¹ * (L₁₂ - L₂)| ≤ (B / m₁ k₀) * |m₁ k₀ - m₂ k₀| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hm₁₀)]
        calc (m₁ k₀)⁻¹ * |L₁₂ - L₂| ≤ (m₁ k₀)⁻¹ * (|m₁ k₀ - m₂ k₀| * B) :=
              mul_le_mul_of_nonneg_left hlog2 (inv_pos.mpr hm₁₀).le
          _ = (B / m₁ k₀) * |m₁ k₀ - m₂ k₀| := by ring
      have hb : |((m₁ k₀)⁻¹ - (m₂ k₀)⁻¹) * L₂| ≤ (B / m₁ k₀) * |m₁ k₀ - m₂ k₀| := by
        have hinv_sub : (m₁ k₀)⁻¹ - (m₂ k₀)⁻¹ = (m₂ k₀ - m₁ k₀) / (m₁ k₀ * m₂ k₀) := by
          have h1 := hm₁₀.ne'; have h2 := hm₂₀.ne'; field_simp
        rw [abs_mul, hinv_sub, abs_div, abs_sub_comm (m₂ k₀) (m₁ k₀),
          abs_of_pos (mul_pos hm₁₀ hm₂₀)]
        calc (|m₁ k₀ - m₂ k₀| / (m₁ k₀ * m₂ k₀)) * |L₂|
            ≤ (|m₁ k₀ - m₂ k₀| / (m₁ k₀ * m₂ k₀)) * (m₂ k₀ * B) :=
              mul_le_mul_of_nonneg_left hL₂_bdd (by positivity)
          _ = (B / m₁ k₀) * |m₁ k₀ - m₂ k₀| := by
              have h1 := hm₁₀.ne'; have h2 := hm₂₀.ne'; field_simp
      calc |(m₁ k₀)⁻¹ * (L₁₂ - L₂) + ((m₁ k₀)⁻¹ - (m₂ k₀)⁻¹) * L₂|
          ≤ |(m₁ k₀)⁻¹ * (L₁₂ - L₂)| + |((m₁ k₀)⁻¹ - (m₂ k₀)⁻¹) * L₂| := abs_add_le _ _
        _ ≤ (B / m₁ k₀) * |m₁ k₀ - m₂ k₀| + (B / m₁ k₀) * |m₁ k₀ - m₂ k₀| := add_le_add ha hb
        _ = (2 * B / m₁ k₀) * |m₁ k₀ - m₂ k₀| := by ring
    have hsplit : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1),
          (2 * B / m₁ j) * |m₁ j - m₂ j|) =
        (2 * B / m₁ k₀) * |m₁ k₀ - m₂ k₀| + S₁ := by
      have hk_mem : k₀ ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1) := by simp [k₀]
      have hfilt : (Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1)).erase k₀ =
          Finset.univ.filter (fun j : Fin n ↦ k + 1 ≤ j.1) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          have hne : j.1 ≠ k₀.1 := Fin.val_ne_of_ne hj.1
          dsimp only [k₀] at hne
          omega
        · intro hj
          refine ⟨fun h ↦ ?_, by omega⟩
          have hv := congrArg Fin.val h
          dsimp only [k₀] at hv
          omega
      rw [← Finset.add_sum_erase _ _ hk_mem, hfilt]
    rw [parisiAux_lt Φ φ f μ q m₁ hkn x, parisiAux_lt Φ φ f μ q m₂ hkn x, hsplit]
    calc |(m₁ k₀)⁻¹ * L₁ - (m₂ k₀)⁻¹ * L₂|
        = |((m₁ k₀)⁻¹ * L₁ - (m₁ k₀)⁻¹ * L₁₂) + ((m₁ k₀)⁻¹ * L₁₂ - (m₂ k₀)⁻¹ * L₂)| := by
          ring_nf
      _ ≤ |(m₁ k₀)⁻¹ * L₁ - (m₁ k₀)⁻¹ * L₁₂| + |(m₁ k₀)⁻¹ * L₁₂ - (m₂ k₀)⁻¹ * L₂| :=
          abs_add_le _ _
      _ ≤ S₁ + (2 * B / m₁ k₀) * |m₁ k₀ - m₂ k₀| := add_le_add hterm1 hterm2
      _ = (2 * B / m₁ k₀) * |m₁ k₀ - m₂ k₀| + S₁ := add_comm _ _

/-- Coordinatewise Lipschitz bound on `parisiAux` with respect to positive weights `m`. -/
theorem abs_parisiAux_m_sub_le {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m₁ m₂ : Fin n → ℝ}
    (hm₁_pos : ∀ j : Fin n, 0 < m₁ j) (hm₂_pos : ∀ j : Fin n, 0 < m₂ j)
    (k : ℕ) (x : Fin n → ℝ) :
    |parisiAux Φ φ f μ q m₁ k x - parisiAux Φ φ f μ q m₂ k x| ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1),
        (2 * (|deriv Φ q| * Cφ + Cf) / m₁ j) * |m₁ j - m₂ j| := by
  by_cases hkn : k < n
  · exact abs_parisiAux_m_sub_le_aux Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₁_pos hm₂_pos
      (n - k) k rfl x
  · exact abs_parisiAux_m_sub_le_aux Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₁_pos hm₂_pos
      0 k (Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hkn)) x

end Stability

/-! ### 2. Jensen Bound, Coercive Lower Bound, Continuity, and Existence of Minimizer -/

section ParisiMinimizer

private lemma jensen_parisiAux_step {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) {r : ℕ} (hr : r < n) (x : Fin n → ℝ) :
    ∫ y : ℝ, parisiAux Φ φ f μ q m (r + 1) (Function.update x ⟨r, hr⟩ y) ∂(μ ⟨r, hr⟩ : Measure ℝ) ≤
      parisiAux Φ φ f μ q m r x := by
  set k₀ : Fin n := ⟨r, hr⟩
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  set g : ℝ → ℝ := fun y ↦ m k₀ * parisiAux Φ φ f μ q m (r + 1) (Function.update x k₀ y)
  have hk1_meas := measurable_parisiAux Φ hφ_meas hf_meas μ q m (r + 1)
  have hg_meas : Measurable g := (hk1_meas.comp (measurable_update_pi_right x k₀)).const_mul _
  have hg_int : Integrable g (μ k₀ : Measure ℝ) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (m k₀ * B) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hm_pos k₀)]
      exact mul_le_mul_of_nonneg_left
        (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (r + 1) _) (hm_pos k₀).le)
  have hexp_int : Integrable (Real.exp ∘ g) (μ k₀ : Measure ℝ) :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hg_meas).aestronglyMeasurable
      (Real.exp (m k₀ * B)) (ae_of_all _ fun y ↦ by
        rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by
          have := (abs_le.mp (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos
            (r + 1) (Function.update x k₀ y))).2
          nlinarith [hm_pos k₀]))
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) hg_int hexp_int
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp] at hlog
  have hmul_int : ∫ y : ℝ, g y ∂(μ k₀ : Measure ℝ) =
      m k₀ * ∫ y : ℝ, parisiAux Φ φ f μ q m (r + 1) (Function.update x k₀ y)
        ∂(μ k₀ : Measure ℝ) := integral_const_mul _ _
  rw [hmul_int] at hlog
  rw [parisiAux_lt Φ φ f μ q m hr x]
  have hinv := (inv_pos.mpr (hm_pos k₀)).le
  calc ∫ y : ℝ, parisiAux Φ φ f μ q m (r + 1) (Function.update x k₀ y) ∂(μ k₀ : Measure ℝ)
      = (m k₀)⁻¹ * (m k₀ * ∫ y : ℝ, parisiAux Φ φ f μ q m (r + 1) (Function.update x k₀ y)
          ∂(μ k₀ : Measure ℝ)) := by
        have hne := (hm_pos k₀).ne'
        field_simp
    _ ≤ (m k₀)⁻¹ * Real.log (∫ y : ℝ, Real.exp (g y) ∂(μ k₀ : Measure ℝ)) :=
        mul_le_mul_of_nonneg_left hlog hinv

/-- Jensen inequality for `parisiAux` (`main.tex:446-448`):
`∫ x, parisiAux Φ φ f μ q m k x ∂(prodMeasure μ) ≤ parisiAux Φ φ f μ q m 0 0`. -/
theorem jensen_parisiAux_le {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) (k : ℕ) :
    ∫ x : Fin n → ℝ, parisiAux Φ φ f μ q m k x ∂(prodMeasure μ : Measure (Fin n → ℝ)) ≤
      parisiAux Φ φ f μ q m 0 0 := by
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  induction k with
  | zero =>
    simp_rw [parisiAux_zero_const Φ φ f μ q m]
    simp
  | succ k ih =>
    by_cases hkn : k < n
    · have hk1_int : Integrable (parisiAux Φ φ f μ q m (k + 1))
          (prodMeasure μ : Measure (Fin n → ℝ)) :=
        Integrable.of_bound
          (measurable_parisiAux Φ hφ_meas hf_meas μ q m (k + 1)).aestronglyMeasurable B
          (ae_of_all _ fun x ↦
            abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (k + 1) x)
      have hk0_int : Integrable (parisiAux Φ φ f μ q m k)
          (prodMeasure μ : Measure (Fin n → ℝ)) :=
        Integrable.of_bound (measurable_parisiAux Φ hφ_meas hf_meas μ q m k).aestronglyMeasurable
          B (ae_of_all _ fun x ↦ abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos k x)
      have hinner_int : Integrable (fun x : Fin n → ℝ ↦
          ∫ y : ℝ, parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hkn⟩ y)
            ∂(μ ⟨k, hkn⟩ : Measure ℝ))
          (prodMeasure μ : Measure (Fin n → ℝ)) := by
        have hm1 : Measurable fun x : Fin n → ℝ ↦
            ∫ y : ℝ, parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hkn⟩ y)
              ∂(μ ⟨k, hkn⟩ : Measure ℝ) :=
          ((measurable_parisiAux Φ hφ_meas hf_meas μ q m (k + 1)).comp
            (measurable_update_pi_pair ⟨k, hkn⟩)).stronglyMeasurable.integral_prod_right'.measurable
        refine Integrable.of_bound hm1.aestronglyMeasurable B (ae_of_all _ fun x ↦ ?_)
        have hintx : Integrable (fun y : ℝ ↦
            parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hkn⟩ y))
            (μ ⟨k, hkn⟩ : Measure ℝ) :=
          Integrable.of_bound
            ((measurable_parisiAux Φ hφ_meas hf_meas μ q m (k + 1)).comp
              (measurable_update_pi_right x ⟨k, hkn⟩)).aestronglyMeasurable
            B (ae_of_all _ fun y ↦
              abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (k + 1) _)
        rw [Real.norm_eq_abs]
        calc |∫ y : ℝ, parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hkn⟩ y)
                ∂(μ ⟨k, hkn⟩ : Measure ℝ)|
            ≤ ∫ y : ℝ, ‖parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hkn⟩ y)‖
                ∂(μ ⟨k, hkn⟩ : Measure ℝ) := by
              let f₀ : ℝ → ℝ := fun y ↦
                parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hkn⟩ y)
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f₀
          _ ≤ ∫ _ : ℝ, B ∂(μ ⟨k, hkn⟩ : Measure ℝ) :=
              integral_mono hintx.norm (integrable_const B) fun y ↦ by
                simpa only [Real.norm_eq_abs] using
                  abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos (k + 1) _
          _ = B := by simp
      rw [prodMeasure_toMeasure] at hk1_int
      have hupd_eq := TauCeti.integral_integral_update_pi (fun j ↦ (μ j : Measure ℝ))
        ⟨k, hkn⟩ hk1_int
      rw [← prodMeasure_toMeasure] at hupd_eq
      calc ∫ x, parisiAux Φ φ f μ q m (k + 1) x ∂(prodMeasure μ : Measure (Fin n → ℝ))
          = ∫ x, ∫ y, parisiAux Φ φ f μ q m (k + 1) (Function.update x ⟨k, hkn⟩ y)
              ∂(μ ⟨k, hkn⟩ : Measure ℝ) ∂(prodMeasure μ : Measure (Fin n → ℝ)) := hupd_eq.symm
        _ ≤ ∫ x, parisiAux Φ φ f μ q m k x ∂(prodMeasure μ : Measure (Fin n → ℝ)) :=
            integral_mono hinner_int hk0_int fun x ↦
              jensen_parisiAux_step Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos hkn x
        _ ≤ parisiAux Φ φ f μ q m 0 0 := ih
    · have heq : parisiAux Φ φ f μ q m (k + 1) = parisiAux Φ φ f μ q m k := funext fun x ↦ by
        rw [parisiAux_of_le Φ φ f μ q m (by omega),
          parisiAux_of_le Φ φ f μ q m (Nat.le_of_not_lt hkn)]
      rw [heq]
      exact ih

/-- Coercive lower bound on `parisiValue` (`main.tex:453`, repaired sign `- (|Φ'(q)| * Cφ + Cf)`):
as `m k → 0⁺` for `γ k > 0, Θ > 0`, `parisiValue → +∞`. -/
theorem parisiValue_lower_bound {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) {m : Fin n → ℝ}
    (hm_pos : ∀ j : Fin n, 0 < m j) :
    Φ q - q * deriv Φ q - (|deriv Φ q| * Cφ + Cf) +
        (∑ k : Fin n, γ k * Θ * Real.log 2 / m k) - Θ * Real.log 2 ≤
      parisiValue Φ φ f γ Θ μ q m := by
  have h0 := (abs_le.mp (abs_parisiAux_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm_pos 0 0)).1
  rw [parisiValue_apply]
  linarith

/-- Continuity of `q ↦ parisiAux Φ φ f μ q m k x` whenever `deriv Φ` is continuous on `s`. -/
theorem continuousOn_parisiAux_q {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) {m : Fin n → ℝ} (hm_pos : ∀ j : Fin n, 0 < m j)
    (k : ℕ) (x : Fin n → ℝ) {s : Set ℝ} (hΦ' : ContinuousOn (deriv Φ) s) :
    ContinuousOn (fun q ↦ parisiAux Φ φ f μ q m k x) s := by
  rw [Metric.continuousOn_iff]
  intro q₀ hq₀ ε hε
  have hCφ : 0 ≤ Cφ := (abs_nonneg (φ 0)).trans (hφ_bdd 0)
  have hΦ'c := Metric.continuousOn_iff.mp hΦ' q₀ hq₀ (ε / (Cφ + 1)) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := hΦ'c
  refine ⟨δ, hδ, fun q hq hdist ↦ ?_⟩
  have hlip := abs_parisiAux_q_sub_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q q₀ hm_pos k x
  have hq' := hball q hq hdist
  rw [Real.dist_eq] at hq' ⊢
  calc |parisiAux Φ φ f μ q m k x - parisiAux Φ φ f μ q₀ m k x|
      ≤ Cφ * |deriv Φ q - deriv Φ q₀| := hlip
    _ < Cφ * (ε / (Cφ + 1)) + ε / (Cφ + 1) := by
        have h1 : Cφ * |deriv Φ q - deriv Φ q₀| ≤ Cφ * (ε / (Cφ + 1)) :=
          mul_le_mul_of_nonneg_left hq'.le hCφ
        linarith [show 0 < ε / (Cφ + 1) by positivity]
    _ = ε := by field_simp

/-- Global continuity of `q ↦ parisiAux Φ φ f μ q m k x` when `deriv Φ` is continuous. -/
theorem continuous_parisiAux_q {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) {m : Fin n → ℝ} (hm_pos : ∀ j : Fin n, 0 < m j)
    (k : ℕ) (x : Fin n → ℝ) (hΦ' : Continuous (deriv Φ)) :
    Continuous (fun q ↦ parisiAux Φ φ f μ q m k x) := by
  rw [← continuousOn_univ]
  exact continuousOn_parisiAux_q Φ hφ_meas hf_meas hφ_bdd hf_bdd μ hm_pos k x hΦ'.continuousOn

/-- Continuity of `m ↦ parisiAux Φ φ f μ q m k x` on `{m : Fin n → ℝ | ∀ j, 0 < m j}`. -/
theorem continuousOn_parisiAux_m {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (μ : Fin n → ProbabilityMeasure ℝ) (q : ℝ) (k : ℕ) (x : Fin n → ℝ) :
    ContinuousOn (fun m : Fin n → ℝ ↦ parisiAux Φ φ f μ q m k x)
      {m : Fin n → ℝ | ∀ j : Fin n, 0 < m j} := by
  rw [Metric.continuousOn_iff]
  intro m₀ hm₀ ε hε
  set B : ℝ := |deriv Φ q| * Cφ + Cf
  set L : ℝ := ∑ j : Fin n, 2 * B / m₀ j
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hφ_bdd 0)))
    ((abs_nonneg _).trans (hf_bdd 0))
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg zero_le_two hB0)
    (hm₀ j).le
  refine ⟨ε / (L + 1), by positivity, fun m hm hdist ↦ ?_⟩
  have hbound := abs_parisiAux_m_sub_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ q hm₀ hm k x
  have hnorm_sub : ∀ j : Fin n, |m₀ j - m j| ≤ dist m m₀ := fun j ↦ by
    rw [abs_sub_comm]
    exact (norm_le_pi_norm (m - m₀) j).trans_eq (dist_eq_norm m m₀).symm
  have hsum_le : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1),
        (2 * B / m₀ j) * |m₀ j - m j|) ≤ L * dist m m₀ := by
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1),
          (2 * B / m₀ j) * |m₀ j - m j|)
        ≤ ∑ j : Fin n, (2 * B / m₀ j) * |m₀ j - m j| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
            mul_nonneg (div_nonneg (mul_nonneg zero_le_two hB0) (hm₀ j).le) (abs_nonneg _)
      _ ≤ ∑ j : Fin n, (2 * B / m₀ j) * dist m m₀ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hnorm_sub j)
            (div_nonneg (mul_nonneg zero_le_two hB0) (hm₀ j).le)
      _ = L * dist m m₀ := by rw [← Finset.sum_mul]
  rw [Real.dist_eq, abs_sub_comm (parisiAux Φ φ f μ q m k x)]
  calc |parisiAux Φ φ f μ q m₀ k x - parisiAux Φ φ f μ q m k x|
      ≤ L * dist m m₀ := hbound.trans hsum_le
    _ < L * (ε / (L + 1)) + ε / (L + 1) := by
        have := mul_le_mul_of_nonneg_left hdist.le hL0
        linarith [show 0 < ε / (L + 1) by positivity]
    _ = ε := by field_simp

/-- Joint continuity of `(q, m) ↦ parisiValue Φ φ f γ Θ μ q m` on `s ×ˢ {m | ∀ j, 0 < m j}`. -/
theorem continuousOn_parisiValue {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ) {s : Set ℝ}
    (hΦ : ContinuousOn Φ s) (hΦ' : ContinuousOn (deriv Φ) s) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
      (s ×ˢ {m : Fin n → ℝ | ∀ j : Fin n, 0 < m j}) := by
  let D : Set (ℝ × (Fin n → ℝ)) := s ×ˢ {m : Fin n → ℝ | ∀ j : Fin n, 0 < m j}
  change ContinuousOn _ D
  have h1 : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ Φ p.1 - p.1 * deriv Φ p.1) D :=
    (hΦ.comp (continuousOn_fst (s := D)) fun _ hp ↦ hp.1).sub
      ((continuousOn_fst (s := D)).mul (hΦ'.comp (continuousOn_fst (s := D)) fun _ hp ↦ hp.1))
  have h2 : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiAux Φ φ f μ p.1 p.2 0 0) D := by
    rw [Metric.continuousOn_iff]
    intro p₀ hp₀ ε hε
    set B₀ : ℝ := |deriv Φ p₀.1| * Cφ + Cf
    set L : ℝ := ∑ j : Fin n, 2 * B₀ / p₀.2 j
    have hCφ : 0 ≤ Cφ := (abs_nonneg (φ 0)).trans (hφ_bdd 0)
    have hB₀ : 0 ≤ B₀ := add_nonneg (mul_nonneg (abs_nonneg _) hCφ)
      ((abs_nonneg _).trans (hf_bdd 0))
    have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg zero_le_two hB₀)
      (hp₀.2 j).le
    obtain ⟨δ₁, hδ₁, hball₁⟩ :=
      Metric.continuousOn_iff.mp hΦ' p₀.1 hp₀.1 (ε / (2 * (Cφ + 1))) (by positivity)
    set δ₂ : ℝ := ε / (2 * (L + 1))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun p hp hdist ↦ ?_⟩
    rw [Prod.dist_eq] at hdist
    have hdp₁ : dist p.1 p₀.1 < δ₁ :=
      (le_max_left _ _).trans_lt (lt_of_lt_of_le hdist (min_le_left _ _))
    have hdp₂ : dist p.2 p₀.2 < δ₂ :=
      (le_max_right _ _).trans_lt (lt_of_lt_of_le hdist (min_le_right _ _))
    have hq_lip := abs_parisiAux_q_sub_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ p.1 p₀.1 hp.2 0 0
    have hm_lip := abs_parisiAux_m_sub_le Φ hφ_meas hf_meas hφ_bdd hf_bdd μ p₀.1 hp₀.2 hp.2 0 0
    have hq_bd : |parisiAux Φ φ f μ p.1 p.2 0 0 - parisiAux Φ φ f μ p₀.1 p.2 0 0| < ε / 2 := by
      have hΦd := hball₁ p.1 hp.1 hdp₁
      rw [Real.dist_eq] at hΦd
      calc |parisiAux Φ φ f μ p.1 p.2 0 0 - parisiAux Φ φ f μ p₀.1 p.2 0 0|
          ≤ Cφ * |deriv Φ p.1 - deriv Φ p₀.1| := hq_lip
        _ < Cφ * (ε / (2 * (Cφ + 1))) + ε / (2 * (Cφ + 1)) := by
            linarith [mul_le_mul_of_nonneg_left hΦd.le hCφ,
              show 0 < ε / (2 * (Cφ + 1)) by positivity]
        _ = ε / 2 := by field_simp
    have hm_bd : |parisiAux Φ φ f μ p₀.1 p.2 0 0 - parisiAux Φ φ f μ p₀.1 p₀.2 0 0| < ε / 2 := by
      rw [abs_sub_comm]
      calc |parisiAux Φ φ f μ p₀.1 p₀.2 0 0 - parisiAux Φ φ f μ p₀.1 p.2 0 0|
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 ≤ j.1),
              (2 * B₀ / p₀.2 j) * |p₀.2 j - p.2 j| := hm_lip
        _ ≤ ∑ j : Fin n, (2 * B₀ / p₀.2 j) * dist p.2 p₀.2 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
              mul_nonneg (div_nonneg (mul_nonneg zero_le_two hB₀) (hp₀.2 j).le)
                (abs_nonneg _)).trans (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (by
                rw [abs_sub_comm]
                exact (norm_le_pi_norm (p.2 - p₀.2) j).trans_eq (dist_eq_norm p.2 p₀.2).symm)
                (div_nonneg (mul_nonneg zero_le_two hB₀) (hp₀.2 j).le))
        _ = L * dist p.2 p₀.2 := by rw [← Finset.sum_mul]
        _ < L * δ₂ + δ₂ := by
            linarith [mul_le_mul_of_nonneg_left hdp₂.le hL0, show 0 < δ₂ by positivity]
        _ = ε / 2 := by dsimp only [δ₂]; field_simp
    rw [Real.dist_eq]
    calc |parisiAux Φ φ f μ p.1 p.2 0 0 - parisiAux Φ φ f μ p₀.1 p₀.2 0 0|
        ≤ |parisiAux Φ φ f μ p.1 p.2 0 0 - parisiAux Φ φ f μ p₀.1 p.2 0 0| +
            |parisiAux Φ φ f μ p₀.1 p.2 0 0 - parisiAux Φ φ f μ p₀.1 p₀.2 0 0| :=
          abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hq_bd hm_bd
      _ = ε := add_halves ε
  have h3 : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ ∑ k : Fin n, γ k * Θ * Real.log 2 / p.2 k)
      D := by
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_const.div
      ((continuous_apply k).comp continuous_snd).continuousOn fun _ hp ↦ (hp.2 k).ne'
  have hsum : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦
      Φ p.1 - p.1 * deriv Φ p.1 + parisiAux Φ φ f μ p.1 p.2 0 0 +
        (∑ k : Fin n, γ k * Θ * Real.log 2 / p.2 k) - Θ * Real.log 2) D :=
    ((h1.add h2).add h3).sub continuousOn_const
  simpa only [parisiValue_def] using hsum

/-- Existence of a minimizer `(q̄, m̄)` of `parisiValue` on `[inf φ, sup φ] × parisiSimplex n`
(`main.tex:457`). -/
theorem exists_isMinOn_parisiValue {n : ℕ} (Φ : ℝ → ℝ) {φ f : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) (hf_meas : Measurable f)
    {Cφ Cf : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ Cφ) (hf_bdd : ∀ x, |f x| ≤ Cf)
    {γ : Fin n → ℝ} (hγ_pos : ∀ k : Fin n, 0 < γ k) {Θ : ℝ} (hΘ : 0 < Θ)
    (μ : Fin n → ProbabilityMeasure ℝ)
    (hΦ_cont : ContinuousOn Φ (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ))))
    (hΦ'_cont : ContinuousOn (deriv Φ) (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)))) :
    ∃ qm ∈ Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n,
      IsMinOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
        (Set.Icc (sInf (Set.range φ)) (sSup (Set.range φ)) ×ˢ parisiSimplex n) qm := by
  set a : ℝ := sInf (Set.range φ)
  set b : ℝ := sSup (Set.range φ)
  have hφ_ne : (Set.range φ).Nonempty := ⟨φ 0, 0, rfl⟩
  have hφ_bddB : BddBelow (Set.range φ) :=
    ⟨-Cφ, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hφ_bdd x)).1⟩
  have hφ_bddA : BddAbove (Set.range φ) :=
    ⟨Cφ, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hφ_bdd x)).2⟩
  have hab : a ≤ b := csInf_le_csSup hφ_ne hφ_bddB hφ_bddA
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  let ones : Fin n → ℝ := fun _ ↦ 1
  have hones_mem : ones ∈ parisiSimplex n := ones_mem_parisiSimplex n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcompact : IsCompact (Set.Icc a b ×ˢ parisiSimplex 0) := by
      have hsp : parisiSimplex 0 = {ones} := by
        ext m
        simp only [mem_parisiSimplex_iff, Set.mem_singleton_iff]
        exact ⟨fun _ ↦ Subsingleton.elim m ones,
          fun hm ↦ hm ▸ (mem_parisiSimplex_iff.mp hones_mem)⟩
      rw [hsp]
      exact isCompact_Icc.prod isCompact_singleton
    have hcont : ContinuousOn (fun p : ℝ × (Fin 0 → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
        (Set.Icc a b ×ˢ parisiSimplex 0) :=
      (continuousOn_parisiValue Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ hΦ_cont hΦ'_cont).mono
        fun _ hp ↦ ⟨hp.1, fun j ↦ parisiSimplex_pos hp.2 j⟩
    exact hcompact.exists_isMinOn ⟨(a, ones), ha_mem, hones_mem⟩ hcont
  · have hcomp_q : IsCompact (Set.Icc a b) := isCompact_Icc
    let baseQ : ℝ → ℝ := fun q ↦ Φ q - q * deriv Φ q - (|deriv Φ q| * Cφ + Cf)
    have hbaseQ_cont : ContinuousOn baseQ (Set.Icc a b) :=
      ((hΦ_cont.sub (continuousOn_id.mul hΦ'_cont)).sub
        ((continuous_abs.comp_continuousOn hΦ'_cont).mul continuousOn_const |>.add
          continuousOn_const))
    obtain ⟨q_min, hq_min_mem, hq_min⟩ :=
      hcomp_q.exists_isMinOn ⟨a, ha_mem⟩ hbaseQ_cont
    set L : ℝ := baseQ q_min
    set V₀ : ℝ := parisiValue Φ φ f γ Θ μ a ones
    set k0 : Fin n := ⟨0, hn⟩
    have hc_pos : 0 < γ k0 * Θ * Real.log 2 :=
      mul_pos (mul_pos (hγ_pos k0) hΘ) (Real.log_pos (by norm_num))
    set M : ℝ := |V₀ - L + Θ * Real.log 2| + 1
    set ε : ℝ := min (1 / 2) ((γ k0 * Θ * Real.log 2) / M)
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hc_pos (by positivity))
    have hε_le : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let Δε : Set (Fin n → ℝ) := {m ∈ parisiSimplex n | ε ≤ m k0}
    have hΔε_sub : Δε ⊆ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc ε 1 := by
      intro m hm j _
      have hm_s := mem_parisiSimplex_iff.mp hm.1
      exact ⟨hm.2.trans (hm_s.1 (Fin.mk_le_mk.mpr (Nat.zero_le _))), hm_s.2.2 j⟩
    have hΔε_closed : IsClosed Δε := by
      have heq : Δε = (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {m : Fin n → ℝ | m i ≤ m j}) ∩
          (⋂ k : Fin n, {m : Fin n → ℝ | ε ≤ m k}) ∩
          (⋂ k : Fin n, {m : Fin n → ℝ | m k ≤ 1}) ∩
          {m : Fin n → ℝ | ε ≤ m k0} := by
        ext m
        simp only [Δε, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_parisiSimplex_iff]
        constructor
        · rintro ⟨⟨hm_mono, _, hm_le1⟩, hεm⟩
          refine ⟨⟨⟨fun i j hij ↦ hm_mono hij, fun k ↦
            hεm.trans (hm_mono (Fin.mk_le_mk.mpr (Nat.zero_le k.1)))⟩, hm_le1⟩, hεm⟩
        · rintro ⟨⟨⟨hm_mono, hm_ε⟩, hm_le1⟩, hεm⟩
          exact ⟨⟨fun i j hij ↦ hm_mono i j hij, fun k ↦ hε_pos.trans_le (hm_ε k), hm_le1⟩, hεm⟩
      rw [heq]
      refine (((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply i) (continuous_apply j)).inter
        (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k))).inter
        (isClosed_iInter fun k ↦ isClosed_le (continuous_apply k) continuous_const)).inter
        (isClosed_le continuous_const (continuous_apply k0))
    have hΔε_compact : IsCompact Δε :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hΔε_closed hΔε_sub
    have hones_Δε : ones ∈ Δε := ⟨hones_mem, by simpa [ones] using hε_le⟩
    have hcont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ parisiValue Φ φ f γ Θ μ p.1 p.2)
        (Set.Icc a b ×ˢ Δε) :=
      (continuousOn_parisiValue Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ hΦ_cont hΦ'_cont).mono
        fun _ hp ↦ ⟨hp.1, fun j ↦ parisiSimplex_pos hp.2.1 j⟩
    obtain ⟨qm, hqm_mem, hqm_min⟩ :=
      (hcomp_q.prod hΔε_compact).exists_isMinOn ⟨(a, ones), ha_mem, hones_Δε⟩ hcont
    refine ⟨qm, ⟨hqm_mem.1, hqm_mem.2.1⟩, fun p hp ↦ ?_⟩
    by_cases hpε : ε ≤ p.2 k0
    · exact hqm_min ⟨hp.1, hp.2, hpε⟩
    · have hp_lt : p.2 k0 < ε := lt_of_not_ge hpε
      have hqm_le_v0 : parisiValue Φ φ f γ Θ μ qm.1 qm.2 ≤ V₀ := by
        dsimp only [V₀]
        exact hqm_min (a := (a, ones)) ⟨ha_mem, hones_Δε⟩
      have hlb := parisiValue_lower_bound Φ hφ_meas hf_meas hφ_bdd hf_bdd γ Θ μ p.1
        (fun j ↦ parisiSimplex_pos hp.2 j)
      have hsum_ge : γ k0 * Θ * Real.log 2 / p.2 k0 ≤
          ∑ k : Fin n, γ k * Θ * Real.log 2 / p.2 k :=
        Finset.single_le_sum (fun k _ ↦ div_nonneg
          (mul_nonneg (mul_nonneg (hγ_pos k).le hΘ.le) (Real.log_nonneg (by norm_num)))
          (parisiSimplex_pos hp.2 k).le) (Finset.mem_univ k0)
      have hdiv_gt : M < γ k0 * Θ * Real.log 2 / p.2 k0 := by
        have hε_le2 : ε ≤ (γ k0 * Θ * Real.log 2) / M := min_le_right _ _
        have hmp : p.2 k0 < (γ k0 * Θ * Real.log 2) / M := hp_lt.trans_le hε_le2
        exact (lt_div_iff₀ (parisiSimplex_pos hp.2 k0)).mpr (by
          have := (lt_div_iff₀ (by positivity : 0 < M)).mp hmp
          linarith)
      have hbase_ge : L ≤ baseQ p.1 := hq_min hp.1
      have hV0_le_p : V₀ ≤ parisiValue Φ φ f γ Θ μ p.1 p.2 := by
        have hM_ge : V₀ - L + Θ * Real.log 2 ≤ M := by
          dsimp only [M]
          linarith [le_abs_self (V₀ - L + Θ * Real.log 2)]
        dsimp only [baseQ] at hbase_ge
        linarith
      exact hqm_le_v0.trans hV0_le_p

end ParisiMinimizer

end Papers.arxiv_2401_13507
