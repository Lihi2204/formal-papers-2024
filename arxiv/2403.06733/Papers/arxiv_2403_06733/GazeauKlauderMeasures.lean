module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. G. Amosov, A. S. Mokeev, A. N. Pechen,
   "On the construction of a quantum channel corresponding to non-commutative graph for a qubit
   interacting with quantum oscillator", arXiv:2403.06733 (v1),
   https://arxiv.org/abs/2403.06733v1, DOI: https://doi.org/10.1134/S1995080221100036. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SquareRootKernel
public import Papers.arxiv_2403_06733.JaynesCummingsSpectrum

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Gazeau–Klauder Spectral Weights and Stieltjes Radial Moment Measures

This module formalizes the Gazeau–Klauder spectral gap weights `c_k^{(1)}`, `c_k^{(2)}`, entire
normalization series `N_1(x)^2`, `N_2(x)^2`, and Berg–Durán Stieltjes radial moment measures
`τ_1(x) dx` and `τ_2(x) dx` for Section 3 of G. G. Amosov, A. S. Mokeev, and A. N. Pechen,
*"On the construction of a quantum channel corresponding to non-commutative graph for a qubit
interacting with quantum oscillator"* (`arXiv:2403.06733v1`).

## Main declarations

- `Papers.arxiv_2403_06733.JCParams.upperGap`, `Papers.arxiv_2403_06733.JCParams.lowerGap`,
  `Papers.arxiv_2403_06733.JCParams.gkWeight1`, `Papers.arxiv_2403_06733.JCParams.gkWeight2`:
  strictly positive spectral step increments `J_{k+1} - J_0`, `S_{k+1+K₀} - S_{K₀}` and their
  factorial product weights `c_k^{(1)}, c_k^{(2)}`.
- `Papers.arxiv_2403_06733.JCParams.gkNormSq1`, `Papers.arxiv_2403_06733.JCParams.gkNormSq2`:
  entire Gazeau–Klauder normalization functions `N_1(x)^2`, `N_2(x)^2` continuous on `ℝ`.
- `Papers.arxiv_2403_06733.JCParams.gkRadialMeasure1`,
  `Papers.arxiv_2403_06733.JCParams.gkRadialMeasure2`: `σ`-finite Stieltjes radial measures
  `τ_1(x) dx`, `τ_2(x) dx` on `ℝ` built from `ProbabilityTheory.exists_probMeasure_nnreal_...`,
  satisfying exact moment normalization `∫ ((max x 0)^k / c_k^{(i)}) / N_i(x)^2 dτ_i = 1`.

## Source correspondence

Corresponds to Section 3 (`main.tex` lines 188–215) of `main.tex`
(`arXiv:2403.06733v1`).

## Formalization Notes

None in this module (uses the eigenenergy sequences from `JaynesCummingsSpectrum.lean`).
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Real Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2403_06733

namespace JCParams

section SpectralWeights

/-- Upper-branch shifted spectral gap `J_{k+1} - J_0 = E_{k + 2, +} - E_{1, +}` for `k ∈ ℕ`. -/
def upperGap (p : JCParams) (k : ℕ) : ℝ :=
  p.energyPlus (k + 2) - p.energyPlus 1

/-- Definitional unfolding of `JCParams.upperGap`. -/
theorem upperGap_def (p : JCParams) (k : ℕ) :
    p.upperGap k = p.energyPlus (k + 2) - p.energyPlus 1 :=
  rfl

/-- Lower-branch shifted spectral gap `S_{k + 1 + K₀} - S_{K₀} = E_{k + 1 + K₀, -} - E_{K₀, -}`
for `k ∈ ℕ`. -/
def lowerGap (p : JCParams) (k : ℕ) : ℝ :=
  p.energyMinus (k + 1 + p.thresholdK0) - p.energyMinus p.thresholdK0

/-- Definitional unfolding of `JCParams.lowerGap`. -/
theorem lowerGap_def (p : JCParams) (k : ℕ) :
    p.lowerGap k = p.energyMinus (k + 1 + p.thresholdK0) - p.energyMinus p.thresholdK0 :=
  rfl

/-- Linear lower bound `ω_f * (k + 1) ≤ upperGap k`. -/
theorem mul_succ_le_upperGap (p : JCParams) (k : ℕ) :
    p.ωf * ((k : ℝ) + 1) ≤ p.upperGap k := by
  rw [upperGap, energyPlus_def, energyPlus_def]
  have hrad : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((1 : ℕ) : ℝ)) ≤
      Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((k + 2 : ℕ) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    gcongr
    omega
  push_cast at hrad ⊢
  linarith

/-- Strict positivity `0 < upperGap k`. -/
theorem upperGap_pos (p : JCParams) (k : ℕ) : 0 < p.upperGap k :=
  lt_of_lt_of_le (mul_pos p.hωf (by positivity)) (p.mul_succ_le_upperGap k)

/-- Strict positivity `0 < lowerGap k`. -/
theorem lowerGap_pos (p : JCParams) (k : ℕ) : 0 < p.lowerGap k := by
  rw [lowerGap, sub_pos]
  have hmono := p.energyMinus_strictMono_from_K0 (Nat.succ_pos k)
  simpa using hmono

/-- Divergence `upperGap k → +∞` as `k → ∞`. -/
theorem tendsto_upperGap_atTop (p : JCParams) :
    Tendsto p.upperGap atTop atTop := by
  refine tendsto_atTop_mono p.mul_succ_le_upperGap ?_
  exact Tendsto.const_mul_atTop p.hωf
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

/-- Divergence `lowerGap k → +∞` as `k → ∞`. -/
theorem tendsto_lowerGap_atTop (p : JCParams) :
    Tendsto p.lowerGap atTop atTop := by
  have hbound : ∀ k : ℕ,
      p.ωf * ((k : ℝ) + 1) - (p.κ / 2) * Real.sqrt ((k : ℝ) + 1) ≤ p.lowerGap k := by
    intro k
    rw [lowerGap, energyMinus_def, energyMinus_def]
    have hrad : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((k + 1 + p.thresholdK0 : ℕ) : ℝ)) ≤
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (p.thresholdK0 : ℝ)) +
          p.κ * Real.sqrt ((k : ℝ) + 1) := by
      have h1 : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((k + 1 + p.thresholdK0 : ℕ) : ℝ)) =
          Real.sqrt ((p.detuning ^ 2 + p.κ ^ 2 * (p.thresholdK0 : ℝ)) +
            p.κ ^ 2 * ((k : ℝ) + 1)) := by
        congr 1; push_cast; ring
      have hsub : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := fun a b ha hb ↦ by
        rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
      rw [h1]
      calc
        Real.sqrt ((p.detuning ^ 2 + p.κ ^ 2 * (p.thresholdK0 : ℝ)) + p.κ ^ 2 * ((k : ℝ) + 1))
          ≤ Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (p.thresholdK0 : ℝ)) +
              Real.sqrt (p.κ ^ 2 * ((k : ℝ) + 1)) :=
            hsub _ _ (by positivity) (by positivity)
        _ = Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (p.thresholdK0 : ℝ)) +
              p.κ * Real.sqrt ((k : ℝ) + 1) := by
            rw [Real.sqrt_mul (sq_nonneg p.κ), Real.sqrt_sq p.hκ]
    push_cast at hrad ⊢
    linarith
  have hdom : ∀ᶠ k : ℕ in atTop, (p.ωf / 2) * ((k : ℝ) + 1) ≤ p.lowerGap k := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((p.κ / p.ωf) ^ 2)
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hkN : ((p.κ / p.ωf) ^ 2 : ℝ) < (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hsqrt_lt : p.κ / p.ωf ≤ Real.sqrt ((k : ℝ) + 1) :=
      (Real.lt_sqrt_of_sq_lt hkN).le
    have hmul : (p.κ / 2) * Real.sqrt ((k : ℝ) + 1) ≤ (p.ωf / 2) * ((k : ℝ) + 1) := by
      have h1 : p.κ ≤ Real.sqrt ((k : ℝ) + 1) * p.ωf := (div_le_iff₀ p.hωf).mp hsqrt_lt
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg ((k : ℝ) + 1))
      have hsq : Real.sqrt ((k : ℝ) + 1) * p.ωf * Real.sqrt ((k : ℝ) + 1) =
          p.ωf * (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by ring
      rw [hsq, Real.mul_self_sqrt (by positivity)] at h2
      linarith
    linarith [hbound k]
  refine tendsto_atTop_mono' atTop hdom ?_
  exact Tendsto.const_mul_atTop (half_pos p.hωf)
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

/-- Upper-branch Gazeau–Klauder factorial weight `c_k^{(1)} = ∏_{j < k} (J_{j+1} - J_0)`. -/
def gkWeight1 (p : JCParams) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, p.upperGap j

/-- Definitional unfolding of `JCParams.gkWeight1`. -/
theorem gkWeight1_def (p : JCParams) (k : ℕ) :
    p.gkWeight1 k = ∏ j ∈ Finset.range k, p.upperGap j :=
  rfl

/-- Lower-branch Gazeau–Klauder factorial weight
`c_k^{(2)} = ∏_{j < k} (S_{j + 1 + K₀} - S_{K₀})`. -/
def gkWeight2 (p : JCParams) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, p.lowerGap j

/-- Definitional unfolding of `JCParams.gkWeight2`. -/
theorem gkWeight2_def (p : JCParams) (k : ℕ) :
    p.gkWeight2 k = ∏ j ∈ Finset.range k, p.lowerGap j :=
  rfl

@[simp]
theorem gkWeight1_zero (p : JCParams) : p.gkWeight1 0 = 1 := by simp [gkWeight1]

@[simp]
theorem gkWeight2_zero (p : JCParams) : p.gkWeight2 0 = 1 := by simp [gkWeight2]

/-- Step identity `c_{k+1}^{(1)} = c_k^{(1)} * (J_{k+1} - J_0)`. -/
theorem gkWeight1_succ (p : JCParams) (k : ℕ) :
    p.gkWeight1 (k + 1) = p.gkWeight1 k * p.upperGap k :=
  Finset.prod_range_succ _ k

/-- Step identity `c_{k+1}^{(2)} = c_k^{(2)} * (S_{k + 1 + K₀} - S_{K₀})`. -/
theorem gkWeight2_succ (p : JCParams) (k : ℕ) :
    p.gkWeight2 (k + 1) = p.gkWeight2 k * p.lowerGap k :=
  Finset.prod_range_succ _ k

/-- Strict positivity `0 < c_k^{(1)}`. -/
theorem gkWeight1_pos (p : JCParams) (k : ℕ) : 0 < p.gkWeight1 k :=
  Finset.prod_pos fun j _ ↦ p.upperGap_pos j

/-- Strict positivity `0 < c_k^{(2)}`. -/
theorem gkWeight2_pos (p : JCParams) (k : ℕ) : 0 < p.gkWeight2 k :=
  Finset.prod_pos fun j _ ↦ p.lowerGap_pos j

end SpectralWeights

section StieltjesRadialMeasures

private lemma sqrt_detuning_sq_add_mul (p : JCParams) (hκpos : 0 < p.κ) (s : ℝ)
    (_hs : 0 ≤ s) :
    Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * s) =
      p.κ * Real.sqrt (s + p.detuning ^ 2 / p.κ ^ 2) := by
  have hκ_ne : p.κ ≠ 0 := hκpos.ne'
  have hfactor : p.detuning ^ 2 + p.κ ^ 2 * s = p.κ ^ 2 * (s + p.detuning ^ 2 / p.κ ^ 2) := by
    field_simp [hκ_ne]; ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg p.κ), Real.sqrt_sq hκpos.le]

/-- Existence of a Berg–Durán Stieltjes probability measure on `ℝ≥0` matching `gkWeight1`. -/
theorem exists_probMeasure_upperGap (p : JCParams) :
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) ρ ∧
        ∫ x : ℝ≥0, (x : ℝ) ^ n ∂ρ = p.gkWeight1 n := by
  by_cases hκ : p.κ = 0
  · obtain ⟨ρ, hprob, hmom⟩ :=
      ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq_const_mul_succ p.hωf
    refine ⟨ρ, hprob, fun n ↦ ⟨(hmom n).1, ?_⟩⟩
    rw [(hmom n).2, gkWeight1]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [upperGap, energyPlus_def, energyPlus_def, hκ]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    push_cast; ring
  · have hκpos : 0 < p.κ := lt_of_le_of_ne p.hκ (Ne.symm hκ)
    let c : ℝ := 2 + p.detuning ^ 2 / p.κ ^ 2
    let r : ℝ := Real.sqrt (1 + p.detuning ^ 2 / p.κ ^ 2)
    let a₁ : ℝ := r
    let a₂ : ℝ := -r - p.κ / (2 * p.ωf)
    have hc : 0 < c := by positivity
    have ha₁ : a₁ < Real.sqrt c := by
      dsimp [a₁, r, c]
      apply Real.sqrt_lt_sqrt (by positivity)
      linarith
    have ha₂ : a₂ < Real.sqrt c := by
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hdiv_pos : 0 < p.κ / (2 * p.ωf) := by have := p.hωf; positivity
      have ha₂_neg : a₂ < 0 := by dsimp [a₂]; linarith
      exact ha₂_neg.trans (Real.sqrt_pos.mpr hc)
    obtain ⟨ρ, hprob, hmom⟩ :=
      ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq_inv_sqrt_add_sub_mul_sub
        p.hωf hc ha₁ ha₂
    refine ⟨ρ, hprob, fun n ↦ ⟨(hmom n).1, ?_⟩⟩
    rw [(hmom n).2, gkWeight1]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hsq_r : r ^ 2 = 1 + p.detuning ^ 2 / p.κ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq_kc : Real.sqrt ((k : ℝ) + c) ^ 2 = (k : ℝ) + c := Real.sq_sqrt (by positivity)
    have hrad_k : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((k + 2 : ℕ) : ℝ)) =
        p.κ * Real.sqrt ((k : ℝ) + c) := by
      rw [p.sqrt_detuning_sq_add_mul hκpos ((k + 2 : ℕ) : ℝ) (Nat.cast_nonneg _)]
      congr 2; dsimp [c]; push_cast; ring
    have hrad_1 : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((1 : ℕ) : ℝ)) = p.κ * r := by
      rw [p.sqrt_detuning_sq_add_mul hκpos ((1 : ℕ) : ℝ) (Nat.cast_nonneg _)]
      dsimp [r]; push_cast; rfl
    rw [upperGap, energyPlus_def, energyPlus_def, hrad_k, hrad_1]
    dsimp [a₁, a₂]
    have hexpand :
        p.ωf * ((Real.sqrt ((k : ℝ) + c) - r) *
          (Real.sqrt ((k : ℝ) + c) - (-r - p.κ / (2 * p.ωf)))) =
        p.ωf * (Real.sqrt ((k : ℝ) + c) ^ 2 - r ^ 2) +
          (p.κ / 2) * (Real.sqrt ((k : ℝ) + c) - r) := by
      field_simp [p.hωf.ne']; ring
    rw [hexpand, hsq_kc, hsq_r]
    dsimp [c]; push_cast; ring

/-- Existence of a Berg–Durán Stieltjes probability measure on `ℝ≥0` matching `gkWeight2`. -/
theorem exists_probMeasure_lowerGap (p : JCParams) :
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) ρ ∧
        ∫ x : ℝ≥0, (x : ℝ) ^ n ∂ρ = p.gkWeight2 n := by
  by_cases hκ : p.κ = 0
  · obtain ⟨ρ, hprob, hmom⟩ :=
      ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq_const_mul_succ p.hωf
    refine ⟨ρ, hprob, fun n ↦ ⟨(hmom n).1, ?_⟩⟩
    rw [(hmom n).2, gkWeight2]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [lowerGap, energyMinus_def, energyMinus_def, hκ]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    push_cast; ring
  · have hκpos : 0 < p.κ := lt_of_le_of_ne p.hκ (Ne.symm hκ)
    let K₀ := p.thresholdK0
    let c : ℝ := (K₀ : ℝ) + 1 + p.detuning ^ 2 / p.κ ^ 2
    let r : ℝ := Real.sqrt ((K₀ : ℝ) + p.detuning ^ 2 / p.κ ^ 2)
    let a₁ : ℝ := r
    let a₂ : ℝ := p.κ / (2 * p.ωf) - r
    have hc : 0 < c := by positivity
    have ha₁ : a₁ < Real.sqrt c := by
      dsimp [a₁, r, c]
      apply Real.sqrt_lt_sqrt (by positivity)
      linarith
    have ha₂ : a₂ < Real.sqrt c := by
      have hcond := p.satisfiesThresholdCond_mono p.thresholdM0_spec p.thresholdM0_le_thresholdK0
      change (if p.κ = 0 then True
        else (Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((K₀ + 1 : ℕ) : ℝ)) +
          Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (K₀ : ℝ)))⁻¹ < 2 * p.ωf / p.κ ^ 2) at hcond
      simp only [hκ, ↓reduceIte] at hcond
      have hrad_succ : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((K₀ + 1 : ℕ) : ℝ)) =
          p.κ * Real.sqrt c := by
        rw [p.sqrt_detuning_sq_add_mul hκpos ((K₀ + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)]
        congr 2; dsimp [c, K₀]; push_cast; ring
      have hrad_0 : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (K₀ : ℝ)) = p.κ * r :=
        p.sqrt_detuning_sq_add_mul hκpos (K₀ : ℝ) (Nat.cast_nonneg _)
      change (Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((K₀ + 1 : ℕ) : ℝ)) +
        Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (K₀ : ℝ)))⁻¹ < 2 * p.ωf / p.κ ^ 2 at hcond
      rw [hrad_succ, hrad_0] at hcond
      have hsum_pos : 0 < Real.sqrt c + r := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hc)
        (Real.sqrt_nonneg _)
      have hden_pos : 0 < p.κ * Real.sqrt c + p.κ * r := by
        rw [← mul_add]; exact mul_pos hκpos hsum_pos
      have hprod := (inv_lt_iff_one_lt_mul₀ hden_pos).mp hcond
      have hsimp : (2 * p.ωf / p.κ ^ 2) * (p.κ * Real.sqrt c + p.κ * r) =
          (2 * p.ωf / p.κ) * (Real.sqrt c + r) := by
        field_simp [hκ]
      rw [hsimp] at hprod
      have h2ω : 0 < p.κ / (2 * p.ωf) := by have := p.hωf; positivity
      have hmul := mul_lt_mul_of_pos_left hprod h2ω
      have hcancel : (p.κ / (2 * p.ωf)) * ((2 * p.ωf / p.κ) * (Real.sqrt c + r)) =
          Real.sqrt c + r := by
        field_simp [hκ, p.hωf.ne']
      rw [mul_one, hcancel] at hmul
      dsimp [a₂]; linarith
    obtain ⟨ρ, hprob, hmom⟩ :=
      ProbabilityTheory.exists_probMeasure_nnreal_recipFactorialSeq_inv_sqrt_add_sub_mul_sub
        p.hωf hc ha₁ ha₂
    refine ⟨ρ, hprob, fun n ↦ ⟨(hmom n).1, ?_⟩⟩
    rw [(hmom n).2, gkWeight2]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hsq_r : r ^ 2 = (K₀ : ℝ) + p.detuning ^ 2 / p.κ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq_kc : Real.sqrt ((k : ℝ) + c) ^ 2 = (k : ℝ) + c := Real.sq_sqrt (by positivity)
    have hrad_k : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * ((k + 1 + K₀ : ℕ) : ℝ)) =
        p.κ * Real.sqrt ((k : ℝ) + c) := by
      rw [p.sqrt_detuning_sq_add_mul hκpos ((k + 1 + K₀ : ℕ) : ℝ) (Nat.cast_nonneg _)]
      congr 2; dsimp [c, K₀]; push_cast; ring
    have hrad_0 : Real.sqrt (p.detuning ^ 2 + p.κ ^ 2 * (K₀ : ℝ)) = p.κ * r :=
      p.sqrt_detuning_sq_add_mul hκpos (K₀ : ℝ) (Nat.cast_nonneg _)
    change p.ωf * ((Real.sqrt ((k : ℝ) + c) - a₁) * (Real.sqrt ((k : ℝ) + c) - a₂)) =
      p.energyMinus (k + 1 + K₀) - p.energyMinus K₀
    rw [energyMinus_def, energyMinus_def, hrad_k, hrad_0]
    dsimp [a₁, a₂]
    have hexpand :
        p.ωf * ((Real.sqrt ((k : ℝ) + c) - r) *
          (Real.sqrt ((k : ℝ) + c) - (p.κ / (2 * p.ωf) - r))) =
        p.ωf * (Real.sqrt ((k : ℝ) + c) ^ 2 - r ^ 2) -
          (p.κ / 2) * (Real.sqrt ((k : ℝ) + c) - r) := by
      field_simp [p.hωf.ne']; ring
    rw [hexpand, hsq_kc, hsq_r]
    dsimp [c]; push_cast; ring

/-- Summability of `k ↦ r ^ k / d_k` whenever `d_k = ∏_{j < k} g_j` with `g_j > 0` and
`g_j → +∞`. -/
lemma summable_pow_div_prod {g : ℕ → ℝ} (hg_pos : ∀ k, 0 < g k)
    (hg_top : Tendsto g atTop atTop) (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun k : ℕ ↦ r ^ k / ∏ j ∈ Finset.range k, g j) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hcongr : (fun k : ℕ ↦ (0 : ℝ) ^ k / ∏ j ∈ Finset.range k, g j) =
        fun k : ℕ ↦ if k = 0 then 1 else 0 := by
      ext k; rcases k with _ | k <;> simp
    rw [hcongr]
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp at hk; simp [hk]
  · refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one ?_ ?_
    · refine Filter.Eventually.of_forall fun k ↦ ?_
      exact (div_pos (pow_pos hr_pos k) (Finset.prod_pos fun j _ ↦ hg_pos j)).ne'
    · have hratio : (fun n : ℕ ↦
          ‖r ^ (n + 1) / ∏ j ∈ Finset.range (n + 1), g j‖ /
            ‖r ^ n / ∏ j ∈ Finset.range n, g j‖) =
          fun n : ℕ ↦ r / g n := by
        ext n
        have hp1 : 0 < r ^ (n + 1) / ∏ j ∈ Finset.range (n + 1), g j :=
          div_pos (pow_pos hr_pos _) (Finset.prod_pos fun j _ ↦ hg_pos j)
        have hp0 : 0 < r ^ n / ∏ j ∈ Finset.range n, g j :=
          div_pos (pow_pos hr_pos _) (Finset.prod_pos fun j _ ↦ hg_pos j)
        rw [Real.norm_of_nonneg hp1.le, Real.norm_of_nonneg hp0.le,
          Finset.prod_range_succ, pow_succ]
        have hpr_ne : (∏ j ∈ Finset.range n, g j) ≠ 0 :=
          (Finset.prod_pos fun j _ ↦ hg_pos j).ne'
        have hrn_ne : r ^ n ≠ 0 := (pow_pos hr_pos n).ne'
        have hgn_ne : g n ≠ 0 := (hg_pos n).ne'
        field_simp [hpr_ne, hrn_ne, hgn_ne]
      rw [hratio]
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := r)).mul (tendsto_inv_atTop_zero.comp hg_top)

/-- Summability of the upper Gazeau–Klauder normalization series for every `x : ℝ`. -/
theorem summable_gkNormSeries1 (p : JCParams) (x : ℝ) :
    Summable (fun k : ℕ ↦ (max x 0) ^ k / p.gkWeight1 k) :=
  summable_pow_div_prod p.upperGap_pos p.tendsto_upperGap_atTop (max x 0) (le_max_right x 0)

/-- Summability of the lower Gazeau–Klauder normalization series for every `x : ℝ`. -/
theorem summable_gkNormSeries2 (p : JCParams) (x : ℝ) :
    Summable (fun k : ℕ ↦ (max x 0) ^ k / p.gkWeight2 k) :=
  summable_pow_div_prod p.lowerGap_pos p.tendsto_lowerGap_atTop (max x 0) (le_max_right x 0)

/-- Upper Gazeau–Klauder squared normalization factor
`N_1(x)^2 = ∑_{k=0}^∞ (max x 0)^k / c_k^{(1)}`. -/
def gkNormSq1 (p : JCParams) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (max x 0) ^ k / p.gkWeight1 k

/-- Definitional unfolding of `JCParams.gkNormSq1`. -/
theorem gkNormSq1_def (p : JCParams) (x : ℝ) :
    p.gkNormSq1 x = ∑' k : ℕ, (max x 0) ^ k / p.gkWeight1 k :=
  rfl

/-- Lower Gazeau–Klauder squared normalization factor
`N_2(x)^2 = ∑_{k=0}^∞ (max x 0)^k / c_k^{(2)}`. -/
def gkNormSq2 (p : JCParams) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (max x 0) ^ k / p.gkWeight2 k

/-- Definitional unfolding of `JCParams.gkNormSq2`. -/
theorem gkNormSq2_def (p : JCParams) (x : ℝ) :
    p.gkNormSq2 x = ∑' k : ℕ, (max x 0) ^ k / p.gkWeight2 k :=
  rfl

/-- Lower bound `1 ≤ gkNormSq1 x`. -/
theorem one_le_gkNormSq1 (p : JCParams) (x : ℝ) : 1 ≤ p.gkNormSq1 x := by
  rw [gkNormSq1]
  have h0 : ((max x 0) ^ 0 / p.gkWeight1 0) = 1 := by simp
  rw [← h0]
  exact (p.summable_gkNormSeries1 x).le_tsum 0 fun k _ ↦
    div_nonneg (pow_nonneg (le_max_right x 0) k) (p.gkWeight1_pos k).le

/-- Lower bound `1 ≤ gkNormSq2 x`. -/
theorem one_le_gkNormSq2 (p : JCParams) (x : ℝ) : 1 ≤ p.gkNormSq2 x := by
  rw [gkNormSq2]
  have h0 : ((max x 0) ^ 0 / p.gkWeight2 0) = 1 := by simp
  rw [← h0]
  exact (p.summable_gkNormSeries2 x).le_tsum 0 fun k _ ↦
    div_nonneg (pow_nonneg (le_max_right x 0) k) (p.gkWeight2_pos k).le

/-- Strict positivity `0 < gkNormSq1 x`. -/
theorem gkNormSq1_pos (p : JCParams) (x : ℝ) : 0 < p.gkNormSq1 x :=
  lt_of_lt_of_le zero_lt_one (p.one_le_gkNormSq1 x)

/-- Strict positivity `0 < gkNormSq2 x`. -/
theorem gkNormSq2_pos (p : JCParams) (x : ℝ) : 0 < p.gkNormSq2 x :=
  lt_of_lt_of_le zero_lt_one (p.one_le_gkNormSq2 x)

/-- Monotonicity of `gkNormSq1` on `ℝ`. -/
theorem gkNormSq1_mono (p : JCParams) : Monotone p.gkNormSq1 := by
  intro x₁ x₂ hx
  rw [gkNormSq1, gkNormSq1]
  exact (p.summable_gkNormSeries1 x₁).tsum_le_tsum
    (fun k ↦ div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_max_right x₁ 0) (max_le_max_right 0 hx) k)
      (p.gkWeight1_pos k).le)
    (p.summable_gkNormSeries1 x₂)

/-- Monotonicity of `gkNormSq2` on `ℝ`. -/
theorem gkNormSq2_mono (p : JCParams) : Monotone p.gkNormSq2 := by
  intro x₁ x₂ hx
  rw [gkNormSq2, gkNormSq2]
  exact (p.summable_gkNormSeries2 x₁).tsum_le_tsum
    (fun k ↦ div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_max_right x₁ 0) (max_le_max_right 0 hx) k)
      (p.gkWeight2_pos k).le)
    (p.summable_gkNormSeries2 x₂)

private lemma continuous_tsum_pow_max {w : ℕ → ℝ} (hw_pos : ∀ k, 0 < w k)
    (hsumm : ∀ R : ℝ, Summable (fun k : ℕ ↦ (max R 0) ^ k / w k)) :
    Continuous (fun x : ℝ ↦ ∑' k : ℕ, (max x 0) ^ k / w k) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hcont_Iic : ContinuousOn (fun x : ℝ ↦ ∑' k : ℕ, (max x 0) ^ k / w k)
      (Set.Iic (x₀ + 1)) := by
    refine continuousOn_tsum (fun k ↦ ?_) (hsumm (x₀ + 1)) (fun k x hx ↦ ?_)
    · exact ((continuous_id.max continuous_const).pow k).continuousOn.div_const (w k)
    · have hnn : 0 ≤ (max x 0) ^ k / w k :=
        div_nonneg (pow_nonneg (le_max_right x 0) k) (hw_pos k).le
      rw [Real.norm_of_nonneg hnn]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (le_max_right x 0) (max_le_max_right 0 hx) k)
        (hw_pos k).le
  exact hcont_Iic.continuousAt (Iic_mem_nhds (by linarith))

/-- Continuity of `gkNormSq1` on `ℝ`. -/
theorem continuous_gkNormSq1 (p : JCParams) : Continuous p.gkNormSq1 :=
  continuous_tsum_pow_max p.gkWeight1_pos p.summable_gkNormSeries1

/-- Continuity of `gkNormSq2` on `ℝ`. -/
theorem continuous_gkNormSq2 (p : JCParams) : Continuous p.gkNormSq2 :=
  continuous_tsum_pow_max p.gkWeight2_pos p.summable_gkNormSeries2

/-- Base Berg–Durán Stieltjes probability measure `ρ₁` on `ℝ≥0` whose `n`-th moment equals
`gkWeight1 n`. -/
def gkBaseProb1 (p : JCParams) : Measure ℝ≥0 :=
  p.exists_probMeasure_upperGap.choose

/-- Base Berg–Durán Stieltjes probability measure `ρ₂` on `ℝ≥0` whose `n`-th moment equals
`gkWeight2 n`. -/
def gkBaseProb2 (p : JCParams) : Measure ℝ≥0 :=
  p.exists_probMeasure_lowerGap.choose

/-- `gkBaseProb1` is a Borel probability measure on `ℝ≥0`. -/
instance instIsProbabilityMeasureGkBaseProb1 (p : JCParams) :
    IsProbabilityMeasure p.gkBaseProb1 :=
  p.exists_probMeasure_upperGap.choose_spec.1

/-- `gkBaseProb2` is a Borel probability measure on `ℝ≥0`. -/
instance instIsProbabilityMeasureGkBaseProb2 (p : JCParams) :
    IsProbabilityMeasure p.gkBaseProb2 :=
  p.exists_probMeasure_lowerGap.choose_spec.1

/-- Integrability of `u ↦ u ^ k` against `gkBaseProb1`. -/
theorem integrable_pow_gkBaseProb1 (p : JCParams) (k : ℕ) :
    Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ k) p.gkBaseProb1 :=
  (p.exists_probMeasure_upperGap.choose_spec.2 k).1

/-- Exact `k`-th moment `∫ u ^ k d(gkBaseProb1) = c_k^{(1)}`. -/
theorem integral_pow_gkBaseProb1 (p : JCParams) (k : ℕ) :
    ∫ u : ℝ≥0, (u : ℝ) ^ k ∂p.gkBaseProb1 = p.gkWeight1 k :=
  (p.exists_probMeasure_upperGap.choose_spec.2 k).2

/-- Integrability of `u ↦ u ^ k` against `gkBaseProb2`. -/
theorem integrable_pow_gkBaseProb2 (p : JCParams) (k : ℕ) :
    Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ k) p.gkBaseProb2 :=
  (p.exists_probMeasure_lowerGap.choose_spec.2 k).1

/-- Exact `k`-th moment `∫ u ^ k d(gkBaseProb2) = c_k^{(2)}`. -/
theorem integral_pow_gkBaseProb2 (p : JCParams) (k : ℕ) :
    ∫ u : ℝ≥0, (u : ℝ) ^ k ∂p.gkBaseProb2 = p.gkWeight2 k :=
  (p.exists_probMeasure_lowerGap.choose_spec.2 k).2

/-- Upper Gazeau–Klauder radial measure `τ₁(x) dx` on `ℝ`, obtained by pushing `gkBaseProb1`
forward to `ℝ` and weighting by `N_1(x)^2 = gkNormSq1 x`. -/
def gkRadialMeasure1 (p : JCParams) : Measure ℝ :=
  (p.gkBaseProb1.map ((↑) : ℝ≥0 → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p.gkNormSq1 x))

/-- Definitional unfolding of `JCParams.gkRadialMeasure1`. -/
theorem gkRadialMeasure1_def (p : JCParams) :
    p.gkRadialMeasure1 =
      (p.gkBaseProb1.map ((↑) : ℝ≥0 → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p.gkNormSq1 x)) :=
  rfl

/-- Lower Gazeau–Klauder radial measure `τ₂(x) dx` on `ℝ`, obtained by pushing `gkBaseProb2`
forward to `ℝ` and weighting by `N_2(x)^2 = gkNormSq2 x`. -/
def gkRadialMeasure2 (p : JCParams) : Measure ℝ :=
  (p.gkBaseProb2.map ((↑) : ℝ≥0 → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p.gkNormSq2 x))

/-- Definitional unfolding of `JCParams.gkRadialMeasure2`. -/
theorem gkRadialMeasure2_def (p : JCParams) :
    p.gkRadialMeasure2 =
      (p.gkBaseProb2.map ((↑) : ℝ≥0 → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p.gkNormSq2 x)) :=
  rfl

private lemma sigmaFinite_withDensity_mono (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {N : ℝ → ℝ} (_hN_meas : Measurable N) (hN_mono : Monotone N) :
    SigmaFinite (μ.withDensity (fun x ↦ ENNReal.ofReal (N x))) := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ Set.Iic (n : ℝ)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [withDensity_apply _ measurableSet_Iic]
      calc
        ∫⁻ x in Set.Iic (n : ℝ), ENNReal.ofReal (N x) ∂μ
          ≤ ∫⁻ _ in Set.Iic (n : ℝ), ENNReal.ofReal (N (n : ℝ)) ∂μ := by
              refine setLIntegral_mono measurable_const fun x hx ↦ ?_
              exact ENNReal.ofReal_le_ofReal (hN_mono hx)
        _ = ENNReal.ofReal (N (n : ℝ)) * μ (Set.Iic (n : ℝ)) := by simp
        _ ≤ ENNReal.ofReal (N (n : ℝ)) * 1 := by
              gcongr
              calc μ (Set.Iic (n : ℝ)) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
              _ = 1 := measure_univ
        _ < ⊤ := by simp
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hn⟩ }⟩⟩

/-- `gkRadialMeasure1` is `σ`-finite on `ℝ`. -/
instance instSigmaFiniteGkRadialMeasure1 (p : JCParams) : SigmaFinite p.gkRadialMeasure1 := by
  have hprob : IsProbabilityMeasure (p.gkBaseProb1.map ((↑) : ℝ≥0 → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff NNReal.continuous_coe.measurable.aemeasurable).mpr
      inferInstance
  exact sigmaFinite_withDensity_mono _ p.continuous_gkNormSq1.measurable p.gkNormSq1_mono

/-- `gkRadialMeasure2` is `σ`-finite on `ℝ`. -/
instance instSigmaFiniteGkRadialMeasure2 (p : JCParams) : SigmaFinite p.gkRadialMeasure2 := by
  have hprob : IsProbabilityMeasure (p.gkBaseProb2.map ((↑) : ℝ≥0 → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff NNReal.continuous_coe.measurable.aemeasurable).mpr
      inferInstance
  exact sigmaFinite_withDensity_mono _ p.continuous_gkNormSq2.measurable p.gkNormSq2_mono

private lemma radial_moment_identity {ρ : Measure ℝ≥0}
    {w : ℕ → ℝ} (hw_pos : ∀ k, 0 < w k)
    (hint : ∀ k, Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ k) ρ)
    (hmom : ∀ k, ∫ u : ℝ≥0, (u : ℝ) ^ k ∂ρ = w k)
    {N : ℝ → ℝ} (hN_cont : Continuous N) (hN_pos : ∀ x, 0 < N x) :
    ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ ((max x 0) ^ k / w k) / N x)
        ((ρ.map ((↑) : ℝ≥0 → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (N x))) ∧
      ∫ x : ℝ, ((max x 0) ^ k / w k) / N x
        ∂((ρ.map ((↑) : ℝ≥0 → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (N x))) = 1 := by
  intro k
  let μ₀ := ρ.map ((↑) : ℝ≥0 → ℝ)
  let fk : ℝ → ℝ := fun x ↦ (max x 0) ^ k / w k
  have hfk_cont : Continuous fk :=
    (((continuous_id.max continuous_const).pow k).div_const (w k))
  have hN_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (N x)) :=
    ENNReal.measurable_ofReal.comp hN_cont.measurable
  have hN_lt_top : ∀ᵐ x ∂μ₀, ENNReal.ofReal (N x) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hprod_eq : (fun x : ℝ ↦ (fk x / N x) * (ENNReal.ofReal (N x)).toReal) = fk := by
    ext x
    rw [ENNReal.toReal_ofReal (hN_pos x).le, div_mul_cancel₀ _ (hN_pos x).ne']
  have hint_map : Integrable fk μ₀ := by
    dsimp [μ₀]
    rw [integrable_map_measure hfk_cont.aestronglyMeasurable
      NNReal.continuous_coe.measurable.aemeasurable]
    have hcomp : (fk ∘ ((↑) : ℝ≥0 → ℝ)) = fun u : ℝ≥0 ↦ (u : ℝ) ^ k / w k := by
      ext u; simp [fk]
    rw [hcomp]
    exact (hint k).div_const (w k)
  constructor
  · change Integrable (fun x : ℝ ↦ fk x / N x) _
    rw [integrable_withDensity_iff hN_meas hN_lt_top, hprod_eq]
    exact hint_map
  · change ∫ x : ℝ, fk x / N x ∂_ = 1
    rw [integral_withDensity_eq_integral_toReal_smul hN_meas hN_lt_top]
    have hsmul : (fun x : ℝ ↦ (ENNReal.ofReal (N x)).toReal • (fk x / N x)) = fk := by
      ext x
      rw [smul_eq_mul, mul_comm, ENNReal.toReal_ofReal (hN_pos x).le,
        div_mul_cancel₀ _ (hN_pos x).ne']
    rw [hsmul]
    dsimp [μ₀]
    rw [integral_map NNReal.continuous_coe.measurable.aemeasurable hfk_cont.aestronglyMeasurable]
    have hcomp : (fun u : ℝ≥0 ↦ fk (u : ℝ)) = fun u : ℝ≥0 ↦ (u : ℝ) ^ k / w k := by
      ext u; simp [fk]
    rw [hcomp, integral_div, hmom k, div_self (hw_pos k).ne']

/-- Exact Gazeau–Klauder radial moment identity for `τ₁`:
`∫ ((max x 0)^k / c_k^{(1)}) / N_1(x)^2 dτ₁(x) = 1`. -/
theorem integrable_and_integral_gkRadialMeasure1 (p : JCParams) (k : ℕ) :
    Integrable (fun x : ℝ ↦ ((max x 0) ^ k / p.gkWeight1 k) / p.gkNormSq1 x) p.gkRadialMeasure1 ∧
      ∫ x : ℝ, ((max x 0) ^ k / p.gkWeight1 k) / p.gkNormSq1 x ∂p.gkRadialMeasure1 = 1 :=
  radial_moment_identity p.gkWeight1_pos p.integrable_pow_gkBaseProb1 p.integral_pow_gkBaseProb1
    p.continuous_gkNormSq1 p.gkNormSq1_pos k

/-- Exact Gazeau–Klauder radial moment identity for `τ₂`:
`∫ ((max x 0)^k / c_k^{(2)}) / N_2(x)^2 dτ₂(x) = 1`. -/
theorem integrable_and_integral_gkRadialMeasure2 (p : JCParams) (k : ℕ) :
    Integrable (fun x : ℝ ↦ ((max x 0) ^ k / p.gkWeight2 k) / p.gkNormSq2 x) p.gkRadialMeasure2 ∧
      ∫ x : ℝ, ((max x 0) ^ k / p.gkWeight2 k) / p.gkNormSq2 x ∂p.gkRadialMeasure2 = 1 :=
  radial_moment_identity p.gkWeight2_pos p.integrable_pow_gkBaseProb2 p.integral_pow_gkBaseProb2
    p.continuous_gkNormSq2 p.gkNormSq2_pos k

end StieltjesRadialMeasures

end JCParams

end Papers.arxiv_2403_06733

end
