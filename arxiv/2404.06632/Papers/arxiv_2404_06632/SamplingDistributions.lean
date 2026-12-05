

/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Johnson, Lampros Gavalakis, Ioannis
   Kontoyiannis, "Relative entropy bounds for sampling with and without replacement",
   arXiv:2404.06632v2, https://arxiv.org/abs/2404.06632v2, DOI: https://doi.org/10.1017/jpr.2025.27.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import TauCeti.Probability.Distributions.Hypergeometric.Moments
public import TauCeti.Probability.Distributions.Multinomial.Moments
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Moments
public import TauCeti.Probability.PopulationSampling.Finite

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Sampling Without vs. With Replacement: Relative Entropy, Symmetries, and Moments

Foundational sampling laws, symmetries, hypergeometric moments, and divergence inequalities for
Oliver Johnson, Lampros Gavalakis, and Ioannis Kontoyiannis, *Relative entropy bounds for sampling
with and without replacement* (arXiv:2404.06632v2), polymorphic over any finite colour alphabet `ι`
(`[Fintype ι]`).

All declarations reside in `namespace Papers.arxiv_2404_06632`.

## Main declarations

* `empiricalSimplex`, `urnWithReplacementMeasure`, `samplingKLDiv`, `samplingRelEntropy`:
  with-replacement count law and KL divergence `D(n, k, ℓ)` (`samplingKLDiv_ne_top`,
  `samplingRelEntropy_eq_sum`, Pinsker and Bretagnolle–Huber bounds).
* `samplingKLDiv_comp_equiv`, `samplingRelEntropy_comp_equiv`,
  `multivariateHypergeometricMeasure_real_singleton_sub`,
  `integral_descFactorial_multivariateHypergeometricMeasure`,
  `hypergeomCenteredMoment`, `hypergeomCenteredMoment_two`,
  `hypergeomCenteredMoment_three`: symmetries and exact hypergeometric moments.

## Source correspondence

`main.tex`:
* Equations (1), (2), (4), (5), Bretagnolle–Huber: `prod_choose_div_choose_eq_multinomial`,
  `multivariateHypergeometricMeasure_real_singleton_eq_multinomial`,
  `urnWithReplacementMeasure_real_singleton`,
  `integral_cast_apply_multivariateHypergeometric_eq_urnWithReplacement`, `samplingKLDiv`,
  `samplingRelEntropy`, `samplingRelEntropy_eq_sum`, `etvDist_sq_le_two_mul_samplingKLDiv`,
  `sq_measureReal_sub_le_half_samplingRelEntropy`,
  `tvDist_sq_le_four_mul_one_sub_exp_neg_samplingRelEntropy`,
  `sq_measureReal_sub_le_one_sub_exp_neg_samplingRelEntropy`.
* Equations (23), (24), Lemma 2.1, Equations (25), (26): `samplingKLDiv_comp_equiv`,
  `samplingRelEntropy_comp_equiv`, `multivariateHypergeometricMeasure_real_singleton_sub`,
  `integral_descFactorial_multivariateHypergeometricMeasure`, `hypergeomCenteredMoment_one`,
  `hypergeomCenteredMoment_two`, `hypergeomCenteredMoment_three`,
  `hypergeomCenteredMoment_two_three`.
-/

public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Canonical Sampling Measures and Relative Entropy -/

namespace Papers.arxiv_2404_06632

section Empirical

variable {ι : Type*} [Fintype ι]

/-- Empirical probability simplex with weights `(ℓ i : ℝ≥0) / ∑ j, ℓ j` for a nonzero urn `ℓ`. -/
def empiricalSimplex (ℓ : ι → ℕ) (hpos : 0 < ∑ i, ℓ i) : StdSimplex ℝ≥0 ι where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ (ℓ i : ℝ≥0) / (∑ j, ℓ j : ℕ)
  nonneg _ := by positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.sum_div, ← Nat.cast_sum]
    exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

/-- Definitional characterization of `empiricalSimplex` via its weight vector. -/
theorem empiricalSimplex_def (ℓ : ι → ℕ) (hpos : 0 < ∑ i, ℓ i) :
    (empiricalSimplex ℓ hpos).weights =
      Finsupp.equivFunOnFinite.symm fun i ↦ (ℓ i : ℝ≥0) / (∑ j, ℓ j : ℕ) := (rfl)

@[simp, grind =]
theorem empiricalSimplex_weights_apply (ℓ : ι → ℕ) (hpos : 0 < ∑ j, ℓ j) (i : ι) :
    (empiricalSimplex ℓ hpos).weights i = (ℓ i : ℝ≥0) / (∑ j, ℓ j : ℕ) := (rfl)

/-- Real coercion of `empiricalSimplex` weight at category `i`. -/
theorem coe_empiricalSimplex_weights_apply (ℓ : ι → ℕ) (hpos : 0 < ∑ j, ℓ j) (i : ι) :
    ((empiricalSimplex ℓ hpos).weights i : ℝ) = (ℓ i : ℝ) / ∑ j, (ℓ j : ℝ) := by
  rw [empiricalSimplex_weights_apply]; push_cast; rfl

/-- Category-count distribution when drawing `k` balls with replacement from an urn `ℓ`. -/
def urnWithReplacementMeasure (ℓ : ι → ℕ) (k : ℕ) : Measure (ι → ℕ) :=
  if h : 0 < ∑ i, ℓ i then multinomialMeasure k (empiricalSimplex ℓ h)
  else if k = 0 then Measure.dirac 0 else 0

/-- Definitional unfolding of `urnWithReplacementMeasure`. -/
theorem urnWithReplacementMeasure_def (ℓ : ι → ℕ) (k : ℕ) :
    urnWithReplacementMeasure ℓ k =
      if h : 0 < ∑ i, ℓ i then multinomialMeasure k (empiricalSimplex ℓ h)
      else if k = 0 then Measure.dirac 0 else 0 := (rfl)

@[simp]
theorem urnWithReplacementMeasure_of_pos {ℓ : ι → ℕ} (h : 0 < ∑ i, ℓ i) (k : ℕ) :
    urnWithReplacementMeasure ℓ k = multinomialMeasure k (empiricalSimplex ℓ h) := dite_eq_left h

@[simp]
theorem urnWithReplacementMeasure_zero (ℓ : ι → ℕ) :
    urnWithReplacementMeasure ℓ 0 = Measure.dirac 0 := by
  rw [urnWithReplacementMeasure_def]; split_ifs with h
  · exact multinomialMeasure_zero _
  · rfl
  · contradiction

/-- When `0 < ∑ i, ℓ i` or `k = 0`, `urnWithReplacementMeasure ℓ k` is a probability measure. -/
theorem isProbabilityMeasure_urnWithReplacementMeasure {ℓ : ι → ℕ} {k : ℕ}
    (h : 0 < ∑ i, ℓ i ∨ k = 0) : IsProbabilityMeasure (urnWithReplacementMeasure ℓ k) := by
  by_cases hpos : 0 < ∑ i, ℓ i
  · rw [urnWithReplacementMeasure_of_pos hpos]; exact isProbabilityMeasure_multinomialMeasure k _
  · rcases h with hlt | rfl
    · exact (hpos hlt).elim
    · rw [urnWithReplacementMeasure_zero]; infer_instance

/-- Every `urnWithReplacementMeasure ℓ k` is a finite measure. -/
instance isFiniteMeasure_urnWithReplacementMeasure (ℓ : ι → ℕ) (k : ℕ) :
    IsFiniteMeasure (urnWithReplacementMeasure ℓ k) := by
  rw [urnWithReplacementMeasure_def]; split_ifs with h hk
  · have := isProbabilityMeasure_multinomialMeasure k (empiricalSimplex ℓ h); infer_instance
  · infer_instance
  · infer_instance

/-- Real singleton p.m.f. of `urnWithReplacementMeasure ℓ k` for a nonempty urn. -/
theorem urnWithReplacementMeasure_real_singleton {ℓ : ι → ℕ} (hpos : 0 < ∑ i, ℓ i)
    (k : ℕ) (s : ι → ℕ) :
    (urnWithReplacementMeasure ℓ k).real {s} =
      if ∑ i, s i = k then
        (Nat.multinomial Finset.univ s : ℝ) * ∏ i, ((ℓ i : ℝ) / ∑ j, (ℓ j : ℝ)) ^ s i
      else 0 := by
  rw [urnWithReplacementMeasure_of_pos hpos, measureReal_def, multinomialMeasure_singleton]
  split_ifs with hs
  · rw [multinomialWeight_toReal, multinomialWeightReal_def]
    simp only [coe_empiricalSimplex_weights_apply]
  · simp

/-- Combinatorial identity expressing `∏ i, choose (ℓ i) (s i) / choose n k` via multinomials. -/
theorem prod_choose_div_choose_eq_multinomial {ℓ s : ι → ℕ} {n k : ℕ}
    (hℓ : ∑ i, ℓ i = n) (hs : ∑ i, s i = k) (hle : ∀ i, s i ≤ ℓ i) :
    (∏ i, ((ℓ i).choose (s i) : ℝ)) / (n.choose k : ℝ) =
      ((Nat.multinomial Finset.univ s : ℝ) * (Nat.multinomial Finset.univ (ℓ - s) : ℝ)) /
        (Nat.multinomial Finset.univ ℓ : ℝ) := by
  have hkn : k ≤ n := hs ▸ hℓ ▸ Finset.sum_le_sum fun i _ ↦ hle i
  have hm_ls : (∏ i, ((ℓ - s) i).factorial) * Nat.multinomial Finset.univ (ℓ - s) =
      (n - k).factorial := by
    rw [Nat.multinomial_spec Finset.univ (ℓ - s)]; simp only [Pi.sub_apply]
    rw [Finset.sum_tsub_distrib _ fun i _ ↦ hle i, hℓ, hs]
  have hpf : (∏ i, (ℓ i).choose (s i)) * (∏ i, (s i).factorial) * (∏ i, ((ℓ - s) i).factorial) =
      ∏ i, (ℓ i).factorial := by
    rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simpa only [Pi.sub_apply, mul_assoc] using Nat.choose_mul_factorial_mul_factorial (hle i)
  have hm_s := hs ▸ Nat.multinomial_spec Finset.univ s
  have hm_l := hℓ ▸ Nat.multinomial_spec Finset.univ ℓ
  have hnat : ((∏ i, (ℓ i).choose (s i)) * Nat.multinomial Finset.univ ℓ) *
      ((∏ i, (s i).factorial) * ∏ i, ((ℓ - s) i).factorial) =
      (n.choose k * (Nat.multinomial Finset.univ s * Nat.multinomial Finset.univ (ℓ - s))) *
      ((∏ i, (s i).factorial) * ∏ i, ((ℓ - s) i).factorial) := by
    calc _ = ((∏ i, (ℓ i).choose (s i)) * (∏ i, (s i).factorial) *
            (∏ i, ((ℓ - s) i).factorial)) * Nat.multinomial Finset.univ ℓ := by ring
      _ = n.factorial := by rw [hpf, hm_l]
      _ = n.choose k * k.factorial * (n - k).factorial :=
        (Nat.choose_mul_factorial_mul_factorial hkn).symm
      _ = _ := by rw [← hm_s, ← hm_ls]; ring
  have hfp := mul_pos (Finset.prod_pos fun i (_ : i ∈ Finset.univ) ↦ Nat.factorial_pos (s i))
    (Finset.prod_pos fun i (_ : i ∈ Finset.univ) ↦ Nat.factorial_pos ((ℓ - s) i))
  have hcr : (∏ i, ((ℓ i).choose (s i) : ℝ)) * (Nat.multinomial Finset.univ ℓ : ℝ) =
      (n.choose k : ℝ) * ((Nat.multinomial Finset.univ s : ℝ) *
        (Nat.multinomial Finset.univ (ℓ - s) : ℝ)) := mod_cast Nat.eq_of_mul_eq_mul_right hfp hnat
  rw [div_eq_div_iff (mod_cast Nat.choose_ne_zero hkn)
    (mod_cast (Nat.multinomial_pos Finset.univ ℓ).ne')]; linear_combination hcr

/-- Multinomial-coefficient formula for `(multivariateHypergeometricMeasure ℓ k).real {s}`. -/
theorem multivariateHypergeometricMeasure_real_singleton_eq_multinomial {ℓ s : ι → ℕ} {n k : ℕ}
    (hℓ : ∑ i, ℓ i = n) (hs : ∑ i, s i = k) (hle : ∀ i, s i ≤ ℓ i) :
    (multivariateHypergeometricMeasure ℓ k).real {s} =
      ((Nat.multinomial Finset.univ s : ℝ) * (Nat.multinomial Finset.univ (ℓ - s) : ℝ)) /
        (Nat.multinomial Finset.univ ℓ : ℝ) := by
  rw [multivariateHypergeometricMeasure_real_singleton, ite_eq_left hs, hℓ,
    prod_choose_div_choose_eq_multinomial hℓ hs hle]

/-- Coordinate mean of `urnWithReplacementMeasure ℓ k` when `0 < ∑ j, ℓ j` or `k = 0`. -/
theorem integral_cast_apply_urnWithReplacementMeasure {ℓ : ι → ℕ} {k : ℕ}
    (h : 0 < ∑ j, ℓ j ∨ k = 0) (i : ι) :
    ∫ s : ι → ℕ, (s i : ℝ) ∂urnWithReplacementMeasure ℓ k =
      (k : ℝ) * (ℓ i : ℝ) / ∑ j, (ℓ j : ℝ) := by
  by_cases hpos : 0 < ∑ j, ℓ j
  · rw [urnWithReplacementMeasure_of_pos hpos, integral_cast_apply_multinomialMeasure,
      coe_empiricalSimplex_weights_apply, mul_div_assoc]
  · rcases h with hlt | rfl
    · exact (hpos hlt).elim
    · simp [urnWithReplacementMeasure_zero]

/-- Coordinate means of sampling without and with replacement agree whenever `k ≤ ∑ j, ℓ j`. -/
theorem integral_cast_apply_multivariateHypergeometric_eq_urnWithReplacement {ℓ : ι → ℕ} {k : ℕ}
    (hk : k ≤ ∑ j, ℓ j) (i : ι) :
    ∫ s : ι → ℕ, (s i : ℝ) ∂multivariateHypergeometricMeasure ℓ k =
      ∫ s : ι → ℕ, (s i : ℝ) ∂urnWithReplacementMeasure ℓ k := by
  rw [integral_cast_apply_multivariateHypergeometricMeasure hk i,
    integral_cast_apply_urnWithReplacementMeasure (by omega) i]

/-- When `k = 1` and `1 ≤ ∑ i, ℓ i`, sampling without and with replacement agree as measures. -/
theorem multivariateHypergeometricMeasure_one_eq_urnWithReplacementMeasure {ℓ : ι → ℕ}
    (h : 1 ≤ ∑ i, ℓ i) :
    multivariateHypergeometricMeasure ℓ 1 = urnWithReplacementMeasure ℓ 1 := by
  classical
  apply Measure.ext_of_singleton; intro s
  rw [multivariateHypergeometricMeasure_singleton, urnWithReplacementMeasure_of_pos h,
    multinomialMeasure_singleton]
  split_ifs with hs
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, s i₀ ≠ 0 := by by_contra hall; push Not at hall; simp [hall] at hs
    have hse := hs ▸ Finset.add_sum_erase Finset.univ s (Finset.mem_univ i₀)
    have hsi₀ : s i₀ = 1 := by omega
    have hso : ∀ j, j ≠ i₀ → s j = 0 := fun j hj ↦
      (Finset.sum_eq_zero_iff.mp (by omega : ∑ j ∈ Finset.univ.erase i₀, s j = 0)) j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hmult : Nat.multinomial Finset.univ s = 1 := by
      have hpf : ∏ j : ι, (s j).factorial = 1 := Finset.prod_eq_one fun j _ ↦ by
        by_cases hj : j = i₀ <;> simp [hj, hsi₀, hso]
      simpa [hs, hpf] using Nat.multinomial_spec Finset.univ s
    rw [multivariateHypergeometricWeight_def, multinomialWeight_def, hs, hmult,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hsi₀, Nat.choose_one_right,
      pow_one, Finset.prod_eq_one fun j hj ↦ by simp [hso j (Finset.mem_erase.mp hj).1],
      Finset.prod_eq_one fun j hj ↦ by simp [hso j (Finset.mem_erase.mp hj).1], mul_one, mul_one,
      empiricalSimplex_weights_apply, ENNReal.coe_div (Nat.cast_ne_zero.mpr (by omega)),
      Nat.choose_one_right, Nat.cast_one, one_mul]; simp
  · rfl

end Empirical

section SamplingKL

variable {ι : Type*} [Fintype ι]

/-- Extended-valued KL divergence between sampling `k` balls without vs. with replacement. -/
def samplingKLDiv (ℓ : ι → ℕ) (k : ℕ) : ℝ≥0∞ :=
  klDiv (multivariateHypergeometricMeasure ℓ k) (urnWithReplacementMeasure ℓ k)

/-- Definitional unfolding of `samplingKLDiv`. -/
theorem samplingKLDiv_def (ℓ : ι → ℕ) (k : ℕ) :
    samplingKLDiv ℓ k =
      klDiv (multivariateHypergeometricMeasure ℓ k) (urnWithReplacementMeasure ℓ k) := (rfl)

/-- Real-valued relative entropy `D(n, k, ℓ)` between sampling without vs. with replacement. -/
def samplingRelEntropy (ℓ : ι → ℕ) (k : ℕ) : ℝ := (samplingKLDiv ℓ k).toReal

/-- Definitional unfolding of `samplingRelEntropy`. -/
theorem samplingRelEntropy_def (ℓ : ι → ℕ) (k : ℕ) :
    samplingRelEntropy ℓ k = (samplingKLDiv ℓ k).toReal := (rfl)

/-- The sampling relative entropy `samplingRelEntropy ℓ k` is nonnegative. -/
theorem samplingRelEntropy_nonneg (ℓ : ι → ℕ) (k : ℕ) : 0 ≤ samplingRelEntropy ℓ k :=
  ENNReal.toReal_nonneg

@[simp]
theorem samplingKLDiv_zero (ℓ : ι → ℕ) : samplingKLDiv ℓ 0 = 0 := by
  rw [samplingKLDiv_def, multivariateHypergeometricMeasure_zero_sample,
    urnWithReplacementMeasure_zero, klDiv_self]

@[simp]
theorem samplingRelEntropy_zero (ℓ : ι → ℕ) : samplingRelEntropy ℓ 0 = 0 := by
  simp [samplingRelEntropy_def]

@[simp]
theorem samplingKLDiv_one {ℓ : ι → ℕ} (h : 1 ≤ ∑ i, ℓ i) : samplingKLDiv ℓ 1 = 0 := by
  rw [samplingKLDiv_def, multivariateHypergeometricMeasure_one_eq_urnWithReplacementMeasure h,
    klDiv_self]

@[simp]
theorem samplingRelEntropy_one {ℓ : ι → ℕ} (h : 1 ≤ ∑ i, ℓ i) : samplingRelEntropy ℓ 1 = 0 := by
  simp [samplingRelEntropy_def, h]

private lemma ac_multivariateHypergeometric_urnWithReplacement {ℓ : ι → ℕ} {k : ℕ}
    (hk : k ≤ ∑ i, ℓ i) :
    multivariateHypergeometricMeasure ℓ k ≪ urnWithReplacementMeasure ℓ k := by
  classical
  by_cases hpos : 0 < ∑ i, ℓ i
  · refine Measure.AbsolutelyContinuous.mk fun A _ hBA ↦ ?_
    rw [multivariateHypergeometricMeasure_def, _root_.sum_apply]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [_root_.smul_apply, smul_eq_mul, mul_eq_zero]
    by_cases hsA : s ∈ A
    · left
      have hBs := measure_mono_null (Set.singleton_subset_iff.mpr hsA) hBA
      rw [urnWithReplacementMeasure_of_pos hpos, ← not_ne_iff,
        multinomialMeasure_singleton_ne_zero_iff] at hBs; push Not at hBs
      obtain ⟨i, hsi, hw0⟩ := hBs (Finset.mem_piAntidiag.mp hs).1
      rw [empiricalSimplex_weights_apply, div_eq_zero_iff] at hw0
      have hli0 : ℓ i = 0 := hw0.elim Nat.cast_eq_zero.mp fun h0 ↦
        (hpos.ne' (Nat.cast_eq_zero.mp h0)).elim
      rw [← not_ne_iff, multivariateHypergeometricWeight_ne_zero_iff]
      exact fun hle ↦ hsi (Nat.le_zero.mp (hli0 ▸ hle i))
    · right; simp [hsA]
  · obtain rfl : k = 0 := by omega
    rw [multivariateHypergeometricMeasure_zero_sample, urnWithReplacementMeasure_zero]

/-- Whenever `k ≤ ∑ i, ℓ i`, `samplingKLDiv ℓ k` is finite, even if some categories are empty. -/
theorem samplingKLDiv_ne_top {ℓ : ι → ℕ} {k : ℕ} (hk : k ≤ ∑ i, ℓ i) :
    samplingKLDiv ℓ k ≠ ∞ :=
  klDiv_ne_top (ac_multivariateHypergeometric_urnWithReplacement hk)
    (integrable_multivariateHypergeometricMeasure _ ℓ k)

/-- Whenever `k ≤ ∑ i, ℓ i`, `samplingKLDiv ℓ k` is `ENNReal.ofReal (samplingRelEntropy ℓ k)`. -/
theorem samplingKLDiv_eq_ofReal_samplingRelEntropy {ℓ : ι → ℕ} {k : ℕ} (hk : k ≤ ∑ i, ℓ i) :
    samplingKLDiv ℓ k = ENNReal.ofReal (samplingRelEntropy ℓ k) :=
  (ENNReal.ofReal_toReal (samplingKLDiv_ne_top hk)).symm

/-- Exact finite p.m.f. sum formula for `samplingRelEntropy ℓ k` over count vectors of total `k`. -/
theorem samplingRelEntropy_eq_sum [DecidableEq ι] {ℓ : ι → ℕ} {k : ℕ} (hk : k ≤ ∑ i, ℓ i) :
    samplingRelEntropy ℓ k =
      ∑ s ∈ Finset.piAntidiag Finset.univ k,
        (multivariateHypergeometricMeasure ℓ k).real {s} *
          Real.log ((multivariateHypergeometricMeasure ℓ k).real {s} /
            (urnWithReplacementMeasure ℓ k).real {s}) := by
  set H := multivariateHypergeometricMeasure ℓ k
  set B := urnWithReplacementMeasure ℓ k
  let _ := isProbabilityMeasure_multivariateHypergeometricMeasure ℓ hk
  let _ := isProbabilityMeasure_urnWithReplacementMeasure (ℓ := ℓ) (k := k) (by omega)
  have hac : H ≪ B := ac_multivariateHypergeometric_urnWithReplacement hk
  rw [samplingRelEntropy_def, samplingKLDiv_def,
    toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]),
    integral_multivariateHypergeometricMeasure]
  refine Finset.sum_congr (by ext x; simp [Finset.mem_piAntidiag]) fun s hs ↦ ?_
  have hHs_eq : (multivariateHypergeometricWeight ℓ s).toReal = H.real {s} := by
    simp [H, measureReal_def, (Finset.mem_piAntidiag.mp hs).1]
  simp only [smul_eq_mul, hHs_eq]
  by_cases hHs0 : H.real {s} = 0
  · simp [hHs0]
  · rw [Measure.llr_eq_log_real_div_real_singleton H B s
      (fun h0 ↦ hHs0 (by simp [measureReal_def, hac h0])) (measure_ne_top B _)]

/-- **Pinsker's inequality** specialized to sampling without vs. with replacement (`etvDist`). -/
theorem etvDist_sq_le_two_mul_samplingKLDiv {ℓ : ι → ℕ} {k : ℕ} (hk : k ≤ ∑ i, ℓ i) :
    etvDist (multivariateHypergeometricMeasure ℓ k) (urnWithReplacementMeasure ℓ k) ^ 2 ≤
      2 * samplingKLDiv ℓ k := by
  let _ := isProbabilityMeasure_multivariateHypergeometricMeasure ℓ hk
  let _ := isProbabilityMeasure_urnWithReplacementMeasure (ℓ := ℓ) (k := k) (by omega)
  exact TauCeti.etvDist_sq_le_two_mul_klDiv

/-- **Pinsker's inequality** for events: `|H(A) - B(A)| ^ 2 ≤ D(n, k, ℓ) / 2`. -/
theorem sq_measureReal_sub_le_half_samplingRelEntropy {ℓ : ι → ℕ} {k : ℕ}
    (hk : k ≤ ∑ i, ℓ i) (A : Set (ι → ℕ)) :
    |(multivariateHypergeometricMeasure ℓ k).real A -
        (urnWithReplacementMeasure ℓ k).real A| ^ 2 ≤ samplingRelEntropy ℓ k / 2 := by
  let _ := isProbabilityMeasure_multivariateHypergeometricMeasure ℓ hk
  let _ := isProbabilityMeasure_urnWithReplacementMeasure (ℓ := ℓ) (k := k) (by omega)
  have hp := (ENNReal.ofReal_le_iff_le_toReal (samplingKLDiv_ne_top hk)).mp
    (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := multivariateHypergeometricMeasure ℓ k)
      (ν := urnWithReplacementMeasure ℓ k) (s := A) MeasurableSet.of_discrete)
  rw [sq_abs]; linarith [samplingRelEntropy_def ℓ k]

/-- **Bretagnolle–Huber inequality** specialized to sampling without vs. with replacement. -/
theorem tvDist_sq_le_four_mul_one_sub_exp_neg_samplingRelEntropy {ℓ : ι → ℕ} {k : ℕ}
    (hk : k ≤ ∑ i, ℓ i) :
    tvDist (multivariateHypergeometricMeasure ℓ k) (urnWithReplacementMeasure ℓ k) ^ 2 ≤
      4 * (1 - Real.exp (-samplingRelEntropy ℓ k)) := by
  let _ := isProbabilityMeasure_multivariateHypergeometricMeasure ℓ hk
  let _ := isProbabilityMeasure_urnWithReplacementMeasure (ℓ := ℓ) (k := k) (by omega)
  exact tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv (samplingKLDiv_ne_top hk)

/-- **Bretagnolle–Huber inequality** for events: `|H(A) - B(A)| ^ 2 ≤ 1 - exp(-D(n, k, ℓ))`. -/
theorem sq_measureReal_sub_le_one_sub_exp_neg_samplingRelEntropy {ℓ : ι → ℕ} {k : ℕ}
    (hk : k ≤ ∑ i, ℓ i) (A : Set (ι → ℕ)) :
    |(multivariateHypergeometricMeasure ℓ k).real A -
        (urnWithReplacementMeasure ℓ k).real A| ^ 2 ≤ 1 - Real.exp (-samplingRelEntropy ℓ k) := by
  set H := multivariateHypergeometricMeasure ℓ k
  set B := urnWithReplacementMeasure ℓ k
  let _ := isProbabilityMeasure_multivariateHypergeometricMeasure ℓ hk
  let _ := isProbabilityMeasure_urnWithReplacementMeasure (ℓ := ℓ) (k := k) (by omega)
  have hdiv : etvDist H B / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top H B) (by norm_num)
  have hbd (S : Set (ι → ℕ)) : H.real S ≤ B.real S + tvDist H B / 2 := by
    have he := (etvDist_le_two_mul_iff (μ := H) (ν := B) (by simp)).mp
      (by rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]) S MeasurableSet.of_discrete
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top B S, hdiv⟩) he
    rwa [ENNReal.toReal_add (measure_ne_top B S) hdiv, ENNReal.toReal_div,
      ENNReal.toReal_ofNat] at hr
  have h1 := hbd A; have h2 := hbd Aᶜ
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h2
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩ : |H.real A - B.real A| ≤ tvDist H B / 2) 2
  linarith [tvDist_sq_le_four_mul_one_sub_exp_neg_samplingRelEntropy hk]

end SamplingKL

/-! ### 2. Symmetries and Hypergeometric Moments -/

private lemma funOnFinite_map_symm_eq_comp {ι ι' : Type*} [Finite ι] [Finite ι']
    (e : ι' ≃ ι) (s : ι → ℕ) : FunOnFinite.map (M := ℕ) e.symm s = s ∘ e := by
  classical
  let _ := Fintype.ofFinite ι; ext i'
  rw [FunOnFinite.map_apply_apply, Function.comp_apply, Finset.sum_eq_single (e i')]
  · exact fun j hj hne ↦ (hne (e.eq_symm_apply.mp (Finset.mem_filter.mp hj).2.symm).symm).elim
  · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm_apply_apply i'⟩)).elim

section Relabel

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Pushforward of `multivariateHypergeometricMeasure` along coordinate relabelling `(· ∘ e)`. -/
theorem map_comp_equiv_multivariateHypergeometricMeasure (e : ι' ≃ ι) (ℓ : ι → ℕ) (k : ℕ) :
    (multivariateHypergeometricMeasure ℓ k).map (· ∘ e) =
      multivariateHypergeometricMeasure (ℓ ∘ e) k := by
  rw [show (fun s : ι → ℕ ↦ s ∘ e) = FunOnFinite.map (M := ℕ) e.symm from
    funext fun s ↦ (funOnFinite_map_symm_eq_comp e s).symm,
    map_funOnFinite_map_multivariateHypergeometricMeasure, funOnFinite_map_symm_eq_comp]

/-- Pushforward of `urnWithReplacementMeasure` along coordinate relabelling `(· ∘ e)`. -/
theorem map_comp_equiv_urnWithReplacementMeasure (e : ι' ≃ ι) (ℓ : ι → ℕ) (k : ℕ) :
    (urnWithReplacementMeasure ℓ k).map (· ∘ e) = urnWithReplacementMeasure (ℓ ∘ e) k := by
  have hsum : ∑ i', (ℓ ∘ e) i' = ∑ i, ℓ i := e.sum_comp ℓ
  by_cases hpos : 0 < ∑ i, ℓ i
  · have hpos' : 0 < ∑ i', (ℓ ∘ e) i' := hsum.symm ▸ hpos
    have hsimp : (empiricalSimplex ℓ hpos).map e.symm = empiricalSimplex (ℓ ∘ e) hpos' := by
      apply StdSimplex.ext; ext i'
      rw [StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply, e.symm_symm,
        empiricalSimplex_weights_apply, empiricalSimplex_weights_apply, Function.comp_apply, hsum]
    rw [urnWithReplacementMeasure_of_pos hpos, urnWithReplacementMeasure_of_pos hpos',
      show (fun s : ι → ℕ ↦ s ∘ e) = FunOnFinite.map (M := ℕ) e.symm from
        funext fun s ↦ (funOnFinite_map_symm_eq_comp e s).symm,
      map_funOnFinite_map_multinomialMeasure, hsimp]
  · rw [urnWithReplacementMeasure_def, urnWithReplacementMeasure_def, dite_eq_right hpos,
      dite_eq_right (hsum.symm ▸ hpos)]
    split_ifs with hk
    · rw [Measure.map_dirac' Measurable.of_discrete]; rfl
    · simp

end Relabel

section ComplementAndFalling

variable {ι : Type*} [Fintype ι]

/-- Complement symmetry `H(n, n - k, ℓ; ℓ - s) = H(n, k, ℓ; s)` under swapping drawn and undrawn
balls. -/
theorem multivariateHypergeometricMeasure_real_singleton_sub {ℓ s : ι → ℕ} {k : ℕ}
    (hs : ∑ i, s i = k) (hle : ∀ i, s i ≤ ℓ i) :
    (multivariateHypergeometricMeasure ℓ (∑ i, ℓ i - k)).real {ℓ - s} =
      (multivariateHypergeometricMeasure ℓ k).real {s} := by
  have hk : k ≤ ∑ i, ℓ i := hs ▸ Finset.sum_le_sum fun i _ ↦ hle i
  have hsub : ∑ i, (ℓ - s) i = ∑ i, ℓ i - k := by
    simp only [Pi.sub_apply]; rw [Finset.sum_tsub_distrib _ fun i _ ↦ hle i, hs]
  rw [multivariateHypergeometricMeasure_real_singleton, ite_eq_left hsub,
    multivariateHypergeometricMeasure_real_singleton, ite_eq_left hs, Nat.choose_symm hk]
  exact congrArg (· / _) (Finset.prod_congr rfl fun i _ ↦ by
    rw [Pi.sub_apply, Nat.choose_symm (hle i)])

/-- Falling-factorial moment `E[(S_i)_r] = (ℓ_i)_r (k)_r / (n)_r` under
`multivariateHypergeometricMeasure ℓ k`. -/
theorem integral_descFactorial_multivariateHypergeometricMeasure {ℓ : ι → ℕ} {k r : ℕ}
    (hk : k ≤ ∑ j, ℓ j) (hr : r ≤ ∑ j, ℓ j) (i : ι) :
    ∫ s : ι → ℕ, ((s i).descFactorial r : ℝ) ∂multivariateHypergeometricMeasure ℓ k =
      ((ℓ i).descFactorial r : ℝ) * (k.descFactorial r : ℝ) /
        ((∑ j, ℓ j).descFactorial r : ℝ) := by
  have hli : ℓ i ≤ ∑ j, ℓ j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ℓ j)) (Finset.mem_univ i)
  have hden : ((∑ j, ℓ j).descFactorial r : ℝ) ≠ 0 := mod_cast (Nat.descFactorial_pos.mpr hr).ne'
  have hmarg := integral_descFactorial_hypergeometricMeasure hli hk r
  rw [← map_eval_multivariateHypergeometricMeasure ℓ k i,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at hmarg
  rw [eq_div_iff hden, hmarg, div_mul_cancel₀ _ hden, mul_comm]

end ComplementAndFalling

/-- The `r`-th centered moment `E[(S - n K / N) ^ r]` of `hypergeometricMeasure N K n`. -/
def hypergeomCenteredMoment (N K n r : ℕ) : ℝ :=
  ∫ s : ℕ, ((s : ℝ) - (n : ℝ) * K / N) ^ r ∂hypergeometricMeasure N K n

/-- Definitional integral formula for `hypergeomCenteredMoment`. -/
theorem hypergeomCenteredMoment_def (N K n r : ℕ) :
    hypergeomCenteredMoment N K n r =
      ∫ s : ℕ, ((s : ℝ) - (n : ℝ) * K / N) ^ r ∂hypergeometricMeasure N K n := (rfl)

@[simp]
theorem hypergeomCenteredMoment_zero {N K n : ℕ} (hn : n ≤ N) (hK : K ≤ N) :
    hypergeomCenteredMoment N K n 0 = 1 := by
  let _ := isProbabilityMeasure_hypergeometricMeasure hK hn; simp [hypergeomCenteredMoment_def]

private lemma cast_descFactorial_two (a : ℕ) :
    (a.descFactorial 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
  rcases a with _ | a <;> simp [Nat.descFactorial_succ]; ring

private lemma cast_descFactorial_three (a : ℕ) :
    (a.descFactorial 3 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2) := by
  rcases a with _ | _ | a <;> simp [Nat.descFactorial_succ]; ring

/-- The first centered moment of a hypergeometric random variable vanishes (`1 ≤ N`). -/
theorem hypergeomCenteredMoment_one {N K n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) (hK : K ≤ N) :
    hypergeomCenteredMoment N K n 1 = 0 := by
  let _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 := integral_descFactorial_hypergeometricMeasure hK hn 1
  simp only [Nat.descFactorial_one] at hm1
  rw [hypergeomCenteredMoment_def,
    show (fun s : ℕ ↦ ((s : ℝ) - (n : ℝ) * K / N) ^ 1) =
      fun s : ℕ ↦ ((N : ℝ) * (s : ℝ) - (n : ℝ) * K) / N by ext s; field_simp [hN0],
    integral_div,
    integral_sub ((integrable_hypergeometricMeasure _ N K n).const_mul _) (integrable_const _),
    integral_const_mul, hm1, integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp [hN0]; ring

/-- Exact second centered moment (variance) of a hypergeometric random variable for `2 ≤ N`. -/
theorem hypergeomCenteredMoment_two {N K n : ℕ} (hN : 2 ≤ N) (hn : n ≤ N) (hK : K ≤ N) :
    hypergeomCenteredMoment N K n 2 =
      (n : ℝ) * (N - n) * K * (N - K) / ((N : ℝ) ^ 2 * (N - 1)) := by
  let _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  set m : ℝ := (n : ℝ) * K / N
  have hi (f : ℕ → ℝ) := integrable_hypergeometricMeasure f N K n
  have hadd1 : Integrable
      (fun s : ℕ ↦ (s.descFactorial 2 : ℝ) + (1 - 2 * m) * (s.descFactorial 1 : ℝ))
      (hypergeometricMeasure N K n) := (hi _).add ((hi _).const_mul (1 - 2 * m))
  rw [hypergeomCenteredMoment_def, show (fun s : ℕ ↦ ((s : ℝ) - m) ^ 2) = fun s : ℕ ↦
      (s.descFactorial 2 : ℝ) + (1 - 2 * m) * (s.descFactorial 1 : ℝ) + m ^ 2 by
      ext s; simp only [cast_descFactorial_two, Nat.descFactorial_one]; ring,
    integral_add hadd1 (integrable_const (m ^ 2)),
    integral_add (hi fun s ↦ (s.descFactorial 2 : ℝ))
      ((hi fun s ↦ (s.descFactorial 1 : ℝ)).const_mul (1 - 2 * m)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_descFactorial_hypergeometricMeasure hK hn 2,
    integral_descFactorial_hypergeometricMeasure hK hn 1]
  simp only [cast_descFactorial_two, Nat.descFactorial_one, m]
  have hN2 : (2 : ℝ) ≤ N := mod_cast hN
  field_simp [(by linarith : (N : ℝ) ≠ 0), (by linarith : (N : ℝ) - 1 ≠ 0)]; ring

/-- Exact third centered moment of a hypergeometric random variable for `3 ≤ N`. -/
theorem hypergeomCenteredMoment_three {N K n : ℕ} (hN : 3 ≤ N) (hn : n ≤ N) (hK : K ≤ N) :
    hypergeomCenteredMoment N K n 3 =
      (n : ℝ) * K * (N - n) * (N - 2 * n) * (N - K) * (N - 2 * K) /
        ((N : ℝ) ^ 3 * (N - 1) * (N - 2)) := by
  let _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  set m : ℝ := (n : ℝ) * K / N
  have hi (f : ℕ → ℝ) := integrable_hypergeometricMeasure f N K n
  have h32 : Integrable (fun s : ℕ ↦ (s.descFactorial 3 : ℝ) +
      (3 - 3 * m) * (s.descFactorial 2 : ℝ)) (hypergeometricMeasure N K n) :=
    (hi fun s ↦ (s.descFactorial 3 : ℝ)).add ((hi fun s ↦ (s.descFactorial 2 : ℝ)).const_mul _)
  have h321 : Integrable (fun s : ℕ ↦ (s.descFactorial 3 : ℝ) +
      (3 - 3 * m) * (s.descFactorial 2 : ℝ) + (1 - 3 * m + 3 * m ^ 2) * (s.descFactorial 1 : ℝ))
      (hypergeometricMeasure N K n) :=
    h32.add ((hi fun s ↦ (s.descFactorial 1 : ℝ)).const_mul _)
  rw [hypergeomCenteredMoment_def, show (fun s : ℕ ↦ ((s : ℝ) - m) ^ 3) = fun s : ℕ ↦
      (s.descFactorial 3 : ℝ) + (3 - 3 * m) * (s.descFactorial 2 : ℝ) +
        (1 - 3 * m + 3 * m ^ 2) * (s.descFactorial 1 : ℝ) - m ^ 3 by
      ext s; simp only [cast_descFactorial_three, cast_descFactorial_two, Nat.descFactorial_one]
      ring,
    integral_sub h321 (integrable_const (m ^ 3)),
    integral_add h32 ((hi fun s ↦ (s.descFactorial 1 : ℝ)).const_mul _),
    integral_add (hi fun s ↦ (s.descFactorial 3 : ℝ))
      ((hi fun s ↦ (s.descFactorial 2 : ℝ)).const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_descFactorial_hypergeometricMeasure hK hn 3,
    integral_descFactorial_hypergeometricMeasure hK hn 2,
    integral_descFactorial_hypergeometricMeasure hK hn 1]
  simp only [cast_descFactorial_three, cast_descFactorial_two, Nat.descFactorial_one, m]
  have hN3 : (3 : ℝ) ≤ N := mod_cast hN
  field_simp [(by linarith : (N : ℝ) ≠ 0), (by linarith : (N : ℝ) - 1 ≠ 0),
    (by linarith : (N : ℝ) - 2 ≠ 0)]; ring

/-- At `N = 2, n = 1`, the third centered moment vanishes for all `K ≤ 2`. -/
theorem hypergeomCenteredMoment_two_three {K : ℕ} (hK : K ≤ 2) :
    hypergeomCenteredMoment 2 K 1 3 = 0 := by
  rw [hypergeomCenteredMoment_def, integral_hypergeometricMeasure _ hK]
  interval_cases K <;> norm_num [Finset.sum_range_succ, hypergeometricWeight_of_le]

section Symmetries

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

private lemma samplingKLDiv_comp_equiv_le (e : ι' ≃ ι) (ℓ : ι → ℕ) (k : ℕ) :
    samplingKLDiv (ℓ ∘ e) k ≤ samplingKLDiv ℓ k := by
  let _ : IsFiniteMeasure (multivariateHypergeometricMeasure ℓ k) :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
      (integrable_multivariateHypergeometricMeasure (fun _ ↦ (1 : ℝ)) ℓ k)
  rw [samplingKLDiv_def, ← map_comp_equiv_multivariateHypergeometricMeasure e ℓ k,
    ← map_comp_equiv_urnWithReplacementMeasure e ℓ k]
  exact klDiv_map_le _ _ Measurable.of_discrete

/-- Permutation invariance of `samplingKLDiv` under any equivalence `e : ι' ≃ ι`. -/
theorem samplingKLDiv_comp_equiv (e : ι' ≃ ι) (ℓ : ι → ℕ) (k : ℕ) :
    samplingKLDiv (ℓ ∘ e) k = samplingKLDiv ℓ k :=
  le_antisymm (samplingKLDiv_comp_equiv_le e ℓ k) <| by
    simpa [show (ℓ ∘ e) ∘ e.symm = ℓ from funext fun _ ↦ by simp] using
      samplingKLDiv_comp_equiv_le e.symm (ℓ ∘ e) k

/-- Permutation invariance of `samplingRelEntropy` under any equivalence `e : ι' ≃ ι`. -/
theorem samplingRelEntropy_comp_equiv (e : ι' ≃ ι) (ℓ : ι → ℕ) (k : ℕ) :
    samplingRelEntropy (ℓ ∘ e) k = samplingRelEntropy ℓ k := by
  rw [samplingRelEntropy_def, samplingKLDiv_comp_equiv, samplingRelEntropy_def]

end Symmetries

end Papers.arxiv_2404_06632

