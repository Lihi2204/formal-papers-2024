module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot and Olivier Rioul,
   "What can Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages",
   arXiv:2401.17057 (v1), https://arxiv.org/abs/2401.17057. Original paper copyright (c) 2024
   Julien Béguinot and Olivier Rioul, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2401_17057.Conditional
public import Papers.arxiv_2401_17057.RenyiBounds
public import Papers.arxiv_2401_17057.ShannonBounds

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Hamming Weight Leakage Model and Random Probing Model

Formalizes Section III-D (Hamming Weight Leakage Model) and Section III-E (Random Probing Model
and Theorem 4) of Julien Béguinot and Olivier Rioul, *"What can Information Guess? Guessing
Advantage vs. Rényi Entropy for Small Leakages"* (`arXiv:2401.17057v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17057

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

private lemma lintegral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, lintegral_add_measure, ih, Finset.sum_insert hi]

private lemma lintegral_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : Measure α) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma setLIntegral_fintype_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (f : α → ℝ≥0∞) (t : Set α)
    (ht : MeasurableSet t) :
    ∫⁻ a in t, f a ∂μ = ∑ a : α, t.indicator (fun a ↦ f a * μ {a}) a := by
  rw [← lintegral_indicator ht, lintegral_fintype]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ t <;> simp [Set.indicator, ha]

private lemma setLIntegral_posteriorKernel {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (p : Ω → PMF (Fin M)) (hp : IsMeasurablePosterior p)
    (s : Set Ω) (t : Set (Fin M)) :
    ∫⁻ y in s, posteriorKernel p hp y t ∂ν =
      ∑ k : Fin M, t.indicator (fun k ↦ ∫⁻ y in s, ENNReal.ofReal (prob (p y) k) ∂ν) k := by
  have hpost : ∀ y : Ω, posteriorKernel p hp y t =
      ∑ k : Fin M, t.indicator (fun k ↦ ENNReal.ofReal (prob (p y) k)) k := fun y ↦ by
    rw [posteriorKernel_apply, PMF.toMeasure_apply_fintype]
    exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : k ∈ t <;>
        simp [Set.indicator, hk, ENNReal.ofReal_toReal ((p y).apply_ne_top k)]
  simp_rw [hpost]
  have hmeas : ∀ k : Fin M,
      Measurable (fun y : Ω ↦ t.indicator (fun k ↦ ENNReal.ofReal (prob (p y) k)) k) :=
    fun k ↦ by
      by_cases hk : k ∈ t
      · simp only [Set.indicator_of_mem hk]
        exact ENNReal.measurable_ofReal.comp ((isMeasurablePosterior_iff _).mp hp k)
      · simp only [Set.indicator_of_notMem hk]; exact measurable_const
  rw [lintegral_finset_sum_fun Finset.univ (ν.restrict s)
    (fun k y ↦ t.indicator (fun k ↦ ENNReal.ofReal (prob (p y) k)) k) (fun k _ ↦ hmeas k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ t
  · simp only [Set.indicator_of_mem hk]
  · simp only [Set.indicator_of_notMem hk, lintegral_zero]

/-! ### Section III-D: Hamming Weight Leakage Model -/

section HammingWeightModel

/-- Hamming weight `w_H(k)` of an `n`-bit key `k : Fin (2 ^ n)`. -/
def hammingWeight {n : ℕ} (k : Fin (2 ^ n)) : ℕ :=
  ((Finset.range n).filter fun j ↦ k.val.testBit j).card

/-- Definitional unfolding of `hammingWeight`. -/
lemma hammingWeight_def {n : ℕ} (k : Fin (2 ^ n)) :
    hammingWeight k = ((Finset.range n).filter fun j ↦ k.val.testBit j).card := by
  rw [hammingWeight]

/-- Hamming weight of any `n`-bit key `k : Fin (2 ^ n)` is at most `n`. -/
theorem hammingWeight_le {n : ℕ} (k : Fin (2 ^ n)) : hammingWeight k ≤ n := by
  rw [hammingWeight_def]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- Hamming weight of `0 : Fin (2 ^ n)` is `0`. -/
@[simp]
theorem hammingWeight_zero {n : ℕ} : hammingWeight (0 : Fin (2 ^ n)) = 0 := by
  simp [hammingWeight_def]

/-- Unnormalized Gaussian likelihood weight `exp(-(y - w_H(k))^2 / (2 σ^2))`. -/
def hammingWeightGaussianWeight {n : ℕ} (σ y : ℝ) (k : Fin (2 ^ n)) : ℝ :=
  Real.exp (-(y - (hammingWeight k : ℝ)) ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `hammingWeightGaussianWeight`. -/
lemma hammingWeightGaussianWeight_def {n : ℕ} (σ y : ℝ) (k : Fin (2 ^ n)) :
    hammingWeightGaussianWeight σ y k =
      Real.exp (-(y - (hammingWeight k : ℝ)) ^ 2 / (2 * σ ^ 2)) := by
  rw [hammingWeightGaussianWeight]

/-- Pointwise evaluation of `hammingWeightGaussianWeight`. -/
@[simp, grind =]
theorem hammingWeightGaussianWeight_apply {n : ℕ} (σ y : ℝ) (k : Fin (2 ^ n)) :
    hammingWeightGaussianWeight σ y k =
      Real.exp (-(y - (hammingWeight k : ℝ)) ^ 2 / (2 * σ ^ 2)) :=
  hammingWeightGaussianWeight_def σ y k

/-- Every Gaussian likelihood weight `hammingWeightGaussianWeight σ y k` is strictly positive. -/
theorem hammingWeightGaussianWeight_pos {n : ℕ} (σ y : ℝ) (k : Fin (2 ^ n)) :
    0 < hammingWeightGaussianWeight σ y k := by
  rw [hammingWeightGaussianWeight_def]; exact Real.exp_pos _

/-- Partition sum `∑ k : Fin (2 ^ n), hammingWeightGaussianWeight σ y k` is strictly positive. -/
theorem sum_hammingWeightGaussianWeight_pos {n : ℕ} (σ y : ℝ) :
    0 < ∑ k : Fin (2 ^ n), hammingWeightGaussianWeight σ y k :=
  Finset.sum_pos (fun k _ ↦ hammingWeightGaussianWeight_pos σ y k) Finset.univ_nonempty

/-- Bayesian posterior `PMF (Fin (2 ^ n))` of `K ~ U(2^n)` under `Y = w_H(K) + N`, `N ~ N(0, σ)`. -/
def hammingWeightGaussianPosterior {n : ℕ} (σ : ℝ) (_ : 0 < σ) (y : ℝ) :
    PMF (Fin (2 ^ n)) :=
  PMF.ofFintype
    (fun k : Fin (2 ^ n) ↦ ENNReal.ofReal
      (hammingWeightGaussianWeight σ y k /
        ∑ j : Fin (2 ^ n), hammingWeightGaussianWeight σ y j))
    (by have hpos := sum_hammingWeightGaussianWeight_pos (n := n) σ y
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
          div_nonneg (hammingWeightGaussianWeight_pos σ y k).le hpos.le,
          ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `hammingWeightGaussianPosterior`. -/
lemma hammingWeightGaussianPosterior_def {n : ℕ} (σ : ℝ) (hσ : 0 < σ) (y : ℝ) :
    hammingWeightGaussianPosterior (n := n) σ hσ y =
      PMF.ofFintype
        (fun k : Fin (2 ^ n) ↦ ENNReal.ofReal (hammingWeightGaussianWeight σ y k /
          ∑ j : Fin (2 ^ n), hammingWeightGaussianWeight σ y j))
        (by have hpos := sum_hammingWeightGaussianWeight_pos (n := n) σ y
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              div_nonneg (hammingWeightGaussianWeight_pos σ y k).le hpos.le,
              ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one]) := by
  rw [hammingWeightGaussianPosterior]

/-- Pointwise posterior probability of `k : Fin (2 ^ n)` under `hammingWeightGaussianPosterior`. -/
@[grind =]
theorem prob_hammingWeightGaussianPosterior {n : ℕ} (σ : ℝ) (hσ : 0 < σ) (y : ℝ)
    (k : Fin (2 ^ n)) :
    prob (hammingWeightGaussianPosterior σ hσ y) k =
      Real.exp (-(y - (hammingWeight k : ℝ)) ^ 2 / (2 * σ ^ 2)) /
        ∑ j : Fin (2 ^ n), Real.exp (-(y - (hammingWeight j : ℝ)) ^ 2 / (2 * σ ^ 2)) := by
  have hpos := sum_hammingWeightGaussianWeight_pos (n := n) σ y
  rw [prob_def, hammingWeightGaussianPosterior_def, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (hammingWeightGaussianWeight_pos σ y k).le hpos.le)]
  simp only [hammingWeightGaussianWeight_apply]

/-- `y ↦ hammingWeightGaussianPosterior σ hσ y` is a measurable posterior family. -/
theorem isMeasurablePosterior_hammingWeightGaussianPosterior {n : ℕ} (σ : ℝ) (hσ : 0 < σ) :
    IsMeasurablePosterior (hammingWeightGaussianPosterior (n := n) σ hσ) :=
  (isMeasurablePosterior_iff _).mpr fun k ↦ by
    simp_rw [prob_hammingWeightGaussianPosterior]
    have hw : ∀ j : Fin (2 ^ n),
        Measurable fun y : ℝ ↦ Real.exp (-(y - (hammingWeight j : ℝ)) ^ 2 / (2 * σ ^ 2)) :=
      fun j ↦ Real.measurable_exp.comp
        ((((measurable_id.sub measurable_const).pow_const 2).neg).div_const (2 * σ ^ 2))
    exact (hw k).div (Finset.measurable_sum Finset.univ fun j _ ↦ hw j)

/-- Marginal observation distribution `ν = 2^(-n) ∑_{k ∈ Fin (2^n)} N(w_H(k), σ^2)`. -/
def hammingWeightGaussianMarginal (n : ℕ) (σ : ℝ) : Measure ℝ :=
  ((2 : ℝ≥0∞) ^ n)⁻¹ •
    ∑ k : Fin (2 ^ n), ProbabilityTheory.gaussianReal (hammingWeight k) ⟨σ ^ 2, sq_nonneg σ⟩

/-- Definitional unfolding of `hammingWeightGaussianMarginal`. -/
lemma hammingWeightGaussianMarginal_def (n : ℕ) (σ : ℝ) :
    hammingWeightGaussianMarginal n σ =
      ((2 : ℝ≥0∞) ^ n)⁻¹ •
        ∑ k : Fin (2 ^ n),
          ProbabilityTheory.gaussianReal (hammingWeight k) ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [hammingWeightGaussianMarginal]

/-- Set evaluation of `hammingWeightGaussianMarginal n σ`. -/
@[simp, grind =]
theorem hammingWeightGaussianMarginal_apply (n : ℕ) (σ : ℝ) (s : Set ℝ) :
    hammingWeightGaussianMarginal n σ s =
      ((2 : ℝ≥0∞) ^ n)⁻¹ *
        ∑ k : Fin (2 ^ n),
          ProbabilityTheory.gaussianReal (hammingWeight k) ⟨σ ^ 2, sq_nonneg σ⟩ s := by
  rw [hammingWeightGaussianMarginal_def, smul_apply, measure_finset_sum_apply, smul_eq_mul]

/-- `hammingWeightGaussianMarginal n σ` is a probability measure for all `n` and `σ`. -/
instance isProbabilityMeasure_hammingWeightGaussianMarginal (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (hammingWeightGaussianMarginal n σ) := by
  refine ⟨?_⟩
  rw [hammingWeightGaussianMarginal_apply]
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change ((2 : ℝ≥0∞) ^ n)⁻¹ * ∑ k : Fin (2 ^ n),
    ProbabilityTheory.gaussianReal (hammingWeight k) v Set.univ = 1
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (pow_ne_zero n (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

/-- Forward Gaussian channel Markov kernel `k ↦ N(w_H(k), σ^2)` on `Fin (2 ^ n)`. -/
def hammingWeightGaussianKernel (n : ℕ) (σ : ℝ) : Kernel (Fin (2 ^ n)) ℝ :=
  Kernel.ofFunOfCountable fun k ↦
    ProbabilityTheory.gaussianReal (hammingWeight k) ⟨σ ^ 2, sq_nonneg σ⟩

/-- Pointwise evaluation of `hammingWeightGaussianKernel`. -/
@[simp, grind =]
theorem hammingWeightGaussianKernel_apply (n : ℕ) (σ : ℝ) (k : Fin (2 ^ n)) :
    hammingWeightGaussianKernel n σ k =
      ProbabilityTheory.gaussianReal (hammingWeight k) ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [hammingWeightGaussianKernel]; rfl

/-- `hammingWeightGaussianKernel n σ` is a Markov kernel. -/
instance isMarkovKernel_hammingWeightGaussianKernel (n : ℕ) (σ : ℝ) :
    IsMarkovKernel (hammingWeightGaussianKernel n σ) :=
  ⟨fun k ↦ by
    rw [hammingWeightGaussianKernel_apply]
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _⟩

/-- **Bayes' rule for the Hamming weight Gaussian posterior**: for `σ > 0`, the posterior mass
at `k` equals `gaussianPDFReal (w_H(k)) σ^2 y / ∑ j, gaussianPDFReal (w_H(j)) σ^2 y`. -/
theorem prob_hammingWeightGaussianPosterior_eq_gaussianPDFReal {n : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (y : ℝ) (k : Fin (2 ^ n)) :
    prob (hammingWeightGaussianPosterior σ hσ y) k =
      ProbabilityTheory.gaussianPDFReal (hammingWeight k) ⟨σ ^ 2, sq_nonneg σ⟩ y /
        ∑ j : Fin (2 ^ n),
          ProbabilityTheory.gaussianPDFReal (hammingWeight j) ⟨σ ^ 2, sq_nonneg σ⟩ y := by
  let c : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr
    (mul_pos (mul_pos zero_lt_two Real.pi_pos) (sq_pos_of_pos hσ))).ne'
  have hpdf : ∀ j : Fin (2 ^ n),
      ProbabilityTheory.gaussianPDFReal (hammingWeight j) ⟨σ ^ 2, sq_nonneg σ⟩ y =
        c * Real.exp (-(y - (hammingWeight j : ℝ)) ^ 2 / (2 * σ ^ 2)) := fun j ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def (hammingWeight j) ⟨σ ^ 2, sq_nonneg σ⟩]; rfl
  simp_rw [hpdf, ← Finset.mul_sum, mul_div_mul_left _ _ hc, prob_hammingWeightGaussianPosterior]

/-- Explicit Bayes' rule with uniform key prior `(2 ^ n : ℝ)⁻¹`. -/
theorem prob_hammingWeightGaussianPosterior_bayes {n : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (y : ℝ) (k : Fin (2 ^ n)) :
    prob (hammingWeightGaussianPosterior σ hσ y) k =
      ((2 ^ n : ℝ)⁻¹ *
        ProbabilityTheory.gaussianPDFReal (hammingWeight k) ⟨σ ^ 2, sq_nonneg σ⟩ y) /
        ∑ j : Fin (2 ^ n), (2 ^ n : ℝ)⁻¹ *
          ProbabilityTheory.gaussianPDFReal (hammingWeight j) ⟨σ ^ 2, sq_nonneg σ⟩ y := by
  have h2 : (2 ^ n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [← Finset.mul_sum, mul_div_mul_left _ _ h2,
    prob_hammingWeightGaussianPosterior_eq_gaussianPDFReal σ hσ y k]

private lemma setLIntegral_prob_hammingWeightGaussianPosterior {n : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (v : ℝ≥0) (hv_eq : (v : ℝ) = σ ^ 2) {s : Set ℝ} (hs : MeasurableSet s) (k : Fin (2 ^ n)) :
    ∫⁻ y in s, ENNReal.ofReal (prob (hammingWeightGaussianPosterior σ hσ y) k)
        ∂(hammingWeightGaussianMarginal n σ) =
      ((2 : ℝ≥0∞) ^ n)⁻¹ * ProbabilityTheory.gaussianReal (hammingWeight k) v s := by
  have hv : v ≠ 0 := fun h ↦ (sq_pos_of_pos hσ).ne' (hv_eq ▸ congrArg NNReal.toReal h)
  have hv_sub : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = v := Subtype.ext hv_eq.symm
  let f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (prob (hammingWeightGaussianPosterior σ hσ y) k)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    ((isMeasurablePosterior_iff _).mp (isMeasurablePosterior_hammingWeightGaussianPosterior σ hσ) k)
  have hmarg : (hammingWeightGaussianMarginal n σ).restrict s =
      ((2 : ℝ≥0∞) ^ n)⁻¹ • ∑ j : Fin (2 ^ n),
        (ProbabilityTheory.gaussianReal (hammingWeight j) v).restrict s := by
    rw [hammingWeightGaussianMarginal_def, hv_sub, Measure.restrict_smul]
    congr 1
    induction (Finset.univ : Finset (Fin (2 ^ n))) using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => rw [Finset.sum_insert hj, Measure.restrict_add, ih, Finset.sum_insert hj]
  rw [hmarg, lintegral_smul_measure, lintegral_finset_sum_measure, smul_eq_mul]
  congr 1
  have hsum : (∑ j : Fin (2 ^ n),
      ∫⁻ y in s, f y ∂(ProbabilityTheory.gaussianReal (hammingWeight j) v)) =
      ∑ j : Fin (2 ^ n),
        ∫⁻ y in s, (ProbabilityTheory.gaussianPDF (hammingWeight j) v * f) y ∂volume := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv]
    exact setLIntegral_withDensity_eq_setLIntegral_mul volume
      (ProbabilityTheory.measurable_gaussianPDF _ _) hf hs
  rw [hsum, ← lintegral_finset_sum_fun Finset.univ (volume.restrict s) _
    (fun j _ ↦ (ProbabilityTheory.measurable_gaussianPDF _ _).mul hf)]
  have hpt : (fun y : ℝ ↦ ∑ j : Fin (2 ^ n),
      (ProbabilityTheory.gaussianPDF (hammingWeight j) v * f) y) =
      ProbabilityTheory.gaussianPDF (hammingWeight k) v := by
    ext y
    let g : Fin (2 ^ n) → ℝ := fun j ↦ ProbabilityTheory.gaussianPDFReal (hammingWeight j) v y
    have hg_nn : ∀ j, 0 ≤ g j := fun j ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
    have hg_pos : 0 < ∑ j : Fin (2 ^ n), g j :=
      Finset.sum_pos' (fun j _ ↦ hg_nn j)
        ⟨k, Finset.mem_univ k, ProbabilityTheory.gaussianPDFReal_pos _ _ _ hv⟩
    have hf_eq : f y = ENNReal.ofReal (g k / ∑ j : Fin (2 ^ n), g j) := by
      simp only [f, prob_hammingWeightGaussianPosterior_eq_gaussianPDFReal σ hσ y k, hv_sub, g]
    simp only [Pi.mul_apply, ProbabilityTheory.gaussianPDF_def, hf_eq]
    have hprod : (∑ j : Fin (2 ^ n),
        ENNReal.ofReal (g j) * ENNReal.ofReal (g k / ∑ m : Fin (2 ^ n), g m)) =
        ∑ j : Fin (2 ^ n), ENNReal.ofReal (g j * (g k / ∑ m : Fin (2 ^ n), g m)) :=
      Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_mul (hg_nn j)).symm
    rw [hprod, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
        mul_nonneg (hg_nn j) (div_nonneg (hg_nn k) hg_pos.le)),
      ← Finset.sum_mul, mul_div_cancel₀ _ hg_pos.ne']
  rw [hpt, ← ProbabilityTheory.gaussianReal_apply (hammingWeight k) hv s]

/-- First marginal of the Hamming weight Gaussian joint measure is
`hammingWeightGaussianMarginal n σ`. -/
theorem map_fst_jointMeasure_hammingWeightGaussian (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    Measure.map Prod.fst
        (jointMeasure (hammingWeightGaussianMarginal n σ)
          (hammingWeightGaussianPosterior (n := n) σ hσ)
          (isMeasurablePosterior_hammingWeightGaussianPosterior σ hσ)) =
      hammingWeightGaussianMarginal n σ := by
  rw [jointMeasure_def]
  exact Measure.fst_compProd (μ := hammingWeightGaussianMarginal n σ)
    (κ := posteriorKernel (hammingWeightGaussianPosterior (n := n) σ hσ)
      (isMeasurablePosterior_hammingWeightGaussianPosterior σ hσ))

/-- Second marginal (secret key distribution) of the Hamming weight Gaussian joint measure is
`(PMF.uniformFintype (Fin (2 ^ n))).toMeasure`. -/
theorem map_snd_jointMeasure_hammingWeightGaussian (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    Measure.map Prod.snd
        (jointMeasure (hammingWeightGaussianMarginal n σ)
          (hammingWeightGaussianPosterior (n := n) σ hσ)
          (isMeasurablePosterior_hammingWeightGaussianPosterior σ hσ)) =
      (PMF.uniformFintype (Fin (2 ^ n))).toMeasure := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  let p := hammingWeightGaussianPosterior (n := n) σ hσ
  let hp := isMeasurablePosterior_hammingWeightGaussianPosterior (n := n) σ hσ
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [Measure.map_apply measurable_snd (measurableSet_singleton k), jointMeasure_def,
    Measure.compProd_apply ((measurableSet_singleton k).preimage measurable_snd)]
  have hpre : ∫⁻ y, posteriorKernel p hp y (Prod.mk y ⁻¹' (Prod.snd ⁻¹' {k}))
      ∂hammingWeightGaussianMarginal n σ =
      ∫⁻ y, ENNReal.ofReal (prob (p y) k) ∂hammingWeightGaussianMarginal n σ := by
    refine lintegral_congr fun y ↦ ?_
    have hset : Prod.mk y ⁻¹' (Prod.snd ⁻¹' {k}) = ({k} : Set (Fin (2 ^ n))) := by ext x; simp
    rw [hset, posteriorKernel_apply, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
      prob_def, ENNReal.ofReal_toReal ((p y).apply_ne_top k)]
  have huniv := setLIntegral_prob_hammingWeightGaussianPosterior σ hσ v rfl MeasurableSet.univ k
  rw [Measure.restrict_univ, measure_univ, mul_one] at huniv
  rw [hpre, huniv, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    PMF.uniformFintype_apply]
  simp

/-- Disintegration of the Hamming weight Gaussian joint measure: conditional distribution of
`Prod.snd` given `Prod.fst` is `posteriorKernel`. -/
theorem hasCondDistrib_snd_fst_jointMeasure_hammingWeightGaussian (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    HasCondDistrib Prod.snd Prod.fst
      (posteriorKernel (hammingWeightGaussianPosterior (n := n) σ hσ)
        (isMeasurablePosterior_hammingWeightGaussianPosterior σ hσ))
      (jointMeasure (hammingWeightGaussianMarginal n σ)
        (hammingWeightGaussianPosterior (n := n) σ hσ)
        (isMeasurablePosterior_hammingWeightGaussianPosterior σ hσ)) :=
  hasCondDistrib_jointMeasure _ _ _

/-- Swapping coordinates in
`(PMF.uniformFintype (Fin (2 ^ n))).toMeasure ⊗ₘ hammingWeightGaussianKernel n σ` yields
`jointMeasure (hammingWeightGaussianMarginal n σ) (hammingWeightGaussianPosterior σ hσ)`. -/
theorem map_swap_jointMeasure_hammingWeightGaussian (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    Measure.map Prod.swap
        ((PMF.uniformFintype (Fin (2 ^ n))).toMeasure ⊗ₘ hammingWeightGaussianKernel n σ) =
      jointMeasure (hammingWeightGaussianMarginal n σ)
        (hammingWeightGaussianPosterior (n := n) σ hσ)
        (isMeasurablePosterior_hammingWeightGaussianPosterior σ hσ) := by
  let p := hammingWeightGaussianPosterior (n := n) σ hσ
  let hp := isMeasurablePosterior_hammingWeightGaussianPosterior (n := n) σ hσ
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  have hpre : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by ext ⟨k, y⟩; simp [and_comm]
  rw [Measure.map_apply measurable_swap (hs.prod ht), hpre, Measure.compProd_apply_prod ht hs,
    setLIntegral_fintype_eq_sum _ _ _ ht, jointMeasure_def, Measure.compProd_apply_prod hs ht,
    setLIntegral_posteriorKernel (hammingWeightGaussianMarginal n σ) p hp s t]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ t
  · simp only [Set.indicator_of_mem hk]
    rw [hammingWeightGaussianKernel_apply,
      PMF.toMeasure_apply_singleton (PMF.uniformFintype _) k (measurableSet_singleton k),
      PMF.uniformFintype_apply,
      setLIntegral_prob_hammingWeightGaussianPosterior σ hσ v rfl hs k, mul_comm]
    simp [v]
  · simp only [Set.indicator_of_notMem hk]

/-- Forward disintegration: conditional distribution of `Prod.fst` given `Prod.snd` is
`hammingWeightGaussianKernel n σ`. -/
theorem hasCondDistrib_fst_snd_jointMeasure_hammingWeightGaussian (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    HasCondDistrib Prod.fst Prod.snd (hammingWeightGaussianKernel n σ)
      (jointMeasure (hammingWeightGaussianMarginal n σ)
        (hammingWeightGaussianPosterior (n := n) σ hσ)
        (isMeasurablePosterior_hammingWeightGaussianPosterior σ hσ)) := by
  refine ⟨measurable_swap.aemeasurable, ?_⟩
  have hswap : Measure.map (fun ω : ℝ × Fin (2 ^ n) ↦ (ω.2, ω.1))
      (jointMeasure (hammingWeightGaussianMarginal n σ)
        (hammingWeightGaussianPosterior (n := n) σ hσ)
        (isMeasurablePosterior_hammingWeightGaussianPosterior σ hσ)) =
      (PMF.uniformFintype (Fin (2 ^ n))).toMeasure ⊗ₘ hammingWeightGaussianKernel n σ := by
    change (jointMeasure (hammingWeightGaussianMarginal n σ)
      (hammingWeightGaussianPosterior (n := n) σ hσ)
      (isMeasurablePosterior_hammingWeightGaussianPosterior σ hσ)).map Prod.swap = _
    rw [← map_swap_jointMeasure_hammingWeightGaussian n σ hσ,
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  rwa [map_snd_jointMeasure_hammingWeightGaussian n σ hσ]

/-- Pushforward of independent `K ~ U(2^n)` and `N ~ N(0, σ^2)` under
`(k, z) ↦ ((hammingWeight k : ℝ) + z, k)` equals
`jointMeasure (hammingWeightGaussianMarginal n σ) (hammingWeightGaussianPosterior σ hσ)`. -/
theorem map_add_hammingWeight_gaussianReal (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ((PMF.uniformFintype (Fin (2 ^ n))).toMeasure.prod
        (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).map
        (fun kz : Fin (2 ^ n) × ℝ ↦ ((hammingWeight kz.1 : ℝ) + kz.2, kz.1)) =
      jointMeasure (hammingWeightGaussianMarginal n σ)
        (hammingWeightGaussianPosterior (n := n) σ hσ)
        (isMeasurablePosterior_hammingWeightGaussianPosterior σ hσ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v
  let μK : Measure (Fin (2 ^ n)) := (PMF.uniformFintype (Fin (2 ^ n))).toMeasure
  let μN : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
  let φ : Fin (2 ^ n) × ℝ → ℝ × Fin (2 ^ n) := fun kz ↦ ((hammingWeight kz.1 : ℝ) + kz.2, kz.1)
  have hadd : Measurable (fun kz : Fin (2 ^ n) × ℝ ↦ (hammingWeight kz.1 : ℝ) + kz.2) :=
    measurable_from_prod_countable_right fun k ↦ measurable_const_add (hammingWeight k : ℝ)
  have hφ : Measurable φ := hadd.prodMk measurable_fst
  let p := hammingWeightGaussianPosterior (n := n) σ hσ
  let hp := isMeasurablePosterior_hammingWeightGaussianPosterior (n := n) σ hσ
  symm
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  rw [jointMeasure_def, Measure.compProd_apply_prod hs ht,
    setLIntegral_posteriorKernel (hammingWeightGaussianMarginal n σ) p hp s t,
    Measure.map_apply hφ (hs.prod ht), Measure.prod_apply (hφ (hs.prod ht)), lintegral_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hμK : μK {k} = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    dsimp only [μK]
    rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k), PMF.uniformFintype_apply]
    simp
  by_cases hk : k ∈ t
  · simp only [Set.indicator_of_mem hk]
    have hpre_k : Prod.mk k ⁻¹' (φ ⁻¹' (s ×ˢ t)) =
        (fun z : ℝ ↦ (hammingWeight k : ℝ) + z) ⁻¹' s := by
      ext z; simp [φ, hk]
    have hgauss : μN ((fun z : ℝ ↦ (hammingWeight k : ℝ) + z) ⁻¹' s) =
        ProbabilityTheory.gaussianReal (hammingWeight k) v s := by
      dsimp only [μN]
      rw [← Measure.map_apply (measurable_const_add (hammingWeight k : ℝ)) hs,
        ProbabilityTheory.gaussianReal_map_const_add, zero_add]
    rw [hpre_k, hgauss, hμK,
      setLIntegral_prob_hammingWeightGaussianPosterior σ hσ v rfl hs k, mul_comm]
  · simp only [Set.indicator_of_notMem hk]
    have hpre_k : Prod.mk k ⁻¹' (φ ⁻¹' (s ×ˢ t)) = ∅ := by ext z; simp [φ, hk]
    rw [hpre_k, measure_empty, zero_mul]

/-- Marginal pushforward of `Y = (hammingWeight K : ℝ) + N` for independent `K ~ U(2^n)` and
`N ~ N(0, σ^2)` equals `hammingWeightGaussianMarginal n σ`. -/
theorem map_add_hammingWeight_gaussianReal_marginal (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ((PMF.uniformFintype (Fin (2 ^ n))).toMeasure.prod
        (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).map
        (fun kz : Fin (2 ^ n) × ℝ ↦ (hammingWeight kz.1 : ℝ) + kz.2) =
      hammingWeightGaussianMarginal n σ := by
  have hadd : Measurable (fun kz : Fin (2 ^ n) × ℝ ↦ (hammingWeight kz.1 : ℝ) + kz.2) :=
    measurable_from_prod_countable_right fun k ↦ measurable_const_add (hammingWeight k : ℝ)
  have hφ : Measurable (fun kz : Fin (2 ^ n) × ℝ ↦ ((hammingWeight kz.1 : ℝ) + kz.2, kz.1)) :=
    hadd.prodMk measurable_fst
  have hfst : (fun kz : Fin (2 ^ n) × ℝ ↦ (hammingWeight kz.1 : ℝ) + kz.2) =
      Prod.fst ∘ (fun kz : Fin (2 ^ n) × ℝ ↦ ((hammingWeight kz.1 : ℝ) + kz.2, kz.1)) := rfl
  rw [hfst, ← Measure.map_map measurable_fst hφ, map_add_hammingWeight_gaussianReal n σ hσ,
    map_fst_jointMeasure_hammingWeightGaussian n σ hσ]

/-- **Theorem 1 instantiation for the Hamming weight Gaussian model (`α = 1`, `main.tex`
line 616)**: lower bound on `G_1(K|Y)` in terms of `H(K|Y)` and upper bound on `ΔG_1(K; Y)`
in terms of `ΔH_1(K; Y)` for `(hammingWeightGaussianMarginal n σ,
hammingWeightGaussianPosterior σ hσ)`. -/
theorem hammingWeightGaussian_shannon_bound (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    (∀ {γ : ℝ}, 0 < γ → γ ≤ 1 →
      (if γ = 1 then Real.log ((2 ^ n : ℕ) : ℝ) else
          Real.log (γ * (1 - γ ^ (2 ^ n)) / (1 - γ)) -
            Real.log γ *
              (1 / (1 - γ) - ((2 ^ n : ℕ) : ℝ) * γ ^ (2 ^ n) / (1 - γ ^ (2 ^ n)))) ≤
        condShannonEntropy (hammingWeightGaussianMarginal n σ)
          (hammingWeightGaussianPosterior (n := n) σ hσ) →
      (if γ = 1 then (((2 ^ n : ℕ) : ℝ) + 1) / 2 else
        1 / (1 - γ) - ((2 ^ n : ℕ) : ℝ) * γ ^ (2 ^ n) / (1 - γ ^ (2 ^ n))) ≤
        condGuessingEntropy 1 (hammingWeightGaussianMarginal n σ)
          (hammingWeightGaussianPosterior (n := n) σ hσ)) ∧
    (∀ {μ : ℝ}, 0 < μ →
      infoAdvantage 1 (hammingWeightGaussianMarginal n σ)
          (hammingWeightGaussianPosterior (n := n) σ hσ) ≤
        Real.log (((2 ^ n : ℕ) : ℝ) * Real.sinh μ / Real.sinh (((2 ^ n : ℕ) : ℝ) * μ)) +
          2 * μ * Real.log (Real.exp 1) *
            (1 / 2 * (((2 ^ n : ℕ) : ℝ) * Real.coth (((2 ^ n : ℕ) : ℝ) * μ) - Real.coth μ)) →
      guessingAdvantage 1 (hammingWeightGaussianMarginal n σ)
          (hammingWeightGaussianPosterior (n := n) σ hσ) ≤
        1 / 2 * (((2 ^ n : ℕ) : ℝ) * Real.coth (((2 ^ n : ℕ) : ℝ) * μ) - Real.coth μ)) := by
  have hp := isMeasurablePosterior_hammingWeightGaussianPosterior (n := n) σ hσ
  exact ⟨fun {_γ} hγ0 hγ1 hH ↦ optimal_lower_bound_GH hp hγ0 hγ1 hH,
    fun {_μ} hμ hH ↦ optimal_upper_bound_deltaG_deltaH hp hμ hH⟩

/-- **Theorem 3 instantiation (`α = 1 / 2`, `ρ = 1`, `main.tex` line 616)**: lower bound on
`G_1(K|Y)` vs. `H_{1/2}(K|Y)` for the Hamming weight Gaussian leakage model. -/
theorem hammingWeightGaussian_renyi_half_bound (n : ℕ) (σ : ℝ) (hσ : 0 < σ) {γ : ℝ}
    (hγ : 0 < γ) (hH : holderConj (1 / 2) * Real.log (subRenyiDenom (2 ^ n) (1 / 2) 1 γ) +
        (1 - holderConj (1 / 2)) * Real.log (subRenyiNum (2 ^ n) (1 / 2) 1 γ) ≤
      condRenyiEntropy (1 / 2) (hammingWeightGaussianMarginal n σ)
        (hammingWeightGaussianPosterior (n := n) σ hσ)) :
    1 + γ⁻¹ * (subRenyiNum (2 ^ n) (1 / 2) 1 γ / subRenyiDenom (2 ^ n) (1 / 2) 1 γ - 1) ≤
      condGuessingEntropy 1 (hammingWeightGaussianMarginal n σ)
        (hammingWeightGaussianPosterior (n := n) σ hσ) := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  exact optimal_lower_bound_GrhoHalpha_of_lt_one (hammingWeightGaussianMarginal n σ)
    (isMeasurablePosterior_hammingWeightGaussianPosterior (n := n) σ hσ)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) zero_le_one hγ hH

end HammingWeightModel

/-! ### Section III-E: Random Probing Model and Theorem 4 -/

section RandomProbingModel

variable {M : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- `q : PMF (Fin M)` is fiber-uniform if it is uniform on a nonempty subset `S ⊆ Fin M`. -/
def IsFiberUniformPMF (q : PMF (Fin M)) : Prop :=
  ∃ S : Finset (Fin M), S.Nonempty ∧ ∀ i : Fin M, prob q i = if i ∈ S then (S.card : ℝ)⁻¹ else 0

/-- Definitional unfolding of `IsFiberUniformPMF`. -/
lemma isFiberUniformPMF_def (q : PMF (Fin M)) :
    IsFiberUniformPMF q = (∃ S : Finset (Fin M), S.Nonempty ∧
      ∀ i : Fin M, prob q i = if i ∈ S then (S.card : ℝ)⁻¹ else 0) := by
  rw [IsFiberUniformPMF]

/-- Characterization of `IsFiberUniformPMF q`. -/
@[simp, grind =]
theorem isFiberUniformPMF_iff (q : PMF (Fin M)) :
    IsFiberUniformPMF q ↔ ∃ S : Finset (Fin M), S.Nonempty ∧
      ∀ i : Fin M, prob q i = if i ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  rw [IsFiberUniformPMF]

/-- Uniform PMF on a nonempty subset `S : Finset (Fin M)`. -/
def fiberUniformPMF (S : Finset (Fin M)) (hS : S.Nonempty) : PMF (Fin M) :=
  PMF.ofFintype (fun i : Fin M ↦ if i ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) (by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
        (ENNReal.natCast_ne_top S.card)])

/-- Definitional unfolding of `fiberUniformPMF`. -/
lemma fiberUniformPMF_def (S : Finset (Fin M)) (hS : S.Nonempty) :
    fiberUniformPMF S hS =
      PMF.ofFintype (fun i : Fin M ↦ if i ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) (by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
            (ENNReal.natCast_ne_top S.card)]) := by
  rw [fiberUniformPMF]

/-- Pointwise real probability mass of `fiberUniformPMF S hS` at `i : Fin M`. -/
@[grind =]
theorem prob_fiberUniformPMF (S : Finset (Fin M)) (hS : S.Nonempty) (i : Fin M) :
    prob (fiberUniformPMF S hS) i = if i ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  rw [prob_def, fiberUniformPMF_def, PMF.ofFintype_apply]; split_ifs <;> simp

/-- Every `fiberUniformPMF S hS` satisfies `IsFiberUniformPMF`. -/
theorem isFiberUniformPMF_fiberUniformPMF (S : Finset (Fin M)) (hS : S.Nonempty) :
    IsFiberUniformPMF (fiberUniformPMF S hS) := ⟨S, hS, prob_fiberUniformPMF S hS⟩

/-- `PMF.uniformFintype (Fin M)` is fiber-uniform on `Finset.univ`. -/
theorem isFiberUniformPMF_uniformFintype [NeZero M] :
    IsFiberUniformPMF (PMF.uniformFintype (Fin M)) :=
  ⟨Finset.univ, Finset.univ_nonempty, fun i ↦ by simp⟩

/-- Any `q : PMF (Fin M)` matching `if i ∈ S then (S.card : ℝ)⁻¹ else 0` equals
`fiberUniformPMF S hS`. -/
theorem eq_fiberUniformPMF_of_prob {q : PMF (Fin M)} {S : Finset (Fin M)} (hS : S.Nonempty)
    (hq : ∀ i : Fin M, prob q i = if i ∈ S then (S.card : ℝ)⁻¹ else 0) :
    q = fiberUniformPMF S hS :=
  prob_eq_of_ext fun i ↦ (hq i).trans (prob_fiberUniformPMF S hS i).symm

/-- Shannon entropy of `fiberUniformPMF S hS` is `log |S|`. -/
@[simp]
theorem shannonEntropy_fiberUniformPMF (S : Finset (Fin M)) (hS : S.Nonempty) :
    shannonEntropy (fiberUniformPMF S hS) = Real.log S.card := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [shannonEntropy_def]
  have hterm : ∀ i : Fin M,
      prob (fiberUniformPMF S hS) i * Real.log (prob (fiberUniformPMF S hS) i) =
        if i ∈ S then -(S.card : ℝ)⁻¹ * Real.log S.card else 0 := fun i ↦ by
    rw [prob_fiberUniformPMF]; split_ifs <;> simp [Real.log_inv]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; field_simp

/-- For `α > 0`, Rényi `α`-norm of `fiberUniformPMF S hS` is `|S|^((1 - α) / α)`. -/
@[simp]
theorem renyiNorm_fiberUniformPMF (S : Finset (Fin M)) (hS : S.Nonempty) {α : ℝ} (hα : 0 < α) :
    renyiNorm α (fiberUniformPMF S hS) = (S.card : ℝ) ^ ((1 - α) / α) := by
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  rw [renyiNorm_def]
  have hterm : ∀ i : Fin M,
      prob (fiberUniformPMF S hS) i ^ α = if i ∈ S then ((S.card : ℝ)⁻¹) ^ α else 0 := fun i ↦ by
    rw [prob_fiberUniformPMF]; split_ifs <;> simp [Real.zero_rpow hα.ne']
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hdiv : (S.card : ℝ) * ((S.card : ℝ)⁻¹) ^ α = (S.card : ℝ) ^ (1 - α) := by
    rw [Real.inv_rpow hcard.le, Real.rpow_sub hcard, Real.rpow_one, div_eq_mul_inv]
  rw [hdiv, ← Real.rpow_mul hcard.le]; congr 1; ring

/-- For `α > 0`, Rényi entropy of `fiberUniformPMF S hS` is `log |S|`. -/
@[simp]
theorem renyiEntropy_fiberUniformPMF (S : Finset (Fin M)) (hS : S.Nonempty) {α : ℝ} (hα : 0 < α) :
    renyiEntropy α (fiberUniformPMF S hS) = Real.log S.card := by
  by_cases h1 : α = 1; · subst h1; simp
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr h1; have hα0 : α ≠ 0 := hα.ne'
  rw [renyiEntropy_of_ne_one h1, renyiNorm_fiberUniformPMF S hS hα, Real.log_rpow hcard,
    holderConj_def]; field_simp; ring

private lemma sum_range_add_one (k : ℕ) :
    (∑ x ∈ Finset.range k, ((x : ℝ) + 1)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- First-order guessing entropy `G_1` of `fiberUniformPMF S hS` is `(|S| + 1) / 2`. -/
@[simp]
theorem guessingEntropy_one_fiberUniformPMF (S : Finset (Fin M)) (hS : S.Nonempty) :
    guessingEntropy 1 (fiberUniformPMF S hS) = ((S.card : ℝ) + 1) / 2 := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  obtain ⟨σ, hσ⟩ := exists_perm_antitone_prob (fiberUniformPMF S hS)
  rw [guessingEntropy_eq_of_antitone_perm zero_le_one (fiberUniformPMF S hS) hσ,
    guessingMomentPerm_def]; simp only [Real.rpow_one]
  let A : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ σ i ∈ S
  have hsum_A : (∑ i : Fin M, prob (fiberUniformPMF S hS) (σ i) * rankVal i) =
      (S.card : ℝ)⁻¹ * ∑ i ∈ A, rankVal i := by
    have hterm : ∀ i : Fin M, prob (fiberUniformPMF S hS) (σ i) * rankVal i =
        if i ∈ A then (S.card : ℝ)⁻¹ * rankVal i else 0 := fun i ↦ by
      rw [prob_fiberUniformPMF]; by_cases hi : σ i ∈ S <;> simp [A, hi]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  have hA_card : A.card = S.card := by
    rw [show A = S.map σ.symm.toEmbedding by ext i; simp [A], Finset.card_map]
  let A' : Finset ℕ := A.map Fin.valEmbedding
  have hA'_card : A'.card = S.card := by rw [Finset.card_map, hA_card]
  have hdown : ∀ x ∈ A', ∀ y < x, y ∈ A' := fun x hx y hyx ↦ by
    rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
    let j : Fin M := ⟨y, lt_trans hyx i.isLt⟩
    have hjA : j ∈ A := by
      by_contra hjA
      have hiS : σ i ∈ S := (Finset.mem_filter.mp hi).2
      have hjS : σ j ∉ S := fun h ↦ hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      have hle : prob (fiberUniformPMF S hS) (σ i) ≤ prob (fiberUniformPMF S hS) (σ j) :=
        hσ (Fin.mk_le_mk.mpr hyx.le)
      simp only [prob_fiberUniformPMF, hiS, hjS, ↓reduceIte] at hle
      linarith [inv_pos.mpr hcard_pos]
    exact Finset.mem_map.mpr ⟨j, hjA, rfl⟩
  have hA'_sub : A' ⊆ Finset.range S.card := fun x hx ↦ by
    rw [Finset.mem_range]
    have hsub : Finset.range (x + 1) ⊆ A' := fun y hy ↦ by
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) with rfl | hlt
      · exact hx
      · exact hdown x hx y hlt
    have hle := Finset.card_le_card hsub; rwa [Finset.card_range, hA'_card] at hle
  have hA'_eq : A' = Finset.range S.card :=
    Finset.eq_of_subset_of_card_le hA'_sub (by rw [Finset.card_range, hA'_card])
  have hsum_rank : (∑ i ∈ A, rankVal i) = (S.card : ℝ) * ((S.card : ℝ) + 1) / 2 := by
    calc (∑ i ∈ A, rankVal i) = ∑ x ∈ A', ((x : ℝ) + 1) := by
          dsimp [A']; rw [Finset.sum_map]; simp_rw [rankVal_def]; rfl
      _ = (S.card : ℝ) * ((S.card : ℝ) + 1) / 2 := by rw [hA'_eq, sum_range_add_one]
  rw [hsum_A, hsum_rank]; field_simp

/-- Posterior family `p : Y → PMF (Fin M)` whose conditionals are fiber-uniform. -/
def IsRandomProbingPosterior (p : Y → PMF (Fin M)) : Prop := ∀ y : Y, IsFiberUniformPMF (p y)

omit [MeasurableSpace Y] in
/-- Definitional unfolding of `IsRandomProbingPosterior`. -/
lemma isRandomProbingPosterior_def (p : Y → PMF (Fin M)) :
    IsRandomProbingPosterior p = ∀ y : Y, IsFiberUniformPMF (p y) := by
  rw [IsRandomProbingPosterior]

omit [MeasurableSpace Y] in
/-- Characterization of `IsRandomProbingPosterior p`. -/
@[simp, grind =]
theorem isRandomProbingPosterior_iff (p : Y → PMF (Fin M)) :
    IsRandomProbingPosterior p ↔ ∀ y : Y, IsFiberUniformPMF (p y) := by
  rw [IsRandomProbingPosterior]

/-- Effective fiber cardinality `2 G_1(q) - 1` of `q : PMF (Fin M)`. -/
def fiberSize (q : PMF (Fin M)) : ℝ := 2 * guessingEntropy 1 q - 1

/-- Definitional unfolding of `fiberSize`. -/
lemma fiberSize_def (q : PMF (Fin M)) : fiberSize q = 2 * guessingEntropy 1 q - 1 := by
  rw [fiberSize]

/-- For `fiberUniformPMF S hS`, `fiberSize` equals `(S.card : ℝ)`. -/
@[simp]
theorem fiberSize_fiberUniformPMF (S : Finset (Fin M)) (hS : S.Nonempty) :
    fiberSize (fiberUniformPMF S hS) = S.card := by
  rw [fiberSize_def, guessingEntropy_one_fiberUniformPMF]; ring

/-- For any fiber-uniform PMF `q : PMF (Fin M)`, `1 ≤ fiberSize q ≤ M`. -/
theorem IsFiberUniformPMF.fiberSize_mem_Icc {q : PMF (Fin M)} (hq : IsFiberUniformPMF q) :
    fiberSize q ∈ Set.Icc (1 : ℝ) (M : ℝ) := by
  rcases hq with ⟨S, hS, hprob⟩
  rw [eq_fiberUniformPMF_of_prob hS hprob, fiberSize_fiberUniformPMF]
  exact ⟨by exact_mod_cast hS.card_pos, by exact_mod_cast (Finset.card_le_univ S).trans (by simp)⟩

/-- For any `q : PMF (Fin M)`, `guessingEntropy 1 q = (1 + fiberSize q) / 2`. -/
theorem guessingEntropy_one_eq_fiberSize (q : PMF (Fin M)) :
    guessingEntropy 1 q = (1 + fiberSize q) / 2 := by rw [fiberSize_def]; ring

/-- For any fiber-uniform PMF `q : PMF (Fin M)`, `shannonEntropy q = log (fiberSize q)`. -/
theorem IsFiberUniformPMF.shannonEntropy_eq {q : PMF (Fin M)} (hq : IsFiberUniformPMF q) :
    shannonEntropy q = Real.log (fiberSize q) := by
  rcases hq with ⟨S, hS, hprob⟩
  rw [eq_fiberUniformPMF_of_prob hS hprob, shannonEntropy_fiberUniformPMF,
    fiberSize_fiberUniformPMF]

/-- For any fiber-uniform PMF `q : PMF (Fin M)`, `exp (shannonEntropy q) = fiberSize q`. -/
theorem IsFiberUniformPMF.exp_shannonEntropy_eq {q : PMF (Fin M)} (hq : IsFiberUniformPMF q) :
    Real.exp (shannonEntropy q) = fiberSize q :=
  hq.shannonEntropy_eq ▸ Real.exp_log (lt_of_lt_of_le zero_lt_one hq.fiberSize_mem_Icc.1)

/-- For any fiber-uniform PMF `q` and `α > 0`, `renyiNorm α q = (fiberSize q)^((1 - α) / α)`. -/
theorem IsFiberUniformPMF.renyiNorm_eq {q : PMF (Fin M)} (hq : IsFiberUniformPMF q)
    {α : ℝ} (hα : 0 < α) :
    renyiNorm α q = fiberSize q ^ ((1 - α) / α) := by
  rcases hq with ⟨S, hS, hprob⟩
  rw [eq_fiberUniformPMF_of_prob hS hprob, renyiNorm_fiberUniformPMF S hS hα,
    fiberSize_fiberUniformPMF]

/-- Pointwise `fiberSize (p y)` of a measurable posterior is measurable. -/
theorem IsMeasurablePosterior.measurable_fiberSize {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) : Measurable fun y ↦ fiberSize (p y) :=
  ((hp.measurable_guessingEntropy 1).const_mul 2).sub measurable_const

/-- Under a probability measure `ν`, `y ↦ fiberSize (p y)` is Bochner integrable. -/
theorem IsMeasurablePosterior.integrable_fiberSize {ν : Measure Y} [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    Integrable (fun y ↦ fiberSize (p y)) ν :=
  ((hp.integrable_guessingEntropy 1).const_mul 2).sub (integrable_const 1)

/-- For any measurable posterior `p`,
`∫ y, fiberSize (p y) ∂ν = 2 * condGuessingEntropy 1 ν p - 1`. -/
theorem integral_fiberSize_eq (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    ∫ y, fiberSize (p y) ∂ν = 2 * condGuessingEntropy 1 ν p - 1 := by
  simp_rw [fiberSize_def]
  rw [integral_sub ((hp.integrable_guessingEntropy 1).const_mul 2) (integrable_const 1),
    integral_const_mul, integral_const, probReal_univ, one_smul, condGuessingEntropy_def]

/-- Preimage fiber `{k ∈ Fin M | f z k = w}` for `f : Z → Fin M → W` at `(z, w) : Z × W`. -/
def randomProbingFiber {M : ℕ} {Z W : Type*} [DecidableEq W]
    (f : Z → Fin M → W) (y : Z × W) : Finset (Fin M) :=
  Finset.univ.filter fun k : Fin M ↦ f y.1 k = y.2

/-- Definitional unfolding of `randomProbingFiber`. -/
lemma randomProbingFiber_def {M : ℕ} {Z W : Type*} [DecidableEq W]
    (f : Z → Fin M → W) (y : Z × W) :
    randomProbingFiber f y = Finset.univ.filter fun k : Fin M ↦ f y.1 k = y.2 := by
  rw [randomProbingFiber]

/-- Membership characterization for `randomProbingFiber`. -/
@[simp, grind =]
theorem mem_randomProbingFiber {M : ℕ} {Z W : Type*} [DecidableEq W]
    (f : Z → Fin M → W) (y : Z × W) (k : Fin M) :
    k ∈ randomProbingFiber f y ↔ f y.1 k = y.2 := by
  simp [randomProbingFiber_def]

/-- Concrete Bayesian posterior for `Y = (Z, f_Z(K))` under `K ~ U(M)`: given `Y = (z, w)`, `K` is
uniform on `{k | f z k = w}` whenever nonempty. -/
def randomProbingChannelPosterior {M : ℕ} [NeZero M] {Z W : Type*} [DecidableEq W]
    (f : Z → Fin M → W) (y : Z × W) : PMF (Fin M) :=
  if h : (randomProbingFiber f y).Nonempty then
    fiberUniformPMF (randomProbingFiber f y) h
  else
    PMF.uniformFintype (Fin M)

/-- Definitional unfolding of `randomProbingChannelPosterior`. -/
lemma randomProbingChannelPosterior_def {M : ℕ} [NeZero M] {Z W : Type*} [DecidableEq W]
    (f : Z → Fin M → W) (y : Z × W) :
    randomProbingChannelPosterior f y =
      if h : (randomProbingFiber f y).Nonempty then
        fiberUniformPMF (randomProbingFiber f y) h
      else
        PMF.uniformFintype (Fin M) := by
  rw [randomProbingChannelPosterior]

/-- Pointwise posterior probability at a realized observation `(z, f z k)`. -/
theorem prob_randomProbingChannelPosterior_self {M : ℕ} [NeZero M] {Z W : Type*} [DecidableEq W]
    (f : Z → Fin M → W) (z : Z) (k j : Fin M) :
    prob (randomProbingChannelPosterior f (z, f z k)) j =
      if f z j = f z k then ((randomProbingFiber f (z, f z k)).card : ℝ)⁻¹ else 0 := by
  have hne : (randomProbingFiber f (z, f z k)).Nonempty := ⟨k, by simp⟩
  rw [randomProbingChannelPosterior_def, dite_eq_left hne, prob_fiberUniformPMF]
  simp only [mem_randomProbingFiber]

/-- `randomProbingChannelPosterior f` satisfies `IsRandomProbingPosterior`. -/
theorem isRandomProbingPosterior_randomProbingChannelPosterior {M : ℕ} [NeZero M]
    {Z W : Type*} [DecidableEq W] (f : Z → Fin M → W) :
    IsRandomProbingPosterior (randomProbingChannelPosterior f) :=
  (isRandomProbingPosterior_iff _).mpr fun y ↦ by
    rw [randomProbingChannelPosterior_def]
    split_ifs with h
    · exact isFiberUniformPMF_fiberUniformPMF _ h
    · exact isFiberUniformPMF_uniformFintype

/-- Whenever `z ↦ f z k` is measurable for each `k` and `W` has measurable equality,
`randomProbingChannelPosterior f` is a measurable posterior family. -/
theorem isMeasurablePosterior_randomProbingChannelPosterior {M : ℕ} [NeZero M]
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableEq W] [DecidableEq W]
    (f : Z → Fin M → W) (hf : ∀ k : Fin M, Measurable (fun z ↦ f z k)) :
    IsMeasurablePosterior (randomProbingChannelPosterior f) :=
  (isMeasurablePosterior_iff _).mpr fun k ↦ by
    classical
    let E : Fin M → Set (Z × W) := fun j ↦ {y : Z × W | f y.1 j = y.2}
    have hE : ∀ j : Fin M, MeasurableSet (E j) := fun j ↦
      measurableSet_eq_fun ((hf j).comp measurable_fst) measurable_snd
    let U : Set (Z × W) := ⋃ j : Fin M, E j
    have hcard : Measurable fun y : Z × W ↦ ∑ j : Fin M, if y ∈ E j then (1 : ℝ) else 0 :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        Measurable.ite (hE j) measurable_const measurable_const
    have heq : (fun y : Z × W ↦ prob (randomProbingChannelPosterior f y) k) =
        fun y : Z × W ↦ if y ∈ U then
          (if y ∈ E k then (∑ j : Fin M, if y ∈ E j then (1 : ℝ) else 0)⁻¹ else 0)
        else (M : ℝ)⁻¹ := by
      ext y; rw [randomProbingChannelPosterior_def]
      by_cases hyU : y ∈ U
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyU
        have hne : (randomProbingFiber f y).Nonempty := ⟨j, (mem_randomProbingFiber f y j).mpr hj⟩
        rw [dite_eq_left hne, ite_eq_left_iff.mpr (fun h ↦ absurd hyU h), prob_fiberUniformPMF]
        have hcard_eq : (∑ m : Fin M, if y ∈ E m then (1 : ℝ) else 0) =
            (randomProbingFiber f y).card := by
          rw [randomProbingFiber_def, Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : f y.1 m = y.2 <;> simp [E, hm]
        rw [hcard_eq]
        by_cases hyk : y ∈ E k
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyk h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ((mem_randomProbingFiber f y k).mpr hyk) h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyk),
            ite_eq_right_iff.mpr (fun h ↦ absurd ((mem_randomProbingFiber f y k).mp h) hyk)]
      · have hne : ¬ (randomProbingFiber f y).Nonempty := fun ⟨j, hj⟩ ↦
          hyU (Set.mem_iUnion.mpr ⟨j, (mem_randomProbingFiber f y j).mp hj⟩)
        rw [dite_eq_right hne, ite_eq_right_iff.mpr (fun h ↦ absurd h hyU), prob_uniformFintype]
    rw [heq]
    exact Measurable.ite (MeasurableSet.iUnion hE)
      (Measurable.ite (hE k) hcard.inv measurable_const) measurable_const

/-- Marginal distribution of `Y = (Z, f_Z(K))` when `Z ~ μZ` and `K ~ U(M)` independently. -/
def randomProbingMarginal {M : ℕ} [NeZero M] {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (f : Z → Fin M → W) : Measure (Z × W) :=
  (μZ.prod (PMF.uniformFintype (Fin M)).toMeasure).map (fun zk : Z × Fin M ↦ (zk.1, f zk.1 zk.2))

/-- Definitional unfolding of `randomProbingMarginal`. -/
lemma randomProbingMarginal_def {M : ℕ} [NeZero M] {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] (μZ : Measure Z) (f : Z → Fin M → W) :
    randomProbingMarginal μZ f =
      (μZ.prod (PMF.uniformFintype (Fin M)).toMeasure).map
        (fun zk : Z × Fin M ↦ (zk.1, f zk.1 zk.2)) := by
  rw [randomProbingMarginal]

/-- `randomProbingMarginal μZ f` is a probability measure when `μZ` is a probability measure. -/
theorem isProbabilityMeasure_randomProbingMarginal {M : ℕ} [NeZero M] {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (f : Z → Fin M → W) (hf : ∀ k : Fin M, Measurable (fun z ↦ f z k)) :
    IsProbabilityMeasure (randomProbingMarginal μZ f) := by
  refine ⟨?_⟩
  have hφ : Measurable (fun zk : Z × Fin M ↦ (zk.1, f zk.1 zk.2)) :=
    measurable_fst.prodMk (measurable_from_prod_countable_left hf)
  rw [randomProbingMarginal_def, Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

private lemma setLIntegral_randomProbingChannelPosterior {M : ℕ} [NeZero M] {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableEq W] [DecidableEq W]
    (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (f : Z → Fin M → W) (hf : ∀ k : Fin M, Measurable (fun z ↦ f z k))
    {s : Set (Z × W)} (hs : MeasurableSet s) (k : Fin M) :
    ∫⁻ y in s, ENNReal.ofReal (prob (randomProbingChannelPosterior f y) k)
        ∂(randomProbingMarginal μZ f) =
      (M : ℝ≥0∞)⁻¹ * μZ {z : Z | (z, f z k) ∈ s} := by
  classical
  let μK : Measure (Fin M) := (PMF.uniformFintype (Fin M)).toMeasure
  let φ : Z × Fin M → Z × W := fun zk ↦ (zk.1, f zk.1 zk.2)
  have hφ : Measurable φ := measurable_fst.prodMk (measurable_from_prod_countable_left hf)
  let g : Z × W → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (prob (randomProbingChannelPosterior f y) k)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    ((isMeasurablePosterior_iff _).mp (isMeasurablePosterior_randomProbingChannelPosterior f hf) k)
  rw [← lintegral_indicator hs, randomProbingMarginal_def, lintegral_map (hg.indicator hs) hφ]
  change ∫⁻ a, (s.indicator g ∘ φ) a ∂(μZ.prod μK) = _
  rw [lintegral_prod_symm _ ((hg.indicator hs).comp hφ).aemeasurable, lintegral_fintype]
  have hμK : ∀ j : Fin M, μK {j} = (M : ℝ≥0∞)⁻¹ := fun j ↦ by
    dsimp only [μK]; rw [PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j)]; simp
  simp_rw [Function.comp_apply, hμK, ← Finset.sum_mul, mul_comm _ ((M : ℝ≥0∞)⁻¹)]
  congr 1
  rw [← lintegral_finset_sum_fun Finset.univ μZ (fun j z ↦ s.indicator g (φ (z, j)))
    (fun j _ ↦ (hg.indicator hs).comp (hφ.comp (measurable_id.prodMk measurable_const)))]
  have hpt : (fun z : Z ↦ ∑ j : Fin M, s.indicator g (φ (z, j))) =
      ((fun z : Z ↦ (z, f z k)) ⁻¹' s).indicator (fun _ ↦ 1) := by
    ext z; let S := randomProbingFiber f (z, f z k); have hS : S.Nonempty := ⟨k, by simp [S]⟩
    have hterm : ∀ j : Fin M, s.indicator g (φ (z, j)) =
        if (z, f z k) ∈ s ∧ j ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := fun j ↦ by
      by_cases hj : j ∈ S
      · have hfj : f z j = f z k := (mem_randomProbingFiber f (z, f z k) j).mp hj
        rw [show φ (z, j) = (z, f z k) by simp [φ, hfj]]
        by_cases hzs : (z, f z k) ∈ s
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hzs, hj⟩ h), Set.indicator_of_mem hzs]
          simp only [g, prob_randomProbingChannelPosterior_self, ↓reduceIte, S]
          rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hS.card_pos), ENNReal.ofReal_natCast]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hzs), Set.indicator_of_notMem hzs]
      · have hfj : f z j ≠ f z k := fun h ↦ hj ((mem_randomProbingFiber f (z, f z k) j).mpr h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj)]
        by_cases hφs : φ (z, j) ∈ s
        · rw [Set.indicator_of_mem hφs]; dsimp only [g, φ]
          rw [prob_randomProbingChannelPosterior_self,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hfj), ENNReal.ofReal_zero]
        · rw [Set.indicator_of_notMem hφs]
    simp_rw [hterm]
    by_cases hzs : (z, f z k) ∈ s
    · rw [Set.indicator_of_mem (show z ∈ (fun z : Z ↦ (z, f z k)) ⁻¹' s from hzs)]
      have hsum1 : (∑ j : Fin M, if (z, f z k) ∈ s ∧ j ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) =
          ∑ _j ∈ S, (S.card : ℝ≥0∞)⁻¹ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp [hzs]) fun _ _ ↦ rfl
      rw [hsum1, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
        (ENNReal.natCast_ne_top S.card)
    · rw [Set.indicator_of_notMem (show z ∉ (fun z : Z ↦ (z, f z k)) ⁻¹' s from hzs)]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hzs
  have hmeas_z : MeasurableSet ((fun z : Z ↦ (z, f z k)) ⁻¹' s) :=
    (measurable_id.prodMk (hf k)) hs
  change ∫⁻ z, (∑ j : Fin M, s.indicator g (φ (z, j))) ∂μZ = _
  rw [hpt, lintegral_indicator hmeas_z, setLIntegral_const, one_mul]; rfl

/-- Disintegration of `Y = (Z, f_Z(K))`: the pushforward joint law of `((Z, f_Z(K)), K)` equals
`jointMeasure (randomProbingMarginal μZ f) (randomProbingChannelPosterior f)`. -/
theorem map_randomProbing_eq_jointMeasure {M : ℕ} [NeZero M] {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableEq W] [DecidableEq W]
    (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (f : Z → Fin M → W) (hf : ∀ k : Fin M, Measurable (fun z ↦ f z k)) :
    (μZ.prod (PMF.uniformFintype (Fin M)).toMeasure).map
        (fun zk : Z × Fin M ↦ ((zk.1, f zk.1 zk.2), zk.2)) =
      jointMeasure (randomProbingMarginal μZ f) (randomProbingChannelPosterior f)
        (isMeasurablePosterior_randomProbingChannelPosterior f hf) := by
  have := isProbabilityMeasure_randomProbingMarginal μZ f hf
  let Φ : Z × Fin M → (Z × W) × Fin M := fun zk ↦ ((zk.1, f zk.1 zk.2), zk.2)
  have hΦ : Measurable Φ :=
    (measurable_fst.prodMk (measurable_from_prod_countable_left hf)).prodMk measurable_snd
  let p := randomProbingChannelPosterior f
  let hp := isMeasurablePosterior_randomProbingChannelPosterior f hf
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  rw [Measure.map_apply hΦ (hs.prod ht), Measure.prod_apply_symm (hΦ (hs.prod ht)),
    lintegral_fintype, jointMeasure_def, Measure.compProd_apply_prod hs ht,
    setLIntegral_posteriorKernel (randomProbingMarginal μZ f) p hp s t]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ t
  · have hpre : (fun z : Z ↦ (z, k)) ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = {z : Z | (z, f z k) ∈ s} := by
      ext z; simp [Φ, hk]
    simp only [Set.indicator_of_mem hk]
    rw [hpre, PMF.toMeasure_apply_singleton (PMF.uniformFintype _) k (measurableSet_singleton k),
      setLIntegral_randomProbingChannelPosterior μZ f hf hs k, mul_comm]
    simp
  · have hpre : (fun z : Z ↦ (z, k)) ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = ∅ := by ext z; simp [Φ, hk]
    simp only [Set.indicator_of_notMem hk, hpre, measure_empty, zero_mul]

/-- Conditional distribution of `K` given `Y = (Z, f_Z(K))` is `randomProbingChannelPosterior f`. -/
theorem hasCondDistrib_randomProbing {M : ℕ} [NeZero M] {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableEq W] [DecidableEq W]
    (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (f : Z → Fin M → W) (hf : ∀ k : Fin M, Measurable (fun z ↦ f z k)) :
    HasCondDistrib (fun zk : Z × Fin M ↦ zk.2) (fun zk : Z × Fin M ↦ (zk.1, f zk.1 zk.2))
      (posteriorKernel (randomProbingChannelPosterior f)
        (isMeasurablePosterior_randomProbingChannelPosterior f hf))
      (μZ.prod (PMF.uniformFintype (Fin M)).toMeasure) := by
  have hφ : Measurable (fun zk : Z × Fin M ↦ (zk.1, f zk.1 zk.2)) :=
    measurable_fst.prodMk (measurable_from_prod_countable_left hf)
  refine ⟨(hφ.prodMk measurable_snd).aemeasurable, ?_⟩
  rw [map_randomProbing_eq_jointMeasure μZ f hf, jointMeasure_def, randomProbingMarginal_def]

private lemma convexOn_rpow_of_neg_one_le {γ : ℝ} (hγ1 : -1 ≤ γ) (hγ0 : γ ≤ 0) :
    ConvexOn ℝ (Set.Ici (1 : ℝ)) (fun x : ℝ ↦ x ^ γ) := by
  refine ⟨convex_Ici 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  change 1 ≤ x at hx; change 1 ≤ y at hy; simp only [smul_eq_mul]; let s : ℝ := -γ
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy
  have hxy0 : 0 < a * x + b * y := lt_of_lt_of_le zero_lt_one (by nlinarith)
  have hconc := (Real.concaveOn_rpow hs0 hs1).2 hx0.le hy0.le ha hb hab
  simp only [smul_eq_mul] at hconc; let u : ℝ := x ^ s; let v : ℝ := y ^ s
  have hu : 0 < u := Real.rpow_pos_of_pos hx0 s; have hv : 0 < v := Real.rpow_pos_of_pos hy0 s
  have huv : 0 < a * u + b * v := by
    have := Real.one_le_rpow hx hs0; have := Real.one_le_rpow hy hs0
    exact lt_of_lt_of_le zero_lt_one (by nlinarith)
  have hinv2 : (a * u + b * v)⁻¹ ≤ a * u⁻¹ + b * v⁻¹ := by
    rw [inv_le_iff_one_le_mul₀' huv]
    have hdiff : (a * u + b * v) * (a * u⁻¹ + b * v⁻¹) - (a + b) ^ 2 =
        a * b * (u - v) ^ 2 / (u * v) := by
      have hu0 := hu.ne'; have hv0 := hv.ne'; field_simp; ring
    rw [hab, one_pow] at hdiff
    linarith [div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))) (mul_pos hu hv).le]
  have hrpow_neg : ∀ z : ℝ, 0 < z → (z ^ s)⁻¹ = z ^ γ := fun z hz ↦ by
    dsimp [s]; rw [← Real.rpow_neg hz.le, neg_neg]
  calc (a * x + b * y) ^ γ = ((a * x + b * y) ^ s)⁻¹ := (hrpow_neg _ hxy0).symm
    _ ≤ (a * u + b * v)⁻¹ := (inv_le_inv₀ (Real.rpow_pos_of_pos hxy0 s) huv).mpr hconc
    _ ≤ a * u⁻¹ + b * v⁻¹ := hinv2
    _ = a * x ^ γ + b * y ^ γ := by rw [hrpow_neg x hx0, hrpow_neg y hy0]

private lemma condRenyiNorm_eq_integral_fiberSize_rpow (ν : Measure Y)
    {p : Y → PMF (Fin M)} (hrp : IsRandomProbingPosterior p) {α : ℝ} (hα0 : 0 < α) :
    condRenyiNorm α ν p = ∫ y, fiberSize (p y) ^ ((1 - α) / α) ∂ν := by
  rw [condRenyiNorm_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (hrp y).renyiNorm_eq hα0)

private lemma integrable_fiberSize_rpow (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) (hrp : IsRandomProbingPosterior p)
    {α : ℝ} (hα0 : 0 < α) :
    Integrable (fun y ↦ fiberSize (p y) ^ ((1 - α) / α)) ν := by
  rw [show (fun y ↦ fiberSize (p y) ^ ((1 - α) / α)) = fun y ↦ renyiNorm α (p y) from
    funext fun y ↦ ((hrp y).renyiNorm_eq hα0).symm]
  exact hp.integrable_renyiNorm hα0

private lemma exp_condRenyiEntropy_eq_condRenyiNorm_rpow (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {α : ℝ} (hα0 : 0 < α) (h1 : α ≠ 1) :
    Real.exp (condRenyiEntropy α ν p) = (condRenyiNorm α ν p) ^ (1 / ((1 - α) / α)) := by
  have hγ_ne : (1 - α) / α ≠ 0 := div_ne_zero (sub_ne_zero.mpr h1.symm) hα0.ne'
  rw [← exp_one_sub_div_mul_condRenyiEntropy ν hp hα0 h1, ← Real.exp_mul]; congr 1; field_simp

private lemma fiberSize_secant_le {M : ℕ} (hM : 2 ≤ M) {m γ : ℝ}
    (hm : m ∈ Set.Icc (1 : ℝ) (M : ℝ)) (hγ1 : -1 ≤ γ) (hγ2 : γ ≤ 1) (hγ0 : γ ≠ 0) :
    (m - 1) / ((M : ℝ) - 1) ≤ (m ^ γ - 1) / ((M : ℝ) ^ γ - 1) := by
  have hM1 : 0 < (M : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]
  have hM_gt_one : (1 : ℝ) < M := by linarith
  let b : ℝ := (m - 1) / ((M : ℝ) - 1); let a : ℝ := 1 - b
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hm.1) hM1.le
  have ha : 0 ≤ a := by dsimp [a, b]; rw [sub_nonneg, div_le_one hM1]; linarith [hm.2]
  have hcomb : a • (1 : ℝ) + b • (M : ℝ) = m := by
    have hM1' := hM1.ne'; simp only [smul_eq_mul]; dsimp [a, b]; field_simp; ring
  rcases lt_or_gt_of_ne hγ0 with hneg | hpos
  · have hconv := (convexOn_rpow_of_neg_one_le hγ1 hneg.le).2 (le_rfl : (1 : ℝ) ≤ 1)
      hM_gt_one.le ha hb (sub_add_cancel 1 b)
    dsimp only at hconv; rw [hcomb, smul_eq_mul, smul_eq_mul, Real.one_rpow] at hconv
    have hdiv := (le_div_iff₀ (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hM_gt_one hneg))).mpr
      (by dsimp [a] at hconv; linarith : b * (1 - (M : ℝ) ^ γ) ≤ 1 - m ^ γ)
    rwa [show (1 - m ^ γ) / (1 - (M : ℝ) ^ γ) = (m ^ γ - 1) / ((M : ℝ) ^ γ - 1) by
      rw [← neg_div_neg_eq]; congr 1 <;> ring] at hdiv
  · have hconc := (Real.concaveOn_rpow hpos.le hγ2).2 zero_le_one (by linarith : (0 : ℝ) ≤ M)
      ha hb (sub_add_cancel 1 b)
    dsimp only at hconc; rw [hcomb, smul_eq_mul, smul_eq_mul, Real.one_rpow] at hconc
    rw [le_div_iff₀ (sub_pos.mpr (Real.one_lt_rpow hM_gt_one hpos))]; dsimp [a, b] at hconc ⊢
    linarith

private lemma le_fiberSize_secant {M : ℕ} (hM : 2 ≤ M) {m γ : ℝ}
    (hm : m ∈ Set.Icc (1 : ℝ) (M : ℝ)) (hγ : 1 ≤ γ) :
    (m ^ γ - 1) / ((M : ℝ) ^ γ - 1) ≤ (m - 1) / ((M : ℝ) - 1) := by
  have hM1 : 0 < (M : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]
  have hM_gt_one : (1 : ℝ) < M := by linarith
  let b : ℝ := (m - 1) / ((M : ℝ) - 1); let a : ℝ := 1 - b
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hm.1) hM1.le
  have ha : 0 ≤ a := by dsimp [a, b]; rw [sub_nonneg, div_le_one hM1]; linarith [hm.2]
  have hcomb : a • (1 : ℝ) + b • (M : ℝ) = m := by
    have hM1' := hM1.ne'; simp only [smul_eq_mul]; dsimp [a, b]; field_simp; ring
  have hconv := (convexOn_rpow hγ).2 zero_le_one (by linarith : (0 : ℝ) ≤ M) ha hb
    (sub_add_cancel 1 b)
  dsimp only at hconv; rw [hcomb, smul_eq_mul, smul_eq_mul, Real.one_rpow] at hconv
  rw [div_le_iff₀ (sub_pos.mpr (Real.one_lt_rpow hM_gt_one (lt_of_lt_of_le zero_lt_one hγ)))]
  dsimp [a, b] at hconv ⊢; linarith

/-- **Theorem 4 (case `1 / 2 ≤ α`, `α ≠ 1`, lower bound)**: in the random probing model,
`(1 + exp(H_α(K|Y))) / 2 ≤ G(K|Y)`. -/
theorem randomProbing_lower_bound_of_half_le (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) (hrp : IsRandomProbingPosterior p)
    {α : ℝ} (hα : 1 / 2 ≤ α) (h1 : α ≠ 1) :
    (1 + Real.exp (condRenyiEntropy α ν p)) / 2 ≤ condGuessingEntropy 1 ν p := by
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) hα
  let γ : ℝ := (1 - α) / α; let T : ℝ := ∫ y, fiberSize (p y) ∂ν
  have hT_eq := integral_fiberSize_eq ν hp
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((convex_Ici 1).integral_mem isClosed_Ici
    (Filter.Eventually.of_forall fun y ↦ (hrp y).fiberSize_mem_Icc.1) hp.integrable_fiberSize)
  have hK_eq := condRenyiNorm_eq_integral_fiberSize_rpow ν hrp hα0
  have hK_int := integrable_fiberSize_rpow ν hp hrp hα0
  rw [exp_condRenyiEntropy_eq_condRenyiNorm_rpow ν hp hα0 h1]
  have hmain : (condRenyiNorm α ν p) ^ (1 / γ) ≤ T := by
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hγ0 : 0 < γ := div_pos (sub_pos.mpr hlt) hα0
      have hγ1 : γ ≤ 1 := by dsimp [γ]; rw [div_le_one hα0]; linarith
      have hjensen : condRenyiNorm α ν p ≤ T ^ γ := by
        rw [hK_eq]
        exact ((Real.concaveOn_rpow hγ0.le hγ1).subset (Set.Ici_subset_Ici.mpr zero_le_one)
          (convex_Ici 1)).le_map_integral (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ0.le)
          isClosed_Ici (Filter.Eventually.of_forall fun y ↦ (hrp y).fiberSize_mem_Icc.1)
          hp.integrable_fiberSize hK_int
      have hrpow := Real.rpow_le_rpow (condRenyiNorm_pos ν hp hα0).le hjensen
        (one_div_nonneg.mpr hγ0.le)
      rwa [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hγ0.ne', Real.rpow_one] at hrpow
    · have hγ0 : γ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hgt) hα0
      have hγ1 : -1 ≤ γ := by dsimp [γ]; rw [le_div_iff₀ hα0]; linarith
      have hjensen : T ^ γ ≤ condRenyiNorm α ν p := by
        rw [hK_eq]
        exact (convexOn_rpow_of_neg_one_le hγ1 hγ0.le).map_integral_le
          (continuousOn_id.rpow_const fun x hx ↦
            Or.inl (by simp only [Set.mem_Ici, id_eq] at hx ⊢; linarith))
          isClosed_Ici (Filter.Eventually.of_forall fun y ↦ (hrp y).fiberSize_mem_Icc.1)
          hp.integrable_fiberSize hK_int
      have hrpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hT_pos γ) hjensen
        (one_div_neg.mpr hγ0).le
      rwa [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hγ0.ne, Real.rpow_one] at hrpow
  dsimp [T, γ] at hmain; linarith

/-- **Theorem 4 (case `1 / 2 ≤ α`, `α ≠ 1`, upper bound)**: in the random probing model with
`M ≥ 2`, `G(K|Y) ≤
  1 + ((M - 1) / 2) * (exp(((1 - α) / α) * H_α(K|Y)) - 1) / (M^((1 - α) / α) - 1)`. -/
theorem randomProbing_upper_bound_of_half_le (hM : 2 ≤ M) (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) (hrp : IsRandomProbingPosterior p)
    {α : ℝ} (hα : 1 / 2 ≤ α) (h1 : α ≠ 1) :
    condGuessingEntropy 1 ν p ≤
      1 + (((M : ℝ) - 1) / 2) *
        ((Real.exp (((1 - α) / α) * condRenyiEntropy α ν p) - 1) /
          ((M : ℝ) ^ ((1 - α) / α) - 1)) := by
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) hα
  let γ : ℝ := (1 - α) / α
  have hγ1 : -1 ≤ γ := by dsimp [γ]; rw [le_div_iff₀ hα0]; linarith
  have hγ2 : γ ≤ 1 := by dsimp [γ]; rw [div_le_one hα0]; linarith
  have hγ0 : γ ≠ 0 := div_ne_zero (sub_ne_zero.mpr h1.symm) hα0.ne'
  rw [exp_one_sub_div_mul_condRenyiEntropy ν hp hα0 h1]
  have hM1 : 0 < (M : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]
  have hK_eq := condRenyiNorm_eq_integral_fiberSize_rpow ν hrp hα0
  have hK_int := integrable_fiberSize_rpow ν hp hrp hα0
  have hint1 : Integrable (fun y ↦ (fiberSize (p y) - 1) / ((M : ℝ) - 1)) ν :=
    (hp.integrable_fiberSize.sub (integrable_const 1)).div_const _
  have hint2 : Integrable (fun y ↦ (fiberSize (p y) ^ γ - 1) / ((M : ℝ) ^ γ - 1)) ν :=
    (hK_int.sub (integrable_const 1)).div_const _
  have hint_le : ((∫ y, fiberSize (p y) ∂ν) - 1) / ((M : ℝ) - 1) ≤
      (condRenyiNorm α ν p - 1) / ((M : ℝ) ^ γ - 1) := by
    have h1' := integral_mono hint1 hint2
      (fun y ↦ fiberSize_secant_le hM (hrp y).fiberSize_mem_Icc hγ1 hγ2 hγ0)
    rwa [integral_div, integral_sub hp.integrable_fiberSize (integrable_const 1), integral_const,
      probReal_univ, one_smul, integral_div, integral_sub hK_int (integrable_const 1),
      integral_const, probReal_univ, one_smul, ← hK_eq] at h1'
  have hmul := mul_le_mul_of_nonneg_left hint_le (div_nonneg hM1.le zero_le_two)
  have hM1' : (M : ℝ) - 1 ≠ 0 := hM1.ne'
  have hlhs : (((M : ℝ) - 1) / 2) * (((∫ y, fiberSize (p y) ∂ν) - 1) / ((M : ℝ) - 1)) =
      condGuessingEntropy 1 ν p - 1 := by rw [integral_fiberSize_eq ν hp]; field_simp; ring
  rw [hlhs] at hmul; linarith

/-- **Theorem 4 (case `0 < α ≤ 1 / 2`, lower bound)**: in the random probing model with `M ≥ 2`,
`1 + ((M - 1) / 2) * (exp(((1 - α) / α) * H_α(K|Y)) - 1) / (M^((1 - α) / α) - 1) ≤ G(K|Y)`. -/
theorem randomProbing_lower_bound_of_le_half (hM : 2 ≤ M) (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) (hrp : IsRandomProbingPosterior p)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    1 + (((M : ℝ) - 1) / 2) *
        ((Real.exp (((1 - α) / α) * condRenyiEntropy α ν p) - 1) /
          ((M : ℝ) ^ ((1 - α) / α) - 1)) ≤
      condGuessingEntropy 1 ν p := by
  have h1 : α ≠ 1 := by linarith
  let γ : ℝ := (1 - α) / α
  have hγ1 : 1 ≤ γ := by dsimp [γ]; rw [one_le_div hα0]; linarith
  rw [exp_one_sub_div_mul_condRenyiEntropy ν hp hα0 h1]
  have hM1 : 0 < (M : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]
  have hK_eq := condRenyiNorm_eq_integral_fiberSize_rpow ν hrp hα0
  have hK_int := integrable_fiberSize_rpow ν hp hrp hα0
  have hint1 : Integrable (fun y ↦ (fiberSize (p y) ^ γ - 1) / ((M : ℝ) ^ γ - 1)) ν :=
    (hK_int.sub (integrable_const 1)).div_const _
  have hint2 : Integrable (fun y ↦ (fiberSize (p y) - 1) / ((M : ℝ) - 1)) ν :=
    (hp.integrable_fiberSize.sub (integrable_const 1)).div_const _
  have hint_le : (condRenyiNorm α ν p - 1) / ((M : ℝ) ^ γ - 1) ≤
      ((∫ y, fiberSize (p y) ∂ν) - 1) / ((M : ℝ) - 1) := by
    have h1' := integral_mono hint1 hint2
      (fun y ↦ le_fiberSize_secant hM (hrp y).fiberSize_mem_Icc hγ1)
    rwa [integral_div, integral_sub hK_int (integrable_const 1), integral_const, probReal_univ,
      one_smul, ← hK_eq, integral_div, integral_sub hp.integrable_fiberSize (integrable_const 1),
      integral_const, probReal_univ, one_smul] at h1'
  have hmul := mul_le_mul_of_nonneg_left hint_le (div_nonneg hM1.le zero_le_two)
  have hM1' : (M : ℝ) - 1 ≠ 0 := hM1.ne'
  have hrhs : (((M : ℝ) - 1) / 2) * (((∫ y, fiberSize (p y) ∂ν) - 1) / ((M : ℝ) - 1)) =
      condGuessingEntropy 1 ν p - 1 := by rw [integral_fiberSize_eq ν hp]; field_simp; ring
  rw [hrhs] at hmul; linarith

/-- **Theorem 4 (case `0 < α ≤ 1 / 2`, upper bound)**: in the random probing model,
`G(K|Y) ≤ (1 + exp(H_α(K|Y))) / 2`. -/
theorem randomProbing_upper_bound_of_le_half (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) (hrp : IsRandomProbingPosterior p)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    condGuessingEntropy 1 ν p ≤ (1 + Real.exp (condRenyiEntropy α ν p)) / 2 := by
  have h1 : α ≠ 1 := by linarith
  let γ : ℝ := (1 - α) / α; let T : ℝ := ∫ y, fiberSize (p y) ∂ν
  have hγ1 : 1 ≤ γ := by dsimp [γ]; rw [one_le_div hα0]; linarith
  have hγ0 : 0 < γ := lt_of_lt_of_le zero_lt_one hγ1
  have hT_eq := integral_fiberSize_eq ν hp
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((convex_Ici 1).integral_mem isClosed_Ici
    (Filter.Eventually.of_forall fun y ↦ (hrp y).fiberSize_mem_Icc.1) hp.integrable_fiberSize)
  have hK_eq := condRenyiNorm_eq_integral_fiberSize_rpow ν hrp hα0
  have hK_int := integrable_fiberSize_rpow ν hp hrp hα0
  rw [exp_condRenyiEntropy_eq_condRenyiNorm_rpow ν hp hα0 h1]
  have hjensen : T ^ γ ≤ condRenyiNorm α ν p := by
    rw [hK_eq]
    exact (convexOn_rpow hγ1).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ0.le) isClosed_Ici
      (Filter.Eventually.of_forall fun y ↦ le_trans zero_le_one (hrp y).fiberSize_mem_Icc.1)
      hp.integrable_fiberSize hK_int
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hT_pos.le γ) hjensen (one_div_nonneg.mpr hγ0.le)
  rw [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hγ0.ne', Real.rpow_one] at hrpow
  dsimp [T, γ] at hrpow; linarith

/-- **Theorem 4 (limiting case `α = 1`, lower bound)**: in the random probing model,
`(1 + exp(H(K|Y))) / 2 ≤ G(K|Y)`. -/
theorem randomProbing_lower_bound_one (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) (hrp : IsRandomProbingPosterior p) :
    (1 + Real.exp (condShannonEntropy ν p)) / 2 ≤ condGuessingEntropy 1 ν p := by
  have hT_eq := integral_fiberSize_eq ν hp
  have hcongr : (∫ y, Real.exp (shannonEntropy (p y)) ∂ν) = ∫ y, fiberSize (p y) ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (hrp y).exp_shannonEntropy_eq)
  have hexp_int : Integrable (fun y ↦ Real.exp (shannonEntropy (p y))) ν := by
    rw [show (fun y ↦ Real.exp (shannonEntropy (p y))) = fun y ↦ fiberSize (p y) from
      funext fun y ↦ (hrp y).exp_shannonEntropy_eq]; exact hp.integrable_fiberSize
  have hjensen : Real.exp (condShannonEntropy ν p) ≤ ∫ y, fiberSize (p y) ∂ν := by
    rw [← hcongr, condShannonEntropy_def]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hp.integrable_shannonEntropy hexp_int
  linarith

/-- **Theorem 4 (limiting case `α = 1`, upper bound)**: in the random probing model with `M ≥ 2`,
`G(K|Y) ≤ 1 + ((M - 1) / 2) * (H(K|Y) / log M)`. -/
theorem randomProbing_upper_bound_one (hM : 2 ≤ M) (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) (hrp : IsRandomProbingPosterior p) :
    condGuessingEntropy 1 ν p ≤
      1 + (((M : ℝ) - 1) / 2) * (condShannonEntropy ν p / Real.log M) := by
  have hM_gt_one : (1 : ℝ) < M := by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]
  have hlogM : 0 < Real.log M := Real.log_pos hM_gt_one
  have hpt : ∀ y : Y,
      fiberSize (p y) ≤ 1 + ((M : ℝ) - 1) * (shannonEntropy (p y) / Real.log M) := fun y ↦ by
    let h : ℝ := shannonEntropy (p y); let b : ℝ := h / Real.log M; let a : ℝ := 1 - b
    have hb : 0 ≤ b := div_nonneg (shannonEntropy_nonneg (p y)) hlogM.le
    have ha : 0 ≤ a := by
      dsimp [a, b]; rw [sub_nonneg, div_le_one hlogM]; exact shannonEntropy_le_log_card (p y)
    have hcomb : a • (0 : ℝ) + b • Real.log M = h := by
      simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ h hlogM.ne'
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log M)) ha hb
      (sub_add_cancel 1 b)
    rw [hcomb, smul_eq_mul, smul_eq_mul, Real.exp_zero, Real.exp_log (zero_lt_one.trans hM_gt_one),
      (hrp y).exp_shannonEntropy_eq] at hconv; dsimp [a, b] at hconv ⊢; linarith
  have hint2 : Integrable (fun y ↦ 1 + ((M : ℝ) - 1) * (shannonEntropy (p y) / Real.log M)) ν :=
    (integrable_const 1).add
      ((hp.integrable_shannonEntropy.div_const (Real.log M)).const_mul ((M : ℝ) - 1))
  have hint_le := integral_mono hp.integrable_fiberSize hint2 hpt
  rw [integral_add (integrable_const 1)
      ((hp.integrable_shannonEntropy.div_const (Real.log M)).const_mul ((M : ℝ) - 1)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_div,
    ← condShannonEntropy_def, integral_fiberSize_eq ν hp] at hint_le; linarith

/-- **Theorem 4 (`α = 1 / 2` exact conditional guessing entropy)**: in the random probing model,
`G(K|Y) = (1 + exp(H_{1/2}(K|Y))) / 2`. -/
theorem randomProbing_condGuessingEntropy_eq_of_half (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) (hrp : IsRandomProbingPosterior p) :
    condGuessingEntropy 1 ν p = (1 + Real.exp (condRenyiEntropy (1 / 2) ν p)) / 2 := by
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hratio : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  have hexp := exp_one_sub_div_mul_condRenyiEntropy ν hp hhalf_pos (by norm_num)
  rw [hratio, one_mul] at hexp
  have hK_eq : condRenyiNorm (1 / 2) ν p = ∫ y, fiberSize (p y) ∂ν := by
    rw [condRenyiNorm_eq_integral_fiberSize_rpow ν hrp hhalf_pos, hratio]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.rpow_one _)
  rw [hexp, hK_eq, integral_fiberSize_eq ν hp]; ring

/-- **Theorem 4 (`α = 1 / 2` exact guessing advantage)**: in the random probing model with
`M ≥ 1`, `ΔG(K; Y) = (M / 2) * (1 - exp(-I_{1/2}(K; Y)))`. -/
theorem randomProbing_guessingAdvantage_eq_of_half [NeZero M] (ν : Measure Y)
    [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p)
    (hrp : IsRandomProbingPosterior p) :
    guessingAdvantage 1 ν p = ((M : ℝ) / 2) * (1 - Real.exp (-infoAdvantage (1 / 2) ν p)) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M); have hM0 : (M : ℝ) ≠ 0 := hM.ne'
  rw [guessingAdvantage_def, uniformGuessingEntropy_one,
    randomProbing_condGuessingEntropy_eq_of_half ν hp hrp, infoAdvantage_def, neg_sub,
    Real.exp_sub, Real.exp_log hM]; field_simp; ring

/-- Small-leakage linear upper bound at `α = 1 / 2` in the random probing model:
`ΔG(K; Y) ≤ (M / 2) * I_{1/2}(K; Y)`. -/
theorem randomProbing_guessingAdvantage_le_linear_of_half [NeZero M] (ν : Measure Y)
    [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p)
    (hrp : IsRandomProbingPosterior p) :
    guessingAdvantage 1 ν p ≤ ((M : ℝ) / 2) * infoAdvantage (1 / 2) ν p := by
  rw [randomProbing_guessingAdvantage_eq_of_half ν hp hrp]
  have hexp : 1 - Real.exp (-infoAdvantage (1 / 2) ν p) ≤ infoAdvantage (1 / 2) ν p := by
    linarith [Real.add_one_le_exp (-infoAdvantage (1 / 2) ν p)]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma hasDerivAt_one_sub_exp_neg_zero :
    HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
  have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg (0 : ℝ)))
  have hval : (0 : ℝ) - Real.exp (-0) * (-1) = 1 := by simp
  rw [hval] at h
  exact h

/-- Derivative at `I_{1/2} = 0` of `x ↦ (M / 2) * (1 - exp (-x))` is `M / 2`. -/
theorem hasDerivAt_randomProbing_half_curve_zero (M : ℕ) :
    HasDerivAt (fun x : ℝ ↦ ((M : ℝ) / 2) * (1 - Real.exp (-x))) ((M : ℝ) / 2) 0 := by
  have h := hasDerivAt_one_sub_exp_neg_zero.const_mul ((M : ℝ) / 2)
  rwa [mul_one] at h

/-- Right-hand small-leakage limit `(1 - exp (-x)) / x → 1` as `x → 0⁺`. -/
theorem tendsto_one_sub_exp_neg_div_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := hasDerivAt_one_sub_exp_neg_zero.tendsto_slope_zero_right
  simpa [div_eq_inv_mul] using h

/-- Small-leakage asymptotic limit `1` as `I_{1/2} → 0⁺` (`main.tex` line 666): ratio of
`(M / 2) * (1 - exp (-x))` to `(M / 2) * (x / log e)` converges to `1` as `x → 0⁺`. -/
theorem tendsto_randomProbing_guessingAdvantage_half_ratio_one (M : ℕ) [NeZero M] :
    Tendsto
      (fun x : ℝ ↦
        (((M : ℝ) / 2) * (1 - Real.exp (-x))) /
          (((M : ℝ) / 2) * (x / Real.log (Real.exp 1))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hM : ((M : ℝ) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M)) two_ne_zero
  have heq :
      (fun x : ℝ ↦
        (((M : ℝ) / 2) * (1 - Real.exp (-x))) /
          (((M : ℝ) / 2) * (x / Real.log (Real.exp 1)))) =
        fun x : ℝ ↦ (1 - Real.exp (-x)) / x := by
    ext x
    rw [Real.log_exp, div_one, mul_div_mul_left _ _ hM]
  rw [heq]
  exact tendsto_one_sub_exp_neg_div_nhdsGT_zero

/-- **Theorem 4 concrete channel instantiation (`1 / 2 ≤ α`, `α ≠ 1`)**: for any
`Z ~ μZ`, `K ~ U(M)`, and measurable leakage function `f : Z → Fin M → W` with `M ≥ 2`,
`(1 + exp(H_α(K|Y))) / 2 ≤ G(K|Y) ≤
  1 + ((M - 1) / 2) * (exp(((1 - α) / α) * H_α(K|Y)) - 1) / (M^((1 - α) / α) - 1)`
for `Y = (Z, f_Z(K))`. -/
theorem randomProbingChannel_bounds_of_half_le {M : ℕ} (hM : 2 ≤ M) {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableEq W] [DecidableEq W]
    (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (f : Z → Fin M → W) (hf : ∀ k : Fin M, Measurable (fun z ↦ f z k))
    {α : ℝ} (hα : 1 / 2 ≤ α) (h1 : α ≠ 1) :
    let _ : NeZero M := ⟨by omega⟩
    (1 + Real.exp (condRenyiEntropy α (randomProbingMarginal μZ f)
        (randomProbingChannelPosterior f))) / 2 ≤
      condGuessingEntropy 1 (randomProbingMarginal μZ f) (randomProbingChannelPosterior f) ∧
    condGuessingEntropy 1 (randomProbingMarginal μZ f) (randomProbingChannelPosterior f) ≤
      1 + (((M : ℝ) - 1) / 2) *
        ((Real.exp (((1 - α) / α) *
            condRenyiEntropy α (randomProbingMarginal μZ f)
              (randomProbingChannelPosterior f)) - 1) /
          ((M : ℝ) ^ ((1 - α) / α) - 1)) := by
  have : NeZero M := ⟨by omega⟩
  have := isProbabilityMeasure_randomProbingMarginal μZ f hf
  have hp := isMeasurablePosterior_randomProbingChannelPosterior f hf
  have hrp := isRandomProbingPosterior_randomProbingChannelPosterior f
  exact ⟨randomProbing_lower_bound_of_half_le (randomProbingMarginal μZ f) hp hrp hα h1,
    randomProbing_upper_bound_of_half_le hM (randomProbingMarginal μZ f) hp hrp hα h1⟩

/-- **Theorem 4 concrete channel instantiation (`0 < α ≤ 1 / 2`)**: for any
`Z ~ μZ`, `K ~ U(M)`, and measurable leakage function `f : Z → Fin M → W` with `M ≥ 2`,
`1 + ((M - 1) / 2) * (exp(((1 - α) / α) * H_α(K|Y)) - 1) / (M^((1 - α) / α) - 1) ≤
  G(K|Y) ≤ (1 + exp(H_α(K|Y))) / 2`
for `Y = (Z, f_Z(K))`. -/
theorem randomProbingChannel_bounds_of_le_half {M : ℕ} (hM : 2 ≤ M) {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableEq W] [DecidableEq W]
    (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (f : Z → Fin M → W) (hf : ∀ k : Fin M, Measurable (fun z ↦ f z k))
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    let _ : NeZero M := ⟨by omega⟩
    1 + (((M : ℝ) - 1) / 2) *
        ((Real.exp (((1 - α) / α) *
            condRenyiEntropy α (randomProbingMarginal μZ f)
              (randomProbingChannelPosterior f)) - 1) /
          ((M : ℝ) ^ ((1 - α) / α) - 1)) ≤
      condGuessingEntropy 1 (randomProbingMarginal μZ f) (randomProbingChannelPosterior f) ∧
    condGuessingEntropy 1 (randomProbingMarginal μZ f) (randomProbingChannelPosterior f) ≤
      (1 + Real.exp (condRenyiEntropy α (randomProbingMarginal μZ f)
        (randomProbingChannelPosterior f))) / 2 := by
  have : NeZero M := ⟨by omega⟩
  have := isProbabilityMeasure_randomProbingMarginal μZ f hf
  have hp := isMeasurablePosterior_randomProbingChannelPosterior f hf
  have hrp := isRandomProbingPosterior_randomProbingChannelPosterior f
  exact ⟨randomProbing_lower_bound_of_le_half hM (randomProbingMarginal μZ f) hp hrp hα0 hα,
    randomProbing_upper_bound_of_le_half (randomProbingMarginal μZ f) hp hrp hα0 hα⟩

/-- **Theorem 4 concrete channel instantiation (`α = 1` limiting case)**: for any
`Z ~ μZ`, `K ~ U(M)`, and measurable leakage function `f : Z → Fin M → W` with `M ≥ 2`,
`(1 + exp(H(K|Y))) / 2 ≤ G(K|Y) ≤ 1 + ((M - 1) / 2) * (H(K|Y) / log M)`
for `Y = (Z, f_Z(K))`. -/
theorem randomProbingChannel_bounds_one {M : ℕ} (hM : 2 ≤ M) {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableEq W] [DecidableEq W]
    (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (f : Z → Fin M → W) (hf : ∀ k : Fin M, Measurable (fun z ↦ f z k)) :
    let _ : NeZero M := ⟨by omega⟩
    (1 + Real.exp (condShannonEntropy (randomProbingMarginal μZ f)
        (randomProbingChannelPosterior f))) / 2 ≤
      condGuessingEntropy 1 (randomProbingMarginal μZ f) (randomProbingChannelPosterior f) ∧
    condGuessingEntropy 1 (randomProbingMarginal μZ f) (randomProbingChannelPosterior f) ≤
      1 + (((M : ℝ) - 1) / 2) *
        (condShannonEntropy (randomProbingMarginal μZ f)
          (randomProbingChannelPosterior f) / Real.log M) := by
  have : NeZero M := ⟨by omega⟩
  have := isProbabilityMeasure_randomProbingMarginal μZ f hf
  have hp := isMeasurablePosterior_randomProbingChannelPosterior f hf
  have hrp := isRandomProbingPosterior_randomProbingChannelPosterior f
  exact ⟨randomProbing_lower_bound_one (randomProbingMarginal μZ f) hp hrp,
    randomProbing_upper_bound_one hM (randomProbingMarginal μZ f) hp hrp⟩

/-- **Theorem 4 concrete channel instantiation (`α = 1 / 2` exact guessing advantage)**: for any
`Z ~ μZ`, `K ~ U(M)`, and measurable leakage function `f : Z → Fin M → W` with `M ≥ 1`,
`ΔG(K; Y) = (M / 2) * (1 - exp(-I_{1/2}(K; Y)))` for `Y = (Z, f_Z(K))`. -/
theorem randomProbingChannel_guessingAdvantage_eq_of_half {M : ℕ} [NeZero M] {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableEq W] [DecidableEq W]
    (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (f : Z → Fin M → W) (hf : ∀ k : Fin M, Measurable (fun z ↦ f z k)) :
    guessingAdvantage 1 (randomProbingMarginal μZ f) (randomProbingChannelPosterior f) =
      ((M : ℝ) / 2) * (1 - Real.exp (-infoAdvantage (1 / 2) (randomProbingMarginal μZ f)
        (randomProbingChannelPosterior f))) := by
  have := isProbabilityMeasure_randomProbingMarginal μZ f hf
  exact randomProbing_guessingAdvantage_eq_of_half (randomProbingMarginal μZ f)
    (isMeasurablePosterior_randomProbingChannelPosterior f hf)
    (isRandomProbingPosterior_randomProbingChannelPosterior f)

/-- **Standing-hypothesis non-vacuity witness** verifying that concrete non-degenerate instances
of both the Hamming weight Gaussian leakage model (`n = 1, σ = 1`) and the random probing
leakage model (`M = 2, Z = Bool, f z k = z && (k == 0)`) satisfy all standing and local
hypotheses (`IsProbabilityMeasure`, `IsMeasurablePosterior`, `IsRandomProbingPosterior`) and
attain non-trivial bounds. -/
theorem nonvacuity_leakageModels :
    let hσ : (0 : ℝ) < 1 := zero_lt_one
    let νHW : Measure ℝ := hammingWeightGaussianMarginal 1 1
    let pHW : ℝ → PMF (Fin 2) := hammingWeightGaussianPosterior (n := 1) 1 hσ
    let μZ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
    let fRP : Bool → Fin 2 → Bool := fun z k ↦ z && (k == 0)
    let νRP : Measure (Bool × Bool) := randomProbingMarginal μZ fRP
    let pRP : Bool × Bool → PMF (Fin 2) := randomProbingChannelPosterior fRP
    IsProbabilityMeasure νHW ∧
      IsMeasurablePosterior pHW ∧
      IsProbabilityMeasure νRP ∧
      IsMeasurablePosterior pRP ∧
      IsRandomProbingPosterior pRP ∧
      pRP (false, false) ≠ pRP (true, true) ∧
      guessingAdvantage 1 νRP pRP =
        (1 : ℝ) - Real.exp (-infoAdvantage (1 / 2) νRP pRP) := by
  dsimp only
  let μZ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let fRP : Bool → Fin 2 → Bool := fun z k ↦ z && (k == 0)
  have hfRP : ∀ k : Fin 2, Measurable (fun z : Bool ↦ fRP z k) := fun _ ↦
    measurable_of_finite _
  have : IsProbabilityMeasure (randomProbingMarginal μZ fRP) :=
    isProbabilityMeasure_randomProbingMarginal μZ fRP hfRP
  have hne : randomProbingChannelPosterior fRP (false, false) ≠
      randomProbingChannelPosterior fRP (true, true) := by
    intro h
    have h1 := congrArg (fun q : PMF (Fin 2) ↦ prob q 1) h
    have h01 : prob (randomProbingChannelPosterior fRP (false, false)) 1 = (2 : ℝ)⁻¹ := by
      have hev := prob_randomProbingChannelPosterior_self fRP false 1 1
      have hval : fRP false 1 = false := rfl
      rw [hval] at hev
      have hcard : (randomProbingFiber fRP (false, false)).card = 2 := by decide
      rw [hev, hcard]; simp
    have h11 : prob (randomProbingChannelPosterior fRP (true, true)) 1 = 0 := by
      have hev := prob_randomProbingChannelPosterior_self fRP true 0 1
      have hval0 : fRP true 0 = true := rfl
      have hval1 : fRP true 1 = false := rfl
      rw [hval0, hval1] at hev
      simpa using hev
    rw [h01, h11] at h1
    norm_num at h1
  have hga := randomProbingChannel_guessingAdvantage_eq_of_half (M := 2) μZ fRP hfRP
  norm_num at hga
  exact ⟨inferInstance, isMeasurablePosterior_hammingWeightGaussianPosterior 1 zero_lt_one,
    this, isMeasurablePosterior_randomProbingChannelPosterior fRP hfRP,
    isRandomProbingPosterior_randomProbingChannelPosterior fRP, hne, hga⟩

end RandomProbingModel

end Papers.arxiv_2401_17057

end
