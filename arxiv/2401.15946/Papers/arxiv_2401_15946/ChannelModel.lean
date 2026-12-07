module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Wan, Wenyi Zhang, "Approaching Maximum
   Likelihood Decoding Performance via Reshuffling ORBGRAND", arXiv:2401.15946 (v3),
   https://arxiv.org/abs/2401.15946v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# BPSK-AWGN Channel Model and Posterior Bit Probabilities

This module formalizes the binary block coding setup, BPSK modulation over an additive white
Gaussian noise (AWGN) channel, log-likelihood ratios (LLRs), hard decisions, and Bayes-rule
posterior bit and codeword probabilities from Section II.A of
`arXiv:2401.15946v3`.

## Main declarations

* `Papers.arxiv_2401_15946.BlockCode`: General binary block code `C : Set (Fin n → ZMod 2)`,
  together with `Papers.arxiv_2401_15946.LinearCode.toBlockCode` bridging
  `TauCeti.LinearCode (ZMod 2) (Fin n)`.
* `Papers.arxiv_2401_15946.bpsk` and `Papers.arxiv_2401_15946.bpskVec`: BPSK symbol and vector
  mappings sending `0 ↦ 1` and `1 ↦ -1`.
* `Papers.arxiv_2401_15946.awgnDensity` and `Papers.arxiv_2401_15946.awgnVecDensity`: Single-bit
  and product AWGN conditional densities built on `ProbabilityTheory.gaussianPDFReal`.
* `Papers.arxiv_2401_15946.llr` and `Papers.arxiv_2401_15946.llr_eq`: Log-likelihood ratio
  `L_i = log (p(y_i | W_i = 0) / p(y_i | W_i = 1)) = (2 / σ^2) y_i`.
* `Papers.arxiv_2401_15946.hardDecision` and `Papers.arxiv_2401_15946.hardDecisionVec`: Hard
  decision `θ(y) = 0` for `y ≥ 0` and `1` for `y < 0`.
* `Papers.arxiv_2401_15946.bitPosterior` and
  `Papers.arxiv_2401_15946.bitPosterior_ne_hardDecision`: Posterior flip probability
  `P(θ(Y_i) ≠ W_i | Y_i = y_i) = 1 / (1 + exp(|ℓ_i|))`.
* `Papers.arxiv_2401_15946.jointMeasure`, `Papers.arxiv_2401_15946.outputMeasure`,
  `Papers.arxiv_2401_15946.vecPosterior`, and
  `Papers.arxiv_2401_15946.integral_jointMeasure_eq_integral_posterior`: Joint probability space
  on `(Fin n → ZMod 2) × (Fin n → ℝ)` and exact Bayes disintegration identity.

## Source correspondence

* Section II.A, equation `\label{eq:LLR}`, and equation `\label{eq:p_error}` of
  Li Wan and Wenyi Zhang, *Approaching Maximum Likelihood Decoding Performance via Reshuffling
  ORBGRAND*, `arXiv:2401.15946v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15946

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- A general binary block code of length `n` as a subset of `𝔽₂ⁿ = Fin n → ZMod 2`. -/
abbrev BlockCode (n : ℕ) : Type := Set (Fin n → ZMod 2)

/-- Coercion of a binary linear code `TauCeti.LinearCode (ZMod 2) (Fin n)` to its underlying set
of codewords `BlockCode n`. -/
def LinearCode.toBlockCode {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin n)) : BlockCode n :=
  (C : Set (Fin n → ZMod 2))

@[simp]
theorem mem_linearCode_toBlockCode {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin n))
    (w : Fin n → ZMod 2) : w ∈ LinearCode.toBlockCode C ↔ w ∈ C := by
  simp [LinearCode.toBlockCode]

/-- BPSK modulation mapping `0 ↦ 1` and `1 ↦ -1`. -/
noncomputable def bpsk (w : ZMod 2) : ℝ :=
  if w = 0 then 1 else -1

@[simp]
theorem bpsk_zero : bpsk 0 = 1 := by
  simp [bpsk]

@[simp]
theorem bpsk_one : bpsk 1 = -1 := by
  simp [bpsk]

theorem bpsk_eq_one_or_neg_one (w : ZMod 2) : bpsk w = 1 ∨ bpsk w = -1 := by
  fin_cases w
  · left; exact bpsk_zero
  · right; exact bpsk_one

/-- Componentwise BPSK modulation mapping `w ∈ 𝔽₂ⁿ` to `x ∈ ℝⁿ`. -/
noncomputable def bpskVec {n : ℕ} (w : Fin n → ZMod 2) : Fin n → ℝ :=
  fun i ↦ bpsk (w i)

@[simp]
theorem bpskVec_apply {n : ℕ} (w : Fin n → ZMod 2) (i : Fin n) :
    bpskVec w i = bpsk (w i) := by
  simp [bpskVec]

/-- AWGN noise variance `σ²` as a nonnegative real number. -/
noncomputable def awgnVariance (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

@[simp]
theorem coe_awgnVariance (σ : ℝ) : (awgnVariance σ : ℝ) = σ ^ 2 := by
  unfold awgnVariance
  rfl

theorem awgnVariance_ne_zero {σ : ℝ} (hσ : 0 < σ) : awgnVariance σ ≠ 0 := by
  rw [ne_eq, ← NNReal.coe_inj, coe_awgnVariance, NNReal.coe_zero]
  exact pow_ne_zero 2 hσ.ne'

/-- Single-bit AWGN conditional probability density `p(y | W = w)` with noise std `σ`. -/
noncomputable def awgnDensity (σ : ℝ) (w : ZMod 2) (y : ℝ) : ℝ :=
  gaussianPDFReal (bpsk w) (awgnVariance σ) y

theorem awgnDensity_def (σ : ℝ) (w : ZMod 2) (y : ℝ) :
    awgnDensity σ w y = gaussianPDFReal (bpsk w) (awgnVariance σ) y := by
  simp [awgnDensity]

theorem awgnDensity_pos {σ : ℝ} (hσ : 0 < σ) (w : ZMod 2) (y : ℝ) :
    0 < awgnDensity σ w y := by
  rw [awgnDensity_def]
  exact gaussianPDFReal_pos (bpsk w) (awgnVariance σ) y (awgnVariance_ne_zero hσ)

/-- Product AWGN conditional probability density `p(y | W = w) = ∏ i, p(y_i | W_i = w_i)`. -/
noncomputable def awgnVecDensity {n : ℕ} (σ : ℝ) (w : Fin n → ZMod 2) (y : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, awgnDensity σ (w i) (y i)

theorem awgnVecDensity_def {n : ℕ} (σ : ℝ) (w : Fin n → ZMod 2) (y : Fin n → ℝ) :
    awgnVecDensity σ w y = ∏ i : Fin n, awgnDensity σ (w i) (y i) := by
  simp [awgnVecDensity]

theorem awgnVecDensity_pos {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (w : Fin n → ZMod 2)
    (y : Fin n → ℝ) : 0 < awgnVecDensity σ w y := by
  rw [awgnVecDensity_def]
  exact Finset.prod_pos fun i _ ↦ awgnDensity_pos hσ (w i) (y i)

/-- Single-bit log-likelihood ratio `L = log(p(y | W = 0) / p(y | W = 1))`. -/
noncomputable def llr (σ y : ℝ) : ℝ :=
  Real.log (awgnDensity σ 0 y / awgnDensity σ 1 y)

theorem llr_def (σ y : ℝ) :
    llr σ y = Real.log (awgnDensity σ 0 y / awgnDensity σ 1 y) := by
  simp [llr]

/-- Equation `\label{eq:LLR}`: for BPSK over AWGN with `σ > 0`, `L = (2 / σ²) y`. -/
theorem llr_eq {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : llr σ y = 2 / σ ^ 2 * y := by
  have hv : (awgnVariance σ : ℝ) ≠ 0 := by
    rw [coe_awgnVariance]
    exact pow_ne_zero 2 hσ.ne'
  rw [llr_def, awgnDensity_def, awgnDensity_def, bpsk_zero, bpsk_one,
    gaussianPDFReal_def, gaussianPDFReal_def, coe_awgnVariance]
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by
    positivity
  rw [mul_div_mul_left _ _ hc_pos.ne', ← Real.exp_sub, Real.log_exp]
  field_simp [hv]
  ring

/-- Componentwise log-likelihood ratio vector `ℓ = [L_1, ..., L_n]`. -/
noncomputable def llrVec {n : ℕ} (σ : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ llr σ (y i)

@[simp]
theorem llrVec_apply {n : ℕ} (σ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    llrVec σ y i = llr σ (y i) := by
  simp [llrVec]

/-- Hard decision function `θ(y) = 0` if `y ≥ 0` and `1` otherwise. -/
noncomputable def hardDecision (y : ℝ) : ZMod 2 :=
  if 0 ≤ y then 0 else 1

theorem hardDecision_of_nonneg {y : ℝ} (hy : 0 ≤ y) : hardDecision y = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hy h

theorem hardDecision_of_neg {y : ℝ} (hy : y < 0) : hardDecision y = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)

/-- Componentwise hard-decision vector `θ(y) ∈ 𝔽₂ⁿ`. -/
noncomputable def hardDecisionVec {n : ℕ} (y : Fin n → ℝ) : Fin n → ZMod 2 :=
  fun i ↦ hardDecision (y i)

@[simp]
theorem hardDecisionVec_apply {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    hardDecisionVec y i = hardDecision (y i) := by
  simp [hardDecisionVec]

theorem measurable_hardDecision : Measurable hardDecision := by
  unfold hardDecision
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem measurable_hardDecisionVec (n : ℕ) : Measurable (hardDecisionVec (n := n)) := by
  unfold hardDecisionVec
  exact Measurable.of_eval fun i ↦ measurable_hardDecision.comp (measurable_pi_apply i)

/-- Bayes-rule single-bit posterior probability `P(W = w | Y = y)` under uniform prior on `𝔽₂`. -/
noncomputable def bitPosterior (σ : ℝ) (w : ZMod 2) (y : ℝ) : ℝ :=
  awgnDensity σ w y / (awgnDensity σ 0 y + awgnDensity σ 1 y)

theorem bitPosterior_def (σ : ℝ) (w : ZMod 2) (y : ℝ) :
    bitPosterior σ w y = awgnDensity σ w y / (awgnDensity σ 0 y + awgnDensity σ 1 y) := by
  simp [bitPosterior]

theorem bitPosterior_one_eq_inv_one_add_exp {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    bitPosterior σ 1 y = 1 / (1 + Real.exp (llr σ y)) := by
  have hp0 : 0 < awgnDensity σ 0 y := awgnDensity_pos hσ 0 y
  have hp1 : 0 < awgnDensity σ 1 y := awgnDensity_pos hσ 1 y
  have hexp : Real.exp (llr σ y) = awgnDensity σ 0 y / awgnDensity σ 1 y := by
    rw [llr_def, Real.exp_log (div_pos hp0 hp1)]
  rw [bitPosterior_def, hexp]
  field_simp [hp1.ne', (add_pos hp0 hp1).ne']
  ring

theorem bitPosterior_zero_eq_inv_one_add_exp_neg {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    bitPosterior σ 0 y = 1 / (1 + Real.exp (-llr σ y)) := by
  have hp0 : 0 < awgnDensity σ 0 y := awgnDensity_pos hσ 0 y
  have hp1 : 0 < awgnDensity σ 1 y := awgnDensity_pos hσ 1 y
  have hexp : Real.exp (-llr σ y) = awgnDensity σ 1 y / awgnDensity σ 0 y := by
    rw [Real.exp_neg, llr_def, Real.exp_log (div_pos hp0 hp1), inv_div]
  rw [bitPosterior_def, hexp]
  field_simp [hp0.ne', (add_pos hp0 hp1).ne']

/-- Equation `\label{eq:p_error}`: posterior probability that the hard decision flips the bit,
`P(θ(Y) ≠ W | Y = y) = 1 / (1 + exp(|ℓ|))`. -/
theorem bitPosterior_ne_hardDecision {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    bitPosterior σ (hardDecision y + 1) y = 1 / (1 + Real.exp |llr σ y|) := by
  have hllr : llr σ y = 2 / σ ^ 2 * y := llr_eq hσ y
  have hc : 0 < 2 / σ ^ 2 := by positivity
  by_cases hy : 0 ≤ y
  · have hhd : hardDecision y + 1 = 1 := by simp [hardDecision_of_nonneg hy]
    have hnonneg : 0 ≤ llr σ y := by rw [hllr]; exact mul_nonneg hc.le hy
    rw [hhd, bitPosterior_one_eq_inv_one_add_exp hσ y, abs_of_nonneg hnonneg]
  · have hy_lt : y < 0 := not_le.mp hy
    have hhd : hardDecision y + 1 = 0 := by
      rw [hardDecision_of_neg hy_lt]
      decide
    have hneg : llr σ y < 0 := by rw [hllr]; exact mul_neg_of_pos_of_neg hc hy_lt
    rw [hhd, bitPosterior_zero_eq_inv_one_add_exp_neg hσ y, abs_of_neg hneg]

/-- Posterior probability that the hard decision matches the transmitted bit,
`P(θ(Y) = W | Y = y) = exp(|ℓ|) / (1 + exp(|ℓ|))`. -/
theorem bitPosterior_eq_hardDecision {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    bitPosterior σ (hardDecision y) y = Real.exp |llr σ y| / (1 + Real.exp |llr σ y|) := by
  have hp0 : 0 < awgnDensity σ 0 y := awgnDensity_pos hσ 0 y
  have hp1 : 0 < awgnDensity σ 1 y := awgnDensity_pos hσ 1 y
  have hsum : bitPosterior σ (hardDecision y) y + bitPosterior σ (hardDecision y + 1) y = 1 := by
    by_cases hy : 0 ≤ y
    · rw [hardDecision_of_nonneg hy]
      simp only [zero_add, bitPosterior_def]
      field_simp [(add_pos hp0 hp1).ne']
    · rw [hardDecision_of_neg (not_le.mp hy)]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11]
      simp only [bitPosterior_def, add_comm]
      field_simp [(add_pos hp0 hp1).ne']
  have hflip := bitPosterior_ne_hardDecision hσ y
  have hpos : 0 < 1 + Real.exp |llr σ y| := by positivity
  linarith [show 1 - 1 / (1 + Real.exp |llr σ y|) =
    Real.exp |llr σ y| / (1 + Real.exp |llr σ y|) by field_simp [hpos.ne']; ring]

/-- Unified single-bit posterior formula for flipped (`e = 1`) vs unflipped (`e = 0`) hard
decision: `P(W = θ(y) + e | Y = y)`. -/
theorem bitPosterior_hardDecision_add {σ : ℝ} (hσ : 0 < σ) (y : ℝ) (e : ZMod 2) :
    bitPosterior σ (hardDecision y + e) y =
      if e = 1 then 1 / (1 + Real.exp |llr σ y|)
      else Real.exp |llr σ y| / (1 + Real.exp |llr σ y|) := by
  rcases eq_or_ne e 0 with rfl | he
  · simp only [add_zero, zero_ne_one, ↓reduceIte]
    exact bitPosterior_eq_hardDecision hσ y
  · have he1 : e = 1 := by
      fin_cases e
      · exact absurd rfl he
      · rfl
    subst he1
    simp only [↓reduceIte]
    exact bitPosterior_ne_hardDecision hσ y

/-- Product AWGN channel measure on `ℝⁿ` given transmitted codeword `w ∈ 𝔽₂ⁿ`. -/
noncomputable def awgnVecMeasure {n : ℕ} (σ : ℝ) (w : Fin n → ZMod 2) : Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n ↦ gaussianReal (bpsk (w i)) (awgnVariance σ)

theorem awgnVecMeasure_def {n : ℕ} (σ : ℝ) (w : Fin n → ZMod 2) :
    awgnVecMeasure σ w = Measure.pi fun i : Fin n ↦ gaussianReal (bpsk (w i)) (awgnVariance σ) := by
  simp [awgnVecMeasure]

instance {n : ℕ} (σ : ℝ) (w : Fin n → ZMod 2) : IsProbabilityMeasure (awgnVecMeasure σ w) := by
  unfold awgnVecMeasure
  infer_instance

/-- Joint probability measure of `(W, Y)` on `𝔽₂ⁿ × ℝⁿ` induced by codeword prior `prior` and
the BPSK-AWGN channel with noise standard deviation `σ`. -/
noncomputable def jointMeasure {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ) :
    Measure ((Fin n → ZMod 2) × (Fin n → ℝ)) :=
  Measure.sum fun w : Fin n → ZMod 2 ↦
    ENNReal.ofReal (prior w).toReal •
      ((Measure.dirac w).prod (awgnVecMeasure σ w))

/-- Marginal channel-output probability measure `P_Y` on `ℝⁿ`. -/
noncomputable def outputMeasure {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ) :
    Measure (Fin n → ℝ) :=
  Measure.sum fun w : Fin n → ZMod 2 ↦ ENNReal.ofReal (prior w).toReal • awgnVecMeasure σ w

theorem outputMeasure_def {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ) :
    outputMeasure prior σ =
      Measure.sum fun w : Fin n → ZMod 2 ↦
        ENNReal.ofReal (prior w).toReal • awgnVecMeasure σ w := by
  simp [outputMeasure]

/-- Marginal channel-output density `p_Y(y) = ∑ w, P(W = w) p(y | W = w)`. -/
noncomputable def outputDensity {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (y : Fin n → ℝ) : ℝ :=
  ∑ w : Fin n → ZMod 2, (prior w).toReal * awgnVecDensity σ w y

theorem outputDensity_pos {n : ℕ} (prior : PMF (Fin n → ZMod 2)) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) : 0 < outputDensity prior σ y := by
  obtain ⟨w₀, hw₀⟩ := prior.support_nonempty
  rw [PMF.mem_support_iff] at hw₀
  have hp_pos : 0 < (prior w₀).toReal := ENNReal.toReal_pos hw₀ (prior.apply_ne_top w₀)
  refine Finset.sum_pos' (fun w _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (awgnVecDensity_pos hσ w y).le) ⟨w₀, Finset.mem_univ w₀,
    mul_pos hp_pos (awgnVecDensity_pos hσ w₀ y)⟩

/-- Bayes posterior probability `P_{W|Y}(w | Y = y)` of codeword `w` given observation `y`. -/
noncomputable def vecPosterior {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (w : Fin n → ZMod 2) (y : Fin n → ℝ) : ℝ :=
  (prior w).toReal * awgnVecDensity σ w y / outputDensity prior σ y

theorem vecPosterior_def {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (w : Fin n → ZMod 2) (y : Fin n → ℝ) :
    vecPosterior prior σ w y =
      (prior w).toReal * awgnVecDensity σ w y / outputDensity prior σ y := by
  simp [vecPosterior]

theorem sum_vecPosterior {n : ℕ} (prior : PMF (Fin n → ZMod 2)) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) : ∑ w : Fin n → ZMod 2, vecPosterior prior σ w y = 1 := by
  have hden := (outputDensity_pos prior hσ y).ne'
  simp_rw [vecPosterior_def, ← Finset.sum_div, outputDensity]
  exact div_self hden

theorem measurable_vecPosterior {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (w : Fin n → ZMod 2) : Measurable (vecPosterior prior σ w) := by
  unfold vecPosterior outputDensity awgnVecDensity awgnDensity
  have hd : ∀ u : Fin n → ZMod 2,
      Measurable (fun y : Fin n → ℝ ↦
        ∏ i : Fin n, gaussianPDFReal (bpsk (u i)) (awgnVariance σ) (y i)) := fun u ↦ by
    fun_prop
  exact ((hd w).const_mul _).div (Finset.measurable_sum Finset.univ fun u _ ↦ (hd u).const_mul _)

instance isProbabilityMeasure_outputMeasure {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ) :
    IsProbabilityMeasure (outputMeasure prior σ) := by
  constructor
  unfold outputMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hsum1 : (∑' w : Fin n → ZMod 2, prior w) = 1 := prior.tsum_coe
  rw [tsum_fintype] at hsum1
  calc ∑ w : Fin n → ZMod 2, ENNReal.ofReal (prior w).toReal
      = ∑ w : Fin n → ZMod 2, prior w :=
        Finset.sum_congr rfl fun w _ ↦ ENNReal.ofReal_toReal (prior.apply_ne_top w)
    _ = 1 := hsum1

/-- Under the uniform i.i.d. codeword prior `PMF.uniformFintype (Fin n → ZMod 2)`, the vector
posterior factors into single-bit posteriors:
`P_{W|Y}(w | Y = y) = ∏ i, bitPosterior σ (w i) (y i)`. -/
theorem vecPosterior_uniform_eq_prod {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (w : Fin n → ZMod 2) (y : Fin n → ℝ) :
    vecPosterior (PMF.uniformFintype (Fin n → ZMod 2)) σ w y =
      ∏ i : Fin n, bitPosterior σ (w i) (y i) := by
  have hden_prod :
      (∏ i : Fin n, ∑ b : ZMod 2, awgnDensity σ b (y i)) =
        ∑ u : Fin n → ZMod 2, awgnVecDensity σ u y := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [awgnVecDensity_def]
  have hsum2 : ∀ i : Fin n,
      (∑ b : ZMod 2, awgnDensity σ b (y i)) =
        awgnDensity σ 0 (y i) + awgnDensity σ 1 (y i) := by
    intro i
    exact Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) fun b hb ↦ by
      fin_cases b
      · exact absurd rfl hb.1
      · exact absurd rfl hb.2
  simp_rw [hsum2] at hden_prod
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) ≠ 0 := by positivity
  have hprior : ∀ u : Fin n → ZMod 2,
      ((PMF.uniformFintype (Fin n → ZMod 2)) u).toReal =
        (Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ := by
    intro u
    simp [PMF.uniformFintype_apply]
  have hsum_pos : 0 < ∑ u : Fin n → ZMod 2, awgnVecDensity σ u y :=
    Finset.sum_pos (fun u _ ↦ awgnVecDensity_pos hσ u y) Finset.univ_nonempty
  rw [vecPosterior_def, outputDensity]
  simp_rw [hprior, ← Finset.mul_sum, bitPosterior_def, Finset.prod_div_distrib,
    ← awgnVecDensity_def, hden_prod]
  field_simp [hcard, hsum_pos.ne']

private theorem integral_finset_sum_helper {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
      have hsub : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ih ha ha_int hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb ih2 =>
        simp only [Finset.sum_insert hb]
        exact (hsub b (Finset.mem_insert_self b t)).add
          (ih2 fun z hz ↦ hsub z (Finset.mem_insert_of_mem hz))
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem setLIntegral_finset_sum_helper {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Set α) (t : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ t, Measurable (f i)) :
    (∫⁻ x in s, ∑ i ∈ t, f i x ∂μ) = ∑ i ∈ t, ∫⁻ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Exact Bayes disintegration theorem on `(Fin n → ZMod 2) × (Fin n → ℝ)`:
`𝔼_{(W, Y)}[f(W, Y)] = 𝔼_Y[∑ w, P_{W|Y}(w | Y) f(w, Y)]` for every jointly measurable
function `f` whose slices `f w` are integrable under `awgnVecMeasure σ w`. -/
theorem integral_jointMeasure_eq_integral_posterior {n : ℕ}
    (prior : PMF (Fin n → ZMod 2)) {σ : ℝ} (hσ : 0 < σ)
    (f : (Fin n → ZMod 2) → (Fin n → ℝ) → ℝ)
    (hf_meas : ∀ w, Measurable (f w))
    (hf : ∀ w, Integrable (f w) (awgnVecMeasure σ w)) :
    (∫ p, f p.1 p.2 ∂jointMeasure prior σ) =
      ∫ y, (∑ w : Fin n → ZMod 2, vecPosterior prior σ w y * f w y)
        ∂outputMeasure prior σ := by
  have hf_prod_meas : Measurable (fun p : (Fin n → ZMod 2) × (Fin n → ℝ) ↦ f p.1 p.2) :=
    measurable_from_prod_countable_right hf_meas
  have h_int_dirac : ∀ w : Fin n → ZMod 2,
      Integrable (fun p : (Fin n → ZMod 2) × (Fin n → ℝ) ↦ f p.1 p.2)
        ((Measure.dirac w).prod (awgnVecMeasure σ w)) := by
    intro w
    rw [integrable_prod_iff' hf_prod_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
    · refine Integrable.of_bound
        (hf_prod_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        ‖f w y‖ ?_
      rw [ae_dirac_iff (measurableSet_le (by fun_prop) measurable_const)]
    · simpa [integral_dirac] using (hf w).norm
  have h_dirac : ∀ w : Fin n → ZMod 2,
      (∫ p, f p.1 p.2 ∂((Measure.dirac w).prod (awgnVecMeasure σ w))) =
        ∫ y, f w y ∂awgnVecMeasure σ w := by
    intro w
    rw [integral_prod _ (h_int_dirac w)]
    simp [integral_dirac]
  have h_int_joint :
      Integrable (fun p : (Fin n → ZMod 2) × (Fin n → ℝ) ↦ f p.1 p.2)
        (jointMeasure prior σ) := by
    unfold jointMeasure
    exact integrable_sum_measure
      (fun w ↦ (h_int_dirac w).smul_measure (by simp))
      (hasSum_fintype _).summable
  have h_lhs :
      (∫ p, f p.1 p.2 ∂jointMeasure prior σ) =
        ∑ w : Fin n → ZMod 2, (prior w).toReal * ∫ y, f w y ∂awgnVecMeasure σ w := by
    unfold jointMeasure
    rw [integral_sum_measure h_int_joint, tsum_fintype]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, h_dirac w,
      smul_eq_mul]
  have h_dens_meas : ∀ u : Fin n → ZMod 2,
      Measurable (fun y : Fin n → ℝ ↦ awgnVecDensity σ u y) := by
    intro u
    unfold awgnVecDensity awgnDensity
    fun_prop
  have h_radon : ∀ u : Fin n → ZMod 2,
      awgnVecMeasure σ u =
        volume.withDensity (fun y ↦ ENNReal.ofReal (awgnVecDensity σ u y)) := by
    intro u
    unfold awgnVecMeasure
    have hv : awgnVariance σ ≠ 0 := awgnVariance_ne_zero hσ
    have h_sf : ∀ i : Fin n,
        SigmaFinite (volume.withDensity (gaussianPDF (bpsk (u i)) (awgnVariance σ))) := by
      intro i
      rw [← gaussianReal_of_var_ne_zero _ hv]
      infer_instance
    simp_rw [gaussianReal_of_var_ne_zero _ hv]
    rw [TauCeti.pi_withDensity _ (fun i ↦ by
      rw [gaussianPDF_def]
      exact Measurable.ennreal_ofReal (by fun_prop))]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    simp_rw [gaussianPDF_def]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ _),
      awgnVecDensity_def]
    refine congrArg ENNReal.ofReal (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [awgnDensity_def]
  have hfw_vol : ∀ w : Fin n → ZMod 2,
      Integrable (fun y ↦ f w y * awgnVecDensity σ w y) volume := by
    intro w
    have h1 := hf w
    rw [h_radon w, integrable_withDensity_iff
      (Measurable.ennreal_ofReal (h_dens_meas w))
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    simpa [ENNReal.toReal_ofReal (awgnVecDensity_pos hσ w _).le, mul_comm] using h1
  have h_out_radon :
      outputMeasure prior σ =
        volume.withDensity (fun y ↦ ENNReal.ofReal (outputDensity prior σ y)) := by
    unfold outputMeasure
    simp_rw [h_radon]
    refine Measure.ext fun s hs ↦ ?_
    simp only [Measure.sum_apply _ hs, tsum_fintype, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, withDensity_apply _ hs]
    simp_rw [← lintegral_const_mul _ (Measurable.ennreal_ofReal (h_dens_meas _))]
    rw [← setLIntegral_finset_sum_helper s Finset.univ
      (fun w _ ↦ (Measurable.ennreal_ofReal (h_dens_meas w)).const_mul _)]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    simp only [outputDensity]
    rw [ENNReal.ofReal_sum_of_nonneg (fun w _ ↦
      mul_nonneg ENNReal.toReal_nonneg (awgnVecDensity_pos hσ w y).le)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  have h_out_meas : Measurable (fun y : Fin n → ℝ ↦ outputDensity prior σ y) := by
    unfold outputDensity
    exact Finset.measurable_sum _ fun w _ ↦ (h_dens_meas w).const_mul _
  have h_rhs :
      (∫ y, (∑ w : Fin n → ZMod 2, vecPosterior prior σ w y * f w y)
          ∂outputMeasure prior σ) =
        ∑ w : Fin n → ZMod 2, (prior w).toReal * ∫ y, f w y ∂awgnVecMeasure σ w := by
    rw [h_out_radon, integral_withDensity_eq_integral_toReal_smul
      (Measurable.ennreal_ofReal h_out_meas)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_term : ∀ w : Fin n → ZMod 2,
        Integrable (fun y ↦
          (ENNReal.ofReal (outputDensity prior σ y)).toReal •
            (vecPosterior prior σ w y * f w y)) volume := by
      intro w
      have h_eq :
          (fun y ↦
            (ENNReal.ofReal (outputDensity prior σ y)).toReal •
              (vecPosterior prior σ w y * f w y)) =
            fun y ↦ (prior w).toReal * (f w y * awgnVecDensity σ w y) := by
        ext y
        have hden := (outputDensity_pos prior hσ y).ne'
        simp only [smul_eq_mul, ENNReal.toReal_ofReal (outputDensity_pos prior hσ y).le,
          vecPosterior_def]
        field_simp [hden]
      rw [h_eq]
      exact (hfw_vol w).const_mul _
    have h_simp_sum :
        (∫ y, (ENNReal.ofReal (outputDensity prior σ y)).toReal •
          (∑ w : Fin n → ZMod 2, vecPosterior prior σ w y * f w y) ∂volume) =
          ∫ y, ∑ w : Fin n → ZMod 2,
            (ENNReal.ofReal (outputDensity prior σ y)).toReal •
              (vecPosterior prior σ w y * f w y) ∂volume := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [Finset.mul_sum]
    rw [h_simp_sum, integral_finset_sum_helper Finset.univ (fun w _ ↦ h_term w)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have h_eq :
        (fun y ↦
          (ENNReal.ofReal (outputDensity prior σ y)).toReal •
            (vecPosterior prior σ w y * f w y)) =
          fun y ↦ (prior w).toReal * (f w y * awgnVecDensity σ w y) := by
      ext y
      have hden := (outputDensity_pos prior hσ y).ne'
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (outputDensity_pos prior hσ y).le,
        vecPosterior_def]
      field_simp [hden]
    rw [h_eq, integral_const_mul, h_radon w,
      integral_withDensity_eq_integral_toReal_smul
        (Measurable.ennreal_ofReal (h_dens_meas w))
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (awgnVecDensity_pos hσ w y).le, mul_comm]
  rw [h_lhs, h_rhs]

end Papers.arxiv_2401_15946
