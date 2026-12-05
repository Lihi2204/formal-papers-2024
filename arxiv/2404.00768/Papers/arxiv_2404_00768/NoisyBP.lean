module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel B. Hopkins, Anqi Li,
   "Adversarially-Robust Inference on Trees via Belief Propagation", arXiv:2404.00768 (v1),
   https://arxiv.org/abs/2404.00768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00768.AnalyticBounds
public import Papers.arxiv_2404_00768.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Noisy Belief Propagation Sensitivity and Small-`ε` Contraction

Formalizes the noisy belief propagation estimator, likelihood-ratio flip sensitivity, conditional
second-moment lower bounds, and small-`ε` noisy-BP `L²` contraction used to prove
`\label{thm:c-flip}` in `CFlip.lean` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2404_00768.noisyBpAlg`, `Papers.arxiv_2404_00768.expectedNoisyBpBelief`, and
  `Papers.arxiv_2404_00768.noisyBpAlg_eq_biasMeasure`.
* `Papers.arxiv_2404_00768.abs_noisyBpBelief_hamming_le`
  and `Papers.arxiv_2404_00768.abs_expectedNoisyBpBelief_hamming_le`.
* `Papers.arxiv_2404_00768.one_sub_integral_noisyBpBelief_sq_le` and
  `Papers.arxiv_2404_00768.one_sub_integral_bpBelief_sq_le`.
* Small-`ε` noisy-BP `L²` contraction leading to `exists_noisyBp_cFlip_expected_error_le` and
  `thm_c_flip` in `Papers/arxiv_2404_00768/CFlip.lean`.
-/

public section

namespace Papers.arxiv_2404_00768

open ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Noisy-BP algorithm, expected belief, and Bayes `c`-flip sensitivity -/

/-- Randomized noisy BP estimator sampling through `noisyLeafChannelPMF` of correlation `ψ`
and drawing from `biasPMF (noisyBpBelief ε ψ t y)`. -/
noncomputable def noisyBpAlg {d : ℕ} (ε ψ : ℝ) (t : ℕ) (σ_L' : LeafVec d t) : Measure Bool :=
  ((noisyLeafChannelPMF (Fin d) ψ t σ_L').bind fun y ↦
    biasPMF (noisyBpBelief ε ψ t y)).toMeasure

theorem noisyBpAlg_def {d : ℕ} (ε ψ : ℝ) (t : ℕ) (σ_L' : LeafVec d t) :
    noisyBpAlg ε ψ t σ_L' = ((noisyLeafChannelPMF (Fin d) ψ t σ_L').bind fun y ↦
      biasPMF (noisyBpBelief ε ψ t y)).toMeasure := by rfl

/-- `noisyBpAlg ε ψ t σ_L'` is a probability measure. -/
instance instIsProbabilityMeasureNoisyBpAlg {d : ℕ} (ε ψ : ℝ) (t : ℕ) (σ_L' : LeafVec d t) :
    IsProbabilityMeasure (noisyBpAlg ε ψ t σ_L') := PMF.toMeasure.isProbabilityMeasure _

/-- Expected noisy BP bias under the symmetric leaf channel of correlation `ψ`. -/
noncomputable def expectedNoisyBpBelief (d : ℕ) (ε ψ : ℝ) (t : ℕ) (σ_L' : LeafVec d t) : ℝ :=
  ∫ y, noisyBpBelief ε ψ t y ∂(noisyLeafChannelPMF (Fin d) ψ t σ_L').toMeasure

theorem expectedNoisyBpBelief_def (d : ℕ) (ε ψ : ℝ) (t : ℕ) (σ_L' : LeafVec d t) :
    expectedNoisyBpBelief d ε ψ t σ_L' =
      ∫ y, noisyBpBelief ε ψ t y ∂(noisyLeafChannelPMF (Fin d) ψ t σ_L').toMeasure := by rfl

/-- When `ε, ψ ∈ [-1, 1]`, `expectedNoisyBpBelief d ε ψ t σ_L'` lies in `[-1, 1]`. -/
theorem expectedNoisyBpBelief_mem_Icc {d t : ℕ} {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (σ_L' : LeafVec d t) :
    expectedNoisyBpBelief d ε ψ t σ_L' ∈ Set.Icc (-1 : ℝ) 1 := by
  let μ := (noisyLeafChannelPMF (Fin d) ψ t σ_L').toMeasure
  have hc (c : ℝ) : c = ∫ _, c ∂μ := by rw [integral_const, probReal_univ, one_smul]
  exact ⟨(hc (-1)).trans_le (integral_mono (integrable_const _) .of_finite
      fun y ↦ (noisyBpBelief_mem_Icc hε hψ t y).1),
    (integral_mono .of_finite (integrable_const _)
      fun y ↦ (noisyBpBelief_mem_Icc hε hψ t y).2).trans_eq (hc 1).symm⟩

/-- `expectedNoisyBpBelief` is odd under global leaf spin flip. -/
theorem expectedNoisyBpBelief_flipConfig {d t : ℕ} (ε ψ : ℝ) (σ_L' : LeafVec d t) :
    expectedNoisyBpBelief d ε ψ t (flipConfig σ_L') =
      -expectedNoisyBpBelief d ε ψ t σ_L' := by
  rw [expectedNoisyBpBelief_def, expectedNoisyBpBelief_def,
    ← noisyLeafChannelPMF_flipConfig (Fin d) ψ t σ_L',
    ← PMF.toMeasure_map _ _ (measurable_of_finite _),
    integral_map (measurable_of_finite _).aemeasurable .of_discrete]
  simp_rw [noisyBpBelief_flipConfig, integral_neg]

lemma integral_ite_const {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (P : α → Prop)
    [DecidablePred P] (c : ℝ) : ∫ a, (if P a then c else 0) ∂μ = c * μ.real {a | P a} := by
  rw [show (fun a ↦ if P a then c else 0) = fun a ↦ c * ({a | P a}.indicator 1 a) from
      funext fun a ↦ by by_cases ha : P a <;> simp [ha],
    integral_const_mul, integral_indicator_one .of_discrete]

lemma probReal_eq_integral_ite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (P : α → Prop)
    [DecidablePred P] : μ.real {a | P a} = ∫ a, (if P a then (1 : ℝ) else 0) ∂μ := by
  rw [integral_ite_const, one_mul]

lemma one_sub_integral_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) :
    1 - ∫ a, f a ∂μ = ∫ a, (1 - f a) ∂μ := by
  rw [integral_sub .of_finite .of_finite, integral_const, probReal_univ, one_smul]

lemma integral_pushforward_pmf_local {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    (p : PMF α) (Φ : α → β) (hΦ : Measurable Φ) (f : β → ℝ) :
    ∫ a, f (Φ a) ∂p.toMeasure = ∫ b, f b ∂(p.map Φ).toMeasure := by
  have hp := integral_map hΦ.aemeasurable
    (AEStronglyMeasurable.of_discrete (μ := p.toMeasure.map Φ)) (f := f)
  rwa [PMF.toMeasure_map _ _ hΦ, eq_comm] at hp

/-- For `ε, ψ ∈ [-1, 1]`, `noisyBpAlg ε ψ t σ_L'` coincides with
`biasMeasure (expectedNoisyBpBelief d ε ψ t σ_L')`. -/
theorem noisyBpAlg_eq_biasMeasure {d t : ℕ} {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (σ_L' : LeafVec d t) :
    noisyBpAlg ε ψ t σ_L' = biasMeasure (expectedNoisyBpBelief d ε ψ t σ_L') := by
  classical
  refine Measure.ext_of_singleton fun c ↦ (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  rw [noisyBpAlg_def, PMF.toMeasure_apply_singleton _ c (measurableSet_singleton c), PMF.bind_apply,
    tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _), ← Measure.real_def,
    biasMeasure_real_singleton_of_mem_Icc (expectedNoisyBpBelief_mem_Icc hε hψ σ_L') c]
  simp_rw [ENNReal.toReal_mul, toReal_biasPMF_apply_of_mem_Icc (noisyBpBelief_mem_Icc hε hψ t _),
    mul_div_assoc', ← Finset.sum_div, mul_add, mul_one, Finset.sum_add_distrib,
    PMF.sum_toReal_eq_one, ← mul_assoc, ← Finset.sum_mul, expectedNoisyBpBelief_def,
    PMF.integral_eq_sum, smul_eq_mul]

private lemma noisyBpBelief_eq_cond_div {d t : ℕ} {ε ψ : ℝ} (hε : ε ∈ Set.Ioo (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Ioo (-1 : ℝ) 1) (σ : LeafVec d t) :
    let p_pos := (noisyLeafBroadcastCondPMF (Fin d) ε ψ t true σ).toReal
    let p_neg := (noisyLeafBroadcastCondPMF (Fin d) ε ψ t false σ).toReal
    0 < p_pos ∧ 0 < p_neg ∧ noisyBpBelief ε ψ t σ = (p_pos - p_neg) / (p_pos + p_neg) := by
  classical
  have hp (b : Bool) : 0 < (noisyLeafBroadcastCondPMF (Fin d) ε ψ t b σ).toReal :=
    ENNReal.toReal_pos (noisyLeafBroadcastCondPMF_ne_zero (Fin d) hψ t b σ) (PMF.apply_ne_top _ _)
  refine ⟨hp true, hp false, ?_⟩
  let S : Set (Bool × LeafVec d t) := Prod.snd ⁻¹' {σ}
  have hs (b : Bool) : noisyRootLeafBroadcastMeasure (Fin d) ε ψ t {(b, σ)} =
      (1 / 2 : ℝ≥0∞) * noisyLeafBroadcastCondPMF (Fin d) ε ψ t b σ := by
    rw [noisyRootLeafBroadcastMeasure_def, PMF.toMeasure_apply_singleton _ _ (by simp),
      noisyRootLeafBroadcastPMF_apply]
  have hμS : noisyRootLeafBroadcastMeasure (Fin d) ε ψ t S = (1 / 2 : ℝ≥0∞) *
      (noisyLeafBroadcastCondPMF (Fin d) ε ψ t true σ +
        noisyLeafBroadcastCondPMF (Fin d) ε ψ t false σ) := by
    rw [show S = {(true, σ)} ∪ {(false, σ)} by ext ⟨b, _⟩; cases b <;> simp [S, Prod.ext_iff],
      measure_union (by simp) (measurableSet_singleton _), hs true, hs false, mul_add]
  have hpost : (noisyPosteriorRootGivenLeaves (Fin d) ε ψ t σ).real {true} =
      (noisyLeafBroadcastCondPMF (Fin d) ε ψ t true σ).toReal /
        ((noisyLeafBroadcastCondPMF (Fin d) ε ψ t true σ).toReal +
          (noisyLeafBroadcastCondPMF (Fin d) ε ψ t false σ).toReal) := by
    rw [noisyPosteriorRootGivenLeaves_def, Measure.real,
      Measure.map_apply measurable_fst (measurableSet_singleton true),
      ProbabilityTheory.cond_apply (measurable_snd (measurableSet_singleton σ)),
      show S ∩ Prod.fst ⁻¹' {true} = {(true, σ)} by ext ⟨b, _⟩; cases b <;> simp [S, Prod.ext_iff],
      hs true, hμS, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
    field_simp [(add_pos (hp true) (hp false)).ne']
  rw [noisyPosteriorRootGivenLeaves_eq_biasMeasure (Fin d) hε hψ t σ,
    biasMeasure_real_singleton_of_mem_Icc
      (noisyBpBelief_mem_Icc ⟨hε.1.le, hε.2.le⟩ ⟨hψ.1.le, hψ.2.le⟩ t σ) true,
    isingSpin_true, mul_one] at hpost
  field_simp [(add_pos (hp true) (hp false)).ne'] at hpost ⊢; linarith

/-- Pointwise Bayes likelihood-ratio stability of noisy BP under at most `c` leaf flips
(`\label{eq:lem1}`, `main.tex:1811-1821`). -/
theorem abs_noisyBpBelief_hamming_le {d t c : ℕ} {ε ψ δ : ℝ}
    (hε : ε ∈ Set.Ioo (-1 : ℝ) 1) (hψ₀ : 0 < ψ) (hψ₁ : ψ ≤ 1 / 2)
    (hδ : 0 < δ) (hψδ : ψ ≤ δ / (16 * max (c : ℝ) 1))
    {σ₁ σ₂ : LeafVec d t} (hdist : hammingDist σ₁ σ₂ ≤ c) :
    |noisyBpBelief ε ψ t σ₁ - noisyBpBelief ε ψ t σ₂| ≤ δ / 2 := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · obtain rfl : σ₁ = σ₂ := hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hdist)
    simpa using div_nonneg hδ.le (by norm_num : (0 : ℝ) ≤ 2)
  rw [max_eq_left (by exact_mod_cast hc)] at hψδ
  have hψ : ψ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨hp_pos, hp_neg, hbp₁⟩ := noisyBpBelief_eq_cond_div hε hψ σ₁
  obtain ⟨hq_pos, hq_neg, hbp₂⟩ := noisyBpBelief_eq_cond_div hε hψ σ₂
  have h1p : 0 < 1 + ψ := by linarith
  have h1m : 0 < 1 - ψ := by linarith
  let r_lo := (1 - ψ) / (1 + ψ); let r_hi := (1 + ψ) / (1 - ψ)
  let D : Finset (Fin t → Fin d) := Finset.univ.filter fun v ↦ σ₁ v ≠ σ₂ v
  have hed (b a : Bool) : (1 - ψ) / 2 ≤ (edgeStepPMF ψ b a).toReal ∧
      (edgeStepPMF ψ b a).toReal ≤ (1 + ψ) / 2 := by
    rw [toReal_edgeStepPMF_of_mem_Icc ⟨hψ.1.le, hψ.2.le⟩]; split_ifs <;> constructor <;> linarith
  have hsym (σ y : LeafVec d t) : (noisyLeafChannelPMF (Fin d) ψ t y σ).toReal =
      ∏ v : Fin t → Fin d, (edgeStepPMF ψ (σ v) (y v)).toReal := by
    rw [noisyLeafChannelPMF_def, PMF.pi_apply, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun v _ ↦ by
      cases σ v <;> cases y v <;> simp [edgeStepPMF_def, ← one_sub_edgeKeepProb_coe]
  have hchan (y : LeafVec d t) :
      r_lo ^ c * (noisyLeafChannelPMF (Fin d) ψ t y σ₁).toReal ≤
          (noisyLeafChannelPMF (Fin d) ψ t y σ₂).toReal ∧
        (noisyLeafChannelPMF (Fin d) ψ t y σ₂).toReal ≤
          r_hi ^ c * (noisyLeafChannelPMF (Fin d) ψ t y σ₁).toReal := by
    have hf (v : Fin t → Fin d) :
        (if v ∈ D then r_lo else 1) * (edgeStepPMF ψ (σ₁ v) (y v)).toReal ≤
            (edgeStepPMF ψ (σ₂ v) (y v)).toReal ∧
          (edgeStepPMF ψ (σ₂ v) (y v)).toReal ≤
            (if v ∈ D then r_hi else 1) * (edgeStepPMF ψ (σ₁ v) (y v)).toReal := by
      by_cases hv : v ∈ D
      · simp only [hv, ↓reduceIte]
        exact ⟨((mul_le_mul_of_nonneg_left (hed (σ₁ v) (y v)).2
            (div_nonneg h1m.le h1p.le)).trans_eq (by field_simp [h1p.ne'])).trans
            (hed (σ₂ v) (y v)).1,
          (hed (σ₂ v) (y v)).2.trans ((by dsimp [r_hi]; field_simp [h1m.ne'] :
            (1 + ψ) / 2 = r_hi * ((1 - ψ) / 2)).trans_le
            (mul_le_mul_of_nonneg_left (hed (σ₁ v) (y v)).1 (div_nonneg h1p.le h1m.le)))⟩
      · have heq : σ₁ v = σ₂ v := not_not.mp fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        h⟩)
        simp [hv, heq]
    have hpow (r : ℝ) : r ^ D.card = ∏ v : Fin t → Fin d, (if v ∈ D then r else 1) := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    have hD_card : D.card ≤ c := by simpa [D, hammingDist] using hdist
    have hlo : r_lo ^ D.card * (noisyLeafChannelPMF (Fin d) ψ t y σ₁).toReal ≤
        (noisyLeafChannelPMF (Fin d) ψ t y σ₂).toReal := by
      rw [hsym σ₁, hsym σ₂, hpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by split_ifs <;> positivity)
        ENNReal.toReal_nonneg) fun v _ ↦ (hf v).1
    have hhi : (noisyLeafChannelPMF (Fin d) ψ t y σ₂).toReal ≤
        r_hi ^ D.card * (noisyLeafChannelPMF (Fin d) ψ t y σ₁).toReal := by
      rw [hsym σ₁, hsym σ₂, hpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun v _ ↦ (hf v).2
    exact ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (div_nonneg h1m.le h1p.le)
        ((div_le_one h1p).mpr (by linarith)) hD_card) ENNReal.toReal_nonneg).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        ((one_le_div h1m).mpr (by linarith : 1 - ψ ≤ 1 + ψ)) hD_card) ENNReal.toReal_nonneg)⟩
  have hcond_bd (b : Bool) :
      r_lo ^ c * (noisyLeafBroadcastCondPMF (Fin d) ε ψ t b σ₁).toReal ≤
          (noisyLeafBroadcastCondPMF (Fin d) ε ψ t b σ₂).toReal ∧
        (noisyLeafBroadcastCondPMF (Fin d) ε ψ t b σ₂).toReal ≤
          r_hi ^ c * (noisyLeafBroadcastCondPMF (Fin d) ε ψ t b σ₁).toReal := by
    rw [noisyLeafBroadcastCondPMF_def, PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype,
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    simp_rw [ENNReal.toReal_mul, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun y _ ↦ ?_, Finset.sum_le_sum fun y _ ↦ ?_⟩ <;>
      [rw [← mul_assoc, mul_comm (r_lo ^ c), mul_assoc];
       rw [← mul_assoc, mul_comm (r_hi ^ c), mul_assoc]] <;>
      exact mul_le_mul_of_nonneg_left (by first | exact (hchan y).1 | exact (hchan y).2)
        ENNReal.toReal_nonneg
  rw [hbp₁, hbp₂, abs_sub_comm]
  exact abs_bayes_bias_sub_le hp_pos hp_neg hq_pos hq_neg hψ₀ hψ₁ hc hδ hψδ
    (hcond_bd true).1 (hcond_bd true).2 (hcond_bd false).1 (hcond_bd false).2

/-- Expected noisy BP bias sensitivity under at most `c` leaf flips via
`noisyLeafChannelPMF_eq_map_bne`. -/
theorem abs_expectedNoisyBpBelief_hamming_le {d t c : ℕ} {ε ψ δ : ℝ}
    (hε : ε ∈ Set.Ioo (-1 : ℝ) 1) (hψ₀ : 0 < ψ) (hψ₁ : ψ ≤ 1 / 2)
    (hδ : 0 < δ) (hψδ : ψ ≤ δ / (16 * max (c : ℝ) 1))
    {σ₁ σ₂ : LeafVec d t} (hdist : hammingDist σ₁ σ₂ ≤ c) :
    |expectedNoisyBpBelief d ε ψ t σ₁ - expectedNoisyBpBelief d ε ψ t σ₂| ≤ δ / 2 := by
  classical
  let noiseP : PMF (LeafVec d t) := PMF.pi fun _ : Fin t → Fin d ↦ edgeStepPMF ψ false
  have hexp (σ : LeafVec d t) : expectedNoisyBpBelief d ε ψ t σ =
      ∫ η, noisyBpBelief ε ψ t (fun v ↦ bne (σ v) (η v)) ∂noiseP.toMeasure := by
    rw [expectedNoisyBpBelief_def, noisyLeafChannelPMF_eq_map_bne]
    exact (integral_pushforward_pmf_local noiseP (fun η v ↦ bne (σ v) (η v))
      (measurable_of_finite _) (noisyBpBelief ε ψ t)).symm
  rw [hexp σ₁, hexp σ₂, ← integral_sub .of_finite .of_finite]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (μ := noiseP.toMeasure) .of_finite .of_finite fun η ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))
  have hhd : hammingDist (fun v ↦ bne (σ₁ v) (η v)) (fun v ↦ bne (σ₂ v) (η v)) =
      hammingDist σ₁ σ₂ := by
    simp only [hammingDist]; congr 1; ext v; cases σ₁ v <;> cases σ₂ v <;> cases η v <;> simp
  exact abs_noisyBpBelief_hamming_le hε hψ₀ hψ₁ hδ hψδ (hhd ▸ hdist)

/-! ### 2. Base second-moment lower bounds via leaf-sum variance (`eq:abs-noisy`) -/

private lemma one_sub_integral_sq_of_leafSpinSum_prob_le {d t : ℕ}
    (μ_joint : PMF (Bool × LeafVec d t)) (cond_true cond_false : PMF (LeafVec d t))
    (hflip : cond_true.map flipConfig = cond_false)
    (happly : ∀ b τ, μ_joint (b, τ) = (1 / 2 : ℝ≥0∞) * (if b then cond_true τ else cond_false τ))
    (Z : LeafVec d t → ℝ) (hZ : ∀ τ, Z τ ∈ Set.Icc (-1 : ℝ) 1)
    (hopt : ∀ est : LeafVec d t → Bool,
      μ_joint.toMeasure.real {p | est p.2 = p.1} ≤ (1 + ∫ p, |Z p.2| ∂μ_joint.toMeasure) / 2)
    {r : ℝ} (hr : cond_true.toMeasure.real {τ | leafSpinSum τ ≤ 0} ≤ r) :
    1 - ∫ p, (Z p.2) ^ 2 ∂μ_joint.toMeasure ≤ 4 * r := by
  classical
  let est : LeafVec d t → Bool := fun τ ↦ decide (0 < leafSpinSum τ)
  have htrue : 1 - r ≤ cond_true.toMeasure.real {τ | est τ = true} := by
    rw [show {τ : LeafVec d t | est τ = true} = {τ | leafSpinSum τ ≤ 0}ᶜ by ext τ; simp [est],
      measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
  have hfalse : 1 - r ≤ cond_false.toMeasure.real {τ | est τ = false} := by
    have hmap : cond_false.toMeasure {τ | est τ = false} =
        cond_true.toMeasure (flipConfig ⁻¹' {τ | est τ = false}) := by
      rw [← hflip, ← PMF.toMeasure_map _ _ (measurable_of_finite flipConfig),
        Measure.map_apply (measurable_of_finite flipConfig) MeasurableSet.of_discrete]
    refine htrue.trans ?_; rw [Measure.real, Measure.real, hmap]
    refine ENNReal.toReal_mono (measure_ne_top cond_true.toMeasure _) (measure_mono fun τ hτ ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq, est, leafSpinSum_flipConfig] at hτ ⊢; linarith
  have hmix : μ_joint.toMeasure.real {p | est p.2 = p.1} =
      (1 / 2 : ℝ) * cond_true.toMeasure.real {τ | est τ = true} +
        (1 / 2 : ℝ) * cond_false.toMeasure.real {τ | est τ = false} := by
    simp only [probReal_eq_integral_ite, PMF.integral_eq_sum, Fintype.sum_prod_type,
      Fintype.sum_bool, smul_eq_mul, happly, Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_mul,
      show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  have habs : 1 - 2 * r ≤ ∫ p, |Z p.2| ∂μ_joint.toMeasure := by linarith [hopt est]
  have hint : 2 * ∫ p, |Z p.2| ∂μ_joint.toMeasure - 1 ≤ ∫ p, (Z p.2) ^ 2 ∂μ_joint.toMeasure := by
    rw [show 2 * ∫ p, |Z p.2| ∂μ_joint.toMeasure - 1 = ∫ p, (2 * |Z p.2| - 1) ∂μ_joint.toMeasure by
      rw [integral_sub .of_finite (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul]]
    exact integral_mono (μ := μ_joint.toMeasure) .of_finite .of_finite fun p ↦ by
      have hz := abs_le.mpr (hZ p.2); nlinarith [sq_abs (Z p.2)]
  linarith

private lemma leafSpinSum_prob_nonpos_le_of_chebyshev {d t : ℕ}
    {μ : Measure (LeafVec d t)} [IsProbabilityMeasure μ] {mean r : ℝ} (hmean_pos : 0 < mean)
    (hmean : ∫ τ, leafSpinSum τ ∂μ = mean) (hvar : variance leafSpinSum μ ≤ r * mean ^ 2) :
    μ.real {τ | leafSpinSum τ ≤ 0} ≤ r := by
  have hsub : {τ : LeafVec d t | leafSpinSum τ ≤ 0} ⊆
      {τ | mean ≤ |leafSpinSum τ - μ[leafSpinSum]|} := fun τ hτ ↦ by
    rw [Set.mem_ofPred_eq] at hτ ⊢; rw [hmean, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hreal : μ.real {τ | mean ≤ |leafSpinSum τ - μ[leafSpinSum]|} ≤
      variance leafSpinSum μ / mean ^ 2 := by
    rw [Measure.real]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (meas_ge_le_variance_div_sq (MemLp.of_discrete (μ := μ) (f := leafSpinSum)) hmean_pos)
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg leafSpinSum μ) (sq_nonneg _))] at hto
  exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans hreal).trans
    ((div_le_iff₀ (sq_pos_of_pos hmean_pos)).mpr hvar)

private lemma geom_sum_ratio_le {z : ℝ} (hz : 2 ≤ z) (t : ℕ) :
    (z ^ t - 1) / (z - 1) ≤ z ^ t / (z / 2) :=
  div_le_div₀ (by positivity) (by linarith [one_le_pow₀ (n := t) (by linarith : 1 ≤ z)])
    (by linarith) (by linarith)

/-- Base second-moment lower bound for noisy BP (`\label{eq:abs-noisy}`, `main.tex:1771-1796`). -/
theorem one_sub_integral_noisyBpBelief_sq_le {d : ℕ} (hd : 1 ≤ d) {ε ψ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1) (hks : 2 ≤ ε ^ 2 * (d : ℝ))
    {t : ℕ} (ht : (ε ^ 2 * (d : ℝ)) / ψ ^ 2 ≤ (ε ^ 2 * (d : ℝ)) ^ t) :
    1 - ∫ p, (noisyBpBelief ε ψ t p.2) ^ 2
        ∂(noisyRootLeafBroadcastMeasure (Fin d) ε ψ t) ≤ 12 / (ε ^ 2 * (d : ℝ)) := by
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2.le⟩
  have hψ_icc : ψ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hψ.1], hψ.2.le⟩
  have hmean := integral_leafSpinSum_noisy_cond_true (Fin d) hε_icc hψ_icc t
  have hvar := variance_leafSpinSum_noisy_cond_true (Fin d) hε_icc hψ_icc t
  have hvar_c := variance_leafSpinSum_cond_true (Fin d) hε_icc t
    (by rw [Fintype.card_fin]; linarith)
  rw [map_snd_cond_fst_noisyRootLeafBroadcastMeasure, Fintype.card_fin] at hmean hvar
  rw [Fintype.card_fin] at hvar_c; rw [hvar_c] at hvar
  let mean := ψ * (ε * (d : ℝ)) ^ t
  have hmean_pos : 0 < mean := mul_pos hψ.1 (pow_pos (mul_pos hε.1 (Nat.cast_pos.mpr hd)) t)
  have hmean_sq : mean ^ 2 = ψ ^ 2 * (ε ^ 2 * (d : ℝ)) ^ t * (d : ℝ) ^ t := by dsimp [mean]; ring
  have hvar1 : (1 - ψ ^ 2) * (d : ℝ) ^ t ≤ (1 / (ε ^ 2 * (d : ℝ))) * mean ^ 2 := by
    have hdiv : 1 ≤ ψ ^ 2 * (ε ^ 2 * (d : ℝ)) ^ t / (ε ^ 2 * (d : ℝ)) := by
      rw [le_div_iff₀ (by linarith), one_mul]
      exact (div_mul_cancel₀ _ (sq_pos_of_pos hψ.1).ne').symm.trans_le
        ((mul_le_mul_of_nonneg_right ht (sq_nonneg ψ)).trans_eq (by ring))
    rw [hmean_sq]
    exact ((mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ψ]) (by positivity)).trans
      ((one_mul _).trans_le ((one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right hdiv (by positivity))))).trans_eq (by ring)
  have hvar2 : ψ ^ 2 * ((1 - ε ^ 2) * (d : ℝ) ^ t *
      (((ε ^ 2 * (d : ℝ)) ^ t - 1) / (ε ^ 2 * (d : ℝ) - 1))) ≤
      (2 / (ε ^ 2 * (d : ℝ))) * mean ^ 2 := by
    rw [hmean_sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ε] : 1 - ε ^ 2 ≤ 1) (by positivity))
      (geom_sum_ratio_le hks t)
      (div_nonneg (sub_nonneg.mpr (one_le_pow₀ (n := t) (by linarith))) (by linarith))
      (by positivity)) (sq_nonneg ψ)).trans_eq (by ring)
  have hfin := one_sub_integral_sq_of_leafSpinSum_prob_le (noisyRootLeafBroadcastPMF (Fin d) ε ψ t)
    (noisyLeafBroadcastCondPMF (Fin d) ε ψ t true) (noisyLeafBroadcastCondPMF (Fin d) ε ψ t false)
    (noisyLeafBroadcastCondPMF_not_eq_map_flipConfig (Fin d) ε ψ t true)
    (fun b τ ↦ by cases b <;> simp [noisyRootLeafBroadcastPMF_apply]) (noisyBpBelief ε ψ t)
    (noisyBpBelief_mem_Icc hε_icc hψ_icc t)
    (prob_estimator_eq_root_le_noisyBpBelief (Fin d) hε_icc hψ_icc t)
    (leafSpinSum_prob_nonpos_le_of_chebyshev (r := 3 / (ε ^ 2 * (d : ℝ))) hmean_pos hmean
      (hvar ▸ (add_le_add hvar1 hvar2).trans_eq (by ring)))
  rw [← noisyRootLeafBroadcastMeasure_def] at hfin; exact hfin.trans_eq (by ring)

/-- Clean BP second-moment lower bound: for `ε ∈ (0, 1)`, `ε ^ 2 * d ≥ 2`, and `t : ℕ`,
`1 - ∫ p, (bpBelief ε t p.2) ^ 2 ∂(rootLeafBroadcastMeasure (Fin d) ε t) ≤ 16*(1-ε)/(ε^2*d)`. -/
theorem one_sub_integral_bpBelief_sq_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hks : 2 ≤ ε ^ 2 * (d : ℝ)) (t : ℕ) :
    1 - ∫ p, (bpBelief ε t p.2) ^ 2 ∂(rootLeafBroadcastMeasure (Fin d) ε t) ≤
      16 * (1 - ε) / (ε ^ 2 * (d : ℝ)) := by
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2.le⟩
  have hmean := integral_leafSpinSum_cond_true (Fin d) hε_icc t
  have hvar := variance_leafSpinSum_cond_true (Fin d) hε_icc t (by rw [Fintype.card_fin]; linarith)
  rw [Fintype.card_fin] at hmean hvar
  let mean := (ε * (d : ℝ)) ^ t
  have hmean_pos : 0 < mean := pow_pos (mul_pos hε.1 (Nat.cast_pos.mpr hd)) t
  have hvar_le : variance leafSpinSum (leafBroadcastCondMeasure (Fin d) ε t true) ≤
      (4 * (1 - ε) / (ε ^ 2 * (d : ℝ))) * mean ^ 2 := by
    rw [hvar, show mean ^ 2 = (ε ^ 2 * (d : ℝ)) ^ t * (d : ℝ) ^ t by dsimp [mean]; ring]
    have h1ε : 1 - ε ^ 2 ≤ 2 * (1 - ε) := by
      rw [show 1 - ε ^ 2 = (1 - ε) * (1 + ε) by ring]; nlinarith [hε.2]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h1ε (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ t))
      (geom_sum_ratio_le hks t)
      (div_nonneg (sub_nonneg.mpr (one_le_pow₀ (n := t) (by linarith))) (by linarith))
      (mul_nonneg (by linarith [hε.2]) (by positivity))).trans_eq (by ring)
  have hfin := one_sub_integral_sq_of_leafSpinSum_prob_le (rootLeafBroadcastPMF (Fin d) ε t)
    (leafBroadcastCondPMF (Fin d) ε t true) (leafBroadcastCondPMF (Fin d) ε t false)
    (leafBroadcastCondPMF_false_eq_map_flipConfig (Fin d) ε t)
    (fun b τ ↦ by cases b <;> simp [rootLeafBroadcastPMF_apply]) (bpBelief ε t)
    (bpBelief_mem_Icc hε_icc t) (prob_estimator_eq_root_le_bpBelief (Fin d) hε_icc t)
    (leafSpinSum_prob_nonpos_le_of_chebyshev (r := 4 * (1 - ε) / (ε ^ 2 * (d : ℝ)))
      hmean_pos hmean hvar_le)
  rw [← rootLeafBroadcastMeasure_def] at hfin; exact hfin.trans_eq (by ring)

/-! ### 3. Joint clean-noisy subtree factorization and conditional moments -/

private lemma pmf_bind_map_mk_apply {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (k : α → PMF β) (q : α × β) :
    (p.bind fun a ↦ (k a).map (Prod.mk a)) q = p q.1 * k q.1 q.2 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single q.1]
  · rw [PMF.map_apply, tsum_eq_single q.2] <;> simp +contextual [Prod.ext_iff, eq_comm]
  · intro a _ ha; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero, mul_zero]
    exact fun b _ ↦ by simp [Prod.ext_iff, ha.symm]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private noncomputable def condCleanNoisyPMF (d : ℕ) (ε ψ : ℝ) (r : ℕ) (b : Bool) :
    PMF (LeafVec d r × LeafVec d r) :=
  (leafBroadcastCondPMF (Fin d) ε r b).bind
    fun σ ↦ (noisyLeafChannelPMF (Fin d) ψ r σ).map (Prod.mk σ)

/-- Joint law of clean and noisy leaf configurations conditioned on root spin `true`. -/
noncomputable def condTrueCleanNoisyMeasure (d : ℕ) (ε ψ : ℝ) (r : ℕ) :
    Measure (LeafVec d r × LeafVec d r) := (condCleanNoisyPMF d ε ψ r true).toMeasure

instance instIsProbabilityMeasureCondTrueCleanNoisy (d : ℕ) (ε ψ : ℝ) (r : ℕ) :
    IsProbabilityMeasure (condTrueCleanNoisyMeasure d ε ψ r) := PMF.toMeasure.isProbabilityMeasure _

private noncomputable def childCleanNoisyPMF (d : ℕ) (ε ψ : ℝ) (r : ℕ) :
    PMF (LeafVec d r × LeafVec d r) := (edgeStepPMF ε true).bind (condCleanNoisyPMF d ε ψ r)

/-- Joint law of clean and noisy child-subtree leaf configurations given parent spin `true`. -/
noncomputable def childCleanNoisyMeasure (d : ℕ) (ε ψ : ℝ) (r : ℕ) :
    Measure (LeafVec d r × LeafVec d r) := (childCleanNoisyPMF d ε ψ r).toMeasure

instance instIsProbabilityMeasureChildCleanNoisy (d : ℕ) (ε ψ : ℝ) (r : ℕ) :
    IsProbabilityMeasure (childCleanNoisyMeasure d ε ψ r) := PMF.toMeasure.isProbabilityMeasure _

private lemma integral_edgeStep_bind {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (p : Bool → PMF α) (f : α →
      ℝ) :
    ∫ a, f a ∂((edgeStepPMF ε true).bind p).toMeasure =
      ((1 + ε) / 2) * (∫ a, f a ∂(p true).toMeasure) +
        ((1 - ε) / 2) * (∫ a, f a ∂(p false).toMeasure) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [smul_eq_mul, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    toReal_edgeStepPMF_of_mem_Icc hε, ↓reduceIte, Bool.false_eq_true,
    ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma prob_edgeStep_bind_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (cond : Bool → PMF α) (S : Set α) :
    ((edgeStepPMF ε true).bind cond).toMeasure.real S ≤
      (cond true).toMeasure.real S + (1 - ε) / 2 := by
  classical
  change ((edgeStepPMF ε true).bind cond).toMeasure.real {a | a ∈ S} ≤
    (cond true).toMeasure.real {a | a ∈ S} + (1 - ε) / 2
  rw [probReal_eq_integral_ite, probReal_eq_integral_ite, integral_edgeStep_bind hε,
    ← probReal_eq_integral_ite, ← probReal_eq_integral_ite]
  nlinarith [hε.1, hε.2, measureReal_nonneg (μ := (cond true).toMeasure) (s := {a | a ∈ S}),
    measureReal_le_one (μ := (cond true).toMeasure) (s := {a | a ∈ S}),
    measureReal_le_one (μ := (cond false).toMeasure) (s := {a | a ∈ S})]

private lemma integral_condFalseCleanNoisy (d : ℕ) (ε ψ : ℝ) (r : ℕ)
    (f : LeafVec d r → LeafVec d r → ℝ) :
    ∫ q, f q.1 q.2 ∂(condCleanNoisyPMF d ε ψ r false).toMeasure =
      ∫ q, f (flipConfig q.1) (flipConfig q.2) ∂(condTrueCleanNoisyMeasure d ε ψ r) := by
  have hmap : (condCleanNoisyPMF d ε ψ r true).map (fun q ↦ (flipConfig q.1, flipConfig q.2)) =
      condCleanNoisyPMF d ε ψ r false := by
    ext ⟨σ, τ⟩; rw [PMF.map_apply, tsum_eq_single (flipConfig σ, flipConfig τ)]
    · simp only [flipConfig_flipConfig, ↓reduceIte, condCleanNoisyPMF, pmf_bind_map_mk_apply]
      have hs := congrFun (congrArg DFunLike.coe
        (leafBroadcastCondPMF_false_eq_map_flipConfig (Fin d) ε r)) σ
      have ht := congrFun (congrArg DFunLike.coe
        (noisyLeafChannelPMF_flipConfig (Fin d) ψ r (flipConfig σ))) τ
      rw [PMF.map_apply, tsum_eq_single (flipConfig σ)] at hs
      · rw [PMF.map_apply, tsum_eq_single (flipConfig τ)] at ht
        · simp only [flipConfig_flipConfig, ↓reduceIte] at hs ht; rw [← hs, ← ht]
        · exact fun y hy ↦ by
            split_ifs with h <;> [exact absurd (by rw [h, flipConfig_flipConfig]) hy; rfl]
      · exact fun y hy ↦ by
          split_ifs with h <;> [exact absurd (by rw [h, flipConfig_flipConfig]) hy; rfl]
    · exact fun ⟨q1, q2⟩ hne ↦ by
        split_ifs with hEq
        · simp only [Prod.mk.injEq] at hEq
          exact absurd (Prod.ext (by rw [hEq.1, flipConfig_flipConfig])
            (by rw [hEq.2, flipConfig_flipConfig])) hne
        · rfl
  rw [← hmap]
  exact (integral_pushforward_pmf_local (condCleanNoisyPMF d ε ψ r true)
    (fun q ↦ (flipConfig q.1, flipConfig q.2)) (measurable_of_finite _) (fun q ↦ f q.1 q.2)).symm

lemma integral_jointCleanNoisy_decompose (d : ℕ) (ε ψ : ℝ) (r : ℕ)
    (f : LeafVec d r → LeafVec d r → ℝ) :
    ∫ q, f q.2.1 q.2.2 ∂(jointCleanNoisyBroadcastMeasure (Fin d) ε ψ r) =
      (1 / 2 : ℝ) * (∫ q, f q.1 q.2 ∂(condTrueCleanNoisyMeasure d ε ψ r)) +
        (1 / 2 : ℝ) * (∫ q, f (flipConfig q.1) (flipConfig q.2)
          ∂(condTrueCleanNoisyMeasure d ε ψ r)) := by
  classical
  have hjoint (b : Bool) (q : LeafVec d r × LeafVec d r) :
      jointCleanNoisyBroadcastPMF (Fin d) ε ψ r (b, q) =
        (1 / 2 : ℝ≥0∞) * condCleanNoisyPMF d ε ψ r b q := by
    rcases q with ⟨σ, τ⟩; rw [jointCleanNoisyBroadcastPMF_def, PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single (b, σ)]
    · rw [PMF.map_apply, tsum_eq_single τ]
      · simp only [↓reduceIte, condCleanNoisyPMF, pmf_bind_map_mk_apply,
        rootLeafBroadcastPMF_apply, mul_assoc]
      · exact fun s hs ↦ by split_ifs with h <;> [exact absurd (by cases h; rfl) hs; rfl]
    · intro p _ hp; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero, mul_zero]
      exact fun s _ ↦ by split_ifs with h <;> [exact absurd (by cases h; rfl) hp; rfl]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [← integral_condFalseCleanNoisy, jointCleanNoisyBroadcastMeasure_def,
    condTrueCleanNoisyMeasure,
    PMF.integral_eq_sum, PMF.integral_eq_sum, PMF.integral_eq_sum, Fintype.sum_prod_type,
      Fintype.sum_bool]
  simp_rw [smul_eq_mul, hjoint, ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num,
    mul_assoc, ← Finset.mul_sum]

lemma integral_jointCleanNoisy_of_flip_invariant (d : ℕ) (ε ψ : ℝ) (r : ℕ)
    {f : LeafVec d r → LeafVec d r → ℝ} (hf : ∀ σ τ, f (flipConfig σ) (flipConfig τ) = f σ τ) :
    ∫ q, f q.2.1 q.2.2 ∂(jointCleanNoisyBroadcastMeasure (Fin d) ε ψ r) =
      ∫ q, f q.1 q.2 ∂(condTrueCleanNoisyMeasure d ε ψ r) := by
  rw [integral_jointCleanNoisy_decompose]; simp_rw [hf]; ring

private lemma integral_childCleanNoisy_decompose (d : ℕ) (ε ψ : ℝ) (r : ℕ)
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (f : LeafVec d r → LeafVec d r → ℝ) :
    ∫ q, f q.1 q.2 ∂(childCleanNoisyMeasure d ε ψ r) =
      ((1 + ε) / 2) * (∫ q, f q.1 q.2 ∂(condTrueCleanNoisyMeasure d ε ψ r)) +
        ((1 - ε) / 2) * (∫ q, f (flipConfig q.1) (flipConfig q.2)
          ∂(condTrueCleanNoisyMeasure d ε ψ r)) := by
  rw [childCleanNoisyMeasure, childCleanNoisyPMF, integral_edgeStep_bind hε,
    ← integral_condFalseCleanNoisy]; rfl

private lemma integral_childCleanNoisy_of_flip_invariant (d : ℕ) (ε ψ : ℝ) (r : ℕ)
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) {f : LeafVec d r → LeafVec d r → ℝ}
    (hf : ∀ σ τ, f (flipConfig σ) (flipConfig τ) = f σ τ) :
    ∫ q, f q.1 q.2 ∂(childCleanNoisyMeasure d ε ψ r) =
      ∫ q, f q.1 q.2 ∂(condTrueCleanNoisyMeasure d ε ψ r) := by
  rw [integral_childCleanNoisy_decompose d ε ψ r hε]; simp_rw [hf]; ring

private lemma integral_childCleanNoisy_of_flip_neg (d : ℕ) (ε ψ : ℝ) (r : ℕ)
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) {f : LeafVec d r → LeafVec d r → ℝ}
    (hf : ∀ σ τ, f (flipConfig σ) (flipConfig τ) = -f σ τ) :
    ∫ q, f q.1 q.2 ∂(childCleanNoisyMeasure d ε ψ r) =
      ε * ∫ q, f q.1 q.2 ∂(condTrueCleanNoisyMeasure d ε ψ r) := by
  rw [integral_childCleanNoisy_decompose d ε ψ r hε]; simp_rw [hf, integral_neg]; ring

lemma integral_prod_children_condTrueCleanNoisy (d : ℕ) (ε ψ : ℝ) (r : ℕ)
    (g : Fin d → LeafVec d r → LeafVec d r → ℝ) :
    ∫ q, (∏ i : Fin d, g i (childLeafSlice q.1 i) (childLeafSlice q.2 i))
        ∂(condTrueCleanNoisyMeasure d ε ψ (r + 1)) =
      ∏ i : Fin d, ∫ q, g i q.1 q.2 ∂(childCleanNoisyMeasure d ε ψ r) := by
  let E : LeafVec d (r + 1) × LeafVec d (r + 1) ≃ (Fin d → LeafVec d r × LeafVec d r) :=
    { toFun := fun q i ↦ (childLeafSlice q.1 i, childLeafSlice q.2 i)
      invFun := fun g ↦ ((leafConsEquiv (Fin d) Bool r).symm (fun i ↦ (g i).1),
        (leafConsEquiv (Fin d) Bool r).symm (fun i ↦ (g i).2))
      left_inv := fun ⟨σ, τ⟩ ↦ Prod.ext
        ((leafConsEquiv (Fin d) Bool r).left_inv σ) ((leafConsEquiv (Fin d) Bool r).left_inv τ)
      right_inv := fun _ ↦ funext fun _ ↦ Prod.ext rfl rfl }
  have hmap : (condCleanNoisyPMF d ε ψ (r + 1) true).map E =
      PMF.pi (fun _ : Fin d ↦ childCleanNoisyPMF d ε ψ r) := by
    ext f; rw [PMF.map_apply, tsum_eq_single (E.symm f)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, condCleanNoisyPMF, pmf_bind_map_mk_apply,
      PMF.pi_apply]
      have hs : leafBroadcastCondPMF (Fin d) ε (r + 1) true (E.symm f).1 =
          ∏ i : Fin d, ((edgeStepPMF ε true).bind (leafBroadcastCondPMF (Fin d) ε r)) (f i).1 := by
        change leafBroadcastCondPMF (Fin d) ε (r + 1) true
            ((leafConsEquiv (Fin d) Bool r).symm fun i ↦ (f i).1) = _
        rw [leafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_apply, tsum_eq_single (fun i ↦ (f i).1)]
        · simp
        · exact fun h hh ↦ by simp [show ((leafConsEquiv (Fin d) Bool r).symm fun i ↦ (f i).1) ≠
            (leafConsEquiv (Fin d) Bool r).symm h from fun hEq ↦
              hh ((leafConsEquiv (Fin d) Bool r).symm.injective hEq).symm]
      have ht : noisyLeafChannelPMF (Fin d) ψ (r + 1) (E.symm f).1 (E.symm f).2 =
          ∏ i : Fin d, noisyLeafChannelPMF (Fin d) ψ r (f i).1 (f i).2 := by
        simp only [E, noisyLeafChannelPMF_def, PMF.pi_apply]
        rw [← (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Fin d)).prod_comp, Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
          simp [Fin.consEquiv]
      have hch (i : Fin d) :
          ((edgeStepPMF ε true).bind (leafBroadcastCondPMF (Fin d) ε r)) (f i).1 *
            noisyLeafChannelPMF (Fin d) ψ r (f i).1 (f i).2 = childCleanNoisyPMF d ε ψ r (f i) := by
        simp_rw [childCleanNoisyPMF, PMF.bind_apply, tsum_fintype, condCleanNoisyPMF,
          pmf_bind_map_mk_apply, ← mul_assoc, ← Finset.sum_mul]
      rw [hs, ht, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ hch i
    · exact fun q hq ↦ by simp [show f ≠ E q from
        fun hEq ↦ hq (E.injective (hEq.symm.trans (E.apply_symm_apply f).symm))]
  have hpush := integral_pushforward_pmf_local (condCleanNoisyPMF d ε ψ (r + 1) true) E
    (measurable_of_finite E) (fun w ↦ ∏ i : Fin d, g i (w i).1 (w i).2)
  rw [condTrueCleanNoisyMeasure]; change ∫ q, (∏ i : Fin d, g i (E q i).1 (E q i).2) ∂_ = _
  rw [hpush, hmap, integral_prod_pi_pmf (g := fun i (p : LeafVec d r × LeafVec d r) ↦ g i p.1 p.2)]
  simp [childCleanNoisyMeasure]

lemma integral_fst_condTrueCleanNoisy (d : ℕ) (ε ψ : ℝ) (r : ℕ) (f : LeafVec d r → ℝ) :
    ∫ q, f q.1 ∂(condTrueCleanNoisyMeasure d ε ψ r) =
      ∫ σ, f σ ∂(leafBroadcastCondMeasure (Fin d) ε r true) := by
  rw [condTrueCleanNoisyMeasure, leafBroadcastCondMeasure_def,
    integral_pushforward_pmf_local _ Prod.fst measurable_fst]
  congr 2; rw [condCleanNoisyPMF, PMF.map_bind]
  conv_lhs => arg 2; ext σ; rw [PMF.map_comp]; exact PMF.map_const _ σ
  exact PMF.bind_pure _

lemma integral_snd_condTrueCleanNoisy (d : ℕ) (ε ψ : ℝ) (r : ℕ) (f : LeafVec d r → ℝ) :
    ∫ q, f q.2 ∂(condTrueCleanNoisyMeasure d ε ψ r) =
      ∫ τ, f τ ∂(noisyLeafBroadcastCondMeasure (Fin d) ε ψ r true) := by
  rw [condTrueCleanNoisyMeasure, noisyLeafBroadcastCondMeasure_def,
    integral_pushforward_pmf_local _ Prod.snd measurable_snd]
  congr 2; rw [condCleanNoisyPMF, noisyLeafBroadcastCondPMF_def, PMF.map_bind]
  congr 1; ext σ : 1; rw [PMF.map_comp]; exact PMF.map_id _

private lemma integral_snd_jointCleanNoisy (d : ℕ) (ε ψ : ℝ) (r : ℕ) (f : LeafVec d r → ℝ) :
    ∫ q, f q.2.2 ∂(jointCleanNoisyBroadcastMeasure (Fin d) ε ψ r) =
      ∫ p, f p.2 ∂(noisyRootLeafBroadcastMeasure (Fin d) ε ψ r) := by
  rw [jointCleanNoisyBroadcastMeasure_def, noisyRootLeafBroadcastMeasure_def]
  refine (integral_pushforward_pmf_local (jointCleanNoisyBroadcastPMF (Fin d) ε ψ r)
    (fun q ↦ (q.1, q.2.2)) (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    (fun p ↦ f p.2)).trans ?_
  have h2 : (jointCleanNoisyBroadcastPMF (Fin d) ε ψ r).map (fun q ↦ (q.1, q.2.2)) =
      noisyRootLeafBroadcastPMF (Fin d) ε ψ r := by
    rw [jointCleanNoisyBroadcastPMF_def, noisyRootLeafBroadcastPMF_def, PMF.map_bind]
    congr 1 with p; rw [PMF.map_comp]; rfl
  exact h2 ▸ rfl

/-- Expected squared difference between clean and noisy BP root beliefs at depth `k`. -/
noncomputable def cleanNoisyL2Sq (d : ℕ) (ε ψ : ℝ) (k : ℕ) : ℝ :=
  ∫ q, (bpBelief ε k q.2.1 - noisyBpBelief ε ψ k q.2.2) ^ 2
    ∂(jointCleanNoisyBroadcastMeasure (Fin d) ε ψ k)

theorem cleanNoisyL2Sq_def (d : ℕ) (ε ψ : ℝ) (k : ℕ) :
    cleanNoisyL2Sq d ε ψ k =
      ∫ q, (bpBelief ε k q.2.1 - noisyBpBelief ε ψ k q.2.2) ^ 2
        ∂(jointCleanNoisyBroadcastMeasure (Fin d) ε ψ k) := by rfl

/-- Second-moment defect `1 - E[noisyBpBelief^2]` of noisy BP at depth `k`. -/
noncomputable def noisyBeliefDefect (d : ℕ) (ε ψ : ℝ) (k : ℕ) : ℝ :=
  1 - ∫ p, (noisyBpBelief ε ψ k p.2) ^ 2 ∂(noisyRootLeafBroadcastMeasure (Fin d) ε ψ k)

theorem noisyBeliefDefect_def (d : ℕ) (ε ψ : ℝ) (k : ℕ) :
    noisyBeliefDefect d ε ψ k =
      1 - ∫ p, (noisyBpBelief ε ψ k p.2) ^ 2
        ∂(noisyRootLeafBroadcastMeasure (Fin d) ε ψ k) := by rfl

/-- Expected `L¹` difference between clean and noisy BP root beliefs at depth `k`. -/
noncomputable def cleanNoisyL1 (d : ℕ) (ε ψ : ℝ) (k : ℕ) : ℝ :=
  ∫ q, |bpBelief ε k q.2.1 - noisyBpBelief ε ψ k q.2.2|
    ∂(jointCleanNoisyBroadcastMeasure (Fin d) ε ψ k)

theorem cleanNoisyL1_def (d : ℕ) (ε ψ : ℝ) (k : ℕ) :
    cleanNoisyL1 d ε ψ k =
      ∫ q, |bpBelief ε k q.2.1 - noisyBpBelief ε ψ k q.2.2|
        ∂(jointCleanNoisyBroadcastMeasure (Fin d) ε ψ k) := by rfl

lemma cleanNoisyL2Sq_nonneg (d : ℕ) (ε ψ : ℝ) (k : ℕ) : 0 ≤ cleanNoisyL2Sq d ε ψ k :=
  integral_nonneg fun _ ↦ sq_nonneg _

lemma cleanNoisyL1_nonneg (d : ℕ) (ε ψ : ℝ) (k : ℕ) : 0 ≤ cleanNoisyL1 d ε ψ k :=
  integral_nonneg fun _ ↦ abs_nonneg _

lemma noisyBeliefDefect_nonneg {d : ℕ} {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) : 0 ≤ noisyBeliefDefect d ε ψ k := by
  have h1 : ∫ p, (noisyBpBelief ε ψ k p.2) ^ 2 ∂(noisyRootLeafBroadcastMeasure (Fin d) ε ψ k) ≤ 1 :=
    (integral_mono .of_finite (integrable_const (1 : ℝ)) fun p ↦ by
      have hb := noisyBpBelief_mem_Icc hε hψ k p.2; nlinarith [hb.1, hb.2]).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  dsimp [noisyBeliefDefect]; linarith

lemma noisyBeliefDefect_le_one (d : ℕ) (ε ψ : ℝ) (k : ℕ) : noisyBeliefDefect d ε ψ k ≤ 1 := by
  dsimp [noisyBeliefDefect]; linarith [integral_nonneg
    (μ := noisyRootLeafBroadcastMeasure (Fin d) ε ψ k) fun p ↦ sq_nonneg (noisyBpBelief ε ψ k p.2)]

lemma cleanNoisyL2Sq_le_noisyBeliefDefect {d : ℕ} {ε ψ : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    cleanNoisyL2Sq d ε ψ k ≤ noisyBeliefDefect d ε ψ k := by
  rw [cleanNoisyL2Sq, integral_sub_noisyBpBelief_sq (Fin d) hε hψ k, noisyBeliefDefect]
  have h1 : ∫ p, (bpBelief ε k p.2) ^ 2 ∂(rootLeafBroadcastMeasure (Fin d) ε k) ≤ 1 :=
    (integral_mono .of_finite (integrable_const (1 : ℝ)) fun p ↦ by
      have hb := bpBelief_mem_Icc hε k p.2; nlinarith [hb.1, hb.2]).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  linarith

lemma cleanNoisyL1_sq_le_cleanNoisyL2Sq (d : ℕ) (ε ψ : ℝ) (k : ℕ) :
    (cleanNoisyL1 d ε ψ k) ^ 2 ≤ cleanNoisyL2Sq d ε ψ k := by
  let μ := jointCleanNoisyBroadcastMeasure (Fin d) ε ψ k
  let f : Bool × LeafVec d k × LeafVec d k → ℝ :=
    fun q ↦ |bpBelief ε k q.2.1 - noisyBpBelief ε ψ k q.2.2|
  have hnn : 0 ≤ ∫ q, (f q - cleanNoisyL1 d ε ψ k) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : (fun q ↦ (f q - cleanNoisyL1 d ε ψ k) ^ 2) = fun q ↦
      (bpBelief ε k q.2.1 - noisyBpBelief ε ψ k q.2.2) ^ 2 -
        2 * cleanNoisyL1 d ε ψ k * f q + (cleanNoisyL1 d ε ψ k) ^ 2 := by
    ext q; dsimp [f]; rw [sub_sq, sq_abs]; ring
  rw [hsq, integral_add .of_finite (integrable_const _), integral_sub .of_finite .of_finite,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  change 0 ≤ cleanNoisyL2Sq d ε ψ k - 2 * cleanNoisyL1 d ε ψ k * cleanNoisyL1 d ε ψ k +
    (cleanNoisyL1 d ε ψ k) ^ 2 at hnn; linarith

private lemma child_cleanNoisyL2Sq {d : ℕ} {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ∫ q, (bpBelief ε k q.1 - noisyBpBelief ε ψ k q.2) ^ 2 ∂(childCleanNoisyMeasure d ε ψ k) =
      cleanNoisyL2Sq d ε ψ k := by
  rw [integral_childCleanNoisy_of_flip_invariant d ε ψ k hε
      (f := fun σ τ ↦ (bpBelief ε k σ - noisyBpBelief ε ψ k τ) ^ 2)
      (fun _ _ ↦ by rw [bpBelief_flipConfig, noisyBpBelief_flipConfig]; ring),
    ← integral_jointCleanNoisy_of_flip_invariant d ε ψ k
      (f := fun σ τ ↦ (bpBelief ε k σ - noisyBpBelief ε ψ k τ) ^ 2)
      (fun _ _ ↦ by rw [bpBelief_flipConfig, noisyBpBelief_flipConfig]; ring)]; rfl

lemma child_cleanNoisyL1 {d : ℕ} {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ∫ q, |bpBelief ε k q.1 - noisyBpBelief ε ψ k q.2| ∂(childCleanNoisyMeasure d ε ψ k) =
      cleanNoisyL1 d ε ψ k := by
  rw [integral_childCleanNoisy_of_flip_invariant d ε ψ k hε
      (f := fun σ τ ↦ |bpBelief ε k σ - noisyBpBelief ε ψ k τ|)
      (fun _ _ ↦ by
        rw [bpBelief_flipConfig, noisyBpBelief_flipConfig, sub_neg_eq_add, neg_add_eq_sub,
          abs_sub_comm]),
    ← integral_jointCleanNoisy_of_flip_invariant d ε ψ k
      (f := fun σ τ ↦ |bpBelief ε k σ - noisyBpBelief ε ψ k τ|)
      (fun _ _ ↦ by
        rw [bpBelief_flipConfig, noisyBpBelief_flipConfig, sub_neg_eq_add, neg_add_eq_sub,
          abs_sub_comm])]
  rfl

private lemma child_expect_bpBelief_eq {d : ℕ} {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ∫ q, bpBelief ε k q.1 ∂(childCleanNoisyMeasure d ε ψ k) =
      ε * ∫ p, (bpBelief ε k p.2) ^ 2 ∂(rootLeafBroadcastMeasure (Fin d) ε k) := by
  rw [integral_childCleanNoisy_of_flip_neg d ε ψ k hε (f := fun σ _ ↦ bpBelief ε k σ)
      (fun _ _ ↦ bpBelief_flipConfig _ _ _),
    integral_fst_condTrueCleanNoisy, integral_bpBelief_cond_true_eq_sq (Fin d) hε k]

private lemma child_expect_bpBelief_sq {d : ℕ} {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ∫ q, (bpBelief ε k q.1) ^ 2 ∂(childCleanNoisyMeasure d ε ψ k) =
      ∫ p, (bpBelief ε k p.2) ^ 2 ∂(rootLeafBroadcastMeasure (Fin d) ε k) := by
  rw [integral_childCleanNoisy_of_flip_invariant d ε ψ k hε
      (f := fun σ _ ↦ (bpBelief ε k σ) ^ 2) (fun _ _ ↦ by rw [bpBelief_flipConfig, neg_sq]),
    integral_fst_condTrueCleanNoisy (f := fun σ ↦ (bpBelief ε k σ) ^ 2),
    ← integral_rootLeafBroadcastMeasure_of_flip_invariant d ε k
      (fun _ ↦ by rw [bpBelief_flipConfig, neg_sq])]

private lemma child_expect_noisyBpBelief_eq {d : ℕ} {ε ψ : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ∫ q, noisyBpBelief ε ψ k q.2 ∂(childCleanNoisyMeasure d ε ψ k) =
      ε * ∫ p, (noisyBpBelief ε ψ k p.2) ^ 2 ∂(noisyRootLeafBroadcastMeasure (Fin d) ε ψ k) := by
  rw [integral_childCleanNoisy_of_flip_neg d ε ψ k hε (f := fun _ τ ↦ noisyBpBelief ε ψ k τ)
      (fun _ _ ↦ noisyBpBelief_flipConfig _ _ _ _),
    integral_snd_condTrueCleanNoisy, integral_noisyBpBelief_cond_true_eq_sq (Fin d) hε hψ k]

private lemma child_expect_noisyBpBelief_sq {d : ℕ} {ε ψ : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ)
  :
    ∫ q, (noisyBpBelief ε ψ k q.2) ^ 2 ∂(childCleanNoisyMeasure d ε ψ k) =
      ∫ p, (noisyBpBelief ε ψ k p.2) ^ 2 ∂(noisyRootLeafBroadcastMeasure (Fin d) ε ψ k) := by
  rw [integral_childCleanNoisy_of_flip_invariant d ε ψ k hε
      (f := fun _ τ ↦ (noisyBpBelief ε ψ k τ) ^ 2) (fun _ _ ↦ by rw [noisyBpBelief_flipConfig,
        neg_sq]),
    ← integral_jointCleanNoisy_of_flip_invariant d ε ψ k
      (f := fun _ τ ↦ (noisyBpBelief ε ψ k τ) ^ 2) (fun _ _ ↦ by rw [noisyBpBelief_flipConfig,
        neg_sq]),
    integral_snd_jointCleanNoisy (f := fun τ ↦ (noisyBpBelief ε ψ k τ) ^ 2)]

private lemma child_expect_bpBelief_sq_sub_noisy_sq {d : ℕ} {ε ψ : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ∫ q, ((bpBelief ε k q.1) ^ 2 - (noisyBpBelief ε ψ k q.2) ^ 2)
        ∂(childCleanNoisyMeasure d ε ψ k) = cleanNoisyL2Sq d ε ψ k := by
  rw [integral_sub .of_finite .of_finite, child_expect_bpBelief_sq hε k,
    child_expect_noisyBpBelief_sq hε k, cleanNoisyL2Sq,
    integral_sub_noisyBpBelief_sq (Fin d) hε hψ k]

lemma prob_childCleanNoisy_le {d : ℕ} {ε ψ : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) (P : LeafVec d k × LeafVec d k → Prop) :
    (childCleanNoisyMeasure d ε ψ k).real {q | P q} ≤
      (condTrueCleanNoisyMeasure d ε ψ k).real {q | P q} + (1 - ε) / 2 :=
  prob_edgeStep_bind_le hε (condCleanNoisyPMF d ε ψ k) {q | P q}

lemma integral_bpBelief_mul_eq_noisyBpBelief_mul {d : ℕ} {ε ψ : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) (f : LeafVec d k → ℝ) :
    ∫ q, bpBelief ε k q.2.1 * f q.2.2 ∂(jointCleanNoisyBroadcastMeasure (Fin d) ε ψ k) =
      ∫ q, noisyBpBelief ε ψ k q.2.2 * f q.2.2
        ∂(jointCleanNoisyBroadcastMeasure (Fin d) ε ψ k) := by
  let μ := jointCleanNoisyBroadcastMeasure (Fin d) ε ψ k
  let m : MeasurableSpace (Bool × LeafVec d k × LeafVec d k) :=
    MeasurableSpace.comap (fun q ↦ q.2.2) inferInstance
  have hm : m ≤ Prod.instMeasurableSpace := by
    rintro _ ⟨T, _, rfl⟩
    exact (measurable_snd.comp measurable_snd) (MeasurableSet.of_discrete (s := T))
  have hg : StronglyMeasurable[m] (fun q : Bool × LeafVec d k × LeafVec d k ↦ f q.2.2) :=
    ((measurable_of_finite f).comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hpull : μ[fun q ↦ bpBelief ε k q.2.1 * f q.2.2 | m] =ᵐ[μ]
      fun q ↦ noisyBpBelief ε ψ k q.2.2 * f q.2.2 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_right (f := fun q ↦ bpBelief ε k q.2.1)
      (g := fun q ↦ f q.2.2) (m := m) hg .of_finite .of_finite,
      condExp_bpBelief_eq_noisyBpBelief (Fin d) hε hψ k] with q h1 h2
    change μ[(fun q ↦ bpBelief ε k q.2.1) * fun q ↦ f q.2.2 | m] q = _; rw [h1, Pi.mul_apply, h2]
  rw [← integral_condExp (μ := μ) hm]; exact integral_congr_ae hpull

/-! ### 4. Small-`ε` regime (`0 < ε ≤ 1 / 8`): `L^2` telescoping contraction -/

private lemma abs_mul_lt_one {ε x : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |ε * x| < 1 :=
  abs_lt.mpr ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩

private lemma exp_nat_le_three_pow (n : ℕ) : Real.exp (n : ℝ) ≤ (3 : ℝ) ^ n := by
  simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n

private lemma three_pow_neg_le_exp_neg (n : ℕ) : (3 : ℝ) ^ (-(n : ℤ)) ≤ Real.exp (-(n : ℝ)) := by
  rw [zpow_neg, zpow_natCast, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (exp_nat_le_three_pow n)

private lemma prod_ratio_nonneg {ι : Type*} [Fintype ι] {ε : ℝ} {x : ι → ℝ}
    (hx : ∀ i, |ε * x i| < 1) : 0 ≤ ∏ i : ι, (1 - ε * x i) / (1 + ε * x i) :=
  Finset.prod_nonneg fun i _ ↦ div_nonneg (by linarith [(abs_lt.mp (hx i)).2])
    (by linarith [(abs_lt.mp (hx i)).1])

private lemma one_sub_bpStep_le_prod_bpSqrtRatio {d : ℕ} {ε : ℝ} {x : Fin d → ℝ}
    (hx : ∀ i, |ε * x i| < 1) : 1 - bpStep ε x ≤ ∏ i : Fin d, bpSqrtRatio ε (x i) := by
  rw [bpStep_eq_two_div_one_add_prod_sub_one hx, prod_bpSqrtRatio_eq_sqrt_prod Finset.univ ε
    (fun i _ ↦ (abs_lt.mp (hx i)).1) (fun i _ ↦ (abs_lt.mp (hx i)).2.le)]
  let R := ∏ i : Fin d, (1 - ε * x i) / (1 + ε * x i); have hR0 : 0 ≤ R := prod_ratio_nonneg hx
  rw [show 1 - (2 / (1 + R) - 1) = 2 * R / (1 + R) by
    field_simp [(by linarith : 0 < 1 + R).ne']; ring, div_le_iff₀ (by linarith)]
  calc 2 * R = Real.sqrt R * (2 * Real.sqrt R) := by rw [mul_left_comm, Real.mul_self_sqrt hR0]
    _ ≤ Real.sqrt R * (1 + R) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (1 - Real.sqrt R), Real.mul_self_sqrt hR0]) (Real.sqrt_nonneg _)

private lemma pow_sub_pow_le_of_le {M c : ℝ} (hc₀ : 0 ≤ c) (hcM : c ≤ M) : ∀ n : ℕ,
    M ^ n - c ^ n ≤ (n : ℝ) * M ^ (n - 1) * (M - c)
  | 0 => by simp | 1 => by simp
  | m + 2 => by
    have ih := pow_sub_pow_le_of_le hc₀ hcM (m + 1); rw [Nat.add_sub_cancel] at ih
    have h1 : M * (M ^ (m + 1) - c ^ (m + 1)) ≤ ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * (M - c) :=
      (mul_le_mul_of_nonneg_left ih (hc₀.trans hcM)).trans_eq (by rw [pow_succ]; ring)
    have h2 : (M - c) * c ^ (m + 1) ≤ M ^ (m + 1) * (M - c) := (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₀ hcM _) (sub_nonneg.mpr hcM))
    rw [show m + 2 - 1 = m + 1 from rfl, show M ^ (m + 2) - c ^ (m + 2) =
      M * (M ^ (m + 1) - c ^ (m + 1)) + (M - c) * c ^ (m + 1) by ring]
    push_cast at h1 ⊢; linarith

private lemma abs_pow_add_sub_pow_sub_le {M δ : ℝ} (hM : 0 ≤ M) (hδ : |δ| ≤ M) : ∀ k : ℕ,
    |(M + δ) ^ k - (M - δ) ^ k| ≤ 2 * (k : ℝ) * (M + |δ|) ^ (k - 1) * |δ|
  | 0 => by simp
  | m + 1 => by
    have ih := abs_pow_add_sub_pow_sub_le hM hδ m
    let R := M + |δ|; have hR : 0 ≤ R := add_nonneg hM (abs_nonneg _)
    have hpos1 : 0 ≤ M + δ := by linarith [(abs_le.mp hδ).1]
    have hpos2 : 0 ≤ M - δ := by linarith [(abs_le.mp hδ).2]
    have ha1 : |(M + δ) * ((M + δ) ^ m - (M - δ) ^ m)| ≤ 2 * (m : ℝ) * R ^ m * |δ| := by
      cases m with | zero => simp | succ k =>
        rw [Nat.add_sub_cancel] at ih; rw [abs_mul, abs_of_nonneg hpos1]
        exact (mul_le_mul (by dsimp [R]; linarith [le_abs_self δ]) ih (abs_nonneg _) hR).trans_eq
          (by rw [pow_succ']; push_cast; ring)
    have ha2 : |2 * δ * (M - δ) ^ m| ≤ 2 * R ^ m * |δ| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (pow_nonneg hpos2 m)]
      nlinarith [pow_le_pow_left₀ hpos2 (by dsimp [R]; linarith [neg_le_abs δ] : M - δ ≤ R) m,
        abs_nonneg δ]
    rw [show (M + δ) ^ (m + 1) - (M - δ) ^ (m + 1) =
      (M + δ) * ((M + δ) ^ m - (M - δ) ^ m) + 2 * δ * (M - δ) ^ m by ring, Nat.add_sub_cancel]
    push_cast; exact (abs_add_le _ _).trans (by linarith)

private lemma abs_pow_add_sub_add_sub_two_mul_le {M δ : ℝ} (hM : 0 ≤ M) (hδ : |δ| ≤ M) :
    ∀ n : ℕ, |(M + δ) ^ n + (M - δ) ^ n - 2 * M ^ n| ≤
      (n : ℝ) * ((n : ℝ) - 1) * (M + |δ|) ^ (n - 2) * δ ^ 2
  | 0 => by simp; norm_num | 1 => by rw [pow_one, pow_one, pow_one]; ring_nf; simp
  | n + 2 => by
    have ih := abs_pow_add_sub_add_sub_two_mul_le hM hδ (n + 1)
    let R := M + |δ|; have hR : 0 ≤ R := add_nonneg hM (abs_nonneg _)
    have ht1 : |M * ((M + δ) ^ (n + 1) + (M - δ) ^ (n + 1) - 2 * M ^ (n + 1))| ≤
        ((n : ℝ) + 1) * (n : ℝ) * R ^ n * δ ^ 2 := by
      cases n with
      | zero => simp only [zero_add, pow_one, Nat.cast_zero, mul_zero, zero_mul]; ring_nf; simp
      | succ m =>
        rw [show m + 1 + 1 - 2 = m from rfl] at ih; rw [abs_mul, abs_of_nonneg hM]
        exact (mul_le_mul (by dsimp [R]; linarith [abs_nonneg δ]) ih (abs_nonneg _) hR).trans_eq
          (by rw [pow_succ']; push_cast; ring)
    have ht2 : |δ * ((M + δ) ^ (n + 1) - (M - δ) ^ (n + 1))| ≤
        2 * ((n : ℝ) + 1) * R ^ n * δ ^ 2 := by
      have h2 := abs_pow_add_sub_pow_sub_le hM hδ (n + 1); rw [Nat.add_sub_cancel] at h2
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq
        (by push_cast; ring_nf; rw [sq_abs]; ring)
    rw [show (M + δ) ^ (n + 2) + (M - δ) ^ (n + 2) - 2 * M ^ (n + 2) =
      M * ((M + δ) ^ (n + 1) + (M - δ) ^ (n + 1) - 2 * M ^ (n + 1)) +
        δ * ((M + δ) ^ (n + 1) - (M - δ) ^ (n + 1)) by ring, show n + 2 - 2 = n from rfl]
    push_cast; exact (abs_add_le _ _).trans (by linarith)

private lemma abs_bpSqrtRatio_sub_quadratic_le {ε u v : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 8)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    |(bpSqrtRatio ε u - bpSqrtRatio ε v) -
        (-ε * (u - v) + (ε ^ 2 / 2) * (u ^ 2 - v ^ 2))| ≤ 3 * ε ^ 3 * |u - v| := by
  let g : ℝ → ℝ := fun x ↦ bpSqrtRatio ε x - (1 - ε * x + ε ^ 2 * x ^ 2 / 2)
  let g' : ℝ → ℝ := fun x ↦
    -ε / (Real.sqrt ((1 - ε * x) / (1 + ε * x)) * (1 + ε * x) ^ 2) + ε * (1 - ε * x)
  have hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt g (g' x) (Set.Icc (-1 : ℝ) 1) x := by
    intro x hx
    have ht : |ε * x| ≤ 1 / 8 := by rw [abs_mul, abs_of_nonneg hε₀]; nlinarith [abs_le.mpr hx]
    have hd1 := hasDerivAt_bpSqrtRatio (ε := ε) (x := x)
      (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2])
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - ε * y) (-ε) x := by
      simpa using ((hasDerivAt_id x).const_mul ε).const_sub (1 : ℝ)
    have hsq : HasDerivAt (fun y : ℝ ↦ ε ^ 2 * y ^ 2 / 2) (ε ^ 2 * x) x := by
      simpa using (((hasDerivAt_pow 2 x).const_mul (ε ^ 2)).div_const 2).congr_deriv (by ring)
    exact (hd1.sub (hlin.add hsq)).hasDerivWithinAt.congr_deriv (by dsimp [g']; ring)
  have hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g' x‖ ≤ 3 * ε ^ 3 := by
    intro x hx; let t := ε * x
    have ht : |t| ≤ 1 / 8 := by rw [abs_mul, abs_of_nonneg hε₀]; nlinarith [abs_le.mpr hx]
    obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
    have h1m : 0 < 1 - t := by linarith
    have h1p : 0 < 1 + t := by linarith
    let D := Real.sqrt ((1 - t) / (1 + t)) * (1 + t) ^ 2
    have hD_pos : 0 < D := mul_pos (Real.sqrt_pos.mpr (div_pos h1m h1p)) (sq_pos_of_pos h1p)
    have hD_eq : D = Real.sqrt ((1 - t) * (1 + t) ^ 3) := by
      dsimp [D]; rw [show (1 + t) ^ 2 = Real.sqrt ((1 + t) ^ 4) from
        (Real.sqrt_sq (sq_nonneg (1 + t))).symm.trans (by ring_nf),
        ← Real.sqrt_mul (div_nonneg h1m.le h1p.le)]; congr 1; field_simp [h1p.ne']
    have hD_ge : 1 / 2 ≤ D := by
      rw [hD_eq, Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 8) (by linarith : 7 / 8 ≤ 1 + t) 3]
    have hprod_eq : (1 - t) * D = Real.sqrt ((1 - t ^ 2) ^ 3) := by
      rw [hD_eq]; conv_lhs => lhs; rw [← Real.sqrt_sq h1m.le]
      rw [← Real.sqrt_mul (sq_nonneg (1 - t))]; congr 1; ring
    have hprod_lo : 1 - 3 / 2 * t ^ 2 ≤ (1 - t) * D := by
      have ht2 : t ^ 2 ≤ 1 / 64 := by nlinarith
      rw [hprod_eq, Real.le_sqrt (by linarith) (pow_nonneg (by linarith) 3)]
      nlinarith [mul_nonneg (by positivity : 0 ≤ t ^ 4) (by linarith : 0 ≤ 3 / 4 - t ^ 2)]
    have hprod_hi : (1 - t) * D ≤ 1 := by
      rw [hprod_eq, Real.sqrt_le_iff, one_pow]
      exact ⟨by norm_num, pow_le_one₀ (by nlinarith [sq_nonneg t]) (by linarith [sq_nonneg t])⟩
    have hg'_eq : g' x = ε * ((1 - t) * D - 1) / D := by
      dsimp [g', D]; simp only [show ε * x = t from rfl]; field_simp [hD_pos.ne']; ring
    rw [Real.norm_eq_abs, hg'_eq, abs_div, abs_mul, abs_of_nonneg hε₀, abs_of_pos hD_pos]
    have hnum : ε * |(1 - t) * D - 1| ≤ 3 / 2 * ε * t ^ 2 := by
      rw [abs_of_nonpos (by linarith), neg_sub]
      exact (mul_le_mul_of_nonneg_left (by linarith : 1 - (1 - t) * D ≤ 3 / 2 * t ^ 2) hε₀).trans_eq
        (by ring)
    have ht2_le : t ^ 2 ≤ ε ^ 2 := by
      dsimp [t]; rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg ε) (by nlinarith [hx.1, hx.2])
    exact (div_le_div_of_nonneg_right hnum hD_pos.le).trans
      ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hD_ge).trans
        ((by ring : (3 / 2 * ε * t ^ 2) / (1 / 2) = 3 * (ε * t ^ 2)).trans_le
          (by nlinarith [mul_le_mul_of_nonneg_left ht2_le hε₀])))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (-1 : ℝ) 1) hv hu
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, show g u - g v =
    (bpSqrtRatio ε u - bpSqrtRatio ε v) - (-ε * (u - v) + (ε ^ 2 / 2) * (u ^ 2 - v ^ 2)) by
      dsimp [g]; ring] at hmvt

private lemma child_bpSqrtRatio_le_exp_of_moments {d k : ℕ} {ε ψ : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 8) (f : LeafVec d k → LeafVec d k → ℝ)
    (hf_bdd : ∀ q : LeafVec d k × LeafVec d k, f q.1 q.2 ∈ Set.Icc (-1 : ℝ) 1)
    (hf_first : ∫ q, f q.1 q.2 ∂(childCleanNoisyMeasure d ε ψ k) =
      ε * ∫ q, (f q.1 q.2) ^ 2 ∂(childCleanNoisyMeasure d ε ψ k))
    (hf_sq : 4 / 5 ≤ ∫ q, (f q.1 q.2) ^ 2 ∂(childCleanNoisyMeasure d ε ψ k)) :
    ∫ q, bpSqrtRatio ε (f q.1 q.2) ∂(childCleanNoisyMeasure d ε ψ k) ≤
      Real.exp (-(ε ^ 2) / 5) := by
  let μ_c := childCleanNoisyMeasure d ε ψ k
  have hmono : ∫ q, bpSqrtRatio ε (f q.1 q.2) ∂μ_c ≤
      ∫ q, (1 - ε * f q.1 q.2 + 3 * (ε * f q.1 q.2) ^ 2 / 5) ∂μ_c :=
    integral_mono .of_finite .of_finite fun q ↦ by
      simpa [bpSqrtRatio_def] using bpSqrtRatio_one_le_quadratic
        (by rw [abs_mul, abs_of_nonneg hε₀]; nlinarith [abs_le.mpr (hf_bdd q)])
  have hexp : ∫ q, (1 - ε * f q.1 q.2 + 3 * (ε * f q.1 q.2) ^ 2 / 5) ∂μ_c =
      1 - (2 / 5 : ℝ) * ε ^ 2 * ∫ q, (f q.1 q.2) ^ 2 ∂μ_c := by
    rw [show (fun q : LeafVec d k × LeafVec d k ↦ 1 - ε * f q.1 q.2 + 3 * (ε * f q.1 q.2) ^ 2 / 5) =
        fun q ↦ 1 - ε * f q.1 q.2 + (3 / 5 * ε ^ 2) * (f q.1 q.2) ^ 2 by ext q; ring,
      integral_add .of_finite .of_finite, integral_sub .of_finite .of_finite,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hf_first]
    ring
  have h25 := mul_le_mul_of_nonneg_left hf_sq (by positivity : (0 : ℝ) ≤ (2 / 5 : ℝ) * ε ^ 2)
  exact ((hmono.trans_eq hexp).trans (by linarith [sq_nonneg ε] : _ ≤ 1 - ε ^ 2 / 5)).trans
    (by linarith [Real.add_one_le_exp (-(ε ^ 2) / 5)])

lemma exp_neg_le_div_pow_four {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 256 / x ^ 4 := by
  have h4 : (x / 4) ^ 4 ≤ Real.exp x := by
    calc (x / 4) ^ 4 ≤ (Real.exp (x / 4)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x / 4)]) 4
      _ = Real.exp x := by rw [← Real.exp_nat_mul]; ring_nf
  rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) h4).trans_eq (by field_simp [hx.ne']; ring)

private lemma smallEps_pointwise_sq_le {d k : ℕ} {ε ψ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 8)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) (q : LeafVec d (k + 1) × LeafVec d (k + 1)) :
    (bpBelief ε (k + 1) q.1 - noisyBpBelief ε ψ (k + 1) q.2) ^ 2 ≤
      64 * ((∏ i : Fin d, bpSqrtRatio ε (bpBelief ε k (childLeafSlice q.1 i))) +
        (∏ i : Fin d, bpSqrtRatio ε (noisyBpBelief ε ψ k (childLeafSlice q.2 i))) -
        2 * ∏ i : Fin d, (bpFourthRootRatio ε (bpBelief ε k (childLeafSlice q.1 i)) *
          bpFourthRootRatio ε (noisyBpBelief ε ψ k (childLeafSlice q.2 i)))) := by
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let xs : Fin d → ℝ := fun i ↦ bpBelief ε k (childLeafSlice q.1 i)
  let zs : Fin d → ℝ := fun i ↦ noisyBpBelief ε ψ k (childLeafSlice q.2 i)
  have hxs : ∀ i, |ε * xs i| < 1 :=
    fun i ↦ abs_mul_lt_one hε₀.le (by linarith) (bpBelief_mem_Icc hε_icc k _)
  have hzs : ∀ i, |ε * zs i| < 1 :=
    fun i ↦ abs_mul_lt_one hε₀.le (by linarith) (noisyBpBelief_mem_Icc hε_icc hψ k _)
  have h4 := abs_two_div_one_add_sub_le_fourth_root (prod_ratio_nonneg hxs) (prod_ratio_nonneg hzs)
  rw [← prod_bpFourthRootRatio_eq_rpow_prod Finset.univ ε (fun i _ ↦ (abs_lt.mp (hxs i)).1)
        (fun i _ ↦ (abs_lt.mp (hxs i)).2.le),
      ← prod_bpFourthRootRatio_eq_rpow_prod Finset.univ ε (fun i _ ↦ (abs_lt.mp (hzs i)).1)
        (fun i _ ↦ (abs_lt.mp (hzs i)).2.le),
      ← bpStep_eq_two_div_one_add_prod_sub_one hxs,
        ← bpStep_eq_two_div_one_add_prod_sub_one hzs] at h4
  have hpow := pow_le_pow_left₀ (abs_nonneg _) h4 2; rw [mul_pow, sq_abs, sq_abs] at hpow
  have hpsq (ys : Fin d → ℝ) (hys : ∀ i, |ε * ys i| < 1) :
      (∏ i, bpFourthRootRatio ε (ys i)) ^ 2 = ∏ i, bpSqrtRatio ε (ys i) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl
      fun i _ ↦ sq_bpFourthRootRatio (abs_lt.mp (hys i)).1 (abs_lt.mp (hys i)).2.le
  refine hpow.trans_eq ?_
  rw [show (8 : ℝ) ^ 2 = 64 by norm_num, sub_sq, hpsq xs hxs, hpsq zs hzs, Finset.prod_mul_distrib]
  ring

private lemma smallEps_AB_diff_sq_le {d k : ℕ} {ε ψ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 8)
    (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1) :
    let μ_c := childCleanNoisyMeasure d ε ψ k
    let A := ∫ q, bpSqrtRatio ε (bpBelief ε k q.1) ∂μ_c
    let B := ∫ q, bpSqrtRatio ε (noisyBpBelief ε ψ k q.2) ∂μ_c
    let C4 := ∫ q, bpFourthRootRatio ε (bpBelief ε k q.1) *
      bpFourthRootRatio ε (noisyBpBelief ε ψ k q.2) ∂μ_c
    C4 ≤ (A + B) / 2 ∧ (A + B) / 2 - C4 ≤ (1 / 2 : ℝ) * ε ^ 2 * cleanNoisyL2Sq d ε ψ k ∧
      (A - B) ^ 2 ≤ ε ^ 4 * cleanNoisyL2Sq d ε ψ k := by
  dsimp only; have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let μ_c := childCleanNoisyMeasure d ε ψ k
  let A := ∫ q, bpSqrtRatio ε (bpBelief ε k q.1) ∂μ_c
  let B := ∫ q, bpSqrtRatio ε (noisyBpBelief ε ψ k q.2) ∂μ_c
  let C4 := ∫ q, bpFourthRootRatio ε (bpBelief ε k q.1) *
    bpFourthRootRatio ε (noisyBpBelief ε ψ k q.2) ∂μ_c
  have hMC : (A + B) / 2 - C4 = (1 / 2 : ℝ) * ∫ q, (bpFourthRootRatio ε (bpBelief ε k q.1) -
      bpFourthRootRatio ε (noisyBpBelief ε ψ k q.2)) ^ 2 ∂μ_c := by
    have hA_eq : A = ∫ q, (bpFourthRootRatio ε (bpBelief ε k q.1)) ^ 2 ∂μ_c :=
      integral_congr_ae (Filter.Eventually.of_forall fun q ↦ (sq_bpFourthRootRatio
        (abs_lt.mp (abs_mul_lt_one hε₀.le (by linarith) (bpBelief_mem_Icc hε_icc k q.1))).1
        (abs_lt.mp (abs_mul_lt_one hε₀.le (by linarith) (bpBelief_mem_Icc hε_icc k
          q.1))).2.le).symm)
    have hB_eq : B = ∫ q, (bpFourthRootRatio ε (noisyBpBelief ε ψ k q.2)) ^ 2 ∂μ_c :=
      integral_congr_ae (Filter.Eventually.of_forall fun q ↦ (sq_bpFourthRootRatio
        (abs_lt.mp (abs_mul_lt_one hε₀.le (by linarith) (noisyBpBelief_mem_Icc hε_icc hψ k q.2))).1
        (abs_lt.mp (abs_mul_lt_one hε₀.le (by linarith) (noisyBpBelief_mem_Icc hε_icc hψ k
          q.2))).2.le).symm)
    rw [hA_eq, hB_eq, ← integral_add .of_finite .of_finite, ← integral_const_mul,
      show (∫ q, _ ∂μ_c) / 2 = ∫ q, (1 / 2 : ℝ) * ((bpFourthRootRatio ε (bpBelief ε k q.1)) ^ 2 +
        (bpFourthRootRatio ε (noisyBpBelief ε ψ k q.2)) ^ 2) ∂μ_c by rw [integral_const_mul]; ring,
      ← integral_sub .of_finite .of_finite]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)).symm
  have hC4_le : C4 ≤ (A + B) / 2 := by
    linarith [hMC ▸ mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (integral_nonneg (μ := μ_c) fun _ ↦ sq_nonneg _)]
  have hMC_le : (A + B) / 2 - C4 ≤ (1 / 2 : ℝ) * ε ^ 2 * cleanNoisyL2Sq d ε ψ k := by
    rw [hMC, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hint := integral_mono (μ := μ_c) .of_finite .of_finite fun q ↦ by
      have h4 := abs_bpFourthRootRatio_sub_le hε₀.le hε₁
        (bpBelief_mem_Icc hε_icc k q.1) (noisyBpBelief_mem_Icc hε_icc hψ k q.2)
      exact ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h4 2)).trans_eq
        (by rw [mul_pow, sq_abs])
    rwa [integral_const_mul, child_cleanNoisyL2Sq hε_icc k] at hint
  have hAB_diff : |A - B| ≤ (1 / 2 : ℝ) * ε ^ 2 * cleanNoisyL2Sq d ε ψ k +
      3 * ε ^ 3 * cleanNoisyL1 d ε ψ k := by
    let Q : ℝ := (1 / 2 : ℝ) * ε ^ 2 * cleanNoisyL2Sq d ε ψ k
    have hlin : ∫ q, (-ε * (bpBelief ε k q.1 - noisyBpBelief ε ψ k q.2) +
          (ε ^ 2 / 2) * ((bpBelief ε k q.1) ^ 2 - (noisyBpBelief ε ψ k q.2) ^ 2)) ∂μ_c = -Q := by
      rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul,
        integral_sub .of_finite .of_finite, integral_sub .of_finite .of_finite,
        child_expect_bpBelief_eq hε_icc k, child_expect_bpBelief_sq hε_icc k,
        child_expect_noisyBpBelief_eq hε_icc hψ k, child_expect_noisyBpBelief_sq hε_icc k,
        ← mul_sub, ← integral_sub_noisyBpBelief_sq (Fin d) hε_icc hψ k, ← cleanNoisyL2Sq]
      dsimp [Q]; ring
    have hrem : |A - B - (-Q)| ≤ 3 * ε ^ 3 * cleanNoisyL1 d ε ψ k := by
      rw [← integral_sub (μ := μ_c) .of_finite .of_finite, ← hlin,
        ← integral_sub (μ := μ_c) .of_finite .of_finite]
      have hmono := abs_integral_le_integral_abs.trans (integral_mono (μ := μ_c) .of_finite
        .of_finite
        fun q ↦ abs_bpSqrtRatio_sub_quadratic_le hε₀.le hε₁
          (bpBelief_mem_Icc hε_icc k q.1) (noisyBpBelief_mem_Icc hε_icc hψ k q.2))
      rwa [integral_const_mul, child_cleanNoisyL1 hε_icc k] at hmono
    have hQ0 : 0 ≤ Q := mul_nonneg (by positivity) (cleanNoisyL2Sq_nonneg d ε ψ k)
    have hab := abs_add_le (A - B - (-Q)) (-Q)
    rw [sub_add_cancel, abs_neg, abs_of_nonneg hQ0] at hab
    change |A - B| ≤ Q + 3 * ε ^ 3 * cleanNoisyL1 d ε ψ k; linarith
  have hw0 := cleanNoisyL2Sq_nonneg d ε ψ k
  have hw1 : cleanNoisyL2Sq d ε ψ k ≤ 1 :=
    (cleanNoisyL2Sq_le_noisyBeliefDefect hε_icc hψ k).trans (noisyBeliefDefect_le_one d ε ψ k)
  have hv0 := cleanNoisyL1_nonneg d ε ψ k
  have hv2 := cleanNoisyL1_sq_le_cleanNoisyL2Sq d ε ψ k
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hAB_diff 2; rw [sq_abs] at hpow
  have hε2 : 18 * ε ^ 2 ≤ 1 / 2 := by nlinarith
  have hw_sq : (cleanNoisyL2Sq d ε ψ k) ^ 2 ≤ cleanNoisyL2Sq d ε ψ k := by nlinarith
  have hmix1 : (1 / 2 : ℝ) * ε ^ 4 * (cleanNoisyL2Sq d ε ψ k) ^ 2 ≤
      (1 / 2 : ℝ) * ε ^ 4 * cleanNoisyL2Sq d ε ψ k :=
    mul_le_mul_of_nonneg_left hw_sq (by positivity)
  have hmix2 : 18 * ε ^ 6 * (cleanNoisyL1 d ε ψ k) ^ 2 ≤
      (1 / 2 : ℝ) * ε ^ 4 * cleanNoisyL2Sq d ε ψ k :=
    ((by ring : 18 * ε ^ 6 * (cleanNoisyL1 d ε ψ k) ^ 2 =
      (18 * ε ^ 2) * ε ^ 4 * (cleanNoisyL1 d ε ψ k) ^ 2).trans_le
      (mul_le_mul (mul_le_mul_of_nonneg_right hε2 (by positivity)) hv2 (sq_nonneg _) (by
        positivity)))
  refine ⟨hC4_le, hMC_le, hpow.trans (by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * ε ^ 2 * cleanNoisyL2Sq d ε ψ k -
      3 * ε ^ 3 * cleanNoisyL1 d ε ψ k), hmix1, hmix2])⟩

lemma smallEps_contraction_step {d k : ℕ} {ε ψ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 8) (hψ : ψ ∈ Set.Icc (-1 : ℝ) 1)
    (hC : (2 : ℝ) ^ 80 < ε ^ 2 * (d : ℝ)) (hu : noisyBeliefDefect d ε ψ k ≤ 1 / 5) :
    noisyBeliefDefect d ε ψ (k + 1) ≤ 1 / 5 ∧
      cleanNoisyL2Sq d ε ψ (k + 1) ≤ Real.exp (-6) * cleanNoisyL2Sq d ε ψ k := by
  have hε_icc : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d; have hε2 : ε ^ 2 ≤ 1 / 64 := by nlinarith
  have hd_gt : (2 : ℝ) ^ 80 < d := by nlinarith
  have hd2 : 2 ≤ d := by
    by_contra! h; have : (d : ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
    linarith
  let μ_c := childCleanNoisyMeasure d ε ψ k
  let A := ∫ q, bpSqrtRatio ε (bpBelief ε k q.1) ∂μ_c
  let B := ∫ q, bpSqrtRatio ε (noisyBpBelief ε ψ k q.2) ∂μ_c
  let C4 := ∫ q, bpFourthRootRatio ε (bpBelief ε k q.1) *
    bpFourthRootRatio ε (noisyBpBelief ε ψ k q.2) ∂μ_c
  have hA0 : 0 ≤ A := integral_nonneg fun q ↦ bpSqrtRatio_nonneg _ _
  have hB0 : 0 ≤ B := integral_nonneg fun q ↦ bpSqrtRatio_nonneg _ _
  have hC40 : 0 ≤ C4 := integral_nonneg fun q ↦ mul_nonneg
    (bpFourthRootRatio_nonneg (abs_lt.mp (abs_mul_lt_one hε₀.le (by linarith)
      (bpBelief_mem_Icc hε_icc k q.1))).1 (abs_lt.mp (abs_mul_lt_one hε₀.le (by linarith)
      (bpBelief_mem_Icc hε_icc k q.1))).2.le)
    (bpFourthRootRatio_nonneg (abs_lt.mp (abs_mul_lt_one hε₀.le (by linarith)
      (noisyBpBelief_mem_Icc hε_icc hψ k q.2))).1 (abs_lt.mp (abs_mul_lt_one hε₀.le (by linarith)
      (noisyBpBelief_mem_Icc hε_icc hψ k q.2))).2.le)
  have hB_sq : 4 / 5 ≤ ∫ q, (noisyBpBelief ε ψ k q.2) ^ 2 ∂μ_c := by
    rw [child_expect_noisyBpBelief_sq hε_icc k]; dsimp [noisyBeliefDefect] at hu; linarith
  have hA_sq : 4 / 5 ≤ ∫ q, (bpBelief ε k q.1) ^ 2 ∂μ_c := by
    have hdiff := child_expect_bpBelief_sq_sub_noisy_sq (d := d) hε_icc hψ k
    rw [integral_sub .of_finite .of_finite] at hdiff; linarith [cleanNoisyL2Sq_nonneg d ε ψ k]
  have hB_exp : B ≤ Real.exp (-(ε ^ 2) / 5) := child_bpSqrtRatio_le_exp_of_moments hε₀.le hε₁
    (fun _ τ ↦ noisyBpBelief ε ψ k τ) (fun q ↦ noisyBpBelief_mem_Icc hε_icc hψ k q.2)
    (by rw [child_expect_noisyBpBelief_eq hε_icc hψ k,
      child_expect_noisyBpBelief_sq hε_icc k]) hB_sq
  have hA_exp : A ≤ Real.exp (-(ε ^ 2) / 5) := child_bpSqrtRatio_le_exp_of_moments hε₀.le hε₁
    (fun σ _ ↦ bpBelief ε k σ) (fun q ↦ bpBelief_mem_Icc hε_icc k q.1)
    (by rw [child_expect_bpBelief_eq hε_icc k, child_expect_bpBelief_sq hε_icc k]) hA_sq
  have hnext_u : noisyBeliefDefect d ε ψ (k + 1) ≤ 1 / 5 := by
    rw [noisyBeliefDefect, ← integral_noisyBpBelief_cond_true_eq_sq (Fin d) hε_icc hψ (k + 1),
      one_sub_integral_eq, ← integral_snd_condTrueCleanNoisy]
    have hint := (integral_mono (μ := condTrueCleanNoisyMeasure d ε ψ (k + 1)) .of_finite .of_finite
      fun q ↦ one_sub_bpStep_le_prod_bpSqrtRatio fun i ↦ abs_mul_lt_one hε₀.le (by linarith)
        (noisyBpBelief_mem_Icc hε_icc hψ k (childLeafSlice q.2 i))).trans_eq
      (integral_prod_children_condTrueCleanNoisy d ε ψ k
        (fun _ _ τ ↦ bpSqrtRatio ε (noisyBpBelief ε ψ k τ)))
    simp only [Finset.prod_const, Finset.card_fin] at hint
    have hBd : B ^ d ≤ Real.exp (-(ε ^ 2 * (d : ℝ)) / 5) :=
      (pow_le_pow_left₀ hB0 hB_exp d).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp3 : Real.exp (-(ε ^ 2 * (d : ℝ)) / 5) ≤ 1 / 5 := by
      calc Real.exp (-(ε ^ 2 * (d : ℝ)) / 5) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
        _ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he3
        _ ≤ 1 / 5 := by norm_num
    exact hint.trans (hBd.trans hexp3)
  have hnext_w : cleanNoisyL2Sq d ε ψ (k + 1) ≤ Real.exp (-6) * cleanNoisyL2Sq d ε ψ k := by
    have htrue := integral_jointCleanNoisy_of_flip_invariant d ε ψ (k + 1)
      (f := fun σ τ ↦ (bpBelief ε (k + 1) σ - noisyBpBelief ε ψ (k + 1) τ) ^ 2)
      (fun _ _ ↦ by rw [bpBelief_flipConfig, noisyBpBelief_flipConfig]; ring)
    have hint_w : cleanNoisyL2Sq d ε ψ (k + 1) ≤ 64 * (A ^ d + B ^ d - 2 * C4 ^ d) := by
      change ∫ q, _ ∂(jointCleanNoisyBroadcastMeasure (Fin d) ε ψ (k + 1)) ≤ _; rw [htrue]
      have hm := integral_mono (μ := condTrueCleanNoisyMeasure d ε ψ (k + 1)) .of_finite .of_finite
        (fun q ↦ smallEps_pointwise_sq_le hε₀ hε₁ hψ q)
      rw [integral_const_mul, integral_sub .of_finite .of_finite,
        integral_add .of_finite .of_finite,
        integral_const_mul, integral_prod_children_condTrueCleanNoisy d ε ψ k
          (fun _ σ _ ↦ bpSqrtRatio ε (bpBelief ε k σ)),
        integral_prod_children_condTrueCleanNoisy d ε ψ k
          (fun _ _ τ ↦ bpSqrtRatio ε (noisyBpBelief ε ψ k τ)),
        integral_prod_children_condTrueCleanNoisy d ε ψ k
          (fun _ σ τ ↦ bpFourthRootRatio ε (bpBelief ε k σ) *
            bpFourthRootRatio ε (noisyBpBelief ε ψ k τ))] at hm
      simpa only [Finset.prod_const, Finset.card_fin] using hm
    obtain ⟨hC4_le, hMC_le, hAB_sq⟩ := smallEps_AB_diff_sq_le hε₀ hε₁ hψ
    let M : ℝ := (A + B) / 2; let δ : ℝ := (A - B) / 2
    have hM0 : 0 ≤ M := by dsimp [M]; linarith
    have hδ_le : |δ| ≤ M := by
      dsimp [M, δ]; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
        div_le_div_iff_of_pos_right two_pos, abs_le]; exact ⟨by linarith, by linarith⟩
    have hM_exp : M + |δ| ≤ Real.exp (-(ε ^ 2) / 5) := by
      dsimp [M, δ]; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      rcases le_total A B with h | h <;>
        [rw [abs_of_nonpos (sub_nonpos.mpr h)]; rw [abs_of_nonneg (sub_nonneg.mpr h)]] <;> linarith
    have hAB_term : A ^ d + B ^ d - 2 * M ^ d ≤
        (d : ℝ) ^ 2 * Real.exp (-(((d : ℝ) - 2) * ε ^ 2 / 5)) * (ε ^ 4 *
          cleanNoisyL2Sq d ε ψ k / 4) := by
      have h1 := (le_abs_self _).trans (abs_pow_add_sub_add_sub_two_mul_le hM0 hδ_le d)
      rw [show M + δ = A by dsimp [M, δ]; ring, show M - δ = B by dsimp [M, δ]; ring] at h1
      have hpow : (M + |δ|) ^ (d - 2) ≤ Real.exp (-(((d : ℝ) - 2) * ε ^ 2 / 5)) :=
        (pow_le_pow_left₀ (add_nonneg hM0 (abs_nonneg _)) hM_exp (d - 2)).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; rw [Nat.cast_sub hd2]; push_cast; ring)
      exact h1.trans (mul_le_mul (mul_le_mul (by nlinarith) hpow (by positivity) (by positivity))
        (by dsimp [δ]; rw [div_pow]; linarith) (sq_nonneg _) (by positivity))
    have hMC_term : 2 * (M ^ d - C4 ^ d) ≤
        (d : ℝ) * ε ^ 2 * Real.exp (-(((d : ℝ) - 1) * ε ^ 2 / 5)) * cleanNoisyL2Sq d ε ψ k := by
      have hpow : M ^ (d - 1) ≤ Real.exp (-(((d : ℝ) - 1) * ε ^ 2 / 5)) :=
        (pow_le_pow_left₀ hM0 ((le_add_of_nonneg_right (abs_nonneg δ)).trans hM_exp)
          (d - 1)).trans_eq (by
            rw [← Real.exp_nat_mul]; congr 1
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring)
      exact ((mul_le_mul_of_nonneg_left (pow_sub_pow_le_of_le hC40 hC4_le d) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow hd0) hMC_le
          (sub_nonneg.mpr hC4_le) (by positivity)) (by norm_num))).trans_eq (by ring)
    let x : ℝ := ε ^ 2 * (d : ℝ) / 10
    have hx_gt : (2 : ℝ) ^ 76 < x := by dsimp [x]; linarith
    have hx_pos : 0 < x := by positivity
    have hexp_x1 : Real.exp (-(((d : ℝ) - 2) * ε ^ 2 / 5)) ≤ 256 / x ^ 4 :=
      (Real.exp_le_exp.mpr (by
        have : (4 : ℝ) ≤ d := by linarith
        dsimp [x]; nlinarith [sq_nonneg ε])).trans (exp_neg_le_div_pow_four hx_pos)
    have hexp_x2 : Real.exp (-(((d : ℝ) - 1) * ε ^ 2 / 5)) ≤ 256 / x ^ 4 :=
      (Real.exp_le_exp.mpr (by
        have : (2 : ℝ) ≤ d := by linarith
        dsimp [x]; nlinarith [sq_nonneg ε])).trans (exp_neg_le_div_pow_four hx_pos)
    have hcoeff1 : 64 * ((d : ℝ) ^ 2 * (256 / x ^ 4) * (ε ^ 4 / 4)) ≤ 1 / 2000 := by
      rw [show 64 * ((d : ℝ) ^ 2 * (256 / x ^ 4) * (ε ^ 4 / 4)) =
        (409600 : ℝ) / x ^ 2 by dsimp [x]; field_simp [hx_pos.ne']; ring]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hx_gt.le 2)).trans (by norm_num)
    have hcoeff2 : 64 * ((d : ℝ) * ε ^ 2 * (256 / x ^ 4)) ≤ 1 / 2000 := by
      rw [show 64 * ((d : ℝ) * ε ^ 2 * (256 / x ^ 4)) =
        (163840 : ℝ) / x ^ 3 by dsimp [x]; field_simp [hx_pos.ne']; ring]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hx_gt.le 3)).trans (by norm_num)
    have hw_nn := cleanNoisyL2Sq_nonneg d ε ψ k
    have ht1 : 64 * (A ^ d + B ^ d - 2 * M ^ d) ≤ (1 / 2000 : ℝ) * cleanNoisyL2Sq d ε ψ k :=
      (mul_le_mul_of_nonneg_left (hAB_term.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_x1 (by positivity)) (by positivity)))
        (by norm_num)).trans ((by ring : _ = 64 * ((d : ℝ) ^ 2 * (256 / x ^ 4) * (ε ^ 4 / 4)) *
          cleanNoisyL2Sq d ε ψ k).trans_le (mul_le_mul_of_nonneg_right hcoeff1 hw_nn))
    have ht2 : 64 * (2 * (M ^ d - C4 ^ d)) ≤ (1 / 2000 : ℝ) * cleanNoisyL2Sq d ε ψ k :=
      (mul_le_mul_of_nonneg_left (hMC_term.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_x2 (by positivity)) hw_nn)) (by norm_num)).trans
        ((by ring : _ = 64 * ((d : ℝ) * ε ^ 2 * (256 / x ^ 4)) *
          cleanNoisyL2Sq d ε ψ k).trans_le (mul_le_mul_of_nonneg_right hcoeff2 hw_nn))
    have hhexp6 : (1 / 1000 : ℝ) ≤ Real.exp (-6) :=
      (by norm_num : (1 / 1000 : ℝ) ≤ (3 : ℝ) ^ (-6 : ℤ)).trans (three_pow_neg_le_exp_neg 6)
    have htot : 64 * (A ^ d + B ^ d - 2 * C4 ^ d) ≤ (1 / 1000 : ℝ) * cleanNoisyL2Sq d ε ψ k := by
      rw [show A ^ d + B ^ d - 2 * C4 ^ d =
        (A ^ d + B ^ d - 2 * M ^ d) + 2 * (M ^ d - C4 ^ d) by ring, mul_add]; linarith
    exact hint_w.trans (htot.trans
      (mul_le_mul_of_nonneg_right hhexp6 hw_nn))
  exact ⟨hnext_u, hnext_w⟩

end Papers.arxiv_2404_00768
