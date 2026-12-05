module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2406_08193.CommunicationRate
public import Papers.arxiv_2406_08193.Compressibility

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# PAC-Bayes Quadratic Exponential Moment and Stream-ORC Operator Foundations

This module provides the PAC-Bayes exponential moment bounds and the stream-ORC conditional
expectation / distortion operators used in Section III and Section V of `arXiv:2406.08193v1`.

## Main declarations

* `Papers.arxiv_2406_08193.hasSubgaussianMGF_genError_sampleMeasure`
* `Papers.arxiv_2406_08193.mgf_genError_sampleMeasure_le`
* `Papers.arxiv_2406_08193.integral_exp_two_mul_sub_one_sq_genError_le_sqrt_two_mul`
* `Papers.arxiv_2406_08193.pacBayesExpMoment`
* `Papers.arxiv_2406_08193.integral_pacBayesExpMoment_le_sqrt_two_mul`
* `Papers.arxiv_2406_08193.prob_pacBayesExpMoment_gt_le`
* `Papers.arxiv_2406_08193.integral_sq_genError_le_of_pacBayesExpMoment_le`
* `Papers.arxiv_2406_08193.IsPermEquivariantPrecision`
* `Papers.arxiv_2406_08193.orcExpectation`
* `Papers.arxiv_2406_08193.orcPrecisionNorm`
* `Papers.arxiv_2406_08193.orcStreamDistortionBound`
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193

/-! ### 1. Sub-Gaussian Quadratic Exponential Moment and PAC-Bayes Generalization Bounds -/

section PACBayesGeneralization

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

omit [MeasurableSpace W] in
/-- For $n \ge 1$ and $[0, 1]$-bounded loss $\ell$, $\mathrm{gen}(S, w)$ is sub-Gaussian with
variance proxy $1 / (4n)$. -/
theorem hasSubgaussianMGF_genError_sampleMeasure (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) {ℓ : Z → W → ℝ} (hℓ : IsUnitBoundedLoss ℓ) (w : W)
    (hm : Measurable (fun z ↦ ℓ z w)) :
    HasSubgaussianMGF (fun s : Fin n → Z ↦ genError μ ℓ s w)
      (⟨((n : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * ∑ _i : Fin n, (1 / 4 : ℝ≥0)) (sampleMeasure μ n) := by
  set g : Z → ℝ := fun z ↦ populationRisk μ ℓ w - ℓ z w
  have hg_meas : Measurable g := measurable_const.sub hm
  have hg_int : ∫ z, g z ∂μ = 0 := by
    dsimp [g]; rw [integral_sub (integrable_const _) (hℓ.integrable hm.aestronglyMeasurable),
      integral_const, probReal_univ, one_smul, populationRisk_def, sub_self]
  have hlen : (‖populationRisk μ ℓ w - (populationRisk μ ℓ w - 1)‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
    ext; push_cast; rw [sub_sub_cancel, norm_one]; norm_num
  have hsubG_one : HasSubgaussianMGF g (1 / 4 : ℝ≥0) μ := by
    rw [← hlen]; exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hg_meas.aemeasurable
      (ae_of_all μ fun z ↦ ⟨by linarith [(hℓ z w).2], by linarith [(hℓ z w).1]⟩) hg_int
  have hsubG_coord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun s : Fin n → Z ↦ g (s i)) (1 / 4 : ℝ≥0) (sampleMeasure μ n) :=
    fun i _ ↦ by
      rw [sampleMeasure_def]
      exact HasSubgaussianMGF.of_map (X := g) (Y := fun s : Fin n → Z ↦ s i)
        (measurable_pi_apply i).aemeasurable
        (by rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq]
            exact hsubG_one)
  have hindep : iIndepFun (fun i (s : Fin n → Z) ↦ g (s i)) (sampleMeasure μ n) := by
    rw [sampleMeasure_def]; exact iIndepFun_pi fun _ ↦ hg_meas.aemeasurable
  refine ((HasSubgaussianMGF.sum_of_iIndepFun hindep hsubG_coord).const_mul (n : ℝ)⁻¹).congr
    (ae_of_all _ fun s ↦ (genError_eq_inv_mul_sum hn μ ℓ s w).symm)

omit [MeasurableSpace W] in
/-- MGF bound $\mathbb{E}_S[\exp(u\,\mathrm{gen}(S, w))] \le \exp(u^2 / (8n))$. -/
theorem mgf_genError_sampleMeasure_le (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {ℓ : Z → W → ℝ} (hℓ : IsUnitBoundedLoss ℓ) (w : W) (hm : Measurable (fun z ↦ ℓ z w)) (u : ℝ) :
    ∫ s, Real.exp (u * genError μ ℓ s w) ∂sampleMeasure μ n ≤ Real.exp (u ^ 2 / (8 * (n : ℝ))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ((hasSubgaussianMGF_genError_sampleMeasure μ hn hℓ w hm).mgf_le u).trans_eq ?_
  congr 1; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ((n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (1 / 4))) * u ^ 2 / 2 = u ^ 2 / (8 * (n : ℝ))
  field_simp [hn_ne]; ring

private theorem exp_mul_sq_eq_gaussian_integral {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    Real.exp (a * x ^ 2) = (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ t : ℝ, Real.exp (-(1 / 2) * t ^ 2 + Real.sqrt (2 * a) * x * t) := by
  have hsq : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have h_id : ∀ t : ℝ, -(1 / 2) * t ^ 2 + Real.sqrt (2 * a) * x * t =
      a * x ^ 2 + -(1 / 2) * (t - Real.sqrt (2 * a) * x) ^ 2 := fun t ↦ by
    calc -(1 / 2) * t ^ 2 + Real.sqrt (2 * a) * x * t
        = a * x ^ 2 - (1 / 2) * (2 * a) * x ^ 2 - (1 / 2) * t ^ 2 +
            Real.sqrt (2 * a) * x * t := by ring
      _ = a * x ^ 2 - (1 / 2) * Real.sqrt (2 * a) ^ 2 * x ^ 2 - (1 / 2) * t ^ 2 +
            Real.sqrt (2 * a) * x * t := by rw [hsq]
      _ = a * x ^ 2 + -(1 / 2) * (t - Real.sqrt (2 * a) * x) ^ 2 := by ring
  simp_rw [h_id, Real.exp_add, integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / 2) * u ^ 2))
      (Real.sqrt (2 * a) * x),
    integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hpi]

omit [MeasurableSpace W] in
/-- **Quadratic exponential moment bound for `genError`** (`main.tex`, Eq. (6)). -/
theorem integral_exp_two_mul_sub_one_sq_genError_le_sqrt_two_mul (μ : Measure Z)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {ℓ : Z → W → ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (w : W) (hm : Measurable (fun z ↦ ℓ z w)) :
    ∫ s, Real.exp ((2 * (n : ℝ) - 1) * genError μ ℓ s w ^ 2) ∂sampleMeasure μ n ≤
      Real.sqrt (2 * (n : ℝ)) := by
  set a : ℝ := 2 * (n : ℝ) - 1; have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hX_meas : Measurable (fun s : Fin n → Z ↦ genError μ ℓ s w) := by
    simp_rw [genError_def, empiricalRisk_def]
    exact measurable_const.sub (Measurable.const_mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ hm.comp (measurable_pi_apply i)) _)
  simp_rw [fun s ↦ exp_mul_sq_eq_gaussian_integral ha_pos.le (genError μ ℓ s w), integral_const_mul]
  let F : (Fin n → Z) → ℝ → ℝ :=
    fun s t ↦ Real.exp (-(1 / 2) * t ^ 2 + Real.sqrt (2 * a) * genError μ ℓ s w * t)
  have hF_meas : Measurable (Function.uncurry F) :=
    Real.measurable_exp.comp (((measurable_const.mul (measurable_snd.pow_const 2)).add
      ((measurable_const.mul (hX_meas.comp measurable_fst)).mul measurable_snd)))
  have hF_int : Integrable (Function.uncurry F) ((sampleMeasure μ n).prod volume) :=
    ((integrable_const (1 : ℝ)).mul_prod ((integrable_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (Real.exp (2 * a)))).mono'
      hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry, F]
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hX_sq : genError μ ℓ p.1 w ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (hℓ.abs_genError_le_one (μ := μ) p.1 w) 2
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * a),
          sq_nonneg (p.2 / 2 - Real.sqrt (2 * a) * genError μ ℓ p.1 w)])
  rw [MeasureTheory.integral_integral_swap hF_int]
  have h_inner_le : ∀ t : ℝ, (∫ s, F s t ∂sampleMeasure μ n) ≤
      Real.exp (-(1 / (4 * (n : ℝ))) * t ^ 2) := fun t ↦ by
    have h_split : ∀ s, F s t =
        Real.exp (-(1 / 2) * t ^ 2) * Real.exp ((Real.sqrt (2 * a) * t) * genError μ ℓ s w) :=
      fun s ↦ by dsimp [F]; rw [← Real.exp_add]; congr 1; ring
    simp_rw [h_split, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (mgf_genError_sampleMeasure_le μ hn hℓ w hm
      (Real.sqrt (2 * a) * t)) (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * a)]; congr 1; dsimp [a]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp [hn_ne]; ring
  have h_mono := integral_mono hF_int.integral_prod_right
    (integrable_exp_neg_mul_sq (by positivity)) h_inner_le
  have h_gauss : (∫ t : ℝ, Real.exp (-(1 / (4 * (n : ℝ))) * t ^ 2)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (2 * (n : ℝ)) := by
    rw [integral_gaussian (1 / (4 * (n : ℝ))),
      show Real.pi / (1 / (4 * (n : ℝ))) = (2 * Real.pi) * (2 * (n : ℝ)) by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp [hn_ne]; ring,
      Real.sqrt_mul (by positivity)]
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine (mul_le_mul_of_nonneg_left h_mono (inv_nonneg.mpr hpi_pos.le)).trans_eq ?_
  rw [h_gauss, inv_mul_cancel_left₀ hpi_pos.ne']

/-- Prior-averaged PAC-Bayes quadratic exponential moment (`main.tex`, line 295). -/
def pacBayesExpMoment {n : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ) (Q : Measure W) (s : Fin n → Z) : ℝ :=
  ∫ w', Real.exp ((2 * (n : ℝ) - 1) * genError μ ℓ s w' ^ 2) ∂Q

/-- Definitional unfolding of `pacBayesExpMoment`. -/
theorem pacBayesExpMoment_def {n : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ) (Q : Measure W)
    (s : Fin n → Z) :
    pacBayesExpMoment μ ℓ Q s =
      ∫ w', Real.exp ((2 * (n : ℝ) - 1) * genError μ ℓ s w' ^ 2) ∂Q := by rfl

variable [NormedAddCommGroup W] [OpensMeasurableSpace W]

/-- Joint measurability of `genError μ ℓ` in `(s, w)` under hypothesis Lipschitz continuity. -/
theorem measurable_genErr (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} {ℓ : Z → W → ℝ}
    {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) :
    Measurable (fun p : (Fin n → Z) × W ↦ genError μ ℓ p.1 p.2) := by
  have hint : ∀ w : W, Integrable (fun z ↦ ℓ z w) μ := fun w ↦ hℓ.integrable
    (hℓ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hlip : LipschitzWith (Real.toNNReal L) (populationRisk μ ℓ) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro w w'
    simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL_nn] using
      hL.abs_populationRisk_sub_le (hint w) (hint w')
  refine (hlip.continuous.measurable.comp measurable_snd).sub ?_
  simp_rw [empiricalRisk_def]; exact Measurable.const_mul (Finset.measurable_sum Finset.univ fun i
    _ ↦ hℓ_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)) _

/-- Measurability of the PAC-Bayes exponential moment `pacBayesExpMoment`. -/
theorem measurable_pacBayesExpMoment (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    (Q : Measure W) [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) :
    Measurable (pacBayesExpMoment μ ℓ Q (n := n)) := by
  let G : (Fin n → Z) × W → ℝ := fun p ↦ Real.exp ((2 * (n : ℝ) - 1) * genError μ ℓ p.1 p.2 ^ 2)
  have hG_meas : Measurable G := Real.measurable_exp.comp (measurable_const.mul
    ((measurable_genErr μ hℓ hL hL_nn hℓ_meas).pow_const 2))
  rw [show pacBayesExpMoment μ ℓ Q = fun s ↦ (∫⁻ w', ENNReal.ofReal (G (s, w')) ∂Q).toReal from
    funext fun s ↦ integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
  exact (hG_meas.ennreal_ofReal.lintegral_prod_right').ennreal_toReal

/-- Pointwise `[1, exp(2n - 1)]` bounds on `pacBayesExpMoment`. -/
theorem pacBayesExpMoment_mem_Icc (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) (Q : Measure W) [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ} {L : ℝ}
    (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (s : Fin n → Z) :
    pacBayesExpMoment μ ℓ Q s ∈ Icc (1 : ℝ) (Real.exp (2 * (n : ℝ) - 1)) := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ha_nn : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
  let g : W → ℝ := fun w' ↦ Real.exp ((2 * (n : ℝ) - 1) * genError μ ℓ s w' ^ 2)
  have hg_meas : Measurable g := Real.measurable_exp.comp (measurable_const.mul
    (((measurable_genErr μ hℓ hL hL_nn hℓ_meas).comp
      (measurable_const.prodMk measurable_id)).pow_const 2))
  have hg_Icc : ∀ w', g w' ∈ Icc (1 : ℝ) (Real.exp (2 * (n : ℝ) - 1)) := fun w' ↦ by
    have hsq : genError μ ℓ s w' ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hℓ.abs_genError_le_one (μ := μ) s w') 2
    exact ⟨Real.one_le_exp (mul_nonneg ha_nn (sq_nonneg _)), Real.exp_le_exp.mpr (by nlinarith)⟩
  have hg_int : Integrable g Q := Integrable.of_mem_Icc 1 (Real.exp (2 * (n : ℝ) - 1))
    hg_meas.aemeasurable (ae_of_all _ hg_Icc)
  rw [pacBayesExpMoment]
  exact ⟨by simpa using integral_mono (integrable_const (1 : ℝ)) hg_int fun w' ↦ (hg_Icc w').1,
    by simpa using integral_mono hg_int (integrable_const _) fun w' ↦ (hg_Icc w').2⟩

/-- By Fubini's theorem, $\mathbb{E}_{S \sim \mu^{\otimes n}}[M(S)] \le \sqrt{2n}$. -/
theorem integral_pacBayesExpMoment_le_sqrt_two_mul (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) (Q : Measure W) [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ} {L : ℝ}
    (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) :
    Integrable (pacBayesExpMoment μ ℓ Q) (sampleMeasure μ n) ∧
      ∫ s, pacBayesExpMoment μ ℓ Q s ∂sampleMeasure μ n ≤ Real.sqrt (2 * (n : ℝ)) := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ha_nn : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
  let G : (Fin n → Z) × W → ℝ := fun p ↦ Real.exp ((2 * (n : ℝ) - 1) * genError μ ℓ p.1 p.2 ^ 2)
  have hG_int : Integrable G ((sampleMeasure μ n).prod Q) :=
    Integrable.of_mem_Icc 0 (Real.exp (2 * (n : ℝ) - 1))
      (Real.measurable_exp.comp (measurable_const.mul
        ((measurable_genErr μ hℓ hL hL_nn hℓ_meas).pow_const 2))).aemeasurable
      (ae_of_all _ fun p ↦ ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr <| by
        have hsq : genError μ ℓ p.1 p.2 ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (hℓ.abs_genError_le_one (μ := μ) p.1 p.2) 2
        nlinarith⟩)
  refine ⟨hG_int.integral_prod_left, ?_⟩
  dsimp only [pacBayesExpMoment]; rw [MeasureTheory.integral_integral_swap hG_int]
  exact (integral_mono hG_int.integral_prod_right (integrable_const _) fun w' ↦
    integral_exp_two_mul_sub_one_sq_genError_le_sqrt_two_mul μ hn hℓ w'
      (hℓ_meas.comp (measurable_id.prodMk measurable_const))).trans_eq (by simp)

/-- Markov tail bound $\mathbb{P}_S(M(S) > \sqrt{2n} / \delta) \le \delta$ for $\delta > 0$. -/
theorem prob_pacBayesExpMoment_gt_le (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (Q : Measure W) [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L) (hℓ_meas : Measurable (Function.uncurry ℓ))
    {δ : ℝ} (hδ : 0 < δ) :
    (sampleMeasure μ n).real {s : Fin n → Z |
      Real.sqrt (2 * (n : ℝ)) / δ < pacBayesExpMoment μ ℓ Q s} ≤ δ := by
  obtain ⟨hint, hle⟩ := integral_pacBayesExpMoment_le_sqrt_two_mul μ hn Q hℓ hL hL_nn hℓ_meas
  have hpos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hmono : (sampleMeasure μ n).real
        {s : Fin n → Z | Real.sqrt (2 * (n : ℝ)) / δ < pacBayesExpMoment μ ℓ Q s} ≤
      (sampleMeasure μ n).real
        {s : Fin n → Z | Real.sqrt (2 * (n : ℝ)) / δ ≤ pacBayesExpMoment μ ℓ Q s} :=
    measureReal_mono fun _ (hs : _ < _) ↦ hs.le
  have hmul := (mul_le_mul_of_nonneg_left hmono (div_pos hpos hδ).le).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
      Real.exp_nonneg _) hint _).trans hle)
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hmul; exact le_of_mul_le_mul_left hmul hpos

/-- **Donsker–Varadhan PAC-Bayes bound on the high-probability sample event**. -/
theorem integral_sq_genError_le_of_pacBayesExpMoment_le (μ : Measure Z) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (Q ν : Measure W) [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L)
    (hL_nn : 0 ≤ L) (hℓ_meas : Measurable (Function.uncurry ℓ)) (s : Fin n → Z) {δ : ℝ}
    (hM : pacBayesExpMoment μ ℓ Q s ≤ Real.sqrt (2 * (n : ℝ)) / δ) (hkl : klDiv ν Q ≠ ⊤) :
    ∫ w', genError μ ℓ s w' ^ 2 ∂ν ≤
      ((klDiv ν Q).toReal + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ha_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  let f : W → ℝ := fun w' ↦ (2 * (n : ℝ) - 1) * genError μ ℓ s w' ^ 2
  have hf_meas : Measurable f := measurable_const.mul (((measurable_genErr μ hℓ hL hL_nn
    hℓ_meas).comp (measurable_const.prodMk measurable_id)).pow_const 2)
  have hf_Icc : ∀ w', f w' ∈ Icc (0 : ℝ) (2 * (n : ℝ) - 1) := fun w' ↦ by
    have hsq : genError μ ℓ s w' ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hℓ.abs_genError_le_one (μ := μ) s w') 2
    exact ⟨mul_nonneg ha_pos.le (sq_nonneg _), by nlinarith⟩
  have htoReal : ∫ w', f w' ∂ν - Real.log (pacBayesExpMoment μ ℓ Q s) ≤ (klDiv ν Q).toReal :=
    le_trans (by by_cases hpos : 0 ≤ ∫ w', f w' ∂ν - Real.log (pacBayesExpMoment μ ℓ Q s); exacts
      [(ENNReal.toReal_ofReal hpos).symm.le, (le_of_not_ge hpos).trans ENNReal.toReal_nonneg])
      (ENNReal.toReal_mono hkl (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
        (Integrable.of_mem_Icc 0 (2 * (n : ℝ) - 1) hf_meas.aemeasurable (ae_of_all _ hf_Icc))
        (Integrable.of_mem_Icc 0 (Real.exp (2 * (n : ℝ) - 1)) hf_meas.exp.aemeasurable
          (ae_of_all _ fun w' ↦ ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr (hf_Icc w').2⟩))))
  have hM_pos : 0 < pacBayesExpMoment μ ℓ Q s :=
    zero_lt_one.trans_le (pacBayesExpMoment_mem_Icc μ hn Q hℓ hL hL_nn hℓ_meas s).1
  rw [le_div_iff₀' ha_pos]
  linarith [Real.log_le_log hM_pos hM,
    show ∫ w', f w' ∂ν = (2 * (n : ℝ) - 1) * ∫ w', genError μ ℓ s w' ^ 2 ∂ν from
      integral_const_mul _ _]

omit [MeasurableSpace Z] [NormedAddCommGroup W] [OpensMeasurableSpace W] in
/-- Discrete Cauchy–Schwarz $(\mathbb{E}_K[f(K)])^2 \le \mathbb{E}_K[f(K)^2]$. -/
theorem sq_mrcExpectation_le {N : ℕ} (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W)
    (f : Fin N → ℝ) :
    mrcExpectation P Q w c f ^ 2 ≤ mrcExpectation P Q w c (fun k ↦ f k ^ 2) := by
  change ((∑ i : Fin N, f i * rnDensity P Q w (c i)) / ∑ i : Fin N, rnDensity P Q w (c i)) ^ 2 ≤
    (∑ i : Fin N, f i ^ 2 * rnDensity P Q w (c i)) / ∑ i : Fin N, rnDensity P Q w (c i)
  by_cases hsum : ∑ i : Fin N, rnDensity P Q w (c i) = 0
  · simp [hsum]
  · have hsum_pos : 0 < ∑ i : Fin N, rnDensity P Q w (c i) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ rnDensity_nonneg P Q w (c i)) (Ne.symm hsum)
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hsum_pos), div_mul_eq_mul_div,
      sq (∑ i : Fin N, rnDensity P Q w (c i)), ← mul_assoc, mul_div_cancel_right₀ _ hsum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin N ↦ f i * Real.sqrt (rnDensity P Q w (c i)))
      (fun i : Fin N ↦ Real.sqrt (rnDensity P Q w (c i)))
    simp_rw [mul_assoc, fun i ↦ Real.mul_self_sqrt (rnDensity_nonneg P Q w (c i)),
      mul_pow, fun i ↦ Real.sq_sqrt (rnDensity_nonneg P Q w (c i))] at hcs
    exact hcs

omit [MeasurableSpace Z] [NormedAddCommGroup W] [OpensMeasurableSpace W] in
/-- Pointwise log-sum-exp bound for `mrcExpectation` on an $M$-codebook (`main.tex`, l. 299). -/
theorem mrcExpectation_le_log_card_add_log_avg_exp {M : ℕ} (hM : 1 ≤ M) (P : Kernel W W)
    (Q : Measure W) (w : W) (c : Fin M → W) {g : Fin M → ℝ} (hg : ∀ k, 0 ≤ g k) :
    mrcExpectation P Q w c g ≤
      Real.log (M : ℝ) + Real.log ((M : ℝ)⁻¹ * ∑ k : Fin M, Real.exp (g k)) := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsum_ge : (M : ℝ) ≤ ∑ k : Fin M, Real.exp (g k) :=
    calc (M : ℝ) = ∑ _k : Fin M, (1 : ℝ) := by simp
      _ ≤ ∑ k : Fin M, Real.exp (g k) := Finset.sum_le_sum fun k _ ↦ Real.one_le_exp (hg k)
  rw [← show Real.log (∑ k : Fin M, Real.exp (g k)) =
      Real.log (M : ℝ) + Real.log ((M : ℝ)⁻¹ * ∑ k : Fin M, Real.exp (g k)) by
    rw [← Real.log_mul hM_pos.ne' (mul_pos (inv_pos.mpr hM_pos) (hM_pos.trans_le hsum_ge)).ne',
      mul_inv_cancel_left₀ hM_pos.ne']]
  by_cases hρ : ∑ i : Fin M, rnDensity P Q w (c i) = 0
  · change (∑ i : Fin M, g i * rnDensity P Q w (c i)) / ∑ i : Fin M, rnDensity P Q w (c i) ≤ _
    rw [hρ, div_zero]; exact Real.log_nonneg ((Nat.one_le_cast.mpr hM).trans hsum_ge)
  · refine (mrcExpectation_mono P Q w c fun k ↦ ?_).trans_eq (mrcExpectation_const P Q w c _ hρ)
    rw [← Real.log_exp (g k)]
    exact Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (g j)).le) (Finset.mem_univ k))

end PACBayesGeneralization

/-! ### 2. Stream-ORC Conditional Expectation and Distortion Operators -/

section StreamORCEncoder

variable {W : Type*}

/-- Permutation equivariance of a variable-size precision refinement family `W_e`: permuting the
codebook entries permutes the selected precision refinement accordingly. -/
def IsPermEquivariantPrecision (W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W) : Prop :=
  ∀ (m : ℕ) (w : W) (c : Fin m → W) (σ : Equiv.Perm (Fin m)) (k : Fin m),
    W_e m w (c ∘ σ) k = W_e m w c (σ k)

/-- Unfolding equivalence for `IsPermEquivariantPrecision`. -/
@[simp, grind =]
theorem isPermEquivariantPrecision_iff (W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W) :
    IsPermEquivariantPrecision W_e ↔
      ∀ (m : ℕ) (w : W) (c : Fin m → W) (σ : Equiv.Perm (Fin m)) (k : Fin m),
        W_e m w (c ∘ σ) k = W_e m w c (σ k) := Iff.rfl

/-- Any coordinatewise precision map `fun _ w c k ↦ q w (c k)` is permutation-equivariant. -/
theorem isPermEquivariantPrecision_pointwise (q : W → W → W) :
    IsPermEquivariantPrecision (fun _ w c k ↦ q w (c k)) := fun _ _ _ _ _ ↦ rfl

/-- `noPrecision` is permutation-equivariant. -/
theorem isPermEquivariantPrecision_noPrecision [NormedAddCommGroup W] :
    IsPermEquivariantPrecision (fun _ ↦ (noPrecision : W → (Fin _ → W) → Fin _ → W)) :=
  fun _ _ _ _ _ ↦ rfl

/-- `fullPrecision` is permutation-equivariant. -/
theorem isPermEquivariantPrecision_fullPrecision [NormedAddCommGroup W] :
    IsPermEquivariantPrecision (fun _ ↦ (fullPrecision : W → (Fin _ → W) → Fin _ → W)) :=
  fun _ _ _ _ _ ↦ rfl

variable [MeasurableSpace W]

/-- ORC conditional expectation operator matching `integral_orcEncoder_permEquiv_eq_mrcExpectation`,
falling back to `f 0` when $\sum_i \rho_w(c_i) = 0$. -/
def orcExpectation {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W)
    (f : Fin N → ℝ) : ℝ :=
  if ∑ i : Fin N, rnDensity P Q w (c i) = 0 then f 0 else mrcExpectation P Q w c f

/-- Definitional unfolding of `orcExpectation`. -/
theorem orcExpectation_def {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) (f : Fin N → ℝ) :
    orcExpectation P Q w c f =
      if ∑ i : Fin N, rnDensity P Q w (c i) = 0 then f 0 else mrcExpectation P Q w c f := by rfl

/-- `orcExpectation` preserves constants unconditionally (including when $\sum_i \rho_w = 0$). -/
theorem orcExpectation_const {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) (a : ℝ) : orcExpectation P Q w c (fun _ ↦ a) = a := by
  rw [orcExpectation_def]; split_ifs with h
  · rfl
  · exact mrcExpectation_const P Q w c a h

/-- `orcExpectation` is linear with respect to scalar multiplication. -/
theorem orcExpectation_const_mul {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) (a : ℝ) (f : Fin N → ℝ) :
    orcExpectation P Q w c (fun k ↦ a * f k) = a * orcExpectation P Q w c f := by
  rw [orcExpectation_def, orcExpectation_def]; split_ifs
  · rfl
  · exact mrcExpectation_const_mul P Q w c a f

/-- `orcExpectation` is subtractive in the observable `f`. -/
theorem orcExpectation_sub {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) (f g : Fin N → ℝ) :
    orcExpectation P Q w c (fun k ↦ f k - g k) =
      orcExpectation P Q w c f - orcExpectation P Q w c g := by
  rw [orcExpectation_def, orcExpectation_def, orcExpectation_def]; split_ifs
  · rfl
  · exact mrcExpectation_sub P Q w c f g

/-- `orcExpectation` is monotone with respect to pointwise inequalities. -/
theorem orcExpectation_mono {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) {f g : Fin N → ℝ} (hfg : ∀ k, f k ≤ g k) :
    orcExpectation P Q w c f ≤ orcExpectation P Q w c g := by
  rw [orcExpectation_def, orcExpectation_def]; split_ifs
  · exact hfg 0
  · exact mrcExpectation_mono P Q w c hfg

/-- Discrete Cauchy–Schwarz inequality for `orcExpectation`. -/
theorem sq_orcExpectation_le {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) (f : Fin N → ℝ) :
    orcExpectation P Q w c f ^ 2 ≤ orcExpectation P Q w c (fun k ↦ f k ^ 2) := by
  rw [orcExpectation_def, orcExpectation_def]; split_ifs
  · rfl
  · exact sq_mrcExpectation_le P Q w c f

/-- For nonnegative observables, `mrcExpectation ≤ orcExpectation`. -/
theorem mrcExpectation_le_orcExpectation_of_nonneg {N : ℕ} [NeZero N] (P : Kernel W W)
    (Q : Measure W) (w : W) (c : Fin N → W) {f : Fin N → ℝ} (hf : ∀ k, 0 ≤ f k) :
    mrcExpectation P Q w c f ≤ orcExpectation P Q w c f := by
  rw [orcExpectation_def]; split_ifs with hρ
  · change (∑ i : Fin N, f i * rnDensity P Q w (c i)) / ∑ i : Fin N, rnDensity P Q w (c i) ≤ f 0
    simp [hρ, hf 0]
  · exact le_rfl

/-- Pointwise log-sum-exp bound for `orcExpectation` (valid also when $\sum_i \rho_w = 0$). -/
theorem orcExpectation_le_log_card_add_log_avg_exp {M : ℕ} [NeZero M] (hM : 1 ≤ M)
    (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin M → W) {g : Fin M → ℝ}
    (hg : ∀ k, 0 ≤ g k) :
    orcExpectation P Q w c g ≤
      Real.log (M : ℝ) + Real.log ((M : ℝ)⁻¹ * ∑ k : Fin M, Real.exp (g k)) := by
  rw [orcExpectation_def]; split_ifs with hρ
  · have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsum_pos : 0 < ∑ k : Fin M, Real.exp (g k) :=
      Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty
    rw [← show Real.log (∑ k : Fin M, Real.exp (g k)) =
        Real.log (M : ℝ) + Real.log ((M : ℝ)⁻¹ * ∑ k : Fin M, Real.exp (g k)) by
      rw [← Real.log_mul hM_pos.ne' (mul_pos (inv_pos.mpr hM_pos) hsum_pos).ne',
        mul_inv_cancel_left₀ hM_pos.ne'], ← Real.log_exp (g 0)]
    exact Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (g j)).le) (Finset.mem_univ 0))
  · exact mrcExpectation_le_log_card_add_log_avg_exp hM P Q w c hg

/-- Stream-ORC-to-MRC bridge on `streamCodebookMeasure Q` (`Theis & Yosri 2022`, Theorem 3.1). -/
theorem integral_streamOrcEncoder_permEquiv_eq_orcExpectation {m : ℕ} [NeZero m]
    (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q] (w : W)
    {F : (Fin m → W) → Fin m → ℝ}
    (hF_meas : ∀ k : Fin m, Measurable (fun c' : Fin m → W ↦ F c' k))
    (hF_bdd : ∃ C : ℝ, ∀ (c' : Fin m → W) (k : Fin m), |F c' k| ≤ C)
    (hF_perm : ∀ (c' : Fin m → W) (σ : Equiv.Perm (Fin m)) (k : Fin m),
      F (c' ∘ σ) k = F c' (σ k)) :
    ∫ p : (ℕ → W) × (Fin m → ℝ),
        F (streamPrefix m p.1) (orcEncoder P Q w (streamPrefix m p.1) p.2)
        ∂((streamCodebookMeasure Q).prod (orcGumbelTupleLaw m)) =
      ∫ c' : Fin m → W, orcExpectation P Q w c' (F c') ∂(codebookMeasure Q m) := by
  have hpres := (measurePreserving_streamPrefix (W := W) m Q).prod
    (MeasurePreserving.id (orcGumbelTupleLaw m))
  have hF_orc_meas : Measurable (fun p' : (Fin m → W) × (Fin m → ℝ) ↦
      F p'.1 (orcEncoder P Q w p'.1 p'.2)) := by
    intro A hA
    rw [show (fun p' : (Fin m → W) × (Fin m → ℝ) ↦
          F p'.1 (orcEncoder P Q w p'.1 p'.2)) ⁻¹' A =
        ⋃ k : Fin m, ({p' | orcEncoder P Q w p'.1 p'.2 = k} ∩ {p' | F p'.1 k ∈ A}) from by
      ext p'; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨orcEncoder P Q w p'.1 p'.2, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩]
    exact MeasurableSet.iUnion fun k ↦ ((measurable_orcEncoder P Q w)
      (measurableSet_singleton k)).inter (((hF_meas k).comp measurable_fst) hA)
  have heq : ∫ p : (ℕ → W) × (Fin m → ℝ),
        F (streamPrefix m p.1) (orcEncoder P Q w (streamPrefix m p.1) p.2)
        ∂((streamCodebookMeasure Q).prod (orcGumbelTupleLaw m)) =
      ∫ p' : (Fin m → W) × (Fin m → ℝ), F p'.1 (orcEncoder P Q w p'.1 p'.2)
        ∂((codebookMeasure Q m).prod (orcGumbelTupleLaw m)) := by
    rw [← hpres.map_eq, integral_map hpres.measurable.aemeasurable
      (by rw [hpres.map_eq]; exact hF_orc_meas.aestronglyMeasurable)]; rfl
  rw [heq, integral_orcEncoder_permEquiv_eq_mrcExpectation P Q w hF_meas hF_bdd hF_perm]; congr 1

variable [NormedAddCommGroup W]

/-- ORC expected precision norm matching `orcExpectation`: equals `‖W_e w c 0‖` when
$\sum_i \rho_w(c_i) = 0$ and `mrcExpectedPrecisionNorm` otherwise. -/
def orcPrecisionNorm {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W)
    (W_e : W → (Fin N → W) → Fin N → W) (w : W) (c : Fin N → W) : ℝ :=
  if ∑ i : Fin N, rnDensity P Q w (c i) = 0 then ‖W_e w c 0‖
  else mrcExpectedPrecisionNorm P Q W_e w c

/-- Definitional unfolding of `orcPrecisionNorm`. -/
theorem orcPrecisionNorm_def {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W)
    (W_e : W → (Fin N → W) → Fin N → W) (w : W) (c : Fin N → W) :
    orcPrecisionNorm P Q W_e w c =
      if ∑ i : Fin N, rnDensity P Q w (c i) = 0 then ‖W_e w c 0‖
      else mrcExpectedPrecisionNorm P Q W_e w c := by rfl

/-- `orcPrecisionNorm` is nonnegative everywhere. -/
theorem orcPrecisionNorm_nonneg {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W)
    (W_e : W → (Fin N → W) → Fin N → W) (w : W) (c : Fin N → W) :
    0 ≤ orcPrecisionNorm P Q W_e w c := by
  rw [orcPrecisionNorm_def]; split_ifs
  · exact norm_nonneg _
  · exact mrcExpectedPrecisionNorm_nonneg P Q W_e w c

/-- Under `noPrecision`, `orcPrecisionNorm` vanishes identically (including when $\sum_i \rho_w =
0$). -/
@[simp, grind =]
theorem orcPrecisionNorm_noPrecision {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin N → W) : orcPrecisionNorm P Q noPrecision w c = 0 := by
  rw [orcPrecisionNorm_def]; split_ifs <;> simp

/-- On codebooks with nonzero total importance weight, `orcPrecisionNorm ≤ mrcExpectedDist` under
`IsValidPrecision`. -/
theorem orcPrecisionNorm_le_mrcExpectedDist_of_sum_ne_zero {N : ℕ} [NeZero N] (P : Kernel W W)
    (Q : Measure W) {W_e : W → (Fin N → W) → Fin N → W} (hW_eps : IsValidPrecision W_e) (w : W)
    (c : Fin N → W) (hsum : ∑ i : Fin N, rnDensity P Q w (c i) ≠ 0) :
    orcPrecisionNorm P Q W_e w c ≤ mrcExpectedDist P Q w c := by
  rw [orcPrecisionNorm_def]; split_ifs with h
  · exact absurd h hsum
  · exact mrcExpectedPrecisionNorm_le_mrcExpectedDist P Q hW_eps w c

/-- Pointwise stream-ORC distortion functional at $w \in \mathcal{W}$ for threshold $\alpha(w)$
(`main.tex`, Section III line 146 and Section V lines 305–308). -/
def orcStreamDistortionBound (P : Kernel W W) (Q : Measure W) (L t : ℝ)
    (W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W) (α : W → ℝ) (w : W) : ℝ :=
  let M_w := orcStreamSize P Q t w
  have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
  (codebookMeasure Q M_w).real
    {c' : Fin M_w → W | α w < orcPrecisionNorm P Q (W_e M_w) w c'} + 4 * L * α w

/-- Definitional unfolding of `orcStreamDistortionBound`. -/
theorem orcStreamDistortionBound_def (P : Kernel W W) (Q : Measure W) (L t : ℝ)
    (W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W) (α : W → ℝ) (w : W) :
    orcStreamDistortionBound P Q L t W_e α w =
      let M_w := orcStreamSize P Q t w
      have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
      (codebookMeasure Q M_w).real
        {c' : Fin M_w → W | α w < orcPrecisionNorm P Q (W_e M_w) w c'} + 4 * L * α w := by rfl

/-- **Remark 3 (`main.tex`, line 170)**: for `noPrecision` ($W_\epsilon = 0$) and $\alpha = 0$,
`orcStreamDistortionBound` vanishes identically. -/
@[simp, grind =]
theorem orcStreamDistortionBound_noPrecision (P : Kernel W W) (Q : Measure W) (L t : ℝ) (w : W) :
    orcStreamDistortionBound P Q L t (fun _ ↦ noPrecision) (fun _ ↦ 0) w = 0 := by
  simp [orcStreamDistortionBound_def]

end StreamORCEncoder

end Papers.arxiv_2406_08193
