module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaoru Yoneda, Tsuyoshi Yoneda, "A
   sufficient condition for local limit theorem", arXiv:2412.15648,
   https://arxiv.org/abs/2412.15648. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2412_15648.FourierBounds
public import TauCeti.Analysis.Bochner.CharFun.Inversion

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Local Limit Theorem via Fourier Inversion

Formalizes the Key Lemma and Main Theorem of Section 2 in Yoneda–Yoneda, *A sufficient condition
for local limit theorem* (`arXiv:2412.15648`): `L¹(ℝ)` convergence of characteristic functions,
Fourier inversion and continuity of `Φ_N` for `N ≥ σ + 1`, uniform convergence of `Φ_N` to the
centered Gaussian density of variance `σ * γ`, and the probabilistic corollary for scaled i.i.d.
random variables.

## Main declarations

* `Papers.arxiv_2412_15648.key_lemma_tendsto_integral_sub` and
  `Papers.arxiv_2412_15648.key_lemma_tendsto_integral_sub_neg`: `L¹(ℝ)` convergence of
  `charFun (Φ_N)` to `y ↦ exp (-σ * γ * y^2 / 2)` (repaired Key Lemma `\label{key lemma}`).
* `Papers.arxiv_2412_15648.scaledIterConv_eq_charFunDensity` and
  `Papers.arxiv_2412_15648.continuous_scaledIterConv`: everywhere pointwise Fourier inversion
  formula and continuity of `Φ_N` for `N ≥ σ + 1`.
* `Papers.arxiv_2412_15648.local_limit_tendstoUniformly`: Main Theorem (`arXiv:2412.15648`,
  repaired with `1/(2π)` and variance `σ * γ`): uniform convergence of `scaledIterConv ρ σ N` to
  `gaussianPDFReal 0 ((σ * γ).toNNReal)`.
* `Papers.arxiv_2412_15648.local_limit_tendstoUniformly_of_paper_freq`: specialization to the
  paper's choice `C = T^(1 / σ_-) * (1 - γ_- * T^2)` with `σ_- = σ - δ`.
* `Papers.arxiv_2412_15648.local_limit_iid_sum`: combined probabilistic statement tying Section 1
  (`hasLaw_scaled_sum_eq_scaledIterConv`) to the uniform Gaussian local limit theorem.

## Source correspondence

* `main.tex` lines 364–399 (frequency condition, Main Theorem, and
  Key Lemma `\label{key lemma}`)
* `main.tex` lines 400–513 (dominated convergence proof of Key
  Lemma)

## Formalization Notes

* `main.tex`:388 states the limit `√(2π / γ) * exp (-x^2 / (2γ))`, omitting the `1 / (2π)`
  Fourier inversion factor and the scaling factor `σ` from `h_N = √(σ / N)`. The true limit has
  variance `σ * γ`, namely `gaussianPDFReal 0 ((σ * γ).toNNReal) x`, which equals
  `(√(2πσγ))⁻¹ * exp (-x^2 / (2σγ))`.
* `main.tex`:397 omits subscript `N` on `\hat\Phi` and omits `σ` in
  `e^{-γ y^2 / 2}`; the true `L¹` limit of `charFun (Φ_N)` is `exp (-σ * γ * y^2 / 2)`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Convolution Topology NNReal ENNReal

namespace Papers.arxiv_2412_15648

section KeyLemma

private theorem norm_cexp_neg_half_var_sq (a y : ℝ) :
    ‖Complex.exp (-((a : ℂ) * (y : ℂ) ^ 2 / 2))‖ = Real.exp (-(a / 2) * y ^ 2) := by
  have hcast : -((a : ℂ) * (y : ℂ) ^ 2 / 2) = (((-(a / 2) * y ^ 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hcast, Complex.norm_exp, Complex.ofReal_re]

/-- Key Lemma (`\label{key lemma}`, corrected with `Φ_N` and scaling `σ`): the characteristic
functions of `Φ_N` converge in `L¹(ℝ)` to `y ↦ exp (-σ * γ * y^2 / 2)`. -/
theorem key_lemma_tendsto_integral_sub {σ : ℕ} (hσ : 1 ≤ σ) {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1) (hρ_mean : ∫ x, x * ρ x = 0)
    (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) {σ_ : ℝ} (hσ_pos : 0 < σ_)
    (hσ_lt : σ_ < σ) {T C : ℝ} (hT : 0 < T)
    (hfreq : ∀ t, T < t →
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (-t)‖ ≤ C / t ^ (1 / σ_)) :
    Tendsto (fun N : ℕ ↦
        ∫ y : ℝ, ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ N x)) y -
          Complex.exp (-((σ : ℂ) * ((∫ x, x ^ 2 * ρ x : ℝ) : ℂ) * (y : ℂ) ^ 2 / 2))‖)
      atTop (𝓝 0) := by
  set γ := ∫ x, x ^ 2 * ρ x
  have hγ : 0 < γ := second_moment_pos hρ_nn hρ_mass hρ_var
  have ha : 0 < (σ : ℝ) * γ := mul_pos (Nat.cast_pos.mpr hσ) hγ
  obtain ⟨M, hM_int, hM_bd⟩ := exists_dominating_L1_bound hσ hρ_int hρ_nn hρ_mass hρ_mean hρ_var
    hσ_pos hσ_lt hT hfreq
  let g : ℝ → ℂ := fun y ↦ Complex.exp (-((σ : ℂ) * (γ : ℂ) * (y : ℂ) ^ 2 / 2))
  have hg_norm_int : Integrable fun y : ℝ ↦ ‖g y‖ := by
    have hnorm_eq : (fun y : ℝ ↦ ‖g y‖) = fun y ↦ Real.exp (-(((σ : ℝ) * γ) / 2) * y ^ 2) := by
      ext y
      dsimp only [g]
      have hc : (σ : ℂ) * (γ : ℂ) = (((σ : ℝ) * γ : ℝ) : ℂ) := by push_cast; ring
      rw [hc, norm_cexp_neg_half_var_sq]
    rw [hnorm_eq]
    simpa [neg_mul] using integrable_exp_neg_mul_sq (half_pos ha)
  have hB_int : Integrable fun y : ℝ ↦ M y + ‖g y‖ := hM_int.add hg_norm_int
  let F : ℕ → ℝ → ℝ := fun n y ↦
    ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ (n + σ) x)) y - g y‖
  have h_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    have hN : 1 ≤ n + σ := le_trans hσ (Nat.le_add_left σ n)
    have : IsProbabilityMeasure
        (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ (n + σ) x)) :=
      isProbabilityMeasure_withDensity_ofReal (integrable_scaledIterConv hρ_int hσ hN)
        (scaledIterConv_nonneg hρ_nn σ (n + σ))
        (integral_scaledIterConv_eq_one hρ_int hρ_mass hσ hN)
    have hcf_cont : Continuous
        (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ (n + σ) x))) :=
      continuous_charFun
    exact (hcf_cont.sub (by dsimp only [g]; fun_prop)).norm.aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ y : ℝ ∂volume, ‖F n y‖ ≤ M y + ‖g y‖ := by
    intro n
    refine .of_forall fun y ↦ ?_
    dsimp only [F]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ (n + σ) x)) y -
            g y‖
        ≤ ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ (n + σ) x)) y‖ +
            ‖g y‖ := norm_sub_le _ _
      _ ≤ M y + ‖g y‖ := add_le_add (hM_bd (n + σ) (Nat.le_add_left σ n) y) le_rfl
  have h_lim : ∀ᵐ y : ℝ ∂volume, Tendsto (fun n : ℕ ↦ F n y) atTop (𝓝 0) := by
    refine .of_forall fun y ↦ ?_
    have hpt := (tendsto_charFun_scaledIterConv hρ_int hρ_nn hρ_mass hρ_mean hρ_var hσ y).comp
      (tendsto_add_atTop_nat σ)
    have hsub := hpt.sub_const (g y)
    have hnorm := hsub.norm
    simpa [F, g, γ, Function.comp_apply, sub_self, norm_zero] using hnorm
  have htend_shift :=
    tendsto_integral_of_dominated_convergence (fun y ↦ M y + ‖g y‖) h_meas hB_int h_bound h_lim
  simp only [integral_zero] at htend_shift
  exact (tendsto_add_atTop_iff_nat σ).mp htend_shift

/-- Frequency-negated variant of `key_lemma_tendsto_integral_sub`, corresponding directly to
`\hat\Phi_N(y) = charFun (Φ_N) (-y)`. -/
theorem key_lemma_tendsto_integral_sub_neg {σ : ℕ} (hσ : 1 ≤ σ) {ρ : ℝ → ℝ}
    (hρ_int : Integrable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1)
    (hρ_mean : ∫ x, x * ρ x = 0) (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x)
    {σ_ : ℝ} (hσ_pos : 0 < σ_) (hσ_lt : σ_ < σ) {T C : ℝ} (hT : 0 < T)
    (hfreq : ∀ t, T < t →
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (-t)‖ ≤ C / t ^ (1 / σ_)) :
    Tendsto (fun N : ℕ ↦
        ∫ y : ℝ, ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ N x))
            (-y) -
          Complex.exp (-((σ : ℂ) * ((∫ x, x ^ 2 * ρ x : ℝ) : ℂ) * (y : ℂ) ^ 2 / 2))‖)
      atTop (𝓝 0) := by
  have hmain := key_lemma_tendsto_integral_sub hσ hρ_int hρ_nn hρ_mass hρ_mean hρ_var
    hσ_pos hσ_lt hT hfreq
  refine hmain.congr fun N ↦ ?_
  rw [← integral_neg_eq_self _ volume]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp

end KeyLemma

section FourierInversionAndMainTheorem

private theorem integrable_charFun_iterConv_scaleDensity {σ m : ℕ} (hσ : 1 ≤ σ) (hm : σ ≤ m)
    {ρ : ℝ → ℝ} (hρ_int : Integrable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1)
    {σ_ : ℝ} (hσ_pos : 0 < σ_) (hσ_lt : σ_ < σ) {T C c : ℝ} (hT : 0 < T) (hc : 0 < c)
    (hfreq : ∀ t, T < t →
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (-t)‖ ≤ C / t ^ (1 / σ_)) :
    Integrable
      (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (iterConv (scaleDensity ρ c) m x))) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_ofReal hρ_int hρ_nn hρ_mass
  have hm1 : 1 ≤ m := hσ.trans hm
  let f := scaleDensity ρ c
  have hf_int : Integrable f := integrable_scaleDensity hρ_int hc.ne'
  have hf_nn : ∀ x, 0 ≤ f x := scaleDensity_nonneg hρ_nn hc.le
  let μ_m := volume.withDensity fun x ↦ ENNReal.ofReal (iterConv f m x)
  have hm_int : Integrable (iterConv f m) := integrable_iterConv hf_int m
  have hm_nn : ∀ x, 0 ≤ iterConv f m x := iterConv_nonneg hf_nn m
  have hm_mass : ∫ x, iterConv f m x = 1 :=
    integral_iterConv_eq_one hf_int (by rw [integral_scaleDensity hc, hρ_mass]) hm1
  have : IsProbabilityMeasure μ_m := isProbabilityMeasure_withDensity_ofReal hm_int hm_nn hm_mass
  set C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hfreq' : ∀ t : ℝ, T < t → ‖charFun μ t‖ ≤ C' / t ^ (1 / σ_) := by
    intro t ht
    rw [← Complex.norm_conj, ← charFun_neg]
    exact (hfreq t ht).trans (div_le_div_of_nonneg_right (le_max_left C 1)
      (Real.rpow_nonneg (hT.trans ht).le _))
  let R := T / c
  have hR : 0 < R := div_pos hT hc
  let B := (C' / c ^ (1 / σ_)) ^ (σ : ℝ)
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (div_nonneg hC'.le (Real.rpow_nonneg hc.le _)) _
  let M₀ : ℝ → ℝ := fun y ↦ if |y| ≤ R then 1 else B * |y| ^ (-((σ : ℝ) / σ_))
  have hM₀_int : Integrable M₀ := by
    have h_ioi : IntegrableOn (fun y : ℝ ↦ B * y ^ (-((σ : ℝ) / σ_))) (Ioi R) := by
      refine (integrableOn_Ioi_rpow_of_lt ?_ hR).const_mul B
      rw [neg_lt_neg_iff]
      exact (one_lt_div hσ_pos).mpr hσ_lt
    have h_abs : Integrable (fun y : ℝ ↦
        (Ioi R).indicator (fun t ↦ B * t ^ (-((σ : ℝ) / σ_))) |y|) := by
      have hpos_int : Integrable (fun y : ℝ ↦
          (Ioi R).indicator (fun t ↦ B * t ^ (-((σ : ℝ) / σ_))) y) :=
        (integrable_indicator_iff measurableSet_Ioi).mpr h_ioi
      have hneg_int : Integrable (fun y : ℝ ↦
          (Ioi R).indicator (fun t ↦ B * t ^ (-((σ : ℝ) / σ_))) (-y)) :=
        hpos_int.comp_neg
      refine (hpos_int.add hneg_int).mono' ?_ (.of_forall fun y ↦ ?_)
      · exact ((measurable_const.mul (measurable_id.pow_const _)).indicator
          measurableSet_Ioi).comp continuous_abs.measurable |>.aestronglyMeasurable
      · have hnn_ind : ∀ z : ℝ, 0 ≤ (Ioi R).indicator (fun t ↦ B * t ^ (-((σ : ℝ) / σ_))) z := by
          intro z
          by_cases hz : z ∈ Ioi R
          · rw [indicator_of_mem hz]
            exact mul_nonneg hB_nn (Real.rpow_nonneg (hR.trans hz).le _)
          · rw [indicator_of_notMem hz]
        rw [Real.norm_of_nonneg (hnn_ind |y|), Pi.add_apply]
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
          linarith [hnn_ind (-y)]
        · rw [abs_of_nonpos hy]
          linarith [hnn_ind y]
    have h_icc : Integrable ((Icc (-R) R).indicator fun _ : ℝ ↦ (1 : ℝ)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
    refine (h_icc.add h_abs).congr (.of_forall fun y ↦ ?_)
    dsimp only [M₀, Pi.add_apply]
    by_cases hy : |y| ≤ R
    · rw [indicator_of_mem (abs_le.mp hy), indicator_of_notMem (not_lt.mpr hy), add_zero]
      simp only [hy, ↓reduceIte]
    · have hy_gt : R < |y| := not_le.mp hy
      have hy_nmem : y ∉ Icc (-R) R := fun h ↦ hy (abs_le.mpr h)
      rw [indicator_of_notMem hy_nmem, indicator_of_mem hy_gt, zero_add]
      simp only [hy, ↓reduceIte]
  have hcf_cont : Continuous (charFun μ_m) := continuous_charFun
  refine hM₀_int.mono' hcf_cont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hcf : charFun μ_m y = (charFun μ (c * y)) ^ m := by
    rw [charFun_withDensity_iterConv hf_int hf_nn hm1 y, charFun_scaleDensity hc y]
  rw [hcf, norm_pow]
  by_cases hy : |y| ≤ R
  · simp only [M₀, hy, ↓reduceIte]
    exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
  · push Not at hy
    simp only [M₀, not_le.mpr hy, ↓reduceIte]
    have hy_pos : 0 < |y| := hR.trans hy
    have hcy : T < c * |y| := by
      have : c * R < c * |y| := mul_lt_mul_of_pos_left hy hc
      rwa [show c * R = T by dsimp only [R]; field_simp [hc.ne']] at this
    have hsymm : ‖charFun μ (c * y)‖ = ‖charFun μ (c * |y|)‖ := by
      rcases le_total 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0]
      · rw [abs_of_nonpos hy0, mul_neg, charFun_neg, Complex.norm_conj]
    have hbd := hfreq' (c * |y|) hcy
    rw [← hsymm] at hbd
    have h1 : ‖charFun μ (c * y)‖ ^ m ≤ ‖charFun μ (c * y)‖ ^ σ :=
      pow_le_pow_of_le_one (norm_nonneg _) (norm_charFun_le_one _) hm
    have h2 : ‖charFun μ (c * y)‖ ^ σ ≤ (C' / (c * |y|) ^ (1 / σ_)) ^ σ :=
      pow_le_pow_left₀ (norm_nonneg _) hbd σ
    refine (h1.trans h2).trans_eq ?_
    have hc_pow_pos : 0 < c ^ (1 / σ_) := Real.rpow_pos_of_pos hc _
    have hy_pow_pos : 0 < |y| ^ (1 / σ_) := Real.rpow_pos_of_pos hy_pos _
    dsimp only [B]
    rw [← Real.rpow_natCast (C' / _), Real.mul_rpow hc.le (abs_nonneg y),
      Real.div_rpow hC'.le (mul_pos hc_pow_pos hy_pow_pos).le,
      Real.mul_rpow hc_pow_pos.le hy_pow_pos.le,
      Real.div_rpow hC'.le hc_pow_pos.le]
    have hy_exp : (|y| ^ (1 / σ_)) ^ (σ : ℝ) = |y| ^ ((σ : ℝ) / σ_) := by
      rw [← Real.rpow_mul (abs_nonneg y)]
      congr 1
      ring
    rw [hy_exp, Real.rpow_neg (abs_nonneg y), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      mul_inv]
    ring

private theorem ae_eq_charFunDensity_of_integrable {g : ℝ → ℝ} (hg_int : Integrable g)
    (hg_nn : ∀ x, 0 ≤ g x)
    (hcf : Integrable (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (g x)))) :
    g =ᵐ[volume] (volume.withDensity fun x ↦ ENNReal.ofReal (g x)).charFunDensity := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nn)]
    exact ENNReal.ofReal_lt_top⟩
  have heq_m := Measure.eq_withDensity_charFunDensity (μ := μ) hcf
  have h_ae := (withDensity_eq_iff_of_sigmaFinite
    hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Measure.continuous_charFunDensity (μ := μ)).measurable.aemeasurable.ennreal_ofReal).mp heq_m
  filter_upwards [h_ae] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (hg_nn x) (Measure.charFunDensity_nonneg (μ := μ) x)).mp hx

/-- For every `N ≥ σ + 1`, `scaledIterConv ρ σ N` is continuous everywhere on `ℝ`. -/
theorem continuous_scaledIterConv {σ N : ℕ} (hσ : 1 ≤ σ) (hN : σ + 1 ≤ N) {ρ : ℝ → ℝ}
    (hρ_int : Integrable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1)
    {σ_ : ℝ} (hσ_pos : 0 < σ_) (hσ_lt : σ_ < σ) {T C : ℝ} (hT : 0 < T)
    (hfreq : ∀ t, T < t →
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (-t)‖ ≤ C / t ^ (1 / σ_)) :
    Continuous (scaledIterConv ρ σ N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ N)
  have hm_ge : σ ≤ m := by omega
  have hm1 : 1 ≤ m := hσ.trans hm_ge
  have hN1 : 1 ≤ m + 1 := by omega
  have hc : 0 < stepScale σ (m + 1) := stepScale_pos hσ hN1
  let f := scaleDensity ρ (stepScale σ (m + 1))
  have hf_int : Integrable f := integrable_scaleDensity hρ_int hc.ne'
  have hf_nn : ∀ x, 0 ≤ f x := scaleDensity_nonneg hρ_nn hc.le
  let μ_m := volume.withDensity fun x ↦ ENNReal.ofReal (iterConv f m x)
  have hm_int : Integrable (iterConv f m) := integrable_iterConv hf_int m
  have hm_nn : ∀ x, 0 ≤ iterConv f m x := iterConv_nonneg hf_nn m
  have hm_mass : ∫ x, iterConv f m x = 1 :=
    integral_iterConv_eq_one hf_int (by rw [integral_scaleDensity hc, hρ_mass]) hm1
  have : IsProbabilityMeasure μ_m := isProbabilityMeasure_withDensity_ofReal hm_int hm_nn hm_mass
  have hcf_int : Integrable (charFun μ_m) :=
    integrable_charFun_iterConv_scaleDensity hσ hm_ge hρ_int hρ_nn hρ_mass hσ_pos hσ_lt hT hc hfreq
  have hae : iterConv f m =ᵐ[volume] μ_m.charFunDensity :=
    ae_eq_charFunDensity_of_integrable hm_int hm_nn hcf_int
  have hconv_eq : scaledIterConv ρ σ (m + 1) =
      μ_m.charFunDensity ⋆[ContinuousLinearMap.mul ℝ ℝ] f := by
    rw [scaledIterConv_def, iterConv_succ_of_pos f hm1]
    exact convolution_congr (L := ContinuousLinearMap.mul ℝ ℝ) hae (.of_forall fun _ ↦ rfl)
  rw [hconv_eq]
  refine BddAbove.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℝ) ?_
    (Measure.continuous_charFunDensity (μ := μ_m)) hf_int
  refine ⟨(2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ_m t‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [Real.norm_of_nonneg (Measure.charFunDensity_nonneg (μ := μ_m) x)]
  exact Measure.charFunDensity_le μ_m x

/-- Everywhere pointwise Fourier inversion formula for `Φ_N` when `N ≥ σ + 1`. -/
theorem scaledIterConv_eq_charFunDensity {σ N : ℕ} (hσ : 1 ≤ σ) (hN : σ + 1 ≤ N) {ρ : ℝ → ℝ}
    (hρ_int : Integrable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1)
    {σ_ : ℝ} (hσ_pos : 0 < σ_) (hσ_lt : σ_ < σ) {T C : ℝ} (hT : 0 < T)
    (hfreq : ∀ t, T < t →
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (-t)‖ ≤ C / t ^ (1 / σ_))
    (x : ℝ) :
    scaledIterConv ρ σ N x =
      (volume.withDensity fun y ↦ ENNReal.ofReal (scaledIterConv ρ σ N y)).charFunDensity x := by
  have hN1 : 1 ≤ N := by omega
  have hN_ge : σ ≤ N := by omega
  have hcont_left : Continuous (scaledIterConv ρ σ N) :=
    continuous_scaledIterConv hσ hN hρ_int hρ_nn hρ_mass hσ_pos hσ_lt hT hfreq
  have hc : 0 < stepScale σ N := stepScale_pos hσ hN1
  let μ_N := volume.withDensity fun y ↦ ENNReal.ofReal (scaledIterConv ρ σ N y)
  have h_int : Integrable (scaledIterConv ρ σ N) := integrable_scaledIterConv hρ_int hσ hN1
  have h_nn : ∀ y, 0 ≤ scaledIterConv ρ σ N y := scaledIterConv_nonneg hρ_nn σ N
  have h_mass : ∫ y, scaledIterConv ρ σ N y = 1 :=
    integral_scaledIterConv_eq_one hρ_int hρ_mass hσ hN1
  have : IsProbabilityMeasure μ_N := isProbabilityMeasure_withDensity_ofReal h_int h_nn h_mass
  have hcf_int : Integrable (charFun μ_N) := by
    dsimp only [μ_N]
    simp_rw [scaledIterConv_def]
    exact integrable_charFun_iterConv_scaleDensity hσ hN_ge hρ_int hρ_nn hρ_mass hσ_pos hσ_lt hT
      hc hfreq
  have hae : scaledIterConv ρ σ N =ᵐ[volume] μ_N.charFunDensity :=
    ae_eq_charFunDensity_of_integrable h_int h_nn hcf_int
  have h_eq : scaledIterConv ρ σ N = μ_N.charFunDensity :=
    (Continuous.ae_eq_iff_eq (μ := volume) hcont_left
      (Measure.continuous_charFunDensity (μ := μ_N))).mp hae
  exact congrFun h_eq x

private theorem gaussianPDFReal_eq_charFunDensity {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 v x = (gaussianReal 0 v).charFunDensity x := by
  have hv_pos : (0 : ℝ) < v := hv.bot_lt
  have hcf_int : Integrable (charFun (gaussianReal 0 v)) := by
    have hnorm_int : Integrable fun t : ℝ ↦ Real.exp (-((v : ℝ) / 2) * t ^ 2) := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq (half_pos hv_pos)
    have hcf_cont : Continuous (charFun (gaussianReal 0 v)) := continuous_charFun
    refine hnorm_int.mono' hcf_cont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    exact (norm_cexp_neg_half_var_sq (v : ℝ) t).le
  have h_meas :
      gaussianReal 0 v = volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v y) := by
    rw [gaussianReal_of_var_ne_zero 0 hv, gaussianPDF_def]
  have hae : gaussianPDFReal 0 v =ᵐ[volume] (gaussianReal 0 v).charFunDensity := by
    have heq_m :=
      h_meas.symm.trans (Measure.eq_withDensity_charFunDensity (μ := gaussianReal 0 v) hcf_int)
    have h_m1 : AEMeasurable (fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v y)) volume :=
      (measurable_gaussianPDFReal 0 v).aemeasurable.ennreal_ofReal
    have h_m2 :
        AEMeasurable (fun y ↦ ENNReal.ofReal ((gaussianReal 0 v).charFunDensity y)) volume :=
      (Measure.continuous_charFunDensity
        (μ := gaussianReal 0 v)).measurable.aemeasurable.ennreal_ofReal
    have hae' := (withDensity_eq_iff_of_sigmaFinite h_m1 h_m2).mp heq_m
    filter_upwards [hae'] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff (gaussianPDFReal_nonneg 0 v y)
      (Measure.charFunDensity_nonneg (μ := gaussianReal 0 v) y)).mp hy
  have hcont_g : Continuous (gaussianPDFReal 0 v) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have h_eq : gaussianPDFReal 0 v = (gaussianReal 0 v).charFunDensity :=
    (Continuous.ae_eq_iff_eq (μ := volume) hcont_g
      (Measure.continuous_charFunDensity (μ := gaussianReal 0 v))).mp hae
  exact congrFun h_eq x

/-- Main Theorem (`arXiv:2412.15648`, repaired): under the integrability, centering, finite
second-moment, and high-frequency decay hypotheses, the convolved rescaled densities `Φ_N`
converge uniformly on `ℝ` to the centered Gaussian density of variance `σ * γ`. -/
theorem local_limit_tendstoUniformly {σ : ℕ} (hσ : 1 ≤ σ) {ρ : ℝ → ℝ} (hρ_int : Integrable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1) (hρ_mean : ∫ x, x * ρ x = 0)
    (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) {σ_ : ℝ} (hσ_pos : 0 < σ_)
    (hσ_lt : σ_ < σ) {T C : ℝ} (hT : 0 < T)
    (hfreq : ∀ t, T < t →
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (-t)‖ ≤ C / t ^ (1 / σ_)) :
    TendstoUniformly (scaledIterConv ρ σ)
      (gaussianPDFReal 0 ((σ : ℝ) * ∫ x, x ^ 2 * ρ x).toNNReal) atTop := by
  set γ := ∫ x, x ^ 2 * ρ x
  have hγ : 0 < γ := second_moment_pos hρ_nn hρ_mass hρ_var
  set v : ℝ≥0 := ((σ : ℝ) * γ).toNNReal
  have hv_pos : 0 < (σ : ℝ) * γ := mul_pos (Nat.cast_pos.mpr hσ) hγ
  have hv_coe : (v : ℝ) = (σ : ℝ) * γ := Real.coe_toNNReal _ hv_pos.le
  have hv_ne : v ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hv_coe
    linarith
  have hcf_G_int : Integrable (charFun (gaussianReal 0 v)) := by
    have hnorm_int : Integrable fun t : ℝ ↦ Real.exp (-((v : ℝ) / 2) * t ^ 2) := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq (half_pos (hv_coe ▸ hv_pos))
    have hcf_cont : Continuous (charFun (gaussianReal 0 v)) := continuous_charFun
    refine hnorm_int.mono' hcf_cont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    exact (norm_cexp_neg_half_var_sq (v : ℝ) t).le
  have hL1 := key_lemma_tendsto_integral_sub hσ hρ_int hρ_nn hρ_mass hρ_mean hρ_var
    hσ_pos hσ_lt hT hfreq
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hδ : 0 < 2 * Real.pi * ε := by positivity
  have hev1 := hL1.eventually (gt_mem_nhds hδ)
  rw [eventually_atTop] at hev1
  obtain ⟨N₁, hN₁⟩ := hev1
  rw [eventually_atTop]
  refine ⟨max N₁ (σ + 1), fun N hN x ↦ ?_⟩
  have hN_ge1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN_ge_σ : σ + 1 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNσ : σ ≤ N := by omega
  have h_inv_N := scaledIterConv_eq_charFunDensity hσ hN_ge_σ hρ_int hρ_nn hρ_mass
    hσ_pos hσ_lt hT hfreq x
  have h_inv_G := gaussianPDFReal_eq_charFunDensity hv_ne x
  let μ_N := volume.withDensity fun y ↦ ENNReal.ofReal (scaledIterConv ρ σ N y)
  have : IsProbabilityMeasure μ_N := isProbabilityMeasure_withDensity_ofReal
    (integrable_scaledIterConv hρ_int hσ hN1) (scaledIterConv_nonneg hρ_nn σ N)
    (integral_scaledIterConv_eq_one hρ_int hρ_mass hσ hN1)
  have hc : 0 < stepScale σ N := stepScale_pos hσ hN1
  have hcf_N_int : Integrable (charFun μ_N) := by
    dsimp only [μ_N]
    simp_rw [scaledIterConv_def]
    exact integrable_charFun_iterConv_scaleDensity hσ hNσ hρ_int hρ_nn hρ_mass hσ_pos hσ_lt hT
      hc hfreq
  have h_diff_eq : gaussianPDFReal 0 v x - scaledIterConv ρ σ N x =
      (2 * Real.pi)⁻¹ *
        (∫ t : ℝ, Complex.exp (-(t * x * Complex.I)) *
          (charFun (gaussianReal 0 v) t - charFun μ_N t)).re := by
    rw [h_inv_G, h_inv_N, Measure.charFunDensity_def, Measure.charFunDensity_def]
    have hiG := (Measure.integrable_cexp_mul_charFun_iff (μ := gaussianReal 0 v) x).mpr hcf_G_int
    have hiN := (Measure.integrable_cexp_mul_charFun_iff (μ := μ_N) x).mpr hcf_N_int
    rw [← mul_sub, ← Complex.sub_re, ← integral_sub hiG hiN]
    congr 2
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    ring
  rw [Real.dist_eq, h_diff_eq, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  have h_re_le : |(∫ t : ℝ, Complex.exp (-(t * x * Complex.I)) *
      (charFun (gaussianReal 0 v) t - charFun μ_N t)).re| ≤
      ∫ t : ℝ, ‖charFun μ_N t -
        Complex.exp (-((σ : ℂ) * (γ : ℂ) * (t : ℂ) ^ 2 / 2))‖ := by
    calc |(∫ t : ℝ, Complex.exp (-(t * x * Complex.I)) *
          (charFun (gaussianReal 0 v) t - charFun μ_N t)).re|
        ≤ ‖∫ t : ℝ, Complex.exp (-(t * x * Complex.I)) *
            (charFun (gaussianReal 0 v) t - charFun μ_N t)‖ := Complex.abs_re_le_norm _
      _ ≤ ∫ t : ℝ, ‖Complex.exp (-(t * x * Complex.I)) *
            (charFun (gaussianReal 0 v) t - charFun μ_N t)‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, ‖charFun μ_N t -
            Complex.exp (-((σ : ℂ) * (γ : ℂ) * (t : ℂ) ^ 2 / 2))‖ := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only
          have hexp : ‖Complex.exp (-(t * x * Complex.I))‖ = 1 := by
            rw [Complex.norm_exp]
            simp
          rw [norm_mul, hexp, one_mul, norm_sub_rev, charFun_gaussianReal, Complex.ofReal_zero,
            mul_zero, zero_mul, zero_sub, hv_coe]
          congr 2
          push_cast
          ring
  have hlt := hN₁ N hN_ge1
  have hmul := mul_lt_mul_of_pos_left (h_re_le.trans_lt hlt)
    (by positivity : 0 < (2 * Real.pi)⁻¹)
  refine hmul.trans_eq ?_
  field_simp [Real.pi_ne_zero]

/-- Specialization of `local_limit_tendstoUniformly` to the paper's explicit constant
`C = T^(1 / (σ - δ)) * (1 - γ_- * T^2)` (`\eqref{frequency condition}` in `main.tex`). -/
theorem local_limit_tendstoUniformly_of_paper_freq {σ : ℕ} (hσ : 1 ≤ σ) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : δ < σ) {ρ : ℝ → ℝ} (hρ_int : Integrable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_mass : ∫ x, ρ x = 1) (hρ_mean : ∫ x, x * ρ x = 0)
    (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x) {γ_ T : ℝ} (hT : 0 < T)
    (hfreq : ∀ t, T < t →
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (-t)‖ ≤
        T ^ (1 / ((σ : ℝ) - δ)) * (1 - γ_ * T ^ 2) / t ^ (1 / ((σ : ℝ) - δ))) :
    TendstoUniformly (scaledIterConv ρ σ)
      (gaussianPDFReal 0 ((σ : ℝ) * ∫ x, x ^ 2 * ρ x).toNNReal) atTop :=
  local_limit_tendstoUniformly hσ hρ_int hρ_nn hρ_mass hρ_mean hρ_var (sub_pos.mpr hδ_lt)
    (sub_lt_self _ hδ_pos) hT hfreq

/-- Probabilistic local limit theorem connecting Section 1 and Section 2: for a triangular array
`X N i` (`i : Fin N`) of i.i.d. real random variables with common density `ρ`, each normalized sum
`h_N * ∑ i, X N i` has density `scaledIterConv ρ σ N`, and these densities converge uniformly on
`ℝ` to the centered Gaussian density of variance `σ * γ`. -/
theorem local_limit_iid_sum {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {σ : ℕ} (hσ : 1 ≤ σ)
    {ρ : ℝ → ℝ} (hρ_int : Integrable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_mass : ∫ x, ρ x = 1)
    (hρ_mean : ∫ x, x * ρ x = 0) (hρ_var : Integrable fun x ↦ x ^ 2 * ρ x)
    {σ_ : ℝ} (hσ_pos : 0 < σ_) (hσ_lt : σ_ < σ) {T C : ℝ} (hT : 0 < T)
    (hfreq : ∀ t, T < t →
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (-t)‖ ≤ C / t ^ (1 / σ_))
    (X : ∀ N : ℕ, Fin N → Ω N → ℝ) (hind : ∀ N : ℕ, iIndepFun (X N) (P N))
    (hlaw : ∀ N : ℕ, ∀ i : Fin N,
      HasLaw (X N i) (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) (P N)) :
    (∀ N : ℕ, 1 ≤ N →
      HasLaw (fun ω ↦ stepScale σ N * ∑ i : Fin N, X N i ω)
        (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv ρ σ N x)) (P N)) ∧
    TendstoUniformly (scaledIterConv ρ σ)
      (gaussianPDFReal 0 ((σ : ℝ) * ∫ x, x ^ 2 * ρ x).toNNReal) atTop :=
  ⟨fun N hN ↦ hasLaw_scaled_sum_eq_scaledIterConv hρ_int hρ_nn hσ hN (hind N) (hlaw N),
    local_limit_tendstoUniformly hσ hρ_int hρ_nn hρ_mass hρ_mean hρ_var hσ_pos hσ_lt hT hfreq⟩

end FourierInversionAndMainTheorem

end Papers.arxiv_2412_15648
