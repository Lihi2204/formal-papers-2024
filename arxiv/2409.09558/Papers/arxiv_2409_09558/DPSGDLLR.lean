module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie J. Su, "A Statistical Viewpoint on
   Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem",
   arXiv:2409.09558 (v2), https://arxiv.org/abs/2409.09558. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09558.DPSGD

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.CentralLimitTheorem.Lindeberg
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# DP-SGD Mixture Likelihood-Ratio Bounds and Lindeberg CLT Infrastructure

This module provides the likelihood-ratio density representation, Neyman–Pearson trade-off bounds,
and Lindeberg–Feller Central Limit Theorem convergence for log-likelihood ratio partial sums used in
`Papers.arxiv_2409_09558.DPSGDCLT`, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_09558.dpSgdAlt`: single-step subsampled Gaussian mixture distribution
  $(1 - p)\mathcal{N}(0, 1) + p\mathcal{N}(1 / \sigma, 1)$.
- `Papers.arxiv_2409_09558.dpSgd_tradeOff_bounds`: Neyman–Pearson sandwich bounds on the product
  trade-off function in terms of log-likelihood ratio sum CDFs.
- `Papers.arxiv_2409_09558.tendsto_cdf_dpSgdLLR₁_sum`: Lindeberg–Feller CLT convergence for row
  log-likelihood ratio partial sums.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_09558

public section

section DPSGDLLRInfra

/-- Single-step alternative distribution
$(1 - p)\mathcal{N}(0, 1) + p\mathcal{N}(1 / \sigma, 1)$ for subsampled DP-SGD. -/
noncomputable def dpSgdAlt (p σ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • gaussianReal 0 1 + ENNReal.ofReal p • gaussianReal (1 / σ) 1

/-- Definitional expansion of `dpSgdAlt p σ`. -/
lemma dpSgdAlt_def (p σ : ℝ) :
    dpSgdAlt p σ =
      ENNReal.ofReal (1 - p) • gaussianReal 0 1 + ENNReal.ofReal p • gaussianReal (1 / σ) 1 := by
  rfl

/-- `dpSgdAlt p σ` is a probability measure whenever $p \in [0, 1]$. -/
lemma isProbabilityMeasure_dpSgdAlt {p σ : ℝ} (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (dpSgdAlt p σ) :=
  ⟨by
    rw [dpSgdAlt, add_apply, smul_apply, smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]⟩

/-- Measurability of the single-step DP-SGD log-likelihood ratio `dpSgdLLR₁ p σ`. -/
lemma measurable_dpSgdLLR₁ (p σ : ℝ) : Measurable (dpSgdLLR₁ p σ) := by
  rw [show dpSgdLLR₁ p σ =
      fun x ↦ Real.log (1 - p + p * Real.exp (x / σ - 1 / (2 * σ ^ 2))) from
    funext (dpSgdLLR₁_def p σ)]
  exact Real.measurable_log.comp (measurable_const.add (measurable_const.mul
    (Real.measurable_exp.comp ((measurable_id.div_const σ).sub_const (1 / (2 * σ ^ 2))))))

/-- Exponential identity $\exp(\ell_{p,\sigma}^{(1)}(x)) = 1 - p + p e^{x/\sigma - 1/(2\sigma^2)}$
for $p \in (0, 1)$. -/
lemma exp_dpSgdLLR₁ {p σ : ℝ} (hp : p ∈ Set.Ioo 0 1) (x : ℝ) :
    Real.exp (dpSgdLLR₁ p σ x) = (1 - p) + p * Real.exp (x / σ - 1 / (2 * σ ^ 2)) := by
  rw [dpSgdLLR₁_def]
  have hpos : 0 < (1 - p) + p * Real.exp (x / σ - 1 / (2 * σ ^ 2)) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hp.2)
      (mul_nonneg hp.1.le (Real.exp_pos _).le)
  exact Real.exp_log hpos

/-- Density representation of `dpSgdAlt p σ` with respect to $\mathcal{N}(0, 1)$. -/
lemma dpSgdAlt_eq_withDensity {p σ : ℝ} (hp : p ∈ Set.Ioo 0 1) (hσ : 0 < σ) :
    dpSgdAlt p σ =
      (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (dpSgdLLR₁ p σ x))) := by
  refine Measure.ext fun s hs ↦ ?_
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (dpSgdLLR₁ p σ x))
  have hf_meas : Measurable f := (measurable_dpSgdLLR₁ p σ).exp.ennreal_ofReal
  have hwd : ((gaussianReal 0 1).withDensity f) s =
      ∫⁻ x, s.indicator (fun x ↦ gaussianPDF 0 1 x * f x) x := by
    rw [withDensity_apply _ hs, ← lintegral_indicator hs,
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1)
        (hf_meas.indicator hs)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  have hcongr : ∀ x : ℝ,
      s.indicator (fun x ↦ gaussianPDF 0 1 x * f x) x =
        ENNReal.ofReal (1 - p) * s.indicator (gaussianPDF 0 1) x +
          ENNReal.ofReal p * s.indicator (gaussianPDF (1 / σ) 1) x := fun x ↦ by
    by_cases hx : x ∈ s
    · simp only [hx, indicator_of_mem, f, gaussianPDF_def]
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x), exp_dpSgdLLR₁ hp x,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hp.2.le), ← ENNReal.ofReal_mul hp.1.le,
        ← ENNReal.ofReal_add
          (mul_nonneg (sub_nonneg.mpr hp.2.le) (gaussianPDFReal_nonneg 0 1 x))
          (mul_nonneg hp.1.le (gaussianPDFReal_nonneg (1 / σ) 1 x))]
      congr 1
      have hpdf : gaussianPDFReal 0 1 x * Real.exp (x / σ - 1 / (2 * σ ^ 2)) =
          gaussianPDFReal (1 / σ) 1 x := by
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        field_simp [hσ.ne']
        ring
      calc gaussianPDFReal 0 1 x * (1 - p + p * Real.exp (x / σ - 1 / (2 * σ ^ 2)))
        _ = (1 - p) * gaussianPDFReal 0 1 x +
              p * (gaussianPDFReal 0 1 x * Real.exp (x / σ - 1 / (2 * σ ^ 2))) := by ring
        _ = (1 - p) * gaussianPDFReal 0 1 x + p * gaussianPDFReal (1 / σ) 1 x := by rw [hpdf]
    · simp [hx]
  rw [hwd]
  simp_rw [hcongr]
  have hm0 : Measurable (fun x ↦ ENNReal.ofReal (1 - p) * s.indicator (gaussianPDF 0 1) x) :=
    measurable_const.mul ((measurable_gaussianPDF 0 1).indicator hs)
  rw [lintegral_add_left hm0,
    lintegral_const_mul _ ((measurable_gaussianPDF 0 1).indicator hs),
    lintegral_const_mul _ ((measurable_gaussianPDF (1 / σ) 1).indicator hs),
    lintegral_indicator hs, lintegral_indicator hs,
    ← withDensity_apply _ hs, ← withDensity_apply _ hs,
    ← gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← gaussianReal_of_var_ne_zero (1 / σ) one_ne_zero]
  rfl

private lemma pi_withDensity_eq {m : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) [IsProbabilityMeasure (P.withDensity g)] :
    Measure.pi (fun _ : Fin m ↦ P.withDensity g) =
      (Measure.pi fun _ : Fin m ↦ P).withDensity (fun ω ↦ ∏ i : Fin m, g (ω i)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have hind : ∀ ω : Fin m → ℝ,
      (univ.pi s).indicator (fun ω ↦ ∏ i : Fin m, g (ω i)) ω =
        ∏ i : Fin m, (s i).indicator g (ω i) := fun ω ↦ by
    by_cases hω : ω ∈ univ.pi s
    · simp only [hω, indicator_of_mem]
      exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hω i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hω]
      simp only [mem_univ_pi, not_forall] at hω
      obtain ⟨i, hi⟩ := hω
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [hind]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
    (iIndepFun_pi fun i ↦ (hg.indicator (hs i)).aemeasurable)
    (fun i ↦ (hg.indicator (hs i)).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← lintegral_map (hg.indicator (hs i)) (measurable_pi_apply i),
    (measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq, lintegral_indicator (hs i),
    withDensity_apply _ (hs i)]

/-- Neyman–Pearson likelihood-ratio sandwich bounds for the $T$-fold subsampled Gaussian product
trade-off function in terms of the CDFs of the log-likelihood ratio sum $S$. -/
lemma dpSgd_tradeOff_bounds {T : ℕ} {p σ : ℝ} (hp : p ∈ Set.Ioo 0 1) (hσ : 0 < σ) (t : ℝ) :
    let Pπ : Measure (Fin T → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 1)
    let Qπ : Measure (Fin T → ℝ) := Measure.pi (fun _ ↦ dpSgdAlt p σ)
    let S : (Fin T → ℝ) → ℝ := fun ω ↦ ∑ i : Fin T, dpSgdLLR₁ p σ (ω i)
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      cdf (Qπ.map S) t - Real.exp t * (α - (1 - cdf (Pπ.map S) t)) ≤ tradeOff Pπ Qπ α) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      1 - cdf (Pπ.map S) t ≤ α → tradeOff Pπ Qπ α ≤ cdf (Qπ.map S) t) ∧
    tradeOff Pπ Qπ 0 = 1 := by
  intro Pπ Qπ S
  have : IsProbabilityMeasure (dpSgdAlt p σ) := isProbabilityMeasure_dpSgdAlt ⟨hp.1.le, hp.2.le⟩
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_dpSgdLLR₁ p σ).comp (measurable_pi_apply i)
  have hQ_alt : Qπ = Pπ.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (S ω))) := by
    have h1 := dpSgdAlt_eq_withDensity hp hσ
    have : IsProbabilityMeasure
        ((gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (dpSgdLLR₁ p σ x)))) :=
      h1 ▸ isProbabilityMeasure_dpSgdAlt ⟨hp.1.le, hp.2.le⟩
    calc Qπ = Measure.pi (fun _ : Fin T ↦
          (gaussianReal 0 1).withDensity
            (fun x ↦ ENNReal.ofReal (Real.exp (dpSgdLLR₁ p σ x)))) := by
          simp_rw [Qπ, ← h1]
      _ = Pπ.withDensity (fun ω ↦ ∏ i : Fin T, ENNReal.ofReal (Real.exp (dpSgdLLR₁ p σ (ω i)))) :=
          pi_withDensity_eq (gaussianReal 0 1) ((measurable_dpSgdLLR₁ p σ).exp.ennreal_ofReal)
      _ = Pπ.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (S ω))) := by
          congr 1 with ω
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le), Real.exp_sum]
  have hQP_ac : Qπ ≪ Pπ := hQ_alt ▸ withDensity_absolutelyContinuous _ _
  have hzero : tradeOff Pπ Qπ 0 = 1 := (tradeOff_zero_eq_one_iff_ac Pπ Qπ).mpr hQP_ac
  let E : Set (Fin T → ℝ) := {ω | t < S ω}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hS_meas
  let φStar : (Fin T → ℝ) → ℝ := E.indicator 1
  have hφStar : IsRandomizedTest φStar := isRandomizedTest_indicator_one hE_meas
  have htail : ∀ (R : Measure (Fin T → ℝ)) [IsProbabilityMeasure R],
      testPower φStar R = 1 - cdf (R.map S) t := fun R _ ↦ by
    have : IsProbabilityMeasure (R.map S) :=
      (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
    rw [testPower_indicator_one hE_meas, cdf_eq_real,
      ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic,
      map_measureReal_apply hS_meas measurableSet_Ioi]
    rfl
  have hexp_lint : ∫⁻ ω, ENNReal.ofReal (Real.exp (S ω)) ∂Pπ ≠ ⊤ := by
    have h1 : (Pπ.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (S ω)))) univ =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (S ω)) ∂Pπ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← h1, ← hQ_alt, measure_univ]
    exact ENNReal.one_ne_top
  have hexp_int : Integrable (fun ω ↦ Real.exp (S ω)) Pπ := by
    refine ⟨hS_meas.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    simpa [Real.eNorm_of_nonneg (Real.exp_pos _).le] using hexp_lint.lt_top
  have hint_exp_mul : ∀ {g : (Fin T → ℝ) → ℝ}, IsRandomizedTest g →
      Integrable (fun ω ↦ Real.exp (S ω) * g ω) Pπ ∧
        testPower g Qπ = ∫ ω, Real.exp (S ω) * g ω ∂Pπ := fun {g} hg ↦ by
    have hi : Integrable (fun ω ↦ Real.exp (S ω) * g ω) Pπ :=
      hexp_int.mono' (hS_meas.exp.mul hg.measurable).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hg.nonneg ω)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (hg.le_one ω))
    refine ⟨hi, ?_⟩
    rw [testPower_def, hQ_alt,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ hg.nonneg ω)
        hg.measurable.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (hg.nonneg ω))
        hi.aestronglyMeasurable]
    congr 1
    rw [lintegral_withDensity_eq_lintegral_mul Pπ hS_meas.exp.ennreal_ofReal
      hg.measurable.ennreal_ofReal]
    refine lintegral_congr fun ω ↦ ?_
    rw [Pi.mul_apply, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ⟨fun α hα ↦ (le_tradeOff_iff Pπ Qπ hα).mpr fun φ hφ hPφ ↦ ?_,
    fun α _ hle ↦ ?_, hzero⟩
  · obtain ⟨hi_φStar, hQ_φStar⟩ := hint_exp_mul hφStar
    obtain ⟨hi_φ, hQ_φ⟩ := hint_exp_mul hφ
    have hgap_nonneg : 0 ≤ ∫ ω, (φStar ω - φ ω) * (Real.exp (S ω) - Real.exp t) ∂Pπ := by
      refine integral_nonneg fun ω ↦ ?_
      by_cases hω : ω ∈ E
      · simp only [φStar, hω, indicator_of_mem, Pi.one_apply]
        exact mul_nonneg (sub_nonneg.mpr (hφ.le_one ω))
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (le_of_lt hω)))
      · rw [show φStar ω = 0 from indicator_of_notMem hω 1, zero_sub]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hφ.nonneg ω))
          (sub_nonpos.mpr (Real.exp_le_exp.mpr (not_lt.mp hω)))
    have hgap_eq : ∫ ω, (φStar ω - φ ω) * (Real.exp (S ω) - Real.exp t) ∂Pπ =
        (testPower φStar Qπ - testPower φ Qπ) -
          Real.exp t * (testPower φStar Pπ - testPower φ Pπ) := by
      calc ∫ ω, (φStar ω - φ ω) * (Real.exp (S ω) - Real.exp t) ∂Pπ
        _ = ∫ ω, ((Real.exp (S ω) * φStar ω - Real.exp (S ω) * φ ω) -
              Real.exp t * (φStar ω - φ ω)) ∂Pπ := by congr 1 with ω; ring
        _ = (∫ ω, (Real.exp (S ω) * φStar ω - Real.exp (S ω) * φ ω) ∂Pπ) -
              ∫ ω, Real.exp t * (φStar ω - φ ω) ∂Pπ :=
            integral_sub (hi_φStar.sub hi_φ) <|
              ((hφStar.integrable _).sub (hφ.integrable _)).const_mul _
        _ = (testPower φStar Qπ - testPower φ Qπ) -
              Real.exp t * (testPower φStar Pπ - testPower φ Pπ) := by
            rw [integral_sub hi_φStar hi_φ, integral_const_mul,
              integral_sub (hφStar.integrable _) (hφ.integrable _),
              ← hQ_φStar, ← hQ_φ, ← testPower_def, ← testPower_def]
    rw [hgap_eq, htail Qπ, htail Pπ] at hgap_nonneg
    have hexp_nonneg : 0 ≤ Real.exp t * (α - testPower φ Pπ) :=
      mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr hPφ)
    linarith
  · have hle' : testPower φStar Pπ ≤ α := by rwa [htail Pπ]
    calc tradeOff Pπ Qπ α
      _ ≤ 1 - testPower φStar Qπ := tradeOff_le_one_sub_testPower Pπ Qπ hφStar hle'
      _ = cdf (Qπ.map S) t := by rw [htail Qπ]; ring

/-- Lindeberg–Feller Central Limit Theorem convergence for CDFs of DP-SGD log-likelihood ratio
partial sums along a triangular array of row probability measures `R T`. -/
lemma tendsto_cdf_dpSgdLLR₁_sum {σ ν μ m_lim : ℝ}
    (hν : 0 < ν) (hμ : 0 < μ) {p : ℕ → ℝ}
    (hp_lim : Tendsto (fun T : ℕ ↦ p T * √(T : ℝ)) atTop (𝓝 ν))
    (R : ℕ → Measure ℝ) [∀ T, IsProbabilityMeasure (R T)]
    (h_mem4 : ∀ T, Integrable (fun x ↦ dpSgdLLR₁ (p T) σ x ^ 4) (R T))
    (h_m4 : ∃ C : ℝ, ∀ᶠ T in atTop, ∫ x, dpSgdLLR₁ (p T) σ x ^ 4 ∂(R T) ≤ C * (p T) ^ 4)
    (h_mean : Tendsto (fun T : ℕ ↦ (T : ℝ) * ∫ x, dpSgdLLR₁ (p T) σ x ∂(R T)) atTop (𝓝 m_lim))
    (h_var : Tendsto (fun T : ℕ ↦ (T : ℝ) * Var[dpSgdLLR₁ (p T) σ; R T]) atTop (𝓝 (μ ^ 2)))
    (t : ℝ) :
    Tendsto (fun T : ℕ ↦
        cdf ((Measure.pi fun _ : Fin T ↦ R T).map
          (fun ω ↦ ∑ i : Fin T, dpSgdLLR₁ (p T) σ (ω i))) t)
      atTop (𝓝 (cdf (gaussianReal 0 1) ((t - m_lim) / μ))) := by
  let _ := hν
  let Pπ : (T : ℕ) → Measure (Fin T → ℝ) := fun T ↦ Measure.pi fun _ ↦ R T
  let ℓ : ℕ → ℝ → ℝ := fun T x ↦ dpSgdLLR₁ (p T) σ x
  let m : ℕ → ℝ := fun T ↦ ∫ x, ℓ T x ∂(R T)
  let s : ℕ → ℝ := fun T ↦ √((T : ℝ) * Var[ℓ T; R T])
  let Z : (T : ℕ) → Fin T → (Fin T → ℝ) → ℝ := fun T i ω ↦ (ℓ T (ω i) - m T) / s T
  have hℓ_meas : ∀ T, Measurable (ℓ T) := fun T ↦ measurable_dpSgdLLR₁ (p T) σ
  have hℓ_mem2 : ∀ T, MemLp (ℓ T) 2 (R T) := fun T ↦ by
    refine (memLp_two_iff_integrable_sq (hℓ_meas T).aestronglyMeasurable).mpr ?_
    refine Integrable.mono' ((h_mem4 T).add (integrable_const (1 : ℝ)))
      ((hℓ_meas T).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ℓ T x ^ 2 ≤ ℓ T x ^ 4 + 1
    nlinarith [sq_nonneg (ℓ T x ^ 2 - 1)]
  have hZ_indep : ∀ T, iIndepFun (Z T) (Pπ T) := fun T ↦ by
    have h := (iIndepFun_pi (μ := fun _ : Fin T ↦ R T) fun _ ↦ (hℓ_meas T).aemeasurable).comp
      (fun (_ : Fin T) (y : ℝ) ↦ (y - m T) / s T) fun _ ↦ (measurable_id.sub_const _).div_const _
    simpa only [Z, Function.comp_def] using h
  have hZ_L2 : ∀ T (i : Fin T), MemLp (Z T i) 2 (Pπ T) := fun T i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin T ↦ R T) i
    have h1 : MemLp (fun ω : Fin T → ℝ ↦ ℓ T (ω i)) 2 (Pπ T) :=
      (hℓ_mem2 T).comp_measurePreserving hmp
    rw [show Z T i = (fun ω ↦ (ℓ T (ω i) - m T) * (s T)⁻¹) from by
      ext ω; simp [Z, div_eq_mul_inv]]
    exact (h1.sub (memLp_const (m T))).mul_const (s T)⁻¹
  have hZ_mean : ∀ T (i : Fin T), (Pπ T)[Z T i] = 0 := fun T i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin T ↦ R T) i
    have hi : Integrable (fun ω : Fin T → ℝ ↦ ℓ T (ω i)) (Pπ T) :=
      ((hℓ_mem2 T).comp_measurePreserving hmp).integrable one_le_two
    have hint : ∫ ω : Fin T → ℝ, ℓ T (ω i) ∂(Pπ T) = m T := by
      dsimp only [Pπ, m]
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map
        (measurable_pi_apply (X := fun _ : Fin T ↦ ℝ) i).aemeasurable
        (hℓ_meas T).aestronglyMeasurable).symm
    simp only [Z, integral_div, integral_sub hi (integrable_const _), hint, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, zero_div]
  have hvar_pos : ∀ᶠ (T : ℕ) in atTop, 0 < (T : ℝ) * Var[ℓ T; R T] :=
    h_var.eventually (eventually_gt_nhds (sq_pos_of_pos hμ))
  have hZ_var : ∀ᶠ (T : ℕ) in atTop, ∑ i : Fin T, Var[Z T i; Pπ T] = 1 := by
    filter_upwards [hvar_pos] with T hT
    have hVi : ∀ i : Fin T, Var[Z T i; Pπ T] = Var[ℓ T; R T] / s T ^ 2 := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin T ↦ R T) i
      have hcomp_meas : Measurable (fun ω : Fin T → ℝ ↦ ℓ T (ω i)) :=
        (hℓ_meas T).comp (measurable_pi_apply (X := fun _ : Fin T ↦ ℝ) i)
      have hv_eq : Var[fun ω : Fin T → ℝ ↦ ℓ T (ω i); Pπ T] = Var[ℓ T; R T] := by
        have hlaw : HasLaw (fun ω : Fin T → ℝ ↦ ℓ T (ω i)) ((R T).map (ℓ T)) (Pπ T) :=
          ⟨hcomp_meas.aemeasurable, by
            dsimp only [Pπ]
            change Measure.map (ℓ T ∘ Function.eval i) (Measure.pi fun _ ↦ R T) =
              Measure.map (ℓ T) (R T)
            rw [← Measure.map_map (hℓ_meas T) (measurable_pi_apply (X := fun _ : Fin T ↦ ℝ) i),
              hmp.map_eq]⟩
        have hlaw' : HasLaw (ℓ T) ((R T).map (ℓ T)) (R T) := ⟨(hℓ_meas T).aemeasurable, rfl⟩
        rw [hlaw.variance_eq, hlaw'.variance_eq]
      simp only [Z, div_eq_mul_inv, variance_mul_const,
        variance_sub_const hcomp_meas.aestronglyMeasurable, inv_pow]
      rw [hv_eq]
    simp only [hVi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_div_assoc, s, Real.sq_sqrt hT.le, div_self hT.ne']
  have hs_lim : Tendsto s atTop (𝓝 μ) := by
    rw [← Real.sqrt_sq hμ.le]
    exact (Continuous.tendsto Real.continuous_sqrt _).comp h_var
  have hp_zero : Tendsto p atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun T : ℕ ↦ √(T : ℝ)) atTop atTop := by
      simp_rw [Real.sqrt_eq_rpow]
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    refine Tendsto.congr' ?_ (hp_lim.div_atTop hsqrt_top)
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    simp [(Real.sqrt_pos.mpr hT_pos).ne']
  have hp4_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) * (p T) ^ 4) atTop (𝓝 0) := by
    have h : Tendsto (fun T : ℕ ↦ (p T * √(T : ℝ)) ^ 2 * (p T) ^ 2) atTop (𝓝 (ν ^ 2 * 0 ^ 2)) :=
      (hp_lim.pow 2).mul (hp_zero.pow 2)
    rw [zero_pow two_ne_zero, mul_zero] at h
    refine Tendsto.congr' ?_ h
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    rw [mul_pow, Real.sq_sqrt hT_pos.le]
    ring
  obtain ⟨C, hC⟩ := h_m4
  have hZ_lind : ∀ ε > 0, Tendsto (fun T : ℕ ↦ ∑ i : Fin T,
      (Pπ T)[{ω | ε ≤ |Z T i ω|}.indicator (fun ω ↦ Z T i ω ^ 2)]) atTop (𝓝 0) := by
    intro ε hε
    let C' : ℝ := max C 0
    have hC'_nonneg : 0 ≤ C' := le_max_right C 0
    have hhalf_lt : μ ^ 4 / 2 < μ ^ 4 := by
      have : 0 < μ ^ 4 := pow_pos hμ 4
      linarith
    have hbound : ∀ᶠ (T : ℕ) in atTop,
        0 ≤ ∑ i : Fin T, (Pπ T)[{ω | ε ≤ |Z T i ω|}.indicator (fun ω ↦ Z T i ω ^ 2)] ∧
        ∑ i : Fin T, (Pπ T)[{ω | ε ≤ |Z T i ω|}.indicator (fun ω ↦ Z T i ω ^ 2)] ≤
          (16 * C' / (ε ^ 2 * μ ^ 4 / 2)) * ((T : ℝ) * (p T) ^ 4) := by
      filter_upwards [hC, hvar_pos, (hs_lim.pow 4).eventually (eventually_gt_nhds hhalf_lt)] with
        T hCT _ hs4
      have hp4_nonneg : 0 ≤ (p T) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
        exact sq_nonneg _
      have hC_pos : ∫ x, ℓ T x ^ 4 ∂(R T) ≤ C' * (p T) ^ 4 :=
        hCT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp4_nonneg)
      have hm4 : (m T) ^ 4 ≤ ∫ x, ℓ T x ^ 4 ∂(R T) := by
        have h12 : (m T) ^ 2 ≤ ∫ x, ℓ T x ^ 2 ∂(R T) := by
          have hv := variance_nonneg (ℓ T) (R T)
          rw [variance_eq_sub (hℓ_mem2 T)] at hv
          simp only [Pi.pow_apply] at hv
          linarith
        have hsq_mem2 : MemLp (fun x ↦ ℓ T x ^ 2) 2 (R T) := by
          refine (memLp_two_iff_integrable_sq
            ((hℓ_meas T).pow_const 2).aestronglyMeasurable).mpr ?_
          convert h_mem4 T using 2 with x
          ring
        have h24 : (∫ x, ℓ T x ^ 2 ∂(R T)) ^ 2 ≤ ∫ x, ℓ T x ^ 4 ∂(R T) := by
          have hv := variance_nonneg (fun x ↦ ℓ T x ^ 2) (R T)
          rw [variance_eq_sub hsq_mem2] at hv
          have hsq4 : (∫ x, ((fun y ↦ ℓ T y ^ 2) ^ 2) x ∂(R T)) = ∫ x, ℓ T x ^ 4 ∂(R T) := by
            congr 1 with x
            simp only [Pi.pow_apply]
            ring
          rw [hsq4] at hv
          linarith
        calc (m T) ^ 4 = ((m T) ^ 2) ^ 2 := by ring
          _ ≤ (∫ x, ℓ T x ^ 2 ∂(R T)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h12 2
          _ ≤ ∫ x, ℓ T x ^ 4 ∂(R T) := h24
      have h4_eq : ∀ x, (ℓ T x - m T) ^ 4 ≤ 8 * (ℓ T x ^ 4 + (m T) ^ 4) := fun x ↦ by
        have hsq : (ℓ T x - m T) ^ 2 ≤ 2 * (ℓ T x ^ 2 + (m T) ^ 2) := by
          nlinarith [sq_nonneg (ℓ T x + m T)]
        have hsq2 : ((ℓ T x - m T) ^ 2) ^ 2 ≤ (2 * (ℓ T x ^ 2 + (m T) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq 2
        have h1 : (ℓ T x ^ 2 + (m T) ^ 2) ^ 2 ≤ 2 * (ℓ T x ^ 4 + (m T) ^ 4) := by
          nlinarith [sq_nonneg (ℓ T x ^ 2 - (m T) ^ 2)]
        linarith
      have hcent4 : ∫ x, (ℓ T x - m T) ^ 4 ∂(R T) ≤ 16 * (C' * (p T) ^ 4) := by
        have hint_cent : Integrable (fun x ↦ (ℓ T x - m T) ^ 4) (R T) := by
          refine Integrable.mono' (((h_mem4 T).add (integrable_const ((m T) ^ 4))).const_mul 8)
            (((hℓ_meas T).sub_const _).pow_const 4).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _)]
          exact h4_eq x
        calc ∫ x, (ℓ T x - m T) ^ 4 ∂(R T)
          _ ≤ ∫ x, 8 * (ℓ T x ^ 4 + (m T) ^ 4) ∂(R T) :=
              integral_mono hint_cent (((h_mem4 T).add (integrable_const _)).const_mul 8) h4_eq
          _ = 8 * (∫ x, ℓ T x ^ 4 ∂(R T) + (m T) ^ 4) := by
              rw [integral_const_mul, integral_add (h_mem4 T) (integrable_const _),
                integral_const, probReal_univ, smul_eq_mul, one_mul]
          _ ≤ 8 * (C' * (p T) ^ 4 + C' * (p T) ^ 4) := by linarith [hC_pos, hm4]
          _ = 16 * (C' * (p T) ^ 4) := by ring
      have hterm : ∀ i : Fin T,
          0 ≤ (Pπ T)[{ω | ε ≤ |Z T i ω|}.indicator (fun ω ↦ Z T i ω ^ 2)] ∧
          (Pπ T)[{ω | ε ≤ |Z T i ω|}.indicator (fun ω ↦ Z T i ω ^ 2)] ≤
            16 * C' * (p T) ^ 4 / (ε ^ 2 * s T ^ 4) := fun i ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin T ↦ R T) i
        have hpt : ∀ ω : Fin T → ℝ,
            {ω | ε ≤ |Z T i ω|}.indicator (fun ω ↦ Z T i ω ^ 2) ω ≤
              Z T i ω ^ 4 / ε ^ 2 := fun ω ↦ by
          by_cases hω : ε ≤ |Z T i ω|
          · rw [indicator_of_mem hω, le_div_iff₀ (sq_pos_of_pos hε)]
            have h1 : ε ^ 2 ≤ Z T i ω ^ 2 := by
              rw [← sq_abs (Z T i ω)]
              exact pow_le_pow_left₀ hε.le hω 2
            nlinarith [sq_nonneg (Z T i ω)]
          · rw [indicator_of_notMem hω]
            exact div_nonneg (by positivity) (sq_nonneg ε)
        have hZ4_int : Integrable (fun ω : Fin T → ℝ ↦ Z T i ω ^ 4) (Pπ T) := by
          have hi_x : Integrable (fun x ↦ ((ℓ T x - m T) / s T) ^ 4) (R T) := by
            have h8 : Integrable (fun x ↦ 8 * (ℓ T x ^ 4 + (m T) ^ 4) / s T ^ 4) (R T) :=
              (((h_mem4 T).add (integrable_const _)).const_mul 8).div_const _
            refine Integrable.mono' h8
              ((((hℓ_meas T).sub_const _).div_const _).pow_const 4).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ ?_)
            rw [Real.norm_of_nonneg (by positivity), div_pow]
            exact div_le_div_of_nonneg_right (h4_eq x) (by positivity)
          exact hmp.integrable_comp_of_integrable hi_x
        have hind_int : Integrable
            ({ω | ε ≤ |Z T i ω|}.indicator (fun ω ↦ Z T i ω ^ 2)) (Pπ T) := by
          have hZi_meas : Measurable (fun ω : Fin T → ℝ ↦ Z T i ω) :=
            (((hℓ_meas T).comp
              (measurable_pi_apply (X := fun _ : Fin T ↦ ℝ) i)).sub_const _).div_const _
          exact ((hZ_L2 T i).integrable_sq).indicator
            (measurableSet_le measurable_const (continuous_abs.measurable.comp hZi_meas))
        have h_eval : ∫ ω : Fin T → ℝ, Z T i ω ^ 4 ∂(Pπ T) =
            (∫ x, (ℓ T x - m T) ^ 4 ∂(R T)) / s T ^ 4 := by
          dsimp only [Pπ, Z]
          simp_rw [div_pow, integral_div]
          congr 1
          conv_rhs => rw [← hmp.map_eq]
          exact (integral_map
            (measurable_pi_apply (X := fun _ : Fin T ↦ ℝ) i).aemeasurable
            (((hℓ_meas T).sub_const _).pow_const 4).aestronglyMeasurable).symm
        refine ⟨integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _, ?_⟩
        calc (Pπ T)[{ω | ε ≤ |Z T i ω|}.indicator (fun ω ↦ Z T i ω ^ 2)]
          _ ≤ ∫ ω, Z T i ω ^ 4 / ε ^ 2 ∂(Pπ T) :=
              integral_mono (f := {ω | ε ≤ |Z T i ω|}.indicator (fun ω ↦ Z T i ω ^ 2))
                hind_int (hZ4_int.div_const _) hpt
          _ = (∫ ω, Z T i ω ^ 4 ∂(Pπ T)) / ε ^ 2 := integral_div _ _
          _ = (∫ x, (ℓ T x - m T) ^ 4 ∂(R T)) / (ε ^ 2 * s T ^ 4) := by
              rw [h_eval, div_div, mul_comm (s T ^ 4)]
          _ ≤ (16 * (C' * (p T) ^ 4)) / (ε ^ 2 * s T ^ 4) :=
              div_le_div_of_nonneg_right hcent4 (by positivity)
          _ = 16 * C' * (p T) ^ 4 / (ε ^ 2 * s T ^ 4) := by ring
      refine ⟨Finset.sum_nonneg fun i _ ↦ (hterm i).1, ?_⟩
      calc ∑ i : Fin T, (Pπ T)[{ω | ε ≤ |Z T i ω|}.indicator (fun ω ↦ Z T i ω ^ 2)]
        _ ≤ ∑ _i : Fin T, 16 * C' * (p T) ^ 4 / (ε ^ 2 * s T ^ 4) :=
            Finset.sum_le_sum fun i _ ↦ (hterm i).2
        _ = (T : ℝ) * (16 * C' * (p T) ^ 4 / (ε ^ 2 * s T ^ 4)) := by simp
        _ ≤ (16 * C' / (ε ^ 2 * μ ^ 4 / 2)) * ((T : ℝ) * (p T) ^ 4) := by
            rw [show (T : ℝ) * (16 * C' * (p T) ^ 4 / (ε ^ 2 * s T ^ 4)) =
                (16 * C' / (ε ^ 2 * s T ^ 4)) * ((T : ℝ) * (p T) ^ 4) by ring]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg T) hp4_nonneg)
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            nlinarith [sq_pos_of_pos hε]
    have hzero : Tendsto (fun T : ℕ ↦
        (16 * C' / (ε ^ 2 * μ ^ 4 / 2)) * ((T : ℝ) * (p T) ^ 4)) atTop (𝓝 0) := by
      simpa using hp4_lim.const_mul (16 * C' / (ε ^ 2 * μ ^ 4 / 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := hY.tendstoInDistribution_sum_of_lindeberg hZ_indep hZ_L2 hZ_mean hZ_var hZ_lind
  have : NullSingletonClass ((gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_lim : ∀ u : ℝ,
      Tendsto (fun T : ℕ ↦ cdf ((Pπ T).map (fun ω ↦ ∑ i : Fin T, Z T i ω)) u)
        atTop (𝓝 (cdf (gaussianReal 0 1) u)) := fun u ↦ by
    simpa [Measure.map_id] using hclt.tendsto_cdf u
  have hcont_Φ : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (hcont_Φ.continuousAt (x := (t - m_lim) / μ)) (ε / 2) (half_pos hε)
  let u₀ : ℝ := (t - m_lim) / μ
  have harg_lim : Tendsto (fun T : ℕ ↦ (t - (T : ℝ) * m T) / s T) atTop (𝓝 u₀) :=
    (tendsto_const_nhds.sub h_mean).div hs_lim hμ.ne'
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (harg_lim.eventually (Metric.ball_mem_nhds u₀ (half_pos hδ)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hvar_pos
  obtain ⟨N₃, hN₃⟩ :=
    Metric.tendsto_atTop.mp (hcdf_lim (u₀ - δ / 2)) (ε / 2) (half_pos hε)
  obtain ⟨N₄, hN₄⟩ :=
    Metric.tendsto_atTop.mp (hcdf_lim (u₀ + δ / 2)) (ε / 2) (half_pos hε)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun T hT ↦ ?_⟩
  have hT1 : N₁ ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT)
  have hT2 : N₂ ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT)
  have hT3 : N₃ ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
  have hT4 : N₄ ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)
  have hs_pos : 0 < s T := Real.sqrt_pos.mpr (hN₂ T hT2)
  have hS_meas_T : Measurable (fun ω : Fin T → ℝ ↦ ∑ i : Fin T, ℓ T (ω i)) :=
    Finset.measurable_sum _ fun i _ ↦
      (hℓ_meas T).comp (measurable_pi_apply (X := fun _ : Fin T ↦ ℝ) i)
  have hZ_meas_T : Measurable (fun ω : Fin T → ℝ ↦ ∑ i : Fin T, Z T i ω) :=
    Finset.measurable_sum _ fun i _ ↦
      (((hℓ_meas T).comp
        (measurable_pi_apply (X := fun _ : Fin T ↦ ℝ) i)).sub_const _).div_const _
  have hcdf_eq : cdf ((Pπ T).map (fun ω ↦ ∑ i : Fin T, ℓ T (ω i))) t =
      cdf ((Pπ T).map (fun ω ↦ ∑ i : Fin T, Z T i ω)) ((t - (T : ℝ) * m T) / s T) := by
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hS_meas_T measurableSet_Iic,
      map_measureReal_apply hZ_meas_T measurableSet_Iic]
    congr 1
    ext ω
    simp only [mem_preimage, mem_Iic, Z, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ((div_le_div_iff_of_pos_right hs_pos).trans (sub_le_sub_iff_right ((T : ℝ) * m T))).symm
  have harg_dist : dist ((t - (T : ℝ) * m T) / s T) u₀ < δ / 2 := hN₁ T hT1
  rw [Real.dist_eq, abs_lt] at harg_dist
  have hlow_mono :
      cdf ((Pπ T).map (fun ω ↦ ∑ i : Fin T, Z T i ω)) (u₀ - δ / 2) ≤
        cdf ((Pπ T).map (fun ω ↦ ∑ i : Fin T, Z T i ω)) ((t - (T : ℝ) * m T) / s T) :=
    (cdf _).mono (by linarith)
  have hup_mono :
      cdf ((Pπ T).map (fun ω ↦ ∑ i : Fin T, Z T i ω)) ((t - (T : ℝ) * m T) / s T) ≤
        cdf ((Pπ T).map (fun ω ↦ ∑ i : Fin T, Z T i ω)) (u₀ + δ / 2) :=
    (cdf _).mono (by linarith)
  have h3 := hN₃ T hT3
  have h4 := hN₄ T hT4
  have hΦ_low : dist (cdf (gaussianReal 0 1) (u₀ - δ / 2)) (cdf (gaussianReal 0 1) u₀) < ε / 2 := by
    refine hball ?_
    rw [Real.dist_eq, show (u₀ - δ / 2) - u₀ = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hΦ_up : dist (cdf (gaussianReal 0 1) (u₀ + δ / 2)) (cdf (gaussianReal 0 1) u₀) < ε / 2 := by
    refine hball ?_
    rw [Real.dist_eq, show (u₀ + δ / 2) - u₀ = δ / 2 by ring, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  rw [Real.dist_eq, abs_lt] at h3 h4 hΦ_low hΦ_up
  rw [hcdf_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end DPSGDLLRInfra

end

end Papers.arxiv_2409_09558
