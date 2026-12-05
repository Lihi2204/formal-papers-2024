module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhan Zhang, Meiyu Zhong, Ravi Tandon,
   Marwan Krunz, "Filtered Randomized Smoothing: A New Defense for Robust Modulation
   Classification", arXiv:2410.06339, https://arxiv.org/abs/2410.06339v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06339.GaussianSmoothing
public import Papers.arxiv_2410_06339.SpectralFilter


/-!
# Filtered Randomized Smoothing: Main Certified Robustness Theorems

This module formalizes the main theorems and remarks of Zhang, Zhong, Tandon, and Krunz
(`arXiv:2410.06339v1`, Section IV):

- `postFRSCertifiedRadius` and `post_smoothing_filtering_certified_radius` (Theorem 1):
  post-smoothing filtering certified radius
  `R_{Post-FRS} = (σ / 2) * (Φ⁻¹(pA_lo) - Φ⁻¹(pB_hi))`, together with the binary/abstain
  formula `R = σ * Φ⁻¹(pA_lo)` and Remark 1 monotonicity properties;
- `preFRSCertifiedRadius` and `pre_smoothing_filtering_certified_radius` (Theorem 2):
  pre-smoothing filtering certified radius
  `R_{Pre-FRS} = R_{rs} / L_{lip}` for an `L_{lip}`-Lipschitz filter composed with an
  `(R_{rs}, α)`-certified robust randomized smoothing classifier, together with deterministic
  and Butterworth filter instantiations and Remark 2 trade-off monotonicity;
- `nonvacuity_witness_iqWindow`: joint instantiation of both theorems on `IQWindow 4` with a
  non-constant classifier and a contractive linear filter.
-/

namespace Papers.arxiv_2410_06339

open MeasureTheory ProbabilityTheory Real Set

public section

/-! ### Theorem 1: Post-Smoothing Filtering Certified Radius -/

/-- Certified radius of post-smoothing filtering
`R_{Post-FRS} = (σ / 2) * (Φ⁻¹(pA_lo) - Φ⁻¹(pB_hi))` (Section IV, Theorem 1, Equation (4)). -/
@[expose] noncomputable def postFRSCertifiedRadius (σ pA_lo pB_hi : ℝ) : ℝ :=
  (σ / 2) * (stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi)

lemma postFRSCertifiedRadius_apply (σ pA_lo pB_hi : ℝ) :
    postFRSCertifiedRadius σ pA_lo pB_hi =
      (σ / 2) * (stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi) :=
  rfl

/-- **Theorem 1 (`\label{the: certified_radius}`, Post-smoothing filtering)**:
let `f_filter : E → F` be measurable and let `f_base : Ω → F → 𝒴` be any jointly measurable
deterministic or stochastic base classifier on `(Ω, μ)`. Let `g_post` be the smoothed classifier
formed by applying `f_base ∘ f_filter` to noisy inputs `x + ε` with `ε ~ 𝒩(0, σ² I)` (`σ > 0`).
If `pA_lo, pB_hi ∈ (0, 1)` satisfy
`ℙ(f_base(f_filter(x + ε)) = cA) ≥ pA_lo ≥ pB_hi ≥ max_{c ≠ cA} ℙ(f_base(f_filter(x + ε)) = c)`,
then `g_post(x + δ) = cA` for all `‖δ‖ < R_{Post-FRS}`. -/
theorem post_smoothing_filtering_certified_radius {Ω E F 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F]
    [Fintype 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {σ : ℝ} (hσ : 0 < σ)
    (f_filter : E → F) (hfilter : Measurable f_filter)
    (f_base : Ω → F → 𝒴) (hbase : Measurable (Function.uncurry f_base))
    (x : E) (cA : 𝒴) {pA_lo pB_hi : ℝ}
    (hpA_mem : pA_lo ∈ Set.Ioo (0 : ℝ) 1) (hpB_mem : pB_hi ∈ Set.Ioo (0 : ℝ) 1)
    (hpA : pA_lo ≤ classSmoothingProb (μ.prod (isotropicGaussian E σ)) Prod.snd
      (postFilteredBaseClassifier f_filter (fun p y => f_base p.1 y)) x cA)
    (hpAB : pB_hi ≤ pA_lo)
    (hpB : ∀ c : 𝒴, c ≠ cA →
      classSmoothingProb (μ.prod (isotropicGaussian E σ)) Prod.snd
        (postFilteredBaseClassifier f_filter (fun p y => f_base p.1 y)) x c ≤ pB_hi)
    {δ : E} (hδ_rad : ‖δ‖ < postFRSCertifiedRadius σ pA_lo pB_hi) :
    postFilteredSmoothedClassifier (μ.prod (isotropicGaussian E σ)) Prod.snd
      f_filter (fun p y => f_base p.1 y) (x + δ) = cA := by
  have hcomp_meas : Measurable (Function.uncurry (fun ω z => f_base ω (f_filter z))) :=
    hbase.comp (measurable_fst.prodMk (hfilter.comp measurable_snd))
  exact randomized_smoothing_certified_radius μ hσ
    (fun ω z => f_base ω (f_filter z)) hcomp_meas x cA hpA_mem hpB_mem hpA hpAB hpB hδ_rad

/-- Deterministic base classifier specialization of Theorem 1 (Post-smoothing filtering). -/
theorem det_post_smoothing_filtering_certified_radius {E F 𝒴 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F]
    [Fintype 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {σ : ℝ} (hσ : 0 < σ)
    (f_filter : E → F) (hfilter : Measurable f_filter)
    (f_base : F → 𝒴) (hbase : Measurable f_base)
    (x : E) (cA : 𝒴) {pA_lo pB_hi : ℝ}
    (hpA_mem : pA_lo ∈ Set.Ioo (0 : ℝ) 1) (hpB_mem : pB_hi ∈ Set.Ioo (0 : ℝ) 1)
    (hpA : pA_lo ≤ classSmoothingProb (isotropicGaussian E σ) id
      (fun _ z => f_base (f_filter z)) x cA)
    (hpAB : pB_hi ≤ pA_lo)
    (hpB : ∀ c : 𝒴, c ≠ cA →
      classSmoothingProb (isotropicGaussian E σ) id
        (fun _ z => f_base (f_filter z)) x c ≤ pB_hi)
    {δ : E} (hδ_rad : ‖δ‖ < postFRSCertifiedRadius σ pA_lo pB_hi) :
    detSmoothedClassifier (fun z => f_base (f_filter z)) σ (x + δ) = cA :=
  det_randomized_smoothing_certified_radius hσ (fun z => f_base (f_filter z))
    (hbase.comp hfilter) x cA hpA_mem hpB_mem hpA hpAB hpB hδ_rad

/-- Practical binary/abstain specialization (`pA_lo > 1 / 2`, `pB_hi = 1 - pA_lo`, Section IV):
`R_{Post-FRS} = σ * Φ⁻¹(pA_lo)`. -/
theorem postFRSCertifiedRadius_one_sub (σ : ℝ) {pA_lo : ℝ}
    (hpA_mem : pA_lo ∈ Set.Ioo (0 : ℝ) 1) :
    postFRSCertifiedRadius σ pA_lo (1 - pA_lo) = σ * stdGaussianCDFInv pA_lo := by
  rw [postFRSCertifiedRadius_apply, stdGaussianCDFInv_one_sub hpA_mem]
  ring

/-! ### Remark 1: Monotonicity of `R_{Post-FRS}` -/

/-- Increasing noise level `σ` strictly increases `R_{Post-FRS}` whenever `pB_hi < pA_lo`
(Remark 1). -/
theorem postFRSCertifiedRadius_strictMono_sigma {pA_lo pB_hi : ℝ}
    (hpA_mem : pA_lo ∈ Set.Ioo (0 : ℝ) 1) (hpB_mem : pB_hi ∈ Set.Ioo (0 : ℝ) 1)
    (hgt : pB_hi < pA_lo) {σ₁ σ₂ : ℝ} (hσ : σ₁ < σ₂) :
    postFRSCertifiedRadius σ₁ pA_lo pB_hi < postFRSCertifiedRadius σ₂ pA_lo pB_hi := by
  simp only [postFRSCertifiedRadius_apply]
  have hdiff : 0 < stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi :=
    sub_pos.mpr ((stdGaussianCDFInv_lt_stdGaussianCDFInv_iff hpB_mem hpA_mem).mpr hgt)
  nlinarith

/-- Increasing `pA_lo` strictly increases `R_{Post-FRS}` for `σ > 0` (Remark 1). -/
theorem postFRSCertifiedRadius_strictMono_pA {σ : ℝ} (hσ : 0 < σ)
    {pA₁ pA₂ pB_hi : ℝ} (hpA₁ : pA₁ ∈ Set.Ioo (0 : ℝ) 1) (hpA₂ : pA₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : pA₁ < pA₂) :
    postFRSCertifiedRadius σ pA₁ pB_hi < postFRSCertifiedRadius σ pA₂ pB_hi := by
  simp only [postFRSCertifiedRadius_apply]
  have hinv : stdGaussianCDFInv pA₁ < stdGaussianCDFInv pA₂ :=
    (stdGaussianCDFInv_lt_stdGaussianCDFInv_iff hpA₁ hpA₂).mpr hlt
  nlinarith

/-- Decreasing `pB_hi` strictly increases `R_{Post-FRS}` for `σ > 0` (Remark 1). -/
theorem postFRSCertifiedRadius_strictAnti_pB {σ : ℝ} (hσ : 0 < σ)
    {pA_lo pB₁ pB₂ : ℝ} (hpB₁ : pB₁ ∈ Set.Ioo (0 : ℝ) 1) (hpB₂ : pB₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : pB₁ < pB₂) :
    postFRSCertifiedRadius σ pA_lo pB₂ < postFRSCertifiedRadius σ pA_lo pB₁ := by
  simp only [postFRSCertifiedRadius_apply]
  have hinv : stdGaussianCDFInv pB₁ < stdGaussianCDFInv pB₂ :=
    (stdGaussianCDFInv_lt_stdGaussianCDFInv_iff hpB₁ hpB₂).mpr hlt
  nlinarith

/-! ### Theorem 2: Pre-Smoothing Filtering Certified Radius -/

/-- Certified radius of pre-smoothing filtering `R_{Pre-FRS} = R_{rs} / L_{lip}`
(Section IV, Theorem 2, Equation (5)). -/
@[expose] noncomputable def preFRSCertifiedRadius (R_rs L_lip : ℝ) : ℝ :=
  R_rs / L_lip

lemma preFRSCertifiedRadius_apply (R_rs L_lip : ℝ) :
    preFRSCertifiedRadius R_rs L_lip = R_rs / L_lip :=
  rfl

/-- **Theorem 2 (`\label{the:filter_rs}`, Pre-smoothing filtering)**:
let `f_filter : E → F` have Lipschitz constant `L_lip > 0`, and let `f_rs : Ω → F → 𝒴` satisfy
`(R_rs, α)`-certified robustness (`IsCertifiedRobust μ f_rs R_rs α`). Then the pre-smoothing
filtered classifier `f_rs ∘ f_filter` satisfies `(R_rs / L_lip, α)`-certified robustness. -/
theorem pre_smoothing_filtering_certified_radius {Ω E F 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f_filter : E → F} {L_lip : NNReal} (hL_pos : 0 < (L_lip : ℝ))
    (hlip : LipschitzWith L_lip f_filter)
    {f_rs : Ω → F → 𝒴} {R_rs α : ℝ}
    (hrs : IsCertifiedRobust μ f_rs R_rs α) :
    IsCertifiedRobust μ (fun ω x => preFilteredClassifier f_filter (f_rs ω) x)
      (preFRSCertifiedRadius R_rs L_lip) α := by
  intro x δ hδ
  have hnorm_filter : ‖f_filter (x + δ) - f_filter x‖ ≤ R_rs := by
    calc
      ‖f_filter (x + δ) - f_filter x‖
          ≤ (L_lip : ℝ) * ‖(x + δ) - x‖ := hlip.norm_sub_le (x + δ) x
      _ = (L_lip : ℝ) * ‖δ‖ := by rw [add_sub_cancel_left]
      _ ≤ (L_lip : ℝ) * (R_rs / (L_lip : ℝ)) :=
          mul_le_mul_of_nonneg_left hδ (le_of_lt hL_pos)
      _ = R_rs := mul_div_cancel₀ R_rs hL_pos.ne'
  have hev : {ω | preFilteredClassifier f_filter (f_rs ω) x =
      preFilteredClassifier f_filter (f_rs ω) (x + δ)} =
      {ω | f_rs ω (f_filter x) = f_rs ω (f_filter x + (f_filter (x + δ) - f_filter x))} := by
    ext ω
    simp
  rw [hev]
  exact hrs (f_filter x) (f_filter (x + δ) - f_filter x) hnorm_filter

/-- Deterministic closed-radius specialization of Theorem 2 (`‖δ‖ ≤ R_rs / L_lip`). -/
theorem pre_smoothing_filtering_det_certified_radius {E F 𝒴 : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f_filter : E → F} {L_lip : NNReal} (hL_pos : 0 < (L_lip : ℝ))
    (hlip : LipschitzWith L_lip f_filter)
    {g_rs : F → 𝒴} {R_rs : ℝ}
    (hrs : IsDetCertifiedRobust g_rs R_rs) :
    IsDetCertifiedRobust (preFilteredClassifier f_filter g_rs)
      (preFRSCertifiedRadius R_rs L_lip) := by
  intro x δ hδ
  have hnorm_filter : ‖f_filter (x + δ) - f_filter x‖ ≤ R_rs := by
    calc
      ‖f_filter (x + δ) - f_filter x‖
          ≤ (L_lip : ℝ) * ‖(x + δ) - x‖ := hlip.norm_sub_le (x + δ) x
      _ = (L_lip : ℝ) * ‖δ‖ := by rw [add_sub_cancel_left]
      _ ≤ (L_lip : ℝ) * (R_rs / (L_lip : ℝ)) :=
          mul_le_mul_of_nonneg_left hδ (le_of_lt hL_pos)
      _ = R_rs := mul_div_cancel₀ R_rs hL_pos.ne'
  simpa using hrs (f_filter x) (f_filter (x + δ) - f_filter x) hnorm_filter

/-- Deterministic strict-radius specialization of Theorem 2 (`‖δ‖ < R_rs / L_lip`), directly
composable with Theorem 1 on `g_rs`. -/
theorem pre_smoothing_filtering_strict_det_certified_radius {E F 𝒴 : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f_filter : E → F} {L_lip : NNReal} (hL_pos : 0 < (L_lip : ℝ))
    (hlip : LipschitzWith L_lip f_filter)
    {g_rs : F → 𝒴} {R_rs : ℝ}
    (hrs : IsStrictDetCertifiedRobust g_rs R_rs) :
    IsStrictDetCertifiedRobust (preFilteredClassifier f_filter g_rs)
      (preFRSCertifiedRadius R_rs L_lip) := by
  intro x δ hδ
  have hnorm_filter : ‖f_filter (x + δ) - f_filter x‖ < R_rs := by
    calc
      ‖f_filter (x + δ) - f_filter x‖
          ≤ (L_lip : ℝ) * ‖(x + δ) - x‖ := hlip.norm_sub_le (x + δ) x
      _ = (L_lip : ℝ) * ‖δ‖ := by rw [add_sub_cancel_left]
      _ < (L_lip : ℝ) * (R_rs / (L_lip : ℝ)) :=
          mul_lt_mul_of_pos_left hδ hL_pos
      _ = R_rs := mul_div_cancel₀ R_rs hL_pos.ne'
  simpa using hrs (f_filter x) (f_filter (x + δ) - f_filter x) hnorm_filter

/-- End-to-end Pre-FRS guarantee for a Butterworth low-pass filter on `IQWindow W`:
if `f_rs` is `(R_rs, α)`-certified robust, then pre-filtering with an `m`th-order Butterworth
filter of DC gain `G₀ ≠ 0` and cut-off `k_c` yields `(R_rs / |G₀|, α)`-certified robustness. -/
theorem pre_smoothing_butterworth_certified_radius {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {W : ℕ} [NeZero W] {G₀ : ℝ} (hG₀ : G₀ ≠ 0) (kc : ℝ) (m : ℕ)
    {f_rs : Ω → IQWindow W → 𝒴} {R_rs α : ℝ}
    (hrs : IsCertifiedRobust μ f_rs R_rs α) :
    IsCertifiedRobust μ
      (fun ω x => preFilteredClassifier
        (iqSpectralFilter (butterworthFreqResponse G₀ kc m (W := W))) (f_rs ω) x)
      (preFRSCertifiedRadius R_rs |G₀|) α := by
  have hL_pos : 0 < ((Real.toNNReal |G₀| : NNReal) : ℝ) := by
    rw [Real.coe_toNNReal _ (abs_nonneg G₀)]
    exact abs_pos.mpr hG₀
  simpa [Real.coe_toNNReal _ (abs_nonneg G₀)] using
    pre_smoothing_filtering_certified_radius μ hL_pos
      (lipschitzWith_butterworthFilter G₀ kc m) hrs

/-! ### Remark 2: Effect of Filter Lipschitz Constant on `R_{Pre-FRS}` -/

/-- Smaller filter Lipschitz constant `L_lip > 0` strictly increases `R_{Pre-FRS}` whenever
`R_rs > 0` (Remark 2). -/
theorem preFRSCertifiedRadius_strictAnti_lipschitz {R_rs : ℝ} (hR : 0 < R_rs)
    {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (h12 : L₁ < L₂) :
    preFRSCertifiedRadius R_rs L₂ < preFRSCertifiedRadius R_rs L₁ :=
  div_lt_div_of_pos_left hR hL₁ h12

/-- A contractive low-pass filter (`0 < L_lip < 1`) strictly amplifies the certified radius:
`R_rs < R_{Pre-FRS}` whenever `R_rs > 0` (Remark 2). -/
theorem preFRSCertifiedRadius_gt_of_contraction {R_rs L_lip : ℝ} (hR : 0 < R_rs)
    (hL0 : 0 < L_lip) (hL1 : L_lip < 1) :
    R_rs < preFRSCertifiedRadius R_rs L_lip := by
  rw [preFRSCertifiedRadius_apply, lt_div_iff₀ hL0]
  nlinarith

/-! ### Non-Vacuity Witness on Concrete I/Q Signal Space `IQWindow 4` -/

/-- Joint non-vacuity check on `IQWindow 4` (`W = 4`, 8 real dimensions, `K = 3` classes):
constructs a non-trivial contractive linear low-pass filter (`L_lip = 1 / 2`) and a non-constant
classifier satisfying the hypotheses of Theorem 1 and Theorem 2 with strictly positive certified
radii. -/
theorem nonvacuity_witness_iqWindow :
    ∃ (f_filter : IQWindow 4 → IQWindow 4) (f_base : IQWindow 4 → Fin 3)
      (x : IQWindow 4),
      LipschitzWith ⟨1 / 2, by norm_num⟩ f_filter ∧
      (∃ y₁ y₂ : IQWindow 4, f_base y₁ ≠ f_base y₂) ∧
      0 < postFRSCertifiedRadius 1 (3 / 4) (1 / 4) ∧
      0 < preFRSCertifiedRadius (postFRSCertifiedRadius 1 (3 / 4) (1 / 4)) (1 / 2) ∧
      x (0, 0) = 2 := by
  let f_filter : IQWindow 4 → IQWindow 4 := fun z => (1 / 2 : ℝ) • z
  let f_base : IQWindow 4 → Fin 3 := fun y => if 0 ≤ y (0, 0) then 0 else 1
  let x : IQWindow 4 := WithLp.toLp 2 fun p : Fin 2 × Fin 4 => if p = (0, 0) then 2 else 0
  refine ⟨f_filter, f_base, x, ?_, ?_, ?_, ?_, ?_⟩
  · refine lipschitzWith_iff_norm_sub_le.mpr fun z₁ z₂ => ?_
    simp [f_filter, ← smul_sub, norm_smul]
    rfl
  · refine ⟨x, -x, ?_⟩
    have hx0 : x (0, 0) = 2 := by simp [x]
    have hnx0 : (-x) (0, 0) = -2 := by simp [x]
    simp [f_base, hx0, hnx0]
  · rw [postFRSCertifiedRadius_apply]
    have hlt : stdGaussianCDFInv (1 / 4) < stdGaussianCDFInv (3 / 4) :=
      (stdGaussianCDFInv_lt_stdGaussianCDFInv_iff
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mpr (by norm_num)
    linarith
  · rw [preFRSCertifiedRadius_apply, postFRSCertifiedRadius_apply]
    have hlt : stdGaussianCDFInv (1 / 4) < stdGaussianCDFInv (3 / 4) :=
      (stdGaussianCDFInv_lt_stdGaussianCDFInv_iff
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mpr (by norm_num)
    linarith
  · simp [x]

end

end Papers.arxiv_2410_06339
