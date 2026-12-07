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

- `postFRSCertifiedRadiusEReal`, `postFRSCertifiedRadius`, and
  `post_smoothing_filtering_certified_radius` (Theorem 1): post-smoothing filtering certified
  radius `R_{Post-FRS} = (σ / 2) * (Φ⁻¹(pA_lo) - Φ⁻¹(pB_hi))` for `pA_lo, pB_hi ∈ [0, 1]` (with
  `EReal` boundary evaluation and `(0, 1)` specializations), the binary/abstain formula
  `R = σ * Φ⁻¹(pA_lo)`, and Remark 1 monotonicity properties;
- `preFRSCertifiedRadius` and `pre_smoothing_filtering_certified_radius` (Theorem 2):
  pre-smoothing filtering certified radius `R_{Pre-FRS} = R_{rs} / L_{lip}` for an
  `L_{lip}`-Lipschitz filter composed with an `(R_{rs}, α)`-certified robust randomized smoothing
  classifier, together with pointwise randomized/deterministic specializations, Butterworth filter
  instantiation, and Remark 2 trade-off monotonicity;
- `nonvacuity_witness_iqWindow`: joint instantiation of both theorems on `IQWindow 4` with a
  non-constant classifier and a contractive linear filter, discharging all Theorem 1 and Theorem 2
  hypotheses.
-/

namespace Papers.arxiv_2410_06339

open MeasureTheory ProbabilityTheory Real Set

public section

/-! ### Theorem 1: Post-Smoothing Filtering Certified Radius -/

/-- Certified radius of post-smoothing filtering
`R_{Post-FRS} = (σ / 2) * (Φ⁻¹(pA_lo) - Φ⁻¹(pB_hi))` on `(0, 1)`
(Section IV, Theorem 1, Equation (4)). -/
@[expose] noncomputable def postFRSCertifiedRadius (σ pA_lo pB_hi : ℝ) : ℝ :=
  (σ / 2) * (stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi)

lemma postFRSCertifiedRadius_apply (σ pA_lo pB_hi : ℝ) :
    postFRSCertifiedRadius σ pA_lo pB_hi =
      (σ / 2) * (stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi) :=
  rfl

/-- Extended-real certified radius of post-smoothing filtering
`R_{Post-FRS} = (σ / 2) * (Φ⁻¹(pA_lo) - Φ⁻¹(pB_hi))` on `[0, 1]`
(Section IV, Theorem 1, Equation (4)). -/
@[expose] noncomputable def postFRSCertifiedRadiusEReal (σ pA_lo pB_hi : ℝ) : EReal :=
  ((σ / 2 : ℝ) : EReal) * (stdGaussianCDFInvEReal pA_lo - stdGaussianCDFInvEReal pB_hi)

lemma postFRSCertifiedRadiusEReal_apply (σ pA_lo pB_hi : ℝ) :
    postFRSCertifiedRadiusEReal σ pA_lo pB_hi =
      ((σ / 2 : ℝ) : EReal) * (stdGaussianCDFInvEReal pA_lo - stdGaussianCDFInvEReal pB_hi) :=
  rfl

lemma postFRSCertifiedRadiusEReal_of_mem_Ioo (σ : ℝ) {pA_lo pB_hi : ℝ}
    (hpA : pA_lo ∈ Set.Ioo (0 : ℝ) 1) (hpB : pB_hi ∈ Set.Ioo (0 : ℝ) 1) :
    postFRSCertifiedRadiusEReal σ pA_lo pB_hi =
      (postFRSCertifiedRadius σ pA_lo pB_hi : EReal) := by
  rw [postFRSCertifiedRadiusEReal_apply, postFRSCertifiedRadius_apply,
    stdGaussianCDFInvEReal_of_mem_Ioo hpA, stdGaussianCDFInvEReal_of_mem_Ioo hpB,
    ← EReal.coe_sub, ← EReal.coe_mul]

/-- **Theorem 1 (Post-smoothing filtering)**:
let `f_filter : E → F` be measurable and let `f_base : Ω → F → 𝒴` be any jointly measurable
deterministic or stochastic base classifier on `(Ω, μ)`. Let `g_post` be the smoothed classifier
formed by applying `f_base ∘ f_filter` to noisy inputs `x + ε` with `ε ~ 𝒩(0, σ² I)` (`σ > 0`).
If `pA_lo, pB_hi ∈ [0, 1]` satisfy
`ℙ(f_base(f_filter(x + ε)) = cA) ≥ pA_lo ≥ pB_hi ≥ max_{c ≠ cA} ℙ(f_base(f_filter(x + ε)) = c)`,
then `g_post(x + δ) = cA` for all `‖δ‖ < R_{Post-FRS}` (in `EReal`, with `Φ⁻¹(0) = -∞` and
`Φ⁻¹(1) = +∞`). -/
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
    (hpA_mem : pA_lo ∈ Set.Icc (0 : ℝ) 1) (hpB_mem : pB_hi ∈ Set.Icc (0 : ℝ) 1)
    (hpA : pA_lo ≤ classSmoothingProb (μ.prod (isotropicGaussian E σ)) Prod.snd
      (postFilteredBaseClassifier f_filter (fun p y => f_base p.1 y)) x cA)
    (hpAB : pB_hi ≤ pA_lo)
    (hpB : ∀ c : 𝒴, c ≠ cA →
      classSmoothingProb (μ.prod (isotropicGaussian E σ)) Prod.snd
        (postFilteredBaseClassifier f_filter (fun p y => f_base p.1 y)) x c ≤ pB_hi)
    {δ : E} (hδ_rad : ((‖δ‖ : ℝ) : EReal) < postFRSCertifiedRadiusEReal σ pA_lo pB_hi) :
    postFilteredSmoothedClassifier (μ.prod (isotropicGaussian E σ)) Prod.snd
      f_filter (fun p y => f_base p.1 y) (x + δ) = cA := by
  have hcomp_meas : Measurable (Function.uncurry (fun ω z => f_base ω (f_filter z))) :=
    hbase.comp (measurable_fst.prodMk (hfilter.comp measurable_snd))
  exact randomized_smoothing_certified_radius μ hσ
    (fun ω z => f_base ω (f_filter z)) hcomp_meas x cA hpA_mem hpB_mem hpA hpAB hpB hδ_rad

/-- Open-interval specialization of Theorem 1 (Post-smoothing filtering) for
`pA_lo, pB_hi ∈ (0, 1)` with real-valued certified radius. -/
theorem post_smoothing_filtering_certified_radius_Ioo {Ω E F 𝒴 : Type*} [MeasurableSpace Ω]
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
  refine post_smoothing_filtering_certified_radius μ hσ f_filter hfilter f_base hbase x cA
    (Set.Ioo_subset_Icc_self hpA_mem) (Set.Ioo_subset_Icc_self hpB_mem) hpA hpAB hpB ?_
  rwa [postFRSCertifiedRadiusEReal_of_mem_Ioo σ hpA_mem hpB_mem, EReal.coe_lt_coe_iff]

/-- Deterministic base classifier specialization of Theorem 1 (Post-smoothing filtering)
for `pA_lo, pB_hi ∈ [0, 1]`. -/
theorem det_post_smoothing_filtering_certified_radius {E F 𝒴 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F]
    [Fintype 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {σ : ℝ} (hσ : 0 < σ)
    (f_filter : E → F) (hfilter : Measurable f_filter)
    (f_base : F → 𝒴) (hbase : Measurable f_base)
    (x : E) (cA : 𝒴) {pA_lo pB_hi : ℝ}
    (hpA_mem : pA_lo ∈ Set.Icc (0 : ℝ) 1) (hpB_mem : pB_hi ∈ Set.Icc (0 : ℝ) 1)
    (hpA : pA_lo ≤ classSmoothingProb (isotropicGaussian E σ) id
      (fun _ z => f_base (f_filter z)) x cA)
    (hpAB : pB_hi ≤ pA_lo)
    (hpB : ∀ c : 𝒴, c ≠ cA →
      classSmoothingProb (isotropicGaussian E σ) id
        (fun _ z => f_base (f_filter z)) x c ≤ pB_hi)
    {δ : E} (hδ_rad : ((‖δ‖ : ℝ) : EReal) < postFRSCertifiedRadiusEReal σ pA_lo pB_hi) :
    detSmoothedClassifier (fun z => f_base (f_filter z)) σ (x + δ) = cA :=
  det_randomized_smoothing_certified_radius hσ (fun z => f_base (f_filter z))
    (hbase.comp hfilter) x cA hpA_mem hpB_mem hpA hpAB hpB hδ_rad

/-- Open-interval deterministic specialization of Theorem 1 (Post-smoothing filtering)
for `pA_lo, pB_hi ∈ (0, 1)`. -/
theorem det_post_smoothing_filtering_certified_radius_Ioo {E F 𝒴 : Type*}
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
  det_randomized_smoothing_certified_radius_Ioo hσ (fun z => f_base (f_filter z))
    (hbase.comp hfilter) x cA hpA_mem hpB_mem hpA hpAB hpB hδ_rad

/-- Pointwise open-radius deterministic robustness of `detSmoothedClassifier f σ` at `x`
whenever Theorem 1 yields a positive real certified radius `R > 0`. -/
theorem isStrictDetCertifiedRobust_detSmoothedClassifier {E 𝒴 : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [Fintype 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {σ : ℝ} (hσ : 0 < σ) (f : E → 𝒴) (hf : Measurable f) (x : E) (cA : 𝒴)
    {pA_lo pB_hi : ℝ} (hpA_mem : pA_lo ∈ Set.Ioo (0 : ℝ) 1)
    (hpB_mem : pB_hi ∈ Set.Ioo (0 : ℝ) 1)
    (hpA : pA_lo ≤ classSmoothingProb (isotropicGaussian E σ) id (fun _ => f) x cA)
    (hpAB : pB_hi < pA_lo)
    (hpB : ∀ c : 𝒴, c ≠ cA →
      classSmoothingProb (isotropicGaussian E σ) id (fun _ => f) x c ≤ pB_hi) :
    IsStrictDetCertifiedRobust (detSmoothedClassifier f σ) x
      (postFRSCertifiedRadius σ pA_lo pB_hi) := by
  have hrad_pos : 0 < postFRSCertifiedRadius σ pA_lo pB_hi := by
    rw [postFRSCertifiedRadius_apply]
    have hdiff : 0 < stdGaussianCDFInv pA_lo - stdGaussianCDFInv pB_hi :=
      sub_pos.mpr ((stdGaussianCDFInv_lt_stdGaussianCDFInv_iff hpB_mem hpA_mem).mpr hpAB)
    exact mul_pos (half_pos hσ) hdiff
  have hx : detSmoothedClassifier f σ x = cA := by
    simpa using det_randomized_smoothing_certified_radius_Ioo hσ f hf x cA hpA_mem hpB_mem
      hpA (le_of_lt hpAB) hpB (δ := 0) (by simpa [postFRSCertifiedRadius_apply] using hrad_pos)
  intro δ hδ
  rw [hx]
  exact (det_randomized_smoothing_certified_radius_Ioo hσ f hf x cA hpA_mem hpB_mem
    hpA (le_of_lt hpAB) hpB hδ).symm

/-- Practical binary/abstain specialization (`pA_lo ∈ (0, 1)`, `pB_hi = 1 - pA_lo`, Section IV):
`R_{Post-FRS} = σ * Φ⁻¹(pA_lo)`. -/
theorem postFRSCertifiedRadius_one_sub (σ : ℝ) {pA_lo : ℝ}
    (hpA_mem : pA_lo ∈ Set.Ioo (0 : ℝ) 1) :
    postFRSCertifiedRadius σ pA_lo (1 - pA_lo) = σ * stdGaussianCDFInv pA_lo := by
  rw [postFRSCertifiedRadius_apply, stdGaussianCDFInv_one_sub hpA_mem]
  ring

/-- Extended-real binary/abstain specialization (`pA_lo ∈ [0, 1]`, `pB_hi = 1 - pA_lo`,
`σ > 0`, Section IV): `R_{Post-FRS} = σ * Φ⁻¹(pA_lo)`. -/
theorem postFRSCertifiedRadiusEReal_one_sub {σ : ℝ} (hσ : 0 < σ) {pA_lo : ℝ}
    (hpA_mem : pA_lo ∈ Set.Icc (0 : ℝ) 1) :
    postFRSCertifiedRadiusEReal σ pA_lo (1 - pA_lo) =
      ((σ : ℝ) : EReal) * stdGaussianCDFInvEReal pA_lo := by
  rcases eq_or_lt_of_le hpA_mem.1 with rfl | hp0
  · rw [postFRSCertifiedRadiusEReal_apply, sub_zero, stdGaussianCDFInvEReal_zero,
      stdGaussianCDFInvEReal_one]
    have hbot : (⊥ - ⊤ : EReal) = ⊥ := rfl
    rw [hbot, EReal.coe_mul_bot_of_pos (half_pos hσ), EReal.coe_mul_bot_of_pos hσ]
  · rcases eq_or_lt_of_le hpA_mem.2 with rfl | hp1
    · rw [postFRSCertifiedRadiusEReal_apply, sub_self, stdGaussianCDFInvEReal_one,
        stdGaussianCDFInvEReal_zero]
      have htop : (⊤ - ⊥ : EReal) = ⊤ := rfl
      rw [htop, EReal.coe_mul_top_of_pos (half_pos hσ), EReal.coe_mul_top_of_pos hσ]
    · have hp_ioo : pA_lo ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, hp1⟩
      have h1p_ioo : 1 - pA_lo ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp1, sub_lt_self 1 hp0⟩
      rw [postFRSCertifiedRadiusEReal_of_mem_Ioo σ hp_ioo h1p_ioo,
        postFRSCertifiedRadius_one_sub σ hp_ioo, stdGaussianCDFInvEReal_of_mem_Ioo hp_ioo,
        EReal.coe_mul]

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

private lemma lipschitz_norm_add_sub_le {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f_filter : E → F} {L_lip : NNReal} (hL_pos : 0 < (L_lip : ℝ))
    (hlip : LipschitzWith L_lip f_filter) (x δ : E) {R_rs : ℝ}
    (hδ : ‖δ‖ ≤ R_rs / (L_lip : ℝ)) :
    ‖f_filter (x + δ) - f_filter x‖ ≤ R_rs := by
  calc
    ‖f_filter (x + δ) - f_filter x‖
        ≤ (L_lip : ℝ) * ‖(x + δ) - x‖ := hlip.norm_sub_le (x + δ) x
    _ = (L_lip : ℝ) * ‖δ‖ := by rw [add_sub_cancel_left]
    _ ≤ (L_lip : ℝ) * (R_rs / (L_lip : ℝ)) :=
        mul_le_mul_of_nonneg_left hδ (le_of_lt hL_pos)
    _ = R_rs := mul_div_cancel₀ R_rs hL_pos.ne'

/-- **Theorem 2 (Pre-smoothing filtering)**:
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
  have hnorm_filter : ‖f_filter (x + δ) - f_filter x‖ ≤ R_rs :=
    lipschitz_norm_add_sub_le hL_pos hlip x δ hδ
  have hev : {ω | preFilteredClassifier f_filter (f_rs ω) x =
      preFilteredClassifier f_filter (f_rs ω) (x + δ)} =
      {ω | f_rs ω (f_filter x) = f_rs ω (f_filter x + (f_filter (x + δ) - f_filter x))} := by
    ext ω
    simp
  rw [hev]
  exact hrs (f_filter x) (f_filter (x + δ) - f_filter x) hnorm_filter

/-- Pointwise randomized specialization of Theorem 2 at input `x`:
if `f_rs` is `(R_rs, α)`-certified robust at `f_filter x`, then `f_rs ∘ f_filter` is
`(R_rs / L_lip, α)`-certified robust at `x`. -/
theorem pre_smoothing_filtering_certified_radius_at {Ω E F 𝒴 : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f_filter : E → F} {L_lip : NNReal} (hL_pos : 0 < (L_lip : ℝ))
    (hlip : LipschitzWith L_lip f_filter)
    {f_rs : Ω → F → 𝒴} {x : E} {R_rs α : ℝ}
    (hrs : IsCertifiedRobustAt μ f_rs (f_filter x) R_rs α) :
    IsCertifiedRobustAt μ (fun ω z => preFilteredClassifier f_filter (f_rs ω) z) x
      (preFRSCertifiedRadius R_rs L_lip) α := by
  intro δ hδ
  have hnorm_filter : ‖f_filter (x + δ) - f_filter x‖ ≤ R_rs :=
    lipschitz_norm_add_sub_le hL_pos hlip x δ hδ
  have hev : {ω | preFilteredClassifier f_filter (f_rs ω) x =
      preFilteredClassifier f_filter (f_rs ω) (x + δ)} =
      {ω | f_rs ω (f_filter x) = f_rs ω (f_filter x + (f_filter (x + δ) - f_filter x))} := by
    ext ω
    simp
  rw [hev]
  exact hrs (f_filter (x + δ) - f_filter x) hnorm_filter

/-- Pointwise deterministic closed-radius specialization of Theorem 2 (`‖δ‖ ≤ R_rs / L_lip`). -/
theorem pre_smoothing_filtering_det_certified_radius {E F 𝒴 : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f_filter : E → F} {L_lip : NNReal} (hL_pos : 0 < (L_lip : ℝ))
    (hlip : LipschitzWith L_lip f_filter)
    {g_rs : F → 𝒴} {x : E} {R_rs : ℝ}
    (hrs : IsDetCertifiedRobust g_rs (f_filter x) R_rs) :
    IsDetCertifiedRobust (preFilteredClassifier f_filter g_rs) x
      (preFRSCertifiedRadius R_rs L_lip) := by
  intro δ hδ
  have hnorm_filter : ‖f_filter (x + δ) - f_filter x‖ ≤ R_rs :=
    lipschitz_norm_add_sub_le hL_pos hlip x δ hδ
  simpa using hrs (f_filter (x + δ) - f_filter x) hnorm_filter

/-- Pointwise deterministic strict-radius specialization of Theorem 2 (`‖δ‖ < R_rs / L_lip`),
directly composable with Theorem 1 on `g_rs` at `f_filter x`. -/
theorem pre_smoothing_filtering_strict_det_certified_radius {E F 𝒴 : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {f_filter : E → F} {L_lip : NNReal} (hL_pos : 0 < (L_lip : ℝ))
    (hlip : LipschitzWith L_lip f_filter)
    {g_rs : F → 𝒴} {x : E} {R_rs : ℝ}
    (hrs : IsStrictDetCertifiedRobust g_rs (f_filter x) R_rs) :
    IsStrictDetCertifiedRobust (preFilteredClassifier f_filter g_rs) x
      (preFRSCertifiedRadius R_rs L_lip) := by
  intro δ hδ
  have hnorm_filter : ‖f_filter (x + δ) - f_filter x‖ < R_rs := by
    calc
      ‖f_filter (x + δ) - f_filter x‖
          ≤ (L_lip : ℝ) * ‖(x + δ) - x‖ := hlip.norm_sub_le (x + δ) x
      _ = (L_lip : ℝ) * ‖δ‖ := by rw [add_sub_cancel_left]
      _ < (L_lip : ℝ) * (R_rs / (L_lip : ℝ)) :=
          mul_lt_mul_of_pos_left hδ hL_pos
      _ = R_rs := mul_div_cancel₀ R_rs hL_pos.ne'
  simpa using hrs (f_filter (x + δ) - f_filter x) hnorm_filter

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

private lemma halfspace_smoothing_prob_eq {W : ℕ} (x e₀ : IQWindow W) (he₀ : ‖e₀‖ = 1)
    (a : ℝ) (ha : 0 < a) (f_base : IQWindow W → Fin 3)
    (hf_base : f_base = fun y => if 0 ≤ inner ℝ y e₀ then 0 else 1) :
    classSmoothingProb (isotropicGaussian (IQWindow W) 1) id
      (fun _ z => f_base (a • z)) x 0 =
      stdGaussianCDF (inner ℝ x e₀) ∧
    (∀ c : Fin 3, c ≠ 0 →
      classSmoothingProb (isotropicGaussian (IQWindow W) 1) id
        (fun _ z => f_base (a • z)) x c ≤
        1 - stdGaussianCDF (inner ℝ x e₀)) := by
  have hne : (-e₀ : IQWindow W) ≠ 0 := by
    intro h
    have h0 : ‖(-e₀ : IQWindow W)‖ = 0 := by simp [h]
    rw [norm_neg, he₀] at h0
    norm_num at h0
  have hnorm_neg : ‖-e₀‖ = 1 := by rw [norm_neg, he₀]
  have hmeas_add : Measurable (fun ε : IQWindow W => x + ε) := measurable_const_add x
  have hset0 :
      {ε : IQWindow W | f_base (a • (x + ε)) = 0} =
        (fun ε : IQWindow W => x + ε) ⁻¹'
          {z : IQWindow W | inner ℝ (z - x) (-e₀) ≤ inner ℝ x e₀} := by
    ext ε
    simp only [hf_base, Set.mem_ofPred_eq, Set.mem_preimage, add_sub_cancel_left]
    rw [inner_smul_left, RCLike.conj_to_real]
    have hmul_iff : 0 ≤ a * inner ℝ (x + ε) e₀ ↔ 0 ≤ inner ℝ (x + ε) e₀ :=
      mul_nonneg_iff_of_pos_left ha
    by_cases h : 0 ≤ inner ℝ (x + ε) e₀
    · have ha' : 0 ≤ a * inner ℝ (x + ε) e₀ := mul_nonneg (le_of_lt ha) h
      simp [ha']
      linarith [inner_add_left (𝕜 := ℝ) x ε e₀]
    · have ha' : ¬ (0 ≤ a * inner ℝ (x + ε) e₀) := by rwa [hmul_iff]
      simp [ha']
      linarith [inner_add_left (𝕜 := ℝ) x ε e₀]
  have hset1 :
      {ε : IQWindow W | f_base (a • (x + ε)) = 1} =
        (fun ε : IQWindow W => x + ε) ⁻¹'
          {z : IQWindow W | inner ℝ x e₀ < inner ℝ (z - x) (-e₀)} := by
    ext ε
    simp only [hf_base, Set.mem_ofPred_eq, Set.mem_preimage, add_sub_cancel_left]
    rw [inner_smul_left, RCLike.conj_to_real]
    have hmul_iff : 0 ≤ a * inner ℝ (x + ε) e₀ ↔ 0 ≤ inner ℝ (x + ε) e₀ :=
      mul_nonneg_iff_of_pos_left ha
    by_cases h : 0 ≤ inner ℝ (x + ε) e₀
    · have ha' : 0 ≤ a * inner ℝ (x + ε) e₀ := mul_nonneg (le_of_lt ha) h
      simp [ha']
      linarith [inner_add_left (𝕜 := ℝ) x ε e₀]
    · have ha' : ¬ (0 ≤ a * inner ℝ (x + ε) e₀) := by rwa [hmul_iff]
      simp [ha']
      linarith [inner_add_left (𝕜 := ℝ) x ε e₀]
  have hmeas_inner : Measurable (fun z : IQWindow W => inner ℝ (z - x) (-e₀)) :=
    (continuous_inner.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).measurable
  have hm0 : MeasurableSet {z : IQWindow W | inner ℝ (z - x) (-e₀) ≤ inner ℝ x e₀} :=
    measurableSet_le hmeas_inner measurable_const
  have hm1 : MeasurableSet {z : IQWindow W | inner ℝ x e₀ < inner ℝ (z - x) (-e₀)} :=
    measurableSet_lt measurable_const hmeas_inner
  have hmap_real : ∀ S : Set (IQWindow W), MeasurableSet S →
      (isotropicGaussian (IQWindow W) 1).real ((fun ε => x + ε) ⁻¹' S) =
        (shiftedGaussian (IQWindow W) x 1).real S := fun S hS => by
    simp only [shiftedGaussian_eq_map_isotropicGaussian, Measure.real_def,
      Measure.map_apply hmeas_add hS]
  have hprob0 :
      classSmoothingProb (isotropicGaussian (IQWindow W) 1) id
        (fun _ z => f_base (a • z)) x 0 =
        stdGaussianCDF (inner ℝ x e₀) := by
    rw [classSmoothingProb_apply]
    simp only [id_eq]
    rw [hset0, hmap_real _ hm0,
      shiftedGaussian_halfspace_le_measureReal x hne zero_lt_one (inner ℝ x e₀),
      hnorm_neg, one_mul, div_one]
  refine ⟨hprob0, fun c hc => ?_⟩
  fin_cases c
  · exact absurd rfl hc
  · change (isotropicGaussian (IQWindow W) 1).real {ε | f_base (a • (x + ε)) = 1} ≤
      1 - stdGaussianCDF (inner ℝ x e₀)
    rw [hset1, hmap_real _ hm1,
      shiftedGaussian_halfspace_gt_measureReal x hne zero_lt_one (inner ℝ x e₀),
      hnorm_neg, one_mul, div_one]
  · change (isotropicGaussian (IQWindow W) 1).real {ε | f_base (a • (x + ε)) = (2 : Fin 3)} ≤
      1 - stdGaussianCDF (inner ℝ x e₀)
    have hset2 : {ε : IQWindow W | f_base (a • (x + ε)) = (2 : Fin 3)} = ∅ := by
      ext ε
      simp only [hf_base, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> decide
    rw [hset2, measureReal_empty]
    linarith [stdGaussianCDF_lt_one (inner ℝ x e₀)]

/-- Joint non-vacuity check on `IQWindow 4` (`W = 4`, 8 real dimensions, `K = 3` classes):
constructs a contractive linear filter (`L_lip = 1 / 2`), a non-constant base classifier
`f_base`, a point `x`, and a non-constant randomized classifier `f_rs` satisfying:
1. All Theorem 1 (`det_post_smoothing_filtering_certified_radius_Ioo`) hypotheses at `(x, 0)` with
   `σ = 1`, `pA_lo = Φ(2)`, `pB_hi = 1 - Φ(2)`, yielding strictly positive certified radius
   `postFRSCertifiedRadius 1 (Φ 2) (1 - Φ 2) = 2`;
2. Theorem 1 -> Theorem 2 pointwise composition on `detSmoothedClassifier f_base 1` at
   `f_filter x`, yielding `IsStrictDetCertifiedRobust` at `x` with amplified radius
   `preFRSCertifiedRadius (postFRSCertifiedRadius 1 (Φ 1) (1 - Φ 1)) (1 / 2) = 2`;
3. Global `(1, 1/2)`-certified robustness (`IsCertifiedRobust`) of `f_rs` and its Pre-FRS
   amplification (`preFRSCertifiedRadius 1 (1 / 2) = 2`) via Theorem 2. -/
theorem nonvacuity_witness_iqWindow :
    let pA_post := stdGaussianCDF 2
    let pB_post := 1 - stdGaussianCDF 2
    let pA_pre := stdGaussianCDF 1
    let pB_pre := 1 - stdGaussianCDF 1
    ∃ (f_filter : IQWindow 4 → IQWindow 4) (f_base : IQWindow 4 → Fin 3)
      (x : IQWindow 4) (f_rs : ℝ → IQWindow 4 → Fin 3),
      Measurable f_filter ∧
      LipschitzWith ⟨1 / 2, by norm_num⟩ f_filter ∧
      Measurable f_base ∧
      (∃ y₁ y₂ : IQWindow 4, f_base y₁ ≠ f_base y₂) ∧
      pA_post ∈ Set.Ioo (0 : ℝ) 1 ∧
      pB_post ∈ Set.Ioo (0 : ℝ) 1 ∧
      pB_post < pA_post ∧
      pA_post ≤ classSmoothingProb (isotropicGaussian (IQWindow 4) 1) id
        (fun _ z => f_base (f_filter z)) x 0 ∧
      (∀ c : Fin 3, c ≠ 0 →
        classSmoothingProb (isotropicGaussian (IQWindow 4) 1) id
          (fun _ z => f_base (f_filter z)) x c ≤ pB_post) ∧
      0 < postFRSCertifiedRadius 1 pA_post pB_post ∧
      (∀ δ : IQWindow 4, ‖δ‖ < postFRSCertifiedRadius 1 pA_post pB_post →
        detSmoothedClassifier (fun z => f_base (f_filter z)) 1 (x + δ) = 0) ∧
      pA_pre ∈ Set.Ioo (0 : ℝ) 1 ∧
      pB_pre ∈ Set.Ioo (0 : ℝ) 1 ∧
      pB_pre < pA_pre ∧
      IsStrictDetCertifiedRobust
        (preFilteredClassifier f_filter (detSmoothedClassifier f_base 1)) x
        (preFRSCertifiedRadius (postFRSCertifiedRadius 1 pA_pre pB_pre) (1 / 2)) ∧
      0 < preFRSCertifiedRadius (postFRSCertifiedRadius 1 pA_pre pB_pre) (1 / 2) ∧
      (∃ ω y₁ y₂, f_rs ω y₁ ≠ f_rs ω y₂) ∧
      IsCertifiedRobust (gaussianReal 0 1) f_rs 1 (1 / 2) ∧
      IsCertifiedRobust (gaussianReal 0 1)
        (fun ω z => preFilteredClassifier f_filter (f_rs ω) z)
        (preFRSCertifiedRadius 1 (1 / 2)) (1 / 2) := by
  let e₀ : IQWindow 4 := WithLp.toLp 2 fun p : Fin 2 × Fin 4 => if p = (0, 0) then 1 else 0
  let f_filter : IQWindow 4 → IQWindow 4 := fun z => (1 / 2 : ℝ) • z
  let f_base : IQWindow 4 → Fin 3 := fun y => if 0 ≤ inner ℝ y e₀ then 0 else 1
  let x : IQWindow 4 := (2 : ℝ) • e₀
  let f_rs : ℝ → IQWindow 4 → Fin 3 := fun ω y => if ω ≤ 0 then 0 else f_base y
  have he₀_norm_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsingle : (∑ p : Fin 2 × Fin 4, ‖e₀ p‖ ^ 2) = ‖e₀ (0, 0)‖ ^ 2 := by
      refine Finset.sum_eq_single (0, 0) (fun p _ hp => ?_) (fun h => absurd (Finset.mem_univ _) h)
      simp [e₀, hp]
    rw [hsingle]
    simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by
    nlinarith [norm_nonneg e₀]
  have hinner_x : inner ℝ x e₀ = 2 := by
    simp only [x]
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀_norm_sq]
    norm_num
  have hinner_fx : inner ℝ (f_filter x) e₀ = 1 := by
    simp only [f_filter, x, smul_smul]
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀_norm_sq]
    norm_num
  have hlip : LipschitzWith ⟨1 / 2, by norm_num⟩ f_filter := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun z₁ z₂ => ?_
    simp [f_filter, ← smul_sub, norm_smul]
    rfl
  have hfilter_meas : Measurable f_filter := hlip.continuous.measurable
  have hbase_meas : Measurable f_base := by
    have hinner_meas : Measurable (fun y : IQWindow 4 => inner ℝ y e₀) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable
    exact Measurable.ite (measurableSet_le measurable_const hinner_meas)
      measurable_const measurable_const
  have hpA_post_mem : stdGaussianCDF 2 ∈ Set.Ioo (0 : ℝ) 1 := stdGaussianCDF_mem_Ioo 2
  have hpB_post_mem : 1 - stdGaussianCDF 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr hpA_post_mem.2, sub_lt_self 1 hpA_post_mem.1⟩
  have hpAB_post : 1 - stdGaussianCDF 2 < stdGaussianCDF 2 := by
    have hhalf : stdGaussianCDF 0 < stdGaussianCDF 2 := strictMono_stdGaussianCDF (by norm_num)
    rw [stdGaussianCDF_zero] at hhalf
    linarith
  have hpA_pre_mem : stdGaussianCDF 1 ∈ Set.Ioo (0 : ℝ) 1 := stdGaussianCDF_mem_Ioo 1
  have hpB_pre_mem : 1 - stdGaussianCDF 1 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr hpA_pre_mem.2, sub_lt_self 1 hpA_pre_mem.1⟩
  have hpAB_pre : 1 - stdGaussianCDF 1 < stdGaussianCDF 1 := by
    have hhalf : stdGaussianCDF 0 < stdGaussianCDF 1 := strictMono_stdGaussianCDF (by norm_num)
    rw [stdGaussianCDF_zero] at hhalf
    linarith
  have hpost_probs := halfspace_smoothing_prob_eq x e₀ he₀_norm (1 / 2) (by norm_num) f_base rfl
  rw [hinner_x] at hpost_probs
  have hpre_probs :=
    halfspace_smoothing_prob_eq (f_filter x) e₀ he₀_norm 1 one_pos f_base rfl
  rw [hinner_fx] at hpre_probs
  have hpre_probs' :
      classSmoothingProb (isotropicGaussian (IQWindow 4) 1) id (fun _ => f_base)
        (f_filter x) 0 = stdGaussianCDF 1 ∧
      ∀ c : Fin 3, c ≠ 0 →
        classSmoothingProb (isotropicGaussian (IQWindow 4) 1) id (fun _ => f_base)
          (f_filter x) c ≤ 1 - stdGaussianCDF 1 := by
    simpa only [one_smul] using hpre_probs
  have hrs_det : IsStrictDetCertifiedRobust (detSmoothedClassifier f_base 1) (f_filter x)
      (postFRSCertifiedRadius 1 (stdGaussianCDF 1) (1 - stdGaussianCDF 1)) :=
    isStrictDetCertifiedRobust_detSmoothedClassifier zero_lt_one f_base hbase_meas (f_filter x) 0
      hpA_pre_mem hpB_pre_mem hpre_probs'.1.ge hpAB_pre hpre_probs'.2
  have hrs_glob : IsCertifiedRobust (gaussianReal 0 1) f_rs 1 (1 / 2) := by
    intro z δ _
    have hsub : Set.Iic (0 : ℝ) ⊆ {ω : ℝ | f_rs ω z = f_rs ω (z + δ)} := by
      intro ω hω
      simp only [Set.mem_Iic] at hω
      simp [f_rs, hω]
    have hcdf0 : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
      rw [← cdf_eq_real]
      exact stdGaussianCDF_zero
    have hle : 1 / 2 ≤ (gaussianReal 0 1).real {ω : ℝ | f_rs ω z = f_rs ω (z + δ)} := by
      calc
        (1 / 2 : ℝ) = (gaussianReal 0 1).real (Set.Iic 0) := hcdf0.symm
        _ ≤ (gaussianReal 0 1).real {ω : ℝ | f_rs ω z = f_rs ω (z + δ)} :=
          measureReal_mono hsub
    linarith
  have hL_pos : (0 : ℝ) < ((⟨1 / 2, by norm_num⟩ : NNReal) : ℝ) := by dsimp; norm_num
  refine ⟨f_filter, f_base, x, f_rs, hfilter_meas, hlip, hbase_meas, ?_,
    hpA_post_mem, hpB_post_mem, hpAB_post, hpost_probs.1.ge, hpost_probs.2, ?_, ?_,
    hpA_pre_mem, hpB_pre_mem, hpAB_pre, ?_, ?_, ?_, hrs_glob, ?_⟩
  · refine ⟨e₀, -e₀, ?_⟩
    have h1 : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm_sq]
    have h2 : inner ℝ (-e₀) e₀ = -1 := by rw [inner_neg_left, h1]
    simp [f_base, h2]
  · rw [postFRSCertifiedRadius_apply]
    have hlt : stdGaussianCDFInv (1 - stdGaussianCDF 2) < stdGaussianCDFInv (stdGaussianCDF 2) :=
      (stdGaussianCDFInv_lt_stdGaussianCDFInv_iff hpB_post_mem hpA_post_mem).mpr hpAB_post
    linarith
  · intro δ hδ
    exact det_post_smoothing_filtering_certified_radius_Ioo zero_lt_one f_filter hfilter_meas
      f_base hbase_meas x 0 hpA_post_mem hpB_post_mem hpost_probs.1.ge (le_of_lt hpAB_post)
      hpost_probs.2 hδ
  · exact pre_smoothing_filtering_strict_det_certified_radius hL_pos hlip hrs_det
  · rw [preFRSCertifiedRadius_apply, postFRSCertifiedRadius_apply]
    have hlt : stdGaussianCDFInv (1 - stdGaussianCDF 1) < stdGaussianCDFInv (stdGaussianCDF 1) :=
      (stdGaussianCDFInv_lt_stdGaussianCDFInv_iff hpB_pre_mem hpA_pre_mem).mpr hpAB_pre
    linarith
  · refine ⟨1, e₀, -e₀, ?_⟩
    have h1 : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm_sq]
    have h2 : inner ℝ (-e₀) e₀ = -1 := by rw [inner_neg_left, h1]
    simp [f_rs, f_base, h2]
  · exact pre_smoothing_filtering_certified_radius (gaussianReal 0 1) hL_pos hlip hrs_glob

end

end Papers.arxiv_2410_06339
