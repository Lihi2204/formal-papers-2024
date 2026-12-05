module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, Gourab Ghatak, Shobha
   Sundar Ram, "Fine Grained Analysis and Optimization of Large Scale Automotive Radar
   Networks", arXiv:2412.00441 (v1), https://arxiv.org/abs/2412.00441. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import PaperLib.Probability.Cdf.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Papers.arxiv_2412_00441.BinomialMomentsAndDetection
public import TauCeti.Analysis.Bochner.CharFun.Inversion

/-!
# Meta Distribution Reconstruction and Gil–Pelaez Inversion

Formalizes Section 4.3 of `arXiv:2412.00441v1`: Gil–Pelaez imaginary-moment `charFun`
identity and Fourier inversion, Chebyshev–Markov bounds for the truncated Hausdorff moment
problem (`eq:eq_sol`), discrete Markov witness, and infinite Hausdorff uniqueness/existence.
Section 5 bounds and optimization theorems are in `NetworkOptimization`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.00441v1`): Section 4.3
  (`main.tex:648-650`, `700-726`, `eq:eq_sol`).
- Erratum (`main.tex:716`): prints `(\inf F + \sup F)` without `1/2` from `main.tex:713-715`;
  `paperCmReconstructedCDFLiteral` exceeds `1` (`cm_reconstructed_half_erratum`), while
  `cmReconstructedCDF` restores `1/2`.
- Erratum (`main.tex:723`): prints `F^*_{p_{SF}}(x_0^{-1})` instead of `F^*_{p_{SF}}(x_0^-)`
  (`unitIntervalCdfLeft`), differing from `cmLowerBound` at `x_0 = 1/2`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2412_00441

/-! ### Section 4.3: Gil–Pelaez Inversion and Characteristic Function Link -/

/-- Distribution of `log (p_SF)` on `ℝ` induced by `p_SF` under probability measure `P`. -/
def logSuccessLaw {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) (p_SF : Ω₀ → ℝ) :
    Measure ℝ :=
  P.map (fun ω ↦ Real.log (p_SF ω))

/-- Defining equation for `logSuccessLaw`. -/
theorem logSuccessLaw_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) (p_SF : Ω₀ → ℝ) :
    logSuccessLaw P p_SF = P.map (fun ω ↦ Real.log (p_SF ω)) := (rfl)

/-- If `P` is a probability measure and `p_SF` is a.e. measurable, `logSuccessLaw P p_SF` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_logSuccessLaw {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    [IsProbabilityMeasure P] {p_SF : Ω₀ → ℝ} (hp_meas : AEMeasurable p_SF P) :
    IsProbabilityMeasure (logSuccessLaw P p_SF) := by
  rw [logSuccessLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (Real.measurable_log.comp_aemeasurable hp_meas)).mpr inferInstance

/-- **Gil–Pelaez imaginary-moment identity (`main.tex:648-650`)**: for `p_SF > 0` a.e.,
`∫ (p_SF)^{i u} dP = charFun (logSuccessLaw P p_SF) u`. -/
theorem imagMoment_eq_charFun {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    {p_SF : Ω₀ → ℝ} (hp_meas : AEMeasurable p_SF P) (hp_pos : ∀ᵐ ω ∂P, 0 < p_SF ω) (u : ℝ) :
    ∫ ω, ((p_SF ω : ℝ) : ℂ) ^ ((u : ℂ) * Complex.I) ∂P = charFun (logSuccessLaw P p_SF) u := by
  rw [charFun_apply_real, logSuccessLaw_def]
  have hlog_meas : AEMeasurable (fun ω ↦ Real.log (p_SF ω)) P :=
    Real.measurable_log.comp_aemeasurable hp_meas
  have hexp_asm : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
      (P.map (fun ω ↦ Real.log (p_SF ω))) :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)).stronglyMeasurable.aestronglyMeasurable
  rw [integral_map hlog_meas hexp_asm]
  refine integral_congr_ae ?_
  filter_upwards [hp_pos] with ω hω
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne'), ← Complex.ofReal_log hω.le]
  congr 1; ring

/-- The joint PLCP Palm measure `plcpProb lamV lamL R_P` is a probability measure. -/
instance isProbabilityMeasure_plcpProb (lamV lamL R_P : ℝ) :
    IsProbabilityMeasure (plcpProb lamV lamL R_P) := by
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc (0 : ℝ) R_P)) lamV
  have := sigmaFinite_plcpIntensity lamV lamL
  rw [plcpProb_def]; infer_instance

/-- Almost-everywhere measurability of `plcpCondSuccessProb` with respect to `plcpProb`. -/
theorem aemeasurable_plcpCondSuccessProb (lamV lamL p β_SF' α R_P : ℝ)
    {a_P b_P : ℝ × ℝ → ℝ} (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) :
    AEMeasurable (plcpCondSuccessProb p β_SF' α R_P a_P b_P) (plcpProb lamV lamL R_P) := by
  classical
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc (0 : ℝ) R_P)) lamV
  have := sigmaFinite_plcpIntensity lamV lamL
  let u₁ : ℝ → ℝ := (Icc (0 : ℝ) R_P).indicator (fun v ↦ Real.log (condSuccessFactor p β_SF' α v))
  have hu₁_meas : Measurable u₁ :=
    Measurable.indicator (by simp_rw [condSuccessFactor_def]; fun_prop) measurableSet_Icc
  have hf₁_meas : Measurable fun ω₁ : Measure ℝ ↦
      ∫ v in Icc 0 R_P, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁ := by
    rw [show (fun ω₁ : Measure ℝ ↦
        ∫ v in Icc 0 R_P, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁) =
        fun ω₁ ↦ ∫ v, u₁ v ∂(⟨id, measurable_id⟩ : Kernel (Measure ℝ) ℝ) ω₁ from
      funext fun ω₁ ↦ (integral_indicator measurableSet_Icc).symm]
    exact (hu₁_meas.stronglyMeasurable.integral_kernel
      (κ := (⟨id, measurable_id⟩ : Kernel (Measure ℝ) ℝ))).measurable
  let u_raw : (ℝ × ℝ) × Measure ℝ → ℝ := fun q ↦
    ∫ v in Icc (a_P q.1) (b_P q.1),
      Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2
  let u_good : (ℝ × ℝ) × Measure ℝ → ℝ := fun q ↦ egoFinSet.indicator (fun η ↦
    ∫ v in Icc (a_P q.1) (b_P q.1),
      - Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂η) q.2
  have hu_good_meas : Measurable u_good := by
    simpa [u_good] using
      measurable_street_u_good (p := p) (β_SF' := β_SF') (α := α) (r₀ := 0) ha_meas hb_meas
  have hg₂_meas : Measurable fun ω₂ : Measure ((ℝ × ℝ) × Measure ℝ) ↦ - ∫ q, u_good q ∂ω₂ :=
    (hu_good_meas.stronglyMeasurable.integral_kernel
      (κ := (⟨id, measurable_id⟩ :
        Kernel (Measure ((ℝ × ℝ) × Measure ℝ)) ((ℝ × ℝ) × Measure ℝ)))).measurable.neg
  let Bad : Set ((ℝ × ℝ) × Measure ℝ) := (univ : Set (ℝ × ℝ)) ×ˢ egoFinSetᶜ
  have hae_bad : ∀ᵐ ω₂ ∂((plcpIntensity lamV lamL).poissonLaw), ω₂ Bad = 0 :=
    ae_measure_bad_eq_zero (Λ := plcpIntensity lamV lamL) (Bad := Bad)
      (MeasurableSet.univ.prod measurableSet_egoFinSet.compl)
      (by rw [show Bad = univ ×ˢ egoFinSetᶜ from rfl, plcpIntensity_def, Measure.prod_prod,
        lineVehicleLaw_egoFinSet_compl, mul_zero])
  have hf₂_ae : (fun ω₂ : Measure ((ℝ × ℝ) × Measure ℝ) ↦ ∫ q, u_raw q ∂ω₂) =ᵐ[
      (plcpIntensity lamV lamL).poissonLaw] fun ω₂ ↦ - ∫ q, u_good q ∂ω₂ :=
    hae_bad.mono fun ω₂ hω₂ ↦ by
      have hae_q : u_raw =ᵐ[ω₂] fun q ↦ -u_good q := by
        rw [EventuallyEq, ae_iff]; refine measure_mono_null (fun q hq ↦ ?_) hω₂
        by_contra hnot
        have hmem : q.2 ∈ egoFinSet := by simpa [Bad] using hnot
        exact hq (by simp [u_good, u_raw, hmem, integral_neg])
      dsimp only; rw [integral_congr_ae hae_q, integral_neg]
  have hprod_ae : (fun ω : Measure ℝ × Measure ((ℝ × ℝ) × Measure ℝ) ↦
      Real.exp (∫ v in Icc 0 R_P, Real.log (condSuccessFactor p β_SF' α v) ∂ω.1 +
        (- ∫ q, u_good q ∂ω.2))) =ᵐ[plcpProb lamV lamL R_P]
      plcpCondSuccessProb p β_SF' α R_P a_P b_P := by
    rw [plcpProb_def]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hf₂_ae] with ω hω
    rw [plcpCondSuccessProb_def, hω]
  exact (((hf₁_meas.comp measurable_fst).add
    (hg₂_meas.comp measurable_snd)).exp).aemeasurable.congr hprod_ae

/-- **PLCP imaginary-moment / `charFun` identity (`Lemma 3` at `b = i u`, `main.tex:648-650`)**:
`charFun (logSuccessLaw (plcpProb ...) (plcpCondSuccessProb ...)) u = plcpMomentExpr ... (i u)`. -/
theorem imagMoment_plcpCondSuccessProb_eq_charFun
    {lamV lamL p β_SF' α R_P : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL)
    (hR_P : 0 < R_P) (ha_meas : Measurable a_P) (hb_meas : Measurable b_P)
    (hab : ∀ x, a_P x ≤ b_P x)
    (hint_seg : Integrable (fun x : ℝ × ℝ ↦ min (b_P x - a_P x) 1) (plpLineIntensity2D lamL))
    (u : ℝ) :
    charFun (logSuccessLaw (plcpProb lamV lamL R_P) (plcpCondSuccessProb p β_SF' α R_P a_P b_P))
        u =
      plcpMomentExpr lamV lamL p β_SF' α R_P a_P b_P ((u : ℂ) * Complex.I) := by
  have hm := aemeasurable_plcpCondSuccessProb lamV lamL p β_SF' α R_P ha_meas hb_meas
  have hpos : ∀ᵐ ω ∂(plcpProb lamV lamL R_P),
      0 < plcpCondSuccessProb p β_SF' α R_P a_P b_P ω :=
    ae_of_all _ fun ω ↦ plcpCondSuccessProb_pos p β_SF' α R_P a_P b_P ω
  rw [← imagMoment_eq_charFun (plcpProb lamV lamL R_P) hm hpos u]
  exact plcp_moment_eq_of_re_nonneg (by simp) hp0 hp1 hβ hlamV hlamL hR_P ha_meas hb_meas hab
    hint_seg

/-- Integrand `(Im (exp(-i u log z) M_{i u})) / u` in Gil–Pelaez inversion (`main.tex:650`). -/
def gilPelaezIntegrand (M_im : ℝ → ℂ) (z u : ℝ) : ℝ :=
  (Complex.exp (-(u : ℂ) * Real.log z * Complex.I) * M_im u).im / u

/-- Defining equation for `gilPelaezIntegrand`. -/
theorem gilPelaezIntegrand_def (M_im : ℝ → ℂ) (z u : ℝ) :
    gilPelaezIntegrand M_im z u =
      (Complex.exp (-(u : ℂ) * Real.log z * Complex.I) * M_im u).im / u := (rfl)

/-- Rewriting `gilPelaezIntegrand` at `z = exp x` for `M_im = charFun μ` in Fourier form. -/
theorem gilPelaezIntegrand_charFun_exp (μ : Measure ℝ) (x u : ℝ) :
    gilPelaezIntegrand (fun t ↦ charFun μ t) (Real.exp x) u =
      (Complex.exp (-(u : ℂ) * (x : ℂ) * Complex.I) * charFun μ u).im / u := by
  rw [gilPelaezIntegrand_def, Real.log_exp]

/-- Fourier inversion density tie-in (`TauCeti.Analysis.Bochner.CharFun.Inversion`): when
`charFun (logSuccessLaw P p_SF)` is integrable on `ℝ`, `logSuccessLaw P p_SF` has Lebesgue density
`(logSuccessLaw P p_SF).charFunDensity`. -/
theorem logSuccessLaw_eq_withDensity_charFunDensity {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] {p_SF : Ω₀ → ℝ} (hp_meas : AEMeasurable p_SF P)
    (h_int : Integrable (charFun (logSuccessLaw P p_SF))) :
    logSuccessLaw P p_SF =
      volume.withDensity fun x ↦ ENNReal.ofReal ((logSuccessLaw P p_SF).charFunDensity x) :=
  have _ : IsProbabilityMeasure (logSuccessLaw P p_SF) :=
    isProbabilityMeasure_logSuccessLaw P hp_meas
  Measure.eq_withDensity_charFunDensity h_int

/-- Explicit CDF representation via Fourier inversion when `charFun (logSuccessLaw P p_SF)` is
integrable: `cdf (logSuccessLaw P p_SF) x = ∫ t in Iic x, charFunDensity (logSuccessLaw P p_SF) t`.
-/
theorem cdf_logSuccessLaw_eq_integral_charFunDensity {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] {p_SF : Ω₀ → ℝ} (hp_meas : AEMeasurable p_SF P)
    (h_int : Integrable (charFun (logSuccessLaw P p_SF))) (x : ℝ) :
    ProbabilityTheory.cdf (logSuccessLaw P p_SF) x =
      ∫ t in Iic x, (logSuccessLaw P p_SF).charFunDensity t := by
  let μ := logSuccessLaw P p_SF
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_logSuccessLaw P hp_meas
  have hwd : μ = volume.withDensity fun t ↦ ENNReal.ofReal (μ.charFunDensity t) :=
    logSuccessLaw_eq_withDensity_charFunDensity P hp_meas h_int
  have hnonneg : ∀ t, 0 ≤ μ.charFunDensity t := μ.charFunDensity_nonneg
  have hintOn : IntegrableOn μ.charFunDensity (Iic x) := by
    refine ⟨μ.continuous_charFunDensity.continuousOn.aestronglyMeasurable measurableSet_Iic, ?_⟩
    have hm : μ (Iic x) = ∫⁻ t in Iic x, ENNReal.ofReal (μ.charFunDensity t) ∂volume := by
      conv_lhs => rw [hwd]; exact withDensity_apply _ measurableSet_Iic
    have hnorm : (fun t ↦ ‖μ.charFunDensity t‖ₑ) = fun t ↦ ENNReal.ofReal (μ.charFunDensity t) :=
      funext fun t ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hnonneg t)]
    change ∫⁻ t in Iic x, ‖μ.charFunDensity t‖ₑ ∂volume < ∞
    rw [hnorm, ← hm]; exact measure_lt_top μ (Iic x)
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
  change (μ (Iic x)).toReal = _
  rw [hwd, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hintOn (ae_of_all _ fun t ↦ hnonneg t),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦ hnonneg t)]

/-! ### Section 4.3: Truncated Hausdorff Moment Problem and Chebyshev–Markov Reconstruction -/

/-- Cumulative distribution function `μ {z ∈ [0, 1] | z ≤ x₀}` of a measure on `unitInterval`. -/
def unitIntervalCdf (μ : Measure unitInterval) (x₀ : ℝ) : ℝ :=
  μ.real {z : unitInterval | (z : ℝ) ≤ x₀}

/-- Defining equation for `unitIntervalCdf`. -/
theorem unitIntervalCdf_def (μ : Measure unitInterval) (x₀ : ℝ) :
    unitIntervalCdf μ x₀ = μ.real {z : unitInterval | (z : ℝ) ≤ x₀} := (rfl)

/-- Nonnegativity of `unitIntervalCdf`. -/
theorem unitIntervalCdf_nonneg (μ : Measure unitInterval) (x₀ : ℝ) : 0 ≤ unitIntervalCdf μ x₀ :=
  measureReal_nonneg

/-- Upper bound `unitIntervalCdf μ x₀ ≤ 1` for a probability measure on `unitInterval`. -/
theorem unitIntervalCdf_le_one (μ : Measure unitInterval) [IsProbabilityMeasure μ] (x₀ : ℝ) :
    unitIntervalCdf μ x₀ ≤ 1 :=
  (measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ

/-- Membership `unitIntervalCdf μ x₀ ∈ [0, 1]` for a probability measure on `unitInterval`. -/
theorem unitIntervalCdf_mem_Icc (μ : Measure unitInterval) [IsProbabilityMeasure μ] (x₀ : ℝ) :
    unitIntervalCdf μ x₀ ∈ Icc (0 : ℝ) 1 :=
  ⟨unitIntervalCdf_nonneg μ x₀, unitIntervalCdf_le_one μ x₀⟩

/-- Monotonicity of `unitIntervalCdf μ` for any finite measure `μ` on `unitInterval`. -/
theorem unitIntervalCdf_mono (μ : Measure unitInterval) [IsFiniteMeasure μ] :
    Monotone (unitIntervalCdf μ) := fun _ _ h ↦
  measureReal_mono (fun _ hz ↦ hz.trans h) (measure_ne_top μ _)

/-- Exact agreement between `unitIntervalCdf μ x₀` and
`ProbabilityTheory.cdf (μ.map Subtype.val) x₀`. -/
theorem unitIntervalCdf_eq_cdf_map (μ : Measure unitInterval) [IsProbabilityMeasure μ] (x₀ : ℝ) :
    unitIntervalCdf μ x₀ = ProbabilityTheory.cdf (μ.map Subtype.val) x₀ := by
  rw [ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply measurable_subtype_coe measurableSet_Iic, unitIntervalCdf_def]; rfl

/-- Left-hand CDF limit `μ {z ∈ [0, 1] | z < x₀}` of a measure on `unitInterval`. -/
def unitIntervalCdfLeft (μ : Measure unitInterval) (x₀ : ℝ) : ℝ :=
  μ.real {z : unitInterval | (z : ℝ) < x₀}

/-- Defining equation for `unitIntervalCdfLeft`. -/
theorem unitIntervalCdfLeft_def (μ : Measure unitInterval) (x₀ : ℝ) :
    unitIntervalCdfLeft μ x₀ = μ.real {z : unitInterval | (z : ℝ) < x₀} := (rfl)

/-- Nonnegativity of `unitIntervalCdfLeft`. -/
theorem unitIntervalCdfLeft_nonneg (μ : Measure unitInterval) (x₀ : ℝ) :
    0 ≤ unitIntervalCdfLeft μ x₀ := measureReal_nonneg

/-- Comparison `unitIntervalCdfLeft μ x₀ ≤ unitIntervalCdf μ x₀` for any finite measure `μ`. -/
theorem unitIntervalCdfLeft_le_unitIntervalCdf (μ : Measure unitInterval) [IsFiniteMeasure μ]
    (x₀ : ℝ) : unitIntervalCdfLeft μ x₀ ≤ unitIntervalCdf μ x₀ :=
  measureReal_mono (fun _ hz ↦ (Set.mem_ofPred_eq.mp hz).le) (measure_ne_top μ _)

/-- Class `\mathcal{F}_n` (`eq:eq_sol`) of probability measures on `[0, 1]` matching `m 1..m n`. -/
def truncatedMomentClass (m : ℕ → ℝ) (n : ℕ) : Set (Measure unitInterval) :=
  {μ : Measure unitInterval | IsProbabilityMeasure μ ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ n → ∫ z : unitInterval, (z : ℝ) ^ b ∂μ = m b}

/-- Defining equation for `truncatedMomentClass`. -/
theorem truncatedMomentClass_def (m : ℕ → ℝ) (n : ℕ) :
    truncatedMomentClass m n = {μ : Measure unitInterval | IsProbabilityMeasure μ ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ n → ∫ z : unitInterval, (z : ℝ) ^ b ∂μ = m b} := (rfl)

/-- Membership equivalence for `truncatedMomentClass`. -/
@[simp]
theorem mem_truncatedMomentClass_iff {m : ℕ → ℝ} {n : ℕ} {μ : Measure unitInterval} :
    μ ∈ truncatedMomentClass m n ↔ IsProbabilityMeasure μ ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ n → ∫ z : unitInterval, (z : ℝ) ^ b ∂μ = m b := Iff.rfl

/-- Inclusion `truncatedMomentClass m n₂ ⊆ truncatedMomentClass m n₁` for `n₁ ≤ n₂`. -/
theorem truncatedMomentClass_antitone (m : ℕ → ℝ) : Antitone (truncatedMomentClass m) :=
  fun _ _ h _ ⟨hp, hm⟩ ↦ ⟨hp, fun b hb1 hb2 ↦ hm b hb1 (hb2.trans h)⟩

/-- Chebyshev–Markov lower bound `inf_{F ∈ \mathcal{F}_n} F(x₀)`. -/
def cmLowerBound (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) : ℝ :=
  sInf ((fun μ ↦ unitIntervalCdf μ x₀) '' truncatedMomentClass m n)

/-- Defining equation for `cmLowerBound`. -/
theorem cmLowerBound_def (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) :
    cmLowerBound m n x₀ = sInf ((fun μ ↦ unitIntervalCdf μ x₀) '' truncatedMomentClass m n) := (rfl)

/-- Chebyshev–Markov upper bound `sup_{F ∈ \mathcal{F}_n} F(x₀)`. -/
def cmUpperBound (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) : ℝ :=
  sSup ((fun μ ↦ unitIntervalCdf μ x₀) '' truncatedMomentClass m n)

/-- Defining equation for `cmUpperBound`. -/
theorem cmUpperBound_def (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) :
    cmUpperBound m n x₀ = sSup ((fun μ ↦ unitIntervalCdf μ x₀) '' truncatedMomentClass m n) := (rfl)

/-- Reconstructed Chebyshev–Markov CDF `(1 / 2) * (cmLowerBound + cmUpperBound)`
(`main.tex:713-715`). -/
def cmReconstructedCDF (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (cmLowerBound m n x₀ + cmUpperBound m n x₀)

/-- Defining equation for `cmReconstructedCDF`. -/
theorem cmReconstructedCDF_def (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) :
    cmReconstructedCDF m n x₀ = (1 / 2 : ℝ) * (cmLowerBound m n x₀ + cmUpperBound m n x₀) := (rfl)

/-- Literal formula printed in `main.tex:716`, omitting the factor `1 / 2`. -/
def paperCmReconstructedCDFLiteral (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) : ℝ :=
  cmLowerBound m n x₀ + cmUpperBound m n x₀

/-- Defining equation for `paperCmReconstructedCDFLiteral`. -/
theorem paperCmReconstructedCDFLiteral_def (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) :
    paperCmReconstructedCDFLiteral m n x₀ = cmLowerBound m n x₀ + cmUpperBound m n x₀ := (rfl)

private lemma bddBelow_cmImage (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) :
    BddBelow ((fun μ ↦ unitIntervalCdf μ x₀) '' truncatedMomentClass m n) :=
  ⟨0, by rintro _ ⟨μ, _, rfl⟩; exact unitIntervalCdf_nonneg μ x₀⟩

private lemma bddAbove_cmImage (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) :
    BddAbove ((fun μ ↦ unitIntervalCdf μ x₀) '' truncatedMomentClass m n) :=
  ⟨1, by rintro _ ⟨μ, hμ, rfl⟩; exact @unitIntervalCdf_le_one μ hμ.1 x₀⟩

/-- Every measure matching the first `n` moments has CDF bounded below by `cmLowerBound`. -/
theorem cmLowerBound_le_of_mem {m : ℕ → ℝ} {n : ℕ} {x₀ : ℝ} {μ : Measure unitInterval}
    (hμ : μ ∈ truncatedMomentClass m n) : cmLowerBound m n x₀ ≤ unitIntervalCdf μ x₀ :=
  csInf_le (bddBelow_cmImage m n x₀) ⟨μ, hμ, rfl⟩

/-- Every measure matching the first `n` moments has CDF bounded above by `cmUpperBound`. -/
theorem le_cmUpperBound_of_mem {m : ℕ → ℝ} {n : ℕ} {x₀ : ℝ} {μ : Measure unitInterval}
    (hμ : μ ∈ truncatedMomentClass m n) : unitIntervalCdf μ x₀ ≤ cmUpperBound m n x₀ :=
  le_csSup (bddAbove_cmImage m n x₀) ⟨μ, hμ, rfl⟩

/-- Nonnegativity of `cmLowerBound`. -/
theorem cmLowerBound_nonneg (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) : 0 ≤ cmLowerBound m n x₀ :=
  Real.sInf_nonneg fun _ ⟨μ, _, hy⟩ ↦ hy ▸ unitIntervalCdf_nonneg μ x₀

/-- Upper bound `cmUpperBound m n x₀ ≤ 1`. -/
theorem cmUpperBound_le_one (m : ℕ → ℝ) (n : ℕ) (x₀ : ℝ) : cmUpperBound m n x₀ ≤ 1 :=
  Real.sSup_le (fun _ ⟨μ, hμ, hy⟩ ↦ hy ▸ @unitIntervalCdf_le_one μ hμ.1 x₀) zero_le_one

/-- Ordering `cmLowerBound ≤ cmUpperBound` when `truncatedMomentClass m n` is nonempty. -/
theorem cmLowerBound_le_cmUpperBound {m : ℕ → ℝ} {n : ℕ} {x₀ : ℝ}
    (hne : (truncatedMomentClass m n).Nonempty) : cmLowerBound m n x₀ ≤ cmUpperBound m n x₀ :=
  let ⟨_, hμ⟩ := hne; (cmLowerBound_le_of_mem hμ).trans (le_cmUpperBound_of_mem hμ)

/-- `cmReconstructedCDF m n x₀` lies in `[cmLowerBound, cmUpperBound]` and `[0, 1]` when
`truncatedMomentClass m n` is nonempty. -/
theorem cmReconstructedCDF_mem_Icc {m : ℕ → ℝ} {n : ℕ} {x₀ : ℝ}
    (hne : (truncatedMomentClass m n).Nonempty) :
    cmReconstructedCDF m n x₀ ∈ Icc (cmLowerBound m n x₀) (cmUpperBound m n x₀) ∧
      cmReconstructedCDF m n x₀ ∈ Icc (0 : ℝ) 1 := by
  have hlu := cmLowerBound_le_cmUpperBound (x₀ := x₀) hne
  have hmem : cmReconstructedCDF m n x₀ ∈ Icc (cmLowerBound m n x₀) (cmUpperBound m n x₀) :=
    ⟨by rw [cmReconstructedCDF_def]; linarith, by rw [cmReconstructedCDF_def]; linarith⟩
  exact ⟨hmem, ⟨(cmLowerBound_nonneg m n x₀).trans hmem.1,
    hmem.2.trans (cmUpperBound_le_one m n x₀)⟩⟩

/-- Monotonicity of `cmLowerBound` in the truncation order `n`. -/
theorem cmLowerBound_mono {m : ℕ → ℝ} {n₁ n₂ : ℕ} {x₀ : ℝ} (hn : n₁ ≤ n₂)
    (hne : (truncatedMomentClass m n₂).Nonempty) :
    cmLowerBound m n₁ x₀ ≤ cmLowerBound m n₂ x₀ :=
  csInf_le_csInf (bddBelow_cmImage m n₁ x₀) (hne.image _)
    (image_mono (truncatedMomentClass_antitone m hn))

/-- Antitonicity of `cmUpperBound` in the truncation order `n`. -/
theorem cmUpperBound_antitone {m : ℕ → ℝ} {n₁ n₂ : ℕ} {x₀ : ℝ} (hn : n₁ ≤ n₂)
    (hne : (truncatedMomentClass m n₂).Nonempty) :
    cmUpperBound m n₂ x₀ ≤ cmUpperBound m n₁ x₀ :=
  csSup_le_csSup (bddAbove_cmImage m n₁ x₀) (hne.image _)
    (image_mono (truncatedMomentClass_antitone m hn))

/-- Discrete Markov measure `∑ i : Fin k, (wts i) • δ_{pts i}` on `unitInterval`
(`main.tex:718-723`). -/
def markovDiscreteMeasure {k : ℕ} (pts : Fin k → unitInterval) (wts : Fin k → ℝ≥0) :
    Measure unitInterval :=
  ∑ i : Fin k, (wts i : ℝ≥0∞) • Measure.dirac (pts i)

/-- Defining equation for `markovDiscreteMeasure`. -/
theorem markovDiscreteMeasure_def {k : ℕ} (pts : Fin k → unitInterval) (wts : Fin k → ℝ≥0) :
    markovDiscreteMeasure pts wts = ∑ i : Fin k, (wts i : ℝ≥0∞) • Measure.dirac (pts i) := (rfl)

/-- Every `markovDiscreteMeasure` is a finite measure on `unitInterval`. -/
instance isFiniteMeasure_markovDiscreteMeasure {k : ℕ} (pts : Fin k → unitInterval)
    (wts : Fin k → ℝ≥0) : IsFiniteMeasure (markovDiscreteMeasure pts wts) := by
  rw [markovDiscreteMeasure_def]
  have _ (i : Fin k) : IsFiniteMeasure ((wts i : ℝ≥0∞) • Measure.dirac (pts i)) := ⟨by simp⟩
  infer_instance

/-- If weights sum to `1`, `markovDiscreteMeasure pts wts` is a probability measure on `[0, 1]`. -/
theorem isProbabilityMeasure_markovDiscreteMeasure {k : ℕ} (pts : Fin k → unitInterval)
    (wts : Fin k → ℝ≥0) (hw : ∑ i : Fin k, wts i = 1) :
    IsProbabilityMeasure (markovDiscreteMeasure pts wts) := by
  refine ⟨?_⟩
  rw [markovDiscreteMeasure_def]
  simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact_mod_cast hw

/-- Exact `b`-th moment evaluation of `markovDiscreteMeasure pts wts`. -/
theorem integral_pow_markovDiscreteMeasure {k : ℕ} (pts : Fin k → unitInterval)
    (wts : Fin k → ℝ≥0) (b : ℕ) :
    ∫ z : unitInterval, (z : ℝ) ^ b ∂(markovDiscreteMeasure pts wts) =
      ∑ i : Fin k, (wts i : ℝ) * (pts i : ℝ) ^ b := by
  rw [markovDiscreteMeasure_def, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, integral_dirac]
  · intro i _
    have _ : IsFiniteMeasure ((wts i : ℝ≥0∞) • Measure.dirac (pts i)) := ⟨by simp⟩
    exact ((continuous_subtype_val.pow b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.coe_ne_top

private lemma unitIntervalCdf_dirac (p : unitInterval) (x₀ : ℝ) :
    unitIntervalCdf (Measure.dirac p) x₀ = if (p : ℝ) ≤ x₀ then 1 else 0 := by
  rw [unitIntervalCdf_def, measureReal_def, Measure.dirac_apply' _
    (measurableSet_le measurable_subtype_coe measurable_const)]
  by_cases hp : (p : ℝ) ≤ x₀ <;> simp [hp]

private lemma unitIntervalCdfLeft_dirac (p : unitInterval) (x₀ : ℝ) :
    unitIntervalCdfLeft (Measure.dirac p) x₀ = if (p : ℝ) < x₀ then 1 else 0 := by
  rw [unitIntervalCdfLeft_def, measureReal_def, Measure.dirac_apply' _
    (measurableSet_lt measurable_subtype_coe measurable_const)]
  by_cases hp : (p : ℝ) < x₀ <;> simp [hp]

private lemma markovDiscreteMeasure_real_set {k : ℕ} (pts : Fin k → unitInterval)
    (wts : Fin k → ℝ≥0) {s : Set unitInterval} (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    (markovDiscreteMeasure pts wts).real s =
      ∑ i : Fin k, if pts i ∈ s then (wts i : ℝ) else 0 := by
  rw [markovDiscreteMeasure_def, measureReal_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rw [ENNReal.toReal_sum fun i _ ↦ by by_cases h : pts i ∈ s <;> simp [h]]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : pts i ∈ s <;> simp [h]

/-- Exact CDF evaluation of `markovDiscreteMeasure pts wts`. -/
theorem unitIntervalCdf_markovDiscreteMeasure {k : ℕ} (pts : Fin k → unitInterval)
    (wts : Fin k → ℝ≥0) (x₀ : ℝ) :
    unitIntervalCdf (markovDiscreteMeasure pts wts) x₀ =
      ∑ i : Fin k, if (pts i : ℝ) ≤ x₀ then (wts i : ℝ) else 0 := by
  simpa only [unitIntervalCdf_def, Set.mem_ofPred_eq] using markovDiscreteMeasure_real_set pts wts
    (measurableSet_le measurable_subtype_coe measurable_const)

/-- Exact left-limit CDF evaluation of `markovDiscreteMeasure pts wts`. -/
theorem unitIntervalCdfLeft_markovDiscreteMeasure {k : ℕ} (pts : Fin k → unitInterval)
    (wts : Fin k → ℝ≥0) (x₀ : ℝ) :
    unitIntervalCdfLeft (markovDiscreteMeasure pts wts) x₀ =
      ∑ i : Fin k, if (pts i : ℝ) < x₀ then (wts i : ℝ) else 0 := by
  simpa only [unitIntervalCdfLeft_def, Set.mem_ofPred_eq] using markovDiscreteMeasure_real_set pts
    wts (measurableSet_lt measurable_subtype_coe measurable_const)

private lemma mem_dirac_half :
    Measure.dirac (⟨1 / 2, by norm_num⟩ : unitInterval) ∈
      truncatedMomentClass (fun b ↦ (1 / 2 : ℝ) ^ b) 1 := by
  refine ⟨inferInstance, fun b hb1 hb2 ↦ ?_⟩
  obtain rfl : b = 1 := le_antisymm hb2 hb1
  simp

private lemma cmLowerBound_half_eq_zero :
    cmLowerBound (fun b ↦ (1 / 2 : ℝ) ^ b) 1 (1 / 2) = 0 := by
  refine le_antisymm ?_ (cmLowerBound_nonneg _ _ _)
  have hle : ∀ k : ℕ, cmLowerBound (fun b ↦ (1 / 2 : ℝ) ^ b) 1 (1 / 2) ≤ 2 / ((k : ℝ) + 6) := by
    intro k
    let x_k : unitInterval := ⟨1 / 2 + 1 / ((k : ℝ) + 4), ⟨by positivity, by
      have : 1 / ((k : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith⟩⟩
    let w₀ : ℝ≥0 := ⟨2 / ((k : ℝ) + 6), by positivity⟩
    let w₁ : ℝ≥0 := ⟨((k : ℝ) + 4) / ((k : ℝ) + 6), by positivity⟩
    let μ_k := markovDiscreteMeasure ![0, x_k] ![w₀, w₁]
    have hprob_k : IsProbabilityMeasure μ_k :=
      isProbabilityMeasure_markovDiscreteMeasure _ _ <| by
        rw [Fin.sum_univ_two, ← NNReal.coe_inj]
        have hk : (k : ℝ) + 6 ≠ 0 := by positivity
        change 2 / ((k : ℝ) + 6) + ((k : ℝ) + 4) / ((k : ℝ) + 6) = 1
        field_simp; ring
    have hmem_k : μ_k ∈ truncatedMomentClass (fun b ↦ (1 / 2 : ℝ) ^ b) 1 :=
      ⟨hprob_k, fun b hb1 hb2 ↦ by
        obtain rfl : b = 1 := le_antisymm hb2 hb1
        rw [integral_pow_markovDiscreteMeasure, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Set.Icc.coe_zero,
          pow_one, mul_zero, zero_add]
        have h1 : (k : ℝ) + 6 ≠ 0 := by positivity
        have h2 : (k : ℝ) + 4 ≠ 0 := by positivity
        change ((k : ℝ) + 4) / ((k : ℝ) + 6) * (1 / 2 + 1 / ((k : ℝ) + 4)) = 1 / 2
        field_simp; ring⟩
    have hcdf_k : unitIntervalCdf μ_k (1 / 2) = 2 / ((k : ℝ) + 6) := by
      rw [unitIntervalCdf_markovDiscreteMeasure, Fin.sum_univ_two]
      have hgt : ¬ ((x_k : ℝ) ≤ 1 / 2) := fun hx ↦ by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 4) := by positivity
        linarith [show (1 / 2 : ℝ) + 1 / ((k : ℝ) + 4) ≤ 1 / 2 from hx]
      split_ifs with h0 h1
      · simp only [Fin.isValue, Matrix.cons_val_one] at h1; exact absurd h1 hgt
      · change 2 / ((k : ℝ) + 6) + 0 = 2 / ((k : ℝ) + 6); ring
      · simp only [Fin.isValue, Matrix.cons_val_zero, Set.Icc.coe_zero] at h0; norm_num at h0
      · simp only [Fin.isValue, Matrix.cons_val_zero, Set.Icc.coe_zero] at h0; norm_num at h0
    exact (cmLowerBound_le_of_mem hmem_k).trans_eq hcdf_k
  by_contra hpos; push Not at hpos
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / cmLowerBound (fun b ↦ (1 / 2 : ℝ) ^ b) 1 (1 / 2))
  have hk_lt : 2 / ((k : ℝ) + 6) < cmLowerBound (fun b ↦ (1 / 2 : ℝ) ^ b) 1 (1 / 2) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 6)]
    have h1 : 2 < cmLowerBound (fun b ↦ (1 / 2 : ℝ) ^ b) 1 (1 / 2) * (k : ℝ) := by
      rw [mul_comm]; exact (div_lt_iff₀ hpos).mp hk
    nlinarith
  exact absurd (hle k) (not_le.mpr hk_lt)

/-- Concrete `Fin 2` non-vacuity and strict-spread witness (`main.tex:718-723`): for `m 1 = 1/2`
(`n = 1`) and `x₀ = 1/2`, both `(1/2) δ_0 + (1/2) δ_1` and `δ_{1/2}` lie in
`truncatedMomentClass m 1`, witnessing `cmLowerBound m 1 (1/2) = 0 = unitIntervalCdfLeft δ_{1/2}`
and `cmUpperBound m 1 (1/2) = 1 = unitIntervalCdf δ_{1/2}`. -/
theorem markov_two_point_witness :
    let m : ℕ → ℝ := fun b ↦ (1 / 2 : ℝ) ^ b
    let half : unitInterval := ⟨1 / 2, by norm_num⟩
    let μ_two := markovDiscreteMeasure ![0, 1] ![⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
    let μ_dir := Measure.dirac half
    μ_two ∈ truncatedMomentClass m 1 ∧ μ_dir ∈ truncatedMomentClass m 1 ∧
      unitIntervalCdf μ_two (1 / 2) = 1 / 2 ∧ cmLowerBound m 1 (1 / 2) = 0 ∧
      cmUpperBound m 1 (1 / 2) = 1 ∧ cmLowerBound m 1 (1 / 2) < cmUpperBound m 1 (1 / 2) ∧
      unitIntervalCdfLeft μ_dir (1 / 2) = cmLowerBound m 1 (1 / 2) ∧
      unitIntervalCdf μ_dir (1 / 2) = cmUpperBound m 1 (1 / 2) := by
  intro m half μ_two μ_dir
  have hprob_two : IsProbabilityMeasure μ_two :=
    isProbabilityMeasure_markovDiscreteMeasure _ _ <| by
      rw [Fin.sum_univ_two, ← NNReal.coe_inj]; change (1 / 2 : ℝ) + 1 / 2 = 1; norm_num
  have hmem_two : μ_two ∈ truncatedMomentClass m 1 := ⟨hprob_two, fun b hb1 hb2 ↦ by
    obtain rfl : b = 1 := le_antisymm hb2 hb1
    rw [integral_pow_markovDiscreteMeasure, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Set.Icc.coe_zero,
      Set.Icc.coe_one, pow_one, mul_zero, zero_add, mul_one, m]; rfl⟩
  have hmem_dir : μ_dir ∈ truncatedMomentClass m 1 := mem_dirac_half
  have hcdf_two : unitIntervalCdf μ_two (1 / 2) = 1 / 2 := by
    rw [unitIntervalCdf_markovDiscreteMeasure, Fin.sum_univ_two]
    split_ifs with h0 h1
    · simp only [Fin.isValue, Matrix.cons_val_one] at h1; norm_num at h1
    · change (1 / 2 : ℝ) + 0 = 1 / 2; norm_num
    · simp only [Fin.isValue, Matrix.cons_val_zero, Set.Icc.coe_zero] at h0; norm_num at h0
    · simp only [Fin.isValue, Matrix.cons_val_zero, Set.Icc.coe_zero] at h0; norm_num at h0
  have hleft_dir : unitIntervalCdfLeft μ_dir (1 / 2) = 0 := by
    rw [unitIntervalCdfLeft_dirac]; simp [half]
  have hcdf_dir : unitIntervalCdf μ_dir (1 / 2) = 1 := by rw [unitIntervalCdf_dirac]; simp [half]
  have hlow : cmLowerBound m 1 (1 / 2) = 0 := cmLowerBound_half_eq_zero
  have hhigh : cmUpperBound m 1 (1 / 2) = 1 := le_antisymm (cmUpperBound_le_one m 1 (1 / 2))
    (hcdf_dir.symm.trans_le (le_cmUpperBound_of_mem hmem_dir))
  exact ⟨hmem_two, hmem_dir, hcdf_two, hlow, hhigh, by linarith, by linarith, by linarith⟩

/-- **Source erratum witness (`main.tex:716` & `main.tex:723`)**:
1. Dropping `1/2` in `paperCmReconstructedCDFLiteral` yields `2 > 1` on `m b = (1/2)^b` at `x₀ = 1`,
   while `cmReconstructedCDF m 1 1 = 1`.
2. Literal `x_0⁻¹ = 2` for `x_0 = 1/2` evaluates `unitIntervalCdf μ_dir ((1/2)⁻¹) = 1 ≠ 0`,
   unlike `unitIntervalCdfLeft μ_dir (1/2) = 0 = cmLowerBound m 1 (1/2)`. -/
theorem cm_reconstructed_half_erratum :
    let m : ℕ → ℝ := fun b ↦ (1 / 2 : ℝ) ^ b
    let half : unitInterval := ⟨1 / 2, by norm_num⟩
    let μ_dir := Measure.dirac half
    1 < paperCmReconstructedCDFLiteral m 1 1 ∧ paperCmReconstructedCDFLiteral m 1 1 = 2 ∧
      cmReconstructedCDF m 1 1 = 1 ∧ unitIntervalCdf μ_dir ((1 / 2 : ℝ)⁻¹) = 1 ∧
      unitIntervalCdf μ_dir ((1 / 2 : ℝ)⁻¹) ≠ cmLowerBound m 1 (1 / 2) := by
  intro m half μ_dir
  have hmem_dir : μ_dir ∈ truncatedMomentClass m 1 := mem_dirac_half
  have hcdf_one : ∀ μ : Measure unitInterval, IsProbabilityMeasure μ →
      unitIntervalCdf μ 1 = 1 := fun μ _ ↦ by
    rw [unitIntervalCdf_def, show {z : unitInterval | (z : ℝ) ≤ 1} = Set.univ from by
      ext z; simp [unitInterval.le_one z], probReal_univ]
  have hlow1 : cmLowerBound m 1 1 = 1 := by
    rw [cmLowerBound_def]
    have hset : (fun μ ↦ unitIntervalCdf μ 1) '' truncatedMomentClass m 1 = {1} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨μ, hμ, hy⟩ ↦ by rw [← hy]; exact hcdf_one μ hμ.1,
        fun hy ↦ ⟨μ_dir, hmem_dir, by rw [hy, hcdf_one μ_dir inferInstance]⟩⟩
    rw [hset, csInf_singleton]
  have hhigh1 : cmUpperBound m 1 1 = 1 := le_antisymm (cmUpperBound_le_one m 1 1)
    ((hcdf_one μ_dir inferInstance).symm.trans_le (le_cmUpperBound_of_mem hmem_dir))
  have hinv_dir : unitIntervalCdf μ_dir ((1 / 2 : ℝ)⁻¹) = 1 := by
    rw [unitIntervalCdf_dirac]; norm_num [half]
  rw [paperCmReconstructedCDFLiteral_def, cmReconstructedCDF_def, hlow1, hhigh1, hinv_dir,
    cmLowerBound_half_eq_zero]
  exact ⟨by norm_num, by norm_num, by norm_num, rfl, by norm_num⟩

/-- **Infinite Hausdorff moment uniqueness (`main.tex:702`)**: two probability measures on
`[0, 1]` agreeing on all positive integer moments `b ≥ 1` are equal. -/
theorem hausdorff_unique_of_all_moments {m : ℕ → ℝ} {μ₁ μ₂ : Measure unitInterval}
    (h₁ : μ₁ ∈ ⋂ n : ℕ, truncatedMomentClass m n)
    (h₂ : μ₂ ∈ ⋂ n : ℕ, truncatedMomentClass m n) : μ₁ = μ₂ := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 1 else m n
  have hrep : ∀ μ, μ ∈ ⋂ n : ℕ, truncatedMomentClass m n →
      TauCeti.RepresentsHausdorffMoment μ a := fun μ hμ ↦ by
    have _ : IsProbabilityMeasure μ := (mem_iInter.mp hμ 1).1
    refine TauCeti.representsHausdorffMoment_iff.mpr ⟨inferInstance, fun n ↦ ?_⟩
    cases n with
    | zero => simp [a]
    | succ k =>
      exact ((mem_iInter.mp hμ (k + 1)).2 (k + 1) (Nat.succ_pos k) le_rfl).trans (by simp [a])
  exact (hrep μ₁ h₁).unique (hrep μ₂ h₂)

/-- **Infinite Hausdorff moment existence and uniqueness (`main.tex:702`)**: a normalized
completely monotone sequence (`m 0 = 1`) uniquely determines a measure in
`⋂ n, truncatedMomentClass m n`. -/
theorem existsUnique_of_isCompletelyMonotoneSeq {m : ℕ → ℝ}
    (hm : TauCeti.IsCompletelyMonotoneSeq m) (hm0 : m 0 = 1) :
    ∃! μ : Measure unitInterval, μ ∈ ⋂ n : ℕ, truncatedMomentClass m n := by
  let μ := TauCeti.hausdorffMeasure m
  have hprob : IsProbabilityMeasure μ :=
    (TauCeti.isProbabilityMeasure_hausdorffMeasure_iff hm).mpr hm0
  have hmem : μ ∈ ⋂ n : ℕ, truncatedMomentClass m n :=
    mem_iInter.mpr fun _ ↦ ⟨hprob, fun b _ _ ↦ TauCeti.integral_pow_hausdorffMeasure hm b⟩
  exact ⟨μ, hmem, fun _ hν ↦ hausdorff_unique_of_all_moments hν hmem⟩

end Papers.arxiv_2412_00441
