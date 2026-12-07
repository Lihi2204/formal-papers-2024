module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2411_08796.LevyOUSDE.Pathwise

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.LevyProcess.SubordinatorFourier
import PaperLib.Probability.StochasticProcess.Optional.Cadlag
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.BrownianMotion.QuadraticVariation
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Wiener–Poisson Noise Space, Driving Lévy Process, Compensators, and First Moments

Concrete Wiener–Poisson probability space `(LevyOUNoiseSpace, levyOUNoiseMeasure)` carrying an
independent standard Brownian motion `levyOUBrownian` and compound Poisson positive-exponential
jump subordinator `levyOUCompoundPoisson` with jump Lévy measure `expJumpLevyMeasure`, the
spectrally positive driving Lévy process `levyOUDriver`, the Lévy-driven Ornstein–Uhlenbeck
solution `levyOUProcess`, Poisson random measure compensator expectations, exact first moments,
discounted Itô–Dynkin and Green-operator identities, and the explicit $L^1$ bound with initial-state
counterexample (`lines 754–826` of `arXiv:2411.08796v1`).

## Main declarations

* `Papers.«arxiv-2411.08796».expJumpLevyMeasure`,
  `Papers.«arxiv-2411.08796».isSubordinatorLevyMeasure_expJumpLevyMeasure`,
  `Papers.«arxiv-2411.08796».LevyOUNoiseSpace`, `Papers.«arxiv-2411.08796».levyOUNoiseMeasure`,
  `Papers.«arxiv-2411.08796».levyOUBrownian`, `Papers.«arxiv-2411.08796».levyOUCompoundPoisson`,
  `Papers.«arxiv-2411.08796».levyOUDriver`,
  `Papers.«arxiv-2411.08796».isSpectrallyPositiveLevyProcess_levyOUDriver`,
  `Papers.«arxiv-2411.08796».levyOUProcess`.
* `Papers.«arxiv-2411.08796».integral_exp_neg_mul_jump_levyOUNoiseMeasure`,
  `Papers.«arxiv-2411.08796».levyOUCompensatedJumpMartingale`,
  `Papers.«arxiv-2411.08796».integral_levyOUCompensatedJumpMartingale`,
  `Papers.«arxiv-2411.08796».integral_levyOUProcess`,
  `Papers.«arxiv-2411.08796».integral_abs_levyOUProcess_le`,
  `Papers.«arxiv-2411.08796».not_forall_integral_abs_levyOUProcess_le_without_init`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`, Section 4):
  * Driving Lévy process $L_t = \sigma B_t + J_t$ (`lines 754–759`):
    `expJumpLevyMeasure`, `levyOUNoiseMeasure`, `levyOUDriver`,
    `isSpectrallyPositiveLevyProcess_levyOUDriver`, `levyOUProcess`.
  * `Eq. (17)`, `Eq. (18)`, `Eq. (19)`
    (`lines 766–807`): `integral_exp_neg_mul_jump_levyOUNoiseMeasure`,
    `integral_levyOUCompensatedJumpMartingale`, `integral_levyOUProcess`,
    `integral_abs_levyOUProcess_le`, `not_forall_integral_abs_levyOUProcess_le_without_init`.

## Formalization notes

* Section 4, line 806 (`arXiv:2411.08796v1`): the stated first-moment bound
  $\mathbb{E}_x(|X_t|) \le \frac{1}{\sqrt{\pi\gamma}} + \frac{\lambda t}{\beta}$ omits the
  decaying initial-state term $|x| e^{-\gamma t}$ (as well as the volatility scale $|\sigma|$ when
  $\sigma \ne 1$); at $t = 0$, $\mathbb{E}_x(|X_0|) = |x|$, which exceeds
  $\frac{1}{\sqrt{\pi\gamma}}$ whenever $|x| > \frac{1}{\sqrt{\pi\gamma}}$
  (`not_forall_integral_abs_levyOUProcess_le_without_init`). Including $|x| e^{-\gamma t}$ and
  $|\sigma|$ yields the global bound
  $\mathbb{E}_x(|X_t|) \le |x| e^{-\gamma t} + \frac{|\sigma|}{\sqrt{\pi\gamma}} +
  \frac{\lambda t}{\beta}$ (`integral_abs_levyOUProcess_le`), which still implies Fubini
  interchangeability on finite and discounted infinite horizons.
* Section 4, lines 803–804 (`arXiv:2411.08796v1`): line 803 contains a minor intermediate display
  typo $\sigma\,dJ_s$, corrected on line 804.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2411_08796

/-! ### Concrete Wiener–Poisson noise space and spectrally positive driving Lévy process -/

section LevyOUNoiseAndDriver

/-- Jump Lévy measure `λ β 1_{(0, ∞)}(y) e^{-β y} dy` of a compound Poisson process with arrival
rate `lam` and exponential(`β`) jump distribution. -/
noncomputable def expJumpLevyMeasure (lam β : ℝ) : Measure ℝ :=
  ENNReal.ofReal lam • ProbabilityTheory.expMeasure β

/-- Definitional unfolding of `ProbabilityTheory.expJumpLevyMeasure`. -/
theorem expJumpLevyMeasure_def (lam β : ℝ) :
    expJumpLevyMeasure lam β = ENNReal.ofReal lam • ProbabilityTheory.expMeasure β := by
  rw [expJumpLevyMeasure]

@[simp, grind =]
theorem expJumpLevyMeasure_apply (lam β : ℝ) (s : Set ℝ) :
    expJumpLevyMeasure lam β s = ENNReal.ofReal lam * ProbabilityTheory.expMeasure β s := by
  rw [expJumpLevyMeasure]; rfl

/-- `expJumpLevyMeasure lam β` is a finite Borel measure on `ℝ` for all real parameters. -/
instance instIsFiniteMeasureExpJumpLevyMeasure (lam β : ℝ) :
    IsFiniteMeasure (expJumpLevyMeasure lam β) where
  measure_univ_lt_top := by
    rw [expJumpLevyMeasure_apply]
    have hfin : ProbabilityTheory.expMeasure β univ < ∞ := by
      rcases lt_or_ge 0 β with hβ | hβ
      · have := isProbabilityMeasure_expMeasure hβ; exact measure_lt_top _ _
      · rw [expMeasure, gammaMeasure, withDensity_apply _ .univ, setLIntegral_univ]
        have hzero : ∀ x : ℝ, gammaPDF 1 β x = 0 := fun x ↦ by
          change exponentialPDF β x = 0; rw [exponentialPDF_eq]
          split_ifs with hx
          · exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hβ (Real.exp_nonneg _))
          · simp
        simp [hzero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- `expJumpLevyMeasure lam β` is a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_expJumpLevyMeasure (lam β : ℝ) :
    IsSubordinatorLevyMeasure (expJumpLevyMeasure lam β) := by
  have hIic : ProbabilityTheory.expMeasure β (Iic 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic,
      show Iic (0 : ℝ) = Iio 0 ∪ {0} by ext y; simp [le_iff_lt_or_eq],
      lintegral_union (measurableSet_singleton 0) (by simp [disjoint_singleton_right]),
      lintegral_gammaPDF_of_nonpos le_rfl,
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure, add_zero]
  have h0 : expJumpLevyMeasure lam β {0} = 0 := by
    refine le_antisymm ?_ zero_le
    calc expJumpLevyMeasure lam β {0}
        ≤ expJumpLevyMeasure lam β (Iic 0) := measure_mono (singleton_subset_iff.mpr le_rfl)
      _ = 0 := by simp [expJumpLevyMeasure_apply, hIic]
  refine ⟨⟨⟨h0, ?_⟩, ?_⟩, ?_⟩
  · refine (lintegral_mono (f := fun x ↦ ENNReal.ofReal (min (‖x‖ ^ 2) 1))
      (g := fun _ ↦ (1 : ℝ≥0∞)) fun x ↦ ?_).trans_lt ?_
    · simp
    · rw [lintegral_one]; exact measure_lt_top (expJumpLevyMeasure lam β) univ
  · rw [expJumpLevyMeasure_apply, hIic, mul_zero]
  · refine ((setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_).trans_eq
      (setLIntegral_one (Ioo 0 1))).trans_lt (measure_lt_top (expJumpLevyMeasure lam β) (Ioo 0 1))
    simpa using ENNReal.ofReal_le_ofReal hx.2.le

/-- Canonical product sample space `C(ℝ≥0, ℝ) × Measure (ℝ × ℝ)` carrying an independent continuous
Wiener trajectory and jump Poisson random measure. -/
abbrev LevyOUNoiseSpace : Type := C(ℝ≥0, ℝ) × Measure (ℝ × ℝ)

/-- Canonical product probability law on `LevyOUNoiseSpace` pairing `canonicalWienerMeasure` with
the homogeneous Poisson random measure of spatial jump intensity `expJumpLevyMeasure lam β`. -/
noncomputable def levyOUNoiseMeasure (lam β : ℝ) : Measure LevyOUNoiseSpace :=
  canonicalWienerMeasure.prod
    (((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw)

/-- Definitional unfolding of `ProbabilityTheory.levyOUNoiseMeasure`. -/
theorem levyOUNoiseMeasure_def (lam β : ℝ) :
    levyOUNoiseMeasure lam β =
      canonicalWienerMeasure.prod
        (((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw) := by
  rw [levyOUNoiseMeasure]

/-- `levyOUNoiseMeasure lam β` is a probability measure on `LevyOUNoiseSpace`. -/
instance instIsProbabilityMeasureLevyOUNoiseMeasure (lam β : ℝ) :
    IsProbabilityMeasure (levyOUNoiseMeasure lam β) := by
  rw [levyOUNoiseMeasure_def]; infer_instance

/-- Standard Brownian component `B_t(ω) = ω.1(max t 0) - ω.1(0)` on `LevyOUNoiseSpace`, vanishing
identically for `t ≤ 0`. -/
def levyOUBrownian (t : ℝ) (ω : LevyOUNoiseSpace) : ℝ :=
  ω.1 t.toNNReal - ω.1 0

/-- Definitional unfolding of `ProbabilityTheory.levyOUBrownian`. -/
theorem levyOUBrownian_def (t : ℝ) (ω : LevyOUNoiseSpace) :
    levyOUBrownian t ω = ω.1 t.toNNReal - ω.1 0 := by
  rw [levyOUBrownian]

@[simp, grind =]
theorem levyOUBrownian_apply (t : ℝ) (ω : LevyOUNoiseSpace) :
    levyOUBrownian t ω = ω.1 t.toNNReal - ω.1 0 := by
  rw [levyOUBrownian]

private lemma isLevyProcess_centeredWiener :
    IsLevyProcess canonicalWienerMeasure (fun (t : ℝ) (w : C(ℝ≥0, ℝ)) ↦ w t.toNNReal - w 0) := by
  let W : ℝ → C(ℝ≥0, ℝ) → ℝ := fun t w ↦ w t.toNNReal - w 0
  have hB0 := isPreBrownianReal_eval_canonicalWienerMeasure
  have hB : IsPreBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) ↦ w t - w 0)
      canonicalWienerMeasure :=
    hB0.congr fun t ↦ by filter_upwards [hB0.eval_zero_ae_eq_zero] with w hw0; simp [hw0]
  have hm (t : ℝ) : Measurable (W t) :=
    (ContinuousMap.measurable_eval t.toNNReal).sub (ContinuousMap.measurable_eval 0)
  have hind : HasIndepIncrements (fun t : ℝ≥0 ↦ W (t : ℝ)) canonicalWienerMeasure := by
    convert hB.hasIndepIncrements using 2 with t w; simp [W]
  have hcad (w : C(ℝ≥0, ℝ)) : IsCadlag (fun t : ℝ≥0 ↦ W (t : ℝ) w) :=
    (by dsimp [W]; fun_prop : Continuous fun t : ℝ≥0 ↦ W (t : ℝ) w).isCadlag
  refine ⟨⟨inferInstance, fun t _ ↦ hm t, ae_of_all _ fun w ↦ by simp,
    hind, fun s t hs hst ↦ ?_, fun t ht ε hε ↦ ?_⟩, hcad, fun w ↦ by simp⟩
  · have hlaw1 := hB.hasLaw_sub t.toNNReal s.toNNReal
    have hlaw2 := hB.hasLaw_eval (t - s).toNNReal
    have hdist : nndist (t.toNNReal : ℝ) (s.toNNReal : ℝ) = (t - s).toNNReal := by
      ext; rw [coe_nndist, Real.coe_toNNReal t (hs.trans hst), Real.coe_toNNReal s hs,
        Real.coe_toNNReal (t - s) (sub_nonneg.mpr hst), Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hlaw1.map_eq.trans (hdist ▸ hlaw2.map_eq.symm)
  · have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
    have hub : Tendsto (fun s : ℝ ↦ ENNReal.ofReal |s - t| * (ENNReal.ofReal (ε ^ 2))⁻¹)
        (𝓝[Ici 0] t) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ ENNReal.ofReal |s - t| * (ENNReal.ofReal (ε ^ 2))⁻¹) :=
        (ENNReal.continuous_mul_const (ENNReal.inv_ne_top.mpr hε2.ne')).comp
          (ENNReal.continuous_ofReal.comp (continuous_id.sub continuous_const).abs)
      simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hε2.ne') (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := canonicalWienerMeasure)
      (((hm s).sub (hm t)).pow_const 2 |>.ennreal_ofReal.aemeasurable) (ENNReal.ofReal (ε ^ 2))
    have hset : {w : C(ℝ≥0, ℝ) | ε < ‖W s w - W t w‖} ⊆
        {w : C(ℝ≥0, ℝ) | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((W s w - W t w) ^ 2)} :=
      fun w (hw : ε < _) ↦ ENNReal.ofReal_le_ofReal (by
        rw [Real.norm_eq_abs] at hw
        exact (sq_lt_sq' (by linarith [abs_nonneg (W s w - W t w)]) hw).le.trans_eq (sq_abs _))
    refine (mul_le_mul_right (measure_mono hset) (ENNReal.ofReal (ε ^ 2))).trans (hmarkov.trans ?_)
    have hsq_eq : ∫ w, (W s w - W t w) ^ 2 ∂canonicalWienerMeasure = |s - t| := by
      have hid (w : C(ℝ≥0, ℝ)) : W s w - W t w = w s.toNNReal - w t.toNNReal := by
        dsimp [W]; ring
      simp_rw [hid]
      rcases le_total s t with hst | hts
      · have hst' : s.toNNReal ≤ t.toNNReal := Real.toNNReal_mono hst
        have hq := hB0.integral_sq_sub_of_le hst'
        have h1 : (fun w : C(ℝ≥0, ℝ) ↦ (w s.toNNReal - w t.toNNReal) ^ 2) =
            fun w ↦ (w t.toNNReal - w s.toNNReal) ^ 2 := by ext w; ring
        simp_rw [h1]
        simpa [Real.coe_toNNReal s hs, Real.coe_toNNReal t ht,
          abs_of_nonpos (sub_nonpos.mpr hst)] using hq
      · have hts' : t.toNNReal ≤ s.toNNReal := Real.toNNReal_mono hts
        have hq := hB0.integral_sq_sub_of_le hts'
        simpa [Real.coe_toNNReal s hs, Real.coe_toNNReal t ht,
          abs_of_nonneg (sub_nonneg.mpr hts)] using hq
    have hint_sq : Integrable (fun w ↦ (W s w - W t w) ^ 2) canonicalWienerMeasure := by
      have hid (w : C(ℝ≥0, ℝ)) : W s w - W t w = w s.toNNReal - w t.toNNReal := by
        dsimp [W]; ring
      simp_rw [hid]; exact (hB0.memLp_sq_sub s.toNNReal t.toNNReal).integrable one_le_two
    have heq_lin : (∫⁻ a, ENNReal.ofReal ((W s - W t) a ^ 2) ∂canonicalWienerMeasure) =
        ENNReal.ofReal (∫ w, (W s w - W t w) ^ 2 ∂canonicalWienerMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    rw [heq_lin, hsq_eq]

/-- Under `levyOUNoiseMeasure lam β`, `t ↦ levyOUBrownian t` on `ℝ≥0` is a standard real Brownian
motion. -/
theorem isBrownianReal_levyOUBrownian (lam β : ℝ) :
    IsBrownianReal (fun (t : ℝ≥0) (ω : LevyOUNoiseSpace) ↦ levyOUBrownian t ω)
      (levyOUNoiseMeasure lam β) where
  toIsPreBrownianReal := by
    have hB0 := isPreBrownianReal_eval_canonicalWienerMeasure
    have hB : IsPreBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) ↦ w t - w 0)
        canonicalWienerMeasure :=
      hB0.congr fun t ↦ by filter_upwards [hB0.eval_zero_ae_eq_zero] with w hw0; simp [hw0]
    refine ⟨fun I ↦ ?_⟩
    rw [levyOUNoiseMeasure_def]
    simpa [levyOUBrownian_apply, Function.comp_def, Finset.restrict_def] using
      (hB.hasLaw I).fun_comp (MeasureTheory.measurePreserving_fst (μ := canonicalWienerMeasure)
        (ν := ((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw)).hasLaw
  cont := .of_forall fun ω ↦ by
    change Continuous fun t : ℝ≥0 ↦ ω.1 ((t : ℝ).toNNReal) - ω.1 0; fun_prop

/-- `levyOUBrownian` is a càdlàg Lévy process under `levyOUNoiseMeasure lam β`. -/
theorem isLevyProcess_levyOUBrownian (lam β : ℝ) :
    IsLevyProcess (levyOUNoiseMeasure lam β) levyOUBrownian :=
  isLevyProcess_centeredWiener.comp_measurePreserving MeasureTheory.measurePreserving_fst

/-- Compound Poisson jump component `J_t(ω) = prmSubordinator (expJumpLevyMeasure lam β) t ω.2` on
`LevyOUNoiseSpace` with rate `lam` and exponential(`β`) jumps. -/
noncomputable def levyOUCompoundPoisson (lam β t : ℝ) (ω : LevyOUNoiseSpace) : ℝ :=
  prmSubordinator (expJumpLevyMeasure lam β) t ω.2

/-- Definitional unfolding of `ProbabilityTheory.levyOUCompoundPoisson`. -/
theorem levyOUCompoundPoisson_def (lam β t : ℝ) (ω : LevyOUNoiseSpace) :
    levyOUCompoundPoisson lam β t ω = prmSubordinator (expJumpLevyMeasure lam β) t ω.2 := by
  rw [levyOUCompoundPoisson]

@[simp, grind =]
theorem levyOUCompoundPoisson_apply (lam β t : ℝ) (ω : LevyOUNoiseSpace) :
    levyOUCompoundPoisson lam β t ω = prmSubordinator (expJumpLevyMeasure lam β) t ω.2 := by
  rw [levyOUCompoundPoisson]

/-- `levyOUCompoundPoisson lam β` is a càdlàg subordinator under `levyOUNoiseMeasure lam β`. -/
theorem isSubordinator_levyOUCompoundPoisson (lam β : ℝ) :
    IsSubordinator (levyOUNoiseMeasure lam β) (levyOUCompoundPoisson lam β) :=
  isSubordinator_prod_snd
    (isSubordinator_prmSubordinator (isSubordinatorLevyMeasure_expJumpLevyMeasure lam β))

/-- Driving Lévy process `L_t(ω) = σ B_t(ω) + J_t(ω)` combining scaled Brownian diffusion and
compound Poisson positive exponential jumps. -/
noncomputable def levyOUDriver (σ lam β t : ℝ) (ω : LevyOUNoiseSpace) : ℝ :=
  σ * levyOUBrownian t ω + levyOUCompoundPoisson lam β t ω

/-- Definitional unfolding of `ProbabilityTheory.levyOUDriver`. -/
theorem levyOUDriver_def (σ lam β t : ℝ) (ω : LevyOUNoiseSpace) :
    levyOUDriver σ lam β t ω = σ * levyOUBrownian t ω + levyOUCompoundPoisson lam β t ω := by
  rw [levyOUDriver]

@[simp, grind =]
theorem levyOUDriver_apply (σ lam β t : ℝ) (ω : LevyOUNoiseSpace) :
    levyOUDriver σ lam β t ω = σ * levyOUBrownian t ω + levyOUCompoundPoisson lam β t ω := by
  rw [levyOUDriver]

/-- `levyOUDriver σ lam β` is a spectrally positive càdlàg Lévy process under
`levyOUNoiseMeasure lam β`. -/
theorem isSpectrallyPositiveLevyProcess_levyOUDriver (σ lam β : ℝ) :
    IsSpectrallyPositiveLevyProcess (levyOUNoiseMeasure lam β) (levyOUDriver σ lam β) := by
  have hW : IsLevyProcess canonicalWienerMeasure
      (fun (t : ℝ) (w : C(ℝ≥0, ℝ)) ↦ σ * (w t.toNNReal - w 0)) := by
    simpa [smul_eq_mul] using isLevyProcess_smul isLevyProcess_centeredWiener σ
  have hJ := isSubordinator_prmSubordinator (isSubordinatorLevyMeasure_expJumpLevyMeasure lam β)
  have hL : IsLevyProcess (levyOUNoiseMeasure lam β) (levyOUDriver σ lam β) := by
    rw [levyOUNoiseMeasure_def, show levyOUDriver σ lam β =
      fun t (p : LevyOUNoiseSpace) ↦
        σ * (p.1 t.toNNReal - p.1 0) + prmSubordinator (expJumpLevyMeasure lam β) t p.2 from rfl]
    exact isLevyProcess_prod_add hW hJ.isLevyProcess
  refine ⟨hL, fun ω ↦ ⟨hL.isCadlag ω, fun t ht ↦ ?_⟩⟩
  have hcont_B : Continuous (fun s : ℝ ↦ σ * levyOUBrownian s ω) := by
    dsimp [levyOUBrownian]; fun_prop
  have hsp_J := hJ.isSpectrallyPositiveLevyProcess.2 ω.2
  have htend : Tendsto (fun s ↦ levyOUDriver σ lam β s ω) (𝓝[<] t)
      (𝓝 (σ * levyOUBrownian t ω + pathLeftLim (prmSubordinator (expJumpLevyMeasure lam β) · ω.2)
        t)) :=
    ((hcont_B.tendsto t).mono_left nhdsWithin_le_nhds).add (tendsto_pathLeftLim hsp_J.1 ht)
  change pathLeftLim (fun s ↦ levyOUDriver σ lam β s ω) t ≤ levyOUDriver σ lam β t ω
  rw [pathLeftLim_eq_of_tendsto ht htend, levyOUDriver_apply, levyOUCompoundPoisson_apply]
  linarith [hsp_J.2 ht]

/-- Concrete Lévy-driven Ornstein–Uhlenbeck process `X_t^x(ω)` solving
`dX_t = -γ X_{t^-} dt + σ dB_t + dJ_t` with `X_0 = x` on `(LevyOUNoiseSpace, levyOUNoiseMeasure)`.
-/
noncomputable def levyOUProcess (γ σ lam β x t : ℝ) (ω : LevyOUNoiseSpace) : ℝ :=
  ornsteinUhlenbeckDrivenPath γ x (fun s ↦ levyOUDriver σ lam β s ω) t

/-- Definitional unfolding of `ProbabilityTheory.levyOUProcess`. -/
theorem levyOUProcess_def (γ σ lam β x t : ℝ) (ω : LevyOUNoiseSpace) :
    levyOUProcess γ σ lam β x t ω =
      ornsteinUhlenbeckDrivenPath γ x (fun s ↦ levyOUDriver σ lam β s ω) t := by
  rw [levyOUProcess]

@[simp, grind =]
theorem levyOUProcess_apply (γ σ lam β x t : ℝ) (ω : LevyOUNoiseSpace) :
    levyOUProcess γ σ lam β x t ω =
      ornsteinUhlenbeckDrivenPath γ x (fun s ↦ levyOUDriver σ lam β s ω) t := by
  rw [levyOUProcess]

/-- Every sample path of `levyOUProcess` is spectrally positive (and hence càdlàg on `[0, ∞)`). -/
theorem isSpectrallyPositivePath_levyOUProcess (γ σ lam β x : ℝ) (ω : LevyOUNoiseSpace) :
    IsSpectrallyPositivePath (fun t ↦ levyOUProcess γ σ lam β x t ω) :=
  isSpectrallyPositivePath_ornsteinUhlenbeckDrivenPath γ x
    ((isSpectrallyPositiveLevyProcess_levyOUDriver σ lam β).2 ω)

/-- Every sample path of `levyOUProcess` is càdlàg on `[0, ∞)`. -/
theorem isCadlag_levyOUProcess (γ σ lam β x : ℝ) (ω : LevyOUNoiseSpace) :
    IsCadlag (fun t : ℝ≥0 ↦ levyOUProcess γ σ lam β x t ω) :=
  (isSpectrallyPositivePath_levyOUProcess γ σ lam β x ω).1

end LevyOUNoiseAndDriver

/-! ### Poisson random measure compensator expectations, exact mean, and $L^1$ bounds -/

section CompensatorAndMoments

private lemma bochner_eq_toReal_lintegral_of_nonneg {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x) (ν : Measure X) :
    ∫ x, f x ∂ν = (∫⁻ x, ENNReal.ofReal (f x) ∂ν).toReal := by
  by_cases hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂ν < ∞
  · exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hf.aestronglyMeasurable
  · have htop : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = ∞ := top_unique (le_of_not_gt hfin)
    have hnot : ¬ Integrable f ν := fun hi ↦ hfin <| by
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hnn _)] using hi.2
    rw [htop, ENNReal.toReal_top, integral_undef hnot]

private lemma campbell_poissonLaw_nonneg {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {f : X → ℝ} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    (hint : Integrable f Λ) :
    Measurable (fun ν : Measure X ↦ ∫ x, f x ∂ν) ∧
      Integrable (fun ν : Measure X ↦ ∫ x, f x ∂ν) Λ.poissonLaw ∧
      ∫ ν, (∫ x, f x ∂ν) ∂Λ.poissonLaw = ∫ x, f x ∂Λ := by
  have heq : (fun ν : Measure X ↦ ∫ x, f x ∂ν) =
      fun ν ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂ν).toReal :=
    funext (bochner_eq_toReal_lintegral_of_nonneg hf hnn)
  have hm_lin : Measurable (fun ν : Measure X ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂ν) :=
    Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)
  have hm : Measurable (fun ν : Measure X ↦ ∫ x, f x ∂ν) := by
    rw [heq]; exact hm_lin.ennreal_toReal
  have hjoin : ∫⁻ ν, ∫⁻ x, ENNReal.ofReal (f x) ∂ν ∂Λ.poissonLaw =
      ∫⁻ x, ENNReal.ofReal (f x) ∂Λ := by
    rw [← Measure.lintegral_join (f := fun x ↦ ENNReal.ofReal (f x))
        (ENNReal.measurable_ofReal.comp hf).aemeasurable, Measure.join_poissonLaw]
  have hΛ_lt : ∫⁻ x, ENNReal.ofReal (f x) ∂Λ < ∞ := by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hnn _)] using hint.2
  have hae_lt : ∀ᵐ ν ∂Λ.poissonLaw, ∫⁻ x, ENNReal.ofReal (f x) ∂ν < ∞ :=
    ae_lt_top hm_lin (hjoin.trans_lt hΛ_lt).ne
  have hi_out : Integrable (fun ν : Measure X ↦ ∫ x, f x ∂ν) Λ.poissonLaw := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_congr_ae ?_).trans_lt (hjoin.trans_lt hΛ_lt)
    filter_upwards [hae_lt] with ν hν
    rw [bochner_eq_toReal_lintegral_of_nonneg hf hnn ν,
      Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hν.ne]
  refine ⟨hm, hi_out, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ν ↦ integral_nonneg hnn) hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hf.aestronglyMeasurable, ← hjoin]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hae_lt] with ν hν
  rw [bochner_eq_toReal_lintegral_of_nonneg hf hnn ν, ENNReal.ofReal_toReal hν.ne]

lemma setIntegral_Ioi_expJumpLevyMeasure_eq {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    {g : ℝ → ℝ} (_hg : Measurable g) :
    ∫ y in Ioi (0 : ℝ), g y ∂(expJumpLevyMeasure lam β) =
      lam * ∫ y in Ioi (0 : ℝ), (β * Real.exp (-(β * y))) * g y := by
  rw [expJumpLevyMeasure_def, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal hlam, smul_eq_mul]
  congr 1
  rw [expMeasure, gammaMeasure]
  have hpdf_eq : gammaPDF 1 β = fun x ↦ ENNReal.ofReal (gammaPDFReal 1 β x) := rfl
  rw [hpdf_eq, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_gammaPDFReal 1 β).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hpd : gammaPDFReal 1 β y = β * Real.exp (-(β * y)) := by
    unfold gammaPDFReal; simp [hy.le]
  have hnn : 0 ≤ gammaPDFReal 1 β y := by rw [hpd]; positivity
  rw [ENNReal.toReal_ofReal hnn, hpd, smul_eq_mul]

lemma integrableOn_id_expJumpLevyMeasure {lam β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun y : ℝ ↦ y) (Ioi (0 : ℝ)) (expJumpLevyMeasure lam β) := by
  rcases le_or_gt lam 0 with hlam | hlam
  · rw [expJumpLevyMeasure_def, ENNReal.ofReal_eq_zero.mpr hlam, zero_smul]
    simp [IntegrableOn]
  · rw [IntegrableOn, expJumpLevyMeasure_def, Measure.restrict_smul]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [expMeasure, gammaMeasure, restrict_withDensity measurableSet_Ioi]
    have hpdf_eq : gammaPDF 1 β = fun x ↦ ENNReal.ofReal (gammaPDFReal 1 β x) := rfl
    rw [hpdf_eq, integrable_withDensity_iff_integrable_smul'
      (measurable_gammaPDFReal 1 β).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hG := Real.GammaIntegral_convergent (s := 2) zero_lt_two
    have hmap : IntegrableOn (fun y : ℝ ↦ Real.exp (-(β * y)) * (β * y) ^ ((2 : ℝ) - 1))
        (Ioi (0 : ℝ)) volume := by
      have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-(β * y)) * (β * y) ^ ((2 : ℝ) - 1))
          (Ioi (0 : ℝ)) volume :=
        (integrableOn_Ioi_comp_mul_left_iff
          (fun u : ℝ ↦ Real.exp (-u) * u ^ ((2 : ℝ) - 1)) 0 hβ).mpr (by simpa using hG)
      exact h1
    refine hmap.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    have hpd : gammaPDFReal 1 β y = β * Real.exp (-(β * y)) := by
      unfold gammaPDFReal; simp [hy.le]
    have hnn : 0 ≤ gammaPDFReal 1 β y := by rw [hpd]; positivity
    change _ = (ENNReal.ofReal (gammaPDFReal 1 β y)).toReal • y
    rw [ENNReal.toReal_ofReal hnn, hpd, smul_eq_mul]
    norm_num; ring

private lemma setIntegral_id_expJumpLevyMeasure {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) :
    ∫ y in Ioi (0 : ℝ), y ∂(expJumpLevyMeasure lam β) = lam / β := by
  change ∫ y in Ioi (0 : ℝ), id y ∂(expJumpLevyMeasure lam β) = lam / β
  rw [setIntegral_Ioi_expJumpLevyMeasure_eq hlam hβ measurable_id]
  have h1 : (∫ y in Ioi (0 : ℝ), (β * Real.exp (-(β * y))) * id y) =
      β * ∫ y in Ioi (0 : ℝ), y ^ ((2 : ℝ) - 1) * Real.exp (-(β * y)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [id_eq]; norm_num; ring
  rw [h1, Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_two hβ,
    show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1]
  norm_num; field_simp

/-- **Poisson random measure expectation identity (`lines 792–795`)**: for `0 ≤ lam`, `0 < β`,
`0 ≤ t`, and `α : ℝ`, the expected discounted jump sum over `(0, t] × (0, ∞)` equals the
compensator integral `∫ s in Ioc 0 t, exp (-α * s) * (lam / β)`. -/
theorem integral_exp_neg_mul_jump_levyOUNoiseMeasure {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    (α : ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    ∫ ω, (∫ p in Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ), Real.exp (-α * p.1) * p.2 ∂ω.2)
        ∂(levyOUNoiseMeasure lam β) =
      ∫ s in Ioc (0 : ℝ) t, Real.exp (-α * s) * (lam / β) := by
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)
  let A : Set (ℝ × ℝ) := Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ)
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioi
  let f : ℝ × ℝ → ℝ := A.indicator (fun p ↦ Real.exp (-α * p.1) * p.2)
  have hf_meas : Measurable f :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      measurable_snd).indicator hA
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ by
    by_cases hp : p ∈ A
    · simp only [f, indicator_of_mem hp]; exact mul_nonneg (Real.exp_nonneg _) hp.2.le
    · simp [f, hp]
  have hint_s : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * s)) (Ioc (0 : ℝ) t) volume :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t).1
  have hint_f : Integrable f Λ := by
    rw [integrable_indicator_iff hA, IntegrableOn, ← Measure.prod_restrict,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    exact hint_s.mul_prod (integrableOn_id_expJumpLevyMeasure hβ)
  have hcamp := campbell_poissonLaw_nonneg Λ hf_meas hf_nn hint_f
  have hprod : ∫ ω, (∫ p in A, Real.exp (-α * p.1) * p.2 ∂ω.2) ∂(levyOUNoiseMeasure lam β) =
      ∫ ν, (∫ p, f p ∂ν) ∂Λ.poissonLaw := by
    simp_rw [← integral_indicator hA]
    rw [levyOUNoiseMeasure_def, integral_fun_snd (fun ν ↦ ∫ p, f p ∂ν),
      probReal_univ, one_smul]
  rw [hprod, hcamp.2.2, integral_indicator hA, ← Measure.prod_restrict,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
    integral_prod_mul (f := fun s : ℝ ↦ Real.exp (-α * s)) (g := fun y : ℝ ↦ y),
    setIntegral_id_expJumpLevyMeasure hlam hβ, ← integral_mul_const]

/-- Centered compensated Poisson jump process
`M_t(ω) = ∫_{(0, t] × (0, ∞)} e^{-α s} y (ω.2(ds, dy) - ds ⊗ ν(dy))` from lines 789–791. -/
noncomputable def levyOUCompensatedJumpMartingale (lam β α t : ℝ) (ω : LevyOUNoiseSpace) : ℝ :=
  (∫ p in Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ), Real.exp (-α * p.1) * p.2 ∂ω.2) -
    ∫ s in Ioc (0 : ℝ) t, Real.exp (-α * s) * (lam / β)

/-- Definitional unfolding of `ProbabilityTheory.levyOUCompensatedJumpMartingale`. -/
theorem levyOUCompensatedJumpMartingale_def (lam β α t : ℝ) (ω : LevyOUNoiseSpace) :
    levyOUCompensatedJumpMartingale lam β α t ω =
      (∫ p in Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ), Real.exp (-α * p.1) * p.2 ∂ω.2) -
        ∫ s in Ioc (0 : ℝ) t, Real.exp (-α * s) * (lam / β) := by
  rw [levyOUCompensatedJumpMartingale]

@[simp, grind =]
theorem levyOUCompensatedJumpMartingale_apply (lam β α t : ℝ) (ω : LevyOUNoiseSpace) :
    levyOUCompensatedJumpMartingale lam β α t ω =
      (∫ p in Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ), Real.exp (-α * p.1) * p.2 ∂ω.2) -
        ∫ s in Ioc (0 : ℝ) t, Real.exp (-α * s) * (lam / β) := by
  rw [levyOUCompensatedJumpMartingale]

/-- The compensated jump process `levyOUCompensatedJumpMartingale` has expectation `0`
(`lines 789–791`). -/
theorem integral_levyOUCompensatedJumpMartingale {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, levyOUCompensatedJumpMartingale lam β α t ω ∂(levyOUNoiseMeasure lam β) = 0 := by
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)
  let A : Set (ℝ × ℝ) := Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ)
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioi
  let f : ℝ × ℝ → ℝ := A.indicator (fun p ↦ Real.exp (-α * p.1) * p.2)
  have hf_meas : Measurable f :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      measurable_snd).indicator hA
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ by
    by_cases hp : p ∈ A
    · simp only [f, indicator_of_mem hp]; exact mul_nonneg (Real.exp_nonneg _) hp.2.le
    · simp [f, hp]
  have hint_f : Integrable f Λ := by
    rw [integrable_indicator_iff hA, IntegrableOn, ← Measure.prod_restrict,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    have hs : Integrable (fun s : ℝ ↦ Real.exp (-α * s)) (volume.restrict (Ioc 0 t)) :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t).1
    exact hs.mul_prod (integrableOn_id_expJumpLevyMeasure hβ)
  have hcamp := campbell_poissonLaw_nonneg Λ hf_meas hf_nn hint_f
  have hint_ω : Integrable (fun ω : LevyOUNoiseSpace ↦
      ∫ p in A, Real.exp (-α * p.1) * p.2 ∂ω.2) (levyOUNoiseMeasure lam β) := by
    simp_rw [← integral_indicator hA]
    rw [levyOUNoiseMeasure_def]
    exact hcamp.2.1.comp_snd canonicalWienerMeasure
  simp_rw [levyOUCompensatedJumpMartingale_apply]
  rw [integral_sub hint_ω (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_exp_neg_mul_jump_levyOUNoiseMeasure hlam hβ α ht, sub_self]

/-- Pure-jump Ornstein–Uhlenbeck shot-noise component starting at `0`, driven by the compound
Poisson subordinator `prmSubordinator (expJumpLevyMeasure lam β)` on `Measure (ℝ × ℝ)`. -/
def jumpDrivenOU (γ lam β t : ℝ) (ν : Measure (ℝ × ℝ)) : ℝ :=
  ornsteinUhlenbeckDrivenPath γ 0 (fun s ↦ prmSubordinator (expJumpLevyMeasure lam β) s ν) t

theorem jumpDrivenOU_def (γ lam β t : ℝ) (ν : Measure (ℝ × ℝ)) :
    jumpDrivenOU γ lam β t ν =
      ornsteinUhlenbeckDrivenPath γ 0
        (fun s ↦ prmSubordinator (expJumpLevyMeasure lam β) s ν) t := by
  rw [jumpDrivenOU]

@[simp, grind =] theorem jumpDrivenOU_apply (γ lam β t : ℝ) (ν : Measure (ℝ × ℝ)) :
    jumpDrivenOU γ lam β t ν =
      ornsteinUhlenbeckDrivenPath γ 0
        (fun s ↦ prmSubordinator (expJumpLevyMeasure lam β) s ν) t := by
  rw [jumpDrivenOU]

lemma levyOUProcess_eq_wiener_add_jump (γ σ lam β x : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ω : LevyOUNoiseSpace) :
    levyOUProcess γ σ lam β x t ω =
      ornsteinUhlenbeckPathwise γ 0 σ x (fun r (w : C(ℝ≥0, ℝ)) ↦ w r) t.toNNReal ω.1 +
        jumpDrivenOU γ lam β t ω.2 := by
  have hcad_B : IsCadlag (fun r : ℝ≥0 ↦ σ * levyOUBrownian r ω) :=
    (by dsimp [levyOUBrownian]; fun_prop : Continuous fun r : ℝ≥0 ↦ σ * levyOUBrownian r ω).isCadlag
  have hcad_J : IsCadlag (fun r : ℝ≥0 ↦ levyOUCompoundPoisson lam β r ω) :=
    (isSubordinator_levyOUCompoundPoisson lam β).isLevyProcess.isCadlag ω
  rw [levyOUProcess_apply, show (fun s ↦ levyOUDriver σ lam β s ω) =
      fun s ↦ σ * levyOUBrownian s ω + levyOUCompoundPoisson lam β s ω from rfl,
    show x = x + 0 by ring, ornsteinUhlenbeckDrivenPath_add γ x 0 hcad_B hcad_J t]
  congr 1
  rw [ornsteinUhlenbeckDrivenPath_of_nonneg γ x _ ht,
    ornsteinUhlenbeckPathwise_apply, Real.coe_toNNReal t ht]
  have h0 : σ * levyOUBrownian 0 ω = 0 := by simp
  rw [h0]
  have hconv : (∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * (σ * levyOUBrownian s ω - 0)) =
      σ * ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * (ω.1 s.toNNReal - ω.1 0) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [levyOUBrownian_apply]; ring
  rw [hconv, levyOUBrownian_apply]; ring

lemma jumpDrivenOU_ae_eq_setIntegral (γ lam β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (fun ν : Measure (ℝ × ℝ) ↦ jumpDrivenOU γ lam β t ν) =ᵐ[
      (((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw)]
      fun ν ↦ ∫ p in Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ), Real.exp (-γ * (t - p.1)) * p.2 ∂ν := by
  let Q := expJumpLevyMeasure lam β
  have hQ := isSubordinatorLevyMeasure_expJumpLevyMeasure lam β
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod Q
  let A : Set (ℝ × ℝ) := Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ)
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioi
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hae_fin : ∀ᵐ ν ∂Λ.poissonLaw,
      ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ν < ∞ := by
    rw [ae_all_iff]; intro n
    let An : Set (ℝ × ℝ) := Ioc (0 : ℝ) n ×ˢ Ioi (0 : ℝ)
    have hAn : MeasurableSet An := measurableSet_Ioc.prod measurableSet_Ioi
    let fn : ℝ × ℝ → ℝ := An.indicator Prod.snd
    have hfn_m : Measurable fn := measurable_snd.indicator hAn
    have hfn_nn : ∀ p, 0 ≤ fn p := fun p ↦ by
      by_cases hp : p ∈ An
      · simp [fn, hp, hp.2.le]
      · simp [fn, hp]
    have hof_eq : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fn p)) =
        An.indicator (fun p ↦ ENNReal.ofReal p.2) := by
      ext p; by_cases hp : p ∈ An <;> simp [fn, hp]
    rcases lt_or_ge 0 β with hβ | hβ
    · have hint_fn : Integrable fn Λ := by
        rw [integrable_indicator_iff hAn, IntegrableOn,
          ← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
        have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc 0 n)) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)) (eNorm_ne_top)
        simpa [fn] using h1.mul_prod (integrableOn_id_expJumpLevyMeasure (lam := lam) hβ)
      have hm_l := Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hfn_m)
      have hj : ∫⁻ ν, ∫⁻ p, ENNReal.ofReal (fn p) ∂ν ∂Λ.poissonLaw < ∞ := by
        rw [← Measure.lintegral_join (f := fun p ↦ ENNReal.ofReal (fn p))
            (ENNReal.measurable_ofReal.comp hfn_m).aemeasurable, Measure.join_poissonLaw]
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hfn_nn _)] using hint_fn.2
      filter_upwards [ae_lt_top hm_l hj.ne] with ν hν
      have hν' : ∫⁻ p, ENNReal.ofReal (fn p) ∂ν < ∞ := hν
      rwa [hof_eq, lintegral_indicator hAn] at hν'
    · have hQ0 : Q = 0 := by
        ext s hs
        rw [expJumpLevyMeasure_apply, expMeasure, gammaMeasure, withDensity_apply _ hs]
        have hz : ∀ x : ℝ, gammaPDF 1 β x = 0 := fun x ↦ by
          change exponentialPDF β x = 0; rw [exponentialPDF_eq]
          split_ifs with hx
          · exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hβ (Real.exp_nonneg _))
          · simp
        simp [hz]
      have hΛ0 : Λ = 0 := by simp [Λ, hQ0]
      have hP0 : Λ.poissonLaw = Measure.dirac 0 := by
        have h : ∀ (Λ₁ Λ₂ : Measure (ℝ × ℝ)) [SigmaFinite Λ₁] [SigmaFinite Λ₂],
            Λ₁ = Λ₂ → Λ₁.poissonLaw = Λ₂.poissonLaw := by
          rintro _ _ _ _ rfl; rfl
        exact (h Λ 0 hΛ0).trans Measure.poissonLaw_zero
      rw [hP0, ae_dirac_iff]
      · simp
      · have hm_an : Measurable (fun ν : Measure (ℝ × ℝ) ↦
            ∫⁻ p in An, ENNReal.ofReal p.2 ∂ν) := by
          have := Measure.measurable_lintegral
            ((ENNReal.measurable_ofReal.comp measurable_snd).indicator hAn)
          simpa [lintegral_indicator hAn] using this
        exact measurableSet_lt hm_an measurable_const
  filter_upwards [hae_fin] with ν hν
  have hsub_val (s : ℝ) (hs0 : 0 ≤ s) :
      prmSubordinator Q s ν = (∫⁻ p in Ioc 0 s ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ν).toReal := by
    classical
    rw [prmSubordinator_def, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hQ, hs0, hν⟩ hc]
  have hJ0 : prmSubordinator Q 0 ν = 0 := by rw [hsub_val 0 le_rfl]; simp
  rw [jumpDrivenOU, ornsteinUhlenbeckDrivenPath_of_nonneg_of_zero γ 0 (by exact hJ0) ht,
    mul_zero, zero_add]
  let μA : Measure (ℝ × ℝ) := (ν.restrict A).withDensity (fun p ↦ ENNReal.ofReal p.2)
  have hμA_univ : μA univ < ∞ := by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    exact (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hN) Subset.rfl)).trans_lt (hν N)
  have : IsFiniteMeasure μA := ⟨hμA_univ⟩
  have hJs_eq (s : ℝ) (hs : s ∈ Ioc 0 t) :
      prmSubordinator Q s ν = ∫ p, (Ioc 0 s).indicator (1 : ℝ → ℝ) p.1 ∂μA := by
    rw [hsub_val s hs.1.le]
    have hwd : μA (Ioc 0 s ×ˢ univ) = ∫⁻ p in Ioc 0 s ×ˢ Ioi 0, ENNReal.ofReal p.2 ∂ν := by
      rw [withDensity_apply _ (measurableSet_Ioc.prod .univ), Measure.restrict_restrict
        (measurableSet_Ioc.prod .univ)]
      congr 2; ext ⟨u, y⟩; simp only [mem_inter_iff, mem_prod, mem_univ, and_true, A]
      exact ⟨fun ⟨h12, hy⟩ ↦ ⟨h12, hy.2⟩,
        fun ⟨⟨h1, h2⟩, hy⟩ ↦ ⟨⟨h1, h2⟩, ⟨⟨h1, h2.trans hs.2⟩, hy⟩⟩⟩
    rw [← hwd, ← measureReal_def]
    have hind_eq : (fun p : ℝ × ℝ ↦ (Ioc 0 s).indicator (1 : ℝ → ℝ) p.1) =
        (Ioc 0 s ×ˢ (univ : Set ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨u, y⟩; by_cases hu : u ∈ Ioc 0 s <;> simp [hu]
    rw [hind_eq, integral_indicator (measurableSet_Ioc.prod .univ),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hconv_eq : γ * (∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * prmSubordinator Q s ν) =
      ∫ p, (1 - Real.exp (-γ * (t - p.1))) ∂μA := by
    rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
    have hcongr : ∫ s in Ioc 0 t, γ * (Real.exp (-γ * (t - s)) * prmSubordinator Q s ν) =
        ∫ s in Ioc 0 t, ∫ p,
          (Ioc 0 s).indicator (fun _ ↦ γ * Real.exp (-γ * (t - s))) p.1 ∂μA := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [hJs_eq s hs, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      change γ * (Real.exp (-γ * (t - s)) * (Ioc 0 s).indicator (1 : ℝ → ℝ) p.1) =
        (Ioc 0 s).indicator (fun _ ↦ γ * Real.exp (-γ * (t - s))) p.1
      by_cases hp : p.1 ∈ Ioc 0 s <;> simp [hp]
    rw [hcongr]
    let K : ℝ → ℝ × ℝ → ℝ := fun s p ↦
      (Ioc 0 s).indicator (fun _ ↦ γ * Real.exp (-γ * (t - s))) p.1
    have hK_meas : Measurable (Function.uncurry K) := by
      have heq : Function.uncurry K = {q : ℝ × (ℝ × ℝ) | 0 < q.2.1 ∧ q.2.1 ≤ q.1}.indicator
          (fun q ↦ γ * Real.exp (-γ * (t - q.1))) := by
        ext ⟨s, p⟩; by_cases hp : 0 < p.1 ∧ p.1 ≤ s <;> simp [K, hp]
      rw [heq]
      exact (Continuous.measurable (by fun_prop)).indicator
        ((measurableSet_lt measurable_const measurable_snd.fst).inter
          (measurableSet_le measurable_snd.fst measurable_fst))
    have hK_int : Integrable (Function.uncurry K) ((volume.restrict (Ioc 0 t)).prod μA) := by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).bddAbove_image
        (by fun_prop : Continuous fun s : ℝ ↦ ‖γ * Real.exp (-γ * (t - s))‖).continuousOn
      refine Integrable.of_bound hK_meas.aestronglyMeasurable (max B 0) ?_
      have hae_fst : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂((volume.restrict (Ioc 0 t)).prod μA),
          q.1 ∈ Ioc 0 t := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae_fst] with ⟨s, p⟩ hs
      dsimp [Function.uncurry, K]
      by_cases hp : p.1 ∈ Ioc 0 s
      · rw [indicator_of_mem hp]
        exact (hB (mem_image_of_mem _ (Ioc_subset_Icc_self hs))).trans (le_max_left _ _)
      · simp [hp]
    rw [integral_integral_swap hK_int]
    have hae_A : ∀ᵐ p ∂μA, p ∈ A := by
      rw [ae_iff]
      change μA Aᶜ = 0
      rw [withDensity_apply _ hA.compl, Measure.restrict_restrict hA.compl,
        compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
    refine integral_congr_ae ?_
    filter_upwards [hae_A] with p hp
    have hslice : (∫ s in Ioc 0 t, K s p) = ∫ s in p.1..t, γ * Real.exp (-γ * (t - s)) := by
      rw [intervalIntegral.integral_of_le hp.1.2, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ p.1 := ae_iff.mpr (by simp)
      filter_upwards [hne] with s hs_ne
      by_cases hs1 : s ∈ Ioc 0 t <;> by_cases hs2 : s ∈ Ioc p.1 t
      · have hps : p.1 ∈ Ioc 0 s := ⟨hp.1.1, hs2.1.le⟩; simp [K, hs1, hs2, hps]
      · have hnps : p.1 ∉ Ioc 0 s := fun hps ↦
          hs2 ⟨lt_of_le_of_ne hps.2 hs_ne.symm, hs1.2⟩
        simp [K, hs1, hs2, hnps]
      · exact False.elim (hs1 ⟨hp.1.1.trans hs2.1, hs2.2⟩)
      · simp [K, hs1, hs2]
    rw [hslice]
    rcases eq_or_ne γ 0 with rfl | hγ
    · simp
    · have hd : ∀ s ∈ uIcc p.1 t,
          HasDerivAt (fun u : ℝ ↦ Real.exp (-γ * (t - u))) (γ * Real.exp (-γ * (t - s))) s := by
        intro s _
        have hlin : HasDerivAt (fun u : ℝ ↦ -γ * (t - u)) γ s := by
          simpa using (((hasDerivAt_id s).const_sub t).const_mul (-γ)).congr_deriv (by ring)
        exact hlin.exp.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) p.1 t)]
      simp only [sub_self, mul_zero, Real.exp_zero]
  have htot : prmSubordinator Q t ν = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂μA := by
    rw [hsub_val t ht, integral_const, smul_eq_mul, mul_one, measureReal_def,
      withDensity_apply _ .univ, Measure.restrict_univ]
  have heq_μA : prmSubordinator Q t ν -
      γ * (∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * prmSubordinator Q s ν) =
      ∫ p, Real.exp (-γ * (t - p.1)) ∂μA := by
    rw [htot, hconv_eq, ← integral_sub (integrable_const _)
      (Integrable.of_bound (by fun_prop) (1 + Real.exp (|γ| * t)) (by
        have hae_A : ∀ᵐ p ∂μA, p ∈ A := by
          rw [ae_iff]
          change μA Aᶜ = 0
          rw [withDensity_apply _ hA.compl, Measure.restrict_restrict hA.compl,
            compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
        filter_upwards [hae_A] with p hp
        rw [Real.norm_eq_abs, abs_sub_le_iff]
        have hle1 : Real.exp (-γ * (t - p.1)) ≤ Real.exp (|γ| * t) := by
          refine Real.exp_le_exp.mpr ?_
          have htp : 0 ≤ t - p.1 := sub_nonneg.mpr hp.1.2
          have htp_le : t - p.1 ≤ t := by linarith [hp.1.1]
          calc -γ * (t - p.1) ≤ |γ| * (t - p.1) :=
                mul_le_mul_of_nonneg_right (neg_le.mp (neg_abs_le γ)) htp
            _ ≤ |γ| * t := mul_le_mul_of_nonneg_left htp_le (abs_nonneg γ)
        exact ⟨by linarith [Real.exp_pos (-γ * (t - p.1))],
          by linarith [Real.exp_pos (-γ * (t - p.1))]⟩))]
    refine integral_congr_ae (ae_of_all _ fun p ↦ by ring)
  rw [heq_μA]
  have hm_exp : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-γ * (t - p.1))) := by fun_prop
  have hm_prod : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-γ * (t - p.1)) * p.2) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      hm_exp.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem hA fun p hp ↦
      mul_nonneg (Real.exp_nonneg _) hp.2.le) hm_prod.aestronglyMeasurable]
  have hwd_lin : ∫⁻ a, ENNReal.ofReal (Real.exp (-γ * (t - a.1)))
      ∂((ν.restrict A).withDensity (fun p ↦ ENNReal.ofReal p.2)) =
      ∫⁻ a, ((fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) *
        fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-γ * (t - p.1)))) a ∂(ν.restrict A) :=
    lintegral_withDensity_eq_lintegral_mul₀
      (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2)
      (g := fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-γ * (t - p.1))))
      (by fun_prop) (by fun_prop)
  congr 1
  change (∫⁻ a, ENNReal.ofReal (Real.exp (-γ * (t - a.1)))
      ∂((ν.restrict A).withDensity (fun p ↦ ENNReal.ofReal p.2))) = _
  rw [hwd_lin]
  refine setLIntegral_congr_fun hA fun p _ ↦ ?_
  simp only [Pi.mul_apply]
  rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

lemma integrable_jumpDrivenOU {γ lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) {t : ℝ}
    (ht : 0 ≤ t) :
    Integrable (fun ν ↦ jumpDrivenOU γ lam β t ν)
      (((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw) ∧
      ∫ ν, jumpDrivenOU γ lam β t ν ∂
        (((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw) =
        ∫ s in Ioc (0 : ℝ) t, Real.exp (-γ * (t - s)) * (lam / β) := by
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)
  let A : Set (ℝ × ℝ) := Ioc (0 : ℝ) t ×ˢ Ioi (0 : ℝ)
  have hA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioi
  let f : ℝ × ℝ → ℝ := A.indicator (fun p ↦ Real.exp (-γ * (t - p.1)) * p.2)
  have hf_m : Measurable f :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_const.sub measurable_fst))).mul measurable_snd).indicator hA
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ by
    by_cases hp : p ∈ A
    · simp [f, hp, mul_nonneg (Real.exp_nonneg _) hp.2.le]
    · simp [f, hp]
  have hint_f : Integrable f Λ := by
    rw [integrable_indicator_iff hA, IntegrableOn, ← Measure.prod_restrict,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    have hs : Integrable (fun s : ℝ ↦ Real.exp (-γ * (t - s))) (volume.restrict (Ioc 0 t)) :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t).1
    exact hs.mul_prod (integrableOn_id_expJumpLevyMeasure hβ)
  have hcamp := campbell_poissonLaw_nonneg Λ hf_m hf_nn hint_f
  have hae : (fun ν ↦ jumpDrivenOU γ lam β t ν) =ᵐ[Λ.poissonLaw] fun ν ↦ ∫ p, f p ∂ν := by
    filter_upwards [jumpDrivenOU_ae_eq_setIntegral γ lam β ht] with ν hν
    rw [hν, integral_indicator hA]
  refine ⟨hcamp.2.1.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, hcamp.2.2, integral_indicator hA, ← Measure.prod_restrict,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
    integral_prod_mul (f := fun s : ℝ ↦ Real.exp (-γ * (t - s))) (g := fun y : ℝ ↦ y),
    setIntegral_id_expJumpLevyMeasure hlam hβ, ← integral_mul_const]

lemma integrable_levyOUProcess_and_parts {γ σ lam β x : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ levyOUProcess γ σ lam β x t ω) (levyOUNoiseMeasure lam β) := by
  have hB : IsBrownianReal (fun r (w : C(ℝ≥0, ℝ)) ↦ w r) canonicalWienerMeasure :=
    isBrownianReal_eval_canonicalWienerMeasure
  have hi_w : Integrable (fun w : C(ℝ≥0, ℝ) ↦
      ornsteinUhlenbeckPathwise γ 0 σ x (fun r w' ↦ w' r) t.toNNReal w)
      canonicalWienerMeasure :=
    (hB.memLp_ornsteinUhlenbeckPathwise γ 0 σ x t.toNNReal).integrable one_le_two
  have hi_j := (integrable_jumpDrivenOU (γ := γ) hlam hβ ht).1
  have hsum : Integrable (fun ω : LevyOUNoiseSpace ↦
      ornsteinUhlenbeckPathwise γ 0 σ x (fun r w' ↦ w' r) t.toNNReal ω.1 +
        jumpDrivenOU γ lam β t ω.2) (levyOUNoiseMeasure lam β) := by
    rw [levyOUNoiseMeasure_def]
    exact (hi_w.comp_fst _).add (hi_j.comp_snd _)
  exact hsum.congr (ae_of_all _ fun ω ↦ (levyOUProcess_eq_wiener_add_jump γ σ lam β x ht ω).symm)

private lemma setIntegral_exp_neg_mul_sub {γ : ℝ} (hγ : γ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioc (0 : ℝ) t, Real.exp (-γ * (t - s)) = (1 - Real.exp (-γ * t)) / γ := by
  rw [← intervalIntegral.integral_of_le ht]
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-γ * (t - u)) / γ) (Real.exp (-γ * (t - s))) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ ↦ -γ * (t - u)) γ s := by
      simpa using (((hasDerivAt_id s).const_sub t).const_mul (-γ)).congr_deriv (by ring)
    exact (hlin.exp.div_const γ).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; ring

/-- **Exact first moment of the Lévy-driven Ornstein–Uhlenbeck process (`lines 801–805`)**:
for `0 < γ`, `0 ≤ lam`, `0 < β`, `0 ≤ t`, and `σ x : ℝ`,
`𝔼_x[X_t] = (1 - e^{-γ t}) * (λ / (β γ)) + x * e^{-γ t}`. -/
theorem integral_levyOUProcess {γ : ℝ} (hγ : 0 < γ) {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    (σ x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, levyOUProcess γ σ lam β x t ω ∂(levyOUNoiseMeasure lam β) =
      (1 - Real.exp (-γ * t)) * (lam / (β * γ)) + x * Real.exp (-γ * t) := by
  have hB : IsBrownianReal (fun r (w : C(ℝ≥0, ℝ)) ↦ w r) canonicalWienerMeasure :=
    isBrownianReal_eval_canonicalWienerMeasure
  have hi_w : Integrable (fun w : C(ℝ≥0, ℝ) ↦
      ornsteinUhlenbeckPathwise γ 0 σ x (fun r w' ↦ w' r) t.toNNReal w)
      canonicalWienerMeasure :=
    (hB.memLp_ornsteinUhlenbeckPathwise γ 0 σ x t.toNNReal).integrable one_le_two
  obtain ⟨hi_j, hj_eq⟩ := integrable_jumpDrivenOU (γ := γ) hlam hβ ht
  have heq : ∫ ω, levyOUProcess γ σ lam β x t ω ∂(levyOUNoiseMeasure lam β) =
      (∫ w, ornsteinUhlenbeckPathwise γ 0 σ x (fun r w' ↦ w' r) t.toNNReal w
        ∂canonicalWienerMeasure) +
      ∫ ν, jumpDrivenOU γ lam β t ν
        ∂(((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw) := by
    simp_rw [levyOUProcess_eq_wiener_add_jump γ σ lam β x ht]
    rw [levyOUNoiseMeasure_def,
      integral_add (hi_w.comp_fst _) (hi_j.comp_snd _),
      integral_fun_fst _, integral_fun_snd _, probReal_univ, probReal_univ, one_smul, one_smul]
  have hw_eq : ∫ w, ornsteinUhlenbeckPathwise γ 0 σ x (fun r w' ↦ w' r) t.toNNReal w
      ∂canonicalWienerMeasure = x * Real.exp (-γ * t) := by
    have h1 := hB.integral_ornsteinUhlenbeckPathwise γ 0 σ x t.toNNReal
    simpa [ornsteinUhlenbeckMean_apply, Real.coe_toNNReal t ht, mul_comm] using h1
  rw [heq, hw_eq, hj_eq, integral_mul_const, setIntegral_exp_neg_mul_sub hγ.ne' ht]
  ring

lemma measurable_levyOUProcess_uncurry (γ σ lam β x : ℝ) :
    Measurable (fun q : LevyOUNoiseSpace × ℝ ↦ levyOUProcess γ σ lam β x (max q.2 0) q.1) := by
  have hL := (isSpectrallyPositiveLevyProcess_levyOUDriver σ lam β).1
  have hcad (ω : LevyOUNoiseSpace) : IsCadlag (fun r : ℝ≥0 ↦ levyOUProcess γ σ lam β x r ω) :=
    isCadlag_levyOUProcess γ σ lam β x ω
  have hmeas_s : ∀ s : ℝ, 0 ≤ s → Measurable (fun ω : LevyOUNoiseSpace ↦
      levyOUProcess γ σ lam β x s ω) := by
    intro s hs
    have hprim_meas : Measurable (fun ω : LevyOUNoiseSpace ↦
        ∫ u in (0 : ℝ)..s, Real.exp (-γ * (s - u)) * levyOUDriver σ lam β u ω) := by
      let M (N : ℕ) : ℕ := ⌊(2 : ℝ) ^ N * s⌋₊ + 1
      let d (N m : ℕ) : ℝ := ((m : ℝ) + 1) / (2 : ℝ) ^ N
      let a (N m : ℕ) : ℝ := (m : ℝ) / (2 : ℝ) ^ N
      let c (N m : ℕ) : ℝ :=
        ∫ u in Ioc (0 : ℝ) s, (Ico (a N m) (d N m)).indicator (fun u ↦ Real.exp (-γ * (s - u))) u
      let F (N : ℕ) (ω : LevyOUNoiseSpace) : ℝ :=
        ∑ m ∈ Finset.range (M N), c N m * levyOUDriver σ lam β (d N m) ω
      have hF_meas (N : ℕ) : Measurable (F N) :=
        Finset.measurable_sum _ fun m _ ↦
          measurable_const.mul (hL.measurable_eval (show 0 ≤ d N m by positivity))
      have hF_eq (N : ℕ) (ω : LevyOUNoiseSpace) : F N ω =
          ∫ u in Ioc (0 : ℝ) s, Real.exp (-γ * (s - u)) *
            levyOUDriver σ lam β (d N ⌊(2 : ℝ) ^ N * u⌋₊) ω := by
        have hpart : ∀ u ∈ Ioc (0 : ℝ) s,
            Real.exp (-γ * (s - u)) * levyOUDriver σ lam β (d N ⌊(2 : ℝ) ^ N * u⌋₊) ω =
              ∑ m ∈ Finset.range (M N),
                (Ico (a N m) (d N m)).indicator (fun v ↦ Real.exp (-γ * (s - v))) u *
                  levyOUDriver σ lam β (d N m) ω := by
          intro u hu
          have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
          have hu_nn : 0 ≤ 2 ^ N * u := mul_nonneg h2N.le hu.1.le
          let k₀ : ℕ := ⌊(2 : ℝ) ^ N * u⌋₊
          have hk₀_lt : k₀ < M N :=
            Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hu.2 h2N.le))
          have hu_mem : u ∈ Ico (a N k₀) (d N k₀) := by
            refine ⟨(div_le_iff₀ h2N).mpr ?_, (lt_div_iff₀ h2N).mpr ?_⟩
            · rw [mul_comm]; exact Nat.floor_le hu_nn
            · rw [mul_comm]; exact Nat.lt_floor_add_one _
          rw [Finset.sum_eq_single k₀]
          · simp [indicator_of_mem hu_mem, k₀]
          · intro m _ hm
            have hnot : u ∉ Ico (a N m) (d N m) := fun hm_mem ↦ hm <| by
              have h1 : (m : ℝ) ≤ (2 : ℝ) ^ N * u := by
                rw [mul_comm]; exact (div_le_iff₀ h2N).mp hm_mem.1
              have h2 : (2 : ℝ) ^ N * u < (m : ℝ) + 1 := by
                rw [mul_comm]; exact (lt_div_iff₀ h2N).mp hm_mem.2
              exact ((Nat.floor_eq_iff hu_nn).mpr ⟨h1, h2⟩).symm
            simp [indicator_of_notMem hnot]
          · intro hnot; exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
        have hcongr : ∫ u in Ioc (0 : ℝ) s,
              Real.exp (-γ * (s - u)) * levyOUDriver σ lam β (d N ⌊(2 : ℝ) ^ N * u⌋₊) ω =
            ∫ u in Ioc (0 : ℝ) s, ∑ m ∈ Finset.range (M N),
              (Ico (a N m) (d N m)).indicator (fun v ↦ Real.exp (-γ * (s - v))) u *
                levyOUDriver σ lam β (d N m) ω :=
          setIntegral_congr_fun measurableSet_Ioc hpart
        rw [hcongr]
        have hint_m : ∀ m ∈ Finset.range (M N),
            Integrable (fun u ↦ (Ico (a N m) (d N m)).indicator
              (fun v ↦ Real.exp (-γ * (s - v))) u * levyOUDriver σ lam β (d N m) ω)
              (volume.restrict (Ioc (0 : ℝ) s)) := fun m _ ↦ by
          have hi_exp : Integrable (fun v ↦ Real.exp (-γ * (s - v)))
              (volume.restrict (Ioc (0 : ℝ) s)) :=
            (Continuous.intervalIntegrable (by fun_prop) 0 s).1
          exact (hi_exp.indicator measurableSet_Ico).mul_const _
        rw [integral_finsetSum _ hint_m]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_mul_const]
      refine measurable_of_tendsto_metrizable (f := F) hF_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
      simp_rw [hF_eq]; rw [intervalIntegral.integral_of_le hs]
      obtain ⟨C_bd, hC_bd⟩ := (isBounded_image_of_isCadlag_of_isCompact
        (f := fun r : ℝ≥0 ↦ levyOUDriver σ lam β r ω) (hL.isCadlag ω)
        (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨s + 1, by linarith⟩))).subset_closedBall 0
      let L_bd : ℝ := max C_bd 0
      have hL_bd : ∀ r ∈ Icc (0 : ℝ) (s + 1), |levyOUDriver σ lam β r ω| ≤ L_bd := fun r hr ↦ by
        have hmem : levyOUDriver σ lam β r ω ∈
            (fun u : ℝ≥0 ↦ levyOUDriver σ lam β u ω) '' Icc 0 ⟨s + 1, by linarith⟩ :=
          ⟨⟨r, hr.1⟩, ⟨bot_le, hr.2⟩, rfl⟩
        have hd := hC_bd hmem
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hd
        exact hd.trans (le_max_left _ _)
      obtain ⟨E_bd, hE_bd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s)).bddAbove_image
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-γ * (s - u))).continuousOn
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ max E_bd 0 * L_bd) (fun N ↦ ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun N ↦ ?_) ?_
      · refine ((Continuous.measurable (by fun_prop)).mul ?_).aestronglyMeasurable
        exact (measurable_of_countable (fun m : ℕ ↦ levyOUDriver σ lam β (d N m) ω)).comp
          (Measurable.nat_floor (measurable_const.mul measurable_id))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        have hd_mem : d N ⌊(2 : ℝ) ^ N * u⌋₊ ∈ Icc (0 : ℝ) (s + 1) := by
          refine ⟨by dsimp [d]; positivity, ?_⟩
          have hfl : (⌊(2 : ℝ) ^ N * u⌋₊ : ℝ) ≤ (2 : ℝ) ^ N * u :=
            Nat.floor_le (mul_nonneg h2N.le hu.1.le)
          calc d N ⌊(2 : ℝ) ^ N * u⌋₊
              = (⌊(2 : ℝ) ^ N * u⌋₊ : ℝ) / (2 : ℝ) ^ N + ((2 : ℝ) ^ N)⁻¹ := by
                dsimp [d]; rw [add_div, one_div]
            _ ≤ ((2 : ℝ) ^ N * u) / (2 : ℝ) ^ N + ((2 : ℝ) ^ N)⁻¹ := by gcongr
            _ = u + ((2 : ℝ) ^ N)⁻¹ := by rw [mul_div_cancel_left₀ _ h2N.ne']
            _ ≤ s + 1 := add_le_add hu.2 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul ((hE_bd (mem_image_of_mem _ (Ioc_subset_Icc_self hu))).trans
          (le_max_left _ _)) (hL_bd _ hd_mem) (abs_nonneg _) (le_max_right _ _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hlim_d : Tendsto (fun N : ℕ ↦ d N ⌊(2 : ℝ) ^ N * u⌋₊) atTop (𝓝[>] u) := by
          have hgt (N : ℕ) : u < d N ⌊(2 : ℝ) ^ N * u⌋₊ := by
            dsimp [d]; rw [lt_div_iff₀ (by positivity), mul_comm]; exact Nat.lt_floor_add_one _
          have hle (N : ℕ) : d N ⌊(2 : ℝ) ^ N * u⌋₊ ≤ u + ((2 : ℝ) ^ N)⁻¹ := by
            have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
            calc d N ⌊(2 : ℝ) ^ N * u⌋₊
                = (⌊(2 : ℝ) ^ N * u⌋₊ : ℝ) / (2 : ℝ) ^ N + ((2 : ℝ) ^ N)⁻¹ := by
                  dsimp [d]; rw [add_div, one_div]
              _ ≤ ((2 : ℝ) ^ N * u) / (2 : ℝ) ^ N + ((2 : ℝ) ^ N)⁻¹ := by
                  gcongr; exact Nat.floor_le (mul_nonneg h2N.le hu.1.le)
              _ = u + ((2 : ℝ) ^ N)⁻¹ := by rw [mul_div_cancel_left₀ _ h2N.ne']
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall hgt)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using (tendsto_inv_atTop_zero.comp
              (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add u)
            (fun N ↦ (hgt N).le) hle
        have hrc : ContinuousWithinAt (fun r ↦ levyOUDriver σ lam β r ω) (Ioi u) u := by
          let u' : ℝ≥0 := ⟨u, hu.1.le⟩
          have hmap : Tendsto Real.toNNReal (𝓝[>] u) (𝓝[>] u') :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by have hc := (continuous_real_toNNReal.tendsto u).mono_left
                    (nhdsWithin_le_nhds (s := Ioi u))
                  rwa [Real.toNNReal_of_nonneg hu.1.le] at hc)
              (by filter_upwards [self_mem_nhdsWithin] with r (hr : u < r)
                  change u' < Real.toNNReal r
                  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r (hu.1.le.trans hr.le)]; exact hr)
          exact (((hL.isCadlag ω).isRightContinuous u').tendsto.comp hmap).congr'
            (by filter_upwards [self_mem_nhdsWithin] with r (hr : u < r)
                simp [Real.coe_toNNReal r (hu.1.le.trans hr.le)])
        exact tendsto_const_nhds.mul (hrc.tendsto.comp hlim_d)
    have h0 : ∀ ω, levyOUDriver σ lam β 0 ω = 0 := fun ω ↦ hL.zero_apply ω
    have heq : (fun ω ↦ levyOUProcess γ σ lam β x s ω) =
        fun ω ↦ Real.exp (-γ * s) * x + levyOUDriver σ lam β s ω -
          γ * ∫ u in (0 : ℝ)..s, Real.exp (-γ * (s - u)) * levyOUDriver σ lam β u ω := by
      ext ω; rw [levyOUProcess_apply, ornsteinUhlenbeckDrivenPath_of_nonneg_of_zero γ x (h0 ω) hs]
    rw [heq]
    exact ((measurable_const.add (hL.measurable_eval hs)).sub (measurable_const.mul hprim_meas))
  let d (k m : ℕ) : ℝ := ((m : ℝ) + 1) / (2 : ℝ) ^ k
  refine measurable_of_tendsto_metrizable
    (f := fun k (q : LevyOUNoiseSpace × ℝ) ↦
      levyOUProcess γ σ lam β x (d k ⌊(2 : ℝ) ^ k * max q.2 0⌋₊) q.1)
    (fun k ↦ (measurable_from_prod_countable_left
      (f := fun q : LevyOUNoiseSpace × ℕ ↦ levyOUProcess γ σ lam β x (d k q.2) q.1)
      fun m : ℕ ↦ hmeas_s (d k m) (by positivity)).comp
      (measurable_fst.prodMk (Measurable.nat_floor
        ((measurable_const (a := (2 : ℝ) ^ k)).mul
          (measurable_snd.max (measurable_const (a := (0 : ℝ))))))))
    (tendsto_pi_nhds.mpr fun ⟨ω, s⟩ ↦ ?_)
  have hgt (k : ℕ) : max s 0 < d k ⌊(2 : ℝ) ^ k * max s 0⌋₊ := by
    dsimp [d]; rw [lt_div_iff₀ (by positivity), mul_comm]; exact Nat.lt_floor_add_one _
  have hle (k : ℕ) : d k ⌊(2 : ℝ) ^ k * max s 0⌋₊ ≤ max s 0 + ((2 : ℝ) ^ k)⁻¹ := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc d k ⌊(2 : ℝ) ^ k * max s 0⌋₊
        = (⌊(2 : ℝ) ^ k * max s 0⌋₊ : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          dsimp [d]; rw [add_div, one_div]
      _ ≤ ((2 : ℝ) ^ k * max s 0) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = max s 0 + ((2 : ℝ) ^ k)⁻¹ := by rw [mul_div_cancel_left₀ _ h2.ne']
  have hrc_X : ContinuousWithinAt (fun r ↦ levyOUProcess γ σ lam β x r ω) (Ioi (max s 0))
      (max s 0) := by
    let u' : ℝ≥0 := ⟨max s 0, le_max_right s 0⟩
    have hmap : Tendsto Real.toNNReal (𝓝[>] (max s 0)) (𝓝[>] u') :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by have hc := (continuous_real_toNNReal.tendsto (max s 0)).mono_left
              (nhdsWithin_le_nhds (s := Ioi (max s 0)))
            rwa [Real.toNNReal_of_nonneg (le_max_right s 0)] at hc)
        (by filter_upwards [self_mem_nhdsWithin] with r (hr : max s 0 < r)
            change u' < Real.toNNReal r
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r ((le_max_right s 0).trans hr.le)]
            exact hr)
    exact (((hcad ω).isRightContinuous u').tendsto.comp hmap).congr'
      (by filter_upwards [self_mem_nhdsWithin] with r (hr : max s 0 < r)
          simp [Real.coe_toNNReal r ((le_max_right s 0).trans hr.le)])
  exact hrc_X.tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add (max s 0))
        (fun k ↦ (hgt k).le) hle) (.of_forall hgt))

private lemma integral_abs_levyOUProcess_le_aux {γ : ℝ} (hγ : 0 < γ) {lam β : ℝ}
    (hlam : 0 ≤ lam) (hβ : 0 < β) (σ x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, |levyOUProcess γ σ lam β x t ω| ∂(levyOUNoiseMeasure lam β) ≤
      |x| * Real.exp (-γ * t) + |σ| / Real.sqrt (Real.pi * γ) + lam * t / β := by
  have hB : IsBrownianReal (fun r (w : C(ℝ≥0, ℝ)) ↦ w r) canonicalWienerMeasure :=
    isBrownianReal_eval_canonicalWienerMeasure
  let W_OU : C(ℝ≥0, ℝ) → ℝ := fun w ↦
    ornsteinUhlenbeckPathwise γ 0 σ x (fun r w' ↦ w' r) t.toNNReal w
  have hlaw_w : HasLaw W_OU
      (gaussianReal (ornsteinUhlenbeckMean γ 0 t.toNNReal x) (ornsteinUhlenbeckVar γ σ t.toNNReal))
      canonicalWienerMeasure := hB.hasLaw_ornsteinUhlenbeckPathwise hγ 0 σ x t.toNNReal
  have hi_w : Integrable W_OU canonicalWienerMeasure :=
    (hB.memLp_ornsteinUhlenbeckPathwise γ 0 σ x t.toNNReal).integrable one_le_two
  obtain ⟨hi_j, hj_eq⟩ := integrable_jumpDrivenOU (γ := γ) hlam hβ ht
  have hW_bound : ∫ w, |W_OU w| ∂canonicalWienerMeasure ≤
      |x| * Real.exp (-γ * t) + |σ| / Real.sqrt (Real.pi * γ) := by
    let m : ℝ := x * Real.exp (-γ * t)
    let v : ℝ≥0 := ornsteinUhlenbeckVar γ σ t.toNNReal
    have hm_eq : ornsteinUhlenbeckMean γ 0 t.toNNReal x = m := by
      rw [ornsteinUhlenbeckMean_apply, Real.coe_toNNReal t ht]; dsimp [m]; ring
    rw [hm_eq] at hlaw_w
    have heq_int : ∫ w, |W_OU w| ∂canonicalWienerMeasure = ∫ y, |y| ∂(gaussianReal m v) := by
      rw [← hlaw_w.map_eq, integral_map hlaw_w.aemeasurable continuous_abs.aestronglyMeasurable]
    have hshift : ∫ y, |y| ∂(gaussianReal m v) = ∫ z, |m + z| ∂(gaussianReal 0 v) := by
      have hmap : Measure.map (m + ·) (gaussianReal 0 v) = gaussianReal m v := by
        simpa using gaussianReal_map_const_add (μ := 0) (v := v) m
      rw [← hmap,
        integral_map (measurable_const_add m).aemeasurable continuous_abs.aestronglyMeasurable]
    have hle_z : ∫ z, |m + z| ∂(gaussianReal 0 v) ≤
        ∫ z, (|m| + |z|) ∂(gaussianReal 0 v) := by
      have hi1 : Integrable (fun z : ℝ ↦ |m + z|) (gaussianReal 0 v) :=
        ((memLp_const m).add (memLp_id_gaussianReal 1)).integrable le_rfl |>.norm
      refine integral_mono hi1
        ((integrable_const |m|).add (TauCeti.Probability.integrable_abs_gaussianReal 0 v))
        (fun z ↦ abs_add_le m z)
    rw [integral_add (integrable_const |m|) (TauCeti.Probability.integrable_abs_gaussianReal 0 v),
      integral_const, probReal_univ, one_smul, TauCeti.Probability.integral_abs_gaussianReal]
      at hle_z
    have hv_le : (v : ℝ) ≤ σ ^ 2 / (2 * γ) := by
      rw [coe_ornsteinUhlenbeckVar hγ (NNReal.coe_nonneg t.toNNReal) σ, Real.coe_toNNReal t ht]
      have hexp_pos : 0 ≤ Real.exp (-2 * γ * t) := Real.exp_nonneg _
      nlinarith [div_nonneg (sq_nonneg σ) (by positivity : (0 : ℝ) ≤ 2 * γ)]
    have hsqrt_le : Real.sqrt (2 * (v : ℝ) / Real.pi) ≤ |σ| / Real.sqrt (Real.pi * γ) := by
      have h1 : 2 * (v : ℝ) / Real.pi ≤ σ ^ 2 / (Real.pi * γ) := by
        calc 2 * (v : ℝ) / Real.pi
            ≤ 2 * (σ ^ 2 / (2 * γ)) / Real.pi := by gcongr
          _ = σ ^ 2 / (Real.pi * γ) := by field_simp
      calc Real.sqrt (2 * (v : ℝ) / Real.pi)
          ≤ Real.sqrt (σ ^ 2 / (Real.pi * γ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (σ ^ 2) / Real.sqrt (Real.pi * γ) :=
            Real.sqrt_div (sq_nonneg σ) (Real.pi * γ)
        _ = |σ| / Real.sqrt (Real.pi * γ) := by rw [Real.sqrt_sq_eq_abs]
    have hm_abs : |m| = |x| * Real.exp (-γ * t) := by
      dsimp [m]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    linarith [heq_int, hshift, hle_z, hsqrt_le, hm_abs]
  have hJ_nn : ∀ᵐ ν ∂(((volume.restrict (Ioi (0 : ℝ))).prod
      (expJumpLevyMeasure lam β)).poissonLaw), 0 ≤ jumpDrivenOU γ lam β t ν := by
    filter_upwards [jumpDrivenOU_ae_eq_setIntegral γ lam β ht] with ν hν
    rw [hν]
    exact setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioi) fun p hp ↦
      mul_nonneg (Real.exp_nonneg _) hp.2.le
  have hJ_abs : ∫ ν, |jumpDrivenOU γ lam β t ν|
      ∂(((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw) ≤
      lam * t / β := by
    rw [integral_congr_ae (hJ_nn.mono fun ν hν ↦ abs_of_nonneg hν), hj_eq, integral_mul_const]
    have hle1 : ∫ s in Ioc (0 : ℝ) t, Real.exp (-γ * (t - s)) ≤ ∫ _ in Ioc (0 : ℝ) t, (1 : ℝ) := by
      refine setIntegral_mono_on (Continuous.intervalIntegrable (by fun_prop) 0 t).1
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (eNorm_ne_top))
        measurableSet_Ioc fun s hs ↦ ?_
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (sub_nonneg.mpr hs.2)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul, mul_one] at hle1
    calc (∫ s in Ioc (0 : ℝ) t, Real.exp (-γ * (t - s))) * (lam / β)
        ≤ t * (lam / β) := mul_le_mul_of_nonneg_right hle1 (div_nonneg hlam hβ.le)
      _ = lam * t / β := by ring
  have htri : ∫ ω, |levyOUProcess γ σ lam β x t ω| ∂(levyOUNoiseMeasure lam β) ≤
      ∫ ω, (|W_OU ω.1| + |jumpDrivenOU γ lam β t ω.2|) ∂(levyOUNoiseMeasure lam β) := by
    refine integral_mono (integrable_levyOUProcess_and_parts hlam hβ ht).abs ?_ fun ω ↦ ?_
    · rw [levyOUNoiseMeasure_def]; exact (hi_w.abs.comp_fst _).add (hi_j.abs.comp_snd _)
    · rw [levyOUProcess_eq_wiener_add_jump γ σ lam β x ht ω]; exact abs_add_le _ _
  have hsum_eq : ∫ ω, (|W_OU ω.1| + |jumpDrivenOU γ lam β t ω.2|) ∂(levyOUNoiseMeasure lam β) =
      (∫ w, |W_OU w| ∂canonicalWienerMeasure) +
        ∫ ν, |jumpDrivenOU γ lam β t ν|
          ∂(((volume.restrict (Ioi (0 : ℝ))).prod (expJumpLevyMeasure lam β)).poissonLaw) := by
    rw [levyOUNoiseMeasure_def,
      integral_add (hi_w.abs.comp_fst _) (hi_j.abs.comp_snd _),
      integral_fun_fst (fun w ↦ |W_OU w|), integral_fun_snd (fun ν ↦ |jumpDrivenOU γ lam β t ν|),
      probReal_univ, probReal_univ, one_smul, one_smul]
  linarith

/-- **Explicit $L^1$ bound on `levyOUProcess`** (correcting the missing initial-state term and
volatility scale in line 806): for `0 < γ`, `0 ≤ lam`, `0 < β`, `0 ≤ t`, and `σ x : ℝ`,
`𝔼_x[|X_t|] ≤ |x| e^{-γ t} + |σ| / √(π γ) + λ t / β`. -/
theorem integral_abs_levyOUProcess_le {γ : ℝ} (hγ : 0 < γ) {lam β : ℝ} (hlam : 0 ≤ lam)
    (hβ : 0 < β) (σ x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, |levyOUProcess γ σ lam β x t ω| ∂(levyOUNoiseMeasure lam β) ≤
      |x| * Real.exp (-γ * t) + |σ| / Real.sqrt (Real.pi * γ) + lam * t / β :=
  integral_abs_levyOUProcess_le_aux hγ hlam hβ σ x ht

/-- **Counterexample to the omitted initial-state bound on line 806**: for every `γ > 0`, `σ`,
`lam`, `β`, at `t = 0` and initial state `x = 1 / √(π γ) + 1`,
`𝔼_x[|X_0|] = x > 1 / √(π γ) + lam * 0 / β`. -/
theorem not_forall_integral_abs_levyOUProcess_le_without_init {γ : ℝ} (hγ : 0 < γ) (σ lam β : ℝ) :
    ¬ ∀ (x : ℝ) (t : ℝ), 0 ≤ t →
      ∫ ω, |levyOUProcess γ σ lam β x t ω| ∂(levyOUNoiseMeasure lam β) ≤
        1 / Real.sqrt (Real.pi * γ) + lam * t / β := by
  intro h
  let x : ℝ := 1 / Real.sqrt (Real.pi * γ) + 1
  have hx : 0 < x := by positivity
  have h0 := h x 0 le_rfl
  have heq : ∫ ω, |levyOUProcess γ σ lam β x 0 ω| ∂(levyOUNoiseMeasure lam β) = x := by
    simp only [levyOUProcess_apply, ornsteinUhlenbeckDrivenPath_zero, abs_of_pos hx,
      integral_const, probReal_univ, one_smul]
  rw [heq] at h0; dsimp [x] at h0
  linarith [show lam * (0 : ℝ) / β = 0 by ring]

end CompensatorAndMoments

end Papers.arxiv_2411_08796
