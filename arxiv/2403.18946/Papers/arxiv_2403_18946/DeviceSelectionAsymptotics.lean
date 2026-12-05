module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunmei Xu, Shengheng Liu, Yongming Huang,
   Bjorn Ottersten, Dusit Niyato, "Random Aggregate Beamforming for Over-the-Air Federated
   Learning in Large-Scale Networks", arXiv:2403.18946 (v1), https://arxiv.org/abs/2403.18946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2403_18946.ChannelDistribution
public import Papers.arxiv_2403_18946.SystemModel

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Selected Device Count Distribution, Exact PMF, and Large-Scale Concentration Asymptotics

Formalization of the finite-`K` Binomial law, exact probability mass function, moments,
De Moivre–Laplace central limit asymptotics, asymptotic symmetry, delta-method concentration
interval `[\Lambda_{\min}, \Lambda_{\max}]`, and threshold-shift monotonicity for random aggregate
beamforming from Chunmei Xu, Shengheng Liu, Yongming Huang, Björn Ottersten, and Dusit Niyato,
*"Random Aggregate Beamforming for Over-the-Air Federated Learning in Large-Scale Networks"*
(`arXiv:2403.18946v1`), proved under standard Lean axioms.

## Main declarations

- **Selection probability**: `selectedProb`, `selectedProb_pos`, `selectedProb_lt_one`,
  `selectedProbUnit`.
- **Binomial law, PMF, and moments**: `iIndepFun_and_hasLaw_selectedIndicator`,
  `hasLaw_selectedDeviceCount`, `hasLaw_selectedDeviceCount_fixed`,
  `selectedDeviceCount_pmf`, `selectedDeviceCount_pmf_fixed`,
  `selectedDeviceCount_pmf_eq_zero_of_lt`, `integral_selectedDeviceCount`,
  `integral_selectedDeviceCount_fixed`, `variance_selectedDeviceCount`,
  `variance_selectedDeviceCount_fixed`.
- **De Moivre–Laplace CLT, uniform CDF convergence, and asymptotic symmetry**:
  `tendstoInDistribution_binomial_standardized`, `tendsto_sSup_abs_cdf_binomial_sub`,
  `tendsto_sSup_abs_lt_binomial_sub`, `tendsto_asymptotic_symmetry_binomial`.
- **Concentration interval and threshold-shift analysis**: `threAsymptoticStd`, `lambdaMin`,
  `lambdaMax`, `threAsymptoticStd_eq`, `tendsto_threAsymptoticStd_zero`,
  `hasDerivAt_selectedProb`, `tendsto_lambdaMin_standardized`,
  `tendsto_lambdaMax_standardized`, `tendsto_measureReal_lambdaMin_le_le_lambdaMax`,
  `selectedDeviceCount_asymptotics`, `threshold_shift_below`, `threshold_shift_above`,
  `threshold_shift_above_quantile`.

## Source correspondence

- **Section IV.D (Maximum Number of Selected Devices), Eq. `eq:PFM` (L604–616)**:
  threshold characterization `selectedProb`, i.i.d. Bernoulli selection indicators
  `iIndepFun_and_hasLaw_selectedIndicator`, Binomial law `hasLaw_selectedDeviceCount`, exact PMF
  `selectedDeviceCount_pmf`, mean `integral_selectedDeviceCount`, and variance
  `variance_selectedDeviceCount`.
- **Theorem 2 (`thm:MSE_thre`, L620–682)**: asymptotic standard deviation `threAsymptoticStd`,
  concentration endpoints `lambdaMin` and `lambdaMax`, De Moivre–Laplace convergence
  `tendstoInDistribution_binomial_standardized`, uniform CDF convergence
  `tendsto_sSup_abs_cdf_binomial_sub`, asymptotic symmetry around `K q`
  `tendsto_asymptotic_symmetry_binomial`, delta-method endpoint limits
  `tendsto_lambdaMin_standardized` and `tendsto_lambdaMax_standardized`, `±3` concentration
  probability `tendsto_measureReal_lambdaMin_le_le_lambdaMax` (and AirComp specialization
  `selectedDeviceCount_asymptotics`), and Case 1 / Case 2 threshold-shift lemmas
  `threshold_shift_below`, `threshold_shift_above`, and `threshold_shift_above_quantile`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

noncomputable section

namespace Papers.arxiv_2403_18946

/-! ### 1. Selection Threshold and Success Probability -/

/-- Per-device selection probability $q = e^{-(P \tilde{x})^{-1}}$ for transmit power `Ptx` and
normalized MSE threshold `xTilde`. -/
def selectedProb (Ptx xTilde : ℝ) : ℝ :=
  Real.exp (-(Ptx * xTilde)⁻¹)

theorem selectedProb_def (Ptx xTilde : ℝ) :
    selectedProb Ptx xTilde = Real.exp (-(Ptx * xTilde)⁻¹) := by
  rfl

@[simp]
theorem selectedProb_pos (Ptx xTilde : ℝ) : 0 < selectedProb Ptx xTilde :=
  Real.exp_pos _

theorem selectedProb_nonneg (Ptx xTilde : ℝ) : 0 ≤ selectedProb Ptx xTilde :=
  (selectedProb_pos Ptx xTilde).le

theorem selectedProb_lt_one {Ptx xTilde : ℝ} (hPtx : 0 < Ptx) (hx : 0 < xTilde) :
    selectedProb Ptx xTilde < 1 := by
  rw [selectedProb_def, Real.exp_lt_one_iff, neg_lt_zero, inv_pos]
  exact mul_pos hPtx hx

theorem selectedProb_le_one {Ptx xTilde : ℝ} (hPtx : 0 ≤ Ptx) (hx : 0 ≤ xTilde) :
    selectedProb Ptx xTilde ≤ 1 := by
  rw [selectedProb_def, Real.exp_le_one_iff, neg_nonpos, inv_nonneg]
  exact mul_nonneg hPtx hx

theorem log_selectedProb (Ptx xTilde : ℝ) :
    Real.log (selectedProb Ptx xTilde) = -(Ptx * xTilde)⁻¹ := by
  rw [selectedProb_def, Real.log_exp]

theorem selectedProb_eq_invChannelCdf (Ptx : ℝ) {xTilde : ℝ} (hx : 0 < xTilde) :
    selectedProb Ptx xTilde = invChannelCdf Ptx xTilde := by
  rw [selectedProb_def, invChannelCdf_of_pos hx]

theorem selectedProb_div_eq_exp_neg (Ptx σSq mseBar : ℝ) :
    selectedProb Ptx (mseBar / σSq) = Real.exp (-(σSq / (Ptx * mseBar))) := by
  rw [selectedProb_def, ← mul_div_assoc, inv_div]

/-- Unit-interval element representing `selectedProb Ptx xTilde` when `0 < Ptx` and
`0 < xTilde`. -/
def selectedProbUnit {Ptx xTilde : ℝ} (hPtx : 0 < Ptx) (hx : 0 < xTilde) : unitInterval :=
  ⟨selectedProb Ptx xTilde, (selectedProb_pos Ptx xTilde).le, (selectedProb_lt_one hPtx hx).le⟩

@[simp]
theorem coe_selectedProbUnit {Ptx xTilde : ℝ} (hPtx : 0 < Ptx) (hx : 0 < xTilde) :
    ((selectedProbUnit hPtx hx : unitInterval) : ℝ) = selectedProb Ptx xTilde := by
  rfl

theorem selectedProbUnit_pos {Ptx xTilde : ℝ} (hPtx : 0 < Ptx) (hx : 0 < xTilde) :
    0 < (selectedProbUnit hPtx hx : ℝ) :=
  selectedProb_pos Ptx xTilde

theorem selectedProbUnit_lt_one {Ptx xTilde : ℝ} (hPtx : 0 < Ptx) (hx : 0 < xTilde) :
    (selectedProbUnit hPtx hx : ℝ) < 1 :=
  selectedProb_lt_one hPtx hx

/-! ### 2. Binomial Distribution, Exact PMF, Mean, and Variance of `selectedDeviceCount` -/

private lemma hasLaw_indicator_expMeasure {c : ℝ} (hc : 0 ≤ c) :
    HasLaw (fun u : ℝ ↦ if c ≤ u then (1 : ℕ) else 0)
      Ber((1 : ℕ), 0, ⟨Real.exp (-c), (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)⟩)
      (expMeasure 1) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hind := hasLaw_indicator_one_bernoulliMeasure (P := expMeasure 1) (M := ℕ)
    (s := Set.Ici c) measurableSet_Ici.nullMeasurableSet
  have hfun : (Set.Ici c).indicator (1 : ℝ → ℕ) = fun u : ℝ ↦ if c ≤ u then (1 : ℕ) else 0 := by
    ext u
    simp [Set.indicator_apply]
  have hreal : (expMeasure (1 : ℝ)).real (Set.Ici c) = Real.exp (-c) := by
    rw [show Set.Ici c = (Set.Iio c)ᶜ from Set.compl_Iio.symm,
      measureReal_compl measurableSet_Iio, probReal_univ,
      measureReal_congr (Iio_ae_eq_Iic (μ := expMeasure 1) (a := c)),
      ← cdf_eq_real, cdf_expMeasure_eq one_pos, ite_eq_left hc, one_mul]
    ring
  have hunit : (⟨(expMeasure 1).real (Set.Ici c), by simp⟩ : unitInterval) =
      ⟨Real.exp (-c), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)⟩ :=
    Subtype.ext hreal
  simpa only [hfun, hunit] using hind

/-- For an independent unit-norm random beamformer `m` and i.i.d. complex Gaussian channels `h`,
the per-device selection indicators are mutually independent Bernoulli random variables with
success probability `selectedProb Ptx (mseBar / σSq)`. -/
theorem iIndepFun_and_hasLaw_selectedIndicator {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    {m : Ω → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1) (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    iIndepFun (fun k ω ↦ if σSq / (Ptx * mseBar) ≤ channelPower (m ω) (h k ω)
        then (1 : ℕ) else 0) P ∧
      ∀ k : Fin K,
        HasLaw (fun ω ↦ if σSq / (Ptx * mseBar) ≤ channelPower (m ω) (h k ω)
          then (1 : ℕ) else 0)
          Ber((1 : ℕ), 0, selectedProbUnit hPtx (div_pos hmse hσ)) P := by
  obtain ⟨hind_w, hlaw_w⟩ :=
    iIndepFun_and_hasLaw_inner_of_indepFun hm_norm hm_meas hindep_h hlaw_h hindep_mh
  let sqNorm : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2
  have hsq_meas : Measurable sqNorm := by fun_prop
  have hcp_eq (k : Fin K) : (fun ω ↦ channelPower (m ω) (h k ω)) =
      fun ω ↦ sqNorm (inner ℂ (m ω) (h k ω)) := by
    ext ω; rw [channelPower_def]
  have hind_cp : iIndepFun (fun k ω ↦ channelPower (m ω) (h k ω)) P := by
    have hc := hind_w.comp (fun _ ↦ sqNorm) (fun _ ↦ hsq_meas)
    simpa only [Function.comp_def, ← hcp_eq] using hc
  have hlaw_cp (k : Fin K) : HasLaw (fun ω ↦ channelPower (m ω) (h k ω)) (expMeasure 1) P := by
    simpa only [hcp_eq k] using (hasLaw_norm_stdComplexGaussian_rayleigh (hlaw_w k)).2.1
  let c : ℝ := σSq / (Ptx * mseBar)
  have hc_nonneg : 0 ≤ c := (div_pos hσ (mul_pos hPtx hmse)).le
  let ind : ℝ → ℕ := fun u ↦ if c ≤ u then 1 else 0
  have hind_meas : Measurable ind :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hind_ind : iIndepFun (fun k ω ↦ ind (channelPower (m ω) (h k ω))) P :=
    hind_cp.comp (fun _ ↦ ind) (fun _ ↦ hind_meas)
  have hunit : (⟨Real.exp (-c), (Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc_nonneg)⟩ : unitInterval) =
      selectedProbUnit hPtx (div_pos hmse hσ) := by
    apply Subtype.ext
    change Real.exp (-c) = selectedProb Ptx (mseBar / σSq)
    rw [selectedProb_div_eq_exp_neg]
  have hlaw_ind (k : Fin K) : HasLaw (fun ω ↦ ind (channelPower (m ω) (h k ω)))
      Ber((1 : ℕ), 0, selectedProbUnit hPtx (div_pos hmse hσ)) P := by
    have h0 := (hasLaw_indicator_expMeasure hc_nonneg).comp (hlaw_cp k)
    simpa only [Function.comp_def, hunit] using h0
  exact ⟨hind_ind, hlaw_ind⟩

/-- Under independent unit-norm beamforming `m` and i.i.d. complex Gaussian channels `h`, the
number of selected devices `selectedDeviceCount` follows the Binomial distribution with `K`
trials and success probability `selectedProb Ptx (mseBar / σSq)`. -/
theorem hasLaw_selectedDeviceCount {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    {m : Ω → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1) (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    HasLaw (fun ω ↦ selectedDeviceCount (fun k ↦ h k ω) Ptx σSq mseBar (m ω))
      (binomial K (selectedProbUnit hPtx (div_pos hmse hσ))) P := by
  obtain ⟨hind_ind, hlaw_ind⟩ := iIndepFun_and_hasLaw_selectedIndicator hPtx hσ hmse
    hm_norm hm_meas hindep_h hlaw_h hindep_mh
  have hsum : HasLaw (fun ω ↦ ∑ k : Fin K,
      if σSq / (Ptx * mseBar) ≤ channelPower (m ω) (h k ω) then (1 : ℕ) else 0)
      (binomial K (selectedProbUnit hPtx (div_pos hmse hσ))) P := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind_ind hlaw_ind
  refine hsum.congr (hm_norm.mono fun ω hω ↦ ?_)
  dsimp only
  change (selectedDeviceFinset (fun k ↦ h k ω) Ptx σSq mseBar (m ω)).card = _
  rw [selectedDeviceFinset_eq_filter_channelPower (fun k ↦ h k ω) hω hPtx hσ hmse,
    Finset.card_filter]

/-- Fixed unit-beamformer specialization of `hasLaw_selectedDeviceCount`. -/
theorem hasLaw_selectedDeviceCount_fixed {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) :
    HasLaw (fun ω ↦ selectedDeviceCount (fun k ↦ h k ω) Ptx σSq mseBar m)
      (binomial K (selectedProbUnit hPtx (div_pos hmse hσ))) P :=
  hasLaw_selectedDeviceCount hPtx hσ hmse (Eventually.of_forall fun _ ↦ hm) aemeasurable_const
    hindep_h hlaw_h (indepFun_const_left _ _)

/-- Exact probability mass function of the selected device count `selectedDeviceCount` under
random aggregate beamforming. -/
theorem selectedDeviceCount_pmf {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    {m : Ω → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1) (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) (S : ℕ) :
    P.real {ω | selectedDeviceCount (fun k ↦ h k ω) Ptx σSq mseBar (m ω) = S} =
      (K.choose S : ℝ) * (Real.exp (-(Ptx * (mseBar / σSq))⁻¹)) ^ S *
        (1 - Real.exp (-(Ptx * (mseBar / σSq))⁻¹)) ^ (K - S) := by
  have hlaw := hasLaw_selectedDeviceCount hPtx hσ hmse hm_norm hm_meas hindep_h hlaw_h hindep_mh
  rw [hlaw.measureReal_eq (measurableSet_singleton S)]
  change (binomial K (selectedProbUnit hPtx (div_pos hmse hσ))).real {S} = _
  rw [binomial_real_singleton, coe_selectedProbUnit, selectedProb_def]

/-- Fixed unit-beamformer specialization of `selectedDeviceCount_pmf`. -/
theorem selectedDeviceCount_pmf_fixed {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) (S : ℕ) :
    P.real {ω | selectedDeviceCount (fun k ↦ h k ω) Ptx σSq mseBar m = S} =
      (K.choose S : ℝ) * (Real.exp (-(Ptx * (mseBar / σSq))⁻¹)) ^ S *
        (1 - Real.exp (-(Ptx * (mseBar / σSq))⁻¹)) ^ (K - S) :=
  selectedDeviceCount_pmf hPtx hσ hmse (Eventually.of_forall fun _ ↦ hm) aemeasurable_const
    hindep_h hlaw_h (indepFun_const_left _ _) S

/-- For `K < S`, the probability that `selectedDeviceCount = S` is zero. -/
theorem selectedDeviceCount_pmf_eq_zero_of_lt {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    {m : Ω → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1) (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) {S : ℕ} (hKS : K < S) :
    P.real {ω | selectedDeviceCount (fun k ↦ h k ω) Ptx σSq mseBar (m ω) = S} = 0 := by
  rw [selectedDeviceCount_pmf hPtx hσ hmse hm_norm hm_meas hindep_h hlaw_h hindep_mh S,
    Nat.choose_eq_zero_of_lt hKS]
  simp

/-- Exact expectation of `selectedDeviceCount` under random aggregate beamforming:
$\mathbb{E}[\Lambda] = K e^{-(P \overline{\mathrm{MSE}} / \sigma^2)^{-1}}$. -/
theorem integral_selectedDeviceCount {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    {m : Ω → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1) (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    ∫ ω, (selectedDeviceCount (fun k ↦ h k ω) Ptx σSq mseBar (m ω) : ℝ) ∂P =
      (K : ℝ) * selectedProb Ptx (mseBar / σSq) := by
  have hlaw := hasLaw_selectedDeviceCount hPtx hσ hmse hm_norm hm_meas hindep_h hlaw_h hindep_mh
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, K, selectedProbUnit hPtx (div_pos hmse hσ))
      (binomial K (selectedProbUnit hPtx (div_pos hmse hσ))) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hreal : HasLaw (fun ω ↦ (selectedDeviceCount (fun k ↦ h k ω) Ptx σSq mseBar (m ω) : ℝ))
      Bin(ℝ, K, selectedProbUnit hPtx (div_pos hmse hσ)) P :=
    hcast.comp hlaw
  rw [integral_of_hasLaw_binomial hreal, coe_selectedProbUnit, mul_comm]

/-- Fixed unit-beamformer specialization of `integral_selectedDeviceCount`. -/
theorem integral_selectedDeviceCount_fixed {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) :
    ∫ ω, (selectedDeviceCount (fun k ↦ h k ω) Ptx σSq mseBar m : ℝ) ∂P =
      (K : ℝ) * selectedProb Ptx (mseBar / σSq) :=
  integral_selectedDeviceCount hPtx hσ hmse (Eventually.of_forall fun _ ↦ hm) aemeasurable_const
    hindep_h hlaw_h (indepFun_const_left _ _)

/-- Exact variance of `selectedDeviceCount` under random aggregate beamforming:
$\mathrm{Var}(\Lambda) = q (1 - q) K$ where
$q = e^{-(P \overline{\mathrm{MSE}} / \sigma^2)^{-1}}$. -/
theorem variance_selectedDeviceCount {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    {m : Ω → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1) (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    Var[fun ω ↦ (selectedDeviceCount (fun k ↦ h k ω) Ptx σSq mseBar (m ω) : ℝ); P] =
      selectedProb Ptx (mseBar / σSq) * (1 - selectedProb Ptx (mseBar / σSq)) * (K : ℝ) := by
  have hlaw := hasLaw_selectedDeviceCount hPtx hσ hmse hm_norm hm_meas hindep_h hlaw_h hindep_mh
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, K, selectedProbUnit hPtx (div_pos hmse hσ))
      (binomial K (selectedProbUnit hPtx (div_pos hmse hσ))) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hreal : HasLaw (fun ω ↦ (selectedDeviceCount (fun k ↦ h k ω) Ptx σSq mseBar (m ω) : ℝ))
      Bin(ℝ, K, selectedProbUnit hPtx (div_pos hmse hσ)) P :=
    hcast.comp hlaw
  rw [TauCeti.Probability.variance_of_hasLaw_binomial hreal, coe_selectedProbUnit]

/-- Fixed unit-beamformer specialization of `variance_selectedDeviceCount`. -/
theorem variance_selectedDeviceCount_fixed {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx σSq mseBar : ℝ}
    (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) :
    Var[fun ω ↦ (selectedDeviceCount (fun k ↦ h k ω) Ptx σSq mseBar m : ℝ); P] =
      selectedProb Ptx (mseBar / σSq) * (1 - selectedProb Ptx (mseBar / σSq)) * (K : ℝ) :=
  variance_selectedDeviceCount hPtx hσ hmse (Eventually.of_forall fun _ ↦ hm) aemeasurable_const
    hindep_h hlaw_h (indepFun_const_left _ _)

/-! ### 3. De Moivre–Laplace CLT, Uniform CDF Convergence, and Asymptotic Symmetry -/

/-- **De Moivre–Laplace central limit theorem** for any sequence of Binomial random variables
`Lambda K ~ Bin(K, q)` with `0 < q < 1` across varying probability spaces `(Ω K, P K)`:
$\frac{\Lambda_K - K q}{\sqrt{K q (1 - q)}} \xrightarrow{d} \mathcal{N}(0, 1)$
as $K \to \infty$. -/
theorem tendstoInDistribution_binomial_standardized {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {Ω : ℕ → Type*} [∀ K, MeasurableSpace (Ω K)]
    {P : (K : ℕ) → Measure (Ω K)} [∀ K, IsProbabilityMeasure (P K)]
    {Lambda : (K : ℕ) → Ω K → ℕ} (hLambda : ∀ K, HasLaw (Lambda K) (binomial K q) (P K))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun K ω ↦ ((Lambda K ω : ℝ) - (K : ℝ) * (q : ℝ)) / √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ))))
      atTop Z P P' := by
  let v : ℝ := (q : ℝ) * (1 - (q : ℝ))
  have hv : 0 < v := mul_pos hq0 (sub_pos.mpr hq1)
  let μ₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, q)
  have : IsProbabilityMeasure μ₀ := inferInstance
  let B : ℕ → (ℕ → ℕ) → ℝ := fun k ω ↦ (ω k : ℝ)
  let X : ℕ → (ℕ → ℕ) → ℝ := fun k ω ↦ (B k ω - (q : ℝ)) / √v
  have hB0 : HasLaw (B 0) Ber((1 : ℝ), 0, q) μ₀ :=
    (hasLaw_natCast_bernoulliMeasure q).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, q)) 0).hasLaw
  have hB0_int : Integrable (B 0) μ₀ :=
    hB0.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 q id)
  have hB0_mean : μ₀[B 0] = (q : ℝ) := integral_of_hasLaw_bernoulliMeasure hB0
  have hX0_mean : μ₀[X 0] = 0 := by
    change ∫ ω, (B 0 ω - (q : ℝ)) / √v ∂μ₀ = 0
    rw [integral_div, integral_sub hB0_int (integrable_const _), integral_const, probReal_univ,
      one_smul, hB0_mean, sub_self, zero_div]
  have hB0_mem : MemLp (B 0) 2 μ₀ :=
    hB0.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (integrable_bernoulliMeasure (1 : ℝ) 0 q _))
  have hX0_sq : μ₀[X 0 ^ 2] = 1 := by
    have hsq_eq : (X 0 ^ 2 : (ℕ → ℕ) → ℝ) = fun ω ↦ (B 0 ω - μ₀[B 0]) ^ 2 / v := by
      ext ω
      dsimp [X]
      rw [div_pow, Real.sq_sqrt hv.le, hB0_mean]
    rw [hsq_eq, integral_div, ← variance_eq_integral hB0.aemeasurable,
      variance_of_hasLaw_bernoulliMeasure hB0]
    exact div_self hv.ne'
  have hind_nat : iIndepFun (fun k (ω : ℕ → ℕ) ↦ ω k) μ₀ :=
    iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) fun _ ↦ measurable_id
  have hind_X : iIndepFun X μ₀ :=
    hind_nat.comp (fun _ n ↦ ((n : ℝ) - (q : ℝ)) / √v) fun _ ↦ Measurable.of_discrete
  have hident_X (k : ℕ) : IdentDistrib (X k) (X 0) μ₀ μ₀ := by
    have hk_law : HasLaw (fun ω : ℕ → ℕ ↦ ω k) Ber((1 : ℕ), 0, q) μ₀ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, q)) k).hasLaw
    have h0_law : HasLaw (fun ω : ℕ → ℕ ↦ ω 0) Ber((1 : ℕ), 0, q) μ₀ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, q)) 0).hasLaw
    have hid_nat : IdentDistrib (fun ω : ℕ → ℕ ↦ ω k) (fun ω : ℕ → ℕ ↦ ω 0) μ₀ μ₀ :=
      ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        hk_law.map_eq.trans h0_law.map_eq.symm⟩
    exact hid_nat.comp (u := fun n : ℕ ↦ ((n : ℝ) - (q : ℝ)) / √v) Measurable.of_discrete
  have hclt_base : TendstoInDistribution
      (fun (K : ℕ) ω ↦ (√(K : ℝ))⁻¹ * ∑ k ∈ Finset.range K, X k ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ₀) (gaussianReal 0 1) :=
    tendstoInDistribution_inv_sqrt_mul_sum (HasLaw.id (μ := gaussianReal 0 1))
      hX0_mean hX0_sq hind_X hident_X
  let S₀ : ℕ → (ℕ → ℕ) → ℕ := fun K ω ↦ ∑ k ∈ Finset.range K, ω k
  have hS₀_law (K : ℕ) : HasLaw (S₀ K) (binomial K q) μ₀ := by
    have hind_fin : iIndepFun (fun (k : Fin K) (ω : ℕ → ℕ) ↦ ω k.1) μ₀ :=
      hind_nat.precomp Fin.val_injective
    have hlaw_fin (k : Fin K) :
        HasLaw (fun ω : ℕ → ℕ ↦ ω k.1) Ber((1 : ℕ), 0, q) μ₀ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, q)) k.1).hasLaw
    have hsum_fin := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind_fin hlaw_fin
    have heq : (fun ω : ℕ → ℕ ↦ ∑ k : Fin K, ω k.1) = S₀ K := by
      ext ω; exact Fin.sum_univ_eq_sum_range (fun k ↦ ω k) K
    simpa only [Fintype.card_fin, heq] using hsum_fin
  let φ : ℕ → ℕ → ℝ :=
    fun K n ↦ ((n : ℝ) - (K : ℝ) * (q : ℝ)) / √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ)))
  have hφ_meas (K : ℕ) : Measurable (φ K) := Measurable.of_discrete
  have hclt_eq (K : ℕ) (ω : ℕ → ℕ) :
      (√(K : ℝ))⁻¹ * ∑ k ∈ Finset.range K, X k ω = φ K (S₀ K ω) := by
    rcases eq_or_ne K 0 with rfl | hK
    · simp [φ, S₀]
    · have hsqrt_mul : √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ))) = √(K : ℝ) * √v := by
        rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg K)]
      have hsum : (∑ k ∈ Finset.range K, X k ω) =
          ((S₀ K ω : ℝ) - (K : ℝ) * (q : ℝ)) / √v := by
        simp only [X, B, S₀, Nat.cast_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum]
      dsimp [φ]
      rw [hsqrt_mul]
      ring
  have hmap_eq (K : ℕ) : (P K).map (fun ω ↦ φ K (Lambda K ω)) =
      μ₀.map (fun ω ↦ φ K (S₀ K ω)) := by
    rw [← Function.comp_def,
      ← AEMeasurable.map_map_of_aemeasurable (hφ_meas K).aemeasurable (hLambda K).aemeasurable,
      (hLambda K).map_eq, ← (hS₀_law K).map_eq,
      AEMeasurable.map_map_of_aemeasurable (hφ_meas K).aemeasurable (hS₀_law K).aemeasurable]
    rfl
  refine ⟨fun K ↦ (hφ_meas K).aemeasurable.comp_aemeasurable (hLambda K).aemeasurable,
    hZ.aemeasurable, ?_⟩
  have hlim_eq : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (by simp [hZ.map_eq])
  rw [hlim_eq]
  refine hclt_base.tendsto.congr fun K ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  exact (Measure.map_congr (Eventually.of_forall fun ω ↦ hclt_eq K ω)).trans (hmap_eq K).symm

/-- Uniform Kolmogorov CDF convergence of the standardized Binomial count `Lambda K ~ Bin(K, q)`
to the standard Gaussian CDF `Φ`. -/
theorem tendsto_sSup_abs_cdf_binomial_sub {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {Ω : ℕ → Type*} [∀ K, MeasurableSpace (Ω K)]
    {P : (K : ℕ) → Measure (Ω K)} [∀ K, IsProbabilityMeasure (P K)]
    {Lambda : (K : ℕ) → Ω K → ℕ} (hLambda : ∀ K, HasLaw (Lambda K) (binomial K q) (P K)) :
    Tendsto (fun K ↦ sSup (Set.range fun t : ℝ ↦
        |(P K).real {ω | ((Lambda K ω : ℝ) - (K : ℝ) * (q : ℝ)) /
            √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤ t} -
          cdf (gaussianReal 0 1) t|))
      atTop (𝓝 0) := by
  have hclt := tendstoInDistribution_binomial_standardized hq0 hq1 hLambda
    (HasLaw.id (μ := gaussianReal 0 1))
  exact (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (v := 1) one_ne_zero hclt.forall_aemeasurable HasLaw.id).mp hclt

private lemma bddAbove_range_abs_measureReal_le_sub_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) :
    BddAbove (Set.range fun x : ℝ ↦ |P.real {ω | Y ω ≤ x} - cdf (gaussianReal 0 1) x|) := by
  have heq : (fun x : ℝ ↦ |P.real {ω | Y ω ≤ x} - cdf (gaussianReal 0 1) x|) =
      fun x : ℝ ↦ |P.real {ω | Y ω ≤ x} - (gaussianReal 0 1).real {ω' | id ω' ≤ x}| := by
    ext x; rw [cdf_eq_real]; rfl
  rw [heq]
  exact bddAbove_range_abs_measureReal_le_sub P (gaussianReal 0 1) Y id

/-- Uniform bound on strict sublevel probabilities `P.real {Y < t}` in terms of the Kolmogorov
distance `sSup_x |P.real {Y ≤ x} - Φ(x)|`, using Lipschitz continuity of `Φ`. -/
private lemma abs_measureReal_lt_sub_cdf_le_sSup {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (t : ℝ) :
    |P.real {ω | Y ω < t} - cdf (gaussianReal 0 1) t| ≤
      sSup (Set.range fun x : ℝ ↦ |P.real {ω | Y ω ≤ x} - cdf (gaussianReal 0 1) x|) := by
  let D : ℝ := sSup (Set.range fun x : ℝ ↦ |P.real {ω | Y ω ≤ x} - cdf (gaussianReal 0 1) x|)
  have hbdd := bddAbove_range_abs_measureReal_le_sub_cdf P Y
  have h_upper : P.real {ω | Y ω < t} - cdf (gaussianReal 0 1) t ≤ D := by
    have hmono : P.real {ω | Y ω < t} ≤ P.real {ω | Y ω ≤ t} :=
      measureReal_mono fun _ (h : Y _ < t) ↦ h.le
    have hD : |P.real {ω | Y ω ≤ t} - cdf (gaussianReal 0 1) t| ≤ D :=
      le_csSup hbdd ⟨t, rfl⟩
    linarith [(le_abs_self _).trans hD]
  have h_lower : cdf (gaussianReal 0 1) t - P.real {ω | Y ω < t} ≤ D := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let L : ℝ := (√(2 * π * (1 : ℝ)))⁻¹
    have hL_pos : 0 < L := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    let δ : ℝ := ε / (2 * L)
    have hδ_pos : 0 < δ := by positivity
    have hsub : {ω | Y ω ≤ t - δ} ⊆ {ω | Y ω < t} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    have hmono : P.real {ω | Y ω ≤ t - δ} ≤ P.real {ω | Y ω < t} := measureReal_mono hsub
    have hD : |P.real {ω | Y ω ≤ t - δ} - cdf (gaussianReal 0 1) (t - δ)| ≤ D :=
      le_csSup hbdd ⟨t - δ, rfl⟩
    have hlip : |cdf (gaussianReal 0 1) t - cdf (gaussianReal 0 1) (t - δ)| ≤ L * δ := by
      simpa only [NNReal.coe_one, sub_sub_cancel, abs_of_pos hδ_pos] using
        abs_cdf_gaussianReal_sub_le 0 one_ne_zero t (t - δ)
    have hLδ : L * δ = ε / 2 := by dsimp [L, δ]; field_simp [hL_pos.ne']
    linarith [neg_le_abs (P.real {ω | Y ω ≤ t - δ} - cdf (gaussianReal 0 1) (t - δ)),
      (le_abs_self _).trans hlip]
  exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩

/-- Uniform convergence of strict sublevel probabilities `P.real {Z_K < t}` to the standard
Gaussian CDF `Φ(t)`. -/
theorem tendsto_sSup_abs_lt_binomial_sub {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {Ω : ℕ → Type*} [∀ K, MeasurableSpace (Ω K)]
    {P : (K : ℕ) → Measure (Ω K)} [∀ K, IsProbabilityMeasure (P K)]
    {Lambda : (K : ℕ) → Ω K → ℕ} (hLambda : ∀ K, HasLaw (Lambda K) (binomial K q) (P K)) :
    Tendsto (fun K ↦ sSup (Set.range fun t : ℝ ↦
        |(P K).real {ω | ((Lambda K ω : ℝ) - (K : ℝ) * (q : ℝ)) /
            √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ))) < t} -
          cdf (gaussianReal 0 1) t|))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun K ↦ Real.sSup_nonneg ?_) (fun K ↦ ?_)
    (tendsto_sSup_abs_cdf_binomial_sub hq0 hq1 hLambda)
  · rintro _ ⟨t, rfl⟩; exact abs_nonneg _
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact abs_measureReal_lt_sub_cdf_le_sSup (P K)
      (fun ω ↦ ((Lambda K ω : ℝ) - (K : ℝ) * (q : ℝ)) /
        √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) t

/-- **Asymptotic symmetry around the mean `K q`**: for every standardized deviation `t : ℝ`,
$\left|\mathbb{P}(\Lambda_K \le K q + t\sqrt{Kq(1-q)}) -
(1 - \mathbb{P}(\Lambda_K < K q - t\sqrt{Kq(1-q)}))\right| \to 0$ as $K \to \infty$. -/
theorem tendsto_asymptotic_symmetry_binomial {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {Ω : ℕ → Type*} [∀ K, MeasurableSpace (Ω K)]
    {P : (K : ℕ) → Measure (Ω K)} [∀ K, IsProbabilityMeasure (P K)]
    {Lambda : (K : ℕ) → Ω K → ℕ} (hLambda : ∀ K, HasLaw (Lambda K) (binomial K q) (P K))
    (t : ℝ) :
    Tendsto (fun K ↦
        |(P K).real {ω | (Lambda K ω : ℝ) ≤ (K : ℝ) * (q : ℝ) +
            t * √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ)))} -
          (1 - (P K).real {ω | (Lambda K ω : ℝ) < (K : ℝ) * (q : ℝ) -
            t * √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ)))})|)
      atTop (𝓝 0) := by
  let Z : (K : ℕ) → Ω K → ℝ := fun K ω ↦
    ((Lambda K ω : ℝ) - (K : ℝ) * (q : ℝ)) / √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ)))
  let D : ℕ → ℝ := fun K ↦ sSup (Set.range fun x : ℝ ↦
    |(P K).real {ω | Z K ω ≤ x} - cdf (gaussianReal 0 1) x|)
  have hD : Tendsto D atTop (𝓝 0) := tendsto_sSup_abs_cdf_binomial_sub hq0 hq1 hLambda
  have h2D : Tendsto (fun K ↦ 2 * D K) atTop (𝓝 0) := by
    simpa only [mul_zero] using hD.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2D
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hσ_pos : 0 < √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos hK_pos hq0) (sub_pos.mpr hq1))
  have hset_le : {ω | (Lambda K ω : ℝ) ≤ (K : ℝ) * (q : ℝ) +
      t * √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ)))} = {ω | Z K ω ≤ t} := by
    ext ω; simp only [Set.mem_ofPred_eq, Z]
    rw [div_le_iff₀ hσ_pos, sub_le_iff_le_add']
  have hset_lt : {ω | (Lambda K ω : ℝ) < (K : ℝ) * (q : ℝ) -
      t * √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ)))} = {ω | Z K ω < -t} := by
    ext ω; simp only [Set.mem_ofPred_eq, Z]
    rw [div_lt_iff₀ hσ_pos, sub_lt_iff_lt_add']
    constructor <;> intro h <;> linarith
  rw [hset_le, hset_lt]
  have hbdd := bddAbove_range_abs_measureReal_le_sub_cdf (P K) (Z K)
  have h1 : |(P K).real {ω | Z K ω ≤ t} - cdf (gaussianReal 0 1) t| ≤ D K :=
    le_csSup hbdd ⟨t, rfl⟩
  have h2 : |(P K).real {ω | Z K ω < -t} - cdf (gaussianReal 0 1) (-t)| ≤ D K :=
    abs_measureReal_lt_sub_cdf_le_sSup (P K) (Z K) (-t)
  have hsym : 1 - cdf (gaussianReal 0 1) (-t) = cdf (gaussianReal 0 1) t := by
    rw [cdf_gaussianReal_zero_one_neg]; ring
  calc |(P K).real {ω | Z K ω ≤ t} - (1 - (P K).real {ω | Z K ω < -t})|
      = |((P K).real {ω | Z K ω ≤ t} - cdf (gaussianReal 0 1) t) +
          ((P K).real {ω | Z K ω < -t} - cdf (gaussianReal 0 1) (-t))| := by
        congr 1; linarith [hsym]
    _ ≤ |(P K).real {ω | Z K ω ≤ t} - cdf (gaussianReal 0 1) t| +
          |(P K).real {ω | Z K ω < -t} - cdf (gaussianReal 0 1) (-t)| := abs_add_le _ _
    _ ≤ D K + D K := add_le_add h1 h2
    _ = 2 * D K := (two_mul _).symm

/-! ### 4. Concentration Interval `[\Lambda_{\min}, \Lambda_{\max}]` and Threshold Shifts -/

/-- Asymptotic standard deviation $\sigma$ of the order-statistic MSE estimator at threshold
$\tilde{x} = \overline{\mathrm{MSE}} / \sigma^2$. -/
def threAsymptoticStd (K : ℕ) (Ptx xTilde : ℝ) : ℝ :=
  Real.sqrt ((1 - Real.exp (-(Ptx * xTilde)⁻¹)) /
    ((K : ℝ) * Ptx ^ 2 * Real.exp (-(Ptx * xTilde)⁻¹) * (-(Ptx * xTilde)⁻¹) ^ 4))

theorem threAsymptoticStd_def (K : ℕ) (Ptx xTilde : ℝ) :
    threAsymptoticStd K Ptx xTilde = Real.sqrt ((1 - Real.exp (-(Ptx * xTilde)⁻¹)) /
      ((K : ℝ) * Ptx ^ 2 * Real.exp (-(Ptx * xTilde)⁻¹) * (-(Ptx * xTilde)⁻¹) ^ 4)) := by
  rfl

/-- Lower concentration endpoint $\Lambda_{\min} = K / \exp((P(\tilde{x} - 3\sigma))^{-1})$. -/
def lambdaMin (K : ℕ) (Ptx xTilde : ℝ) : ℝ :=
  (K : ℝ) / Real.exp ((Ptx * (xTilde - 3 * threAsymptoticStd K Ptx xTilde))⁻¹)

theorem lambdaMin_def (K : ℕ) (Ptx xTilde : ℝ) :
    lambdaMin K Ptx xTilde =
      (K : ℝ) / Real.exp ((Ptx * (xTilde - 3 * threAsymptoticStd K Ptx xTilde))⁻¹) := by
  rfl

/-- Upper concentration endpoint $\Lambda_{\max} = K / \exp((P(\tilde{x} + 3\sigma))^{-1})$. -/
def lambdaMax (K : ℕ) (Ptx xTilde : ℝ) : ℝ :=
  (K : ℝ) / Real.exp ((Ptx * (xTilde + 3 * threAsymptoticStd K Ptx xTilde))⁻¹)

theorem lambdaMax_def (K : ℕ) (Ptx xTilde : ℝ) :
    lambdaMax K Ptx xTilde =
      (K : ℝ) / Real.exp ((Ptx * (xTilde + 3 * threAsymptoticStd K Ptx xTilde))⁻¹) := by
  rfl

theorem threAsymptoticStd_nonneg (K : ℕ) (Ptx xTilde : ℝ) :
    0 ≤ threAsymptoticStd K Ptx xTilde :=
  Real.sqrt_nonneg _

/-- Exact simplification of `threAsymptoticStd` in terms of `q = selectedProb Ptx xTilde` and
`Real.log q = -(Ptx * xTilde)⁻¹`:
$\sigma = \frac{\sqrt{q(1-q)}}{\sqrt{K} \, P q (\ln q)^2}$. -/
theorem threAsymptoticStd_eq (K : ℕ) {Ptx xTilde : ℝ} (hPtx : 0 < Ptx) (hx : 0 < xTilde) :
    let q := selectedProb Ptx xTilde
    threAsymptoticStd K Ptx xTilde =
      Real.sqrt (q * (1 - q)) / (Real.sqrt (K : ℝ) * Ptx * q * (Real.log q) ^ 2) := by
  intro q
  rcases eq_or_ne K 0 with rfl | hK
  · simp [threAsymptoticStd_def]
  · have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hq_pos : 0 < q := selectedProb_pos Ptx xTilde
    have hq_lt : q < 1 := selectedProb_lt_one hPtx hx
    have hlog : Real.log q = -(Ptx * xTilde)⁻¹ := log_selectedProb Ptx xTilde
    have hlog_ne : Real.log q ≠ 0 := by
      rw [hlog]; exact neg_ne_zero.mpr (inv_ne_zero (mul_pos hPtx hx).ne')
    have hden_pos : 0 < Real.sqrt (K : ℝ) * Ptx * q * (Real.log q) ^ 2 := by
      positivity
    have hrad : (1 - q) / ((K : ℝ) * Ptx ^ 2 * q * (Real.log q) ^ 4) =
        (q * (1 - q)) / (Real.sqrt (K : ℝ) * Ptx * q * (Real.log q) ^ 2) ^ 2 := by
      field_simp [hq_pos.ne', hlog_ne, hPtx.ne']
      exact Real.sq_sqrt hK_pos.le
    rw [threAsymptoticStd_def]
    change Real.sqrt ((1 - q) / ((K : ℝ) * Ptx ^ 2 * q * (-(Ptx * xTilde)⁻¹) ^ 4)) = _
    rw [← hlog, hrad, Real.sqrt_div (mul_nonneg hq_pos.le (sub_nonneg.mpr hq_lt.le)),
      Real.sqrt_sq hden_pos.le]

theorem threAsymptoticStd_pos {K : ℕ} (hK : 0 < K) {Ptx xTilde : ℝ}
    (hPtx : 0 < Ptx) (hx : 0 < xTilde) :
    0 < threAsymptoticStd K Ptx xTilde := by
  rw [threAsymptoticStd_eq K hPtx hx]
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hq_pos : 0 < selectedProb Ptx xTilde := selectedProb_pos Ptx xTilde
  have hq_lt : selectedProb Ptx xTilde < 1 := selectedProb_lt_one hPtx hx
  have hlog_ne : Real.log (selectedProb Ptx xTilde) ≠ 0 := by
    rw [log_selectedProb]; exact neg_ne_zero.mpr (inv_ne_zero (mul_pos hPtx hx).ne')
  positivity

theorem tendsto_threAsymptoticStd_zero {Ptx xTilde : ℝ} (hPtx : 0 < Ptx) (hx : 0 < xTilde) :
    Tendsto (fun K ↦ threAsymptoticStd K Ptx xTilde) atTop (𝓝 0) := by
  let q := selectedProb Ptx xTilde
  let C : ℝ := Real.sqrt (q * (1 - q)) / (Ptx * q * (Real.log q) ^ 2)
  have heq (K : ℕ) : threAsymptoticStd K Ptx xTilde = C * (Real.sqrt (K : ℝ))⁻¹ := by
    rw [threAsymptoticStd_eq K hPtx hx]
    dsimp [C]
    ring
  simp_rw [heq]
  have hinv : Tendsto (fun K : ℕ ↦ (Real.sqrt (K : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [mul_zero] using hinv.const_mul C

/-- Derivative of `u ↦ selectedProb Ptx u = exp (-(Ptx * u)⁻¹)` at `u > 0`, equal to
`Ptx * q * (Real.log q)^2`. -/
theorem hasDerivAt_selectedProb {Ptx u : ℝ} (hPtx : 0 < Ptx) (hu : 0 < u) :
    HasDerivAt (selectedProb Ptx)
      (Ptx * selectedProb Ptx u * (Real.log (selectedProb Ptx u)) ^ 2) u := by
  have hmul : HasDerivAt (fun t : ℝ ↦ Ptx * t) Ptx u := by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul Ptx
  have hneg : HasDerivAt (fun t : ℝ ↦ -(Ptx * t)⁻¹) (Ptx / (Ptx * u) ^ 2) u :=
    (hmul.inv (mul_pos hPtx hu).ne').neg.congr_deriv (by ring)
  have hexp : HasDerivAt (selectedProb Ptx)
      (Real.exp (-(Ptx * u)⁻¹) * (Ptx / (Ptx * u) ^ 2)) u := by
    change HasDerivAt (fun t ↦ Real.exp (-(Ptx * t)⁻¹)) _ u
    exact hneg.exp
  refine hexp.congr_deriv ?_
  rw [log_selectedProb, ← selectedProb_def]
  field_simp [hPtx.ne', hu.ne']

/-- Standardized lower concentration endpoint converges to `-3`:
$\frac{\Lambda_{\min}(K) - K q}{\sqrt{K q (1 - q)}} \to -3$ as $K \to \infty$. -/
theorem tendsto_lambdaMin_standardized {Ptx xTilde : ℝ} (hPtx : 0 < Ptx) (hx : 0 < xTilde) :
    Tendsto (fun K ↦ (lambdaMin K Ptx xTilde - (K : ℝ) * selectedProb Ptx xTilde) /
        √((K : ℝ) * selectedProb Ptx xTilde * (1 - selectedProb Ptx xTilde)))
      atTop (𝓝 (-3)) := by
  let q := selectedProb Ptx xTilde
  have hq_pos : 0 < q := selectedProb_pos Ptx xTilde
  have hq_lt : q < 1 := selectedProb_lt_one hPtx hx
  have hv_pos : 0 < q * (1 - q) := mul_pos hq_pos (sub_pos.mpr hq_lt)
  let g' : ℝ := Ptx * q * (Real.log q) ^ 2
  have hlog_ne : Real.log q ≠ 0 := by
    rw [log_selectedProb]; exact neg_ne_zero.mpr (inv_ne_zero (mul_pos hPtx hx).ne')
  have hg'_pos : 0 < g' := by positivity
  have hderiv : Tendsto (fun t : ℝ ↦ t⁻¹ * (selectedProb Ptx (xTilde + t) - q))
      (𝓝[≠] 0) (𝓝 g') := by
    simpa only [smul_eq_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_selectedProb hPtx hx)
  let δ : ℕ → ℝ := fun K ↦ -(3 * threAsymptoticStd K Ptx xTilde)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero, neg_zero] using
      ((tendsto_threAsymptoticStd_zero hPtx hx).const_mul 3).neg
  have hδ_within : Tendsto δ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hδ_lim
      (eventually_atTop.mpr ⟨1, fun K hK ↦
        neg_ne_zero.mpr (mul_pos three_pos (threAsymptoticStd_pos hK hPtx hx)).ne'⟩)
  have hslope : Tendsto (fun K ↦ (δ K)⁻¹ * (selectedProb Ptx (xTilde + δ K) - q))
      atTop (𝓝 g') :=
    hderiv.comp hδ_within
  have hprod : Tendsto (fun K ↦ (-3 / g') * ((δ K)⁻¹ * (selectedProb Ptx (xTilde + δ K) - q)))
      atTop (𝓝 ((-3 / g') * g')) := hslope.const_mul (-3 / g')
  have hlim_val : (-3 / g') * g' = -3 := by field_simp [hg'_pos.ne']
  rw [hlim_val] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hσ_eq : threAsymptoticStd K Ptx xTilde = √(q * (1 - q)) / (√(K : ℝ) * g') := by
    rw [threAsymptoticStd_eq K hPtx hx]; dsimp [q, g']; ring
  have hlam : lambdaMin K Ptx xTilde = (K : ℝ) * selectedProb Ptx (xTilde + δ K) := by
    rw [lambdaMin_def, div_eq_mul_inv, ← Real.exp_neg, ← selectedProb_def, sub_eq_add_neg]
  have hsqrt : √((K : ℝ) * q * (1 - q)) = √(K : ℝ) * √(q * (1 - q)) := by
    rw [mul_assoc, Real.sqrt_mul hK_pos.le]
  have hq1_ne : √(q * (1 - q)) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hK_ne : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
  have hcoeff : (-3 / g') * (δ K)⁻¹ = (K : ℝ) / √((K : ℝ) * q * (1 - q)) := by
    dsimp only [δ]
    rw [hσ_eq, hsqrt]
    field_simp [hg'_pos.ne', hq1_ne, hK_ne]
    exact Real.sq_sqrt hK_pos.le
  rw [hlam, ← mul_sub, ← mul_assoc, hcoeff]
  ring

/-- Standardized upper concentration endpoint converges to `3`:
$\frac{\Lambda_{\max}(K) - K q}{\sqrt{K q (1 - q)}} \to 3$ as $K \to \infty$. -/
theorem tendsto_lambdaMax_standardized {Ptx xTilde : ℝ} (hPtx : 0 < Ptx) (hx : 0 < xTilde) :
    Tendsto (fun K ↦ (lambdaMax K Ptx xTilde - (K : ℝ) * selectedProb Ptx xTilde) /
        √((K : ℝ) * selectedProb Ptx xTilde * (1 - selectedProb Ptx xTilde)))
      atTop (𝓝 3) := by
  let q := selectedProb Ptx xTilde
  have hq_pos : 0 < q := selectedProb_pos Ptx xTilde
  have hq_lt : q < 1 := selectedProb_lt_one hPtx hx
  have hv_pos : 0 < q * (1 - q) := mul_pos hq_pos (sub_pos.mpr hq_lt)
  let g' : ℝ := Ptx * q * (Real.log q) ^ 2
  have hlog_ne : Real.log q ≠ 0 := by
    rw [log_selectedProb]; exact neg_ne_zero.mpr (inv_ne_zero (mul_pos hPtx hx).ne')
  have hg'_pos : 0 < g' := by positivity
  have hderiv : Tendsto (fun t : ℝ ↦ t⁻¹ * (selectedProb Ptx (xTilde + t) - q))
      (𝓝[≠] 0) (𝓝 g') := by
    simpa only [smul_eq_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_selectedProb hPtx hx)
  let δ : ℕ → ℝ := fun K ↦ 3 * threAsymptoticStd K Ptx xTilde
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_threAsymptoticStd_zero hPtx hx).const_mul 3
  have hδ_within : Tendsto δ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hδ_lim
      (eventually_atTop.mpr ⟨1, fun K hK ↦
        (mul_pos three_pos (threAsymptoticStd_pos hK hPtx hx)).ne'⟩)
  have hslope : Tendsto (fun K ↦ (δ K)⁻¹ * (selectedProb Ptx (xTilde + δ K) - q))
      atTop (𝓝 g') :=
    hderiv.comp hδ_within
  have hprod : Tendsto (fun K ↦ (3 / g') * ((δ K)⁻¹ * (selectedProb Ptx (xTilde + δ K) - q)))
      atTop (𝓝 ((3 / g') * g')) := hslope.const_mul (3 / g')
  have hlim_val : (3 / g') * g' = 3 := by field_simp [hg'_pos.ne']
  rw [hlim_val] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hσ_eq : threAsymptoticStd K Ptx xTilde = √(q * (1 - q)) / (√(K : ℝ) * g') := by
    rw [threAsymptoticStd_eq K hPtx hx]; dsimp [q, g']; ring
  have hlam : lambdaMax K Ptx xTilde = (K : ℝ) * selectedProb Ptx (xTilde + δ K) := by
    rw [lambdaMax_def, div_eq_mul_inv, ← Real.exp_neg, ← selectedProb_def]
  have hsqrt : √((K : ℝ) * q * (1 - q)) = √(K : ℝ) * √(q * (1 - q)) := by
    rw [mul_assoc, Real.sqrt_mul hK_pos.le]
  have hq1_ne : √(q * (1 - q)) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hK_ne : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
  have hcoeff : (3 / g') * (δ K)⁻¹ = (K : ℝ) / √((K : ℝ) * q * (1 - q)) := by
    dsimp only [δ]
    rw [hσ_eq, hsqrt]
    field_simp [hg'_pos.ne', hq1_ne, hK_ne]
    exact Real.sq_sqrt hK_pos.le
  rw [hlam, ← mul_sub, ← mul_assoc, hcoeff]
  ring

/-- Concentration probability of a Binomial sequence `Lambda K ~ Bin(K, selectedProb Ptx xTilde)`
in `[lambdaMin K Ptx xTilde, lambdaMax K Ptx xTilde]` converges to `Φ(3) - Φ(-3)`. -/
theorem tendsto_measureReal_lambdaMin_le_le_lambdaMax {Ptx xTilde : ℝ}
    (hPtx : 0 < Ptx) (hx : 0 < xTilde)
    {Ω : ℕ → Type*} [∀ K, MeasurableSpace (Ω K)]
    {P : (K : ℕ) → Measure (Ω K)} [∀ K, IsProbabilityMeasure (P K)]
    {Lambda : (K : ℕ) → Ω K → ℕ}
    (hLambda : ∀ K, HasLaw (Lambda K) (binomial K (selectedProbUnit hPtx hx)) (P K)) :
    Tendsto (fun K ↦ (P K).real {ω | lambdaMin K Ptx xTilde ≤ (Lambda K ω : ℝ) ∧
        (Lambda K ω : ℝ) ≤ lambdaMax K Ptx xTilde})
      atTop (𝓝 (cdf (gaussianReal 0 1) 3 - cdf (gaussianReal 0 1) (-3))) := by
  let q := selectedProbUnit hPtx hx
  have hq0 : 0 < (q : ℝ) := selectedProbUnit_pos hPtx hx
  have hq1 : (q : ℝ) < 1 := selectedProbUnit_lt_one hPtx hx
  let Z : (K : ℕ) → Ω K → ℝ := fun K ω ↦
    ((Lambda K ω : ℝ) - (K : ℝ) * (q : ℝ)) / √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ)))
  let a : ℕ → ℝ := fun K ↦
    (lambdaMin K Ptx xTilde - (K : ℝ) * (q : ℝ)) / √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ)))
  let b : ℕ → ℝ := fun K ↦
    (lambdaMax K Ptx xTilde - (K : ℝ) * (q : ℝ)) / √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ)))
  have ha : Tendsto a atTop (𝓝 (-3)) := tendsto_lambdaMin_standardized hPtx hx
  have hb : Tendsto b atTop (𝓝 3) := tendsto_lambdaMax_standardized hPtx hx
  let D : ℕ → ℝ := fun K ↦ sSup (Set.range fun x : ℝ ↦
    |(P K).real {ω | Z K ω ≤ x} - cdf (gaussianReal 0 1) x|)
  have hD : Tendsto D atTop (𝓝 0) := tendsto_sSup_abs_cdf_binomial_sub hq0 hq1 hLambda
  have hPhi_cont : Continuous (cdf (gaussianReal 0 1)) :=
    (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  have hPhi_a : Tendsto (fun K ↦ cdf (gaussianReal 0 1) (a K)) atTop
      (𝓝 (cdf (gaussianReal 0 1) (-3))) := (hPhi_cont.tendsto (-3)).comp ha
  have hPhi_b : Tendsto (fun K ↦ cdf (gaussianReal 0 1) (b K)) atTop
      (𝓝 (cdf (gaussianReal 0 1) 3)) := (hPhi_cont.tendsto 3).comp hb
  have h_upper_lim : Tendsto (fun K ↦ (P K).real {ω | Z K ω ≤ b K}) atTop
      (𝓝 (cdf (gaussianReal 0 1) 3)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_)
        (by simpa only [add_zero] using hD.add (tendsto_iff_norm_sub_tendsto_zero.mp hPhi_b))
    have hbdd := bddAbove_range_abs_measureReal_le_sub_cdf (P K) (Z K)
    rw [Real.norm_eq_abs]
    calc |(P K).real {ω | Z K ω ≤ b K} - cdf (gaussianReal 0 1) 3|
        ≤ |(P K).real {ω | Z K ω ≤ b K} - cdf (gaussianReal 0 1) (b K)| +
            |cdf (gaussianReal 0 1) (b K) - cdf (gaussianReal 0 1) 3| := abs_sub_le _ _ _
      _ ≤ D K + ‖cdf (gaussianReal 0 1) (b K) - cdf (gaussianReal 0 1) 3‖ :=
        add_le_add (le_csSup hbdd ⟨b K, rfl⟩) (by rw [Real.norm_eq_abs])
  have h_lower_lim : Tendsto (fun K ↦ (P K).real {ω | Z K ω < a K}) atTop
      (𝓝 (cdf (gaussianReal 0 1) (-3))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_)
        (by simpa only [add_zero] using hD.add (tendsto_iff_norm_sub_tendsto_zero.mp hPhi_a))
    rw [Real.norm_eq_abs]
    calc |(P K).real {ω | Z K ω < a K} - cdf (gaussianReal 0 1) (-3)|
        ≤ |(P K).real {ω | Z K ω < a K} - cdf (gaussianReal 0 1) (a K)| +
            |cdf (gaussianReal 0 1) (a K) - cdf (gaussianReal 0 1) (-3)| := abs_sub_le _ _ _
      _ ≤ D K + ‖cdf (gaussianReal 0 1) (a K) - cdf (gaussianReal 0 1) (-3)‖ :=
        add_le_add (abs_measureReal_lt_sub_cdf_le_sSup (P K) (Z K) (a K))
          (by rw [Real.norm_eq_abs])
  have hdiff_lim := h_upper_lim.sub h_lower_lim
  refine hdiff_lim.congr' ?_
  have hab : ∀ᶠ K in atTop, a K ≤ b K := by
    filter_upwards [ha.eventually (gt_mem_nhds (by norm_num : (-3 : ℝ) < 0)),
      hb.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 3))] with K ha0 hb0
    exact ha0.le.trans hb0.le
  filter_upwards [eventually_ge_atTop (1 : ℕ), hab] with K hK hab_K
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hσ_pos : 0 < √((K : ℝ) * (q : ℝ) * (1 - (q : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos hK_pos hq0) (sub_pos.mpr hq1))
  have hZ_aem : AEMeasurable (Z K) (P K) :=
    ((Measurable.of_discrete.comp_aemeasurable (hLambda K).aemeasurable).sub_const _).div_const _
  have hZ_law : HasLaw (Z K) ((P K).map (Z K)) (P K) := hasLaw_map hZ_aem
  have hset_eq : {ω | lambdaMin K Ptx xTilde ≤ (Lambda K ω : ℝ) ∧
      (Lambda K ω : ℝ) ≤ lambdaMax K Ptx xTilde} =
      {ω | a K ≤ Z K ω ∧ Z K ω ≤ b K} := by
    ext ω; simp only [Set.mem_ofPred_eq, Z, a, b]
    rw [div_le_div_iff_of_pos_right hσ_pos, div_le_div_iff_of_pos_right hσ_pos]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hset_eq, hZ_law.measureReal_eq (p := fun x ↦ a K ≤ x ∧ x ≤ b K) measurableSet_Icc,
    hZ_law.measureReal_eq (p := fun x ↦ x ≤ b K) measurableSet_Iic,
    hZ_law.measureReal_eq (p := fun x ↦ x < a K) measurableSet_Iio]
  have hIic : {x : ℝ | x ≤ b K} = Set.Iic (b K) := rfl
  have hIio : {x : ℝ | x < a K} = Set.Iio (a K) := rfl
  have hsdiff : {x : ℝ | a K ≤ x ∧ x ≤ b K} = Set.Iic (b K) \ Set.Iio (a K) := by
    ext x; simp [and_comm]
  rw [hIic, hIio, hsdiff,
    measureReal_sdiff (fun _ hx ↦ (lt_of_lt_of_le hx hab_K).le) measurableSet_Iio]

/-- Complete asymptotic characterization of `selectedDeviceCount` under random aggregate
beamforming: finite-`K` expectation, standardized CLT to `gaussianReal 0 1`, uniform CDF
convergence, asymptotic symmetry around `K q`, and concentration in `[lambdaMin, lambdaMax]`. -/
theorem selectedDeviceCount_asymptotics {N : ℕ → ℕ}
    {Ω : ℕ → Type*} [∀ K, MeasurableSpace (Ω K)]
    {P : (K : ℕ) → Measure (Ω K)} [∀ K, IsProbabilityMeasure (P K)]
    {Ptx σSq mseBar : ℝ} (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    {m : (K : ℕ) → Ω K → EuclideanSpace ℂ (Fin (N K))}
    (hm_norm : ∀ K, ∀ᵐ ω ∂P K, ‖m K ω‖ = 1) (hm_meas : ∀ K, AEMeasurable (m K) (P K))
    {h : (K : ℕ) → Fin K → Ω K → EuclideanSpace ℂ (Fin (N K))}
    (hindep_h : ∀ K, iIndepFun (h K) (P K))
    (hlaw_h : ∀ K (k : Fin K), HasLaw (h K k) (complexGaussianEuclideanMeasure (N K) 1) (P K))
    (hindep_mh : ∀ K, IndepFun (m K) (fun ω k ↦ h K k ω) (P K))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let xTilde := mseBar / σSq
    let q := selectedProb Ptx xTilde
    let Lambda : (K : ℕ) → Ω K → ℕ :=
      fun K ω ↦ selectedDeviceCount (fun k ↦ h K k ω) Ptx σSq mseBar (m K ω)
    (∀ K, ∫ ω, (Lambda K ω : ℝ) ∂P K = (K : ℝ) * q) ∧
    TendstoInDistribution
      (fun K ω ↦ ((Lambda K ω : ℝ) - (K : ℝ) * q) / √((K : ℝ) * q * (1 - q)))
      atTop Z P P' ∧
    Tendsto (fun K ↦ sSup (Set.range fun t : ℝ ↦
        |(P K).real {ω | ((Lambda K ω : ℝ) - (K : ℝ) * q) / √((K : ℝ) * q * (1 - q)) ≤ t} -
          cdf (gaussianReal 0 1) t|))
      atTop (𝓝 0) ∧
    (∀ t : ℝ, Tendsto (fun K ↦
        |(P K).real {ω | (Lambda K ω : ℝ) ≤ (K : ℝ) * q + t * √((K : ℝ) * q * (1 - q))} -
          (1 - (P K).real {ω | (Lambda K ω : ℝ) < (K : ℝ) * q - t * √((K : ℝ) * q * (1 - q))})|)
      atTop (𝓝 0)) ∧
    Tendsto (fun K ↦ (P K).real {ω | lambdaMin K Ptx xTilde ≤ (Lambda K ω : ℝ) ∧
        (Lambda K ω : ℝ) ≤ lambdaMax K Ptx xTilde})
      atTop (𝓝 (cdf (gaussianReal 0 1) 3 - cdf (gaussianReal 0 1) (-3))) := by
  intro xTilde q Lambda
  have hx : 0 < xTilde := div_pos hmse hσ
  have hlaw : ∀ K, HasLaw (Lambda K) (binomial K (selectedProbUnit hPtx hx)) (P K) := fun K ↦
    hasLaw_selectedDeviceCount hPtx hσ hmse (hm_norm K) (hm_meas K)
      (hindep_h K) (hlaw_h K) (hindep_mh K)
  have hq0 : 0 < (selectedProbUnit hPtx hx : ℝ) := selectedProbUnit_pos hPtx hx
  have hq1 : (selectedProbUnit hPtx hx : ℝ) < 1 := selectedProbUnit_lt_one hPtx hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K
    exact integral_selectedDeviceCount hPtx hσ hmse (hm_norm K) (hm_meas K)
      (hindep_h K) (hlaw_h K) (hindep_mh K)
  · exact tendstoInDistribution_binomial_standardized hq0 hq1 hlaw hZ
  · exact tendsto_sSup_abs_cdf_binomial_sub hq0 hq1 hlaw
  · exact tendsto_asymptotic_symmetry_binomial hq0 hq1 hlaw
  · exact tendsto_measureReal_lambdaMin_le_le_lambdaMax hPtx hx hlaw

/-- Strict monotonicity of the expected selected device count `u ↦ K / exp ((Ptx * u)⁻¹)` on
`(0, ∞)` when `0 < K` and `0 < Ptx`. -/
theorem selectedCountThreshold_strictMonoOn {K : ℕ} (hK : 0 < K) {Ptx : ℝ} (hPtx : 0 < Ptx) :
    StrictMonoOn (fun u : ℝ ↦ (K : ℝ) / Real.exp ((Ptx * u)⁻¹)) (Set.Ioi 0) := by
  intro u hu v hv huv
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hu_pos : 0 < u := hu
  have hinv : (Ptx * v)⁻¹ < (Ptx * u)⁻¹ :=
    inv_strictAnti₀ (mul_pos hPtx hu_pos) (mul_lt_mul_of_pos_left huv hPtx)
  exact div_lt_div_of_pos_left hK_pos (Real.exp_pos _) (Real.exp_lt_exp.mpr hinv)

/-- Below-threshold shift monotonicity: if `0 < x'` and `x' < xTilde - 3 * σ`, then
`K / exp ((Ptx * x')⁻¹) < lambdaMin K Ptx xTilde` (so more devices can be selected) and
`x' + 3 * σ < xTilde`. -/
theorem threshold_shift_below {K : ℕ} (hK : 0 < K) {Ptx xTilde x' : ℝ}
    (hPtx : 0 < Ptx) (hx' : 0 < x')
    (hlt : x' < xTilde - 3 * threAsymptoticStd K Ptx xTilde) :
    (K : ℝ) / Real.exp ((Ptx * x')⁻¹) < lambdaMin K Ptx xTilde ∧
      (⌊(K : ℝ) / Real.exp ((Ptx * x')⁻¹)⌋₊ : ℝ) < lambdaMin K Ptx xTilde ∧
      x' + 3 * threAsymptoticStd K Ptx xTilde < xTilde := by
  have hpos : 0 < xTilde - 3 * threAsymptoticStd K Ptx xTilde := hx'.trans hlt
  have hmono := selectedCountThreshold_strictMonoOn hK hPtx hx' hpos hlt
  have hfloor : (⌊(K : ℝ) / Real.exp ((Ptx * x')⁻¹)⌋₊ : ℝ) ≤ (K : ℝ) / Real.exp ((Ptx * x')⁻¹) :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg K) (Real.exp_pos _).le)
  exact ⟨hmono, hfloor.trans_lt hmono, by linarith⟩

/-- Above-threshold shift monotonicity: if `0 < xTilde` and `xTilde + 3 * σ < x'`, then
`lambdaMax K Ptx xTilde < K / exp ((Ptx * x')⁻¹)` and `xTilde < x' - 3 * σ`. -/
theorem threshold_shift_above {K : ℕ} (hK : 0 < K) {Ptx xTilde x' : ℝ}
    (hPtx : 0 < Ptx) (hx : 0 < xTilde)
    (hlt : xTilde + 3 * threAsymptoticStd K Ptx xTilde < x') :
    lambdaMax K Ptx xTilde < (K : ℝ) / Real.exp ((Ptx * x')⁻¹) ∧
      xTilde < x' - 3 * threAsymptoticStd K Ptx xTilde := by
  have hσ_nonneg : 0 ≤ threAsymptoticStd K Ptx xTilde := threAsymptoticStd_nonneg K Ptx xTilde
  have hpos_left : 0 < xTilde + 3 * threAsymptoticStd K Ptx xTilde := by linarith
  have hpos_right : 0 < x' := hpos_left.trans hlt
  exact ⟨selectedCountThreshold_strictMonoOn hK hPtx hpos_left hpos_right hlt, by linarith⟩

/-- Converse threshold violation for integer device counts `1 ≤ S < K`: if
`lambdaMax K Ptx xTilde < S`, then the inverse-channel quantile at `q' = S / K` satisfies
`xTilde + 3 * σ < invChannelQuantile Ptx (S / K)` and
`xTilde < invChannelQuantile Ptx (S / K) - 3 * σ`. -/
theorem threshold_shift_above_quantile {K S : ℕ} (hS1 : 1 ≤ S) (hSK : S < K)
    {Ptx xTilde : ℝ} (hPtx : 0 < Ptx) (hx : 0 < xTilde)
    (hlt : lambdaMax K Ptx xTilde < (S : ℝ)) :
    xTilde + 3 * threAsymptoticStd K Ptx xTilde < invChannelQuantile Ptx ((S : ℝ) / K) ∧
      xTilde < invChannelQuantile Ptx ((S : ℝ) / K) - 3 * threAsymptoticStd K Ptx xTilde := by
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast lt_trans hS1 hSK
  have hS_pos : 0 < (S : ℝ) := by exact_mod_cast hS1
  have hq0 : 0 < (S : ℝ) / K := div_pos hS_pos hK_pos
  have hq1 : (S : ℝ) / K < 1 := (div_lt_one hK_pos).mpr (by exact_mod_cast hSK)
  let x' := invChannelQuantile Ptx ((S : ℝ) / K)
  have hx'_pos : 0 < x' := by
    have hlog : Real.log ((S : ℝ) / K) < 0 := Real.log_neg hq0 hq1
    dsimp [x']; rw [invChannelQuantile_def, neg_pos, inv_lt_zero]
    exact mul_neg_of_pos_of_neg hPtx hlog
  have hS_eq : (S : ℝ) = (K : ℝ) / Real.exp ((Ptx * x')⁻¹) := by
    have hlog_ne : Real.log ((S : ℝ) / K) ≠ 0 := (Real.log_neg hq0 hq1).ne
    have hexp : (Ptx * x')⁻¹ = -Real.log ((S : ℝ) / K) := by
      dsimp [x']; rw [invChannelQuantile_def]; field_simp [hPtx.ne', hlog_ne]
    rw [hexp, Real.exp_neg, Real.exp_log hq0, div_inv_eq_mul, mul_div_cancel₀ _ hK_pos.ne']
  rw [hS_eq] at hlt
  have hσ_nonneg : 0 ≤ threAsymptoticStd K Ptx xTilde := threAsymptoticStd_nonneg K Ptx xTilde
  have hpos_left : 0 < xTilde + 3 * threAsymptoticStd K Ptx xTilde := by linarith
  have hgt : xTilde + 3 * threAsymptoticStd K Ptx xTilde < x' := by
    by_contra! hle
    have hle_val : (K : ℝ) / Real.exp ((Ptx * x')⁻¹) ≤ lambdaMax K Ptx xTilde := by
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq, lambdaMax_def]
      · exact (selectedCountThreshold_strictMonoOn (lt_trans hS1 hSK) hPtx
          hx'_pos hpos_left hlt').le
    exact not_lt_of_ge hle_val hlt
  exact ⟨hgt, by linarith⟩

end Papers.arxiv_2403_18946

end
