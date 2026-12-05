module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. S. Abril-Bermúdez, C. J. Quimbay, J. E.
   Trinidad-Segovia, M. A Sánchez-Granero, "Path Integral for Multiplicative Noise: Generalized
   Fokker-Planck Equation and Entropy Production Rate in Stochastic Processes With Threshold",
   arXiv:2410.01387 (v1), https://arxiv.org/abs/2410.01387. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Differential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2410_01387.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2410_01387.ThresholdProcesses
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Rényi and Shannon Entropy of Thresholded BM and GBM (`arXiv:2410.01387v1`)

This module formalizes Section 5.2 (`Eq. Entropy Production 16`–`18`, `apssamp.tex:550-576`) and
Appendix D (`Eq. Shannon Entropy 1`, `apssamp.tex:768-783`) of `arXiv:2410.01387v1` under standard
Lean axioms:

- **General Rényi-to-Shannon limit**: equivalence of the power-integral and expectation forms of
  `Eq. Entropy Production 16` (`integral_rpow_eq_integral_rpow_sub_one_mul`) and the gauged
  $s \to 1$ convergence to differential Shannon entropy (`tendsto_renyiEntropyWithGauge_one` and
  `tendsto_renyiEntropyWithGauge_one_of_gauge_zero`).
- **Closed-form Rényi entropies**: $L^q$-integrability, exact power integrals, and closed-form
  Rényi entropy formulas (`Eq. Entropy Production 17`–`18`) for restricted Brownian motion (`BM`)
  and restricted geometric Brownian motion (`GBM`).
- **Closed-form Shannon entropies & limits**: integrability of $\Psi \ln \Psi$, exact Shannon
  differential entropies via Gaussian tail moments, $q \to 1$ convergence of both the closed-form
  Rényi formulas and `renyiEntropyWithGauge`, and threshold-free limits ($x_V \to -\infty$ for
  `BM`, $x_V \to 0^+$ for `GBM`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2410_01387

/-! ### 1. General Rényi-to-Shannon Limit (Section 5.2 & Appendix D) -/

/-- Pointwise and integral identity linking $\int f(x)^s\,dx$ and $\int f(x)^{s-1} f(x)\,dx$
for nonnegative `f` and `0 < s`. -/
theorem integral_rpow_eq_integral_rpow_sub_one_mul
    {f : ℝ → ℝ} {s : ℝ} (hf : ∀ x, 0 ≤ f x) (hs : 0 < s) :
    ∫ x : ℝ, (f x) ^ s = ∫ x : ℝ, (f x) ^ (s - 1) * f x := by
  congr 1; funext x
  rcases (hf x).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hs.ne', mul_zero]
  · conv_lhs => rw [← sub_add_cancel s 1, Real.rpow_add hpos, Real.rpow_one]

/-- Away from `s = 1`, `renyiEntropyWithGauge` in the expectation form
$b_s + \frac{a_s}{1 - s} \ln \int f(x)^{s-1} f(x)\,dx$ for nonnegative `f` and `0 < s`. -/
theorem renyiEntropyWithGauge_eq_expectation_of_ne_one
    (a b : ℝ → ℝ) {f : ℝ → ℝ} {s : ℝ} (hf : ∀ x, 0 ≤ f x) (hs : 0 < s) (hs1 : s ≠ 1) :
    renyiEntropyWithGauge a b s f =
      b s + a s / (1 - s) * Real.log (∫ x : ℝ, (f x) ^ (s - 1) * f x) := by
  rw [renyiEntropyWithGauge_apply, InformationTheory.renyiDiffEntropy_of_ne_one hs1,
    integral_rpow_eq_integral_rpow_sub_one_mul hf hs]
  ring

/-- Evaluation of `renyiEntropyWithGauge` at `s = 1`. -/
theorem renyiEntropyWithGauge_one (a b : ℝ → ℝ) (f : ℝ → ℝ) :
    renyiEntropyWithGauge a b 1 f = b 1 + a 1 * InformationTheory.shannonDiffEntropy f := by
  rw [renyiEntropyWithGauge_apply, InformationTheory.renyiDiffEntropy_one]

/-- When `a 1 = 1` and `b 1 = 0`, `renyiEntropyWithGauge` at `s = 1` equals the Shannon
differential entropy. -/
theorem renyiEntropyWithGauge_one_of_gauge_zero
    {a b : ℝ → ℝ} (ha1 : a 1 = 1) (hb1 : b 1 = 0) (f : ℝ → ℝ) :
    renyiEntropyWithGauge a b 1 f = InformationTheory.shannonDiffEntropy f := by
  rw [renyiEntropyWithGauge_one, ha1, hb1, zero_add, one_mul]

/-- General Rényi-to-Shannon convergence as $s \to 1$ ($s \neq 1$) with continuous amplitude
`a` satisfying `a 1 = 1` and continuous gauge `b`. -/
theorem tendsto_renyiEntropyWithGauge_one
    {f a b : ℝ → ℝ} (h1 : ∫ x, f x = 1)
    (hderiv : HasDerivAt (fun s : ℝ ↦ ∫ x, (f x) ^ s) (∫ x, f x * Real.log (f x)) 1)
    (ha : ContinuousAt a 1) (ha1 : a 1 = 1) (hb : ContinuousAt b 1) :
    Filter.Tendsto (fun s ↦ renyiEntropyWithGauge a b s f) (𝓝[≠] 1)
      (𝓝 (b 1 + InformationTheory.shannonDiffEntropy f)) := by
  have hH := InformationTheory.tendsto_renyiDiffEntropy_one h1 hderiv
  have ha' : Filter.Tendsto a (𝓝[≠] 1) (𝓝 (a 1)) := ha.tendsto.mono_left nhdsWithin_le_nhds
  have hb' : Filter.Tendsto b (𝓝[≠] 1) (𝓝 (b 1)) := hb.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := hb'.add (ha'.mul hH)
  rw [ha1, one_mul] at hlim
  exact hlim.congr fun s ↦ by rw [renyiEntropyWithGauge_apply]

/-- Specialized Rényi-to-Shannon limit when `b 1 = 0`, matching the standard differential
Shannon entropy. -/
theorem tendsto_renyiEntropyWithGauge_one_of_gauge_zero
    {f a b : ℝ → ℝ} (h1 : ∫ x, f x = 1)
    (hderiv : HasDerivAt (fun s : ℝ ↦ ∫ x, (f x) ^ s) (∫ x, f x * Real.log (f x)) 1)
    (ha : ContinuousAt a 1) (ha1 : a 1 = 1) (hb : ContinuousAt b 1) (hb1 : b 1 = 0) :
    Filter.Tendsto (fun s ↦ renyiEntropyWithGauge a b s f) (𝓝[≠] 1)
      (𝓝 (InformationTheory.shannonDiffEntropy f)) := by
  simpa only [hb1, zero_add] using tendsto_renyiEntropyWithGauge_one h1 hderiv ha ha1 hb

/-! ### 2. Private Gaussian Tail Moment, Algebra & Change-of-Variables Helpers -/

private lemma integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun v : ℝ ↦ v * ProbabilityTheory.gaussianPDFReal 0 1 v) volume := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
  exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp hid).congr
    (ae_of_all _ fun v ↦ by simp [smul_eq_mul, mul_comm])

private lemma integrable_sq_mul_gaussianPDFReal_zero_one :
    Integrable (fun v : ℝ ↦ v ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 v) volume := by
  have hsq : Integrable (fun v : ℝ ↦ v ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp hsq).congr
    (ae_of_all _ fun v ↦ by simp [smul_eq_mul, mul_comm])

private lemma continuous_gaussianPDFReal_zero_one :
    Continuous (ProbabilityTheory.gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.mpr fun v ↦
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 v).continuousAt

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Filter.Tendsto (ProbabilityTheory.gaussianPDFReal 0 1) Filter.atTop (𝓝 0) := by
  have hmul : Filter.Tendsto (fun v : ℝ ↦ v * ProbabilityTheory.gaussianPDFReal 0 1 v)
      Filter.atTop (𝓝 0) :=
    TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atTop_le_cocompact
  refine squeeze_zero' (Eventually.of_forall fun v ↦ gaussianPDFReal_nonneg 0 1 v) ?_ hmul
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
  calc
    gaussianPDFReal 0 1 v = 1 * gaussianPDFReal 0 1 v := (one_mul _).symm
    _ ≤ v * gaussianPDFReal 0 1 v :=
      mul_le_mul_of_nonneg_right hv (gaussianPDFReal_nonneg 0 1 v)

private lemma tendsto_gaussianPDFReal_zero_one_atBot :
    Filter.Tendsto (ProbabilityTheory.gaussianPDFReal 0 1) Filter.atBot (𝓝 0) := by
  have hmul : Filter.Tendsto (fun v : ℝ ↦ -(v * ProbabilityTheory.gaussianPDFReal 0 1 v))
      Filter.atBot (𝓝 0) := by
    simpa only [neg_zero] using
      (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
        atBot_le_cocompact).neg
  refine squeeze_zero' (Eventually.of_forall fun v ↦ gaussianPDFReal_nonneg 0 1 v) ?_ hmul
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with v hv
  calc
    gaussianPDFReal 0 1 v = 1 * gaussianPDFReal 0 1 v := (one_mul _).symm
    _ ≤ (-v) * gaussianPDFReal 0 1 v :=
      mul_le_mul_of_nonneg_right (by linarith) (gaussianPDFReal_nonneg 0 1 v)
    _ = -(v * gaussianPDFReal 0 1 v) := by ring

private lemma integral_Ici_gaussianPDFReal_zero_one (u : ℝ) :
    ∫ v in Set.Ici u, ProbabilityTheory.gaussianPDFReal 0 1 v =
      ProbabilityTheory.gaussianQ u := by
  rw [integral_Ici_eq_integral_Ioi, ← ProbabilityTheory.gaussianQ_eq_integral_gaussianPDFReal]

private lemma integral_Ici_mul_gaussianPDFReal_zero_one (u : ℝ) :
    ∫ v in Set.Ici u, v * ProbabilityTheory.gaussianPDFReal 0 1 v =
      ProbabilityTheory.gaussianPDFReal 0 1 u := by
  rw [integral_Ici_eq_integral_Ioi]
  let G : ℝ → ℝ := fun v ↦ -ProbabilityTheory.gaussianPDFReal 0 1 v
  have hG : ∀ v : ℝ, HasDerivAt G (v * ProbabilityTheory.gaussianPDFReal 0 1 v) v := fun v ↦ by
    refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 v).neg.congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one]; ring
  have hcont : Continuous (fun v : ℝ ↦ v * ProbabilityTheory.gaussianPDFReal 0 1 v) :=
    continuous_id.mul continuous_gaussianPDFReal_zero_one
  have hlim1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi u
    integrable_mul_gaussianPDFReal_zero_one.integrableOn tendsto_id
  have hlim2 : Filter.Tendsto (fun R : ℝ ↦ G R - G u) Filter.atTop (𝓝 (0 - G u)) := by
    simpa only [neg_zero] using tendsto_gaussianPDFReal_zero_one_atTop.neg.sub_const (G u)
  have heq := tendsto_nhds_unique hlim1 (hlim2.congr fun R ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hG v)
      (hcont.intervalIntegrable u R)).symm)
  dsimp only [G] at heq; linarith

private lemma integral_Ici_sq_mul_gaussianPDFReal_zero_one (u : ℝ) :
    ∫ v in Set.Ici u, v ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 v =
      ProbabilityTheory.gaussianQ u + u * ProbabilityTheory.gaussianPDFReal 0 1 u := by
  rw [integral_Ici_eq_integral_Ioi]
  let G : ℝ → ℝ := fun v ↦
    -ProbabilityTheory.gaussianQ v - v * ProbabilityTheory.gaussianPDFReal 0 1 v
  have hG : ∀ v : ℝ,
      HasDerivAt G (v ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 v) v := fun v ↦ by
    have hd1 := (ProbabilityTheory.hasDerivAt_gaussianQ v).neg
    have hd2 := (hasDerivAt_id v).fun_mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 v)
    refine (hd1.sub hd2).congr_deriv ?_
    simp only [id_eq, sub_zero, NNReal.coe_one, div_one, one_mul]; ring
  have hcont : Continuous (fun v : ℝ ↦ v ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 v) :=
    (continuous_pow 2).mul continuous_gaussianPDFReal_zero_one
  have hmul : Filter.Tendsto (fun v : ℝ ↦ v * ProbabilityTheory.gaussianPDFReal 0 1 v)
      Filter.atTop (𝓝 0) :=
    TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atTop_le_cocompact
  have hGlim : Filter.Tendsto G Filter.atTop (𝓝 0) := by
    simpa only [neg_zero, sub_zero] using ProbabilityTheory.tendsto_gaussianQ_atTop.neg.sub hmul
  have heq := tendsto_nhds_unique
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi u
      integrable_sq_mul_gaussianPDFReal_zero_one.integrableOn tendsto_id)
    ((hGlim.sub_const (G u)).congr fun R ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hG v)
        (hcont.intervalIntegrable u R)).symm)
  dsimp only [G] at heq; linarith

private lemma ici_changeOfVars_aux
    {φ φ' f g : ℝ → ℝ} {u xV : ℝ}
    (hderiv : ∀ v ∈ Set.Ici u, HasDerivWithinAt φ (φ' v) (Set.Ici u) v)
    (hinj : InjOn φ (Set.Ici u)) (himg : φ '' Set.Ici u = Set.Ici xV)
    (hvanish : ∀ x, x < xV → f x = 0)
    (heq : ∀ v ∈ Set.Ici u, |φ' v| * f (φ v) = g v)
    (hg : Integrable g volume) :
    Integrable f volume ∧ ∫ x : ℝ, f x = ∫ v in Set.Ici u, g v := by
  have hint_pull : IntegrableOn (fun v ↦ |φ' v| • f (φ v)) (Set.Ici u) volume :=
    hg.integrableOn.congr_fun
      (fun v hv ↦ by simpa only [smul_eq_mul] using (heq v hv).symm) measurableSet_Ici
  have hint_on : IntegrableOn f (Set.Ici xV) volume := by
    rw [← himg]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici hderiv hinj
      f).mpr hint_pull
  have hind : (Set.Ici xV).indicator f = f := by
    ext x
    by_cases hx : xV ≤ x
    · simp [Set.mem_Ici.mpr hx]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hx), hvanish x (not_le.mp hx)]
  refine ⟨hind ▸ (integrable_indicator_iff measurableSet_Ici).mpr hint_on, ?_⟩
  rw [← hind, integral_indicator measurableSet_Ici, ← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hderiv hinj f]
  refine setIntegral_congr_fun measurableSet_Ici fun v hv ↦ ?_
  simpa only [smul_eq_mul] using heq v hv

private lemma affine_Ici_image {a s xV : ℝ} (hs : 0 < s) :
    (fun w ↦ a + s * w) '' Set.Ici ((xV - a) / s) = Set.Ici xV := by
  ext x
  simp only [Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hle := mul_le_mul_of_nonneg_left hw hs.le
    rw [mul_div_cancel₀ _ hs.ne'] at hle; linarith
  · intro hx
    refine ⟨(x - a) / s, (div_le_div_iff_of_pos_right hs).mpr (by linarith), ?_⟩
    rw [mul_div_cancel₀ _ hs.ne']; ring

private lemma exp_affine_Ici_image {x₀ B s xV : ℝ} (hx₀ : 0 < x₀) (hxV : 0 < xV) (hs : 0 < s) :
    (fun v ↦ x₀ * Real.exp (B + s * v)) '' Set.Ici ((Real.log xV - Real.log x₀ - B) / s) =
      Set.Ici xV := by
  let φ : ℝ → ℝ := fun v ↦ x₀ * Real.exp (B + s * v)
  have hmono : StrictMono φ := fun v₁ v₂ hv ↦
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [mul_lt_mul_of_pos_left hv hs])) hx₀
  have hbase : φ ((Real.log xV - Real.log x₀ - B) / s) = xV := by
    dsimp only [φ]
    rw [mul_div_cancel₀ _ hs.ne',
      show B + (Real.log xV - Real.log x₀ - B) = Real.log xV - Real.log x₀ by ring,
      Real.exp_sub, Real.exp_log hxV, Real.exp_log hx₀, mul_div_cancel₀ _ hx₀.ne']
  ext x
  simp only [Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨v, hv, rfl⟩; rw [← hbase]; exact hmono.monotone hv
  · intro hx
    have hfv : φ ((Real.log x - Real.log x₀ - B) / s) = x := by
      dsimp only [φ]
      rw [mul_div_cancel₀ _ hs.ne',
        show B + (Real.log x - Real.log x₀ - B) = Real.log x - Real.log x₀ by ring,
        Real.exp_sub, Real.exp_log (hxV.trans_le hx), Real.exp_log hx₀,
        mul_div_cancel₀ _ hx₀.ne']
    refine ⟨_, ?_, hfv⟩
    rw [← hmono.le_iff_le, hbase, hfv]; exact hx

private lemma sqrt_two_pi_mul_sq {c τ : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (2 * Real.pi * c ^ 2 * τ) = Real.sqrt (2 * Real.pi) * (c * Real.sqrt τ) := by
  rw [show 2 * Real.pi * c ^ 2 * τ = (2 * Real.pi) * (c ^ 2 * τ) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma mul_div_rpow_eq {a b q : ℝ} (ha : 0 < a) :
    a * b / a ^ q = a ^ (1 - q) * b := by
  rw [mul_div_right_comm, Real.rpow_sub ha, Real.rpow_one]

private lemma inv_rpow_eq_one_sub_mul_inv {a q : ℝ} (ha : 0 < a) :
    a⁻¹ ^ q = a ^ (1 - q) * a⁻¹ := by
  rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_neg_one, ← Real.rpow_add ha]
  congr 1; ring

/-! ### 3. Closed-Form Rényi Entropy of Restricted BM (`Eq. Entropy Production 17`) -/

private lemma bm_rpow_aux {x₀ t₀ μ₀ σ₀ xV t q : ℝ}
    (hσ : 0 < σ₀) (ht : t₀ < t) (hq : 0 < q) :
    Integrable (fun x ↦ (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t) ^ q) volume ∧
      ∫ x : ℝ, (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t) ^ q =
        Real.sqrt (2 * Real.pi * σ₀ ^ 2 * (t - t₀)) ^ (1 - q) * (Real.sqrt q)⁻¹ *
          (bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t * Real.sqrt (q / (t - t₀))) /
            bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) ^ q) := by
  let τ := t - t₀
  let φ' : ℝ := σ₀ * Real.sqrt (τ / q)
  let φ : ℝ → ℝ := fun w ↦ x₀ + μ₀ * τ + φ' * w
  let zV := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t
  let a := zV * Real.sqrt (q / τ)
  have hτ : 0 < τ := sub_pos.mpr ht
  have hs_pos : 0 < φ' := mul_pos hσ (Real.sqrt_pos.mpr (div_pos hτ hq))
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hst_pos : 0 < σ₀ * Real.sqrt τ := mul_pos hσ (Real.sqrt_pos.mpr hτ)
  have hsurv_pos : 0 < bmSurvival (zV / Real.sqrt τ) := by
    rw [bmSurvival_def]; exact ProbabilityTheory.gaussianQ_pos _
  have himg : φ '' Set.Ici a = Set.Ici xV := by
    have h0 := affine_Ici_image (a := x₀ + μ₀ * τ) (xV := xV) hs_pos
    refine (congrArg (fun u ↦ φ '' Set.Ici u) ?_).trans h0
    dsimp only [a, zV, φ']
    rw [bmRescaledZ_def, Real.sqrt_div hq.le, Real.sqrt_div hτ.le]
    dsimp only [τ]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne', (Real.sqrt_pos.mpr hq).ne']
    ring
  let C := Real.sqrt (2 * Real.pi * σ₀ ^ 2 * τ) ^ (1 - q) * (Real.sqrt q)⁻¹ /
    bmSurvival (zV / Real.sqrt τ) ^ q
  have hpt : ∀ w ∈ Set.Ici a, |φ'| * (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV (φ w) t) ^ q =
      C * ProbabilityTheory.gaussianPDFReal 0 1 w := fun w hw ↦ by
    have hxV : xV ≤ φ w := Set.mem_Ici.mp (himg ▸ ⟨w, hw, rfl⟩)
    have harg : bmRescaledZ x₀ t₀ μ₀ σ₀ (φ w) t / Real.sqrt τ = w / Real.sqrt q := by
      dsimp only [φ, φ']; rw [bmRescaledZ_def, Real.sqrt_div hτ.le]
      field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne', (Real.sqrt_pos.mpr hq).ne']; ring
    rw [abs_of_pos hs_pos, thresholdBMPDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hxV h), harg,
      Real.div_rpow (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)
        (mul_pos hst_pos hsurv_pos).le,
      Real.mul_rpow hst_pos.le hsurv_pos.le,
      TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
      Real.mul_rpow (inv_nonneg.mpr h2pi_pos.le) (Real.exp_pos _).le, ← Real.exp_mul,
      show -((w / Real.sqrt q) ^ 2 / 2) * q = -(w ^ 2 / 2) by
        rw [div_pow, Real.sq_sqrt hq.le]; field_simp [hq.ne']]
    have hrpow_st : φ' / (σ₀ * Real.sqrt τ) ^ q =
        (σ₀ * Real.sqrt τ) ^ (1 - q) * (Real.sqrt q)⁻¹ := by
      dsimp only [φ']; rw [Real.sqrt_div hτ.le,
        show σ₀ * (Real.sqrt τ / Real.sqrt q) = (σ₀ * Real.sqrt τ) * (Real.sqrt q)⁻¹ by ring]
      exact mul_div_rpow_eq hst_pos
    dsimp only [C]
    rw [sqrt_two_pi_mul_sq hσ.le, Real.mul_rpow h2pi_pos.le hst_pos.le]
    calc
      φ' * ((Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-(w ^ 2 / 2)) /
          ((σ₀ * Real.sqrt τ) ^ q * bmSurvival (zV / Real.sqrt τ) ^ q))
        = (φ' / (σ₀ * Real.sqrt τ) ^ q) * (Real.sqrt (2 * Real.pi))⁻¹ ^ q *
            Real.exp (-(w ^ 2 / 2)) / bmSurvival (zV / Real.sqrt τ) ^ q := by ring
      _ = ((σ₀ * Real.sqrt τ) ^ (1 - q) * (Real.sqrt q)⁻¹) *
            (Real.sqrt (2 * Real.pi) ^ (1 - q) * (Real.sqrt (2 * Real.pi))⁻¹) *
            Real.exp (-(w ^ 2 / 2)) / bmSurvival (zV / Real.sqrt τ) ^ q := by
          rw [hrpow_st, inv_rpow_eq_one_sub_mul_inv h2pi_pos]
      _ = _ := by ring
  obtain ⟨hint, heq⟩ := ici_changeOfVars_aux (φ := φ) (φ' := fun _ ↦ φ') (u := a) (xV := xV)
    (f := fun x ↦ (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t) ^ q)
    (g := fun w ↦ C * ProbabilityTheory.gaussianPDFReal 0 1 w)
    (fun w _ ↦ ((((hasDerivAt_id w).const_mul φ').congr_deriv (mul_one φ')).const_add
      (x₀ + μ₀ * τ)).hasDerivWithinAt)
    (fun w₁ _ w₂ _ h ↦ mul_left_cancel₀ hs_pos.ne' (by dsimp only [φ] at h; linarith))
    himg (fun x hx ↦ by rw [thresholdBMPDF_vanish_of_lt hx, Real.zero_rpow hq.ne']) hpt
    ((integrable_gaussianPDFReal 0 1).const_mul C)
  refine ⟨hint, ?_⟩
  rw [heq, integral_const_mul, integral_Ici_gaussianPDFReal_zero_one, ← bmSurvival_def]
  dsimp only [C]; ring

/-- Integrability of $x \mapsto (\Psi_{BM}(x, t))^q$ for `σ₀ > 0`, `t₀ < t`, and `q > 0`. -/
theorem integrable_rpow_thresholdBMPDF
    {x₀ t₀ μ₀ σ₀ xV t q : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) (hq : 0 < q) :
    Integrable (fun x ↦ (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t) ^ q) volume :=
  (bm_rpow_aux hσ ht hq).1

/-- Exact power integral $\int_{-\infty}^\infty (\Psi_{BM}(x, t))^q\,dx$ for `σ₀ > 0`,
`t₀ < t`, and `q > 0`. -/
theorem integral_rpow_thresholdBMPDF
    {x₀ t₀ μ₀ σ₀ xV t q : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) (hq : 0 < q) :
    ∫ x : ℝ, (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t) ^ q =
      Real.sqrt (2 * Real.pi * σ₀ ^ 2 * (t - t₀)) ^ (1 - q) * (Real.sqrt q)⁻¹ *
        (bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t * Real.sqrt (q / (t - t₀))) /
          bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) ^ q) :=
  (bm_rpow_aux hσ ht hq).2

/-- Closed-form Rényi entropy of restricted Brownian motion (`Eq. Entropy Production 17`)
for `σ₀ > 0`, `t₀ < t`, `q > 0`, and `q ≠ 1`. -/
theorem renyiEntropyWithGauge_thresholdBMPDF
    (a b : ℝ → ℝ) {q x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (hσ : 0 < σ₀) (ht : t₀ < t) (hq : 0 < q) (hq1 : q ≠ 1) :
    renyiEntropyWithGauge a b q (fun x ↦ thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t) =
      bmRenyiEntropyFormula a b q x₀ t₀ μ₀ σ₀ xV t := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * σ₀ ^ 2 * (t - t₀)) := by positivity
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hs1_pos : 0 < bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t * Real.sqrt (q / (t - t₀))) := by
    rw [bmSurvival_def]; exact ProbabilityTheory.gaussianQ_pos _
  have hs2_pos : 0 < bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) := by
    rw [bmSurvival_def]; exact ProbabilityTheory.gaussianQ_pos _
  rw [renyiEntropyWithGauge_apply, InformationTheory.renyiDiffEntropy_of_ne_one hq1,
    integral_rpow_thresholdBMPDF hσ ht hq,
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos hsq_pos _) (inv_pos.mpr hsqq_pos)).ne'
      (div_pos hs1_pos (Real.rpow_pos_of_pos hs2_pos _)).ne',
    Real.log_mul (Real.rpow_pos_of_pos hsq_pos _).ne' (inv_pos.mpr hsqq_pos).ne',
    Real.log_div hs1_pos.ne' (Real.rpow_pos_of_pos hs2_pos _).ne',
    Real.log_rpow hsq_pos, Real.log_inv,
    show Real.sqrt q = q ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow q,
    Real.log_rpow hq, Real.log_rpow hs2_pos, bmRenyiEntropyFormula_def]
  field_simp [h1q]
  ring

/-! ### 4. Closed-Form Rényi Entropy of Restricted GBM (`Eq. Entropy Production 18`) -/

private lemma gbm_rpow_aux {x₀ t₀ μ₀ σ₀ xV t q : ℝ}
    (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) (hq : 0 < q) :
    Integrable (fun x ↦ (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t) ^ q) volume ∧
      ∫ x : ℝ, (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t) ^ q =
        Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * (t - t₀)) ^ (1 - q) * (Real.sqrt q)⁻¹ *
          Real.exp ((1 - q) * (μ₀ * (t - t₀)) + σ₀ ^ 2 * (t - t₀) / (2 * q) * (1 - q) ^ 2) *
          (bmSurvival ((gbmRescaledW x₀ t₀ μ₀ σ₀ xV t - σ₀ * (t - t₀) / q * (1 - q)) *
              Real.sqrt (q / (t - t₀))) /
            bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) ^ q) := by
  let τ := t - t₀
  let s := σ₀ * Real.sqrt (τ / q)
  let A₀ := μ₀ * τ + (1 - q) / q * σ₀ ^ 2 * τ
  let φ : ℝ → ℝ := fun v ↦ x₀ * Real.exp (A₀ + s * v)
  let wV := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t
  let a := (wV - σ₀ * τ / q * (1 - q)) * Real.sqrt (q / τ)
  have hτ : 0 < τ := sub_pos.mpr ht
  have hs_pos : 0 < s := mul_pos hσ (Real.sqrt_pos.mpr (div_pos hτ hq))
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsx_pos : 0 < σ₀ * x₀ * Real.sqrt τ := mul_pos (mul_pos hσ hx₀) (Real.sqrt_pos.mpr hτ)
  have hsurv_pos : 0 < bmSurvival (wV / Real.sqrt τ) := by
    rw [bmSurvival_def]; exact ProbabilityTheory.gaussianQ_pos _
  have himg : φ '' Set.Ici a = Set.Ici xV := by
    have h0 := exp_affine_Ici_image (B := A₀) hx₀ hxV hs_pos
    refine (congrArg (fun u ↦ φ '' Set.Ici u) ?_).trans h0
    have hsqrt_prod : Real.sqrt (τ / q) * Real.sqrt (q / τ) = 1 := by
      rw [← Real.sqrt_mul (div_pos hτ hq).le,
        show τ / q * (q / τ) = 1 by field_simp [hτ.ne', hq.ne'], Real.sqrt_one]
    dsimp only [a, wV, A₀, s]
    rw [gbmRescaledW_def,
      show ((Real.log xV - Real.log x₀ - μ₀ * τ) / σ₀ - σ₀ * τ / q * (1 - q)) *
          Real.sqrt (q / τ) =
          (Real.log xV - Real.log x₀ - (μ₀ * τ + (1 - q) / q * σ₀ ^ 2 * τ)) /
            (σ₀ * Real.sqrt (τ / q)) * (Real.sqrt (τ / q) * Real.sqrt (q / τ)) by
        field_simp [hσ.ne', hq.ne']; ring,
      hsqrt_prod, mul_one]
  let C := Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ) ^ (1 - q) * (Real.sqrt q)⁻¹ *
    Real.exp ((1 - q) * (μ₀ * τ) + σ₀ ^ 2 * τ / (2 * q) * (1 - q) ^ 2) /
    bmSurvival (wV / Real.sqrt τ) ^ q
  have hpt : ∀ v ∈ Set.Ici a, |s * φ v| * (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV (φ v) t) ^ q =
      C * ProbabilityTheory.gaussianPDFReal 0 1 v := fun v hv ↦ by
    have hx_pos : 0 < φ v := mul_pos hx₀ (Real.exp_pos _)
    have hxV_le : xV ≤ φ v := Set.mem_Ici.mp (himg ▸ ⟨v, hv, rfl⟩)
    have hlogx : Real.log (φ v) - Real.log x₀ = A₀ + s * v := by
      dsimp only [φ]; rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have harg : gbmRescaledW x₀ t₀ μ₀ σ₀ (φ v) t / Real.sqrt τ =
        (1 - q) / q * σ₀ * Real.sqrt τ + v / Real.sqrt q := by
      rw [gbmRescaledW_def, hlogx]; dsimp only [A₀, s]; rw [Real.sqrt_div hτ.le]
      field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne', (Real.sqrt_pos.mpr hq).ne']
      linear_combination ((1 - q) * σ₀ ^ 2 * Real.sqrt q) * (Real.sq_sqrt hτ.le).symm
    have hden1_eq : σ₀ * φ v * Real.sqrt τ =
        (σ₀ * x₀ * Real.sqrt τ) * Real.exp (A₀ + s * v) := by
      dsimp only [φ]; ring
    have hden_pos :
        0 < (σ₀ * x₀ * Real.sqrt τ) * Real.exp (A₀ + s * v) * bmSurvival (wV / Real.sqrt τ) :=
      mul_pos (mul_pos hsx_pos (Real.exp_pos _)) hsurv_pos
    rw [abs_of_pos (mul_pos hs_pos hx_pos), thresholdGBMPDF_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hxV_le, hx_pos⟩ h)]
    change s * φ v *
        (ProbabilityTheory.gaussianPDFReal 0 1
            (gbmRescaledW x₀ t₀ μ₀ σ₀ (φ v) t / Real.sqrt τ) /
          (σ₀ * φ v * Real.sqrt τ * bmSurvival (wV / Real.sqrt τ))) ^ q =
      C * ProbabilityTheory.gaussianPDFReal 0 1 v
    rw [harg, hden1_eq,
      Real.div_rpow (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _) hden_pos.le,
      Real.mul_rpow (mul_pos hsx_pos (Real.exp_pos _)).le hsurv_pos.le,
      Real.mul_rpow hsx_pos.le (Real.exp_pos _).le,
      TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
      Real.mul_rpow (inv_nonneg.mpr h2pi_pos.le) (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul]
    have hexp_comb :
        Real.exp (-(((1 - q) / q * σ₀ * Real.sqrt τ + v / Real.sqrt q) ^ 2 / 2) * q) *
          Real.exp (A₀ + s * v) / Real.exp ((A₀ + s * v) * q) =
        Real.exp ((1 - q) * (μ₀ * τ) + σ₀ ^ 2 * τ / (2 * q) * (1 - q) ^ 2) *
          Real.exp (-(v ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]; congr 1
      dsimp only [A₀, s]; rw [Real.sqrt_div hτ.le]
      field_simp [hq.ne', (Real.sqrt_pos.mpr hτ).ne', (Real.sqrt_pos.mpr hq).ne']
      ring_nf; rw [Real.sq_sqrt hτ.le, Real.sq_sqrt hq.le]; ring
    have hrpow_sx : s * x₀ / (σ₀ * x₀ * Real.sqrt τ) ^ q =
        (σ₀ * x₀ * Real.sqrt τ) ^ (1 - q) * (Real.sqrt q)⁻¹ := by
      dsimp only [s]; rw [Real.sqrt_div hτ.le,
        show σ₀ * (Real.sqrt τ / Real.sqrt q) * x₀ =
          (σ₀ * x₀ * Real.sqrt τ) * (Real.sqrt q)⁻¹ by ring]
      exact mul_div_rpow_eq hsx_pos
    have hC_sqrt : Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ) =
        Real.sqrt (2 * Real.pi) * (σ₀ * x₀ * Real.sqrt τ) := by
      rw [show 2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ = 2 * Real.pi * (σ₀ * x₀) ^ 2 * τ by ring,
        sqrt_two_pi_mul_sq (mul_pos hσ hx₀).le]
    dsimp only [C]
    rw [hC_sqrt, Real.mul_rpow h2pi_pos.le hsx_pos.le,
      show s * φ v = s * x₀ * Real.exp (A₀ + s * v) by dsimp only [φ]; ring]
    calc
      s * x₀ * Real.exp (A₀ + s * v) *
          ((Real.sqrt (2 * Real.pi))⁻¹ ^ q *
            Real.exp (-(((1 - q) / q * σ₀ * Real.sqrt τ + v / Real.sqrt q) ^ 2 / 2) * q) /
            ((σ₀ * x₀ * Real.sqrt τ) ^ q * Real.exp ((A₀ + s * v) * q) *
              bmSurvival (wV / Real.sqrt τ) ^ q))
        = (s * x₀ / (σ₀ * x₀ * Real.sqrt τ) ^ q) * (Real.sqrt (2 * Real.pi))⁻¹ ^ q *
            (Real.exp (-(((1 - q) / q * σ₀ * Real.sqrt τ + v / Real.sqrt q) ^ 2 / 2) * q) *
              Real.exp (A₀ + s * v) / Real.exp ((A₀ + s * v) * q)) /
            bmSurvival (wV / Real.sqrt τ) ^ q := by ring
      _ = ((σ₀ * x₀ * Real.sqrt τ) ^ (1 - q) * (Real.sqrt q)⁻¹) *
            (Real.sqrt (2 * Real.pi) ^ (1 - q) * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp ((1 - q) * (μ₀ * τ) + σ₀ ^ 2 * τ / (2 * q) * (1 - q) ^ 2) *
              Real.exp (-(v ^ 2 / 2))) /
            bmSurvival (wV / Real.sqrt τ) ^ q := by
          rw [hrpow_sx, inv_rpow_eq_one_sub_mul_inv h2pi_pos, hexp_comb]
      _ = _ := by ring
  obtain ⟨hint, heq⟩ := ici_changeOfVars_aux (φ := φ) (φ' := fun v ↦ s * φ v) (u := a) (xV := xV)
    (f := fun x ↦ (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t) ^ q)
    (g := fun v ↦ C * ProbabilityTheory.gaussianPDFReal 0 1 v)
    (fun v _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ A₀ + s * y) s v :=
        (((hasDerivAt_id v).const_mul s).congr_deriv (mul_one s)).const_add A₀
      exact ((hlin.exp.const_mul x₀).congr_deriv (by dsimp only [φ]; ring)).hasDerivWithinAt)
    (fun v₁ _ v₂ _ h ↦ mul_left_cancel₀ hs_pos.ne' (by
      dsimp only [φ] at h; linarith [Real.exp_injective (mul_left_cancel₀ hx₀.ne' h)]))
    himg (fun x hx ↦ by rw [thresholdGBMPDF_vanish_of_lt hx, Real.zero_rpow hq.ne']) hpt
    ((integrable_gaussianPDFReal 0 1).const_mul C)
  refine ⟨hint, ?_⟩
  rw [heq, integral_const_mul, integral_Ici_gaussianPDFReal_zero_one, ← bmSurvival_def]
  dsimp only [C]; ring

/-- Integrability of $x \mapsto (\Psi_{GBM}(x, t))^q$ for `x₀ > 0`, `xV > 0`, `σ₀ > 0`, `t₀ < t`,
and `q > 0`. -/
theorem integrable_rpow_thresholdGBMPDF
    {x₀ t₀ μ₀ σ₀ xV t q : ℝ}
    (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) (hq : 0 < q) :
    Integrable (fun x ↦ (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t) ^ q) volume :=
  (gbm_rpow_aux hx₀ hxV hσ ht hq).1

/-- Exact power integral $\int_{-\infty}^\infty (\Psi_{GBM}(x, t))^q\,dx$ for `x₀ > 0`,
`xV > 0`, `σ₀ > 0`, `t₀ < t`, and `q > 0`. -/
theorem integral_rpow_thresholdGBMPDF
    {x₀ t₀ μ₀ σ₀ xV t q : ℝ}
    (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) (hq : 0 < q) :
    ∫ x : ℝ, (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t) ^ q =
      Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * (t - t₀)) ^ (1 - q) * (Real.sqrt q)⁻¹ *
        Real.exp ((1 - q) * (μ₀ * (t - t₀)) + σ₀ ^ 2 * (t - t₀) / (2 * q) * (1 - q) ^ 2) *
        (bmSurvival ((gbmRescaledW x₀ t₀ μ₀ σ₀ xV t - σ₀ * (t - t₀) / q * (1 - q)) *
            Real.sqrt (q / (t - t₀))) /
          bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) ^ q) :=
  (gbm_rpow_aux hx₀ hxV hσ ht hq).2

/-- Closed-form Rényi entropy of restricted geometric Brownian motion
(`Eq. Entropy Production 18`) for `x₀ > 0`, `xV > 0`, `σ₀ > 0`, `t₀ < t`, `q > 0`, and `q ≠ 1`. -/
theorem renyiEntropyWithGauge_thresholdGBMPDF
    (c d : ℝ → ℝ) {q x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) (hq : 0 < q) (hq1 : q ≠ 1) :
    renyiEntropyWithGauge c d q (fun x ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t) =
      gbmRenyiEntropyFormula c d q x₀ t₀ μ₀ σ₀ xV t := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * (t - t₀)) := by positivity
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hexp_pos : 0 < Real.exp ((1 - q) * (μ₀ * (t - t₀)) +
      σ₀ ^ 2 * (t - t₀) / (2 * q) * (1 - q) ^ 2) := Real.exp_pos _
  have hs1_pos : 0 < bmSurvival ((gbmRescaledW x₀ t₀ μ₀ σ₀ xV t - σ₀ * (t - t₀) / q * (1 - q)) *
      Real.sqrt (q / (t - t₀))) := by
    rw [bmSurvival_def]; exact ProbabilityTheory.gaussianQ_pos _
  have hs2_pos : 0 < bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) := by
    rw [bmSurvival_def]; exact ProbabilityTheory.gaussianQ_pos _
  rw [renyiEntropyWithGauge_apply, InformationTheory.renyiDiffEntropy_of_ne_one hq1,
    integral_rpow_thresholdGBMPDF hx₀ hxV hσ ht hq,
    Real.log_mul (mul_pos (mul_pos (Real.rpow_pos_of_pos hsq_pos _) (inv_pos.mpr hsqq_pos))
      hexp_pos).ne' (div_pos hs1_pos (Real.rpow_pos_of_pos hs2_pos _)).ne',
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos hsq_pos _) (inv_pos.mpr hsqq_pos)).ne'
      hexp_pos.ne',
    Real.log_mul (Real.rpow_pos_of_pos hsq_pos _).ne' (inv_pos.mpr hsqq_pos).ne',
    Real.log_div hs1_pos.ne' (Real.rpow_pos_of_pos hs2_pos _).ne',
    Real.log_rpow hsq_pos, Real.log_inv,
    show Real.sqrt q = q ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow q,
    Real.log_rpow hq, Real.log_exp, Real.log_rpow hs2_pos, gbmRenyiEntropyFormula_def]
  field_simp [h1q, hq.ne']
  ring

/-! ### 5. Closed-Form Shannon Entropy for Restricted BM and GBM -/

private lemma bm_log_algebra {L Q φ u : ℝ} (hQ : Q ≠ 0) :
    (-(L + Real.log Q) / Q) * Q - (2 * Q)⁻¹ * (Q + u * φ) =
      -(1 / 2 + L + Real.log Q + (u / 2) * (Q / φ)⁻¹) := by
  field_simp [hQ]; ring

private lemma bm_mul_log_aux {x₀ t₀ μ₀ σ₀ xV t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Integrable (fun x ↦ thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t *
        Real.log (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t)) volume ∧
      ∫ x : ℝ, thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t *
          Real.log (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t) =
        -(1 / 2 + Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * (t - t₀))) +
          Real.log (bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀))) +
          (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀) / 2) *
            (ProbabilityTheory.millsRatio
              (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))⁻¹) := by
  let τ := t - t₀
  let zV := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t
  let u := zV / Real.sqrt τ
  let φ' : ℝ := σ₀ * Real.sqrt τ
  let φ : ℝ → ℝ := fun v ↦ x₀ + μ₀ * τ + φ' * v
  have hτ : 0 < τ := sub_pos.mpr ht
  have hst_pos : 0 < φ' := mul_pos hσ (Real.sqrt_pos.mpr hτ)
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsurv_pos : 0 < bmSurvival u := by
    rw [bmSurvival_def]; exact ProbabilityTheory.gaussianQ_pos _
  have himg : φ '' Set.Ici u = Set.Ici xV := by
    have h0 := affine_Ici_image (a := x₀ + μ₀ * τ) (xV := xV) hst_pos
    refine (congrArg (fun w ↦ φ '' Set.Ici w) ?_).trans h0
    dsimp only [u, zV, φ']; rw [bmRescaledZ_def, div_div, mul_comm σ₀]; dsimp only [τ]; ring
  let C₁ := -(Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * τ)) + Real.log (bmSurvival u)) /
    bmSurvival u
  let C₂ := (2 * bmSurvival u)⁻¹
  have hpt : ∀ v ∈ Set.Ici u, |φ'| * (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV (φ v) t *
      Real.log (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV (φ v) t)) =
      C₁ * ProbabilityTheory.gaussianPDFReal 0 1 v -
        C₂ * (v ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 v) := fun v hv ↦ by
    have hxV : xV ≤ φ v := Set.mem_Ici.mp (himg ▸ ⟨v, hv, rfl⟩)
    have harg : bmRescaledZ x₀ t₀ μ₀ σ₀ (φ v) t / Real.sqrt τ = v := by
      dsimp only [φ, φ']; rw [bmRescaledZ_def]
      field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne']; ring
    rw [abs_of_pos hst_pos, thresholdBMPDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hxV h), harg,
      TauCeti.Probability.gaussianPDFReal_zero_one,
      Real.log_div (mul_pos (inv_pos.mpr h2pi_pos) (Real.exp_pos _)).ne'
        (mul_pos hst_pos hsurv_pos).ne',
      Real.log_mul (inv_pos.mpr h2pi_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul hst_pos.ne' hsurv_pos.ne', Real.log_inv, Real.log_exp]
    dsimp only [C₁, C₂]
    rw [sqrt_two_pi_mul_sq hσ.le, Real.log_mul h2pi_pos.ne' hst_pos.ne',
      ← TauCeti.Probability.gaussianPDFReal_zero_one]
    dsimp only [φ', u, zV, τ]
    have hst_ne : σ₀ * Real.sqrt (t - t₀) ≠ 0 := (mul_pos hσ (Real.sqrt_pos.mpr hτ)).ne'
    have hsurv_ne : bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) ≠ 0 :=
      hsurv_pos.ne'
    field_simp [hst_ne, hsurv_ne]; ring
  obtain ⟨hint, heq⟩ := ici_changeOfVars_aux (φ := φ) (φ' := fun _ ↦ φ') (u := u) (xV := xV)
    (f := fun x ↦ thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t *
      Real.log (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t))
    (g := fun v ↦ C₁ * ProbabilityTheory.gaussianPDFReal 0 1 v -
      C₂ * (v ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 v))
    (fun v _ ↦ ((((hasDerivAt_id v).const_mul φ').congr_deriv (mul_one φ')).const_add
      (x₀ + μ₀ * τ)).hasDerivWithinAt)
    (fun v₁ _ v₂ _ h ↦ mul_left_cancel₀ hst_pos.ne' (by dsimp only [φ] at h; linarith))
    himg (fun x hx ↦ by rw [thresholdBMPDF_vanish_of_lt hx, zero_mul]) hpt
    (((integrable_gaussianPDFReal 0 1).const_mul C₁).sub
      (integrable_sq_mul_gaussianPDFReal_zero_one.const_mul C₂))
  refine ⟨hint, ?_⟩
  rw [heq, integral_sub ((integrable_gaussianPDFReal 0 1).const_mul C₁).integrableOn
      (integrable_sq_mul_gaussianPDFReal_zero_one.const_mul C₂).integrableOn,
    integral_const_mul, integral_const_mul,
    integral_Ici_gaussianPDFReal_zero_one, integral_Ici_sq_mul_gaussianPDFReal_zero_one,
    ProbabilityTheory.millsRatio_def]
  dsimp only [C₁, C₂]; rw [bmSurvival_def]
  exact bm_log_algebra (ProbabilityTheory.gaussianQ_ne_zero u)

/-- Integrability of $x \mapsto \Psi_{BM}(x, t) \ln \Psi_{BM}(x, t)$ for `σ₀ > 0` and `t₀ < t`. -/
theorem integrable_mul_log_thresholdBMPDF
    {x₀ t₀ μ₀ σ₀ xV t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Integrable (fun x ↦
      thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t * Real.log (thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t))
      volume :=
  (bm_mul_log_aux hσ ht).1

/-- Closed-form Shannon differential entropy of restricted Brownian motion for `σ₀ > 0` and
`t₀ < t`. -/
theorem shannonDiffEntropy_thresholdBMPDF
    (b₁ : ℝ) {x₀ t₀ μ₀ σ₀ xV t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    b₁ + InformationTheory.shannonDiffEntropy (fun x ↦ thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t) =
      bmShannonEntropyFormula b₁ x₀ t₀ μ₀ σ₀ xV t := by
  rw [InformationTheory.shannonDiffEntropy_def, (bm_mul_log_aux hσ ht).2,
    bmShannonEntropyFormula_def]
  dsimp only; ring

private lemma gbm_log_algebra {L M S Q φ u : ℝ} (hQ : Q ≠ 0) :
    (-(L + M + Real.log Q) / Q) * Q - (S / Q) * φ - (2 * Q)⁻¹ * (Q + u * φ) =
      -(1 / 2 + L + M + Real.log Q + (u / 2 + S) * (Q / φ)⁻¹) := by
  field_simp [hQ]; ring

private lemma gbm_mul_log_aux {x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) :
    Integrable (fun x ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t *
        Real.log (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t)) volume ∧
      ∫ x : ℝ, thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t *
          Real.log (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t) =
        -(1 / 2 + Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * (t - t₀))) +
          μ₀ * (t - t₀) +
          Real.log (bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀))) +
          (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀) / 2 + σ₀ * Real.sqrt (t - t₀)) *
            (ProbabilityTheory.millsRatio
              (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))⁻¹) := by
  let τ := t - t₀
  let wV := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t
  let u := wV / Real.sqrt τ
  let s := σ₀ * Real.sqrt τ
  let φ : ℝ → ℝ := fun v ↦ x₀ * Real.exp (μ₀ * τ + s * v)
  have hτ : 0 < τ := sub_pos.mpr ht
  have hs_pos : 0 < s := mul_pos hσ (Real.sqrt_pos.mpr hτ)
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsx_pos : 0 < σ₀ * x₀ * Real.sqrt τ := mul_pos (mul_pos hσ hx₀) (Real.sqrt_pos.mpr hτ)
  have hsurv_pos : 0 < bmSurvival u := by
    rw [bmSurvival_def]; exact ProbabilityTheory.gaussianQ_pos _
  have himg : φ '' Set.Ici u = Set.Ici xV := by
    have h0 := exp_affine_Ici_image (B := μ₀ * τ) hx₀ hxV hs_pos
    refine (congrArg (fun w ↦ φ '' Set.Ici w) ?_).trans h0
    dsimp only [u, wV, s]; rw [gbmRescaledW_def, div_div, mul_comm σ₀]
  let C₁ := -(Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ)) + μ₀ * τ +
    Real.log (bmSurvival u)) / bmSurvival u
  let C₂ := s / bmSurvival u
  let C₃ := (2 * bmSurvival u)⁻¹
  have hpt : ∀ v ∈ Set.Ici u, |s * φ v| * (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV (φ v) t *
      Real.log (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV (φ v) t)) =
      C₁ * ProbabilityTheory.gaussianPDFReal 0 1 v -
        C₂ * (v * ProbabilityTheory.gaussianPDFReal 0 1 v) -
        C₃ * (v ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 v) := fun v hv ↦ by
    have hx_pos : 0 < φ v := mul_pos hx₀ (Real.exp_pos _)
    have hxV_le : xV ≤ φ v := Set.mem_Ici.mp (himg ▸ ⟨v, hv, rfl⟩)
    have harg : gbmRescaledW x₀ t₀ μ₀ σ₀ (φ v) t / Real.sqrt τ = v := by
      dsimp only [φ, s]
      rw [gbmRescaledW_def, Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
      field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne']; ring
    have hden1_eq : σ₀ * φ v * Real.sqrt τ =
        (σ₀ * x₀ * Real.sqrt τ) * Real.exp (μ₀ * τ + s * v) := by
      dsimp only [φ]; ring
    have hsqrt_prod : Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ) =
        Real.sqrt (2 * Real.pi) * (σ₀ * x₀ * Real.sqrt τ) := by
      rw [show 2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ = 2 * Real.pi * (σ₀ * x₀) ^ 2 * τ by ring,
        sqrt_two_pi_mul_sq (mul_pos hσ hx₀).le]
    rw [abs_of_pos (mul_pos hs_pos hx_pos), thresholdGBMPDF_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hxV_le, hx_pos⟩ h), harg, hden1_eq,
      TauCeti.Probability.gaussianPDFReal_zero_one,
      Real.log_div (mul_pos (inv_pos.mpr h2pi_pos) (Real.exp_pos _)).ne'
        (mul_pos (mul_pos hsx_pos (Real.exp_pos _)) hsurv_pos).ne',
      Real.log_mul (inv_pos.mpr h2pi_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos hsx_pos (Real.exp_pos _)).ne' hsurv_pos.ne',
      Real.log_mul hsx_pos.ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp, Real.log_exp]
    dsimp only [C₁, C₂, C₃]
    rw [hsqrt_prod, Real.log_mul h2pi_pos.ne' hsx_pos.ne',
      ← TauCeti.Probability.gaussianPDFReal_zero_one]
    dsimp only [φ, s, u, wV, τ]
    have hsx_ne : σ₀ * x₀ * Real.sqrt (t - t₀) ≠ 0 :=
      (mul_pos (mul_pos hσ hx₀) (Real.sqrt_pos.mpr hτ)).ne'
    have hsurv_ne : bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) ≠ 0 :=
      hsurv_pos.ne'
    field_simp [hsx_ne, (Real.exp_pos _).ne', hsurv_ne]; ring
  have hg_int : Integrable (fun v ↦ C₁ * ProbabilityTheory.gaussianPDFReal 0 1 v -
      C₂ * (v * ProbabilityTheory.gaussianPDFReal 0 1 v) -
      C₃ * (v ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 v)) volume :=
    (((integrable_gaussianPDFReal 0 1).const_mul C₁).sub
      (integrable_mul_gaussianPDFReal_zero_one.const_mul C₂)).sub
      (integrable_sq_mul_gaussianPDFReal_zero_one.const_mul C₃)
  obtain ⟨hint, heq⟩ := ici_changeOfVars_aux (φ := φ) (φ' := fun v ↦ s * φ v) (u := u) (xV := xV)
    (f := fun x ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t *
      Real.log (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t))
    (g := fun v ↦ C₁ * ProbabilityTheory.gaussianPDFReal 0 1 v -
      C₂ * (v * ProbabilityTheory.gaussianPDFReal 0 1 v) -
      C₃ * (v ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 v))
    (fun v _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ μ₀ * τ + s * y) s v :=
        (((hasDerivAt_id v).const_mul s).congr_deriv (mul_one s)).const_add (μ₀ * τ)
      exact ((hlin.exp.const_mul x₀).congr_deriv (by dsimp only [φ]; ring)).hasDerivWithinAt)
    (fun v₁ _ v₂ _ h ↦ mul_left_cancel₀ hs_pos.ne' (by
      dsimp only [φ] at h; linarith [Real.exp_injective (mul_left_cancel₀ hx₀.ne' h)]))
    himg (fun x hx ↦ by rw [thresholdGBMPDF_vanish_of_lt hx, zero_mul]) hpt hg_int
  refine ⟨hint, ?_⟩
  have hi12 : IntegrableOn (fun v ↦
      C₁ * ProbabilityTheory.gaussianPDFReal 0 1 v -
        C₂ * (v * ProbabilityTheory.gaussianPDFReal 0 1 v)) (Set.Ici u) volume :=
    (((integrable_gaussianPDFReal 0 1).const_mul C₁).sub
      (integrable_mul_gaussianPDFReal_zero_one.const_mul C₂)).integrableOn
  rw [heq,
    integral_sub hi12 (integrable_sq_mul_gaussianPDFReal_zero_one.const_mul C₃).integrableOn,
    integral_sub ((integrable_gaussianPDFReal 0 1).const_mul C₁).integrableOn
      (integrable_mul_gaussianPDFReal_zero_one.const_mul C₂).integrableOn,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ici_gaussianPDFReal_zero_one, integral_Ici_mul_gaussianPDFReal_zero_one,
    integral_Ici_sq_mul_gaussianPDFReal_zero_one, ProbabilityTheory.millsRatio_def]
  dsimp only [C₁, C₂, C₃]; rw [bmSurvival_def]
  exact gbm_log_algebra (ProbabilityTheory.gaussianQ_ne_zero u)

/-- Integrability of $x \mapsto \Psi_{GBM}(x, t) \ln \Psi_{GBM}(x, t)$ for `x₀ > 0`, `xV > 0`,
`σ₀ > 0`, and `t₀ < t`. -/
theorem integrable_mul_log_thresholdGBMPDF
    {x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) :
    Integrable (fun x ↦
      thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t * Real.log (thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t))
      volume :=
  (gbm_mul_log_aux hx₀ hxV hσ ht).1

/-- Closed-form Shannon differential entropy of restricted geometric Brownian motion for
`x₀ > 0`, `xV > 0`, `σ₀ > 0`, and `t₀ < t`. -/
theorem shannonDiffEntropy_thresholdGBMPDF
    (d₁ : ℝ) {x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) :
    d₁ + InformationTheory.shannonDiffEntropy (fun x ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t) =
      gbmShannonEntropyFormula d₁ x₀ t₀ μ₀ σ₀ xV t := by
  rw [InformationTheory.shannonDiffEntropy_def, (gbm_mul_log_aux hx₀ hxV hσ ht).2,
    gbmShannonEntropyFormula_def]
  dsimp only; ring

/-! ### 6. $q \to 1$ Limits and Threshold-Free Limits (`apssamp.tex:586, 605, 780`) -/

private lemma tendsto_log_div_sub_one :
    Filter.Tendsto (fun q : ℝ ↦ Real.log q / (q - 1)) (𝓝[≠] 1) (𝓝 1) := by
  have hlog1 : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
  refine hlog1.tendsto_slope.congr' (eventually_nhdsWithin_of_forall fun q _ ↦ ?_)
  simp [slope_def_field]

private lemma tendsto_renyi_hq_term {a b : ℝ → ℝ}
    (ha : ContinuousAt a 1) (ha1 : a 1 = 1) (hb : ContinuousAt b 1) :
    Filter.Tendsto (fun q : ℝ ↦ b q + a q * Real.log q / (2 * (q - 1)))
      (𝓝[≠] 1) (𝓝 (b 1 + 1 / 2)) := by
  have ha' : Filter.Tendsto a (𝓝[≠] 1) (𝓝 (a 1)) := ha.tendsto.mono_left nhdsWithin_le_nhds
  have hb' : Filter.Tendsto b (𝓝[≠] 1) (𝓝 (b 1)) := hb.tendsto.mono_left nhdsWithin_le_nhds
  have hterm := (ha'.div_const 2).mul tendsto_log_div_sub_one
  rw [ha1, mul_one] at hterm
  exact (hb'.add hterm).congr fun q ↦ by rw [div_mul_div_comm]

private lemma tendsto_survival_quot_one {α : ℝ → ℝ} {u s : ℝ}
    (hα : HasDerivAt α s 1) (hα1 : α 1 = u) :
    Filter.Tendsto (fun q : ℝ ↦
        (q * Real.log (bmSurvival u) - Real.log (bmSurvival (α q))) / (q - 1))
      (𝓝[≠] 1) (𝓝 (Real.log (bmSurvival u) + s * (ProbabilityTheory.millsRatio u)⁻¹)) := by
  have hQ : HasDerivAt (fun q : ℝ ↦ bmSurvival (α q))
      (-ProbabilityTheory.gaussianPDFReal 0 1 u * s) 1 := by
    have hq0 : HasDerivAt (fun q ↦ ProbabilityTheory.gaussianQ (α q))
        (-ProbabilityTheory.gaussianPDFReal 0 1 (α 1) * s) 1 :=
      (ProbabilityTheory.hasDerivAt_gaussianQ (α 1)).comp (1 : ℝ) hα
    rw [hα1] at hq0
    simpa only [bmSurvival_def] using hq0
  have hlogQ : HasDerivAt (fun q : ℝ ↦ Real.log (bmSurvival (α q)))
      (-s * (ProbabilityTheory.millsRatio u)⁻¹) 1 := by
    have hQpos : bmSurvival (α 1) ≠ 0 := by
      rw [hα1, bmSurvival_def]; exact ProbabilityTheory.gaussianQ_ne_zero u
    refine (hQ.log hQpos).congr_deriv ?_
    rw [hα1, bmSurvival_def, ProbabilityTheory.millsRatio_def]
    have hq_ne : ProbabilityTheory.gaussianQ u ≠ 0 := ProbabilityTheory.gaussianQ_ne_zero u
    have hφ_ne : ProbabilityTheory.gaussianPDFReal 0 1 u ≠ 0 :=
      (ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
    field_simp [hq_ne, hφ_ne]
  have hlim : Filter.Tendsto (fun q : ℝ ↦ Real.log (bmSurvival u) -
      slope (fun x ↦ Real.log (bmSurvival (α x))) 1 q)
      (𝓝[≠] 1) (𝓝 (Real.log (bmSurvival u) + s * (ProbabilityTheory.millsRatio u)⁻¹)) := by
    simpa only [neg_mul, sub_neg_eq_add] using tendsto_const_nhds.sub hlogQ.tendsto_slope
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun q hq ↦ ?_)
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  dsimp only; rw [slope_def_field, hα1]; field_simp [hq1]; ring

/-- Convergence of the closed-form BM Rényi entropy formula (`Eq. Entropy Production 17`) to the
BM Shannon entropy formula as $q \to 1$ ($q \neq 1$). -/
theorem tendsto_bmRenyiEntropyFormula_one
    {a b : ℝ → ℝ} {x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (_hσ : 0 < σ₀) (ht : t₀ < t) (ha : ContinuousAt a 1) (ha1 : a 1 = 1) (hb : ContinuousAt b 1) :
    Filter.Tendsto (fun q ↦ bmRenyiEntropyFormula a b q x₀ t₀ μ₀ σ₀ xV t) (𝓝[≠] 1)
      (𝓝 (bmShannonEntropyFormula (b 1) x₀ t₀ μ₀ σ₀ xV t)) := by
  let τ := t - t₀
  let zV := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t
  let u := zV / Real.sqrt τ
  have hτ : 0 < τ := sub_pos.mpr ht
  have ha' : Filter.Tendsto a (𝓝[≠] 1) (𝓝 (a 1)) := ha.tendsto.mono_left nhdsWithin_le_nhds
  have hhq := tendsto_renyi_hq_term ha ha1 hb
  have hlog_const : Filter.Tendsto
      (fun q : ℝ ↦ a q * Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * τ)))
      (𝓝[≠] 1) (𝓝 (Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * τ)))) := by
    have h := ha'.mul_const (Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * τ)))
    rwa [ha1, one_mul] at h
  have hα : HasDerivAt (fun q : ℝ ↦ u * Real.sqrt q) (u / 2) 1 := by
    have hsq : HasDerivAt Real.sqrt (1 / 2) 1 := by simpa using Real.hasDerivAt_sqrt one_ne_zero
    simpa [div_eq_mul_inv] using hsq.const_mul u
  have hsurv_q := tendsto_survival_quot_one hα (show (fun q : ℝ ↦ u * Real.sqrt q) 1 = u by simp)
  have hsurv_term : Filter.Tendsto (fun q : ℝ ↦ (a q / (q - 1)) *
      (q * Real.log (bmSurvival (zV / Real.sqrt τ)) -
        Real.log (bmSurvival (zV * Real.sqrt (q / τ)))))
      (𝓝[≠] 1) (𝓝 (Real.log (bmSurvival u) + (u / 2) * (ProbabilityTheory.millsRatio u)⁻¹)) := by
    have hprod := ha'.mul hsurv_q
    rw [ha1, one_mul] at hprod
    refine hprod.congr' (eventually_nhdsWithin_of_forall fun q _ ↦ ?_)
    have harg : zV * Real.sqrt (q / τ) = u * Real.sqrt q := by
      dsimp only [u]; rw [Real.sqrt_div' q hτ.le]; ring
    dsimp only; rw [← harg]; dsimp only [u]; ring
  have hcomb := ((hhq.add hlog_const).add hsurv_term).congr
    fun q ↦ (bmRenyiEntropyFormula_def a b q x₀ t₀ μ₀ σ₀ xV t).symm
  rw [bmShannonEntropyFormula_def]
  dsimp only [τ, zV, u] at hcomb ⊢
  convert hcomb using 2
  ring

/-- Convergence of `renyiEntropyWithGauge` of the restricted BM density
(`Eq. Entropy Production 17`) to the closed-form BM Shannon entropy as $q \to 1$ ($q \neq 1$). -/
theorem tendsto_renyiEntropyWithGauge_thresholdBMPDF_one
    {a b : ℝ → ℝ} {x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (hσ : 0 < σ₀) (ht : t₀ < t) (ha : ContinuousAt a 1) (ha1 : a 1 = 1) (hb : ContinuousAt b 1) :
    Filter.Tendsto
      (fun q ↦ renyiEntropyWithGauge a b q (fun x ↦ thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t))
      (𝓝[≠] 1) (𝓝 (bmShannonEntropyFormula (b 1) x₀ t₀ μ₀ σ₀ xV t)) := by
  refine (tendsto_bmRenyiEntropyFormula_one hσ ht ha ha1 hb).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos),
    self_mem_nhdsWithin] with q hq_pos hq_ne
  exact (renyiEntropyWithGauge_thresholdBMPDF a b hσ ht hq_pos hq_ne).symm

/-- Convergence of the closed-form GBM Rényi entropy formula (`Eq. Entropy Production 18`) to the
GBM Shannon entropy formula as $q \to 1$ ($q \neq 1$). -/
theorem tendsto_gbmRenyiEntropyFormula_one
    {c d : ℝ → ℝ} {x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (_hx₀ : 0 < x₀) (_hxV : 0 < xV) (_hσ : 0 < σ₀) (ht : t₀ < t)
    (hc : ContinuousAt c 1) (hc1 : c 1 = 1) (hd : ContinuousAt d 1) :
    Filter.Tendsto (fun q ↦ gbmRenyiEntropyFormula c d q x₀ t₀ μ₀ σ₀ xV t) (𝓝[≠] 1)
      (𝓝 (gbmShannonEntropyFormula (d 1) x₀ t₀ μ₀ σ₀ xV t)) := by
  let τ := t - t₀
  let wV := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t
  let u := wV / Real.sqrt τ
  have hτ : 0 < τ := sub_pos.mpr ht
  have hst_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hc' : Filter.Tendsto c (𝓝[≠] 1) (𝓝 (c 1)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have hgq := tendsto_renyi_hq_term hc hc1 hd
  have hmid : Filter.Tendsto (fun q : ℝ ↦ c q *
      (Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ)) + μ₀ * τ +
        σ₀ ^ 2 * τ / (2 * q) * (1 - q)))
      (𝓝[≠] 1) (𝓝 (Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ)) + μ₀ * τ)) := by
    have hq0 : Filter.Tendsto (fun q : ℝ ↦ σ₀ ^ 2 * τ / (2 * q) * (1 - q)) (𝓝[≠] 1) (𝓝 0) := by
      have hdiv : Filter.Tendsto (fun q : ℝ ↦ σ₀ ^ 2 * τ / (2 * q)) (𝓝[≠] 1)
          (𝓝 (σ₀ ^ 2 * τ / (2 * 1))) :=
        tendsto_const_nhds.div ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 2)
          (by norm_num)
      have hsub : Filter.Tendsto (fun q : ℝ ↦ (1 : ℝ) - q) (𝓝[≠] 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa only [sub_self, mul_zero] using hdiv.mul hsub
    have hsum := (tendsto_const_nhds (x :=
      Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ)) + μ₀ * τ)).add hq0
    rw [add_zero] at hsum
    have hmul := hc'.mul hsum
    rwa [hc1, one_mul] at hmul
  let α : ℝ → ℝ := fun q ↦ (wV - σ₀ * τ / q * (1 - q)) * Real.sqrt (q / τ)
  have hα : HasDerivAt α (u / 2 + σ₀ * Real.sqrt τ) 1 := by
    have h1 : HasDerivAt (fun q : ℝ ↦ wV - σ₀ * τ / q * (1 - q)) (σ₀ * τ) 1 := by
      have hd_inv : HasDerivAt (fun q : ℝ ↦ σ₀ * τ / q) (-(σ₀ * τ)) 1 := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv one_ne_zero).const_mul (σ₀ * τ)
      have hd_prod := hd_inv.fun_mul ((hasDerivAt_const 1 (1 : ℝ)).sub (hasDerivAt_id 1))
      refine ((hasDerivAt_const 1 wV).fun_sub hd_prod).congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun q : ℝ ↦ Real.sqrt q / Real.sqrt τ) ((1 / 2) / Real.sqrt τ) 1 :=
      (by simpa using Real.hasDerivAt_sqrt one_ne_zero : HasDerivAt Real.sqrt (1 / 2) 1).div_const
        (Real.sqrt τ)
    have hα₀ : HasDerivAt (fun q : ℝ ↦ (wV - σ₀ * τ / q * (1 - q)) * (Real.sqrt q / Real.sqrt τ))
        (u / 2 + σ₀ * Real.sqrt τ) 1 := by
      refine (h1.fun_mul h2).congr_deriv ?_
      rw [Real.sqrt_one, sub_self, mul_zero, sub_zero]
      dsimp only [u]; field_simp [hst_ne]; ring_nf; rw [Real.sq_sqrt hτ.le]
    exact hα₀.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      dsimp only [α]; rw [Real.sqrt_div' q hτ.le])
  have hα1 : α 1 = u := by
    dsimp only [α, u]
    rw [div_one, sub_self, mul_zero, sub_zero, Real.sqrt_div' 1 hτ.le, Real.sqrt_one]; ring
  have hsurv_q := tendsto_survival_quot_one hα hα1
  have hsurv_term : Filter.Tendsto (fun q : ℝ ↦ (c q / (q - 1)) *
      (q * Real.log (bmSurvival (wV / Real.sqrt τ)) -
        Real.log (bmSurvival ((wV - σ₀ * τ / q * (1 - q)) * Real.sqrt (q / τ)))))
      (𝓝[≠] 1) (𝓝 (Real.log (bmSurvival u) +
        (u / 2 + σ₀ * Real.sqrt τ) * (ProbabilityTheory.millsRatio u)⁻¹)) := by
    have hprod := hc'.mul hsurv_q
    rw [hc1, one_mul] at hprod
    exact hprod.congr fun q ↦ by dsimp only [α, u]; ring
  have hcomb := ((hgq.add hmid).add hsurv_term).congr
    fun q ↦ (gbmRenyiEntropyFormula_def c d q x₀ t₀ μ₀ σ₀ xV t).symm
  rw [gbmShannonEntropyFormula_def]
  dsimp only [τ, wV, u] at hcomb ⊢
  convert hcomb using 2
  ring

/-- Convergence of `renyiEntropyWithGauge` of the restricted GBM density
(`Eq. Entropy Production 18`) to the closed-form GBM Shannon entropy as $q \to 1$ ($q \neq 1$). -/
theorem tendsto_renyiEntropyWithGauge_thresholdGBMPDF_one
    {c d : ℝ → ℝ} {x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t)
    (hc : ContinuousAt c 1) (hc1 : c 1 = 1) (hd : ContinuousAt d 1) :
    Filter.Tendsto
      (fun q ↦ renyiEntropyWithGauge c d q (fun x ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t))
      (𝓝[≠] 1) (𝓝 (gbmShannonEntropyFormula (d 1) x₀ t₀ μ₀ σ₀ xV t)) := by
  refine (tendsto_gbmRenyiEntropyFormula_one hx₀ hxV hσ ht hc hc1 hd).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos),
    self_mem_nhdsWithin] with q hq_pos hq_ne
  exact (renyiEntropyWithGauge_thresholdGBMPDF c d hx₀ hxV hσ ht hq_pos hq_ne).symm

private lemma tendsto_bmU_atBot {x₀ t₀ μ₀ σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto (fun xV ↦ bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀))
      Filter.atBot Filter.atBot := by
  have hfun : (fun xV ↦ bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) =
      fun xV ↦ (xV + -(x₀ + μ₀ * (t - t₀))) / σ₀ / Real.sqrt (t - t₀) := by
    ext xV; rw [bmRescaledZ_def]; ring
  rw [hfun]
  exact (((tendsto_id (α := ℝ)).atBot_add tendsto_const_nhds).atBot_div_const hσ).atBot_div_const
    (Real.sqrt_pos.mpr (sub_pos.mpr ht))

private lemma tendsto_gbmU_zero {x₀ t₀ μ₀ σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto (fun xV ↦ gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀))
      (𝓝[>] 0) Filter.atBot := by
  have hfun : (fun xV ↦ gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) =
      fun xV ↦ (Real.log xV + -(Real.log x₀ + μ₀ * (t - t₀))) / σ₀ / Real.sqrt (t - t₀) := by
    ext xV; rw [gbmRescaledW_def]; ring
  rw [hfun]
  exact ((Real.tendsto_log_nhdsGT_zero.atBot_add tendsto_const_nhds).atBot_div_const
    hσ).atBot_div_const (Real.sqrt_pos.mpr (sub_pos.mpr ht))

private lemma tendsto_log_bmSurvival_atBot :
    Filter.Tendsto (fun u : ℝ ↦ Real.log (bmSurvival u)) Filter.atBot (𝓝 0) := by
  have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
    ProbabilityTheory.tendsto_gaussianQ_atBot
  rw [Real.log_one] at h
  exact h.congr fun u ↦ by rw [Function.comp_def, bmSurvival_def]

private lemma tendsto_inv_millsRatio_atBot :
    Filter.Tendsto (fun u : ℝ ↦ (ProbabilityTheory.millsRatio u)⁻¹) Filter.atBot (𝓝 0) := by
  have h := tendsto_gaussianPDFReal_zero_one_atBot.div
    ProbabilityTheory.tendsto_gaussianQ_atBot one_ne_zero
  rw [zero_div] at h
  exact h.congr fun u ↦ by simp only [Pi.div_apply, ProbabilityTheory.millsRatio_def, inv_div]

private lemma tendsto_mul_inv_millsRatio_atBot :
    Filter.Tendsto (fun u : ℝ ↦ u * (ProbabilityTheory.millsRatio u)⁻¹) Filter.atBot (𝓝 0) := by
  have hmul : Filter.Tendsto (fun u : ℝ ↦ u * ProbabilityTheory.gaussianPDFReal 0 1 u)
      Filter.atBot (𝓝 0) :=
    TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atBot_le_cocompact
  have h := hmul.div ProbabilityTheory.tendsto_gaussianQ_atBot one_ne_zero
  rw [zero_div] at h
  exact h.congr fun u ↦ by
    simp only [Pi.div_apply, ProbabilityTheory.millsRatio_def, inv_div, mul_div_assoc]

/-- Threshold-free limit ($x_V \to -\infty$) of the closed-form BM Shannon entropy
(`apssamp.tex:586`). -/
theorem tendsto_bmShannonEntropyFormula_atBot
    {b₁ x₀ t₀ μ₀ σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto (fun xV ↦ bmShannonEntropyFormula b₁ x₀ t₀ μ₀ σ₀ xV t)
      Filter.atBot
      (𝓝 (b₁ + 1 / 2 + Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * (t - t₀))))) := by
  have hu := tendsto_bmU_atBot (x₀ := x₀) (t₀ := t₀) (μ₀ := μ₀) (t := t) hσ ht
  have hlog := tendsto_log_bmSurvival_atBot.comp hu
  have htail := (tendsto_mul_inv_millsRatio_atBot.comp hu).div_const 2
  rw [zero_div] at htail
  have hsum := ((tendsto_const_nhds (x :=
    b₁ + 1 / 2 + Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * (t - t₀))))).add hlog).add htail
  rw [add_zero, add_zero] at hsum
  refine hsum.congr fun xV ↦ ?_
  rw [bmShannonEntropyFormula_def]; simp only [Function.comp_def]; ring

/-- Threshold-free limit ($x_V \to 0^+$) of the closed-form GBM Shannon entropy
(`apssamp.tex:586`). -/
theorem tendsto_gbmShannonEntropyFormula_zero
    {d₁ x₀ t₀ μ₀ σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto (fun xV ↦ gbmShannonEntropyFormula d₁ x₀ t₀ μ₀ σ₀ xV t)
      (𝓝[>] 0)
      (𝓝 (d₁ + 1 / 2 + Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * (t - t₀))) +
        μ₀ * (t - t₀))) := by
  have hu := tendsto_gbmU_zero (x₀ := x₀) (t₀ := t₀) (μ₀ := μ₀) (t := t) hσ ht
  have hlog := tendsto_log_bmSurvival_atBot.comp hu
  have h1 := (tendsto_mul_inv_millsRatio_atBot.comp hu).div_const 2
  have h2 := (tendsto_inv_millsRatio_atBot.comp hu).const_mul (σ₀ * Real.sqrt (t - t₀))
  rw [zero_div] at h1; rw [mul_zero] at h2
  have htail := h1.add h2; rw [add_zero] at htail
  have hsum := ((tendsto_const_nhds (x :=
    d₁ + 1 / 2 + Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * (t - t₀))) +
      μ₀ * (t - t₀))).add hlog).add htail
  rw [add_zero, add_zero] at hsum
  refine hsum.congr fun xV ↦ ?_
  rw [gbmShannonEntropyFormula_def]; simp only [Function.comp_def]; ring

end Papers.arxiv_2410_01387
