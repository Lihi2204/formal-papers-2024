module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Integrated
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Papers.arxiv_2410_11022.DistributionalSuperiority
public import Papers.arxiv_2410_11022.Setting

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Wasserstein Identities and Discounted Brownian Return Laws

Real-Gaussian Wasserstein, quantile, and superiority-distribution identities together with the
Riemann-sum Gaussian return-law machinery on canonical Wiener space for Wiltzer, Bellemare,
Meger, Shafto, and Jhaveri, *Action Gaps and Advantages in Continuous-Time Distributional
Reinforcement Learning* (`arXiv:2410.11022v1`), under standard Lean axioms.

## Source correspondence

* Appendix B.2, Equation `(B.1)` & Theorem 3.6 (`\label{eq:Wp=pthmoment}`,
  `\label{thm:witnesslargegap}`, `sections/appendix/proofs.tex:212-256`):
  `hasFiniteMoment_gaussianReal`, `wassersteinDist_dirac_right_of_hasFiniteMoment`,
  `wassersteinDist_gaussianReal_dirac`, `sqrt_le_wassersteinDist_gaussianReal_dirac`,
  `singlePhaseBrownianFunctional`, `singlePhaseBrownianVar`, `discountedBrownianIntegral`,
  `hasLaw_singlePhaseBrownianFunctional`, `hasLaw_discountedBrownianIntegral`,
  `singlePhaseBrownianVar_one`, `le_singlePhaseBrownianVar_one_zero`,
  `singlePhaseBrownianVar_one_zero_le`, `le_singlePhaseBrownianVar_of_nonneg`
* Sections 4.1 & 5.1 (`\label{thm:rescaleddsuppreserve1}`, `\label{thm:rescaleddsuprank}`,
  `\label{fig:ridgeplots}`, `sections/distributional-superiority.tex:90-122`,
  `sections/experiments.tex:5-35`):
  `quantile_gaussianReal`, `quantile_gaussianReal_ae`, `superiorityDist_gaussianReal`,
  `rescaledSuperiorityDist_gaussianReal`, `wassersteinDist_gaussianReal_gaussianReal_le`,
  `indepFun_singlePhaseBrownianFunctional`, `hasLaw_add_const_twoPhaseBrownianFunctional`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Complex ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2410_11022

/-! ### 1. Gaussian Moments, Quantiles, Superiority Laws, and `W_p` Distance Bounds -/

section GaussianWasserstein

/-- Every real Gaussian measure has finite `p`-th moment for all `p ≠ ⊤`. -/
theorem hasFiniteMoment_gaussianReal_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (μ : ℝ) (v : ℝ≥0) :
    TauCeti.HasFiniteMoment p (gaussianReal μ v) :=
  TauCeti.hasFiniteMoment_def.mpr ⟨0, (memLp_congr_eNorm aestronglyMeasurable_id
    measurable_edist_right.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])).mp
    (memLp_id_gaussianReal' p hp)⟩

/-- Every real Gaussian measure has finite `ENNReal.ofReal p`-moment for all `p : ℝ`. -/
theorem hasFiniteMoment_gaussianReal (μ : ℝ) (v : ℝ≥0) (p : ℝ) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal p) (gaussianReal μ v) :=
  hasFiniteMoment_gaussianReal_of_ne_top ENNReal.ofReal_ne_top μ v

private lemma gaussianReal_map_affine_std (a b : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ a + b * z) = gaussianReal a ((b ^ 2).toNNReal) := by
  rw [show (fun z : ℝ ↦ a + b * z) = (fun y : ℝ ↦ a + y) ∘ (fun z : ℝ ↦ b * z) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1; · ring
  · apply NNReal.eq; simp [Real.coe_toNNReal _ (sq_nonneg b)]

/-- Every real Gaussian distribution `gaussianReal μ v` is the monotone affine pushforward
`z ↦ μ + √v * z` of the standard normal distribution `gaussianReal 0 1`. -/
theorem gaussianReal_eq_map_std_normal (μ : ℝ) (v : ℝ≥0) :
    gaussianReal μ v = (gaussianReal 0 1).map (fun z ↦ μ + √(v : ℝ) * z) := by
  rw [gaussianReal_map_affine_std]
  congr 1; apply NNReal.eq; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]

/-- For every `τ ∈ (0, 1)`, the quantile of `gaussianReal μ v` equals
`μ + √v * (gaussianReal 0 1).quantile τ`. -/
theorem quantile_gaussianReal (μ : ℝ) (v : ℝ≥0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (gaussianReal μ v).quantile τ = μ + √(v : ℝ) * (gaussianReal 0 1).quantile τ := by
  have hmono : Monotone (fun z : ℝ ↦ μ + √(v : ℝ) * z) := fun a b hab ↦
    add_le_add_right (mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg _)) μ
  conv_lhs => rw [gaussianReal_eq_map_std_normal μ v]
  exact Measure.quantile_map_of_monotone hmono (by fun_prop) hτ0 hτ1

/-- Almost everywhere with respect to `unitUniform`, the quantile of `gaussianReal μ v` equals
`fun τ ↦ μ + √v * (gaussianReal 0 1).quantile τ`. -/
theorem quantile_gaussianReal_ae (μ : ℝ) (v : ℝ≥0) :
    (gaussianReal μ v).quantile =ᵐ[unitUniform]
      fun τ ↦ μ + √(v : ℝ) * (gaussianReal 0 1).quantile τ := by
  rw [unitUniform_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  exact quantile_gaussianReal μ v hτ.1 hτ.2

/-- When `v₂ ≤ v₁`, the quantile difference between `gaussianReal μ₁ v₁` and `gaussianReal μ₂ v₂`
is nondecreasing on `(0, 1)`. -/
theorem monotoneOn_quantile_gaussianReal_sub_of_le (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv : v₂ ≤ v₁) :
    MonotoneOn (fun τ ↦ (gaussianReal μ₁ v₁).quantile τ - (gaussianReal μ₂ v₂).quantile τ)
      (Set.Ioo 0 1) := by
  intro a ha b hb hab; dsimp only
  rw [quantile_gaussianReal μ₁ v₁ ha.1 ha.2, quantile_gaussianReal μ₂ v₂ ha.1 ha.2,
    quantile_gaussianReal μ₁ v₁ hb.1 hb.2, quantile_gaussianReal μ₂ v₂ hb.1 hb.2]
  have hdiff : 0 ≤ √(v₁ : ℝ) - √(v₂ : ℝ) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr hv))
  linarith [mul_le_mul_of_nonneg_left ((gaussianReal 0 1).monotoneOn_quantile ha hb hab) hdiff]

/-- Exact law of `superiorityDist` between any two real Gaussian distributions. -/
theorem superiorityDist_gaussianReal (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    superiorityDist (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) =
      gaussianReal (μ₁ - μ₂) (((√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2).toNNReal) := by
  rw [superiorityDist_def]
  have hcongr : (fun τ ↦ (gaussianReal μ₁ v₁).quantile τ - (gaussianReal μ₂ v₂).quantile τ)
      =ᵐ[unitUniform]
      fun τ ↦ (μ₁ - μ₂) + (√(v₁ : ℝ) - √(v₂ : ℝ)) * (gaussianReal 0 1).quantile τ := by
    filter_upwards [quantile_gaussianReal_ae μ₁ v₁, quantile_gaussianReal_ae μ₂ v₂] with τ h₁ h₂
    rw [h₁, h₂]; ring
  rw [Measure.map_congr hcongr, unitUniform_def,
    show (fun τ ↦ (μ₁ - μ₂) + (√(v₁ : ℝ) - √(v₂ : ℝ)) * (gaussianReal 0 1).quantile τ) =
      (fun z ↦ (μ₁ - μ₂) + (√(v₁ : ℝ) - √(v₂ : ℝ)) * z) ∘ (gaussianReal 0 1).quantile from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_quantile_volume_Ioo (gaussianReal 0 1), gaussianReal_map_affine_std]

/-- Exact law of `rescaledSuperiorityDist` between any two real Gaussian distributions. -/
theorem rescaledSuperiorityDist_gaussianReal (h q μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    rescaledSuperiorityDist h q (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) =
      gaussianReal (h ^ (-q) * (μ₁ - μ₂))
        (((h ^ (-q) * (√(v₁ : ℝ) - √(v₂ : ℝ))) ^ 2).toNNReal) := by
  rw [rescaledSuperiorityDist_def, superiorityDist_gaussianReal, gaussianReal_map_const_mul]
  congr 1; apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg _),
    Real.coe_toNNReal _ (sq_nonneg _), mul_pow]

/-- For any probability measure `ν` on `ℝ` with finite `p`-th moment (`0 < p`), the `p`-Wasserstein
distance to `Measure.dirac c` equals `(∫ x, |x - c| ^ p ∂ν) ^ (1 / p)`. -/
theorem wassersteinDist_dirac_right_of_hasFiniteMoment (c : ℝ) {p : ℝ} (hp : 0 < p)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    wassersteinDist p ν (Measure.dirac c) = (∫ x, |x - c| ^ p ∂ν) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa [ENNReal.ofReal_eq_zero] using hp
  have hsub_mem : MemLp (fun x : ℝ ↦ x - c) (ENNReal.ofReal p) ν :=
    (memLp_congr_eNorm (by fun_prop) measurable_edist_right.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [edist_comm, eDist_eq_eNorm_sub, eNorm_eq_self])).mpr
      (hν.memLp measurable_edist_right.aestronglyMeasurable)
  have heLp : eLpNorm (fun x : ℝ ↦ edist x c) (ENNReal.ofReal p) ν =
      eLpNorm (fun x : ℝ ↦ x - c) (ENNReal.ofReal p) ν :=
    eLpNorm_congr_eNorm_ae measurable_edist_left.aestronglyMeasurable (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ by rw [eDist_eq_eNorm_sub, eNorm_eq_self])
  rw [wassersteinDist_def, TauCeti.wassersteinEDist_dirac_right measurable_edist, heLp,
    hsub_mem.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div,
    ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) p⁻¹)]
  simp only [Real.norm_eq_abs]

/-- For every `1 ≤ p`, `wassersteinDist p (gaussianReal μ v) (Measure.dirac c)` equals
`(∫ x, |x - c| ^ p ∂gaussianReal μ v) ^ (1 / p)`. -/
theorem wassersteinDist_gaussianReal_dirac (μ c : ℝ) (v : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    wassersteinDist p (gaussianReal μ v) (Measure.dirac c) =
      (∫ x, |x - c| ^ p ∂gaussianReal μ v) ^ (1 / p) :=
  wassersteinDist_dirac_right_of_hasFiniteMoment c (zero_lt_one.trans_le hp) (gaussianReal μ v)
    (hasFiniteMoment_gaussianReal μ v p)

/-- Scaling identity `W_p(N(c, v), δ_c) = √v * W_p(N(0, 1), δ_0)` for all `1 ≤ p`. -/
theorem wassersteinDist_gaussianReal_dirac_self (c : ℝ) (v : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    wassersteinDist p (gaussianReal c v) (Measure.dirac c) =
      √(v : ℝ) * wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) := by
  rw [wassersteinDist_eq_toReal_eLpNorm_quantile_sub hp,
    wassersteinDist_eq_toReal_eLpNorm_quantile_sub hp]
  have hcongr : (fun τ ↦ (gaussianReal c v).quantile τ - (Measure.dirac c).quantile τ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (√(v : ℝ)) •
        (fun τ ↦ (gaussianReal 0 1).quantile τ - (Measure.dirac (0 : ℝ)).quantile τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    change (gaussianReal c v).quantile τ - (Measure.dirac c).quantile τ =
      √(v : ℝ) * ((gaussianReal 0 1).quantile τ - (Measure.dirac (0 : ℝ)).quantile τ)
    rw [quantile_gaussianReal c v hτ.1 hτ.2, quantile_dirac c hτ.1 hτ.2,
      quantile_dirac 0 hτ.1 hτ.2]; ring
  rw [eLpNorm_congr_ae hcongr, eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Exact half-normal `W_1` distance `W_1(N(c, v), δ_c) = √(2 / π) * √v`. -/
theorem wassersteinDist_one_gaussianReal_dirac_self (c : ℝ) (v : ℝ≥0) :
    wassersteinDist 1 (gaussianReal c v) (Measure.dirac c) = √(2 / Real.pi) * √(v : ℝ) := by
  rw [wassersteinDist_gaussianReal_dirac c c v le_rfl]
  simp only [div_self one_ne_zero, Real.rpow_one]
  have hmap : (gaussianReal c v).map (fun x ↦ x - c) = gaussianReal 0 v := by
    simpa using gaussianReal_map_sub_const (μ := c) (v := v) c
  rw [show ∫ x, |x - c| ∂gaussianReal c v = ∫ y, |y| ∂gaussianReal 0 v by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)],
    TauCeti.Probability.integral_abs_gaussianReal v,
    show 2 * (v : ℝ) / Real.pi = (2 / Real.pi) * (v : ℝ) by ring, Real.sqrt_mul (by positivity)]

/-- Mean-difference lower bound `|μ - c| ≤ W_p(N(μ, v), δ_c)` for all `1 ≤ p`. -/
theorem abs_sub_le_wassersteinDist_gaussianReal_dirac (μ c : ℝ) (v : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    |μ - c| ≤ wassersteinDist p (gaussianReal μ v) (Measure.dirac c) := by
  simpa [integral_id_gaussianReal] using abs_integral_sub_le_wassersteinDist hp
    (hasFiniteMoment_gaussianReal μ v p) (TauCeti.hasFiniteMoment_dirac (ENNReal.ofReal p) c)

/-- Universal half-normal lower bound `√(2 / π) * √v ≤ W_p(N(μ, v), δ_c)` for all `1 ≤ p`. -/
theorem sqrt_le_wassersteinDist_gaussianReal_dirac (μ c : ℝ) (v : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    √(2 / Real.pi) * √(v : ℝ) ≤ wassersteinDist p (gaussianReal μ v) (Measure.dirac c) := by
  have hint_id : Integrable id (gaussianReal μ v) :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  have hint_abs (a : ℝ) : Integrable (fun x : ℝ ↦ |x - a|) (gaussianReal μ v) :=
    (hint_id.sub (integrable_const a)).norm
  have hint_refl : Integrable (fun x : ℝ ↦ |(2 * μ - x) - c|) (gaussianReal μ v) :=
    ((integrable_const (2 * μ)).sub hint_id).sub (integrable_const c) |>.norm
  have hrefl_int : ∫ x, |(2 * μ - x) - c| ∂gaussianReal μ v =
      ∫ x, |x - c| ∂gaussianReal μ v := by
    conv_rhs => rw [← show (gaussianReal μ v).map (fun x : ℝ ↦ 2 * μ - x) = gaussianReal μ v by
      rw [gaussianReal_map_const_sub]; ring_nf]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hpt (x : ℝ) : 2 * |x - μ| ≤ |x - c| + |(2 * μ - x) - c| := by
    have habs : |(2 : ℝ) * (x - μ)| = 2 * |x - μ| := by rw [abs_mul, abs_of_pos two_pos]
    linarith [abs_sub (x - c) ((2 * μ - x) - c),
      congrArg abs (show (2 : ℝ) * (x - μ) = (x - c) - ((2 * μ - x) - c) by ring)]
  have hint_le : 2 * ∫ x, |x - μ| ∂gaussianReal μ v ≤ 2 * ∫ x, |x - c| ∂gaussianReal μ v :=
    calc 2 * ∫ x, |x - μ| ∂gaussianReal μ v
        = ∫ x, 2 * |x - μ| ∂gaussianReal μ v := (integral_const_mul 2 _).symm
      _ ≤ ∫ x, (|x - c| + |(2 * μ - x) - c|) ∂gaussianReal μ v :=
          integral_mono ((hint_abs μ).const_mul 2) ((hint_abs c).add hint_refl) hpt
      _ = 2 * ∫ x, |x - c| ∂gaussianReal μ v := by
          rw [integral_add (hint_abs c) hint_refl, hrefl_int, two_mul]
  have hW1_self : √(2 / Real.pi) * √(v : ℝ) = ∫ x, |x - μ| ∂gaussianReal μ v := by
    rw [← wassersteinDist_one_gaussianReal_dirac_self μ v,
      wassersteinDist_gaussianReal_dirac μ μ v le_rfl]; simp
  have hW1_c : wassersteinDist 1 (gaussianReal μ v) (Measure.dirac c) =
      ∫ x, |x - c| ∂gaussianReal μ v := by
    rw [wassersteinDist_gaussianReal_dirac μ c v le_rfl]; simp
  have hmono := wassersteinDist_mono_exponent hp (hasFiniteMoment_gaussianReal μ v p)
    (TauCeti.hasFiniteMoment_dirac (ENNReal.ofReal p) c)
  linarith

/-- Combined mean-shift and standard-deviation lower bound on `W_p(N(μ, v), δ_c)` for `1 ≤ p`. -/
theorem max_le_wassersteinDist_gaussianReal_dirac (μ c : ℝ) (v : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    max |μ - c| (√(2 / Real.pi) * √(v : ℝ)) ≤
      wassersteinDist p (gaussianReal μ v) (Measure.dirac c) :=
  max_le (abs_sub_le_wassersteinDist_gaussianReal_dirac μ c v hp)
    (sqrt_le_wassersteinDist_gaussianReal_dirac μ c v hp)

/-- Exact `W_p` identity between two Gaussians with equal variance (`1 ≤ p`). -/
theorem wassersteinDist_gaussianReal_same_var (μ₁ μ₂ : ℝ) (v : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    wassersteinDist p (gaussianReal μ₁ v) (gaussianReal μ₂ v) = |μ₁ - μ₂| := by
  have hsup := wassersteinDist_rescaledSuperiorityDist_dirac_zero hp one_pos 0
    (gaussianReal μ₁ v) (gaussianReal μ₂ v)
  rw [Real.one_rpow, one_mul, rescaledSuperiorityDist_gaussianReal] at hsup
  simp only [Real.one_rpow, one_mul, sub_self, mul_zero, sq, Real.toNNReal_zero,
    gaussianReal_zero_var, wassersteinDist_dirac_dirac (zero_lt_one.trans_le hp), sub_zero] at hsup
  exact hsup.symm

/-- Exact `W_p` identity between two Gaussians with equal mean (`1 ≤ p`). -/
theorem wassersteinDist_gaussianReal_same_mean (μ : ℝ) (v₁ v₂ : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    wassersteinDist p (gaussianReal μ v₁) (gaussianReal μ v₂) =
      |√(v₁ : ℝ) - √(v₂ : ℝ)| * wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) := by
  have hsup := wassersteinDist_rescaledSuperiorityDist_dirac_zero hp one_pos 0
    (gaussianReal μ v₁) (gaussianReal μ v₂)
  rw [Real.one_rpow, one_mul, rescaledSuperiorityDist_gaussianReal] at hsup
  simp only [Real.one_rpow, one_mul, sub_self, mul_zero] at hsup
  rw [← hsup, wassersteinDist_gaussianReal_dirac_self 0 _ hp,
    Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Minkowski/quantile upper bound on `W_p` between two arbitrary real Gaussian distributions. -/
theorem wassersteinDist_gaussianReal_gaussianReal_le (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0)
    {p : ℝ} (hp : 1 ≤ p) :
    wassersteinDist p (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) ≤
      |μ₁ - μ₂| +
        |√(v₁ : ℝ) - √(v₂ : ℝ)| * wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) := by
  have htri := wassersteinDist_triangle hp (hasFiniteMoment_gaussianReal μ₁ v₁ p)
    (hasFiniteMoment_gaussianReal μ₂ v₁ p) (hasFiniteMoment_gaussianReal μ₂ v₂ p)
  rwa [wassersteinDist_gaussianReal_same_var μ₁ μ₂ v₁ hp,
    wassersteinDist_gaussianReal_same_mean μ₂ v₁ v₂ hp] at htri

/-- Universal lower bound on `W_p` between any two real Gaussian distributions (`1 ≤ p`). -/
theorem max_le_wassersteinDist_gaussianReal_gaussianReal (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0)
    {p : ℝ} (hp : 1 ≤ p) :
    max |μ₁ - μ₂| (√(2 / Real.pi) * |√(v₁ : ℝ) - √(v₂ : ℝ)|) ≤
      wassersteinDist p (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) := by
  have hsup := wassersteinDist_rescaledSuperiorityDist_dirac_zero hp one_pos 0
    (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂)
  rw [Real.one_rpow, one_mul, rescaledSuperiorityDist_gaussianReal] at hsup
  simp only [Real.one_rpow, one_mul] at hsup; rw [← hsup]
  have hlb := max_le_wassersteinDist_gaussianReal_dirac (μ₁ - μ₂) 0
    (((√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2).toNNReal) hp
  rwa [sub_zero, Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq_eq_abs] at hlb

/-- Exact closed-form `W_2` distance between two real Gaussian distributions. -/
theorem wassersteinDist_two_gaussianReal_gaussianReal (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    wassersteinDist 2 (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) =
      √((μ₁ - μ₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2) := by
  have hsup := wassersteinDist_rescaledSuperiorityDist_dirac_zero (by norm_num : (1 : ℝ) ≤ 2)
    one_pos 0 (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂)
  rw [Real.one_rpow, one_mul, rescaledSuperiorityDist_gaussianReal] at hsup
  simp only [Real.one_rpow, one_mul] at hsup
  rw [← hsup, wassersteinDist_gaussianReal_dirac _ 0 _ (by norm_num : (1 : ℝ) ≤ 2),
    show (fun x : ℝ ↦ |x - 0| ^ (2 : ℝ)) = fun x : ℝ ↦ x ^ 2 by
      ext x; rw [sub_zero, Real.rpow_two, sq_abs],
    TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _),
    add_comm, ← Real.sqrt_eq_rpow]

end GaussianWasserstein

/-! ### 2. Riemann-Sum Gaussian Law of Discounted Brownian-Increment Functionals -/

section DiscountedBrownianFunctional

/-- Every coordinate `multiWienerCoord k` on `MultiWienerSpace κ` is a real Brownian motion
under `multiWienerMeasure κ`. -/
theorem isBrownianReal_multiWienerCoord {κ : Type*} [Fintype κ] (k : κ) :
    IsBrownianReal (multiWienerCoord k) (multiWienerMeasure κ) :=
  ⟨(isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    Filter.Eventually.of_forall (continuous_multiWienerCoord k)⟩

/-- Coordinate `0` on `MultiWienerSpace (Fin 1)` is a canonical real Brownian motion. -/
theorem isBrownianReal_multiWienerCoord_zero :
    IsBrownianReal (multiWienerCoord (0 : Fin 1)) (multiWienerMeasure (Fin 1)) :=
  isBrownianReal_multiWienerCoord (0 : Fin 1)

/-- Single-phase discounted Brownian-increment functional
`α ∫₀^Δ γ^u (W_{t₀+u} - W_{t₀}) du + c (W_{t₀+Δ} - W_{t₀})` on `MultiWienerSpace (Fin 1)`. -/
noncomputable def singlePhaseBrownianFunctional (γ α c t₀ Δ : ℝ)
    (ω : MultiWienerSpace (Fin 1)) : ℝ :=
  α * (∫ u in (0 : ℝ)..Δ, γ ^ u *
    (multiWienerCoord (0 : Fin 1) (t₀ + u).toNNReal ω -
      multiWienerCoord (0 : Fin 1) t₀.toNNReal ω)) +
    c * (multiWienerCoord (0 : Fin 1) (t₀ + Δ).toNNReal ω -
      multiWienerCoord (0 : Fin 1) t₀.toNNReal ω)

/-- Definitional expansion of `singlePhaseBrownianFunctional`. -/
theorem singlePhaseBrownianFunctional_def (γ α c t₀ Δ : ℝ) :
    singlePhaseBrownianFunctional γ α c t₀ Δ = fun ω ↦
      α * (∫ u in (0 : ℝ)..Δ, γ ^ u *
        (multiWienerCoord (0 : Fin 1) (t₀ + u).toNNReal ω -
          multiWienerCoord (0 : Fin 1) t₀.toNNReal ω)) +
        c * (multiWienerCoord (0 : Fin 1) (t₀ + Δ).toNNReal ω -
          multiWienerCoord (0 : Fin 1) t₀.toNNReal ω) := by rfl

/-- Pointwise evaluation of `singlePhaseBrownianFunctional`. -/
@[simp, grind =]
theorem singlePhaseBrownianFunctional_apply (γ α c t₀ Δ : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    singlePhaseBrownianFunctional γ α c t₀ Δ ω =
      α * (∫ u in (0 : ℝ)..Δ, γ ^ u *
        (multiWienerCoord (0 : Fin 1) (t₀ + u).toNNReal ω -
          multiWienerCoord (0 : Fin 1) t₀.toNNReal ω)) +
        c * (multiWienerCoord (0 : Fin 1) (t₀ + Δ).toNNReal ω -
          multiWienerCoord (0 : Fin 1) t₀.toNNReal ω) := by rfl

/-- At duration `Δ = 0`, `singlePhaseBrownianFunctional` vanishes identically. -/
theorem singlePhaseBrownianFunctional_zero (γ α c t₀ : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    singlePhaseBrownianFunctional γ α c t₀ 0 ω = 0 := by
  simp [singlePhaseBrownianFunctional_apply]

/-- Exact variance of `singlePhaseBrownianFunctional γ α c t₀ Δ`. -/
noncomputable def singlePhaseBrownianVar (γ α c Δ : ℝ) : ℝ :=
  α ^ 2 * (∫ u in (0 : ℝ)..Δ, ∫ v in (0 : ℝ)..Δ, γ ^ u * γ ^ v * min u v) +
    2 * α * c * (∫ u in (0 : ℝ)..Δ, γ ^ u * u) + c ^ 2 * Δ

/-- Definitional expansion of `singlePhaseBrownianVar`. -/
theorem singlePhaseBrownianVar_def (γ α c Δ : ℝ) :
    singlePhaseBrownianVar γ α c Δ =
      α ^ 2 * (∫ u in (0 : ℝ)..Δ, ∫ v in (0 : ℝ)..Δ, γ ^ u * γ ^ v * min u v) +
        2 * α * c * (∫ u in (0 : ℝ)..Δ, γ ^ u * u) + c ^ 2 * Δ := by rfl

/-- Evaluation of `singlePhaseBrownianVar`. -/
@[simp, grind =]
theorem singlePhaseBrownianVar_apply (γ α c Δ : ℝ) :
    singlePhaseBrownianVar γ α c Δ =
      α ^ 2 * (∫ u in (0 : ℝ)..Δ, ∫ v in (0 : ℝ)..Δ, γ ^ u * γ ^ v * min u v) +
        2 * α * c * (∫ u in (0 : ℝ)..Δ, γ ^ u * u) + c ^ 2 * Δ := by rfl

/-- At duration `Δ = 0`, `singlePhaseBrownianVar` equals `0`. -/
theorem singlePhaseBrownianVar_zero (γ α c : ℝ) : singlePhaseBrownianVar γ α c 0 = 0 := by
  simp [singlePhaseBrownianVar_apply]

/-- Discounted integrated Brownian motion `N(h) = ∫₀^h γ^s W_s ds` on `MultiWienerSpace (Fin 1)`. -/
noncomputable def discountedBrownianIntegral (γ h : ℝ) (ω : MultiWienerSpace (Fin 1)) : ℝ :=
  singlePhaseBrownianFunctional γ 1 0 0 h ω

/-- Definitional expansion of `discountedBrownianIntegral`. -/
theorem discountedBrownianIntegral_def (γ h : ℝ) :
    discountedBrownianIntegral γ h = singlePhaseBrownianFunctional γ 1 0 0 h := by rfl

/-- Pointwise evaluation of `discountedBrownianIntegral`. -/
@[simp, grind =]
theorem discountedBrownianIntegral_apply (γ h : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    discountedBrownianIntegral γ h ω = singlePhaseBrownianFunctional γ 1 0 0 h ω := by rfl

/-- Explicit integral formula `discountedBrownianIntegral γ h ω = ∫₀^h γ^u W_u(ω) du`. -/
theorem discountedBrownianIntegral_eq_integral (γ h : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    discountedBrownianIntegral γ h ω =
      ∫ u in (0 : ℝ)..h, γ ^ u * multiWienerCoord (0 : Fin 1) u.toNNReal ω := by
  simp [discountedBrownianIntegral_apply, singlePhaseBrownianFunctional_apply,
    multiWienerCoord_zero]

private lemma tendsto_leftRiemannSum_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E} (hF : Continuous F) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1),
        (Δ / ((n : ℝ) + 1)) • F ((i : ℝ) * Δ / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ s in (0 : ℝ)..Δ, F s)) := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · simp
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn) (ε / (2 * Δ)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (Δ / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a : ℕ → ℝ := fun i ↦ (i : ℝ) * Δ / ((n : ℝ) + 1)
  have hstep (i : ℕ) : a (i + 1) - a i = Δ / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : Δ / ((n : ℝ) + 1) < δ := by
    have h1 : Δ / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    rw [div_lt_iff₀ hn1]; linarith [(div_lt_iff₀ hδ_pos).mp h1]
  rw [dist_eq_norm, show ∑ i ∈ Finset.range (n + 1), (Δ / ((n : ℝ) + 1)) • F (a i) =
      ∑ i ∈ Finset.range (n + 1), ∫ _ in a i..a (i + 1), F (a i) from Finset.sum_congr rfl fun i _ ↦
        by rw [intervalIntegral.integral_const, hstep i],
    show ∫ s in (0 : ℝ)..Δ, F s = ∑ i ∈ Finset.range (n + 1), ∫ s in a i..a (i + 1), F s by
      rw [show (0 : ℝ) = a 0 by simp [a], show Δ = a (n + 1) by
        simp only [a, Nat.cast_add, Nat.cast_one]; field_simp]
      exact (intervalIntegral.sum_integral_adjacent_intervals
        (fun i _ ↦ hF.intervalIntegrable (a i) (a (i + 1)))).symm, ← Finset.sum_sub_distrib]
  have hcell (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      ‖(∫ _ in a i..a (i + 1), F (a i)) - ∫ s in a i..a (i + 1), F s‖ ≤
        (Δ / ((n : ℝ) + 1)) * (ε / (2 * Δ)) := by
    have hle : a i ≤ a (i + 1) := by linarith [hstep i, show 0 ≤ Δ / ((n : ℝ) + 1) by positivity]
    have hi1 : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Finset.mem_range.mp hi
    have hai : a i ∈ Icc (0 : ℝ) Δ :=
      ⟨by dsimp [a]; positivity, by dsimp [a]; rw [div_le_iff₀ hn1]; nlinarith⟩
    have ha_le : a (i + 1) ≤ Δ := by
      dsimp only [a]; rw [div_le_iff₀ hn1, Nat.cast_add, Nat.cast_one]; nlinarith
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * Δ)) fun s hs ↦ ?_
      ).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hle), hstep i, mul_comm])
    rw [uIoc_of_le hle] at hs; rw [← dist_eq_norm]
    exact (hδ (a i) hai s ⟨hai.1.trans hs.1.le, hs.2.trans ha_le⟩ (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
      linarith [hs.2, hstep i, hstep_lt])).le
  calc ‖∑ i ∈ Finset.range (n + 1), ((∫ _ in a i..a (i + 1), F (a i)) - ∫ s in a i..a (i + 1), F s)‖
      ≤ ∑ i ∈ Finset.range (n + 1),
          ‖(∫ _ in a i..a (i + 1), F (a i)) - ∫ s in a i..a (i + 1), F s‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), (Δ / ((n : ℝ) + 1)) * (ε / (2 * Δ)) := Finset.sum_le_sum hcell
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
    _ < ε := half_lt_self hε

private lemma map_eq_gaussianReal_of_tendsto_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z_seq : ℕ → Ω → ℝ} {Z : Ω → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (hG : ∀ n, HasGaussianLaw (Z_seq n) P) (hmean : ∀ n, P[Z_seq n] = 0)
    (hvar : Tendsto (fun n ↦ Var[Z_seq n; P]) atTop (𝓝 v))
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (Z ω))) :
    P.map Z = gaussianReal 0 v.toNNReal := by
  have hZ_aemeas : AEMeasurable Z P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hG n).aemeasurable) htend
  have : IsProbabilityMeasure (P.map Z) := inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hchar_seq (n : ℕ) :
      charFun (P.map (Z_seq n)) u = Complex.exp (-(Var[Z_seq n; P] : ℂ) * (u : ℂ) ^ 2 / 2) := by
    have h := (hG n).isGaussian_map.eq_gaussianReal
    have hm : (P.map (Z_seq n))[id] = 0 := by
      rw [integral_map (hG n).aemeasurable measurable_id.aestronglyMeasurable]; exact hmean n
    rw [hm, variance_map measurable_id.aemeasurable (hG n).aemeasurable] at h
    rw [h, charFun_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)]
    simp only [Function.id_comp, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1; ring
  have hchar_lim_rhs : Tendsto (fun n ↦ charFun (P.map (Z_seq n)) u) atTop
      (𝓝 (charFun (gaussianReal 0 v.toNNReal) u)) := by
    simp_rw [hchar_seq]; rw [charFun_gaussianReal, show ((v.toNNReal : ℝ≥0) : ℂ) = (v : ℂ) by
      exact_mod_cast Real.coe_toNNReal v hv,
      show (u : ℂ) * (0 : ℝ) * Complex.I - (v : ℂ) * (u : ℂ) ^ 2 / 2 =
        -(v : ℂ) * (u : ℂ) ^ 2 / 2 by simp; ring]
    exact ((by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp (-(r : ℂ) * (u : ℂ) ^ 2 / 2)).tendsto v).comp hvar
  have hchar_lim_lhs : Tendsto (fun n ↦ charFun (P.map (Z_seq n)) u) atTop
      (𝓝 (charFun (P.map Z) u)) := by
    have hc : Continuous (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) := by fun_prop
    simp_rw [charFun_apply_real, integral_map (hG _).aemeasurable hc.aestronglyMeasurable,
      integral_map hZ_aemeas hc.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hc.measurable.comp_aemeasurable (hG n).aemeasurable).aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [show (u : ℂ) * (Z_seq n ω : ℂ) * Complex.I = ((u * Z_seq n ω : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [htend] with ω hω; exact (hc.tendsto (Z ω)).comp hω
  exact tendsto_nhds_unique hchar_lim_lhs hchar_lim_rhs

private lemma lp_coeFn_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) (f : ι → Lp ℝ 2 P) :
    ⇑(∑ i ∈ s, f i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, ⇑(f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; simpa using hω
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact hadd.trans (congrArg (⇑(f a) ω + ·) hih)

private lemma norm_sq_weighted_brownian_toL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (α c : ℝ) {γ Δ : ℝ} (hγ : 0 < γ) (hΔ : 0 ≤ Δ) :
    ‖α • (∫ u in (0 : ℝ)..Δ, (γ ^ u) • hB.toL2 u.toNNReal) + c • hB.toL2 Δ.toNNReal‖ ^ 2 =
      singlePhaseBrownianVar γ α c Δ := by
  let fL2 : ℝ → Lp ℝ 2 P := fun u ↦ (γ ^ u) • hB.toL2 u.toNNReal
  have hf_cont : Continuous fL2 :=
    (continuous_const.rpow continuous_id fun _ ↦ Or.inl hγ.ne').smul hB.continuous_toL2_toNNReal
  let I : Lp ℝ 2 P := ∫ u in (0 : ℝ)..Δ, fL2 u
  let bΔ : Lp ℝ 2 P := hB.toL2 Δ.toNNReal
  have hIb : ⟪I, bΔ⟫_ℝ = ∫ u in (0 : ℝ)..Δ, γ ^ u * u := by
    rw [real_inner_comm]; change (innerSL ℝ bΔ) I = _
    rw [← (innerSL ℝ bΔ).intervalIntegral_comp_comm (hf_cont.intervalIntegrable 0 Δ)]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hΔ] at hu; change ⟪bΔ, (γ ^ u) • hB.toL2 u.toNNReal⟫_ℝ = _
    rw [inner_smul_right, hB.inner_toL2, NNReal.coe_min, Real.coe_toNNReal _ hΔ,
      Real.coe_toNNReal _ hu.1, min_eq_right hu.2]
  have hII : ⟪I, I⟫_ℝ = ∫ u in (0 : ℝ)..Δ, ∫ v in (0 : ℝ)..Δ, γ ^ u * γ ^ v * min u v := by
    change (innerSL ℝ I) I = _
    rw [← (innerSL ℝ I).intervalIntegral_comp_comm (hf_cont.intervalIntegrable 0 Δ)]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hΔ] at hu; change ⟪I, (γ ^ u) • hB.toL2 u.toNNReal⟫_ℝ = _
    rw [real_inner_comm]; change (innerSL ℝ ((γ ^ u) • hB.toL2 u.toNNReal)) I = _
    rw [← (innerSL ℝ ((γ ^ u) • hB.toL2 u.toNNReal)).intervalIntegral_comp_comm
      (hf_cont.intervalIntegrable 0 Δ)]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hΔ] at hv
    change ⟪(γ ^ u) • hB.toL2 u.toNNReal, (γ ^ v) • hB.toL2 v.toNNReal⟫_ℝ = _
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hB.inner_toL2, NNReal.coe_min,
      Real.coe_toNNReal _ hu.1, Real.coe_toNNReal _ hv.1, mul_assoc]
  change ‖α • I + c • bΔ‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, RCLike.conj_to_real,
    real_inner_comm I bΔ, hII, hIb, show ⟪bΔ, bΔ⟫_ℝ = Δ by
      rw [hB.inner_toL2, min_self, Real.coe_toNNReal _ hΔ], singlePhaseBrownianVar_apply]; ring

/-- The variance `singlePhaseBrownianVar γ α c Δ` is nonnegative for all `0 < γ` and `0 ≤ Δ`. -/
theorem singlePhaseBrownianVar_nonneg {γ Δ : ℝ} (hγ : 0 < γ) (hΔ : 0 ≤ Δ) (α c : ℝ) :
    0 ≤ singlePhaseBrownianVar γ α c Δ := by
  rw [← norm_sq_weighted_brownian_toL2
    (isBrownianReal_multiWienerCoord_zero).toIsPreBrownianReal α c hγ hΔ]
  exact sq_nonneg _

private lemma riemannSum_brownian_toL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hpre : IsPreBrownianReal B P)
    (α c γ Δ : ℝ) (n : ℕ) :
    ⇑(α • (∑ i ∈ Finset.range (n + 1), (Δ / ((n : ℝ) + 1)) •
          ((γ ^ ((i : ℝ) * Δ / ((n : ℝ) + 1))) •
            hpre.toL2 ((i : ℝ) * Δ / ((n : ℝ) + 1)).toNNReal)) +
        c • hpre.toL2 Δ.toNNReal) =ᵐ[P]
      fun ω ↦ α * (∑ i ∈ Finset.range (n + 1), (Δ / ((n : ℝ) + 1)) *
        (γ ^ ((i : ℝ) * Δ / ((n : ℝ) + 1)) * B ((i : ℝ) * Δ / ((n : ℝ) + 1)).toNNReal ω)) +
        c * B Δ.toNNReal ω := by
  let g (i : ℕ) : ℝ := (i : ℝ) * Δ / ((n : ℝ) + 1)
  let R : Lp ℝ 2 P := ∑ i ∈ Finset.range (n + 1),
    (Δ / ((n : ℝ) + 1)) • ((γ ^ g i) • hpre.toL2 (g i).toNNReal)
  have hsum := lp_coeFn_sum (Finset.range (n + 1))
    (fun i ↦ (Δ / ((n : ℝ) + 1)) • ((γ ^ g i) • hpre.toL2 (g i).toNNReal))
  have hterm (i : ℕ) : ⇑((Δ / ((n : ℝ) + 1)) • ((γ ^ g i) • hpre.toL2 (g i).toNNReal)) =ᵐ[P]
      fun ω ↦ (Δ / ((n : ℝ) + 1)) * (γ ^ g i * B (g i).toNNReal ω) := by
    filter_upwards [Lp.coeFn_smul (Δ / ((n : ℝ) + 1)) ((γ ^ g i) • hpre.toL2 (g i).toNNReal),
      Lp.coeFn_smul (γ ^ g i) (hpre.toL2 (g i).toNNReal), hpre.coeFn_toL2 (g i).toNNReal] with
      ω h1 h2 h3; simp [h1, h2, h3]
  filter_upwards [Lp.coeFn_add (α • R) (c • hpre.toL2 Δ.toNNReal), Lp.coeFn_smul α R,
    Lp.coeFn_smul c (hpre.toL2 Δ.toNNReal), hpre.coeFn_toL2 Δ.toNNReal, hsum,
    ae_all_iff.mpr hterm] with ω hadd hα hc hΔ_c hsum_ω hterm_ω
  rw [hadd, Pi.add_apply, hα, Pi.smul_apply, smul_eq_mul, hsum_ω, hc, Pi.smul_apply, smul_eq_mul,
    hΔ_c]
  exact congrArg (fun s ↦ α * s + c * B Δ.toNNReal ω) (Finset.sum_congr rfl fun i _ ↦ hterm_ω i)

private lemma hasLaw_weighted_brownian_functional {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (α c : ℝ) {γ Δ : ℝ} (hγ : 0 < γ) (hΔ : 0 ≤ Δ) :
    HasLaw (fun ω ↦ α * (∫ u in (0 : ℝ)..Δ, γ ^ u * B u.toNNReal ω) + c * B Δ.toNNReal ω)
      (gaussianReal 0 (singlePhaseBrownianVar γ α c Δ).toNNReal) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let hpre := hB.toIsPreBrownianReal
  let g (n i : ℕ) : ℝ := (i : ℝ) * Δ / ((n : ℝ) + 1)
  let Z_seq (n : ℕ) (ω : Ω) : ℝ :=
    α * (∑ i ∈ Finset.range (n + 1), (Δ / ((n : ℝ) + 1)) * (γ ^ g n i * B (g n i).toNNReal ω)) +
      c * B Δ.toNNReal ω
  let fL2 : ℝ → Lp ℝ 2 P := fun u ↦ (γ ^ u) • hpre.toL2 u.toNNReal
  have hfL2_cont : Continuous fL2 :=
    (continuous_const.rpow continuous_id fun _ ↦ Or.inl hγ.ne').smul hpre.continuous_toL2_toNNReal
  let Z_seq_L2 (n : ℕ) : Lp ℝ 2 P :=
    α • (∑ i ∈ Finset.range (n + 1), (Δ / ((n : ℝ) + 1)) • fL2 (g n i)) + c • hpre.toL2 Δ.toNNReal
  let Z (ω : Ω) : ℝ := α * (∫ u in (0 : ℝ)..Δ, γ ^ u * B u.toNNReal ω) + c * B Δ.toNNReal ω
  have hG_seq (n : ℕ) : HasGaussianLaw (Z_seq n) P := by
    refine (hB.isGaussianProcess.of_isGaussianProcess (Y := fun _ : Unit ↦ Z_seq n) fun _ ↦ ?_
      ).hasGaussianLaw_eval ()
    let J : Finset ℝ≥0 :=
      insert Δ.toNNReal ((Finset.range (n + 1)).image fun i : ℕ ↦ (g n i).toNNReal)
    refine ⟨J,
      { toFun x := α * (∑ i ∈ (Finset.range (n + 1)).attach, (Δ / ((n : ℝ) + 1)) * (γ ^ g n i.1 *
            x ⟨(g n i.1).toNNReal, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)⟩)) +
          c * x ⟨Δ.toNNReal, Finset.mem_insert_self _ _⟩
        map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' r x := by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
          congr 1; · exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · ring }, fun ω ↦ ?_⟩
    change α * ∑ i ∈ Finset.range (n + 1), _ + _ = α * ∑ i ∈ (Finset.range (n + 1)).attach, _ + _
    dsimp only [Finset.restrict]
    rw [Finset.sum_attach (Finset.range (n + 1)) (fun i ↦ (Δ / ((n : ℝ) + 1)) *
      (γ ^ g n i * B (g n i).toNNReal ω))]
  have hmean_seq (n : ℕ) : P[Z_seq n] = 0 := by
    dsimp only [Z_seq]
    rw [integral_add ((integrable_finsetSum _ fun _ _ ↦ ((hpre.integrable_eval _).const_mul _
      ).const_mul _).const_mul _) ((hpre.integrable_eval _).const_mul _), integral_const_mul,
      integral_finsetSum _ fun _ _ ↦ ((hpre.integrable_eval _).const_mul _).const_mul _]
    simp [integral_const_mul, hpre.integral_eval]
  have hvar_seq (n : ℕ) : Var[Z_seq n; P] = ‖Z_seq_L2 n‖ ^ 2 := by
    rw [variance_eq_integral (hG_seq n).aemeasurable, hmean_seq n]
    simp only [sub_zero]; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [riemannSum_brownian_toL2 hpre α c γ Δ n] with ω hω
    change (Z_seq n ω) ^ 2 = ⇑(Z_seq_L2 n) ω * ⇑(Z_seq_L2 n) ω
    rw [← sq, show Z_seq n ω = ⇑(Z_seq_L2 n) ω from hω.symm]
  have hvar_lim : Tendsto (fun n ↦ Var[Z_seq n; P]) atTop (𝓝 (singlePhaseBrownianVar γ α c Δ)) := by
    rw [← norm_sq_weighted_brownian_toL2 hpre α c hγ hΔ]; simp_rw [hvar_seq]
    exact (((tendsto_const_nhds.smul (tendsto_leftRiemannSum_of_continuous hfL2_cont hΔ)).add
      tendsto_const_nhds).norm).pow 2
  have htend_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [hB.cont] with ω hcont
    exact (tendsto_const_nhds.mul (tendsto_leftRiemannSum_of_continuous
      ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hγ.ne').mul
        (hcont.comp continuous_real_toNNReal)) hΔ)).add tendsto_const_nhds
  exact ⟨aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hG_seq n).aemeasurable) htend_ae,
    map_eq_gaussianReal_of_tendsto_ae (singlePhaseBrownianVar_nonneg hγ hΔ α c)
      hG_seq hmean_seq hvar_lim htend_ae⟩

/-- For `0 < γ`, `0 ≤ t₀`, and `0 ≤ Δ`, `singlePhaseBrownianFunctional γ α c t₀ Δ` has centered
Gaussian law `gaussianReal 0 (singlePhaseBrownianVar γ α c Δ).toNNReal` under
`multiWienerMeasure (Fin 1)`. -/
theorem hasLaw_singlePhaseBrownianFunctional (α c : ℝ) {γ t₀ Δ : ℝ}
    (hγ : 0 < γ) (ht₀ : 0 ≤ t₀) (hΔ : 0 ≤ Δ) :
    HasLaw (singlePhaseBrownianFunctional γ α c t₀ Δ)
      (gaussianReal 0 (singlePhaseBrownianVar γ α c Δ).toNNReal)
      (multiWienerMeasure (Fin 1)) := by
  have hlaw := hasLaw_weighted_brownian_functional
    (isBrownianReal_multiWienerCoord_zero.shift t₀.toNNReal) α c hγ hΔ
  rwa [show (fun ω ↦ α * (∫ u in (0 : ℝ)..Δ, γ ^ u *
        (multiWienerCoord (0 : Fin 1) (t₀.toNNReal + u.toNNReal) ω -
          multiWienerCoord (0 : Fin 1) t₀.toNNReal ω)) +
        c * (multiWienerCoord (0 : Fin 1) (t₀.toNNReal + Δ.toNNReal) ω -
          multiWienerCoord (0 : Fin 1) t₀.toNNReal ω)) =
      singlePhaseBrownianFunctional γ α c t₀ Δ by
    ext ω; rw [singlePhaseBrownianFunctional_apply, Real.toNNReal_add ht₀ hΔ]
    congr 2; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hΔ] at hu; rw [Real.toNNReal_add ht₀ hu.1]] at hlaw

/-- Centered Gaussian law of the discounted integrated Brownian motion
`discountedBrownianIntegral γ h` (`0 < γ`, `0 ≤ h`). -/
theorem hasLaw_discountedBrownianIntegral {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    HasLaw (discountedBrownianIntegral γ h)
      (gaussianReal 0 (singlePhaseBrownianVar γ 1 0 h).toNNReal)
      (multiWienerMeasure (Fin 1)) :=
  hasLaw_singlePhaseBrownianFunctional 1 0 hγ le_rfl hh

private lemma integral_min_diag {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (∫ u in (0 : ℝ)..Δ, ∫ v in (0 : ℝ)..Δ, min u v) = Δ ^ 3 / 3 := by
  have hinner (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) Δ) :
      (∫ v in (0 : ℝ)..Δ, min u v) = Δ * u - u ^ 2 / 2 := by
    rw [uIcc_of_le hΔ] at hu
    have hcont : Continuous (fun v : ℝ ↦ min u v) := continuous_const.min continuous_id
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 u) (hcont.intervalIntegrable u Δ)]
    have h1 : (∫ v in (0 : ℝ)..u, min u v) = ∫ v in (0 : ℝ)..u, v :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_le hu.1] at hv; exact min_eq_right hv.2
    have h2 : (∫ v in u..Δ, min u v) = ∫ _ in u..Δ, u :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_le hu.2] at hv; exact min_eq_left hv.1
    rw [h1, h2, integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_div, integral_pow]
  ring

/-- Exact polynomial evaluation of `singlePhaseBrownianVar 1 α c Δ` in the undiscounted case. -/
theorem singlePhaseBrownianVar_one (α c : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    singlePhaseBrownianVar 1 α c Δ = α ^ 2 * Δ ^ 3 / 3 + α * c * Δ ^ 2 + c ^ 2 * Δ := by
  rw [singlePhaseBrownianVar_apply,
    show (∫ u in (0 : ℝ)..Δ, ∫ v in (0 : ℝ)..Δ, (1 : ℝ) ^ u * (1 : ℝ) ^ v * min u v) = Δ ^ 3 / 3
      by simp only [Real.one_rpow, one_mul]; exact integral_min_diag hΔ,
    show (∫ u in (0 : ℝ)..Δ, (1 : ℝ) ^ u * u) = Δ ^ 2 / 2 by
      simp only [Real.one_rpow, one_mul, integral_id]; ring]
  ring

/-- Completion-of-the-square identity for `singlePhaseBrownianVar 1 α c Δ` (`0 ≤ Δ`). -/
theorem singlePhaseBrownianVar_one_eq_sq_add (α c : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    singlePhaseBrownianVar 1 α c Δ = (α * Δ / 2 + c) ^ 2 * Δ + α ^ 2 * Δ ^ 3 / 12 := by
  rw [singlePhaseBrownianVar_one α c hΔ]; ring

private lemma intervalIntegrable_inner_gamma_min {γ : ℝ} (hγ0 : 0 < γ) (h : ℝ) :
    IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..h, γ ^ u * γ ^ v * min u v) volume 0 h :=
  Continuous.intervalIntegrable
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ γ ^ p.1 * γ ^ p.2 * min p.1 p.2) 0 h) 0 h

/-- Lower bound `γ ^ (2 * h) * (h ^ 3 / 3) ≤ singlePhaseBrownianVar γ 1 0 h` (`0 < γ ≤ 1`). -/
theorem le_singlePhaseBrownianVar_one_zero {γ h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hh : 0 ≤ h) :
    γ ^ (2 * h) * (h ^ 3 / 3) ≤ singlePhaseBrownianVar γ 1 0 h := by
  rw [singlePhaseBrownianVar_apply]
  simp only [one_pow, one_mul, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero]
  rw [← integral_min_diag hh, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hh (Continuous.intervalIntegrable (by fun_prop) 0 h)
    (intervalIntegrable_inner_gamma_min hγ0 h) fun u hu ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hh (Continuous.intervalIntegrable (by fun_prop) 0 h)
    (Continuous.intervalIntegrable (by fun_prop) 0 h) fun v hv ↦ ?_
  rw [two_mul, Real.rpow_add hγ0]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 hu.2)
    (Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 hv.2)
    (Real.rpow_nonneg hγ0.le h) (Real.rpow_nonneg hγ0.le u)) (le_min hu.1 hv.1)

/-- Upper bound `singlePhaseBrownianVar γ 1 0 h ≤ h ^ 3 / 3` (`0 < γ ≤ 1`, `0 ≤ h`). -/
theorem singlePhaseBrownianVar_one_zero_le {γ h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hh : 0 ≤ h) :
    singlePhaseBrownianVar γ 1 0 h ≤ h ^ 3 / 3 := by
  rw [singlePhaseBrownianVar_apply]
  simp only [one_pow, one_mul, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero]
  rw [← integral_min_diag hh]
  refine intervalIntegral.integral_mono_on hh (intervalIntegrable_inner_gamma_min hγ0 h)
    (Continuous.intervalIntegrable (by fun_prop) 0 h) fun u hu ↦
      intervalIntegral.integral_mono_on hh (Continuous.intervalIntegrable (by fun_prop) 0 h)
        (Continuous.intervalIntegrable (by fun_prop) 0 h) fun v hv ↦ ?_
  have hmul : γ ^ u * γ ^ v ≤ 1 := by
    simpa using mul_le_mul (Real.rpow_le_one hγ0.le hγ1 hu.1) (Real.rpow_le_one hγ0.le hγ1 hv.1)
      (Real.rpow_nonneg hγ0.le v) zero_le_one
  simpa using mul_le_mul_of_nonneg_right hmul (le_min hu.1 hv.1)

/-- Lower bound `γ ^ (2 * h) * (h ^ 3 / 3) + c ^ 2 * h ≤ singlePhaseBrownianVar γ 1 c h`. -/
theorem le_singlePhaseBrownianVar_of_nonneg {γ c h : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) (hh : 0 ≤ h) :
    γ ^ (2 * h) * (h ^ 3 / 3) + c ^ 2 * h ≤ singlePhaseBrownianVar γ 1 c h := by
  have h0 := le_singlePhaseBrownianVar_one_zero hγ0 hγ1 hh
  rw [singlePhaseBrownianVar_apply] at h0 ⊢
  have hcross : 0 ≤ 2 * 1 * c * (∫ u in (0 : ℝ)..h, γ ^ u * u) :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hh fun u hu ↦ mul_nonneg (Real.rpow_nonneg hγ0.le u) hu.1)
  linarith

private lemma measurable_weighted_functional_of_eval {Ω : Type*} (m : MeasurableSpace Ω)
    {W_sub : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (fun s ↦ W_sub s ω))
    (hmeas : ∀ s : ℝ≥0, @Measurable Ω ℝ m _ (W_sub s))
    (α c : ℝ) {γ Δ : ℝ} (hγ : 0 < γ) (hΔ : 0 ≤ Δ) :
    @Measurable Ω ℝ m _
      (fun ω ↦ α * (∫ u in (0 : ℝ)..Δ, γ ^ u * W_sub u.toNNReal ω) + c * W_sub Δ.toNNReal ω) := by
  let _ : MeasurableSpace Ω := m
  refine measurable_of_tendsto_metrizable (fun n : ℕ ↦
    (Measurable.const_mul (Finset.measurable_sum _ fun _ _ ↦
      Measurable.const_mul (Measurable.const_mul (hmeas _) _) _) α).add
      (Measurable.const_mul (hmeas _) c)) (tendsto_pi_nhds.mpr fun ω ↦
    (tendsto_const_nhds.mul (tendsto_leftRiemannSum_of_continuous
      ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hγ.ne').mul
        ((hcont ω).comp continuous_real_toNNReal)) hΔ)).add tendsto_const_nhds)

private lemma measurable_comap_Iic_singlePhase (γ α c : ℝ) {t₀ Δ : ℝ}
    (hγ : 0 < γ) (ht₀ : 0 ≤ t₀) (hΔ : 0 ≤ Δ) :
    @Measurable (MultiWienerSpace (Fin 1)) ℝ
      (MeasurableSpace.comap
        (fun ω (r : Set.Iic (t₀ + Δ).toNNReal) ↦ multiWienerCoord (0 : Fin 1) r.1 ω)
        inferInstance) _
      (singlePhaseBrownianFunctional γ α c t₀ Δ) := by
  let S : ℝ≥0 := (t₀ + Δ).toNNReal
  let Y₁ : MultiWienerSpace (Fin 1) → (Set.Iic S → ℝ) :=
    fun ω r ↦ multiWienerCoord (0 : Fin 1) r.1 ω
  let m₁ : MeasurableSpace (MultiWienerSpace (Fin 1)) := MeasurableSpace.comap Y₁ inferInstance
  have ht₀_le : t₀.toNNReal ≤ S := Real.toNNReal_mono (by linarith)
  have hmin_le (s : ℝ≥0) : t₀.toNNReal + min s Δ.toNNReal ≤ S := by
    dsimp only [S]; rw [Real.toNNReal_add ht₀ hΔ]
    exact add_le_add_right (min_le_right s Δ.toNNReal) _
  let W_sub (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) : ℝ :=
    Y₁ ω ⟨t₀.toNNReal + min s Δ.toNNReal, hmin_le s⟩ - Y₁ ω ⟨t₀.toNNReal, ht₀_le⟩
  have hm := measurable_weighted_functional_of_eval m₁ (W_sub := W_sub)
    (fun ω ↦ ((continuous_multiWienerCoord (0 : Fin 1) ω).comp
      (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const)
    (fun s ↦ by
      let _ : MeasurableSpace (MultiWienerSpace (Fin 1)) := m₁
      exact ((measurable_pi_apply _).comp (comap_measurable Y₁)).sub
        ((measurable_pi_apply _).comp (comap_measurable Y₁))) α c hγ hΔ
  rwa [show (fun ω ↦ α * (∫ u in (0 : ℝ)..Δ, γ ^ u * W_sub u.toNNReal ω) +
      c * W_sub Δ.toNNReal ω) = singlePhaseBrownianFunctional γ α c t₀ Δ by
    ext ω; rw [singlePhaseBrownianFunctional_apply, Real.toNNReal_add ht₀ hΔ]
    dsimp only [W_sub, Y₁]; rw [min_self]; congr 2
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hΔ] at hu
    rw [min_eq_left (Real.toNNReal_mono hu.2), Real.toNNReal_add ht₀ hu.1]] at hm

private lemma measurable_comap_shift_singlePhase (γ α c : ℝ) {S Δ₂ : ℝ}
    (hγ : 0 < γ) (hS : 0 ≤ S) (hΔ₂ : 0 ≤ Δ₂) :
    @Measurable (MultiWienerSpace (Fin 1)) ℝ
      (MeasurableSpace.comap
        (fun ω (s : ℝ≥0) ↦ multiWienerCoord (0 : Fin 1) (S.toNNReal + s) ω -
          multiWienerCoord (0 : Fin 1) S.toNNReal ω)
        inferInstance) _
      (singlePhaseBrownianFunctional γ α c S Δ₂) := by
  let Y₂ : MultiWienerSpace (Fin 1) → (ℝ≥0 → ℝ) := fun ω s ↦
    multiWienerCoord (0 : Fin 1) (S.toNNReal + s) ω - multiWienerCoord (0 : Fin 1) S.toNNReal ω
  have hm := measurable_weighted_functional_of_eval (MeasurableSpace.comap Y₂ inferInstance)
    (W_sub := fun s ω ↦ Y₂ ω s)
    (fun ω ↦ ((continuous_multiWienerCoord (0 : Fin 1) ω).comp
      (continuous_const.add continuous_id)).sub continuous_const)
    (fun s ↦ (measurable_pi_apply s).comp (comap_measurable Y₂)) α c hγ hΔ₂
  rwa [show (fun ω ↦ α * (∫ v in (0 : ℝ)..Δ₂, γ ^ v * Y₂ ω v.toNNReal) +
      c * Y₂ ω Δ₂.toNNReal) = singlePhaseBrownianFunctional γ α c S Δ₂ by
    ext ω; rw [singlePhaseBrownianFunctional_apply, Real.toNNReal_add hS hΔ₂]
    dsimp only [Y₂]; congr 2
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hΔ₂] at hv; rw [Real.toNNReal_add hS hv.1]] at hm

/-- Measurability of `singlePhaseBrownianFunctional γ α c t₀ Δ`. -/
@[fun_prop]
theorem measurable_singlePhaseBrownianFunctional (γ α c : ℝ) {t₀ Δ : ℝ}
    (hγ : 0 < γ) (ht₀ : 0 ≤ t₀) (hΔ : 0 ≤ Δ) :
    Measurable (singlePhaseBrownianFunctional γ α c t₀ Δ) :=
  (measurable_comap_Iic_singlePhase γ α c hγ ht₀ hΔ).mono
    (Measurable.of_eval fun r : Set.Iic (t₀ + Δ).toNNReal ↦
      (adapted_multiWienerCoord (0 : Fin 1) r.1).mono
        ((multiWienerFiltration (Fin 1)).le r.1) le_rfl).comap_le le_rfl

/-- Independence of `singlePhaseBrownianFunctional` across adjacent intervals `[t, t + h]` and
`[t + h, t + h + Δ₂]` under `multiWienerMeasure (Fin 1)`. -/
theorem indepFun_singlePhaseBrownianFunctional (α₁ c₁ α₂ c₂ : ℝ) {γ t h Δ₂ : ℝ}
    (hγ : 0 < γ) (ht : 0 ≤ t) (hh : 0 ≤ h) (hΔ₂ : 0 ≤ Δ₂) :
    IndepFun (singlePhaseBrownianFunctional γ α₁ c₁ t h)
      (singlePhaseBrownianFunctional γ α₂ c₂ (t + h) Δ₂)
      (multiWienerMeasure (Fin 1)) :=
  (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left
      ((IndepFun_iff_Indep _ _ _).mp
        ((isBrownianReal_multiWienerCoord_zero.toIsPreBrownianReal.indepFun_shift
          (t + h).toNNReal).symm))
      (measurable_comap_Iic_singlePhase γ α₁ c₁ hγ ht hh).comap_le)
    (measurable_comap_shift_singlePhase γ α₂ c₂ hγ (add_nonneg ht hh) hΔ₂).comap_le)

/-- Gaussian law of an affine single-phase discounted Brownian-increment functional
`μ + σ * singlePhaseBrownianFunctional γ α c t₀ Δ ω`. -/
theorem hasLaw_add_const_singlePhaseBrownianFunctional (μ σ α c : ℝ) {γ t₀ Δ : ℝ}
    (hγ : 0 < γ) (ht₀ : 0 ≤ t₀) (hΔ : 0 ≤ Δ) :
    HasLaw (fun ω ↦ μ + σ * singlePhaseBrownianFunctional γ α c t₀ Δ ω)
      (gaussianReal μ (σ ^ 2 * singlePhaseBrownianVar γ α c Δ).toNNReal)
      (multiWienerMeasure (Fin 1)) := by
  have hv : 0 ≤ singlePhaseBrownianVar γ α c Δ := singlePhaseBrownianVar_nonneg hγ hΔ α c
  refine HasLaw.comp (X := singlePhaseBrownianFunctional γ α c t₀ Δ)
    ⟨(by fun_prop : Measurable fun z : ℝ ↦ μ + σ * z).aemeasurable, ?_⟩
    (hasLaw_singlePhaseBrownianFunctional α c hγ ht₀ hΔ)
  rw [show (fun z : ℝ ↦ μ + σ * z) = (fun y : ℝ ↦ μ + y) ∘ (fun z : ℝ ↦ σ * z) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1; · ring
  · apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv,
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) hv)]

/-- Exact Gaussian law of an affine two-phase discounted Brownian-increment functional across
`[t, t + h]` and `[t + h, t + h + Δ₂]` on `MultiWienerSpace (Fin 1)`. -/
theorem hasLaw_add_const_twoPhaseBrownianFunctional (μ σ₁ α₁ c₁ σ₂ α₂ c₂ : ℝ)
    {γ t h Δ₂ : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) (hh : 0 ≤ h) (hΔ₂ : 0 ≤ Δ₂) :
    HasLaw (fun ω ↦ μ + σ₁ * singlePhaseBrownianFunctional γ α₁ c₁ t h ω +
        σ₂ * singlePhaseBrownianFunctional γ α₂ c₂ (t + h) Δ₂ ω)
      (gaussianReal μ
        (σ₁ ^ 2 * singlePhaseBrownianVar γ α₁ c₁ h +
          σ₂ ^ 2 * singlePhaseBrownianVar γ α₂ c₂ Δ₂).toNNReal)
      (multiWienerMeasure (Fin 1)) := by
  have hlaw₁ := hasLaw_add_const_singlePhaseBrownianFunctional μ σ₁ α₁ c₁ hγ ht hh
  have hlaw₂ := hasLaw_add_const_singlePhaseBrownianFunctional 0 σ₂ α₂ c₂ hγ
    (add_nonneg ht hh) hΔ₂
  have hsum := gaussianReal_add_gaussianReal_of_indepFun
    ((indepFun_singlePhaseBrownianFunctional α₁ c₁ α₂ c₂ hγ ht hh hΔ₂).comp
      (by fun_prop : Measurable fun x : ℝ ↦ μ + σ₁ * x)
      (by fun_prop : Measurable fun y : ℝ ↦ 0 + σ₂ * y)) hlaw₁ hlaw₂
  rw [add_zero, ← Real.toNNReal_add
    (mul_nonneg (sq_nonneg σ₁) (singlePhaseBrownianVar_nonneg hγ hh α₁ c₁))
    (mul_nonneg (sq_nonneg σ₂) (singlePhaseBrownianVar_nonneg hγ hΔ₂ α₂ c₂))] at hsum
  rw [show (fun ω ↦ μ + σ₁ * singlePhaseBrownianFunctional γ α₁ c₁ t h ω +
        σ₂ * singlePhaseBrownianFunctional γ α₂ c₂ (t + h) Δ₂ ω) =
      ((fun ω ↦ μ + σ₁ * singlePhaseBrownianFunctional γ α₁ c₁ t h ω) +
        (fun ω ↦ 0 + σ₂ * singlePhaseBrownianFunctional γ α₂ c₂ (t + h) Δ₂ ω))
    by ext ω; simp]
  exact ⟨hlaw₁.aemeasurable.add hlaw₂.aemeasurable, hsum⟩

end DiscountedBrownianFunctional

end Papers.arxiv_2410_11022
