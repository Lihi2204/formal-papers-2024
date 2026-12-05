module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samiran Ghosh, Malay Banerjee, Vitaly
   Volpert, "An age-distributed immuno-epidemiological model with information-based vaccination
   decision", arXiv:2404.00365 (v1), https://arxiv.org/abs/2404.00365. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2404_00365.BieleckiSpace
public import Papers.arxiv_2404_00365.GlobalAgeIndep

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Numerical Simulation Densities, Memory Kernels, and Vaccination Policy

This module formalizes Section 5 (`\label{simulation_results}`, `\eqref{game_eqn_2}`) of Ghosh,
Banerjee, and Volpert, *"An age-distributed immuno-epidemiological model with information-based
vaccination decision"* (`arXiv:2404.00365v1`), constructing:

* Gamma recovery and death probability densities `f₁(t)` and `f₂(t)` on canonical
  `ProbabilityTheory.gammaPDFReal` carriers (`gammaDensity`, `distributedRecovery`,
  `distributedDeath`) and verifying subunitarity (`SubunitaryRecoveryDeathIndep`).
* Exponentially fading and acquisition-decay memory kernels (`decayMemoryKernel`,
  `acqDecayMemoryKernel`) together with their unit `L¹(0, ∞)` normalization.
* Volterra memory information indices (`memoryInfoIndex`, `ageMemoryInfoIndex`) and their causal
  Lipschitz bound (`IsCausalLipschitzInfo`), linking Section 5 kernels to the Section 3.3
  well-posedness theorem.
* The piecewise-linear information-dependent vaccination probability `\mathcal{P}(m)`
  (`vaccineUptakeProb`, `\eqref{game_eqn_2}`), establishing its `[k, 1]` bounds, monotonicity,
  `c`-Lipschitz continuity, and the Section 5 parameter instantiations.

## Main declarations

* Distributed Gamma densities and rates:
  `gammaDensity`, `gammaDensity_def`, `gammaDensity_eq_formula`, `gammaDensity_nonneg`,
  `gammaDensity_pos`, `continuousOn_gammaDensity_Ioi`, `continuousOn_gammaDensity_Ici`,
  `integrable_gammaDensity`, `integral_Ioi_gammaDensity_eq_one`,
  `integral_Icc_gammaDensity_le_one`, `distributedRecovery`, `distributedDeath`,
  `subunitaryRecoveryDeathIndep_distributedRecovery_distributedDeath`.
* Memory kernels and information indices:
  `decayMemoryKernel`, `decayMemoryKernel_def`, `decayMemoryKernel_eq_exponentialPDFReal`,
  `decayMemoryKernel_nonneg`, `continuous_decayMemoryKernel`,
  `integrableOn_decayMemoryKernel_Ioi`, `integral_Ioi_decayMemoryKernel_eq_one`,
  `acqDecayMemoryKernel`, `acqDecayMemoryKernel_def`, `acqDecayMemoryKernel_nonneg`,
  `continuous_acqDecayMemoryKernel`, `integrableOn_acqDecayMemoryKernel_Ioi`,
  `integral_Ioi_acqDecayMemoryKernel_eq_one`, `memoryInfoIndex`, `ageMemoryInfoIndex`,
  `isCausalLipschitzInfo_ageMemoryInfoIndex`.
* Vaccination uptake function `\mathcal{P}(m)` and Section 5 parameter instantiation:
  `vaccineUptakeProb`, `vaccineUptakeProb_def`, `vaccineUptakeProb_eq_k_of_le`,
  `vaccineUptakeProb_bounds`, `vaccineUptakeProb_nonneg`, `vaccineUptakeProb_eq_one_of_large`,
  `monotone_vaccineUptakeProb`, `lipschitz_vaccineUptakeProb`, `simShapeRecovery`,
  `simScaleRecovery`, `simShapeDeath`, `simScaleDeath`, `simRecoveryFraction`, `simPopSize`,
  `simTransmissionRate`, `simMinVaccProb`, `simInfoSensitivity`, `simInfoThreshold`,
  `subunitaryRecoveryDeathIndep_simParams`, `lipschitz_vaccineUptakeProb_simParams`.

## Source correspondence

* Section 5 (`\label{simulation_results}`, `f_1`, `f_2`, `K_{time}`, `\eqref{game_eqn_2}`):
  `gammaDensity`, `distributedRecovery`, `distributedDeath`,
  `subunitaryRecoveryDeathIndep_distributedRecovery_distributedDeath`,
  `decayMemoryKernel`, `integral_Ioi_decayMemoryKernel_eq_one`,
  `acqDecayMemoryKernel`, `integral_Ioi_acqDecayMemoryKernel_eq_one`,
  `memoryInfoIndex`, `ageMemoryInfoIndex`, `isCausalLipschitzInfo_ageMemoryInfoIndex`,
  `vaccineUptakeProb`, `vaccineUptakeProb_bounds`, `monotone_vaccineUptakeProb`,
  `lipschitz_vaccineUptakeProb`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology Interval

namespace Papers.arxiv_2404_00365

/-! ### Gamma Distributed Recovery and Death Densities -/

section GammaRates

/-- Gamma probability density `f(t) = 1 / (b ^ a * Γ(a)) * t ^ (a - 1) * exp (-t / b)` with shape
`a > 0` and scale `b > 0`, defined via `ProbabilityTheory.gammaPDFReal a b⁻¹ t`. -/
noncomputable def gammaDensity (a b t : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal a b⁻¹ t

/-- Unfolding lemma for `gammaDensity`. -/
theorem gammaDensity_def (a b t : ℝ) :
    gammaDensity a b t = ProbabilityTheory.gammaPDFReal a b⁻¹ t :=
  rfl

/-- Explicit scale-parameter formula for `gammaDensity` on `t ≥ 0` when `1 < a` and `0 < b`. -/
theorem gammaDensity_eq_formula {a b t : ℝ} (ha : 1 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    gammaDensity a b t = (1 / (b ^ a * Real.Gamma a)) * t ^ (a - 1) * Real.exp (-t / b) := by
  rw [gammaDensity_def, TauCeti.Probability.gammaPDFReal_of_nonneg ht]
  have hb_inv : (b⁻¹) ^ a = (b ^ a)⁻¹ := Real.inv_rpow hb.le a
  rw [hb_inv]
  have hgam : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos (zero_lt_one.trans ha)).ne'
  have hbpow : b ^ a ≠ 0 := (Real.rpow_pos_of_pos hb a).ne'
  have heq_arg : -(b⁻¹ * t) = -t / b := by
    field_simp [hb.ne']
  rw [heq_arg]
  field_simp [hgam, hbpow]

/-- Nonnegativity of `gammaDensity` for `0 < a` and `0 < b`. -/
theorem gammaDensity_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 ≤ gammaDensity a b t :=
  ProbabilityTheory.gammaPDFReal_nonneg ha (inv_pos.mpr hb) t

/-- Strict positivity of `gammaDensity` on `(0, ∞)` for `0 < a` and `0 < b`. -/
theorem gammaDensity_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    0 < gammaDensity a b t :=
  ProbabilityTheory.gammaPDFReal_pos ha (inv_pos.mpr hb) ht

/-- Continuity of `gammaDensity a b` on `(0, ∞)`. -/
theorem continuousOn_gammaDensity_Ioi (a b : ℝ) :
    ContinuousOn (gammaDensity a b) (Set.Ioi 0) :=
  TauCeti.Probability.continuousOn_gammaPDFReal a b⁻¹

/-- Continuity of `gammaDensity a b` on `[0, ∞)` whenever `1 < a` and `0 < b`. -/
theorem continuousOn_gammaDensity_Ici {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    ContinuousOn (gammaDensity a b) (Set.Ici 0) := by
  have hformula : Set.EqOn (gammaDensity a b)
      (fun t ↦ (1 / (b ^ a * Real.Gamma a)) * t ^ (a - 1) * Real.exp (-t / b)) (Set.Ici 0) :=
    fun t ht ↦ gammaDensity_eq_formula ha hb ht
  refine ContinuousOn.congr ?_ hformula
  have hpow : Continuous fun t : ℝ ↦ t ^ (a - 1) :=
    Real.continuous_rpow_const (by linarith)
  have hexp : Continuous fun t : ℝ ↦ Real.exp (-t / b) :=
    Real.continuous_exp.comp (continuous_neg.div_const b)
  exact ((continuous_const.mul hpow).mul hexp).continuousOn

/-- Global Lebesgue integrability of `gammaDensity a b` for `0 < a` and `0 < b`. -/
theorem integrable_gammaDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (gammaDensity a b) :=
  TauCeti.Probability.integrable_gammaPDFReal ha (inv_pos.mpr hb)

/-- Unit `L¹(0, ∞)` normalization of `gammaDensity a b` for `0 < a` and `0 < b`. -/
theorem integral_Ioi_gammaDensity_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), gammaDensity a b t = 1 := by
  have hr : 0 < b⁻¹ := inv_pos.mpr hb
  have hwhole : ∫ t : ℝ, gammaDensity a b t = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t ↦ gammaDensity_nonneg ha hb t)
      (ProbabilityTheory.measurable_gammaPDFReal a b⁻¹).aestronglyMeasurable]
    have hlint : (∫⁻ t : ℝ, ENNReal.ofReal (gammaDensity a b t)) =
        ∫⁻ t : ℝ, ProbabilityTheory.gammaPDF a b⁻¹ t :=
      lintegral_congr fun _ ↦ rfl
    rw [hlint, ProbabilityTheory.lintegral_gammaPDF_eq_one ha hr, ENNReal.toReal_one]
  rw [← integral_Ici_eq_integral_Ioi, ← hwhole]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  simp only [Set.mem_Ici, not_le] at ht
  simp [gammaDensity, ProbabilityTheory.gammaPDFReal, not_le.mpr ht]

/-- Every finite-horizon integral `∫ t in 0..T, gammaDensity a b t` is bounded by `1`. -/
theorem integral_Icc_gammaDensity_le_one {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, gammaDensity a b t) ≤ 1 := by
  rw [intervalIntegral.integral_of_le hT, ← integral_Ioi_gammaDensity_eq_one ha hb]
  exact setIntegral_mono_set (integrable_gammaDensity ha hb).integrableOn
    (ae_of_all _ fun t ↦ gammaDensity_nonneg ha hb t)
    (Eventually.of_forall Set.Ioc_subset_Ioi_self)

/-- Distributed recovery rate `r(t) = p₀ * f₁(t)` with Gamma density `f₁`. -/
noncomputable def distributedRecovery (p₀ a₁ b₁ t : ℝ) : ℝ :=
  p₀ * gammaDensity a₁ b₁ t

/-- Distributed death rate `d(t) = (1 - p₀) * f₂(t)` with Gamma density `f₂`. -/
noncomputable def distributedDeath (p₀ a₂ b₂ t : ℝ) : ℝ :=
  (1 - p₀) * gammaDensity a₂ b₂ t

/-- Subunitarity `SubunitaryRecoveryDeathIndep` holds for the Gamma distributed recovery and death
rates whenever `p₀ ∈ [0, 1]` and the shape and scale parameters are positive. -/
theorem subunitaryRecoveryDeathIndep_distributedRecovery_distributedDeath
    {p₀ a₁ b₁ a₂ b₂ : ℝ} (hp₀_nonneg : 0 ≤ p₀) (hp₀_le : p₀ ≤ 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    SubunitaryRecoveryDeathIndep (distributedRecovery p₀ a₁ b₁) (distributedDeath p₀ a₂ b₂) := by
  rw [subunitaryRecoveryDeathIndep_shifted_iff]
  intro t ht_pos
  have ht : 0 ≤ t := ht_pos.le
  have hint₁ : IntervalIntegrable (gammaDensity a₁ b₁) volume 0 t :=
    (integrable_gammaDensity ha₁ hb₁).intervalIntegrable
  have hint₂ : IntervalIntegrable (gammaDensity a₂ b₂) volume 0 t :=
    (integrable_gammaDensity ha₂ hb₂).intervalIntegrable
  have h1 : (∫ τ in (0 : ℝ)..t, gammaDensity a₁ b₁ τ) ≤ 1 :=
    integral_Icc_gammaDensity_le_one ha₁ hb₁ ht
  have h2 : (∫ τ in (0 : ℝ)..t, gammaDensity a₂ b₂ τ) ≤ 1 :=
    integral_Icc_gammaDensity_le_one ha₂ hb₂ ht
  have hsum : (∫ τ in (0 : ℝ)..t,
      (distributedRecovery p₀ a₁ b₁ τ + distributedDeath p₀ a₂ b₂ τ)) =
      p₀ * (∫ τ in (0 : ℝ)..t, gammaDensity a₁ b₁ τ) +
        (1 - p₀) * (∫ τ in (0 : ℝ)..t, gammaDensity a₂ b₂ τ) := by
    simp only [distributedRecovery, distributedDeath]
    rw [intervalIntegral.integral_add (hint₁.const_mul p₀) (hint₂.const_mul (1 - p₀)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsum]
  nlinarith

end GammaRates

/-! ### Memory Kernels and Information Indices -/

section MemoryKernels

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun ζ : ℝ ↦ Real.exp (-r * ζ)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun ζ : ℝ ↦ r⁻¹ * ProbabilityTheory.gammaPDFReal 1 r ζ) (Set.Ioi 0) :=
    (TauCeti.Probability.integrable_gammaPDFReal zero_lt_one hr).integrableOn.const_mul r⁻¹
  have heq : Set.EqOn (fun ζ : ℝ ↦ r⁻¹ * ProbabilityTheory.gammaPDFReal 1 r ζ)
      (fun ζ : ℝ ↦ Real.exp (-r * ζ)) (Set.Ioi 0) := by
    intro ζ hζ
    dsimp only
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (le_of_lt hζ)]
    simp [inv_mul_cancel_left₀ hr.ne']
  exact hdom.congr_fun heq measurableSet_Ioi

private lemma integral_Ioi_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ ζ in Set.Ioi (0 : ℝ), Real.exp (-r * ζ) = r⁻¹ := by
  have hderiv : ∀ ζ ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -r⁻¹ * Real.exp (-r * x)) (Real.exp (-r * ζ)) ζ := by
    intro ζ _
    have h1 : HasDerivAt (fun x : ℝ ↦ -r * x) (-r) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (-r)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-r * x)) (Real.exp (-r * ζ) * -r) ζ :=
      Real.hasDerivAt_exp _ |>.comp ζ h1
    convert h2.const_mul (-r⁻¹) using 1
    field_simp [hr.ne']
  have htendInf : Tendsto (fun x : ℝ ↦ -r⁻¹ * Real.exp (-r * x)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ -r * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-r⁻¹)
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_neg_mul_Ioi hr) htendInf
  simpa using hval

/-- Exponentially fading memory kernel `K(ζ) = a * exp (-a * ζ)` with decay rate `a > 0`. -/
noncomputable def decayMemoryKernel (a ζ : ℝ) : ℝ :=
  a * Real.exp (-a * ζ)

/-- Unfolding lemma for `decayMemoryKernel`. -/
theorem decayMemoryKernel_def (a ζ : ℝ) :
    decayMemoryKernel a ζ = a * Real.exp (-a * ζ) :=
  rfl

/-- Agreement of `decayMemoryKernel a` with `ProbabilityTheory.exponentialPDFReal a` on `(0, ∞)`. -/
theorem decayMemoryKernel_eq_exponentialPDFReal {a ζ : ℝ} (hζ : 0 < ζ) :
    decayMemoryKernel a ζ = ProbabilityTheory.exponentialPDFReal a ζ := by
  simp [decayMemoryKernel, ProbabilityTheory.exponentialPDFReal, hζ.le]

/-- Nonnegativity of `decayMemoryKernel` for `0 ≤ a`. -/
theorem decayMemoryKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (ζ : ℝ) :
    0 ≤ decayMemoryKernel a ζ :=
  mul_nonneg ha (Real.exp_nonneg _)

/-- Global continuity of `decayMemoryKernel a`. -/
theorem continuous_decayMemoryKernel (a : ℝ) :
    Continuous (decayMemoryKernel a) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- Integrability of `decayMemoryKernel a` on `(0, ∞)` for `0 < a`. -/
theorem integrableOn_decayMemoryKernel_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (decayMemoryKernel a) (Set.Ioi 0) :=
  (integrableOn_exp_neg_mul_Ioi ha).const_mul a

/-- Unit `L¹(0, ∞)` normalization `∫ ζ in Set.Ioi 0, decayMemoryKernel a ζ = 1` for `0 < a`. -/
theorem integral_Ioi_decayMemoryKernel_eq_one {a : ℝ} (ha : 0 < a) :
    ∫ ζ in Set.Ioi (0 : ℝ), decayMemoryKernel a ζ = 1 := by
  simp only [decayMemoryKernel]
  rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul ha, mul_inv_cancel₀ ha.ne']

/-- Memory acquisition-decay kernel
`K(ζ) = (b * d / (d - b)) * (exp (-b * ζ) - exp (-d * ζ))` for `0 < b < d`. -/
noncomputable def acqDecayMemoryKernel (b d ζ : ℝ) : ℝ :=
  (b * d / (d - b)) * (Real.exp (-b * ζ) - Real.exp (-d * ζ))

/-- Unfolding lemma for `acqDecayMemoryKernel`. -/
theorem acqDecayMemoryKernel_def (b d ζ : ℝ) :
    acqDecayMemoryKernel b d ζ = (b * d / (d - b)) * (Real.exp (-b * ζ) - Real.exp (-d * ζ)) :=
  rfl

/-- Nonnegativity of `acqDecayMemoryKernel b d` on `[0, ∞)` for `0 ≤ b < d`. -/
theorem acqDecayMemoryKernel_nonneg {b d ζ : ℝ} (hb : 0 ≤ b) (hbd : b < d) (hζ : 0 ≤ ζ) :
    0 ≤ acqDecayMemoryKernel b d ζ := by
  have hd : 0 ≤ d := hb.trans hbd.le
  have hcoeff : 0 ≤ b * d / (d - b) := div_nonneg (mul_nonneg hb hd) (sub_nonneg.mpr hbd.le)
  have hexp : Real.exp (-d * ζ) ≤ Real.exp (-b * ζ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_nonneg hcoeff (sub_nonneg.mpr hexp)

/-- Global continuity of `acqDecayMemoryKernel b d`. -/
theorem continuous_acqDecayMemoryKernel (b d : ℝ) :
    Continuous (acqDecayMemoryKernel b d) := by
  refine continuous_const.mul (Continuous.sub ?_ ?_)
  · exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  · exact Real.continuous_exp.comp (continuous_const.mul continuous_id)

/-- Integrability of `acqDecayMemoryKernel b d` on `(0, ∞)` for `0 < b < d`. -/
theorem integrableOn_acqDecayMemoryKernel_Ioi {b d : ℝ} (hb : 0 < b) (hbd : b < d) :
    IntegrableOn (acqDecayMemoryKernel b d) (Set.Ioi 0) :=
  ((integrableOn_exp_neg_mul_Ioi hb).sub
    (integrableOn_exp_neg_mul_Ioi (hb.trans hbd))).const_mul (b * d / (d - b))

/-- Unit `L¹(0, ∞)` normalization `∫ ζ in Set.Ioi 0, acqDecayMemoryKernel b d ζ = 1` for
`0 < b < d`. -/
theorem integral_Ioi_acqDecayMemoryKernel_eq_one {b d : ℝ} (hb : 0 < b) (hbd : b < d) :
    ∫ ζ in Set.Ioi (0 : ℝ), acqDecayMemoryKernel b d ζ = 1 := by
  have hd : 0 < d := hb.trans hbd
  simp only [acqDecayMemoryKernel]
  rw [MeasureTheory.integral_const_mul,
    integral_sub (integrableOn_exp_neg_mul_Ioi hb) (integrableOn_exp_neg_mul_Ioi hd),
    integral_Ioi_exp_neg_mul hb, integral_Ioi_exp_neg_mul hd]
  have hdb : d - b ≠ 0 := sub_ne_zero.mpr hbd.ne'
  field_simp [hb.ne', hd.ne', hdb]

/-- Age-independent convolution information index `m(I)(t) = ∫ ζ in 0..t, K(ζ) * I(t - ζ)`. -/
noncomputable def memoryInfoIndex (K : ℝ → ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ζ in (0 : ℝ)..t, K ζ * I (t - ζ)

/-- Age-distributed convolution information index
`m(Φ)(a, t) = ∫ ζ in 0..t, K(a, ζ) * Φ(a, t - ζ)`. -/
noncomputable def ageMemoryInfoIndex (K : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∫ ζ in (0 : ℝ)..t, K a ζ * Φ a (t - ζ)

/-- Every continuous nonnegative Volterra memory kernel `K(a, ζ)` with `∫ ζ in 0..T, K(a, ζ) ≤ C_K`
induces a causal Lipschitz information operator `IsCausalLipschitzInfo A_max T C_K`. -/
theorem isCausalLipschitzInfo_ageMemoryInfoIndex {A_max T C_K : ℝ} (hT : 0 ≤ T)
    {K : ℝ → ℝ → ℝ}
    (hK_cont : ContinuousOn K.uncurry (Set.Icc 0 A_max ×ˢ Set.Icc 0 T))
    (hK_nonneg : ∀ a ∈ Set.Icc 0 A_max, ∀ ζ ∈ Set.Icc 0 T, 0 ≤ K a ζ)
    (hCK : 0 ≤ C_K)
    (hK_int : ∀ a ∈ Set.Icc 0 A_max, (∫ ζ in (0 : ℝ)..T, K a ζ) ≤ C_K) :
    IsCausalLipschitzInfo A_max T C_K (ageMemoryInfoIndex K) := by
  refine ⟨hCK, ?_, ?_⟩
  · intro Φ hΦ
    have heq : ageMemoryInfoIndex K Φ = fun a t ↦ ∫ ξ in (0 : ℝ)..t, K a (t - ξ) * Φ a ξ := by
      ext a t
      dsimp only [ageMemoryInfoIndex]
      have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (fun ζ ↦ K a ζ * Φ a (t - ζ)) t
      simpa only [sub_self, sub_zero, sub_sub_cancel] using hsub.symm
    rw [heq]
    exact continuousOn_volterraConv hK_cont hΦ
  · intro Φ₁ Φ₂ hΦ₁ hΦ₂ a ha t ht M hM_bound
    have hM : 0 ≤ M :=
      (abs_nonneg (Φ₁ a t - Φ₂ a t)).trans (hM_bound a ha t ⟨ht.1, le_rfl⟩)
    have hK_a_cont : ContinuousOn (fun ζ ↦ K a ζ) (Set.Icc 0 T) :=
      hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun ζ hζ ↦ ⟨ha, hζ⟩
    have hΦ₁_a_cont : ContinuousOn (fun τ ↦ Φ₁ a τ) (Set.Icc 0 T) :=
      hΦ₁.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨ha, hτ⟩
    have hΦ₂_a_cont : ContinuousOn (fun τ ↦ Φ₂ a τ) (Set.Icc 0 T) :=
      hΦ₂.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨ha, hτ⟩
    have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hshift : ContinuousOn (fun ζ ↦ t - ζ) (Set.Icc 0 t) :=
      (continuous_const.sub continuous_id).continuousOn
    have hshift_maps : Set.MapsTo (fun ζ ↦ t - ζ) (Set.Icc 0 t) (Set.Icc 0 T) :=
      fun ζ hζ ↦ ⟨sub_nonneg.mpr hζ.2, by linarith [hζ.1, ht.2]⟩
    have hterm₁_cont : ContinuousOn (fun ζ ↦ K a ζ * Φ₁ a (t - ζ)) (Set.Icc 0 t) :=
      (hK_a_cont.mono hsub_t).mul (hΦ₁_a_cont.comp hshift hshift_maps)
    have hterm₂_cont : ContinuousOn (fun ζ ↦ K a ζ * Φ₂ a (t - ζ)) (Set.Icc 0 t) :=
      (hK_a_cont.mono hsub_t).mul (hΦ₂_a_cont.comp hshift hshift_maps)
    have hsub_cont : ContinuousOn (fun ζ ↦ K a ζ * Φ₁ a (t - ζ) - K a ζ * Φ₂ a (t - ζ))
        (Set.Icc 0 t) :=
      hterm₁_cont.sub hterm₂_cont
    have hint_diff : (∫ ζ in (0 : ℝ)..t, K a ζ * Φ₁ a (t - ζ)) -
        (∫ ζ in (0 : ℝ)..t, K a ζ * Φ₂ a (t - ζ)) =
        ∫ ζ in (0 : ℝ)..t, (K a ζ * Φ₁ a (t - ζ) - K a ζ * Φ₂ a (t - ζ)) := by
      have h1 : IntervalIntegrable (fun ζ ↦ K a ζ * Φ₁ a (t - ζ)) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rwa [Set.uIcc_of_le ht.1]
      have h2 : IntervalIntegrable (fun ζ ↦ K a ζ * Φ₂ a (t - ζ)) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rwa [Set.uIcc_of_le ht.1]
      exact (intervalIntegral.integral_sub h1 h2).symm
    have hdom_cont : ContinuousOn (fun ζ ↦ K a ζ * M) (Set.Icc 0 t) :=
      (hK_a_cont.mono hsub_t).mul continuousOn_const
    have hint_sub : IntervalIntegrable (fun ζ ↦ K a ζ * Φ₁ a (t - ζ) - K a ζ * Φ₂ a (t - ζ))
        volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le ht.1]
    have hint_dom : IntervalIntegrable (fun ζ ↦ K a ζ * M) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le ht.1]
    have habs_le : |ageMemoryInfoIndex K Φ₁ a t - ageMemoryInfoIndex K Φ₂ a t| ≤
        ∫ ζ in (0 : ℝ)..t, K a ζ * M := by
      simp only [ageMemoryInfoIndex]
      rw [hint_diff]
      calc |∫ ζ in (0 : ℝ)..t, (K a ζ * Φ₁ a (t - ζ) - K a ζ * Φ₂ a (t - ζ))|
          ≤ ∫ ζ in (0 : ℝ)..t, |K a ζ * Φ₁ a (t - ζ) - K a ζ * Φ₂ a (t - ζ)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ ζ in (0 : ℝ)..t, K a ζ * M := by
            refine intervalIntegral.integral_mono_on ht.1 hint_sub.abs hint_dom fun ζ hζ ↦ ?_
            have hζT : ζ ∈ Set.Icc 0 T := ⟨hζ.1, hζ.2.trans ht.2⟩
            have htζ : t - ζ ∈ Set.Icc 0 t := ⟨sub_nonneg.mpr hζ.2, sub_le_self t hζ.1⟩
            calc |K a ζ * Φ₁ a (t - ζ) - K a ζ * Φ₂ a (t - ζ)|
                = K a ζ * |Φ₁ a (t - ζ) - Φ₂ a (t - ζ)| := by
                  rw [← mul_sub, abs_mul, abs_of_nonneg (hK_nonneg a ha ζ hζT)]
              _ ≤ K a ζ * M :=
                  mul_le_mul_of_nonneg_left (hM_bound a ha (t - ζ) htζ) (hK_nonneg a ha ζ hζT)
    have hK_le : (∫ ζ in (0 : ℝ)..t, K a ζ) ≤ ∫ ζ in (0 : ℝ)..T, K a ζ := by
      have hint_K : IntervalIntegrable (fun ζ ↦ K a ζ) volume 0 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rwa [Set.uIcc_of_le hT]
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun ζ hζ ↦
          hK_nonneg a ha ζ ⟨hζ.1.le, hζ.2⟩) hint_K
    calc |ageMemoryInfoIndex K Φ₁ a t - ageMemoryInfoIndex K Φ₂ a t|
        ≤ ∫ ζ in (0 : ℝ)..t, K a ζ * M := habs_le
      _ = (∫ ζ in (0 : ℝ)..t, K a ζ) * M := intervalIntegral.integral_mul_const M _
      _ ≤ (∫ ζ in (0 : ℝ)..T, K a ζ) * M := mul_le_mul_of_nonneg_right hK_le hM
      _ ≤ C_K * M := mul_le_mul_of_nonneg_right (hK_int a ha) hM

end MemoryKernels

/-! ### Information-Based Vaccination Probability `\mathcal{P}(m)` (`\eqref{game_eqn_2}`) -/

section VaccinationPolicy

/-- Piecewise-linear information-based vaccination probability
`\mathcal{P}(m) = k + \min\{c \max(m - m_0, 0),\, 1 - k\}`. -/
def vaccineUptakeProb (k c m₀ m : ℝ) : ℝ :=
  k + min (c * max (m - m₀) 0) (1 - k)

/-- Unfolding lemma for `vaccineUptakeProb`. -/
theorem vaccineUptakeProb_def (k c m₀ m : ℝ) :
    vaccineUptakeProb k c m₀ m = k + min (c * max (m - m₀) 0) (1 - k) :=
  rfl

/-- Below the threshold `m ≤ m₀`, `vaccineUptakeProb k c m₀ m = k` whenever `k ≤ 1`. -/
theorem vaccineUptakeProb_eq_k_of_le {k c m₀ m : ℝ} (hk : k ≤ 1) (hm : m ≤ m₀) :
    vaccineUptakeProb k c m₀ m = k := by
  have hmax : max (m - m₀) 0 = 0 := max_eq_right (sub_nonpos.mpr hm)
  simp [vaccineUptakeProb, hmax, min_eq_left (sub_nonneg.mpr hk)]

/-- Lower and upper bounds `k ≤ 𝒫(m) ≤ 1` whenever `k ≤ 1` and `0 ≤ c`. -/
theorem vaccineUptakeProb_bounds {k c m₀ m : ℝ} (hk : k ≤ 1) (hc : 0 ≤ c) :
    k ≤ vaccineUptakeProb k c m₀ m ∧ vaccineUptakeProb k c m₀ m ≤ 1 := by
  have h1 : 0 ≤ c * max (m - m₀) 0 := mul_nonneg hc (le_max_right _ _)
  have h2 : 0 ≤ 1 - k := sub_nonneg.mpr hk
  refine ⟨?_, ?_⟩
  · dsimp [vaccineUptakeProb]
    linarith [le_min h1 h2]
  · dsimp [vaccineUptakeProb]
    linarith [min_le_right (c * max (m - m₀) 0) (1 - k)]

/-- Nonnegativity `0 ≤ 𝒫(m)` whenever `0 ≤ k ≤ 1` and `0 ≤ c`. -/
theorem vaccineUptakeProb_nonneg {k c m₀ m : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hc : 0 ≤ c) :
    0 ≤ vaccineUptakeProb k c m₀ m :=
  hk0.trans (vaccineUptakeProb_bounds hk1 hc).1

/-- Saturation `𝒫(m) = 1` for sufficiently large information index
`m ≥ m₀ + (1 - k) / c` when `0 < c`. -/
theorem vaccineUptakeProb_eq_one_of_large {k c m₀ m : ℝ} (hc : 0 < c)
    (hm : m₀ + (1 - k) / c ≤ m) :
    vaccineUptakeProb k c m₀ m = 1 := by
  have hdiff : (1 - k) / c ≤ m - m₀ := by linarith
  have hmax : (1 - k) / c ≤ max (m - m₀) 0 := hdiff.trans (le_max_left _ _)
  have hmul : 1 - k ≤ c * max (m - m₀) 0 := by
    have := mul_le_mul_of_nonneg_left hmax hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  simp [vaccineUptakeProb, min_eq_right hmul]

/-- Monotonicity of `m ↦ 𝒫(m)` for `0 ≤ c`. -/
theorem monotone_vaccineUptakeProb {k c m₀ : ℝ} (hc : 0 ≤ c) :
    Monotone (vaccineUptakeProb k c m₀) := by
  intro x y hxy
  dsimp [vaccineUptakeProb]
  gcongr

/-- Global `c`-Lipschitz continuity of `m ↦ 𝒫(m)` for `0 ≤ c`. -/
theorem lipschitz_vaccineUptakeProb {k c m₀ : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    |vaccineUptakeProb k c m₀ x - vaccineUptakeProb k c m₀ y| ≤ c * |x - y| := by
  dsimp [vaccineUptakeProb]
  rw [add_sub_add_left_eq_sub]
  have hmin : |min (c * max (x - m₀) 0) (1 - k) - min (c * max (y - m₀) 0) (1 - k)| ≤
      |c * max (x - m₀) 0 - c * max (y - m₀) 0| :=
    abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
  have hmax : |max (x - m₀) 0 - max (y - m₀) 0| ≤ |x - y| := by
    have := abs_max_sub_max_le_max (x - m₀) 0 (y - m₀) 0
    simpa [sub_sub_sub_cancel_right] using this
  calc |min (c * max (x - m₀) 0) (1 - k) - min (c * max (y - m₀) 0) (1 - k)|
      ≤ |c * max (x - m₀) 0 - c * max (y - m₀) 0| := hmin
    _ = c * |max (x - m₀) 0 - max (y - m₀) 0| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    _ ≤ c * |x - y| := mul_le_mul_of_nonneg_left hmax hc

/-! ### Simulation Parameter Values -/

/-- Recovery Gamma shape parameter `a₁ = 8.06275`. -/
def simShapeRecovery : ℝ := 8.06275

/-- Recovery Gamma scale parameter `b₁ = 2.21407`. -/
def simScaleRecovery : ℝ := 2.21407

/-- Death Gamma shape parameter `a₂ = 6.00014`. -/
def simShapeDeath : ℝ := 6.00014

/-- Death Gamma scale parameter `b₂ = 2.19887`. -/
def simScaleDeath : ℝ := 2.19887

/-- Recovery fraction `p₀ = 0.97`. -/
def simRecoveryFraction : ℝ := 0.97

/-- Total population `N = 10^5`. -/
def simPopSize : ℝ := 100000

/-- Transmission coefficient `β = 0.4 / N`. -/
noncomputable def simTransmissionRate : ℝ := 0.4 / simPopSize

/-- Baseline vaccination probability `k = 0.02`. -/
def simMinVaccProb : ℝ := 0.02

/-- Information sensitivity `c = 10⁻⁴`. -/
def simInfoSensitivity : ℝ := 1e-4

/-- Information threshold `m₀ = 500`. -/
def simInfoThreshold : ℝ := 500

/-- Positivity `1 < simShapeRecovery`. -/
theorem simShapeRecovery_gt_one : 1 < simShapeRecovery := by
  norm_num [simShapeRecovery]

/-- Positivity `0 < simScaleRecovery`. -/
theorem simScaleRecovery_pos : 0 < simScaleRecovery := by
  norm_num [simScaleRecovery]

/-- Positivity `1 < simShapeDeath`. -/
theorem simShapeDeath_gt_one : 1 < simShapeDeath := by
  norm_num [simShapeDeath]

/-- Positivity `0 < simScaleDeath`. -/
theorem simScaleDeath_pos : 0 < simScaleDeath := by
  norm_num [simScaleDeath]

/-- Bound `0 ≤ simRecoveryFraction`. -/
theorem simRecoveryFraction_nonneg : 0 ≤ simRecoveryFraction := by
  norm_num [simRecoveryFraction]

/-- Bound `simRecoveryFraction ≤ 1`. -/
theorem simRecoveryFraction_le_one : simRecoveryFraction ≤ 1 := by
  norm_num [simRecoveryFraction]

/-- Bound `0 ≤ simMinVaccProb`. -/
theorem simMinVaccProb_nonneg : 0 ≤ simMinVaccProb := by
  norm_num [simMinVaccProb]

/-- Bound `simMinVaccProb ≤ 1`. -/
theorem simMinVaccProb_le_one : simMinVaccProb ≤ 1 := by
  norm_num [simMinVaccProb]

/-- Positivity `0 ≤ simInfoSensitivity`. -/
theorem simInfoSensitivity_nonneg : 0 ≤ simInfoSensitivity := by
  norm_num [simInfoSensitivity]

/-- Subunitarity `SubunitaryRecoveryDeathIndep` for the numerical simulation Gamma parameters. -/
theorem subunitaryRecoveryDeathIndep_simParams :
    SubunitaryRecoveryDeathIndep
      (distributedRecovery simRecoveryFraction simShapeRecovery simScaleRecovery)
      (distributedDeath simRecoveryFraction simShapeDeath simScaleDeath) :=
  subunitaryRecoveryDeathIndep_distributedRecovery_distributedDeath
    simRecoveryFraction_nonneg simRecoveryFraction_le_one
    (zero_lt_one.trans simShapeRecovery_gt_one) simScaleRecovery_pos
    (zero_lt_one.trans simShapeDeath_gt_one) simScaleDeath_pos

/-- Global `simInfoSensitivity`-Lipschitz bound for the numerical simulation vaccination policy. -/
theorem lipschitz_vaccineUptakeProb_simParams (x y : ℝ) :
    |vaccineUptakeProb simMinVaccProb simInfoSensitivity simInfoThreshold x -
        vaccineUptakeProb simMinVaccProb simInfoSensitivity simInfoThreshold y| ≤
      simInfoSensitivity * |x - y| :=
  lipschitz_vaccineUptakeProb simInfoSensitivity_nonneg x y

end VaccinationPolicy

end Papers.arxiv_2404_00365
