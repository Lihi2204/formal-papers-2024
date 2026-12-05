module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Sanjeev Kulkarni, H. Vincent
   Poor, Taposh Banerjee, Vahid Tarokh, "Asymptotically Optimal Change Detection for
   Unnormalized Pre- and Post-Change Distributions", arXiv:2410.14615 (v1),
   https://arxiv.org/abs/2410.14615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Tilted
public import PaperLib.Statistics.Sequential.ChangePoint

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Moments.Variance

/-!
# Core Definitions for LPA-CUSUM and Thermodynamic Integration

This module defines the mathematical objects of Adibi et al., *Asymptotically Optimal Change
Detection for Unnormalized Pre- and Post-Change Distributions* (`arXiv:2410.14615v1`), on top of
canonical `Mathlib` and `PaperLib` carriers:

- Unnormalized densities, partition functions, normalized probability measures, and KL-divergence
  bridges to `InformationTheory.klDiv` (§3.2, §4, §5.4).
- The LPA-CUSUM increment stream, test statistic `lpaCusumStat`, stopping time
  `lpaCusumStoppingTime`, and partial sums `lpaPartialSum` via
  `ProbabilityTheory.cusumProcess` and `ProbabilityTheory.cusumStoppingTime` (Algorithm 1, §4).
- Lorden's worst-case average detection delay `wadd` and Pollak's worst-case conditional average
  detection delay `cadd`, together with the equivalence between `condEssSup` and
  `essSup (ENNReal.ofReal ∘ condExp)` and the inequality `cadd ≤ wadd` (§3).
- The thermodynamic integration (TI) geometric path `tiUnnormalizedDensity`, partition function
  `tiPartitionFn`, potential `tiPotential`, potential derivative `tiPotentialDeriv`, path measure
  `tiMeasure`, importance weight `tiImportanceWeight`, and joint sampling measure
  `tiJointMeasure` on `ℝ × 𝒳` (§5.4).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory InformationTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2410_14615

/-! ### Unnormalized statistical models and normalized measures -/

section UnnormalizedModels

variable {𝒳 : Type*}

/-- Unnormalized log-density ratio `log (p₁Tilde(x) / p₀Tilde(x))`. -/
noncomputable def unnormalizedLogRatio (p₀Tilde p₁Tilde : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  Real.log (p₁Tilde x / p₀Tilde x)

/-- Definitional formula for `unnormalizedLogRatio`. -/
@[simp] theorem unnormalizedLogRatio_apply (p₀Tilde p₁Tilde : 𝒳 → ℝ) (x : 𝒳) :
    unnormalizedLogRatio p₀Tilde p₁Tilde x = Real.log (p₁Tilde x / p₀Tilde x) := by
  unfold unnormalizedLogRatio; rfl

variable [MeasurableSpace 𝒳]

/-- Partition function (normalizing constant) `Z = ∫ x, pTilde x ∂μ` of an unnormalized density. -/
noncomputable def partitionFn (μ : Measure 𝒳) (pTilde : 𝒳 → ℝ) : ℝ :=
  ∫ x, pTilde x ∂μ

/-- Definitional formula for `partitionFn`. -/
theorem partitionFn_def (μ : Measure 𝒳) (pTilde : 𝒳 → ℝ) :
    partitionFn μ pTilde = ∫ x, pTilde x ∂μ := by
  unfold partitionFn; rfl

/-- Normalized density `p(x) = pTilde(x) / Z` with respect to `μ`. -/
noncomputable def normalizedDensity (μ : Measure 𝒳) (pTilde : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  pTilde x / partitionFn μ pTilde

/-- Definitional formula for `normalizedDensity`. -/
@[simp] theorem normalizedDensity_apply (μ : Measure 𝒳) (pTilde : 𝒳 → ℝ) (x : 𝒳) :
    normalizedDensity μ pTilde x = pTilde x / partitionFn μ pTilde := by
  unfold normalizedDensity; rfl

/-- Normalized measure `P = (pTilde / Z) · μ` associated to an unnormalized density `pTilde`. -/
noncomputable def normalizedMeasure (μ : Measure 𝒳) (pTilde : 𝒳 → ℝ) : Measure 𝒳 :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (normalizedDensity μ pTilde x))

/-- Definitional formula for `normalizedMeasure`. -/
theorem normalizedMeasure_def (μ : Measure 𝒳) (pTilde : 𝒳 → ℝ) :
    normalizedMeasure μ pTilde =
      μ.withDensity (fun x ↦ ENNReal.ofReal (normalizedDensity μ pTilde x)) := by
  unfold normalizedMeasure; rfl

/-- The normalized measure is absolutely continuous with respect to the reference measure `μ`. -/
theorem normalizedMeasure_absolutelyContinuous (μ : Measure 𝒳) (pTilde : 𝒳 → ℝ) :
    normalizedMeasure μ pTilde ≪ μ := by
  rw [normalizedMeasure_def]
  exact withDensity_absolutelyContinuous μ _

/-- If `pTilde` is integrable, `μ`-a.e. nonnegative, and has strictly positive partition function
`Z = ∫ pTilde dμ > 0`, then `normalizedMeasure μ pTilde` is a probability measure. -/
theorem isProbabilityMeasure_normalizedMeasure {μ : Measure 𝒳} {pTilde : 𝒳 → ℝ}
    (hint : Integrable pTilde μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ pTilde x)
    (hZ : 0 < partitionFn μ pTilde) :
    IsProbabilityMeasure (normalizedMeasure μ pTilde) := by
  refine ⟨?_⟩
  rw [normalizedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint_div : Integrable (fun x ↦ pTilde x / partitionFn μ pTilde) μ := hint.div_const _
  have hnn_div : ∀ᵐ x ∂μ, 0 ≤ pTilde x / partitionFn μ pTilde :=
    hnn.mono fun _ hx ↦ div_nonneg hx hZ.le
  simp_rw [normalizedDensity_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_div hnn_div, integral_div, ← partitionFn_def,
    div_self hZ.ne', ENNReal.ofReal_one]

/-- Integration against `normalizedMeasure μ pTilde` scales the `μ`-integral by `pTilde / Z`. -/
theorem integral_normalizedMeasure {μ : Measure 𝒳} {pTilde : 𝒳 → ℝ}
    (hm : AEMeasurable (fun x ↦ ENNReal.ofReal (normalizedDensity μ pTilde x)) μ)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ normalizedDensity μ pTilde x) (f : 𝒳 → ℝ) :
    ∫ x, f x ∂(normalizedMeasure μ pTilde) =
      ∫ x, normalizedDensity μ pTilde x * f x ∂μ := by
  rw [normalizedMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hnn.mono fun x hx ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- Decomposition of the unnormalized log-ratio into the normalized log-likelihood ratio plus
`log (Z₁ / Z₀)`. -/
theorem unnormalizedLogRatio_eq_normalized_add {μ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {x : 𝒳} (hp₀ : 0 < p₀Tilde x) (hp₁ : 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde) :
    unnormalizedLogRatio p₀Tilde p₁Tilde x =
      Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x) +
        Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde) := by
  simp only [unnormalizedLogRatio_apply, normalizedDensity_apply]
  have h1 : 0 < p₁Tilde x / partitionFn μ p₁Tilde / (p₀Tilde x / partitionFn μ p₀Tilde) :=
    div_pos (div_pos hp₁ hZ₁) (div_pos hp₀ hZ₀)
  have h2 : 0 < partitionFn μ p₁Tilde / partitionFn μ p₀Tilde := div_pos hZ₁ hZ₀
  rw [← Real.log_mul h1.ne' h2.ne']
  congr 1
  field_simp [hZ₀.ne', hZ₁.ne', hp₀.ne']

/-- Equivalent form with `+ log (Z₀ / Z₁)` as used in Algorithm 1 and Theorem 3. -/
theorem unnormalizedLogRatio_add_log_ratio_eq_normalized {μ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {x : 𝒳} (hp₀ : 0 < p₀Tilde x) (hp₁ : 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde) :
    unnormalizedLogRatio p₀Tilde p₁Tilde x +
        Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde) =
      Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x) := by
  rw [unnormalizedLogRatio_eq_normalized_add hp₀ hp₁ hZ₀ hZ₁, add_assoc,
    ← Real.log_mul (div_pos hZ₁ hZ₀).ne' (div_pos hZ₀ hZ₁).ne']
  have hmul : partitionFn μ p₁Tilde / partitionFn μ p₀Tilde *
      (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde) = 1 := by
    field_simp [hZ₀.ne', hZ₁.ne']
  rw [hmul, Real.log_one, add_zero]

/-- Mutual absolute continuity of `normalizedMeasure μ p₁Tilde` with respect to
`normalizedMeasure μ p₀Tilde` when `p₀Tilde` is `μ`-a.e. strictly positive and `AEMeasurable`. -/
theorem normalizedMeasure_absolutelyContinuous_normalizedMeasure {μ : Measure 𝒳}
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_meas : AEMeasurable p₀Tilde μ) (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) :
    normalizedMeasure μ p₁Tilde ≪ normalizedMeasure μ p₀Tilde := by
  refine (normalizedMeasure_absolutelyContinuous μ p₁Tilde).trans ?_
  intro s hs
  set f : 𝒳 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (normalizedDensity μ p₀Tilde x)
  have hf_meas : AEMeasurable f μ := (hp₀_meas.div_const _).ennreal_ofReal
  set t := toMeasurable (μ.withDensity f) s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable _ s
  have ht_zero : (μ.withDensity f) t = 0 := by
    rw [measure_toMeasurable]; exact normalizedMeasure_def μ p₀Tilde ▸ hs
  rw [withDensity_apply _ ht_meas, lintegral_eq_zero_iff' hf_meas.restrict] at ht_zero
  have hae : ∀ᵐ x ∂μ, x ∈ t → f x = 0 := (ae_restrict_iff' ht_meas).mp ht_zero
  have hnull : μ t = 0 := by
    have hnot : ∀ᵐ x ∂μ, x ∉ t := by
      filter_upwards [hae, hp₀_pos] with x hxt hpos hmem
      have hne : f x ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (div_pos hpos hZ₀)
      exact hne (hxt hmem)
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnot
  exact measure_mono_null (subset_toMeasurable _ s) hnull

/-- Explicit Radon–Nikodym derivative between two normalized measures with positive densities. -/
theorem rnDeriv_normalizedMeasure {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_meas : AEMeasurable p₀Tilde μ) (hp₁_meas : AEMeasurable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hZ₀ : 0 < partitionFn μ p₀Tilde)
    [SigmaFinite (normalizedMeasure μ p₁Tilde)] :
    (normalizedMeasure μ p₁Tilde).rnDeriv (normalizedMeasure μ p₀Tilde) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal
        (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x) := by
  have hf₀_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (normalizedDensity μ p₀Tilde x)) μ :=
    (hp₀_meas.div_const _).ennreal_ofReal
  have hf₁_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (normalizedDensity μ p₁Tilde x)) μ :=
    (hp₁_meas.div_const _).ennreal_ofReal
  have hf₀_ne_zero : ∀ᵐ x ∂μ, ENNReal.ofReal (normalizedDensity μ p₀Tilde x) ≠ 0 :=
    hp₀_pos.mono fun x hx ↦ ENNReal.ofReal_ne_zero_iff.mpr (div_pos hx hZ₀)
  have hf₀_ne_top : ∀ᵐ x ∂μ, ENNReal.ofReal (normalizedDensity μ p₀Tilde x) ≠ ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top
  have h1 := Measure.rnDeriv_withDensity_right (normalizedMeasure μ p₁Tilde) μ
    hf₀_meas hf₀_ne_zero hf₀_ne_top
  have h2 := Measure.rnDeriv_withDensity₀ μ hf₁_meas
  filter_upwards [h1, h2, hp₀_pos] with x hx1 hx2 h0
  rw [normalizedMeasure_def μ p₀Tilde, hx1, normalizedMeasure_def μ p₁Tilde, hx2,
    normalizedDensity_apply, normalizedDensity_apply,
    ENNReal.ofReal_div_of_pos (div_pos h0 hZ₀), ENNReal.div_eq_inv_mul]

/-- Bridge from Mathlib's `InformationTheory.klDiv` on normalized measures to the integral of the
log-density ratio `∫ x, log (p₁(x) / p₀(x)) ∂P₁`. -/
theorem toReal_klDiv_normalizedMeasure {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde) :
    (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal =
      ∫ x, Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x)
        ∂(normalizedMeasure μ p₁Tilde) := by
  have : IsProbabilityMeasure (normalizedMeasure μ p₀Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have : IsProbabilityMeasure (normalizedMeasure μ p₁Tilde) :=
    isProbabilityMeasure_normalizedMeasure hp₁_int (hp₁_pos.mono fun _ h ↦ h.le) hZ₁
  have hac : normalizedMeasure μ p₁Tilde ≪ normalizedMeasure μ p₀Tilde :=
    normalizedMeasure_absolutelyContinuous_normalizedMeasure hp₀_int.aemeasurable hp₀_pos hZ₀
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  refine integral_congr_ae ?_
  have hrn := rnDeriv_normalizedMeasure hp₀_int.aemeasurable hp₁_int.aemeasurable hp₀_pos hZ₀
  filter_upwards [normalizedMeasure_absolutelyContinuous μ p₁Tilde hrn,
    normalizedMeasure_absolutelyContinuous μ p₁Tilde hp₀_pos,
    normalizedMeasure_absolutelyContinuous μ p₁Tilde hp₁_pos] with x hrx h0 h1
  have hpos : 0 ≤ normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x :=
    (div_pos (div_pos h1 hZ₁) (div_pos h0 hZ₀)).le
  simp only [llr_def, hrx, ENNReal.toReal_ofReal hpos]

end UnnormalizedModels

/-! ### LPA-CUSUM algorithm (Algorithm 1) and detection delay metrics -/

section LPACusum

variable {𝒳 Ω : Type*}

/-- Empirical oracle sample average `T_{i,n} = (1 / i) ∑_{k=0}^{i-1} Y_{k,n}` (Algorithm 1). -/
noncomputable def oracleAverage (Y : ℕ → ℕ → Ω → ℝ) (i n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range i, Y k n ω) / (i : ℝ)

/-- Definitional formula for `oracleAverage`. -/
@[simp] theorem oracleAverage_apply (Y : ℕ → ℕ → Ω → ℝ) (i n : ℕ) (ω : Ω) :
    oracleAverage Y i n ω = (∑ k ∈ Finset.range i, Y k n ω) / (i : ℝ) := by
  unfold oracleAverage; rfl

/-- Single-step LPA-CUSUM increment
`γ * log (p₁Tilde(X_n) / p₀Tilde(X_n)) + γ * T_{i,n}` (Algorithm 1, line 6). -/
noncomputable def lpaIncrement (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i n : ℕ) (ω : Ω) : ℝ :=
  γ * unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω) + γ * oracleAverage Y i n ω

/-- Definitional formula for `lpaIncrement`. -/
@[simp] theorem lpaIncrement_apply (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i n : ℕ) (ω : Ω) :
    lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω =
      γ * unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω) + γ * oracleAverage Y i n ω := by
  unfold lpaIncrement; rfl

/-- The LPA-CUSUM test statistic `Z(n)` (Algorithm 1), defined directly on top of
`ProbabilityTheory.cusumProcess`. -/
noncomputable def lpaCusumStat (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i : ℕ) : ℕ → Ω → ℝ :=
  cusumProcess (lpaIncrement p₀Tilde p₁Tilde X Y γ i)

/-- Definitional formula for `lpaCusumStat`. -/
theorem lpaCusumStat_def (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i : ℕ) :
    lpaCusumStat p₀Tilde p₁Tilde X Y γ i =
      cusumProcess (lpaIncrement p₀Tilde p₁Tilde X Y γ i) := by
  unfold lpaCusumStat; rfl

/-- At time `0`, `lpaCusumStat` is `0`. -/
@[simp] theorem lpaCusumStat_zero (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i : ℕ) (ω : Ω) :
    lpaCusumStat p₀Tilde p₁Tilde X Y γ i 0 ω = 0 := by
  rw [lpaCusumStat_def, cusumProcess_zero]

/-- Recursive update of `lpaCusumStat` (Algorithm 1, line 6). -/
@[simp] theorem lpaCusumStat_succ (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i n : ℕ) (ω : Ω) :
    lpaCusumStat p₀Tilde p₁Tilde X Y γ i (n + 1) ω =
      max (lpaCusumStat p₀Tilde p₁Tilde X Y γ i n ω +
        lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω) 0 := by
  rw [lpaCusumStat_def, cusumProcess_succ]

/-- The LPA-CUSUM stopping time `τ = inf {n : b ≤ Z(n)}` at threshold `b` (Algorithm 1 uses
`b = Real.log h`), defined directly on top of `ProbabilityTheory.cusumStoppingTime`. -/
noncomputable def lpaCusumStoppingTime (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i : ℕ) (b : ℝ) : Ω → WithTop ℕ :=
  cusumStoppingTime (lpaIncrement p₀Tilde p₁Tilde X Y γ i) b

/-- Definitional formula for `lpaCusumStoppingTime`. -/
theorem lpaCusumStoppingTime_def (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i : ℕ) (b : ℝ) :
    lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i b =
      cusumStoppingTime (lpaIncrement p₀Tilde p₁Tilde X Y γ i) b := by
  unfold lpaCusumStoppingTime; rfl

/-- Partial sum `Z_m^t = ∑_{n ∈ [m, t)} lpaIncrement ... n ω` used in the proofs of Theorems 1
and 2 (0-based half-open interval `[m, t)` corresponding to 1-based `[m + 1, t]`). -/
noncomputable def lpaPartialSum (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i m t : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.Ico m t, lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω

/-- Definitional formula for `lpaPartialSum`. -/
@[simp] theorem lpaPartialSum_apply (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i m t : ℕ) (ω : Ω) :
    lpaPartialSum p₀Tilde p₁Tilde X Y γ i m t ω =
      ∑ n ∈ Finset.Ico m t, lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω := by
  unfold lpaPartialSum; rfl

/-- Any block sum `lpaPartialSum ... m t` with `m ≤ t` is dominated by `lpaCusumStat ... t`. -/
theorem lpaPartialSum_le_lpaCusumStat (p₀Tilde p₁Tilde : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → ℕ → Ω → ℝ) (γ : ℝ) (i : ℕ) {m t : ℕ} (hmt : m ≤ t) (ω : Ω) :
    lpaPartialSum p₀Tilde p₁Tilde X Y γ i m t ω ≤
      lpaCusumStat p₀Tilde p₁Tilde X Y γ i t ω := by
  rw [lpaCusumStat_def, cusumProcess_eq_sup'_sum_Ico, lpaPartialSum_apply]
  exact Finset.le_sup' (fun k ↦ ∑ j ∈ Finset.Ico k t, lpaIncrement p₀Tilde p₁Tilde X Y γ i j ω)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hmt))

end LPACusum

section DelayMetrics

variable {Ω : Type*}

/-- Post-change excess `(τ - ν + 1)^+` in `ℝ≥0∞`, avoiding totalized `untopA` values when `τ = ⊤`.
For `τ ω ≥ ν`, this equals `(τ ω - ν) + 1`; for `τ ω < ν`, it equals `0`. -/
noncomputable def delayExcessENN (ν : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  if (ν : WithTop ℕ) ≤ τ ω then ENat.toENNReal (τ ω - (ν : WithTop ℕ)) + 1 else 0

/-- Definitional formula for `delayExcessENN`. -/
@[simp] theorem delayExcessENN_apply (ν : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    delayExcessENN ν τ ω =
      if (ν : WithTop ℕ) ≤ τ ω then ENat.toENNReal (τ ω - (ν : WithTop ℕ)) + 1 else 0 := by
  unfold delayExcessENN; rfl

/-- Post-change conditional delay `(τ - ν)` in `ℝ≥0∞` (evaluated on `{τ ≥ ν}`). -/
noncomputable def condDelayENN (ν : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENat.toENNReal (τ ω - (ν : WithTop ℕ))

/-- Definitional formula for `condDelayENN`. -/
@[simp] theorem condDelayENN_apply (ν : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    condDelayENN ν τ ω = ENat.toENNReal (τ ω - (ν : WithTop ℕ)) := by
  unfold condDelayENN; rfl

variable {mΩ : MeasurableSpace Ω}

/-- Essential supremum of conditional expectation `essSup E[f | m]` in `ℝ≥0∞`, characterized
variationally as `inf {c : ℝ≥0∞ | ∀ A ∈ m, ∫⁻_A f dμ ≤ c * μ A}`. -/
noncomputable def condEssSup (m : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
    (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, f ω ∂μ ≤ c * μ A}

/-- Definitional formula for `condEssSup`. -/
theorem condEssSup_def (m : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (f : Ω → ℝ≥0∞) :
    condEssSup m μ f =
      sInf {c : ℝ≥0∞ | ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, f ω ∂μ ≤ c * μ A} := by
  unfold condEssSup; rfl

/-- Upper bound criterion for `condEssSup`. -/
theorem condEssSup_le {m : MeasurableSpace Ω} {μ : @Measure Ω mΩ} {f : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, f ω ∂μ ≤ c * μ A) :
    condEssSup m μ f ≤ c := by
  rw [condEssSup_def]
  exact sInf_le hc

/-- For every `m`-measurable set `A` under a finite measure `μ`,
`∫⁻_A f dμ ≤ condEssSup m μ f * μ A`. -/
theorem setLIntegral_le_condEssSup_mul {m : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsFiniteMeasure μ] {f : Ω → ℝ≥0∞} {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, f ω ∂μ ≤ condEssSup m μ f * μ A := by
  by_cases hμA : μ A = 0
  · simp [hμA, setLIntegral_measure_zero A f hμA]
  · have htop : μ A ≠ ⊤ := measure_ne_top μ A
    rw [← ENNReal.div_le_iff hμA htop, condEssSup_def]
    exact le_sInf fun c hc ↦ (ENNReal.div_le_iff hμA htop).mpr (hc A hA)

/-- Equivalence between `condEssSup` and Mathlib's `essSup (ENNReal.ofReal ∘ condExp)` for
nonnegative integrable real functions. -/
theorem condEssSup_ofReal_eq_essSup_condExp {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf_int : Integrable f μ) (hf_nn : ∀ᵐ ω ∂μ, 0 ≤ f ω) :
    condEssSup m μ (fun ω ↦ ENNReal.ofReal (f ω)) =
      essSup (fun ω ↦ ENNReal.ofReal (μ[f | m] ω)) μ := by
  have hce_nn : ∀ᵐ ω ∂μ, 0 ≤ μ[f | m] ω := condExp_nonneg hf_nn
  refine le_antisymm ?_ ?_
  · refine condEssSup_le fun A hA ↦ ?_
    have hset : ∫⁻ ω in A, ENNReal.ofReal (f ω) ∂μ =
        ∫⁻ ω in A, ENNReal.ofReal (μ[f | m] ω) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_restrict_of_ae hf_nn),
        ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
          (ae_restrict_of_ae hce_nn),
        setIntegral_condExp hm hf_int hA]
    rw [hset]
    calc ∫⁻ ω in A, ENNReal.ofReal (μ[f | m] ω) ∂μ
        ≤ ∫⁻ _ in A, essSup (fun ω ↦ ENNReal.ofReal (μ[f | m] ω)) μ ∂μ :=
          setLIntegral_mono_ae' (hm A hA)
            (Filter.Eventually.mono ae_le_essSup fun _ h _ ↦ h)
      _ = essSup (fun ω ↦ ENNReal.ofReal (μ[f | m] ω)) μ * μ A := by simp
  · refine essSup_le_of_ae_le _ ?_
    set c := condEssSup m μ (fun ω ↦ ENNReal.ofReal (f ω))
    rcases eq_or_ne c ⊤ with hc | hc
    · exact Eventually.of_forall fun _ ↦ hc ▸ le_top
    · change ∀ᵐ ω ∂μ, ENNReal.ofReal (μ[f | m] ω) ≤ c
      rw [ae_iff]
      have hdecomp : {ω | ¬ ENNReal.ofReal (μ[f | m] ω) ≤ c} =
          ⋃ n : ℕ, {ω | c + ((n : ℝ≥0∞) + 1)⁻¹ < ENNReal.ofReal (μ[f | m] ω)} := by
        ext ω
        simp only [mem_ofPred_eq, not_le, mem_iUnion]
        constructor
        · intro hlt
          obtain ⟨r, hr1, hr2⟩ := exists_between hlt
          have hsub : 0 < r - c := tsub_pos_of_lt hr1
          obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hsub.ne'
          refine ⟨n, lt_of_le_of_lt ?_ hr2⟩
          have hle : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := by
            rcases eq_or_ne n 0 with rfl | hn0
            · simp
            · exact ENNReal.inv_le_inv.mpr (le_add_right le_rfl)
          calc c + ((n : ℝ≥0∞) + 1)⁻¹ ≤ c + (n : ℝ≥0∞)⁻¹ := add_le_add_right hle c
            _ ≤ c + (r - c) := add_le_add_right hn.le c
            _ = r := add_tsub_cancel_of_le hr1.le
        · rintro ⟨n, hn⟩
          exact lt_of_le_of_lt le_self_add hn
      rw [hdecomp]
      refine measure_iUnion_null fun n ↦ ?_
      set A := {ω | c + ((n : ℝ≥0∞) + 1)⁻¹ < ENNReal.ofReal (μ[f | m] ω)}
      have hA_meas : MeasurableSet[m] A :=
        measurableSet_lt measurable_const
          (stronglyMeasurable_condExp.measurable.ennreal_ofReal)
      have hupper : ∫⁻ ω in A, ENNReal.ofReal (μ[f | m] ω) ∂μ ≤ c * μ A := by
        have hset : ∫⁻ ω in A, ENNReal.ofReal (μ[f | m] ω) ∂μ =
            ∫⁻ ω in A, ENNReal.ofReal (f ω) ∂μ := by
          rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
              (ae_restrict_of_ae hce_nn),
            ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_restrict_of_ae hf_nn),
            setIntegral_condExp hm hf_int hA_meas]
        rw [hset]
        exact setLIntegral_le_condEssSup_mul hA_meas
      have hlower : (c + ((n : ℝ≥0∞) + 1)⁻¹) * μ A ≤
          ∫⁻ ω in A, ENNReal.ofReal (μ[f | m] ω) ∂μ := by
        calc (c + ((n : ℝ≥0∞) + 1)⁻¹) * μ A
            = ∫⁻ _ in A, (c + ((n : ℝ≥0∞) + 1)⁻¹) ∂μ := by simp
          _ ≤ ∫⁻ ω in A, ENNReal.ofReal (μ[f | m] ω) ∂μ :=
              setLIntegral_mono' (hm A hA_meas) fun ω hω ↦ le_of_lt hω
      have hmul : (c + ((n : ℝ≥0∞) + 1)⁻¹) * μ A ≤ c * μ A := hlower.trans hupper
      by_contra hμA
      have hpos : 0 < ((n : ℝ≥0∞) + 1)⁻¹ :=
        ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
      have hfin : c * μ A ≠ ⊤ := ENNReal.mul_ne_top hc (measure_ne_top μ A)
      have hlt : c * μ A < (c + ((n : ℝ≥0∞) + 1)⁻¹) * μ A := by
        rw [add_mul]
        exact ENNReal.lt_add_right hfin (ENNReal.mul_pos hpos.ne' hμA).ne'
      exact hlt.not_ge hmul

/-- Lorden's worst-case average detection delay `L_WADD(τ)` (§3):
`sup_{ν ≥ 1} essSup E_ν[(τ - ν + 1)^+ | ℱ_{ν - 1}]` in `ℝ≥0∞`. -/
noncomputable def wadd (Q : ℕ → @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ)
    (τ : Ω → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ (ν : ℕ) (_ : 1 ≤ ν), condEssSup (ℱ (ν - 1)) (Q ν) (delayExcessENN ν τ)

/-- Definitional formula for `wadd`. -/
theorem wadd_def (Q : ℕ → @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ) (τ : Ω → WithTop ℕ) :
    wadd Q ℱ τ =
      ⨆ (ν : ℕ) (_ : 1 ≤ ν), condEssSup (ℱ (ν - 1)) (Q ν) (delayExcessENN ν τ) := by
  unfold wadd; rfl

/-- Pollak's worst-case conditional average detection delay `L_CADD(τ)` (§3):
`sup_{ν ≥ 1} E_ν[τ - ν | τ ≥ ν]` in `ℝ≥0∞`. -/
noncomputable def cadd (Q : ℕ → @Measure Ω mΩ) (τ : Ω → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ (ν : ℕ) (_ : 1 ≤ ν),
    (∫⁻ ω in {ω | (ν : WithTop ℕ) ≤ τ ω}, condDelayENN ν τ ω ∂(Q ν)) /
      Q ν {ω | (ν : WithTop ℕ) ≤ τ ω}

/-- Definitional formula for `cadd`. -/
theorem cadd_def (Q : ℕ → @Measure Ω mΩ) (τ : Ω → WithTop ℕ) :
    cadd Q τ =
      ⨆ (ν : ℕ) (_ : 1 ≤ ν),
        (∫⁻ ω in {ω | (ν : WithTop ℕ) ≤ τ ω}, condDelayENN ν τ ω ∂(Q ν)) /
          Q ν {ω | (ν : WithTop ℕ) ≤ τ ω} := by
  unfold cadd; rfl

/-- Pollak's `L_CADD(τ)` is bounded above by Lorden's `L_WADD(τ)` for every `ℱ`-stopping time `τ`
under finite measures `Q ν`. -/
theorem cadd_le_wadd {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsFiniteMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    cadd Q τ ≤ wadd Q ℱ τ := by
  rw [cadd_def, wadd_def]
  refine iSup₂_le fun ν hν ↦ ?_
  set A := {ω | (ν : WithTop ℕ) ≤ τ ω}
  have hA_eq : A = {ω | τ ω ≤ ((ν - 1 : ℕ) : WithTop ℕ)}ᶜ := by
    ext ω
    simp only [A, mem_ofPred_eq, mem_compl_iff, not_le]
    cases h : τ ω with
    | top => simp
    | coe k =>
      change (ν : WithTop ℕ) ≤ (k : WithTop ℕ) ↔ ((ν - 1 : ℕ) : WithTop ℕ) < (k : WithTop ℕ)
      norm_cast
      omega
  have hA_meas : MeasurableSet[ℱ (ν - 1)] A := by
    rw [hA_eq]
    exact (hτ (ν - 1)).compl
  have hle : ∫⁻ ω in A, condDelayENN ν τ ω ∂(Q ν) ≤
      condEssSup (ℱ (ν - 1)) (Q ν) (delayExcessENN ν τ) * Q ν A := by
    calc ∫⁻ ω in A, condDelayENN ν τ ω ∂(Q ν)
        ≤ ∫⁻ ω in A, delayExcessENN ν τ ω ∂(Q ν) := by
          refine setLIntegral_mono' (ℱ.le (ν - 1) A hA_meas) fun ω hω ↦ ?_
          have hω' : (ν : WithTop ℕ) ≤ τ ω := hω
          simp only [condDelayENN_apply, delayExcessENN_apply, hω', ↓reduceIte]
          exact le_self_add
      _ ≤ condEssSup (ℱ (ν - 1)) (Q ν) (delayExcessENN ν τ) * Q ν A :=
          setLIntegral_le_condEssSup_mul hA_meas
  refine (ENNReal.div_le_of_le_mul hle).trans ?_
  exact le_iSup₂_of_le ν hν le_rfl

/-- Lower bound on `cadd` from the immediate-change point `ν = 1` when `τ ≥ 1` everywhere. -/
theorem lintegral_sub_one_le_cadd {Q : ℕ → @Measure Ω mΩ} [IsProbabilityMeasure (Q 1)]
    {τ : Ω → WithTop ℕ} (h1 : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) :
    ∫⁻ ω, ENat.toENNReal (τ ω - (1 : WithTop ℕ)) ∂(Q 1) ≤ cadd Q τ := by
  have huniv : {ω | ((1 : ℕ) : WithTop ℕ) ≤ τ ω} = Set.univ := by
    ext ω; simpa using h1 ω
  rw [cadd_def]
  refine le_iSup₂_of_le 1 le_rfl ?_
  rw [huniv, Measure.restrict_univ, measure_univ, div_one]
  simp [condDelayENN_apply]

end DelayMetrics

/-! ### Thermodynamic integration (TI) geometric path and joint measure (§5.4) -/

section ThermodynamicIntegrationDefs

variable {𝒳 : Type*}

/-- Unnormalized geometric-path density `p̃_β(x) = p̃₁(x)^β * p̃₀(x)^(1 - β)` (§5.4.2, eq. 9). -/
noncomputable def tiUnnormalizedDensity (p₀Tilde p₁Tilde : 𝒳 → ℝ) (β : ℝ) (x : 𝒳) : ℝ :=
  p₁Tilde x ^ β * p₀Tilde x ^ (1 - β)

/-- Definitional formula for `tiUnnormalizedDensity`. -/
@[simp] theorem tiUnnormalizedDensity_apply (p₀Tilde p₁Tilde : 𝒳 → ℝ) (β : ℝ) (x : 𝒳) :
    tiUnnormalizedDensity p₀Tilde p₁Tilde β x = p₁Tilde x ^ β * p₀Tilde x ^ (1 - β) := by
  unfold tiUnnormalizedDensity; rfl

/-- Potential `U_β(x) = log p̃_β(x)` (§5.4.2). -/
noncomputable def tiPotential (p₀Tilde p₁Tilde : 𝒳 → ℝ) (β : ℝ) (x : 𝒳) : ℝ :=
  Real.log (tiUnnormalizedDensity p₀Tilde p₁Tilde β x)

/-- Definitional formula for `tiPotential`. -/
@[simp] theorem tiPotential_apply (p₀Tilde p₁Tilde : 𝒳 → ℝ) (β : ℝ) (x : 𝒳) :
    tiPotential p₀Tilde p₁Tilde β x = Real.log (p₁Tilde x ^ β * p₀Tilde x ^ (1 - β)) := by
  unfold tiPotential tiUnnormalizedDensity; rfl

/-- Potential derivative `U'_β(x) = ∂U_β(x)/∂β = log (p̃₁(x) / p̃₀(x))` (§5.4.2). -/
noncomputable def tiPotentialDeriv (p₀Tilde p₁Tilde : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  unnormalizedLogRatio p₀Tilde p₁Tilde x

/-- Definitional formula for `tiPotentialDeriv`. -/
@[simp] theorem tiPotentialDeriv_apply (p₀Tilde p₁Tilde : 𝒳 → ℝ) (x : 𝒳) :
    tiPotentialDeriv p₀Tilde p₁Tilde x = Real.log (p₁Tilde x / p₀Tilde x) := by
  unfold tiPotentialDeriv unnormalizedLogRatio; rfl

/-- Importance weight `w(x) = p̃₁(x) / p̃₀(x)` (§5.4.3). -/
noncomputable def tiImportanceWeight (p₀Tilde p₁Tilde : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  p₁Tilde x / p₀Tilde x

/-- Definitional formula for `tiImportanceWeight`. -/
@[simp] theorem tiImportanceWeight_apply (p₀Tilde p₁Tilde : 𝒳 → ℝ) (x : 𝒳) :
    tiImportanceWeight p₀Tilde p₁Tilde x = p₁Tilde x / p₀Tilde x := by
  unfold tiImportanceWeight; rfl

/-- Pointwise identity `p̃_β(x) = p̃₀(x) * exp (β * U'(x))` for positive densities. -/
theorem tiUnnormalizedDensity_eq_mul_exp {p₀Tilde p₁Tilde : 𝒳 → ℝ} {x : 𝒳}
    (hp₀ : 0 < p₀Tilde x) (hp₁ : 0 < p₁Tilde x) (β : ℝ) :
    tiUnnormalizedDensity p₀Tilde p₁Tilde β x =
      p₀Tilde x * Real.exp (β * tiPotentialDeriv p₀Tilde p₁Tilde x) := by
  simp only [tiUnnormalizedDensity_apply, tiPotentialDeriv_apply]
  rw [Real.rpow_def_of_pos hp₁, Real.rpow_def_of_pos hp₀, Real.log_div hp₁.ne' hp₀.ne',
    ← Real.exp_add]
  have h0 : p₀Tilde x = Real.exp (Real.log (p₀Tilde x)) := (Real.exp_log hp₀).symm
  conv_rhs => arg 1; rw [h0]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Pointwise identity `p̃_β(x) = p̃₀(x) * w(x)^β` for positive densities. -/
theorem tiUnnormalizedDensity_eq_mul_weight_rpow {p₀Tilde p₁Tilde : 𝒳 → ℝ} {x : 𝒳}
    (hp₀ : 0 < p₀Tilde x) (hp₁ : 0 < p₁Tilde x) (β : ℝ) :
    tiUnnormalizedDensity p₀Tilde p₁Tilde β x =
      p₀Tilde x * tiImportanceWeight p₀Tilde p₁Tilde x ^ β := by
  rw [tiUnnormalizedDensity_eq_mul_exp hp₀ hp₁ β, tiImportanceWeight_apply,
    Real.rpow_def_of_pos (div_pos hp₁ hp₀), tiPotentialDeriv_apply, mul_comm β]

/-- Endpoint `tiUnnormalizedDensity ... 0 x = p₀Tilde x` for positive densities. -/
theorem tiUnnormalizedDensity_zero {p₀Tilde p₁Tilde : 𝒳 → ℝ} {x : 𝒳}
    (hp₀ : 0 < p₀Tilde x) (hp₁ : 0 < p₁Tilde x) :
    tiUnnormalizedDensity p₀Tilde p₁Tilde 0 x = p₀Tilde x := by
  rw [tiUnnormalizedDensity_eq_mul_exp hp₀ hp₁ 0]; simp

/-- Endpoint `tiUnnormalizedDensity ... 1 x = p₁Tilde x` for positive densities. -/
theorem tiUnnormalizedDensity_one {p₀Tilde p₁Tilde : 𝒳 → ℝ} {x : 𝒳}
    (hp₀ : 0 < p₀Tilde x) (hp₁ : 0 < p₁Tilde x) :
    tiUnnormalizedDensity p₀Tilde p₁Tilde 1 x = p₁Tilde x := by
  rw [tiUnnormalizedDensity_eq_mul_exp hp₀ hp₁ 1, one_mul, tiPotentialDeriv_apply,
    Real.exp_log (div_pos hp₁ hp₀), mul_div_cancel₀ _ hp₀.ne']

/-- The derivative of `β ↦ tiPotential p₀Tilde p₁Tilde β x` equals `tiPotentialDeriv` (constant
in `β`, so `U'' = 0`). -/
theorem hasDerivAt_tiPotential {p₀Tilde p₁Tilde : 𝒳 → ℝ} {x : 𝒳}
    (hp₀ : 0 < p₀Tilde x) (hp₁ : 0 < p₁Tilde x) (β : ℝ) :
    HasDerivAt (fun b ↦ tiPotential p₀Tilde p₁Tilde b x)
      (tiPotentialDeriv p₀Tilde p₁Tilde x) β := by
  have hfun : (fun b ↦ tiPotential p₀Tilde p₁Tilde b x) =
      fun b ↦ Real.log (p₀Tilde x) + b * tiPotentialDeriv p₀Tilde p₁Tilde x := by
    ext b
    rw [tiPotential_apply, ← tiUnnormalizedDensity_apply,
      tiUnnormalizedDensity_eq_mul_exp hp₀ hp₁ b,
      Real.log_mul hp₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hfun]
  have h := ((hasDerivAt_id β).mul_const (tiPotentialDeriv p₀Tilde p₁Tilde x)).const_add
    (Real.log (p₀Tilde x))
  simpa only [id_eq, one_mul] using h

variable [MeasurableSpace 𝒳]

/-- Geometric-path partition function `Z_β = ∫ p̃_β(x) dμ(x)` (§5.4.2, eq. 9). -/
noncomputable def tiPartitionFn (μ : Measure 𝒳) (p₀Tilde p₁Tilde : 𝒳 → ℝ) (β : ℝ) : ℝ :=
  partitionFn μ (tiUnnormalizedDensity p₀Tilde p₁Tilde β)

/-- Definitional formula for `tiPartitionFn`. -/
theorem tiPartitionFn_def (μ : Measure 𝒳) (p₀Tilde p₁Tilde : 𝒳 → ℝ) (β : ℝ) :
    tiPartitionFn μ p₀Tilde p₁Tilde β = ∫ x, p₁Tilde x ^ β * p₀Tilde x ^ (1 - β) ∂μ := by
  unfold tiPartitionFn partitionFn tiUnnormalizedDensity; rfl

/-- Normalized path probability measure `P_β` along the geometric path (§5.4.2). -/
noncomputable def tiMeasure (μ : Measure 𝒳) (p₀Tilde p₁Tilde : 𝒳 → ℝ) (β : ℝ) : Measure 𝒳 :=
  normalizedMeasure μ (tiUnnormalizedDensity p₀Tilde p₁Tilde β)

/-- Definitional formula for `tiMeasure`. -/
theorem tiMeasure_def (μ : Measure 𝒳) (p₀Tilde p₁Tilde : 𝒳 → ℝ) (β : ℝ) :
    tiMeasure μ p₀Tilde p₁Tilde β =
      normalizedMeasure μ (tiUnnormalizedDensity p₀Tilde p₁Tilde β) := by
  unfold tiMeasure; rfl

/-- Uniform probability measure on `[0, 1]` for inverse temperature `β ~ U([0, 1])`. -/
noncomputable def unitIntervalUniform : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional formula for `unitIntervalUniform`. -/
theorem unitIntervalUniform_def :
    unitIntervalUniform = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  unfold unitIntervalUniform; rfl

/-- `unitIntervalUniform` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_unitIntervalUniform : IsProbabilityMeasure unitIntervalUniform := by
  refine ⟨?_⟩
  simp [unitIntervalUniform, Real.volume_Icc]

/-- Joint sampling measure on `ℝ × 𝒳` with `β ~ Uniform([0, 1])` and `X | β ~ P_β`, defined via
the explicit Radon–Nikodym density `exp (β * U'(x)) / mgf U' P₀ β` with respect to
`unitIntervalUniform × P₀`. -/
noncomputable def tiJointMeasure (μ : Measure 𝒳) (p₀Tilde p₁Tilde : 𝒳 → ℝ) : Measure (ℝ × 𝒳) :=
  let P₀ := normalizedMeasure μ p₀Tilde
  let U' := tiPotentialDeriv p₀Tilde p₁Tilde
  (unitIntervalUniform.prod P₀).withDensity
    (fun p ↦ ENNReal.ofReal (Real.exp (p.1 * U' p.2) / mgf U' P₀ p.1))

/-- Definitional formula for `tiJointMeasure`. -/
theorem tiJointMeasure_def (μ : Measure 𝒳) (p₀Tilde p₁Tilde : 𝒳 → ℝ) :
    tiJointMeasure μ p₀Tilde p₁Tilde =
      (unitIntervalUniform.prod (normalizedMeasure μ p₀Tilde)).withDensity
        (fun p ↦ ENNReal.ofReal
          (Real.exp (p.1 * tiPotentialDeriv p₀Tilde p₁Tilde p.2) /
            mgf (tiPotentialDeriv p₀Tilde p₁Tilde) (normalizedMeasure μ p₀Tilde) p.1)) := by
  unfold tiJointMeasure; rfl

end ThermodynamicIntegrationDefs

end Papers.arxiv_2410_14615
