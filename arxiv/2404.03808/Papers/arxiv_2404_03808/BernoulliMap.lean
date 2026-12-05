module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián H. Zanette, Inés Samengo, "The
   Emergence of the Normal Distribution in Deterministic Chaotic Maps", arXiv:2404.03808 (v1),
   https://arxiv.org/abs/2404.03808v1, DOI: https://doi.org/10.3390/e26010051. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2404_03808.Definitions
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Generalized Bernoulli Map: Invariant Measure, Variance, and KLD Convergence

Formalizes Section 3 and the Bernoulli part of Appendix A of
Zanette and Samengo, *The Emergence of the Normal Distribution in Deterministic Chaotic Maps*
(`arXiv:2404.03808v1`).

## Main declarations

- `bernoulliDensity`, `densityMeasure_bernoulliDensity`, `isInvariantDensity_bernoulli`,
  `densityMean_bernoulliDensity`, `densityVariance_bernoulliDensity`: uniform invariant density on
  `[0, 1)` for `Dynamics.betaMap (m : ℝ)` (`m ≥ 2`), identification with
  `TauCeti.Probability.uniformMeasure 0 1` and `Dynamics.parryMeasure (m : ℝ)`, mean `1 / 2`, and
  variance `1 / 12`.
- `lyapunovExponent_betaMap`: Lyapunov exponent `\ln m` of `Dynamics.betaMap (m : ℝ)`.
- `betaMap_iterate_eq_fract_of_mem_Ico`, `betaMap_iterate_on_subinterval`: explicit piecewise-linear
  formula for the `k`-th iterate on `[j / m^k, (j + 1) / m^k)`.
- `autocovariance_betaMap`: exact lag-`k` autocovariance `(1 / 12) * m⁻¹ ^ k`.
- `sumVariance_betaMap`, `bernoulliN0`, `sumVariance_betaMap_sub_asympApprox`,
  `tendsto_sumVariance_betaMap`: exact finite-`N` variance of `s_N`, large-`N` expansion with
  `N₀ = 2m / (m² - 1)`, and asymptotic limit `(1 / 12) * (m + 1) / (m - 1)`.
- `bernoulliAsympStd`, `bernoulliFiniteStd`, `klDivBase2_bernoulli_gaussian`,
  `klDivBase2_bernoulli_gaussian_sub_bound`, `klDivBase2_bernoulli_gaussian_isLittleO`: exact
  second-stage Gaussian KLD and its `O(N⁻³)` / `o(N⁻²)` asymptotic expansion.

## Source correspondence

- Equation `(\ref{Bernoulli})`: `Dynamics.betaMap (m : ℝ)`, `bernoulliMap`.
- Equation `(\ref{rhoB})`: `bernoulliDensity`, `isInvariantDensity_bernoulli`,
  `densityMean_bernoulliDensity`, `densityVariance_bernoulliDensity`.
- Equations `(\ref{appA1})`–`(\ref{appA3})`: `autocovariance_betaMap_eq_integral_mul_sub_sq`,
  `betaMap_iterate_on_subinterval`, `autocovariance_betaMap`.
- Equations `(\ref{sigmasB})`–`(\ref{eq:sigdeene})`: `sumVariance_betaMap`, `bernoulliN0`,
  `sumVariance_betaMap_sub_asympApprox`, `tendsto_sumVariance_betaMap`.
- Equation `(\ref{eq:predicciongaussiana})`: `klDivBase2_bernoulli_gaussian`,
  `klDivBase2_bernoulli_gaussian_sub_bound`, `klDivBase2_bernoulli_gaussian_isLittleO`,
  `klDivBase2_bernoulli_coeff_two`.
-/

public section

namespace Papers.arxiv_2404_03808

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology
open scoped ENNReal NNReal BigOperators

section BernoulliInvariantMeasure

/-- The generalized Bernoulli map `x ↦ {m x}` (`\ref{Bernoulli}`), defined directly as
`Dynamics.betaMap (m : ℝ)`. -/
noncomputable abbrev bernoulliMap (m : ℕ) : ℝ → ℝ := Dynamics.betaMap (m : ℝ)

theorem bernoulliMap_eq_betaMap (m : ℕ) : bernoulliMap m = Dynamics.betaMap (m : ℝ) := by rfl

theorem bernoulliMap_apply (m : ℕ) (x : ℝ) : bernoulliMap m x = Int.fract ((m : ℝ) * x) := by rfl

/-- Uniform invariant probability density `ρ_x = 1_{[0, 1)}` of the Bernoulli map (`\ref{rhoB}`).
-/
noncomputable def bernoulliDensity : ℝ → ℝ := Set.indicator (Set.Ico 0 1) 1

theorem bernoulliDensity_def : bernoulliDensity = Set.indicator (Set.Ico 0 1) 1 := by rfl

@[simp]
theorem bernoulliDensity_apply (x : ℝ) :
    bernoulliDensity x = if x ∈ Set.Ico (0 : ℝ) 1 then 1 else 0 := by
  simp [bernoulliDensity_def, Set.indicator_apply]

theorem bernoulliDensity_nonneg (x : ℝ) : 0 ≤ bernoulliDensity x := by
  simp only [bernoulliDensity_apply]; split_ifs <;> norm_num

theorem measurable_bernoulliDensity : Measurable bernoulliDensity :=
  measurable_const.indicator measurableSet_Ico

theorem integrable_bernoulliDensity : Integrable bernoulliDensity :=
  (integrableOn_const (hs := by simp) (hC := by simp)).integrable_indicator measurableSet_Ico

theorem integral_bernoulliDensity : ∫ x, bernoulliDensity x = 1 := by
  rw [bernoulliDensity_def, integral_indicator measurableSet_Ico]; simp [Real.volume_real_Ico]

/-- `densityMeasure bernoulliDensity` is Lebesgue measure restricted to `[0, 1)`. -/
theorem densityMeasure_bernoulliDensity :
    densityMeasure bernoulliDensity = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  have hfn :
      (fun x ↦ ENNReal.ofReal (bernoulliDensity x)) = Set.indicator (Set.Ico 0 1) 1 := by
    ext x; simp only [bernoulliDensity_apply, Set.indicator_apply, Pi.one_apply]; split_ifs <;> simp
  rw [densityMeasure_def, hfn, withDensity_indicator_one measurableSet_Ico]

/-- `volume.restrict (Set.Ico (0 : ℝ) 1)` equals `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem volume_restrict_Ico_zero_one_eq_uniformMeasure :
    volume.restrict (Set.Ico (0 : ℝ) 1) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ico_ae_eq_Ioc

/-- `densityMeasure bernoulliDensity` coincides with `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem densityMeasure_bernoulliDensity_eq_uniformMeasure :
    densityMeasure bernoulliDensity = TauCeti.Probability.uniformMeasure 0 1 :=
  densityMeasure_bernoulliDensity.trans volume_restrict_Ico_zero_one_eq_uniformMeasure

/-- For `m ≥ 2`, `densityMeasure bernoulliDensity` coincides with `Dynamics.parryMeasure m`. -/
theorem densityMeasure_bernoulliDensity_eq_parryMeasure {m : ℕ} (hm : 2 ≤ m) :
    densityMeasure bernoulliDensity = Dynamics.parryMeasure (m : ℝ) :=
  densityMeasure_bernoulliDensity.trans (Dynamics.parryMeasure_natCast hm).symm

/-- For `m ≥ 2`, `Dynamics.betaMap (m : ℝ)` preserves Lebesgue measure on `[0, 1)`. -/
theorem measurePreserving_betaMap_Ico {m : ℕ} (hm : 2 ≤ m) :
    MeasurePreserving (Dynamics.betaMap (m : ℝ))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  rw [← Dynamics.parryMeasure_natCast hm]
  exact Dynamics.measurePreserving_betaMap_parryMeasure hm1

/-- `bernoulliDensity` is an invariant probability density for `Dynamics.betaMap (m : ℝ)` whenever
`m ≥ 2` (`\ref{rhoB}`). -/
theorem isInvariantDensity_bernoulli {m : ℕ} (hm : 2 ≤ m) :
    IsInvariantDensity (Dynamics.betaMap (m : ℝ)) bernoulliDensity := by
  refine ⟨bernoulliDensity_nonneg, integrable_bernoulliDensity, integral_bernoulliDensity,
    Dynamics.measurable_betaMap (m : ℝ), ?_⟩
  rw [densityMeasure_bernoulliDensity]
  exact (measurePreserving_betaMap_Ico hm).map_eq

private lemma isProbabilityMeasure_Ico_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  rw [volume_restrict_Ico_zero_one_eq_uniformMeasure]; infer_instance

theorem memLp_id_Ico_zero_one : MemLp id 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [volume_restrict_Ico_zero_one_eq_uniformMeasure]; infer_instance
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2.le

/-- Expectation of `id` under `volume.restrict (Set.Ico (0 : ℝ) 1)` is `1 / 2`. -/
theorem integral_id_Ico_zero_one : ∫ x, x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) = 1 / 2 := by
  rw [volume_restrict_Ico_zero_one_eq_uniformMeasure,
    TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]; norm_num

/-- Variance of `id` under `volume.restrict (Set.Ico (0 : ℝ) 1)` is `1 / 12`. -/
theorem variance_id_Ico_zero_one : Var[id; volume.restrict (Set.Ico (0 : ℝ) 1)] = 1 / 12 := by
  rw [volume_restrict_Ico_zero_one_eq_uniformMeasure,
    TauCeti.Probability.variance_id_uniformMeasure zero_lt_one]; norm_num

/-- Mean value `\bar x = 1 / 2` of `bernoulliDensity` (`\ref{rhoB}`). -/
theorem densityMean_bernoulliDensity : densityMean bernoulliDensity = 1 / 2 := by
  rw [← integral_id_densityMeasure bernoulliDensity_nonneg measurable_bernoulliDensity,
    densityMeasure_bernoulliDensity, integral_id_Ico_zero_one]

/-- Variance `\sigma_x^2 = 1 / 12` of `bernoulliDensity` (`\ref{rhoB}`). -/
theorem densityVariance_bernoulliDensity : densityVariance bernoulliDensity = 1 / 12 := by
  have hmem : MemLp id 2 (densityMeasure bernoulliDensity) := by
    rw [densityMeasure_bernoulliDensity]; exact memLp_id_Ico_zero_one
  rw [← variance_id_densityMeasure bernoulliDensity_nonneg measurable_bernoulliDensity
    integrable_bernoulliDensity integral_bernoulliDensity hmem,
    densityMeasure_bernoulliDensity, variance_id_Ico_zero_one]

/-- The Lyapunov exponent `\int_0^1 \ln |f'(x)|\,dx` of `Dynamics.betaMap (m : ℝ)` equals
`\ln m` for every integer `m ≥ 2`. -/
theorem lyapunovExponent_betaMap {m : ℕ} (hm : 2 ≤ m) :
    ∫ x in Set.Ico (0 : ℝ) 1, Real.log |deriv (Dynamics.betaMap (m : ℝ)) x| =
      Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let pts : Set ℝ := Set.image (fun k : ℕ ↦ (k : ℝ) / m) (Finset.range (m + 1))
  have hae_pts : ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), x ∉ pts :=
    MeasureTheory.ae_mono Measure.restrict_le_self
      (ae_iff.mpr (by simpa using (Set.Finite.image _ (Finset.finite_toSet _)).measure_zero volume))
  have hae :
      ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        Real.log |deriv (Dynamics.betaMap (m : ℝ)) x| = Real.log (m : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, hae_pts] with x hx hxnot
    have hk_lt : ⌊(m : ℝ) * x⌋₊ < m :=
      (Nat.floor_lt (mul_nonneg hm_pos.le hx.1)).mpr (mul_lt_of_lt_one_right hm_pos hx.2)
    let k : ℕ := ⌊(m : ℝ) * x⌋₊
    have hx_le : (k : ℝ) / m ≤ x :=
      (div_le_iff₀' hm_pos).mpr (Nat.floor_le (mul_nonneg hm_pos.le hx.1))
    have hx_lt : x < ((k + 1 : ℕ) : ℝ) / m := by
      rw [lt_div_iff₀' hm_pos, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have hx_ne : x ≠ (k : ℝ) / m := fun heq ↦ hxnot ⟨k, Finset.mem_range.mpr (by omega), heq.symm⟩
    have hx_int : x ∈ interior (Dynamics.betaBranch (m : ℝ) k) := by
      rw [Dynamics.betaBranch_of_pos hm_pos,
        min_eq_left ((div_le_one hm_pos).mpr (by exact_mod_cast hk_lt)), interior_Ico]
      exact ⟨lt_of_le_of_ne hx_le hx_ne.symm, by exact_mod_cast hx_lt⟩
    rw [(Dynamics.hasDerivAt_betaMap_of_mem_interior_betaBranch (m : ℝ) k hx_int).deriv,
      abs_of_pos hm_pos]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Real.volume_real_Ico]; norm_num

end BernoulliInvariantMeasure

section BernoulliIteratesAndAutocovariance

/-- For any `k ≥ 1` and `x : ℝ`, `(Dynamics.betaMap (m : ℝ))^[k] x = Int.fract (m ^ k * x)`. -/
theorem betaMap_iterate_eq_fract_of_pos (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    (Dynamics.betaMap (m : ℝ))^[k] x = Int.fract ((m : ℝ) ^ k * x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  induction n with
  | zero => simp [Dynamics.betaMap_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (Nat.succ_pos n), Dynamics.betaMap_apply]
    set y : ℝ := (m : ℝ) ^ (n + 1) * x
    have hrew :
        (m : ℝ) * Int.fract y = (m : ℝ) ^ (n + 2) * x + ((-((m : ℤ) * ⌊y⌋) : ℤ) : ℝ) := by
      rw [show Int.fract y = y - (⌊y⌋ : ℝ) from rfl]
      simp only [y, pow_succ', Int.cast_neg, Int.cast_mul, Int.cast_natCast]; ring
    rw [hrew, Int.fract_add_intCast]

/-- For `k : ℕ` and `x ∈ Set.Ico 0 1`, `(Dynamics.betaMap (m : ℝ))^[k] x = Int.fract (m^k * x)`. -/
theorem betaMap_iterate_eq_fract_of_mem_Ico (m k : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (Dynamics.betaMap (m : ℝ))^[k] x = Int.fract ((m : ℝ) ^ k * x) := by
  cases k with
  | zero => simp [Int.fract_eq_self.mpr hx]
  | succ k => exact betaMap_iterate_eq_fract_of_pos m (Nat.succ_pos k) x

/-- Explicit piecewise-linear `k`-th iterate (`\ref{appA2}`): for `m ≥ 2` and `j < m ^ k`, on
`[j / m^k, (j + 1) / m^k)` we have `(betaMap m)^[k] x = m^k * (x - j / m^k)`. -/
theorem betaMap_iterate_on_subinterval {m : ℕ} (hm : 2 ≤ m) (k : ℕ) {j : ℕ} (hj : j < m ^ k)
    {x : ℝ} (hx : x ∈ Set.Ico ((j : ℝ) / (m : ℝ) ^ k) (((j + 1 : ℕ) : ℝ) / (m : ℝ) ^ k)) :
    (Dynamics.betaMap (m : ℝ))^[k] x = (m : ℝ) ^ k * (x - (j : ℝ) / (m : ℝ) ^ k) := by
  have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < m)) k
  have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨le_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
    rw [div_le_one hmk_pos]; exact_mod_cast hj
  rw [betaMap_iterate_eq_fract_of_mem_Ico m k hx_Ico]
  have hlo : (j : ℝ) ≤ (m : ℝ) ^ k * x := (div_le_iff₀' hmk_pos).mp hx.1
  have hhi : (m : ℝ) ^ k * x < (j : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using (lt_div_iff₀' hmk_pos).mp hx.2
  have hfract : Int.fract ((m : ℝ) ^ k * x) = (m : ℝ) ^ k * x - (j : ℝ) := by
    rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, j, by simp⟩
  rw [hfract]; field_simp [hmk_pos.ne']

/-- Reduction of the lag-`k` autocovariance to `-\bar x^2 + \int_0^1 x f^{[k]}(x)\,dx`
(`\ref{appA1}`). -/
theorem autocovariance_betaMap_eq_integral_mul_sub_sq {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    autocovariance (Dynamics.betaMap (m : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) k =
      -(1 / 2 : ℝ) ^ 2 + ∫ x in (0 : ℝ)..1, x * (Dynamics.betaMap (m : ℝ))^[k] x := by
  let μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_Ico_zero_one
  have hmpk : MeasurePreserving ((Dynamics.betaMap (m : ℝ))^[k]) μ μ :=
    (measurePreserving_betaMap_Ico hm).iterate k
  have hmem : MemLp id 2 μ := memLp_id_Ico_zero_one
  have hmemk : MemLp (fun x ↦ (Dynamics.betaMap (m : ℝ))^[k] x) 2 μ :=
    hmem.comp_measurePreserving hmpk
  have hid_int : Integrable (fun x : ℝ ↦ x) μ := hmem.integrable one_le_two
  have hfk_int : Integrable (fun x ↦ (Dynamics.betaMap (m : ℝ))^[k] x) μ :=
    hmemk.integrable one_le_two
  have hprod_int : Integrable (fun x ↦ x * (Dynamics.betaMap (m : ℝ))^[k] x) μ :=
    hmem.integrable_mul hmemk
  have hmean : ∫ y, y ∂μ = 1 / 2 := integral_id_Ico_zero_one
  have hmeank : ∫ x, (Dynamics.betaMap (m : ℝ))^[k] x ∂μ = 1 / 2 := by
    have himap := MeasureTheory.integral_map (μ := μ) (φ := (Dynamics.betaMap (m : ℝ))^[k])
      hmpk.measurable.aemeasurable (by simpa [hmpk.map_eq] using hid_int.aestronglyMeasurable)
    rw [hmpk.map_eq] at himap; simpa [hmean] using himap.symm
  change ∫ x, (x - ∫ y, y ∂μ) * ((Dynamics.betaMap (m : ℝ))^[k] x - ∫ y, y ∂μ) ∂μ = _
  rw [hmean]
  have hexp :
      (fun x ↦ (x - 1 / 2) * ((Dynamics.betaMap (m : ℝ))^[k] x - 1 / 2)) =
        fun x ↦ (x * (Dynamics.betaMap (m : ℝ))^[k] x - (1 / 2) * x) -
          ((1 / 2) * (Dynamics.betaMap (m : ℝ))^[k] x - (1 / 2 : ℝ) ^ 2) := by
    ext x; ring
  rw [hexp, integral_sub (f := fun x ↦ x * (Dynamics.betaMap (m : ℝ))^[k] x - (1 / 2) * x)
    (g := fun x ↦ (1 / 2) * (Dynamics.betaMap (m : ℝ))^[k] x - (1 / 2 : ℝ) ^ 2)
    (hprod_int.sub (hid_int.const_mul _)) ((hfk_int.const_mul _).sub (integrable_const _)),
    integral_sub hprod_int (hid_int.const_mul _),
    integral_sub (hfk_int.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, hmean, hmeank]
  have hint_eq :
      ∫ x, x * (Dynamics.betaMap (m : ℝ))^[k] x ∂μ =
        ∫ x in (0 : ℝ)..1, x * (Dynamics.betaMap (m : ℝ))^[k] x := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc
  rw [hint_eq]; ring

private lemma intervalIntegrable_x_mul_betaMap_iterate {m : ℕ} (hm : 2 ≤ m) (k j : ℕ)
    (hj : j < m ^ k) :
    IntervalIntegrable (fun x ↦ x * (Dynamics.betaMap (m : ℝ))^[k] x) volume
      ((j : ℝ) / (m : ℝ) ^ k) (((j + 1 : ℕ) : ℝ) / (m : ℝ) ^ k) := by
  let a : ℝ := (j : ℝ) / (m : ℝ) ^ k
  let b : ℝ := ((j + 1 : ℕ) : ℝ) / (m : ℝ) ^ k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hm_pos k
  have hab : a ≤ b := by dsimp [a, b]; gcongr; exact_mod_cast Nat.le_succ j
  refine ((Continuous.continuousOn (by fun_prop) :
    ContinuousOn (fun x : ℝ ↦ x * ((m : ℝ) ^ k * (x - a))) _).intervalIntegrable).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
  filter_upwards [ae_iff.mpr (by simp : volume {x | ¬x ≠ b} = 0)] with x hxb hx
  exact (betaMap_iterate_on_subinterval hm k hj ⟨hx.1.le, lt_of_le_of_ne hx.2 hxb⟩).symm ▸ rfl

private lemma integral_subinterval_x_mul_betaMap_iterate {m : ℕ} (hm : 2 ≤ m) (k j : ℕ)
    (hj : j < m ^ k) :
    ∫ x in ((j : ℝ) / (m : ℝ) ^ k)..(((j + 1 : ℕ) : ℝ) / (m : ℝ) ^ k),
      x * (Dynamics.betaMap (m : ℝ))^[k] x =
      (3 * (j : ℝ) + 2) / (6 * ((m : ℝ) ^ k) ^ 2) := by
  let M : ℝ := (m : ℝ) ^ k
  let a : ℝ := (j : ℝ) / M
  let b : ℝ := ((j + 1 : ℕ) : ℝ) / M
  have hM_pos : 0 < M := pow_pos (by exact_mod_cast (by omega : 0 < m)) k
  have hab : a ≤ b := by dsimp [a, b]; gcongr; exact_mod_cast Nat.le_succ j
  have hae :
      ∀ᵐ x ∂volume, x ∈ Set.uIoc a b →
        x * (Dynamics.betaMap (m : ℝ))^[k] x = M * x ^ 2 - (j : ℝ) * x := by
    rw [Set.uIoc_of_le hab]
    filter_upwards [ae_iff.mpr (by simp : volume {x | ¬x ≠ b} = 0)] with x hxb hx
    rw [betaMap_iterate_on_subinterval hm k hj ⟨hx.1.le, lt_of_le_of_ne hx.2 hxb⟩]
    dsimp [a, M]; field_simp [hM_pos.ne']
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_sub
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id]
  simp only [Nat.reduceAdd, Nat.cast_ofNat]
  dsimp [a, b]; rw [Nat.cast_add, Nat.cast_one]; field_simp [hM_pos.ne']; ring

private lemma sum_three_mul_add_two (n : ℕ) :
    ∑ j ∈ Finset.range n, (3 * (j : ℝ) + 2) = (n : ℝ) * (3 * (n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring

/-- Exact cross-moment `\int_0^1 x f^{[k]}(x)\,dx = 1/4 + (1/12) m^{-k}` for the Bernoulli map.
-/
theorem integral_id_mul_betaMap_iterate {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x * (Dynamics.betaMap (m : ℝ))^[k] x =
      1 / 4 + (1 / 12 : ℝ) * (m : ℝ)⁻¹ ^ k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hm_pos k
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) / (m : ℝ) ^ k
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := m ^ k)
    (f := fun x ↦ x * (Dynamics.betaMap (m : ℝ))^[k] x) (μ := volume)
    (fun j hj ↦ intervalIntegrable_x_mul_betaMap_iterate hm k j hj)
  rw [show a 0 = 0 by simp [a], show a (m ^ k) = 1 by simp [a, hmk_pos.ne']] at hsum
  rw [← hsum]
  have hcongr :
      ∑ j ∈ Finset.range (m ^ k), ∫ x in a j..a (j + 1), x * (Dynamics.betaMap (m : ℝ))^[k] x =
        ∑ j ∈ Finset.range (m ^ k), (3 * (j : ℝ) + 2) / (6 * ((m : ℝ) ^ k) ^ 2) :=
    Finset.sum_congr rfl fun j hj ↦
      integral_subinterval_x_mul_betaMap_iterate hm k j (Finset.mem_range.mp hj)
  rw [hcongr, ← Finset.sum_div, sum_three_mul_add_two (m ^ k), Nat.cast_pow, inv_pow]
  field_simp [hmk_pos.ne']; ring

/-- Exact lag-`k` autocovariance of the Bernoulli map (`\ref{appA3}`):
`c_k = (1 / 12) * m^{-k}`. -/
theorem autocovariance_betaMap {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    autocovariance (Dynamics.betaMap (m : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) k =
      (1 / 12 : ℝ) * (m : ℝ)⁻¹ ^ k := by
  rw [autocovariance_betaMap_eq_integral_mul_sub_sq hm k, integral_id_mul_betaMap_iterate hm k]
  ring

end BernoulliIteratesAndAutocovariance

section BernoulliVarianceAndAsymptotics

/-- Characteristic crossover scale `N_0 = 2m / (m² - 1)` in Eq. `(\ref{eq:sigdeene})`. -/
noncomputable def bernoulliN0 (m : ℕ) : ℝ := 2 * (m : ℝ) / ((m : ℝ) ^ 2 - 1)

theorem bernoulliN0_def (m : ℕ) : bernoulliN0 m = 2 * (m : ℝ) / ((m : ℝ) ^ 2 - 1) := by rfl

@[simp]
theorem bernoulliN0_two : bernoulliN0 2 = 4 / 3 := by rw [bernoulliN0_def]; norm_num

theorem bernoulliN0_pos {m : ℕ} (hm : 2 ≤ m) : 0 < bernoulliN0 m := by
  have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
  rw [bernoulliN0_def]; positivity

theorem bernoulliN0_le_four_thirds {m : ℕ} (hm : 2 ≤ m) : bernoulliN0 m ≤ 4 / 3 := by
  have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
  rw [bernoulliN0_def, div_le_iff₀ hden]; nlinarith

theorem tendsto_bernoulliN0_atTop : Tendsto bernoulliN0 atTop (nhds 0) := by
  have hrew : bernoulliN0 = fun m : ℕ ↦ 2 / ((m : ℝ) - ((m : ℝ))⁻¹) := by
    ext m; by_cases hm : m = 0
    · subst hm; simp [bernoulliN0_def]
    · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [bernoulliN0_def]; field_simp [hm0]
  rw [hrew]
  exact tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).neg)

private lemma sum_Ico_one_inv_pow {m : ℕ} (hm : 2 ≤ m) (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 (N + 1), (m : ℝ)⁻¹ ^ k = (1 - (m : ℝ)⁻¹ ^ N) / ((m : ℝ) - 1) := by
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1), ih, pow_succ]
    field_simp [hm1, hm0]; ring

private lemma sum_Ico_sub_mul_inv_pow {m : ℕ} (hm : 2 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (m : ℝ)⁻¹ ^ k =
      (N : ℝ) / ((m : ℝ) - 1) - ((m : ℝ) / ((m : ℝ) - 1) ^ 2) * (1 - (m : ℝ)⁻¹ ^ N) := by
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_one, pow_one]
    field_simp [hm1, hm0]; ring
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul]
    have hsplit :
        ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) + 1 - k) * (m : ℝ)⁻¹ ^ k =
          (∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (m : ℝ)⁻¹ ^ k) +
            ∑ k ∈ Finset.Ico 1 N, (m : ℝ)⁻¹ ^ k := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, add_assoc, ← Finset.sum_Ico_succ_top (f := fun k ↦ (m : ℝ)⁻¹ ^ k) hN,
      sum_Ico_one_inv_pow hm N, ih]
    simp only [inv_pow, pow_succ]; field_simp [hm1, hm0]; ring

/-- **Exact finite-`N` variance of `s_N`** (`\ref{sigmasB}`): for `m ≥ 2` and `N ≥ 1`,
`\mathrm{Var}(s_N) = 1/12 + (1/(6(m - 1))) (1 - (m/(m - 1)) (1 - m^{-N}) / N)`. -/
theorem sumVariance_betaMap {m : ℕ} (hm : 2 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    sumVariance (Dynamics.betaMap (m : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) N =
      1 / 12 + (1 / (6 * ((m : ℝ) - 1))) *
        (1 - ((m : ℝ) / ((m : ℝ) - 1)) * ((1 - (m : ℝ)⁻¹ ^ N) / N)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_Ico_zero_one
  rw [greenKubo_finite (measurePreserving_betaMap_Ico hm) memLp_id_Ico_zero_one hN,
    variance_id_Ico_zero_one]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcongr :
      ∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / N) * autocovariance (Dynamics.betaMap (m : ℝ)) μ k =
        (1 / 12 : ℝ) * (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (m : ℝ)⁻¹ ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [autocovariance_betaMap hm k]; field_simp [hN0]
  rw [hcongr, sum_Ico_sub_mul_inv_pow hm hN]
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hm1, hN0]; ring

/-- Factored form of Eq. `(\ref{sigmasB})` in terms of the asymptotic variance and `bernoulliN0`.
-/
theorem sumVariance_betaMap_eq_mul_one_sub {m : ℕ} (hm : 2 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    sumVariance (Dynamics.betaMap (m : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) N =
      ((1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1)) *
        (1 - bernoulliN0 m * (1 - (m : ℝ)⁻¹ ^ N) / N) := by
  rw [sumVariance_betaMap hm hN, bernoulliN0_def]
  have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm2 : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm1, hm2, hN0]; ring

/-- Exact discrepancy between `sumVariance` and the large-`N` approximation Eq.
`(\ref{eq:sigdeene})`: `\sigma_{s_N}^2 - \sigma_s^2 (1 - N_0 / N) = (m/(6(m-1)^2)) m^{-N}/N`. -/
theorem sumVariance_betaMap_sub_asympApprox {m : ℕ} (hm : 2 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    sumVariance (Dynamics.betaMap (m : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) N -
        ((1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1)) * (1 - bernoulliN0 m / N) =
      (m : ℝ) / (6 * ((m : ℝ) - 1) ^ 2) * ((m : ℝ)⁻¹ ^ N / N) := by
  rw [sumVariance_betaMap_eq_mul_one_sub hm hN, bernoulliN0_def]
  have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm2 : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm1, hm2, hN0]; ring

private lemma bernoulli_delta_bounds {m : ℕ} (hm : 2 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    0 < bernoulliN0 m * (1 - (m : ℝ)⁻¹ ^ N) / N ∧
      bernoulliN0 m * (1 - (m : ℝ)⁻¹ ^ N) / N ≤ 2 / 3 := by
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hinv_pos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
  have hpow_lt : (m : ℝ)⁻¹ ^ N < 1 :=
    pow_lt_one₀ hinv_pos.le (inv_lt_one_of_one_lt₀ (by linarith)) (by omega)
  have hpow_nonneg : 0 ≤ (m : ℝ)⁻¹ ^ N := pow_nonneg hinv_pos.le N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨div_pos (mul_pos (bernoulliN0_pos hm) (sub_pos.mpr hpow_lt)) hN_pos, ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [Nat.cast_one, div_one, pow_one, bernoulliN0_def]
    have hden : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
    have hsim : (2 * (m : ℝ) / ((m : ℝ) ^ 2 - 1)) * (1 - (m : ℝ)⁻¹) = 2 / ((m : ℝ) + 1) := by
      field_simp [hm_pos.ne', hden.ne']; ring
    rw [hsim, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  · have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have h1 : bernoulliN0 m * (1 - (m : ℝ)⁻¹ ^ N) ≤ 4 / 3 :=
      (mul_le_of_le_one_right (bernoulliN0_pos hm).le (by linarith)).trans
        (bernoulliN0_le_four_thirds hm)
    exact (div_le_div₀ (by norm_num) h1 (by norm_num) hN_ge).trans_eq (by norm_num)

/-- Positivity of the finite-`N` sum variance `\sigma_{s_N}^2 > 0` for all `m ≥ 2`, `N ≥ 1`. -/
theorem sumVariance_betaMap_pos {m : ℕ} (hm : 2 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    0 < sumVariance (Dynamics.betaMap (m : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) N := by
  rw [sumVariance_betaMap_eq_mul_one_sub hm hN]
  have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsig : 0 < (1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1) := by
    have : 0 < (m : ℝ) - 1 := by linarith
    positivity
  exact mul_pos hsig (by linarith [(bernoulli_delta_bounds hm hN).2])

/-- Exponentially small error bound `O(m^{-N} / N)` between `sumVariance` and Eq.
`(\ref{eq:sigdeene})`. -/
theorem sumVariance_betaMap_isBigO_asympApprox {m : ℕ} (hm : 2 ≤ m) :
    (fun N : ℕ ↦ sumVariance (Dynamics.betaMap (m : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) N -
      ((1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1)) * (1 - bernoulliN0 m / N)) =O[atTop]
      fun N : ℕ ↦ (m : ℝ)⁻¹ ^ N / N := by
  refine IsBigO.of_bound |(m : ℝ) / (6 * ((m : ℝ) - 1) ^ 2)| ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [sumVariance_betaMap_sub_asympApprox hm hN, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

/-- Asymptotic variance `\lim_{N \to \infty} \sigma_{s_N}^2 = \frac{1}{12}\frac{m + 1}{m - 1}`
for the Bernoulli map (`\ref{sec3}`). -/
theorem tendsto_sumVariance_betaMap {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (sumVariance (Dynamics.betaMap (m : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)))
      atTop (nhds ((1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1))) := by
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow : Tendsto (fun N : ℕ ↦ (m : ℝ)⁻¹ ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  have hinvN : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfrac : Tendsto (fun N : ℕ ↦ (1 - (m : ℝ)⁻¹ ^ N) / (N : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.sub hpow).mul hinvN
  have h2 :
      Tendsto (fun N : ℕ ↦ ((1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1)) *
          (1 - bernoulliN0 m * ((1 - (m : ℝ)⁻¹ ^ N) / N)))
        atTop (nhds (((1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1)) *
          (1 - bernoulliN0 m * 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hfrac))
  have hform :
      Tendsto (fun N : ℕ ↦ ((1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1)) *
          (1 - bernoulliN0 m * (1 - (m : ℝ)⁻¹ ^ N) / N))
        atTop (nhds ((1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1))) := by
    simpa [mul_div_assoc] using h2
  refine hform.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (sumVariance_betaMap_eq_mul_one_sub hm hN).symm

end BernoulliVarianceAndAsymptotics

section BernoulliKLDPrediction

/-- Asymptotic standard deviation `\sigma_s = \sqrt{\frac{1}{12} \frac{m + 1}{m - 1}}`. -/
noncomputable def bernoulliAsympStd (m : ℕ) : ℝ :=
  √((1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1))

theorem bernoulliAsympStd_def (m : ℕ) :
    bernoulliAsympStd m = √((1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1)) := by rfl

theorem bernoulliAsympStd_pos {m : ℕ} (hm : 2 ≤ m) : 0 < bernoulliAsympStd m := by
  have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have : 0 < (m : ℝ) - 1 := by linarith
  rw [bernoulliAsympStd_def, Real.sqrt_pos]; positivity

theorem bernoulliAsympStd_sq {m : ℕ} (hm : 2 ≤ m) :
    (bernoulliAsympStd m) ^ 2 = (1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1) := by
  have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have : 0 < (m : ℝ) - 1 := by linarith
  rw [bernoulliAsympStd_def, Real.sq_sqrt]; positivity

/-- Finite-`N` standard deviation `\sigma_{s_N}` of `s_N` for the Bernoulli map. -/
noncomputable def bernoulliFiniteStd (m N : ℕ) : ℝ :=
  √(sumVariance (Dynamics.betaMap (m : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) N)

theorem bernoulliFiniteStd_def (m N : ℕ) :
    bernoulliFiniteStd m N =
      √(sumVariance (Dynamics.betaMap (m : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) N) := by rfl

theorem bernoulliFiniteStd_pos {m : ℕ} (hm : 2 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    0 < bernoulliFiniteStd m N := by
  rw [bernoulliFiniteStd_def, Real.sqrt_pos]; exact sumVariance_betaMap_pos hm hN

theorem bernoulliFiniteStd_sq {m : ℕ} (hm : 2 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    (bernoulliFiniteStd m N) ^ 2 =
      sumVariance (Dynamics.betaMap (m : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) N := by
  rw [bernoulliFiniteStd_def, Real.sq_sqrt (sumVariance_betaMap_pos hm hN).le]

/-- Exact closed-form second-stage Gaussian KLD `D_2(G_{\sigma_{s_N}} \Vert G_{\sigma_s})`
for the Bernoulli map (`\ref{eq:predicciongaussiana}`). -/
theorem klDivBase2_bernoulli_gaussian {m : ℕ} (hm : 2 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    klDivBase2 (gaussianCenterMeasure (bernoulliFiniteStd m N))
        (gaussianCenterMeasure (bernoulliAsympStd m)) =
      (2 * Real.log 2)⁻¹ *
        (-Real.log (1 - bernoulliN0 m * (1 - (m : ℝ)⁻¹ ^ N) / N) -
          bernoulliN0 m * (1 - (m : ℝ)⁻¹ ^ N) / N) := by
  let σN := bernoulliFiniteStd m N
  let σs := bernoulliAsympStd m
  let δ : ℝ := bernoulliN0 m * (1 - (m : ℝ)⁻¹ ^ N) / N
  have hσN_pos : 0 < σN := bernoulliFiniteStd_pos hm hN
  have hσs_pos : 0 < σs := bernoulliAsympStd_pos hm
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hratio : σN ^ 2 / σs ^ 2 = 1 - δ := by
    dsimp [σN, σs, δ]
    rw [bernoulliFiniteStd_sq hm hN, bernoulliAsympStd_sq hm,
      sumVariance_betaMap_eq_mul_one_sub hm hN]
    have hσs_sq_pos : 0 < (1 / 12 : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have : 0 < (m : ℝ) - 1 := by linarith
      positivity
    field_simp [hσs_sq_pos.ne', hm1]
  have hlogb : Real.logb 2 (σs / σN) = -(2 * Real.log 2)⁻¹ * Real.log (1 - δ) := by
    rw [Real.logb, ← hratio, show σN ^ 2 / σs ^ 2 = (σs / σN) ^ (-2 : ℤ) by
      rw [zpow_neg, zpow_two]; field_simp [hσN_pos.ne', hσs_pos.ne'], Real.log_zpow]
    have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    push_cast; field_simp [hlog2]
  have hdiff : (σN ^ 2 - σs ^ 2) / σs ^ 2 = -δ := by
    rw [show (σN ^ 2 - σs ^ 2) / σs ^ 2 = σN ^ 2 / σs ^ 2 - 1 by field_simp [hσs_pos.ne'], hratio]
    ring
  rw [klDivBase2_gaussianCenterMeasure hσN_pos hσs_pos, hlogb, hdiff]; ring

private lemma neg_log_one_sub_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2 / 3) :
    0 ≤ -Real.log (1 - x) - x - x ^ 2 / 2 ∧ -Real.log (1 - x) - x - x ^ 2 / 2 ≤ x ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - t ^ 2 / 2
  let h : ℝ → ℝ := fun t ↦ t ^ 3 - g t
  have hsub_pos : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3), 0 < 1 - t := fun t ht ↦ by linarith [ht.2]
  have hg_deriv :
      ∀ t ∈ interior (Set.Icc (0 : ℝ) (2 / 3)), HasDerivAt g (t ^ 2 / (1 - t)) t := by
    intro t ht; rw [interior_Icc] at ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hlog : HasDerivAt (fun u ↦ Real.log (1 - u)) ((1 - t)⁻¹ * (0 - 1)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log ht1).comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    refine ((hlog.neg.sub (hasDerivAt_id t)).sub hpow).congr_deriv ?_
    field_simp [ht1]; ring
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (2 / 3)) :=
    (((continuousOn_const.sub continuousOn_id).log fun t ht ↦ (hsub_pos t ht).ne').neg.sub
      continuousOn_id).sub (Continuous.continuousOn (by fun_prop))
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (2 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / 3)) hg_cont
      (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hg_deriv t ht).deriv, interior_Icc] at *
    have : 0 < 1 - t := by linarith [ht.2]
    positivity
  have hh_deriv :
      ∀ t ∈ interior (Set.Icc (0 : ℝ) (2 / 3)),
        HasDerivAt h (3 * t ^ 2 - t ^ 2 / (1 - t)) t := fun t ht ↦
    (by simpa using hasDerivAt_pow 3 t : HasDerivAt (fun u : ℝ ↦ u ^ 3) _ t).sub (hg_deriv t ht)
  have hh_mono : MonotoneOn h (Set.Icc (0 : ℝ) (2 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / 3))
      ((Continuous.continuousOn (by fun_prop)).sub hg_cont)
      (fun t ht ↦ (hh_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hh_deriv t ht).deriv, interior_Icc] at *
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    rw [show 3 * t ^ 2 - t ^ 2 / (1 - t) = t ^ 2 * (2 - 3 * t) / (1 - t) by
      field_simp [ht1.ne']; ring]
    have : 0 ≤ 2 - 3 * t := by linarith [ht.2]
    positivity
  have hhi : 0 ≤ h x := by simpa [h, g] using hh_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  exact ⟨by simpa [g] using hg_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0,
    by dsimp [h, g] at hhi; linarith⟩

/-- Explicit `O(N⁻³)` remainder bound for Eq. `(\ref{eq:predicciongaussiana})`, valid for all
`m ≥ 2` and `N ≥ 1`. -/
theorem klDivBase2_bernoulli_gaussian_sub_bound {m : ℕ} (hm : 2 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    |klDivBase2 (gaussianCenterMeasure (bernoulliFiniteStd m N))
          (gaussianCenterMeasure (bernoulliAsympStd m)) -
        (4 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2 / (N : ℝ) ^ 2| ≤
      (2 * Real.log 2)⁻¹ * ((bernoulliN0 m) ^ 3 + (bernoulliN0 m) ^ 2) / (N : ℝ) ^ 3 := by
  let δ : ℝ := bernoulliN0 m * (1 - (m : ℝ)⁻¹ ^ N) / N
  let δ₀ : ℝ := bernoulliN0 m / N
  have hδ_bounds := bernoulli_delta_bounds hm hN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0_pos : 0 < bernoulliN0 m := bernoulliN0_pos hm
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow_le_invN : (m : ℝ)⁻¹ ^ N ≤ (N : ℝ)⁻¹ := by
    have h1 : (m : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ N := by gcongr
    have h2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    exact h1.trans (by rw [inv_pow]; exact inv_anti₀ hN_pos h2.le)
  have hpow_nonneg : 0 ≤ (m : ℝ)⁻¹ ^ N := pow_nonneg (by positivity) N
  have hδ_le_δ₀ : δ ≤ δ₀ :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hN0_pos.le (by linarith)) hN_pos.le
  have hrem := neg_log_one_sub_sub_bounds hδ_bounds.1.le hδ_bounds.2
  have hterm1 :
      |klDivBase2 (gaussianCenterMeasure (bernoulliFiniteStd m N))
            (gaussianCenterMeasure (bernoulliAsympStd m)) -
          (4 * Real.log 2)⁻¹ * δ ^ 2| ≤
        (2 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 3 / (N : ℝ) ^ 3 := by
    rw [klDivBase2_bernoulli_gaussian hm hN,
      show (2 * Real.log 2)⁻¹ * (-Real.log (1 - δ) - δ) - (4 * Real.log 2)⁻¹ * δ ^ 2 =
        (2 * Real.log 2)⁻¹ * (-Real.log (1 - δ) - δ - δ ^ 2 / 2) by ring,
      abs_mul, abs_of_pos (inv_pos.mpr (mul_pos two_pos hlog2_pos)), abs_of_nonneg hrem.1]
    have hδ3 : δ ^ 3 ≤ (bernoulliN0 m) ^ 3 / (N : ℝ) ^ 3 :=
      (pow_le_pow_left₀ hδ_bounds.1.le hδ_le_δ₀ 3).trans_eq (by dsimp [δ₀]; ring)
    exact ((mul_le_mul_of_nonneg_left hrem.2 (by positivity)).trans
      (mul_le_mul_of_nonneg_left hδ3 (by positivity))).trans_eq (by ring)
  have hterm2 :
      |(4 * Real.log 2)⁻¹ * δ ^ 2 - (4 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2 / (N : ℝ) ^ 2| ≤
        (2 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2 / (N : ℝ) ^ 3 := by
    have hδ₀_nonneg : 0 ≤ δ₀ := div_nonneg hN0_pos.le hN_pos.le
    rw [show (4 * Real.log 2)⁻¹ * δ ^ 2 - (4 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2 / (N : ℝ) ^ 2 =
        -((4 * Real.log 2)⁻¹ * ((δ₀ - δ) * (δ₀ + δ))) by dsimp [δ₀]; ring,
      abs_neg, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) hlog2_pos)),
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hδ_le_δ₀) (add_nonneg hδ₀_nonneg hδ_bounds.1.le))]
    have hdiff_le : δ₀ - δ ≤ bernoulliN0 m / (N : ℝ) ^ 2 := by
      rw [show δ₀ - δ = bernoulliN0 m * (m : ℝ)⁻¹ ^ N / N by dsimp [δ, δ₀]; ring,
        show (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) by ring, ← div_div]
      gcongr; simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hpow_le_invN hN0_pos.le
    have hsum_le : δ₀ + δ ≤ 2 * (bernoulliN0 m / N) := by dsimp [δ₀] at *; linarith
    have hprod := mul_le_mul hdiff_le hsum_le (add_nonneg hδ₀_nonneg hδ_bounds.1.le) (by positivity)
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)
  calc |klDivBase2 (gaussianCenterMeasure (bernoulliFiniteStd m N))
          (gaussianCenterMeasure (bernoulliAsympStd m)) -
        (4 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2 / (N : ℝ) ^ 2|
      ≤ |klDivBase2 (gaussianCenterMeasure (bernoulliFiniteStd m N))
            (gaussianCenterMeasure (bernoulliAsympStd m)) - (4 * Real.log 2)⁻¹ * δ ^ 2| +
        |(4 * Real.log 2)⁻¹ * δ ^ 2 -
          (4 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2 / (N : ℝ) ^ 2| := abs_sub_le _ _ _
    _ ≤ (2 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 3 / (N : ℝ) ^ 3 +
          (2 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2 / (N : ℝ) ^ 3 := add_le_add hterm1 hterm2
    _ = (2 * Real.log 2)⁻¹ * ((bernoulliN0 m) ^ 3 + (bernoulliN0 m) ^ 2) / (N : ℝ) ^ 3 := by ring

/-- `O(N⁻³)` asymptotic bound for the two-stage Gaussian KLD (`\ref{eq:predicciongaussiana}`). -/
theorem klDivBase2_bernoulli_gaussian_isBigO {m : ℕ} (hm : 2 ≤ m) :
    (fun N : ℕ ↦ klDivBase2 (gaussianCenterMeasure (bernoulliFiniteStd m N))
        (gaussianCenterMeasure (bernoulliAsympStd m)) -
      (4 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2 / (N : ℝ) ^ 2) =O[atTop]
      fun N : ℕ ↦ ((N : ℝ) ^ 3)⁻¹ := by
  refine IsBigO.of_bound
    ((2 * Real.log 2)⁻¹ * ((bernoulliN0 m) ^ 3 + (bernoulliN0 m) ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
  exact klDivBase2_bernoulli_gaussian_sub_bound hm hN

/-- `o(N⁻²)` asymptotic expansion matching Eq. `(\ref{eq:predicciongaussiana})`:
`D_2(G_{\sigma_{s_N}} \Vert G_{\sigma_s}) = (4 \ln 2)^{-1} N_0^2 / N^2 + o(N^{-2})`. -/
theorem klDivBase2_bernoulli_gaussian_isLittleO {m : ℕ} (hm : 2 ≤ m) :
    (fun N : ℕ ↦ klDivBase2 (gaussianCenterMeasure (bernoulliFiniteStd m N))
        (gaussianCenterMeasure (bernoulliAsympStd m)) -
      (4 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2 / (N : ℝ) ^ 2) =o[atTop]
      fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ := by
  have hinv : (fun x : ℝ ↦ (x ^ 3)⁻¹) =o[atTop] fun x : ℝ ↦ (x ^ 2)⁻¹ := by
    refine IsLittleO.inv_rev (Asymptotics.isLittleO_pow_pow_atTop_of_lt (by norm_num)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
    exact absurd h0 (pow_pos hx 2).ne'
  exact (klDivBase2_bernoulli_gaussian_isBigO hm).trans_isLittleO
    (hinv.comp_tendsto tendsto_natCast_atTop_atTop)

/-- Rescaled KLD limit `\lim_{N \to \infty} N^2 D_G(N) = \frac{N_0^2}{4 \ln 2}`
(`\ref{eq:predicciongaussiana}`). -/
theorem tendsto_sq_mul_klDivBase2_bernoulli_gaussian {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 *
        klDivBase2 (gaussianCenterMeasure (bernoulliFiniteStd m N))
          (gaussianCenterMeasure (bernoulliAsympStd m)))
      atTop (nhds ((4 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2)) := by
  have ho := (klDivBase2_bernoulli_gaussian_isLittleO hm).tendsto_div_nhds_zero
  have heq :
      ∀ᶠ N : ℕ in atTop,
        (klDivBase2 (gaussianCenterMeasure (bernoulliFiniteStd m N))
            (gaussianCenterMeasure (bernoulliAsympStd m)) -
          (4 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2 / (N : ℝ) ^ 2) / ((N : ℝ) ^ 2)⁻¹ =
        (N : ℝ) ^ 2 *
            klDivBase2 (gaussianCenterMeasure (bernoulliFiniteStd m N))
              (gaussianCenterMeasure (bernoulliAsympStd m)) -
          (4 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  have hadd := (ho.congr' heq).add_const ((4 * Real.log 2)⁻¹ * (bernoulliN0 m) ^ 2)
  rw [zero_add] at hadd
  exact hadd.congr fun N ↦ by ring

/-- For `m = 2`, `N_0 = 4 / 3` and the leading KLD coefficient in Eq.
`(\ref{eq:predicciongaussiana})` equals `4 / (9 \ln 2)` (`\approx 0.64`). -/
theorem klDivBase2_bernoulli_coeff_two :
    (4 * Real.log 2)⁻¹ * (bernoulliN0 2) ^ 2 = 4 / (9 * Real.log 2) := by
  rw [bernoulliN0_two]; ring

end BernoulliKLDPrediction

end Papers.arxiv_2404_03808
