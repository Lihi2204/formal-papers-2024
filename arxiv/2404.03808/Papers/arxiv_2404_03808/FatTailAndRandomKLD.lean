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
public import PaperLib.Probability.Moments.Cumulant
public import Papers.arxiv_2404_03808.Definitions
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Fat-Tailed Invariant Distributions and Random-Sampling KLD Decay

Formalizes Section 5 and Appendix B of Zanette and Samengo,
*The Emergence of the Normal Distribution in Deterministic Chaotic Maps* (`arXiv:2404.03808v1`).

## Main declarations

- `cauchyDensity`, `charFun_cauchyMeasure_centered`, `stableNormalizedSum`,
  `stableNormalizedSum_two_eq`: Cauchy density (`\ref{Cauchian}`), centered Fourier transform,
  and `α`-stable normalized partial sums (`\ref{sNa}`).
- `fatTailTransform`, `fatTailDensity`, `fatTailMeasure`, `coupledFatTailMap`: piecewise
  hyperbolic transformation `\tau` (`\ref{tau}`), fat-tailed invariant density `\rho_x`
  (`\ref{rhoC}`), and two-dimensional coupled Bernoulli–Cauchy map (`\ref{Cauchy}`).
- `not_integrable_id_mul_fatTailDensity`, `not_memLp_two_fatTailMeasure`,
  `integral_symm_id_mul_fatTailDensity`: divergence of first and second moments alongside the
  vanishing symmetric Cauchy principal-value mean `\bar x = 0`.
- `map_uniformMeasure_fatTailTransform`, `measurePreserving_betaMap_two_uniform`,
  `map_coupledFatTailMap_uniform`, `map_snd_uniform_fatTailTransform`: pushforward construction
  of `fatTailMeasure` and invariance under `coupledFatTailMap`.
- `tendsto_one_sub_charFun_fatTailMeasure_div_abs`, `tendsto_charFun_fatTailMeasure_pow_div`,
  `tendsto_charFun_iid_fatTail_sum`: small-frequency dispersion `\gamma_s = \pi / 2` and i.i.d.
  Cauchy convergence.
- `charFun_map_normalizedSum_iid`, `cumulant_normalizedSum_iid`,
  `cumulant_odd_eq_zero_of_map_neg`, `tendsto_sqrt_mul_log_charFun_asymmetric`,
  `tendsto_nat_mul_log_charFun_symmetric`: Appendix B cumulant scaling (`\ref{appB1}`–
  `\ref{appB3}`), vanishing of odd cumulants under symmetry, and `N^{-1/2}` vs. `N^{-1}`
  Fourier-logarithm asymptotics.
- `abs_klFun_one_add_sub_half_sq_le`, `abs_klDivBase2_density_sub_chiSq_le`,
  `tendsto_nat_mul_klDivBase2_density_asymmetric`,
  `tendsto_nat_sq_mul_klDivBase2_density_symmetric`, `errata_appB4_factor_discrepancy`:
  second-order chi-squared expansion of `klDivBase2` (`\ref{appB4}`), `O(N^{-1})` vs. `O(N^{-2})`
  random-sampling KLD decay, and verification of the missing `(2 \ln 2)^{-1}` prefactor.

## Source correspondence

- Equations `(\ref{sNa})`–`(\ref{rhoC})`: `stableNormalizedSum`, `cauchyDensity`,
  `coupledFatTailMap`, `fatTailTransform`, `fatTailDensity`, `fatTailMeasure`,
  `map_uniformMeasure_fatTailTransform`, `map_coupledFatTailMap_uniform`.
- Section 5 (`\gamma_s = \pi/2`): `tendsto_one_sub_charFun_fatTailMeasure_div_abs`,
  `tendsto_charFun_fatTailMeasure_pow_div`, `tendsto_charFun_iid_fatTail_sum`.
- Equations `(\ref{appB1})`–`(\ref{appB3})`: `charFun_map_normalizedSum_iid`,
  `cumulant_normalizedSum_iid`, `cumulant_odd_eq_zero_of_map_neg`,
  `tendsto_sqrt_mul_log_charFun_asymmetric`, `tendsto_nat_mul_log_charFun_symmetric`.
- Equation `(\ref{appB4})`: `abs_klFun_one_add_sub_half_sq_le`,
  `abs_klDivBase2_density_sub_chiSq_le`, `tendsto_nat_mul_klDivBase2_density_asymmetric`,
  `tendsto_nat_sq_mul_klDivBase2_density_symmetric`, `errata_appB4_factor_discrepancy`.

## Formalization Notes

- In Equation `(\ref{appB4})` (`main.tex`, Appendix B), replacing
  `\log_2[1 + \Delta\rho_s(s)/G_{\sigma_x}(s)]` by `\Delta\rho_s(s)/G_{\sigma_x}(s)` drops both
  the base-2 conversion factor `(\ln 2)^{-1}` and the quadratic Taylor term
  `-(1/2)(\Delta\rho_s/G_{\sigma_x})^2` of `\ln(1 + u)`, yielding
  `\int (\Delta\rho_s)^2 / G_{\sigma_x}` instead of the exact second-order leading term
  `(2\ln 2)^{-1} \int (\Delta\rho_s)^2 / G_{\sigma_x}`. Both the corrected bound
  (`abs_klDivBase2_density_sub_chiSq_le`) and the prefactor discrepancy
  (`errata_appB4_factor_discrepancy`) are proved here.
-/

public section

namespace Papers.arxiv_2404_03808

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal Real BigOperators

section CauchyAndStableSums

/-- Centered Cauchy (Lorentzian) probability density `C_\gamma(s) = \pi^{-1} \gamma / (\gamma^2 +
s^2)` (`\ref{Cauchian}`). -/
@[expose] noncomputable def cauchyDensity (γ s : ℝ) : ℝ :=
  ProbabilityTheory.cauchyPDFReal 0 (Real.toNNReal γ) s

theorem cauchyDensity_def (γ : ℝ) :
    cauchyDensity γ = ProbabilityTheory.cauchyPDFReal 0 (Real.toNNReal γ) := rfl

/-- Explicit rational formula for `cauchyDensity γ s` when `0 ≤ γ`. -/
theorem cauchyDensity_apply_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) :
    cauchyDensity γ s = Real.pi⁻¹ * γ * (s ^ 2 + γ ^ 2)⁻¹ := by
  rw [cauchyDensity_def, ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal γ hγ, sub_zero]

/-- Fourier characteristic function of the centered Cauchy measure `C_\gamma` (`\ref{fat}`):
`Q_\gamma(t) = \exp(-\gamma |t|)`. -/
theorem charFun_cauchyMeasure_centered {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) :
    MeasureTheory.charFun (ProbabilityTheory.cauchyMeasure 0 (Real.toNNReal γ)) t =
      Complex.exp (-((γ : ℂ) * (|t| : ℝ))) := by
  rw [TauCeti.Probability.charFun_cauchyMeasure, Real.coe_toNNReal γ hγ]; simp

/-- Stable-exponent `α`-normalized `N`-term partial sum along orbits of `f` (`\ref{sNa}`):
`s_N(x) = N^{-1/\alpha} \sum_{k=0}^{N-1} f^{[k]}(x)`. -/
@[expose] noncomputable def stableNormalizedSum (f : ℝ → ℝ) (α : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (N : ℝ) ^ (-(1 / α)) * ∑ k ∈ Finset.range N, (f^[k]) x

theorem stableNormalizedSum_def (f : ℝ → ℝ) (α : ℝ) (N : ℕ) :
    stableNormalizedSum f α N = fun x ↦ (N : ℝ) ^ (-(1 / α)) * ∑ k ∈ Finset.range N, (f^[k]) x :=
  rfl

@[simp]
theorem stableNormalizedSum_apply (f : ℝ → ℝ) (α : ℝ) (N : ℕ) (x : ℝ) :
    stableNormalizedSum f α N x = (N : ℝ) ^ (-(1 / α)) * ∑ k ∈ Finset.range N, (f^[k]) x := rfl

/-- At stability exponent `α = 2` (and zero mean), `stableNormalizedSum` reduces to
`normalizedSum f 0 N`. -/
theorem stableNormalizedSum_two_eq (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    stableNormalizedSum f 2 N x = normalizedSum f 0 N x := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    simp only [stableNormalizedSum_apply, normalizedSum_apply, sub_zero]
    rw [Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]

end CauchyAndStableSums

section FatTailTransformAndMap

/-- Piecewise hyperbolic transformation `\tau : (0, 1) \to \mathbb{R}` (`\ref{tau}`):
`(2u - 1) / (2u)` for `u ≤ 1/2` and `(2u - 1) / (2(1 - u))` for `1/2 < u`. -/
@[expose] noncomputable def fatTailTransform (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then (2 * u - 1) / (2 * u) else (2 * u - 1) / (2 * (1 - u))

theorem fatTailTransform_def :
    fatTailTransform =
      fun u ↦ if u ≤ 1 / 2 then (2 * u - 1) / (2 * u) else (2 * u - 1) / (2 * (1 - u)) := rfl

@[simp]
theorem fatTailTransform_apply (u : ℝ) :
    fatTailTransform u =
      if u ≤ 1 / 2 then (2 * u - 1) / (2 * u) else (2 * u - 1) / (2 * (1 - u)) := rfl

private lemma fatTailTransform_of_le {u : ℝ} (hu : u ≤ 1 / 2) :
    fatTailTransform u = (2 * u - 1) / (2 * u) := by
  rw [fatTailTransform_apply]; exact ite_eq_left_iff.mpr fun h ↦ (h hu).elim

private lemma fatTailTransform_of_gt {u : ℝ} (hu : 1 / 2 < u) :
    fatTailTransform u = (2 * u - 1) / (2 * (1 - u)) := by
  rw [fatTailTransform_apply]; exact ite_eq_right_iff.mpr fun h ↦ (hu.not_ge h).elim

theorem measurable_fatTailTransform : Measurable fatTailTransform := by
  rw [fatTailTransform_def]; exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- Fat-tailed invariant density `\rho_x(x) = 1 / (2 (1 + |x|)^2)` (`\ref{rhoC}`). -/
@[expose] noncomputable def fatTailDensity (x : ℝ) : ℝ :=
  1 / (2 * (1 + |x|) ^ 2)

theorem fatTailDensity_def : fatTailDensity = fun x ↦ 1 / (2 * (1 + |x|) ^ 2) := rfl

@[simp]
theorem fatTailDensity_apply (x : ℝ) : fatTailDensity x = 1 / (2 * (1 + |x|) ^ 2) := rfl

theorem fatTailDensity_nonneg (x : ℝ) : 0 ≤ fatTailDensity x := by
  rw [fatTailDensity_apply]; positivity

theorem fatTailDensity_pos (x : ℝ) : 0 < fatTailDensity x := by
  rw [fatTailDensity_apply]; positivity

theorem fatTailDensity_neg (x : ℝ) : fatTailDensity (-x) = fatTailDensity x := by
  simp [fatTailDensity_apply]

theorem measurable_fatTailDensity : Measurable fatTailDensity := by
  rw [fatTailDensity_def]; fun_prop

private lemma fatTail_antideriv :
    (∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(2 * (1 + t))⁻¹) (fatTailDensity x) x) ∧
    Tendsto (fun t : ℝ ↦ -(2 * (1 + t))⁻¹) atTop (𝓝 0) := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have h1 : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t)) (2 * (0 + 1)) x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).const_mul 2
    refine (hd.inv (mul_ne_zero two_ne_zero h1)).neg.congr_deriv ?_
    rw [fatTailDensity_apply, abs_of_nonneg hx]; field_simp [h1]; ring
  · have hadd : Tendsto (fun t : ℝ ↦ 2 * (1 + t)) atTop atTop :=
      (tendsto_atTop_add_const_left _ 1 tendsto_id).const_mul_atTop zero_lt_two
    simpa using hadd.inv_tendsto_atTop.neg

private lemma integrableOn_fatTailDensity_Ioi : IntegrableOn fatTailDensity (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' fatTail_antideriv.1
    (fun x _ ↦ fatTailDensity_nonneg x) fatTail_antideriv.2

private lemma integral_Ioi_fatTailDensity : ∫ x in Set.Ioi (0 : ℝ), fatTailDensity x = 1 / 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' fatTail_antideriv.1
    integrableOn_fatTailDensity_Ioi fatTail_antideriv.2]; norm_num

theorem integrable_fatTailDensity : Integrable fatTailDensity := by
  rw [show fatTailDensity = fun x ↦ fatTailDensity (|x|) by ext x; simp]
  exact TauCeti.MeasureTheory.integrable_comp_abs integrableOn_fatTailDensity_Ioi

theorem integral_fatTailDensity : ∫ x, fatTailDensity x = 1 := by
  rw [show fatTailDensity = fun x ↦ fatTailDensity (|x|) by ext x; simp,
    integral_comp_abs, integral_Ioi_fatTailDensity]; norm_num

/-- Borel probability measure on `ℝ` induced by `fatTailDensity` (`\ref{rhoC}`). -/
@[expose] noncomputable def fatTailMeasure : Measure ℝ := densityMeasure fatTailDensity

theorem fatTailMeasure_def : fatTailMeasure = densityMeasure fatTailDensity := rfl

theorem isProbabilityMeasure_fatTailMeasure : IsProbabilityMeasure fatTailMeasure := by
  rw [fatTailMeasure_def, densityMeasure_def]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_fatTailDensity
      (Filter.Eventually.of_forall fatTailDensity_nonneg),
    integral_fatTailDensity, ENNReal.ofReal_one]

/-- The first moment integrand `x * \rho_x(x)` is not Bochner integrable. -/
theorem not_integrable_id_mul_fatTailDensity :
    ¬ Integrable (fun x : ℝ ↦ x * fatTailDensity x) := by
  intro hint
  have hinv : IntegrableOn (fun x : ℝ ↦ (8 : ℝ)⁻¹ * x⁻¹) (Set.Ioi 1) := by
    refine hint.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hbd : (1 + |x|) ^ 2 ≤ 4 * x ^ 2 := by rw [abs_of_pos hx0]; nlinarith
    have hge : (8 : ℝ)⁻¹ * x⁻¹ ≤ x * fatTailDensity x := by
      rw [fatTailDensity_apply, mul_one_div, le_div_iff₀ (by positivity)]
      calc
        (8 : ℝ)⁻¹ * x⁻¹ * (2 * (1 + |x|) ^ 2) ≤ (8 : ℝ)⁻¹ * x⁻¹ * (2 * (4 * x ^ 2)) := by gcongr
        _ = x := by field_simp [hx0.ne']; norm_num
    simpa [Real.norm_eq_abs, abs_of_pos hx0,
      abs_of_nonneg (mul_nonneg hx0.le (fatTailDensity_nonneg x))] using hge
  exact not_integrableOn_Ioi_inv (by simpa [IntegrableOn] using hinv.const_mul (8 : ℝ))

/-- `id` is not Bochner integrable under `fatTailMeasure`. -/
theorem not_integrable_id_fatTailMeasure : ¬ Integrable id fatTailMeasure := by
  rw [fatTailMeasure_def, densityMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      measurable_fatTailDensity.aemeasurable (Filter.Eventually.of_forall fatTailDensity_nonneg)]
  exact fun h ↦ not_integrable_id_mul_fatTailDensity (by simpa [smul_eq_mul, mul_comm] using h)

/-- `fatTailMeasure` has divergent variance (`¬ MemLp id 2 fatTailMeasure`). -/
theorem not_memLp_two_fatTailMeasure : ¬ MemLp id 2 fatTailMeasure := by
  have := isProbabilityMeasure_fatTailMeasure
  exact fun hmem ↦ not_integrable_id_fatTailMeasure (hmem.integrable one_le_two)

/-- Symmetric Cauchy principal-value integral `\int_{-R}^R x \rho_x(x)\,dx = 0` (`\bar x = 0`). -/
theorem integral_symm_id_mul_fatTailDensity (R : ℝ) :
    ∫ x in -R..R, x * fatTailDensity x = 0 := by
  have hneg : ∫ x in -R..R, (-x) * fatTailDensity (-x) = ∫ x in -R..R, x * fatTailDensity x := by
    simpa [neg_neg] using intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ x * fatTailDensity x) (a := -R) (b := R)
  have hodd : ∫ x in -R..R, (-x) * fatTailDensity (-x) = - ∫ x in -R..R, x * fatTailDensity x := by
    simp only [fatTailDensity_neg, neg_mul, intervalIntegral.integral_neg]
  linarith

/-- Coupled two-dimensional Bernoulli–Cauchy map (`\ref{Cauchy}`):
`u(t+1) = {2 u(t)}`, `x(t+1) = \tau({2 u(t)})`. -/
@[expose] noncomputable def coupledFatTailMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (Dynamics.betaMap 2 p.1, fatTailTransform (Dynamics.betaMap 2 p.1))

theorem coupledFatTailMap_def :
    coupledFatTailMap =
      fun p ↦ (Dynamics.betaMap 2 p.1, fatTailTransform (Dynamics.betaMap 2 p.1)) := rfl

@[simp]
theorem coupledFatTailMap_apply (p : ℝ × ℝ) :
    coupledFatTailMap p = (Dynamics.betaMap 2 p.1, fatTailTransform (Dynamics.betaMap 2 p.1)) := rfl

private lemma map_Ioo_left_fatTailTransform :
    (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))).map fatTailTransform =
      (volume.restrict (Set.Iio (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (fatTailDensity x)) := by
  let s : Set ℝ := Set.Ioo 0 (1 / 2); let φ' : ℝ → ℝ := fun t ↦ (2 * t ^ 2)⁻¹
  have hderiv : ∀ t ∈ s, HasDerivWithinAt fatTailTransform (φ' t) s t := fun t ht ↦ by
    have hev : (fun u : ℝ ↦ 1 - (2 * u)⁻¹) =ᶠ[𝓝 t] fatTailTransform := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      rw [fatTailTransform_of_le hu.2.le]; field_simp [hu.1.ne']
    have hd : HasDerivAt (fun u : ℝ ↦ 1 - (2 * u)⁻¹) (φ' t) t := by
      have hm : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      refine ((hasDerivAt_const t (1 : ℝ)).sub (hm.inv (by linarith [ht.1]))).congr_deriv ?_
      dsimp only [φ']; field_simp [ht.1.ne']; ring
    exact (hd.congr_of_eventuallyEq hev.symm).hasDerivWithinAt
  have hinj : Set.InjOn fatTailTransform s := fun a ha b hb hab ↦ by
    rw [fatTailTransform_of_le ha.2.le, fatTailTransform_of_le hb.2.le] at hab
    field_simp [ha.1.ne', hb.1.ne'] at hab; linarith
  have himage : fatTailTransform '' s = Set.Iio 0 := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; rw [fatTailTransform_of_le ht.2.le]
      exact div_neg_of_neg_of_pos (by linarith [ht.2]) (by linarith [ht.1])
    · intro hx; have hx1 : 0 < 1 - x := by linarith [Set.mem_Iio.mp hx]
      have hlt : (2 * (1 - x))⁻¹ < 1 / 2 := by
        rw [one_div, inv_lt_inv₀ (by positivity) zero_lt_two]; linarith [Set.mem_Iio.mp hx]
      refine ⟨(2 * (1 - x))⁻¹, ⟨by positivity, hlt⟩, ?_⟩
      rw [fatTailTransform_of_le hlt.le]; field_simp [show (2 * (1 - x))⁻¹ ≠ 0 by positivity]; ring
  have h1 : (fun t ↦ ENNReal.ofReal |φ' t| * ENNReal.ofReal (fatTailDensity (fatTailTransform t)))
      =ᵐ[volume.restrict s] 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hneg : fatTailTransform t < 0 := by
      rw [fatTailTransform_of_le ht.2.le]
      exact div_neg_of_neg_of_pos (by linarith [ht.2]) (by linarith [ht.1])
    have habs : 1 + |fatTailTransform t| = (2 * t)⁻¹ := by
      rw [abs_of_neg hneg, fatTailTransform_of_le ht.2.le]; field_simp [ht.1.ne']; ring
    have hφpos : 0 < (2 * t ^ 2)⁻¹ := inv_pos.mpr (mul_pos zero_lt_two (sq_pos_of_pos ht.1))
    have hprod : |φ' t| * fatTailDensity (fatTailTransform t) = 1 := by
      rw [fatTailDensity_apply, habs]; dsimp only [φ']; rw [abs_of_pos hφpos]
      field_simp [ht.1.ne']
    rw [← ENNReal.ofReal_mul (abs_nonneg _), hprod, ENNReal.ofReal_one, Pi.one_apply]
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioo hderiv hinj
    (f := fun x ↦ ENNReal.ofReal (fatTailDensity x))
  rwa [withDensity_congr_ae h1, withDensity_one, himage] at hcov

private lemma map_Ioo_right_fatTailTransform :
    (volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)).map fatTailTransform =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (fatTailDensity x)) := by
  let s : Set ℝ := Set.Ioo (1 / 2) 1; let φ' : ℝ → ℝ := fun t ↦ (2 * (1 - t) ^ 2)⁻¹
  have hderiv : ∀ t ∈ s, HasDerivWithinAt fatTailTransform (φ' t) s t := fun t ht ↦ by
    have hev : (fun u : ℝ ↦ -1 + (2 * (1 - u))⁻¹) =ᶠ[𝓝 t] fatTailTransform := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      rw [fatTailTransform_of_gt hu.1]; field_simp [sub_ne_zero.mpr hu.2.ne']; ring
    have hd : HasDerivAt (fun u : ℝ ↦ -1 + (2 * (1 - u))⁻¹) (φ' t) t := by
      have hs : HasDerivAt (fun u : ℝ ↦ 2 * (1 - u)) (2 * (0 - 1)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul 2
      refine ((hasDerivAt_const t (-1 : ℝ)).add (hs.inv (by linarith [ht.2]))).congr_deriv ?_
      dsimp only [φ']; field_simp [sub_ne_zero.mpr ht.2.ne']; ring
    exact (hd.congr_of_eventuallyEq hev.symm).hasDerivWithinAt
  have hinj : Set.InjOn fatTailTransform s := fun a ha b hb hab ↦ by
    rw [fatTailTransform_of_gt ha.1, fatTailTransform_of_gt hb.1] at hab
    field_simp [sub_ne_zero.mpr ha.2.ne', sub_ne_zero.mpr hb.2.ne'] at hab; linarith
  have himage : fatTailTransform '' s = Set.Ioi 0 := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; rw [fatTailTransform_of_gt ht.1]
      exact div_pos (by linarith [ht.1]) (by linarith [ht.2])
    · intro hx; have hx1 : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
      have hpos1 : 0 < (2 * (1 + x))⁻¹ := by positivity
      have hinv : (2 * (1 + x))⁻¹ < 1 / 2 := by
        rw [one_div, inv_lt_inv₀ (by positivity) zero_lt_two]; linarith [Set.mem_Ioi.mp hx]
      have hgt : 1 / 2 < 1 - (2 * (1 + x))⁻¹ := by linarith
      refine ⟨1 - (2 * (1 + x))⁻¹, ⟨hgt, by linarith⟩, ?_⟩
      rw [fatTailTransform_of_gt hgt]
      field_simp [show 1 - (1 - (2 * (1 + x))⁻¹) ≠ 0 by linarith]; ring
  have h1 : (fun t ↦ ENNReal.ofReal |φ' t| * ENNReal.ofReal (fatTailDensity (fatTailTransform t)))
      =ᵐ[volume.restrict s] 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    have hpos : 0 < fatTailTransform t := by
      rw [fatTailTransform_of_gt ht.1]; exact div_pos (by linarith [ht.1]) (by linarith [ht.2])
    have habs : 1 + |fatTailTransform t| = (2 * (1 - t))⁻¹ := by
      rw [abs_of_pos hpos, fatTailTransform_of_gt ht.1]; field_simp [ht1]; ring
    have hφpos : 0 < (2 * (1 - t) ^ 2)⁻¹ :=
      inv_pos.mpr (mul_pos zero_lt_two (sq_pos_of_pos (by linarith [ht.2])))
    have hprod : |φ' t| * fatTailDensity (fatTailTransform t) = 1 := by
      rw [fatTailDensity_apply, habs]; dsimp only [φ']; rw [abs_of_pos hφpos]
      field_simp [ht1]
    rw [← ENNReal.ofReal_mul (abs_nonneg _), hprod, ENNReal.ofReal_one, Pi.one_apply]
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioo hderiv hinj
    (f := fun x ↦ ENNReal.ofReal (fatTailDensity x))
  rwa [withDensity_congr_ae h1, withDensity_one, himage] at hcov

/-- Pushing forward the uniform distribution on `[0, 1]` by `fatTailTransform` produces
`fatTailMeasure` (`\ref{tau}`, `\ref{rhoC}`). -/
theorem map_uniformMeasure_fatTailTransform :
    (TauCeti.Probability.uniformMeasure 0 1).map fatTailTransform = fatTailMeasure := by
  have hunif : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]; simp
  have hsplit : volume.restrict (Set.Ioc (0 : ℝ) 1) =
      volume.restrict (Set.Ioo 0 (1 / 2)) + volume.restrict (Set.Ioo (1 / 2) 1) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (Set.mem_Ioc.mp h1).2 (Set.mem_Ioc.mp h2).1
    rw [← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
      Measure.restrict_union hdisj measurableSet_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have huniv : volume.restrict (Set.Iio (0 : ℝ)) + volume.restrict (Set.Ioi (0 : ℝ)) = volume := by
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic,
      ← Measure.restrict_union hdisj measurableSet_Ioi, Set.Iic_union_Ioi, Measure.restrict_univ]
  rw [hunif, hsplit, Measure.map_add _ _ measurable_fatTailTransform,
    map_Ioo_left_fatTailTransform, map_Ioo_right_fatTailTransform,
    ← withDensity_add_measure, huniv, fatTailMeasure_def, densityMeasure_def]

/-- The doubling map `Dynamics.betaMap 2` preserves `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem measurePreserving_betaMap_two_uniform :
    MeasurePreserving (Dynamics.betaMap 2)
      (TauCeti.Probability.uniformMeasure 0 1) (TauCeti.Probability.uniformMeasure 0 1) := by
  have hunif : TauCeti.Probability.uniformMeasure 0 1 = Dynamics.parryMeasure 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Dynamics.parryMeasure_natCast (m := 2) (by decide),
      TauCeti.Probability.uniformMeasure_eq_smul]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc.symm
  rw [hunif]; exact Dynamics.measurePreserving_betaMap_parryMeasure one_lt_two

/-- Pushing forward the lifted uniform measure `(u, \tau(u))` under `coupledFatTailMap` leaves it
invariant (`\ref{Cauchy}`). -/
theorem map_coupledFatTailMap_uniform :
    ((TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ (u, fatTailTransform u))).map
        coupledFatTailMap =
      (TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ (u, fatTailTransform u)) := by
  have hlift : Measurable (fun u : ℝ ↦ (u, fatTailTransform u)) :=
    measurable_id.prodMk measurable_fatTailTransform
  have hmap : Measurable coupledFatTailMap :=
    ((Dynamics.measurable_betaMap 2).comp measurable_fst).prodMk
      (measurable_fatTailTransform.comp ((Dynamics.measurable_betaMap 2).comp measurable_fst))
  rw [Measure.map_map hmap hlift]
  have hcomp : coupledFatTailMap ∘ (fun u : ℝ ↦ (u, fatTailTransform u)) =
      (fun v : ℝ ↦ (v, fatTailTransform v)) ∘ Dynamics.betaMap 2 := by ext u <;> rfl
  rw [hcomp, ← Measure.map_map hlift (Dynamics.measurable_betaMap 2),
    measurePreserving_betaMap_two_uniform.map_eq]

/-- The second marginal of the stationary measure of `coupledFatTailMap` is `fatTailMeasure`. -/
theorem map_snd_uniform_fatTailTransform :
    ((TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ (u, fatTailTransform u))).map
        Prod.snd =
      fatTailMeasure := by
  have hlift : Measurable (fun u : ℝ ↦ (u, fatTailTransform u)) :=
    measurable_id'.prodMk measurable_fatTailTransform
  rw [Measure.map_map measurable_snd hlift]
  exact map_uniformMeasure_fatTailTransform

end FatTailTransformAndMap

section FatTailDispersionAndCauchyCLT

/-- The characteristic function of `fatTailMeasure` is purely real and equals
`\int_0^\infty \cos(t x) / (1 + x)^2 \, dx`. -/
theorem charFun_fatTailMeasure_eq_integral (t : ℝ) :
    MeasureTheory.charFun fatTailMeasure t =
      ((∫ x in Set.Ioi (0 : ℝ), Real.cos (t * x) / (1 + x) ^ 2 : ℝ) : ℂ) := by
  rw [charFun_apply_real, fatTailMeasure_def, densityMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal measurable_fatTailDensity.aemeasurable
      (Filter.Eventually.of_forall fatTailDensity_nonneg)]
  have hcos_int : Integrable (fun x : ℝ ↦ fatTailDensity x * Real.cos (t * x)) :=
    integrable_fatTailDensity.mono'
      (measurable_fatTailDensity.aestronglyMeasurable.mul (by fun_prop))
      (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fatTailDensity_nonneg x)] using
          mul_le_of_le_one_right (fatTailDensity_nonneg x) (Real.abs_cos_le_one _))
  have hsin_int : Integrable (fun x : ℝ ↦ fatTailDensity x * Real.sin (t * x)) :=
    integrable_fatTailDensity.mono'
      (measurable_fatTailDensity.aestronglyMeasurable.mul (by fun_prop))
      (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fatTailDensity_nonneg x)] using
          mul_le_of_le_one_right (fatTailDensity_nonneg x) (Real.abs_sin_le_one _))
  have hsplit : (fun x : ℝ ↦ fatTailDensity x • Complex.exp ((t : ℂ) * x * Complex.I)) =
      fun x ↦ ((fatTailDensity x * Real.cos (t * x) : ℝ) : ℂ) +
        ((fatTailDensity x * Real.sin (t * x) : ℝ) : ℂ) * Complex.I := by
    ext x
    rw [Complex.real_smul, show (t : ℂ) * x * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]; push_cast; ring
  have hsin_zero : ∫ x : ℝ, fatTailDensity x * Real.sin (t * x) = 0 := by
    have hneg := integral_neg_eq_self (fun x ↦ fatTailDensity x * Real.sin (t * x)) volume
    have hodd : ∫ x : ℝ, fatTailDensity (-x) * Real.sin (t * (-x)) =
        - ∫ x : ℝ, fatTailDensity x * Real.sin (t * x) := by
      simp only [fatTailDensity_neg, mul_neg, Real.sin_neg, integral_neg]
    linarith
  rw [hsplit, integral_add hcos_int.ofReal (hsin_int.ofReal.mul_const _), integral_mul_const]
  have hre_int : ∫ a : ℝ, ((fatTailDensity a * Real.cos (t * a) : ℝ) : ℂ) =
      ((∫ a : ℝ, fatTailDensity a * Real.cos (t * a) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  have him_int : ∫ a : ℝ, ((fatTailDensity a * Real.sin (t * a) : ℝ) : ℂ) =
      ((∫ a : ℝ, fatTailDensity a * Real.sin (t * a) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hre_int, him_int, hsin_zero, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_inj]
  have heven : (fun x : ℝ ↦ fatTailDensity (|x|) * Real.cos (t * |x|)) =
      fun x ↦ fatTailDensity x * Real.cos (t * x) := by
    ext x; rcases abs_choice x with hx | hx <;> simp [hx]
  rw [← heven, integral_comp_abs (f := fun x : ℝ ↦ fatTailDensity x * Real.cos (t * x)),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  rw [fatTailDensity_apply, abs_of_pos hx0]; field_simp

/-- Half-line Dirichlet-type integral `\int_0^\infty (1 - \cos u)/u^2\,du = \pi / 2`. -/
theorem integral_Ioi_one_sub_cos_div_sq :
    ∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos u) / u ^ 2 = Real.pi / 2 := by
  have h := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos (q := 1) zero_lt_one one_lt_two 1
  simp only [abs_one, Real.one_rpow, one_mul, mul_one, show (1 + 1 : ℝ) = 2 by norm_num,
    Real.Gamma_two, Real.sin_pi_div_two] at h
  have heq : Set.EqOn (fun u : ℝ ↦ u ^ (-2 : ℝ) * (1 - Real.cos u))
      (fun u : ℝ ↦ (1 - Real.cos u) / u ^ 2) (Set.Ioi 0) := fun u hu ↦ by
    dsimp only; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hu),
      Real.rpow_natCast, inv_mul_eq_div]
  rwa [← setIntegral_congr_fun measurableSet_Ioi heq]

/-- Small-frequency behavior of the characteristic function of `fatTailMeasure` (`\ref{fat}`):
`(1 - \mathrm{Re}\,\hat\rho_x(t)) / |t| \to \pi / 2` as `t \to 0`, identifying the Cauchy
dispersion parameter `\gamma_s = \pi / 2`. -/
theorem tendsto_one_sub_charFun_fatTailMeasure_div_abs :
    Tendsto (fun t : ℝ ↦ (1 - (MeasureTheory.charFun fatTailMeasure t).re) / |t|)
      (𝓝[≠] 0) (𝓝 (Real.pi / 2)) := by
  have h_one_eq : Set.EqOn (fun x : ℝ ↦ 2 * fatTailDensity x) (fun x : ℝ ↦ 1 / (1 + x) ^ 2)
      (Set.Ioi 0) := fun x hx ↦ by
    dsimp only; rw [fatTailDensity_apply, abs_of_pos hx]; field_simp
  have h_one : ∫ x in Set.Ioi (0 : ℝ), (1 : ℝ) / (1 + x) ^ 2 = 1 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi h_one_eq, integral_const_mul,
      integral_Ioi_fatTailDensity]; norm_num
  have h_one_int : IntegrableOn (fun x : ℝ ↦ (1 : ℝ) / (1 + x) ^ 2) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_fatTailDensity_Ioi.const_mul 2) h_one_eq measurableSet_Ioi
  have h_diff_eq : ∀ t ≠ 0,
      (1 - (MeasureTheory.charFun fatTailMeasure t).re) / |t| =
        ∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos u) / (|t| + u) ^ 2 := fun t ht ↦ by
    have hr : 0 < |t| := abs_pos.mpr ht
    have h_cos_int : IntegrableOn (fun x : ℝ ↦ Real.cos (t * x) / (1 + x) ^ 2) (Set.Ioi 0) := by
      refine h_one_int.mono' ((Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hp : 0 < (1 + x) ^ 2 := by have := Set.mem_Ioi.mp hx; positivity
      simpa [Real.norm_eq_abs, abs_div, abs_of_pos hp] using
        div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hp.le
    rw [charFun_fatTailMeasure_eq_integral, Complex.ofReal_re,
      show 1 - ∫ x in Set.Ioi (0 : ℝ), Real.cos (t * x) / (1 + x) ^ 2 =
        (∫ x in Set.Ioi (0 : ℝ), (1 : ℝ) / (1 + x) ^ 2) -
          ∫ x in Set.Ioi (0 : ℝ), Real.cos (t * x) / (1 + x) ^ 2 by rw [h_one],
      ← integral_sub h_one_int h_cos_int]
    have hcos_abs : (fun x : ℝ ↦ (1 : ℝ) / (1 + x) ^ 2 - Real.cos (t * x) / (1 + x) ^ 2) =
        fun x ↦ (1 - Real.cos (|t| * x)) / (1 + x) ^ 2 := by
      ext x; rcases abs_choice t with h | h <;> simp [h, sub_div]
    rw [hcos_abs, div_eq_inv_mul, ← integral_const_mul]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (1 - Real.cos u) / (|t| + u) ^ 2) 0 hr
    rw [mul_zero] at hsub
    have h_int : (fun x : ℝ ↦ |t|⁻¹ * ((1 - Real.cos (|t| * x)) / (1 + x) ^ 2)) =
        fun x ↦ |t| * ((1 - Real.cos (|t| * x)) / (|t| + |t| * x) ^ 2) := by
      ext x; rw [show |t| + |t| * x = |t| * (1 + x) by ring, mul_pow]; field_simp [hr.ne']
    rw [h_int, integral_const_mul, hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have h_bound_int : IntegrableOn (fun u : ℝ ↦ (1 - Real.cos u) / u ^ 2) (Set.Ioi 0) := by
    refine (TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (q := 1) (t := 1)
      zero_lt_one one_lt_two).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only; rw [one_mul, show (-(1 + 1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (le_of_lt hu), Real.rpow_natCast, inv_mul_eq_div]
  have h_dct :
      Tendsto (fun t : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos u) / (|t| + u) ^ 2)
        (𝓝[≠] 0) (𝓝 (∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos u) / u ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ (1 - Real.cos u) / u ^ 2) ?_ ?_ h_bound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ ?_).aestronglyMeasurable
        measurableSet_Ioi
      have : 0 < |t| + u := by linarith [abs_pos.mpr ht, Set.mem_Ioi.mp hu]
      positivity
    · filter_upwards [self_mem_nhdsWithin] with t (_ : t ≠ 0)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hnum : 0 ≤ 1 - Real.cos u := sub_nonneg.mpr (Real.cos_le_one u)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum (sq_nonneg _))]
      exact div_le_div_of_nonneg_left hnum (sq_pos_of_pos hu)
        (by gcongr; exact le_add_of_nonneg_left (abs_nonneg t))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hc : ContinuousAt (fun t : ℝ ↦ (1 - Real.cos u) / (|t| + u) ^ 2) 0 :=
        ContinuousAt.div continuousAt_const
          ((continuous_abs.continuousAt.add continuousAt_const).pow 2) (by positivity)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [integral_Ioi_one_sub_cos_div_sq] at h_dct
  exact h_dct.congr'
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (h_diff_eq t ht).symm)

/-- Pointwise convergence of `(charFun fatTailMeasure (t / N))^N` to the characteristic
function of the centered Cauchy law with scale `\gamma_s = \pi / 2` (`\ref{fat}`). -/
theorem tendsto_charFun_fatTailMeasure_pow_div (t : ℝ) :
    Tendsto (fun N : ℕ ↦ (MeasureTheory.charFun fatTailMeasure (t / N)) ^ N) atTop
      (𝓝 (MeasureTheory.charFun (ProbabilityTheory.cauchyMeasure 0 (Real.toNNReal (Real.pi / 2)))
        t)) := by
  rw [charFun_cauchyMeasure_centered (by positivity)]
  have hreal_rew : (fun N : ℕ ↦ (MeasureTheory.charFun fatTailMeasure (t / N)) ^ N) =
      fun N : ℕ ↦ (((MeasureTheory.charFun fatTailMeasure (t / N)).re ^ N : ℝ) : ℂ) := by
    ext N
    have hre : MeasureTheory.charFun fatTailMeasure (t / N) =
        ((MeasureTheory.charFun fatTailMeasure (t / N)).re : ℂ) := by
      rw [charFun_fatTailMeasure_eq_integral, Complex.ofReal_re]
    conv_lhs => rw [hre]
    push_cast; rfl
  rw [hreal_rew, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
  rcases eq_or_ne t 0 with rfl | ht
  · have huniv : fatTailMeasure.real Set.univ = 1 := by
      rw [Measure.real, isProbabilityMeasure_fatTailMeasure.measure_univ, ENNReal.toReal_one]
    simp [MeasureTheory.charFun_zero, huniv]
  · let g : ℕ → ℝ := fun N ↦ (MeasureTheory.charFun fatTailMeasure (t / N)).re - 1
    have ht_div : Tendsto (fun N : ℕ ↦ t / (N : ℝ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
        ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact div_ne_zero ht (Nat.cast_ne_zero.mpr (by omega))
    have hNg : Tendsto (fun N : ℕ ↦ (N : ℝ) * g N) atTop (𝓝 (-(Real.pi / 2 * |t|))) := by
      have hev : ∀ᶠ N : ℕ in atTop, (N : ℝ) * g N =
          -|t| * ((1 - (MeasureTheory.charFun fatTailMeasure (t / N)).re) / |t / (N : ℝ)|) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        dsimp only [g]; rw [abs_div, abs_of_pos hNpos]; field_simp [abs_pos.mpr ht, hNpos.ne']; ring
      rw [tendsto_congr' hev]
      simpa [neg_mul, mul_comm] using (tendsto_one_sub_charFun_fatTailMeasure_div_abs.comp
        ht_div).const_mul (-|t|)
    exact (Real.tendsto_one_add_pow_exp_of_tendsto hNg).congr'
      (Filter.Eventually.of_forall fun N ↦ by dsimp only [g]; ring_nf)

/-- I.i.d. Cauchy convergence for `N⁻¹`-scaled sums of samples drawn from `fatTailMeasure`
(`\ref{sNa}`, `\ref{fat}` with `\alpha = 1`, `\gamma_s = \pi / 2`). -/
theorem tendsto_charFun_iid_fatTail_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) fatTailMeasure P)
    (t : ℝ) :
    Tendsto (fun N : ℕ ↦
        MeasureTheory.charFun (P.map (fun ω ↦ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, X j ω)) t)
      atTop
      (𝓝 (MeasureTheory.charFun (ProbabilityTheory.cauchyMeasure 0 (Real.toNNReal (Real.pi / 2)))
        t)) := by
  have hev : ∀ N : ℕ,
      MeasureTheory.charFun (P.map (fun ω ↦ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, X j ω)) t =
        (MeasureTheory.charFun fatTailMeasure (t / N)) ^ N := fun N ↦ by
    have hmeas : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range N, X j ω) P :=
      Finset.aemeasurable_fun_sum _ fun j _ ↦ (hlaw j).aemeasurable
    have hind : iIndepFun ((Finset.range N).restrict X) P :=
      hindep.precomp (g := (Subtype.val : Finset.range N → ℕ)) Subtype.val_injective
    have hsum_fn : (∑ j ∈ Finset.range N, X j) = fun ω ↦ ∑ j ∈ Finset.range N, X j ω := by
      ext ω; simp
    have hprod := hind.charFun_map_finsetSum_eq_prod (fun j _ ↦ (hlaw j).aemeasurable)
    rw [charFun_map_mul_comp hmeas, ← hsum_fn, hprod]; simp [(hlaw _).map_eq, inv_mul_eq_div]
  exact (tendsto_charFun_fatTailMeasure_pow_div t).congr (fun N ↦ (hev N).symm)

end FatTailDispersionAndCauchyCLT

section RandomSamplingCumulantAndKLD

/-- Characteristic function of the `N^{-1/2}`-normalized i.i.d. sum (`\ref{appB1}`):
`G_{s_N}(k) = [G_x(k / \sqrt{N})]^N`. -/
theorem charFun_map_normalizedSum_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) μ P) (N : ℕ) (k : ℝ) :
    MeasureTheory.charFun
        (P.map (fun ω ↦ (Real.sqrt N)⁻¹ * ∑ j ∈ Finset.range N, X j ω)) k =
      (MeasureTheory.charFun μ (k / Real.sqrt N)) ^ N := by
  have hmeas : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range N, X j ω) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hlaw j).aemeasurable
  have hind : iIndepFun ((Finset.range N).restrict X) P :=
    hindep.precomp (g := (Subtype.val : Finset.range N → ℕ)) Subtype.val_injective
  have hsum_fn : (∑ j ∈ Finset.range N, X j) = fun ω ↦ ∑ j ∈ Finset.range N, X j ω := by
    ext ω; simp
  have hprod := hind.charFun_map_finsetSum_eq_prod (fun j _ ↦ (hlaw j).aemeasurable)
  rw [charFun_map_mul_comp hmeas, ← hsum_fn, hprod]; simp [(hlaw _).map_eq, inv_mul_eq_div]

private lemma zero_mem_interior_integrableExpSet_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : Ω → ℝ} (hX : HasLaw X μ P)
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) :
    (0 : ℝ) ∈ interior (integrableExpSet X P) := by
  have heq : integrableExpSet X P = integrableExpSet id μ := by
    ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    rw [← hX.map_eq, integrable_map_measure (by fun_prop) hX.aemeasurable]; rfl
  rwa [heq]

/-- Exact `N`-scaling of the `j`-th cumulant of an i.i.d. `N^{-1/2}`-normalized sum
(`\ref{appB1}`–`\ref{appB3}`): `\kappa_j(s_N) = N^{1 - j/2} \kappa_j(x)`. -/
theorem cumulant_normalizedSum_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P)
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    cumulant (fun ω ↦ (Real.sqrt N)⁻¹ * ∑ i ∈ Finset.range N, X i ω) j P =
      (N : ℝ) ^ (1 - (j : ℝ) / 2) * cumulant id j μ := by
  have := hindep.isProbabilityMeasure
  have hXexp : ∀ i ∈ Finset.range N, (0 : ℝ) ∈ interior (integrableExpSet (X i) P) :=
    fun i _ ↦ zero_mem_interior_integrableExpSet_of_hasLaw (hlaw i) hμ
  have hSexp : (0 : ℝ) ∈ interior (integrableExpSet (∑ i ∈ Finset.range N, X i) P) :=
    hindep.zero_mem_interior_integrableExpSet_sum hXexp
  have hfn : (fun ω ↦ (Real.sqrt N)⁻¹ * ∑ i ∈ Finset.range N, X i ω) =
      fun ω ↦ (Real.sqrt N)⁻¹ * (∑ i ∈ Finset.range N, X i) ω := by ext ω; simp
  rw [hfn, cumulant_const_mul hSexp, hindep.cumulant_sum hXexp]
  have hcum : ∀ i : ℕ, cumulant (X i) j P = cumulant id j μ := fun i ↦ by
    rw [← cumulant_id_map (hlaw i).aemeasurable, (hlaw i).map_eq]
  simp_rw [hcum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ))) j,
    ← Real.rpow_mul hNpos.le]
  conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
  rw [← Real.rpow_add hNpos]; congr 1; ring

/-- At order `j = 2`, the variance cumulant of the normalized i.i.d. sum equals `variance id μ`
independently of `N ≥ 1` (`\ref{appB2}`). -/
theorem cumulant_normalizedSum_iid_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P)
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) {N : ℕ} (hN : 1 ≤ N) :
    cumulant (fun ω ↦ (Real.sqrt N)⁻¹ * ∑ i ∈ Finset.range N, X i ω) 2 P = variance id μ := by
  have := (hlaw 0).isProbabilityMeasure_iff.mp hindep.isProbabilityMeasure
  rw [cumulant_normalizedSum_iid hindep hlaw hμ hN 2]; norm_num [cumulant_two_eq_variance hμ]

/-- Reflection symmetry `μ.map (-·) = μ` annihilates all odd-order cumulants (`\ref{appB3}`). -/
theorem cumulant_odd_eq_zero_of_map_neg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (hsym : μ.map (-·) = μ)
    {n : ℕ} (hn : Odd n) :
    cumulant id n μ = 0 := by
  have h1 : cumulant (-id) n μ = (-1 : ℝ) ^ n * cumulant id n μ := cumulant_neg hμ n
  have h2 : cumulant (-id) n μ = cumulant id n (μ.map (-·)) :=
    (cumulant_id_map (by fun_prop) n).symm
  rw [hsym] at h2; rw [h2, hn.neg_one_pow, neg_one_mul] at h1; linarith

/-- Reflection symmetry `μ.map (-·) = μ` implies `\kappa_3 = 0` (`\ref{appB3}`). -/
theorem cumulant_three_eq_zero_of_map_neg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (hsym : μ.map (-·) = μ) :
    cumulant id 3 μ = 0 :=
  cumulant_odd_eq_zero_of_map_neg hμ hsym (by decide)

private lemma moment_odd_eq_zero_of_map_neg {μ : Measure ℝ}
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (hsym : μ.map (-·) = μ)
    {n : ℕ} (hn : Odd n) :
    moment id n μ = 0 := by
  have hint : Integrable (fun x : ℝ ↦ x ^ n) μ :=
    integrable_pow_of_zero_mem_interior_integrableExpSet hμ n
  have h1 : moment id n μ = ∫ x, x ^ n ∂(μ.map (-·)) := by rw [hsym, moment_def]; rfl
  rw [integral_map (by fun_prop) (by rw [hsym]; exact hint.aestronglyMeasurable)] at h1
  have h2 : ∫ x, (-x) ^ n ∂μ = - moment id n μ := by
    simp only [hn.neg_pow, integral_neg, moment_def]; rfl
  linarith

private lemma integrable_abs_pow_of_zero_mem_interior {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ n) μ := by
  have h1 : Integrable (fun x : ℝ ↦ (1 : ℝ) + x ^ (2 * n)) μ :=
    (integrable_const 1).add (integrable_pow_of_zero_mem_interior_integrableExpSet hμ (2 * n))
  refine h1.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx2n : 0 ≤ x ^ (2 * n) := (even_two_mul n).pow_nonneg x
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) n)]
  rcases le_or_gt |x| 1 with hx | hx
  · linarith [pow_le_one₀ (abs_nonneg x) hx (n := n)]
  · have hpow : |x| ^ n ≤ |x| ^ (2 * n) := pow_le_pow_right₀ hx.le (by omega)
    rw [pow_mul, sq_abs, ← pow_mul] at hpow; linarith

private lemma charFun_sub_taylor_three_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (hmean : ∫ x, x ∂μ = 0) (u : ℝ) :
    ‖MeasureTheory.charFun μ u -
        (1 - (variance id μ : ℂ) * (u : ℂ) ^ 2 / 2 -
          Complex.I * (cumulant id 3 μ : ℂ) * (u : ℂ) ^ 3 / 6)‖ ≤
      (∫ x, x ^ 4 ∂μ) * u ^ 4 / 24 := by
  have hb := ProbabilityTheory.norm_charFun_sub_charFunTaylorPoly_le
    (integrable_abs_pow_of_zero_mem_interior hμ 4) u
  have hv : ∫ x : ℝ, x ^ 2 ∂μ = variance id μ := by
    rw [variance_eq_sub (memLp_of_mem_interior_integrableExpSet hμ 2)]; simp [hmean]
  have hk3 : ∫ x : ℝ, x ^ 3 ∂μ = cumulant id 3 μ := by
    rw [cumulant_three_eq_moment hμ, moment_one]; simp [moment_def, hmean]
  have hpoly : ProbabilityTheory.charFunTaylorPoly μ 3 u =
      1 - (variance id μ : ℂ) * (u : ℂ) ^ 2 / 2 -
        Complex.I * (cumulant id 3 μ : ℂ) * (u : ℂ) ^ 3 / 6 := by
    rw [ProbabilityTheory.charFunTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, integral_const, probReal_univ,
      one_smul, Complex.ofReal_one, mul_one, pow_one, Nat.factorial_one, hmean, Complex.ofReal_zero,
      mul_zero, add_zero, hv, hk3, Nat.factorial_two, show (3 : ℕ).factorial = 6 by decide]
    rw [mul_pow, Complex.I_sq, mul_pow, Complex.I_pow_three]; push_cast; ring
  have hpow4 : ∀ y : ℝ, |y| ^ 4 = y ^ 4 := fun y ↦ by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
  rw [← hpoly]; refine hb.trans_eq ?_
  simp_rw [hpow4, show (4 : ℕ).factorial = 24 by decide]; push_cast; ring

private lemma charFun_sub_taylor_four_symmetric_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (hsym : μ.map (-·) = μ) (u : ℝ) :
    ‖MeasureTheory.charFun μ u -
        (1 - (variance id μ : ℂ) * (u : ℂ) ^ 2 / 2 +
          ((cumulant id 4 μ + 3 * variance id μ ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ 4 / 24)‖ ≤
      (∫ x, |x| ^ 5 ∂μ) * |u| ^ 5 / 120 := by
  have hb := ProbabilityTheory.norm_charFun_sub_charFunTaylorPoly_le
    (integrable_abs_pow_of_zero_mem_interior hμ 5) u
  have hm1 : ∫ x : ℝ, x ∂μ = 0 := by
    simpa [moment_one] using moment_odd_eq_zero_of_map_neg hμ hsym (n := 1) odd_one
  have hm3 : ∫ x : ℝ, x ^ 3 ∂μ = 0 := by
    simpa [moment_def] using moment_odd_eq_zero_of_map_neg hμ hsym (n := 3) (by decide)
  have hm2 : ∫ x : ℝ, x ^ 2 ∂μ = variance id μ := by
    rw [variance_eq_sub (memLp_of_mem_interior_integrableExpSet hμ 2)]; simp [hm1]
  have hm4 : ∫ x : ℝ, x ^ 4 ∂μ = cumulant id 4 μ + 3 * variance id μ ^ 2 := by
    have h4 := cumulant_four_eq_centralMoment hμ
    have h2 := cumulant_two_eq_centralMoment hμ
    rw [cumulant_two_eq_variance hμ] at h2
    have hc4 : centralMoment id 4 μ = ∫ x : ℝ, x ^ 4 ∂μ := by simp [centralMoment, hm1]
    rw [hc4, ← h2] at h4; linarith
  have hpoly : ProbabilityTheory.charFunTaylorPoly μ 4 u =
      1 - (variance id μ : ℂ) * (u : ℂ) ^ 2 / 2 +
        ((cumulant id 4 μ + 3 * variance id μ ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ 4 / 24 := by
    rw [ProbabilityTheory.charFunTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, integral_const, probReal_univ,
      one_smul, Complex.ofReal_one, mul_one, pow_one, Nat.factorial_one, hm1, hm2, hm3, hm4,
      Complex.ofReal_zero, mul_zero, add_zero, Nat.factorial_two,
      show (4 : ℕ).factorial = 24 by decide]
    rw [mul_pow, Complex.I_sq, mul_pow, Complex.I_pow_four]; push_cast; ring
  rw [← hpoly]; exact hb.trans_eq (by rw [show (5 : ℕ).factorial = 120 by decide]; push_cast; ring)

private lemma tendsto_sqrt_mul_log_one_add_of_quad_approx {z P B : ℕ → ℂ} {L : ℂ}
    {C1 C2 : ℝ}
    (hz : ∀ᶠ N : ℕ in atTop, ‖z N‖ ≤ C1 / N)
    (hzP : ∀ᶠ N : ℕ in atTop, ‖z N - P N‖ ≤ C2 / (N : ℝ) ^ 2)
    (hlim : Tendsto (fun N : ℕ ↦ (Real.sqrt N : ℂ) * (N : ℂ) * P N + B N - L) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (Real.sqrt N : ℂ) * (N : ℂ) * Complex.log (1 + z N) + B N)
      atTop (𝓝 L) := by
  have herr : ∀ᶠ N : ℕ in atTop,
      ‖(Real.sqrt N : ℂ) * (N : ℂ) * (Complex.log (1 + z N) - P N)‖ ≤
        (C1 ^ 2 + C2) / Real.sqrt N := by
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (max 1 (2 * C1)))
    filter_upwards [hz, hzP, eventually_ge_atTop N0] with N hzN hzPN hN
    have hN1 : (1 : ℝ) ≤ N := (le_max_left _ _).trans (hN0 N hN)
    have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
    have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hsqN : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hNpos.le).symm
    have hz_half : ‖z N‖ ≤ 1 / 2 := hzN.trans (by
      rw [div_le_div_iff₀ hNpos zero_lt_two]; linarith [(le_max_right _ _).trans (hN0 N hN)])
    have hlog2 : ‖Complex.log (1 + z N) - z N‖ ≤ C1 ^ 2 / (N : ℝ) ^ 2 := by
      have hinv : (1 - ‖z N‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      have hinv_nn : 0 ≤ (1 - ‖z N‖)⁻¹ := inv_nonneg.mpr (by linarith)
      calc
        ‖Complex.log (1 + z N) - z N‖ ≤ ‖z N‖ ^ 2 * (1 - ‖z N‖)⁻¹ / 2 :=
          Complex.norm_log_one_add_sub_self_le (hz_half.trans_lt (by norm_num))
        _ ≤ (C1 / N) ^ 2 * 2 / 2 := by gcongr
        _ = C1 ^ 2 / (N : ℝ) ^ 2 := by ring
    have htri : ‖Complex.log (1 + z N) - P N‖ ≤ (C1 ^ 2 + C2) / (N : ℝ) ^ 2 :=
      (norm_sub_le_norm_sub_add_norm_sub _ (z N) _).trans
        ((add_le_add hlog2 hzPN).trans_eq (by ring))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt N * N * ‖Complex.log (1 + z N) - P N‖
          ≤ Real.sqrt N * N * ((C1 ^ 2 + C2) / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
      _ = Real.sqrt N * (Real.sqrt N * Real.sqrt N) * ((C1 ^ 2 + C2) / (N : ℝ) ^ 2) := by
            rw [← hsqN]
      _ = (C1 ^ 2 + C2) / Real.sqrt N := by
            rw [← hsqN]; field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hNpos.le]
  have ht_zero : Tendsto (fun N : ℕ ↦ (C1 ^ 2 + C2) / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hzero : Tendsto (fun N : ℕ ↦ (Real.sqrt N : ℂ) * (N : ℂ) * (Complex.log (1 + z N) - P N))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) herr ht_zero)
  rw [← tendsto_sub_nhds_zero_iff]
  have hsum := hzero.add hlim
  rw [add_zero] at hsum
  exact hsum.congr fun N ↦ by ring

private lemma tendsto_nat_sq_mul_log_one_add_of_cubic_approx {z w q B : ℕ → ℂ} {L : ℂ}
    {C1 C3 C5 : ℝ} (hC1 : 0 ≤ C1) (hC3 : 0 ≤ C3)
    (hz : ∀ᶠ N : ℕ in atTop, ‖z N‖ ≤ C1 / N)
    (hzw : ∀ᶠ N : ℕ in atTop, ‖z N - w N‖ ≤ C3 / (N : ℝ) ^ 2)
    (hw : ∀ᶠ N : ℕ in atTop, ‖w N‖ ≤ C1 / N)
    (hrem : ∀ᶠ N : ℕ in atTop, ‖z N - (w N + q N)‖ ≤ C5 / ((N : ℝ) ^ 2 * Real.sqrt N))
    (hlim : Tendsto (fun N : ℕ ↦ (N : ℂ) ^ 2 * (w N + q N - w N ^ 2 / 2) + B N - L)
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℂ) ^ 2 * Complex.log (1 + z N) + B N) atTop (𝓝 L) := by
  let Ctot := 2 * C1 ^ 3 / 3 + C1 * C3 + C5
  have herr : ∀ᶠ N : ℕ in atTop,
      ‖(N : ℂ) ^ 2 * (Complex.log (1 + z N) - (w N + q N - w N ^ 2 / 2))‖ ≤
        Ctot / Real.sqrt N := by
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (max 1 (2 * C1)))
    filter_upwards [hz, hzw, hw, hrem, eventually_ge_atTop N0] with N hzN hzwN hwN hremN hN
    have hN1 : (1 : ℝ) ≤ N := (le_max_left _ _).trans (hN0 N hN)
    have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
    have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hz_half : ‖z N‖ ≤ 1 / 2 := hzN.trans (by
      rw [div_le_div_iff₀ hNpos zero_lt_two]; linarith [(le_max_right _ _).trans (hN0 N hN)])
    have hlogTaylor3 : Complex.logTaylor 3 (z N) = z N - z N ^ 2 / 2 := by
      rw [Complex.logTaylor, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num; ring
    have hlog3 :
        ‖Complex.log (1 + z N) - (z N - z N ^ 2 / 2)‖ ≤ 2 * C1 ^ 3 / (3 * (N : ℝ) ^ 3) := by
      have hinv : (1 - ‖z N‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      have hinv_nn : 0 ≤ (1 - ‖z N‖)⁻¹ := inv_nonneg.mpr (by linarith)
      have hb := Complex.norm_log_sub_logTaylor_le (z := z N) 2 (hz_half.trans_lt (by norm_num))
      norm_num at hb
      rw [hlogTaylor3] at hb
      calc
        ‖Complex.log (1 + z N) - (z N - z N ^ 2 / 2)‖ ≤ ‖z N‖ ^ 3 * (1 - ‖z N‖)⁻¹ / 3 := hb
        _ ≤ (C1 / N) ^ 3 * 2 / 3 := by gcongr
        _ = 2 * C1 ^ 3 / (3 * (N : ℝ) ^ 3) := by ring
    have hsq_err : ‖(z N ^ 2 - w N ^ 2) / 2‖ ≤ C1 * C3 / (N : ℝ) ^ 3 := by
      rw [norm_div, Complex.norm_ofNat, sq_sub_sq, norm_mul]
      have hzw_add : ‖z N + w N‖ ≤ 2 * C1 / N :=
        (norm_add_le _ _).trans ((add_le_add hzN hwN).trans_eq (by ring))
      calc
        ‖z N + w N‖ * ‖z N - w N‖ / 2 ≤ (2 * C1 / N) * (C3 / (N : ℝ) ^ 2) / 2 := by gcongr
        _ = C1 * C3 / (N : ℝ) ^ 3 := by ring
    have hsplit : Complex.log (1 + z N) - (w N + q N - w N ^ 2 / 2) =
        (Complex.log (1 + z N) - (z N - z N ^ 2 / 2)) - (z N ^ 2 - w N ^ 2) / 2 +
          (z N - (w N + q N)) := by ring
    rw [hsplit, norm_mul, norm_pow, Complex.norm_natCast]
    have hNsq : Real.sqrt N ≤ N := by nlinarith [Real.sq_sqrt hNpos.le]
    have hb1 : (N : ℝ) ^ 2 * ‖Complex.log (1 + z N) - (z N - z N ^ 2 / 2)‖ ≤
        (2 * C1 ^ 3 / 3) / Real.sqrt N :=
      (mul_le_mul_of_nonneg_left hlog3 (sq_nonneg _)).trans
        ((by field_simp [hNpos.ne'] : (N : ℝ) ^ 2 * (2 * C1 ^ 3 / (3 * (N : ℝ) ^ 3)) =
          (2 * C1 ^ 3 / 3) / N).trans_le (div_le_div_of_nonneg_left (by positivity) hsq_pos hNsq))
    have hb2 : (N : ℝ) ^ 2 * ‖(z N ^ 2 - w N ^ 2) / 2‖ ≤ (C1 * C3) / Real.sqrt N :=
      (mul_le_mul_of_nonneg_left hsq_err (sq_nonneg _)).trans
        ((by field_simp [hNpos.ne'] : (N : ℝ) ^ 2 * (C1 * C3 / (N : ℝ) ^ 3) =
          (C1 * C3) / N).trans_le (div_le_div_of_nonneg_left (by positivity) hsq_pos hNsq))
    have hb3 : (N : ℝ) ^ 2 * ‖z N - (w N + q N)‖ ≤ C5 / Real.sqrt N :=
      (mul_le_mul_of_nonneg_left hremN (sq_nonneg _)).trans_eq
        (by field_simp [hNpos.ne', hsq_pos.ne'])
    grw [norm_add_le, norm_sub_le]
    rw [mul_add, mul_add]
    exact (add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by dsimp [Ctot]; ring)
  have ht_zero : Tendsto (fun N : ℕ ↦ Ctot / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hzero : Tendsto (fun N : ℕ ↦ (N : ℂ) ^ 2 * (Complex.log (1 + z N) -
      (w N + q N - w N ^ 2 / 2))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) herr ht_zero)
  rw [← tendsto_sub_nhds_zero_iff]
  have hsum := hzero.add hlim
  rw [add_zero] at hsum
  exact hsum.congr fun N ↦ by ring

/-- Leading `N^{-1/2}` cumulant asymptotics for the characteristic-function logarithm of
`N^{-1/2}`-normalized i.i.d. sums in the general asymmetric case (`\ref{appB1}`–`\ref{appB3}`):
`\sqrt{N}\bigl(N \ln G_x(-k/\sqrt{N}) + \tfrac{1}{2}\sigma_x^2 k^2\bigr) \to
i \kappa_3 k^3 / 6`. -/
theorem tendsto_sqrt_mul_log_charFun_asymmetric {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (hmean : ∫ x, x ∂μ = 0) (k : ℝ) :
    Tendsto (fun N : ℕ ↦ (Real.sqrt N : ℂ) * ((N : ℂ) *
        Complex.log (MeasureTheory.charFun μ (-k / Real.sqrt N)) +
          (variance id μ : ℂ) * (k : ℂ) ^ 2 / 2))
      atTop (𝓝 (Complex.I * (cumulant id 3 μ : ℂ) * (k : ℂ) ^ 3 / 6)) := by
  let σ2 := variance id μ; let κ3 := cumulant id 3 μ; let M4 := ∫ x, x ^ 4 ∂μ
  have hσ2 : 0 ≤ σ2 := variance_nonneg _ _
  have hM4 : 0 ≤ M4 := integral_nonneg fun x ↦ by positivity
  let C1 := M4 * k ^ 4 / 24 + σ2 * k ^ 2 / 2 + |κ3| * |k| ^ 3 / 6
  let z : ℕ → ℂ := fun N ↦ MeasureTheory.charFun μ (-k / Real.sqrt N) - 1
  let P : ℕ → ℂ := fun N ↦ -(σ2 : ℂ) * (k : ℂ) ^ 2 / (2 * (N : ℂ)) +
    Complex.I * (κ3 : ℂ) * (k : ℂ) ^ 3 / (6 * (N : ℂ) * (Real.sqrt N : ℂ))
  have hzP : ∀ᶠ N : ℕ in atTop, ‖z N - P N‖ ≤ (M4 * k ^ 4 / 24) / (N : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqc : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by exact_mod_cast Real.sq_sqrt hNpos.le
    have hcoeff : (1 - (σ2 : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 2 / 2 -
        Complex.I * (κ3 : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 3 / 6) - 1 = P N := by
      dsimp only [P]; push_cast
      calc
        1 - (σ2 : ℂ) * (-(k : ℂ) / (Real.sqrt N : ℂ)) ^ 2 / 2 -
            Complex.I * (κ3 : ℂ) * (-(k : ℂ) / (Real.sqrt N : ℂ)) ^ 3 / 6 - 1
            = -(σ2 : ℂ) * (k : ℂ) ^ 2 / (2 * (Real.sqrt N : ℂ) ^ 2) +
                Complex.I * (κ3 : ℂ) * (k : ℂ) ^ 3 /
                  (6 * (Real.sqrt N : ℂ) ^ 2 * (Real.sqrt N : ℂ)) := by ring
        _ = _ := by rw [hsqc]
    have hrem := charFun_sub_taylor_three_le hμ hmean (-k / Real.sqrt N)
    rw [← hcoeff, show z N - ((1 - (σ2 : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 2 / 2 -
      Complex.I * (κ3 : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 3 / 6) - 1) =
        MeasureTheory.charFun μ (-k / Real.sqrt N) -
          (1 - (σ2 : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 2 / 2 -
            Complex.I * (κ3 : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 3 / 6) by dsimp [z]; ring]
    refine hrem.trans_eq ?_
    have hk4 : (-k / Real.sqrt N) ^ 4 = k ^ 4 / (N : ℝ) ^ 2 := by
      rw [div_pow, Even.neg_pow (by decide : Even 4) k]
      have hsq4 : Real.sqrt N ^ 4 = (N : ℝ) ^ 2 := by
        calc Real.sqrt N ^ 4 = (Real.sqrt N ^ 2) ^ 2 := by ring
          _ = (N : ℝ) ^ 2 := by rw [Real.sq_sqrt hNpos.le]
      rw [hsq4]
    rw [hk4]; dsimp [M4]; ring
  have hz : ∀ᶠ N : ℕ in atTop, ‖z N‖ ≤ C1 / N := by
    filter_upwards [hzP, eventually_ge_atTop 1] with N hzPN hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsq_ge : 1 ≤ Real.sqrt N := by
      rw [Real.le_sqrt' zero_lt_one, one_pow]; exact_mod_cast hN
    have hNle : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
    have hP1 : ‖-(σ2 : ℂ) * (k : ℂ) ^ 2 / (2 * (N : ℂ))‖ = σ2 * k ^ 2 / (2 * N) := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ2, sq_abs]
    have hP2 : ‖Complex.I * (κ3 : ℂ) * (k : ℂ) ^ 3 / (6 * (N : ℂ) * (Real.sqrt N : ℂ))‖ ≤
        |κ3| * |k| ^ 3 / (6 * N) := by
      rw [show ‖Complex.I * (κ3 : ℂ) * (k : ℂ) ^ 3 / (6 * (N : ℂ) * (Real.sqrt N : ℂ))‖ =
          |κ3| * |k| ^ 3 / (6 * N * Real.sqrt N) by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hP : ‖P N‖ ≤ (σ2 * k ^ 2 / 2 + |κ3| * |k| ^ 3 / 6) / N := by
      dsimp only [P]; exact (norm_add_le _ _).trans ((add_le_add hP1.le hP2).trans_eq (by ring))
    have hM4_le : (M4 * k ^ 4 / 24) / (N : ℝ) ^ 2 ≤ (M4 * k ^ 4 / 24) / N :=
      div_le_div_of_nonneg_left (by positivity) hNpos hNle
    have htri := norm_add_le (z N - P N) (P N)
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add (hzPN.trans hM4_le) hP).trans_eq (by dsimp [C1]; ring))
  have hlim : Tendsto (fun N : ℕ ↦ (Real.sqrt N : ℂ) * (N : ℂ) * P N +
      (Real.sqrt N : ℂ) * ((σ2 : ℂ) * (k : ℂ) ^ 2 / 2) -
      Complex.I * (κ3 : ℂ) * (k : ℂ) ^ 3 / 6) atTop (𝓝 0) := by
    have hev : ∀ᶠ N : ℕ in atTop, (Real.sqrt N : ℂ) * (N : ℂ) * P N +
        (Real.sqrt N : ℂ) * ((σ2 : ℂ) * (k : ℂ) ^ 2 / 2) -
        Complex.I * (κ3 : ℂ) * (k : ℂ) ^ 3 / 6 = 0 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsqne : (Real.sqrt N : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
      dsimp only [P]; field_simp [hNne, hsqne]; ring
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  refine (tendsto_sqrt_mul_log_one_add_of_quad_approx hz hzP hlim).congr fun N ↦ ?_
  have h1z : 1 + z N = MeasureTheory.charFun μ (-k / Real.sqrt N) := by dsimp [z]; ring
  rw [h1z]; ring

/-- Under reflection symmetry `μ.map (-·) = μ`, the `N^{-1/2}` term vanishes and the leading
correction in `N \ln G_x(-k/\sqrt{N}) + \tfrac{1}{2}\sigma_x^2 k^2` scales as `N^{-1}` with
exact fourth-cumulant coefficient `\kappa_4 k^4 / 24` (`\ref{appB3}`). -/
theorem tendsto_nat_mul_log_charFun_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (hsym : μ.map (-·) = μ) (k : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ) * ((N : ℂ) *
        Complex.log (MeasureTheory.charFun μ (-k / Real.sqrt N)) +
          (variance id μ : ℂ) * (k : ℂ) ^ 2 / 2))
      atTop (𝓝 ((cumulant id 4 μ : ℂ) * (k : ℂ) ^ 4 / 24)) := by
  let σ2 := variance id μ; let κ4 := cumulant id 4 μ; let M5 := ∫ x, |x| ^ 5 ∂μ
  have hσ2 : 0 ≤ σ2 := variance_nonneg _ _
  have hM5 : 0 ≤ M5 := integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) 5
  let C3 := |κ4 + 3 * σ2 ^ 2| * k ^ 4 / 24 + M5 * |k| ^ 5 / 120
  let C1 := C3 + σ2 * k ^ 2 / 2
  let z : ℕ → ℂ := fun N ↦ MeasureTheory.charFun μ (-k / Real.sqrt N) - 1
  let w : ℕ → ℂ := fun N ↦ -(σ2 : ℂ) * (k : ℂ) ^ 2 / (2 * (N : ℂ))
  let q : ℕ → ℂ := fun N ↦ ((κ4 + 3 * σ2 ^ 2 : ℝ) : ℂ) * (k : ℂ) ^ 4 / (24 * (N : ℂ) ^ 2)
  have hrem : ∀ᶠ N : ℕ in atTop,
      ‖z N - (w N + q N)‖ ≤ (M5 * |k| ^ 5 / 120) / ((N : ℝ) ^ 2 * Real.sqrt N) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqc : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by exact_mod_cast Real.sq_sqrt hNpos.le
    have hcoeff : (1 - (σ2 : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 2 / 2 +
        ((κ4 + 3 * σ2 ^ 2 : ℝ) : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 4 / 24) - 1 =
          w N + q N := by
      dsimp only [w, q]; push_cast
      calc
        1 - (σ2 : ℂ) * (-(k : ℂ) / (Real.sqrt N : ℂ)) ^ 2 / 2 +
            ((κ4 : ℂ) + 3 * (σ2 : ℂ) ^ 2) * (-(k : ℂ) / (Real.sqrt N : ℂ)) ^ 4 / 24 - 1
            = -(σ2 : ℂ) * (k : ℂ) ^ 2 / (2 * (Real.sqrt N : ℂ) ^ 2) +
                ((κ4 : ℂ) + 3 * (σ2 : ℂ) ^ 2) * (k : ℂ) ^ 4 /
                  (24 * ((Real.sqrt N : ℂ) ^ 2) ^ 2) := by ring
        _ = _ := by rw [hsqc]
    have h5 := charFun_sub_taylor_four_symmetric_le hμ hsym (-k / Real.sqrt N)
    rw [← hcoeff, show z N - ((1 - (σ2 : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 2 / 2 +
      ((κ4 + 3 * σ2 ^ 2 : ℝ) : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 4 / 24) - 1) =
        MeasureTheory.charFun μ (-k / Real.sqrt N) -
          (1 - (σ2 : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 2 / 2 +
            ((κ4 + 3 * σ2 ^ 2 : ℝ) : ℂ) * ((-k / Real.sqrt N : ℝ) : ℂ) ^ 4 / 24) by
              dsimp [z]; ring]
    refine h5.trans_eq ?_
    rw [abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
      show (Real.sqrt N) ^ 5 = (N : ℝ) ^ 2 * Real.sqrt N by
        rw [show (5 : ℕ) = 2 * 2 + 1 by decide, pow_add, pow_mul, Real.sq_sqrt hNpos.le, pow_one]];
      ring
  have hzw : ∀ᶠ N : ℕ in atTop, ‖z N - w N‖ ≤ C3 / (N : ℝ) ^ 2 := by
    filter_upwards [hrem, eventually_ge_atTop 1] with N hremN hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsq_ge : 1 ≤ Real.sqrt N := by
      rw [Real.le_sqrt' zero_lt_one, one_pow]; exact_mod_cast hN
    have hk4 : |k| ^ 4 = k ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
    have hq_norm : ‖q N‖ = |κ4 + 3 * σ2 ^ 2| * k ^ 4 / (24 * (N : ℝ) ^ 2) := by
      dsimp only [q]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_pow,
        Complex.norm_real, Real.norm_eq_abs, hk4, norm_mul, Complex.norm_ofNat, norm_pow,
        Complex.norm_natCast]
    have hM5_le : M5 * |k| ^ 5 / 120 / ((N : ℝ) ^ 2 * Real.sqrt N) ≤
        M5 * |k| ^ 5 / 120 / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have htri := norm_add_le (z N - (w N + q N)) (q N)
    rw [show z N - (w N + q N) + q N = z N - w N by ring] at htri
    exact htri.trans ((add_le_add (hremN.trans hM5_le) hq_norm.le).trans_eq (by dsimp [C3]; ring))
  have hw_eq : ∀ N : ℕ, 1 ≤ N → ‖w N‖ = (σ2 * k ^ 2 / 2) / N := fun N _ ↦ by
    dsimp only [w]
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hσ2, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_mul, Complex.norm_ofNat, Complex.norm_natCast]; ring
  have hw : ∀ᶠ N : ℕ in atTop, ‖w N‖ ≤ C1 / N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hw_eq N hN]
    exact div_le_div_of_nonneg_right (by dsimp [C1]; linarith [show 0 ≤ C3 by positivity])
      (Nat.cast_pos.mpr hN).le
  have hz : ∀ᶠ N : ℕ in atTop, ‖z N‖ ≤ C1 / N := by
    filter_upwards [hzw, eventually_ge_atTop 1] with N hzwN hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNle : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
    have hC3_le : C3 / (N : ℝ) ^ 2 ≤ C3 / N := div_le_div_of_nonneg_left (by positivity) hNpos hNle
    have htri := norm_add_le (z N - w N) (w N)
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add (hzwN.trans hC3_le) (hw_eq N hN).le).trans_eq (by
      dsimp [C1]; ring))
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℂ) ^ 2 * (w N + q N - w N ^ 2 / 2) +
      (N : ℂ) * ((σ2 : ℂ) * (k : ℂ) ^ 2 / 2) - (κ4 : ℂ) * (k : ℂ) ^ 4 / 24) atTop (𝓝 0) := by
    have hev : ∀ᶠ N : ℕ in atTop, (N : ℂ) ^ 2 * (w N + q N - w N ^ 2 / 2) +
        (N : ℂ) * ((σ2 : ℂ) * (k : ℂ) ^ 2 / 2) - (κ4 : ℂ) * (k : ℂ) ^ 4 / 24 = 0 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [w, q]; push_cast; field_simp [hNne]; ring
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  refine (tendsto_nat_sq_mul_log_one_add_of_cubic_approx (by positivity) (by positivity)
    hz hzw hw hrem hlim).congr fun N ↦ ?_
  have h1z : 1 + z N = MeasureTheory.charFun μ (-k / Real.sqrt N) := by dsimp [z]; ring
  rw [h1z]; ring

/-- Pointwise quadratic Taylor estimate for `klFun (1 + u) = (1 + u) \ln(1 + u) - u`:
for `|u| ≤ 1/2`, `|klFun (1 + u) - u^2 / 2| ≤ |u|^3 / 3`. -/
theorem abs_klFun_one_add_sub_half_sq_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |InformationTheory.klFun (1 + u) - u ^ 2 / 2| ≤ |u| ^ 3 / 3 := by
  let φ : ℝ → ℝ := fun t ↦ InformationTheory.klFun (1 + t) - t ^ 2 / 2
  let φ' : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t
  have hlog : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |φ' s| ≤ s ^ 2 := fun s hs ↦ by
    have hsabs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hc := Complex.norm_log_one_add_sub_self_le (z := (s : ℂ))
      (by simpa using hsabs.trans_lt (by norm_num))
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log h1s.le,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at hc
    have hinv : (1 - |s|)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    exact hc.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (sq_nonneg _))
      (by norm_num)).trans_eq (by rw [sq_abs]; ring))
  have hu_mem : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  have hcont' : ContinuousOn φ' (Set.Icc (-1 / 2) (1 / 2)) :=
    (ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.1]).sub (by fun_prop)
  have hφ_int : φ u = ∫ s in (0 : ℝ)..u, φ' s := by
    have hint : IntervalIntegrable φ' volume 0 u :=
      (hcont'.mono (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hu_mem)).intervalIntegrable
    have hd : ∀ t ∈ Set.uIcc 0 u, HasDerivAt φ (φ' t) t := fun t ht ↦ by
      have h1t : 1 + t ≠ 0 := by
        linarith [(Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hu_mem ht).1]
      exact ((InformationTheory.hasDerivAt_klFun h1t).comp_const_add 1 t).sub
        (by simpa using (hasDerivAt_pow 2 t).div_const 2)
    have h0 : φ 0 = 0 := by simp [φ, InformationTheory.klFun_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, h0, sub_zero]
  change |φ u| ≤ |u| ^ 3 / 3
  rw [hφ_int]
  have hnorm : |∫ s in (0 : ℝ)..u, φ' s| ≤ |∫ s in (0 : ℝ)..u, ‖φ' s‖| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_abs_integral_norm
      (f := φ') (a := 0) (b := u) (μ := volume)
  refine hnorm.trans ?_
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hu0 fun _ _ ↦ norm_nonneg _),
      abs_of_nonneg hu0, ← show ∫ s in (0 : ℝ)..u, s ^ 2 = u ^ 3 / 3 by simp; norm_num]
    refine intervalIntegral.integral_mono_on hu0
      ((hcont'.mono (Set.Icc_subset_Icc (by norm_num) hu_mem.2)).norm.intervalIntegrable_of_Icc hu0)
      (Continuous.intervalIntegrable (by fun_prop) 0 u) fun s hs ↦ ?_
    simpa [Real.norm_eq_abs] using hlog s ⟨by linarith [hs.1], hs.2.trans hu_mem.2⟩
  · rw [intervalIntegral.integral_symm u 0, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hu0.le fun _ _ ↦ norm_nonneg _),
      abs_of_neg hu0, ← show ∫ s in u..0, s ^ 2 = (-u) ^ 3 / 3 by simp [integral_pow]; ring]
    refine intervalIntegral.integral_mono_on hu0.le
      ((hcont'.mono (Set.Icc_subset_Icc hu_mem.1 (by norm_num))).norm.intervalIntegrable_of_Icc
        hu0.le) (Continuous.intervalIntegrable (by fun_prop) u 0) fun s hs ↦ ?_
    simpa [Real.norm_eq_abs] using hlog s ⟨hu_mem.1.trans hs.1, by linarith [hs.2]⟩

/-- Second-order chi-squared KLD expansion for perturbed densities (`\ref{appB4}`, corrected
with the exact `(2 \ln 2)^{-1}` prefactor):
`|D_2(G + \Delta \Vert G) - (2 \ln 2)^{-1} \int \Delta^2 / G| \le
  (3 \ln 2)^{-1} \int |\Delta|^3 / G^2`. -/
theorem abs_klDivBase2_density_sub_chiSq_le {G Δ : ℝ → ℝ} (hGm : Measurable G)
    (hΔm : Measurable Δ) (hGpos : ∀ s, 0 < G s) (hGint : Integrable G) (hGone : ∫ s, G s = 1)
    (hΔint : Integrable Δ) (hΔzero : ∫ s, Δ s = 0) (hdom : ∀ s, |Δ s| ≤ (1 / 2) * G s)
    (hchi : Integrable (fun s ↦ Δ s ^ 2 / G s)) :
    |klDivBase2 (densityMeasure (fun s ↦ G s + Δ s)) (densityMeasure G) -
        (2 * Real.log 2)⁻¹ * ∫ s, Δ s ^ 2 / G s| ≤
      (3 * Real.log 2)⁻¹ * ∫ s, |Δ s| ^ 3 / G s ^ 2 := by
  have hGΔ_nn : ∀ s, 0 ≤ G s + Δ s := fun s ↦ by linarith [(abs_le.mp (hdom s)).1, hGpos s]
  have hGΔ_one : ∫ s, (G s + Δ s) = 1 := by rw [integral_add hGint hΔint, hGone, hΔzero, add_zero]
  have hprob : ∀ {ρ : ℝ → ℝ}, (∀ s, 0 ≤ ρ s) → Integrable ρ → ∫ s, ρ s = 1 →
      IsProbabilityMeasure (densityMeasure ρ) := fun h0 hi h1 ↦ ⟨by
    rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall h0), h1,
      ENNReal.ofReal_one]⟩
  have := hprob (fun s ↦ (hGpos s).le) hGint hGone
  have := hprob hGΔ_nn (hGint.add hΔint) hGΔ_one
  let ratio : ℝ → ℝ := fun s ↦ 1 + Δ s / G s
  have hratio_nn : ∀ s, 0 ≤ ratio s := fun s ↦ by
    dsimp [ratio]; rw [← div_self (hGpos s).ne', ← add_div]
    exact div_nonneg (hGΔ_nn s) (hGpos s).le
  have h_wd : densityMeasure (fun s ↦ G s + Δ s) =
      (densityMeasure G).withDensity (fun s ↦ ENNReal.ofReal (ratio s)) := by
    have hm_rat : Measurable (fun s ↦ ENNReal.ofReal (ratio s)) :=
      ((measurable_const (a := (1 : ℝ))).add (hΔm.div hGm)).ennreal_ofReal
    rw [densityMeasure_def, densityMeasure_def, ← withDensity_mul volume hGm.ennreal_ofReal hm_rat]
    congr 1; ext s; dsimp only [Pi.mul_apply, ratio]
    rw [← ENNReal.ofReal_mul (hGpos s).le]; congr 1; field_simp [(hGpos s).ne']
  have hrn : (densityMeasure (fun s ↦ G s + Δ s)).rnDeriv (densityMeasure G) =ᵐ[densityMeasure G]
      fun s ↦ ENNReal.ofReal (ratio s) := by
    rw [h_wd]
    exact Measure.rnDeriv_withDensity (densityMeasure G)
      ((measurable_const (a := (1 : ℝ))).add (hΔm.div hGm)).ennreal_ofReal
  have hkl_toReal :
      (InformationTheory.klDiv (densityMeasure (fun s ↦ G s + Δ s)) (densityMeasure G)).toReal =
        ∫ s, G s * InformationTheory.klFun (1 + Δ s / G s) := by
    rw [InformationTheory.toReal_klDiv_eq_integral_klFun
      (h_wd ▸ withDensity_absolutelyContinuous _ _)]
    have hcongr : ∫ s, InformationTheory.klFun
        (((densityMeasure (fun s ↦ G s + Δ s)).rnDeriv (densityMeasure G) s).toReal)
          ∂(densityMeasure G) = ∫ s, InformationTheory.klFun (ratio s) ∂(densityMeasure G) :=
      integral_congr_ae (hrn.mono fun s hs ↦ by
        dsimp only; rw [hs, ENNReal.toReal_ofReal (hratio_nn s)])
    rw [hcongr, densityMeasure_def, TauCeti.Probability.integral_withDensity_ofReal hGm.aemeasurable
      (Filter.Eventually.of_forall fun s ↦ (hGpos s).le)]
    simp [smul_eq_mul, ratio]
  have hpt : ∀ s : ℝ,
      |G s * InformationTheory.klFun (1 + Δ s / G s) - (1 / 2 : ℝ) * (Δ s ^ 2 / G s)| ≤
        (1 / 3 : ℝ) * (|Δ s| ^ 3 / G s ^ 2) := fun s ↦ by
    have hGs := hGpos s
    have hu : |Δ s / G s| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hGs, div_le_iff₀ hGs]; exact hdom s
    have hkl := abs_klFun_one_add_sub_half_sq_le hu
    rw [show G s * InformationTheory.klFun (1 + Δ s / G s) - (1 / 2 : ℝ) * (Δ s ^ 2 / G s) =
        G s * (InformationTheory.klFun (1 + Δ s / G s) - (Δ s / G s) ^ 2 / 2) by
          field_simp [hGs.ne'],
      abs_mul, abs_of_pos hGs, ← show G s * (|Δ s / G s| ^ 3 / 3) =
        (1 / 3 : ℝ) * (|Δ s| ^ 3 / G s ^ 2) by
          rw [abs_div, abs_of_pos hGs]; field_simp [hGs.ne']]
    exact mul_le_mul_of_nonneg_left hkl hGs.le
  have hcub_int : Integrable (fun s ↦ |Δ s| ^ 3 / G s ^ 2) := by
    refine (hchi.const_mul (1 / 2 : ℝ)).mono'
      (((continuous_abs.measurable.comp hΔm).pow_const 3).div
        (hGm.pow_const 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
    have hGs := hGpos s
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |Δ s| ^ 3 / G s ^ 2)]
    calc
      |Δ s| ^ 3 / G s ^ 2 = (|Δ s| / G s) * (Δ s ^ 2 / G s) := by
        rw [← sq_abs (Δ s)]; field_simp [hGs.ne']
      _ ≤ (1 / 2) * (Δ s ^ 2 / G s) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hGs).mpr (hdom s)) (by positivity)
  have herr_int : Integrable
      (fun s ↦ G s * InformationTheory.klFun (1 + Δ s / G s) - (1 / 2 : ℝ) * (Δ s ^ 2 / G s)) :=
    (hcub_int.const_mul (1 / 3 : ℝ)).mono' ((hGm.mul (InformationTheory.measurable_klFun.comp
      ((measurable_const (a := (1 : ℝ))).add (hΔm.div hGm)))).sub
      ((measurable_const (a := (1 / 2 : ℝ))).mul ((hΔm.pow_const 2).div hGm))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ by
        simpa only [Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ (1 / 3 : ℝ) * (|Δ s| ^ 3 / G s ^ 2))] using hpt s)
  have hkl_int : Integrable (fun s ↦ G s * InformationTheory.klFun (1 + Δ s / G s)) := by
    have hsum : (fun s ↦ G s * InformationTheory.klFun (1 + Δ s / G s)) =
        fun s ↦ (G s * InformationTheory.klFun (1 + Δ s / G s) - (1 / 2 : ℝ) * (Δ s ^ 2 / G s)) +
          (1 / 2 : ℝ) * (Δ s ^ 2 / G s) := by ext s; ring
    rw [hsum]; exact herr_int.add (hchi.const_mul (1 / 2 : ℝ))
  have hdiff_eq :
      (∫ s, G s * InformationTheory.klFun (1 + Δ s / G s)) - (1 / 2 : ℝ) * ∫ s, Δ s ^ 2 / G s =
        ∫ s, (G s * InformationTheory.klFun (1 + Δ s / G s) - (1 / 2 : ℝ) * (Δ s ^ 2 / G s)) := by
    rw [integral_sub hkl_int (hchi.const_mul (1 / 2 : ℝ)), integral_const_mul]
  have hdiff_bound :
      |(∫ s, G s * InformationTheory.klFun (1 + Δ s / G s)) - (1 / 2 : ℝ) * ∫ s, Δ s ^ 2 / G s| ≤
        (1 / 3 : ℝ) * ∫ s, |Δ s| ^ 3 / G s ^ 2 := by
    rw [hdiff_eq, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono herr_int.abs (hcub_int.const_mul _) hpt)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrewL :
      (∫ s, G s * InformationTheory.klFun (1 + Δ s / G s)) / Real.log 2 -
          (2 * Real.log 2)⁻¹ * ∫ s, Δ s ^ 2 / G s =
        ((∫ s, G s * InformationTheory.klFun (1 + Δ s / G s)) - (1 / 2 : ℝ) * ∫ s, Δ s ^ 2 / G s) /
          Real.log 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hrewR :
      (3 * Real.log 2)⁻¹ * ∫ s, |Δ s| ^ 3 / G s ^ 2 =
        ((1 / 3 : ℝ) * ∫ s, |Δ s| ^ 3 / G s ^ 2) / Real.log 2 := by
    rw [mul_inv, div_eq_mul_inv]; ring
  rw [klDivBase2_def, hkl_toReal, hrewL, hrewR, abs_div, abs_of_pos hlog2_pos]
  exact div_le_div_of_nonneg_right hdiff_bound hlog2_pos.le

/-- General power-law KLD decay rate under perturbation scaling `\Delta_N = N^{-r} h` (`r > 0`):
`N^{2r} D_2(G + N^{-r} h \Vert G) \to (2 \ln 2)^{-1} \int h^2 / G` (`\ref{appB4}`). -/
theorem tendsto_rpow_mul_klDivBase2_density_perturbation {G h : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hGm : Measurable G) (hhm : Measurable h) (hGpos : ∀ s, 0 < G s) (hGint : Integrable G)
    (hGone : ∫ s, G s = 1) (hhint : Integrable h) (hhzero : ∫ s, h s = 0)
    (M : ℝ) (hM : ∀ s, |h s| ≤ M * G s) (hchi : Integrable (fun s ↦ h s ^ 2 / G s)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (2 * r) *
        klDivBase2 (densityMeasure (fun s ↦ G s + (N : ℝ) ^ (-r) * h s)) (densityMeasure G))
      atTop (𝓝 ((2 * Real.log 2)⁻¹ * ∫ s, h s ^ 2 / G s)) := by
  let I2 := ∫ s, h s ^ 2 / G s; let I3 := ∫ s, |h s| ^ 3 / G s ^ 2
  have hM0 : 0 ≤ M := by nlinarith [abs_nonneg (h 0), hGpos 0, hM 0]
  have hN_rpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-r)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hN_rpow.eventually_le_const
    (show (0 : ℝ) < (2 * (max M 1))⁻¹ by positivity))
  have hmain : ∀ᶠ N : ℕ in atTop,
      ‖(N : ℝ) ^ (2 * r) *
          klDivBase2 (densityMeasure (fun s ↦ G s + (N : ℝ) ^ (-r) * h s)) (densityMeasure G) -
          (2 * Real.log 2)⁻¹ * I2‖ ≤ ((3 * Real.log 2)⁻¹ * I3) * (N : ℝ) ^ (-r) := by
    filter_upwards [eventually_ge_atTop (max 1 N0)] with N hN
    have hN1 : 1 ≤ N := (le_max_left 1 N0).trans hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hc_nn : 0 ≤ (N : ℝ) ^ (-r) := Real.rpow_nonneg hNpos.le _
    have hbd_N : 2 * M * (N : ℝ) ^ (-r) ≤ 1 := by
      have h1 : (N : ℝ) ^ (-r) ≤ (2 * (max M 1))⁻¹ := hN0 N ((le_max_right 1 N0).trans hN)
      have hMle : M ≤ max M 1 := le_max_left _ _
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle zero_le_two) hc_nn).trans
        ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity)))
    have hdom_N : ∀ s, |(N : ℝ) ^ (-r) * h s| ≤ (1 / 2) * G s := fun s ↦ by
      rw [abs_mul, abs_of_nonneg hc_nn]
      have hGs0 : 0 ≤ (1 / 2 : ℝ) * G s := by have := hGpos s; positivity
      exact (mul_le_mul_of_nonneg_left (hM s) hc_nn).trans ((by ring : (N : ℝ) ^ (-r) * (M * G s) =
        (2 * M * (N : ℝ) ^ (-r)) * ((1 / 2) * G s)).trans_le
        ((mul_le_mul_of_nonneg_right hbd_N hGs0).trans_eq (one_mul _)))
    have hbound := abs_klDivBase2_density_sub_chiSq_le hGm (hhm.const_mul _) hGpos hGint hGone
      (hhint.const_mul _) (by simp [integral_const_mul, hhzero]) hdom_N
      ((hchi.const_mul (((N : ℝ) ^ (-r)) ^ 2)).congr (Filter.Eventually.of_forall fun s ↦ by ring))
    have hI2_N : ∫ s, ((N : ℝ) ^ (-r) * h s) ^ 2 / G s = (N : ℝ) ^ (-2 * r) * I2 := by
      rw [show (fun s ↦ ((N : ℝ) ^ (-r) * h s) ^ 2 / G s) =
          fun s ↦ ((N : ℝ) ^ (-r)) ^ 2 * (h s ^ 2 / G s) by ext s; ring,
        integral_const_mul, ← Real.rpow_natCast ((N : ℝ) ^ (-r)) 2, ← Real.rpow_mul hNpos.le]
      congr 2; ring
    have hI3_N : ∫ s, |(N : ℝ) ^ (-r) * h s| ^ 3 / G s ^ 2 = ((N : ℝ) ^ (-r)) ^ 3 * I3 := by
      rw [show (fun s ↦ |(N : ℝ) ^ (-r) * h s| ^ 3 / G s ^ 2) =
          fun s ↦ ((N : ℝ) ^ (-r)) ^ 3 * (|h s| ^ 3 / G s ^ 2) by
            ext s; rw [abs_mul, abs_of_nonneg hc_nn, mul_pow]; ring,
        integral_const_mul]
    rw [hI2_N, hI3_N] at hbound
    have h2r_pos : 0 ≤ (N : ℝ) ^ (2 * r) := Real.rpow_nonneg hNpos.le _
    have hpow_cancel : (N : ℝ) ^ (2 * r) * (N : ℝ) ^ (-2 * r) = 1 := by
      rw [← Real.rpow_add hNpos, show (2 * r + -2 * r : ℝ) = 0 by ring, Real.rpow_zero]
    have hpow_3 : (N : ℝ) ^ (2 * r) * ((N : ℝ) ^ (-r)) ^ 3 = (N : ℝ) ^ (-r) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-r)) 3, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
      congr 1; ring
    have hfactor : (N : ℝ) ^ (2 * r) *
          klDivBase2 (densityMeasure (fun s ↦ G s + (N : ℝ) ^ (-r) * h s)) (densityMeasure G) -
        (2 * Real.log 2)⁻¹ * I2 =
      (N : ℝ) ^ (2 * r) *
        (klDivBase2 (densityMeasure (fun s ↦ G s + (N : ℝ) ^ (-r) * h s)) (densityMeasure G) -
          (2 * Real.log 2)⁻¹ * ((N : ℝ) ^ (-2 * r) * I2)) := by
      rw [mul_sub]; congr 1
      calc
        (2 * Real.log 2)⁻¹ * I2 = (2 * Real.log 2)⁻¹ * (1 * I2) := by rw [one_mul]
        _ = (2 * Real.log 2)⁻¹ * (((N : ℝ) ^ (2 * r) * (N : ℝ) ^ (-2 * r)) * I2) := by
              rw [hpow_cancel]
        _ = (N : ℝ) ^ (2 * r) * ((2 * Real.log 2)⁻¹ * ((N : ℝ) ^ (-2 * r) * I2)) := by ring
    rw [Real.norm_eq_abs, hfactor, abs_mul, abs_of_nonneg h2r_pos]
    exact (mul_le_mul_of_nonneg_left hbound h2r_pos).trans_eq (by
      calc
        (N : ℝ) ^ (2 * r) * ((3 * Real.log 2)⁻¹ * (((N : ℝ) ^ (-r)) ^ 3 * I3))
            = ((3 * Real.log 2)⁻¹ * I3) * ((N : ℝ) ^ (2 * r) * ((N : ℝ) ^ (-r)) ^ 3) := by ring
        _ = ((3 * Real.log 2)⁻¹ * I3) * (N : ℝ) ^ (-r) := by rw [hpow_3])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hmain ?_
  simpa using hN_rpow.const_mul ((3 * Real.log 2)⁻¹ * I3)

/-- Asymmetric random-sampling KLD decay (`\Delta \sim N^{-1/2}`, `D_{\rm random} \sim N^{-1}`,
`\ref{appB4}`). -/
theorem tendsto_nat_mul_klDivBase2_density_asymmetric {G h : ℝ → ℝ} (hGm : Measurable G)
    (hhm : Measurable h) (hGpos : ∀ s, 0 < G s) (hGint : Integrable G) (hGone : ∫ s, G s = 1)
    (hhint : Integrable h) (hhzero : ∫ s, h s = 0) (M : ℝ) (hM : ∀ s, |h s| ≤ M * G s)
    (hchi : Integrable (fun s ↦ h s ^ 2 / G s)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) *
        klDivBase2 (densityMeasure (fun s ↦ G s + (N : ℝ) ^ (-(1 / 2 : ℝ)) * h s))
          (densityMeasure G))
      atTop (𝓝 ((2 * Real.log 2)⁻¹ * ∫ s, h s ^ 2 / G s)) := by
  simpa [show 2 * (1 / 2 : ℝ) = 1 by norm_num] using
    tendsto_rpow_mul_klDivBase2_density_perturbation (r := 1 / 2) (by norm_num)
      hGm hhm hGpos hGint hGone hhint hhzero M hM hchi

/-- Symmetric random-sampling KLD decay (`\Delta \sim N^{-1}`, `D_{\rm random} \sim N^{-2}`,
`\ref{appB4}`). -/
theorem tendsto_nat_sq_mul_klDivBase2_density_symmetric {G h : ℝ → ℝ} (hGm : Measurable G)
    (hhm : Measurable h) (hGpos : ∀ s, 0 < G s) (hGint : Integrable G) (hGone : ∫ s, G s = 1)
    (hhint : Integrable h) (hhzero : ∫ s, h s = 0) (M : ℝ) (hM : ∀ s, |h s| ≤ M * G s)
    (hchi : Integrable (fun s ↦ h s ^ 2 / G s)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 *
        klDivBase2 (densityMeasure (fun s ↦ G s + (N : ℝ)⁻¹ * h s)) (densityMeasure G))
      atTop (𝓝 ((2 * Real.log 2)⁻¹ * ∫ s, h s ^ 2 / G s)) := by
  refine (tendsto_rpow_mul_klDivBase2_density_perturbation (r := 1) zero_lt_one
    hGm hhm hGpos hGint hGone hhint hhzero M hM hchi).congr'
    (Filter.Eventually.of_forall fun N ↦ ?_)
  norm_num [Real.rpow_neg_one]

/-- Errata witness for Equation `(\ref{appB4})` (`main.tex`, Appendix B):
the paper's first-order truncation `\int [G + \Delta](\Delta / G) = \int \Delta^2 / G`
differs from the exact second-order base-2 KLD leading term `(2 \ln 2)^{-1} \int \Delta^2 / G`
whenever `\int \Delta^2 / G \ne 0`, because `(2 \ln 2)^{-1} < 1`. -/
theorem errata_appB4_factor_discrepancy {G Δ : ℝ → ℝ} (hGpos : ∀ s, 0 < G s)
    (hΔint : Integrable Δ) (hΔzero : ∫ s, Δ s = 0)
    (hchi : Integrable (fun s ↦ Δ s ^ 2 / G s)) (hne : ∫ s, Δ s ^ 2 / G s ≠ 0) :
    (∫ s, (G s + Δ s) * (Δ s / G s)) = (∫ s, Δ s ^ 2 / G s) ∧
      (2 * Real.log 2)⁻¹ * (∫ s, Δ s ^ 2 / G s) ≠ ∫ s, (G s + Δ s) * (Δ s / G s) := by
  have hid : (∫ s, (G s + Δ s) * (Δ s / G s)) = ∫ s, Δ s ^ 2 / G s := by
    rw [show (fun s ↦ (G s + Δ s) * (Δ s / G s)) = fun s ↦ Δ s + Δ s ^ 2 / G s by
        ext s; field_simp [(hGpos s).ne'],
      integral_add hΔint hchi, hΔzero, zero_add]
  refine ⟨hid, fun heq ↦ ?_⟩
  rw [hid] at heq
  have h1 : (2 * Real.log 2)⁻¹ = 1 := mul_right_cancel₀ hne (by simpa using heq)
  have hlog2 : 1 < 2 * Real.log 2 := by have := Real.log_two_gt_d9; linarith
  linarith [inv_lt_one_of_one_lt₀ hlog2]

end RandomSamplingCumulantAndKLD

end Papers.arxiv_2404_03808
