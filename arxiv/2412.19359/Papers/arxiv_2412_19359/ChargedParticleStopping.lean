module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian C. Kiedrowski, Emily H. Vu,
   "Transit-Length Distribution for Particle Transport in Binary Markovian Mixed Media",
   arXiv:2412.19359 (v1), https://arxiv.org/abs/2412.19359. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19359.Defs
public import Papers.arxiv_2412_19359.MeasureAndMarkov
public import Papers.arxiv_2412_19359.Asymptotics
public import PaperLib.Analysis.Calculus.JumpCalculus
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Charged Particle Stopping in Porous Media

Formalization of the charged-particle stopping analysis in Kiedrowski and Vu, *Transit-Length
Distribution for Particle Transport in Binary Markovian Mixed Media*, `arXiv:2412.19359v1`
(2024), under standard Lean axioms: continuous slowing-down range and inverse energy map, exact
Bessel transmission probability and atomic-mix limits, asymptotic transmission solution, full
distributional energy spectrum and outgoing partial current (including uncollided Dirac delta
atoms), continuous-density change of variables and Fubini swap, and three errata witnesses.
-/

public section
noncomputable section

open MeasureTheory Filter Set Real intervalIntegral
open TauCeti.Real (erf hasDerivAt_erf erf_neg erf_pos erf_lt_one)
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2412_19359

/-! ### Continuous slowing-down range and stopping power -/

/-- Distance `ℓ(E) = ∫ E' in E..E₀, (S E')⁻¹` traveled while slowing from `E₀` to `E`. -/
def stoppingDist (S : ℝ → ℝ) (E₀ E : ℝ) : ℝ := ∫ E' in E..E₀, (S E')⁻¹
/-- Definitional unfolding of `stoppingDist`. -/
theorem stoppingDist_def (S : ℝ → ℝ) (E₀ E : ℝ) :
    stoppingDist S E₀ E = ∫ E' in E..E₀, (S E')⁻¹ := by unfold stoppingDist; rfl

/-- At the initial energy `E₀`, the slowing-down distance vanishes. -/
@[simp] theorem stoppingDist_self (S : ℝ → ℝ) (E₀ : ℝ) : stoppingDist S E₀ E₀ = 0 := by
  simp [stoppingDist_def]

/-- Expected range `R = ∫ E' in 0..E₀, (S E')⁻¹` for initial energy `E₀` and stopping
power `S`. -/
def electronRange (S : ℝ → ℝ) (E₀ : ℝ) : ℝ := stoppingDist S E₀ 0
/-- Definitional unfolding of `electronRange`. -/
theorem electronRange_def (S : ℝ → ℝ) (E₀ : ℝ) : electronRange S E₀ = stoppingDist S E₀ 0 := by
  unfold electronRange; rfl

/-- Evaluating `stoppingDist` at zero final energy gives `electronRange`. -/
theorem stoppingDist_zero (S : ℝ → ℝ) (E₀ : ℝ) : stoppingDist S E₀ 0 = electronRange S E₀ := by
  unfold electronRange; rfl

private lemma continuousOn_inv_stopping {S : ℝ → ℝ} {E₀ : ℝ} (hS : ContinuousOn S (Icc 0 E₀))
    (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) : ContinuousOn (fun E ↦ (S E)⁻¹) (Icc 0 E₀) :=
  hS.inv₀ fun E hE ↦ (hSpos E hE).ne'

/-- Reciprocal stopping power is interval integrable on subintervals of `[0, E₀]` when `S`
is continuous and strictly positive on `[0, E₀]`. -/
theorem intervalIntegrable_inv_stoppingPower {S : ℝ → ℝ} {E₀ a b : ℝ}
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E)
    (ha : a ∈ Icc 0 E₀) (hb : b ∈ Icc 0 E₀) : IntervalIntegrable (fun E' ↦ (S E')⁻¹) volume a b :=
  ((continuousOn_inv_stopping hS hSpos).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- Continuity of `stoppingDist S E₀` on `[0, E₀]`. -/
theorem continuousOn_stoppingDist {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    ContinuousOn (stoppingDist S E₀) (Icc 0 E₀) := by
  have hint : IntegrableOn (fun E' ↦ (S E')⁻¹) (uIcc 0 E₀) :=
    uIcc_of_le hE₀ ▸ (continuousOn_inv_stopping hS hSpos).integrableOn_Icc
  refine ((continuousOn_const (c := ∫ E' in (0 : ℝ)..E₀, (S E')⁻¹)).sub (by
    simpa [uIcc_of_le hE₀] using intervalIntegral.continuousOn_primitive_interval hint)).congr
    fun E hE ↦ ?_
  simp only [Pi.sub_apply, stoppingDist_def]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_stoppingPower hS hSpos (left_mem_Icc.mpr hE₀) hE)
    (intervalIntegrable_inv_stoppingPower hS hSpos hE (right_mem_Icc.mpr hE₀))]

/-- Interior derivative `dℓ / dE = -(S E)⁻¹` on `(0, E₀)`. -/
theorem hasDerivAt_stoppingDist {S : ℝ → ℝ} {E₀ E : ℝ} (hS : ContinuousOn S (Icc 0 E₀))
    (hSpos : ∀ t ∈ Icc 0 E₀, 0 < S t) (hE : E ∈ Ioo 0 E₀) :
    HasDerivAt (stoppingDist S E₀) (-(S E)⁻¹) E := by
  have hc := (continuousOn_inv_stopping hS hSpos).mono Ioo_subset_Icc_self
  rw [show stoppingDist S E₀ = fun u ↦ ∫ x in u..E₀, (S x)⁻¹ from funext (stoppingDist_def S E₀)]
  exact intervalIntegral.integral_hasDerivAt_left (intervalIntegrable_inv_stoppingPower hS hSpos
    (Ioo_subset_Icc_self hE) (right_mem_Icc.mpr (hE.1.le.trans hE.2.le))) ⟨Ioo 0 E₀,
    Ioo_mem_nhds hE.1 hE.2, hc.aestronglyMeasurable measurableSet_Ioo⟩
    ((hc E hE).continuousAt (Ioo_mem_nhds hE.1 hE.2))

/-- Within-interval derivative `dℓ / dE = -(S E)⁻¹` on `[0, E₀]`. -/
theorem hasDerivWithinAt_stoppingDist {S : ℝ → ℝ} {E₀ E : ℝ} (hS : ContinuousOn S (Icc 0 E₀))
    (hSpos : ∀ t ∈ Icc 0 E₀, 0 < S t) (hE : E ∈ Icc 0 E₀) :
    HasDerivWithinAt (stoppingDist S E₀) (-(S E)⁻¹) (Icc 0 E₀) E := by
  have hinv := continuousOn_inv_stopping hS hSpos
  have hint := intervalIntegrable_inv_stoppingPower hS hSpos hE
    (right_mem_Icc.mpr (hE.1.trans hE.2))
  rw [show stoppingDist S E₀ = fun u ↦ ∫ x in u..E₀, (S x)⁻¹ from funext (stoppingDist_def S E₀)]
  rcases hE.1.eq_or_lt with rfl | h0E
  · rcases hE.2.eq_or_lt with h0 | hpos
    · rw [← h0, show Icc (0 : ℝ) 0 = {0} by simp, hasDerivWithinAt_iff_tendsto,
        nhdsWithin_singleton, tendsto_pure_left]
      exact fun _ hU ↦ by simpa using mem_of_mem_nhds hU
    · exact ((intervalIntegral.integral_hasDerivWithinAt_left hint (s := Ici 0) (t := Ioi 0)
        ⟨Ioo 0 E₀, Ioo_mem_nhdsGT hpos, (hinv.mono Ioo_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioo⟩ (((hinv 0 hE).mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (Ico_mem_nhdsGE hpos) Ico_subset_Icc_self)).mono Ioi_subset_Ici_self)).mono
        Icc_subset_Ici_self)
  · rcases hE.2.eq_or_lt with rfl | hEE₀
    · exact ((intervalIntegral.integral_hasDerivWithinAt_left hint (s := Iic E) (t := Iic E)
        ⟨Ioc 0 E, Ioc_mem_nhdsLE h0E, (hinv.mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc⟩ ((hinv E hE).mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (Ioc_mem_nhdsLE h0E) Ioc_subset_Icc_self))).mono Icc_subset_Iic_self)
    · exact (hasDerivAt_stoppingDist hS hSpos ⟨h0E, hEE₀⟩).hasDerivWithinAt

/-- Strict monotonicity (decreasing) of `stoppingDist S E₀` on `[0, E₀]`. -/
theorem strictAntiOn_stoppingDist {S : ℝ → ℝ} {E₀ : ℝ} (hS : ContinuousOn S (Icc 0 E₀))
    (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) : StrictAntiOn (stoppingDist S E₀) (Icc 0 E₀) := by
  intro E₁ hE₁ E₂ hE₂ hlt
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_stoppingPower hS hSpos hE₁ hE₂)
    (intervalIntegrable_inv_stoppingPower hS hSpos hE₂ (right_mem_Icc.mpr (hE₁.1.trans hE₁.2)))
  have hpos : 0 < ∫ E' in E₁..E₂, (S E')⁻¹ := intervalIntegral.integral_pos hlt
    ((continuousOn_inv_stopping hS hSpos).mono (Icc_subset_Icc hE₁.1 hE₂.2)) (fun E hE ↦
      (inv_pos.mpr (hSpos E (Icc_subset_Icc hE₁.1 hE₂.2 (Ioc_subset_Icc_self hE)))).le)
    ⟨E₁, left_mem_Icc.mpr hlt.le, inv_pos.mpr (hSpos E₁ hE₁)⟩
  rw [stoppingDist_def, stoppingDist_def]; linarith

/-- Inverse-function derivative expressing `S(E) = -dE / dℓ` for any local right inverse
`E_of_ell` of `stoppingDist S E₀` valued in `[0, E₀]` at `ℓ(E)`. -/
theorem hasDerivAt_inv_stoppingDist {S E_of_ell : ℝ → ℝ} {E₀ E : ℝ}
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ t ∈ Icc 0 E₀, 0 < S t) (hE : E ∈ Ioo 0 E₀)
    (hc : ContinuousAt E_of_ell (stoppingDist S E₀ E))
    (hmem : E_of_ell (stoppingDist S E₀ E) ∈ Icc 0 E₀)
    (hinv : ∀ᶠ ℓ in 𝓝 (stoppingDist S E₀ E), stoppingDist S E₀ (E_of_ell ℓ) = ℓ) :
    HasDerivAt E_of_ell (-S E) (stoppingDist S E₀ E) := by
  have hder : HasDerivAt (stoppingDist S E₀) (-(S E)⁻¹) (E_of_ell (stoppingDist S E₀ E)) := by
    rw [(strictAntiOn_stoppingDist hS hSpos).injOn
      hmem (Ioo_subset_Icc_self hE) hinv.self_of_nhds]
    exact hasDerivAt_stoppingDist hS hSpos hE
  simpa [inv_neg, inv_inv] using hder.of_local_left_inverse hc
    (neg_ne_zero.mpr (inv_ne_zero (hSpos E (Ioo_subset_Icc_self hE)).ne')) hinv

/-- For `E ∈ [0, E₀]`, the slowing-down distance lies in `[0, electronRange S E₀]`. -/
theorem stoppingDist_mem_Icc {S : ℝ → ℝ} {E₀ E : ℝ} (hS : ContinuousOn S (Icc 0 E₀))
    (hSpos : ∀ t ∈ Icc 0 E₀, 0 < S t) (hE : E ∈ Icc 0 E₀) :
    stoppingDist S E₀ E ∈ Icc 0 (electronRange S E₀) := by
  have h0 := hE.1.trans hE.2; have hanti := (strictAntiOn_stoppingDist hS hSpos).antitoneOn
  exact ⟨by simpa only [stoppingDist_self] using hanti hE (right_mem_Icc.mpr h0) hE.2,
    by simpa only [electronRange_def] using hanti (left_mem_Icc.mpr h0) hE hE.1⟩

/-- For positive initial energy `0 < E₀`, the electron range `electronRange S E₀` is positive. -/
theorem electronRange_pos {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 < E₀) (hS : ContinuousOn S (Icc 0 E₀))
    (hSpos : ∀ t ∈ Icc 0 E₀, 0 < S t) : 0 < electronRange S E₀ := by
  simpa only [electronRange_def, stoppingDist_self] using
    strictAntiOn_stoppingDist hS hSpos (left_mem_Icc.mpr hE₀.le) (right_mem_Icc.mpr hE₀.le) hE₀

/-! ### Exact transmission probability, angular flux, and partial current -/

/-- Exact charged-particle transmission probability `T(x, μ) = P(ℓ ≤ R)` across a binary
Markovian porous slab along chord distance `s = x / μ`. -/
def chargedTransProb (α β ω R x μ : ℝ) : ℝ := (transitMeasureA α β ω (x / μ)).real (Iic R)
/-- Definitional unfolding of `chargedTransProb`. -/
theorem chargedTransProb_def (α β ω R x μ : ℝ) :
    chargedTransProb α β ω R x μ = (transitMeasureA α β ω (x / μ)).real (Iic R) := by
  unfold chargedTransProb; rfl

/-- Energy-integrated angular flux `ψ(x, μ) = g(μ) T(x, μ)` for boundary angular flux `g`. -/
def chargedAngularFlux (T : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x μ : ℝ) : ℝ := g μ * T x μ
/-- Definitional unfolding of `chargedAngularFlux`. -/
theorem chargedAngularFlux_def (T : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x μ : ℝ) :
    chargedAngularFlux T g x μ = g μ * T x μ := by unfold chargedAngularFlux; rfl

/-- Outgoing partial current `J^+(X) = ∫ μ in 0..1, μ * ψ(X, μ)`. -/
def chargedPartialCurrent (X : ℝ) (ψ : ℝ → ℝ → ℝ) : ℝ := ∫ μ in (0 : ℝ)..1, μ * ψ X μ
/-- Definitional unfolding of `chargedPartialCurrent`. -/
theorem chargedPartialCurrent_def (X : ℝ) (ψ : ℝ → ℝ → ℝ) :
    chargedPartialCurrent X ψ = ∫ μ in (0 : ℝ)..1, μ * ψ X μ := by
  unfold chargedPartialCurrent; rfl

private lemma transitMeasureA_real_eq {α β ω s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) (hs : 0 ≤ s) (A : Set ℝ) : (transitMeasureA α β ω s).real A =
      ω * (transitMeasureAA α β s).real A + (1 - ω) * (transitMeasureAB α β s).real A := by
  have := isProbabilityMeasure_transitMeasureAA hα hβ hs
  have := isProbabilityMeasure_transitMeasureAB hα hβ hs
  rw [measureReal_def, transitMeasureA_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hω.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hω.2),
    measureReal_def, measureReal_def]

/-- When `x / μ ≤ R`, every particle transmits and `chargedTransProb = 1`. -/
theorem chargedTransProb_eq_one_of_le {α β ω R x μ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) (hx : 0 ≤ x) (hμ : 0 < μ) (hR : x / μ ≤ R) :
    chargedTransProb α β ω R x μ = 1 := by
  have hs := div_nonneg hx hμ.le; rw [chargedTransProb_def, transitMeasureA_real_eq hα hβ hω hs,
    transitMeasureAA_real_Iic_of_le hα hβ hs hR,
    transitMeasureAB_real_Iic_of_le hα hβ hs hR]; ring

/-- When `x / μ < R`, every particle transmits and `chargedTransProb = 1`. -/
theorem chargedTransProb_eq_one_of_lt {α β ω R x μ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) (hx : 0 ≤ x) (hμ : 0 < μ) (hR : x / μ < R) :
    chargedTransProb α β ω R x μ = 1 := chargedTransProb_eq_one_of_le hα hβ hω hx hμ hR.le

/-- When `0 < R` and `R ≠ x / μ`, `(transitMeasureA ...).real (Iio R)` agrees with
`chargedTransProb`. -/
theorem transitMeasureA_real_Iio_eq_chargedTransProb {α β ω R x μ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) (hx : 0 ≤ x) (hμ : 0 < μ) (hR0 : 0 < R) (hRs : R ≠ x / μ) :
    (transitMeasureA α β ω (x / μ)).real (Iio R) = chargedTransProb α β ω R x μ := by
  have := isProbabilityMeasure_transitMeasureA hα hβ hω.1 hω.2 (div_nonneg hx hμ.le)
  have hsingle : transitMeasureA α β ω (x / μ) {R} = 0 := by
    simp [transitMeasureA_def, transitMeasureAA_def, transitMeasureAB_def,
      Measure.dirac_apply' _ (measurableSet_singleton R),
      withDensity_apply _ (measurableSet_singleton R), hRs.symm, hR0.ne'.symm]
  rw [chargedTransProb_def, measureReal_def, measureReal_def,
    show Iio R = Iic R \ {R} by ext t; simp [lt_iff_le_and_ne], measure_sdiff_null hsingle]

private lemma intervalIntegrable_transitDensityA_any {α β ω s a b : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : 0 ≤ s) : IntervalIntegrable (fun ℓ ↦ transitDensityA α β ω ℓ s) volume a b := by
  simp_rw [transitDensityA_def]
  exact (((integrableOn_transitDensityAA hα hβ hs).integrable_of_forall_notMem_eq_zero
    fun _ ↦ transitDensityAA_of_notMem).intervalIntegrable.const_mul ω).add
    (((integrableOn_transitDensityAB hα hβ hs).integrable_of_forall_notMem_eq_zero
      fun _ ↦ transitDensityAB_of_notMem).intervalIntegrable.const_mul (1 - ω))

private lemma dirac_add_wd_real_Iic {c p s R : ℝ} {f : ℝ → ℝ} (hf_nn : ∀ ℓ, 0 ≤ f ℓ)
    (hf_supp : ∀ ℓ ∉ Ioo 0 s, f ℓ = 0) (hf_int : IntegrableOn f (Ioo 0 s)) (hR : 0 ≤ R) :
    (ENNReal.ofReal (exp (-c * s)) • Measure.dirac p +
        volume.withDensity fun ℓ ↦ ENNReal.ofReal (f ℓ)).real (Iic R) =
      exp (-c * s) * (if p ≤ R then 1 else 0) + ∫ ℓ in (0 : ℝ)..R, f ℓ := by
  have hf := hf_int.integrable_of_forall_notMem_eq_zero hf_supp
  have heq : ∫ ℓ in Iic R, f ℓ = ∫ ℓ in (0 : ℝ)..R, f ℓ := by
    rw [← Iic_union_Ioc_eq_Iic hR, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf.integrableOn hf.integrableOn, setIntegral_eq_zero_of_forall_eq_zero fun ℓ hℓ ↦
      hf_supp ℓ fun h ↦ (h.1.trans_le hℓ).false, zero_add, intervalIntegral.integral_of_le hR]
  rw [measureReal_def, add_apply, smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ hf_nn), heq,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (heq ▸ setIntegral_nonneg measurableSet_Iic
        fun ℓ _ ↦ hf_nn ℓ), Measure.dirac_apply' p measurableSet_Iic]
  by_cases hp : p ≤ R <;> simp [hp, exp_nonneg]

/-- Decomposition of `chargedTransProb` into Dirac boundary masses and continuous density
integral on `[0, R]` for any `0 ≤ R`. -/
theorem chargedTransProb_eq_integral {α β ω R x μ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) (hx : 0 ≤ x) (hμ : 0 < μ) (hR0 : 0 ≤ R) :
    chargedTransProb α β ω R x μ = ω * exp (-α * (x / μ)) * heavisideStep (R - x / μ) +
      (1 - ω) * exp (-β * (x / μ)) + ∫ ℓ in (0 : ℝ)..R, transitDensityA α β ω ℓ (x / μ) := by
  set s := x / μ; have hs := div_nonneg hx hμ.le
  have hAA := dirac_add_wd_real_Iic (c := α) (p := s) (fun ℓ ↦ transitDensityAA_nonneg hα β ℓ s)
    (fun _ ↦ transitDensityAA_of_notMem) (integrableOn_transitDensityAA hα hβ hs) hR0
  have hAB := dirac_add_wd_real_Iic (c := β) (p := 0) (fun ℓ ↦ transitDensityAB_nonneg α hβ ℓ s)
    (fun _ ↦ transitDensityAB_of_notMem) (integrableOn_transitDensityAB hα hβ hs) hR0
  have int_c {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 s)) (hs0 : ∀ ℓ ∉ Ioo 0 s, f ℓ = 0)
      (c : ℝ) : IntervalIntegrable (fun ℓ ↦ c * f ℓ) volume 0 R :=
    (hf.integrable_of_forall_notMem_eq_zero hs0).intervalIntegrable.const_mul c
  have hs_ind : (if s ≤ R then (1 : ℝ) else 0) = heavisideStep (R - s) := by
    by_cases hsR : s ≤ R
    · simp [hsR]
    · simp [hsR, heavisideStep_of_neg (sub_neg.mpr (lt_of_not_ge hsR))]
  rw [chargedTransProb_def, transitMeasureA_real_eq hα hβ hω hs, transitMeasureAA_def, hAA,
    hs_ind, transitMeasureAB_def, hAB, ite_eq_left_iff.mpr fun h ↦ absurd hR0 h, mul_one]
  simp_rw [transitDensityA_def]
  rw [intervalIntegral.integral_add
      (int_c (integrableOn_transitDensityAA hα hβ hs) (fun _ ↦ transitDensityAA_of_notMem) ω)
      (int_c (integrableOn_transitDensityAB hα hβ hs) (fun _ ↦ transitDensityAB_of_notMem)
        (1 - ω)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

/-- Decomposition of `chargedTransProb` into Dirac boundary masses and continuous density
integral on `[0, R]` for `0 ≤ R ≤ x / μ`. -/
theorem chargedTransProb_eq_integral_of_le {α β ω R x μ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) (hx : 0 ≤ x) (hμ : 0 < μ) (hR0 : 0 ≤ R) (_hRs : R ≤ x / μ) :
    chargedTransProb α β ω R x μ = ω * exp (-α * (x / μ)) * heavisideStep (R - x / μ) +
      (1 - ω) * exp (-β * (x / μ)) + ∫ ℓ in (0 : ℝ)..R, transitDensityA α β ω ℓ (x / μ) :=
  chargedTransProb_eq_integral hα hβ hω hx hμ hR0

private lemma transitDensityA_eq_bessel {α β ω ℓ s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hℓ : ℓ ∈ Ioo 0 s) : transitDensityA α β ω ℓ s = exp (-α * ℓ - β * (s - ℓ)) *
      ((ω * α + (1 - ω) * β) * besselI 0 (2 * √(α * β * ℓ * (s - ℓ))) + √(α * β) *
        (((2 * ω - 1) * ℓ + (1 - ω) * s) / √(ℓ * (s - ℓ))) *
          besselI 1 (2 * √(α * β * ℓ * (s - ℓ)))) := by
  have hℓ0 := hℓ.1; have hsℓ := sub_pos.mpr hℓ.2
  have h1 : √(α * β * ℓ / (s - ℓ)) = √(α * β) * (ℓ / √(ℓ * (s - ℓ))) := by
    rw [mul_div_assoc, sqrt_mul (mul_nonneg hα hβ), sqrt_div hℓ0.le, sqrt_mul hℓ0.le,
      ← mul_div_mul_left (√ℓ) (√(s - ℓ)) (sqrt_pos.mpr hℓ0).ne', mul_self_sqrt hℓ0.le]
  have h2 : √(α * β * (s - ℓ) / ℓ) = √(α * β) * ((s - ℓ) / √(ℓ * (s - ℓ))) := by
    rw [mul_div_assoc, sqrt_mul (mul_nonneg hα hβ), sqrt_div hsℓ.le, mul_comm ℓ, sqrt_mul hsℓ.le,
      ← mul_div_mul_left (√(s - ℓ)) (√ℓ) (sqrt_pos.mpr hsℓ).ne', mul_self_sqrt hsℓ.le]
  rw [transitDensityA_def, transitDensityAA_of_mem hℓ, transitDensityAB_of_mem hℓ, h1, h2]; ring

/-- Explicit modified Bessel integral formula for `chargedTransProb` when `0 ≤ R ≤ x / μ`. -/
theorem chargedTransProb_eq_bessel_of_le {α β ω R x μ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) (hx : 0 ≤ x) (hμ : 0 < μ) (hR0 : 0 ≤ R) (hRs : R ≤ x / μ) :
    chargedTransProb α β ω R x μ =
      ω * exp (-α * (x / μ)) * heavisideStep (R - x / μ) + (1 - ω) * exp (-β * (x / μ)) +
        (ω * α + (1 - ω) * β) * (∫ ℓ in (0 : ℝ)..R, exp (-α * ℓ - β * (x / μ - ℓ)) *
          besselI 0 (2 * √(α * β * ℓ * (x / μ - ℓ)))) + √(α * β) * ∫ ℓ in (0 : ℝ)..R,
            ((2 * ω - 1) * ℓ + (1 - ω) * (x / μ)) / √(ℓ * (x / μ - ℓ)) *
              exp (-α * ℓ - β * (x / μ - ℓ)) * besselI 1 (2 * √(α * β * ℓ * (x / μ - ℓ))) := by
  let g0 (ℓ : ℝ) :=
    exp (-α * ℓ - β * (x / μ - ℓ)) * besselI 0 (2 * √(α * β * ℓ * (x / μ - ℓ)))
  let g1 (ℓ : ℝ) := ((2 * ω - 1) * ℓ + (1 - ω) * (x / μ)) / √(ℓ * (x / μ - ℓ)) *
    exp (-α * ℓ - β * (x / μ - ℓ)) * besselI 1 (2 * √(α * β * ℓ * (x / μ - ℓ)))
  have hf0 : IntervalIntegrable (fun ℓ ↦ (ω * α + (1 - ω) * β) * g0 ℓ) volume 0 R :=
    (continuous_const.mul ((by fun_prop : Continuous fun ℓ ↦ exp (-α * ℓ - β * (x / μ - ℓ))).mul
      ((by simpa using continuous_besselI_natCast 0 : Continuous (besselI 0)).comp
        (by fun_prop)))).intervalIntegrable 0 R
  have hae : (fun ℓ ↦ transitDensityA α β ω ℓ (x / μ) - (ω * α + (1 - ω) * β) * g0 ℓ)
      =ᵐ[volume.restrict (uIoc 0 R)] fun ℓ ↦ √(α * β) * g1 ℓ := by
    rw [uIoc_of_le hR0, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun ℓ hℓ ↦ ?_)
    dsimp only [g0, g1]; rw [transitDensityA_eq_bessel hα hβ ⟨hℓ.1, lt_of_lt_of_le hℓ.2 hRs⟩]; ring
  have hsum : ∫ ℓ in (0 : ℝ)..R, transitDensityA α β ω ℓ (x / μ) = (ω * α + (1 - ω) * β) *
      (∫ ℓ in (0 : ℝ)..R, g0 ℓ) + √(α * β) * ∫ ℓ in (0 : ℝ)..R, g1 ℓ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hf0 (((intervalIntegrable_transitDensityA_any hα hβ
        (div_nonneg hx hμ.le)).sub hf0).congr_ae hae)]
    exact intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mp hae |>.mono fun ℓ h hℓ ↦ by linarith [h hℓ])
  rw [chargedTransProb_eq_integral_of_le hα hβ hω hx hμ hR0 hRs, hsum]; dsimp only [g0, g1]; ring

/-- Strict-interior Bessel integral formula for `chargedTransProb` when `0 ≤ R < x / μ`. -/
theorem chargedTransProb_eq_bessel_of_lt {α β ω R x μ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) (hx : 0 ≤ x) (hμ : 0 < μ) (hR0 : 0 ≤ R) (hRs : R < x / μ) :
    chargedTransProb α β ω R x μ = (1 - ω) * exp (-β * (x / μ)) +
      (ω * α + (1 - ω) * β) * (∫ ℓ in (0 : ℝ)..R, exp (-α * ℓ - β * (x / μ - ℓ)) *
        besselI 0 (2 * √(α * β * ℓ * (x / μ - ℓ)))) + √(α * β) * ∫ ℓ in (0 : ℝ)..R,
          ((2 * ω - 1) * ℓ + (1 - ω) * (x / μ)) / √(ℓ * (x / μ - ℓ)) *
            exp (-α * ℓ - β * (x / μ - ℓ)) * besselI 1 (2 * √(α * β * ℓ * (x / μ - ℓ))) := by
  rw [chargedTransProb_eq_bessel_of_le hα hβ hω hx hμ hR0 hRs.le,
    heavisideStep_of_neg (sub_neg.mpr hRs), mul_zero, zero_add]

/-! ### Three atomic-mix limiting regimes -/

/-- Subcritical atomic-mix limit: when `k / (1 + k) * (x / μ) < R`, the transmission
probability converges to `1` as `α → ∞` with `β = k * α`. -/
theorem tendsto_chargedTransProb_subcritical {k ω R x μ : ℝ} (hk : 0 < k) (hω : ω ∈ Icc 0 1)
    (hx : 0 < x) (hμ : 0 < μ) (hsub : k / (1 + k) * (x / μ) < R) :
    Tendsto (fun α ↦ chargedTransProb α (k * α) ω R x μ) atTop (𝓝 1) := by
  set s := x / μ; have hs := div_pos hx hμ; set δ := R - k / (1 + k) * s
  have hcompl : Tendsto (fun α ↦ (transitMeasureA α (k * α) ω s).real (Iic R)ᶜ) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_transitMeasureA_compl_Ioo hk hω hs (sub_pos.mpr hsub)) (fun _ ↦ bot_le) fun _ ↦
          measure_mono (show (Iic R)ᶜ ⊆ (Ioo (k / (1 + k) * s - δ) (k / (1 + k) * s + δ))ᶜ
            from fun _ hy hm ↦ hy (hm.2.le.trans_eq (by dsimp [δ]; ring))))
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hcompl).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun α hα ↦ ?_) |>.trans_eq (by rw [sub_zero])
  have := isProbabilityMeasure_transitMeasureA hα (mul_nonneg hk.le hα) hω.1 hω.2 hs.le
  rw [chargedTransProb_def, measureReal_compl measurableSet_Iic,
    show (transitMeasureA α (k * α) ω s).real univ = 1 by simp [measureReal_def]]; ring

/-- Supercritical atomic-mix limit: when `R < k / (1 + k) * (x / μ)`, the transmission
probability converges to `0` as `α → ∞` with `β = k * α`. -/
theorem tendsto_chargedTransProb_supercritical {k ω R x μ : ℝ} (hk : 0 < k) (hω : ω ∈ Icc 0 1)
    (hx : 0 < x) (hμ : 0 < μ) (hsup : R < k / (1 + k) * (x / μ)) :
    Tendsto (fun α ↦ chargedTransProb α (k * α) ω R x μ) atTop (𝓝 0) := by
  set s := x / μ; set δ := k / (1 + k) * s - R
  simpa [chargedTransProb_def, Measure.real, Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_transitMeasureA_compl_Ioo hk hω (div_pos hx hμ) (sub_pos.mpr hsup))
        (fun _ ↦ bot_le) fun _ ↦ measure_mono (show Iic R ⊆ (Ioo (k / (1 + k) * s - δ)
          (k / (1 + k) * s + δ))ᶜ from fun _ hy hm ↦
            (show k / (1 + k) * s - δ = R by dsimp [δ]; ring) ▸ hy |>.not_gt hm.1))

private lemma finset_sum_mul_prefix_sq (q : ℕ → ℝ) (N : ℕ) :
    2 * ∑ m ∈ Finset.range N, q m * ∑ j ∈ Finset.range (m + 1), q j =
      (∑ m ∈ Finset.range N, q m) ^ 2 + ∑ m ∈ Finset.range N, q m ^ 2 := by
  induction N with | zero => simp | succ n ih => simp only [Finset.sum_range_succ] at *; linarith

private lemma finset_sum_ab_add_aa (q : ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), q m * ∑ j ∈ Finset.range (m + 1), q j) +
      (∑ m ∈ Finset.range N, q (m + 1) * ∑ j ∈ Finset.range (m + 1), q j) =
      (∑ m ∈ Finset.range (N + 1), q m) ^ 2 := by
  induction N with | zero => simp; ring | succ n ih =>
    simp only [Finset.sum_range_succ] at ih ⊢; linear_combination ih

private lemma poissonDiffCdf_diag_eq {α β R s lam : ℝ} (hlam : 0 ≤ lam) (h1 : α * R = lam)
    (h2 : β * (s - R) = lam) :
    poissonDiffCdfAB α β R s = 1 / 2 + 1 / 2 * (exp (-2 * lam) * besselI 0 (2 * lam)) ∧
    poissonDiffCdfAA α β R s = 1 / 2 - 1 / 2 * (exp (-2 * lam) * besselI 0 (2 * lam)) := by
  let q (m : ℕ) := exp (-lam) * lam ^ m / (m ! : ℝ)
  have hq_nn : ∀ m, 0 ≤ q m := fun m ↦ by dsimp [q]; positivity
  have hq_sum : HasSum q 1 := by
    have h := (exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp lam).mul_left (exp (-lam))
    rw [← exp_add, neg_add_cancel, exp_zero] at h; exact h.congr_fun fun m ↦ by dsimp [q]; ring
  have hdiag : HasSum (fun m : ℕ ↦ q m ^ 2) (exp (-2 * lam) * besselI 0 (2 * lam)) := by
    have h := (hasSum_besselI_natCast 0 (2 * lam)).mul_left (exp (-2 * lam))
    simp only [Nat.cast_zero, add_zero] at h; exact h.congr_fun fun m ↦ by
      dsimp [q]; rw [mul_div_cancel_left₀ _ two_ne_zero, show -2 * lam = -lam + -lam by ring,
        exp_add]; ring
  have hsm (g : ℕ → ℝ) (hg0 : ∀ m, 0 ≤ g m) (hg : Summable g) :
      Summable fun m ↦ g m * ∑ j ∈ Finset.range (m + 1), q j :=
    hg.of_nonneg_of_le (fun m ↦ mul_nonneg (hg0 m) (Finset.sum_nonneg fun _ _ ↦ hq_nn _))
      fun m ↦ mul_le_of_le_one_right (hg0 m) (sum_le_hasSum _ (fun _ _ ↦ hq_nn _) hq_sum)
  have hsAB := hsm q hq_nn hq_sum.summable
  have hsAA := hsm _ (fun _ ↦ hq_nn _) (hq_sum.summable.comp_injective Nat.succ_injective)
  have hAB_def : poissonDiffCdfAB α β R s = ∑' m : ℕ, q m * ∑ j ∈ Finset.range (m + 1), q j :=
    poissonDiffCdfAB_def α β R s ▸ tsum_congr fun m ↦ by simp only [q, h1, h2, neg_mul]
  have hAA_def : poissonDiffCdfAA α β R s =
      ∑' m : ℕ, q (m + 1) * ∑ j ∈ Finset.range (m + 1), q j :=
    poissonDiffCdfAA_def α β R s ▸ tsum_congr fun m ↦ by simp only [q, h1, h2, neg_mul]
  have h12 : 2 * poissonDiffCdfAB α β R s = 1 ^ 2 + exp (-2 * lam) * besselI 0 (2 * lam) :=
    tendsto_nhds_unique (((hsAB.hasSum.tendsto_sum_nat.const_mul 2).congr
      (finset_sum_mul_prefix_sq q)).trans_eq (congrArg 𝓝 (congrArg (2 * ·) hAB_def.symm)))
      ((hq_sum.tendsto_sum_nat.pow 2).add hdiag.tendsto_sum_nat)
  have hsum : poissonDiffCdfAB α β R s + poissonDiffCdfAA α β R s = 1 ^ 2 :=
    tendsto_nhds_unique ((((hsAB.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add
      hsAA.hasSum.tendsto_sum_nat).congr (finset_sum_ab_add_aa q)).trans_eq
      (congrArg 𝓝 (congrArg₂ (· + ·) hAB_def.symm hAA_def.symm)))
      ((hq_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).pow 2)
  exact ⟨by linarith, by linarith⟩

/-- Critical atomic-mix limit: when `R = k / (1 + k) * (x / μ)`, the transmission probability
converges to `1 / 2` as `α → ∞` with `β = k * α`. -/
theorem tendsto_chargedTransProb_critical {k ω R x μ : ℝ} (hk : 0 < k) (hω : ω ∈ Icc 0 1)
    (hx : 0 < x) (hμ : 0 < μ) (hcrit : R = k / (1 + k) * (x / μ)) :
    Tendsto (fun α ↦ chargedTransProb α (k * α) ω R x μ) atTop (𝓝 (1 / 2)) := by
  set s := x / μ; have hs := div_pos hx hμ; have hk1 : 0 < 1 + k := by linarith
  have hR_mem : R ∈ Ico 0 s :=
    hcrit ▸ ⟨by positivity, mul_lt_of_lt_one_left hs ((div_lt_one hk1).mpr (by linarith))⟩
  have hR_pos : 0 < R := by rw [hcrit]; positivity
  have hksR : k * (s - R) = R := by rw [hcrit]; field_simp [hk1.ne']; ring
  have hdiag : Tendsto (fun α ↦ exp (-2 * (α * R)) * besselI 0 (2 * (α * R))) atTop (𝓝 0) := by
    have hz : Tendsto (fun α ↦ 2 * (α * R)) atTop atTop :=
      (tendsto_id.atTop_mul_const (mul_pos two_pos hR_pos)).congr fun _ ↦ by dsimp; ring
    have hprod := (tendsto_inv_atTop_zero.comp (((tendsto_rpow_atTop (half_pos one_pos)).congr
      fun t ↦ (sqrt_eq_rpow t).symm).comp (hz.const_mul_atTop (mul_pos two_pos pi_pos)))).mul
      ((tendsto_sqrt_mul_exp_neg_mul_besselI 0).comp hz)
    rw [zero_mul] at hprod; refine hprod.congr' ((eventually_gt_atTop 0).mono fun α hα ↦ ?_)
    dsimp [Function.comp_def]
    field_simp [(sqrt_pos.mpr (by positivity : 0 < 2 * π * (2 * (α * R)))).ne']
  refine ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hdiag.const_mul ((1 - 2 * ω) / 2))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ ?_) |>.trans_eq (by rw [mul_zero, add_zero])
  obtain ⟨hAB, hAA⟩ := poissonDiffCdf_diag_eq (α := α) (β := k * α) (R := R) (s := s)
    (mul_nonneg hα.le hR_pos.le) rfl (by rw [mul_comm k α, mul_assoc, hksR, mul_comm])
  rw [chargedTransProb_def, transitMeasureA_real_eq hα.le (mul_nonneg hk.le hα.le) hω hs.le,
    transitMeasureAA_real_Iic_of_mem_Ico hα.le (mul_nonneg hk.le hα.le) hR_mem,
    transitMeasureAB_real_Iic_of_mem_Ico hα.le (mul_nonneg hk.le hα.le) hR_mem, hAA, hAB]; ring

private lemma eq_frac_mem_Icc {k : ℝ} (hk : 0 < k) : k / (1 + k) ∈ Icc 0 1 :=
  ⟨(div_pos hk (by linarith)).le, (div_le_one (by linarith)).mpr (by linarith)⟩

/-- Equilibrium-fraction subcritical corollary: when `ω = k / (1 + k)` and `x / μ < R / ω`,
the transmission probability converges to `1` as `α → ∞`. -/
theorem tendsto_chargedTransProb_subcritical_eq {k R x μ : ℝ} (hk : 0 < k)
    (hx : 0 < x) (hμ : 0 < μ) (hsub : x / μ < R / (k / (1 + k))) :
    Tendsto (fun α ↦ chargedTransProb α (k * α) (k / (1 + k)) R x μ) atTop (𝓝 1) :=
  tendsto_chargedTransProb_subcritical hk (eq_frac_mem_Icc hk) hx hμ
    (by rwa [← lt_div_iff₀' (div_pos hk (by linarith))])

/-- Equilibrium-fraction supercritical corollary: when `ω = k / (1 + k)` and `R / ω < x / μ`,
the transmission probability converges to `0` as `α → ∞`. -/
theorem tendsto_chargedTransProb_supercritical_eq {k R x μ : ℝ} (hk : 0 < k)
    (hx : 0 < x) (hμ : 0 < μ) (hsup : R / (k / (1 + k)) < x / μ) :
    Tendsto (fun α ↦ chargedTransProb α (k * α) (k / (1 + k)) R x μ) atTop (𝓝 0) :=
  tendsto_chargedTransProb_supercritical hk (eq_frac_mem_Icc hk) hx hμ
    (by rwa [← div_lt_iff₀' (div_pos hk (by linarith))])

/-- Equilibrium-fraction critical corollary: when `ω = k / (1 + k)` and `x / μ = R / ω`,
the transmission probability converges to `1 / 2` as `α → ∞`. -/
theorem tendsto_chargedTransProb_critical_eq {k R x μ : ℝ} (hk : 0 < k)
    (hx : 0 < x) (hμ : 0 < μ) (hcrit : x / μ = R / (k / (1 + k))) :
    Tendsto (fun α ↦ chargedTransProb α (k * α) (k / (1 + k)) R x μ) atTop (𝓝 (1 / 2)) :=
  tendsto_chargedTransProb_critical hk (eq_frac_mem_Icc hk) hx hμ
    (by rw [hcrit, mul_div_cancel₀ _ (div_pos hk (by linarith)).ne'])

/-! ### Approximate asymptotic transmission solution -/

/-- Truncated upper integration limit `u_*` for the linearized asymptotic transmission
integral, accounting for particle range `R` and positivity truncation. -/
def asympUStar (k ω R s : ℝ) : ℝ := if 0 ≤ asympBCoeff k ω s then √R - √(k * (s - R))
  else min (√R - √(k * (s - R))) (-1 / asympBCoeff k ω s)
/-- Definitional unfolding of `asympUStar`. -/
theorem asympUStar_def (k ω R s : ℝ) : asympUStar k ω R s = if 0 ≤ asympBCoeff k ω s then
    √R - √(k * (s - R)) else min (√R - √(k * (s - R))) (-1 / asympBCoeff k ω s) := by
  unfold asympUStar; rfl

/-- Corrected normalized asymptotic transmission probability `T^*(x, μ)` in terms of
`TauCeti.Real.erf` and `asympNormC`. -/
def chargedTransProbAsymp (α k ω R x μ : ℝ) : ℝ := if x / μ < R then 1 else
  asympNormC α k ω (x / μ) / 2 * (erf (√α * asympUStar k ω R (x / μ)) -
    erf (√α * asympUMinus k ω (x / μ)) - asympBCoeff k ω (x / μ) / √(π * α) *
      (exp (-α * asympUStar k ω R (x / μ) ^ 2) - exp (-α * asympUMinus k ω (x / μ) ^ 2))) *
    heavisideStep (asympUStar k ω R (x / μ) - asympUMinus k ω (x / μ))
/-- Definitional unfolding of `chargedTransProbAsymp`. -/
theorem chargedTransProbAsymp_def (α k ω R x μ : ℝ) :
    chargedTransProbAsymp α k ω R x μ = if x / μ < R then 1 else
      asympNormC α k ω (x / μ) / 2 * (erf (√α * asympUStar k ω R (x / μ)) -
        erf (√α * asympUMinus k ω (x / μ)) - asympBCoeff k ω (x / μ) / √(π * α) *
          (exp (-α * asympUStar k ω R (x / μ) ^ 2) - exp (-α * asympUMinus k ω (x / μ) ^ 2))) *
        heavisideStep (asympUStar k ω R (x / μ) - asympUMinus k ω (x / μ)) := by
  unfold chargedTransProbAsymp; rfl

/-- When `R ≤ s`, `asympUStar` is bounded above by `asympUPlus`. -/
theorem asympUStar_le_asympUPlus {k ω R s : ℝ} (hRs : R ≤ s) :
    asympUStar k ω R s ≤ asympUPlus k ω s := by
  have hu : √R - √(k * (s - R)) ≤ √s := (sub_le_self _ (sqrt_nonneg _)).trans (sqrt_le_sqrt hRs)
  rw [asympUStar_def, asympUPlus_def]; split_ifs with h1 h2 h2 <;> first
    | exact absurd h2 (not_lt.mpr h1) | exact absurd (lt_of_not_ge h1) h2
    | exact hu | exact min_le_min hu le_rfl

/-- At `R = s`, `asympUStar` equals `asympUPlus`. -/
theorem asympUStar_self (k ω s : ℝ) : asympUStar k ω s s = asympUPlus k ω s := by
  rw [asympUStar_def, asympUPlus_def, sub_self, mul_zero, sqrt_zero, sub_zero]
  split_ifs with h1 h2 h2 <;> first
    | exact absurd h2 (not_lt.mpr h1) | exact absurd (lt_of_not_ge h1) h2 | rfl

/-- When `R ≤ x / μ` and `asympUMinus ≤ asympUStar`, `chargedTransProbAsymp` equals the exact
integral of `asympLinearDensityU` over `[u_-, u_*]`. -/
theorem chargedTransProbAsymp_eq_integral {α k ω R x μ : ℝ} (hα : 0 < α) (hRs : R ≤ x / μ)
    (hord : asympUMinus k ω (x / μ) ≤ asympUStar k ω R (x / μ)) :
    chargedTransProbAsymp α k ω R x μ = ∫ u in Icc (asympUMinus k ω (x / μ))
      (asympUStar k ω R (x / μ)), asympLinearDensityU α k ω u (x / μ) := by
  set s := x / μ
  have hcongr : ∫ u in Icc (asympUMinus k ω s) (asympUStar k ω R s),
      asympLinearDensityU α k ω u s = ∫ u in Icc (asympUMinus k ω s) (asympUStar k ω R s),
      asympNormC α k ω s * ((1 + asympBCoeff k ω s * u) * √(α / π) * exp (-α * u ^ 2)) :=
    setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
      rw [asympLinearDensityU_def, indicator_of_mem (⟨hu.1, hu.2.trans
        (asympUStar_le_asympUPlus (k := k) (ω := ω) hRs)⟩ :
        u ∈ Icc (asympUMinus k ω s) (asympUPlus k ω s))]; ring
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hord,
    intervalIntegral.integral_const_mul, integral_one_add_mul_gaussian hα,
    chargedTransProbAsymp_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hRs),
    heavisideStep_of_nonneg (sub_nonneg.mpr hord), mul_one]; ring

/-- When `R ≤ x / μ` and `asympUStar < asympUMinus`, `chargedTransProbAsymp` vanishes. -/
theorem chargedTransProbAsymp_eq_zero_of_lt {α k ω R x μ : ℝ} (hRs : R ≤ x / μ)
    (hlt : asympUStar k ω R (x / μ) < asympUMinus k ω (x / μ)) :
    chargedTransProbAsymp α k ω R x μ = 0 := by
  rw [chargedTransProbAsymp_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hRs),
    heavisideStep_of_neg (sub_neg.mpr hlt), mul_zero]

/-- At `R = x / μ > 0`, `chargedTransProbAsymp` integrates to `1`. -/
theorem chargedTransProbAsymp_self {α k ω R x μ : ℝ} (hα : 0 < α) (hk : 0 < k)
    (hx : 0 < x / μ) (hRs : R = x / μ) : chargedTransProbAsymp α k ω R x μ = 1 := by
  subst hRs; rw [chargedTransProbAsymp_eq_integral hα le_rfl
    ((asympUStar_self k ω (x / μ)).symm ▸ (asympUMinus_lt_asympUPlus hk hx).le),
    asympUStar_self, integral_Icc_asympLinearDensityU hα hk hx]

/-- Normalization bounds: `chargedTransProbAsymp ∈ [0, 1]` for `0 < α, k` and `0 < x / μ`. -/
theorem chargedTransProbAsymp_mem_Icc {α k ω R x μ : ℝ} (hα : 0 < α) (hk : 0 < k)
    (hx : 0 < x / μ) : chargedTransProbAsymp α k ω R x μ ∈ Icc 0 1 := by
  rcases lt_or_ge (x / μ) R with hlt | hle
  · rw [chargedTransProbAsymp_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact ⟨zero_le_one, le_rfl⟩
  · rcases lt_or_ge (asympUStar k ω R (x / μ)) (asympUMinus k ω (x / μ)) with hlt | hord
    · rw [chargedTransProbAsymp_eq_zero_of_lt hle hlt]; exact ⟨le_rfl, zero_le_one⟩
    · rw [chargedTransProbAsymp_eq_integral hα hle hord]
      exact ⟨setIntegral_nonneg measurableSet_Icc fun u _ ↦ asympLinearDensityU_nonneg hα hk hx u,
        (setIntegral_mono_set (integrable_asympLinearDensityU α k ω (x / μ)).integrableOn
          (ae_of_all _ (asympLinearDensityU_nonneg hα hk hx))
          (Eventually.of_forall fun _ hu ↦
            Icc_subset_Icc le_rfl (asympUStar_le_asympUPlus hle) hu)).trans_eq
          (integral_Icc_asympLinearDensityU hα hk hx)⟩

/-- Peak-inclusion criterion: the asymptotic Gaussian peak `u = 0` lies inside the integration
domain (`0 < √R - √(k * (s - R))`) if and only if `s < R / (k / (1 + k))`. -/
theorem asymp_peak_included_iff {k R s : ℝ} (hk : 0 < k) (hRs : R ≤ s) :
    0 < √R - √(k * (s - R)) ↔ s < R / (k / (1 + k)) := by
  have hk1 : 0 < 1 + k := by linarith
  rw [sub_pos, sqrt_lt_sqrt_iff (mul_nonneg hk.le (sub_nonneg.mpr hRs)),
    lt_div_iff₀ (div_pos hk hk1), mul_div_assoc', div_lt_iff₀ hk1]
  constructor <;> intro <;> linarith

/-! ### Energy spectrum, change of variables, and partial current -/

/-- Continuous-density part of the energy spectrum `Φ_cont(E, s) = f_{A,cont}(ℓ(E), s) / S(E)`
obtained by substituting the slowing-down distance `ℓ(E)` into `transitDensityA` (excluding the
uncollided Dirac delta atoms; see `energySpectrumMeasure` for the full Eq. (75) distribution). -/
def energySpectrum (α β ω : ℝ) (S : ℝ → ℝ) (E₀ E s : ℝ) : ℝ :=
  transitDensityA α β ω (stoppingDist S E₀ E) s / S E
/-- Definitional unfolding of `energySpectrum`. -/
theorem energySpectrum_def (α β ω : ℝ) (S : ℝ → ℝ) (E₀ E s : ℝ) :
    energySpectrum α β ω S E₀ E s =
      transitDensityA α β ω (stoppingDist S E₀ E) s / S E := by unfold energySpectrum; rfl

/-- Continuous-density part of the energy-differential angular flux
`ψ_cont(x, μ, E) = g(μ) Φ_cont(E, x / μ)` (see `electronAngularFluxMeasure` for the full
distributional Eq. (76) angular flux). -/
def electronAngularFlux (α β ω : ℝ) (S g : ℝ → ℝ) (E₀ x μ E : ℝ) : ℝ :=
  g μ * energySpectrum α β ω S E₀ E (x / μ)
/-- Definitional unfolding of `electronAngularFlux`. -/
theorem electronAngularFlux_def (α β ω : ℝ) (S g : ℝ → ℝ) (E₀ x μ E : ℝ) :
    electronAngularFlux α β ω S g E₀ x μ E =
      g μ * energySpectrum α β ω S E₀ E (x / μ) := by unfold electronAngularFlux; rfl

/-- Continuous-density contribution to the outgoing partial current
`J^+_cont(X) = ∫ E in 0..E₀, ∫ μ in 0..1, μ * ψ_cont(X, μ, E)`
(see `electronTotalPartialCurrent` for the full Eq. (77) outgoing partial current including
uncollided Dirac delta atoms). -/
def electronPartialCurrent (α β ω : ℝ) (S g : ℝ → ℝ) (E₀ X : ℝ) : ℝ :=
  ∫ E in (0 : ℝ)..E₀, ∫ μ in (0 : ℝ)..1, μ * electronAngularFlux α β ω S g E₀ X μ E
/-- Definitional unfolding of `electronPartialCurrent`. -/
theorem electronPartialCurrent_def (α β ω : ℝ) (S g : ℝ → ℝ) (E₀ X : ℝ) :
    electronPartialCurrent α β ω S g E₀ X = ∫ E in (0 : ℝ)..E₀, ∫ μ in (0 : ℝ)..1,
      μ * electronAngularFlux α β ω S g E₀ X μ E := by unfold electronPartialCurrent; rfl

private lemma stoppingDist_deriv_props {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    ContinuousOn (stoppingDist S E₀) (uIcc 0 E₀) ∧
    (∀ E ∈ Ioo (min 0 E₀) (max 0 E₀), HasDerivAt (stoppingDist S E₀) (-(S E)⁻¹) E) ∧
    (∀ E ∈ Ioo (min 0 E₀) (max 0 E₀), -(S E)⁻¹ ≤ 0) := by
  rw [uIcc_of_le hE₀, min_eq_left hE₀, max_eq_right hE₀]
  exact ⟨continuousOn_stoppingDist hE₀ hS hSpos, fun _ ↦ hasDerivAt_stoppingDist hS hSpos,
    fun E hE ↦ neg_nonpos.mpr (inv_pos.mpr (hSpos E (Ioo_subset_Icc_self hE))).le⟩

/-- Interval integrability of the energy spectrum on `[0, E₀]`. -/
theorem intervalIntegrable_energySpectrum {α β ω : ℝ} {S : ℝ → ℝ} {E₀ s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    IntervalIntegrable (fun E ↦ energySpectrum α β ω S E₀ E s) volume 0 E₀ := by
  obtain ⟨hc, hd, hn⟩ := stoppingDist_deriv_props hE₀ hS hSpos
  rw [show (fun E ↦ energySpectrum α β ω S E₀ E s) = -fun E ↦
      transitDensityA α β ω (stoppingDist S E₀ E) s * -(S E)⁻¹ from
    funext fun E ↦ by simp [energySpectrum_def, div_eq_mul_inv]]
  exact ((intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    (g := fun ℓ ↦ transitDensityA α β ω ℓ s) hc hd hn).mpr
    (intervalIntegrable_transitDensityA_any hα hβ hs)).neg

/-- Exact change-of-variables formula: the energy-spectrum integral over `[0, E₀]` equals
the transit-length density integral over `[0, R]` with `R = electronRange S E₀`. -/
theorem integral_energySpectrum_eq {α β ω : ℝ} {S : ℝ → ℝ} {E₀ s : ℝ}
    (hE₀ : 0 ≤ E₀) (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    ∫ E in (0 : ℝ)..E₀, energySpectrum α β ω S E₀ E s =
      ∫ ℓ in (0 : ℝ)..electronRange S E₀, transitDensityA α β ω ℓ s := by
  obtain ⟨hc, hd, hn⟩ := stoppingDist_deriv_props hE₀ hS hSpos
  have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := fun ℓ ↦ transitDensityA α β ω ℓ s) hc hd hn
  simp only [Function.comp_def, mul_neg, intervalIntegral.integral_neg, stoppingDist_zero,
    stoppingDist_self, intervalIntegral.integral_symm 0 (electronRange S E₀), neg_inj] at hcomp
  simpa [energySpectrum_def, div_eq_mul_inv] using hcomp

private lemma measurable_uncurry_transitDensityA (α β ω : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ transitDensityA α β ω p.1 p.2) := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
  have hset : MeasurableSet S := ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_snd)).measurableSet
  have h0 : Measurable (besselI 0) :=
    (by simpa using continuous_besselI_natCast 0 : Continuous (besselI 0)).measurable
  have h1 : Measurable (besselI 1) :=
    (by simpa using continuous_besselI_natCast 1 : Continuous (besselI 1)).measurable
  let kern (c : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := exp (-α * p.1 - β * (p.2 - p.1)) *
    (c * besselI 0 (2 * √(α * β * p.1 * (p.2 - p.1))) +
      √(q p) * besselI 1 (2 * √(α * β * p.1 * (p.2 - p.1))))
  have hm (f q : ℝ × ℝ → ℝ) (c : ℝ) (hq : Measurable q) (h1' : ∀ p, p.1 ∈ Ioo 0 p.2 → f p =
      kern c q p) (h0' : ∀ p, p.1 ∉ Ioo 0 p.2 → f p = 0) : Measurable f := by
    have hsq : Measurable (fun p : ℝ × ℝ ↦ 2 * √(α * β * p.1 * (p.2 - p.1))) :=
      (continuous_sqrt.measurable.comp (by fun_prop)).const_mul 2
    rw [show f = S.indicator (kern c q) from funext fun p ↦ by
      by_cases hp : p.1 ∈ Ioo 0 p.2 <;> [rw [indicator_of_mem (show p ∈ S from hp), h1' p hp];
        rw [indicator_of_notMem (show p ∉ S from hp), h0' p hp]]]
    exact ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ exp (-α * p.1 - β * (p.2 - p.1))).mul
      (((h0.comp hsq).const_mul c).add
        ((continuous_sqrt.measurable.comp hq).mul (h1.comp hsq)))).indicator hset
  simp_rw [transitDensityA_def]
  exact ((hm _ _ α (by fun_prop) (fun _ ↦ transitDensityAA_of_mem)
      (fun _ ↦ transitDensityAA_of_notMem)).const_mul ω).add ((hm _ _ β (by fun_prop)
      (fun _ ↦ transitDensityAB_of_mem) (fun _ ↦ transitDensityAB_of_notMem)).const_mul (1 - ω))

private lemma integral_Ioo_transitDensityA_half {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : 0 ≤ s) : ∫ ℓ in Ioo 0 s, transitDensityA α β (1 / 2) ℓ s =
      1 - (exp (-α * s) + exp (-β * s)) / 2 := by
  simp_rw [transitDensityA_def]
  rw [MeasureTheory.integral_add ((integrableOn_transitDensityAA hα hβ hs).const_mul _)
      ((integrableOn_transitDensityAB hα hβ hs).const_mul _), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_Ioo_transitDensityAA hα hβ hs,
    integral_Ioo_transitDensityAB hα hβ hs]; ring

private lemma integral_transitDensityA_half_le_one {α β R s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : 0 ≤ s) (hR : 0 ≤ R) : ∫ ℓ in (0 : ℝ)..R, transitDensityA α β (1 / 2) ℓ s ≤ 1 := by
  let f (ℓ : ℝ) := transitDensityA α β (1 / 2) ℓ s
  have hall : Integrable f := (((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp
    (intervalIntegrable_transitDensityA_any hα hβ hs)).mono_set
    Ioo_subset_Ioc_self).integrable_of_forall_notMem_eq_zero fun _ ↦ transitDensityA_of_notMem
  rw [intervalIntegral.integral_of_le hR, ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine (MeasureTheory.integral_mono (hall.indicator measurableSet_Ioc)
    (hall.indicator (s := Ioo 0 s) measurableSet_Ioo) fun ℓ ↦ ?_).trans (by
      simpa [f, MeasureTheory.integral_indicator (s := Ioo 0 s) measurableSet_Ioo] using
        (integral_Ioo_transitDensityA_half hα hβ hs).trans_le (show _ ≤ (1 : ℝ) by
          linarith [exp_nonneg (-α * s), exp_nonneg (-β * s)]))
  by_cases h1 : ℓ ∈ Ioc 0 R <;> by_cases h2 : ℓ ∈ Ioo 0 s
  · simp only [indicator_of_mem h1, indicator_of_mem h2]; rfl
  · simp only [f, indicator_of_mem h1, indicator_of_notMem h2, transitDensityA_of_notMem h2]; rfl
  · simp only [indicator_of_notMem h1, indicator_of_mem h2]
    exact transitDensityA_nonneg hα hβ (by norm_num) (by norm_num) ℓ s
  · simp only [indicator_of_notMem h1, indicator_of_notMem h2]; rfl

/-- Fubini evaluation of the outgoing partial current: reverses the `E` and `μ` integrals
and applies the energy-to-transit-length change of variables in `E`. -/
theorem electronPartialCurrent_eq_integral_mu {α β ω : ℝ} {S g : ℝ → ℝ} {E₀ X : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hE₀ : 0 ≤ E₀) (hX : 0 ≤ X)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E)
    (hg : ContinuousOn g (Icc 0 1)) :
    electronPartialCurrent α β ω S g E₀ X = ∫ μ in (0 : ℝ)..1, μ * g μ *
      ∫ ℓ in (0 : ℝ)..electronRange S E₀, transitDensityA α β ω ℓ (X / μ) := by
  let f (μ E : ℝ) := μ * g μ * energySpectrum α β ω S E₀ E (X / μ)
  let mprod := (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) E₀))
  have hF_meas : AEStronglyMeasurable (Function.uncurry f) mprod := by
    have hp : AEMeasurable (fun p : ℝ × ℝ ↦ (stoppingDist S E₀ p.2, X / p.1)) mprod :=
      (((continuousOn_stoppingDist hE₀ hS hSpos).mono Ioc_subset_Icc_self).aemeasurable
        measurableSet_Ioc).comp_snd.prodMk
        ((measurable_const.div measurable_id).aemeasurable.comp_fst)
    exact ((((measurable_fst (α := ℝ) (β := ℝ)).aemeasurable.mul
      (((hg.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).comp_fst)).mul
        (((measurable_uncurry_transitDensityA α β ω).comp_aemeasurable hp).div
          (((hS.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).comp_snd))).congr
      (.of_forall fun p ↦ by simp [f, Function.uncurry, energySpectrum_def])).aestronglyMeasurable
  have hE_int (μ) (hμ : μ ∈ Ioc (0 : ℝ) 1) :
      Integrable (fun E ↦ f μ E) (volume.restrict (Ioc 0 E₀)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hE₀).mp (intervalIntegrable_energySpectrum hα
      hβ (div_nonneg hX hμ.1.le) hE₀ hS hSpos)).const_mul (μ * g μ)
  have h_norm_bd (μ) (hμ : μ ∈ Ioc (0 : ℝ) 1) :
      ∫ E in Ioc 0 E₀, ‖f μ E‖ ≤ 2 * (|ω| + |1 - ω|) * |μ * g μ| := by
    have hE_half := (intervalIntegrable_iff_integrableOn_Ioc_of_le hE₀).mp
      (intervalIntegrable_energySpectrum (ω := 1 / 2) hα hβ (div_nonneg hX hμ.1.le) hE₀ hS hSpos)
    refine (setIntegral_mono_on (hE_int μ hμ).norm
      (hE_half.const_mul (2 * (|ω| + |1 - ω|) * |μ * g μ|)) measurableSet_Ioc
      fun E hE ↦ ?_).trans ?_
    · rw [norm_eq_abs, abs_mul, energySpectrum_def, abs_div,
        abs_of_nonneg (hSpos E (Ioc_subset_Icc_self hE)).le, energySpectrum_def,
        transitDensityA_def, transitDensityA_def, ← mul_div_assoc, ← mul_div_assoc,
        mul_assoc (2 * (|ω| + |1 - ω|)), mul_left_comm (2 * (|ω| + |1 - ω|))]
      have hA := transitDensityAA_nonneg hα β (stoppingDist S E₀ E) (X / μ)
      have hB := transitDensityAB_nonneg α hβ (stoppingDist S E₀ E) (X / μ)
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_)
        (abs_nonneg _)) (hSpos E (Ioc_subset_Icc_self hE)).le
      rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
      nlinarith [abs_nonneg ω, abs_nonneg (1 - ω)]
    · rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hE₀,
        integral_energySpectrum_eq hE₀ hS hSpos]
      exact mul_le_of_le_one_right (by positivity) (integral_transitDensityA_half_le_one hα hβ
        (div_nonneg hX hμ.1.le) (stoppingDist_mem_Icc hS hSpos (left_mem_Icc.mpr hE₀)).1)
  have houter : Integrable (fun μ ↦ ∫ E in Ioc 0 E₀, ‖f μ E‖) (volume.restrict (Ioc 0 1)) :=
    ((((continuousOn_id.mul hg).abs).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).const_mul (2 * (|ω| + |1 - ω|))).mono'
      hF_meas.norm.integral_prod_right' (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
        rw [norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact h_norm_bd μ hμ)
  rw [electronPartialCurrent_def, intervalIntegral.integral_of_le hE₀]
  simp_rw [intervalIntegral.integral_of_le zero_le_one, electronAngularFlux_def, ← mul_assoc]
  rw [← integral_integral_swap ((integrable_prod_iff hF_meas).mpr
    ⟨ae_restrict_of_forall_mem measurableSet_Ioc hE_int, houter⟩)]
  exact setIntegral_congr_fun measurableSet_Ioc fun μ _ ↦ by
    rw [← intervalIntegral.integral_of_le hE₀, intervalIntegral.integral_const_mul,
      integral_energySpectrum_eq hE₀ hS hSpos]

/-- Improper-integral equivalence: when stopping power is continuous and positive on `[0, ∞)`,
the energy integral over `(0, ∞)` equals `electronPartialCurrent`. -/
theorem integral_Ioi_electronAngularFlux_eq {α β ω : ℝ} {S g : ℝ → ℝ} {E₀ X : ℝ}
    (hE₀ : 0 ≤ E₀) (hS : ContinuousOn S (Ici 0)) (hSpos : ∀ E ∈ Ici 0, 0 < S E) :
    ∫ E in Ioi 0, (∫ μ in (0 : ℝ)..1, μ * electronAngularFlux α β ω S g E₀ X μ E) =
      electronPartialCurrent α β ω S g E₀ X := by
  have hzero (E) (hE : E ∈ Ioi E₀) :
      (∫ μ in (0 : ℝ)..1, μ * electronAngularFlux α β ω S g E₀ X μ E) = 0 := by
    have hsub : Icc E₀ E ⊆ Ici 0 := fun _ ht ↦ hE₀.trans ht.1
    have hneg : stoppingDist S E₀ E < 0 := by
      rw [stoppingDist_def, intervalIntegral.integral_symm, neg_lt_zero]
      exact intervalIntegral.integral_pos hE ((hS.mono hsub).inv₀ fun t ht ↦
        (hSpos t (hsub ht)).ne') (fun t ht ↦ (inv_pos.mpr (hSpos t (hsub
        (Ioc_subset_Icc_self ht)))).le) ⟨E₀, left_mem_Icc.mpr hE.le, inv_pos.mpr (hSpos E₀ hE₀)⟩
    simp [electronAngularFlux_def, energySpectrum_def,
      transitDensityA_of_notMem fun h ↦ (h.1.trans hneg).false]
  rw [electronPartialCurrent_def, intervalIntegral.integral_of_le hE₀,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1 with E; by_cases h1 : 0 < E <;> by_cases h2 : E ≤ E₀ <;>
    simp [h1, h2, fun h : ¬E ≤ E₀ ↦ hzero E (lt_of_not_ge h)]

/-! ### Full distributional energy spectrum, angular flux, and total partial current -/

private lemma electronRange_nonneg {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    0 ≤ electronRange S E₀ := by
  simpa [stoppingDist_self] using (stoppingDist_mem_Icc hS hSpos (right_mem_Icc.mpr hE₀)).2

/-- Energy `E(ℓ) ∈ [0, E₀]` reached after traveling distance `ℓ ∈ [0, electronRange S E₀]`
through material `A`, defined as the inverse of `stoppingDist S E₀`. -/
def energyAtDist (S : ℝ → ℝ) (E₀ ℓ : ℝ) : ℝ :=
  if ℓ ≤ 0 then E₀ else sInf {E ∈ Icc 0 E₀ | stoppingDist S E₀ E ≤ ℓ}

/-- Definitional unfolding of `energyAtDist`. -/
theorem energyAtDist_def (S : ℝ → ℝ) (E₀ ℓ : ℝ) : energyAtDist S E₀ ℓ =
    if ℓ ≤ 0 then E₀ else sInf {E ∈ Icc 0 E₀ | stoppingDist S E₀ E ≤ ℓ} := by
  unfold energyAtDist; rfl

/-- At `ℓ ≤ 0`, `energyAtDist` equals the initial energy `E₀`. -/
theorem energyAtDist_nonpos (S : ℝ → ℝ) (E₀ : ℝ) {ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    energyAtDist S E₀ ℓ = E₀ := by simp [energyAtDist_def, hℓ]

/-- At `ℓ = 0`, `energyAtDist` equals the initial energy `E₀`. -/
@[simp] theorem energyAtDist_zero (S : ℝ → ℝ) (E₀ : ℝ) : energyAtDist S E₀ 0 = E₀ :=
  energyAtDist_nonpos S E₀ le_rfl

private lemma exists_unique_stoppingDist_eq {S : ℝ → ℝ} {E₀ ℓ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E)
    (hℓ0 : 0 ≤ ℓ) (hℓR : ℓ ≤ electronRange S E₀) :
    ∃! E ∈ Icc 0 E₀, stoppingDist S E₀ E = ℓ := by
  rcases intermediate_value_Icc' hE₀ (continuousOn_stoppingDist hE₀ hS hSpos)
      ⟨by simpa [stoppingDist_self] using hℓ0, by simpa [stoppingDist_zero] using hℓR⟩ with
    ⟨E, hE, hEq⟩
  exact ⟨E, ⟨hE, hEq⟩, fun E' ⟨hE', hEq'⟩ ↦
    (strictAntiOn_stoppingDist hS hSpos).injOn hE' hE (hEq'.trans hEq.symm)⟩

private lemma set_stoppingDist_le_eq_Icc {S : ℝ → ℝ} {E₀ ℓ E : ℝ}
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ t ∈ Icc 0 E₀, 0 < S t)
    (hE : E ∈ Icc 0 E₀) (hEq : stoppingDist S E₀ E = ℓ) :
    {E' ∈ Icc 0 E₀ | stoppingDist S E₀ E' ≤ ℓ} = Icc E E₀ := by
  ext E'; refine ⟨fun ⟨hE', hle⟩ ↦ ⟨?_, hE'.2⟩, fun hIcc ↦ ⟨⟨hE.1.trans hIcc.1, hIcc.2⟩, ?_⟩⟩
  · by_contra hlt
    linarith [strictAntiOn_stoppingDist hS hSpos hE' hE (lt_of_not_ge hlt)]
  · rw [← hEq]
    exact (strictAntiOn_stoppingDist hS hSpos).antitoneOn hE ⟨hE.1.trans hIcc.1, hIcc.2⟩ hIcc.1

/-- For `ℓ ∈ [0, electronRange S E₀]`, `energyAtDist S E₀ ℓ` lies in `[0, E₀]`. -/
theorem energyAtDist_mem_Icc {S : ℝ → ℝ} {E₀ ℓ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E)
    (hℓ0 : 0 ≤ ℓ) (hℓR : ℓ ≤ electronRange S E₀) : energyAtDist S E₀ ℓ ∈ Icc 0 E₀ := by
  rcases hℓ0.eq_or_lt with rfl | hpos
  · rw [energyAtDist_zero]; exact right_mem_Icc.mpr hE₀
  · obtain ⟨E, ⟨hE, hEq⟩, _⟩ := exists_unique_stoppingDist_eq hE₀ hS hSpos hpos.le hℓR
    simp only [energyAtDist_def, not_le.mpr hpos, ↓reduceIte,
      set_stoppingDist_le_eq_Icc hS hSpos hE hEq, csInf_Icc hE.2]
    exact hE

/-- Right-inverse property `stoppingDist S E₀ (energyAtDist S E₀ ℓ) = ℓ` on
`[0, electronRange S E₀]`. -/
theorem stoppingDist_energyAtDist {S : ℝ → ℝ} {E₀ ℓ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E)
    (hℓ0 : 0 ≤ ℓ) (hℓR : ℓ ≤ electronRange S E₀) :
    stoppingDist S E₀ (energyAtDist S E₀ ℓ) = ℓ := by
  rcases hℓ0.eq_or_lt with rfl | hpos
  · simp [energyAtDist_zero]
  · obtain ⟨E, ⟨hE, hEq⟩, _⟩ := exists_unique_stoppingDist_eq hE₀ hS hSpos hpos.le hℓR
    simp only [energyAtDist_def, not_le.mpr hpos, ↓reduceIte,
      set_stoppingDist_le_eq_Icc hS hSpos hE hEq, csInf_Icc hE.2]
    exact hEq

/-- Left-inverse property `energyAtDist S E₀ (stoppingDist S E₀ E) = E` on `[0, E₀]`. -/
theorem energyAtDist_stoppingDist {S : ℝ → ℝ} {E₀ E : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ t ∈ Icc 0 E₀, 0 < S t) (hE : E ∈ Icc 0 E₀) :
    energyAtDist S E₀ (stoppingDist S E₀ E) = E := by
  have hmem := stoppingDist_mem_Icc hS hSpos hE
  exact (strictAntiOn_stoppingDist hS hSpos).injOn
    (energyAtDist_mem_Icc hE₀ hS hSpos hmem.1 hmem.2) hE
    (stoppingDist_energyAtDist hE₀ hS hSpos hmem.1 hmem.2)

/-- At `ℓ = electronRange S E₀`, `energyAtDist` equals `0`. -/
@[simp] theorem energyAtDist_electronRange {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    energyAtDist S E₀ (electronRange S E₀) = 0 := by
  rw [← stoppingDist_zero]; exact energyAtDist_stoppingDist hE₀ hS hSpos (left_mem_Icc.mpr hE₀)

/-- Order equivalence `energyAtDist S E₀ ℓ ≤ u ↔ stoppingDist S E₀ u ≤ ℓ` for
`ℓ ∈ [0, electronRange S E₀]` and `u ∈ [0, E₀]`. -/
theorem energyAtDist_le_iff_le_stoppingDist {S : ℝ → ℝ} {E₀ ℓ u : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E)
    (hℓ0 : 0 ≤ ℓ) (hℓR : ℓ ≤ electronRange S E₀) (hu : u ∈ Icc 0 E₀) :
    energyAtDist S E₀ ℓ ≤ u ↔ stoppingDist S E₀ u ≤ ℓ := by
  have hmem := energyAtDist_mem_Icc hE₀ hS hSpos hℓ0 hℓR
  have hsd := stoppingDist_energyAtDist hE₀ hS hSpos hℓ0 hℓR
  refine ⟨fun hle ↦ hsd ▸ (strictAntiOn_stoppingDist hS hSpos).antitoneOn hmem hu hle, fun hle ↦ ?_⟩
  by_contra hlt
  linarith [strictAntiOn_stoppingDist hS hSpos hu hmem (lt_of_not_ge hlt)]

/-- Global antitonicity of `energyAtDist S E₀` when `0 ≤ E₀`. -/
theorem antitone_energyAtDist {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀) :
    Antitone (energyAtDist S E₀) := by
  intro a b hab
  by_cases hb0 : b ≤ 0
  · rw [energyAtDist_nonpos S E₀ (hab.trans hb0), energyAtDist_nonpos S E₀ hb0]
  · have hE₀_mem : E₀ ∈ {E ∈ Icc 0 E₀ | stoppingDist S E₀ E ≤ b} :=
      ⟨right_mem_Icc.mpr hE₀, by simpa [stoppingDist_self] using (lt_of_not_ge hb0).le⟩
    have hbdd : BddBelow {E ∈ Icc 0 E₀ | stoppingDist S E₀ E ≤ b} := ⟨0, fun _ h ↦ h.1.1⟩
    by_cases ha0 : a ≤ 0
    · rw [energyAtDist_nonpos S E₀ ha0]
      simp only [energyAtDist_def, hb0, ↓reduceIte]
      exact csInf_le hbdd hE₀_mem
    · simp only [energyAtDist_def, ha0, hb0, ↓reduceIte]
      have hne : {E ∈ Icc 0 E₀ | stoppingDist S E₀ E ≤ a}.Nonempty :=
        ⟨E₀, right_mem_Icc.mpr hE₀, by simpa [stoppingDist_self] using (lt_of_not_ge ha0).le⟩
      exact csInf_le_csInf hbdd hne fun E ⟨hE, hEa⟩ ↦ ⟨hE, hEa.trans hab⟩

/-- Measurability of `energyAtDist S E₀` when `0 ≤ E₀`. -/
@[fun_prop] theorem measurable_energyAtDist {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀) :
    Measurable (energyAtDist S E₀) :=
  (antitone_energyAtDist hE₀).measurable

/-- Full distributional energy spectrum `Φ(E, s)` (Eq. (75) of `arXiv:2412.19359v1`), combining
the uncollided void-streaming Dirac atom `(1 - ω) e^{-β s} δ_{E₀}`, the uncollided
material-`A`-streaming Dirac atom `ω e^{-α s} δ_{E(s)}` when `0 ≤ s ≤ R`, and the continuous
slowing-down density `energySpectrum` on `(0, E₀)`. -/
def energySpectrumMeasure (α β ω : ℝ) (S : ℝ → ℝ) (E₀ s : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 - ω) * exp (-β * s)) • Measure.dirac E₀ +
    (if 0 ≤ s ∧ s ≤ electronRange S E₀ then
      ENNReal.ofReal (ω * exp (-α * s)) • Measure.dirac (energyAtDist S E₀ s) else 0) +
    (volume.restrict (Ioo 0 E₀)).withDensity
      (fun E ↦ ENNReal.ofReal (energySpectrum α β ω S E₀ E s))

/-- Definitional unfolding of `energySpectrumMeasure`. -/
theorem energySpectrumMeasure_def (α β ω : ℝ) (S : ℝ → ℝ) (E₀ s : ℝ) :
    energySpectrumMeasure α β ω S E₀ s =
      ENNReal.ofReal ((1 - ω) * exp (-β * s)) • Measure.dirac E₀ +
        (if 0 ≤ s ∧ s ≤ electronRange S E₀ then
          ENNReal.ofReal (ω * exp (-α * s)) • Measure.dirac (energyAtDist S E₀ s) else 0) +
        (volume.restrict (Ioo 0 E₀)).withDensity
          (fun E ↦ ENNReal.ofReal (energySpectrum α β ω S E₀ E s)) := by
  unfold energySpectrumMeasure; rfl

/-- Finiteness of `energySpectrumMeasure` under standard continuity and positivity hypotheses on
`S`. -/
theorem isFiniteMeasure_energySpectrumMeasure {α β ω : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {s : ℝ} (hs : 0 ≤ s) {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    IsFiniteMeasure (energySpectrumMeasure α β ω S E₀ s) := by
  refine ⟨?_⟩
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hE₀).mp
    (intervalIntegrable_energySpectrum (ω := ω) hα hβ hs hE₀ hS hSpos)
  rw [energySpectrumMeasure_def, add_apply, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ E₀), mul_one, withDensity_apply _ .univ,
    Measure.restrict_restrict MeasurableSet.univ, univ_inter]
  have hwd : (∫⁻ a in Ioo 0 E₀, ENNReal.ofReal (energySpectrum α β ω S E₀ a s)) < ⊤ := by
    have hnorm : ∫⁻ a in Ioo 0 E₀, ENNReal.ofReal (energySpectrum α β ω S E₀ a s) ≤
        ∫⁻ a in Ioo 0 E₀, ‖energySpectrum α β ω S E₀ a s‖ₑ :=
      setLIntegral_mono' measurableSet_Ioo fun a _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact lt_of_le_of_lt hnorm hint.2
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩, hwd⟩
  split_ifs <;> simp

private lemma energySpectrum_nonneg {α β ω : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) {S : ℝ → ℝ} {E₀ E s : ℝ} (hSpos : ∀ t ∈ Icc 0 E₀, 0 < S t)
    (hE : E ∈ Ioo 0 E₀) : 0 ≤ energySpectrum α β ω S E₀ E s := by
  rw [energySpectrum_def]
  exact div_nonneg (transitDensityA_nonneg hα hβ hω.1 hω.2 _ s)
    (hSpos E (Ioo_subset_Icc_self hE)).le

private lemma transitMeasureA_Iio_zero {α β ω s : ℝ} (hs : 0 ≤ s) :
    transitMeasureA α β ω s (Iio 0) = 0 := by
  rw [transitMeasureA_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    transitMeasureAA_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' s measurableSet_Iio, indicator_of_notMem (not_lt.mpr hs), mul_zero,
    zero_add, withDensity_apply _ measurableSet_Iio, setLIntegral_eq_zero measurableSet_Iio
      (fun ℓ hℓ ↦ by rw [transitDensityAA_of_notMem fun h ↦ (h.1.trans (mem_Iio.mp hℓ)).false,
        ENNReal.ofReal_zero]; rfl),
    mul_zero, zero_add, transitMeasureAB_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' 0 measurableSet_Iio, indicator_of_notMem (lt_irrefl 0), mul_zero,
    zero_add, withDensity_apply _ measurableSet_Iio, setLIntegral_eq_zero measurableSet_Iio
      (fun ℓ hℓ ↦ by rw [transitDensityAB_of_notMem fun h ↦ (h.1.trans (mem_Iio.mp hℓ)).false,
        ENNReal.ofReal_zero]; rfl),
    mul_zero]

private lemma transitMeasureA_real_Icc_of_pos {α β ω s a b : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) (hs : 0 ≤ s) (ha : 0 < a) (hab : a ≤ b) :
    (transitMeasureA α β ω s).real (Icc a b) =
      (if a ≤ s ∧ s ≤ b then ω * exp (-α * s) else 0) +
        ∫ ℓ in a..b, transitDensityA α β ω ℓ s := by
  have hprob := isProbabilityMeasure_transitMeasureA hα hβ hω.1 hω.2 hs
  have hAA_int := (integrableOn_transitDensityAA hα hβ hs).integrable_of_forall_notMem_eq_zero
    fun _ ↦ transitDensityAA_of_notMem
  have hAB_int := (integrableOn_transitDensityAB hα hβ hs).integrable_of_forall_notMem_eq_zero
    fun _ ↦ transitDensityAB_of_notMem
  have hwd (f : ℝ → ℝ) (hf_nn : ∀ ℓ, 0 ≤ f ℓ) (hf : Integrable f) :
      (volume.withDensity fun ℓ ↦ ENNReal.ofReal (f ℓ)) (Icc a b) =
        ENNReal.ofReal (∫ ℓ in a..b, f ℓ) := by
    rw [withDensity_apply _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ hf_nn),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hAA : (transitMeasureAA α β s) (Icc a b) =
      ENNReal.ofReal ((if a ≤ s ∧ s ≤ b then exp (-α * s) else 0) +
        ∫ ℓ in a..b, transitDensityAA α β ℓ s) := by
    rw [transitMeasureAA_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' s measurableSet_Icc, hwd _ (fun ℓ ↦ transitDensityAA_nonneg hα β ℓ s)
        hAA_int]
    have hnn : 0 ≤ ∫ ℓ in a..b, transitDensityAA α β ℓ s :=
      intervalIntegral.integral_nonneg hab fun ℓ _ ↦ transitDensityAA_nonneg hα β ℓ s
    by_cases hsab : a ≤ s ∧ s ≤ b
    · simp only [hsab, and_self, ↓reduceIte, indicator_of_mem (mem_Icc.mpr hsab), Pi.one_apply,
        mul_one, ← ENNReal.ofReal_add (exp_nonneg _) hnn]
    · simp only [hsab, ↓reduceIte, indicator_of_notMem (fun h ↦ hsab (mem_Icc.mp h)),
        mul_zero, zero_add]
  have hAB : (transitMeasureAB α β s) (Icc a b) =
      ENNReal.ofReal (∫ ℓ in a..b, transitDensityAB α β ℓ s) := by
    rw [transitMeasureAB_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' 0 measurableSet_Icc,
      indicator_of_notMem (fun (h : (0 : ℝ) ∈ Icc a b) ↦ not_le.mpr ha h.1), mul_zero, zero_add,
      hwd _ (fun ℓ ↦ transitDensityAB_nonneg α hβ ℓ s) hAB_int]
  rw [transitMeasureA_real_eq hα hβ hω hs, measureReal_def, measureReal_def, hAA, hAB,
    ENNReal.toReal_ofReal (add_nonneg (by split_ifs <;> positivity)
      (intervalIntegral.integral_nonneg hab fun ℓ _ ↦ transitDensityAA_nonneg hα β ℓ s)),
    ENNReal.toReal_ofReal
      (intervalIntegral.integral_nonneg hab fun ℓ _ ↦ transitDensityAB_nonneg α hβ ℓ s)]
  simp_rw [transitDensityA_def]
  rw [intervalIntegral.integral_add (hAA_int.intervalIntegrable.const_mul ω)
    (hAB_int.intervalIntegrable.const_mul (1 - ω)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  split_ifs <;> ring

private lemma integral_energySpectrum_zero_u {α β ω : ℝ} {S : ℝ → ℝ} {E₀ u s : ℝ}
    (hE₀ : 0 ≤ E₀) (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E)
    (hu : u ∈ Icc 0 E₀) : ∫ E in (0 : ℝ)..u, energySpectrum α β ω S E₀ E s =
      ∫ ℓ in stoppingDist S E₀ u..electronRange S E₀, transitDensityA α β ω ℓ s := by
  have hc : ContinuousOn (stoppingDist S E₀) (uIcc 0 u) := by
    rw [uIcc_of_le hu.1]
    exact (continuousOn_stoppingDist hE₀ hS hSpos).mono (Icc_subset_Icc le_rfl hu.2)
  have hd : ∀ E ∈ Ioo (min 0 u) (max 0 u), HasDerivAt (stoppingDist S E₀) (-(S E)⁻¹) E := by
    intro E hE; rw [min_eq_left hu.1, max_eq_right hu.1] at hE
    exact hasDerivAt_stoppingDist hS hSpos ⟨hE.1, hE.2.trans_le hu.2⟩
  have hn : ∀ E ∈ Ioo (min 0 u) (max 0 u), -(S E)⁻¹ ≤ 0 := by
    intro E hE; rw [min_eq_left hu.1, max_eq_right hu.1] at hE
    exact neg_nonpos.mpr (inv_pos.mpr (hSpos E ⟨hE.1.le, hE.2.le.trans hu.2⟩)).le
  have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := fun ℓ ↦ transitDensityA α β ω ℓ s) hc hd hn
  simp only [Function.comp_def, mul_neg, intervalIntegral.integral_neg, stoppingDist_zero,
    intervalIntegral.integral_symm (stoppingDist S E₀ u) (electronRange S E₀), neg_inj] at hcomp
  simpa [energySpectrum_def, div_eq_mul_inv] using hcomp

/-- Pushforward characterization of the full distributional energy spectrum: `energySpectrumMeasure`
equals the pushforward of the transmitted part `(transitMeasureA α β ω s).restrict (Iic R)`
under the slowing-down energy map `ℓ ↦ energyAtDist S E₀ ℓ`. -/
theorem energySpectrumMeasure_eq_map_transitMeasureA {α β ω : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) {s : ℝ} (hs : 0 ≤ s) {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    energySpectrumMeasure α β ω S E₀ s =
      ((transitMeasureA α β ω s).restrict (Iic (electronRange S E₀))).map
        (energyAtDist S E₀) := by
  classical
  set R := electronRange S E₀
  have hR0 := electronRange_nonneg hE₀ hS hSpos
  have hprobA := isProbabilityMeasure_transitMeasureA hα hβ hω.1 hω.2 hs
  have hfinL := isFiniteMeasure_energySpectrumMeasure (ω := ω) hα hβ hs hE₀ hS hSpos
  have hmeasE := measurable_energyAtDist (S := S) hE₀
  have hfinR : IsFiniteMeasure (((transitMeasureA α β ω s).restrict (Iic R)).map
      (energyAtDist S E₀)) :=
    ⟨by rw [Measure.map_apply hmeasE MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_lt_top _ _⟩
  refine Measure.ext_of_Iic _ _ fun u ↦ ?_
  rw [Measure.map_apply hmeasE measurableSet_Iic, Measure.restrict_apply
    (hmeasE measurableSet_Iic)]
  have hIio0 : transitMeasureA α β ω s (Iio 0) = 0 := transitMeasureA_Iio_zero hs
  have hae : ∀ᵐ ℓ ∂transitMeasureA α β ω s, ℓ ∉ Iio 0 :=
    ae_iff.mpr (by rw [show {ℓ : ℝ | ¬ℓ ∉ Iio 0} = Iio 0 by ext; simp]; exact hIio0)
  have hLHS_real (A : Set ℝ) (hA : MeasurableSet A) : energySpectrumMeasure α β ω S E₀ s A =
      ENNReal.ofReal ((if E₀ ∈ A then (1 - ω) * exp (-β * s) else 0) +
        (if 0 ≤ s ∧ s ≤ R ∧ energyAtDist S E₀ s ∈ A then ω * exp (-α * s) else 0) +
        ∫ E in A ∩ Ioo 0 E₀, energySpectrum α β ω S E₀ E s) := by
    have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hE₀).mp
      (intervalIntegrable_energySpectrum (ω := ω) hα hβ hs hE₀ hS hSpos)
    have hwd : (volume.restrict (Ioo 0 E₀)).withDensity
        (fun E ↦ ENNReal.ofReal (energySpectrum α β ω S E₀ E s)) A =
        ENNReal.ofReal (∫ E in A ∩ Ioo 0 E₀, energySpectrum α β ω S E₀ E s) := by
      rw [withDensity_apply _ hA, Measure.restrict_restrict hA,
        ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set inter_subset_right)
          (ae_restrict_of_forall_mem (hA.inter measurableSet_Ioo) fun E hE ↦
            energySpectrum_nonneg hα hβ hω hSpos hE.2)]
    have hnn1 : 0 ≤ if E₀ ∈ A then (1 - ω) * exp (-β * s) else 0 := by
      split_ifs <;> [exact mul_nonneg (sub_nonneg.mpr hω.2) (exp_nonneg _); exact le_rfl]
    have hnn2 : 0 ≤ if 0 ≤ s ∧ s ≤ R ∧ energyAtDist S E₀ s ∈ A then ω * exp (-α * s) else 0 := by
      split_ifs <;> [exact mul_nonneg hω.1 (exp_nonneg _); exact le_rfl]
    have hnn3 : 0 ≤ ∫ E in A ∩ Ioo 0 E₀, energySpectrum α β ω S E₀ E s :=
      setIntegral_nonneg (hA.inter measurableSet_Ioo) fun E hE ↦
        energySpectrum_nonneg hα hβ hω hSpos hE.2
    rw [energySpectrumMeasure_def, add_apply, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' E₀ hA, hwd]
    have ht1 : ENNReal.ofReal ((1 - ω) * exp (-β * s)) * A.indicator 1 E₀ =
        ENNReal.ofReal (if E₀ ∈ A then (1 - ω) * exp (-β * s) else 0) := by
      by_cases hE₀A : E₀ ∈ A <;> simp [hE₀A]
    have ht2 : (if 0 ≤ s ∧ s ≤ R then
          ENNReal.ofReal (ω * exp (-α * s)) • Measure.dirac (energyAtDist S E₀ s) else 0) A =
        ENNReal.ofReal (if 0 ≤ s ∧ s ≤ R ∧ energyAtDist S E₀ s ∈ A then
          ω * exp (-α * s) else 0) := by
      by_cases hsR : 0 ≤ s ∧ s ≤ R
      · simp only [hsR, ↓reduceIte, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA,
          and_self, true_and]
        by_cases hEA : energyAtDist S E₀ s ∈ A <;> simp [hEA]
      · have hnot : ¬(0 ≤ s ∧ s ≤ R ∧ energyAtDist S E₀ s ∈ A) := fun h ↦ hsR ⟨h.1, h.2.1⟩
        simp [hsR, hnot]
    rw [ht1, ht2, ← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3]
  rw [hLHS_real (Iic u) measurableSet_Iic]
  rcases lt_or_ge u 0 with hu0 | hu0
  · have hE0_not : E₀ ∉ Iic u := not_le.mpr (hu0.trans_le hE₀)
    have hEd_not : ¬ (0 ≤ s ∧ s ≤ R ∧ energyAtDist S E₀ s ∈ Iic u) := fun ⟨hs0, hsR, hmem⟩ ↦
      not_le.mpr hu0 ((energyAtDist_mem_Icc hE₀ hS hSpos hs0 hsR).1.trans hmem)
    have hIoo_empty : Iic u ∩ Ioo 0 E₀ = ∅ := by
      ext E; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro hEu hE0; linarith
    have hRHS_sub : energyAtDist S E₀ ⁻¹' Iic u ∩ Iic R ⊆ Iio 0 := by
      intro ℓ ⟨hℓu, hℓR⟩; by_contra hℓ0
      exact not_le.mpr hu0 ((energyAtDist_mem_Icc hE₀ hS hSpos (not_lt.mp hℓ0) hℓR).1.trans hℓu)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hE0_not,
      ite_eq_right_iff.mpr fun h ↦ absurd h hEd_not, hIoo_empty, measure_mono_null hRHS_sub hIio0]
    simp
  · rcases le_or_gt E₀ u with hE₀u | huE₀
    · have hIoo_sub : Iic u ∩ Ioo 0 E₀ = Ioo 0 E₀ := by
        ext E; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.le.trans hE₀u, h⟩⟩
      have hEd_iff : (0 ≤ s ∧ s ≤ R ∧ energyAtDist S E₀ s ∈ Iic u) ↔ s ≤ R :=
        ⟨fun ⟨_, hsR, _⟩ ↦ hsR, fun hsR ↦
          ⟨hs, hsR, (energyAtDist_mem_Icc hE₀ hS hSpos hs hsR).2.trans hE₀u⟩⟩
      have hRHS_eq : transitMeasureA α β ω s (energyAtDist S E₀ ⁻¹' Iic u ∩ Iic R) =
          transitMeasureA α β ω s (Iic R) := by
        refine measure_congr ?_; filter_upwards [hae] with ℓ hℓ0
        simp only [mem_inter_iff, mem_Iic, mem_preimage]
        exact ⟨fun h ↦ h.2, fun hℓR ↦
          ⟨(energyAtDist_mem_Icc hE₀ hS hSpos (not_lt.mp hℓ0) hℓR).2.trans hE₀u, hℓR⟩⟩
      rw [hIoo_sub, hRHS_eq, ← MeasureTheory.ofReal_measureReal]
      congr 1
      have hR_eq : (transitMeasureA α β ω s).real (Iic R) =
          (1 - ω) * exp (-β * s) + (if s ≤ R then ω * exp (-α * s) else 0) +
            ∫ ℓ in (0 : ℝ)..R, transitDensityA α β ω ℓ s := by
        have := chargedTransProb_eq_integral hα hβ hω hs one_pos hR0
        rw [div_one, chargedTransProb_def, div_one] at this; rw [this]
        by_cases hsR : s ≤ R
        · rw [heavisideStep_of_nonneg (sub_nonneg.mpr hsR)]; simp only [hsR, ↓reduceIte]; ring
        · rw [heavisideStep_of_neg (sub_neg.mpr (lt_of_not_ge hsR))]
          simp only [hsR, ↓reduceIte]; ring
      rw [hR_eq, if_congr hEd_iff rfl rfl, mem_Iic,
        ite_eq_left_iff.mpr fun h ↦ absurd hE₀u h, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hE₀, integral_energySpectrum_eq hE₀ hS hSpos]
    · have huIcc : u ∈ Icc 0 E₀ := ⟨hu0, huE₀.le⟩
      set ℓu := stoppingDist S E₀ u
      have hℓu_pos : 0 < ℓu := by
        rw [← stoppingDist_self S E₀]
        exact strictAntiOn_stoppingDist hS hSpos huIcc (right_mem_Icc.mpr hE₀) huE₀
      have hℓu_le : ℓu ≤ R := (stoppingDist_mem_Icc hS hSpos huIcc).2
      have hIoo_eq : Iic u ∩ Ioo 0 E₀ = Ioc 0 u := by
        ext E; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt huE₀⟩⟩
      have hEd_iff : (0 ≤ s ∧ s ≤ R ∧ energyAtDist S E₀ s ∈ Iic u) ↔ (ℓu ≤ s ∧ s ≤ R) :=
        ⟨fun ⟨hs0, hsR, hmem⟩ ↦
          ⟨(energyAtDist_le_iff_le_stoppingDist hE₀ hS hSpos hs0 hsR huIcc).mp hmem, hsR⟩,
         fun ⟨hℓs, hsR⟩ ↦
          ⟨hs, hsR, (energyAtDist_le_iff_le_stoppingDist hE₀ hS hSpos hs hsR huIcc).mpr hℓs⟩⟩
      have hRHS_eq : transitMeasureA α β ω s (energyAtDist S E₀ ⁻¹' Iic u ∩ Iic R) =
          transitMeasureA α β ω s (Icc ℓu R) := by
        refine measure_congr ?_; filter_upwards [hae] with ℓ hℓ0
        have heq := fun h2 ↦
          energyAtDist_le_iff_le_stoppingDist hE₀ hS hSpos (not_lt.mp hℓ0) h2 huIcc
        simp only [mem_inter_iff, mem_Iic, mem_preimage, mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(heq h2).mp h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨(heq h2).mpr h1, h2⟩⟩
      rw [hIoo_eq, hRHS_eq, ← MeasureTheory.ofReal_measureReal,
        transitMeasureA_real_Icc_of_pos hα hβ hω hs hℓu_pos hℓu_le]
      congr 1
      rw [if_congr hEd_iff rfl rfl, mem_Iic,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr huE₀), zero_add,
        ← intervalIntegral.integral_of_le hu0, integral_energySpectrum_zero_u hE₀ hS hSpos huIcc]

/-- Total energy integral of `energySpectrumMeasure` over `ℝ` equals the exact transmission
probability `chargedTransProb`. -/
theorem energySpectrumMeasure_real_univ_eq_chargedTransProb {α β ω : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 < μ) {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    (energySpectrumMeasure α β ω S E₀ (x / μ)).real univ =
      chargedTransProb α β ω (electronRange S E₀) x μ := by
  rw [energySpectrumMeasure_eq_map_transitMeasureA hα hβ hω (div_nonneg hx hμ.le) hE₀ hS hSpos,
    measureReal_def, Measure.map_apply (measurable_energyAtDist hE₀) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ← measureReal_def, chargedTransProb_def]

/-- Energy integral of `energySpectrumMeasure` over `[0, E₀]` equals `chargedTransProb`. -/
theorem energySpectrumMeasure_real_Icc_eq_chargedTransProb {α β ω : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 < μ) {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    (energySpectrumMeasure α β ω S E₀ (x / μ)).real (Icc 0 E₀) =
      chargedTransProb α β ω (electronRange S E₀) x μ := by
  have hs := div_nonneg hx hμ.le
  have hprobA := isProbabilityMeasure_transitMeasureA hα hβ hω.1 hω.2 hs
  have hmeasE := measurable_energyAtDist (S := S) hE₀
  rw [energySpectrumMeasure_eq_map_transitMeasureA hα hβ hω hs hE₀ hS hSpos,
    measureReal_def, Measure.map_apply hmeasE measurableSet_Icc,
    Measure.restrict_apply (hmeasE measurableSet_Icc)]
  have hEq : transitMeasureA α β ω (x / μ) (energyAtDist S E₀ ⁻¹' Icc 0 E₀ ∩
      Iic (electronRange S E₀)) = transitMeasureA α β ω (x / μ) (Iic (electronRange S E₀)) := by
    refine measure_congr ?_
    have hae : ∀ᵐ ℓ ∂transitMeasureA α β ω (x / μ), ℓ ∉ Iio 0 := ae_iff.mpr
      (by rw [show {ℓ : ℝ | ¬ℓ ∉ Iio 0} = Iio 0 by ext; simp]
          exact transitMeasureA_Iio_zero (α := α) (β := β) (ω := ω) hs)
    filter_upwards [hae] with ℓ hℓ0
    simp only [mem_inter_iff, mem_Iic, mem_preimage]
    exact ⟨fun h ↦ h.2, fun hℓR ↦ ⟨energyAtDist_mem_Icc hE₀ hS hSpos (not_lt.mp hℓ0) hℓR, hℓR⟩⟩
  rw [hEq, ← measureReal_def, chargedTransProb_def]

/-- Energy integral of `energySpectrumMeasure` over `[0, ∞)` equals `chargedTransProb`. -/
theorem energySpectrumMeasure_real_Ici_eq_chargedTransProb {α β ω : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 < μ) {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    (energySpectrumMeasure α β ω S E₀ (x / μ)).real (Ici 0) =
      chargedTransProb α β ω (electronRange S E₀) x μ := by
  have hfin := isFiniteMeasure_energySpectrumMeasure (ω := ω) hα hβ (div_nonneg hx hμ.le)
    hE₀ hS hSpos
  have hle1 : (energySpectrumMeasure α β ω S E₀ (x / μ)).real (Icc 0 E₀) ≤
      (energySpectrumMeasure α β ω S E₀ (x / μ)).real (Ici 0) :=
    measureReal_mono Icc_subset_Ici_self
  have hle2 : (energySpectrumMeasure α β ω S E₀ (x / μ)).real (Ici 0) ≤
      (energySpectrumMeasure α β ω S E₀ (x / μ)).real univ := measureReal_mono (subset_univ _)
  rw [energySpectrumMeasure_real_Icc_eq_chargedTransProb hα hβ hω hx hμ hE₀ hS hSpos] at hle1
  rw [energySpectrumMeasure_real_univ_eq_chargedTransProb hα hβ hω hx hμ hE₀ hS hSpos] at hle2
  exact le_antisymm hle2 hle1

/-- Explicit decomposition of the energy integral of `energySpectrumMeasure` into the two uncollided
Dirac delta atoms (at `E₀` and `E(x / μ)`) plus the continuous-density integral
`∫ E in 0..E₀, energySpectrum`. -/
theorem energySpectrumMeasure_real_Ici_eq_atoms_add_integral {α β ω : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω : ω ∈ Icc 0 1) {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 < μ) {S : ℝ → ℝ} {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    (energySpectrumMeasure α β ω S E₀ (x / μ)).real (Ici 0) =
      (1 - ω) * exp (-β * (x / μ)) +
        (if x / μ ≤ electronRange S E₀ then ω * exp (-α * (x / μ)) else 0) +
        ∫ E in (0 : ℝ)..E₀, energySpectrum α β ω S E₀ E (x / μ) := by
  rw [energySpectrumMeasure_real_Ici_eq_chargedTransProb hα hβ hω hx hμ hE₀ hS hSpos,
    chargedTransProb_eq_integral hα hβ hω hx hμ (electronRange_nonneg hE₀ hS hSpos),
    integral_energySpectrum_eq hE₀ hS hSpos]
  by_cases hsR : x / μ ≤ electronRange S E₀
  · rw [heavisideStep_of_nonneg (sub_nonneg.mpr hsR)]; simp only [hsR, ↓reduceIte]; ring
  · rw [heavisideStep_of_neg (sub_neg.mpr (lt_of_not_ge hsR))]; simp only [hsR, ↓reduceIte]; ring

/-- Full distributional energy-differential angular flux `ψ(x, μ, dE) = g(μ) Φ(dE, x / μ)`
(Eq. (76) of `arXiv:2412.19359v1`) for nonnegative boundary angular flux `g(μ) ≥ 0`. -/
def electronAngularFluxMeasure (α β ω : ℝ) (S g : ℝ → ℝ) (E₀ x μ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (g μ) • energySpectrumMeasure α β ω S E₀ (x / μ)

/-- Definitional unfolding of `electronAngularFluxMeasure`. -/
theorem electronAngularFluxMeasure_def (α β ω : ℝ) (S g : ℝ → ℝ) (E₀ x μ : ℝ) :
    electronAngularFluxMeasure α β ω S g E₀ x μ =
      ENNReal.ofReal (g μ) • energySpectrumMeasure α β ω S E₀ (x / μ) := by
  unfold electronAngularFluxMeasure; rfl

/-- Integrating `electronAngularFluxMeasure` over all energies `[0, ∞)` recovers
`chargedAngularFlux (chargedTransProb ...)` when `0 ≤ g μ`. -/
theorem electronAngularFluxMeasure_real_Ici_eq_chargedAngularFlux {α β ω : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hω : ω ∈ Icc 0 1) {S g : ℝ → ℝ} {E₀ x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 < μ)
    (hg : 0 ≤ g μ) (hE₀ : 0 ≤ E₀) (hS : ContinuousOn S (Icc 0 E₀))
    (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    (electronAngularFluxMeasure α β ω S g E₀ x μ).real (Ici 0) =
      chargedAngularFlux (chargedTransProb α β ω (electronRange S E₀)) g x μ := by
  rw [electronAngularFluxMeasure_def, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hg, ← measureReal_def,
    energySpectrumMeasure_real_Ici_eq_chargedTransProb hα hβ hω hx hμ hE₀ hS hSpos,
    chargedAngularFlux_def]

/-- Full outgoing partial current `J^+(X) = ∫ μ in 0..1, μ * ∫ E in Ici 0, g(μ) dΦ(E, X / μ)`
(Eq. (77) of `arXiv:2412.19359v1`), including both uncollided Dirac delta atoms and the continuous
energy spectrum. -/
def electronTotalPartialCurrent (α β ω : ℝ) (S g : ℝ → ℝ) (E₀ X : ℝ) : ℝ :=
  ∫ μ in (0 : ℝ)..1, μ * g μ * (energySpectrumMeasure α β ω S E₀ (X / μ)).real (Ici 0)

/-- Definitional unfolding of `electronTotalPartialCurrent`. -/
theorem electronTotalPartialCurrent_def (α β ω : ℝ) (S g : ℝ → ℝ) (E₀ X : ℝ) :
    electronTotalPartialCurrent α β ω S g E₀ X =
      ∫ μ in (0 : ℝ)..1, μ * g μ * (energySpectrumMeasure α β ω S E₀ (X / μ)).real (Ici 0) := by
  unfold electronTotalPartialCurrent; rfl

/-- When `g ≥ 0` on `(0, 1]`, `electronTotalPartialCurrent` equals the angular-flux measure
integral `∫ μ in 0..1, μ * (electronAngularFluxMeasure ...).real (Ici 0)`. -/
theorem electronTotalPartialCurrent_eq_angularFluxMeasure {α β ω : ℝ} {S g : ℝ → ℝ} {E₀ X : ℝ}
    (hg : ∀ μ ∈ Ioc (0 : ℝ) 1, 0 ≤ g μ) : electronTotalPartialCurrent α β ω S g E₀ X =
      ∫ μ in (0 : ℝ)..1, μ * (electronAngularFluxMeasure α β ω S g E₀ X μ).real (Ici 0) := by
  rw [electronTotalPartialCurrent_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun μ hμ ↦ ?_
  simp only [electronAngularFluxMeasure_def, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg μ hμ)]
  ring

/-- Equivalence between the full Eq. (77) outgoing partial current `electronTotalPartialCurrent`
and `chargedPartialCurrent X (chargedAngularFlux (chargedTransProb ...))`. -/
theorem electronTotalPartialCurrent_eq_chargedPartialCurrent {α β ω : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hω : ω ∈ Icc 0 1) {S g : ℝ → ℝ} {E₀ X : ℝ} (hX : 0 ≤ X) (hE₀ : 0 ≤ E₀)
    (hS : ContinuousOn S (Icc 0 E₀)) (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) :
    electronTotalPartialCurrent α β ω S g E₀ X = chargedPartialCurrent X
      (chargedAngularFlux (chargedTransProb α β ω (electronRange S E₀)) g) := by
  rw [electronTotalPartialCurrent_def, chargedPartialCurrent_def,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun μ hμ ↦ ?_
  rw [energySpectrumMeasure_real_Ici_eq_chargedTransProb hα hβ hω hX hμ.1 hE₀ hS hSpos,
    chargedAngularFlux_def, mul_assoc]

/-- Decomposition of `electronTotalPartialCurrent` into the two uncollided Dirac-atom currents plus
the continuous-spectrum current `electronPartialCurrent`. -/
theorem electronTotalPartialCurrent_eq_atoms_add_electronPartialCurrent {α β ω : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hω : ω ∈ Icc 0 1) {S g : ℝ → ℝ} {E₀ X : ℝ}
    (hX : 0 ≤ X) (hE₀ : 0 ≤ E₀) (hS : ContinuousOn S (Icc 0 E₀))
    (hSpos : ∀ E ∈ Icc 0 E₀, 0 < S E) (hg : ContinuousOn g (Icc 0 1)) :
    electronTotalPartialCurrent α β ω S g E₀ X =
      (1 - ω) * (∫ μ in (0 : ℝ)..1, μ * g μ * exp (-β * (X / μ))) +
        ω * (∫ μ in (0 : ℝ)..1,
          if X / μ ≤ electronRange S E₀ then μ * g μ * exp (-α * (X / μ)) else 0) +
        electronPartialCurrent α β ω S g E₀ X := by
  set R := electronRange S E₀
  have hR0 := electronRange_nonneg hE₀ hS hSpos
  have hg_int : IntegrableOn (fun μ : ℝ ↦ μ * g μ) (Ioc 0 1) :=
    (continuousOn_id.mul hg).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hg_am : AEMeasurable (fun μ : ℝ ↦ μ * g μ) (volume.restrict (Ioc 0 1)) :=
    ((continuousOn_id.mul hg).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hexp_am (c : ℝ) : AEMeasurable (fun μ : ℝ ↦ exp (-c * (X / μ)))
      (volume.restrict (Ioc 0 1)) :=
    (continuous_exp.measurable.comp (measurable_const.mul
      (measurable_const.div measurable_id))).aemeasurable
  have hexp_int (c : ℝ) (hc : 0 ≤ c) :
      IntervalIntegrable (fun μ ↦ μ * g μ * exp (-c * (X / μ))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine hg_int.norm.mono' (hg_am.mul (hexp_am c)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
    rw [norm_mul, Real.norm_of_nonneg (exp_nonneg _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
      (by rw [neg_mul, neg_nonpos]; exact mul_nonneg hc (div_nonneg hX hμ.1.le)))
  have h_void_int := (hexp_int β hβ).const_mul (1 - ω)
  have h_mat_int : IntervalIntegrable (fun μ ↦
      ω * (if X / μ ≤ R then μ * g μ * exp (-α * (X / μ)) else 0)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hmeas_set : MeasurableSet {μ : ℝ | X / μ ≤ R} :=
      measurableSet_le (measurable_const.div measurable_id) measurable_const
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hexp_int α hα)).indicator hmeas_set).const_mul ω |>.congr
      (ae_of_all _ fun μ ↦ by simp [Set.indicator_apply])
  have h_cont_int : IntervalIntegrable (fun μ ↦ μ * g μ *
      ∫ ℓ in (0 : ℝ)..R, transitDensityA α β ω ℓ (X / μ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hm : StronglyMeasurable (Function.uncurry fun μ ℓ ↦
        (univ ×ˢ Ioc 0 R).indicator (fun q : ℝ × ℝ ↦ transitDensityA α β ω q.2 (X / q.1))
          (μ, ℓ)) :=
      (((measurable_uncurry_transitDensityA α β ω).comp (measurable_snd.prodMk
        (measurable_const.div measurable_fst))).indicator
        (MeasurableSet.univ.prod measurableSet_Ioc)).stronglyMeasurable
    have hsm : StronglyMeasurable (fun μ ↦ ∫ ℓ in Ioc 0 R, transitDensityA α β ω ℓ (X / μ)) := by
      simpa [← MeasureTheory.integral_indicator measurableSet_Ioc, Set.indicator_apply] using
        hm.integral_prod_right
    have hsm' : AEStronglyMeasurable (fun μ ↦ μ * g μ * ∫ ℓ in (0 : ℝ)..R,
        transitDensityA α β ω ℓ (X / μ)) (volume.restrict (Ioc 0 1)) := by
      rw [show (fun μ ↦ μ * g μ * ∫ ℓ in (0 : ℝ)..R, transitDensityA α β ω ℓ (X / μ)) =
          fun μ ↦ μ * g μ * ∫ ℓ in Ioc 0 R, transitDensityA α β ω ℓ (X / μ) from
        funext fun μ ↦ by rw [intervalIntegral.integral_of_le hR0]]
      exact hg_am.aestronglyMeasurable.mul hsm.aestronglyMeasurable
    refine hg_int.norm.mono' hsm' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
    have hprobA := isProbabilityMeasure_transitMeasureA hα hβ hω.1 hω.2 (div_nonneg hX hμ.1.le)
    have hle1 : chargedTransProb α β ω R X μ ≤ 1 := chargedTransProb_def .. ▸ measureReal_le_one
    have hdec := chargedTransProb_eq_integral hα hβ hω hX hμ.1 hR0
    have hint_nn : 0 ≤ ∫ ℓ in (0 : ℝ)..R, transitDensityA α β ω ℓ (X / μ) :=
      intervalIntegral.integral_nonneg hR0 fun ℓ _ ↦ transitDensityA_nonneg hα hβ hω.1 hω.2 ℓ _
    have hatom1 : 0 ≤ ω * exp (-α * (X / μ)) * heavisideStep (R - X / μ) :=
      mul_nonneg (mul_nonneg hω.1 (exp_nonneg _)) (by
        by_cases h : 0 ≤ R - X / μ
        · simp [h]
        · simp [heavisideStep_of_neg (lt_of_not_ge h)])
    have hatom2 : 0 ≤ (1 - ω) * exp (-β * (X / μ)) :=
      mul_nonneg (sub_nonneg.mpr hω.2) (exp_nonneg _)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hint_nn]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  rw [electronTotalPartialCurrent_def, intervalIntegral.integral_of_le zero_le_one]
  have hcongr : EqOn (fun μ ↦ μ * g μ * (energySpectrumMeasure α β ω S E₀ (X / μ)).real (Ici 0))
      (fun μ ↦ (1 - ω) * (μ * g μ * exp (-β * (X / μ))) +
        ω * (if X / μ ≤ R then μ * g μ * exp (-α * (X / μ)) else 0) +
        μ * g μ * ∫ ℓ in (0 : ℝ)..R, transitDensityA α β ω ℓ (X / μ)) (Ioc 0 1) := by
    intro μ hμ; dsimp only
    rw [energySpectrumMeasure_real_Ici_eq_atoms_add_integral hα hβ hω hX hμ.1 hE₀ hS hSpos,
      integral_energySpectrum_eq hE₀ hS hSpos]
    split_ifs <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (h_void_int.add h_mat_int) h_cont_int,
    intervalIntegral.integral_add h_void_int h_mat_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← electronPartialCurrent_eq_integral_mu hα hβ hE₀ hX hS hSpos hg]

/-! ### Errata witnesses -/

/-- Literal asymptotic transmission formula from the paper's displayed equation omitting the
normalization constant `C = asympNormC`. -/
def literalChargedTransAsymp (α k ω R x μ : ℝ) : ℝ := if x / μ < R then 1 else 1 / 2 *
  (erf (√α * asympUStar k ω R (x / μ)) - erf (√α * asympUMinus k ω (x / μ)) -
    asympBCoeff k ω (x / μ) / √(π * α) * (exp (-α * asympUStar k ω R (x / μ) ^ 2) -
      exp (-α * asympUMinus k ω (x / μ) ^ 2))) *
  heavisideStep (asympUStar k ω R (x / μ) - asympUMinus k ω (x / μ))
/-- Definitional unfolding of `literalChargedTransAsymp`. -/
theorem literalChargedTransAsymp_def (α k ω R x μ : ℝ) :
    literalChargedTransAsymp α k ω R x μ = if x / μ < R then 1 else 1 / 2 *
      (erf (√α * asympUStar k ω R (x / μ)) - erf (√α * asympUMinus k ω (x / μ)) -
        asympBCoeff k ω (x / μ) / √(π * α) * (exp (-α * asympUStar k ω R (x / μ) ^ 2) -
          exp (-α * asympUMinus k ω (x / μ) ^ 2))) *
      heavisideStep (asympUStar k ω R (x / μ) - asympUMinus k ω (x / μ)) := by
  unfold literalChargedTransAsymp; rfl

/-- Erratum witness for the missing normalization constant `C` in the approximate asymptotic
transmission formula: at `α = k = R = x = μ = 1` and equilibrium `ω = k / (1 + k) = 1 / 2`,
`asympNormC 1 1 (1 / 2) 1 = (erf 1)⁻¹ ≠ 1` and
`literalChargedTransAsymp 1 1 (1 / 2) 1 1 1 = (asympNormC 1 1 (1 / 2) 1)⁻¹ ≠ 1`. -/
theorem erratum_chargedTransAsymp_norm_witness :
    asympNormC 1 1 (1 / 2) 1 ≠ 1 ∧
      literalChargedTransAsymp 1 1 (1 / 2) 1 1 1 = (asympNormC 1 1 (1 / 2) 1)⁻¹ ∧
      literalChargedTransAsymp 1 1 (1 / 2) 1 1 1 ≠ 1 ∧
      chargedTransProbAsymp 1 1 (1 / 2) 1 1 1 = 1 := by
  have hb0 : asympBCoeff 1 (1 / 2) 1 = 0 := by rw [asympBCoeff_def]; norm_num
  have hu_minus : asympUMinus 1 (1 / 2) 1 = -1 := by
    rw [asympUMinus_def, hb0]; norm_num
  have hC : asympNormC 1 1 (1 / 2) 1 = (erf 1)⁻¹ := by
    rw [asympNormC_def, asympNormConst_def, hu_minus, asympUPlus_def, hb0]
    norm_num [erf_neg]; ring
  have hlit : literalChargedTransAsymp 1 1 (1 / 2) 1 1 1 = erf 1 := by
    rw [literalChargedTransAsymp_def, ite_eq_right_iff.mpr (by norm_num), div_one,
      asympUStar_def, hb0, hu_minus]
    norm_num [heavisideStep_of_nonneg, erf_neg]; ring
  exact ⟨hC ▸ inv_ne_one.mpr (erf_lt_one 1).ne, by rw [hlit, hC, inv_inv],
    hlit ▸ (erf_lt_one 1).ne,
    chargedTransProbAsymp_self one_pos one_pos (by norm_num) (div_one 1).symm⟩

/-- Literal piecewise transmission formula from the paper's piecewise display, which omits the
material-`A` Dirac atom `ω * exp (-α * R)` on the boundary `x / μ = R`. -/
def literalChargedTransPiecewise (α β ω R x μ : ℝ) : ℝ := if x / μ < R then 1 else
  (1 - ω) * exp (-β * (x / μ)) + ∫ ℓ in (0 : ℝ)..R, transitDensityA α β ω ℓ (x / μ)
/-- Definitional unfolding of `literalChargedTransPiecewise`. -/
theorem literalChargedTransPiecewise_def (α β ω R x μ : ℝ) :
    literalChargedTransPiecewise α β ω R x μ = if x / μ < R then 1 else
      (1 - ω) * exp (-β * (x / μ)) + ∫ ℓ in (0 : ℝ)..R, transitDensityA α β ω ℓ (x / μ) := by
  unfold literalChargedTransPiecewise; rfl

/-- Erratum witness for the boundary `x / μ = R` discrepancy: for `ω > 0`, the literal
piecewise formula omits the Dirac mass `ω * exp (-α * R)` and yields `< 1`, whereas
`chargedTransProb` equals `1`. -/
theorem erratum_chargedTransPiecewise_boundary_witness {α β ω R x μ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hR0 : 0 ≤ R)
    (hx : 0 ≤ x) (hμ : 0 < μ) (hEq : x / μ = R) :
    literalChargedTransPiecewise α β ω R x μ = 1 - ω * exp (-α * R) ∧
      literalChargedTransPiecewise α β ω R x μ < 1 ∧ chargedTransProb α β ω R x μ = 1 := by
  have hT1 := chargedTransProb_eq_one_of_le hα hβ ⟨hω0.le, hω1⟩ hx hμ hEq.le
  have hdec := chargedTransProb_eq_integral_of_le hα hβ ⟨hω0.le, hω1⟩ hx hμ hR0 hEq.ge
  rw [hEq, sub_self, heavisideStep_of_nonneg le_rfl, mul_one, hT1] at hdec
  have hlit : literalChargedTransPiecewise α β ω R x μ = 1 - ω * exp (-α * R) := by
    rw [literalChargedTransPiecewise_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hEq.ge), hEq]; linarith
  exact ⟨hlit, by rw [hlit]; linarith [mul_pos hω0 (exp_pos (-α * R))], hT1⟩

/-- Literal energy spectrum expression `f_A(E, s) / S(E)` from the paper's displayed
formula, evaluating `f_A` at energy `E` rather than slowing-down distance `ℓ(E)`. -/
def literalEnergySpectrum (α β ω : ℝ) (S : ℝ → ℝ) (E s : ℝ) : ℝ :=
  transitDensityA α β ω E s / S E
/-- Definitional unfolding of `literalEnergySpectrum`. -/
theorem literalEnergySpectrum_def (α β ω : ℝ) (S : ℝ → ℝ) (E s : ℝ) :
    literalEnergySpectrum α β ω S E s = transitDensityA α β ω E s / S E := by
  unfold literalEnergySpectrum; rfl

/-- Erratum witness for the energy-spectrum argument `f_A(E, s)` versus `f_A(ℓ(E), s)`:
for constant stopping power `S(E) = 2` on `[0, 2]` (`R = 1`) and `s = 1`, the literal formula
integrates to half the true transmission integral. -/
theorem erratum_energySpectrum_arg_witness :
    (∫ E in (0 : ℝ)..2, literalEnergySpectrum 1 1 (1 / 2) (fun _ ↦ 2) E 1) =
      (1 / 2 : ℝ) * (∫ ℓ in (0 : ℝ)..1, transitDensityA 1 1 (1 / 2) ℓ 1) ∧
      (∫ E in (0 : ℝ)..2, literalEnergySpectrum 1 1 (1 / 2) (fun _ ↦ 2) E 1) <
        (∫ ℓ in (0 : ℝ)..1, transitDensityA 1 1 (1 / 2) ℓ 1) ∧
      (∫ E in (0 : ℝ)..2, energySpectrum 1 1 (1 / 2) (fun _ ↦ 2) 2 E 1) =
        ∫ ℓ in (0 : ℝ)..1, transitDensityA 1 1 (1 / 2) ℓ 1 := by
  let S : ℝ → ℝ := fun _ ↦ 2; have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hR : electronRange S 2 = 1 := by rw [electronRange_def, stoppingDist_def]; simp [S]
  have hzero12 : ∫ E in (1 : ℝ)..2, transitDensityA 1 1 (1 / 2) E 1 = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun E hE ↦
      transitDensityA_of_notMem fun h ↦ absurd (hE.1.trans h.2) (lt_irrefl 1)
  have hlit : ∫ E in (0 : ℝ)..2, literalEnergySpectrum 1 1 (1 / 2) S E 1 =
      (1 / 2 : ℝ) * ∫ ℓ in (0 : ℝ)..1, transitDensityA 1 1 (1 / 2) ℓ 1 := by
    rw [show (fun E ↦ literalEnergySpectrum 1 1 (1 / 2) S E 1) =
        fun E ↦ (1 / 2 : ℝ) * transitDensityA 1 1 (1 / 2) E 1 from
      funext fun E ↦ by simp [literalEnergySpectrum_def, S, div_eq_mul_inv, mul_comm],
      intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_transitDensityA_any h0 h0 h0)
        (intervalIntegrable_transitDensityA_any h0 h0 h0), hzero12, add_zero]
  refine ⟨hlit, ?_,
    by rw [integral_energySpectrum_eq (by norm_num) continuousOn_const fun _ _ ↦ two_pos, hR]⟩
  rw [hlit, intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_transitDensityA_half h0 h0 h0]
  simp only [neg_mul, one_mul]; linarith [exp_lt_one_iff.mpr neg_one_lt_zero]

end Papers.arxiv_2412_19359
end
