module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Exact
   Non-Local Hydrodynamics Predict Rarefaction Effects", arXiv:2411.05428 (v1),
   https://arxiv.org/abs/2411.05428. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05428.Defs
public import Papers.arxiv_2411_05428.BGKSpectrum
public import Papers.arxiv_2411_05428.SteadyState
public import Papers.arxiv_2411_05428.FluxMultiplier
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Papers.arxiv_2411_05428.StressAndFlux
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Large-Channel Asymptotics, Planar Couette Flow, and Thermal Creep

This module completes the formalization of Kogelbauer and Karlin,
*Exact Non-Local Hydrodynamics Predict Rarefaction Effects* (`arXiv:2411.05428v1`,
eqs. (24)–(31)):

- `bgkShearMode_isShearMultiplier` instantiates the general distributional steady-state framework
  of `SteadyState.lean` on the BGK shear mode `bgkShearMode`.
- `bgk_kineticBC_halfSpaceFlux_equations` and `tendsto_etaBGK_excised_to_zero` instantiate the
  excised principal-value half-space flux balance (`StressAndFlux.lean`) directly on the BGK
  model (`bgkShearMode`, `bgkFluxMultiplier`), matching `etaBGKIntegrand` and converging to
  `etaBGK` as `ε → 0⁺`, `R → ∞`.
- Exact evaluation `integral_Ioi_one_sub_cos_div_sq` (`∫₀^∞ (1 - cos y) / y² dy = π / 2`) and
  formal disproof `not_integrableOn_Ioi_one_sub_cexp_div_sq` of the Lebesgue integrability of the
  complex integral in eq. (26).
- Sharp large-channel asymptotics for `etaBGK`:
  - `etaBGK_add_neg_asymptotics`: `η(L) + η(-L) = -α √(2π) (L / τ) + O(1)`,
  - `tendsto_etaBGK_sub_neg_atTop`: `η(L) - η(-L) → -(2 - α) π`,
  - `etaBGK_asymptotics` and `tendsto_etaBGK_div_atTop`: `η(L) = -α √(π/2) (L / τ) + O(1)`,
  - `not_tendsto_etaBGK_div_sqrt_two_pi`: disproof of eq. (26)'s `+√(2π) / τ` slope.
- Planar Couette flow (eqs. (24)–(27)): boundary fluxes, disproof of the literal denominator sign
  in eq. (25) (`tendsto_couetteStressLiteral_atTop`,
  `not_isBigO_couetteStressLiteral_navierStokes`), and sharp repair (`couetteStressRepaired_pos`,
  `couetteStressRepaired_asymptotics`) recovering the Navier–Stokes asymptotic eq. (27)
  `P_xz = √π (τ / L) + O(L⁻²)`.
- Thermal creep flow (eqs. (28)–(31)): `boundaryFlux_thermalCreep`, `thermalCreep_stress_eq_zero`,
  `thermalCreep_meanFlow_eq` (`ū = 3 / (4 √(2π))`, eq. (30)), `thermalCreep_steadyStateSmooth_eq`,
  `thermalCreep_flowRate_eq` (`Q_T(L) = -(3 / (2 √(2π))) (τ / L)`, eq. (31)), and
  `thermalCreep_satisfiesKineticBC` witnessing non-vacuity of `SatisfiesKineticBC`.
-/

public section

namespace Papers.arxiv_2411_05428

open scoped Real Complex FourierTransform
open MeasureTheory Set Filter Topology Asymptotics

/-! ### BGK Shear Mode Instantiation and Half-Space Flux Balance -/

/-- The BGK shear mode `bgkShearMode τ` satisfies all structural axioms of `IsShearMultiplier`
with collision frequency `ν = τ⁻¹` and critical wave number `k_crit = √(π/2) / τ`. -/
theorem bgkShearMode_isShearMultiplier {τ : ℝ} (hτ : 0 < τ) :
    IsShearMultiplier (bgkShearMode τ) τ⁻¹ (bgkCriticalWaveNumber τ) where
  hν := inv_pos.mpr hτ
  hk := bgkCriticalWaveNumber_pos hτ
  even := bgkShearMode_neg τ
  cont := continuous_bgkShearMode hτ
  nonzero := fun _ hk => (bgkShearMode_lt_zero hτ hk).ne
  ext_eq := fun _ hk => bgkShearMode_eq_neg_inv_of_ge hτ hk
  small_k := ⟨τ, hτ, bgkShearMode_isBigO_sub_quad hτ⟩

/-- Concrete non-vacuous BGK instantiation of `kineticBC_halfSpaceFlux_equations`: for every
`τ > 0` and every excised principal-value cutoff `0 < ε ≤ R`, all integrability hypotheses hold
automatically on `bgkShearMode τ` and `bgkFluxMultiplier τ`, and the truncated direct half-space
flux balance yields the `2 × 2` linear system with real coefficient
`η_{ε,R}(L) = 2 ∫_ε^R etaBGKIntegrand τ α L k dk`. -/
theorem bgk_kineticBC_halfSpaceFlux_equations
    {τ α L u_bar σ_bar ε R : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (hεR : ε ≤ R) :
    let Jp0 : ℂ := (u_bar * (√(2 * π))⁻¹ : ℝ) + ((σ_bar / (2 * π) : ℝ) : ℂ) *
      ((∫ k in (-R)..(-ε),
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (bgkShearMode τ k : ℂ)) *
          bgkFluxMultiplier τ k) +
      (∫ k in ε..R,
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (bgkShearMode τ k : ℂ)) *
          bgkFluxMultiplier τ k))
    let Jm0 : ℂ := (u_bar * (√(2 * π))⁻¹ : ℝ) + ((σ_bar / (2 * π) : ℝ) : ℂ) *
      ((∫ k in (-R)..(-ε),
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (bgkShearMode τ k : ℂ)) *
          star (bgkFluxMultiplier τ k)) +
      (∫ k in ε..R,
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (bgkShearMode τ k : ℂ)) *
          star (bgkFluxMultiplier τ k)))
    let JpL : ℂ := (u_bar * (√(2 * π))⁻¹ : ℝ) + ((σ_bar / (2 * π) : ℝ) : ℂ) *
      ((∫ k in (-R)..(-ε),
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (bgkShearMode τ k : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * bgkFluxMultiplier τ k) +
      (∫ k in ε..R,
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (bgkShearMode τ k : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * bgkFluxMultiplier τ k))
    let JmL : ℂ := (u_bar * (√(2 * π))⁻¹ : ℝ) + ((σ_bar / (2 * π) : ℝ) : ℂ) *
      ((∫ k in (-R)..(-ε),
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (bgkShearMode τ k : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * star (bgkFluxMultiplier τ k)) +
      (∫ k in ε..R,
        ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (bgkShearMode τ k : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (L : ℂ)) * star (bgkFluxMultiplier τ k)))
    let ηER : ℝ := 2 * ∫ k in ε..R, etaBGKIntegrand τ α L k
    (!![((α * (√(2 * π))⁻¹ : ℝ) : ℂ), -((ηER / (2 * π) : ℝ) : ℂ);
        ((α * (√(2 * π))⁻¹ : ℝ) : ℂ), ((ηER / (2 * π) : ℝ) : ℂ)]).mulVec
        ![(u_bar : ℂ), (σ_bar : ℂ)] =
      ![Jp0 - ((1 - α : ℝ) : ℂ) * Jm0, JmL - ((1 - α : ℝ) : ℂ) * JpL] := by
  have hcont_num : ContinuousOn
      (fun k : ℝ => Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) (uIcc ε R) :=
    (by fun_prop : Continuous fun k : ℝ =>
      Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1).continuousOn
  have hcont_lam : ContinuousOn (fun k : ℝ => (bgkShearMode τ k : ℂ)) (uIcc ε R) :=
    (Complex.continuous_ofReal.comp (continuous_bgkShearMode hτ)).continuousOn
  have hlam_ne : ∀ k ∈ uIcc ε R, (bgkShearMode τ k : ℂ) ≠ 0 := fun k hk => by
    rw [uIcc_of_le hεR] at hk
    exact_mod_cast (bgkShearMode_lt_zero hτ (lt_of_lt_of_le hε hk.1).ne').ne
  have hJ0p : IntervalIntegrable (fun k : ℝ =>
      ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (bgkShearMode τ k : ℂ)) *
        bgkFluxMultiplier τ k) volume ε R :=
    ((hcont_num.div hcont_lam hlam_ne).mul
      (continuous_bgkFluxMultiplier hτ).continuousOn).intervalIntegrable
  have hJ0m : IntervalIntegrable (fun k : ℝ =>
      ((Complex.exp (-Complex.I * (L : ℂ) * (k : ℂ)) - 1) / (bgkShearMode τ k : ℂ)) *
        star (bgkFluxMultiplier τ k)) volume ε R :=
    ((hcont_num.div hcont_lam hlam_ne).mul
      (Complex.conjCLE.continuous.comp (continuous_bgkFluxMultiplier hτ)).continuousOn
      ).intervalIntegrable
  have hmain := kineticBC_halfSpaceFlux_equations (s₀ := (√(2 * π))⁻¹) (u_bar := u_bar)
    (σ_bar := σ_bar) (α := α) hεR (bgkShearMode_neg τ) (bgkFluxMultiplier_neg τ) hJ0p hJ0m
  simpa only [etaBGKIntegrand_def] using hmain

/-- For every `τ > 0` and `R > 0`, removing the inner excision `ε → 0⁺` in the BGK principal-value
flux coefficient `2 ∫_ε^R etaBGKIntegrand τ α L k dk` converges to
`2 ∫_0^R etaBGKIntegrand τ α L k dk` (which in turn converges to `etaBGK τ α L` as `R → ∞` by
`tendsto_etaBGK_truncation`). -/
theorem tendsto_etaBGK_excised_to_zero {τ α L R : ℝ} (hτ : 0 < τ) (hR : 0 < R) :
    Tendsto (fun ε : ℝ => 2 * ∫ k in ε..R, etaBGKIntegrand τ α L k)
      (𝓝[>] 0) (𝓝 (2 * ∫ k in (0 : ℝ)..R, etaBGKIntegrand τ α L k)) := by
  set kc := bgkCriticalWaveNumber τ
  have hkc : 0 < kc := bgkCriticalWaveNumber_pos hτ
  have hsin_int : ∀ b : ℝ, 0 ≤ b →
      IntervalIntegrable (fun k : ℝ => Real.sin (L * k) / k) volume 0 b := fun b _ => by
    have hmeas : AEStronglyMeasurable (fun k : ℝ => Real.sin (L * k) / k)
        (volume.restrict (uIoc 0 b)) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
        measurable_id).aestronglyMeasurable
    refine (intervalIntegrable_const (c := |L|)).mono_fun hmeas ?_
    filter_upwards with k
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    by_cases hk0 : k = 0
    · simp [hk0]
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hk0)]
      calc |Real.sin (L * k)| ≤ |L * k| := Real.abs_sin_le_abs
        _ = |L| * |k| := abs_mul L k
  have hsub_int : IntervalIntegrable (etaBGKIntegrand τ α L) volume 0 kc := by
    have heven := integrableOn_etaBGK_even L hτ
    have hodd_rem : IntegrableOn
        (fun k : ℝ => Real.sin (L * k) *
          ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)) (Ioo 0 kc) := by
      have hrem := integrableOn_etaBGK_odd_rem hτ
      refine hrem.norm.mono'
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
          hrem.aestronglyMeasurable) ?_
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc |Real.sin (L * k)| * |(bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹|
          ≤ 1 * |(bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹| :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |(bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹| := one_mul _
    have h1 : IntegrableOn (fun k : ℝ =>
        α * ((1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) -
        (2 - α) * (Real.sin (L * k) *
          ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹)) -
        ((2 - α) / 2) * (Real.sin (L * k) / k)) (Ioc 0 kc) := by
      have ha : IntegrableOn (fun k : ℝ =>
          α * ((1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k))
          (Ioc 0 kc) := (heven.congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul α
      have hb : IntegrableOn (fun k : ℝ =>
          (2 - α) * (Real.sin (L * k) *
            ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹))) (Ioc 0 kc) :=
        (hodd_rem.congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul (2 - α)
      have hc : IntegrableOn (fun k : ℝ => ((2 - α) / 2) * (Real.sin (L * k) / k)) (Ioc 0 kc) :=
        (hsin_int kc hkc.le).1.const_mul ((2 - α) / 2)
      exact (ha.sub hb).sub hc
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hkc.le).mpr ?_
    exact h1.congr_fun (fun k _ => by rw [etaBGKIntegrand_eq]; ring) measurableSet_Ioc
  have hint_R : IntervalIntegrable (etaBGKIntegrand τ α L) volume 0 R := by
    by_cases hRle : R ≤ kc
    · exact hsub_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le hkc.le]; exact ⟨hR.le, hRle⟩))
    · push Not at hRle
      have htail : IntervalIntegrable (etaBGKIntegrand τ α L) volume kc R := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hRle.le).mpr ?_
        have h1 : IntegrableOn (fun k : ℝ => -((2 - α) / 2) * (Real.sin (L * k) / k)) (Ioc kc R) :=
          ((hsin_int R hR.le).1.mono_set (Ioc_subset_Ioc_left hkc.le)).const_mul _
        exact h1.congr_fun (fun k hk => (etaBGKIntegrand_of_ge hτ hk.1.le).symm) measurableSet_Ioc
      exact hsub_int.trans htail
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint_R right_mem_uIcc
  have hc := (hcont 0 left_mem_uIcc).tendsto.neg
  have hc' : Tendsto (fun ε : ℝ => -(∫ k in R..ε, etaBGKIntegrand τ α L k)) (𝓝[>] 0)
      (𝓝 (-(∫ k in R..(0 : ℝ), etaBGKIntegrand τ α L k))) := by
    refine hc.mono_left ?_
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    rw [uIcc_of_le hR.le]
    exact ⟨hε.1.le, hε.2.le⟩
  rw [← intervalIntegral.integral_symm R 0] at hc'
  have ht := hc'.congr fun ε => (intervalIntegral.integral_symm R ε).symm
  exact ht.const_mul 2

/-! ### The Integral `∫₀^∞ (1 - cos y) / y² dy = π / 2` and Eq. (26) Divergence -/

private theorem one_sub_cos_le_half_sq (y : ℝ) : 1 - Real.cos y ≤ y ^ 2 / 2 := by
  have h1 : 1 - Real.cos y = 2 * (Real.sin (y / 2)) ^ 2 := by
    have hcos := Real.cos_two_mul' (y / 2)
    rw [show 2 * (y / 2) = y by ring] at hcos
    have hsc := Real.sin_sq_add_cos_sq (y / 2)
    nlinarith
  rw [h1]
  have hsin := Real.abs_sin_le_abs (x := y / 2)
  have hsq : (Real.sin (y / 2)) ^ 2 ≤ (y / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (y / 2)), sq_abs (y / 2), abs_nonneg (Real.sin (y / 2))]
  linarith

/-- Integrability of `(1 - cos y) / y²` on `(0, ∞)`. -/
theorem integrableOn_Ioi_one_sub_cos_div_sq :
    IntegrableOn (fun y : ℝ => (1 - Real.cos y) / y ^ 2) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun y : ℝ => (1 - Real.cos y) / y ^ 2)
        (volume.restrict (Ioc 0 1)) :=
      ((continuous_const.sub Real.continuous_cos).measurable.div
        (measurable_id.pow_const 2)).aestronglyMeasurable
    refine (integrableOn_const (C := (1 / 2 : ℝ)) (by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one y))
      (sq_nonneg y)), div_le_iff₀ (sq_pos_of_pos hy0)]
    linarith [one_sub_cos_le_half_sq y]
  · have hinv : IntegrableOn (fun y : ℝ => (2 : ℝ) * y ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 2
    have hmeas : AEStronglyMeasurable (fun y : ℝ => (1 - Real.cos y) / y ^ 2)
        (volume.restrict (Ioi 1)) :=
      ((continuous_const.sub Real.continuous_cos).measurable.div
        (measurable_id.pow_const 2)).aestronglyMeasurable
    refine hinv.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := lt_trans zero_lt_one hy
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one y))
      (sq_nonneg y))]
    have hrpow : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = (-(2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]
    rw [hrpow, div_eq_mul_inv]
    have hle : 1 - Real.cos y ≤ 2 := by linarith [Real.neg_one_le_cos y]
    exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (sq_nonneg y))

/-- Exact evaluation `∫₀^∞ (1 - cos y) / y² dy = π / 2`. -/
theorem integral_Ioi_one_sub_cos_div_sq :
    ∫ y in Ioi (0 : ℝ), (1 - Real.cos y) / y ^ 2 = π / 2 := by
  have hR_eq : ∀ R : ℝ, 0 < R →
      ∫ y in (0 : ℝ)..R, (1 - Real.cos y) / y ^ 2 =
        (∫ y in (0 : ℝ)..R, Real.sin y / y) - (1 - Real.cos R) / R := by
    intro R hR
    have hcos_int : IntervalIntegrable (fun y : ℝ => (1 - Real.cos y) / y ^ 2) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
        (integrableOn_Ioi_one_sub_cos_div_sq.mono_set Ioc_subset_Ioi_self)
    have hsin_int : IntervalIntegrable (fun y : ℝ => Real.sin y / y) volume 0 R := by
      have hmeas : AEStronglyMeasurable (fun y : ℝ => Real.sin y / y)
          (volume.restrict (uIoc 0 R)) :=
        (Real.continuous_sin.measurable.div measurable_id).aestronglyMeasurable
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one]
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [abs_div, div_le_one (abs_pos.mpr hy0)]
        exact Real.abs_sin_le_abs
    have hibp : ∀ ε : ℝ, 0 < ε → ε ≤ R →
        (∫ y in ε..R, (1 - Real.cos y) / y ^ 2) - (∫ y in ε..R, Real.sin y / y) =
          -(1 - Real.cos R) / R + (1 - Real.cos ε) / ε := by
      intro ε hε hεR
      have hsub : (∫ y in ε..R, (1 - Real.cos y) / y ^ 2) - (∫ y in ε..R, Real.sin y / y) =
          ∫ y in ε..R, ((1 - Real.cos y) / y ^ 2 - Real.sin y / y) :=
        (intervalIntegral.integral_sub
          (hcos_int.mono_set (uIcc_subset_uIcc (by simp [hε.le, hεR, hR.le]) (by simp)))
          (hsin_int.mono_set (uIcc_subset_uIcc (by simp [hε.le, hεR, hR.le]) (by simp)))).symm
      rw [hsub]
      have hderiv : ∀ y ∈ uIcc ε R,
          HasDerivAt (fun t : ℝ => -((1 - Real.cos t) / t))
            ((1 - Real.cos y) / y ^ 2 - Real.sin y / y) y := by
        intro y hy
        have hy_pos : 0 < y := by
          rw [uIcc_of_le hεR] at hy; exact lt_of_lt_of_le hε hy.1
        have h1 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin y) y := by
          have := (hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)
          convert this using 1
          ring
        have h2 := (h1.div (hasDerivAt_id y) hy_pos.ne').neg
        convert h2 using 1
        · ext t; simp
        · simp only [id_eq]; field_simp [hy_pos.ne']; ring
      have hdiff_int : IntervalIntegrable
          (fun y : ℝ => (1 - Real.cos y) / y ^ 2 - Real.sin y / y) volume ε R :=
        (hcos_int.mono_set (uIcc_subset_uIcc (by simp [hε.le, hεR, hR.le]) (by simp))).sub
          (hsin_int.mono_set (uIcc_subset_uIcc (by simp [hε.le, hεR, hR.le]) (by simp)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hdiff_int
      rw [hftc]; ring
    have hlim_lhs : Tendsto (fun ε : ℝ =>
        (∫ y in ε..R, (1 - Real.cos y) / y ^ 2) - (∫ y in ε..R, Real.sin y / y))
        (𝓝[>] 0)
        (𝓝 ((∫ y in (0 : ℝ)..R, (1 - Real.cos y) / y ^ 2) -
          (∫ y in (0 : ℝ)..R, Real.sin y / y))) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hcos_int right_mem_uIcc
      have h2 := intervalIntegral.continuousOn_primitive_interval' hsin_int right_mem_uIcc
      have ht1 : Tendsto (fun ε : ℝ => ∫ y in ε..R, (1 - Real.cos y) / y ^ 2) (𝓝[>] 0)
          (𝓝 (∫ y in (0 : ℝ)..R, (1 - Real.cos y) / y ^ 2)) := by
        have hc := (h1 0 left_mem_uIcc).tendsto.neg
        have hc' : Tendsto (fun ε : ℝ => -(∫ x in R..ε, (1 - Real.cos x) / x ^ 2)) (𝓝[>] 0)
            (𝓝 (-(∫ x in R..(0 : ℝ), (1 - Real.cos x) / x ^ 2))) := by
          refine hc.mono_left ?_
          rw [nhdsWithin_le_iff]
          filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
          rw [uIcc_of_le hR.le]
          exact ⟨hε.1.le, hε.2.le⟩
        rw [← intervalIntegral.integral_symm R 0] at hc'
        exact hc'.congr fun ε => (intervalIntegral.integral_symm R ε).symm
      have ht2 : Tendsto (fun ε : ℝ => ∫ y in ε..R, Real.sin y / y) (𝓝[>] 0)
          (𝓝 (∫ y in (0 : ℝ)..R, Real.sin y / y)) := by
        have hc := (h2 0 left_mem_uIcc).tendsto.neg
        have hc' : Tendsto (fun ε : ℝ => -(∫ x in R..ε, Real.sin x / x)) (𝓝[>] 0)
            (𝓝 (-(∫ x in R..(0 : ℝ), Real.sin x / x))) := by
          refine hc.mono_left ?_
          rw [nhdsWithin_le_iff]
          filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
          rw [uIcc_of_le hR.le]
          exact ⟨hε.1.le, hε.2.le⟩
        rw [← intervalIntegral.integral_symm R 0] at hc'
        exact hc'.congr fun ε => (intervalIntegral.integral_symm R ε).symm
      exact ht1.sub ht2
    have hlim_rhs : Tendsto (fun ε : ℝ => -(1 - Real.cos R) / R + (1 - Real.cos ε) / ε)
        (𝓝[>] 0) (𝓝 (-(1 - Real.cos R) / R)) := by
      have hzero : Tendsto (fun ε : ℝ => (1 - Real.cos ε) / ε) (𝓝[>] 0) (𝓝 0) := by
        have hhalf : Tendsto (fun ε : ℝ => ε / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun ε : ℝ => ε / 2) := continuous_id.div_const 2
          have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa using ht
        refine squeeze_zero_norm' ?_ hhalf
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one ε)) hε.le),
          div_le_iff₀ hε]
        linarith [one_sub_cos_le_half_sq ε]
      simpa using (tendsto_const_nhds (x := -(1 - Real.cos R) / R)).add hzero
    have hev : (fun ε : ℝ =>
        (∫ y in ε..R, (1 - Real.cos y) / y ^ 2) - (∫ y in ε..R, Real.sin y / y)) =ᶠ[𝓝[>] 0]
        fun ε : ℝ => -(1 - Real.cos R) / R + (1 - Real.cos ε) / ε := by
      filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
      exact hibp ε hε.1 hε.2.le
    have heq := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev.symm)
    rw [neg_div] at heq
    linarith
  have h1 : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R, (1 - Real.cos y) / y ^ 2) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), (1 - Real.cos y) / y ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi 0 integrableOn_Ioi_one_sub_cos_div_sq tendsto_id
  have h2 : Tendsto (fun R : ℝ => (∫ y in (0 : ℝ)..R, Real.sin y / y) - (1 - Real.cos R) / R)
      atTop (𝓝 (π / 2)) := by
    have hsin : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R, Real.sin y / y) atTop (𝓝 (π / 2)) := by
      simpa using TauCeti.Contour.tendsto_integral_sin_mul_div_atTop zero_lt_one
    have hrem : Tendsto (fun R : ℝ => (1 - Real.cos R) / R) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one R)) hR.le),
        div_eq_mul_inv]
      have hle : 1 - Real.cos R ≤ 2 := by linarith [Real.neg_one_le_cos R]
      exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hR.le)
    simpa using hsin.sub hrem
  have hev : (fun R : ℝ => ∫ y in (0 : ℝ)..R, (1 - Real.cos y) / y ^ 2) =ᶠ[atTop]
      fun R : ℝ => (∫ y in (0 : ℝ)..R, Real.sin y / y) - (1 - Real.cos R) / R := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact hR_eq R hR
  exact tendsto_nhds_unique h1 (h2.congr' hev.symm)

/-- Real part of the complex integral in eq. (26) evaluates to `π / 2`. -/
theorem integral_Ioi_re_one_sub_cexp_div_sq :
    ∫ y in Ioi (0 : ℝ),
        ((1 - Complex.exp (-Complex.I * (y : ℂ))) / ((y : ℂ) ^ 2)).re = π / 2 := by
  have hcongr : ∀ y : ℝ,
      ((1 - Complex.exp (-Complex.I * (y : ℂ))) / ((y : ℂ) ^ 2)).re =
        (1 - Real.cos y) / y ^ 2 := fun y => by
    have hexp : Complex.exp (-Complex.I * (y : ℂ)) =
        (Real.cos y : ℂ) - (Real.sin y : ℂ) * Complex.I := by
      rw [show -Complex.I * (y : ℂ) = (((-y : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp, show (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi fun y _ => hcongr y]
  exact integral_Ioi_one_sub_cos_div_sq

/-- Counterexample to eq. (26) (main.tex line 276): the complex integrand `(1 - e^{-i y}) / y²`
is not Lebesgue integrable on `(0, ∞)` because its imaginary part `(sin y) / y²` behaves like
`1 / y` near `0⁺`. -/
theorem not_integrableOn_Ioi_one_sub_cexp_div_sq :
    ¬ IntegrableOn
        (fun y : ℝ => (1 - Complex.exp (-Complex.I * (y : ℂ))) / ((y : ℂ) ^ 2)) (Ioi 0) := by
  intro hint
  have him_oi : IntegrableOn
      (fun y : ℝ => ((1 - Complex.exp (-Complex.I * (y : ℂ))) / ((y : ℂ) ^ 2)).im)
      (Ioi 0) :=
    Complex.imCLM.integrable_comp hint
  have him : IntegrableOn
      (fun y : ℝ => ((1 - Complex.exp (-Complex.I * (y : ℂ))) / ((y : ℂ) ^ 2)).im)
      (Ioc 0 1) :=
    him_oi.mono_set Ioc_subset_Ioi_self
  have him_eq : ∀ y : ℝ,
      ((1 - Complex.exp (-Complex.I * (y : ℂ))) / ((y : ℂ) ^ 2)).im =
        Real.sin y / y ^ 2 := fun y => by
    have hexp : Complex.exp (-Complex.I * (y : ℂ)) =
        (Real.cos y : ℂ) - (Real.sin y : ℂ) * Complex.I := by
      rw [show -Complex.I * (y : ℂ) = (((-y : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp, show (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    simp only [Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one,
      zero_sub, add_zero, neg_neg]
  have hsin_int : IntegrableOn (fun y : ℝ => Real.sin y / y ^ 2) (Ioc 0 1) :=
    him.congr_fun (fun y _ => him_eq y) measurableSet_Ioc
  have hsin_lb : ∀ y ∈ Ioc (0 : ℝ) 1, y / 2 ≤ Real.sin y := by
    intro y hy
    have h1 : y < π / 3 := by linarith [hy.2, Real.pi_gt_three]
    have hmvt := exists_hasDerivAt_eq_slope Real.sin Real.cos hy.1
      Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
    rcases hmvt with ⟨c, ⟨hc0, hcy⟩, hslope⟩
    rw [Real.sin_zero, sub_zero, sub_zero, eq_div_iff hy.1.ne'] at hslope
    have hc_le : c ≤ π / 3 := le_of_lt (lt_trans hcy h1)
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos c := by
      have hanti := Real.strictAntiOn_cos.antitoneOn
      have hle := hanti ⟨hc0.le, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hc_le
      simpa [Real.cos_pi_div_three] using hle
    nlinarith [hy.1]
  have hinv_int : IntegrableOn (fun y : ℝ => (2 : ℝ)⁻¹ * y⁻¹) (Ioc 0 1) := by
    have hmeas : AEStronglyMeasurable (fun y : ℝ => (2 : ℝ)⁻¹ * y⁻¹)
        (volume.restrict (Ioc 0 1)) :=
      (measurable_const.mul measurable_id.inv).aestronglyMeasurable
    refine hsin_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hlb := hsin_lb y hy
    have hle : (2 : ℝ)⁻¹ * y⁻¹ ≤ Real.sin y / y ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hy0)]
      have hsimp : (2 : ℝ)⁻¹ * y⁻¹ * y ^ 2 = y / 2 := by field_simp [hy0.ne']
      linarith
    exact hle
  have hinv_bare : IntervalIntegrable (fun y : ℝ => y⁻¹) volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
    have h2 : IntegrableOn (fun y : ℝ => (2 : ℝ) * ((2 : ℝ)⁻¹ * y⁻¹)) (Ioc 0 1) :=
      hinv_int.const_mul 2
    refine h2.congr_fun (fun y _ => by ring) measurableSet_Ioc
  have hnot := intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)
  rw [hnot] at hinv_bare
  rcases hinv_bare with h01 | hnotmem
  · norm_num at h01
  · exact hnotmem (by simp)

/-! ### Large-Channel Asymptotics of `etaBGK` (`L → ∞`) -/

/-- Integrability of the small-wavenumber remainder
`Re ŝ(k) / λ̂(k) + (√(2π) τ k²)⁻¹` on `(0, k_crit)`. -/
private theorem integrableOn_etaBGK_even_rem {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun k : ℝ =>
      (bgkFluxMultiplier τ k).re / bgkShearMode τ k + (√(2 * π) * τ * k ^ 2)⁻¹)
      (Ioo 0 (bgkCriticalWaveNumber τ)) := by
  set kc := bgkCriticalWaveNumber τ
  have hkc : 0 < kc := bgkCriticalWaveNumber_pos hτ
  rcases Asymptotics.isBigO_iff.mp (bgkShearMode_isBigO_sub_quad hτ) with ⟨C₁₀, hC₁₀⟩
  rcases Metric.eventually_nhds_iff.mp hC₁₀ with ⟨r₁, hr₁, hball₁⟩
  rcases Asymptotics.isBigO_iff.mp (bgkFluxMultiplier_re_isBigO_sub hτ) with ⟨C₂₀, hC₂₀⟩
  rcases Metric.eventually_nhds_iff.mp hC₂₀ with ⟨r₂, hr₂, hball₂⟩
  set C₁ := max C₁₀ 0
  set C₂ := max C₂₀ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  set δ := min (min r₁ r₂) (min (kc / 2) (√(τ / (2 * (C₁ + 1)))))
  have hδ : 0 < δ := lt_min (lt_min hr₁ hr₂) (lt_min (half_pos hkc) (by positivity))
  have hcont_re : Continuous (fun k : ℝ => (bgkFluxMultiplier τ k).re) :=
    Complex.continuous_re.comp (continuous_bgkFluxMultiplier hτ)
  have hcont_tail : ContinuousOn (fun k : ℝ =>
      (bgkFluxMultiplier τ k).re / bgkShearMode τ k + (√(2 * π) * τ * k ^ 2)⁻¹) (Icc δ kc) := by
    refine ContinuousOn.add
      (hcont_re.continuousOn.div (continuous_bgkShearMode hτ).continuousOn fun k hk =>
        (bgkShearMode_lt_zero hτ (lt_of_lt_of_le hδ hk.1).ne').ne)
      ((continuousOn_const.mul (continuousOn_id.pow 2)).inv₀ fun k hk => by
        have hk0 : 0 < k := lt_of_lt_of_le hδ hk.1
        exact (mul_pos (mul_pos (by positivity) hτ) (sq_pos_of_pos hk0)).ne')
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_tail with ⟨M₂, hM₂⟩
  have hmeas : AEStronglyMeasurable (fun k : ℝ =>
      (bgkFluxMultiplier τ k).re / bgkShearMode τ k + (√(2 * π) * τ * k ^ 2)⁻¹)
      (volume.restrict (Ioo 0 kc)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.add
      (hcont_re.continuousOn.div (continuous_bgkShearMode hτ).continuousOn fun k hk =>
        (bgkShearMode_lt_zero hτ hk.1.ne').ne)
      ((continuousOn_const.mul (continuousOn_id.pow 2)).inv₀ fun k hk => by
        have hk0 : 0 < k := hk.1
        exact (mul_pos (mul_pos (by positivity) hτ) (sq_pos_of_pos hk0)).ne')
  set M₁ : ℝ := 2 * (τ * C₂ + (√(2 * π))⁻¹ * C₁) / τ ^ 2
  refine (integrableOn_const (C := max M₁ (max M₂ 0)) (by simp)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
  rw [Real.norm_eq_abs]
  by_cases hlt : k < δ
  · have hk0 : 0 < k := hk.1
    have hdist1 : dist k 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hk0]
      exact lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_left _ _))
    have hdist2 : dist k 0 < r₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hk0]
      exact lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_right _ _))
    have hlam_rem : |bgkShearMode τ k + τ * k ^ 2| ≤ C₁ * k ^ 4 := by
      have h := hball₁ hdist1
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ k ^ 4)] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hre_rem : |(bgkFluxMultiplier τ k).re - (√(2 * π))⁻¹| ≤ C₂ * k ^ 2 := by
      have h := hball₂ hdist2
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg k)] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg k))
    have hk_sq : k ^ 2 ≤ τ / (2 * (C₁ + 1)) := by
      have hk_le : k ≤ √(τ / (2 * (C₁ + 1))) :=
        le_trans hlt.le (le_trans (min_le_right _ _) (min_le_right _ _))
      calc k ^ 2 ≤ (√(τ / (2 * (C₁ + 1)))) ^ 2 := by nlinarith
        _ = τ / (2 * (C₁ + 1)) := Real.sq_sqrt (by positivity)
    have hlam_lb : (τ / 2) * k ^ 2 ≤ |bgkShearMode τ k| := by
      have h1 : C₁ * k ^ 2 ≤ τ / 2 := by
        have hpos : (0 : ℝ) < 2 * (C₁ + 1) := by positivity
        have hmul : C₁ * (τ / (2 * (C₁ + 1))) ≤ τ / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
        exact le_trans (mul_le_mul_of_nonneg_left hk_sq hC₁) hmul
      have h2 : C₁ * k ^ 4 ≤ (τ / 2) * k ^ 2 := by
        have : C₁ * k ^ 4 = (C₁ * k ^ 2) * k ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg k)
      have htri : τ * k ^ 2 - |bgkShearMode τ k| ≤ |bgkShearMode τ k + τ * k ^ 2| := by
        have := abs_sub_abs_le_abs_sub (τ * k ^ 2) (-bgkShearMode τ k)
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ τ * k ^ 2), abs_neg,
          show τ * k ^ 2 - -bgkShearMode τ k = bgkShearMode τ k + τ * k ^ 2 by ring] at this
        exact this
      linarith
    have hlam_ne : bgkShearMode τ k ≠ 0 := (bgkShearMode_lt_zero hτ hk0.ne').ne
    have hpi : (√(2 * π) : ℝ) ≠ 0 := by positivity
    have hident : (bgkFluxMultiplier τ k).re / bgkShearMode τ k + (√(2 * π) * τ * k ^ 2)⁻¹ =
        (τ * k ^ 2 * ((bgkFluxMultiplier τ k).re - (√(2 * π))⁻¹) +
          (√(2 * π))⁻¹ * (bgkShearMode τ k + τ * k ^ 2)) / (τ * k ^ 2 * bgkShearMode τ k) := by
      field_simp [hlam_ne, hτ.ne', hk0.ne', hpi]
      ring
    rw [hident, abs_div, abs_mul, abs_of_pos (by positivity : 0 < τ * k ^ 2)]
    have hnum : |τ * k ^ 2 * ((bgkFluxMultiplier τ k).re - (√(2 * π))⁻¹) +
        (√(2 * π))⁻¹ * (bgkShearMode τ k + τ * k ^ 2)| ≤
        (τ * C₂ + (√(2 * π))⁻¹ * C₁) * k ^ 4 := by
      calc |τ * k ^ 2 * ((bgkFluxMultiplier τ k).re - (√(2 * π))⁻¹) +
            (√(2 * π))⁻¹ * (bgkShearMode τ k + τ * k ^ 2)|
          ≤ |τ * k ^ 2 * ((bgkFluxMultiplier τ k).re - (√(2 * π))⁻¹)| +
            |(√(2 * π))⁻¹ * (bgkShearMode τ k + τ * k ^ 2)| := abs_add_le _ _
        _ = τ * k ^ 2 * |(bgkFluxMultiplier τ k).re - (√(2 * π))⁻¹| +
            (√(2 * π))⁻¹ * |bgkShearMode τ k + τ * k ^ 2| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hτ, abs_of_nonneg (sq_nonneg k),
              abs_of_pos (by positivity : (0 : ℝ) < (√(2 * π))⁻¹)]
        _ ≤ τ * k ^ 2 * (C₂ * k ^ 2) + (√(2 * π))⁻¹ * (C₁ * k ^ 4) :=
            add_le_add (mul_le_mul_of_nonneg_left hre_rem (by positivity))
              (mul_le_mul_of_nonneg_left hlam_rem (by positivity))
        _ = (τ * C₂ + (√(2 * π))⁻¹ * C₁) * k ^ 4 := by ring
    have hden_pos : 0 < τ * k ^ 2 * ((τ / 2) * k ^ 2) := by
      have := sq_pos_of_pos hk0; positivity
    have hden_le : τ * k ^ 2 * ((τ / 2) * k ^ 2) ≤ τ * k ^ 2 * |bgkShearMode τ k| :=
      mul_le_mul_of_nonneg_left hlam_lb (by positivity)
    have hq : |τ * k ^ 2 * ((bgkFluxMultiplier τ k).re - (√(2 * π))⁻¹) +
        (√(2 * π))⁻¹ * (bgkShearMode τ k + τ * k ^ 2)| / (τ * k ^ 2 * |bgkShearMode τ k|) ≤ M₁ := by
      calc _ ≤ ((τ * C₂ + (√(2 * π))⁻¹ * C₁) * k ^ 4) / (τ * k ^ 2 * ((τ / 2) * k ^ 2)) :=
            div_le_div₀ (by positivity) hnum hden_pos hden_le
        _ = M₁ := by simp only [M₁]; field_simp [hτ.ne', hk0.ne']
    exact le_trans hq (le_max_left _ _)
  · push Not at hlt
    have hb := hM₂ k ⟨hlt, hk.2.le⟩
    rw [Real.norm_eq_abs] at hb
    exact le_trans hb (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Sharp large-channel asymptotic of the even part `η(L) + η(-L)`:
`η(L) + η(-L) = -α √(2π) (L / τ) + O(1)` as `L → ∞`. -/
theorem etaBGK_add_neg_asymptotics {τ α : ℝ} (hτ : 0 < τ) :
    (fun L : ℝ => etaBGK τ α L + etaBGK τ α (-L) + α * √(2 * π) * (L / τ))
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  set kc := bgkCriticalWaveNumber τ
  have hkc : 0 < kc := bgkCriticalWaveNumber_pos hτ
  set g : ℝ → ℝ := fun k =>
    (bgkFluxMultiplier τ k).re / bgkShearMode τ k + (√(2 * π) * τ * k ^ 2)⁻¹
  have hg_int : IntegrableOn g (Ioo 0 kc) := integrableOn_etaBGK_even_rem hτ
  set C_g : ℝ := ∫ k in Ioo (0 : ℝ) kc, |g k|
  have hC_g : 0 ≤ C_g := integral_nonneg fun _ => abs_nonneg _
  rw [Asymptotics.isBigO_iff]
  refine ⟨8 * |α| / (√(2 * π) * τ * kc) + 8 * |α| * C_g, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [Real.norm_eq_abs, norm_one, mul_one, etaBGK_add_neg]
  have hmain_int : IntegrableOn (fun k : ℝ => (1 - Real.cos (L * k)) / k ^ 2) (Ioo 0 kc) := by
    have hmeas : AEStronglyMeasurable (fun k : ℝ => (1 - Real.cos (L * k)) / k ^ 2)
        (volume.restrict (Ioo 0 kc)) :=
      ((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).measurable.div
        (measurable_id.pow_const 2)).aestronglyMeasurable
    refine (integrableOn_const (C := L ^ 2 / 2) (by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
      (sq_nonneg k)), div_le_iff₀ (sq_pos_of_pos hk.1)]
    have := one_sub_cos_le_half_sq (L * k)
    linarith [show (L * k) ^ 2 / 2 = L ^ 2 / 2 * k ^ 2 by ring]
  have hrem_int : IntegrableOn (fun k : ℝ => (1 - Real.cos (L * k)) * g k) (Ioo 0 kc) := by
    refine (hg_int.norm.const_mul 2).mono'
      (((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable).mul
        hg_int.aestronglyMeasurable) ?_
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hcos : |1 - Real.cos (L * k)| ≤ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      linarith [Real.neg_one_le_cos (L * k)]
    exact mul_le_mul_of_nonneg_right hcos (abs_nonneg _)
  have hdecomp : ∫ k in Ioo (0 : ℝ) kc,
      (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k =
      -(√(2 * π) * τ)⁻¹ * (∫ k in Ioo (0 : ℝ) kc, (1 - Real.cos (L * k)) / k ^ 2) +
        ∫ k in Ioo (0 : ℝ) kc, (1 - Real.cos (L * k)) * g k := by
    rw [← integral_const_mul, ← integral_add (hmain_int.const_mul _) hrem_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun k _ => ?_
    simp only [g]; ring
  have hchange : ∫ k in Ioo (0 : ℝ) kc, (1 - Real.cos (L * k)) / k ^ 2 =
      L * ∫ y in Ioo (0 : ℝ) (L * kc), (1 - Real.cos y) / y ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun y : ℝ => (1 - Real.cos y) / y ^ 2) (a := (0 : ℝ)) (b := kc) hL.ne'
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [intervalIntegral.integral_of_le hkc.le,
      intervalIntegral.integral_of_le (mul_pos hL hkc).le,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm] at hcomp
    have hcongr : ∫ k in Ioo (0 : ℝ) kc, (1 - Real.cos (L * k)) / (L * k) ^ 2 =
        (L ^ 2)⁻¹ * ∫ k in Ioo (0 : ℝ) kc, (1 - Real.cos (L * k)) / k ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun k _ => by ring
    rw [hcongr] at hcomp
    have hL2 : L ^ 2 ≠ 0 := (sq_pos_of_pos hL).ne'
    have := congr_arg (· * L ^ 2) hcomp
    field_simp [hL.ne', hL2] at this ⊢
    linarith
  have htail_split : ∫ y in Ioo (0 : ℝ) (L * kc), (1 - Real.cos y) / y ^ 2 =
      π / 2 - ∫ y in Ici (L * kc), (1 - Real.cos y) / y ^ 2 := by
    have hunion : Ioo (0 : ℝ) (L * kc) ∪ Ici (L * kc) = Ioi 0 :=
      Ioo_union_Ici_eq_Ioi (mul_pos hL hkc)
    have hdisj : Disjoint (Ioo (0 : ℝ) (L * kc)) (Ici (L * kc)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h1.2 h2
    have hadd := setIntegral_union hdisj measurableSet_Ici
      (integrableOn_Ioi_one_sub_cos_div_sq.mono_set Ioo_subset_Ioi_self)
      (integrableOn_Ioi_one_sub_cos_div_sq.mono_set
        (Ici_subset_Ioi.mpr (mul_pos hL hkc)))
    rw [hunion, integral_Ioi_one_sub_cos_div_sq] at hadd
    linarith
  have htail_le : |∫ y in Ici (L * kc), (1 - Real.cos y) / y ^ 2| ≤ 2 / (L * kc) := by
    have ha : 0 < L * kc := mul_pos hL hkc
    have hnonneg : 0 ≤ ∫ y in Ici (L * kc), (1 - Real.cos y) / y ^ 2 :=
      setIntegral_nonneg measurableSet_Ici fun y _ =>
        div_nonneg (sub_nonneg.mpr (Real.cos_le_one y)) (sq_nonneg y)
    rw [abs_of_nonneg hnonneg]
    have hinv_int : IntegrableOn (fun y : ℝ => (2 : ℝ) * y ^ (-2 : ℝ)) (Ioi (L * kc)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).const_mul 2
    have hinv_val : ∫ y in Ioi (L * kc), (2 : ℝ) * y ^ (-2 : ℝ) = 2 / (L * kc) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
      have : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
      field_simp [ha.ne']
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, ← hinv_val]
    refine setIntegral_mono_on
      (integrableOn_Ioi_one_sub_cos_div_sq.mono_set (Ioi_subset_Ioi ha.le))
      hinv_int measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := lt_trans ha hy
    have hrpow : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = (-(2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]
    rw [hrpow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos y])
      (inv_nonneg.mpr (sq_nonneg y))
  have hrem_le : |∫ k in Ioo (0 : ℝ) kc, (1 - Real.cos (L * k)) * g k| ≤ 2 * C_g := by
    have hle := MeasureTheory.norm_integral_le_of_norm_le
      (f := fun k => (1 - Real.cos (L * k)) * g k) (hg_int.norm.const_mul 2)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun k _ => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hcos : |1 - Real.cos (L * k)| ≤ 2 := by
          rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
          linarith [Real.neg_one_le_cos (L * k)]
        exact mul_le_mul_of_nonneg_right hcos (abs_nonneg _))
    rw [Real.norm_eq_abs, integral_const_mul] at hle
    simpa [C_g, Real.norm_eq_abs] using hle
  have hpi_cancel : -(4 * α * (√(2 * π) * τ)⁻¹ * (L * (π / 2))) + α * √(2 * π) * (L / τ) = 0 := by
    have hsqrt_pos : 0 < √(2 * π) := by positivity
    have hsq : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    field_simp [hsqrt_pos.ne', hτ.ne']
    rw [hsq]; ring
  have halg : (4 * α * ∫ k in Ioo (0 : ℝ) kc,
        (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) +
      α * √(2 * π) * (L / τ) =
      4 * α * (√(2 * π) * τ)⁻¹ * (L * ∫ y in Ici (L * kc), (1 - Real.cos y) / y ^ 2) +
      4 * α * ∫ k in Ioo (0 : ℝ) kc, (1 - Real.cos (L * k)) * g k := by
    rw [hdecomp, hchange, htail_split]
    linear_combination hpi_cancel
  change |(4 * α * ∫ k in Ioo (0 : ℝ) kc,
        (1 - Real.cos (L * k)) * (bgkFluxMultiplier τ k).re / bgkShearMode τ k) +
      α * √(2 * π) * (L / τ)| ≤ _
  rw [halg]
  calc |4 * α * (√(2 * π) * τ)⁻¹ * (L * ∫ y in Ici (L * kc), (1 - Real.cos y) / y ^ 2) +
        4 * α * ∫ k in Ioo (0 : ℝ) kc, (1 - Real.cos (L * k)) * g k|
      ≤ |4 * α * (√(2 * π) * τ)⁻¹ * (L * ∫ y in Ici (L * kc), (1 - Real.cos y) / y ^ 2)| +
        |4 * α * ∫ k in Ioo (0 : ℝ) kc, (1 - Real.cos (L * k)) * g k| := abs_add_le _ _
    _ = 4 * |α| * (√(2 * π) * τ)⁻¹ * (L * |∫ y in Ici (L * kc), (1 - Real.cos y) / y ^ 2|) +
        4 * |α| * |∫ k in Ioo (0 : ℝ) kc, (1 - Real.cos (L * k)) * g k| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by positivity : (0 : ℝ) < (√(2 * π) * τ)⁻¹), abs_of_pos hL]
    _ ≤ 4 * |α| * (√(2 * π) * τ)⁻¹ * (L * (2 / (L * kc))) + 4 * |α| * (2 * C_g) := by
        gcongr
    _ = 8 * |α| / (√(2 * π) * τ * kc) + 8 * |α| * C_g := by
        have hsqrt_pos : 0 < √(2 * π) := by positivity
        field_simp [hL.ne', hkc.ne', hτ.ne', hsqrt_pos.ne']
        ring

/-- Riemann–Lebesgue decay of the sine integral of an integrable function on `(0, b)`. -/
private theorem tendsto_integral_Ioo_sin_mul_atTop {b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioo 0 b)) :
    Tendsto (fun L : ℝ => ∫ k in Ioo (0 : ℝ) b, Real.sin (L * k) * h k) atTop (𝓝 0) := by
  let f : ℝ → ℂ := (Ioo 0 b).indicator (fun k => (h k : ℂ))
  have hrl := Real.tendsto_integral_exp_smul_cocompact f
  have hscale : Tendsto (fun L : ℝ => L / (2 * π)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2 * π)).mono_right atTop_le_cocompact
  have hcomp : Tendsto (fun L : ℝ => -(∫ k : ℝ, Real.fourierChar (-(k * (L / (2 * π)))) • f k).im)
      atTop (𝓝 0) := by
    simpa using (Complex.continuous_im.continuousAt.tendsto.comp (hrl.comp hscale)).neg
  refine hcomp.congr fun L => ?_
  have hf_int : Integrable (fun k : ℝ => Real.fourierChar (-(k * (L / (2 * π)))) • f k) := by
    have hfc : IntegrableOn (fun k : ℝ => (h k : ℂ)) (Ioo 0 b) :=
      Complex.ofRealCLM.integrable_comp hh
    have hfi : Integrable f := hfc.integrable_indicator measurableSet_Ioo
    refine hfi.norm.mono' ?_ ?_
    · have hcont : Continuous (fun k : ℝ => (Real.fourierChar (-(k * (L / (2 * π)))) : ℂ)) :=
        Continuous.comp (by fun_prop) (by fun_prop)
      exact (hcont.aestronglyMeasurable.mul hfi.aestronglyMeasurable)
    · filter_upwards with k
      change ‖(Real.fourierChar (-(k * (L / (2 * π)))) : ℂ) * f k‖ ≤ ‖f k‖
      rw [norm_mul, Circle.norm_coe, one_mul]
  have him_comm := Complex.imCLM.integral_comp_comm hf_int
  simp only [Complex.imCLM_apply] at him_comm
  rw [← him_comm, ← integral_neg]
  have hpt : (fun k : ℝ => -(Real.fourierChar (-(k * (L / (2 * π)))) • f k).im) =
      (Ioo 0 b).indicator (fun k : ℝ => Real.sin (L * k) * h k) := by
    ext k
    by_cases hk : k ∈ Ioo (0 : ℝ) b
    · simp only [Set.indicator_of_mem hk, f]
      change -((Real.fourierChar (-(k * (L / (2 * π)))) : ℂ) * (h k : ℂ)).im =
        Real.sin (L * k) * h k
      rw [Real.fourierChar_apply,
        show (2 * π * -(k * (L / (2 * π))) : ℝ) = -(L * k) by field_simp [Real.pi_pos.ne'],
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
        Complex.add_im, zero_add, mul_zero, Complex.ofReal_neg, Complex.neg_re,
        Complex.neg_im, neg_zero, add_zero, neg_mul, neg_neg]
    · simp [Set.indicator_of_notMem hk, f]
  rw [hpt, integral_indicator measurableSet_Ioo]

/-- Exact large-channel limit of the odd part: `η(L) - η(-L) → -(2 - α) π` as `L → ∞`. -/
theorem tendsto_etaBGK_sub_neg_atTop {τ α : ℝ} (hτ : 0 < τ) :
    Tendsto (fun L : ℝ => etaBGK τ α L - etaBGK τ α (-L)) atTop (𝓝 (-(2 - α) * π)) := by
  have hrl := tendsto_integral_Ioo_sin_mul_atTop (integrableOn_etaBGK_odd_rem hτ)
  have hlim : Tendsto (fun L : ℝ => -(2 - α) * π -
      4 * (2 - α) * ∫ k in Ioo (0 : ℝ) (bgkCriticalWaveNumber τ),
        Real.sin (L * k) * ((bgkFluxMultiplier τ k).im / bgkShearMode τ k - (2 * k)⁻¹))
      atTop (𝓝 (-(2 - α) * π)) := by
    simpa using (tendsto_const_nhds (x := -(2 - α) * π)).sub (hrl.const_mul (4 * (2 - α)))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [etaBGK_sub_neg, Real.sign_of_pos hL, mul_one]

/-- Sharp large-channel asymptotic of `η(L)`:
`η(L) = -α √(π / 2) (L / τ) + O(1)` as `L → ∞` (repairing eq. (26), main.tex line 277). -/
theorem etaBGK_asymptotics {τ α : ℝ} (hτ : 0 < τ) :
    (fun L : ℝ => etaBGK τ α L + α * √(π / 2) * (L / τ)) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  have heven := etaBGK_add_neg_asymptotics (α := α) hτ
  have hodd : (fun L : ℝ => etaBGK τ α L - etaBGK τ α (-L)) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    have ht := tendsto_etaBGK_sub_neg_atTop (α := α) hτ
    rw [Asymptotics.isBigO_iff]
    refine ⟨|-(2 - α) * π| + 1, ?_⟩
    have hev := Metric.tendsto_nhds.mp ht 1 zero_lt_one
    filter_upwards [hev] with L hL
    rw [Real.dist_eq] at hL
    rw [Real.norm_eq_abs, norm_one, mul_one]
    have htri := abs_sub_abs_le_abs_sub (etaBGK τ α L - etaBGK τ α (-L)) (-(2 - α) * π)
    linarith
  have hsum := (heven.add hodd).const_mul_left (2⁻¹ : ℝ)
  refine hsum.congr' (Eventually.of_forall fun L => ?_) (Eventually.of_forall fun _ => rfl)
  have hsqrt : √(2 * π) / 2 = √(π / 2) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2pos : (√2 : ℝ) ≠ 0 := by positivity
    field_simp [h2pos]; nlinarith [h2]
  have hmul : α * √(2 * π) * (L / τ) / 2 = α * √(π / 2) * (L / τ) := by
    rw [← hsqrt]; ring
  linarith

/-- Limiting linear slope `η(L) / L → -α √(π / 2) / τ` as `L → ∞`. -/
theorem tendsto_etaBGK_div_atTop {τ α : ℝ} (hτ : 0 < τ) :
    Tendsto (fun L : ℝ => etaBGK τ α L / L) atTop (𝓝 (-α * √(π / 2) / τ)) := by
  rcases Asymptotics.isBigO_iff.mp (etaBGK_asymptotics (α := α) hτ) with ⟨C, hC⟩
  have hdiff : Tendsto (fun L : ℝ => (etaBGK τ α L + α * √(π / 2) * (L / τ)) / L) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (max C 0))
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with L hL hLpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hLpos, div_eq_mul_inv]
    rw [Real.norm_eq_abs, norm_one, mul_one] at hL
    exact mul_le_mul_of_nonneg_right (le_trans hL (le_max_left _ _)) (inv_nonneg.mpr hLpos.le)
  have hlim : Tendsto (fun L : ℝ =>
      (etaBGK τ α L + α * √(π / 2) * (L / τ)) / L - α * √(π / 2) / τ)
      atTop (𝓝 (-α * √(π / 2) / τ)) := by
    simpa [zero_sub, neg_div] using hdiff.sub_const (α * √(π / 2) / τ)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  field_simp [hL.ne', hτ.ne']; ring

/-- Counterexample to the leading coefficient in eq. (26) (main.tex line 277): for all `τ > 0`
and `α ≥ 0`, `η(L) / L` does not tend to `+√(2π) / τ` as `L → ∞`. -/
theorem not_tendsto_etaBGK_div_sqrt_two_pi {τ α : ℝ} (hτ : 0 < τ) (hα : 0 ≤ α) :
    ¬ Tendsto (fun L : ℝ => etaBGK τ α L / L) atTop (𝓝 (√(2 * π) / τ)) := by
  intro h
  have heq := tendsto_nhds_unique (tendsto_etaBGK_div_atTop (α := α) hτ) h
  have hle : -α * √(π / 2) / τ ≤ 0 := by
    have : 0 ≤ α * √(π / 2) / τ := by positivity
    linarith [show -α * √(π / 2) / τ = -(α * √(π / 2) / τ) by ring]
  have hpos : 0 < √(2 * π) / τ := by positivity
  linarith

/-! ### Planar Couette Flow (Eqs. (24)–(27)) -/

/-- Left-wall boundary flux for planar Couette flow: `σ₀(α) = α / √(2π)`. -/
theorem boundaryFlux_couette0 (α : ℝ) : boundaryFlux couettePhi0 α = α / √(2 * π) := by
  rw [boundaryFlux_def]
  have heq : (fun v : ℝ => v * maxwellian v * couettePhi0 v α) =
      fun v => α * (v * maxwellian v) := by
    ext v; rw [couettePhi0_def]; ring
  rw [heq, integral_const_mul, integral_Ioi_mul_maxwellian, div_eq_mul_inv]

/-- Right-wall boundary flux for planar Couette flow: `σ_L(α) = -α / √(2π)`. -/
theorem boundaryFlux_couetteL (α : ℝ) : boundaryFlux couettePhiL α = -(α / √(2 * π)) := by
  rw [boundaryFlux_def]
  have heq : (fun v : ℝ => v * maxwellian v * couettePhiL v α) =
      fun v => (-α) * (v * maxwellian v) := by
    ext v; rw [couettePhiL_def]; ring
  rw [heq, integral_const_mul, integral_Ioi_mul_maxwellian]
  ring

/-- Literal normalized stress expression of eq. (25) (main.tex line 263), with minus sign
`η(L) - η(-L)` in the denominator. -/
noncomputable def couetteStressLiteral (τ α L : ℝ) : ℝ :=
  (2 * π * α) / (√2 * (etaBGK τ α L - etaBGK τ α (-L)))

theorem couetteStressLiteral_def (τ α L : ℝ) :
    couetteStressLiteral τ α L =
      (2 * π * α) / (√2 * (etaBGK τ α L - etaBGK τ α (-L))) := by rfl

/-- Repaired normalized Couette stress using the sum denominator `-(η(L) + η(-L))` matching
`stressSol` in eq. (17) (main.tex line 217). -/
noncomputable def couetteStressRepaired (τ α L : ℝ) : ℝ :=
  -(2 * π * α) / (√2 * (etaBGK τ α L + etaBGK τ α (-L)))

theorem couetteStressRepaired_def (τ α L : ℝ) :
    couetteStressRepaired τ α L =
      -(2 * π * α) / (√2 * (etaBGK τ α L + etaBGK τ α (-L))) := by rfl

/-- The repaired normalized Couette stress is proportional to `stressSol` from eq. (17)
evaluated on the Couette boundary fluxes `σ₀ = α / √(2π)`, `σ_L = -α / √(2π)`. -/
theorem couetteStressRepaired_eq_stressSol (τ α L : ℝ) :
    couetteStressRepaired τ α L =
      -(π * √π) * stressSol (etaBGK τ α L) (etaBGK τ α (-L))
        (boundaryFlux couettePhi0 α) (boundaryFlux couettePhiL α) := by
  rw [couetteStressRepaired_def, stressSol_def, boundaryFlux_couette0, boundaryFlux_couetteL,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), add_comm (etaBGK τ α (-L)) (etaBGK τ α L)]
  have hpi : (√π : ℝ) ≠ 0 := by positivity
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  by_cases hη : etaBGK τ α L + etaBGK τ α (-L) = 0
  · simp [hη]
  · field_simp [hpi, h2, hη]; ring

/-- Counterexample to eq. (25) vs. eq. (27): the literal expression `couetteStressLiteral`
converges to the nonzero constant `-√2 α / (2 - α)` as `L → ∞`. -/
theorem tendsto_couetteStressLiteral_atTop {τ α : ℝ} (hτ : 0 < τ) (hα : α < 2) :
    Tendsto (couetteStressLiteral τ α) atTop (𝓝 (-(√2 * α / (2 - α)))) := by
  have hden : Tendsto (fun L : ℝ => √2 * (etaBGK τ α L - etaBGK τ α (-L))) atTop
      (𝓝 (√2 * (-(2 - α) * π))) :=
    (tendsto_etaBGK_sub_neg_atTop (α := α) hτ).const_mul √2
  have hne : √2 * (-(2 - α) * π) ≠ 0 := by
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have hα' : (2 - α : ℝ) ≠ 0 := sub_ne_zero.mpr hα.ne'
    exact mul_ne_zero h2 (mul_ne_zero (neg_ne_zero.mpr hα') Real.pi_pos.ne')
  have hlim : Tendsto (fun L : ℝ => (2 * π * α) / (√2 * (etaBGK τ α L - etaBGK τ α (-L))))
      atTop (𝓝 (2 * π * α / (√2 * (-(2 - α) * π)))) :=
    (tendsto_const_nhds (x := 2 * π * α)).div hden hne
  have htarget : 2 * π * α / (√2 * (-(2 - α) * π)) = -(√2 * α / (2 - α)) := by
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hα' : (2 - α : ℝ) ≠ 0 := sub_ne_zero.mpr hα.ne'
    field_simp [h2, hα', Real.pi_pos.ne']
    nlinarith [h2sq]
  rw [htarget] at hlim
  exact hlim.congr fun L => (couetteStressLiteral_def τ α L).symm

/-- Counterexample to eq. (25) vs. eq. (27): for every `τ > 0` and `0 < α < 2` (in particular
all `0 < α ≤ 1`), the literal eq. (25) stress fails to satisfy the Navier–Stokes asymptotic eq. (27)
`P_xz = √π (τ / L) + O(L⁻²)` as `L → ∞`. -/
theorem not_isBigO_couetteStressLiteral_navierStokes {τ α : ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α) (hα2 : α < 2) :
    ¬ ((fun L : ℝ => couetteStressLiteral τ α L - √π * (τ / L))
        =O[atTop] (fun L : ℝ => (L ^ 2)⁻¹)) := by
  intro hO
  have hzero_inv2 : Tendsto (fun L : ℝ => (L ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hdiff_zero : Tendsto (fun L : ℝ => couetteStressLiteral τ α L - √π * (τ / L)) atTop (𝓝 0) :=
    hO.trans_tendsto hzero_inv2
  have hns_zero : Tendsto (fun L : ℝ => √π * (τ / L)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => τ * L⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul τ
    simpa [div_eq_mul_inv] using h1.const_mul √π
  have hlim0 : Tendsto (couetteStressLiteral τ α) atTop (𝓝 0) := by
    simpa using hdiff_zero.add hns_zero
  have heq := tendsto_nhds_unique (tendsto_couetteStressLiteral_atTop hτ hα2) hlim0
  have hpos : 0 < √2 * α / (2 - α) := div_pos (mul_pos (by positivity) hα0) (sub_pos.mpr hα2)
  linarith

/-- Strict positivity of the repaired planar Couette stress for all `τ > 0`, `α > 0`, `L ≠ 0`. -/
theorem couetteStressRepaired_pos {τ α L : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hL : L ≠ 0) :
    0 < couetteStressRepaired τ α L := by
  rw [couetteStressRepaired_def]
  have hneg : etaBGK τ α L + etaBGK τ α (-L) < 0 := etaBGK_add_neg_lt_zero hτ hα hL
  have hden : √2 * (etaBGK τ α L + etaBGK τ α (-L)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hneg
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity : 0 < 2 * π * α)) hden

/-- Sharp Navier–Stokes continuum asymptotic of the repaired planar Couette stress (eq. (27),
main.tex line 282): `P_xz(L) = √π (τ / L) + O(L⁻²)` as `L → ∞`, independent of `α > 0`. -/
theorem couetteStressRepaired_asymptotics {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    (fun L : ℝ => couetteStressRepaired τ α L - √π * knudsenNumber τ L)
      =O[atTop] (fun L : ℝ => (L ^ 2)⁻¹) := by
  rcases Asymptotics.isBigO_iff.mp (etaBGK_add_neg_asymptotics (α := α) hτ) with ⟨C₀, hC₀⟩
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  set A : ℝ := α * √(2 * π) / τ
  have hA : 0 < A := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * π * α * C / (√2 * A ^ 2), ?_⟩
  filter_upwards [hC₀, eventually_gt_atTop (max 0 (2 * C / A))] with L hR hL_big
  have hL : 0 < L := lt_of_le_of_lt (le_max_left _ _) hL_big
  have hL_ge : 2 * C / A < L := lt_of_le_of_lt (le_max_right _ _) hL_big
  set S : ℝ := etaBGK τ α L + etaBGK τ α (-L)
  set R : ℝ := S + A * L
  have hR_le : |R| ≤ C := by
    rw [Real.norm_eq_abs, norm_one, mul_one] at hR
    have hReq : R = etaBGK τ α L + etaBGK τ α (-L) + α * √(2 * π) * (L / τ) := by
      simp only [R, S, A]; ring
    rw [hReq]
    exact le_trans hR (le_max_left _ _)
  have hS_neg : S < 0 := etaBGK_add_neg_lt_zero hτ hα hL.ne'
  have hS_abs : (A / 2) * L ≤ |S| := by
    have h1 : C < (A / 2) * L := by
      have := (div_lt_iff₀ hA).mp hL_ge
      linarith
    rw [abs_of_neg hS_neg]
    have hR_ge : -C ≤ R := neg_le_of_abs_le hR_le
    have hSeq : -S = A * L - R := by simp only [R]; ring
    linarith [le_abs_self R]
  have hident : couetteStressRepaired τ α L - √π * knudsenNumber τ L =
      -(2 * π * α * R) / (√2 * S * (A * L)) := by
    rw [couetteStressRepaired_def, knudsenNumber_def]
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have hpi : (√π : ℝ) ≠ 0 := by positivity
    have h2pi : √2 * √(2 * π) = 2 * √π := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc √2 * (√2 * √π) = (√2 * √2) * √π := by ring
        _ = 2 * √π := by rw [h2sq]
    have hAL_eq : √2 * (A * L) = 2 * α * √π * L / τ := by
      simp only [A]
      calc √2 * (α * √(2 * π) / τ * L)
          = α * (√2 * √(2 * π)) * L / τ := by ring
        _ = 2 * α * √π * L / τ := by rw [h2pi]; ring
    have hns : √π * (τ / L) = (2 * π * α) / (√2 * (A * L)) := by
      rw [hAL_eq]
      have hpisq : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
      field_simp [hL.ne', hτ.ne', hα.ne', hpi]
      rw [hpisq]
    rw [hns]
    have hS_ne : S ≠ 0 := hS_neg.ne
    have hAL_ne : A * L ≠ 0 := (mul_pos hA hL).ne'
    change -(2 * π * α) / (√2 * S) - 2 * π * α / (√2 * (A * L)) =
      -(2 * π * α * (S + A * L)) / (√2 * S * (A * L))
    field_simp [h2, hS_ne, hAL_ne]
    ring
  rw [hident, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (L ^ 2)⁻¹),
    abs_div, abs_neg]
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
    abs_of_pos hα, abs_of_pos (by positivity : (0 : ℝ) < √2), abs_of_pos hA, abs_of_pos hL]
  have hden_pos : 0 < √2 * ((A / 2) * L) * (A * L) := by positivity
  have hden_le : √2 * ((A / 2) * L) * (A * L) ≤ √2 * |S| * (A * L) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_abs (by positivity)) (by positivity)
  calc 2 * π * α * |R| / (√2 * |S| * (A * L))
      ≤ (2 * π * α * C) / (√2 * ((A / 2) * L) * (A * L)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hR_le (by positivity))
          hden_pos hden_le
    _ = 4 * π * α * C / (√2 * A ^ 2) * (L ^ 2)⁻¹ := by
        have h2 : (√2 : ℝ) ≠ 0 := by positivity
        field_simp [h2, hA.ne', hL.ne']
        ring

/-! ### Thermal Creep Flow (Eqs. (28)–(31)) -/

/-- Exact boundary flux for thermal creep flow (eqs. (28) and (30), main.tex lines 287, 295):
`σ₀(α) = σ_L(α) = 3 α / (4 √(2π))`. -/
theorem boundaryFlux_thermalCreep (α : ℝ) :
    boundaryFlux thermalCreepPhi α = 3 * α / (4 * √(2 * π)) := by
  rw [boundaryFlux_def]
  have h1 : IntegrableOn (fun v : ℝ => v ^ 3 * maxwellian v) (Ioi 0) :=
    integrableOn_Ioi_pow_mul_maxwellian 3
  have h2 : IntegrableOn (fun v : ℝ => v * maxwellian v) (Ioi 0) := by
    simpa [pow_one] using integrableOn_Ioi_pow_mul_maxwellian 1
  have hcongr : (fun v : ℝ => v * maxwellian v * thermalCreepPhi v α) =
      fun v => (α / 2) * (v ^ 3 * maxwellian v - (1 / 2) * (v * maxwellian v)) := by
    ext v; rw [thermalCreepPhi_def]; ring
  rw [hcongr, integral_const_mul, integral_sub h1 (h2.const_mul _), integral_const_mul,
    integral_Ioi_cube_mul_maxwellian, integral_Ioi_mul_maxwellian]
  have hpi : (√(2 * π) : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

/-- Vanishing constant stress `σ̄ = 0` for thermal creep flow (main.tex line 293). -/
theorem thermalCreep_stress_eq_zero (τ α L : ℝ) :
    stressSol (etaBGK τ α L) (etaBGK τ α (-L))
      (boundaryFlux thermalCreepPhi α) (boundaryFlux thermalCreepPhi α) = 0 := by
  simp [stressSol_def]

/-- Exact mean flow `ū = 3 / (4 √(2π))` for thermal creep flow (eq. (30), main.tex line 295). -/
theorem thermalCreep_meanFlow_eq {τ α L : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hL : L ≠ 0) :
    meanFlowSol α (etaBGK τ α L) (etaBGK τ α (-L))
      (boundaryFlux thermalCreepPhi α) (boundaryFlux thermalCreepPhi α) = 3 / (4 * √(2 * π)) := by
  rw [meanFlowSol_def, boundaryFlux_thermalCreep]
  have hη : etaBGK τ α (-L) + etaBGK τ α L ≠ 0 := etaBGK_add_neg_ne_zero hτ hα hL
  have hpi : (√(2 * π) : ℝ) ≠ 0 := by positivity
  field_simp [hα.ne', hη, hpi]

/-- The steady-state smooth velocity field for thermal creep flow is identically constant and
equal to `3 / (4 √(2π))`. -/
theorem thermalCreep_steadyStateSmooth_eq {τ α L : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hL : L ≠ 0)
    (x : ℝ) :
    steadyStateSmooth (bgkShearMode τ) τ⁻¹ (bgkCriticalWaveNumber τ) L
      (meanFlowSol α (etaBGK τ α L) (etaBGK τ α (-L))
        (boundaryFlux thermalCreepPhi α) (boundaryFlux thermalCreepPhi α))
      (stressSol (etaBGK τ α L) (etaBGK τ α (-L))
        (boundaryFlux thermalCreepPhi α) (boundaryFlux thermalCreepPhi α)) x =
      3 / (4 * √(2 * π)) := by
  rw [thermalCreep_stress_eq_zero, steadyStateSmooth_of_sigma_zero,
    thermalCreep_meanFlow_eq hτ hα hL]

/-- Exact normalized thermal creep flow rate (eq. (31), main.tex line 299):
`Q_T(L) = -(3 / (2 √(2π))) (τ / L) = -(3 / (2 √(2π))) Kn`. -/
theorem thermalCreep_flowRate_eq {τ α L : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hL : L ≠ 0) :
    thermalCreepFlowRate τ L
      (steadyStateSmooth (bgkShearMode τ) τ⁻¹ (bgkCriticalWaveNumber τ) L
        (meanFlowSol α (etaBGK τ α L) (etaBGK τ α (-L))
          (boundaryFlux thermalCreepPhi α) (boundaryFlux thermalCreepPhi α))
        (stressSol (etaBGK τ α L) (etaBGK τ α (-L))
          (boundaryFlux thermalCreepPhi α) (boundaryFlux thermalCreepPhi α))) =
      -(3 / (2 * √(2 * π))) * knudsenNumber τ L := by
  rw [thermalCreepFlowRate_def, knudsenNumber_def]
  have hcongr : ∫ x in (0 : ℝ)..L,
      steadyStateSmooth (bgkShearMode τ) τ⁻¹ (bgkCriticalWaveNumber τ) L
        (meanFlowSol α (etaBGK τ α L) (etaBGK τ α (-L))
          (boundaryFlux thermalCreepPhi α) (boundaryFlux thermalCreepPhi α))
        (stressSol (etaBGK τ α L) (etaBGK τ α (-L))
          (boundaryFlux thermalCreepPhi α) (boundaryFlux thermalCreepPhi α)) x =
      ∫ _ in (0 : ℝ)..L, (3 / (4 * √(2 * π))) :=
    intervalIntegral.integral_congr fun x _ => thermalCreep_steadyStateSmooth_eq hτ hα hL x
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : (√(2 * π) : ℝ) ≠ 0 := by positivity
  field_simp [hL, hpi]
  norm_num

/-- Non-vacuity witness wiring Maxwell's kinetic boundary conditions `SatisfiesKineticBC` (eq. (5))
to `SatisfiesKineticBC.halfSpaceFlux_balance` and `boundaryFlux_thermalCreep` (eqs. (14), (28),
(30)): the even quadratic distribution `f(x, v) = (v² - 1/2) / 2` satisfies eq. (5) for every
channel width `L` and accommodation `α`, with half-space flux balance equal to
`3 α / (4 √(2π))` at both walls. -/
theorem thermalCreep_satisfiesKineticBC (L α : ℝ) :
    let f : ℝ → ℝ → ℂ := fun _ v => (((v ^ 2 - 1 / 2) / 2 : ℝ) : ℂ)
    SatisfiesKineticBC L α thermalCreepPhi thermalCreepPhi f ∧
      ((∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f 0 v) -
          ((1 - α : ℝ) : ℂ) * (∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f 0 (-v)) =
        ((3 * α / (4 * √(2 * π)) : ℝ) : ℂ)) ∧
      ((∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f L (-v)) -
          ((1 - α : ℝ) : ℂ) * (∫ v in Ioi (0 : ℝ), ((v * maxwellian v : ℝ) : ℂ) * f L v) =
        ((3 * α / (4 * √(2 * π)) : ℝ) : ℂ)) := by
  intro f
  have hbc : SatisfiesKineticBC L α thermalCreepPhi thermalCreepPhi f := by
    rw [satisfiesKineticBC_iff]
    refine ⟨fun v _ => ?_, fun v _ => ?_⟩
    · simp only [f, thermalCreepPhi_def]; push_cast; ring
    · simp only [f, thermalCreepPhi_def]; push_cast; ring
  have hint_r : IntegrableOn (fun v : ℝ => v * maxwellian v * ((v ^ 2 - 1 / 2) / 2)) (Ioi 0) := by
    have h1 : IntegrableOn (fun v : ℝ => v ^ 3 * maxwellian v) (Ioi 0) :=
      integrableOn_Ioi_pow_mul_maxwellian 3
    have h2 : IntegrableOn (fun v : ℝ => v * maxwellian v) (Ioi 0) := by
      simpa [pow_one] using integrableOn_Ioi_pow_mul_maxwellian 1
    have hsub : IntegrableOn (fun v : ℝ => (2⁻¹ : ℝ) * (v ^ 3 * maxwellian v -
        (1 / 2) * (v * maxwellian v))) (Ioi 0) :=
      (h1.sub (h2.const_mul _)).const_mul _
    exact hsub.congr_fun (fun v _ => by ring) measurableSet_Ioi
  have hint_c : IntegrableOn (fun v : ℝ => ((v * maxwellian v : ℝ) : ℂ) * f 0 v) (Ioi 0) := by
    have h : IntegrableOn
        (fun v : ℝ => Complex.ofRealCLM (v * maxwellian v * ((v ^ 2 - 1 / 2) / 2))) (Ioi 0) :=
      Complex.ofRealCLM.integrable_comp hint_r
    exact h.congr_fun (fun v _ => by simp only [Complex.ofRealCLM_apply, f]; push_cast; ring)
      measurableSet_Ioi
  have hint_neg : IntegrableOn (fun v : ℝ => ((v * maxwellian v : ℝ) : ℂ) * f 0 (-v)) (Ioi 0) :=
    hint_c.congr_fun (fun v _ => by simp only [f, neg_sq]) measurableSet_Ioi
  have hbal := hbc.halfSpaceFlux_balance hint_c hint_neg hint_c hint_neg
  rw [boundaryFlux_thermalCreep] at hbal
  exact ⟨hbc, hbal⟩

end Papers.arxiv_2411_05428
