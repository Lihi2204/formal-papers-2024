module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sauvik Sen, "Quantum tunneling driven by
   quintessence and the role of GUP", arXiv:2408.15711 (v1), https://arxiv.org/abs/2408.15711,
   DOI: https://doi.org/10.1007/s10714-025-03440-y. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15711.Defs
public import PaperLib.Analysis.Contour.SimplePoleArc

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_15711.MasslessTunneling
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Massive Particle Quantum Tunneling in Quintessence and GUP Spacetimes

Formalization of the massive WKB quantum tunneling radial integrals `I_1` and `I_2`, imaginary
actions, and tunneling probabilities for:
1. General equality of the simple-pole residues of `massiveI1Integrand`, `massiveI2Integrand`, and
   `(fC)⁻¹` at any simple root `z₀` of `fC`.
2. Kiselev Schwarzschild black holes with quintessence equation of state `w = -1 / 3`.
3. Generalized Uncertainty Principle (GUP) deformed Schwarzschild black holes.
4. Kiselev Schwarzschild black holes with `w = -2 / 3`, including the `α ≤ 1 / (8 M)` bound,
   exact denominator quadratic equation and discriminant (`massiveTwoThirds_denom_discriminant_eq`),
   contour limits `I_1 = I_2` on both horizon branches, small-`α` limits, and standard-Lean-axiom
   Case-2 refutations of the claimed `w = -2 / 3` discriminant, integrals, imaginary action,
   probability, and small-`α` asymptotics.

All declarations live strictly inside `namespace Papers.arxiv_2408_15711` and are verified
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_15711

open Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### General Simple-Pole Residue Equality for `I₁`, `I₂`, and `fC⁻¹` -/

section SimpleRoot

private lemma tendsto_slope_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ}
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) :
    Tendsto (fun z ↦ fC z / (z - z₀)) (𝓝[≠] z₀) (𝓝 (deriv fC z₀)) := by
  have hslope : Tendsto (slope fC z₀) (𝓝[≠] z₀) (𝓝 (deriv fC z₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  rw [slope_def_field, hf0, sub_zero]

private lemma eventually_ne_zero_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ}
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀, fC z ≠ 0 := by
  have hne := (tendsto_slope_of_simpleRoot hf0 hf_diff).eventually_ne hf_deriv
  filter_upwards [hne, self_mem_nhdsWithin] with z hsz _ hf_eq
  rw [hf_eq, zero_div] at hsz
  exact hsz rfl

private lemma tendsto_sub_mul_inv_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ}
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0) :
    Tendsto (fun z ↦ (z - z₀) * (fC z)⁻¹) (𝓝[≠] z₀) (𝓝 (deriv fC z₀)⁻¹) := by
  refine ((tendsto_slope_of_simpleRoot hf0 hf_diff).inv₀ hf_deriv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  rw [inv_div, div_eq_mul_inv]

private lemma tendsto_sub_mul_massiveI1_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ} (m Ω' : ℝ)
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0) :
    Tendsto (fun z ↦ (z - z₀) * massiveI1Integrand fC m Ω' z)
      (𝓝[≠] z₀) (𝓝 (deriv fC z₀)⁻¹) := by
  let c : ℂ := ((m ^ 2 / (2 * Ω' ^ 2) : ℝ) : ℂ)
  have hf_lim : Tendsto fC (𝓝[≠] z₀) (𝓝 0) := by
    simpa [hf0] using hf_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto (fun z ↦ (1 - c * fC z)⁻¹) (𝓝[≠] z₀) (𝓝 1) := by
    have h1 : Tendsto (fun z ↦ 1 - c * fC z) (𝓝[≠] z₀) (𝓝 (1 - c * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hf_lim)
    simpa using h1.inv₀ (by norm_num)
  have hmul := (tendsto_sub_mul_inv_of_simpleRoot hf0 hf_diff hf_deriv).mul hden_lim
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  simp only [massiveI1Integrand_def, c, one_div, mul_inv]
  ring

private lemma tendsto_sub_mul_massiveI2_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ}
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0) :
    Tendsto (fun z ↦ (z - z₀) * massiveI2Integrand fC z)
      (𝓝[≠] z₀) (𝓝 (deriv fC z₀)⁻¹) := by
  have hf_lim : Tendsto fC (𝓝[≠] z₀) (𝓝 0) := by
    simpa [hf0] using hf_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnum_lim : Tendsto (fun z ↦ 1 - (1 / 2 : ℂ) * fC z) (𝓝[≠] z₀) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hf_lim)
  have hmul := hnum_lim.mul (tendsto_sub_mul_inv_of_simpleRoot hf0 hf_diff hf_deriv)
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  simp only [massiveI2Integrand_def, div_eq_mul_inv]
  ring

/-- At any simple root `z₀` of `fC`, `(fC)⁻¹` is meromorphic at `z₀`. -/
theorem meromorphicAt_inv_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ}
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0)
    (hf_an : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ fC z) :
    MeromorphicAt (fun z ↦ (fC z)⁻¹) z₀ := by
  have hne := eventually_ne_zero_of_simpleRoot hf0 hf_diff hf_deriv
  have hd : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ (fun w ↦ (fC w)⁻¹) z := by
    filter_upwards [hf_an, hne] with z hza hzne
    exact hza.differentiableAt.inv hzne
  exact TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd
    (tendsto_sub_mul_inv_of_simpleRoot hf0 hf_diff hf_deriv)

/-- At any simple root `z₀` of `fC`, `massiveI1Integrand fC m Ω'` is meromorphic at `z₀`. -/
theorem meromorphicAt_massiveI1_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ} (m Ω' : ℝ)
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0)
    (_hΩ' : Ω' ≠ 0) (hf_an : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ fC z) :
    MeromorphicAt (massiveI1Integrand fC m Ω') z₀ := by
  let c : ℂ := ((m ^ 2 / (2 * Ω' ^ 2) : ℝ) : ℂ)
  have hfun : massiveI1Integrand fC m Ω' = fun w ↦ (fC w * (1 - c * fC w))⁻¹ := by
    ext w; rw [massiveI1Integrand_def, one_div]
  rw [hfun]
  have hne := eventually_ne_zero_of_simpleRoot hf0 hf_diff hf_deriv
  have hf_lim : Tendsto fC (𝓝[≠] z₀) (𝓝 0) := by
    simpa [hf0] using hf_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto (fun z ↦ 1 - c * fC z) (𝓝[≠] z₀) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hf_lim)
  have hne2 : ∀ᶠ z in 𝓝[≠] z₀, 1 - c * fC z ≠ 0 := hden_lim.eventually_ne one_ne_zero
  have hd : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ (fun w ↦ (fC w * (1 - c * fC w))⁻¹) z := by
    filter_upwards [hf_an, hne, hne2] with z hza hz1 hz2
    have hdz := hza.differentiableAt
    exact (hdz.mul ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul hdz))).inv (mul_ne_zero hz1 hz2)
  have ht : Tendsto (fun z ↦ (z - z₀) * (fC z * (1 - c * fC z))⁻¹)
      (𝓝[≠] z₀) (𝓝 (deriv fC z₀)⁻¹) := by
    simpa only [hfun] using tendsto_sub_mul_massiveI1_of_simpleRoot m Ω' hf0 hf_diff hf_deriv
  exact TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd ht

/-- At any simple root `z₀` of `fC`, `massiveI1Integrand fC m Ω'` has at worst a simple pole. -/
theorem neg_one_le_meromorphicOrderAt_massiveI1_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ} (m Ω' : ℝ)
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (massiveI1Integrand fC m Ω') z₀ :=
  TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
    (tendsto_sub_mul_massiveI1_of_simpleRoot m Ω' hf0 hf_diff hf_deriv)

/-- At any simple root `z₀` of `fC`, `massiveI2Integrand fC` is meromorphic at `z₀`. -/
theorem meromorphicAt_massiveI2_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ}
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0)
    (hf_an : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ fC z) :
    MeromorphicAt (massiveI2Integrand fC) z₀ := by
  have hfun : massiveI2Integrand fC = fun w ↦ (1 - (1 / 2 : ℂ) * fC w) / fC w := by
    ext w; rw [massiveI2Integrand_def]
  rw [hfun]
  have hne := eventually_ne_zero_of_simpleRoot hf0 hf_diff hf_deriv
  have hd : ∀ᶠ z in 𝓝[≠] z₀,
      DifferentiableAt ℂ (fun w ↦ (1 - (1 / 2 : ℂ) * fC w) / fC w) z := by
    filter_upwards [hf_an, hne] with z hza hzne
    have hdz := hza.differentiableAt
    exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul hdz)).div hdz hzne
  have ht : Tendsto (fun z ↦ (z - z₀) * ((1 - (1 / 2 : ℂ) * fC z) / fC z))
      (𝓝[≠] z₀) (𝓝 (deriv fC z₀)⁻¹) := by
    simpa only [hfun] using tendsto_sub_mul_massiveI2_of_simpleRoot hf0 hf_diff hf_deriv
  exact TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd ht

/-- At any simple root `z₀` of `fC`, `massiveI2Integrand fC` has at worst a simple pole. -/
theorem neg_one_le_meromorphicOrderAt_massiveI2_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ}
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (massiveI2Integrand fC) z₀ :=
  TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
    (tendsto_sub_mul_massiveI2_of_simpleRoot hf0 hf_diff hf_deriv)

/-- Residue of `massiveI1Integrand fC m Ω'` at any simple root `z₀` of `fC`. -/
theorem residue_massiveI1_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ} (m Ω' : ℝ)
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0)
    (hΩ' : Ω' ≠ 0) (hf_an : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ fC z) :
    TauCeti.Contour.residue (massiveI1Integrand fC m Ω') z₀ = (deriv fC z₀)⁻¹ :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_massiveI1_of_simpleRoot m Ω' hf0 hf_diff hf_deriv hΩ' hf_an)
    (tendsto_sub_mul_massiveI1_of_simpleRoot m Ω' hf0 hf_diff hf_deriv)

/-- Residue of `massiveI2Integrand fC` at any simple root `z₀` of `fC`. -/
theorem residue_massiveI2_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ}
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0)
    (hf_an : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ fC z) :
    TauCeti.Contour.residue (massiveI2Integrand fC) z₀ = (deriv fC z₀)⁻¹ :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_massiveI2_of_simpleRoot hf0 hf_diff hf_deriv hf_an)
    (tendsto_sub_mul_massiveI2_of_simpleRoot hf0 hf_diff hf_deriv)

/-- At any simple root `z₀` of `fC`, the simple-pole residues of `massiveI1Integrand fC m Ω'`,
`massiveI2Integrand fC`, and `fun z ↦ (fC z)⁻¹` all equal `(deriv fC z₀)⁻¹`. -/
theorem massive_residue_I1_eq_I2_of_simpleRoot {fC : ℂ → ℂ} {z₀ : ℂ} (m Ω' : ℝ)
    (hf0 : fC z₀ = 0) (hf_diff : DifferentiableAt ℂ fC z₀) (hf_deriv : deriv fC z₀ ≠ 0)
    (hΩ' : Ω' ≠ 0) (hf_an : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ fC z) :
    TauCeti.Contour.residue (massiveI1Integrand fC m Ω') z₀ = (deriv fC z₀)⁻¹ ∧
      TauCeti.Contour.residue (massiveI2Integrand fC) z₀ = (deriv fC z₀)⁻¹ ∧
      TauCeti.Contour.residue (fun z ↦ (fC z)⁻¹) z₀ = (deriv fC z₀)⁻¹ :=
  ⟨residue_massiveI1_of_simpleRoot m Ω' hf0 hf_diff hf_deriv hΩ' hf_an,
    residue_massiveI2_of_simpleRoot hf0 hf_diff hf_deriv hf_an,
    TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      (meromorphicAt_inv_of_simpleRoot hf0 hf_diff hf_deriv hf_an)
      (tendsto_sub_mul_inv_of_simpleRoot hf0 hf_diff hf_deriv)⟩

/-- Decomposition of `massiveI2Integrand` away from roots of `fC` (`eq5.a.1.7`):
`massiveI2Integrand fC z = (fC z)⁻¹ - 1 / 2`. -/
theorem massiveI2Integrand_eq_inv_sub_half {fC : ℂ → ℂ} {z : ℂ} (hz : fC z ≠ 0) :
    massiveI2Integrand fC z = (fC z)⁻¹ - (1 / 2 : ℂ) := by
  rw [massiveI2Integrand_def]
  field_simp [hz]

private lemma one_sub_mass_ratio_mul_pos {m Ω' f : ℝ}
    (hm : 0 < m) (hmΩ' : m ≤ Ω') (hf0 : 0 < f) (hf2 : f < 2) :
    0 < 1 - m ^ 2 / (2 * Ω' ^ 2) * f := by
  have hΩ' : 0 < Ω' := lt_of_lt_of_le hm hmΩ'
  have hm_le : m ^ 2 / (2 * Ω' ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hprod : m ^ 2 / (2 * Ω' ^ 2) * f < 1 := by
    calc
      m ^ 2 / (2 * Ω' ^ 2) * f ≤ (1 / 2) * f := mul_le_mul_of_nonneg_right hm_le hf0.le
      _ < (1 / 2) * 2 := mul_lt_mul_of_pos_left hf2 (by norm_num)
      _ = 1 := by norm_num
  linarith

private lemma tendsto_im_contour_massiveI1_of_simpleRoot {fC : ℂ → ℂ} {fR : ℝ → ℝ}
    {x₀ r_in m Ω' L : ℝ} (hx : x₀ < r_in) (hΩ' : Ω' ≠ 0) (hf0 : fC (x₀ : ℂ) = 0)
    (han : AnalyticAt ℂ fC (x₀ : ℂ)) (hd_ne : deriv fC (x₀ : ℂ) ≠ 0)
    (hinv : (deriv fC (x₀ : ℂ))⁻¹ = (L : ℂ))
    (hcont_f : ∀ t ∈ Set.Ioc x₀ r_in, ContinuousAt (fun s : ℝ ↦ fC (s : ℂ)) t)
    (hcoe : ∀ t : ℝ, fC (t : ℂ) = (fR t : ℂ))
    (hreal_nz : ∀ t ∈ Set.Ioc x₀ r_in, fR t ≠ 0 ∧ 1 - m ^ 2 / (2 * Ω' ^ 2) * fR t ≠ 0) :
    Tendsto
      (fun ε ↦ ((∫ t in r_in..(x₀ + ε), massiveI1Integrand fC m Ω' (t : ℂ)) +
        Complex.arcIntegral (massiveI1Integrand fC m Ω') (x₀ : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2 * L)) := by
  have hf_an : ∀ᶠ z in 𝓝[≠] (x₀ : ℂ), AnalyticAt ℂ fC z :=
    han.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have hmero := meromorphicAt_massiveI1_of_simpleRoot m Ω' hf0 han.differentiableAt hd_ne hΩ' hf_an
  have hord := neg_one_le_meromorphicOrderAt_massiveI1_of_simpleRoot m Ω' hf0
    han.differentiableAt hd_ne
  have hres := residue_massiveI1_of_simpleRoot m Ω' hf0 han.differentiableAt hd_ne hΩ' hf_an
  have hreal :
      ∀ t ∈ Set.Ioc x₀ r_in,
        ContinuousAt (fun s : ℝ ↦ massiveI1Integrand fC m Ω' (s : ℂ)) t ∧
          (massiveI1Integrand fC m Ω' (t : ℂ)).im = 0 := by
    intro t ht
    obtain ⟨hf_nz, hfac_nz⟩ := hreal_nz t ht
    have hden_ne :
        fC (t : ℂ) * (1 - ((m ^ 2 / (2 * Ω' ^ 2) : ℝ) : ℂ) * fC (t : ℂ)) ≠ 0 := by
      rw [hcoe t]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hf_nz) (by exact_mod_cast hfac_nz)
    have hfun : (fun s : ℝ ↦ massiveI1Integrand fC m Ω' (s : ℂ)) =
        fun s : ℝ ↦ 1 / (fC (s : ℂ) *
          (1 - ((m ^ 2 / (2 * Ω' ^ 2) : ℝ) : ℂ) * fC (s : ℂ))) := by
      ext s; rw [massiveI1Integrand_def]
    have hcont : ContinuousAt (fun s : ℝ ↦ massiveI1Integrand fC m Ω' (s : ℂ)) t := by
      rw [hfun]
      have hf_c := hcont_f t ht
      exact continuousAt_const.div
        (hf_c.mul (continuousAt_const.sub (continuousAt_const.mul hf_c))) hden_ne
    have him : (massiveI1Integrand fC m Ω' (t : ℂ)).im = 0 := by
      have hcoe_i : massiveI1Integrand fC m Ω' (t : ℂ) =
          (((1 / (fR t * (1 - m ^ 2 / (2 * Ω' ^ 2) * fR t)) : ℝ)) : ℂ) := by
        rw [massiveI1Integrand_def, hcoe t]; push_cast; rfl
      rw [hcoe_i, Complex.ofReal_im]
    exact ⟨hcont, him⟩
  have hbase := Complex.tendsto_im_realSegment_add_quarterCircle_residue hx hmero hord hreal
  rwa [hres, hinv, Complex.ofReal_re] at hbase

private lemma tendsto_im_contour_massiveI2_of_simpleRoot {fC : ℂ → ℂ} {fR : ℝ → ℝ}
    {x₀ r_in L : ℝ} (hx : x₀ < r_in) (hf0 : fC (x₀ : ℂ) = 0)
    (han : AnalyticAt ℂ fC (x₀ : ℂ)) (hd_ne : deriv fC (x₀ : ℂ) ≠ 0)
    (hinv : (deriv fC (x₀ : ℂ))⁻¹ = (L : ℂ))
    (hcont_f : ∀ t ∈ Set.Ioc x₀ r_in, ContinuousAt (fun s : ℝ ↦ fC (s : ℂ)) t)
    (hcoe : ∀ t : ℝ, fC (t : ℂ) = (fR t : ℂ))
    (hf_nz : ∀ t ∈ Set.Ioc x₀ r_in, fR t ≠ 0) :
    Tendsto
      (fun ε ↦ ((∫ t in r_in..(x₀ + ε), massiveI2Integrand fC (t : ℂ)) +
        Complex.arcIntegral (massiveI2Integrand fC) (x₀ : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2 * L)) := by
  have hf_an : ∀ᶠ z in 𝓝[≠] (x₀ : ℂ), AnalyticAt ℂ fC z :=
    han.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have hmero := meromorphicAt_massiveI2_of_simpleRoot hf0 han.differentiableAt hd_ne hf_an
  have hord := neg_one_le_meromorphicOrderAt_massiveI2_of_simpleRoot hf0 han.differentiableAt hd_ne
  have hres := residue_massiveI2_of_simpleRoot hf0 han.differentiableAt hd_ne hf_an
  have hreal :
      ∀ t ∈ Set.Ioc x₀ r_in,
        ContinuousAt (fun s : ℝ ↦ massiveI2Integrand fC (s : ℂ)) t ∧
          (massiveI2Integrand fC (t : ℂ)).im = 0 := by
    intro t ht
    have hf_ne : fC (t : ℂ) ≠ 0 := by rw [hcoe t]; exact Complex.ofReal_ne_zero.mpr (hf_nz t ht)
    have hfun : (fun s : ℝ ↦ massiveI2Integrand fC (s : ℂ)) =
        fun s : ℝ ↦ (1 - (1 / 2 : ℂ) * fC (s : ℂ)) / fC (s : ℂ) := by
      ext s; rw [massiveI2Integrand_def]
    have hcont : ContinuousAt (fun s : ℝ ↦ massiveI2Integrand fC (s : ℂ)) t := by
      rw [hfun]
      have hf_c := hcont_f t ht
      exact (continuousAt_const.sub (continuousAt_const.mul hf_c)).div hf_c hf_ne
    have him : (massiveI2Integrand fC (t : ℂ)).im = 0 := by
      have hcoe_i : massiveI2Integrand fC (t : ℂ) =
          (((1 - (1 / 2 : ℝ) * fR t) / fR t : ℝ) : ℂ) := by
        rw [massiveI2Integrand_def, hcoe t]; push_cast; rfl
      rw [hcoe_i, Complex.ofReal_im]
    exact ⟨hcont, him⟩
  have hbase := Complex.tendsto_im_realSegment_add_quarterCircle_residue hx hmero hord hreal
  rwa [hres, hinv, Complex.ofReal_re] at hbase

end SimpleRoot

/-! ### Massive Tunneling with Quintessence `w = -1 / 3` -/

section OneThird

/-- Partial-fraction form (`eq5.a.1.4`) of `massiveI1Integrand` for Kiselev `w = -1 / 3`
quintessence, exposing the horizon pole `r_out` and unphysical pole `r₁`. -/
theorem massiveOneThird_partialFraction {M Ω' m α : ℝ} {z : ℂ}
    (hα : α ≠ 1) (hΩ' : Ω' ≠ 0) (hD : 2 * Ω' ^ 2 - m ^ 2 * (1 - α) ≠ 0) (hz : z ≠ 0) :
    let r₁ : ℝ := -(2 * m ^ 2 * (M - Ω')) / (2 * Ω' ^ 2 - m ^ 2 * (1 - α))
    let ϱ : ℝ := 2 * Ω' ^ 2 / ((1 - α) * (2 * Ω' ^ 2 - m ^ 2 * (1 - α)))
    massiveI1Integrand (kiselevFOneThirdC (M - Ω') α) m Ω' z =
      (ϱ : ℂ) * z ^ 2 / ((z - (horizonOutOneThird M Ω' α : ℂ)) * (z - (r₁ : ℂ))) := by
  intro r₁ ϱ
  have h1αC : 1 - (α : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hα.symm
  have hΩC : (Ω' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ'
  have hDC : 2 * (Ω' : ℂ) ^ 2 - (m : ℂ) ^ 2 * (1 - (α : ℂ)) ≠ 0 := by exact_mod_cast hD
  have hfac :
      1 - ((m ^ 2 / (2 * Ω' ^ 2) : ℝ) : ℂ) * kiselevFOneThirdC (M - Ω') α z =
        ((2 * (Ω' : ℂ) ^ 2 - (m : ℂ) ^ 2 * (1 - (α : ℂ))) * (z - (r₁ : ℂ))) /
          (2 * (Ω' : ℂ) ^ 2 * z) := by
    rw [kiselevFOneThirdC_eq_mul_sub_div hα hz, horizonOutOneThird_def, horizonInOneThird_def]
    dsimp only [r₁]; push_cast; field_simp [hz, hΩC, hDC, h1αC]; ring
  by_cases hz0 : z = (horizonOutOneThird M Ω' α : ℂ)
  · have hf0 : kiselevFOneThirdC (M - Ω') α z = 0 := by
      rw [kiselevFOneThirdC_eq_mul_sub_div hα hz, hz0, sub_self, mul_zero, zero_div]
    rw [massiveI1Integrand_def, hf0, zero_mul, div_zero, hz0, sub_self, zero_mul, div_zero]
  · by_cases hz1 : z = (r₁ : ℂ)
    · have hf1 : 1 - ((m ^ 2 / (2 * Ω' ^ 2) : ℝ) : ℂ) * kiselevFOneThirdC (M - Ω') α z = 0 := by
        rw [hfac, hz1, sub_self, mul_zero, zero_div]
      rw [massiveI1Integrand_def, hf1, mul_zero, div_zero, hz1, sub_self, mul_zero, div_zero]
    · have hsub0 : z - (horizonOutOneThird M Ω' α : ℂ) ≠ 0 := sub_ne_zero.mpr hz0
      have hsub1 : z - (r₁ : ℂ) ≠ 0 := sub_ne_zero.mpr hz1
      rw [massiveI1Integrand_def, hfac, kiselevFOneThirdC_eq_mul_sub_div hα hz]
      dsimp only [ϱ]; push_cast; field_simp [hz, hΩC, hDC, h1αC, hsub0, hsub1]

/-- The auxiliary pole `r₁` for `w = -1 / 3` massive tunneling lies strictly in the negative
(unphysical) region when `-1 < α < 1` and `0 < m ≤ Ω' < M`. -/
theorem massiveOneThird_r1_neg {M Ω' m α : ℝ}
    (hα0 : -1 < α) (hα1 : α < 1) (hm : 0 < m) (hmΩ' : m ≤ Ω') (hM : Ω' < M) :
    -(2 * m ^ 2 * (M - Ω')) / (2 * Ω' ^ 2 - m ^ 2 * (1 - α)) < 0 ∧
      0 < horizonOutOneThird M Ω' α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hD : 0 < 2 * Ω' ^ 2 - m ^ 2 * (1 - α) := by
    have h1α2 : 1 - α < 2 := by linarith
    have hm2 : m ^ 2 ≤ Ω' ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hm]
  have hnum : 0 < 2 * m ^ 2 * (M - Ω') :=
    mul_pos (mul_pos two_pos (sq_pos_of_pos hm)) (sub_pos.mpr hM)
  refine ⟨div_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hnum) hD, ?_⟩
  rw [horizonOutOneThird_def, horizonInOneThird_def]
  exact div_pos (mul_pos two_pos (sub_pos.mpr hM)) h1α

private lemma analyticAt_kiselevFOneThirdC {M Ω' α : ℝ} {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (kiselevFOneThirdC (M - Ω') α) z := by
  have hfun : kiselevFOneThirdC (M - Ω') α =
      fun w ↦ 1 - 2 * ((M - Ω' : ℝ) : ℂ) / w - (α : ℂ) := by
    ext w; rw [kiselevFOneThirdC_def]
  rw [hfun]
  exact (analyticAt_const.sub (analyticAt_const.div analyticAt_id hz)).sub analyticAt_const

private lemma hasDerivAt_kiselevFOneThirdC {M Ω' α : ℝ} {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (kiselevFOneThirdC (M - Ω') α) (2 * ((M - Ω' : ℝ) : ℂ) / z ^ 2) z := by
  have hfun : kiselevFOneThirdC (M - Ω') α =
      fun w ↦ 1 - 2 * ((M - Ω' : ℝ) : ℂ) * w⁻¹ - (α : ℂ) := by
    ext w; rw [kiselevFOneThirdC_def, div_eq_mul_inv]
  rw [hfun]
  have hd := ((hasDerivAt_const z (1 : ℂ)).sub
    ((hasDerivAt_inv hz).const_mul (2 * ((M - Ω' : ℝ) : ℂ)))).sub (hasDerivAt_const z (α : ℂ))
  refine hd.congr_deriv ?_
  field_simp [hz]; ring

private lemma deriv_inv_kiselevFOneThirdC_horizonOut {M Ω' α : ℝ} (hα : α ≠ 1) (hM : M ≠ Ω') :
    kiselevFOneThirdC (M - Ω') α (horizonOutOneThird M Ω' α : ℂ) = 0 ∧
      AnalyticAt ℂ (kiselevFOneThirdC (M - Ω') α) (horizonOutOneThird M Ω' α : ℂ) ∧
      deriv (kiselevFOneThirdC (M - Ω') α) (horizonOutOneThird M Ω' α : ℂ) ≠ 0 ∧
      (deriv (kiselevFOneThirdC (M - Ω') α) (horizonOutOneThird M Ω' α : ℂ))⁻¹ =
        ((2 * (M - Ω') / (1 - α) ^ 2 : ℝ) : ℂ) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hMΩ : M - Ω' ≠ 0 := sub_ne_zero.mpr hM
  have hr₀ : horizonOutOneThird M Ω' α ≠ 0 := by
    rw [horizonOutOneThird_def, horizonInOneThird_def]
    exact div_ne_zero (mul_ne_zero two_ne_zero hMΩ) h1α
  have hz₀ : (horizonOutOneThird M Ω' α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  have hf0 : kiselevFOneThirdC (M - Ω') α (horizonOutOneThird M Ω' α : ℂ) = 0 := by
    rw [kiselevFOneThirdC_eq_mul_sub_div hα hz₀, sub_self, mul_zero, zero_div]
  have han := analyticAt_kiselevFOneThirdC (M := M) (Ω' := Ω') (α := α) hz₀
  have hderiv : deriv (kiselevFOneThirdC (M - Ω') α) (horizonOutOneThird M Ω' α : ℂ) =
      2 * ((M - Ω' : ℝ) : ℂ) / (horizonOutOneThird M Ω' α : ℂ) ^ 2 :=
    (hasDerivAt_kiselevFOneThirdC hz₀).deriv
  have hd_ne : deriv (kiselevFOneThirdC (M - Ω') α) (horizonOutOneThird M Ω' α : ℂ) ≠ 0 := by
    rw [hderiv]
    exact div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hMΩ)) (pow_ne_zero 2 hz₀)
  have hinv : (deriv (kiselevFOneThirdC (M - Ω') α) (horizonOutOneThird M Ω' α : ℂ))⁻¹ =
      ((2 * (M - Ω') / (1 - α) ^ 2 : ℝ) : ℂ) := by
    rw [hderiv, horizonOutOneThird_def, horizonInOneThird_def]
    push_cast
    field_simp [show 1 - (α : ℂ) ≠ 0 by exact_mod_cast h1α,
      show (M : ℂ) - (Ω' : ℂ) ≠ 0 by exact_mod_cast hMΩ]
  exact ⟨hf0, han, hd_ne, hinv⟩

private lemma oneThird_real_pos {M Ω' α t : ℝ} (hα : α < 1) (hM : Ω' < M)
    (ht : horizonOutOneThird M Ω' α < t) :
    0 < kiselevFOneThird (M - Ω') α t := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hrout_pos : 0 < horizonOutOneThird M Ω' α := by
    rw [horizonOutOneThird_def, horizonInOneThird_def]
    exact div_pos (mul_pos two_pos (sub_pos.mpr hM)) h1α
  have ht_pos : 0 < t := lt_trans hrout_pos ht
  have hmul : 2 * (M - Ω') < t * (1 - α) := (div_lt_iff₀ h1α).mp <| by
    simpa only [horizonOutOneThird_def, horizonInOneThird_def] using ht
  have hdiv : 2 * (M - Ω') / t < 1 - α := (div_lt_iff₀ ht_pos).mpr (by linarith)
  rw [kiselevFOneThird_def]
  linarith

private lemma oneThird_cont_real {M Ω' α : ℝ} (hα : α < 1) (hM : Ω' < M) :
    ∀ t ∈ Set.Ioc (horizonOutOneThird M Ω' α) (horizonInOneThird M α),
      ContinuousAt (fun s : ℝ ↦ kiselevFOneThirdC (M - Ω') α (s : ℂ)) t := by
  intro t ht
  have hrout_pos : 0 < horizonOutOneThird M Ω' α := by
    rw [horizonOutOneThird_def, horizonInOneThird_def]
    exact div_pos (mul_pos two_pos (sub_pos.mpr hM)) (sub_pos.mpr hα)
  have ht_ne0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hrout_pos ht.1).ne'
  exact (analyticAt_kiselevFOneThirdC ht_ne0).continuousAt.comp_of_eq
    Complex.continuous_ofReal.continuousAt rfl

private lemma oneThird_coe (M Ω' α t : ℝ) :
    kiselevFOneThirdC (M - Ω') α (t : ℂ) = ((kiselevFOneThird (M - Ω') α t : ℝ) : ℂ) := by
  rw [kiselevFOneThirdC_def, kiselevFOneThird_def]; push_cast; rfl

/-- Shrinking quarter-circle contour limit for the `w = -1 / 3` massive radial integral `I₁`. -/
theorem massiveOneThird_I1_contour {M Ω' m α : ℝ}
    (hα0 : -1 < α) (hα1 : α < 1) (hm : 0 < m) (hmΩ' : m ≤ Ω') (hM : Ω' < M) :
    Tendsto
      (fun ε ↦ ((∫ t in (horizonInOneThird M α)..(horizonOutOneThird M Ω' α + ε),
        massiveI1Integrand (kiselevFOneThirdC (M - Ω') α) m Ω' (t : ℂ)) +
        Complex.arcIntegral (massiveI1Integrand (kiselevFOneThirdC (M - Ω') α) m Ω')
          (horizonOutOneThird M Ω' α : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * (M - Ω') / (1 - α) ^ 2)) := by
  have hΩ' : 0 < Ω' := lt_of_lt_of_le hm hmΩ'
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hrout_pos : 0 < horizonOutOneThird M Ω' α := by
    rw [horizonOutOneThird_def, horizonInOneThird_def]
    exact div_pos (mul_pos two_pos (sub_pos.mpr hM)) h1α
  have hx : horizonOutOneThird M Ω' α < horizonInOneThird M α := by
    rw [horizonOutOneThird_def, horizonInOneThird_def, horizonInOneThird_def]
    exact div_lt_div_of_pos_right (by linarith) h1α
  obtain ⟨hf0, han, hd_ne, hinv⟩ := deriv_inv_kiselevFOneThirdC_horizonOut hα1.ne hM.ne'
  have hbase := tendsto_im_contour_massiveI1_of_simpleRoot hx hΩ'.ne' hf0 han hd_ne hinv
    (oneThird_cont_real hα1 hM) (oneThird_coe M Ω' α) fun t ht ↦ by
      have hf_pos := oneThird_real_pos hα1 hM ht.1
      have ht_pos : 0 < t := lt_trans hrout_pos ht.1
      have hf_lt : kiselevFOneThird (M - Ω') α t < 2 := by
        rw [kiselevFOneThird_def]
        have hpos_div : 0 < 2 * (M - Ω') / t := div_pos (mul_pos two_pos (sub_pos.mpr hM)) ht_pos
        linarith
      exact ⟨hf_pos.ne', (one_sub_mass_ratio_mul_pos hm hmΩ' hf_pos hf_lt).ne'⟩
  have hlim : Real.pi / 2 * (2 * (M - Ω') / (1 - α) ^ 2) = Real.pi * (M - Ω') / (1 - α) ^ 2 := by
    ring
  rwa [hlim] at hbase

/-- Shrinking quarter-circle contour limit for the `w = -1 / 3` massive radial integral `I₂`
(`eq5.a.1.8`), coinciding with `I₁`. -/
theorem massiveOneThird_I2_contour {M Ω' α : ℝ}
    (hα : α < 1) (hΩ' : 0 < Ω') (hM : Ω' < M) :
    Tendsto
      (fun ε ↦ ((∫ t in (horizonInOneThird M α)..(horizonOutOneThird M Ω' α + ε),
        massiveI2Integrand (kiselevFOneThirdC (M - Ω') α) (t : ℂ)) +
        Complex.arcIntegral (massiveI2Integrand (kiselevFOneThirdC (M - Ω') α))
          (horizonOutOneThird M Ω' α : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * (M - Ω') / (1 - α) ^ 2)) := by
  have hx : horizonOutOneThird M Ω' α < horizonInOneThird M α := by
    rw [horizonOutOneThird_def, horizonInOneThird_def, horizonInOneThird_def]
    exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hα)
  obtain ⟨hf0, han, hd_ne, hinv⟩ := deriv_inv_kiselevFOneThirdC_horizonOut hα.ne hM.ne'
  have hbase := tendsto_im_contour_massiveI2_of_simpleRoot hx hf0 han hd_ne hinv
    (oneThird_cont_real hα hM) (oneThird_coe M Ω' α)
    (fun t ht ↦ (oneThird_real_pos hα hM ht.1).ne')
  have hlim : Real.pi / 2 * (2 * (M - Ω') / (1 - α) ^ 2) = Real.pi * (M - Ω') / (1 - α) ^ 2 := by
    ring
  rwa [hlim] at hbase

/-- Integrating `I₁ + I₂ = 2 π (M - Ω') / (1 - α)^2` over `Ω' ∈ [m, Ω]` yields
`imZetaMassiveOneThird` (`eq5.a.1.9`). -/
theorem imZetaMassiveOneThird_eq_integral (M Ω m α : ℝ) :
    (∫ Ω' in m..Ω, 2 * Real.pi * (M - Ω') / (1 - α) ^ 2) = imZetaMassiveOneThird M Ω m α := by
  let G : ℝ → ℝ := fun Ω' ↦ 2 * Real.pi / (1 - α) ^ 2 * (M * Ω' - Ω' ^ 2 / 2)
  have hderiv :
      ∀ Ω' ∈ Set.uIcc m Ω, HasDerivAt G (2 * Real.pi * (M - Ω') / (1 - α) ^ 2) Ω' := by
    intro Ω' _
    have hpoly : HasDerivAt (fun x : ℝ ↦ M * x - x ^ 2 / 2) (M - Ω') Ω' := by
      have h1 : HasDerivAt (fun x : ℝ ↦ M * x) M Ω' := by
        simpa using (hasDerivAt_id Ω').const_mul M
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) Ω' Ω' := by
        simpa using (hasDerivAt_pow 2 Ω').div_const 2
      exact h1.sub h2
    convert hpoly.const_mul (2 * Real.pi / (1 - α) ^ 2) using 1
    ring
  have hint :
      IntervalIntegrable (fun Ω' ↦ 2 * Real.pi * (M - Ω') / (1 - α) ^ 2) volume m Ω :=
    (by fun_prop : Continuous fun Ω' : ℝ ↦ 2 * Real.pi * (M - Ω') / (1 - α) ^ 2).intervalIntegrable
      m Ω
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, imZetaMassiveOneThird_def]
  simp only [G]
  ring

/-- Closed-form WKB tunneling probability for a massive particle in `w = -1 / 3` quintessence
(`tunnelingQ1`). -/
theorem tunnelingProb_massiveOneThird_eq (M Ω m α : ℝ) :
    tunnelingProb (imZetaMassiveOneThird M Ω m α) =
      Real.exp (-4 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2)) := by
  rw [tunnelingProb_def, imZetaMassiveOneThird_def]
  congr 1
  ring

/-- For `w = -1 / 3` quintessence, the massive tunneling probability strictly exceeds the massless
tunneling probability when `α < 1` and `0 < m < Ω < M`. -/
theorem tunnelingProb_massiveOneThird_gt_massless {M Ω m α : ℝ}
    (hα : α < 1) (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M) :
    tunnelingProb (imZetaMasslessOneThird M Ω α) <
      tunnelingProb (imZetaMassiveOneThird M Ω m α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hmM : m < M := lt_trans hmΩ hΩM
  have hMm : 0 < M - m / 2 := by linarith
  have hdiff :
      0 < imZetaMasslessOneThird M Ω α - imZetaMassiveOneThird M Ω m α := by
    rw [imZetaMasslessOneThird_def, imZetaMassiveOneThird_def]
    have heq :
        2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2) -
          2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2) =
            2 * Real.pi / (1 - α) ^ 2 * (m * (M - m / 2)) := by ring
    rw [heq]
    positivity
  rw [tunnelingProb_def, tunnelingProb_def, Real.exp_lt_exp]
  linarith

end OneThird

/-! ### Massive Tunneling in the GUP-Deformed Schwarzschild Spacetime -/

section GUP

private lemma analyticAt_gupFC {M Ω' β : ℝ} {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (gupFC (M - Ω') β) z := by
  have hfun : gupFC (M - Ω') β = fun w ↦ 1 - 2 * (gupDeformedMass (M - Ω') β : ℂ) / w := by
    ext w; rw [gupFC_def]
  rw [hfun]
  exact analyticAt_const.sub (analyticAt_const.div analyticAt_id hz)

private lemma hasDerivAt_gupFC {M Ω' β : ℝ} {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (gupFC (M - Ω') β) (2 * (gupDeformedMass (M - Ω') β : ℂ) / z ^ 2) z := by
  have hfun : gupFC (M - Ω') β = fun w ↦ 1 - 2 * (gupDeformedMass (M - Ω') β : ℂ) * w⁻¹ := by
    ext w; rw [gupFC_def, div_eq_mul_inv]
  rw [hfun]
  have hd := (hasDerivAt_const z (1 : ℂ)).sub
    ((hasDerivAt_inv hz).const_mul (2 * (gupDeformedMass (M - Ω') β : ℂ)))
  refine hd.congr_deriv ?_
  field_simp [hz]; ring

private lemma deriv_inv_gupFC_horizonOut {M Ω' β : ℝ} (hℳ : gupDeformedMass (M - Ω') β ≠ 0) :
    gupFC (M - Ω') β (horizonOutGUP M Ω' β : ℂ) = 0 ∧
      AnalyticAt ℂ (gupFC (M - Ω') β) (horizonOutGUP M Ω' β : ℂ) ∧
      deriv (gupFC (M - Ω') β) (horizonOutGUP M Ω' β : ℂ) ≠ 0 ∧
      (deriv (gupFC (M - Ω') β) (horizonOutGUP M Ω' β : ℂ))⁻¹ = (horizonOutGUP M Ω' β : ℂ) := by
  have hr₀ : horizonOutGUP M Ω' β ≠ 0 := by
    rw [horizonOutGUP_def, horizonInGUP_def]; exact mul_ne_zero two_ne_zero hℳ
  have hz₀ : (horizonOutGUP M Ω' β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  have hf0 : gupFC (M - Ω') β (horizonOutGUP M Ω' β : ℂ) = 0 := by
    rw [gupFC_eq_sub_div hz₀, sub_self, zero_div]
  have han := analyticAt_gupFC (M := M) (Ω' := Ω') (β := β) hz₀
  have hderiv : deriv (gupFC (M - Ω') β) (horizonOutGUP M Ω' β : ℂ) =
      2 * (gupDeformedMass (M - Ω') β : ℂ) / (horizonOutGUP M Ω' β : ℂ) ^ 2 :=
    (hasDerivAt_gupFC hz₀).deriv
  have hd_ne : deriv (gupFC (M - Ω') β) (horizonOutGUP M Ω' β : ℂ) ≠ 0 := by
    rw [hderiv]
    exact div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hℳ)) (pow_ne_zero 2 hz₀)
  have hinv : (deriv (gupFC (M - Ω') β) (horizonOutGUP M Ω' β : ℂ))⁻¹ =
      (horizonOutGUP M Ω' β : ℂ) := by
    rw [hderiv, horizonOutGUP_def, horizonInGUP_def]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hℳ]
  exact ⟨hf0, han, hd_ne, hinv⟩

private lemma horizonOutGUP_lt_horizonInGUP_local {M Ω' β : ℝ}
    (hΩ' : 0 < Ω') (hM : Ω' < M) (hord : 4 * β < M * (M - Ω')) :
    horizonOutGUP M Ω' β < horizonInGUP M β := by
  have hM0 : 0 < M := lt_trans hΩ' hM
  have hMΩ0 : 0 < M - Ω' := sub_pos.mpr hM
  rw [horizonOutGUP_def, horizonInGUP_def, horizonInGUP_def, gupDeformedMass_def,
    gupDeformedMass_def]
  have hdiff :
      2 * (M * (1 - 2 * β / M + 4 * β / M ^ 2)) -
          2 * ((M - Ω') * (1 - 2 * β / (M - Ω') + 4 * β / (M - Ω') ^ 2)) =
        2 * Ω' * (M * (M - Ω') - 4 * β) / (M * (M - Ω')) := by
    field_simp [hM0.ne', hMΩ0.ne']; ring
  have hpos : 0 < 2 * Ω' * (M * (M - Ω') - 4 * β) / (M * (M - Ω')) :=
    div_pos (mul_pos (mul_pos two_pos hΩ') (sub_pos.mpr hord)) (mul_pos hM0 hMΩ0)
  linarith

private lemma gup_real_bounds {M Ω' β t : ℝ} (hM : Ω' < M) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (ht : horizonOutGUP M Ω' β < t) :
    0 < gupF (M - Ω') β t ∧ gupF (M - Ω') β t < 2 := by
  have hℳ_pos : 0 < gupDeformedMass (M - Ω') β := gupDeformedMass_pos (sub_pos.mpr hM) hβ0 hβ4
  have hrout_pos : 0 < horizonOutGUP M Ω' β := by
    rw [horizonOutGUP_def, horizonInGUP_def]; exact mul_pos two_pos hℳ_pos
  have ht_pos : 0 < t := lt_trans hrout_pos ht
  have hlt : 2 * gupDeformedMass (M - Ω') β < t := by
    simpa only [horizonOutGUP_def, horizonInGUP_def] using ht
  have hdiv : 2 * gupDeformedMass (M - Ω') β / t < 1 := (div_lt_one ht_pos).mpr hlt
  have hpos_div : 0 < 2 * gupDeformedMass (M - Ω') β / t :=
    div_pos (mul_pos two_pos hℳ_pos) ht_pos
  rw [gupF_def]
  exact ⟨by linarith, by linarith⟩

private lemma gup_cont_real {M Ω' β : ℝ} (hM : Ω' < M) (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    ∀ t ∈ Set.Ioc (horizonOutGUP M Ω' β) (horizonInGUP M β),
      ContinuousAt (fun s : ℝ ↦ gupFC (M - Ω') β (s : ℂ)) t := by
  intro t ht
  have hrout_pos : 0 < horizonOutGUP M Ω' β := by
    rw [horizonOutGUP_def, horizonInGUP_def]
    exact mul_pos two_pos (gupDeformedMass_pos (sub_pos.mpr hM) hβ0 hβ4)
  have ht_ne0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hrout_pos ht.1).ne'
  exact (analyticAt_gupFC ht_ne0).continuousAt.comp_of_eq
    Complex.continuous_ofReal.continuousAt rfl

private lemma gup_coe (M Ω' β t : ℝ) :
    gupFC (M - Ω') β (t : ℂ) = ((gupF (M - Ω') β t : ℝ) : ℂ) := by
  rw [gupFC_def, gupF_def]; push_cast; rfl

/-- Shrinking quarter-circle contour limit for the GUP massive radial integral `I₁`. -/
theorem massiveGUP_I1_contour {M Ω' m β : ℝ}
    (hm : 0 < m) (hmΩ' : m ≤ Ω') (hM : Ω' < M) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (hord : 4 * β < M * (M - Ω')) :
    Tendsto
      (fun ε ↦ ((∫ t in (horizonInGUP M β)..(horizonOutGUP M Ω' β + ε),
        massiveI1Integrand (gupFC (M - Ω') β) m Ω' (t : ℂ)) +
        Complex.arcIntegral (massiveI1Integrand (gupFC (M - Ω') β) m Ω')
          (horizonOutGUP M Ω' β : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi * (M - Ω') * (1 - 2 * β / (M - Ω') + 4 * β / (M - Ω') ^ 2))) := by
  have hΩ' : 0 < Ω' := lt_of_lt_of_le hm hmΩ'
  have hℳ_pos : 0 < gupDeformedMass (M - Ω') β := gupDeformedMass_pos (sub_pos.mpr hM) hβ0 hβ4
  have hx := horizonOutGUP_lt_horizonInGUP_local hΩ' hM hord
  obtain ⟨hf0, han, hd_ne, hinv⟩ := deriv_inv_gupFC_horizonOut hℳ_pos.ne'
  have hbase := tendsto_im_contour_massiveI1_of_simpleRoot hx hΩ'.ne' hf0 han hd_ne hinv
    (gup_cont_real hM hβ0 hβ4) (gup_coe M Ω' β) fun t ht ↦
      have hb := gup_real_bounds hM hβ0 hβ4 ht.1
      ⟨hb.1.ne', (one_sub_mass_ratio_mul_pos hm hmΩ' hb.1 hb.2).ne'⟩
  have hlim :
      Real.pi / 2 * horizonOutGUP M Ω' β =
        Real.pi * (M - Ω') * (1 - 2 * β / (M - Ω') + 4 * β / (M - Ω') ^ 2) := by
    rw [horizonOutGUP_def, horizonInGUP_def, gupDeformedMass_def]; ring
  rwa [hlim] at hbase

/-- Shrinking quarter-circle contour limit for the GUP massive radial integral `I₂`, coinciding
with `I₁`. -/
theorem massiveGUP_I2_contour {M Ω' β : ℝ}
    (hΩ' : 0 < Ω') (hM : Ω' < M) (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hord : 4 * β < M * (M - Ω')) :
    Tendsto
      (fun ε ↦ ((∫ t in (horizonInGUP M β)..(horizonOutGUP M Ω' β + ε),
        massiveI2Integrand (gupFC (M - Ω') β) (t : ℂ)) +
        Complex.arcIntegral (massiveI2Integrand (gupFC (M - Ω') β))
          (horizonOutGUP M Ω' β : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi * (M - Ω') * (1 - 2 * β / (M - Ω') + 4 * β / (M - Ω') ^ 2))) := by
  have hℳ_pos : 0 < gupDeformedMass (M - Ω') β := gupDeformedMass_pos (sub_pos.mpr hM) hβ0 hβ4
  have hx := horizonOutGUP_lt_horizonInGUP_local hΩ' hM hord
  obtain ⟨hf0, han, hd_ne, hinv⟩ := deriv_inv_gupFC_horizonOut hℳ_pos.ne'
  have hbase := tendsto_im_contour_massiveI2_of_simpleRoot hx hf0 han hd_ne hinv
    (gup_cont_real hM hβ0 hβ4) (gup_coe M Ω' β)
    (fun t ht ↦ (gup_real_bounds hM hβ0 hβ4 ht.1).1.ne')
  have hlim :
      Real.pi / 2 * horizonOutGUP M Ω' β =
        Real.pi * (M - Ω') * (1 - 2 * β / (M - Ω') + 4 * β / (M - Ω') ^ 2) := by
    rw [horizonOutGUP_def, horizonInGUP_def, gupDeformedMass_def]; ring
  rwa [hlim] at hbase

private lemma gupAntideriv_hasDerivAt {M β x : ℝ} (hx : x < M) :
    HasDerivAt (fun t : ℝ ↦ (2 * M - 4 * β) * t - t ^ 2 - 8 * β * Real.log (M - t))
      (2 * ((M - x - β) ^ 2 + β * (4 - β)) / (M - x)) x := by
  have hMx : M - x ≠ 0 := (sub_pos.mpr hx).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ M - t) (-1) x :=
    ((hasDerivAt_const x M).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ ↦ (2 * M - 4 * β) * t) (2 * M - 4 * β) x :=
    ((hasDerivAt_id' x).const_mul (2 * M - 4 * β)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
    ((hasDerivAt_id' x).fun_pow 2).congr_deriv (by ring)
  refine ((h1.fun_sub h2).fun_sub ((hlin.log hMx).const_mul (8 * β))).congr_deriv ?_
  field_simp [hMx]; ring

/-- Integrating `I₁ + I₂ = 2 π gupDeformedMass (M - Ω') β` over `Ω' ∈ [m, Ω]` yields
`imZetaMassiveGUP`. -/
theorem imZetaMassiveGUP_eq_integral {M Ω m β : ℝ} (hmΩ : m ≤ Ω) (hΩM : Ω < M) :
    (∫ Ω' in m..Ω, 2 * Real.pi * gupDeformedMass (M - Ω') β) = imZetaMassiveGUP M Ω m β := by
  have hmM : m < M := lt_of_le_of_lt hmΩ hΩM
  have hMΩ0 : 0 < M - Ω := sub_pos.mpr hΩM
  have hMm0 : 0 < M - m := sub_pos.mpr hmM
  let G : ℝ → ℝ := fun Ω' ↦ Real.pi * ((2 * M - 4 * β) * Ω' - Ω' ^ 2 - 8 * β * Real.log (M - Ω'))
  have hderiv :
      ∀ Ω' ∈ Set.uIcc m Ω, HasDerivAt G (2 * Real.pi * gupDeformedMass (M - Ω') β) Ω' := by
    intro Ω' hΩ'
    rw [Set.uIcc_of_le hmΩ] at hΩ'
    have hlt : Ω' < M := by linarith [hΩ'.2, hΩM]
    have hMx : M - Ω' ≠ 0 := (sub_pos.mpr hlt).ne'
    refine ((gupAntideriv_hasDerivAt hlt).const_mul Real.pi).congr_deriv ?_
    rw [gupDeformedMass_def]
    field_simp [hMx]; ring
  have hint :
      IntervalIntegrable (fun Ω' ↦ 2 * Real.pi * gupDeformedMass (M - Ω') β) volume m Ω := by
    have hcont :
        ContinuousOn (fun Ω' : ℝ ↦ 2 * Real.pi * gupDeformedMass (M - Ω') β) (Set.uIcc m Ω) := by
      rw [Set.uIcc_of_le hmΩ]
      intro Ω' hΩ'
      have hMx : M - Ω' ≠ 0 := (sub_pos.mpr (by linarith [hΩ'.2, hΩM])).ne'
      have heq : (fun x : ℝ ↦ 2 * Real.pi * gupDeformedMass (M - x) β) =
          fun x : ℝ ↦ 2 * Real.pi * ((M - x) *
            (1 - 2 * β / (M - x) + 4 * β / (M - x) ^ 2)) := by
        ext x; rw [gupDeformedMass_def]
      rw [heq]
      have hsub : ContinuousAt (fun x : ℝ ↦ M - x) Ω' := continuousAt_const.sub continuousAt_id
      exact (continuousAt_const.mul (hsub.mul ((continuousAt_const.sub
        (continuousAt_const.div hsub hMx)).add
          (continuousAt_const.div (hsub.pow 2) (pow_ne_zero 2 hMx))))).continuousWithinAt
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, imZetaMassiveGUP_def]
  have hlog : Real.log (M - Ω) - Real.log (M - m) = Real.log (|Ω - M| / |m - M|) := by
    rw [abs_of_neg (sub_neg.mpr hΩM), abs_of_neg (sub_neg.mpr hmM), neg_sub, neg_sub,
      Real.log_div hMΩ0.ne' hMm0.ne']
  have hdiff : G Ω - G m =
      Real.pi * ((2 * M - 4 * β) * (Ω - m) - (Ω ^ 2 - m ^ 2) -
        8 * β * (Real.log (M - Ω) - Real.log (M - m))) := by
    simp only [G]; ring
  rw [hdiff, hlog]

/-- Closed-form WKB tunneling probability for a massive particle in the GUP-deformed Schwarzschild
spacetime. -/
theorem tunnelingProb_massiveGUP_eq (M Ω m β : ℝ) :
    tunnelingProb (imZetaMassiveGUP M Ω m β) =
      Real.exp (-2 * Real.pi * ((2 * M - 4 * β) * (Ω - m) - (Ω ^ 2 - m ^ 2) -
        8 * β * Real.log (|Ω - M| / |m - M|))) := by
  rw [tunnelingProb_def, imZetaMassiveGUP_def]
  congr 1; ring

/-- For the GUP-deformed Schwarzschild black hole, the massive tunneling probability strictly
exceeds the massless tunneling probability when `0 < m < Ω < M` and `0 ≤ β < 4`. -/
theorem tunnelingProb_massiveGUP_gt_massless {M Ω m β : ℝ}
    (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M) (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    tunnelingProb (imZetaMasslessGUP M Ω β) < tunnelingProb (imZetaMassiveGUP M Ω m β) := by
  have hmM : m < M := lt_trans hmΩ hΩM
  have hM0 : 0 < M := lt_trans hm hmM
  let g : ℝ → ℝ := fun x ↦ (2 * M - 4 * β) * x - x ^ 2 - 8 * β * Real.log (M - x)
  have hmono : StrictMonoOn g (Set.Iio M) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio M)
      (fun x hx ↦ (gupAntideriv_hasDerivAt hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Iio] at hx
    have hMx : 0 < M - x := sub_pos.mpr hx
    have hnum : 0 < (M - x - β) ^ 2 + β * (4 - β) := by
      rcases eq_or_lt_of_le hβ0 with rfl | hβpos
      · simpa using sq_pos_of_pos hMx
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hβpos (sub_pos.mpr hβ4))
    rw [(gupAntideriv_hasDerivAt hx).deriv]
    positivity
  have hg0m : g 0 < g m := hmono hM0 hmM hm
  have hless : imZetaMassiveGUP M Ω m β < imZetaMasslessGUP M Ω β := by
    have habs1 : |Ω - M| = M - Ω := by rw [abs_of_neg (sub_neg.mpr hΩM)]; ring
    have habs2 : |m - M| = M - m := by rw [abs_of_neg (sub_neg.mpr hmM)]; ring
    have hm1 : imZetaMasslessGUP M Ω β = Real.pi * (g Ω - g 0) := by
      rw [imZetaMasslessGUP_def, habs1, Real.log_div (sub_pos.mpr hΩM).ne' hM0.ne']
      simp only [g, sub_zero]; ring
    have hm2 : imZetaMassiveGUP M Ω m β = Real.pi * (g Ω - g m) := by
      rw [imZetaMassiveGUP_def, habs1, habs2,
        Real.log_div (sub_pos.mpr hΩM).ne' (sub_pos.mpr hmM).ne']
      simp only [g]; ring
    rw [hm1, hm2]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hg0m (g Ω)) Real.pi_pos
  rw [tunnelingProb_def, tunnelingProb_def, Real.exp_lt_exp]
  linarith

end GUP

/-! ### Massive Tunneling with Quintessence `w = -2 / 3` and Case-2 Refutations -/

section TwoThirds

/-- Equivalence between nonnegativity of the `w = -2 / 3` horizon discriminant `1 - 8 α M` and
the upper bound `α ≤ 1 / (8 M)`. -/
theorem alpha_le_inv_eight_M_iff {M α : ℝ} (hM : 0 < M) (_hα : 0 < α) :
    0 ≤ 1 - 8 * α * M ↔ α ≤ 1 / (8 * M) := by
  rw [sub_nonneg, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Exact quadratic equation characterizing the non-horizon poles of `massiveI1Integrand` for
`w = -2 / 3`. -/
theorem massiveTwoThirds_denom_quadratic_iff {M Ω' m α r : ℝ} (hr : r ≠ 0) (hΩ' : Ω' ≠ 0) :
    1 - m ^ 2 / (2 * Ω' ^ 2) * kiselevFTwoThirds (M - Ω') α r = 0 ↔
      α * m ^ 2 * r ^ 2 + (2 * Ω' ^ 2 - m ^ 2) * r + 2 * m ^ 2 * (M - Ω') = 0 := by
  have hmul : 2 * Ω' ^ 2 * r ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hΩ')) hr
  rw [kiselevFTwoThirds_def]
  constructor <;> intro h
  · have h' := congr_arg (· * (2 * Ω' ^ 2 * r)) h
    rw [zero_mul] at h'
    field_simp [hr, hΩ'] at h'
    linear_combination h'
  · apply mul_right_cancel₀ hmul
    rw [zero_mul]
    field_simp [hr, hΩ']
    linear_combination h

/-- Exact algebraic identity for the discriminant of the `w = -2 / 3` massive `I₁` quadratic
denominator factor. -/
theorem massiveTwoThirds_denom_discriminant_eq (M Ω' m α : ℝ) :
    (2 * Ω' ^ 2 - m ^ 2) ^ 2 - 8 * α * m ^ 4 * (M - Ω') =
      m ^ 4 * (1 - 8 * α * (M - Ω')) + 4 * Ω' ^ 2 * (Ω' ^ 2 - m ^ 2) := by
  ring

/-- Case-2 refutation of `eq47`: the printed discriminant `... + 4 Ω^2 (Ω^2 - 2 m^2)` never
equals the true discriminant `... + 4 Ω^2 (Ω^2 - m^2)` when `m ≠ 0` and `Ω ≠ 0`. -/
theorem massiveTwoThirds_eq47_discriminant_false {M Ω α m : ℝ} (hm : m ≠ 0) (hΩ : Ω ≠ 0) :
    m ^ 4 * (1 - 8 * α * (M - Ω)) + 4 * Ω ^ 2 * (Ω ^ 2 - 2 * m ^ 2) ≠
      m ^ 4 * (1 - 8 * α * (M - Ω)) + 4 * Ω ^ 2 * (Ω ^ 2 - m ^ 2) := by
  intro h
  have h0 : 4 * Ω ^ 2 * m ^ 2 = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ)) (pow_ne_zero 2 hm) h0

private lemma analyticAt_kiselevFTwoThirdsC {M Ω' α : ℝ} {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (kiselevFTwoThirdsC (M - Ω') α) z := by
  have hfun : kiselevFTwoThirdsC (M - Ω') α =
      fun w ↦ 1 - 2 * ((M - Ω' : ℝ) : ℂ) / w - (α : ℂ) * w := by
    ext w; rw [kiselevFTwoThirdsC_def]
  rw [hfun]
  exact ((analyticAt_const.sub (analyticAt_const.div analyticAt_id hz)).sub
    (analyticAt_const.mul analyticAt_id))

private lemma hasDerivAt_kiselevFTwoThirdsC {M Ω' α : ℝ} {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (kiselevFTwoThirdsC (M - Ω') α)
      (2 * ((M - Ω' : ℝ) : ℂ) / z ^ 2 - (α : ℂ)) z := by
  have hfun : kiselevFTwoThirdsC (M - Ω') α =
      fun w ↦ 1 - 2 * ((M - Ω' : ℝ) : ℂ) * w⁻¹ - (α : ℂ) * w := by
    ext w; rw [kiselevFTwoThirdsC_def, div_eq_mul_inv]
  rw [hfun]
  have hd := ((hasDerivAt_const z (1 : ℂ)).sub
    ((hasDerivAt_inv hz).const_mul (2 * ((M - Ω' : ℝ) : ℂ)))).sub
    ((hasDerivAt_id z).const_mul (α : ℂ))
  refine hd.congr_deriv ?_
  field_simp [hz]; ring

private lemma deriv_inv_kiselevFTwoThirdsC_plus {M Ω' α : ℝ}
    (hα : 0 < α) (hdisc : 8 * α * (M - Ω') < 1) :
    kiselevFTwoThirdsC (M - Ω') α (horizonOutTwoThirdsPlus M Ω' α : ℂ) = 0 ∧
      AnalyticAt ℂ (kiselevFTwoThirdsC (M - Ω') α) (horizonOutTwoThirdsPlus M Ω' α : ℂ) ∧
      deriv (kiselevFTwoThirdsC (M - Ω') α) (horizonOutTwoThirdsPlus M Ω' α : ℂ) ≠ 0 ∧
      (deriv (kiselevFTwoThirdsC (M - Ω') α) (horizonOutTwoThirdsPlus M Ω' α : ℂ))⁻¹ =
        ((-((1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℝ) : ℂ) := by
  have hdisc_pos : 0 < 1 - 8 * α * (M - Ω') := sub_pos.mpr hdisc
  have hs_pos : 0 < Real.sqrt (1 - 8 * α * (M - Ω')) := Real.sqrt_pos.mpr hdisc_pos
  have hsqR : Real.sqrt (1 - 8 * α * (M - Ω')) ^ 2 = 1 - 8 * α * (M - Ω') :=
    Real.sq_sqrt hdisc_pos.le
  have hrp_pos : 0 < horizonOutTwoThirdsPlus M Ω' α := by
    rw [horizonOutTwoThirdsPlus_def, horizonInTwoThirdsPlus_def]; positivity
  have hz₀ : (horizonOutTwoThirdsPlus M Ω' α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrp_pos.ne'
  have hf0 : kiselevFTwoThirdsC (M - Ω') α (horizonOutTwoThirdsPlus M Ω' α : ℂ) = 0 := by
    rw [kiselevFTwoThirdsC_eq_neg_mul_sub_div hα.ne' hz₀ hdisc_pos.le]; simp
  have han := analyticAt_kiselevFTwoThirdsC (M := M) (Ω' := Ω') (α := α) hz₀
  have hderiv : deriv (kiselevFTwoThirdsC (M - Ω') α) (horizonOutTwoThirdsPlus M Ω' α : ℂ) =
      2 * ((M - Ω' : ℝ) : ℂ) / (horizonOutTwoThirdsPlus M Ω' α : ℂ) ^ 2 - (α : ℂ) :=
    (hasDerivAt_kiselevFTwoThirdsC hz₀).deriv
  have hsC : ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h1sC : 1 + ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : 1 + Real.sqrt (1 - 8 * α * (M - Ω')) ≠ 0)
  have hsqC : ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ) ^ 2 =
      1 - 8 * (α : ℂ) * ((M : ℂ) - (Ω' : ℂ)) := by
    have h := congr_arg (fun x : ℝ ↦ (x : ℂ)) hsqR; push_cast at h; exact h
  have hderiv_eq :
      deriv (kiselevFTwoThirdsC (M - Ω') α) (horizonOutTwoThirdsPlus M Ω' α : ℂ) =
        -(2 * (α : ℂ) * ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ)) /
          (1 + ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ)) := by
    rw [hderiv, horizonOutTwoThirdsPlus_def, horizonInTwoThirdsPlus_def]
    push_cast
    field_simp [hαC, h1sC]
    linear_combination hsqC
  have hd_ne : deriv (kiselevFTwoThirdsC (M - Ω') α)
      (horizonOutTwoThirdsPlus M Ω' α : ℂ) ≠ 0 := by
    rw [hderiv_eq]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hαC) hsC)) h1sC
  have hinv : (deriv (kiselevFTwoThirdsC (M - Ω') α)
      (horizonOutTwoThirdsPlus M Ω' α : ℂ))⁻¹ =
        ((-((1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℝ) : ℂ) := by
    rw [hderiv_eq]; push_cast; field_simp [hsC, hαC, h1sC]; ring
  exact ⟨hf0, han, hd_ne, hinv⟩

private lemma deriv_inv_kiselevFTwoThirdsC_minus {M Ω' α : ℝ}
    (hα : 0 < α) (hMΩ : 0 < M - Ω') (hdisc : 8 * α * (M - Ω') < 1) :
    kiselevFTwoThirdsC (M - Ω') α (horizonOutTwoThirdsMinus M Ω' α : ℂ) = 0 ∧
      AnalyticAt ℂ (kiselevFTwoThirdsC (M - Ω') α) (horizonOutTwoThirdsMinus M Ω' α : ℂ) ∧
      deriv (kiselevFTwoThirdsC (M - Ω') α) (horizonOutTwoThirdsMinus M Ω' α : ℂ) ≠ 0 ∧
      (deriv (kiselevFTwoThirdsC (M - Ω') α) (horizonOutTwoThirdsMinus M Ω' α : ℂ))⁻¹ =
        ((((-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℝ) : ℂ) := by
  have hdisc_pos : 0 < 1 - 8 * α * (M - Ω') := sub_pos.mpr hdisc
  have hs_pos : 0 < Real.sqrt (1 - 8 * α * (M - Ω')) := Real.sqrt_pos.mpr hdisc_pos
  have hsqR : Real.sqrt (1 - 8 * α * (M - Ω')) ^ 2 = 1 - 8 * α * (M - Ω') :=
    Real.sq_sqrt hdisc_pos.le
  have hs_lt_one : Real.sqrt (1 - 8 * α * (M - Ω')) < 1 := by
    have : 0 < 8 * α * (M - Ω') := by positivity
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hrm_pos : 0 < horizonOutTwoThirdsMinus M Ω' α := by
    rw [horizonOutTwoThirdsMinus_def, horizonInTwoThirdsMinus_def]
    exact div_pos (sub_pos.mpr hs_lt_one) (by positivity)
  have hz₀ : (horizonOutTwoThirdsMinus M Ω' α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrm_pos.ne'
  have hf0 : kiselevFTwoThirdsC (M - Ω') α (horizonOutTwoThirdsMinus M Ω' α : ℂ) = 0 := by
    rw [kiselevFTwoThirdsC_eq_neg_mul_sub_div hα.ne' hz₀ hdisc_pos.le]; simp
  have han := analyticAt_kiselevFTwoThirdsC (M := M) (Ω' := Ω') (α := α) hz₀
  have hderiv : deriv (kiselevFTwoThirdsC (M - Ω') α) (horizonOutTwoThirdsMinus M Ω' α : ℂ) =
      2 * ((M - Ω' : ℝ) : ℂ) / (horizonOutTwoThirdsMinus M Ω' α : ℂ) ^ 2 - (α : ℂ) :=
    (hasDerivAt_kiselevFTwoThirdsC hz₀).deriv
  have hsC : ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h1sC : 1 - ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hs_lt_one).ne'
  have hsqC : ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ) ^ 2 =
      1 - 8 * (α : ℂ) * ((M : ℂ) - (Ω' : ℂ)) := by
    have h := congr_arg (fun x : ℝ ↦ (x : ℂ)) hsqR; push_cast at h; exact h
  have hderiv_eq :
      deriv (kiselevFTwoThirdsC (M - Ω') α) (horizonOutTwoThirdsMinus M Ω' α : ℂ) =
        (2 * (α : ℂ) * ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ)) /
          (1 - ((Real.sqrt (1 - 8 * α * (M - Ω')) : ℝ) : ℂ)) := by
    rw [hderiv, horizonOutTwoThirdsMinus_def, horizonInTwoThirdsMinus_def]
    push_cast
    field_simp [hαC, h1sC]
    linear_combination hsqC
  have hd_ne : deriv (kiselevFTwoThirdsC (M - Ω') α)
      (horizonOutTwoThirdsMinus M Ω' α : ℂ) ≠ 0 := by
    rw [hderiv_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hαC) hsC) h1sC
  have hinv : (deriv (kiselevFTwoThirdsC (M - Ω') α)
      (horizonOutTwoThirdsMinus M Ω' α : ℂ))⁻¹ =
        ((((-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) : ℝ) : ℂ) := by
    rw [hderiv_eq]; push_cast; field_simp [hsC, hαC, h1sC]; ring
  exact ⟨hf0, han, hd_ne, hinv⟩

/-- At the outer (`+`) `w = -2 / 3` horizon, the quarter-circle limits of `I₁` and `I₂` coincide
and both equal `-(π / (4 α)) * (1 + 1 / √(1 - 8 α (M - Ω')))`. -/
theorem massiveTwoThirds_I1_eq_I2_quarterCircle_plus {M Ω' m α : ℝ}
    (hα : 0 < α) (hΩ' : Ω' ≠ 0) (hdisc : 8 * α * (M - Ω') < 1) :
    Tendsto
      (fun ε ↦ (Complex.arcIntegral
        (massiveI1Integrand (kiselevFTwoThirdsC (M - Ω') α) m Ω')
        (horizonOutTwoThirdsPlus M Ω' α : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(Real.pi / (4 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))))) ∧
    Tendsto
      (fun ε ↦ (Complex.arcIntegral
        (massiveI2Integrand (kiselevFTwoThirdsC (M - Ω') α))
        (horizonOutTwoThirdsPlus M Ω' α : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(Real.pi / (4 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))))) := by
  obtain ⟨hf0, han, hd_ne, hinv⟩ := deriv_inv_kiselevFTwoThirdsC_plus hα hdisc
  have hf_an : ∀ᶠ z in 𝓝[≠] (horizonOutTwoThirdsPlus M Ω' α : ℂ),
      AnalyticAt ℂ (kiselevFTwoThirdsC (M - Ω') α) z :=
    han.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have hres := massive_residue_I1_eq_I2_of_simpleRoot m Ω' hf0 han.differentiableAt hd_ne hΩ' hf_an
  let x : ℝ := -((1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α))
  have him_val : (((Real.pi / 2 : ℂ) * Complex.I) * (x : ℂ)).im =
      -(Real.pi / (4 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) := by
    have hprod : ((Real.pi / 2 : ℂ) * Complex.I) * (x : ℂ) =
        (((Real.pi / 2 * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    dsimp [x]; ring
  constructor
  · have hqc := Complex.tendsto_quarterCircle_residue
      (meromorphicAt_massiveI1_of_simpleRoot m Ω' hf0 han.differentiableAt hd_ne hΩ' hf_an)
      (neg_one_le_meromorphicOrderAt_massiveI1_of_simpleRoot m Ω' hf0 han.differentiableAt hd_ne)
    rw [hres.1, hinv] at hqc
    exact him_val ▸ Complex.continuous_im.continuousAt.tendsto.comp hqc
  · have hqc := Complex.tendsto_quarterCircle_residue
      (meromorphicAt_massiveI2_of_simpleRoot hf0 han.differentiableAt hd_ne hf_an)
      (neg_one_le_meromorphicOrderAt_massiveI2_of_simpleRoot hf0 han.differentiableAt hd_ne)
    rw [hres.2.1, hinv] at hqc
    exact him_val ▸ Complex.continuous_im.continuousAt.tendsto.comp hqc

/-- At the physical inner (`-`) `w = -2 / 3` horizon, the real-segment plus quarter-circle contour
limits of `I₁` and `I₂` coincide and both equal
`(π / (4 α)) * (-1 + 1 / √(1 - 8 α (M - Ω')))`. -/
theorem massiveTwoThirds_I1_eq_I2_contour_minus {M Ω' m α : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hmΩ' : m ≤ Ω') (hM : Ω' < M) (hdisc : 8 * α * M ≤ 1) :
    Tendsto
      (fun ε ↦ ((∫ t in (horizonInTwoThirdsMinus M α)..(horizonOutTwoThirdsMinus M Ω' α + ε),
        massiveI1Integrand (kiselevFTwoThirdsC (M - Ω') α) m Ω' (t : ℂ)) +
        Complex.arcIntegral (massiveI1Integrand (kiselevFTwoThirdsC (M - Ω') α) m Ω')
          (horizonOutTwoThirdsMinus M Ω' α : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi / (4 * α)) * (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))))) ∧
    Tendsto
      (fun ε ↦ ((∫ t in (horizonInTwoThirdsMinus M α)..(horizonOutTwoThirdsMinus M Ω' α + ε),
        massiveI2Integrand (kiselevFTwoThirdsC (M - Ω') α) (t : ℂ)) +
        Complex.arcIntegral (massiveI2Integrand (kiselevFTwoThirdsC (M - Ω') α))
          (horizonOutTwoThirdsMinus M Ω' α : ℂ) ε 0 (Real.pi / 2)).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi / (4 * α)) * (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))))) := by
  have hΩ' : 0 < Ω' := lt_of_lt_of_le hm hmΩ'
  have hMΩ : 0 < M - Ω' := sub_pos.mpr hM
  have hdiscMΩ : 8 * α * (M - Ω') < 1 := by nlinarith
  have hdiscMΩ_pos : 0 < 1 - 8 * α * (M - Ω') := sub_pos.mpr hdiscMΩ
  have hsqrt_lt : Real.sqrt (1 - 8 * α * M) < Real.sqrt (1 - 8 * α * (M - Ω')) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr hdisc) (by nlinarith)
  have hx : horizonOutTwoThirdsMinus M Ω' α < horizonInTwoThirdsMinus M α := by
    rw [horizonOutTwoThirdsMinus_def, horizonInTwoThirdsMinus_def, horizonInTwoThirdsMinus_def]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hrin_lt_plus : horizonInTwoThirdsMinus M α < horizonOutTwoThirdsPlus M Ω' α := by
    rw [horizonInTwoThirdsMinus_def, horizonOutTwoThirdsPlus_def, horizonInTwoThirdsPlus_def]
    have hnn : 0 ≤ Real.sqrt (1 - 8 * α * M) := Real.sqrt_nonneg _
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hs_lt_one : Real.sqrt (1 - 8 * α * (M - Ω')) < 1 := by
    have : 0 < 8 * α * (M - Ω') := by positivity
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hrm_pos : 0 < horizonOutTwoThirdsMinus M Ω' α := by
    rw [horizonOutTwoThirdsMinus_def, horizonInTwoThirdsMinus_def]
    exact div_pos (sub_pos.mpr hs_lt_one) (by positivity)
  obtain ⟨hf0, han, hd_ne, hinv⟩ := deriv_inv_kiselevFTwoThirdsC_minus hα hMΩ hdiscMΩ
  have hcont_f : ∀ t ∈ Set.Ioc (horizonOutTwoThirdsMinus M Ω' α) (horizonInTwoThirdsMinus M α),
      ContinuousAt (fun s : ℝ ↦ kiselevFTwoThirdsC (M - Ω') α (s : ℂ)) t := by
    intro t ht
    have ht_ne0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hrm_pos ht.1).ne'
    exact (analyticAt_kiselevFTwoThirdsC ht_ne0).continuousAt.comp_of_eq
      Complex.continuous_ofReal.continuousAt rfl
  have hcoe : ∀ t : ℝ, kiselevFTwoThirdsC (M - Ω') α (t : ℂ) =
      ((kiselevFTwoThirds (M - Ω') α t : ℝ) : ℂ) := fun t ↦ by
    rw [kiselevFTwoThirdsC_def, kiselevFTwoThirds_def]; push_cast; rfl
  have hf_bounds :
      ∀ t ∈ Set.Ioc (horizonOutTwoThirdsMinus M Ω' α) (horizonInTwoThirdsMinus M α),
        0 < kiselevFTwoThirds (M - Ω') α t ∧ kiselevFTwoThirds (M - Ω') α t < 2 := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hrm_pos ht.1
    have ht_lt_p : t < horizonOutTwoThirdsPlus M Ω' α := lt_of_le_of_lt ht.2 hrin_lt_plus
    have hfacR : kiselevFTwoThirds (M - Ω') α t =
        -(α * (t - horizonOutTwoThirdsPlus M Ω' α) *
          (t - horizonOutTwoThirdsMinus M Ω' α)) / t := by
      apply Complex.ofReal_injective
      rw [← hcoe t, kiselevFTwoThirdsC_eq_neg_mul_sub_div hα.ne'
        (Complex.ofReal_ne_zero.mpr ht_pos.ne') hdiscMΩ_pos.le]
      push_cast; rfl
    have hp : 0 < horizonOutTwoThirdsPlus M Ω' α - t := sub_pos.mpr ht_lt_p
    have hm_sub : 0 < t - horizonOutTwoThirdsMinus M Ω' α := sub_pos.mpr ht.1
    have hf_pos : 0 < kiselevFTwoThirds (M - Ω') α t := by
      rw [hfacR]
      have hnum : 0 < -(α * (t - horizonOutTwoThirdsPlus M Ω' α) *
          (t - horizonOutTwoThirdsMinus M Ω' α)) := by
        rw [show -(α * (t - horizonOutTwoThirdsPlus M Ω' α) *
            (t - horizonOutTwoThirdsMinus M Ω' α)) =
          α * (horizonOutTwoThirdsPlus M Ω' α - t) *
            (t - horizonOutTwoThirdsMinus M Ω' α) by ring]
        positivity
      exact div_pos hnum ht_pos
    have hf_lt : kiselevFTwoThirds (M - Ω') α t < 2 := by
      rw [kiselevFTwoThirds_def]
      have h1 : 0 < 2 * (M - Ω') / t := div_pos (mul_pos two_pos hMΩ) ht_pos
      have h2 : 0 < α * t := mul_pos hα ht_pos
      linarith
    exact ⟨hf_pos, hf_lt⟩
  have hlim :
      Real.pi / 2 * ((-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) / (2 * α)) =
        (Real.pi / (4 * α)) * (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) := by ring
  constructor
  · have hbase := tendsto_im_contour_massiveI1_of_simpleRoot hx hΩ'.ne' hf0 han hd_ne hinv
      hcont_f hcoe (fun t ht ↦
        ⟨(hf_bounds t ht).1.ne',
          (one_sub_mass_ratio_mul_pos hm hmΩ' (hf_bounds t ht).1 (hf_bounds t ht).2).ne'⟩)
    rwa [hlim] at hbase
  · have hbase := tendsto_im_contour_massiveI2_of_simpleRoot hx hf0 han hd_ne hinv
      hcont_f hcoe (fun t ht ↦ (hf_bounds t ht).1.ne')
    rwa [hlim] at hbase

/-- Case-2 refutation of `I1forw23`: for `α > 0`, `m > 0`, `8 α (M - Ω') < 1`, the true `+`
branch `I₁` limit is strictly negative whereas the claimed `I₁` value is strictly positive. -/
theorem massiveTwoThirds_I1_claimed_ne_truePlus {M Ω' m α : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hdisc : 8 * α * (M - Ω') < 1) :
    -(Real.pi / (4 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) < 0 ∧
      0 < (Real.pi * α * m ^ 2 / 4) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) ∧
      (Real.pi * α * m ^ 2 / 4) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) ≠
        -(Real.pi / (4 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) := by
  have hs_pos : 0 < Real.sqrt (1 - 8 * α * (M - Ω')) := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hfac : 0 < 1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω')) := by positivity
  have hneg : -(Real.pi / (4 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (div_pos Real.pi_pos (by positivity))) hfac
  have hpos : 0 < (Real.pi * α * m ^ 2 / 4) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) :=
    mul_pos (div_pos (mul_pos (mul_pos Real.pi_pos hα) (sq_pos_of_pos hm)) (by norm_num)) hfac
  exact ⟨hneg, hpos, (lt_trans hneg hpos).ne'⟩

/-- Case-2 refutation of `I2forw23`: for `α > 0`, `8 α (M - Ω') < 1`, the true `+` branch `I₂`
limit is strictly negative whereas the claimed `I₂` value is strictly positive. -/
theorem massiveTwoThirds_I2_claimed_ne_truePlus {M Ω' α : ℝ}
    (hα : 0 < α) (hdisc : 8 * α * (M - Ω') < 1) :
    -(Real.pi / (4 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) < 0 ∧
      0 < (Real.pi / 4) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) ∧
      (Real.pi / 4) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) ≠
        -(Real.pi / (4 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) := by
  have hs_pos : 0 < Real.sqrt (1 - 8 * α * (M - Ω')) := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hfac : 0 < 1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω')) := by positivity
  have hneg : -(Real.pi / (4 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (div_pos Real.pi_pos (by positivity))) hfac
  have hpos : 0 < (Real.pi / 4) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) :=
    mul_pos (div_pos Real.pi_pos (by norm_num)) hfac
  exact ⟨hneg, hpos, (lt_trans hneg hpos).ne'⟩

/-- Case-2 refutation of the unequal-`I₁`-and-`I₂` claim: whereas the true `I₁` and `I₂` contour
limits are equal, the claimed `I₁` and `I₂` values differ whenever `α * m ^ 2 ≠ 1`. -/
theorem massiveTwoThirds_I1_claimed_ne_I2_claimed {M Ω' m α : ℝ}
    (hdisc : 8 * α * (M - Ω') < 1) (hne : α * m ^ 2 ≠ 1) :
    (Real.pi * α * m ^ 2 / 4) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) ≠
      (Real.pi / 4) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) := by
  have hs_pos : 0 < Real.sqrt (1 - 8 * α * (M - Ω')) := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hfac : 1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω')) ≠ 0 := by positivity
  intro heq
  have hdiff : (Real.pi / 4) * (α * m ^ 2 - 1) *
      (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · rcases mul_eq_zero.mp h1 with hpi | hαm
    · exact (div_pos Real.pi_pos (by norm_num)).ne' hpi
    · exact hne (sub_eq_zero.mp hαm)
  · exact hfac h2

private lemma hasDerivAt_inv_sqrt_twoThirds_massive {M α Ω' : ℝ}
    (hα : 0 < α) (hpos : 0 < 1 - 8 * α * (M - Ω')) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - 8 * α * (M - x)) / (4 * α))
      (1 / Real.sqrt (1 - 8 * α * (M - Ω'))) Ω' := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - 8 * α * (M - x)) (8 * α) Ω' :=
    ((((hasDerivAt_id Ω').const_sub M).const_mul (8 * α)).const_sub 1).congr_deriv (by ring)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp Ω' hlin
  have hs : Real.sqrt (1 - 8 * α * (M - Ω')) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine (hsqrt.div_const (4 * α)).congr_deriv ?_
  field_simp [hs, hα.ne']; ring

private lemma continuousOn_inv_sqrt_twoThirds_massive {M Ω m α : ℝ}
    (hm : 0 < m) (hmΩ : m ≤ Ω) (hα : 0 < α) (hdisc : 8 * α * M ≤ 1) :
    ContinuousOn (fun Ω' : ℝ ↦ 1 / Real.sqrt (1 - 8 * α * (M - Ω'))) (Set.uIcc m Ω) := by
  rw [Set.uIcc_of_le hmΩ]
  intro Ω' hΩ'
  have hpos : 0 < 1 - 8 * α * (M - Ω') := by nlinarith [hΩ'.1]
  have hs : Real.sqrt (1 - 8 * α * (M - Ω')) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hcont : ContinuousAt (fun x : ℝ ↦ 1 - 8 * α * (M - x)) Ω' := by fun_prop
  exact continuousWithinAt_const.div hcont.sqrt.continuousWithinAt hs

/-- Integrating the exact outer (`+`) branch `I₁ + I₂` limit over `Ω' ∈ [m, Ω]` gives
`imZetaMassiveTwoThirdsTruePlus`. -/
theorem imZetaMassiveTwoThirdsTruePlus_eq_integral {M Ω m α : ℝ}
    (hm : 0 < m) (hmΩ : m ≤ Ω) (_hΩM : Ω ≤ M) (hα : 0 < α) (hdisc : 8 * α * M ≤ 1) :
    (∫ Ω' in m..Ω,
        -(Real.pi / (2 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω')))) =
      imZetaMassiveTwoThirdsTruePlus M Ω m α := by
  let G : ℝ → ℝ :=
    fun Ω' ↦ -(Real.pi / (2 * α)) * (Ω' + Real.sqrt (1 - 8 * α * (M - Ω')) / (4 * α))
  have hderiv :
      ∀ Ω' ∈ Set.uIcc m Ω,
        HasDerivAt G (-(Real.pi / (2 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω')))) Ω' := by
    intro Ω' hΩ'
    rw [Set.uIcc_of_le hmΩ] at hΩ'
    exact ((hasDerivAt_id Ω').add
      (hasDerivAt_inv_sqrt_twoThirds_massive hα (by nlinarith [hΩ'.1]))).const_mul _
  have hint : IntervalIntegrable
      (fun Ω' ↦ -(Real.pi / (2 * α)) * (1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))))
      volume m Ω :=
    (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_inv_sqrt_twoThirds_massive hm hmΩ hα hdisc))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    imZetaMassiveTwoThirdsTruePlus_def]
  simp only [G]; ring

/-- Integrating the exact inner (`-`) branch `I₁ + I₂` limit over `Ω' ∈ [m, Ω]` gives
`imZetaMassiveTwoThirdsTrueMinus`. -/
theorem imZetaMassiveTwoThirdsTrueMinus_eq_integral {M Ω m α : ℝ}
    (hm : 0 < m) (hmΩ : m ≤ Ω) (_hΩM : Ω ≤ M) (hα : 0 < α) (hdisc : 8 * α * M ≤ 1) :
    (∫ Ω' in m..Ω,
        (Real.pi / (2 * α)) * (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω')))) =
      imZetaMassiveTwoThirdsTrueMinus M Ω m α := by
  let G : ℝ → ℝ :=
    fun Ω' ↦ (Real.pi / (2 * α)) * (-Ω' + Real.sqrt (1 - 8 * α * (M - Ω')) / (4 * α))
  have hderiv :
      ∀ Ω' ∈ Set.uIcc m Ω,
        HasDerivAt G ((Real.pi / (2 * α)) * (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω')))) Ω' := by
    intro Ω' hΩ'
    rw [Set.uIcc_of_le hmΩ] at hΩ'
    exact ((hasDerivAt_id Ω').neg.add
      (hasDerivAt_inv_sqrt_twoThirds_massive hα (by nlinarith [hΩ'.1]))).const_mul _
  have hint : IntervalIntegrable
      (fun Ω' ↦ (Real.pi / (2 * α)) * (-1 + 1 / Real.sqrt (1 - 8 * α * (M - Ω'))))
      volume m Ω :=
    (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_inv_sqrt_twoThirds_massive hm hmΩ hα hdisc))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    imZetaMassiveTwoThirdsTrueMinus_def]
  simp only [G]; ring

/-- Sign separation refuting the `w = -2 / 3` claimed massive action against the true `+`-branch
contour action across the entire physical parameter domain. -/
theorem massiveTwoThirds_truePlus_lt_zero_and_claimed_pos {M Ω m α : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M) (hdisc : 8 * α * M ≤ 1) :
    imZetaMassiveTwoThirdsTruePlus M Ω m α < 0 ∧
      0 < imZetaMassiveTwoThirdsClaimed M Ω m α := by
  have hmM : m < M := lt_trans hmΩ hΩM
  have hdiscMm : 0 ≤ 1 - 8 * α * (M - m) := by nlinarith
  have hsqrt : Real.sqrt (1 - 8 * α * (M - m)) < Real.sqrt (1 - 8 * α * (M - Ω)) :=
    Real.sqrt_lt_sqrt hdiscMm (by nlinarith)
  have hsum_pos :
      0 < (Ω - m) +
        (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * (M - m))) / (4 * α) :=
    add_pos (sub_pos.mpr hmΩ) (div_pos (sub_pos.mpr hsqrt) (by positivity))
  constructor
  · rw [imZetaMassiveTwoThirdsTruePlus_def]
    exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (div_pos Real.pi_pos (by positivity))) hsum_pos
  · rw [imZetaMassiveTwoThirdsClaimed_def]
    have hcoeff : 0 < (Real.pi / 2) * ((1 + α * m ^ 2) / 2) := by positivity
    rw [← mul_assoc]
    exact mul_pos hcoeff hsum_pos

/-- Case-2 refutation: the claimed `w = -2 / 3` massive action differs from the true
outer-branch (`+`) action across the entire physical domain. -/
theorem massiveTwoThirds_claimed_ne_truePlus {M Ω m α : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M) (hdisc : 8 * α * M ≤ 1) :
    imZetaMassiveTwoThirdsClaimed M Ω m α ≠ imZetaMassiveTwoThirdsTruePlus M Ω m α := by
  have h := massiveTwoThirds_truePlus_lt_zero_and_claimed_pos hα hm hmΩ hΩM hdisc
  exact (lt_trans h.1 h.2).ne'

/-- Case-2 refutation: the claimed `w = -2 / 3` massive tunneling probability differs from the
true outer-branch (`+`) tunneling probability across the entire physical domain. -/
theorem massiveTwoThirds_claimed_prob_ne_truePlus {M Ω m α : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M) (hdisc : 8 * α * M ≤ 1) :
    tunnelingProb (imZetaMassiveTwoThirdsClaimed M Ω m α) ≠
      tunnelingProb (imZetaMassiveTwoThirdsTruePlus M Ω m α) := by
  rw [tunnelingProb_def, tunnelingProb_def]
  intro heq
  exact massiveTwoThirds_claimed_ne_truePlus hα hm hmΩ hΩM hdisc
    (by linarith [Real.exp_injective heq])

private lemma tendsto_sqrt_one_sub_eight_mul (a : ℝ) :
    Tendsto (fun α : ℝ ↦ Real.sqrt (1 - 8 * α * a)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcont : ContinuousAt (fun α : ℝ ↦ Real.sqrt (1 - 8 * α * a)) 0 :=
    (by fun_prop : ContinuousAt (fun α : ℝ ↦ 1 - 8 * α * a) 0).sqrt
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma twoThirds_smallAlpha_sqrt_quot {M Ω m : ℝ}
    (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ),
      0 < α ∧ 0 < 1 - 8 * α * (M - Ω) ∧ 0 < 1 - 8 * α * (M - m) ∧
        (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * (M - m))) / (4 * α) =
          2 * (Ω - m) /
            (Real.sqrt (1 - 8 * α * (M - Ω)) + Real.sqrt (1 - 8 * α * (M - m))) := by
  have hM : 0 < M := lt_trans hm (lt_trans hmΩ hΩM)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr (by positivity : 0 < 8 * M))] with α hα
  have hα0 : 0 < α := hα.1
  have hdiscM : 8 * α * M < 1 := by
    have hmul : α * (8 * M) < 1 := (lt_div_iff₀ (by positivity : 0 < 8 * M)).mp hα.2
    linarith
  have hdiscMΩ : 0 < 1 - 8 * α * (M - Ω) := by nlinarith
  have hdiscMm : 0 < 1 - 8 * α * (M - m) := by nlinarith
  have hsq1 : Real.sqrt (1 - 8 * α * (M - Ω)) ^ 2 = 1 - 8 * α * (M - Ω) :=
    Real.sq_sqrt hdiscMΩ.le
  have hsq2 : Real.sqrt (1 - 8 * α * (M - m)) ^ 2 = 1 - 8 * α * (M - m) :=
    Real.sq_sqrt hdiscMm.le
  have hs12 : Real.sqrt (1 - 8 * α * (M - Ω)) + Real.sqrt (1 - 8 * α * (M - m)) ≠ 0 :=
    (add_pos (Real.sqrt_pos.mpr hdiscMΩ) (Real.sqrt_pos.mpr hdiscMm)).ne'
  refine ⟨hα0, hdiscMΩ, hdiscMm, ?_⟩
  field_simp [hα0.ne', hs12]
  linear_combination hsq1 - hsq2

/-- Small-`α` limit of the true inner-branch (`-`) `w = -2 / 3` massive action: it converges to the
mass-dependent Schwarzschild massive action `2 π (M Ω - Ω^2 / 2 - m M + m^2 / 2)`. -/
theorem massiveTwoThirds_smallAlpha_limit_trueMinus {M Ω m : ℝ}
    (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M) :
    Tendsto (fun α ↦ imZetaMassiveTwoThirdsTrueMinus M Ω m α) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * Real.pi * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2))) := by
  let s1 : ℝ → ℝ := fun α ↦ Real.sqrt (1 - 8 * α * (M - Ω))
  let s2 : ℝ → ℝ := fun α ↦ Real.sqrt (1 - 8 * α * (M - m))
  let g : ℝ → ℝ := fun α ↦
    (4 * Real.pi * (Ω - m) / (s1 α + s2 α)) * ((M - Ω) / (1 + s1 α) + (M - m) / (1 + s2 α))
  have heq : (fun α ↦ imZetaMassiveTwoThirdsTrueMinus M Ω m α) =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [twoThirds_smallAlpha_sqrt_quot hm hmΩ hΩM] with α ⟨hα0, h1, h2, hq⟩
    have hs1_pos : 0 < s1 α := Real.sqrt_pos.mpr h1
    have hs2_pos : 0 < s2 α := Real.sqrt_pos.mpr h2
    have hsq1 : s1 α ^ 2 = 1 - 8 * α * (M - Ω) := Real.sq_sqrt h1.le
    have hsq2 : s2 α ^ 2 = 1 - 8 * α * (M - m) := Real.sq_sqrt h2.le
    have hs12 : s1 α + s2 α ≠ 0 := (add_pos hs1_pos hs2_pos).ne'
    have h1s1 : 1 + s1 α ≠ 0 := by linarith
    have h1s2 : 1 + s2 α ≠ 0 := by linarith
    have h1m1 : 1 - s1 α = 8 * α * (M - Ω) / (1 + s1 α) := by
      field_simp [h1s1]; linear_combination -hsq1
    have h1m2 : 1 - s2 α = 8 * α * (M - m) / (1 + s2 α) := by
      field_simp [h1s2]; linear_combination -hsq2
    rw [imZetaMassiveTwoThirdsTrueMinus_def]
    calc
      (Real.pi / (2 * α)) * (-(Ω - m) + (s1 α - s2 α) / (4 * α))
          = (Real.pi / (2 * α)) * (-(Ω - m) + 2 * (Ω - m) / (s1 α + s2 α)) := by rw [hq]
      _ = (Real.pi / (2 * α)) * ((Ω - m) * ((1 - s1 α) + (1 - s2 α)) / (s1 α + s2 α)) := by
          congr 1; field_simp [hs12]; ring
      _ = (Real.pi / (2 * α)) *
            ((Ω - m) * (8 * α * (M - Ω) / (1 + s1 α) + 8 * α * (M - m) / (1 + s2 α)) /
              (s1 α + s2 α)) := by rw [h1m1, h1m2]
      _ = g α := by dsimp only [g]; field_simp [hα0.ne', hs12, h1s1, h1s2]; ring
  have hs1_lim := tendsto_sqrt_one_sub_eight_mul (M - Ω)
  have hs2_lim := tendsto_sqrt_one_sub_eight_mul (M - m)
  have hg_lim : Tendsto g (𝓝[>] (0 : ℝ))
      (𝓝 ((4 * Real.pi * (Ω - m) / (1 + 1)) * ((M - Ω) / (1 + 1) + (M - m) / (1 + 1)))) :=
    (tendsto_const_nhds.div (hs1_lim.add hs2_lim) (by norm_num)).mul
      ((tendsto_const_nhds.div (tendsto_const_nhds.add hs1_lim) (by norm_num)).add
        (tendsto_const_nhds.div (tendsto_const_nhds.add hs2_lim) (by norm_num)))
  have hval :
      (4 * Real.pi * (Ω - m) / (1 + 1)) * ((M - Ω) / (1 + 1) + (M - m) / (1 + 1)) =
        2 * Real.pi * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2) := by ring
  rw [hval] at hg_lim
  exact hg_lim.congr' heq.symm

/-- Small-`α` limit of the true inner-branch (`-`) `w = -2 / 3` massive tunneling probability:
it converges to the mass-dependent Schwarzschild tunneling probability
`exp (-4 π (M Ω - Ω^2 / 2 - m M + m^2 / 2))`. -/
theorem massiveTwoThirds_smallAlpha_limit_trueMinus_prob {M Ω m : ℝ}
    (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M) :
    Tendsto (fun α ↦ tunnelingProb (imZetaMassiveTwoThirdsTrueMinus M Ω m α)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-4 * Real.pi * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2)))) := by
  have hexp :
      Tendsto (fun α ↦ Real.exp (-2 * imZetaMassiveTwoThirdsTrueMinus M Ω m α)) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (-2 * (2 * Real.pi * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2))))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
      (massiveTwoThirds_smallAlpha_limit_trueMinus hm hmΩ hΩM)
  have hval :
      -2 * (2 * Real.pi * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2)) =
        -4 * Real.pi * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2) := by ring
  simpa [tunnelingProb_def, hval] using hexp

/-- Small-`α` limit of the claimed `w = -2 / 3` massive action: it converges to
`π / 2 * (Ω - m)` (corresponding to the claimed mass-independent `exp (-π (Ω - m))`). -/
theorem massiveTwoThirds_smallAlpha_limit_claimed {M Ω m : ℝ}
    (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M) :
    Tendsto (fun α ↦ imZetaMassiveTwoThirdsClaimed M Ω m α) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi / 2 * (Ω - m))) := by
  let s1 : ℝ → ℝ := fun α ↦ Real.sqrt (1 - 8 * α * (M - Ω))
  let s2 : ℝ → ℝ := fun α ↦ Real.sqrt (1 - 8 * α * (M - m))
  let g : ℝ → ℝ := fun α ↦
    (Real.pi / 2) * ((1 + α * m ^ 2) / 2 * ((Ω - m) + 2 * (Ω - m) / (s1 α + s2 α)))
  have heq : (fun α ↦ imZetaMassiveTwoThirdsClaimed M Ω m α) =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [twoThirds_smallAlpha_sqrt_quot hm hmΩ hΩM] with α ⟨_, _, _, hq⟩
    rw [imZetaMassiveTwoThirdsClaimed_def]
    dsimp only [g, s1, s2]
    rw [hq]
  have hs1_lim := tendsto_sqrt_one_sub_eight_mul (M - Ω)
  have hs2_lim := tendsto_sqrt_one_sub_eight_mul (M - m)
  have hfac_lim :
      Tendsto (fun α : ℝ ↦ (1 + α * m ^ 2) / 2) (𝓝[>] (0 : ℝ)) (𝓝 ((1 + 0 * m ^ 2) / 2)) :=
    (((tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)).div_const 2).mono_left
      nhdsWithin_le_nhds)
  have hg_lim : Tendsto g (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi / 2) * (((1 + 0 * m ^ 2) / 2) * ((Ω - m) + 2 * (Ω - m) / (1 + 1))))) :=
    tendsto_const_nhds.mul
      (hfac_lim.mul
        (tendsto_const_nhds.add (tendsto_const_nhds.div (hs1_lim.add hs2_lim) (by norm_num))))
  have hval :
      (Real.pi / 2) * (((1 + 0 * m ^ 2) / 2) * ((Ω - m) + 2 * (Ω - m) / (1 + 1))) =
        Real.pi / 2 * (Ω - m) := by ring
  rw [hval] at hg_lim
  exact hg_lim.congr' heq.symm

/-- Small-`α` limit of the claimed `w = -2 / 3` massive tunneling probability:
`exp (-π (Ω - m))`. -/
theorem massiveTwoThirds_smallAlpha_limit_claimed_prob {M Ω m : ℝ}
    (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M) :
    Tendsto (fun α ↦ tunnelingProb (imZetaMassiveTwoThirdsClaimed M Ω m α)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-Real.pi * (Ω - m)))) := by
  have hexp :
      Tendsto (fun α ↦ Real.exp (-2 * imZetaMassiveTwoThirdsClaimed M Ω m α)) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (-2 * (Real.pi / 2 * (Ω - m))))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
      (massiveTwoThirds_smallAlpha_limit_claimed hm hmΩ hΩM)
  have hval : -2 * (Real.pi / 2 * (Ω - m)) = -Real.pi * (Ω - m) := by ring
  simpa [tunnelingProb_def, hval] using hexp

/-- For any `(M, Ω, m)` with `0 < m < Ω < M` and `4 * (M - (Ω + m) / 2) ≠ 1`, the claimed
`w = -2 / 3` massive action differs from the true inner-branch (`-`) action for all sufficiently
small `α > 0`. -/
theorem massiveTwoThirds_claimed_ne_trueMinus_eventually {M Ω m : ℝ}
    (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M) (hne : 4 * (M - (Ω + m) / 2) ≠ 1) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ),
      imZetaMassiveTwoThirdsClaimed M Ω m α ≠ imZetaMassiveTwoThirdsTrueMinus M Ω m α := by
  have hlim_ne :
      Real.pi / 2 * (Ω - m) - 2 * Real.pi * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2) ≠ 0 := by
    intro heq
    have hdiff : Real.pi / 2 * (Ω - m) * (1 - 4 * (M - (Ω + m) / 2)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | hfac
    · exact (mul_pos (div_pos Real.pi_pos two_pos) (sub_pos.mpr hmΩ)).ne' h1
    · exact hne (by linarith)
  have hsub :=
    (massiveTwoThirds_smallAlpha_limit_claimed hm hmΩ hΩM).sub
      (massiveTwoThirds_smallAlpha_limit_trueMinus hm hmΩ hΩM)
  exact (hsub.eventually_ne hlim_ne).mono fun α h ↦ sub_ne_zero.mp h

/-- Explicit rational-square witness showing `imZetaMassiveTwoThirdsClaimed ≠
imZetaMassiveTwoThirdsTrueMinus` at `(M, Ω, m, α) = (1, 31 / 50, 7 / 25, 1 / 16)`. -/
theorem massiveTwoThirds_claimed_ne_trueMinus_witness :
    imZetaMassiveTwoThirdsClaimed 1 (31 / 50) (7 / 25) (1 / 16) ≠
      imZetaMassiveTwoThirdsTrueMinus 1 (31 / 50) (7 / 25) (1 / 16) := by
  have hs1 : Real.sqrt (1 - 8 * (1 / 16) * (1 - 31 / 50)) = 9 / 10 := by
    rw [show (1 - 8 * (1 / 16) * (1 - 31 / 50) : ℝ) = (9 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (1 - 8 * (1 / 16) * (1 - 7 / 25)) = 4 / 5 := by
    rw [show (1 - 8 * (1 / 16) * (1 - 7 / 25) : ℝ) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h1 : imZetaMassiveTwoThirdsClaimed 1 (31 / 50) (7 / 25) (1 / 16) =
      371813 / 2000000 * Real.pi := by
    rw [imZetaMassiveTwoThirdsClaimed_def, hs1, hs2]; ring
  have h2 : imZetaMassiveTwoThirdsTrueMinus 1 (31 / 50) (7 / 25) (1 / 16) =
      12 / 25 * Real.pi := by
    rw [imZetaMassiveTwoThirdsTrueMinus_def, hs1, hs2]; ring
  rw [h1, h2]
  intro heq
  linarith [Real.pi_pos]

/-- Explicit witness showing `tunnelingProb` of the claimed `w = -2 / 3` massive action differs
from that of the true inner-branch (`-`) action. -/
theorem massiveTwoThirds_claimed_prob_ne_trueMinus_witness :
    tunnelingProb (imZetaMassiveTwoThirdsClaimed 1 (31 / 50) (7 / 25) (1 / 16)) ≠
      tunnelingProb (imZetaMassiveTwoThirdsTrueMinus 1 (31 / 50) (7 / 25) (1 / 16)) := by
  rw [tunnelingProb_def, tunnelingProb_def]
  intro heq
  exact massiveTwoThirds_claimed_ne_trueMinus_witness (by linarith [Real.exp_injective heq])

/-- Setting `m = 0` in the true `w = -2 / 3` inner-branch massive action recovers the massless
action, whereas the claimed massive action drops by a factor of `1 / 2`. -/
theorem massiveTwoThirds_zero_mass_consistency (M Ω α : ℝ) :
    imZetaMassiveTwoThirdsTrueMinus M Ω 0 α = imZetaMasslessTwoThirdsTrueMinus M Ω α ∧
      imZetaMassiveTwoThirdsClaimed M Ω 0 α = imZetaMasslessTwoThirdsClaimed M Ω α / 2 := by
  rw [imZetaMassiveTwoThirdsTrueMinus_def, imZetaMasslessTwoThirdsTrueMinus_def,
    imZetaMassiveTwoThirdsClaimed_def, imZetaMasslessTwoThirdsClaimed_def]
  constructor
  · simp only [sub_zero]
  · simp only [sub_zero, mul_zero, zero_pow two_ne_zero, add_zero]; ring

/-- Non-vacuity witness showing the physical standing domain for `w = -2 / 3` massive tunneling is
nonempty and simultaneously witnesses all Case-2 refutations at `(1, 31 / 50, 7 / 25, 1 / 16)`. -/
theorem massiveTwoThirds_standing_nonvacuous :
    ∃ M Ω m α : ℝ,
      0 < α ∧ 0 < m ∧ m < Ω ∧ Ω < M ∧ 8 * α * M < 1 ∧
        imZetaMassiveTwoThirdsClaimed M Ω m α ≠ imZetaMassiveTwoThirdsTruePlus M Ω m α ∧
        imZetaMassiveTwoThirdsClaimed M Ω m α ≠ imZetaMassiveTwoThirdsTrueMinus M Ω m α := by
  refine ⟨1, 31 / 50, 7 / 25, 1 / 16, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, massiveTwoThirds_claimed_ne_trueMinus_witness⟩
  exact massiveTwoThirds_claimed_ne_truePlus (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end TwoThirds

end Papers.arxiv_2408_15711

end
