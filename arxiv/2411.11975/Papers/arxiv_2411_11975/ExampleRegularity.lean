module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Francisco J.
   Cruz-Zamorano, Luis Rodríguez-Piazza, "Examples in Discrete Iteration of Arbitrary Intervals
   of Slopes", arXiv:2411.11975, https://arxiv.org/abs/2411.11975v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2411_11975.AngularRegularity
public import Papers.arxiv_2411_11975.Basic
public import Papers.arxiv_2411_11975.HerglotzRepresentation
public import Papers.arxiv_2411_11975.MainTheorem
public import Papers.arxiv_2411_11975.SeriesConstruction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Herglotz Regularity and Moment Identity for the Arbitrary-Slope Examples

This module completes Section 2 remarks and Section 3 regularity results from `arXiv:2411.11975v1`:

1. **Full Domain of `p` and General Half-Plane Invariance**:
   - `slitPlane_shifted_eq_compl_Iic` and `differentiableOn_seriesMap_compl_Iic`, identifying
     `{z : ℂ | z + γ₀ ∈ slitPlane}` with `ℂ \ (-∞, -γ₀]`.
   - `perturbedIdMap_mapsTo_halfPlane`, showing `F(H) ⊆ H` for every open half-plane
     `H ⊆ ℂ \ (-∞, 0]` containing `openCone θ`.
2. **Proposition 3.3**:
   - `herglotz_measure_eq_withDensity_conjugatedSlopeMap`: the Herglotz measure `μ` of
     `f = conjugatedSlopeMap a b P` is absolutely continuous with respect to Lebesgue measure on `ℝ`
     with density `(1 / π) * Im(f(t) - t) / (1 + t^2)`.
   - `integrable_abs_and_beta_eq_integral_conjugatedSlopeMap` and `regularity_example_slope`:
     under the summability condition `\label{cond:sum-for-l1}` (`HasLogAndInvEpsSummable P`),
     `∫ |t| ∂μ < ∞` and `β = ∫ t ∂μ`.
3. **Second-Order Angular Regularity Corollary & Intended-Domain Non-Vacuity**:
   - `isAngularClassAt_two_conjugatedSlopeMap` and `exists_regular_arbitrary_slope_example`,
     showing that the Cayley-conjugated disc self-map of `f` belongs to `C_A^2(τ)` for every
     `τ ∈ ∂𝔻`.
   - `intended_domain_nonvacuity`, witnessing simultaneous satisfaction of all Section 2–3
     hypotheses and conclusions on `[π / 6, π / 3]`.

## Main declarations

* `Papers.arxiv_2411_11975.slitPlane_shifted_eq_compl_Iic`,
  `Papers.arxiv_2411_11975.differentiableOn_seriesMap_compl_Iic`,
  `Papers.arxiv_2411_11975.perturbedIdMap_mapsTo_halfPlane`.
* `Papers.arxiv_2411_11975.herglotz_measure_eq_withDensity_conjugatedSlopeMap`,
  `Papers.arxiv_2411_11975.integrable_abs_and_beta_eq_integral_conjugatedSlopeMap`,
  `Papers.arxiv_2411_11975.regularity_example_slope`.
* `Papers.arxiv_2411_11975.isAngularClassAt_two_conjugatedSlopeMap`,
  `Papers.arxiv_2411_11975.exists_regular_arbitrary_slope_example`,
  `Papers.arxiv_2411_11975.intended_domain_nonvacuity`.

## Source correspondence

* Section 2 (`arXiv:2411.11975v1`): `\label{remark:p-is-holomorphic}`,
  `\label{remark:F-self-map}`.
* Section 3 (`arXiv:2411.11975v1`): `\label{prop:regularity-example-slope}`, and the `C_A^2(τ)`
  regularity consequence.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal Real UpperHalfPlane

namespace Papers.arxiv_2411_11975

/-! ### Full Slit Domain and General Half-Plane Invariance (Remarks 2.3 and 2.4) -/

/-- The shifted slit plane `{z : ℂ | z + r ∈ Complex.slitPlane}` equals `ℂ \ (-∞, -r]`. -/
theorem slitPlane_shifted_eq_compl_Iic (r : ℝ) :
    {z : ℂ | z + (r : ℂ) ∈ Complex.slitPlane} = ((↑) '' Iic (-r))ᶜ := by
  ext z
  rw [mem_ofPred_eq, Complex.mem_slitPlane_iff, mem_compl_iff, mem_image]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero, mem_Iic, not_exists, not_and]
  constructor
  · rintro (hre | him) x hx heq
    · have h1 : (x : ℂ).re = z.re := congrArg Complex.re heq
      simp only [ofReal_re] at h1
      linarith
    · have h2 : (x : ℂ).im = z.im := congrArg Complex.im heq
      simp only [ofReal_im] at h2
      exact him h2.symm
  · intro hno
    by_cases him : z.im = 0
    · left
      by_contra hle
      push Not at hle
      refine hno z.re (by linarith) ?_
      exact Complex.ext rfl him.symm
    · exact Or.inr him

/-- **Remark 2.3**: `seriesMap P` is holomorphic on
`ℂ \ (-∞, -γ₀]`. -/
theorem differentiableOn_seriesMap_compl_Iic {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) :
    DifferentiableOn ℂ (seriesMap P) ((↑) '' Iic (-P.γ 0))ᶜ := by
  rw [← slitPlane_shifted_eq_compl_Iic (P.γ 0)]
  exact differentiableOn_seriesMap_slitPlane_shifted hθ P

/-- **Remark 2.4**: for any open half-plane `H ⊆ Complex.slitPlane`
containing `openCone θ`, the perturbed identity `perturbedIdMap P` maps `H` into itself. -/
theorem perturbedIdMap_mapsTo_halfPlane {θ φ c : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (H : Set ℂ)
    (hH_eq : H = {z : ℂ | c < (Complex.exp (Complex.I * (φ : ℂ)) * z).im})
    (hH_sub : H ⊆ Complex.slitPlane) (hcone_sub : openCone θ ⊆ H)
    (P : SlopeSeriesParams θ) :
    MapsTo (perturbedIdMap P) H H := by
  set ξ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have him_nonneg : ∀ v ∈ openCone θ, 0 ≤ (ξ * v).im := by
    intro v hv
    by_contra hneg
    push Not at hneg
    let t : ℝ := (|c| + 1) / (-(ξ * v).im)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have htv_cone : (t : ℂ) * v ∈ openCone θ := by
      rw [mem_openCone_iff] at hv ⊢
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') hv.1, ?_⟩
      rw [Complex.arg_real_mul v ht_pos]
      exact hv.2
    have htv_H : (t : ℂ) * v ∈ H := hcone_sub htv_cone
    rw [hH_eq, mem_ofPred_eq] at htv_H
    have him_eq : (ξ * ((t : ℂ) * v)).im = t * (ξ * v).im := by
      have hcomm : ξ * ((t : ℂ) * v) = (t : ℂ) * (ξ * v) := by ring
      rw [hcomm, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have hval : t * (ξ * v).im = -(|c| + 1) := by
      dsimp only [t]
      have hne : (ξ * v).im ≠ 0 := hneg.ne
      field_simp [hne]
    rw [him_eq, hval] at htv_H
    linarith [neg_abs_le c]
  have him_pos : ∀ u ∈ openCone θ, 0 < (ξ * u).im := by
    intro u hu
    refine lt_of_le_of_ne (him_nonneg u hu) fun heq0 ↦ ?_
    have hu_cone := (mem_openCone_iff_re_pos_and_abs_im_lt hθ).mp hu
    have htan_pos : 0 < Real.tan θ := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    let ε : ℝ := (u.re * Real.tan θ - |u.im|) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith [hu_cone.2]
    have hu_plus_I : u + (ε : ℂ) * I ∈ openCone θ := by
      rw [mem_openCone_iff_re_pos_and_abs_im_lt hθ]
      simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im]
      refine ⟨hu_cone.1, ?_⟩
      calc |u.im + ε| ≤ |u.im| + |ε| := abs_add_le _ _
        _ = |u.im| + ε := by rw [abs_of_pos hε_pos]
        _ < u.re * Real.tan θ := by dsimp only [ε]; linarith [hu_cone.2]
    have hu_minus_I : u - (ε : ℂ) * I ∈ openCone θ := by
      rw [mem_openCone_iff_re_pos_and_abs_im_lt hθ]
      simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        sub_zero, sub_im, mul_im, add_zero]
      refine ⟨hu_cone.1, ?_⟩
      calc |u.im - ε| ≤ |u.im| + |ε| := abs_sub _ _
        _ = |u.im| + ε := by rw [abs_of_pos hε_pos]
        _ < u.re * Real.tan θ := by dsimp only [ε]; linarith [hu_cone.2]
    have hre_nonneg : 0 ≤ ε * ξ.re := by
      have h := him_nonneg _ hu_plus_I
      have him1 : (ξ * (u + (ε : ℂ) * I)).im = (ξ * u).im + ε * ξ.re := by
        rw [mul_add, add_im]
        congr 1
        simp only [mul_im, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        ring
      linarith
    have hre_nonpos : 0 ≤ -(ε * ξ.re) := by
      have h := him_nonneg _ hu_minus_I
      have him2 : (ξ * (u - (ε : ℂ) * I)).im = (ξ * u).im - ε * ξ.re := by
        rw [mul_sub, sub_im]
        congr 1
        simp only [mul_im, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        ring
      linarith
    have hξ_re : ξ.re = 0 := by nlinarith
    let δ : ℝ := (u.re - |u.im| / Real.tan θ) / 2
    have hlt_tan : |u.im| / Real.tan θ < u.re := (div_lt_iff₀ htan_pos).mpr hu_cone.2
    have hnn_tan : 0 ≤ |u.im| / Real.tan θ := by positivity
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hu_plus_R : u + (δ : ℂ) ∈ openCone θ := by
      rw [mem_openCone_iff_re_pos_and_abs_im_lt hθ]
      simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
      refine ⟨by linarith [hu_cone.1], (div_lt_iff₀ htan_pos).mp (by dsimp only [δ]; linarith)⟩
    have hu_minus_R : u - (δ : ℂ) ∈ openCone θ := by
      rw [mem_openCone_iff_re_pos_and_abs_im_lt hθ]
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
      refine ⟨by dsimp only [δ]; linarith, (div_lt_iff₀ htan_pos).mp (by dsimp only [δ]; linarith)⟩
    have him_nonneg' : 0 ≤ δ * ξ.im := by
      have h := him_nonneg _ hu_plus_R
      have him1 : (ξ * (u + (δ : ℂ))).im = (ξ * u).im + δ * ξ.im := by
        rw [mul_add, add_im]
        congr 1
        simp only [mul_im, ofReal_re, ofReal_im, mul_zero]
        ring
      linarith
    have him_nonpos' : 0 ≤ -(δ * ξ.im) := by
      have h := him_nonneg _ hu_minus_R
      have him2 : (ξ * (u - (δ : ℂ))).im = (ξ * u).im - δ * ξ.im := by
        rw [mul_sub, sub_im]
        congr 1
        simp only [mul_im, ofReal_re, ofReal_im, mul_zero]
        ring
      linarith
    have hξ_im : ξ.im = 0 := by nlinarith
    have hξ0 : ξ = 0 := Complex.ext hξ_re hξ_im
    exact Complex.exp_ne_zero _ hξ0
  intro z hz
  have hz_slit : z ∈ Complex.slitPlane := hH_sub hz
  have hp_cone : seriesMap P z ∈ openCone θ := seriesMap_mapsTo_openCone hθ P hz_slit
  have hp_im : 0 < (ξ * seriesMap P z).im := him_pos _ hp_cone
  rw [hH_eq, mem_ofPred_eq] at hz ⊢
  rw [perturbedIdMap_def, mul_add, add_im]
  linarith

/-! ### Proposition 3.3: Herglotz Density and First Moment Identity -/

private lemma half_sub_mem_Ioo' {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi)
    (hne : ¬(a = 0 ∧ b = Real.pi)) :
    (b - a) / 2 ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  refine ⟨by linarith, ?_⟩
  have hlt : b - a < Real.pi := by
    by_contra hge
    push Not at hge
    exact hne ⟨by linarith, by linarith⟩
  linarith

private lemma add_half_sub_mem_Ioo' {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    a + (b - a) / 2 ∈ Ioo (0 : ℝ) Real.pi :=
  ⟨by linarith, by linarith⟩

/-- **Proposition 3.3 (Part 1)**:
For any parameters `P : SlopeSeriesParams ((b - a) / 2)` (`0 ≤ a < b ≤ π`, `[a, b] ≠ [0, π]`),
if `f = conjugatedSlopeMap a b P` is represented by `(β, μ)`, then `μ` is absolutely continuous
with respect to Lebesgue measure on `ℝ` with density `(1 / π) * Im(f(t) - t) / (1 + t^2)`. -/
theorem herglotz_measure_eq_withDensity_conjugatedSlopeMap {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2)) {β : ℝ} {μ : Measure ℝ}
    (hrep : IsRepresentedByPair (conjugatedSlopeMap a b P) β μ) :
    μ = volume.withDensity
        (fun t : ℝ ↦ ENNReal.ofReal
          ((conjugatedSlopeMap a b P (t : ℂ) - (t : ℂ)).im / (Real.pi * (1 + t ^ 2)))) ∧
      μ ≪ volume := by
  refine herglotz_measure_eq_withDensity_of_bounded_continuousOn
    (isUHPSelfMap_conjugatedSlopeMap ha hab hb hne P)
    hrep
    (continuousOn_conjugatedSlopeMap_sub_id ha hab hb hne P)
    ⟨(Real.sin (a + (b - a) / 2))⁻¹ * ∑' k, P.a k / P.γ k ^ P.ε k,
      fun z hz ↦ norm_conjugatedSlopeMap_sub_id_le ha hab hb hne P (subset_closure hz)⟩
    (fun z hz ↦ (im_conjugatedSlopeMap_sub_id_pos ha hab hb hne P hz).le)

private lemma ofReal_mem_closure_upperHalfPlaneSet (t : ℝ) :
    (t : ℂ) ∈ closure UpperHalfPlane.upperHalfPlaneSet := by
  refine mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦ (t : ℂ) + (((n : ℝ) + 1)⁻¹ : ℝ) * I,
    fun n ↦ ?_, ?_⟩
  · change 0 < ((t : ℂ) + (((n : ℝ) + 1)⁻¹ : ℝ) * I).im
    simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one,
      add_zero]
    positivity
  · have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      calc ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
        _ < ε := hN
    simpa using tendsto_const_nhds.add
      ((Complex.continuous_ofReal.tendsto 0).comp hlim |>.mul_const I)

private lemma lintegral_abs_div_one_add_sq_Icc {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫⁻ t in Icc (-γ) γ, ENNReal.ofReal (|t| / (1 + t ^ 2)) =
      ENNReal.ofReal (Real.log (1 + γ ^ 2)) := by
  have hint_pos : ∫ t in (0 : ℝ)..γ, t / (1 + t ^ 2) = (1 / 2 : ℝ) * Real.log (1 + γ ^ 2) := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) γ,
        HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + x ^ 2)) (t / (1 + t ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ((2 * t) / (1 + t ^ 2)) t :=
        h1.log (by positivity)
      have h3 := h2.const_mul (1 / 2 : ℝ)
      convert h3 using 1
      ring
    have hcont : Continuous (fun t : ℝ ↦ t / (1 + t ^ 2)) :=
      continuous_id.div (by fun_prop) (fun t ↦ by positivity)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 γ)
    simpa using hftc
  have hint_full : ∫ t in Icc (-γ) γ, |t| / (1 + t ^ 2) = Real.log (1 + γ ^ 2) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hcont : Continuous (fun t : ℝ ↦ |t| / (1 + t ^ 2)) :=
      continuous_abs.div (by fun_prop) (fun t ↦ by positivity)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-γ) 0)
      (hcont.intervalIntegrable (μ := volume) 0 γ)).symm
    have hright : ∫ t in (0 : ℝ)..γ, |t| / (1 + t ^ 2) = (1 / 2 : ℝ) * Real.log (1 + γ ^ 2) := by
      rw [← hint_pos]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hγ] at ht
      rw [abs_of_nonneg ht.1]
    have hleft : ∫ t in (-γ)..0, |t| / (1 + t ^ 2) = (1 / 2 : ℝ) * Real.log (1 + γ ^ 2) := by
      have hneg := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ |t| / (1 + t ^ 2)) (a := 0) (b :=
        γ)
      simp only [neg_zero, abs_neg, neg_sq] at hneg
      rw [← hneg, hright]
    linarith
  have hnonneg : ∀ t ∈ Icc (-γ) γ, 0 ≤ |t| / (1 + t ^ 2) := fun t _ ↦ by positivity
  have hint_on : IntegrableOn (fun t : ℝ ↦ |t| / (1 + t ^ 2)) (Icc (-γ) γ) := by
    have hcont : Continuous (fun t : ℝ ↦ |t| / (1 + t ^ 2)) :=
      continuous_abs.div (by fun_prop) (fun t ↦ by positivity)
    exact hcont.continuousOn.integrableOn_Icc
  rw [← hint_full]
  exact (ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem
    measurableSet_Icc hnonneg)).symm

private lemma lintegral_abs_rpow_tail_le {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∫⁻ t in {t : ℝ | γ < |t|}, ENNReal.ofReal (|t| / ((1 + t ^ 2) * |t| ^ ε)) ≤
      ENNReal.ofReal (2 / (ε * γ ^ ε)) := by
  have hset : {t : ℝ | γ < |t|} = Iio (-γ) ∪ Ioi γ := by
    ext t
    simp only [mem_ofPred_eq, lt_abs, lt_neg, mem_union, mem_Iio, mem_Ioi, or_comm]
  rw [hset]
  have hle_sum :
      ∫⁻ t in Iio (-γ) ∪ Ioi γ, ENNReal.ofReal (|t| / ((1 + t ^ 2) * |t| ^ ε)) ≤
        (∫⁻ t in Iio (-γ), ENNReal.ofReal (|t| / ((1 + t ^ 2) * |t| ^ ε))) +
          (∫⁻ t in Ioi γ, ENNReal.ofReal (|t| / ((1 + t ^ 2) * |t| ^ ε))) :=
    lintegral_union_le _ _ _
  have hIoi_eq :
      ∫⁻ t in Ioi γ, ENNReal.ofReal (t ^ (-(1 + ε))) = ENNReal.ofReal (1 / (ε * γ ^ ε)) := by
    have hlt : -(1 + ε) < -1 := by linarith
    have hint_on : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 + ε))) (Ioi γ) :=
      integrableOn_Ioi_rpow_of_lt hlt hγ
    have hint_val : ∫ t in Ioi γ, t ^ (-(1 + ε)) = 1 / (ε * γ ^ ε) := by
      rw [integral_Ioi_rpow_of_lt hlt hγ]
      have h1 : -(1 + ε) + 1 = -ε := by ring
      rw [h1, Real.rpow_neg hγ.le]
      field_simp [hε.ne']
    rw [← hint_val]
    exact (ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem
      measurableSet_Ioi fun t ht ↦ Real.rpow_nonneg (hγ.trans ht).le _)).symm
  have hpos_part :
      ∫⁻ t in Ioi γ, ENNReal.ofReal (|t| / ((1 + t ^ 2) * |t| ^ ε)) ≤
        ENNReal.ofReal (1 / (ε * γ ^ ε)) := by
    rw [← hIoi_eq]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem
      measurableSet_Ioi fun t ht ↦ ENNReal.ofReal_le_ofReal ?_)
    have ht_pos : 0 < t := hγ.trans ht
    rw [abs_of_pos ht_pos]
    have h1t : t ^ 2 * t ^ ε ≤ (1 + t ^ 2) * t ^ ε :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht_pos.le _)
    have hdiv : t / ((1 + t ^ 2) * t ^ ε) ≤ t / (t ^ 2 * t ^ ε) :=
      div_le_div_of_nonneg_left ht_pos.le (mul_pos (sq_pos_of_pos ht_pos)
        (Real.rpow_pos_of_pos ht_pos _)) h1t
    have hrpow : t / (t ^ 2 * t ^ ε) = t ^ (-(1 + ε)) := by
      rw [show -(1 + ε) = (1 : ℝ) - (2 + ε) by ring, Real.rpow_sub ht_pos, Real.rpow_one,
        Real.rpow_add ht_pos, Real.rpow_two]
    linarith
  have hneg_part :
      ∫⁻ t in Iio (-γ), ENNReal.ofReal (|t| / ((1 + t ^ 2) * |t| ^ ε)) ≤
        ENNReal.ofReal (1 / (ε * γ ^ ε)) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hcomp :
        ∫⁻ t in Iio (-γ), ENNReal.ofReal ((-t) ^ (-(1 + ε))) =
          ∫⁻ t in Ioi γ, ENNReal.ofReal (t ^ (-(1 + ε))) := by
      rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
        ← hmp.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
      congr 1
      ext t
      by_cases ht : γ < t
      · have hnt : -t < -γ := by linarith
        simp [ht, hnt]
      · have hnt : ¬(-t < -γ) := by linarith
        simp [ht, hnt]
    rw [← hIoi_eq, ← hcomp]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem
      measurableSet_Iio fun t ht ↦ ENNReal.ofReal_le_ofReal ?_)
    have ht_neg : t < 0 := ht.trans (neg_lt_zero.mpr hγ)
    have hnt_pos : 0 < -t := neg_pos.mpr ht_neg
    rw [abs_of_neg ht_neg]
    have h1t : (-t) ^ 2 * (-t) ^ ε ≤ (1 + t ^ 2) * (-t) ^ ε :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hnt_pos.le _)
    have hdiv : (-t) / ((1 + t ^ 2) * (-t) ^ ε) ≤ (-t) / ((-t) ^ 2 * (-t) ^ ε) :=
      div_le_div_of_nonneg_left hnt_pos.le (mul_pos (sq_pos_of_pos hnt_pos)
        (Real.rpow_pos_of_pos hnt_pos _)) h1t
    have hrpow : (-t) / ((-t) ^ 2 * (-t) ^ ε) = (-t) ^ (-(1 + ε)) := by
      rw [show -(1 + ε) = (1 : ℝ) - (2 + ε) by ring, Real.rpow_sub hnt_pos, Real.rpow_one,
        Real.rpow_add hnt_pos, Real.rpow_two]
    linarith
  calc
    ∫⁻ t in Iio (-γ) ∪ Ioi γ, ENNReal.ofReal (|t| / ((1 + t ^ 2) * |t| ^ ε))
        ≤ (∫⁻ t in Iio (-γ), ENNReal.ofReal (|t| / ((1 + t ^ 2) * |t| ^ ε))) +
            (∫⁻ t in Ioi γ, ENNReal.ofReal (|t| / ((1 + t ^ 2) * |t| ^ ε))) := hle_sum
    _ ≤ ENNReal.ofReal (1 / (ε * γ ^ ε)) + ENNReal.ofReal (1 / (ε * γ ^ ε)) :=
        add_le_add hneg_part hpos_part
    _ = ENNReal.ofReal (2 / (ε * γ ^ ε)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Proposition 3.3 (Part 2)**:
Under `\label{cond:sum-for-l1}` (`HasLogAndInvEpsSummable P`), the Herglotz measure `μ` of
`f = conjugatedSlopeMap a b P` satisfies `∫ |t| ∂μ < ∞` and `β = ∫ t ∂μ`. -/
theorem integrable_abs_and_beta_eq_integral_conjugatedSlopeMap {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2)) (hsum : HasLogAndInvEpsSummable P)
    {β : ℝ} {μ : Measure ℝ}
    (hrep : IsRepresentedByPair (conjugatedSlopeMap a b P) β μ) :
    Integrable (fun t : ℝ ↦ |t|) μ ∧ β = ∫ t : ℝ, t ∂μ := by
  have hθ := half_sub_mem_Ioo' ha hab hb hne
  have hφ := add_half_sub_mem_Ioo' ha hab hb
  let θ : ℝ := (b - a) / 2
  let φ : ℝ := a + θ
  set ξ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hξ_norm : ‖ξ‖ = 1 := Complex.norm_exp_I_mul_ofReal φ
  have hξ_mul_conj : ξ * starRingEnd ℂ ξ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ_norm]
    norm_num
  have hξ_eq : ξ = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I := by
    dsimp only [ξ]
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hsin_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
  set cφ : ℝ := 1 - |Real.cos φ|
  have hcφ_pos : 0 < cφ := by
    have habs : |Real.cos φ| < 1 := by
      rw [← Real.sqrt_sq_eq_abs]
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      have h1 := Real.cos_sq_add_sin_sq φ
      nlinarith [sq_pos_of_pos hsin_pos]
    dsimp only [cφ]; linarith
  have hcφ_le1 : cφ ≤ 1 := by
    dsimp only [cφ]; linarith [abs_nonneg (Real.cos φ)]
  set Mφ : ℝ := max ((Real.sin φ)⁻¹) (cφ⁻¹)
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le (inv_pos.mpr hsin_pos) (le_max_left _ _)
  have hsin_inv_le : (Real.sin φ)⁻¹ ≤ Mφ := le_max_left _ _
  have hcφ_inv_le : cφ⁻¹ ≤ Mφ := le_max_right _ _
  have hμ_ac := (herglotz_measure_eq_withDensity_conjugatedSlopeMap ha hab hb hne P hrep).1
  let vstar : ℝ → ℝ := fun t ↦ (conjugatedSlopeMap a b P (t : ℂ) - (t : ℂ)).im
  have hvstar_cont : Continuous vstar := by
    refine (Complex.continuous_im.comp_continuousOn
      (continuousOn_conjugatedSlopeMap_sub_id ha hab hb hne P)).comp_continuous
      Complex.continuous_ofReal ofReal_mem_closure_upperHalfPlaneSet
  have hterm_le : ∀ (k : ℕ) (t : ℝ),
      (|t| / (Real.pi * (1 + t ^ 2))) * ‖seriesTerm P k (starRingEnd ℂ ξ * (t : ℂ))‖ ≤
        (Mφ / Real.pi) *
          ((Icc (-P.γ k) (P.γ k)).indicator
              (fun x : ℝ ↦ (|x| / (1 + x ^ 2)) * (P.a k / P.γ k ^ P.ε k)) t +
            {x : ℝ | P.γ k < |x|}.indicator
              (fun x : ℝ ↦ (|x| / ((1 + x ^ 2) * |x| ^ P.ε k)) * P.a k) t) := by
    intro k t
    rw [norm_seriesTerm]
    have hnorm_shift :
        ‖starRingEnd ℂ ξ * (t : ℂ) + (P.γ k : ℂ)‖ = ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ := by
      calc ‖starRingEnd ℂ ξ * (t : ℂ) + (P.γ k : ℂ)‖
          = ‖ξ‖ * ‖starRingEnd ℂ ξ * (t : ℂ) + (P.γ k : ℂ)‖ := by rw [hξ_norm, one_mul]
        _ = ‖ξ * (starRingEnd ℂ ξ * (t : ℂ) + (P.γ k : ℂ))‖ := (norm_mul _ _).symm
        _ = ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ := by
            congr 1; rw [mul_add, ← mul_assoc, hξ_mul_conj, one_mul]
    rw [hnorm_shift]
    have hε_pos : 0 < P.ε k := P.ε_pos k
    have hε_lt1 : P.ε k < 1 := P.ε_lt_one hθ.2 k
    have hγ_pos : 0 < P.γ k := P.γ_pos k
    have ha_pos : 0 < P.a k := P.a_pos k
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h1t_pos : 0 < 1 + t ^ 2 := by positivity
    by_cases ht_le : |t| ≤ P.γ k
    · have ht_mem : t ∈ Icc (-P.γ k) (P.γ k) := abs_le.mp ht_le
      have ht_not : t ∉ {x : ℝ | P.γ k < |x|} := by simp [not_lt.mpr ht_le]
      rw [indicator_of_mem ht_mem, indicator_of_notMem ht_not, add_zero]
      have hlb : P.γ k * Real.sin φ ≤ ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ := by
        have him_eq : ((t : ℂ) + ξ * (P.γ k : ℂ)).im = P.γ k * Real.sin φ := by
          rw [hξ_eq]
          simp only [add_im, ofReal_im, zero_add, add_mul, mul_im, ofReal_re, I_re, mul_zero,
            I_im, mul_one, add_zero, zero_mul]
          ring
        calc P.γ k * Real.sin φ = |((t : ℂ) + ξ * (P.γ k : ℂ)).im| := by
              rw [him_eq, abs_of_pos (mul_pos hγ_pos hsin_pos)]
          _ ≤ ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ := Complex.abs_im_le_norm _
      have hpow : (P.γ k * Real.sin φ) ^ P.ε k ≤ ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ ^ P.ε k :=
        Real.rpow_le_rpow (mul_pos hγ_pos hsin_pos).le hlb hε_pos.le
      have hsin_rpow : Real.sin φ ≤ (Real.sin φ) ^ P.ε k := by
        calc Real.sin φ = (Real.sin φ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.sin φ) ^ P.ε k :=
              Real.rpow_le_rpow_of_exponent_ge hsin_pos hsin_le1 hε_lt1.le
      have hterm_sin :
          P.a k / ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ ^ P.ε k ≤
            Mφ * (P.a k / P.γ k ^ P.ε k) := by
        calc P.a k / ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ ^ P.ε k
            ≤ P.a k / (P.γ k * Real.sin φ) ^ P.ε k :=
              div_le_div_of_nonneg_left ha_pos.le
                (Real.rpow_pos_of_pos (mul_pos hγ_pos hsin_pos) _) hpow
          _ = P.a k / (P.γ k ^ P.ε k * (Real.sin φ) ^ P.ε k) := by
              rw [Real.mul_rpow hγ_pos.le hsin_pos.le]
          _ ≤ P.a k / (P.γ k ^ P.ε k * Real.sin φ) :=
              div_le_div_of_nonneg_left ha_pos.le
                (mul_pos (P.γ_rpow_ε_pos k) hsin_pos)
                (mul_le_mul_of_nonneg_left hsin_rpow (P.γ_rpow_ε_pos k).le)
          _ = (Real.sin φ)⁻¹ * (P.a k / P.γ k ^ P.ε k) := by field_simp
          _ ≤ Mφ * (P.a k / P.γ k ^ P.ε k) :=
              mul_le_mul_of_nonneg_right hsin_inv_le
                (div_nonneg ha_pos.le (P.γ_rpow_ε_pos k).le)
      have hpref_nn : 0 ≤ |t| / (Real.pi * (1 + t ^ 2)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hterm_sin hpref_nn
      have hrew1 : |t| / (Real.pi * (1 + t ^ 2)) * (Mφ * (P.a k / P.γ k ^ P.ε k)) =
          (Mφ / Real.pi) * ((|t| / (1 + t ^ 2)) * (P.a k / P.γ k ^ P.ε k)) := by
        field_simp [hpi_pos.ne', h1t_pos.ne']
      linarith
    · push Not at ht_le
      have ht_mem : t ∈ {x : ℝ | P.γ k < |x|} := ht_le
      have ht_not : t ∉ Icc (-P.γ k) (P.γ k) := fun h ↦ lt_irrefl _ (ht_le.trans_le (abs_le.mpr h))
      rw [indicator_of_notMem ht_not, indicator_of_mem ht_mem, zero_add]
      have ht_abs_pos : 0 < |t| := hγ_pos.trans ht_le
      have hlb : cφ * |t| ≤ ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ := by
        have hre_eq : ((t : ℂ) + ξ * (P.γ k : ℂ)).re = t + Real.cos φ * P.γ k := by
          rw [hξ_eq]
          simp only [add_re, ofReal_re, add_mul, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, zero_mul]
          ring
        have htri := norm_sub_norm_le (t : ℂ) (-((Real.cos φ * P.γ k : ℝ) : ℂ))
        rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hγ_pos] at htri
        have h1 : cφ * |t| ≤ |t| - |Real.cos φ| * P.γ k := by
          dsimp only [cφ]
          nlinarith [abs_nonneg (Real.cos φ)]
        calc cφ * |t| ≤ |t| - |Real.cos φ| * P.γ k := h1
          _ ≤ ‖(t : ℂ) + ((Real.cos φ * P.γ k : ℝ) : ℂ)‖ := htri
          _ = |(t + Real.cos φ * P.γ k : ℝ)| := by
              rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
          _ = |((t : ℂ) + ξ * (P.γ k : ℂ)).re| := by rw [hre_eq]
          _ ≤ ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ := Complex.abs_re_le_norm _
      have hpow : (cφ * |t|) ^ P.ε k ≤ ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ ^ P.ε k :=
        Real.rpow_le_rpow (mul_pos hcφ_pos ht_abs_pos).le hlb hε_pos.le
      have hcφ_rpow : cφ ≤ cφ ^ P.ε k := by
        calc cφ = cφ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ cφ ^ P.ε k := Real.rpow_le_rpow_of_exponent_ge hcφ_pos hcφ_le1 hε_lt1.le
      have ht_rpow_pos : 0 < |t| ^ P.ε k := Real.rpow_pos_of_pos ht_abs_pos _
      have hterm_cφ :
          P.a k / ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ ^ P.ε k ≤
            Mφ * (P.a k / |t| ^ P.ε k) := by
        calc P.a k / ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ ^ P.ε k
            ≤ P.a k / (cφ * |t|) ^ P.ε k :=
              div_le_div_of_nonneg_left ha_pos.le
                (Real.rpow_pos_of_pos (mul_pos hcφ_pos ht_abs_pos) _) hpow
          _ = P.a k / (cφ ^ P.ε k * |t| ^ P.ε k) := by
              rw [Real.mul_rpow hcφ_pos.le ht_abs_pos.le]
          _ ≤ P.a k / (cφ * |t| ^ P.ε k) :=
              div_le_div_of_nonneg_left ha_pos.le (mul_pos hcφ_pos ht_rpow_pos)
                (mul_le_mul_of_nonneg_right hcφ_rpow ht_rpow_pos.le)
          _ = cφ⁻¹ * (P.a k / |t| ^ P.ε k) := by field_simp
          _ ≤ Mφ * (P.a k / |t| ^ P.ε k) :=
              mul_le_mul_of_nonneg_right hcφ_inv_le (div_nonneg ha_pos.le ht_rpow_pos.le)
      have hpref_nn : 0 ≤ |t| / (Real.pi * (1 + t ^ 2)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hterm_cφ hpref_nn
      have hrew1 : |t| / (Real.pi * (1 + t ^ 2)) * (Mφ * (P.a k / |t| ^ P.ε k)) =
          (Mφ / Real.pi) * ((|t| / ((1 + t ^ 2) * |t| ^ P.ε k)) * P.a k) := by
        field_simp [hpi_pos.ne', h1t_pos.ne', ht_rpow_pos.ne']
      linarith
  have hvstar_pointwise : ∀ t : ℝ,
      ENNReal.ofReal (vstar t / (Real.pi * (1 + t ^ 2))) * ENNReal.ofReal |t| ≤
        ENNReal.ofReal (Mφ / Real.pi) *
          ∑' k : ℕ,
            (ENNReal.ofReal ((Icc (-P.γ k) (P.γ k)).indicator
                (fun x : ℝ ↦ (|x| / (1 + x ^ 2)) * (P.a k / P.γ k ^ P.ε k)) t) +
              ENNReal.ofReal ({x : ℝ | P.γ k < |x|}.indicator
                (fun x : ℝ ↦ (|x| / ((1 + x ^ 2) * |x| ^ P.ε k)) * P.a k) t)) := by
    intro t
    have hv_nn : 0 ≤ vstar t := by
      dsimp only [vstar]
      have hclosed : IsClosed
          {z : ℂ | z ∈ closure UpperHalfPlane.upperHalfPlaneSet ∧
            0 ≤ (conjugatedSlopeMap a b P z - z).im} :=
        (Complex.continuous_im.comp_continuousOn
          (continuousOn_conjugatedSlopeMap_sub_id ha hab hb hne P)).preimage_isClosed_of_isClosed
          isClosed_closure isClosed_Ici
      have hsub : UpperHalfPlane.upperHalfPlaneSet ⊆
          {z : ℂ | z ∈ closure UpperHalfPlane.upperHalfPlaneSet ∧
            0 ≤ (conjugatedSlopeMap a b P z - z).im} :=
        fun z hz ↦ ⟨subset_closure hz, (im_conjugatedSlopeMap_sub_id_pos ha hab hb hne P hz).le⟩
      exact (closure_minimal hsub hclosed (ofReal_mem_closure_upperHalfPlaneSet t)).2
    have hden_pos : 0 < Real.pi * (1 + t ^ 2) := by positivity
    rw [← ENNReal.ofReal_mul (div_nonneg hv_nn hden_pos.le)]
    have hv_le_norm : vstar t ≤ ‖seriesMap P (starRingEnd ℂ ξ * (t : ℂ))‖ := by
      dsimp only [vstar]
      rw [conjugatedSlopeMap_sub_id]
      dsimp only
      calc (ξ * seriesMap P (starRingEnd ℂ ξ * (t : ℂ))).im
          ≤ |(ξ * seriesMap P (starRingEnd ℂ ξ * (t : ℂ))).im| := le_abs_self _
        _ ≤ ‖ξ * seriesMap P (starRingEnd ℂ ξ * (t : ℂ))‖ := Complex.abs_im_le_norm _
        _ = ‖seriesMap P (starRingEnd ℂ ξ * (t : ℂ))‖ := by rw [norm_mul, hξ_norm, one_mul]
    have hrot_im : 0 ≤ (ξ * (starRingEnd ℂ ξ * (t : ℂ))).im := by
      rw [← mul_assoc, hξ_mul_conj, one_mul]
      simp
    have hdom_step : Summable (fun k ↦ (Real.sin φ)⁻¹ * (P.a k / P.γ k ^ P.ε k)) :=
      P.summable_step.mul_left (Real.sin φ)⁻¹
    have hnorm_summable : Summable (fun k ↦ ‖seriesTerm P k (starRingEnd ℂ ξ * (t : ℂ))‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom_step
      rw [norm_seriesTerm]
      have hnorm_shift :
          ‖starRingEnd ℂ ξ * (t : ℂ) + (P.γ k : ℂ)‖ = ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ := by
        calc ‖starRingEnd ℂ ξ * (t : ℂ) + (P.γ k : ℂ)‖
            = ‖ξ‖ * ‖starRingEnd ℂ ξ * (t : ℂ) + (P.γ k : ℂ)‖ := by rw [hξ_norm, one_mul]
          _ = ‖ξ * (starRingEnd ℂ ξ * (t : ℂ) + (P.γ k : ℂ))‖ := (norm_mul _ _).symm
          _ = ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ := by
              congr 1; rw [mul_add, ← mul_assoc, hξ_mul_conj, one_mul]
      rw [hnorm_shift]
      have hlb : P.γ k * Real.sin φ ≤ ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ := by
        have him_eq : ((t : ℂ) + ξ * (P.γ k : ℂ)).im = P.γ k * Real.sin φ := by
          rw [hξ_eq]
          simp only [add_im, ofReal_im, zero_add, add_mul, mul_im, ofReal_re, I_re, mul_zero,
            I_im, mul_one, add_zero, zero_mul]
          ring
        calc P.γ k * Real.sin φ = |((t : ℂ) + ξ * (P.γ k : ℂ)).im| := by
              rw [him_eq, abs_of_pos (mul_pos (P.γ_pos k) hsin_pos)]
          _ ≤ ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ := Complex.abs_im_le_norm _
      have hpow : (P.γ k * Real.sin φ) ^ P.ε k ≤ ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ ^ P.ε k :=
        Real.rpow_le_rpow (mul_pos (P.γ_pos k) hsin_pos).le hlb (P.ε_pos k).le
      have hsin_rpow : Real.sin φ ≤ (Real.sin φ) ^ P.ε k := by
        calc Real.sin φ = (Real.sin φ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.sin φ) ^ P.ε k :=
              Real.rpow_le_rpow_of_exponent_ge hsin_pos hsin_le1 (P.ε_lt_one hθ.2 k).le
      calc P.a k / ‖(t : ℂ) + ξ * (P.γ k : ℂ)‖ ^ P.ε k
          ≤ P.a k / (P.γ k * Real.sin φ) ^ P.ε k :=
            div_le_div_of_nonneg_left (P.a_pos k).le
              (Real.rpow_pos_of_pos (mul_pos (P.γ_pos k) hsin_pos) _) hpow
        _ = P.a k / (P.γ k ^ P.ε k * (Real.sin φ) ^ P.ε k) := by
            rw [Real.mul_rpow (P.γ_pos k).le hsin_pos.le]
        _ ≤ P.a k / (P.γ k ^ P.ε k * Real.sin φ) :=
            div_le_div_of_nonneg_left (P.a_pos k).le
              (mul_pos (P.γ_rpow_ε_pos k) hsin_pos)
              (mul_le_mul_of_nonneg_left hsin_rpow (P.γ_rpow_ε_pos k).le)
        _ = (Real.sin φ)⁻¹ * (P.a k / P.γ k ^ P.ε k) := by field_simp
    have hprod_le :
        vstar t / (Real.pi * (1 + t ^ 2)) * |t| ≤
          ∑' k : ℕ, (|t| / (Real.pi * (1 + t ^ 2))) *
            ‖seriesTerm P k (starRingEnd ℂ ξ * (t : ℂ))‖ := by
      have h1 : vstar t / (Real.pi * (1 + t ^ 2)) * |t| =
          (|t| / (Real.pi * (1 + t ^ 2))) * vstar t := by ring
      rw [h1, tsum_mul_left]
      have hv_le_norm' :
          vstar t ≤ ‖∑' k : ℕ, seriesTerm P k (starRingEnd ℂ ξ * (t : ℂ))‖ := by
        simpa only [seriesMap_def] using hv_le_norm
      exact mul_le_mul_of_nonneg_left
        (hv_le_norm'.trans (norm_tsum_le_tsum_norm hnorm_summable)) (by positivity)
    have hterm_summable : Summable (fun k : ℕ ↦
        (|t| / (Real.pi * (1 + t ^ 2))) * ‖seriesTerm P k (starRingEnd ℂ ξ * (t : ℂ))‖) :=
      hnorm_summable.mul_left _
    have hofReal_tsum :
        ENNReal.ofReal (∑' k : ℕ,
            (|t| / (Real.pi * (1 + t ^ 2))) * ‖seriesTerm P k (starRingEnd ℂ ξ * (t : ℂ))‖) =
          ∑' k : ℕ, ENNReal.ofReal
            ((|t| / (Real.pi * (1 + t ^ 2))) * ‖seriesTerm P k (starRingEnd ℂ ξ * (t : ℂ))‖) :=
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hterm_summable
    have hnn1 : ∀ k : ℕ, 0 ≤ (Icc (-P.γ k) (P.γ k)).indicator
        (fun x : ℝ ↦ (|x| / (1 + x ^ 2)) * (P.a k / P.γ k ^ P.ε k)) t := fun k ↦
      indicator_nonneg (fun x _ ↦ mul_nonneg (by positivity)
        (div_nonneg (P.a_pos k).le (P.γ_rpow_ε_pos k).le)) t
    have hnn2 : ∀ k : ℕ, 0 ≤ {x : ℝ | P.γ k < |x|}.indicator
        (fun x : ℝ ↦ (|x| / ((1 + x ^ 2) * |x| ^ P.ε k)) * P.a k) t := fun k ↦
      indicator_nonneg (fun x _ ↦ mul_nonneg
        (div_nonneg (abs_nonneg x)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg x) _)))
        (P.a_pos k).le) t
    calc ENNReal.ofReal (vstar t / (Real.pi * (1 + t ^ 2)) * |t|)
        ≤ ENNReal.ofReal (∑' k : ℕ,
            (|t| / (Real.pi * (1 + t ^ 2))) * ‖seriesTerm P k (starRingEnd ℂ ξ * (t : ℂ))‖) :=
          ENNReal.ofReal_le_ofReal hprod_le
      _ = ∑' k : ℕ, ENNReal.ofReal
            ((|t| / (Real.pi * (1 + t ^ 2))) * ‖seriesTerm P k (starRingEnd ℂ ξ * (t : ℂ))‖) :=
          hofReal_tsum
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Mφ / Real.pi) *
            (ENNReal.ofReal ((Icc (-P.γ k) (P.γ k)).indicator
                (fun x : ℝ ↦ (|x| / (1 + x ^ 2)) * (P.a k / P.γ k ^ P.ε k)) t) +
              ENNReal.ofReal ({x : ℝ | P.γ k < |x|}.indicator
                (fun x : ℝ ↦ (|x| / ((1 + x ^ 2) * |x| ^ P.ε k)) * P.a k) t)) := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_)
            CompleteLattice.summable CompleteLattice.summable
          rw [← ENNReal.ofReal_add (hnn1 k) (hnn2 k),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hterm_le k t)
      _ = ENNReal.ofReal (Mφ / Real.pi) * ∑' k : ℕ,
            (ENNReal.ofReal ((Icc (-P.γ k) (P.γ k)).indicator
                (fun x : ℝ ↦ (|x| / (1 + x ^ 2)) * (P.a k / P.γ k ^ P.ε k)) t) +
              ENNReal.ofReal ({x : ℝ | P.γ k < |x|}.indicator
                (fun x : ℝ ↦ (|x| / ((1 + x ^ 2) * |x| ^ P.ε k)) * P.a k) t)) := by
          rw [ENNReal.tsum_mul_left]
  have hmeas_density :
      Measurable (fun t : ℝ ↦ ENNReal.ofReal (vstar t / (Real.pi * (1 + t ^ 2)))) :=
    (hvstar_cont.div (by fun_prop) (fun t ↦ by positivity)).measurable.ennreal_ofReal
  let f1 : ℕ → ℝ → ℝ≥0∞ := fun k t ↦
    ENNReal.ofReal ((Icc (-P.γ k) (P.γ k)).indicator
      (fun x : ℝ ↦ (|x| / (1 + x ^ 2)) * (P.a k / P.γ k ^ P.ε k)) t)
  let f2 : ℕ → ℝ → ℝ≥0∞ := fun k t ↦
    ENNReal.ofReal ({x : ℝ | P.γ k < |x|}.indicator
      (fun x : ℝ ↦ (|x| / ((1 + x ^ 2) * |x| ^ P.ε k)) * P.a k) t)
  have hmeas_term1 : ∀ k : ℕ, Measurable (f1 k) := fun k ↦
    ((continuous_abs.div (by fun_prop) (fun x ↦ by positivity)).mul_const _).measurable.indicator
      measurableSet_Icc |>.ennreal_ofReal
  have hmeas_term2 : ∀ k : ℕ, Measurable (f2 k) := fun k ↦ by
    have hset : MeasurableSet {x : ℝ | P.γ k < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hf : Measurable (fun x : ℝ ↦ (|x| / ((1 + x ^ 2) * |x| ^ P.ε k)) * P.a k) :=
      (continuous_abs.measurable.div
        ((by fun_prop : Continuous (fun x : ℝ ↦ 1 + x ^ 2)).measurable.mul
          (continuous_abs.measurable.pow_const _))).mul_const _
    exact (hf.indicator hset).ennreal_ofReal
  have hlintegral_lt_top : ∫⁻ t : ℝ, ‖|t|‖₊ ∂μ < ⊤ := by
    have hnn_eq : (fun t : ℝ ↦ (‖|t|‖₊ : ℝ≥0∞)) = fun t : ℝ ↦ ENNReal.ofReal |t| := by
      ext t
      rw [ENNReal.ofReal, ENNReal.coe_inj, ← NNReal.coe_inj, coe_nnNorm, Real.coe_toNNReal']
      simp
    rw [hμ_ac, hnn_eq, lintegral_withDensity_eq_lintegral_mul volume hmeas_density
      continuous_abs.measurable.ennreal_ofReal]
    have hle1 :
        ∫⁻ t : ℝ, ENNReal.ofReal (vstar t / (Real.pi * (1 + t ^ 2))) * ENNReal.ofReal |t| ∂volume ≤
          ∫⁻ t : ℝ, ENNReal.ofReal (Mφ / Real.pi) * ∑' k : ℕ, (f1 k t + f2 k t) ∂volume :=
      lintegral_mono hvstar_pointwise
    have hconst_pull :
        ∫⁻ t : ℝ, ENNReal.ofReal (Mφ / Real.pi) * ∑' k : ℕ, (f1 k t + f2 k t) ∂volume =
          ENNReal.ofReal (Mφ / Real.pi) *
            ∫⁻ t : ℝ, ∑' k : ℕ, (f1 k t + f2 k t) ∂volume :=
      lintegral_const_mul _ (Measurable.tsum fun k ↦ (hmeas_term1 k).add (hmeas_term2 k))
    have htonelli :
        ∫⁻ t : ℝ, ∑' k : ℕ, (f1 k t + f2 k t) ∂volume =
          ∑' k : ℕ, ((∫⁻ t : ℝ, f1 k t ∂volume) + (∫⁻ t : ℝ, f2 k t ∂volume)) := by
      rw [lintegral_tsum (f := fun k t ↦ f1 k t + f2 k t)
        fun k ↦ ((hmeas_term1 k).add (hmeas_term2 k)).aemeasurable]
      congr 1; ext k
      exact lintegral_add_left (hmeas_term1 k) _
    have hk_bound : ∀ k : ℕ,
        (∫⁻ t : ℝ, f1 k t ∂volume) + (∫⁻ t : ℝ, f2 k t ∂volume) ≤
          ENNReal.ofReal (P.a k * Real.log (1 + P.γ k ^ 2) / P.γ k ^ P.ε k) +
            ENNReal.ofReal (2 * (P.a k / (P.ε k * P.γ k ^ P.ε k))) := by
      intro k
      have h1 :
          ∫⁻ t : ℝ, f1 k t ∂volume =
            ENNReal.ofReal (P.a k * Real.log (1 + P.γ k ^ 2) / P.γ k ^ P.ε k) := by
        have hind_eq : f1 k =
            (Icc (-P.γ k) (P.γ k)).indicator
              (fun x : ℝ ↦ ENNReal.ofReal (|x| / (1 + x ^ 2)) *
                ENNReal.ofReal (P.a k / P.γ k ^ P.ε k)) := by
          ext t
          dsimp only [f1]
          by_cases ht : t ∈ Icc (-P.γ k) (P.γ k)
          · simp [ht, ENNReal.ofReal_mul (by positivity : 0 ≤ |t| / (1 + t ^ 2))]
          · simp [ht]
        rw [hind_eq, lintegral_indicator measurableSet_Icc,
          lintegral_mul_const _ (by fun_prop),
          lintegral_abs_div_one_add_sq_Icc (P.γ_pos k).le,
          ← ENNReal.ofReal_mul (Real.log_nonneg (by nlinarith [sq_nonneg (P.γ k)]))]
        congr 1; ring
      have h2 :
          ∫⁻ t : ℝ, f2 k t ∂volume ≤
            ENNReal.ofReal (2 * (P.a k / (P.ε k * P.γ k ^ P.ε k))) := by
        have hset : MeasurableSet {x : ℝ | P.γ k < |x|} :=
          measurableSet_lt measurable_const continuous_abs.measurable
        have hind_eq : f2 k =
            {x : ℝ | P.γ k < |x|}.indicator
              (fun x : ℝ ↦ ENNReal.ofReal (|x| / ((1 + x ^ 2) * |x| ^ P.ε k)) *
                ENNReal.ofReal (P.a k)) := by
          ext t
          dsimp only [f2]
          by_cases ht : t ∈ {x : ℝ | P.γ k < |x|}
          · simp [ht, ENNReal.ofReal_mul (by positivity : 0 ≤ |t| / ((1 + t ^ 2) * |t| ^ P.ε k))]
          · simp [ht]
        have hmeas_q : Measurable (fun x : ℝ ↦ ENNReal.ofReal (|x| / ((1 +
          x ^ 2) * |x| ^ P.ε k))) :=
          (continuous_abs.measurable.div
            ((by fun_prop : Continuous (fun x : ℝ ↦ 1 + x ^ 2)).measurable.mul
              (continuous_abs.measurable.pow_const _))).ennreal_ofReal
        rw [hind_eq, lintegral_indicator hset, lintegral_mul_const _ hmeas_q]
        calc
          (∫⁻ t in {x : ℝ | P.γ k < |x|},
              ENNReal.ofReal (|t| / ((1 + t ^ 2) * |t| ^ P.ε k))) * ENNReal.ofReal (P.a k)
              ≤ ENNReal.ofReal (2 / (P.ε k * P.γ k ^ P.ε k)) * ENNReal.ofReal (P.a k) :=
                mul_le_mul_of_nonneg_right
                  (lintegral_abs_rpow_tail_le (P.γ_pos k) (P.ε_pos k)) (by positivity)
          _ = ENNReal.ofReal (2 * (P.a k / (P.ε k * P.γ k ^ P.ε k))) := by
                rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num)
                  (mul_pos (P.ε_pos k) (P.γ_rpow_ε_pos k)).le)]
                congr 1; ring
      exact add_le_add h1.le h2
    rcases (hasLogAndInvEpsSummable_def P).mp hsum with ⟨hsum1, hsum2⟩
    have hsum1_lt :
        ∑' k : ℕ, ENNReal.ofReal (P.a k * Real.log (1 + P.γ k ^ 2) / P.γ k ^ P.ε k) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg
        (mul_nonneg (P.a_pos k).le (Real.log_nonneg (by nlinarith [sq_nonneg (P.γ k)])))
        (P.γ_rpow_ε_pos k).le) hsum1]
      exact ENNReal.ofReal_lt_top
    have hsum2_lt :
        ∑' k : ℕ, ENNReal.ofReal (2 * (P.a k / (P.ε k * P.γ k ^ P.ε k))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (by norm_num)
        (div_nonneg (P.a_pos k).le (mul_pos (P.ε_pos k) (P.γ_rpow_ε_pos k)).le))
        (hsum2.mul_left 2)]
      exact ENNReal.ofReal_lt_top
    have htot_lt :
        ∑' k : ℕ,
          (ENNReal.ofReal (P.a k * Real.log (1 + P.γ k ^ 2) / P.γ k ^ P.ε k) +
            ENNReal.ofReal (2 * (P.a k / (P.ε k * P.γ k ^ P.ε k)))) < ⊤ := by
      rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
      exact ENNReal.add_lt_top.mpr ⟨hsum1_lt, hsum2_lt⟩
    calc
      ∫⁻ t : ℝ, ENNReal.ofReal (vstar t / (Real.pi * (1 + t ^ 2))) * ENNReal.ofReal |t| ∂volume
          ≤ ENNReal.ofReal (Mφ / Real.pi) *
              ∑' k : ℕ, ((∫⁻ t : ℝ, f1 k t ∂volume) + (∫⁻ t : ℝ, f2 k t ∂volume)) := by
            rw [← htonelli, ← hconst_pull]; exact hle1
      _ ≤ ENNReal.ofReal (Mφ / Real.pi) *
            ∑' k : ℕ,
              (ENNReal.ofReal (P.a k * Real.log (1 + P.γ k ^ 2) / P.γ k ^ P.ε k) +
                ENNReal.ofReal (2 * (P.a k / (P.ε k * P.γ k ^ P.ε k)))) :=
          mul_le_mul_of_nonneg_left
            (Summable.tsum_le_tsum hk_bound CompleteLattice.summable CompleteLattice.summable)
            (by positivity)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top htot_lt
  have hint_abs : Integrable (fun t : ℝ ↦ |t|) μ :=
    ⟨continuous_abs.aestronglyMeasurable, hlintegral_lt_top⟩
  refine ⟨hint_abs, ?_⟩
  have hlim_sub :
      Tendsto (fun y : ℝ ↦ conjugatedSlopeMap a b P ((y : ℂ) * I) - (y : ℂ) * I)
        atTop (𝓝 0) := by
    have hcongr :
        (fun y : ℝ ↦ conjugatedSlopeMap a b P ((y : ℂ) * I) - (y : ℂ) * I) =
          fun y : ℝ ↦ ξ * seriesMap P (starRingEnd ℂ ξ * ((y : ℂ) * I)) :=
      funext fun y ↦ conjugatedSlopeMap_sub_id a b P ((y : ℂ) * I)
    rw [hcongr]
    simpa [ξ, φ, θ] using tendsto_const_nhds.mul (tendsto_seriesMap_zero_along_rotated_I hθ hφ P)
  exact beta_eq_integral_id_of_tendsto_sub_id_zero hrep hint_abs hlim_sub

/-- **Proposition 3.3**:
Assume `\label{cond:all-positive}`–`\label{cond:big-gamma}` (`P : SlopeSeriesParams ((b - a) / 2)`;
`\label{cond:small-arg}` is not even needed here), let `f = conjugatedSlopeMap a b P`, and suppose
`f` is represented by `(β, μ)`. Then:
1. `μ` is absolutely continuous with respect to Lebesgue measure on `ℝ`.
2. Moreover, if `\label{cond:sum-for-l1}` (`HasLogAndInvEpsSummable P`) holds, then
   `∫ |t| ∂μ < ∞` and `β = ∫ t ∂μ`. -/
theorem regularity_example_slope {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2)) {β : ℝ} {μ : Measure ℝ}
    (hrep : IsRepresentedByPair (conjugatedSlopeMap a b P) β μ) :
    μ ≪ volume ∧
      (HasLogAndInvEpsSummable P →
        Integrable (fun t : ℝ ↦ |t|) μ ∧ β = ∫ t : ℝ, t ∂μ) :=
  ⟨(herglotz_measure_eq_withDensity_conjugatedSlopeMap ha hab hb hne P hrep).2,
    fun hsum ↦ integrable_abs_and_beta_eq_integral_conjugatedSlopeMap
      ha hab hb hne P hsum hrep⟩

/-! ### Second-Order Angular Regularity Corollary and Joint Non-Vacuity -/

/-- Under `\label{cond:sum-for-l1}` (`HasLogAndInvEpsSummable P`), the Cayley-conjugated disc
self-map `φ(w) = S⁻¹(f(S(w)))` of `f = conjugatedSlopeMap a b P` belongs to the second-order
angular class `C_A^2(τ)` at every `τ ∈ ∂𝔻` (Section 3, lines 409–410). -/
theorem isAngularClassAt_two_conjugatedSlopeMap {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi))
    (P : SlopeSeriesParams ((b - a) / 2)) (hsum : HasLogAndInvEpsSummable P)
    {τ : ℂ} (hτ : ‖τ‖ = 1) :
    IsAngularClassAt
      (fun w ↦ cayleyFromUHP τ (conjugatedSlopeMap a b P (cayleyToUHP τ w))) τ 2 := by
  have hpar := isUHPParabolic_conjugatedSlopeMap ha hab hb hne P
  obtain ⟨β, μ, hrep, _⟩ :=
    (isUHPParabolic_iff_exists_herglotz (isUHPParabolic_iff.mp hpar).1).mp hpar
  have hint := (integrable_abs_and_beta_eq_integral_conjugatedSlopeMap
    ha hab hb hne P hsum hrep).1
  exact isAngularClassAt_two_of_integrable_abs hpar hrep hint hτ

/-- Combined existence theorem for Section 2 and Section 3: given `0 ≤ a < b ≤ π` with
`[a, b] ≠ [0, π]`, there exists a parabolic self-map `f : ℍ → ℍ` of zero hyperbolic step with
Denjoy–Wolff point `∞` and `Slope[f, z] = [a, b]` for all `z ∈ ℍ`, whose Herglotz pair `(β, μ)`
has Lebesgue-absolutely continuous measure `μ` with finite first moment `∫ |t| ∂μ < ∞` and
`β = ∫ t ∂μ`, and whose Cayley-conjugated disc self-map belongs to `C_A^2(τ)` for every
`τ ∈ ∂𝔻`. -/
theorem exists_regular_arbitrary_slope_example {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) (hne : ¬(a = 0 ∧ b = Real.pi)) :
    ∃ f : ℂ → ℂ,
      HasDenjoyWolffInfty f ∧
      IsUHPParabolic f ∧
      IsZeroHyperbolicStep f ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, slopeSet f z = Icc a b) ∧
      (∃ (β : ℝ) (μ : Measure ℝ),
        IsRepresentedByPair f β μ ∧
        μ ≪ volume ∧
        Integrable (fun t : ℝ ↦ |t|) μ ∧
        β = ∫ t : ℝ, t ∂μ) ∧
      (∀ τ : ℂ, ‖τ‖ = 1 →
        IsAngularClassAt (fun w ↦ cayleyFromUHP τ (f (cayleyToUHP τ w))) τ 2) := by
  obtain ⟨_, _, P, _, _, _, _, _, hsmall, hsum⟩ :=
    exists_slopeSeriesParams_example (half_sub_mem_Ioo' ha hab hb hne)
  obtain ⟨hdw, hpar, h0, hslope⟩ := conjugatedSlopeMap_properties ha hab hb hne P hsmall
  obtain ⟨β, μ, hrep, _⟩ :=
    (isUHPParabolic_iff_exists_herglotz (isUHPParabolic_iff.mp hpar).1).mp hpar
  obtain ⟨hac, hint_beta⟩ := regularity_example_slope ha hab hb hne P hrep
  obtain ⟨hint, hbeta⟩ := hint_beta hsum
  exact ⟨conjugatedSlopeMap a b P, hdw, hpar, h0, hslope,
    ⟨β, μ, hrep, hac, hint, hbeta⟩,
    fun _ hτ ↦ isAngularClassAt_two_conjugatedSlopeMap ha hab hb hne P hsum hτ⟩

/-- Unconditional non-degenerate intended-domain witness theorem verifying that all hypotheses and
conclusions of Sections 1–3 (`SlopeSeriesParams`, `HasSmallArgCond`, `HasLogAndInvEpsSummable`,
`IsUHPSelfMap`, `HasDenjoyWolffInfty`, `IsUHPParabolic`, `IsZeroHyperbolicStep`,
`slopeSet f z = [π / 6, π / 3]`, `IsRepresentedByPair`, `μ ≪ volume`,
`Integrable (fun t : ℝ ↦ |t|) μ`, `β = ∫ t : ℝ, t ∂μ`, and `IsAngularClassAt φ 1 2`) are jointly
inhabited on `[π / 6, π / 3]`. -/
theorem intended_domain_nonvacuity :
    ∃ (f : ℂ → ℂ) (β : ℝ) (μ : Measure ℝ),
      HasDenjoyWolffInfty f ∧
      IsUHPParabolic f ∧
      IsZeroHyperbolicStep f ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        slopeSet f z = Icc (Real.pi / 6) (Real.pi / 3)) ∧
      IsRepresentedByPair f β μ ∧
      μ ≪ volume ∧
      Integrable (fun t : ℝ ↦ |t|) μ ∧
      β = ∫ t : ℝ, t ∂μ ∧
      IsAngularClassAt (fun w ↦ cayleyFromUHP 1 (f (cayleyToUHP 1 w))) 1 2 := by
  have ha : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  have hab : Real.pi / 6 < Real.pi / 3 := by linarith [Real.pi_pos]
  have hb : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hne : ¬(Real.pi / 6 = 0 ∧ Real.pi / 3 = Real.pi) := by
    rintro ⟨h1, _⟩
    linarith [Real.pi_pos]
  obtain ⟨f, hdw, hpar, h0, hslope, ⟨β, μ, hrep, hac, hint, hbeta⟩, hC2⟩ :=
    exists_regular_arbitrary_slope_example ha hab hb hne
  exact ⟨f, β, μ, hdw, hpar, h0, hslope, hrep, hac, hint, hbeta, hC2 1 norm_one⟩

end Papers.arxiv_2411_11975
