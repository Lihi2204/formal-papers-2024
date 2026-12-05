module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Thompson, "Density estimates and the
   fractional Sobolev inequality for sets of zero $s$-mean curvature", arXiv:2406.04618v2,
   https://arxiv.org/abs/2406.04618, DOI: https://doi.org/10.1007/s00526-025-03137-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04618.Defs

import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional-to-BV Interpolation Inequality on Balls

This module formalizes Section 3 of Thompson (`arXiv:2406.04618v2`) under standard Lean axioms,
proving the ball `L^1`--`BV` fractional interpolation inequality, the restricted fractional
`W^{s, 1}`--`BV`--`L^∞` interpolation inequality on `𝒬(B_R)` for `ε ∈ (0, 3^{-s})`, its
specialization to the restricted fractional `s`-perimeter of sets of locally finite perimeter
with `min (|E₀ ∩ B|) (|B \ E₀|)^{1 - s}`, and a counterexample refuting the swapped `(s, 1 - s)`
exponents printed in the display of `Final.tex` line 289 whenever `s ≠ 1 / 2`.

## Main declarations

* `Papers.arxiv_2406_04618.setLIntegral_ball_prod_ball_le_interpolation`: the ball
  `L^1`--`BV` fractional interpolation inequality on `B_r × B_r` with exponents `(1 - s, s)`.
* `Papers.arxiv_2406_04618.setLIntegral_nonlocalDomain_ball_le_interpolation`,
  `Papers.arxiv_2406_04618.setLIntegral_nonlocalDomain_ball_center_le_interpolation`:
  Theorem 3.1 (`\thlabel{7qaGfSn3}`), the `L^1`--`BV`--`L^∞` interpolation inequality on
  `𝒬(B_R)` and `𝒬(B_R(x₀))` for `ε ∈ (0, 3^{-s})`.
* `Papers.arxiv_2406_04618.fractionalPerimeter_ball_le_interpolation`,
  `Papers.arxiv_2406_04618.fractionalPerimeter_ball_center_le_interpolation`:
  Corollary 3.2 (`\thlabel{60sDucQ0}`), the interpolation bound for `Per_s(E₀, B_R)` and
  `Per_s(E₀, B_R(x₀))` with `min (|E₀ ∩ B|) (|B \ E₀|)^{1 - s} * Per(E₀, B)^s`.
* `Papers.arxiv_2406_04618.not_setLIntegral_nonlocalDomain_ball_le_swapped_exponents`:
  counterexample refuting the swapped `(s, 1 - s)` exponents in the display of `Final.tex`
  line 289 for every `s ∈ (0, 1)` with `s ≠ 1 / 2`.

## Source correspondence

* `Final.tex` (`arXiv:2406.04618v2`):
  * Section 3, Theorem 3.1 (`\thlabel{7qaGfSn3}`, lines 287--291, proof lines 305--343):
    `Papers.arxiv_2406_04618.setLIntegral_ball_prod_ball_le_interpolation`,
    `Papers.arxiv_2406_04618.setLIntegral_nonlocalDomain_ball_le_interpolation`,
    `Papers.arxiv_2406_04618.setLIntegral_nonlocalDomain_ball_center_le_interpolation`,
    `Papers.arxiv_2406_04618.not_setLIntegral_nonlocalDomain_ball_le_swapped_exponents`.
  * Section 3, Corollary 3.2 (`\thlabel{60sDucQ0}`, lines 297--301):
    `Papers.arxiv_2406_04618.fractionalPerimeter_ball_le_interpolation`,
    `Papers.arxiv_2406_04618.fractionalPerimeter_ball_center_le_interpolation`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_04618

open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-! ### Private analytic helpers -/

section InterpolationHelpers

private theorem ennreal_mul_rpow_of_ne_zero_ne_top {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (b : ℝ≥0∞) (z : ℝ) : (a * b) ^ z = a ^ z * b ^ z := by
  have haz : a ^ z ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) hat).ne'
  by_cases hb0 : b = 0
  · subst hb0; rw [mul_zero]
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [ENNReal.zero_rpow_of_neg hz, ENNReal.mul_top haz]
    · simp
    · simp [ENNReal.zero_rpow_of_pos hz]
  · by_cases hbt : b = ⊤
    · subst hbt; rw [ENNReal.mul_top ha0]
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · simp [ENNReal.top_rpow_of_neg hz]
      · simp
      · rw [ENNReal.top_rpow_of_pos hz, ENNReal.mul_top haz]
    · exact ENNReal.mul_rpow_of_ne_top hat hbt z

private theorem inv_one_sub_two_rpow_neg_le {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - (2 : ℝ) ^ (-s))⁻¹ ≤ (2 / Real.log 2) / s := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hprod_pos : 0 < s * Real.log 2 := mul_pos hs.1 hlog2
  have h2s_pos : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos zero_lt_two s
  have h2s_le : (2 : ℝ) ^ s ≤ 2 := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hs.2.le
  have hexp : s * Real.log 2 + 1 ≤ (2 : ℝ) ^ s := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) s]
    exact Real.add_one_le_exp (s * Real.log 2)
  have hsub : 1 - (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s - 1) / (2 : ℝ) ^ s := by
    rw [Real.rpow_neg zero_le_two]; field_simp [h2s_pos.ne']
  have hlow : s * Real.log 2 / 2 ≤ 1 - (2 : ℝ) ^ (-s) := by
    rw [hsub]
    calc
      s * Real.log 2 / 2 ≤ ((2 : ℝ) ^ s - 1) / 2 := by linarith
      _ ≤ ((2 : ℝ) ^ s - 1) / (2 : ℝ) ^ s :=
        div_le_div_of_nonneg_left (by linarith) h2s_pos h2s_le
  calc
    (1 - (2 : ℝ) ^ (-s))⁻¹ ≤ (s * Real.log 2 / 2)⁻¹ := inv_anti₀ (half_pos hprod_pos) hlow
    _ = (2 / Real.log 2) / s := by field_simp [hs.1.ne', hlog2.ne']

private theorem three_lt_rpow_neg_inv {s ε : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) ((3 : ℝ) ^ (-s))) :
    (3 : ℝ) < ε ^ (-1 / s) := by
  have hneg : -1 / s < 0 := div_neg_of_neg_of_pos (by norm_num) hs.1
  have hmul : (-s) * (-1 / s) = 1 := by field_simp [hs.1.ne']
  calc
    (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
    _ = (3 : ℝ) ^ ((-s) * (-1 / s)) := by rw [hmul]
    _ = ((3 : ℝ) ^ (-s)) ^ (-1 / s) := Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) _ _
    _ < ε ^ (-1 / s) := Real.rpow_lt_rpow_of_neg hε.1 hε.2 hneg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem measurable_kernel (s : ℝ) :
    Measurable fun p : E × E ↦
      (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) :=
  ((continuous_norm.comp
    (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal.inv).pow_const _

private theorem aemeasurable_diff_mul_kernel (s : ℝ) {u : E → ℝ} (hu : AEMeasurable u volume) :
    AEMeasurable
      (fun p : E × E ↦
        ENNReal.ofReal |u p.1 - u p.2| *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s))
      (volume.prod volume) :=
  (((hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
    (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).norm.ennreal_ofReal).mul
    (measurable_kernel s).aemeasurable

private def measurableEquiv_shear : E × E ≃ᵐ E × E where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

private theorem measurePreserving_shear :
    MeasurePreserving (measurableEquiv_shear (E := E))
      (volume.prod volume) (volume.prod volume) := by
  refine ⟨(measurableEquiv_shear (E := E)).measurable, ?_⟩
  ext S hS
  have hmeas := (measurableEquiv_shear (E := E)).measurable
  rw [Measure.map_apply hmeas hS, Measure.prod_apply (hmeas hS), Measure.prod_apply hS]
  refine lintegral_congr fun x ↦ ?_
  change volume ((x + ·) ⁻¹' (Prod.mk x ⁻¹' S)) = volume (Prod.mk x ⁻¹' S)
  exact measure_preimage_add volume x _

private theorem setLIntegral_tail_kernel_le {s R₀ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hR₀ : 0 < R₀) (x : E) :
    (∫⁻ y in {y : E | R₀ < dist y x},
        (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) ≤
      ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1) *
        (2 : ℝ) ^ (Module.finrank ℝ E : ℝ) * (2 / Real.log 2)) *
        ENNReal.ofReal (R₀ ^ (-s) / s) := by
  have hs_pos : 0 < s := hs.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμ : ∀ r, R₀ < r →
      (volume : Measure E) (Metric.ball x r) ≤
        volume (Metric.ball (0 : E) 1) * ENNReal.ofReal (r ^ (Module.finrank ℝ E : ℝ)) := by
    intro r hr
    rw [Measure.addHaar_ball_of_pos volume x (hR₀.trans hr), Real.rpow_natCast, mul_comm]
  have hbound := TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (μ := (volume : Measure E))
    (y := x) (A := volume (Metric.ball (0 : E) 1)) (n := (Module.finrank ℝ E : ℝ))
    (s := (Module.finrank ℝ E : ℝ) + s) hμ (by linarith) hR₀
  rw [show (Module.finrank ℝ E : ℝ) - ((Module.finrank ℝ E : ℝ) + s) = -s by ring] at hbound
  have hcongr :
      (∫⁻ y in {y : E | R₀ < dist y x},
          (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) =
        ∫⁻ y in {y : E | R₀ < dist y x},
          ENNReal.ofReal ((dist y x) ^ (-((Module.finrank ℝ E : ℝ) + s))) := by
    refine setLIntegral_congr_fun
      ((continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable measurableSet_Ioi)
      fun y hy ↦ ?_
    have hy_pos : 0 < dist y x := hR₀.trans hy
    rw [show ‖x - y‖ = dist y x by rw [dist_comm, dist_eq_norm],
      ← ENNReal.ofReal_inv_of_pos hy_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hy_pos),
      Real.inv_rpow hy_pos.le, Real.rpow_neg hy_pos.le]
  have hinv := inv_one_sub_two_rpow_neg_le hs
  have hscalar :
      (2 : ℝ) ^ (Module.finrank ℝ E : ℝ) / (1 - (2 : ℝ) ^ (-s)) * R₀ ^ (-s) ≤
        (2 : ℝ) ^ (Module.finrank ℝ E : ℝ) * (2 / Real.log 2) * (R₀ ^ (-s) / s) := by
    rw [div_eq_mul_inv,
      show (2 : ℝ) ^ (Module.finrank ℝ E : ℝ) * (2 / Real.log 2) * (R₀ ^ (-s) / s) =
      (2 : ℝ) ^ (Module.finrank ℝ E : ℝ) * ((2 / Real.log 2) / s) * R₀ ^ (-s) by ring]
    gcongr
  rw [hcongr]
  refine hbound.trans ?_
  rw [← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul measureReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    volume.real (Metric.ball (0 : E) 1) *
        ((2 : ℝ) ^ (Module.finrank ℝ E : ℝ) / (1 - (2 : ℝ) ^ (-s)) * R₀ ^ (-s))
        ≤ volume.real (Metric.ball (0 : E) 1) *
            ((2 : ℝ) ^ (Module.finrank ℝ E : ℝ) * (2 / Real.log 2) * (R₀ ^ (-s) / s)) :=
          mul_le_mul_of_nonneg_left hscalar measureReal_nonneg
    _ = _ := by ring

private theorem setLIntegral_ball_prod_ball_near_le [Nontrivial E]
    {s r δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {u : E → ℝ} (hu : LocallyIntegrable u volume) :
    (∫⁻ p in (Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r) ∩ {p : E × E | ‖p.1 - p.2‖ < δ},
        ENNReal.ofReal |u p.1 - u p.2| *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
      ∂(volume.prod volume)) ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1)) *
        ENNReal.ofReal (δ ^ (1 - s) / (1 - s)) *
        TauCeti.totalVariationOn volume ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ u := by
  let n : ℕ := Module.finrank ℝ E
  let A : Set (E × E) :=
    (Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r) ∩ {p : E × E | ‖p.1 - p.2‖ < δ}
  let F : E × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal |u p.1 - u p.2| * (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((n : ℝ) + s)
  have hA_meas : MeasurableSet A :=
    (measurableSet_ball.prod measurableSet_ball).inter
      (isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_snd))
        continuous_const).measurableSet
  have hF_meas : AEMeasurable F (volume.prod volume) :=
    aemeasurable_diff_mul_kernel s hu.aestronglyMeasurable.aemeasurable
  have hshear_eq :
      (∫⁻ p in A, F p ∂(volume.prod volume)) = ∫⁻ h, ∫⁻ x, A.indicator F (x, x + h) := by
    rw [← lintegral_indicator hA_meas,
      ← (measurePreserving_shear (E := E)).lintegral_comp_emb
        (measurableEquiv_shear (E := E)).measurableEmbedding]
    exact lintegral_prod_symm (fun p : E × E ↦ A.indicator F (measurableEquiv_shear p))
      ((hF_meas.indicator hA_meas).comp_quasiMeasurePreserving
        (measurePreserving_shear (E := E)).quasiMeasurePreserving)
  rw [hshear_eq]
  let Ω : Opens E := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hball_eq :
      (∫⁻ h, ∫⁻ x, A.indicator F (x, x + h)) =
        ∫⁻ h in Metric.ball (0 : E) δ, ∫⁻ x, A.indicator F (x, x + h) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun h ↦ ?_
    by_cases hh : h ∈ Metric.ball (0 : E) δ
    · rw [Set.indicator_of_mem hh]
    · rw [Set.indicator_of_notMem hh]
      rw [mem_ball_zero_iff, not_lt] at hh
      refine (lintegral_congr fun x ↦ Set.indicator_of_notMem (fun hx ↦ ?_) _).trans lintegral_zero
      exact not_lt_of_ge hh (by simpa [sub_add_cancel_left, norm_neg] using hx.2)
  rw [hball_eq]
  have hpt : ∀ h ∈ Metric.ball (0 : E) δ, h ≠ 0 →
      (∫⁻ x, A.indicator F (x, x + h)) ≤
        ENNReal.ofReal (‖h‖ ^ (1 - ((n : ℝ) + s))) * TauCeti.totalVariationOn volume Ω u := by
    intro h hh hh0
    have hh_norm : ‖h‖ < δ := mem_ball_zero_iff.mp hh
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    let V : Opens E :=
      ⟨Metric.ball (0 : E) r ∩ ((· + h) ⁻¹' Metric.ball (0 : E) r),
        Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (continuous_id.add continuous_const))⟩
    have hVΩ : ∀ t ∈ Set.Icc (0 : ℝ) 1, MapsTo (· + t • h) V Ω := by
      intro t ht x hx
      have hcomb : x + t • h = (1 - t) • x + t • (x + h) := by
        rw [sub_smul, one_smul, smul_add]; abel
      change x + t • h ∈ Metric.ball (0 : E) r
      rw [hcomb]
      exact (convex_ball (0 : E) r) hx.1 hx.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hind (x : E) :
        A.indicator F (x, x + h) =
          (V : Set E).indicator (fun z ↦ ‖u (z + h) - u z‖ₑ) x *
            ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + s))) := by
      have hkern : (ENNReal.ofReal ‖x - (x + h)‖)⁻¹ ^ ((n : ℝ) + s) =
          ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + s))) := by
        rw [sub_add_cancel_left, norm_neg, ← ENNReal.ofReal_inv_of_pos hh_pos,
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hh_pos), Real.inv_rpow hh_pos.le,
          Real.rpow_neg hh_pos.le]
      by_cases hx : x ∈ (V : Set E)
      · have hxA : (x, x + h) ∈ A := ⟨hx, by simpa [sub_add_cancel_left] using hh_norm⟩
        rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hx]
        dsimp only [F]; rw [hkern, abs_sub_comm, Real.eNorm_eq_ofReal_abs]
      · have hxA : (x, x + h) ∉ A := fun hx' ↦ hx hx'.1
        rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hx, zero_mul]
    have hBV := TauCeti.setLIntegral_enorm_comp_add_sub_le_mul_totalVariationOn
      (hu.locallyIntegrableOn Ω) hVΩ
    simp_rw [hind]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_indicator V.isOpen.measurableSet]
    calc
      (∫⁻ x in V, ‖u (x + h) - u x‖ₑ) * ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + s)))
          ≤ (‖h‖ₑ * TauCeti.totalVariationOn volume Ω u) *
              ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + s))) := by gcongr
      _ = (ENNReal.ofReal ‖h‖ * ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + s)))) *
            TauCeti.totalVariationOn volume Ω u := by rw [ofReal_norm]; ring
      _ = ENNReal.ofReal (‖h‖ ^ (1 - ((n : ℝ) + s))) * TauCeti.totalVariationOn volume Ω u := by
          rw [← ENNReal.ofReal_mul hh_pos.le,
            show 1 - ((n : ℝ) + s) = 1 + (-((n : ℝ) + s)) by ring,
            Real.rpow_add hh_pos, Real.rpow_one]
  have hae : ∀ᵐ h ∂((volume : Measure E).restrict (Metric.ball (0 : E) δ)),
      (∫⁻ x, A.indicator F (x, x + h)) ≤
        ENNReal.ofReal (‖h‖ ^ (1 - ((n : ℝ) + s))) * TauCeti.totalVariationOn volume Ω u := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))] with h hh hh0
    exact hpt h hh hh0
  have hs_exp : -((n : ℝ)) < 1 - ((n : ℝ) + s) := by linarith [hs.2]
  have hval :
      (∫⁻ h in Metric.ball (0 : E) δ, ENNReal.ofReal (‖h‖ ^ (1 - ((n : ℝ) + s)))) =
        ENNReal.ofReal ((n : ℝ) * volume.real (Metric.ball (0 : E) 1)) *
          ENNReal.ofReal (δ ^ (1 - s) / (1 - s)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrableOn_norm_rpow_ball hs_exp)
      (ae_of_all _ fun h ↦ Real.rpow_nonneg (norm_nonneg h) _),
      TauCeti.integral_norm_rpow_ball hs_exp hδ.le,
      show (n : ℝ) + (1 - ((n : ℝ) + s)) = 1 - s by ring, ENNReal.ofReal_mul (by positivity)]
  calc
    (∫⁻ h in Metric.ball (0 : E) δ, ∫⁻ x, A.indicator F (x, x + h))
        ≤ ∫⁻ h in Metric.ball (0 : E) δ,
            ENNReal.ofReal (‖h‖ ^ (1 - ((n : ℝ) + s))) * TauCeti.totalVariationOn volume Ω u :=
          lintegral_mono_ae hae
    _ = (∫⁻ h in Metric.ball (0 : E) δ, ENNReal.ofReal (‖h‖ ^ (1 - ((n : ℝ) + s)))) *
          TauCeti.totalVariationOn volume Ω u :=
          lintegral_mul_const _ (continuous_norm.measurable.pow_const _).ennreal_ofReal
    _ = _ := by rw [hval]

private theorem setLIntegral_ball_prod_ball_far_le
    {s r δ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {u : E → ℝ} (hu : AEStronglyMeasurable u volume) :
    (∫⁻ p in (Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r) ∩ {p : E × E | δ ≤ ‖p.1 - p.2‖},
        ENNReal.ofReal |u p.1 - u p.2| *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
      ∂(volume.prod volume)) ≤
      ENNReal.ofReal (2 * volume.real (Metric.ball (0 : E) 1) *
          (2 : ℝ) ^ (Module.finrank ℝ E : ℝ) * (4 / Real.log 2)) *
        ENNReal.ofReal (δ ^ (-s) / s) *
        ∫⁻ x in Metric.ball (0 : E) r, ‖u x‖ₑ := by
  have hs_pos : 0 < s := hs.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let n : ℕ := Module.finrank ℝ E
  let S : Set (E × E) := {p : E × E | δ ≤ ‖p.1 - p.2‖}
  let B : Set (E × E) := (Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r) ∩ S
  let K : E × E → ℝ≥0∞ := fun p ↦ (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((n : ℝ) + s)
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const
      (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurableSet
  have hK_meas : Measurable K := measurable_kernel s
  have h1_meas : AEMeasurable (fun p : E × E ↦ ‖u p.1‖ₑ * K p) (volume.prod volume) :=
    (hu.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      hK_meas.aemeasurable
  have h2_meas : AEMeasurable (fun p : E × E ↦ ‖u p.2‖ₑ * K p) (volume.prod volume) :=
    (hu.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      hK_meas.aemeasurable
  have hsplit :
      (∫⁻ p in B, ENNReal.ofReal |u p.1 - u p.2| * K p ∂(volume.prod volume)) ≤
        (∫⁻ p in B, ‖u p.1‖ₑ * K p ∂(volume.prod volume)) +
        (∫⁻ p in B, ‖u p.2‖ₑ * K p ∂(volume.prod volume)) := by
    refine (lintegral_mono fun p ↦ ?_).trans
      (lintegral_add_left' (h1_meas.mono_measure Measure.restrict_le_self) _).le
    rw [← add_mul]; gcongr; rw [← Real.eNorm_eq_ofReal_abs]; exact eNorm_sub_le
  have hprod_ind {g : E × E → ℝ≥0∞} (hg : AEMeasurable g (volume.prod volume)) :
      (∫⁻ p in B, g p ∂(volume.prod volume)) =
        ∫⁻ x in Metric.ball (0 : E) r, ∫⁻ y in Metric.ball (0 : E) r, S.indicator g (x, y) := by
    have hres : ((volume : Measure E).prod (volume : Measure E)).restrict B =
        (((volume : Measure E).prod (volume : Measure E)).restrict
          (Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r)).restrict S := by
      rw [Measure.restrict_restrict hS_meas, Set.inter_comm]
    rw [hres, ← lintegral_indicator hS_meas, ← Measure.prod_restrict]
    exact lintegral_prod (S.indicator g)
      ((hg.indicator hS_meas).mono_measure
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))
  have hsymm :
      (∫⁻ p in B, ‖u p.2‖ₑ * K p ∂(volume.prod volume)) =
        ∫⁻ p in B, ‖u p.1‖ₑ * K p ∂(volume.prod volume) := by
    rw [hprod_ind h2_meas, hprod_ind h1_meas,
      lintegral_lintegral_swap (f := fun x y ↦ S.indicator (fun p ↦ ‖u p.2‖ₑ * K p) (x, y))
        ((h2_meas.indicator hS_meas).mono_measure
          (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))]
    refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
    have hS_symm : (x, y) ∈ S ↔ (y, x) ∈ S := by simp only [S, mem_ofPred_eq, norm_sub_rev]
    by_cases hxy : (x, y) ∈ S
    · rw [Set.indicator_of_mem hxy, Set.indicator_of_mem (hS_symm.mp hxy)]
      dsimp only [K]; rw [norm_sub_rev]
    · rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem (mt hS_symm.mpr hxy)]
  have hdiv2 : (δ / 2) ^ (-s) / s ≤ 2 * (δ ^ (-s) / s) := by
    rw [Real.div_rpow hδ.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      show δ ^ (-s) * (2 : ℝ) ^ s / s = (2 : ℝ) ^ s * (δ ^ (-s) / s) by ring]
    gcongr
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hs.2.le
  let C_tail : ℝ≥0∞ :=
    ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1) *
      (2 : ℝ) ^ (n : ℝ) * (2 / Real.log 2)) * ENNReal.ofReal (2 * (δ ^ (-s) / s))
  have hinner (x : E) :
      (∫⁻ y in Metric.ball (0 : E) r, S.indicator (fun p ↦ ‖u p.1‖ₑ * K p) (x, y)) ≤
        ‖u x‖ₑ * C_tail := by
    let Sx : Set E := {y : E | δ ≤ ‖x - y‖}
    have hSx_meas : MeasurableSet Sx :=
      (isClosed_le continuous_const
        (continuous_norm.comp (continuous_const.sub continuous_id))).measurableSet
    have hind (y : E) :
        S.indicator (fun p ↦ ‖u p.1‖ₑ * K p) (x, y) =
          ‖u x‖ₑ * Sx.indicator (fun z ↦ K (x, z)) y := by
      by_cases hy : y ∈ Sx
      · rw [Set.indicator_of_mem (show (x, y) ∈ S from hy), Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (show (x, y) ∉ S from hy), Set.indicator_of_notMem hy, mul_zero]
    have hsub : Sx ⊆ {y : E | δ / 2 < dist y x} := fun y hy ↦ by
      rw [Set.mem_ofPred_eq, dist_comm, dist_eq_norm]
      change δ ≤ ‖x - y‖ at hy; linarith
    have hKx_meas : Measurable (fun z : E ↦ K (x, z)) :=
      hK_meas.comp (measurable_const.prodMk measurable_id)
    simp_rw [hind]
    rw [lintegral_const_mul _ (hKx_meas.indicator hSx_meas)]
    gcongr
    calc
      (∫⁻ y in Metric.ball (0 : E) r, Sx.indicator (fun z ↦ K (x, z)) y)
          ≤ ∫⁻ y, Sx.indicator (fun z ↦ K (x, z)) y :=
            (lintegral_mono_set (subset_univ _)).trans_eq (by rw [Measure.restrict_univ])
      _ = ∫⁻ y in Sx, K (x, y) := lintegral_indicator hSx_meas _
      _ ≤ ∫⁻ y in {y : E | δ / 2 < dist y x}, K (x, y) := lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1) *
            (2 : ℝ) ^ (n : ℝ) * (2 / Real.log 2)) * ENNReal.ofReal ((δ / 2) ^ (-s) / s) :=
          setLIntegral_tail_kernel_le hs (half_pos hδ) x
      _ ≤ C_tail := mul_le_mul_right (ENNReal.ofReal_le_ofReal hdiv2) _
  calc
    (∫⁻ p in B, ENNReal.ofReal |u p.1 - u p.2| * K p ∂(volume.prod volume))
        ≤ 2 * ∫⁻ p in B, ‖u p.1‖ₑ * K p ∂(volume.prod volume) := by
          rw [hsymm, ← two_mul] at hsplit; exact hsplit
    _ = 2 * ∫⁻ x in Metric.ball (0 : E) r,
          ∫⁻ y in Metric.ball (0 : E) r, S.indicator (fun p ↦ ‖u p.1‖ₑ * K p) (x, y) := by
          rw [hprod_ind h1_meas]
    _ ≤ 2 * ∫⁻ x in Metric.ball (0 : E) r, ‖u x‖ₑ * C_tail := by
          gcongr with x; exact hinner x
    _ = (2 * C_tail) * ∫⁻ x in Metric.ball (0 : E) r, ‖u x‖ₑ := by
          rw [lintegral_mul_const' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]; ring
    _ = ENNReal.ofReal (2 * volume.real (Metric.ball (0 : E) 1) *
          (2 : ℝ) ^ (n : ℝ) * (4 / Real.log 2)) *
          ENNReal.ofReal (δ ^ (-s) / s) * ∫⁻ x in Metric.ball (0 : E) r, ‖u x‖ₑ := by
          congr 1; dsimp only [C_tail]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

private theorem setLIntegral_nonlocalDomain_ball_one_far_le
    {s ρ : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hρ : 3 < ρ)
    {u : E → ℝ} (hu : AEStronglyMeasurable u volume) :
    (∫⁻ p in nonlocalDomain (Metric.ball (0 : E) 1) ∩ {p : E × E | ρ ≤ ‖p.1 - p.2‖},
        ENNReal.ofReal |u p.1 - u p.2| *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
      ∂(volume.prod volume)) ≤
      ENNReal.ofReal (4 * (volume.real (Metric.ball (0 : E) 1)) ^ 2 *
          (2 : ℝ) ^ (Module.finrank ℝ E : ℝ) * (6 / Real.log 2)) *
        ENNReal.ofReal (ρ ^ (-s) / s) * eLpNorm u ⊤ volume := by
  have hs_pos : 0 < s := hs.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let n : ℕ := Module.finrank ℝ E
  let B : Set (E × E) := nonlocalDomain (Metric.ball (0 : E) 1) ∩ {p : E × E | ρ ≤ ‖p.1 - p.2‖}
  let K : E × E → ℝ≥0∞ := fun p ↦ (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((n : ℝ) + s)
  have hK_meas : Measurable K := measurable_kernel s
  have hρ_pos : 0 < ρ := by linarith
  have h1 : ∀ᵐ x ∂(volume : Measure E), ‖u x‖ₑ ≤ eLpNorm u ⊤ volume := by
    rw [eLpNorm_exponent_top hu]
    exact ae_le_eLpNormEssSup (f := u) (μ := (volume : Measure E))
  have hae : ∀ᵐ p ∂((volume : Measure E).prod (volume : Measure E)),
      ENNReal.ofReal |u p.1 - u p.2| * K p ≤ (2 * eLpNorm u ⊤ volume) * K p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h1] with p hp1 hp2
    gcongr
    calc
      ENNReal.ofReal |u p.1 - u p.2| = ‖u p.1 - u p.2‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
      _ ≤ ‖u p.1‖ₑ + ‖u p.2‖ₑ := eNorm_sub_le
      _ ≤ eLpNorm u ⊤ volume + eLpNorm u ⊤ volume := add_le_add hp1 hp2
      _ = 2 * eLpNorm u ⊤ volume := (two_mul _).symm
  have hB_sub : B ⊆ (Metric.ball (0 : E) 1 ×ˢ (Metric.ball (0 : E) (ρ - 1))ᶜ) ∪
      ((Metric.ball (0 : E) (ρ - 1))ᶜ ×ˢ Metric.ball (0 : E) 1) := by
    rintro ⟨x, y⟩ ⟨hQ, hdist⟩
    change ρ ≤ ‖x - y‖ at hdist
    have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    rcases mem_nonlocalDomain.mp hQ with hx | hy
    · refine Or.inl ⟨hx, ?_⟩
      have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; linarith
    · refine Or.inr ⟨?_, hy⟩
      have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; linarith
  have hprod_eval {S T : Set E} :
      (∫⁻ p in S ×ˢ T, K p ∂(volume.prod volume)) = ∫⁻ x in S, ∫⁻ y in T, K (x, y) := by
    rw [← Measure.prod_restrict]; exact lintegral_prod K hK_meas.aemeasurable
  have hsymm :
      (∫⁻ p in (Metric.ball (0 : E) (ρ - 1))ᶜ ×ˢ Metric.ball (0 : E) 1, K p ∂(volume.prod volume)) =
        ∫⁻ p in Metric.ball (0 : E) 1 ×ˢ (Metric.ball (0 : E) (ρ - 1))ᶜ, K p
          ∂(volume.prod volume) := by
    rw [hprod_eval, hprod_eval, lintegral_lintegral_swap hK_meas.aemeasurable]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by dsimp only [K]; rw [norm_sub_rev]
  have hB_kern :
      (∫⁻ p in B, K p ∂(volume.prod volume)) ≤
        2 * ∫⁻ x in Metric.ball (0 : E) 1, ∫⁻ y in (Metric.ball (0 : E) (ρ - 1))ᶜ, K (x, y) := by
    refine ((lintegral_mono_set hB_sub).trans (lintegral_union_le _ _ _)).trans_eq ?_
    rw [hsymm, ← two_mul, hprod_eval]
  have htail_sub : ∀ x ∈ Metric.ball (0 : E) 1,
      (Metric.ball (0 : E) (ρ - 1))ᶜ ⊆ {y : E | ρ / 3 < dist y x} := by
    intro x hx y hy
    rw [mem_ball_zero_iff] at hx
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hy
    rw [Set.mem_ofPred_eq, dist_eq_norm]
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (y - x) x
    linarith
  have hdiv3 : (ρ / 3) ^ (-s) / s ≤ 3 * (ρ ^ (-s) / s) := by
    rw [Real.div_rpow hρ_pos.le (by norm_num : (0 : ℝ) ≤ 3),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul,
      show ρ ^ (-s) * (3 : ℝ) ^ s / s = (3 : ℝ) ^ s * (ρ ^ (-s) / s) by ring]
    gcongr
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hs.2.le
  let C_tail : ℝ≥0∞ :=
    ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1) *
      (2 : ℝ) ^ (n : ℝ) * (2 / Real.log 2)) * ENNReal.ofReal (3 * (ρ ^ (-s) / s))
  have hdouble :
      (∫⁻ x in Metric.ball (0 : E) 1, ∫⁻ y in (Metric.ball (0 : E) (ρ - 1))ᶜ, K (x, y)) ≤
        C_tail * volume (Metric.ball (0 : E) 1) := by
    refine (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_).trans_eq (setLIntegral_const _ _)
    exact ((lintegral_mono_set (htail_sub x hx)).trans
      (setLIntegral_tail_kernel_le hs (by positivity) x)).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal hdiv3) _)
  refine (lintegral_mono_ae (ae_restrict_of_ae hae)).trans ?_
  rw [lintegral_const_mul _ hK_meas]
  refine (mul_le_mul_right (hB_kern.trans (mul_le_mul_right hdouble 2)) _).trans_eq ?_
  calc
    _ = (4 * (C_tail * volume (Metric.ball (0 : E) 1))) * eLpNorm u ⊤ volume := by ring
    _ = _ := by
          congr 1; dsimp only [C_tail]
          rw [← ofReal_measureReal measure_ball_lt_top.ne,
            show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smul_image_ball_zero {R : ℝ} (hR : 0 < R) (r : ℝ) :
    (R • ·) '' Metric.ball (0 : E) r = Metric.ball (0 : E) (r * R) := by
  ext y
  simp only [mem_image, mem_ball_zero_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm]
    exact mul_lt_mul_of_pos_right hx hR
  · intro hy
    refine ⟨R⁻¹ • y, ?_, smul_inv_smul₀ hR.ne' y⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, inv_mul_lt_iff₀ hR]
    simpa [mul_comm] using hy

private theorem setLIntegral_smul_eq_measure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) (S : Set F) (f : F → ℝ≥0∞) :
    (∫⁻ x in (R • ·) '' S, f x ∂μ) =
      ENNReal.ofReal (R ^ Module.finrank ℝ F) * ∫⁻ x in S, f (R • x) ∂μ := by
  let e : F ≃ᵐ F := (Homeomorph.smulOfNeZero R hR.ne').toMeasurableEquiv
  have hemb : MeasurableEmbedding e := e.measurableEmbedding
  have hmap : Measure.map e μ = ENNReal.ofReal ((R ^ Module.finrank ℝ F)⁻¹) • μ := by
    change Measure.map (R • · : F → F) _ = _
    rw [Measure.map_addHaar_smul _ hR.ne', abs_inv, abs_pow, abs_of_nonneg hR.le]
  have hmapS : (μ.restrict S).map e =
      ENNReal.ofReal ((R ^ Module.finrank ℝ F)⁻¹) • (μ.restrict ((R • ·) '' S)) := by
    have hpre : e ⁻¹' ((R • ·) '' S) = S := Set.preimage_image_eq S hemb.injective
    conv_lhs => rw [← hpre]
    rw [← hemb.restrict_map, hmap, Measure.restrict_smul]
  have hpos : 0 < R ^ Module.finrank ℝ F := pow_pos hR _
  have hrestrict : μ.restrict ((R • ·) '' S) =
      ENNReal.ofReal (R ^ Module.finrank ℝ F) • ((μ.restrict S).map e) := by
    rw [hmapS, smul_smul, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
      ENNReal.ofReal_one, one_smul]
  rw [hrestrict, lintegral_smul_measure, hemb.lintegral_map, smul_eq_mul]; rfl

private theorem setLIntegral_ball_comp_smul {R : ℝ} (hR : 0 < R) (r : ℝ) (f : E → ℝ≥0∞) :
    (∫⁻ x in Metric.ball (0 : E) r, f (R • x)) =
      ENNReal.ofReal (R ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ y in Metric.ball (0 : E) (r * R), f y := by
  have hpos : 0 < R ^ Module.finrank ℝ E := pow_pos hR _
  have hmul : ENNReal.ofReal (R ^ (-(Module.finrank ℝ E : ℝ))) *
      ENNReal.ofReal (R ^ Module.finrank ℝ E) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
      Real.rpow_natCast, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  rw [← smul_image_ball_zero hR r, setLIntegral_smul_eq_measure volume hR, ← mul_assoc, hmul,
    one_mul]

private theorem eLpNorm_top_comp_equiv (e : E ≃ᵐ E)
    (he : QuasiMeasurePreserving e volume volume)
    (hesym : QuasiMeasurePreserving e.symm volume volume) {u : E → ℝ}
    (hu : AEStronglyMeasurable u volume) :
    eLpNorm (fun x : E ↦ u (e x)) ⊤ volume = eLpNorm u ⊤ volume := by
  have hle : ∀ {f : E → E} {w : E → ℝ}, QuasiMeasurePreserving f volume volume →
      AEStronglyMeasurable w volume →
      eLpNorm (fun x : E ↦ w (f x)) ⊤ volume ≤ eLpNorm w ⊤ volume := by
    intro f w hf hw
    change eLpNorm (w ∘ f) ⊤ volume ≤ eLpNorm w ⊤ volume
    rw [eLpNorm_exponent_top (hw.comp_quasiMeasurePreserving hf), eLpNorm_exponent_top hw]
    exact essSup_le_of_ae_le _ (hf.ae (ae_le_eLpNormEssSup (f := w) (μ := (volume : Measure E))))
  refine le_antisymm (hle he hu) ?_
  have hback := hle hesym (hu.comp_quasiMeasurePreserving he)
  simpa only [Function.comp_def, MeasurableEquiv.apply_symm_apply] using hback

private theorem eLpNorm_top_comp_smul {R : ℝ} (hR : 0 < R) {u : E → ℝ}
    (hu : AEStronglyMeasurable u volume) :
    eLpNorm (fun x : E ↦ u (R • x)) ⊤ volume = eLpNorm u ⊤ volume := by
  have hqmp {r : ℝ} (hr : r ≠ 0) : QuasiMeasurePreserving (r • · : E → E) volume volume :=
    ⟨(Homeomorph.smulOfNeZero r hr).measurable.aemeasurable, by
      rw [Measure.map_addHaar_smul _ hr]
      exact Measure.AbsolutelyContinuous.smul_left .rfl _⟩
  exact eLpNorm_top_comp_equiv (Homeomorph.smulOfNeZero R hR.ne').toMeasurableEquiv
    (hqmp hR.ne') (hqmp (inv_ne_zero hR.ne')) hu

private theorem setLIntegral_nonlocalDomain_ball_smul (s : ℝ) {R : ℝ} (hR : 0 < R) (u : E → ℝ) :
    (∫⁻ p in nonlocalDomain (Metric.ball (0 : E) R),
        ENNReal.ofReal |u p.1 - u p.2| *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
      ∂(volume.prod volume)) =
      ENNReal.ofReal (R ^ ((Module.finrank ℝ E : ℝ) - s)) *
        ∫⁻ p in nonlocalDomain (Metric.ball (0 : E) 1),
          ENNReal.ofReal |u (R • p.1) - u (R • p.2)| *
            (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
        ∂(volume.prod volume) := by
  let n : ℕ := Module.finrank ℝ E
  have hball_im : (R • ·) '' Metric.ball (0 : E) 1 = Metric.ball (0 : E) R := by
    simpa [one_mul] using smul_image_ball_zero (E := E) hR 1
  rw [← hball_im, nonlocalDomain_smul hR.ne',
    setLIntegral_smul_eq_measure (volume.prod volume) hR, Module.finrank_prod]
  have hRpow :
      (ENNReal.ofReal R)⁻¹ ^ ((n : ℝ) + s) = ENNReal.ofReal (R ^ (-((n : ℝ) + s))) := by
    rw [← ENNReal.ofReal_inv_of_pos hR, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hR),
      Real.inv_rpow hR.le, Real.rpow_neg hR.le]
  have hpt (p : E × E) :
      ENNReal.ofReal |u (R • p).1 - u (R • p).2| *
          (ENNReal.ofReal ‖(R • p).1 - (R • p).2‖)⁻¹ ^ ((n : ℝ) + s) =
        ENNReal.ofReal (R ^ (-((n : ℝ) + s))) *
          (ENNReal.ofReal |u (R • p.1) - u (R • p.2)| *
            (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((n : ℝ) + s)) := by
    change ENNReal.ofReal |u (R • p.1) - u (R • p.2)| *
        (ENNReal.ofReal ‖R • p.1 - R • p.2‖)⁻¹ ^ ((n : ℝ) + s) = _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, ENNReal.ofReal_mul hR.le,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hR).ne') (Or.inl ENNReal.ofReal_ne_top),
      ennreal_mul_rpow_of_ne_zero_ne_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hR).ne'),
      hRpow]
    ring
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hR.le _), ← Real.rpow_natCast R (n + n),
    ← Real.rpow_add hR]
  congr 1; congr 1; congr 1
  dsimp only [n]; push_cast; ring

end InterpolationHelpers

/-! ### Fractional-to-BV interpolation inequalities -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Ball `L^1`--`BV` fractional interpolation inequality: there exists a positive constant `C`
depending only on `E` (in fact only on `dim E`) such that for every `s ∈ (0, 1)`, `r > 0`, and
locally integrable `u : E → ℝ`,
`∫⁻_{(x, y) ∈ B_r × B_r} |u(x) - u(y)| / ‖x - y‖^{n + s} ≤`
`(C / (s * (1 - s))) * (∫⁻_{B_r} ‖u‖ₑ)^{1 - s} * |Du|(B_r)^s`. -/
theorem setLIntegral_ball_prod_ball_le_interpolation :
    ∃ C : ℝ, 0 < C ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∀ r > 0,
      ∀ u : E → ℝ, LocallyIntegrable u volume →
        (∫⁻ p in Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r,
            ENNReal.ofReal |u p.1 - u p.2| *
              (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
          ∂(volume.prod volume)) ≤
          ENNReal.ofReal (C / (s * (1 - s))) *
            (∫⁻ x in Metric.ball (0 : E) r, ‖u x‖ₑ) ^ (1 - s) *
            (TauCeti.totalVariationOn volume ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ u) ^ s := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · refine ⟨1, zero_lt_one, fun s _ r _ u _ ↦ ?_⟩
    have hzero : ∀ p : E × E,
        ENNReal.ofReal |u p.1 - u p.2| *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) = 0 := fun p ↦ by
      rw [Subsingleton.elim p.1 p.2, sub_self, abs_zero, ENNReal.ofReal_zero, zero_mul]
    simp_rw [hzero, lintegral_zero]; exact zero_le
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hvol_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_near : ℝ := (n : ℝ) * volume.real (Metric.ball (0 : E) 1)
  let C_far : ℝ := 2 * volume.real (Metric.ball (0 : E) 1) *
    (2 : ℝ) ^ (n : ℝ) * (4 / Real.log 2)
  let C_both : ℝ := max C_near C_far
  have hC_near_pos : 0 < C_near := mul_pos hn_pos hvol_pos
  have hC_far_nonneg : 0 ≤ C_far := by positivity
  have hC_both_pos : 0 < C_both := lt_of_lt_of_le hC_near_pos (le_max_left C_near C_far)
  refine ⟨2 * C_both, by positivity, fun s hs r hr u hu ↦ ?_⟩
  have hs_pos : 0 < s := hs.1
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hs1s : 0 < s * (1 - s) := mul_pos hs_pos h1s
  let F : E × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal |u p.1 - u p.2| * (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((n : ℝ) + s)
  let A : ℝ≥0∞ := ∫⁻ x in Metric.ball (0 : E) r, ‖u x‖ₑ
  let B : ℝ≥0∞ := TauCeti.totalVariationOn volume ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ u
  let K : ℝ≥0∞ := ∫⁻ p in Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r, F p ∂(volume.prod volume)
  have hA_lt_top : A < ⊤ :=
    (lintegral_mono_set Metric.ball_subset_closedBall).trans_lt
      (hu.integrableOn_isCompact (isCompact_closedBall 0 r)).2
  have hsplit_bound : ∀ δ > 0,
      K ≤ ENNReal.ofReal (C_both / (s * (1 - s))) *
        (ENNReal.ofReal (δ ^ (1 - s)) * B + ENNReal.ofReal (δ ^ (-s)) * A) := by
    intro δ hδ
    have hsplit : Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r ⊆
        ((Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r) ∩ {p : E × E | ‖p.1 - p.2‖ < δ}) ∪
        ((Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r) ∩ {p : E × E | δ ≤ ‖p.1 - p.2‖}) :=
      fun p hp ↦ (lt_or_ge ‖p.1 - p.2‖ δ).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩)
    have hinv1s : 1 / (1 - s) ≤ 1 / (s * (1 - s)) := by
      rw [div_le_div_iff₀ h1s hs1s]; nlinarith [hs.1, hs.2]
    have hinvs : 1 / s ≤ 1 / (s * (1 - s)) := by
      rw [div_le_div_iff₀ hs_pos hs1s]; nlinarith [hs.1, hs.2]
    have hc1 : ENNReal.ofReal C_near * ENNReal.ofReal (δ ^ (1 - s) / (1 - s)) ≤
        ENNReal.ofReal (C_both / (s * (1 - s))) * ENNReal.ofReal (δ ^ (1 - s)) := by
      rw [← ENNReal.ofReal_mul hC_near_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show C_near * (δ ^ (1 - s) / (1 - s)) = C_near * (1 / (1 - s)) * δ ^ (1 - s) by ring,
        show C_both / (s * (1 - s)) * δ ^ (1 - s) = C_both * (1 / (s * (1 - s))) * δ ^ (1 - s) by
          ring]
      gcongr; exact le_max_left _ _
    have hc2 : ENNReal.ofReal C_far * ENNReal.ofReal (δ ^ (-s) / s) ≤
        ENNReal.ofReal (C_both / (s * (1 - s))) * ENNReal.ofReal (δ ^ (-s)) := by
      rw [← ENNReal.ofReal_mul hC_far_nonneg, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show C_far * (δ ^ (-s) / s) = C_far * (1 / s) * δ ^ (-s) by ring,
        show C_both / (s * (1 - s)) * δ ^ (-s) = C_both * (1 / (s * (1 - s))) * δ ^ (-s) by ring]
      gcongr; exact le_max_right _ _
    calc
      K ≤ (∫⁻ p in (Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r) ∩
              {p : E × E | ‖p.1 - p.2‖ < δ}, F p ∂(volume.prod volume)) +
          (∫⁻ p in (Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r) ∩
              {p : E × E | δ ≤ ‖p.1 - p.2‖}, F p ∂(volume.prod volume)) :=
          (lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)
      _ ≤ ENNReal.ofReal C_near * ENNReal.ofReal (δ ^ (1 - s) / (1 - s)) * B +
            ENNReal.ofReal C_far * ENNReal.ofReal (δ ^ (-s) / s) * A :=
          add_le_add (setLIntegral_ball_prod_ball_near_le (r := r) hs hδ hu)
            (setLIntegral_ball_prod_ball_far_le (r := r) hs hδ hu.aestronglyMeasurable)
      _ ≤ (ENNReal.ofReal (C_both / (s * (1 - s))) * ENNReal.ofReal (δ ^ (1 - s))) * B +
            (ENNReal.ofReal (C_both / (s * (1 - s))) * ENNReal.ofReal (δ ^ (-s))) * A :=
          add_le_add (mul_le_mul_left hc1 B) (mul_le_mul_left hc2 A)
      _ = _ := by ring
  change K ≤ ENNReal.ofReal (2 * C_both / (s * (1 - s))) * A ^ (1 - s) * B ^ s
  by_cases hA0 : A = 0
  · have hu_ae : ∀ᵐ x ∂((volume : Measure E).restrict (Metric.ball (0 : E) r)), u x = 0 := by
      filter_upwards [(lintegral_eq_zero_iff' hu.aestronglyMeasurable.eNorm.restrict).mp hA0]
        with x hx
      simpa using hx
    have hprod_ae :
        ∀ᵐ p ∂(((volume : Measure E).prod (volume : Measure E)).restrict
            (Metric.ball (0 : E) r ×ˢ Metric.ball (0 : E) r)), F p = 0 := by
      rw [← Measure.prod_restrict]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu_ae,
        Measure.quasiMeasurePreserving_snd.ae hu_ae] with p hp1 hp2
      simp [F, hp1, hp2]
    have hK0 : K = 0 := (lintegral_congr_ae hprod_ae).trans lintegral_zero
    rw [hK0]; exact zero_le
  · by_cases hBt : B = ⊤
    · have hCpos : ENNReal.ofReal (2 * C_both / (s * (1 - s))) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hApos : A ^ (1 - s) ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hA_lt_top.ne).ne'
      rw [hBt, ENNReal.top_rpow_of_pos hs_pos, ENNReal.mul_top (mul_ne_zero hCpos hApos)]
      exact le_top
    · by_cases hB0 : B = 0
      · have hAeq : A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA_lt_top.ne).symm
        let M : ℝ := (C_both / (s * (1 - s))) * A.toReal
        have hM_pos : 0 < M := mul_pos (by positivity) (ENNReal.toReal_pos hA0 hA_lt_top.ne)
        have hK_le : ∀ δ > 0, K ≤ ENNReal.ofReal (M * δ ^ (-s)) := by
          intro δ hδ
          have h := hsplit_bound δ hδ
          rw [hB0, mul_zero, zero_add] at h
          refine h.trans_eq ?_
          conv_lhs => rw [hAeq]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [M]; ring
        have hK_ne_top : K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hK_le 1 zero_lt_one)
        have hK0 : K = 0 := by
          by_contra hKne
          have hKreal_pos : 0 < K.toReal := ENNReal.toReal_pos hKne hK_ne_top
          let δ : ℝ := (2 * M / K.toReal) ^ (1 / s)
          have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
          have hδ_pow : δ ^ (-s) = K.toReal / (2 * M) := by
            dsimp only [δ]
            rw [← Real.rpow_mul (by positivity),
              show (1 / s) * (-s) = -1 by field_simp [hs_pos.ne'],
              Real.rpow_neg_one, inv_div]
          have hle := hK_le δ hδ_pos
          rw [← ENNReal.ofReal_toReal hK_ne_top,
            ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
          have hval : M * δ ^ (-s) = K.toReal / 2 := by rw [hδ_pow]; field_simp [hM_pos.ne']
          linarith
        rw [hK0]; exact zero_le
      · let a : ℝ := A.toReal
        let b : ℝ := B.toReal
        have ha_pos : 0 < a := ENNReal.toReal_pos hA0 hA_lt_top.ne
        have hb_pos : 0 < b := ENNReal.toReal_pos hB0 hBt
        let δ : ℝ := a / b
        have hδ_pos : 0 < δ := div_pos ha_pos hb_pos
        have hterm1 : δ ^ (1 - s) * b = a ^ (1 - s) * b ^ s := by
          dsimp only [δ]
          rw [Real.div_rpow ha_pos.le hb_pos.le, div_eq_mul_inv, mul_assoc,
            ← Real.rpow_neg hb_pos.le, ← Real.rpow_add_one hb_pos.ne',
            show -(1 - s) + 1 = s by ring]
        have hterm2 : δ ^ (-s) * a = a ^ (1 - s) * b ^ s := by
          dsimp only [δ]
          rw [Real.div_rpow ha_pos.le hb_pos.le, Real.rpow_neg hb_pos.le, div_inv_eq_mul,
            mul_comm (a ^ (-s)), mul_assoc, ← Real.rpow_add_one ha_pos.ne',
            show -s + 1 = 1 - s by ring, mul_comm]
        have hAeq : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hA_lt_top.ne).symm
        have hBeq : B = ENNReal.ofReal b := (ENNReal.ofReal_toReal hBt).symm
        refine (hsplit_bound δ hδ_pos).trans_eq ?_
        rw [hAeq, hBeq,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ_pos.le _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ_pos.le _),
          hterm1, hterm2, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos hb_pos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Fractional-to-BV interpolation inequality on `𝒬(B_R)` (Theorem 3.1): there exists a positive
constant `C` depending only on `E` (in fact only on `dim E`) such that for every `s ∈ (0, 1)`,
`R > 0`, `u ∈ BV_loc(E)`, and `ε ∈ (0, 3^{-s})`,
`∫⁻_{(x, y) ∈ 𝒬(B_R)} |u(x) - u(y)| / ‖x - y‖^{n + s} ≤`
`(C / s) * ((1 / (1 - s)) * (∫⁻_{B_{2 ε^{-1/s} R}} ‖u‖ₑ)^{1 - s} * |Du|(B_{2 ε^{-1/s} R})^s +`
`  ε * R^{n - s} * ‖u‖_{L^∞})`. -/
theorem setLIntegral_nonlocalDomain_ball_le_interpolation :
    ∃ C : ℝ, 0 < C ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∀ R > 0,
      ∀ u : E → ℝ, MemBVLoc volume u →
      ∀ ε ∈ Set.Ioo (0 : ℝ) ((3 : ℝ) ^ (-s)),
        (∫⁻ p in nonlocalDomain (Metric.ball (0 : E) R),
            ENNReal.ofReal |u p.1 - u p.2| *
              (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
          ∂(volume.prod volume)) ≤
          ENNReal.ofReal (C / s) *
            (ENNReal.ofReal (1 / (1 - s)) *
                (∫⁻ x in Metric.ball (0 : E) (2 * ε ^ (-1 / s) * R), ‖u x‖ₑ) ^ (1 - s) *
                (TauCeti.totalVariationOn volume
                  ⟨Metric.ball 0 (2 * ε ^ (-1 / s) * R), Metric.isOpen_ball⟩ u) ^ s +
              ENNReal.ofReal (ε * R ^ ((Module.finrank ℝ E : ℝ) - s)) *
                eLpNorm u ⊤ volume) := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · refine ⟨1, zero_lt_one, fun s _ R _ u _ ε _ ↦ ?_⟩
    have hzero : ∀ p : E × E,
        ENNReal.ofReal |u p.1 - u p.2| *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) = 0 := fun p ↦ by
      rw [Subsingleton.elim p.1 p.2, sub_self, abs_zero, ENNReal.ofReal_zero, zero_mul]
    simp_rw [hzero, lintegral_zero]; exact zero_le
  obtain ⟨C₁, hC₁_pos, hball_int⟩ := setLIntegral_ball_prod_ball_le_interpolation (E := E)
  let n : ℕ := Module.finrank ℝ E
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₂ : ℝ := 4 * (volume.real (Metric.ball (0 : E) 1)) ^ 2 *
    (2 : ℝ) ^ (n : ℝ) * (6 / Real.log 2)
  let C : ℝ := max C₁ C₂
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left C₁ C₂)
  refine ⟨C, hC_pos, fun s hs R hR u hu ε hε ↦ ?_⟩
  have hs_pos : 0 < s := hs.1
  have hε_pos : 0 < ε := hε.1
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  let ρ : ℝ := ε ^ (-1 / s)
  have hρ_gt3 : 3 < ρ := three_lt_rpow_neg_inv hs hε
  have h2ρ_pos : 0 < 2 * ρ := by linarith
  have hρ_pows : ρ ^ (-s) = ε := by
    dsimp only [ρ]
    rw [← Real.rpow_mul hε_pos.le, show (-1 / s) * (-s) = 1 by field_simp [hs_pos.ne'],
      Real.rpow_one]
  let uR : E → ℝ := fun x ↦ u (R • x)
  have huR : MemBVLoc volume uR := hu.comp_smul hR
  let FR : E × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal |uR p.1 - uR p.2| * (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((n : ℝ) + s)
  have hnear_sub : nonlocalDomain (Metric.ball (0 : E) 1) ∩ {p : E × E | ‖p.1 - p.2‖ < ρ} ⊆
      Metric.ball (0 : E) (2 * ρ) ×ˢ Metric.ball (0 : E) (2 * ρ) := by
    rintro ⟨x, y⟩ ⟨hQ, hdist⟩
    change ‖x - y‖ < ρ at hdist
    rcases mem_nonlocalDomain.mp hQ with hx | hy
    · rw [mem_ball_zero_iff] at hx
      refine ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr ?_⟩
      have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
      linarith
    · rw [mem_ball_zero_iff] at hy
      refine ⟨mem_ball_zero_iff.mpr ?_, mem_ball_zero_iff.mpr (by linarith)⟩
      have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
        calc ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
          _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
      linarith
  have hunit :
      (∫⁻ p in nonlocalDomain (Metric.ball (0 : E) 1), FR p ∂(volume.prod volume)) ≤
        ENNReal.ofReal (C / s) *
          (ENNReal.ofReal (1 / (1 - s)) *
              (∫⁻ x in Metric.ball (0 : E) (2 * ρ), ‖uR x‖ₑ) ^ (1 - s) *
              (TauCeti.totalVariationOn volume
                ⟨Metric.ball 0 (2 * ρ), Metric.isOpen_ball⟩ uR) ^ s +
            ENNReal.ofReal ε * eLpNorm uR ⊤ volume) := by
    have hsplit : nonlocalDomain (Metric.ball (0 : E) 1) ⊆
        (nonlocalDomain (Metric.ball (0 : E) 1) ∩ {p : E × E | ‖p.1 - p.2‖ < ρ}) ∪
        (nonlocalDomain (Metric.ball (0 : E) 1) ∩ {p : E × E | ρ ≤ ‖p.1 - p.2‖}) :=
      fun p hp ↦ (lt_or_ge ‖p.1 - p.2‖ ρ).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩)
    have hnear := (lintegral_mono_set hnear_sub).trans
      (hball_int s hs (2 * ρ) h2ρ_pos uR huR.locallyIntegrable)
    have hfar := setLIntegral_nonlocalDomain_ball_one_far_le hs hρ_gt3
      huR.locallyIntegrable.aestronglyMeasurable
    rw [hρ_pows] at hfar
    have hc1 : ENNReal.ofReal (C₁ / (s * (1 - s))) ≤
        ENNReal.ofReal (C / s) * ENNReal.ofReal (1 / (1 - s)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show C₁ / (s * (1 - s)) = (C₁ / s) * (1 / (1 - s)) by field_simp]
      gcongr; exact le_max_left C₁ C₂
    have hc2 : ENNReal.ofReal C₂ * ENNReal.ofReal (ε / s) ≤
        ENNReal.ofReal (C / s) * ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul hC₂_nonneg, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show C₂ * (ε / s) = (C₂ / s) * ε by ring]
      gcongr; exact le_max_right C₁ C₂
    refine ((lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)).trans ?_
    refine (add_le_add hnear hfar).trans ?_
    calc
      _ ≤ (ENNReal.ofReal (C / s) * ENNReal.ofReal (1 / (1 - s))) *
            (∫⁻ x in Metric.ball (0 : E) (2 * ρ), ‖uR x‖ₑ) ^ (1 - s) *
            (TauCeti.totalVariationOn volume
              ⟨Metric.ball 0 (2 * ρ), Metric.isOpen_ball⟩ uR) ^ s +
          (ENNReal.ofReal (C / s) * ENNReal.ofReal ε) * eLpNorm uR ⊤ volume := by gcongr
      _ = _ := by ring
  have hmaps1 : MapsTo (fun x : E ↦ R • x)
      (⟨Metric.ball 0 (2 * ρ), Metric.isOpen_ball⟩ : Opens E)
      (⟨Metric.ball 0 (2 * ρ * R), Metric.isOpen_ball⟩ : Opens E) := fun x hx ↦ by
    change R • x ∈ Metric.ball (0 : E) (2 * ρ * R)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le, mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hx) hR
  have hmaps2 : MapsTo (fun y : E ↦ R⁻¹ • y)
      (⟨Metric.ball 0 (2 * ρ * R), Metric.isOpen_ball⟩ : Opens E)
      (⟨Metric.ball 0 (2 * ρ), Metric.isOpen_ball⟩ : Opens E) := fun y hy ↦ by
    change R⁻¹ • y ∈ Metric.ball (0 : E) (2 * ρ)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, inv_mul_lt_iff₀ hR]
    simpa [mul_comm] using mem_ball_zero_iff.mp hy
  have hL1_pow :
      (∫⁻ x in Metric.ball (0 : E) (2 * ρ), ‖uR x‖ₑ) ^ (1 - s) =
        ENNReal.ofReal (R ^ (-(n : ℝ) * (1 - s))) *
          (∫⁻ y in Metric.ball (0 : E) (2 * ρ * R), ‖u y‖ₑ) ^ (1 - s) := by
    rw [setLIntegral_ball_comp_smul hR (2 * ρ) (fun y ↦ ‖u y‖ₑ),
      ennreal_mul_rpow_of_ne_zero_ne_top
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_mul hR.le]
  have hTV_pow :
      (TauCeti.totalVariationOn volume ⟨Metric.ball 0 (2 * ρ), Metric.isOpen_ball⟩ uR) ^ s =
        ENNReal.ofReal (R ^ ((1 - (n : ℝ)) * s)) *
          (TauCeti.totalVariationOn volume
            ⟨Metric.ball 0 (2 * ρ * R), Metric.isOpen_ball⟩ u) ^ s := by
    have hTV :
        TauCeti.totalVariationOn volume ⟨Metric.ball 0 (2 * ρ), Metric.isOpen_ball⟩ uR =
          ENNReal.ofReal (R ^ (1 - (n : ℝ))) *
            TauCeti.totalVariationOn volume ⟨Metric.ball 0 (2 * ρ * R), Metric.isOpen_ball⟩ u := by
      rw [TauCeti.totalVariationOn_comp_smul hmaps1 hmaps2, abs_of_pos hR]
      congr 2
      rw [div_eq_mul_inv, ← Real.rpow_natCast R n, ← Real.rpow_neg hR.le,
        show (1 : ℝ) - (n : ℝ) = 1 + -(n : ℝ) by ring, Real.rpow_add hR, Real.rpow_one]
    rw [hTV, ennreal_mul_rpow_of_ne_zero_ne_top
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_mul hR.le]
  have hR_cancel :
      ENNReal.ofReal (R ^ ((n : ℝ) - s)) *
          (ENNReal.ofReal (R ^ (-(n : ℝ) * (1 - s))) * ENNReal.ofReal (R ^ ((1 - (n : ℝ)) * s))) =
        1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ← Real.rpow_add hR, ← Real.rpow_add hR,
      show (n : ℝ) - s + (-(n : ℝ) * (1 - s) + (1 - (n : ℝ)) * s) = 0 by ring,
      Real.rpow_zero, ENNReal.ofReal_one]
  rw [setLIntegral_nonlocalDomain_ball_smul s hR u]
  refine (mul_le_mul_right hunit _).trans_eq ?_
  rw [hL1_pow, hTV_pow, eLpNorm_top_comp_smul hR hu.locallyIntegrable.aestronglyMeasurable]
  calc
    _ = ENNReal.ofReal (C / s) *
          ((ENNReal.ofReal (R ^ ((n : ℝ) - s)) *
              (ENNReal.ofReal (R ^ (-(n : ℝ) * (1 - s))) *
                ENNReal.ofReal (R ^ ((1 - (n : ℝ)) * s)))) *
              (ENNReal.ofReal (1 / (1 - s)) *
                (∫⁻ y in Metric.ball (0 : E) (2 * ρ * R), ‖u y‖ₑ) ^ (1 - s) *
                (TauCeti.totalVariationOn volume
                  ⟨Metric.ball 0 (2 * ρ * R), Metric.isOpen_ball⟩ u) ^ s) +
            (ENNReal.ofReal (R ^ ((n : ℝ) - s)) * ENNReal.ofReal ε) * eLpNorm u ⊤ volume) := by
          ring
    _ = _ := by
          rw [hR_cancel, one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), mul_comm _ ε]

/-- Translation-invariant fractional-to-BV interpolation inequality on `𝒬(B_R(x₀))` for arbitrary
center `x₀ : E` (Theorem 3.1). -/
theorem setLIntegral_nonlocalDomain_ball_center_le_interpolation :
    ∃ C : ℝ, 0 < C ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x₀ : E,
      ∀ R > 0,
      ∀ u : E → ℝ, MemBVLoc volume u →
      ∀ ε ∈ Set.Ioo (0 : ℝ) ((3 : ℝ) ^ (-s)),
        (∫⁻ p in nonlocalDomain (Metric.ball x₀ R),
            ENNReal.ofReal |u p.1 - u p.2| *
              (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
          ∂(volume.prod volume)) ≤
          ENNReal.ofReal (C / s) *
            (ENNReal.ofReal (1 / (1 - s)) *
                (∫⁻ x in Metric.ball x₀ (2 * ε ^ (-1 / s) * R), ‖u x‖ₑ) ^ (1 - s) *
                (TauCeti.totalVariationOn volume
                  ⟨Metric.ball x₀ (2 * ε ^ (-1 / s) * R), Metric.isOpen_ball⟩ u) ^ s +
              ENNReal.ofReal (ε * R ^ ((Module.finrank ℝ E : ℝ) - s)) *
                eLpNorm u ⊤ volume) := by
  obtain ⟨C, hC, hthm⟩ := setLIntegral_nonlocalDomain_ball_le_interpolation (E := E)
  refine ⟨C, hC, fun s hs x₀ R hR u hu ε hε ↦ ?_⟩
  let v : E → ℝ := fun x ↦ u (x + x₀)
  let r : ℝ := 2 * ε ^ (-1 / s) * R
  let e : E × E ≃ᵐ E × E :=
    (MeasurableEquiv.addRight x₀).prodCongr (MeasurableEquiv.addRight x₀)
  have he_mp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_add_right volume x₀).prod (measurePreserving_add_right volume x₀)
  have hQ_pre : e ⁻¹' nonlocalDomain (Metric.ball x₀ R) =
    nonlocalDomain (Metric.ball (0 : E) R) := by
    ext ⟨x, y⟩
    change (x + x₀, y + x₀) ∈ nonlocalDomain (Metric.ball x₀ R) ↔ _
    simp [mem_nonlocalDomain, Metric.mem_ball, dist_eq_norm]
  have hLHS :
      (∫⁻ p in nonlocalDomain (Metric.ball x₀ R),
          ENNReal.ofReal |u p.1 - u p.2| *
            (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
        ∂(volume.prod volume)) =
        ∫⁻ p in nonlocalDomain (Metric.ball (0 : E) R),
          ENNReal.ofReal |v p.1 - v p.2| *
            (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
        ∂(volume.prod volume) := by
    rw [← he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding, hQ_pre]
    refine lintegral_congr fun p ↦ ?_
    change ENNReal.ofReal |u (p.1 + x₀) - u (p.2 + x₀)| *
        (ENNReal.ofReal ‖(p.1 + x₀) - (p.2 + x₀)‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) = _
    rw [add_sub_add_right_eq_sub]
  have hL1 :
      (∫⁻ x in Metric.ball (0 : E) r, ‖v x‖ₑ) = ∫⁻ x in Metric.ball x₀ r, ‖u x‖ₑ := by
    have hball_pre : (· + x₀) ⁻¹' Metric.ball x₀ r = Metric.ball (0 : E) r := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hball_pre]
    exact (measurePreserving_add_right volume x₀).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight x₀).measurableEmbedding (fun x ↦ ‖u x‖ₑ) (Metric.ball x₀ r)
  have hTV :
      TauCeti.totalVariationOn volume ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ v =
        TauCeti.totalVariationOn volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ u :=
    TauCeti.totalVariationOn_comp_add_right
      (fun x hx ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hx)
      (fun y hy ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hLinf : eLpNorm v ⊤ volume = eLpNorm u ⊤ volume :=
    eLpNorm_top_comp_equiv (MeasurableEquiv.addRight x₀)
      (measurePreserving_add_right volume x₀).quasiMeasurePreserving
      (measurePreserving_add_right volume (-x₀)).quasiMeasurePreserving
      hu.locallyIntegrable.aestronglyMeasurable
  rw [hLHS, ← hL1, ← hTV, ← hLinf]
  exact hthm s hs R hR v (hu.comp_addRight x₀) ε hε

/-- Translation-invariant interpolation bound for the restricted fractional `s`-perimeter on open
balls `Metric.ball x₀ R` with arbitrary center `x₀ : E` (Corollary 3.2). -/
theorem fractionalPerimeter_ball_center_le_interpolation :
    ∃ C : ℝ, 0 < C ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x₀ : E,
      ∀ R > 0,
      ∀ E₀ : Set E, TauCeti.HasLocallyFinitePerimeterOn volume ⊤ E₀ →
      ∀ ε ∈ Set.Ioo (0 : ℝ) ((3 : ℝ) ^ (-s)),
        fractionalPerimeter s E₀ (Metric.ball x₀ R) ≤
          ENNReal.ofReal (C / s) *
            (ENNReal.ofReal (1 / (1 - s)) *
                (min (volume (E₀ ∩ Metric.ball x₀ (2 * ε ^ (-1 / s) * R)))
                  (volume (Metric.ball x₀ (2 * ε ^ (-1 / s) * R) \ E₀))) ^ (1 - s) *
                (TauCeti.perimeter volume
                  ⟨Metric.ball x₀ (2 * ε ^ (-1 / s) * R), Metric.isOpen_ball⟩ E₀) ^ s +
              ENNReal.ofReal (ε * R ^ ((Module.finrank ℝ E : ℝ) - s))) := by
  obtain ⟨C, hC, hthm⟩ := setLIntegral_nonlocalDomain_ball_center_le_interpolation (E := E)
  refine ⟨C, hC, fun s hs x₀ R hR E₀ hE₀ ε hε ↦ ?_⟩
  set r : ℝ := 2 * ε ^ (-1 / s) * R
  have hE₀_null : NullMeasurableSet E₀ volume := by
    simpa [Opens.coe_top] using hE₀.nullMeasurableSet_restrict
  have hBV : MemBVLoc volume (E₀.indicator (1 : E → ℝ)) :=
    memBVLoc_indicator_of_hasLocallyFinitePerimeterOn hE₀
  have hBVc : MemBVLoc volume (E₀ᶜ.indicator (1 : E → ℝ)) := by
    rw [memBVLoc_iff]
    refine ⟨?_, fun Ω hΩ ↦ ?_⟩
    · have hsub : E₀ᶜ.indicator (1 : E → ℝ) = fun x ↦ (1 : ℝ) - E₀.indicator 1 x := by
        ext x; by_cases hx : x ∈ E₀ <;> simp [hx]
      rw [hsub]; exact (locallyIntegrable_const (1 : ℝ)).sub hBV.locallyIntegrable
    · rw [← TauCeti.perimeter_def, TauCeti.perimeter_compl, TauCeti.perimeter_def]
      exact hBV.totalVariationOn_lt_top hΩ
  have hbound_for : ∀ (S : Set E), NullMeasurableSet S volume →
      MemBVLoc volume (S.indicator (1 : E → ℝ)) →
      (∀ p : E × E, |E₀.indicator (1 : E → ℝ) p.1 - E₀.indicator 1 p.2| =
        |S.indicator (1 : E → ℝ) p.1 - S.indicator 1 p.2|) →
      TauCeti.perimeter volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ S =
        TauCeti.perimeter volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ E₀ →
      fractionalPerimeter s E₀ (Metric.ball x₀ R) ≤
        ENNReal.ofReal (C / s) *
          (ENNReal.ofReal (1 / (1 - s)) *
              (volume (S ∩ Metric.ball x₀ r)) ^ (1 - s) *
              (TauCeti.perimeter volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ E₀) ^ s +
            ENNReal.ofReal (ε * R ^ ((Module.finrank ℝ E : ℝ) - s))) := by
    intro S hS_null hS_BV hdiff hper
    have hLinf : eLpNorm (S.indicator (1 : E → ℝ)) ⊤ volume ≤ 1 := by
      rw [eLpNorm_exponent_top hS_BV.locallyIntegrable.aestronglyMeasurable]
      exact essSup_le_of_ae_le 1 (ae_of_all _ fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
    have hL1 : (∫⁻ x in Metric.ball x₀ r, ‖S.indicator (1 : E → ℝ) x‖ₑ) =
        volume (S ∩ Metric.ball x₀ r) := by
      have hpt : (fun x : E ↦ ‖S.indicator (1 : E → ℝ) x‖ₑ) = S.indicator (1 : E → ℝ≥0∞) := by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      rw [hpt, lintegral_indicator_one₀ (hS_null.mono Measure.restrict_le_self),
        Measure.restrict_apply' measurableSet_ball]
    have hhalf : (1 / 2 : ℝ≥0∞) ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.mpr (by norm_num)
    let I (w : E → ℝ) : ℝ≥0∞ := ∫⁻ p in nonlocalDomain (Metric.ball x₀ R),
      ENNReal.ofReal |w p.1 - w p.2| *
        (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) ∂(volume.prod volume)
    rw [fractionalPerimeter_eq_half_lintegral_nonlocalDomain s hE₀_null
      measurableSet_ball.nullMeasurableSet]
    calc
      (1 / 2 : ℝ≥0∞) * I (E₀.indicator 1) ≤ 1 * I (E₀.indicator 1) := by gcongr
      _ = I (S.indicator 1) := by rw [one_mul]; exact lintegral_congr fun p ↦ by rw [hdiff p]
      _ ≤ ENNReal.ofReal (C / s) *
            (ENNReal.ofReal (1 / (1 - s)) *
                (∫⁻ x in Metric.ball x₀ r, ‖S.indicator (1 : E → ℝ) x‖ₑ) ^ (1 - s) *
                (TauCeti.totalVariationOn volume
                  ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ (S.indicator 1)) ^ s +
              ENNReal.ofReal (ε * R ^ ((Module.finrank ℝ E : ℝ) - s)) *
                eLpNorm (S.indicator (1 : E → ℝ)) ⊤ volume) := hthm s hs x₀ R hR _ hS_BV ε hε
      _ ≤ ENNReal.ofReal (C / s) *
            (ENNReal.ofReal (1 / (1 - s)) * (volume (S ∩ Metric.ball x₀ r)) ^ (1 - s) *
                (TauCeti.perimeter volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ E₀) ^ s +
              ENNReal.ofReal (ε * R ^ ((Module.finrank ℝ E : ℝ) - s)) * 1) := by
            rw [hL1, ← TauCeti.perimeter_def, hper]; gcongr
      _ = _ := by rw [mul_one]
  have h1 := hbound_for E₀ hE₀_null hBV (fun _ ↦ rfl) rfl
  have h2 := hbound_for E₀ᶜ hE₀_null.compl hBVc
    (fun p ↦ by by_cases hp1 : p.1 ∈ E₀ <;> by_cases hp2 : p.2 ∈ E₀ <;> simp [hp1, hp2])
    TauCeti.perimeter_compl
  have hcompl_eq : E₀ᶜ ∩ Metric.ball x₀ r = Metric.ball x₀ r \ E₀ := by ext x; simp [and_comm]
  rw [hcompl_eq] at h2
  rcases le_total (volume (E₀ ∩ Metric.ball x₀ r)) (volume (Metric.ball x₀ r \ E₀)) with hle | hle
  · simpa only [min_eq_left hle] using h1
  · simpa only [min_eq_right hle] using h2

/-- Interpolation bound for the restricted fractional `s`-perimeter of a set `E₀` of locally
finite perimeter on `Metric.ball 0 R` (Corollary 3.2). -/
theorem fractionalPerimeter_ball_le_interpolation :
    ∃ C : ℝ, 0 < C ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∀ R > 0,
      ∀ E₀ : Set E, TauCeti.HasLocallyFinitePerimeterOn volume ⊤ E₀ →
      ∀ ε ∈ Set.Ioo (0 : ℝ) ((3 : ℝ) ^ (-s)),
        fractionalPerimeter s E₀ (Metric.ball (0 : E) R) ≤
          ENNReal.ofReal (C / s) *
            (ENNReal.ofReal (1 / (1 - s)) *
                (min (volume (E₀ ∩ Metric.ball (0 : E) (2 * ε ^ (-1 / s) * R)))
                  (volume (Metric.ball (0 : E) (2 * ε ^ (-1 / s) * R) \ E₀))) ^ (1 - s) *
                (TauCeti.perimeter volume
                  ⟨Metric.ball 0 (2 * ε ^ (-1 / s) * R), Metric.isOpen_ball⟩ E₀) ^ s +
              ENNReal.ofReal (ε * R ^ ((Module.finrank ℝ E : ℝ) - s))) := by
  obtain ⟨C, hC, hcor⟩ := fractionalPerimeter_ball_center_le_interpolation (E := E)
  exact ⟨C, hC, fun s hs R hR E₀ hE₀ ε hε ↦ hcor s hs 0 R hR E₀ hE₀ ε hε⟩

/-- Case-1 counterexample refuting the swapped `(s, 1 - s)` exponents printed in the display of
Theorem 3.1 (`Final.tex`, line 289) for every `s ∈ (0, 1)` with `s ≠ 1 / 2`: testing on rescaled
ball indicators `χ_{B_{R/2}}` shows the LHS scales as `R^{n - s}` whereas the swapped
`L^1`--`BV` product scales as `R^{n - 1 + s}`, whose ratio `R^{2 s - 1}` can be made arbitrarily
small whenever `2 s - 1 ≠ 0`. -/
theorem not_setLIntegral_nonlocalDomain_ball_le_swapped_exponents
    [Nontrivial E] {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hs_ne : s ≠ 1 / 2) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ R > 0, ∀ u : E → ℝ, MemBVLoc volume u → eLpNorm u ⊤ volume < ⊤ →
      ∀ ε ∈ Set.Ioo (0 : ℝ) ((3 : ℝ) ^ (-s)),
        (∫⁻ p in nonlocalDomain (Metric.ball (0 : E) R),
            ENNReal.ofReal |u p.1 - u p.2| *
              (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
          ∂(volume.prod volume)) ≤
          ENNReal.ofReal (C / s) *
            (ENNReal.ofReal (1 / (1 - s)) *
                (∫⁻ x in Metric.ball (0 : E) (2 * ε ^ (-1 / s) * R), ‖u x‖ₑ) ^ s *
                (TauCeti.totalVariationOn volume
                  ⟨Metric.ball 0 (2 * ε ^ (-1 / s) * R), Metric.isOpen_ball⟩ u) ^ (1 - s) +
              ENNReal.ofReal (ε * R ^ ((Module.finrank ℝ E : ℝ) - s)) *
                eLpNorm u ⊤ volume) := by
  rintro ⟨C, hC, hbound⟩
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hs_pos : 0 < s := hs.1
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x₀ : E := (3 / 4 : ℝ) • (‖v‖⁻¹ • v)
  have hx₀_norm : ‖x₀‖ = 3 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne', mul_one]
  have hball_x₀_sub :
      Metric.ball x₀ (1 / 8) ⊆ Metric.ball (0 : E) 1 \ Metric.ball (0 : E) (1 / 2) := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have htri1 : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - x₀) x₀
    have htri2 : ‖x₀‖ ≤ ‖y‖ + ‖y - x₀‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le y (y - x₀)
    exact ⟨mem_ball_zero_iff.mpr (by linarith), by rw [mem_ball_zero_iff, not_lt]; linarith⟩
  let F (w : E → ℝ) (p : E × E) : ℝ≥0∞ :=
    ENNReal.ofReal |w p.1 - w p.2| * (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((n : ℝ) + s)
  let u₁ : E → ℝ := (Metric.ball (0 : E) (1 / 2)).indicator 1
  let c_real : ℝ := volume.real (Metric.ball (0 : E) (1 / 2)) *
    volume.real (Metric.ball x₀ (1 / 8)) * (2 : ℝ) ^ (-((n : ℝ) + s))
  have hv_half : 0 < volume.real (Metric.ball (0 : E) (1 / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  have hv_x₀ : 0 < volume.real (Metric.ball x₀ (1 / 8)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (by norm_num)).ne' measure_ball_lt_top.ne
  have hc_pos : 0 < c_real := by positivity
  have hI₁_lower :
      ENNReal.ofReal c_real ≤
        ∫⁻ p in nonlocalDomain (Metric.ball (0 : E) 1), F u₁ p ∂(volume.prod volume) := by
    have hsub : Metric.ball (0 : E) (1 / 2) ×ˢ Metric.ball x₀ (1 / 8) ⊆
        nonlocalDomain (Metric.ball (0 : E) 1) := fun ⟨_, _⟩ ⟨hx, _⟩ ↦
      mem_nonlocalDomain.mpr (Or.inl (Metric.ball_subset_ball (by norm_num) hx))
    have hpt : ∀ p ∈ Metric.ball (0 : E) (1 / 2) ×ˢ Metric.ball x₀ (1 / 8),
        ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) + s))) ≤ F u₁ p := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hy_diff := hball_x₀_sub hy
      dsimp only [F, u₁]
      rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy_diff.2, Pi.one_apply,
        sub_zero, abs_one, ENNReal.ofReal_one, one_mul]
      have hx_lt : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hx
      have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy_diff.1
      have hdist_le : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
      rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two,
        ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        ENNReal.ofReal_inv_of_pos zero_lt_two]
      exact ENNReal.rpow_le_rpow
        (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hdist_le)) (by positivity)
    calc
      ENNReal.ofReal c_real
          = ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) + s))) *
              (volume.prod volume) (Metric.ball (0 : E) (1 / 2) ×ˢ Metric.ball x₀ (1 / 8)) := by
            rw [Measure.prod_prod, ← ofReal_measureReal measure_ball_lt_top.ne,
              ← ofReal_measureReal measure_ball_lt_top.ne,
              ← ENNReal.ofReal_mul measureReal_nonneg,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
            congr 1; dsimp only [c_real]; ring
      _ = ∫⁻ _ in Metric.ball (0 : E) (1 / 2) ×ˢ Metric.ball x₀ (1 / 8),
            ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) + s))) ∂(volume.prod volume) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ p in Metric.ball (0 : E) (1 / 2) ×ˢ Metric.ball x₀ (1 / 8),
            F u₁ p ∂(volume.prod volume) :=
          setLIntegral_mono' (measurableSet_ball.prod measurableSet_ball) hpt
      _ ≤ _ := lintegral_mono_set hsub
  let A₁ : ℝ := volume.real (Metric.ball (0 : E) (1 / 2))
  let B₁ : ℝ := (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) * volume.real (Metric.ball (0 : E) 1)
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hA₁_pos : 0 < A₁ := hv_half
  have hB₁_pos : 0 < B₁ := by positivity
  let ε : ℝ := min ((3 : ℝ) ^ (-s) / 2) (s * c_real / (4 * C))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) ((3 : ℝ) ^ (-s)) :=
    ⟨hε_pos, (min_le_left _ _).trans_lt (half_lt_self (Real.rpow_pos_of_pos (by norm_num) _))⟩
  have hCε : (C / s) * ε ≤ c_real / 4 := by
    calc
      (C / s) * ε ≤ (C / s) * (s * c_real / (4 * C)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = c_real / 4 := by field_simp [hs_pos.ne', hC.ne']
  let K_real : ℝ := (C / s) * (1 / (1 - s)) * (A₁ ^ s * B₁ ^ (1 - s))
  let M : ℝ := max K_real 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right K_real 1)
  have h2s_ne : 2 * s - 1 ≠ 0 := fun h ↦ hs_ne (by linarith)
  let R : ℝ := (c_real / (2 * M)) ^ ((2 * s - 1)⁻¹)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR_pow : R ^ (2 * s - 1) = c_real / (2 * M) := by
    dsimp only [R]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h2s_ne, Real.rpow_one]
  let uR : E → ℝ := (Metric.ball (0 : E) (R / 2)).indicator 1
  have huR_scale (x : E) : uR (R • x) = u₁ x := by
    have hiff : R • x ∈ Metric.ball (0 : E) (R / 2) ↔ x ∈ Metric.ball (0 : E) (1 / 2) := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR_pos.le]
      rw [show R / 2 = R * (1 / 2) by ring, mul_lt_mul_iff_right₀ hR_pos]
    dsimp only [uR, u₁]
    by_cases hx : x ∈ Metric.ball (0 : E) (1 / 2)
    · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
  have huR_li : LocallyIntegrable uR volume :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne)).locallyIntegrable
  have hTV_top :
      TauCeti.perimeter volume ⊤ (Metric.ball (0 : E) (R / 2)) =
        ENNReal.ofReal (R ^ ((n : ℝ) - 1) * B₁) := by
    rw [TauCeti.perimeter_ball (half_pos hR_pos),
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : (R / 2) ^ (n - 1) = R ^ ((n : ℝ) - 1) * (1 / 2 : ℝ) ^ (n - 1) := by
      rw [div_eq_mul_one_div, mul_pow, ← Real.rpow_natCast R (n - 1), Nat.cast_sub hn_pos,
        Nat.cast_one]
    dsimp only [B₁]; rw [hpow]; ring
  have huR_bv : MemBVLoc volume uR := by
    rw [memBVLoc_iff]
    exact ⟨huR_li, fun _ _ ↦ (TauCeti.totalVariationOn_mono (subset_univ _)).trans_lt
      (by rw [← TauCeti.perimeter_def, hTV_top]; exact ENNReal.ofReal_lt_top)⟩
  have huR_inf : eLpNorm uR ⊤ volume ≤ 1 := by
    rw [eLpNorm_exponent_top huR_li.aestronglyMeasurable]
    exact essSup_le_of_ae_le 1 (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ Metric.ball (0 : E) (R / 2) <;> simp [uR, hx])
  have hL1_le :
      (∫⁻ x in Metric.ball (0 : E) (2 * ε ^ (-1 / s) * R), ‖uR x‖ₑ) ≤
        ENNReal.ofReal (R ^ (n : ℝ) * A₁) := by
    have hpt : (fun x : E ↦ ‖uR x‖ₑ) = (Metric.ball (0 : E) (R / 2)).indicator 1 := by
      ext x; by_cases hx : x ∈ Metric.ball (0 : E) (R / 2) <;> simp [uR, hx]
    calc
      (∫⁻ x in Metric.ball (0 : E) (2 * ε ^ (-1 / s) * R), ‖uR x‖ₑ)
          ≤ ∫⁻ x, ‖uR x‖ₑ :=
            (lintegral_mono_set (subset_univ _)).trans_eq (by rw [Measure.restrict_univ])
      _ = volume (Metric.ball (0 : E) (R / 2)) := by
          rw [hpt, lintegral_indicator_one measurableSet_ball]
      _ = ENNReal.ofReal (R ^ (n : ℝ) * A₁) := by
          rw [Measure.addHaar_ball_of_pos volume 0 (half_pos hR_pos),
            ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hA₁_eq : A₁ = (1 / 2 : ℝ) ^ n * volume.real (Metric.ball (0 : E) 1) := by
            dsimp only [A₁]
            rw [Measure.real, Measure.addHaar_ball_of_pos volume 0 (by norm_num),
              ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real]
          rw [hA₁_eq, div_eq_mul_one_div, mul_pow, Real.rpow_natCast]; ring
  have hTV_le :
      TauCeti.totalVariationOn volume
          ⟨Metric.ball 0 (2 * ε ^ (-1 / s) * R), Metric.isOpen_ball⟩ uR ≤
        ENNReal.ofReal (R ^ ((n : ℝ) - 1) * B₁) := by
    rw [← hTV_top, TauCeti.perimeter_def]
    exact TauCeti.totalVariationOn_mono (subset_univ _)
  have hmain := hbound R hR_pos uR huR_bv (huR_inf.trans_lt ENNReal.one_lt_top) ε hε_mem
  have hLHS_lower :
      ENNReal.ofReal (R ^ ((n : ℝ) - s) * c_real) ≤
        ∫⁻ p in nonlocalDomain (Metric.ball (0 : E) R), F uR p ∂(volume.prod volume) := by
    rw [setLIntegral_nonlocalDomain_ball_smul s hR_pos uR,
      ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _)]
    gcongr
    simpa only [F, huR_scale] using hI₁_lower
  have hRHS_upper :
      ENNReal.ofReal (C / s) *
          (ENNReal.ofReal (1 / (1 - s)) *
              (∫⁻ x in Metric.ball (0 : E) (2 * ε ^ (-1 / s) * R), ‖uR x‖ₑ) ^ s *
              (TauCeti.totalVariationOn volume
                ⟨Metric.ball 0 (2 * ε ^ (-1 / s) * R), Metric.isOpen_ball⟩ uR) ^ (1 - s) +
            ENNReal.ofReal (ε * R ^ ((n : ℝ) - s)) * eLpNorm uR ⊤ volume) ≤
        ENNReal.ofReal (R ^ ((n : ℝ) - s) * (K_real * R ^ (2 * s - 1) + (C / s) * ε)) := by
    calc
      _ ≤ ENNReal.ofReal (C / s) *
            (ENNReal.ofReal (1 / (1 - s)) *
                (ENNReal.ofReal (R ^ (n : ℝ) * A₁)) ^ s *
                (ENNReal.ofReal (R ^ ((n : ℝ) - 1) * B₁)) ^ (1 - s) +
              ENNReal.ofReal (ε * R ^ ((n : ℝ) - s)) * 1) := by gcongr
      _ = _ := by
            rw [mul_one, ENNReal.ofReal_rpow_of_pos (by positivity),
              ENNReal.ofReal_rpow_of_pos (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.mul_rpow (Real.rpow_nonneg hR_pos.le _) hA₁_pos.le,
              Real.mul_rpow (Real.rpow_nonneg hR_pos.le _) hB₁_pos.le,
              ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hR_pos.le]
            have hRexp :
                R ^ ((n : ℝ) * s) * R ^ (((n : ℝ) - 1) * (1 - s)) =
                  R ^ ((n : ℝ) - s) * R ^ (2 * s - 1) := by
              rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
            dsimp only [K_real]
            linear_combination C / s * (1 / (1 - s)) * (A₁ ^ s * B₁ ^ (1 - s)) * hRexp
  have hcancel : c_real ≤ K_real * R ^ (2 * s - 1) + (C / s) * ε :=
    le_of_mul_le_mul_left
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
        (hLHS_lower.trans (hmain.trans hRHS_upper)))
      (Real.rpow_pos_of_pos hR_pos _)
  have hKR : K_real * R ^ (2 * s - 1) ≤ c_real / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left K_real 1) (Real.rpow_nonneg hR_pos.le _)).trans_eq
      (by rw [hR_pow]; change M * (c_real / (2 * M)) = c_real / 2; field_simp [hM_pos.ne'])
  linarith

end MainTheorems

end Papers.arxiv_2406_04618

end
