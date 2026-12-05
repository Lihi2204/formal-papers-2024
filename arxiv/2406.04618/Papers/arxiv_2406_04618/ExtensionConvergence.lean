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

import PaperLib.Geometry.FractionalPerimeter.ExtensionTrace
import Papers.arxiv_2406_04618.Interpolation
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.Submodularity

/-!
# Local Weighted `L^2` Gradient Convergence of Caffarelli--Silvestre Extensions

This module formalizes Lemma 4.4 (`\thlabel{aT0zFAPm}`) of Thompson (`arXiv:2406.04618v2`) under
standard Lean axioms: if a sequence of sets `E_k` converges locally in `L^1` to a set `E₀` and
the perimeters of `E_k \ E₀` and `E₀ \ E_k` remain uniformly bounded on every ball, then the
gradients of the Caffarelli--Silvestre extensions `U_{E_k}` converge to `∇ U_{E₀}` in
`L^2_loc(E × (0, ∞); t^{1 - s} dy dt)`.

## Main declarations

* `Papers.arxiv_2406_04618.csSetExtension_sub_eq_csPoissonExtension`: linearity identity
  `U_{E₁}(y, t) - U_{E₂}(y, t) = csPoissonExtension (s / 2) (χ̃_{E₁} - χ̃_{E₂}) y t` for `t > 0`.
* `Papers.arxiv_2406_04618.tendsto_csExtension_grad_sub_of_tendsto_symmDiff`: local weighted
  `L^2` gradient convergence of `U_{E_k}` to `U_{E₀}` in any finite-dimensional real inner product
  space `E` with `1 ≤ Module.finrank ℝ E`.
* `Papers.arxiv_2406_04618.tendsto_csExtension_grad_sub_euclidean`: Euclidean specialization on
  `EuclideanSpace ℝ (Fin n)` with `1 ≤ n` for Borel sets.
* `Papers.arxiv_2406_04618.tendsto_csExtension_grad_sub_shiftedHalfSpace_witness`: non-degenerate
  witness on shifted upper half-spaces `{y | 1 / (k + 1) < y (Fin.last m)}` converging to
  `{y | 0 < y (Fin.last m)}`.

## Source correspondence

* `Final.tex` (`arXiv:2406.04618v2`):
  * Section 4, Lemma 4.4 (`\thlabel{aT0zFAPm}`, lines 446--468):
    `Papers.arxiv_2406_04618.csSetExtension_sub_eq_csPoissonExtension`,
    `Papers.arxiv_2406_04618.tendsto_csExtension_grad_sub_of_tendsto_symmDiff`,
    `Papers.arxiv_2406_04618.tendsto_csExtension_grad_sub_euclidean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_04618

open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Difference of signed indicators and Poisson extension linearity -/

section ExtensionLinearity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Linearity of the Caffarelli--Silvestre set extension with respect to taking differences of two
null-measurable sets: for `s > 0` and `t > 0`,
`U_{E₁}(y, t) - U_{E₂}(y, t) = csPoissonExtension (s / 2) (χ̃_{E₁} - χ̃_{E₂}) y t`. -/
theorem csSetExtension_sub_eq_csPoissonExtension {s : ℝ} (hs : 0 < s)
    {E₁ E₂ : Set E} (hE₁ : NullMeasurableSet E₁ volume) (hE₂ : NullMeasurableSet E₂ volume)
    (y : E) {t : ℝ} (ht : 0 < t) :
    csSetExtension s E₁ y t - csSetExtension s E₂ y t =
      TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
        (fun z ↦ signedIndicator E₁ z - signedIndicator E₂ z) y t := by
  have hint₁ := TauCeti.RealFracSobolev.integrable_fracPoissonKernel_mul (half_pos hs) ht
    (memWeightedLs_signedIndicator hs hE₁) y
  have hint₂ := TauCeti.RealFracSobolev.integrable_fracPoissonKernel_mul (half_pos hs) ht
    (memWeightedLs_signedIndicator hs hE₂) y
  rw [csSetExtension_def, csSetExtension_def,
    TauCeti.RealFracSobolev.csPoissonExtension_def,
    TauCeti.RealFracSobolev.csPoissonExtension_def,
    TauCeti.RealFracSobolev.csPoissonExtension_def,
    ← integral_sub hint₁ hint₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ (mul_sub _ _ _).symm)

private theorem sub_signedIndicator_eq_two_mul_indicator_sub {α : Type*} (E₁ E₂ : Set α) (z : α) :
    signedIndicator E₁ z - signedIndicator E₂ z =
      2 * ((E₂ \ E₁).indicator (1 : α → ℝ) z - (E₁ \ E₂).indicator 1 z) := by
  by_cases h1 : z ∈ E₁ <;> by_cases h2 : z ∈ E₂ <;> simp [h1, h2] <;> norm_num

private theorem abs_sub_signedIndicator_le_two {α : Type*} (E₁ E₂ : Set α) (z : α) :
    |signedIndicator E₁ z - signedIndicator E₂ z| ≤ 2 := by
  by_cases h1 : z ∈ E₁ <;> by_cases h2 : z ∈ E₂ <;> simp [h1, h2] <;> norm_num

private theorem enorm_sub_signedIndicator_eq {α : Type*} (E₁ E₂ : Set α) (z : α) :
    ‖signedIndicator E₁ z - signedIndicator E₂ z‖ₑ =
      2 * (symmDiff E₁ E₂).indicator (1 : α → ℝ≥0∞) z := by
  by_cases h1 : z ∈ E₁ <;> by_cases h2 : z ∈ E₂ <;>
    simp [symmDiff, h1, h2, Real.eNorm_eq_ofReal_abs] <;> norm_num

private theorem sq_abs_sub_signedIndicator_diff_le {α : Type*} (E₁ E₂ : Set α) (y z : α) :
    |(signedIndicator E₁ y - signedIndicator E₂ y) -
        (signedIndicator E₁ z - signedIndicator E₂ z)| ^ 2 ≤
      4 * |(signedIndicator E₁ z - signedIndicator E₂ z) -
        (signedIndicator E₁ y - signedIndicator E₂ y)| := by
  set a : ℝ := |(signedIndicator E₁ y - signedIndicator E₂ y) -
    (signedIndicator E₁ z - signedIndicator E₂ z)|
  have ha0 : 0 ≤ a := abs_nonneg _
  have ha4 : a ≤ 4 := by
    calc a ≤ |signedIndicator E₁ y - signedIndicator E₂ y| +
          |signedIndicator E₁ z - signedIndicator E₂ z| := abs_sub _ _
      _ ≤ 2 + 2 := add_le_add (abs_sub_signedIndicator_le_two E₁ E₂ y)
          (abs_sub_signedIndicator_le_two E₁ E₂ z)
      _ = 4 := by norm_num
  have hsymm : |(signedIndicator E₁ z - signedIndicator E₂ z) -
      (signedIndicator E₁ y - signedIndicator E₂ y)| = a := abs_sub_comm _ _
  rw [hsymm]
  nlinarith

private theorem locallyIntegrable_indicator_one_of_nullMeasurableSet {A : Set E}
    (hA : NullMeasurableSet A volume) :
    LocallyIntegrable (A.indicator (1 : E → ℝ)) volume := by
  obtain ⟨A', hA'm, hA'ae⟩ := hA
  refine ((locallyIntegrable_const (1 : ℝ)).indicator hA'm).congr ?_
  filter_upwards [hA'ae.symm] with x hx
  by_cases h : x ∈ A'
  · simp [Set.indicator_of_mem h, Set.indicator_of_mem (hx.mp h)]
  · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hx.mpr h)]

private theorem totalVariationOn_sub_signedIndicator_le
    {E₁ E₂ : Set E} (hE₁ : NullMeasurableSet E₁ volume) (hE₂ : NullMeasurableSet E₂ volume)
    (Ω : Opens E) :
    TauCeti.totalVariationOn volume Ω (fun z ↦ signedIndicator E₁ z - signedIndicator E₂ z) ≤
      2 * (TauCeti.perimeter volume Ω (E₂ \ E₁) + TauCeti.perimeter volume Ω (E₁ \ E₂)) := by
  have hfun : (fun z ↦ signedIndicator E₁ z - signedIndicator E₂ z) =
      (2 : ℝ) • ((E₂ \ E₁).indicator (1 : E → ℝ) + -((E₁ \ E₂).indicator (1 : E → ℝ))) := by
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, ← sub_eq_add_neg]
    exact sub_signedIndicator_eq_two_mul_indicator_sub E₁ E₂ z
  have hloc : LocallyIntegrableOn ((E₂ \ E₁).indicator (1 : E → ℝ)) Ω volume :=
    (locallyIntegrable_indicator_one_of_nullMeasurableSet (hE₂.diff hE₁)).locallyIntegrableOn Ω
  rw [hfun, TauCeti.totalVariationOn_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  refine mul_le_mul_right ((TauCeti.totalVariationOn_add_le hloc).trans_eq ?_) 2
  rw [TauCeti.totalVariationOn_neg, ← TauCeti.perimeter_def, ← TauCeti.perimeter_def]

private theorem memBVLoc_sub_signedIndicator
    {E₁ E₂ : Set E} (hE₁ : NullMeasurableSet E₁ volume) (hE₂ : NullMeasurableSet E₂ volume)
    (hper₁ : ∀ (x : E) (r : ℝ), 0 < r →
      TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ (E₁ \ E₂) < ⊤)
    (hper₂ : ∀ (x : E) (r : ℝ), 0 < r →
      TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ (E₂ \ E₁) < ⊤) :
    MemBVLoc volume (fun z ↦ signedIndicator E₁ z - signedIndicator E₂ z) := by
  rw [memBVLoc_iff]
  refine ⟨?_, fun Ω hΩ ↦ ?_⟩
  · have hfun : (fun z ↦ signedIndicator E₁ z - signedIndicator E₂ z) =
        fun z ↦ (2 : ℝ) • ((E₂ \ E₁).indicator (1 : E → ℝ) z - (E₁ \ E₂).indicator 1 z) :=
      funext fun z ↦ by
        simpa [smul_eq_mul] using sub_signedIndicator_eq_two_mul_indicator_sub E₁ E₂ z
    rw [hfun]
    exact ((locallyIntegrable_indicator_one_of_nullMeasurableSet (hE₂.diff hE₁)).sub
      (locallyIntegrable_indicator_one_of_nullMeasurableSet (hE₁.diff hE₂))).smul (2 : ℝ)
  · obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : E)
    set R' : ℝ := max R 0 + 1
    have hR'_pos : 0 < R' := by positivity
    have hsub : Ω ≤ (⟨Metric.ball (0 : E) R', Metric.isOpen_ball⟩ : Opens E) :=
      hR.trans (Metric.closedBall_subset_ball (by dsimp only [R']; linarith [le_max_left R 0]))
    have hmono := TauCeti.totalVariationOn_mono (μ := (volume : Measure E))
      (u := fun z ↦ signedIndicator E₁ z - signedIndicator E₂ z) hsub
    refine (hmono.trans (totalVariationOn_sub_signedIndicator_le hE₁ hE₂ _)).trans_lt ?_
    exact ENNReal.mul_lt_top (by norm_num)
      (ENNReal.add_lt_top.mpr ⟨hper₂ 0 R' hR'_pos, hper₁ 0 R' hR'_pos⟩)

private theorem setLIntegral_enorm_sub_signedIndicator
    {E₁ E₂ : Set E} (hE₁ : NullMeasurableSet E₁ volume) (hE₂ : NullMeasurableSet E₂ volume)
    (x : E) (r : ℝ) :
    (∫⁻ y in Metric.ball x r, ‖signedIndicator E₁ y - signedIndicator E₂ y‖ₑ) =
      2 * volume (symmDiff E₁ E₂ ∩ Metric.ball x r) := by
  have hsymm : NullMeasurableSet (symmDiff E₁ E₂) volume := (hE₁.diff hE₂).union (hE₂.diff hE₁)
  simp_rw [enorm_sub_signedIndicator_eq]
  rw [lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
    lintegral_indicator_one₀ (hsymm.mono Measure.restrict_le_self),
    Measure.restrict_apply' measurableSet_ball]

private theorem eLpNorm_top_sub_signedIndicator_le
    {E₁ E₂ : Set E} (hE₁ : NullMeasurableSet E₁ volume) (hE₂ : NullMeasurableSet E₂ volume) :
    eLpNorm (fun z ↦ signedIndicator E₁ z - signedIndicator E₂ z) ⊤ volume ≤ 2 := by
  have hmeas : AEStronglyMeasurable
      (fun z ↦ signedIndicator E₁ z - signedIndicator E₂ z) volume :=
    (aestronglyMeasurable_signedIndicator hE₁).sub (aestronglyMeasurable_signedIndicator hE₂)
  rw [eLpNorm_exponent_top hmeas]
  refine essSup_le_of_ae_le 2 (Filter.Eventually.of_forall fun z ↦ ?_)
  change ‖signedIndicator E₁ z - signedIndicator E₂ z‖ₑ ≤ 2
  rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (abs_sub_signedIndicator_le_two E₁ E₂ z)

private theorem grad_density_sub_eq_csEnergyDensity {s : ℝ} (hs : 0 < s)
    {E₁ E₂ : Set E} (hE₁ : NullMeasurableSet E₁ volume) (hE₂ : NullMeasurableSet E₂ volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    t ^ (1 - s) *
        (‖fderiv ℝ (fun y ↦ csSetExtension s E₁ y t - csSetExtension s E₂ y t) x‖ ^ 2 +
          (deriv (fun τ ↦ csSetExtension s E₁ x τ - csSetExtension s E₂ x τ) t) ^ 2) =
      csEnergyDensity s (fun z ↦ signedIndicator E₁ z - signedIndicator E₂ z) x t := by
  have hspatial :
      (fun y ↦ csSetExtension s E₁ y t - csSetExtension s E₂ y t) =
        fun y ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
          (fun z ↦ signedIndicator E₁ z - signedIndicator E₂ z) y t :=
    funext fun y ↦ csSetExtension_sub_eq_csPoissonExtension hs hE₁ hE₂ y ht
  have hvertical :
      (fun τ ↦ csSetExtension s E₁ x τ - csSetExtension s E₂ x τ) =ᶠ[𝓝 t]
        fun τ ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2)
          (fun z ↦ signedIndicator E₁ z - signedIndicator E₂ z) x τ := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact csSetExtension_sub_eq_csPoissonExtension hs hE₁ hE₂ x hτ
  rw [csEnergyDensity_def, hspatial, hvertical.deriv_eq]

private theorem setLIntegral_upperHalfBall_sub_le_nonlocalDomain
    (hn : 1 ≤ Module.finrank ℝ E) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x : E) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E₁' E₂' : Set E), NullMeasurableSet E₁' volume → NullMeasurableSet E₂' volume →
        (∫⁻ p in upperHalfBall x R,
            ENNReal.ofReal (csEnergyDensity s
              (fun z ↦ signedIndicator E₁' z - signedIndicator E₂' z) p.1 p.2)
          ∂(volume.prod volume)) ≤
          ENNReal.ofReal C *
            ∫⁻ p in nonlocalDomain (Metric.ball x R),
              ENNReal.ofReal
                |(signedIndicator E₁' p.1 - signedIndicator E₂' p.1) -
                  (signedIndicator E₁' p.2 - signedIndicator E₂' p.2)| *
                (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
            ∂(volume.prod volume) := by
  obtain ⟨C₁, hC₁_pos, hExt⟩ := csExtensionEnergyBall_le_setLIntegral_gagliardo (E := E) hn
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  refine ⟨4 * C₁, by positivity, fun E₁' E₂' hE₁' hE₂' ↦ ?_⟩
  let v : E → ℝ := fun z ↦ signedIndicator E₁' z - signedIndicator E₂' z
  have hv_ls : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) v :=
    (memWeightedLs_signedIndicator hs0 hE₁').sub (memWeightedLs_signedIndicator hs0 hE₂')
  have hv_meas : AEMeasurable v volume :=
    ((aestronglyMeasurable_signedIndicator hE₁').sub
      (aestronglyMeasurable_signedIndicator hE₂')).aemeasurable
  have h1 := hExt hs0 hs1 hv_ls x hR
  rw [csExtensionEnergyBall_def, ENNReal.ofReal_rpow_of_pos hR] at h1
  have hR_inv : ENNReal.ofReal (R ^ (n - s)) * ENNReal.ofReal (R ^ (s - n)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR,
      show n - s + (s - n) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  have h1' :
      (∫⁻ p in upperHalfBall x R, ENNReal.ofReal (csEnergyDensity s v p.1 p.2)
          ∂(volume.prod volume)) ≤
        ENNReal.ofReal C₁ * ∫⁻ z in Metric.ball x R, ∫⁻ y : E,
          ENNReal.ofReal (|v y - v z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s) := by
    have hmul := mul_le_mul_right h1 (ENNReal.ofReal (R ^ (n - s)))
    rw [← mul_assoc, hR_inv, one_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      show R ^ (n - s) * (C₁ * R ^ (s - n)) = C₁ * (R ^ (n - s) * R ^ (s - n)) by ring,
      ← Real.rpow_add hR, show n - s + (s - n) = 0 by ring, Real.rpow_zero, mul_one] at hmul
    exact hmul
  let G : E × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal |v p.1 - v p.2| * (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ (n + s)
  have hG_meas : AEMeasurable G (volume.prod volume) := by
    have h1m : AEMeasurable (fun p : E × E ↦ v p.1) (volume.prod volume) :=
      hv_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2m : AEMeasurable (fun p : E × E ↦ v p.2) (volume.prod volume) :=
      hv_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact ((h1m.sub h2m).norm.ennreal_ofReal).mul
      (((continuous_norm.comp
        (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal.inv).pow_const
          (n + s)).aemeasurable
  have hprod_eq :
      (∫⁻ p in Metric.ball x R ×ˢ (Set.univ : Set E), G p ∂(volume.prod volume)) =
        ∫⁻ z in Metric.ball x R, ∫⁻ y : E, G (z, y) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact lintegral_prod G
      (hG_meas.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
  have hiter_le :
      (∫⁻ z in Metric.ball x R, ∫⁻ y : E,
          ENNReal.ofReal (|v y - v z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s)) ≤
        4 * ∫⁻ p in nonlocalDomain (Metric.ball x R), G p ∂(volume.prod volume) := by
    calc (∫⁻ z in Metric.ball x R, ∫⁻ y : E,
            ENNReal.ofReal (|v y - v z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s))
        ≤ ∫⁻ z in Metric.ball x R, ∫⁻ y : E, 4 * G (z, y) := by
            refine lintegral_mono fun z ↦ lintegral_mono fun y ↦ ?_
            dsimp only [G]
            rw [← mul_assoc, show (4 : ℝ≥0∞) * ENNReal.ofReal |v z - v y| =
              ENNReal.ofReal (4 * |v z - v y|) by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]]
            exact mul_le_mul_left
              (ENNReal.ofReal_le_ofReal (sq_abs_sub_signedIndicator_diff_le E₁' E₂' y z)) _
      _ = 4 * ∫⁻ z in Metric.ball x R, ∫⁻ y : E, G (z, y) := by
            simp_rw [lintegral_const_mul' 4 _ ENNReal.ofNat_ne_top]
      _ = 4 * ∫⁻ p in Metric.ball x R ×ˢ (Set.univ : Set E), G p ∂(volume.prod volume) := by
            rw [hprod_eq]
      _ ≤ 4 * ∫⁻ p in nonlocalDomain (Metric.ball x R), G p ∂(volume.prod volume) := by
            gcongr
            exact fun p hp ↦ mem_nonlocalDomain.mpr (Or.inl hp.1)
  calc (∫⁻ p in upperHalfBall x R, ENNReal.ofReal (csEnergyDensity s v p.1 p.2)
          ∂(volume.prod volume))
      ≤ ENNReal.ofReal C₁ *
          (4 * ∫⁻ p in nonlocalDomain (Metric.ball x R), G p ∂(volume.prod volume)) :=
        h1'.trans (mul_le_mul_right hiter_le _)
    _ = ENNReal.ofReal (4 * C₁) *
          ∫⁻ p in nonlocalDomain (Metric.ball x R), G p ∂(volume.prod volume) := by
        rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul hC₁_pos.le, mul_comm C₁ 4]

end ExtensionLinearity

/-! ### Main convergence theorem -/

section MainConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Local weighted `L^2` gradient convergence of Caffarelli--Silvestre extensions**: in any
finite-dimensional real inner product space `E` with `1 ≤ Module.finrank ℝ E` and `s ∈ (0, 1)`,
if a sequence of null-measurable sets `E_k` converges locally in `L^1` to a null-measurable set
`E₀` (`|(E_k ∆ E₀) ∩ B_r(x)| → 0` for every ball) and the perimeters `Per(E_k \ E₀, B_r(x))` and
`Per(E₀ \ E_k, B_r(x))` are uniformly bounded in `k` on every ball, then for every `x ∈ E` and
`R > 0`,
`∫_{B̃_R^+(x, 0)} t^{1 - s} |∇ (U_{E_k} - U_{E₀})(y, t)|² dy dt → 0` as `k → ∞`. -/
theorem tendsto_csExtension_grad_sub_of_tendsto_symmDiff
    (hn : 1 ≤ Module.finrank ℝ E) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {E_k : ℕ → Set E} {E₀ : Set E}
    (hE_k : ∀ k, NullMeasurableSet (E_k k) volume) (hE₀ : NullMeasurableSet E₀ volume)
    (hL1 : ∀ (x : E) (r : ℝ), 0 < r →
      Tendsto (fun k ↦ volume (symmDiff (E_k k) E₀ ∩ Metric.ball x r)) atTop (𝓝 0))
    (hper₁ : ∀ (x : E) (r : ℝ), 0 < r → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ k, TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ (E_k k \ E₀) ≤ M)
    (hper₂ : ∀ (x : E) (r : ℝ), 0 < r → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ k, TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ (E₀ \ E_k k) ≤ M)
    (x : E) {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun k ↦ ∫⁻ p in upperHalfBall x R,
        ENNReal.ofReal (p.2 ^ (1 - s) *
          (‖fderiv ℝ (fun y ↦ csSetExtension s (E_k k) y p.2 - csSetExtension s E₀ y p.2) p.1‖ ^ 2 +
            (deriv (fun τ ↦ csSetExtension s (E_k k) p.1 τ - csSetExtension s E₀ p.1 τ) p.2) ^ 2))
        ∂(volume.prod volume))
      atTop (𝓝 0) := by
  let v : ℕ → E → ℝ := fun k z ↦ signedIndicator (E_k k) z - signedIndicator E₀ z
  have hcongr (k : ℕ) :
      (∫⁻ p in upperHalfBall x R,
          ENNReal.ofReal (p.2 ^ (1 - s) *
            (‖fderiv ℝ (fun y ↦ csSetExtension s (E_k k) y p.2 -
                csSetExtension s E₀ y p.2) p.1‖ ^ 2 +
              (deriv (fun τ ↦ csSetExtension s (E_k k) p.1 τ -
                csSetExtension s E₀ p.1 τ) p.2) ^ 2))
          ∂(volume.prod volume)) =
        ∫⁻ p in upperHalfBall x R,
          ENNReal.ofReal (csEnergyDensity s (v k) p.1 p.2) ∂(volume.prod volume) :=
    setLIntegral_congr_fun (measurableSet_upperHalfBall x R) fun p hp ↦
      congrArg ENNReal.ofReal (grad_density_sub_eq_csEnergyDensity hs0 (hE_k k) hE₀ p.1 hp.2)
  simp_rw [hcongr]
  obtain ⟨C₁, hC₁_pos, hExt⟩ :=
    setLIntegral_upperHalfBall_sub_le_nonlocalDomain (E := E) hn hs0 hs1 x hR
  obtain ⟨C₂, hC₂_pos, hInterp⟩ := setLIntegral_nonlocalDomain_ball_center_le_interpolation (E := E)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hv_bv (k : ℕ) : MemBVLoc volume (v k) :=
    memBVLoc_sub_signedIndicator (hE_k k) hE₀
      (fun y r hr ↦ by
        obtain ⟨M, hM, hle⟩ := hper₁ y r hr
        exact (hle k).trans_lt hM)
      (fun y r hr ↦ by
        obtain ⟨M, hM, hle⟩ := hper₂ y r hr
        exact (hle k).trans_lt hM)
  set K : ℝ := 2 * C₁ * (C₂ / s) * R ^ (n - s)
  have hK_pos : 0 < K := by positivity
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ η := by
    by_cases htop : η = ⊤
    · exact ⟨1, zero_lt_one, by rw [htop]; exact le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  set ε : ℝ := min ((3 : ℝ) ^ (-s) / 2) (δ / (2 * K))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) ((3 : ℝ) ^ (-s)) :=
    ⟨hε_pos, (min_le_left _ _).trans_lt (half_lt_self (Real.rpow_pos_of_pos (by norm_num) _))⟩
  set ρ : ℝ := 2 * ε ^ (-1 / s) * R
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨M₁, hM₁_lt, hM₁⟩ := hper₁ x ρ hρ_pos
  obtain ⟨M₂, hM₂_lt, hM₂⟩ := hper₂ x ρ hρ_pos
  set B : ℝ≥0∞ :=
    ENNReal.ofReal C₁ * ENNReal.ofReal (C₂ / s) * ENNReal.ofReal (1 / (1 - s)) *
      (2 * (M₂ + M₁)) ^ s
  have hB_ne_top : B ≠ ⊤ := by
    have hM_lt : 2 * (M₂ + M₁) < ⊤ :=
      ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hM₂_lt, hM₁_lt⟩)
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg hs0.le hM_lt.ne).ne
  have hterm2_le :
      ENNReal.ofReal C₁ *
          (ENNReal.ofReal (C₂ / s) * (ENNReal.ofReal (ε * R ^ (n - s)) * 2)) ≤
        ENNReal.ofReal (δ / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hC₁_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C₁ * (C₂ / s * (ε * R ^ (n - s) * 2)) = K * ε := by dsimp only [K]; ring
      _ ≤ K * (δ / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
      _ = δ / 2 := by field_simp [hK_pos.ne']
  have hbound (k : ℕ) :
      (∫⁻ p in upperHalfBall x R, ENNReal.ofReal (csEnergyDensity s (v k) p.1 p.2)
          ∂(volume.prod volume)) ≤
        B * (2 * volume (symmDiff (E_k k) E₀ ∩ Metric.ball x ρ)) ^ (1 - s) +
          ENNReal.ofReal (δ / 2) := by
    have htv_le :
        TauCeti.totalVariationOn volume ⟨Metric.ball x ρ, Metric.isOpen_ball⟩ (v k) ≤
          2 * (M₂ + M₁) :=
      (totalVariationOn_sub_signedIndicator_le (hE_k k) hE₀ _).trans
        (mul_le_mul_right (add_le_add (hM₂ k) (hM₁ k)) 2)
    have hstep := (hExt (E_k k) E₀ (hE_k k) hE₀).trans
      (mul_le_mul_right (hInterp s ⟨hs0, hs1⟩ x R hR (v k) (hv_bv k) ε hε_mem) _)
    calc (∫⁻ p in upperHalfBall x R, ENNReal.ofReal (csEnergyDensity s (v k) p.1 p.2)
            ∂(volume.prod volume))
        ≤ ENNReal.ofReal C₁ *
            (ENNReal.ofReal (C₂ / s) *
              (ENNReal.ofReal (1 / (1 - s)) *
                  (∫⁻ y in Metric.ball x ρ, ‖v k y‖ₑ) ^ (1 - s) *
                  (TauCeti.totalVariationOn volume
                    ⟨Metric.ball x ρ, Metric.isOpen_ball⟩ (v k)) ^ s +
                ENNReal.ofReal (ε * R ^ (n - s)) * eLpNorm (v k) ⊤ volume)) := hstep
      _ ≤ ENNReal.ofReal C₁ *
            (ENNReal.ofReal (C₂ / s) *
              (ENNReal.ofReal (1 / (1 - s)) *
                  (2 * volume (symmDiff (E_k k) E₀ ∩ Metric.ball x ρ)) ^ (1 - s) *
                  (2 * (M₂ + M₁)) ^ s +
                ENNReal.ofReal (ε * R ^ (n - s)) * 2)) := by
            rw [setLIntegral_enorm_sub_signedIndicator (hE_k k) hE₀ x ρ]
            gcongr
            exact eLpNorm_top_sub_signedIndicator_le (hE_k k) hE₀
      _ = B * (2 * volume (symmDiff (E_k k) E₀ ∩ Metric.ball x ρ)) ^ (1 - s) +
            ENNReal.ofReal C₁ *
              (ENNReal.ofReal (C₂ / s) * (ENNReal.ofReal (ε * R ^ (n - s)) * 2)) := by
            dsimp only [B]; ring
      _ ≤ B * (2 * volume (symmDiff (E_k k) E₀ ∩ Metric.ball x ρ)) ^ (1 - s) +
            ENNReal.ofReal (δ / 2) := add_le_add le_rfl hterm2_le
  have htend_term1 :
      Tendsto (fun k ↦ B * (2 * volume (symmDiff (E_k k) E₀ ∩ Metric.ball x ρ)) ^ (1 - s))
        atTop (𝓝 0) := by
    have h2v :
        Tendsto (fun k ↦ 2 * volume (symmDiff (E_k k) E₀ ∩ Metric.ball x ρ)) atTop (𝓝 0) := by
      simpa [mul_zero] using
        ENNReal.Tendsto.const_mul (hL1 x ρ hρ_pos) (Or.inr ENNReal.ofNat_ne_top)
    have hpow :
        Tendsto (fun k ↦ (2 * volume (symmDiff (E_k k) E₀ ∩ Metric.ball x ρ)) ^ (1 - s))
          atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos h1s_pos] using
        ((ENNReal.continuous_rpow_const (y := 1 - s)).tendsto 0).comp h2v
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hpow (Or.inr hB_ne_top)
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp htend_term1) (ENNReal.ofReal (δ / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hδ_pos))] with k hk
  calc (∫⁻ p in upperHalfBall x R, ENNReal.ofReal (csEnergyDensity s (v k) p.1 p.2)
          ∂(volume.prod volume))
      ≤ B * (2 * volume (symmDiff (E_k k) E₀ ∩ Metric.ball x ρ)) ^ (1 - s) +
          ENNReal.ofReal (δ / 2) := hbound k
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hk le_rfl
    _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (half_pos hδ_pos).le (half_pos hδ_pos).le, add_halves]
    _ ≤ η := hδ_le

/-- **Euclidean local weighted `L^2` gradient convergence of Caffarelli--Silvestre extensions**:
for `1 ≤ n` and `s ∈ (0, 1)`, if a sequence of Borel sets `E_k ⊆ EuclideanSpace ℝ (Fin n)`
converges locally in `L^1` to a Borel set `E₀` and `Per(E_k \ E₀, B_r(x))`, `Per(E₀ \ E_k, B_r(x))`
are uniformly bounded in `k` on every ball `B_r(x)`, then for all `x ∈ EuclideanSpace ℝ (Fin n)`
and `R > 0`,
`∫_{B̃_R^+(x, 0)} t^{1 - s} |∇ (U_{E_k} - U_{E₀})(y, t)|² dy dt → 0` as `k → ∞`. -/
theorem tendsto_csExtension_grad_sub_euclidean
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {E_k : ℕ → Set (EuclideanSpace ℝ (Fin n))} {E₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hE_k : ∀ k, MeasurableSet (E_k k)) (hE₀ : MeasurableSet E₀)
    (hL1 : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      Tendsto (fun k ↦ volume (symmDiff (E_k k) E₀ ∩ Metric.ball x r)) atTop (𝓝 0))
    (hper₁ : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ k, TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ (E_k k \ E₀) ≤ M)
    (hper₂ : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ k, TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ (E₀ \ E_k k) ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun k ↦ ∫⁻ p in upperHalfBall x R,
        ENNReal.ofReal (p.2 ^ (1 - s) *
          (‖fderiv ℝ (fun y ↦ csSetExtension s (E_k k) y p.2 - csSetExtension s E₀ y p.2) p.1‖ ^ 2 +
            (deriv (fun τ ↦ csSetExtension s (E_k k) p.1 τ - csSetExtension s E₀ p.1 τ) p.2) ^ 2))
        ∂(volume.prod volume))
      atTop (𝓝 0) :=
  tendsto_csExtension_grad_sub_of_tendsto_symmDiff
    (by simpa only [finrank_euclideanSpace_fin] using hn) hs0 hs1
    (fun k ↦ (hE_k k).nullMeasurableSet) hE₀.nullMeasurableSet hL1 hper₁ hper₂ x hR

end MainConvergence

/-! ### Non-vacuity witness on shifted half-spaces -/

section NonvacuityWitness

private theorem exists_perimeter_ball_shiftedHalfSpace_le (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 →
      TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩
        {y : EuclideanSpace ℝ (Fin (m + 1)) | c < y (Fin.last m)} ≤ M := by
  let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) 1
  let ν : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) (-1)
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  let R' : ℝ := r + |x (Fin.last m)| + 1
  have hR'_pos : 0 < R' := by dsimp only [R']; positivity
  refine ⟨TauCeti.perimeter volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R',
      Metric.isOpen_ball⟩ {y | ⟪y, ν⟫_ℝ < ⟪(0 : EuclideanSpace ℝ (Fin (m + 1))), ν⟫_ℝ}, ?_, ?_⟩
  · rw [TauCeti.perimeter_ball_setOf_inner_lt hν 0 hR'_pos]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) measure_ball_lt_top
  · intro c hc0 hc1
    let x_c : EuclideanSpace ℝ (Fin (m + 1)) := x + (c - x (Fin.last m)) • e
    have hsub : Metric.ball x r ⊆ Metric.ball x_c R' := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have hxc : x - x_c = (x (Fin.last m) - c) • e := by
        dsimp only [x_c]
        rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul, neg_sub]
      have hnorm_xc : ‖x - x_c‖ ≤ |x (Fin.last m)| + 1 := by
        rw [hxc, norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e, PiLp.norm_single], mul_one]
        calc |x (Fin.last m) - c| ≤ |x (Fin.last m)| + |c| := abs_sub _ _
          _ ≤ |x (Fin.last m)| + 1 := by rw [abs_of_nonneg hc0]; linarith
      calc ‖y - x_c‖ = ‖(y - x) + (x - x_c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - x‖ + ‖x - x_c‖ := norm_add_le _ _
        _ < R' := by dsimp only [R']; linarith
    have hset :
        {y : EuclideanSpace ℝ (Fin (m + 1)) | c < y (Fin.last m)} =
          {y : EuclideanSpace ℝ (Fin (m + 1)) | ⟪y, ν⟫_ℝ < ⟪x_c, ν⟫_ℝ} := by
      ext y
      simp [ν, x_c, e, EuclideanSpace.inner_single_right]
    rw [hset, TauCeti.perimeter_def]
    refine (TauCeti.totalVariationOn_mono
      (show (⟨Metric.ball x r, Metric.isOpen_ball⟩ : Opens _) ≤
        ⟨Metric.ball x_c R', Metric.isOpen_ball⟩ from hsub)).trans_eq ?_
    rw [← TauCeti.perimeter_def, TauCeti.perimeter_ball_setOf_inner_lt hν x_c hR'_pos,
      TauCeti.perimeter_ball_setOf_inner_lt hν 0 hR'_pos]

/-- **Non-vacuity witness for local weighted `L^2` gradient convergence**: in every dimension
`m + 1 ≥ 1` and for every `s ∈ (0, 1)`, the strictly non-constant sequence of shifted open upper
half-spaces `E_k k = {y | 1 / (k + 1) < y (Fin.last m)}` and the limit open upper half-space
`E₀ = {y | 0 < y (Fin.last m)}` jointly satisfy every hypothesis of
`tendsto_csExtension_grad_sub_euclidean` as well as its weighted `L^2` gradient convergence
conclusion on every upper half-ball `B̃_R^+(x, 0)`. -/
theorem tendsto_csExtension_grad_sub_shiftedHalfSpace_witness
    (m : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let E_k : ℕ → Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      fun k ↦ {y | 1 / ((k : ℝ) + 1) < y (Fin.last m)}
    let E₀ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      {y | 0 < y (Fin.last m)}
    (∀ k, MeasurableSet (E_k k)) ∧
      MeasurableSet E₀ ∧
      (∀ k, E_k k ≠ E₀) ∧
      (∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ), 0 < r →
        Tendsto (fun k ↦ volume (symmDiff (E_k k) E₀ ∩ Metric.ball x r)) atTop (𝓝 0)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ), 0 < r → ∃ M : ℝ≥0∞, M < ⊤ ∧
        ∀ k, TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ (E_k k \ E₀) ≤ M) ∧
      (∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ), 0 < r → ∃ M : ℝ≥0∞, M < ⊤ ∧
        ∀ k, TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ (E₀ \ E_k k) ≤ M) ∧
      (∀ (x : EuclideanSpace ℝ (Fin (m + 1))) {R : ℝ}, 0 < R →
        Tendsto
          (fun k ↦ ∫⁻ p in upperHalfBall x R,
            ENNReal.ofReal (p.2 ^ (1 - s) *
              (‖fderiv ℝ (fun y ↦ csSetExtension s (E_k k) y p.2 -
                  csSetExtension s E₀ y p.2) p.1‖ ^ 2 +
                (deriv (fun τ ↦ csSetExtension s (E_k k) p.1 τ -
                  csSetExtension s E₀ p.1 τ) p.2) ^ 2))
            ∂(volume.prod volume))
          atTop (𝓝 0)) := by
  intro E_k E₀
  have hmeas_k : ∀ k, MeasurableSet (E_k k) := fun k ↦
    (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last m)).continuous).measurableSet
  have hmeas₀ : MeasurableSet E₀ :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last m)).continuous).measurableSet
  have hne : ∀ k, E_k k ≠ E₀ := fun k heq ↦ by
    let y : EuclideanSpace ℝ (Fin (m + 1)) :=
      EuclideanSpace.single (Fin.last m) (1 / (2 * ((k : ℝ) + 1)))
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hy_coord : y (Fin.last m) = 1 / (2 * ((k : ℝ) + 1)) := by simp [y]
    have hy₀ : y ∈ E₀ := by
      change 0 < y (Fin.last m)
      rw [hy_coord]; positivity
    have hyk : y ∉ E_k k := by
      change ¬ (1 / ((k : ℝ) + 1) < y (Fin.last m))
      rw [hy_coord, not_lt, div_le_div_iff₀ (by positivity) hk_pos]
      linarith
    exact hyk (heq.symm ▸ hy₀)
  have hsub_k : ∀ k, E_k k ⊆ E₀ := fun k y hy ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact lt_trans hk_pos hy
  have hL1 : ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ), 0 < r →
      Tendsto (fun k ↦ volume (symmDiff (E_k k) E₀ ∩ Metric.ball x r)) atTop (𝓝 0) := by
    intro x r _
    have hsymm_eq (k : ℕ) :
        symmDiff (E_k k) E₀ ∩ Metric.ball x r = (E₀ \ E_k k) ∩ Metric.ball x r := by
      rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr (hsub_k k), Set.empty_union]
    simp_rw [hsymm_eq]
    have hanti : Antitone (fun k : ℕ ↦ (E₀ \ E_k k) ∩ Metric.ball x r) := by
      intro a b hab y hy
      refine ⟨⟨hy.1.1, fun hya ↦ hy.1.2 ?_⟩, hy.2⟩
      have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by
        gcongr
      exact lt_of_le_of_lt hle hya
    have hfin : volume ((E₀ \ E_k 0) ∩ Metric.ball x r) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
    have hinter : (⋂ k : ℕ, (E₀ \ E_k k) ∩ Metric.ball x r) = ∅ := by
      ext y
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false,
        iff_false, not_forall]
      by_cases hy₀ : 0 < y (Fin.last m)
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hy₀
        exact ⟨k, fun h ↦ h.1.2 hk⟩
      · exact ⟨0, fun h ↦ hy₀ h.1.1⟩
    have htend := MeasureTheory.tendsto_measure_iInter_atTop
      (fun k ↦ ((hmeas₀.diff (hmeas_k k)).inter measurableSet_ball).nullMeasurableSet)
      hanti ⟨0, hfin⟩
    simpa [Function.comp_def, hinter] using htend
  have hper₁ : ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ), 0 < r → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ k, TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ (E_k k \ E₀) ≤ M := by
    intro x r _
    refine ⟨0, ENNReal.zero_lt_top, fun k ↦ ?_⟩
    rw [Set.sdiff_eq_empty.mpr (hsub_k k), TauCeti.perimeter_empty]
  have hper₂ : ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ), 0 < r → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ k, TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ (E₀ \ E_k k) ≤ M := by
    intro x r hr
    obtain ⟨C₀, hC₀_lt, hC₀⟩ := exists_perimeter_ball_shiftedHalfSpace_le m x hr
    refine ⟨C₀ + C₀, ENNReal.add_lt_top.mpr ⟨hC₀_lt, hC₀_lt⟩, fun k ↦ ?_⟩
    have hdiff := TauCeti.perimeter_diff_le (μ := (volume : Measure _))
      (Ω := ⟨Metric.ball x r, Metric.isOpen_ball⟩)
      (hmeas₀.nullMeasurableSet.mono Measure.restrict_le_self)
      ((hmeas_k k).nullMeasurableSet.mono Measure.restrict_le_self)
    have h0_le : TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ E₀ ≤ C₀ :=
      hC₀ le_rfl zero_le_one
    have hk_le : TauCeti.perimeter volume ⟨Metric.ball x r, Metric.isOpen_ball⟩ (E_k k) ≤ C₀ :=
      hC₀ (by positivity)
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
    exact hdiff.trans (add_le_add h0_le hk_le)
  exact ⟨hmeas_k, hmeas₀, hne, hL1, hper₁, hper₂, fun x {R} hR ↦
    tendsto_csExtension_grad_sub_euclidean (Nat.le_add_left 1 m) hs0 hs1
      hmeas_k hmeas₀ hL1 hper₁ hper₂ x hR⟩

end NonvacuityWitness

end Papers.arxiv_2406_04618

end
