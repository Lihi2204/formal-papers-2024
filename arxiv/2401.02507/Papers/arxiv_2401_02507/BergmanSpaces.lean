module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import PaperLib.Analysis.Interpolation.MixedLp
public import PaperLib.Analysis.Interpolation.MixedLpDuality
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2401_02507.Weights

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Weighted Mixed-Norm Bergman Spaces, Kernels, and Projections on $\mathbb{C}_+$

Formalization of weighted mixed-norm Lebesgue spaces $L^{p,q}_{\Omega,\alpha}(\mathbb{C}_+)$ and
Bergman spaces $A^{p,q}_{\Omega,\alpha}(\mathbb{C}_+)$ on the upper half-plane, together with the
Bergman kernel $K_\beta$, Bergman projection $P_\beta$, positive operator $P_\beta^+$, and Hardy
spaces $H^p(\mathbb{C}_+)$. The Section 4.1 applications (pointwise/slice bounds, vertical-shift
and unweighted density, reproducing formula, and Banach duality) follow in
`BergmanReproducing`, `BergmanDensity`, `BergmanDuality`, and `BergmanDualSpace`.

## Main declarations

* `uhpCoord`, `uhpVerticalMeasure`, `eMixedUhNorm`, `MemMixedBergman`, `MixedBergmanSpace`:
  weighted mixed-norm Lebesgue and Bergman spaces on the upper half-plane $\mathbb{C}_+$.
* `eMixedUhNorm_translate_real`, `eMixedUhNorm_dilate_pos`: translation and dilation scaling.
* `bergmanConst`, `bergmanKernel`, `bergmanProj`, `bergmanProjPos`, `MemHardyUh`:
  Bergman kernel, projection, positive operator, and upper half-plane Hardy space.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 1 (`ll. 93–115`): `uhpVerticalMeasure`, `eMixedUhNorm`, `MixedBergmanSpace`,
  `bergmanConst`, `bergmanKernel`, `bergmanProj`, `bergmanProjPos`.
* Section 4 (`ll. 478–479`): `MemHardyUh`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Weighted Mixed-Norm Lebesgue and Bergman Spaces on $\mathbb{C}_+$ -/

section Spaces

/-- Coordinate map `(y, x) ↦ x + i y` sending `(0, ∞) × ℝ` onto the upper half-plane
$\mathbb{C}_+$. -/
def uhpCoord (yx : ℝ × ℝ) : ℂ :=
  (yx.2 : ℂ) + (yx.1 : ℂ) * Complex.I

theorem uhpCoord_def (yx : ℝ × ℝ) : uhpCoord yx = (yx.2 : ℂ) + (yx.1 : ℂ) * Complex.I := rfl

@[simp, grind =]
theorem uhpCoord_re (yx : ℝ × ℝ) : (uhpCoord yx).re = yx.2 := by
  simp [uhpCoord_def]

@[simp, grind =]
theorem uhpCoord_im (yx : ℝ × ℝ) : (uhpCoord yx).im = yx.1 := by
  simp [uhpCoord_def]

theorem uhpCoord_mem_upperHalfPlaneSet {yx : ℝ × ℝ} (hy : 0 < yx.1) :
    uhpCoord yx ∈ UpperHalfPlane.upperHalfPlaneSet := by
  simpa [UpperHalfPlane.upperHalfPlaneSet] using hy

/-- The outer vertical weighted measure $\Omega(y)\, y^\alpha\, dy$ on $(0, \infty)$. -/
def uhpVerticalMeasure (Ω : ℝ → ℝ) (α : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun y ↦ ENNReal.ofReal (Ω y * y ^ α))

theorem uhpVerticalMeasure_def (Ω : ℝ → ℝ) (α : ℝ) :
    uhpVerticalMeasure Ω α =
      (volume.restrict (Set.Ioi 0)).withDensity (fun y ↦ ENNReal.ofReal (Ω y * y ^ α)) := rfl

/-- `uhpVerticalMeasure Ω α` is `σ`-finite for every weight `Ω` and exponent `α`. -/
theorem sigmaFinite_uhpVerticalMeasure (Ω : ℝ → ℝ) (α : ℝ) :
    SigmaFinite (uhpVerticalMeasure Ω α) := by
  rw [uhpVerticalMeasure_def]
  exact SigmaFinite.withDensity fun y ↦ Real.toNNReal (Ω y * y ^ α)

theorem uhpVerticalMeasure_compl_Ioi (Ω : ℝ → ℝ) (α : ℝ) :
    uhpVerticalMeasure Ω α (Set.Ioi (0 : ℝ))ᶜ = 0 := by
  rw [uhpVerticalMeasure_def, withDensity_apply _ measurableSet_Ioi.compl,
    Measure.restrict_restrict measurableSet_Ioi.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

/-- The extended weighted mixed-norm seminorm
$\|f\|_{L^{p,q}_{\Omega,\alpha}(\mathbb{C}_+)}$ on $\mathbb{C}_+$. -/
def eMixedUhNorm (Ω : ℝ → ℝ) (α p q : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  MeasureTheory.eProdLpNorm (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
    (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure Ω α) volume

theorem eMixedUhNorm_def (Ω : ℝ → ℝ) (α p q : ℝ) (f : ℂ → ℂ) :
    eMixedUhNorm Ω α p q f =
      MeasureTheory.eProdLpNorm (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
        (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure Ω α) volume := rfl

@[simp, grind =]
theorem eMixedUhNorm_zero (Ω : ℝ → ℝ) (α p q : ℝ) :
    eMixedUhNorm Ω α p q (0 : ℂ → ℂ) = 0 := by
  simp [eMixedUhNorm_def]

theorem eMixedUhNorm_smul (c : ℂ) (Ω : ℝ → ℝ) (α p q : ℝ) (f : ℂ → ℂ) :
    eMixedUhNorm Ω α p q (c • f) = ‖c‖ₑ * eMixedUhNorm Ω α p q f :=
  MeasureTheory.eProdLpNorm_smul c (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
    (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure Ω α) volume

private lemma eLpNorm_comp_measurableEquiv {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (e : ℝ ≃ᵐ ℝ) (g : ℝ → ε) (p : ℝ≥0∞) (μ : Measure ℝ) :
    eLpNorm (g ∘ e) p μ = eLpNorm g p (Measure.map e μ) := by
  by_cases hg : AEStronglyMeasurable g (Measure.map e μ)
  · exact (eLpNorm_map_measure hg e.measurable.aemeasurable).symm
  · by_cases hge : AEStronglyMeasurable (g ∘ e) μ
    · have hmap : Measure.map e.symm (Measure.map e μ) = μ := by
        rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
      have h1 := eLpNorm_map_measure (p := p) (hmap.symm ▸ hge) e.symm.measurable.aemeasurable
      have h2 : (g ∘ e) ∘ e.symm = g := by ext x; simp
      calc eLpNorm (g ∘ e) p μ
          = eLpNorm (g ∘ e) p (Measure.map e.symm (Measure.map e μ)) := by rw [hmap]
        _ = eLpNorm ((g ∘ e) ∘ e.symm) p (Measure.map e μ) := h1
        _ = eLpNorm g p (Measure.map e μ) := by rw [h2]
    · rw [eLpNorm_of_not_aestronglyMeasurable hg, eLpNorm_of_not_aestronglyMeasurable hge]

/-- Horizontal real-translation invariance of `eMixedUhNorm` (`ll. 486–487`). -/
theorem eMixedUhNorm_translate_real (Ω : ℝ → ℝ) (α p q x₀ : ℝ) (f : ℂ → ℂ) :
    eMixedUhNorm Ω α p q (fun z ↦ f ((x₀ : ℂ) + z)) = eMixedUhNorm Ω α p q f := by
  simp only [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def, uhpCoord_def]
  congr 1 with y
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight x₀).toMeasurableEquiv
  have hcomp : (fun x : ℝ ↦ f ((x₀ : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I))) =
      (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * Complex.I)) ∘ e := by
    ext x
    have hex : e x = x + x₀ := rfl
    simp only [Function.comp_apply, hex, Complex.ofReal_add]; ring_nf
  have hmap : Measure.map e volume = volume := (measurePreserving_add_right volume x₀).map_eq
  rw [hcomp, eLpNorm_comp_measurableEquiv e _ (ENNReal.ofReal p) volume, hmap]

private lemma map_mul_left_uhpVerticalMeasure (Ω : ℝ → ℝ) (α : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Measure.map (y₀ * ·) (uhpVerticalMeasure Ω α) =
      ENNReal.ofReal (y₀ ^ (-(1 + α))) • uhpVerticalMeasure (fun y ↦ Ω (y₀⁻¹ * y)) α := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ y₀ hy₀.ne').toMeasurableEquiv
  have he : (y₀ * ·) = (e : ℝ → ℝ) := rfl
  rw [he]
  ext s hs
  rw [Measure.map_apply e.measurable hs, smul_apply, smul_eq_mul,
    uhpVerticalMeasure_def, uhpVerticalMeasure_def,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    Measure.restrict_restrict (e.measurable hs), Measure.restrict_restrict hs,
    ← lintegral_indicator ((e.measurable hs).inter measurableSet_Ioi),
    ← lintegral_indicator (hs.inter measurableSet_Ioi)]
  have hpre : e ⁻¹' s ∩ Set.Ioi (0 : ℝ) = e ⁻¹' (s ∩ Set.Ioi 0) := by
    ext v; simp [e, mul_pos_iff_of_pos_left hy₀]
  rw [hpre]
  have hmap : Measure.map e volume = ENNReal.ofReal y₀⁻¹ • volume := by
    change Measure.map (y₀ * ·) volume = ENNReal.ofReal y₀⁻¹ • volume
    rw [Real.map_volume_mul_left hy₀.ne', abs_of_pos (inv_pos.mpr hy₀)]
  have hlint := lintegral_map_equiv ((s ∩ Set.Ioi 0).indicator
    (fun y : ℝ ↦ ENNReal.ofReal (Ω (y₀⁻¹ * y) * y ^ α))) e (μ := volume)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hlint
  calc ∫⁻ v, (e ⁻¹' (s ∩ Set.Ioi 0)).indicator
        (fun v : ℝ ↦ ENNReal.ofReal (Ω v * v ^ α)) v ∂volume
      = ∫⁻ v, ENNReal.ofReal (y₀ ^ (-α)) *
          (s ∩ Set.Ioi 0).indicator (fun y : ℝ ↦ ENNReal.ofReal (Ω (y₀⁻¹ * y) * y ^ α))
            (e v) ∂volume := by
        refine lintegral_congr fun v ↦ ?_
        by_cases hv : e v ∈ s ∩ Set.Ioi (0 : ℝ)
        · have hv0 : 0 < v := (mul_pos_iff_of_pos_left hy₀).mp hv.2
          have hv' : v ∈ e ⁻¹' (s ∩ Set.Ioi 0) := hv
          have hev : e v = y₀ * v := rfl
          simp only [Set.indicator_of_mem hv', Set.indicator_of_mem hv]
          simp only [hev]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy₀.le _)]
          congr 1
          rw [inv_mul_cancel_left₀ hy₀.ne', Real.mul_rpow hy₀.le hv0.le,
            show y₀ ^ (-α) * (Ω v * (y₀ ^ α * v ^ α)) =
              (y₀ ^ (-α) * y₀ ^ α) * (Ω v * v ^ α) by ring,
            ← Real.rpow_add hy₀, neg_add_cancel, Real.rpow_zero, one_mul]
        · have hv' : v ∉ e ⁻¹' (s ∩ Set.Ioi 0) := hv
          simp only [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv, mul_zero]
    _ = ENNReal.ofReal (y₀ ^ (-α)) *
          ∫⁻ v, (s ∩ Set.Ioi 0).indicator (fun y : ℝ ↦ ENNReal.ofReal (Ω (y₀⁻¹ * y) * y ^ α))
            (e v) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (y₀ ^ (-(1 + α))) *
          ∫⁻ y, (s ∩ Set.Ioi 0).indicator
            (fun y : ℝ ↦ ENNReal.ofReal (Ω (y₀⁻¹ * y) * y ^ α)) y ∂volume := by
        rw [← hlint, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hy₀.le _)]
        congr 2
        rw [← Real.rpow_neg_one, ← Real.rpow_add hy₀]; congr 1; ring

/-- Positive dilation scaling identity for `eMixedUhNorm` (`l. 488`). -/
theorem eMixedUhNorm_dilate_pos (Ω : ℝ → ℝ) (α : ℝ) {p q y₀ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hy₀ : 0 < y₀) (f : ℂ → ℂ) :
    eMixedUhNorm Ω α p q (fun z ↦ f ((y₀ : ℂ) * z)) =
      ENNReal.ofReal (y₀ ^ (-(1 + α) / q - 1 / p)) *
        eMixedUhNorm (fun y ↦ Ω (y₀⁻¹ * y)) α p q f := by
  have hq_pos : (ENNReal.ofReal q) ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hslice : ∀ v : ℝ,
      eLpNorm (fun u : ℝ ↦ f ((y₀ : ℂ) * uhpCoord (v, u))) (ENNReal.ofReal p) volume =
        ENNReal.ofReal (y₀ ^ (-1 / p)) *
          eLpNorm (fun x : ℝ ↦ f (uhpCoord (y₀ * v, x))) (ENNReal.ofReal p) volume := by
    intro v
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ y₀ hy₀.ne').toMeasurableEquiv
    have hcomp : (fun u : ℝ ↦ f ((y₀ : ℂ) * uhpCoord (v, u))) =
        (fun x : ℝ ↦ f (uhpCoord (y₀ * v, x))) ∘ e := by
      ext u
      have heu : e u = y₀ * u := rfl
      simp only [Function.comp_apply, heu, uhpCoord_def, Complex.ofReal_mul]; ring_nf
    have hmap : Measure.map e volume = ENNReal.ofReal y₀⁻¹ • volume := by
      change Measure.map (y₀ * ·) volume = ENNReal.ofReal y₀⁻¹ • volume
      rw [Real.map_volume_mul_left hy₀.ne', abs_of_pos (inv_pos.mpr hy₀)]
    rw [hcomp, eLpNorm_comp_measurableEquiv e _ (ENNReal.ofReal p) volume, hmap,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hy₀)).ne',
      smul_eq_mul]
    congr 1
    suffices h1 : ENNReal.ofReal y₀⁻¹ ^ (1 / p) = ENNReal.ofReal (y₀ ^ (-1 / p)) by
      convert h1 using 3
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp.le]
    rw [ENNReal.ofReal_inv_of_pos hy₀, ENNReal.inv_rpow,
      ENNReal.ofReal_rpow_of_pos hy₀, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hy₀ _),
      ← Real.rpow_neg hy₀.le, neg_div]
  simp only [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def, hslice]
  rw [eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq_pos)]
  let ev : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ y₀ hy₀.ne').toMeasurableEquiv
  have hcompv : (fun v : ℝ ↦ eLpNorm (fun x : ℝ ↦ f (uhpCoord (y₀ * v, x)))
        (ENNReal.ofReal p) volume) =
      (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume) ∘ ev := rfl
  have hmapv : Measure.map ev (uhpVerticalMeasure Ω α) =
      ENNReal.ofReal (y₀ ^ (-(1 + α))) • uhpVerticalMeasure (fun y ↦ Ω (y₀⁻¹ * y)) α :=
    map_mul_left_uhpVerticalMeasure Ω α hy₀
  rw [hcompv, eLpNorm_comp_measurableEquiv ev _ (ENNReal.ofReal q) (uhpVerticalMeasure Ω α),
    hmapv,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hy₀ _)).ne',
    smul_eq_mul, ← mul_assoc]
  congr 1
  suffices h2 : ENNReal.ofReal (y₀ ^ (-1 / p)) * ENNReal.ofReal (y₀ ^ (-(1 + α))) ^ (1 / q) =
      ENNReal.ofReal (y₀ ^ (-(1 + α) / q - 1 / p)) by
    convert h2 using 4
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hq.le]
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy₀ _), ← Real.rpow_mul hy₀.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hy₀.le _), ← Real.rpow_add hy₀]
  congr 2; ring

/-- Predicate asserting that `f : ℂ → ℂ` belongs to the weighted mixed-norm Bergman space
$A^{p,q}_{\Omega,\alpha}(\mathbb{C}_+)$ (`ll. 98–101`). -/
def MemMixedBergman (Ω : ℝ → ℝ) (α p q : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
    MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
      (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure Ω α) volume

theorem memMixedBergman_def (Ω : ℝ → ℝ) (α p q : ℝ) (f : ℂ → ℂ) :
    MemMixedBergman Ω α p q f =
      (DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
        MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
          (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure Ω α) volume) := rfl

@[simp, grind =]
theorem memMixedBergman_iff (Ω : ℝ → ℝ) (α p q : ℝ) (f : ℂ → ℂ) :
    MemMixedBergman Ω α p q f ↔
      DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
        MeasureTheory.MemProdLp (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
          (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure Ω α) volume := Iff.rfl

/-- Any holomorphic function on $\mathbb{C}_+$ is a.e. strongly measurable on
`(uhpVerticalMeasure Ω α).prod volume`. -/
theorem aestronglyMeasurable_uhpCoord_of_differentiableOn (Ω : ℝ → ℝ) (α : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) :
    AEStronglyMeasurable (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
      ((uhpVerticalMeasure Ω α).prod volume) := by
  have : SigmaFinite (uhpVerticalMeasure Ω α) := sigmaFinite_uhpVerticalMeasure Ω α
  let S : Set (ℝ × ℝ) := {yx : ℝ × ℝ | 0 < yx.1}
  have hS_open : IsOpen S := isOpen_lt continuous_const continuous_fst
  have hcont : ContinuousOn (fun yx : ℝ × ℝ ↦ f (uhpCoord yx)) S :=
    hf.continuousOn.comp (Complex.continuous_ofReal.comp continuous_snd |>.add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).continuousOn
      fun yx hyx ↦ uhpCoord_mem_upperHalfPlaneSet hyx
  have hcompl : ((uhpVerticalMeasure Ω α).prod volume) Sᶜ = 0 := by
    have hsub : Sᶜ ⊆ (Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ := fun yx hyx ↦ ⟨hyx, trivial⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, uhpVerticalMeasure_compl_Ioi, zero_mul]
  have hres : ((uhpVerticalMeasure Ω α).prod volume).restrict S =
      (uhpVerticalMeasure Ω α).prod volume :=
    (Measure.restrict_congr_set (Filter.eventuallyEqSet_univ.mpr hcompl)).trans
      Measure.restrict_univ
  exact hres ▸ hcont.aestronglyMeasurable hS_open.measurableSet

/-- A holomorphic function on $\mathbb{C}_+$ with `eMixedUhNorm Ω α p q f < ∞` satisfies
`MemMixedBergman Ω α p q f`. -/
theorem memMixedBergman_of_eMixedUhNorm_lt_top {Ω : ℝ → ℝ} {α p q : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hnorm : eMixedUhNorm Ω α p q f < ∞) :
    MemMixedBergman Ω α p q f :=
  ⟨hf, MeasureTheory.memProdLp_iff.mpr
    ⟨aestronglyMeasurable_uhpCoord_of_differentiableOn Ω α hf, hnorm⟩⟩

/-- The weighted mixed-norm Bergman space $A^{p,q}_{\Omega,\alpha}(\mathbb{C}_+)$ as a
$\mathbb{C}$-submodule of
`MixedLp ℂ (ENNReal.ofReal q) (ENNReal.ofReal p) (uhpVerticalMeasure Ω α) volume`. -/
def MixedBergmanSpace (Ω : ℝ → ℝ) (α p q : ℝ) :
    Submodule ℂ (MeasureTheory.MixedLp ℂ (ENNReal.ofReal q) (ENNReal.ofReal p)
      (uhpVerticalMeasure Ω α) (volume : Measure ℝ)) where
  carrier := {u | ∃ f : ℂ → ℂ, MemMixedBergman Ω α p q f ∧
    (⇑u : ℝ × ℝ → ℂ) =ᵐ[(uhpVerticalMeasure Ω α).prod (volume : Measure ℝ)]
      fun yx ↦ f (uhpCoord yx)}
  zero_mem' := ⟨0, ⟨fun _ _ ↦ differentiableWithinAt_const (0 : ℂ), MeasureTheory.MemProdLp.zero⟩,
    MeasureTheory.MixedLp.coeFn_zero⟩
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    refine ⟨f + g, ⟨hf.1.add hg.1, hf.2.add hg.2⟩, ?_⟩
    filter_upwards [MeasureTheory.MixedLp.coeFn_add u v, hu, hv] with yx hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2]; rfl
  smul_mem' := by
    rintro c u ⟨f, hf, hu⟩
    refine ⟨c • f, ⟨hf.1.const_smul c, hf.2.smul c⟩, ?_⟩
    filter_upwards [MeasureTheory.MixedLp.coeFn_smul c u, hu] with yx hsmul h1
    rw [hsmul, Pi.smul_apply, h1]; rfl

theorem mixedBergmanSpace_def (Ω : ℝ → ℝ) (α p q : ℝ) :
    (MixedBergmanSpace Ω α p q : Set (MeasureTheory.MixedLp ℂ (ENNReal.ofReal q)
      (ENNReal.ofReal p) (uhpVerticalMeasure Ω α) (volume : Measure ℝ))) =
      {u : MeasureTheory.MixedLp ℂ (ENNReal.ofReal q) (ENNReal.ofReal p)
          (uhpVerticalMeasure Ω α) (volume : Measure ℝ) |
        ∃ f : ℂ → ℂ, MemMixedBergman Ω α p q f ∧
          (⇑u : ℝ × ℝ → ℂ) =ᵐ[(uhpVerticalMeasure Ω α).prod (volume : Measure ℝ)]
            fun yx ↦ f (uhpCoord yx)} := rfl

@[simp, grind =]
theorem mem_mixedBergmanSpace_iff {Ω : ℝ → ℝ} {α p q : ℝ}
    (u : MeasureTheory.MixedLp ℂ (ENNReal.ofReal q) (ENNReal.ofReal p)
      (uhpVerticalMeasure Ω α) (volume : Measure ℝ)) :
    u ∈ MixedBergmanSpace Ω α p q ↔
      ∃ f : ℂ → ℂ, MemMixedBergman Ω α p q f ∧
        (⇑u : ℝ × ℝ → ℂ) =ᵐ[(uhpVerticalMeasure Ω α).prod (volume : Measure ℝ)]
          fun yx ↦ f (uhpCoord yx) := Iff.rfl

/-- Lift a function `f` satisfying `MemMixedBergman` to an element of `MixedBergmanSpace`. -/
def MemMixedBergman.toMixedBergman {Ω : ℝ → ℝ} {α p q : ℝ} {f : ℂ → ℂ}
    (hf : MemMixedBergman Ω α p q f) :
    MixedBergmanSpace Ω α p q :=
  ⟨hf.2.toMixedLp (fun yx ↦ f (uhpCoord yx)), f, hf, hf.2.coeFn_toMixedLp⟩

theorem norm_toMixedBergman {Ω : ℝ → ℝ} {α p q : ℝ} {f : ℂ → ℂ}
    (hf : MemMixedBergman Ω α p q f)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖hf.toMixedBergman‖ = ENNReal.toReal (eMixedUhNorm Ω α p q f) :=
  MeasureTheory.MixedLp.norm_toMixedLp _ hf.2

@[simp]
theorem norm_coe_toMixedBergman {Ω : ℝ → ℝ} {α p q : ℝ} {f : ℂ → ℂ}
    (hf : MemMixedBergman Ω α p q f) :
    ‖(hf.toMixedBergman : MeasureTheory.MixedLp ℂ (ENNReal.ofReal q) (ENNReal.ofReal p)
      (uhpVerticalMeasure Ω α) (volume : Measure ℝ))‖ =
      ENNReal.toReal (eMixedUhNorm Ω α p q f) :=
  MeasureTheory.MixedLp.norm_toMixedLp _ hf.2

end Spaces

/-! ### 2. Bergman Kernel, Bergman Projection, and Hardy Space $H^p(\mathbb{C}_+)$ -/

section KernelAndHardy

/-- The normalizing constant $c_\beta = \frac{\beta + 1}{4\pi}(2i)^{2+\beta}$ in the upper
half-plane Bergman kernel (`ll. 110–111`). -/
def bergmanConst (β : ℝ) : ℂ :=
  (((β + 1) / (4 * Real.pi) : ℝ) : ℂ) * ((2 * Complex.I) ^ ((2 + β : ℝ) : ℂ))

theorem bergmanConst_def (β : ℝ) :
    bergmanConst β =
      (((β + 1) / (4 * Real.pi) : ℝ) : ℂ) * ((2 * Complex.I) ^ ((2 + β : ℝ) : ℂ)) := rfl

@[simp]
theorem bergmanConst_zero : bergmanConst 0 = -((Real.pi : ℂ)⁻¹) := by
  rw [bergmanConst_def]
  have h2i : (2 * Complex.I) ^ ((2 + (0 : ℝ) : ℝ) : ℂ) = (-4 : ℂ) := by
    norm_num [Complex.cpow_ofNat]; ring_nf; norm_num
  rw [h2i]; push_cast; field_simp [Real.pi_ne_zero]; ring

theorem bergmanConst_ne_zero {β : ℝ} (hβ : -1 < β) : bergmanConst β ≠ 0 := by
  rw [bergmanConst_def]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (by linarith)
    (mul_ne_zero (by norm_num) Real.pi_ne_zero))) ?_
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num) Complex.I_ne_zero))

/-- The Bergman kernel $K_\beta(z, w) = c_\beta (z - \bar{w})^{-(2+\beta)}$ on $\mathbb{C}_+$
(`l. 110`). -/
def bergmanKernel (β : ℝ) (z w : ℂ) : ℂ :=
  bergmanConst β / ((z - star w) ^ ((2 + β : ℝ) : ℂ))

theorem bergmanKernel_def (β : ℝ) (z w : ℂ) :
    bergmanKernel β z w = bergmanConst β / ((z - star w) ^ ((2 + β : ℝ) : ℂ)) := rfl

/-- The Bergman projection $P_\beta f(z) = \int_{\mathbb{C}_+} K_\beta(z, w) f(w)\, dV_\beta(w)$
(`l. 109`). -/
def bergmanProj (β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w in UpperHalfPlane.upperHalfPlaneSet,
    bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ)

theorem bergmanProj_def (β : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    bergmanProj β f z =
      ∫ w in UpperHalfPlane.upperHalfPlaneSet,
        bergmanKernel β z w * f w * ((w.im ^ β : ℝ) : ℂ) := rfl

/-- The positive Bergman-type operator $P_\beta^+ f(z) = \int_{\mathbb{C}_+} |K_\beta(z, w)| f(w)\,
dV_\beta(w)$ (`l. 113`). -/
def bergmanProjPos (β : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ w in UpperHalfPlane.upperHalfPlaneSet, ‖bergmanKernel β z w‖ * f w * w.im ^ β

theorem bergmanProjPos_def (β : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    bergmanProjPos β f z =
      ∫ w in UpperHalfPlane.upperHalfPlaneSet, ‖bergmanKernel β z w‖ * f w * w.im ^ β := rfl

/-- Membership in the upper half-plane Hardy space $H^p(\mathbb{C}_+)$ (`ll. 478–479`). -/
def MemHardyUh (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
    ⨆ y : {y : ℝ // 0 < y},
      MeasureTheory.eLpNorm (fun x : ℝ ↦ f ((x : ℂ) + (y.1 : ℂ) * Complex.I))
        (ENNReal.ofReal p) volume < ∞

theorem memHardyUh_def (p : ℝ) (f : ℂ → ℂ) :
    MemHardyUh p f =
      (DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
        ⨆ y : {y : ℝ // 0 < y},
          MeasureTheory.eLpNorm (fun x : ℝ ↦ f ((x : ℂ) + (y.1 : ℂ) * Complex.I))
            (ENNReal.ofReal p) volume < ∞) := rfl

@[simp, grind =]
theorem memHardyUh_iff (p : ℝ) (f : ℂ → ℂ) :
    MemHardyUh p f ↔
      DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
        ⨆ y : {y : ℝ // 0 < y},
          MeasureTheory.eLpNorm (fun x : ℝ ↦ f ((x : ℂ) + (y.1 : ℂ) * Complex.I))
            (ENNReal.ofReal p) volume < ∞ := Iff.rfl

end KernelAndHardy

end
end Papers.arxiv_2401_02507
