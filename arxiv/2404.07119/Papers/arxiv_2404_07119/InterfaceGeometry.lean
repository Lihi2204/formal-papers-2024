module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Margarita Kostré,
   "Open reaction-diffusion systems: bridging probabilistic theory and simulations across
   scales", arXiv:2404.07119 (v1), https://arxiv.org/abs/2404.07119, DOI:
   https://doi.org/10.1088/1751-8121/adc520. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2404_07119.CDME
public import Papers.arxiv_2404_07119.MeanFieldDefs
public import Papers.arxiv_2404_07119.ReservoirSchemes

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Interface Cap Geometry, Boundary Shells, and Doi Matching

Formalizes the spatial interface geometry, boundary-shell normalization, Doi integral matching,
and spatially varying reservoir cell-average bounds of del Razo and Kostré (`arXiv:2404.07119v1`)
under standard Lean axioms:
1. Spherical cap volumes in 1D/2D/3D and Euclidean half-space cap rates in 2D and 3D
   (`eq:annihRateBimoc`).
2. Spherical boundary-shell volume, rate normalization (`eq:disclamr`), and shell-thickness
   asymptotics (`tendsto_shellVolume_div`).
3. Macroscopic Doi rate integral matching (`eq:DoiRate`).
4. Spatially varying reservoir cell-average approximation error bound (`eq:ratefuncAtInterface2`).

## Main declarations

* `sphericalCapVol1D`, `sphericalCapVol2D`, `sphericalCapVol3D`, `interfaceAnnihRate`,
  `integral_cap_1d`, `integral_cap_2d`, `integral_cap_3d`,
  `volume_closedBall_inter_halfspace_2d`, `interfaceAnnihRate_closedBall_2d`,
  `volume_closedBall_inter_halfspace_3d`, `interfaceAnnihRate_closedBall_3d`.
* `shellVolume`, `shellBoundaryRate`, `volume_sphericalShell`, `integral_shellBoundaryRate`,
  `tendsto_shellVolume_div`.
* `integral_doiRate_eq_doiMacroRate`, `integral_doiRate_eq_of_macroAvg`.
* `spatialInterfaceRate`, `spatialInterfaceRate_sub_const_le`.

## Source correspondence

Formalizes `sec:reactintfce` (`eq:annihRateBimoc`, `eq:ratefuncAtInterface2`),
`sec:secordreactSims` (`eq:DoiRate`), and the spherical boundary-shell geometry (`eq:disclamr`)
of `CDME_opensystems.tex` (`arXiv:2404.07119v1`).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2404_07119

open MeasureTheory Real Filter Set

/-! ### 1. Spherical cap volumes & 2D/3D Euclidean half-space cap theorems -/

/-- One-dimensional spherical cap volume of height `h`. -/
def sphericalCapVol1D (h : ℝ) : ℝ := h

theorem sphericalCapVol1D_def : sphericalCapVol1D = fun h ↦ h := by rfl

@[simp]
theorem sphericalCapVol1D_apply (h : ℝ) : sphericalCapVol1D h = h := by rfl

/-- Two-dimensional circular cap area of radius `σ` and height `h`. -/
noncomputable def sphericalCapVol2D (σ h : ℝ) : ℝ :=
  σ ^ 2 * Real.arccos ((σ - h) / σ) - (σ - h) * Real.sqrt (2 * σ * h - h ^ 2)

theorem sphericalCapVol2D_def :
    sphericalCapVol2D = fun σ h ↦
      σ ^ 2 * Real.arccos ((σ - h) / σ) - (σ - h) * Real.sqrt (2 * σ * h - h ^ 2) := by rfl

@[simp]
theorem sphericalCapVol2D_apply (σ h : ℝ) :
    sphericalCapVol2D σ h =
      σ ^ 2 * Real.arccos ((σ - h) / σ) - (σ - h) * Real.sqrt (2 * σ * h - h ^ 2) := by rfl

/-- Three-dimensional spherical cap volume of radius `σ` and height `h`. -/
noncomputable def sphericalCapVol3D (σ h : ℝ) : ℝ :=
  Real.pi * h ^ 2 * (3 * σ - h) / 3

theorem sphericalCapVol3D_def :
    sphericalCapVol3D = fun σ h ↦ Real.pi * h ^ 2 * (3 * σ - h) / 3 := by rfl

@[simp]
theorem sphericalCapVol3D_apply (σ h : ℝ) :
    sphericalCapVol3D σ h = Real.pi * h ^ 2 * (3 * σ - h) / 3 := by rfl

/-- Effective bimolecular annihilation rate at a reservoir interface with reservoir
concentration `cR`, microscopic Doi rate `lam0`, and overlap cap volume `Vcap`. -/
def interfaceAnnihRate (cR lam0 Vcap : ℝ) : ℝ := cR * lam0 * Vcap

theorem interfaceAnnihRate_def :
    interfaceAnnihRate = fun cR lam0 Vcap ↦ cR * lam0 * Vcap := by rfl

@[simp]
theorem interfaceAnnihRate_apply (cR lam0 Vcap : ℝ) :
    interfaceAnnihRate cR lam0 Vcap = cR * lam0 * Vcap := by rfl

/-- Exact 1D cap integral over `[R, R + h]`. -/
theorem integral_cap_1d (R h : ℝ) :
    ∫ _ in R..(R + h), (1 : ℝ) = sphericalCapVol1D h := by
  simp [sphericalCapVol1D]

/-- Exact 2D circular cap integral giving `sphericalCapVol2D σ h` for `0 < σ` and
`0 ≤ h ≤ 2 * σ`. -/
theorem integral_cap_2d {σ h : ℝ} (hσ : 0 < σ) (hh0 : 0 ≤ h) (hh2 : h ≤ 2 * σ) :
    ∫ t in (0 : ℝ)..h, 2 * Real.sqrt (σ ^ 2 - (σ - t) ^ 2) = sphericalCapVol2D σ h := by
  let F : ℝ → ℝ := fun t ↦ sphericalCapVol2D σ t
  have hcont : ContinuousOn F (Set.Icc 0 h) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.mul continuousOn_const (Real.continuous_arccos.continuousOn.comp
        ((continuousOn_const.sub continuousOn_id).div_const σ) (fun _ _ ↦ Set.mem_univ _))
    · exact (continuousOn_const.sub continuousOn_id).mul (Real.continuous_sqrt.continuousOn.comp
        ((continuousOn_const.mul continuousOn_id).sub (continuousOn_id.pow 2))
        (fun _ _ ↦ Set.mem_univ _))
  have hderiv : ∀ t ∈ Set.Ioo 0 h,
      HasDerivAt F (2 * Real.sqrt (σ ^ 2 - (σ - t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht2 : t < 2 * σ := lt_of_lt_of_le ht.2 hh2
    have hg_pos : 0 < 2 * σ * t - t ^ 2 := by nlinarith
    have hu_lt : (σ - t) / σ < 1 := by rw [div_lt_one hσ]; linarith
    have hu_gt : -1 < (σ - t) / σ := by rw [lt_div_iff₀ hσ]; linarith
    have hu_deriv : HasDerivAt (fun s : ℝ ↦ (σ - s) / σ) (-1 / σ) t := by
      have h0 := ((hasDerivAt_const t σ).sub (hasDerivAt_id t)).div_const σ
      convert h0 using 1
      · funext s; simp only [Pi.sub_apply, id_eq]
      · ring
    have harccos : HasDerivAt (fun s : ℝ ↦ Real.arccos ((σ - s) / σ))
        (-(1 / Real.sqrt (1 - ((σ - t) / σ) ^ 2)) * (-1 / σ)) t :=
      HasDerivAt.comp (h₂ := Real.arccos) (h := fun s : ℝ ↦ (σ - s) / σ) t
        (Real.hasDerivAt_arccos hu_gt.ne' hu_lt.ne) hu_deriv
    have hterm1 := harccos.const_mul (σ ^ 2)
    have hg_deriv : HasDerivAt (fun s : ℝ ↦ 2 * σ * s - s ^ 2) (2 * σ - 2 * t) t := by
      convert ((hasDerivAt_id t).const_mul (2 * σ)).sub (hasDerivAt_pow 2 t) using 1
      · funext s; simp only [Pi.sub_apply, id_eq]
      · ring
    have hsqrt := hg_deriv.sqrt hg_pos.ne'
    have hline : HasDerivAt (fun s : ℝ ↦ σ - s) (-1) t := by
      convert (hasDerivAt_const t σ).sub (hasDerivAt_id t) using 1
      · funext s; simp only [Pi.sub_apply, id_eq]
      · ring
    have hF_deriv := hterm1.sub (hline.mul hsqrt)
    convert hF_deriv using 1
    · funext s; simp only [Pi.sub_apply, Pi.mul_apply, F, sphericalCapVol2D]
    · have hsqrt_u : Real.sqrt (1 - ((σ - t) / σ) ^ 2) =
          Real.sqrt (2 * σ * t - t ^ 2) / σ := by
        have h1 : 1 - ((σ - t) / σ) ^ 2 = (2 * σ * t - t ^ 2) / σ ^ 2 := by
          field_simp [hσ.ne']; ring
        rw [h1, Real.sqrt_div hg_pos.le, Real.sqrt_sq hσ.le]
      have hsqrt_pos : 0 < Real.sqrt (2 * σ * t - t ^ 2) := Real.sqrt_pos.mpr hg_pos
      have hdiv : (2 * σ * t - t ^ 2) / Real.sqrt (2 * σ * t - t ^ 2) =
          Real.sqrt (2 * σ * t - t ^ 2) := by
        rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hg_pos.le]
      rw [hsqrt_u, show σ ^ 2 - (σ - t) ^ 2 = 2 * σ * t - t ^ 2 by ring]
      calc 2 * Real.sqrt (2 * σ * t - t ^ 2)
          = (Real.sqrt (2 * σ * t - t ^ 2) ^ 2 + (2 * σ * t - t ^ 2)) /
              Real.sqrt (2 * σ * t - t ^ 2) := by
            rw [Real.sq_sqrt hg_pos.le, ← two_mul, mul_div_assoc, hdiv]
        _ = _ := by field_simp [hσ.ne', hsqrt_pos.ne']; ring
  have hint : IntervalIntegrable
      (fun t ↦ 2 * Real.sqrt (σ ^ 2 - (σ - t) ^ 2)) volume 0 h :=
    Continuous.intervalIntegrable (by fun_prop) 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh0 hcont hderiv hint]
  have hF0 : F 0 = 0 := by simp [F, sphericalCapVol2D, hσ.ne']
  rw [hF0, sub_zero]

/-- Exact 3D spherical cap cross-sectional integral giving `sphericalCapVol3D σ h`. -/
theorem integral_cap_3d (σ h : ℝ) :
    ∫ t in (0 : ℝ)..h, Real.pi * (σ ^ 2 - (σ - t) ^ 2) = sphericalCapVol3D σ h := by
  let F : ℝ → ℝ := fun t ↦ sphericalCapVol3D σ t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt F (Real.pi * (σ ^ 2 - (σ - t) ^ 2)) t := by
    intro t _
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
      convert hasDerivAt_pow 3 t using 1
    convert (((h2.const_mul σ).sub (h3.div_const 3)).const_mul Real.pi) using 1
    · funext s; dsimp [F, sphericalCapVol3D]; ring
    · ring
  have hint : IntervalIntegrable (fun t ↦ Real.pi * (σ ^ 2 - (σ - t) ^ 2)) volume 0 h :=
    Continuous.intervalIntegrable (by fun_prop) 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = 0 := by simp [F, sphericalCapVol3D]
  rw [hF0, sub_zero]

/-- Exact 2D Euclidean half-space circular cap area theorem in `EuclideanSpace ℝ (Fin 2)`:
for a disk centered at `x` with radius `σ > 0` and a half-space `{y | R ≤ y 0}` intersecting
the disk (`x 0 - σ ≤ R ≤ x 0 + σ`), the Lebesgue area of the intersection equals
`sphericalCapVol2D σ (x 0 + σ - R)`. -/
theorem volume_closedBall_inter_halfspace_2d {x : EuclideanSpace ℝ (Fin 2)} {σ R : ℝ}
    (hσ : 0 < σ) (hlo : x 0 - σ ≤ R) (hhi : R ≤ x 0 + σ) :
    (volume (Metric.closedBall x σ ∩ {y : EuclideanSpace ℝ (Fin 2) | R ≤ y 0})).toReal =
      sphericalCapVol2D σ (x 0 + σ - R) := by
  let e1 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × (Fin 1 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
  let e3 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (e1.trans e2).trans ((MeasurableEquiv.refl ℝ).prodCongr e3)
  have hmp_prod : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr e3) volume volume := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (Fin 1 → ℝ),
      MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    exact (MeasurePreserving.id volume).prod
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving Φ volume volume :=
    hmp_prod.comp ((MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)))
  let T : Set (ℝ × ℝ) := {p | R ≤ p.1 ∧ (p.1 - x 0) ^ 2 + (p.2 - x 1) ^ 2 ≤ σ ^ 2}
  have hΦ_fst : ∀ y : EuclideanSpace ℝ (Fin 2), (Φ y).1 = y 0 := fun _ ↦ rfl
  have hΦ_snd : ∀ y : EuclideanSpace ℝ (Fin 2), (Φ y).2 = y 1 := fun _ ↦ rfl
  have hnorm_sq : ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hpre : Metric.closedBall x σ ∩ {y : EuclideanSpace ℝ (Fin 2) | R ≤ y 0} = Φ ⁻¹' T := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, Set.mem_ofPred_eq,
      Set.mem_preimage, T, hΦ_fst, hΦ_snd]
    exact ⟨fun ⟨hb, hy⟩ ↦ ⟨hy, (hnorm_sq y) ▸ pow_le_pow_left₀ (norm_nonneg _) hb 2⟩,
      fun ⟨hy, hsq⟩ ↦ ⟨le_of_sq_le_sq ((hnorm_sq y).symm ▸ hsq) hσ.le, hy⟩⟩
  have hT_meas : MeasurableSet T :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le (((continuous_fst.sub continuous_const).pow 2).add
        ((continuous_snd.sub continuous_const).pow 2)) continuous_const)
      |>.measurableSet
  rw [hpre, hmp.measure_preimage hT_meas.nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.prod_apply hT_meas]
  have hslice : ∀ z : ℝ,
      volume (Prod.mk z ⁻¹' T) =
        ENNReal.ofReal (Set.indicator (Set.Icc R (x 0 + σ))
          (fun z ↦ 2 * Real.sqrt (σ ^ 2 - (z - x 0) ^ 2)) z) := by
    intro z
    by_cases hz : z ∈ Set.Icc R (x 0 + σ)
    · have hrad_nonneg : 0 ≤ σ ^ 2 - (z - x 0) ^ 2 := by nlinarith [le_trans hlo hz.1, hz.2]
      let r : ℝ := Real.sqrt (σ ^ 2 - (z - x 0) ^ 2)
      have hset : Prod.mk z ⁻¹' T = Set.Icc (x 1 - r) (x 1 + r) := by
        ext w
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, Set.mem_Icc, hz.1, true_and]
        have hr_sq : r ^ 2 = σ ^ 2 - (z - x 0) ^ 2 := Real.sq_sqrt hrad_nonneg
        constructor
        · intro hw
          have hsq : |w - x 1| ≤ r :=
            abs_le_of_sq_le_sq (by rw [hr_sq]; linarith) (Real.sqrt_nonneg _)
          rw [abs_sub_le_iff] at hsq
          exact ⟨by linarith, by linarith⟩
        · intro hw
          have hsq : (w - x 1) ^ 2 ≤ r ^ 2 := by
            rw [← sq_abs (w - x 1)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) 2
          linarith
      rw [hset, Real.volume_Icc, Set.indicator_of_mem hz]
      congr 1; ring
    · have hempty : Prod.mk z ⁻¹' T = ∅ := by
        ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hzR
        have hz_gt : x 0 + σ < z := by by_contra hle; push Not at hle; exact hz ⟨hzR, hle⟩
        have hsq : σ ^ 2 < (z - x 0) ^ 2 := by nlinarith
        linarith [sq_nonneg (w - x 1)]
      rw [hempty, measure_empty, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  simp_rw [hslice]
  have hint_pos : ∀ z : ℝ, 0 ≤ Set.indicator (Set.Icc R (x 0 + σ))
      (fun z ↦ 2 * Real.sqrt (σ ^ 2 - (z - x 0) ^ 2)) z := by
    intro z
    by_cases hz : z ∈ Set.Icc R (x 0 + σ)
    · rw [Set.indicator_of_mem hz]; positivity
    · rw [Set.indicator_of_notMem hz]
  have hint_int : Integrable (Set.indicator (Set.Icc R (x 0 + σ))
      (fun z ↦ 2 * Real.sqrt (σ ^ 2 - (z - x 0) ^ 2))) volume :=
    ((by fun_prop : Continuous fun z : ℝ ↦ 2 * Real.sqrt (σ ^ 2 - (z - x 0) ^ 2)).continuousOn
      |>.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint_int (ae_of_all _ hint_pos),
    ENNReal.toReal_ofReal (integral_nonneg hint_pos),
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hhi]
  have hsub :
      ∫ z in R..(x 0 + σ), 2 * Real.sqrt (σ ^ 2 - (z - x 0) ^ 2) =
        ∫ t in (0 : ℝ)..(x 0 + σ - R), 2 * Real.sqrt (σ ^ 2 - (σ - t) ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun z ↦ 2 * Real.sqrt (σ ^ 2 - (z - x 0) ^ 2)) (x 0 + σ) (a := (0 : ℝ)) (b := x 0 + σ - R)
    simp only [sub_zero, sub_sub_cancel] at hcomp
    convert hcomp.symm using 2 with t; ring_nf
  rw [hsub, integral_cap_2d hσ (sub_nonneg.mpr hhi) (by linarith)]

/-- Effective bimolecular interface annihilation rate (`eq:annihRateBimoc`) for a 2D Euclidean
disk of radius `σ` centered at `x` intersecting a half-space reservoir `{y | R ≤ y 0}`. -/
theorem interfaceAnnihRate_closedBall_2d {x : EuclideanSpace ℝ (Fin 2)} {σ R cR lam0 : ℝ}
    (hσ : 0 < σ) (hlo : x 0 - σ ≤ R) (hhi : R ≤ x 0 + σ) :
    cR * lam0 * (volume (Metric.closedBall x σ ∩
        {y : EuclideanSpace ℝ (Fin 2) | R ≤ y 0})).toReal =
      interfaceAnnihRate cR lam0 (sphericalCapVol2D σ (x 0 + σ - R)) := by
  rw [volume_closedBall_inter_halfspace_2d hσ hlo hhi, interfaceAnnihRate_apply]

/-- Exact 3D Euclidean half-space spherical cap volume theorem in `EuclideanSpace ℝ (Fin 3)`:
for a ball centered at `x` with radius `σ > 0` and a half-space `{y | R ≤ y 0}` intersecting
the ball (`x 0 - σ ≤ R ≤ x 0 + σ`), the Lebesgue volume of the intersection equals
`sphericalCapVol3D σ (x 0 + σ - R)`. -/
theorem volume_closedBall_inter_halfspace_3d {x : EuclideanSpace ℝ (Fin 3)} {σ R : ℝ}
    (hσ : 0 < σ) (hlo : x 0 - σ ≤ R) (hhi : R ≤ x 0 + σ) :
    (volume (Metric.closedBall x σ ∩ {y : EuclideanSpace ℝ (Fin 3) | R ≤ y 0})).toReal =
      sphericalCapVol3D σ (x 0 + σ - R) := by
  let e1 : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let e3 : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
    (e1.trans e2).trans ((MeasurableEquiv.refl ℝ).prodCongr e3)
  have hmp_prod : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr e3) volume volume := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ (Fin 2 → ℝ),
      MeasureTheory.Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 2))]
    exact (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hmp : MeasurePreserving Φ volume volume :=
    hmp_prod.comp ((MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin 3 ↦ ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))
  let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j : Fin 2 ↦ x (Fin.succ j))
  let T : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    {p | R ≤ p.1 ∧ (p.1 - x 0) ^ 2 + ‖p.2 - x'‖ ^ 2 ≤ σ ^ 2}
  have hΦ_snd : ∀ (y : EuclideanSpace ℝ (Fin 3)) (j : Fin 2), (Φ y).2 j = y j.succ :=
    fun _ _ ↦ rfl
  have hx' : ∀ j : Fin 2, x' j = x j.succ := fun _ ↦ rfl
  have hnorm_sq : ∀ y : EuclideanSpace ℝ (Fin 3),
      ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + ‖(Φ y).2 - x'‖ ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hΦ_snd, hx']
    rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]; ring
  have hpre : Metric.closedBall x σ ∩ {y : EuclideanSpace ℝ (Fin 3) | R ≤ y 0} = Φ ⁻¹' T := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, Set.mem_ofPred_eq,
      Set.mem_preimage, T]
    change _ ∧ R ≤ y 0 ↔ R ≤ y 0 ∧ (y 0 - x 0) ^ 2 + ‖(Φ y).2 - x'‖ ^ 2 ≤ σ ^ 2
    exact ⟨fun ⟨hb, hy⟩ ↦ ⟨hy, (hnorm_sq y) ▸ pow_le_pow_left₀ (norm_nonneg _) hb 2⟩,
      fun ⟨hy, hsq⟩ ↦ ⟨le_of_sq_le_sq ((hnorm_sq y).symm ▸ hsq) hσ.le, hy⟩⟩
  have hT_meas : MeasurableSet T :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le (((continuous_fst.sub continuous_const).pow 2).add
        (((continuous_snd.sub continuous_const).norm).pow 2)) continuous_const)
      |>.measurableSet
  rw [hpre, hmp.measure_preimage hT_meas.nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 2)),
    MeasureTheory.Measure.prod_apply hT_meas]
  have hslice : ∀ z : ℝ,
      volume (Prod.mk z ⁻¹' T) =
        ENNReal.ofReal (Set.indicator (Set.Icc R (x 0 + σ))
          (fun z ↦ Real.pi * (σ ^ 2 - (z - x 0) ^ 2)) z) := by
    intro z
    by_cases hz : z ∈ Set.Icc R (x 0 + σ)
    · have hrad_nonneg : 0 ≤ σ ^ 2 - (z - x 0) ^ 2 := by nlinarith [le_trans hlo hz.1, hz.2]
      have hset : Prod.mk z ⁻¹' T =
          Metric.closedBall x' (Real.sqrt (σ ^ 2 - (z - x 0) ^ 2)) := by
        ext w
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, Metric.mem_closedBall, dist_eq_norm,
          hz.1, true_and]
        exact ⟨fun h ↦ Real.le_sqrt_of_sq_le (by linarith), fun h ↦ by
          have hw := pow_le_pow_left₀ (norm_nonneg _) h 2
          rw [Real.sq_sqrt hrad_nonneg] at hw; linarith⟩
      rw [hset, EuclideanSpace.volume_closedBall_fin_two, Set.indicator_of_mem hz,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hrad_nonneg,
        ← ENNReal.ofReal_mul hrad_nonneg]
      congr 1; ring
    · have hempty : Prod.mk z ⁻¹' T = ∅ := by
        ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hzR
        have hz_gt : x 0 + σ < z := by by_contra hle; push Not at hle; exact hz ⟨hzR, hle⟩
        have hsq : σ ^ 2 < (z - x 0) ^ 2 := by nlinarith
        linarith [sq_nonneg ‖w - x'‖]
      rw [hempty, measure_empty, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  simp_rw [hslice]
  have hint_pos : ∀ z : ℝ, 0 ≤ Set.indicator (Set.Icc R (x 0 + σ))
      (fun z ↦ Real.pi * (σ ^ 2 - (z - x 0) ^ 2)) z := by
    intro z
    by_cases hz : z ∈ Set.Icc R (x 0 + σ)
    · rw [Set.indicator_of_mem hz]; exact mul_nonneg Real.pi_pos.le (by nlinarith [hz.1, hz.2])
    · rw [Set.indicator_of_notMem hz]
  have hint_int : Integrable (Set.indicator (Set.Icc R (x 0 + σ))
      (fun z ↦ Real.pi * (σ ^ 2 - (z - x 0) ^ 2))) volume :=
    ((by fun_prop : Continuous fun z : ℝ ↦ Real.pi * (σ ^ 2 - (z - x 0) ^ 2)).continuousOn
      |>.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint_int (ae_of_all _ hint_pos),
    ENNReal.toReal_ofReal (integral_nonneg hint_pos),
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hhi]
  have hsub :
      ∫ z in R..(x 0 + σ), Real.pi * (σ ^ 2 - (z - x 0) ^ 2) =
        ∫ t in (0 : ℝ)..(x 0 + σ - R), Real.pi * (σ ^ 2 - (σ - t) ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun z ↦ Real.pi * (σ ^ 2 - (z - x 0) ^ 2)) (x 0 + σ) (a := (0 : ℝ)) (b := x 0 + σ - R)
    simp only [sub_zero, sub_sub_cancel] at hcomp
    convert hcomp.symm using 2 with t; ring_nf
  rw [hsub, integral_cap_3d]

/-- Effective bimolecular interface annihilation rate (`eq:annihRateBimoc`) for a 3D Euclidean
ball of radius `σ` centered at `x` intersecting a half-space reservoir `{y | R ≤ y 0}`. -/
theorem interfaceAnnihRate_closedBall_3d {x : EuclideanSpace ℝ (Fin 3)} {σ R cR lam0 : ℝ}
    (hσ : 0 < σ) (hlo : x 0 - σ ≤ R) (hhi : R ≤ x 0 + σ) :
    cR * lam0 * (volume (Metric.closedBall x σ ∩
        {y : EuclideanSpace ℝ (Fin 3) | R ≤ y 0})).toReal =
      interfaceAnnihRate cR lam0 (sphericalCapVol3D σ (x 0 + σ - R)) := by
  rw [volume_closedBall_inter_halfspace_3d hσ hlo hhi, interfaceAnnihRate_apply]

/-! ### 2. Spherical boundary shell volume and normalization -/

/-- Volume of the spherical boundary shell `{x ∈ ℝ³ | σ ≤ ‖x‖ ≤ σ + Δr}`. -/
noncomputable def shellVolume (σ Δr : ℝ) : ℝ :=
  (4 * Real.pi / 3) * ((σ + Δr) ^ 3 - σ ^ 3)

theorem shellVolume_def :
    shellVolume = fun σ Δr ↦ (4 * Real.pi / 3) * ((σ + Δr) ^ 3 - σ ^ 3) := by rfl

@[simp]
theorem shellVolume_apply (σ Δr : ℝ) :
    shellVolume σ Δr = (4 * Real.pi / 3) * ((σ + Δr) ^ 3 - σ ^ 3) := by rfl

/-- Discretized boundary-layer reaction rate supported on the spherical shell of inner radius
`σ` and thickness `Δr`, with total absorption parameter `κ`. -/
noncomputable def shellBoundaryRate (κ σ Δr : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if σ ≤ ‖x‖ ∧ ‖x‖ ≤ σ + Δr then κ / shellVolume σ Δr else 0

theorem shellBoundaryRate_def :
    shellBoundaryRate = fun κ σ Δr x ↦
      if σ ≤ ‖x‖ ∧ ‖x‖ ≤ σ + Δr then κ / shellVolume σ Δr else 0 := by rfl

@[simp]
theorem shellBoundaryRate_apply (κ σ Δr : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    shellBoundaryRate κ σ Δr x =
      if σ ≤ ‖x‖ ∧ ‖x‖ ≤ σ + Δr then κ / shellVolume σ Δr else 0 := by rfl

/-- The 3D Lebesgue volume of the spherical shell `{x | σ ≤ ‖x‖ ∧ ‖x‖ ≤ σ + Δr}` equals
`shellVolume σ Δr` for `0 ≤ σ` and `0 ≤ Δr`. -/
theorem volume_sphericalShell {σ Δr : ℝ} (hσ : 0 ≤ σ) (hΔr : 0 ≤ Δr) :
    (volume {x : EuclideanSpace ℝ (Fin 3) | σ ≤ ‖x‖ ∧ ‖x‖ ≤ σ + Δr}).toReal =
      shellVolume σ Δr := by
  have hset : {x : EuclideanSpace ℝ (Fin 3) | σ ≤ ‖x‖ ∧ ‖x‖ ≤ σ + Δr} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (σ + Δr) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) σ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right, not_lt]
    exact and_comm
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) σ ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (σ + Δr) := fun x hx ↦ by
    simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hx ⊢; linarith
  have hfin_ball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) σ) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hfin_closed : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (σ + Δr)) ≠ ⊤ := by
    rw [EuclideanSpace.volume_closedBall_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [hset, measure_sdiff hsub measurableSet_ball.nullMeasurableSet hfin_ball,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfin_closed,
    EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hσ,
    ENNReal.toReal_ofReal (by positivity), shellVolume_apply]
  ring

/-- Integrating `shellBoundaryRate κ σ Δr` over `ℝ³` yields `κ` for all `0 ≤ σ` and
`0 < Δr`. -/
theorem integral_shellBoundaryRate (κ : ℝ) {σ Δr : ℝ} (hσ : 0 ≤ σ) (hΔr : 0 < Δr) :
    ∫ x : EuclideanSpace ℝ (Fin 3), shellBoundaryRate κ σ Δr x = κ := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {x | σ ≤ ‖x‖ ∧ ‖x‖ ≤ σ + Δr}
  have hmeas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const) |>.measurableSet
  have hind : shellBoundaryRate κ σ Δr = Set.indicator S (fun _ ↦ κ / shellVolume σ Δr) := by
    ext x
    by_cases hx : x ∈ S
    · simp only [shellBoundaryRate_apply, Set.indicator_of_mem hx, S, Set.mem_ofPred_eq] at *
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hx h)
    · simp only [shellBoundaryRate_apply, Set.indicator_of_notMem hx, S, Set.mem_ofPred_eq] at *
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hx)
  have hvol_pos : 0 < shellVolume σ Δr := by
    rw [shellVolume_apply, show (σ + Δr) ^ 3 - σ ^ 3 =
      Δr * (3 * σ ^ 2 + 3 * σ * Δr + Δr ^ 2) by ring]
    positivity
  rw [hind, integral_indicator hmeas, setIntegral_const, smul_eq_mul, measureReal_def,
    volume_sphericalShell hσ hΔr.le, mul_div_cancel₀ _ hvol_pos.ne']

/-- First-order asymptotic behavior of the spherical shell volume as the shell thickness
`Δr → 0⁺`: `shellVolume σ Δr / Δr → 4 * π * σ ^ 2`. -/
theorem tendsto_shellVolume_div (σ : ℝ) :
    Filter.Tendsto (fun Δr ↦ shellVolume σ Δr / Δr)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * σ ^ 2)) := by
  have hev : (fun Δr ↦ shellVolume σ Δr / Δr) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun Δr ↦ (4 * Real.pi / 3) * (3 * σ ^ 2 + 3 * σ * Δr + Δr ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with Δr hΔr
    rw [shellVolume_apply]; field_simp [(ne_of_gt hΔr)]; ring
  have ht : Filter.Tendsto (fun Δr : ℝ ↦ (4 * Real.pi / 3) * (3 * σ ^ 2 + 3 * σ * Δr + Δr ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * σ ^ 2)) := by
    have ht0 := ((by fun_prop : Continuous fun Δr : ℝ ↦
        (4 * Real.pi / 3) * (3 * σ ^ 2 + 3 * σ * Δr + Δr ^ 2)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    convert ht0 using 2; ring
  exact ht.congr' hev.symm

/-! ### 3. Doi volume-reactivity integral matching -/

/-- Integrating the Doi volume-reactivity kernel `doiRate lam0 σ x₀` over all `y` in
`EuclideanSpace ℝ (Fin (d + 1))` equals the macroscopic Doi rate `doiMacroRate (d + 1) lam0 σ`. -/
theorem integral_doiRate_eq_doiMacroRate {d : ℕ} (lam0 σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ y, doiRate lam0 σ x₀ y = doiMacroRate (d + 1) lam0 σ := by
  let S : Set (EuclideanSpace ℝ (Fin (d + 1))) := Metric.closedBall x₀ σ
  have hind : doiRate lam0 σ x₀ = S.indicator (fun _ ↦ lam0) := by
    ext y
    by_cases h : dist x₀ y ≤ σ <;>
      simp [doiRate_apply, S, Metric.mem_closedBall, dist_comm, h]
  rw [hind, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
    Measure.real_def, MeasureTheory.Measure.addHaar_closedBall_center volume x₀ σ,
    doiMacroRate_apply, mul_comm]

/-- Integral matching for the Doi volume-reactivity model (`eq:DoiRate`): choosing the macroscopic
rate `κ = (∫ y, lam x₀ y) / V_σ` matches `∫ y, doiRate κ σ x₀ y` to `∫ y, lam x₀ y` and makes the
residual difference integrate to `0`. -/
theorem integral_doiRate_eq_of_macroAvg {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x₀ : EuclideanSpace ℝ (Fin (d + 1)))
    {lam : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hint : Integrable (lam x₀) volume) :
    let κ := (∫ y, lam x₀ y) /
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) σ)).toReal
    (∫ y, doiRate κ σ x₀ y = ∫ y, lam x₀ y) ∧
      (∫ y, (lam x₀ y - doiRate κ σ x₀ y) = 0) := by
  intro κ
  have hvol_pos : 0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) σ)).toReal :=
    ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin (d + 1))) hσ).ne'
      (MeasureTheory.measure_closedBall_lt_top).ne
  have heq : ∫ y, doiRate κ σ x₀ y = ∫ y, lam x₀ y := by
    rw [integral_doiRate_eq_doiMacroRate, doiMacroRate_apply]
    exact div_mul_cancel₀ _ hvol_pos.ne'
  have hdoi_int : Integrable (doiRate κ σ x₀) volume := by
    have hind : doiRate κ σ x₀ = (Metric.closedBall x₀ σ).indicator (fun _ ↦ κ) := by
      ext y; by_cases h : dist x₀ y ≤ σ <;>
        simp [doiRate_apply, Metric.mem_closedBall, dist_comm, h]
    rw [hind, integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (hs := MeasureTheory.measure_closedBall_lt_top.ne)
  refine ⟨heq, ?_⟩
  rw [integral_sub hint hdoi_int, heq, sub_self]

/-! ### 4. Spatially varying reservoir cell-average interface bound -/

/-- Effective first-order interface rate induced by a spatially varying reservoir concentration
`cR : X → ℝ` over reservoir region `Rset` (`eq:ratefuncAtInterface2`). -/
noncomputable def spatialInterfaceRate {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Rset : Set X) (cR : X → ℝ) (lamB : X → X → ℝ) (x : X) : ℝ :=
  ∫ y in Rset, cR y * lamB x y ∂μ

theorem spatialInterfaceRate_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Rset : Set X) (cR : X → ℝ) (lamB : X → X → ℝ) :
    spatialInterfaceRate μ Rset cR lamB = fun x ↦ ∫ y in Rset, cR y * lamB x y ∂μ := by rfl

@[simp]
theorem spatialInterfaceRate_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Rset : Set X) (cR : X → ℝ) (lamB : X → X → ℝ) (x : X) :
    spatialInterfaceRate μ Rset cR lamB x = ∫ y in Rset, cR y * lamB x y ∂μ := by rfl

private lemma ae_restrict_le_of_forall_mem {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Rset : Set X} {f g : X → ℝ} (hf : AEStronglyMeasurable f (μ.restrict Rset))
    (hg : AEStronglyMeasurable g (μ.restrict Rset)) (hle : ∀ y ∈ Rset, f y ≤ g y) :
    f ≤ᵐ[μ.restrict Rset] g := by
  obtain ⟨S₁, hS₁_sub, hS₁_meas, hS₁_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  obtain ⟨S₂, hS₂_sub, hS₂_meas, hS₂_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hg.ae_eq_mk)
  have hp_meas : MeasurableSet {y | y ∈ S₁ ∨ y ∈ S₂ ∨ hf.mk f y ≤ hg.mk g y} :=
    hS₁_meas.union (hS₂_meas.union (measurableSet_le hf.measurable_mk hg.measurable_mk))
  have hae : ∀ᵐ y ∂(μ.restrict Rset), y ∈ S₁ ∨ y ∈ S₂ ∨ hf.mk f y ≤ hg.mk g y := by
    rw [ae_restrict_iff hp_meas]
    refine .of_forall fun y hy ↦ ?_
    by_cases h1 : y ∈ S₁
    · exact Or.inl h1
    · by_cases h2 : y ∈ S₂
      · exact Or.inr (Or.inl h2)
      · have heq1 : hf.mk f y = f y := by
          by_contra hne; exact h1 (hS₁_sub (fun h ↦ hne h.symm))
        have heq2 : hg.mk g y = g y := by
          by_contra hne; exact h2 (hS₂_sub (fun h ↦ hne h.symm))
        exact Or.inr (Or.inr (heq1 ▸ heq2 ▸ hle y hy))
  have hn1_ae : ∀ᵐ y ∂(μ.restrict Rset), y ∉ S₁ := ae_iff.mpr (by simpa using hS₁_null)
  have hn2_ae : ∀ᵐ y ∂(μ.restrict Rset), y ∉ S₂ := ae_iff.mpr (by simpa using hS₂_null)
  filter_upwards [hae, hn1_ae, hn2_ae, hf.ae_eq_mk, hg.ae_eq_mk] with y hy hn1 hn2 hfeq hgeq
  rcases hy with h1 | h2 | hfg
  · exact absurd h1 hn1
  · exact absurd h2 hn2
  · rw [hfeq, hgeq]; exact hfg

/-- Cell-average approximation error bound (`eq:ratefuncAtInterface2`): replacing a spatially
varying concentration `cR` by a constant cell average `cR_avg` with oscillation bound `ω` over
the active support `{y ∈ Rset | lamB x y ≠ 0}` incurs error at most
`ω * ∫ y in Rset, lamB x y ∂μ`. -/
theorem spatialInterfaceRate_sub_const_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Rset : Set X) (cR : X → ℝ) (lamB : X → X → ℝ) (x : X) (cR_avg ω : ℝ)
    (h_lam_int : IntegrableOn (lamB x) Rset μ)
    (h_prod_int : IntegrableOn (fun y ↦ cR y * lamB x y) Rset μ)
    (h_nonneg : ∀ y ∈ Rset, 0 ≤ lamB x y)
    (h_osc : ∀ y ∈ Rset, lamB x y ≠ 0 → |cR y - cR_avg| ≤ ω) :
    |spatialInterfaceRate μ Rset cR lamB x - interfaceRate μ Rset cR_avg lamB x| ≤
      ω * ∫ y in Rset, lamB x y ∂μ := by
  have h_avg_int : IntegrableOn (fun y ↦ cR_avg * lamB x y) Rset μ := h_lam_int.const_mul cR_avg
  have h_diff_int : IntegrableOn (fun y ↦ cR y * lamB x y - cR_avg * lamB x y) Rset μ :=
    h_prod_int.sub h_avg_int
  have h_eq : spatialInterfaceRate μ Rset cR lamB x - interfaceRate μ Rset cR_avg lamB x =
      ∫ y in Rset, (cR y * lamB x y - cR_avg * lamB x y) ∂μ := by
    rw [spatialInterfaceRate_apply, interfaceRate_apply, ← integral_const_mul,
      ← integral_sub h_prod_int h_avg_int]
  have h_pt : ∀ y ∈ Rset, ‖cR y * lamB x y - cR_avg * lamB x y‖ ≤ ω * lamB x y := by
    intro y hy
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h_nonneg y hy)]
    by_cases h0 : lamB x y = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (h_osc y hy h0) (h_nonneg y hy)
  have hae : (fun y ↦ ‖cR y * lamB x y - cR_avg * lamB x y‖) ≤ᵐ[μ.restrict Rset]
      (fun y ↦ ω * lamB x y) :=
    ae_restrict_le_of_forall_mem h_diff_int.norm.aestronglyMeasurable
      (h_lam_int.const_mul ω).aestronglyMeasurable h_pt
  rw [h_eq, ← Real.norm_eq_abs]
  calc ‖∫ y in Rset, (cR y * lamB x y - cR_avg * lamB x y) ∂μ‖
      ≤ ∫ y in Rset, ‖cR y * lamB x y - cR_avg * lamB x y‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Rset, ω * lamB x y ∂μ :=
        integral_mono_ae h_diff_int.norm (h_lam_int.const_mul ω) hae
    _ = ω * ∫ y in Rset, lamB x y ∂μ := integral_const_mul ω _

end Papers.arxiv_2404_07119
