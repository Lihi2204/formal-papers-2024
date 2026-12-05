module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Noemi Naujoks, and Otmar
Scherzer, "Diffraction Tomography for a Generalized Incident Field", arXiv:2403.16835 (v1),
https://arxiv.org/abs/2403.16835. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_16835/README.md.
-/

public import PaperLib.Analysis.PlanarElasticScattering.KupradzeTensor
public import PaperLib.Analysis.PlanarElasticScattering.RellichLemma.Scalar
public import PaperLib.Analysis.RadonTransform.RealPlanar
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.Helmholtz
import PaperLib.Analysis.PlanarElasticScattering.HerglotzWave
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Forward Model, Generalized Incident Fields, Born Wave, and Angular Fourier Transforms

Formalizes Sections 2.1–2.5 of Kirisits, Naujoks, and Scherzer,
*Diffraction Tomography for a Generalized Incident Field* (`arXiv:2403.16835v1`):

* Planar coordinates `planarPt`, canonical unit circle `UnitCircle2D`, arc-length measure
  `sphereArcMeasure` with total mass $2\pi$, and polar parametrization `unitCircleParam`.
* Wave number `waveNumber`, compactly supported scattering potential `scatteringPotential`, and the
  characteristic disk phantom `diskSample`.
* Monochromatic plane-wave illumination `planeWaveIncident`, generalized angular-spectrum incident
  fields `generalizedIncident`, satisfaction of the planar Helmholtz equation, and the downward
  Gaussian beam profile `gaussianBeamProfile`.
* Total and scattered field equivalence, Sommerfeld radiation uniqueness (`SatisfiesSommerfeld`,
  `eq_of_born_pde_of_sommerfeld`), outgoing 2D Green function `outgoingGreen`, Born scattered wave
  `bornScatteredWave`, measurement-line trace `measurementTrace`, and smoothness,
  $(1 + |r_1|)^{-1/2}$ decay, and temperate-distribution embedding on $\{r_2 = r_M\}$ for
  $r_M > r_s$.
* Angular-frequency Fourier transforms `angularFourier1D`, `angularFourier2D`, Schwartz continuous
  linear operator `angularFourierSchwartz1D`, and tempered-distribution transform
  `angularFourierTempered1D`.

## Main declarations

* `Papers.arxiv_2403_16835.planarPt`, `Papers.arxiv_2403_16835.UnitCircle2D`,
  `Papers.arxiv_2403_16835.sphereArcMeasure`, `Papers.arxiv_2403_16835.unitCircleParam`,
  `Papers.arxiv_2403_16835.integral_sphereArcMeasure_eq_intervalIntegral`
* `Papers.arxiv_2403_16835.waveNumber`, `Papers.arxiv_2403_16835.scatteringPotential`,
  `Papers.arxiv_2403_16835.support_scatteringPotential_subset`,
  `Papers.arxiv_2403_16835.diskSample`
* `Papers.arxiv_2403_16835.planeWaveIncident`, `Papers.arxiv_2403_16835.generalizedIncident`,
  `Papers.arxiv_2403_16835.helmholtz_planeWaveIncident`,
  `Papers.arxiv_2403_16835.helmholtz_generalizedIncident`,
  `Papers.arxiv_2403_16835.gaussianBeamProfile`
* `Papers.arxiv_2403_16835.totalField`, `Papers.arxiv_2403_16835.SatisfiesSommerfeld`,
  `Papers.arxiv_2403_16835.eq_of_born_pde_of_sommerfeld`,
  `Papers.arxiv_2403_16835.outgoingGreen`, `Papers.arxiv_2403_16835.bornScatteredWave`,
  `Papers.arxiv_2403_16835.planeWaveBornScattered`, `Papers.arxiv_2403_16835.measurementTrace`,
  `Papers.arxiv_2403_16835.hasTemperateGrowth_measurementTrace_bornScatteredWave`
* `Papers.arxiv_2403_16835.angularFourier1D`, `Papers.arxiv_2403_16835.angularFourier2D`,
  `Papers.arxiv_2403_16835.angularFourierSchwartz1D`,
  `Papers.arxiv_2403_16835.angularFourierTempered1D`

## Source correspondence

* `arXiv:2403.16835v1`, Section 2:
  * `\eqref{eq: scattering_pot}` (`forward_model.tex:10-17`): `waveNumber`, `scatteringPotential`,
    `support_scatteringPotential_subset`, `ball_zero_subset_Ioo_prod`.
  * `\eqref{eqn: Helmholtz}`, `\eqref{eq:plw}`, `\eqref{eqn: Inc}` (`forward_model.tex:23-35`):
    `planeWaveIncident`, `helmholtz_planeWaveIncident`, `generalizedIncident`,
    `contDiff_generalizedIncident`, `helmholtz_generalizedIncident`.
  * `\label{ex:gaussbeam}`, `\eqref{eq:gaussian_a}` (`forward_model.tex:39-49`):
    `gaussianBeamProfile`, `memLp_gaussianBeamProfile`, `integral_norm_sq_gaussianBeamProfile_pos`,
    `helmholtz_generalizedIncident_gaussianBeamProfile`.
  * `\eqref{eq:Huygen}`, `\eqref{eqn: Total}`, `\eqref{eqn: Scattered}`, `\eqref{eqn: Born}`,
    `\eqref{eqn: u}` (`forward_model.tex:63-91, 159`): `totalField`,
    `reducedWave_totalField_iff_scatteredWave`, `SatisfiesSommerfeld`,
    `eq_of_born_pde_of_sommerfeld`, `outgoingGreen`, `bornScatteredWave`, `planeWaveBornScattered`,
    `measurementTrace`, `contDiff_measurementTrace_bornScatteredWave`,
    `exists_norm_measurementTrace_bornScatteredWave_le_rpow`,
    `hasTemperateGrowth_measurementTrace_bornScatteredWave`.
  * `\eqref{eq:discsample}` (`forward_model.tex:101-104`): `diskSample`, `memLp_diskSample`,
    `diskSample_eq_zero_of_notMem_ball`.
  * Angular Fourier convention and distributional transform (`forward_model.tex:120-123, 156`):
    `angularFourier1D`, `angularFourier2D`, `angularFourierSchwartz1D`, `angularFourierTempered1D`.
  * `\eqref{eq:param}` (`forward_model.tex:212-214`): `unitCircleParam`,
    `integral_sphereArcMeasure_eq_intervalIntegral`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2403_16835

open Asymptotics Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal FourierTransform Real RealInnerProductSpace SchwartzMap

/-! ### 1. Planar and Unit-Circle Geometry -/

section PlanarGeometry

/-- Planar point `(r₁, r₂) ∈ ℝ²` realized in `EuclideanSpace ℝ (Fin 2)`. -/
def planarPt (r₁ r₂ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r₁, r₂]
lemma planarPt_def (r₁ r₂ : ℝ) : planarPt r₁ r₂ = WithLp.toLp 2 ![r₁, r₂] := by rfl
@[simp, grind =] theorem planarPt_zero_apply (r₁ r₂ : ℝ) : planarPt r₁ r₂ 0 = r₁ := by rfl
@[simp, grind =] theorem planarPt_one_apply (r₁ r₂ : ℝ) : planarPt r₁ r₂ 1 = r₂ := by rfl

/-- Coordinate extensionality for `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanFinTwo_ext {x y : EuclideanSpace ℝ (Fin 2)} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i
  · exact h₀
  · exact h₁

/-- Coordinate reconstruction `planarPt (r 0) (r 1) = r` on `ℝ²`. -/
@[simp, grind =] theorem eta_planarPt (r : EuclideanSpace ℝ (Fin 2)) : planarPt (r 0) (r 1) = r :=
  euclideanFinTwo_ext (planarPt_zero_apply _ _) (planarPt_one_apply _ _)
@[simp, grind =] theorem planarPt_zero_zero : planarPt 0 0 = 0 :=
  euclideanFinTwo_ext (planarPt_zero_apply _ _) (planarPt_one_apply _ _)

/-- Coordinatewise addition for `planarPt`. -/
theorem planarPt_add (a₁ a₂ b₁ b₂ : ℝ) :
    planarPt (a₁ + b₁) (a₂ + b₂) = planarPt a₁ a₂ + planarPt b₁ b₂ :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Coordinatewise subtraction for `planarPt`. -/
theorem planarPt_sub (a₁ a₂ b₁ b₂ : ℝ) :
    planarPt (a₁ - b₁) (a₂ - b₂) = planarPt a₁ a₂ - planarPt b₁ b₂ :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Coordinatewise negation for `planarPt`. -/
theorem planarPt_neg (r₁ r₂ : ℝ) : planarPt (-r₁) (-r₂) = -planarPt r₁ r₂ :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Scalar multiplication for `planarPt`. -/
theorem planarPt_smul (c r₁ r₂ : ℝ) : planarPt (c * r₁) (c * r₂) = c • planarPt r₁ r₂ :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Euclidean inner product of two planar points `planarPt a₁ a₂` and `planarPt b₁ b₂`. -/
theorem inner_planarPt (a₁ a₂ b₁ b₂ : ℝ) :
    ⟪planarPt a₁ a₂, planarPt b₁ b₂⟫_ℝ = a₁ * b₁ + a₂ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Squared Euclidean norm `‖planarPt r₁ r₂‖² = r₁² + r₂²`. -/
theorem norm_sq_planarPt (r₁ r₂ : ℝ) : ‖planarPt r₁ r₂‖ ^ 2 = r₁ ^ 2 + r₂ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean norm `‖planarPt r₁ r₂‖ = √(r₁² + r₂²)`. -/
theorem norm_planarPt (r₁ r₂ : ℝ) : ‖planarPt r₁ r₂‖ = Real.sqrt (r₁ ^ 2 + r₂ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planarPt]

private lemma abs_coord_le_norm (r : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |r i| ≤ ‖r‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le r i

/-- Smoothness of `(r₁, r₂) ↦ planarPt r₁ r₂`. -/
theorem contDiff_planarPt {n : ℕ∞ω} : ContDiff ℝ n (fun p : ℝ × ℝ ↦ planarPt p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ planarPt p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • planarPt 1 0 + p.2 • planarPt 0 1 := by ext p i; fin_cases i <;> simp
  rw [heq]; exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

/-- Smoothness of `r₁ ↦ planarPt r₁ r₂` for fixed `r₂`. -/
theorem contDiff_planarPt_left {n : ℕ∞ω} (r₂ : ℝ) : ContDiff ℝ n (fun r₁ : ℝ ↦ planarPt r₁ r₂) :=
  contDiff_planarPt.comp (contDiff_id.prodMk contDiff_const)

/-- Smoothness of `r₂ ↦ planarPt r₁ r₂` for fixed `r₁`. -/
theorem contDiff_planarPt_right {n : ℕ∞ω} (r₁ : ℝ) : ContDiff ℝ n (fun r₂ : ℝ ↦ planarPt r₁ r₂) :=
  contDiff_planarPt.comp (contDiff_const.prodMk contDiff_id)

/-- Continuity of `(r₁, r₂) ↦ planarPt r₁ r₂`. -/
theorem continuous_planarPt : Continuous (fun p : ℝ × ℝ ↦ planarPt p.1 p.2) :=
  (contDiff_planarPt (n := 1)).continuous

/-- The planar unit circle `𝕊¹ = {s ∈ ℝ² : ‖s‖ = 1}`. -/
abbrev UnitCircle2D : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Unit Euclidean norm of the ambient vector of `s ∈ 𝕊¹`. -/
theorem norm_coe_unitCircle2D (s : UnitCircle2D) : ‖(s : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp

/-- Coordinate identity `s₁² + s₂² = 1` for `s ∈ 𝕊¹`. -/
theorem coord_sq_sum_unitCircle2D (s : UnitCircle2D) : s.1 0 ^ 2 + s.1 1 ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (norm_coe_unitCircle2D s)
  rw [← eta_planarPt s.1, norm_sq_planarPt] at h; simpa using h

/-- Coordinate bound `|s_i| ≤ 1` for `s ∈ 𝕊¹`. -/
theorem abs_coord_unitCircle2D_le_one (s : UnitCircle2D) (i : Fin 2) : |s.1 i| ≤ 1 :=
  (abs_coord_le_norm s.1 i).trans_eq (norm_coe_unitCircle2D s)

/-- Standard arc-length surface measure `ds` on `𝕊¹ ⊂ ℝ²`. -/
def sphereArcMeasure : Measure UnitCircle2D :=
  Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))
lemma sphereArcMeasure_def :
    sphereArcMeasure = Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by rfl

@[simp, grind =] theorem sphereArcMeasure_univ :
    sphereArcMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [sphereArcMeasure_def, MeasureTheory.toSphere_volume_two_univ]

@[simp, grind =]
theorem sphereArcMeasure_real_univ : sphereArcMeasure.real Set.univ = 2 * Real.pi := by
  rw [sphereArcMeasure_def, MeasureTheory.toSphere_volume_two_real_univ]

/-- The arc-length measure on `𝕊¹` is finite with total mass `2π`. -/
instance instIsFiniteMeasureSphereArcMeasure : IsFiniteMeasure sphereArcMeasure :=
  ⟨by rw [sphereArcMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Polar angle parametrization `φ ↦ (cos φ, sin φ) ∈ 𝕊¹`. -/
def unitCircleParam (φ : ℝ) : UnitCircle2D := MeasureTheory.unitCircleMap φ
lemma unitCircleParam_def (φ : ℝ) : unitCircleParam φ = MeasureTheory.unitCircleMap φ := by rfl

/-- Ambient vector formula `(unitCircleParam φ : ℝ²) = (cos φ, sin φ)`. -/
theorem coe_unitCircleParam (φ : ℝ) :
    (unitCircleParam φ : EuclideanSpace ℝ (Fin 2)) = planarPt (Real.cos φ) (Real.sin φ) := by
  rw [unitCircleParam_def]
  exact euclideanFinTwo_ext (MeasureTheory.unitCircleMap_ofLp_zero φ)
    (MeasureTheory.unitCircleMap_ofLp_one φ)

@[simp, grind =] theorem unitCircleParam_zero_apply (φ : ℝ) :
    (unitCircleParam φ).1 0 = Real.cos φ := by
  rw [unitCircleParam_def]; exact MeasureTheory.unitCircleMap_ofLp_zero φ

@[simp, grind =] theorem unitCircleParam_one_apply (φ : ℝ) :
    (unitCircleParam φ).1 1 = Real.sin φ := by
  rw [unitCircleParam_def]; exact MeasureTheory.unitCircleMap_ofLp_one φ

/-- Continuity of `unitCircleParam : ℝ → 𝕊¹`. -/
theorem continuous_unitCircleParam : Continuous unitCircleParam := by
  rw [funext unitCircleParam_def]; exact MeasureTheory.continuous_unitCircleMap

/-- Periodicity of `unitCircleParam` with period `2π`. -/
theorem unitCircleParam_periodic : Function.Periodic unitCircleParam (2 * Real.pi) := fun φ ↦ by
  simp only [unitCircleParam_def, MeasureTheory.unitCircleMap_add_two_pi]

@[simp, grind =] theorem unitCircleParam_add_two_pi (φ : ℝ) :
    unitCircleParam (φ + 2 * Real.pi) = unitCircleParam φ := unitCircleParam_periodic φ

/-- Bochner integration against `sphereArcMeasure` on `𝕊¹` equals the interval integral over
`(-π, π)` along `unitCircleParam`. -/
theorem integral_sphereArcMeasure_eq_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : UnitCircle2D → E) :
    (∫ s : UnitCircle2D, f s ∂sphereArcMeasure) =
      ∫ φ in (-Real.pi)..Real.pi, f (unitCircleParam φ) := by
  rw [sphereArcMeasure_def, MeasureTheory.integral_toSphere_two_eq_intervalIntegral]
  have hper : Function.Periodic (fun φ : ℝ ↦ f (unitCircleParam φ)) (2 * Real.pi) :=
    fun φ ↦ congrArg f (unitCircleParam_add_two_pi φ)
  simpa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring, unitCircleParam_def] using
    hper.intervalIntegral_add_eq 0 (-Real.pi)

end PlanarGeometry

/-! ### 2. Scattering Potential, Wave Number, and Disk Phantom -/

section ScatteringPotential

/-- Wave number `k₀ = 2π / λ` associated with wavelength `λ`. -/
def waveNumber (lam : ℝ) : ℝ := 2 * Real.pi / lam
lemma waveNumber_def (lam : ℝ) : waveNumber lam = 2 * Real.pi / lam := by rfl

/-- Positivity of `waveNumber lam` for positive wavelength `0 < lam`. -/
theorem waveNumber_pos {lam : ℝ} (hlam : 0 < lam) : 0 < waveNumber lam := by
  rw [waveNumber_def]; exact div_pos Real.two_pi_pos hlam

@[simp, grind =]
theorem waveNumber_one : waveNumber 1 = 2 * Real.pi := by rw [waveNumber_def, div_one]

/-- Scattering potential `f(r) = k₀² (n(r)² - 1)` associated with wave number `k₀` and refractive
index `n : ℝ² → ℂ`. -/
def scatteringPotential (k₀ : ℝ) (n : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ := (k₀ : ℂ) ^ 2 * (n r ^ 2 - 1)
lemma scatteringPotential_def (k₀ : ℝ) (n : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    scatteringPotential k₀ n r = (k₀ : ℂ) ^ 2 * (n r ^ 2 - 1) := by rfl

@[simp, grind =] theorem scatteringPotential_zero_waveNumber (n : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : scatteringPotential 0 n r = 0 := by
  simp [scatteringPotential_def]

@[simp, grind =] theorem scatteringPotential_const_one (k₀ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    scatteringPotential k₀ 1 r = 0 := by simp [scatteringPotential_def]

/-- Pointwise vanishing of `scatteringPotential k₀ n` wherever `n r = 1`. -/
theorem scatteringPotential_eq_zero_of_eq_one {k₀ : ℝ} {n : EuclideanSpace ℝ (Fin 2) → ℂ}
    {r : EuclideanSpace ℝ (Fin 2)} (hn : n r = 1) : scatteringPotential k₀ n r = 0 := by
  simp [scatteringPotential_def, hn]

/-- If the refractive index equals `1` outside the open disk `B_{r_s}(0)`, then the support of the
scattering potential is contained in `B_{r_s}(0)`. -/
theorem support_scatteringPotential_subset {k₀ r_s : ℝ} {n : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hn : ∀ r ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s, n r = 1) :
    Function.support (scatteringPotential k₀ n) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s := by
  intro r hr; by_contra hnot; exact hr (scatteringPotential_eq_zero_of_eq_one (hn r hnot))

/-- Every open disk `B_{r_s}(0) ⊂ ℝ²` is contained in the open square `(-r_s, r_s)²`. -/
theorem ball_zero_subset_Ioo_prod (r_s : ℝ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s ⊆
      {r | r 0 ∈ Set.Ioo (-r_s) r_s ∧ r 1 ∈ Set.Ioo (-r_s) r_s} := by
  intro r hr; rw [Metric.mem_ball, dist_zero_right] at hr
  exact ⟨abs_lt.mp ((abs_coord_le_norm r 0).trans_lt hr),
    abs_lt.mp ((abs_coord_le_norm r 1).trans_lt hr)⟩

/-- Characteristic disk phantom `f_d = 1_{B_d(0)}` of radius `d` on `ℝ²`. -/
def diskSample (d : ℝ) : EuclideanSpace ℝ (Fin 2) → ℂ :=
  Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) d) 1
lemma diskSample_def (d : ℝ) :
    diskSample d = Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) d) 1 := by rfl

@[simp, grind =] theorem diskSample_apply_of_mem {d : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) d) : diskSample d r = 1 := by
  rw [diskSample_def]; exact Set.indicator_of_mem hr 1

@[simp, grind =] theorem diskSample_apply_of_notMem {d : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) d) : diskSample d r = 0 := by
  rw [diskSample_def]; exact Set.indicator_of_notMem hr 1

@[simp, grind =] theorem support_diskSample (d : ℝ) :
    Function.support (diskSample d) = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) d := by
  ext r; by_cases hr : r ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) d <;> simp [hr]

/-- The characteristic disk phantom `diskSample d` belongs to `L^p(ℝ²)` for every `p`, and in
particular to `L²(ℝ²)`. -/
theorem memLp_diskSample (d : ℝ) (p : ℝ≥0∞) : MemLp (diskSample d) p volume := by
  rw [diskSample_def]
  exact memLp_indicator_const p measurableSet_ball.nullMeasurableSet (1 : ℂ)
    (Or.inr measure_ball_lt_top.ne)

/-- Square-integrability `diskSample d ∈ L²(ℝ²)`. -/
theorem memLp_two_diskSample (d : ℝ) : MemLp (diskSample d) 2 volume := memLp_diskSample d 2

/-- When `d ≤ r_s`, `diskSample d` vanishes everywhere outside `B_{r_s}(0)`. -/
theorem diskSample_eq_zero_of_notMem_ball {d r_s : ℝ} (hd : d ≤ r_s)
    {r : EuclideanSpace ℝ (Fin 2)} (hr : r ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s) :
    diskSample d r = 0 :=
  diskSample_apply_of_notMem fun h ↦ hr (Metric.ball_subset_ball hd h)

/-- Almost-everywhere vanishing of `diskSample d` outside `B_{r_s}(0)` when `d ≤ r_s`. -/
theorem ae_diskSample_eq_zero_outside_ball {d r_s : ℝ} (hd : d ≤ r_s) :
    ∀ᵐ r ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → diskSample d r = 0 :=
  Filter.Eventually.of_forall fun _ hr ↦ diskSample_eq_zero_of_notMem_ball hd hr

end ScatteringPotential

/-! ### 3. Incident Fields, Helmholtz PDE, and Gaussian Beam Profile -/

section IncidentFields

/-- Monochromatic plane wave `u^inc_{s₀}(r) = exp(i k₀ ⟨r, s₀⟩)` propagating in direction
`s₀ ∈ 𝕊¹`. -/
def planeWaveIncident (k₀ : ℝ) (s₀ : UnitCircle2D) (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (k₀ : ℂ) * (⟪r, s₀.1⟫_ℝ : ℂ))
lemma planeWaveIncident_def (k₀ : ℝ) (s₀ : UnitCircle2D) (r : EuclideanSpace ℝ (Fin 2)) :
    planeWaveIncident k₀ s₀ r = Complex.exp (Complex.I * (k₀ : ℂ) * (⟪r, s₀.1⟫_ℝ : ℂ)) := by rfl

@[simp, grind =] theorem planeWaveIncident_zero_right (k₀ : ℝ) (s₀ : UnitCircle2D) :
    planeWaveIncident k₀ s₀ 0 = 1 := by simp [planeWaveIncident_def]
@[simp, grind =] theorem planeWaveIncident_zero_waveNumber (s₀ : UnitCircle2D)
    (r : EuclideanSpace ℝ (Fin 2)) : planeWaveIncident 0 s₀ r = 1 := by simp [planeWaveIncident_def]

/-- Pointwise unit modulus `‖u^inc_{s₀}(r)‖ = 1` of a monochromatic plane wave. -/
@[simp, grind =]
theorem norm_planeWaveIncident (k₀ : ℝ) (s₀ : UnitCircle2D) (r : EuclideanSpace ℝ (Fin 2)) :
    ‖planeWaveIncident k₀ s₀ r‖ = 1 := by
  rw [planeWaveIncident_def, show Complex.I * (k₀ : ℂ) * (⟪r, s₀.1⟫_ℝ : ℂ) =
      ((k₀ * ⟪r, s₀.1⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Every monochromatic plane wave `planeWaveIncident k₀ s₀` is `C^∞` on `ℝ²`. -/
theorem contDiff_planeWaveIncident {n : ℕ∞ω} (k₀ : ℝ) (s₀ : UnitCircle2D) :
    ContDiff ℝ n (planeWaveIncident k₀ s₀) := by
  have heq : planeWaveIncident k₀ s₀ = fun r : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((Complex.I * (k₀ : ℂ)) * Complex.ofRealCLM ⟪r, s₀.1⟫_ℝ) := by
    ext r; simp [planeWaveIncident_def, mul_assoc]
  rw [heq]
  exact Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (ContDiff.inner ℝ contDiff_id contDiff_const)))

private lemma hasFDerivAt_planeWaveIncident (k₀ : ℝ) (s₀ : UnitCircle2D)
    (r : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (planeWaveIncident k₀ s₀)
      ((Complex.I * (k₀ : ℂ) * planeWaveIncident k₀ s₀ r) •
        (Complex.ofRealCLM.comp (innerSL ℝ s₀.1))) r := by
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.I * (k₀ : ℂ) * (⟪x, s₀.1⟫_ℝ : ℂ))
      ((Complex.I * (k₀ : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ s₀.1))) r := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪s₀.1, x⟫_ℝ : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ s₀.1)) r :=
      Complex.ofRealCLM.hasFDerivAt.comp r (innerSL ℝ s₀.1).hasFDerivAt
    exact (by simpa [real_inner_comm] using h1 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪x, s₀.1⟫_ℝ : ℂ)) _ r).const_smul (Complex.I * (k₀ : ℂ))
  have hexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.toSpanSingleton ℂ
        (Complex.exp (Complex.I * (k₀ : ℂ) * (⟪r, s₀.1⟫_ℝ : ℂ)))).restrictScalars ℝ)
      (Complex.I * (k₀ : ℂ) * (⟪r, s₀.1⟫_ℝ : ℂ)) :=
    (Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ
  have hcomp := hexp.comp r hlin
  have hclm : ((Complex.I * (k₀ : ℂ) * planeWaveIncident k₀ s₀ r) •
        (Complex.ofRealCLM.comp (innerSL ℝ s₀.1))) =
      (((ContinuousLinearMap.toSpanSingleton ℂ
        (Complex.exp (Complex.I * (k₀ : ℂ) * (⟪r, s₀.1⟫_ℝ : ℂ)))).restrictScalars ℝ).comp
        ((Complex.I * (k₀ : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ s₀.1)))) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
      planeWaveIncident_def, smul_eq_mul]
    ring
  rw [hclm, funext (planeWaveIncident_def k₀ s₀)]
  exact hcomp

private lemma planarPartial_planeWaveIncident (k₀ : ℝ) (s₀ : UnitCircle2D) (j : Fin 2)
    (r : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial j (planeWaveIncident k₀ s₀) r =
      Complex.I * (k₀ : ℂ) * (s₀.1 j : ℂ) * planeWaveIncident k₀ s₀ r := by
  rw [(hasFDerivAt_planeWaveIncident k₀ s₀ r).planarPartial j]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  have hinner : ⟪s₀.1, Elasticity.planarBasis j⟫_ℝ = s₀.1 j := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, Elasticity.planarBasis_def]; fin_cases j <;> simp
  rw [hinner]; ring

/-- A monochromatic plane wave satisfies the homogeneous Helmholtz equation
`Δ u^inc_{s₀}(r) + k₀² u^inc_{s₀}(r) = 0` at every point `r ∈ ℝ²`. -/
theorem helmholtz_planeWaveIncident (k₀ : ℝ) (s₀ : UnitCircle2D)
    (r : EuclideanSpace ℝ (Fin 2)) :
    Δ (planeWaveIncident k₀ s₀) r + (k₀ : ℂ) ^ 2 * planeWaveIncident k₀ s₀ r = 0 := by
  rw [Elasticity.laplacian_eq_planarScalarLaplacian
      ((contDiff_planeWaveIncident (n := 2) k₀ s₀).contDiffAt),
    Elasticity.planarScalarLaplacian_def]
  have hp : ∀ j : Fin 2, Elasticity.planarPartial j (planeWaveIncident k₀ s₀) =
      fun x ↦ (Complex.I * (k₀ : ℂ) * (s₀.1 j : ℂ)) * planeWaveIncident k₀ s₀ x :=
    fun j ↦ funext (planarPartial_planeWaveIncident k₀ s₀ j)
  rw [hp 0, hp 1, Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul,
    planarPartial_planeWaveIncident, planarPartial_planeWaveIncident]
  have hsq : (s₀.1 0 : ℂ) ^ 2 + (s₀.1 1 : ℂ) ^ 2 = 1 := by
    exact_mod_cast coord_sq_sum_unitCircle2D s₀
  linear_combination
    -((k₀ : ℂ) ^ 2 * planeWaveIncident k₀ s₀ r) * hsq +
      (k₀ : ℂ) ^ 2 * ((s₀.1 0 : ℂ) ^ 2 + (s₀.1 1 : ℂ) ^ 2) * planeWaveIncident k₀ s₀ r *
        (by rw [Complex.I_sq] : Complex.I ^ 2 = -1)

/-- Generalized incident wave `u^inc(r) = ∫_{𝕊¹} a(s) exp(i k₀ ⟨r, s⟩) ds` formed as an angular
spectrum superposition with beam profile `a : 𝕊¹ → ℂ`. -/
def generalizedIncident (k₀ : ℝ) (a : UnitCircle2D → ℂ) (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ s : UnitCircle2D, a s * planeWaveIncident k₀ s r ∂sphereArcMeasure

lemma generalizedIncident_def (k₀ : ℝ) (a : UnitCircle2D → ℂ) (r : EuclideanSpace ℝ (Fin 2)) :
    generalizedIncident k₀ a r =
      ∫ s : UnitCircle2D, a s * planeWaveIncident k₀ s r ∂sphereArcMeasure := by rfl

/-- Polar-angle interval integral representation of `generalizedIncident`. -/
theorem generalizedIncident_eq_intervalIntegral (k₀ : ℝ) (a : UnitCircle2D → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    generalizedIncident k₀ a r =
      ∫ φ in (-Real.pi)..Real.pi,
        a (unitCircleParam φ) * planeWaveIncident k₀ (unitCircleParam φ) r := by
  rw [generalizedIncident_def]; exact integral_sphereArcMeasure_eq_intervalIntegral _

private lemma generalizedIncident_eq_scalarHerglotzWave (k₀ : ℝ) (a : UnitCircle2D → ℂ) :
    generalizedIncident k₀ a =
      Elasticity.scalarHerglotzWave k₀ (fun θ ↦ a (MeasureTheory.unitCircleMap θ)) := by
  ext r; rw [generalizedIncident_def, sphereArcMeasure_def,
    MeasureTheory.integral_toSphere_two_eq_intervalIntegral, Elasticity.scalarHerglotzWave_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hdir : (MeasureTheory.unitCircleMap θ).1 = Elasticity.unitCircleDir θ :=
    euclideanFinTwo_ext (MeasureTheory.unitCircleMap_ofLp_zero θ)
      (MeasureTheory.unitCircleMap_ofLp_one θ)
  rw [planeWaveIncident_def, hdir, real_inner_comm, mul_comm]

private lemma integrableOn_comp_unitCircleMap_of_integrable {a : UnitCircle2D → ℂ}
    (ha : Integrable a sphereArcMeasure) :
    IntegrableOn (fun θ ↦ a (MeasureTheory.unitCircleMap θ)) (Set.Ioc 0 (2 * Real.pi)) volume := by
  have ha' : Integrable a
      (Measure.map MeasureTheory.unitCircleMap (volume.restrict (Set.Ioo 0 (2 * Real.pi)))) := by
    rwa [MeasureTheory.map_unitCircleMap_Ioo_zero_two_pi_eq_toSphere, ← sphereArcMeasure_def]
  exact (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
    ((integrable_map_measure ha'.1 MeasureTheory.continuous_unitCircleMap.aemeasurable).mp ha')

/-- Pointwise `L¹(𝕊¹)` amplitude bound `‖u^inc(r)‖ ≤ ∫_{𝕊¹} ‖a(s)‖ ds`. -/
theorem norm_generalizedIncident_le (k₀ : ℝ) (a : UnitCircle2D → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    ‖generalizedIncident k₀ a r‖ ≤ ∫ s : UnitCircle2D, ‖a s‖ ∂sphereArcMeasure := by
  rw [generalizedIncident_def]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_))
  dsimp only; rw [norm_mul, norm_planeWaveIncident, mul_one]

/-- Pointwise Cauchy–Schwarz `L²(𝕊¹)` bound `‖u^inc(r)‖ ≤ √(2π) · √(∫_{𝕊¹} ‖a(s)‖² ds)`. -/
theorem norm_generalizedIncident_le_sqrt_two_pi_mul_l2 (k₀ : ℝ) {a : UnitCircle2D → ℂ}
    (ha : MemLp a 2 sphereArcMeasure) (r : EuclideanSpace ℝ (Fin 2)) :
    ‖generalizedIncident k₀ a r‖ ≤
      Real.sqrt (2 * Real.pi) * Real.sqrt (∫ s : UnitCircle2D, ‖a s‖ ^ 2 ∂sphereArcMeasure) := by
  refine (norm_generalizedIncident_le k₀ a r).trans ?_
  have han : MemLp (fun s : UnitCircle2D ↦ ‖a s‖) (ENNReal.ofReal 2) sphereArcMeasure := by
    simpa [ENNReal.ofReal_ofNat] using ha.norm
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_const (1 : ℝ)) han
  have h_lhs : (∫ s : UnitCircle2D, ‖(1 : ℝ)‖ * ‖‖a s‖‖ ∂sphereArcMeasure) =
      ∫ s : UnitCircle2D, ‖a s‖ ∂sphereArcMeasure := by simp
  have h_one : (∫ s : UnitCircle2D, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂sphereArcMeasure) ^ (1 / (2 : ℝ)) =
      Real.sqrt (2 * Real.pi) := by rw [← Real.sqrt_eq_rpow]; simp [sphereArcMeasure_real_univ]
  have h_a : (∫ s : UnitCircle2D, ‖‖a s‖‖ ^ (2 : ℝ) ∂sphereArcMeasure) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ s : UnitCircle2D, ‖a s‖ ^ 2 ∂sphereArcMeasure) := by
    rw [← Real.sqrt_eq_rpow]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [norm_norm, Real.rpow_two]
  rwa [h_lhs, h_one, h_a] at hcs

/-- For any integrable beam profile `a` on `𝕊¹`, `generalizedIncident k₀ a` is `C^∞` on `ℝ²`. -/
theorem contDiff_generalizedIncident_of_integrable {k₀ : ℝ} {a : UnitCircle2D → ℂ}
    (ha : Integrable a sphereArcMeasure) : ContDiff ℝ ∞ (generalizedIncident k₀ a) := by
  rw [generalizedIncident_eq_scalarHerglotzWave]
  exact Elasticity.contDiff_scalarHerglotzWave k₀
    (integrableOn_comp_unitCircleMap_of_integrable ha) ∞

/-- For any square-integrable beam profile `a ∈ L²(𝕊¹)`, `generalizedIncident k₀ a` is `C^∞` on
`ℝ²`. -/
theorem contDiff_generalizedIncident {k₀ : ℝ} {a : UnitCircle2D → ℂ}
    (ha : MemLp a 2 sphereArcMeasure) : ContDiff ℝ ∞ (generalizedIncident k₀ a) :=
  contDiff_generalizedIncident_of_integrable (ha.integrable one_le_two)

/-- For any integrable beam profile `a` on `𝕊¹`, `generalizedIncident k₀ a` solves the homogeneous
Helmholtz equation `Δ u^inc(r) + k₀² u^inc(r) = 0` on `ℝ²`. -/
theorem helmholtz_generalizedIncident_of_integrable {k₀ : ℝ} {a : UnitCircle2D → ℂ}
    (ha : Integrable a sphereArcMeasure) (r : EuclideanSpace ℝ (Fin 2)) :
    Δ (generalizedIncident k₀ a) r + (k₀ : ℂ) ^ 2 * generalizedIncident k₀ a r = 0 := by
  have hcd : ContDiffAt ℝ 2 (generalizedIncident k₀ a) r :=
    ((contDiff_generalizedIncident_of_integrable ha).of_le (by simp)).contDiffAt
  rw [Elasticity.laplacian_eq_planarScalarLaplacian hcd, generalizedIncident_eq_scalarHerglotzWave]
  exact Elasticity.helmholtz_scalarHerglotzWave k₀
    (integrableOn_comp_unitCircleMap_of_integrable ha) r

/-- For any beam profile `a ∈ L²(𝕊¹)`, `generalizedIncident k₀ a` solves the homogeneous Helmholtz
equation `Δ u^inc(r) + k₀² u^inc(r) = 0` on `ℝ²`. -/
theorem helmholtz_generalizedIncident {k₀ : ℝ} {a : UnitCircle2D → ℂ}
    (ha : MemLp a 2 sphereArcMeasure) (r : EuclideanSpace ℝ (Fin 2)) :
    Δ (generalizedIncident k₀ a) r + (k₀ : ℂ) ^ 2 * generalizedIncident k₀ a r = 0 :=
  helmholtz_generalizedIncident_of_integrable (ha.integrable one_le_two) r

/-- Downward-propagating Gaussian beam profile on `𝕊¹`: `a(s) = exp(-A s₁²)` for `s₂ < 0` and `0`
otherwise. -/
def gaussianBeamProfile (A : ℝ) (s : UnitCircle2D) : ℂ :=
  if s.1 1 < 0 then Complex.exp (-(A : ℂ) * (s.1 0 : ℂ) ^ 2) else 0
lemma gaussianBeamProfile_def (A : ℝ) (s : UnitCircle2D) :
    gaussianBeamProfile A s =
      if s.1 1 < 0 then Complex.exp (-(A : ℂ) * (s.1 0 : ℂ) ^ 2) else 0 := by rfl

@[simp, grind =] theorem gaussianBeamProfile_of_neg (A : ℝ) {s : UnitCircle2D} (hs : s.1 1 < 0) :
    gaussianBeamProfile A s = Complex.exp (-(A : ℂ) * (s.1 0 : ℂ) ^ 2) := by
  rw [gaussianBeamProfile_def]; split_ifs; rfl

@[simp, grind =] theorem gaussianBeamProfile_of_nonneg (A : ℝ) {s : UnitCircle2D}
    (hs : 0 ≤ s.1 1) : gaussianBeamProfile A s = 0 := by
  rw [gaussianBeamProfile_def]; split_ifs with h
  · linarith
  · rfl

private lemma norm_gaussianBeamProfile_le (A : ℝ) (s : UnitCircle2D) :
    ‖gaussianBeamProfile A s‖ ≤ Real.exp |A| := by
  rw [gaussianBeamProfile_def]; split_ifs with hs
  · have hre : (-(A : ℂ) * (s.1 0 : ℂ) ^ 2).re = -A * s.1 0 ^ 2 := by
      rw [show -(A : ℂ) * (s.1 0 : ℂ) ^ 2 = ((-A * s.1 0 ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rw [Complex.norm_exp, hre]; refine Real.exp_le_exp.mpr ?_
    have hsq : s.1 0 ^ 2 ≤ 1 := by nlinarith [coord_sq_sum_unitCircle2D s, sq_nonneg (s.1 1)]
    have h1 : -A * s.1 0 ^ 2 ≤ |A| * s.1 0 ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le_abs A) (sq_nonneg _)
    nlinarith [abs_nonneg A]
  · simp [Real.exp_nonneg]

private lemma measurable_gaussianBeamProfile (A : ℝ) : Measurable (gaussianBeamProfile A) := by
  have heq : gaussianBeamProfile A = {s : UnitCircle2D | s.1 1 < 0}.indicator
      (fun s : UnitCircle2D ↦ Complex.exp (-(A : ℂ) * (s.1 0 : ℂ) ^ 2)) := by
    ext s; simp [gaussianBeamProfile_def, Set.indicator]
  rw [heq]
  have hopen : IsOpen {s : UnitCircle2D | s.1 1 < 0} :=
    isOpen_lt ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val) continuous_const
  have hc0 : Continuous (fun s : UnitCircle2D ↦ s.1 0) :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  exact (Complex.continuous_exp.comp
    (continuous_const.mul ((Complex.continuous_ofReal.comp hc0).pow 2))).measurable.indicator
    hopen.measurableSet

/-- The downward Gaussian beam profile belongs to `L²(𝕊¹)` for every parameter `A ∈ ℝ`. -/
theorem memLp_gaussianBeamProfile (A : ℝ) : MemLp (gaussianBeamProfile A) 2 sphereArcMeasure :=
  MemLp.of_bound (measurable_gaussianBeamProfile A).aestronglyMeasurable (Real.exp |A|)
    (Filter.Eventually.of_forall (norm_gaussianBeamProfile_le A))

/-- The downward Gaussian beam profile has strictly positive `L²(𝕊¹)` norm squared for every
`A ∈ ℝ` (in particular for `0 < A`), hence is non-trivial in `L²(𝕊¹)`. -/
theorem integral_norm_sq_gaussianBeamProfile_pos (A : ℝ) :
    0 < ∫ s : UnitCircle2D, ‖gaussianBeamProfile A s‖ ^ 2 ∂sphereArcMeasure := by
  rw [integral_sphereArcMeasure_eq_intervalIntegral]
  set g : ℝ → ℝ := fun φ ↦ ‖gaussianBeamProfile A (unitCircleParam φ)‖ ^ 2
  have hg_meas : Measurable g :=
    ((measurable_gaussianBeamProfile A).comp continuous_unitCircleParam.measurable).norm.pow_const 2
  have hg_bdd : ∀ φ : ℝ, ‖g φ‖ ≤ (Real.exp |A|) ^ 2 := fun φ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gaussianBeamProfile_le A _) 2
  have hint_all : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top hg_meas.aestronglyMeasurable
      ((Real.exp |A|) ^ 2) (Filter.Eventually.of_forall hg_bdd)).intervalIntegrable
  rw [(intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-Real.pi) (-3 * Real.pi / 4)) (hint_all (-3 * Real.pi / 4) Real.pi)).symm,
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-3 * Real.pi / 4) (-Real.pi / 4)) (hint_all (-Real.pi / 4) Real.pi)).symm]
  have hnonneg1 : 0 ≤ ∫ φ in (-Real.pi)..(-3 * Real.pi / 4), g φ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun φ _ ↦ sq_nonneg _
  have hnonneg3 : 0 ≤ ∫ φ in (-Real.pi / 4)..Real.pi, g φ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun φ _ ↦ sq_nonneg _
  have hmid : (Real.pi / 2) * Real.exp (-2 * |A|) ≤
      ∫ φ in (-3 * Real.pi / 4)..(-Real.pi / 4), g φ := by
    have hlow : ∀ φ ∈ Set.Icc (-3 * Real.pi / 4) (-Real.pi / 4),
        Real.exp (-2 * |A|) ≤ g φ := fun φ hφ ↦ by
      have hs1 : (unitCircleParam φ).1 1 < 0 := by
        simpa using Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hφ.2, Real.pi_pos])
          (by linarith [hφ.1, Real.pi_pos])
      have hre : (-(A : ℂ) * ((unitCircleParam φ).1 0 : ℂ) ^ 2).re = -A * Real.cos φ ^ 2 := by
        simp only [unitCircleParam_zero_apply]
        rw [show -(A : ℂ) * (Real.cos φ : ℂ) ^ 2 = ((-A * Real.cos φ ^ 2 : ℝ) : ℂ) by
          push_cast; ring, Complex.ofReal_re]
      dsimp [g]
      rw [gaussianBeamProfile_of_neg A hs1, Complex.norm_exp, hre, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_; push_cast
      have h1 : -|A| * Real.cos φ ^ 2 ≤ -A * Real.cos φ ^ 2 :=
        mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self A)) (sq_nonneg _)
      nlinarith [Real.cos_sq_le_one φ, abs_nonneg A]
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      intervalIntegrable_const (hint_all _ _) hlow
    rwa [intervalIntegral.integral_const, smul_eq_mul,
      show (-Real.pi / 4 - -3 * Real.pi / 4) * Real.exp (-2 * |A|) =
        (Real.pi / 2) * Real.exp (-2 * |A|) by ring] at hmono
  have hpos : 0 < (Real.pi / 2) * Real.exp (-2 * |A|) :=
    mul_pos (div_pos Real.pi_pos two_pos) (Real.exp_pos _)
  linarith

/-- The Gaussian beam incident field `generalizedIncident k₀ (gaussianBeamProfile A)` satisfies the
planar Helmholtz equation on `ℝ²`. -/
theorem helmholtz_generalizedIncident_gaussianBeamProfile (k₀ A : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    Δ (generalizedIncident k₀ (gaussianBeamProfile A)) r +
      (k₀ : ℂ) ^ 2 * generalizedIncident k₀ (gaussianBeamProfile A) r = 0 :=
  helmholtz_generalizedIncident (memLp_gaussianBeamProfile A) r

end IncidentFields

/-! ### 4. Born Approximation, Sommerfeld Radiation, and Measurement-Line Trace -/

section BornAndTrace

/-- Total acoustic or electromagnetic scalar field `u = u^inc + u^sca`. -/
def totalField (uInc uSca : EuclideanSpace ℝ (Fin 2) → ℂ) : EuclideanSpace ℝ (Fin 2) → ℂ :=
  uInc + uSca

lemma totalField_def (uInc uSca : EuclideanSpace ℝ (Fin 2) → ℂ) :
    totalField uInc uSca = uInc + uSca := by rfl

@[simp, grind =]
theorem totalField_apply (uInc uSca : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : totalField uInc uSca r = uInc r + uSca r := by rfl

/-- When `uInc` solves the free-space Helmholtz equation at a `C²` point `r`, `totalField uInc uSca`
satisfies the reduced wave equation `Δ u + k₀² n(r)² u = 0` if and only if `uSca` satisfies the
inhomogeneous scattered wave equation `Δ u^sca + k₀² u^sca = -f(r) (u^inc(r) + u^sca(r))`. -/
theorem reducedWave_totalField_iff_scatteredWave {k₀ : ℝ}
    {n uInc uSca : EuclideanSpace ℝ (Fin 2) → ℂ} {r : EuclideanSpace ℝ (Fin 2)}
    (huInc : ContDiffAt ℝ 2 uInc r) (huSca : ContDiffAt ℝ 2 uSca r)
    (hHelm : Δ uInc r + (k₀ : ℂ) ^ 2 * uInc r = 0) :
    Δ (totalField uInc uSca) r + (k₀ : ℂ) ^ 2 * n r ^ 2 * totalField uInc uSca r = 0 ↔
      Δ uSca r + (k₀ : ℂ) ^ 2 * uSca r =
        -scatteringPotential k₀ n r * (uInc r + uSca r) := by
  rw [totalField_def, huInc.laplacian_add huSca]
  simp only [Pi.add_apply, scatteringPotential_def]
  constructor <;> intro h
  · linear_combination h - hHelm
  · linear_combination h + hHelm

/-- Two-dimensional outgoing Sommerfeld radiation condition
`lim_{‖x‖ → ∞} √‖x‖ · ‖∂_r v(x) - i k₀ v(x)‖ = 0`. -/
def SatisfiesSommerfeld (k₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar v x - Complex.I * (k₀ : ℂ) * v x‖)
    (cobounded (EuclideanSpace ℝ (Fin 2))) (𝓝 0)

lemma satisfiesSommerfeld_def (k₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℂ) :
    SatisfiesSommerfeld k₀ v =
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar v x - Complex.I * (k₀ : ℂ) * v x‖)
        (cobounded (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by rfl

@[simp, grind =]
theorem satisfiesSommerfeld_iff (k₀ : ℝ) (v : EuclideanSpace ℝ (Fin 2) → ℂ) :
    SatisfiesSommerfeld k₀ v ↔
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar v x - Complex.I * (k₀ : ℂ) * v x‖)
        (cobounded (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by rw [satisfiesSommerfeld_def]

/-- The zero field trivially satisfies the Sommerfeld radiation condition. -/
theorem satisfiesSommerfeld_zero (k₀ : ℝ) : SatisfiesSommerfeld k₀ 0 := by
  rw [satisfiesSommerfeld_iff]; simp [Elasticity.radialDerivScalar_zero]

/-- Closure of `SatisfiesSommerfeld k₀` under subtraction of differentiable fields. -/
theorem SatisfiesSommerfeld.sub {k₀ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hd₁ : Differentiable ℝ u₁) (hd₂ : Differentiable ℝ u₂)
    (hs₁ : SatisfiesSommerfeld k₀ u₁) (hs₂ : SatisfiesSommerfeld k₀ u₂) :
    SatisfiesSommerfeld k₀ (u₁ - u₂) := by
  rw [satisfiesSommerfeld_iff] at hs₁ hs₂ ⊢
  refine squeeze_zero (fun x ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (fun x ↦ ?_)
    (by simpa using hs₁.add hs₂)
  have hrad : Elasticity.radialDerivScalar (u₁ - u₂) x =
      Elasticity.radialDerivScalar u₁ x - Elasticity.radialDerivScalar u₂ x := by
    by_cases hx : x = 0
    · subst hx; simp [Elasticity.radialDerivScalar_zero_pt]
    · simp only [Elasticity.radialDerivScalar_of_ne_zero _ hx, fderiv_sub (hd₁ x) (hd₂ x),
        sub_apply]
  rw [hrad, Pi.sub_apply,
    show Elasticity.radialDerivScalar u₁ x - Elasticity.radialDerivScalar u₂ x -
        Complex.I * (k₀ : ℂ) * (u₁ x - u₂ x) =
      (Elasticity.radialDerivScalar u₁ x - Complex.I * (k₀ : ℂ) * u₁ x) -
        (Elasticity.radialDerivScalar u₂ x - Complex.I * (k₀ : ℂ) * u₂ x) by ring, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)

/-- Uniqueness of outgoing `C²` solutions to the inhomogeneous planar Helmholtz or Born equation on
`ℝ²` under the Sommerfeld radiation condition (`0 < k₀`). -/
theorem eq_of_born_pde_of_sommerfeld {k₀ : ℝ} (hk₀ : 0 < k₀)
    {u₁ u₂ rhs : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hpde₁ : ∀ r, Δ u₁ r + (k₀ : ℂ) ^ 2 * u₁ r = -rhs r)
    (hpde₂ : ∀ r, Δ u₂ r + (k₀ : ℂ) ^ 2 * u₂ r = -rhs r)
    (hs₁ : SatisfiesSommerfeld k₀ u₁) (hs₂ : SatisfiesSommerfeld k₀ u₂) :
    u₁ = u₂ := by
  have hdiff₁ : Differentiable ℝ u₁ := hu₁.differentiable (by norm_num)
  have hdiff₂ : Differentiable ℝ u₂ := hu₂.differentiable (by norm_num)
  have hhelm : ∀ x,
      Elasticity.planarScalarLaplacian (u₁ - u₂) x + (k₀ ^ 2 : ℂ) * (u₁ - u₂) x = 0 := fun x ↦ by
    have hlap : Δ (u₁ - u₂) x = Elasticity.planarScalarLaplacian (u₁ - u₂) x :=
      Elasticity.laplacian_eq_planarScalarLaplacian (hu₁.sub hu₂).contDiffAt
    rw [← hlap, hu₁.contDiffAt.laplacian_sub hu₂.contDiffAt, Pi.sub_apply]
    linear_combination hpde₁ x - hpde₂ x
  have hrad : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.sqrt ‖x‖ *
          ‖Elasticity.radialDerivScalar (u₁ - u₂) x - Complex.I * (k₀ : ℂ) * (u₁ - u₂) x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact (satisfiesSommerfeld_iff k₀ (u₁ - u₂)).mp (hs₁.sub hdiff₁ hdiff₂ hs₂)
  have hzero := Elasticity.eq_zero_of_entire_helmholtz_of_sommerfeld hk₀ (hu₁.sub hu₂) hhelm hrad
  exact funext fun x ↦ sub_eq_zero.mp (hzero x)

/-- Outgoing 2D Helmholtz fundamental solution `G(r) = (i / 4) H₀⁽¹⁾(k₀ ‖r‖)`. -/
def outgoingGreen (k₀ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I / 4) * Complex.hankelH1Int 0 (k₀ * ‖r‖)
lemma outgoingGreen_def (k₀ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    outgoingGreen k₀ r = (Complex.I / 4) * Complex.hankelH1Int 0 (k₀ * ‖r‖) := by rfl

/-- Identification of `outgoingGreen k₀ r` with `Elasticity.helmholtzFundSol k₀ r 0`. -/
theorem outgoingGreen_eq_helmholtzFundSol (k₀ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    outgoingGreen k₀ r = Elasticity.helmholtzFundSol k₀ r 0 := by
  simp [outgoingGreen_def, Elasticity.helmholtzFundSol_def]

/-- Identification of the translated kernel `outgoingGreen k₀ (r - r')` with
`Elasticity.helmholtzFundSol k₀ r r'`. -/
theorem outgoingGreen_sub_eq_helmholtzFundSol (k₀ : ℝ) (r r' : EuclideanSpace ℝ (Fin 2)) :
    outgoingGreen k₀ (r - r') = Elasticity.helmholtzFundSol k₀ r r' := by
  simp [outgoingGreen_def, Elasticity.helmholtzFundSol_def]

@[simp, grind =] theorem outgoingGreen_neg (k₀ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    outgoingGreen k₀ (-r) = outgoingGreen k₀ r := by simp [outgoingGreen_def]

/-- Away from the origin, `outgoingGreen k₀` is `C^∞` (`0 < k₀`). -/
theorem contDiffAt_outgoingGreen {k₀ : ℝ} (hk₀ : 0 < k₀) {r : EuclideanSpace ℝ (Fin 2)}
    (hr : r ≠ 0) : ContDiffAt ℝ ∞ (outgoingGreen k₀) r := by
  rw [funext (outgoingGreen_eq_helmholtzFundSol k₀)]
  exact Elasticity.contDiffAt_helmholtzFundSol_left hk₀ hr

/-- Away from the origin, `outgoingGreen k₀` solves `(Δ + k₀²) G = 0` (`0 < k₀`). -/
theorem helmholtz_outgoingGreen {k₀ : ℝ} (hk₀ : 0 < k₀) {r : EuclideanSpace ℝ (Fin 2)}
    (hr : r ≠ 0) : Δ (outgoingGreen k₀) r + (k₀ : ℂ) ^ 2 * outgoingGreen k₀ r = 0 := by
  rw [Elasticity.laplacian_eq_planarScalarLaplacian ((contDiffAt_outgoingGreen hk₀ hr).of_le
      (by simp)), funext (outgoingGreen_eq_helmholtzFundSol k₀)]
  exact Elasticity.planarScalarLaplacian_helmholtzFundSol_add_sq_eq_zero hk₀ hr

/-- Scattered field under the Born approximation:
`u(r) = ∫_{ℝ²} G(r - r') f(r') u^inc(r') dr'`. -/
def bornScatteredWave (k₀ : ℝ) (f uInc : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ r' : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ (r - r') * f r' * uInc r'
lemma bornScatteredWave_def (k₀ : ℝ) (f uInc : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    bornScatteredWave k₀ f uInc r =
      ∫ r' : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ (r - r') * f r' * uInc r' := by rfl

/-- Born scattered wave `u_s` induced by a monochromatic plane wave in direction `s ∈ 𝕊¹`. -/
def planeWaveBornScattered (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (s : UnitCircle2D) :
    EuclideanSpace ℝ (Fin 2) → ℂ := bornScatteredWave k₀ f (planeWaveIncident k₀ s)
lemma planeWaveBornScattered_def (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (s : UnitCircle2D) :
    planeWaveBornScattered k₀ f s = bornScatteredWave k₀ f (planeWaveIncident k₀ s) := by rfl

@[simp, grind =] theorem planeWaveBornScattered_apply (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (s : UnitCircle2D) (r : EuclideanSpace ℝ (Fin 2)) :
    planeWaveBornScattered k₀ f s r = bornScatteredWave k₀ f (planeWaveIncident k₀ s) r := by rfl

/-- Restriction `r₁ ↦ u(r₁, r_M)` of a planar wave field `u` to the horizontal measurement line
`{r ∈ ℝ² : r₂ = r_M}`. -/
def measurementTrace (u : EuclideanSpace ℝ (Fin 2) → ℂ) (r_M r₁ : ℝ) : ℂ := u (planarPt r₁ r_M)
lemma measurementTrace_def (u : EuclideanSpace ℝ (Fin 2) → ℂ) (r_M : ℝ) :
    measurementTrace u r_M = fun r₁ : ℝ ↦ u (planarPt r₁ r_M) := by rfl

@[simp, grind =] theorem measurementTrace_apply (u : EuclideanSpace ℝ (Fin 2) → ℂ) (r_M r₁ : ℝ) :
    measurementTrace u r_M r₁ = u (planarPt r₁ r_M) := by rfl

/-- Any `f ∈ L²(ℝ²)` vanishing almost everywhere outside a bounded ball `B_{r_s}(0)` is globally
integrable on `ℝ²`. -/
theorem integrable_of_memLp_two_of_ae_ball {r_s : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r = 0) :
    Integrable f volume := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
  let _inst : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine ((integrable_indicator_iff measurableSet_ball).mpr
    ((hf.restrict B).integrable one_le_two)).congr (hsupp.mono fun r hr ↦ ?_)
  by_cases hmem : r ∈ B
  · exact Set.indicator_of_mem hmem f
  · rw [Set.indicator_of_notMem hmem, hr hmem]

private lemma integrable_mul_of_memLp_two_of_ae_ball {r_s : ℝ}
    {f uInc : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r = 0)
    (hu_meas : AEStronglyMeasurable uInc volume) (hu_bdd : ∃ M : ℝ, ∀ r, ‖uInc r‖ ≤ M) :
    Integrable (fun r ↦ f r * uInc r) volume := by
  obtain ⟨M, hM⟩ := hu_bdd
  simpa only [mul_comm] using
    (integrable_of_memLp_two_of_ae_ball hf hsupp).bdd_mul hu_meas (Filter.Eventually.of_forall hM)

private lemma exists_norm_hankelH1Int_le_rpow_of_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ x ≥ δ, ‖Complex.hankelH1Int 0 x‖ ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₁, _, h1⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  have hcont : ContinuousOn (fun x : ℝ ↦ ‖Complex.hankelH1Int 0 x‖ * x ^ (1 / 2 : ℝ))
      (Set.Icc δ (max δ 1)) := fun x hx ↦ by
    have hxpos : 0 < x := lt_of_lt_of_le hδ hx.1
    exact ((Complex.contDiffAt_hankelH1Int 0 hxpos).continuousAt.norm.mul
      (ContinuousAt.rpow_const continuousAt_id (Or.inl hxpos.ne'))).continuousWithinAt
  obtain ⟨C₂, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C₁ (max C₂ 0), by positivity, fun x hx ↦ ?_⟩
  by_cases hx1 : x ≤ max δ 1
  · have hxpos : 0 < x := lt_of_lt_of_le hδ hx
    have hb := h2 x ⟨hx, hx1⟩
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hxpos.le _))] at hb
    rw [show ‖Complex.hankelH1Int 0 x‖ =
        (‖Complex.hankelH1Int 0 x‖ * x ^ (1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) by
      rw [mul_assoc, ← Real.rpow_add hxpos, add_neg_cancel, Real.rpow_zero, mul_one]]
    exact mul_le_mul_of_nonneg_right
      (hb.trans ((le_max_left C₂ 0).trans (le_max_right C₁ _))) (Real.rpow_nonneg hxpos.le _)
  · have hx1' : 1 ≤ x := (le_max_right δ 1).trans (le_of_not_ge hx1)
    exact (h1 x hx1').trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ _) (Real.rpow_nonneg (by positivity) _))

private lemma exists_norm_hankelH1Int_le_of_ge (n : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B ≥ 0, ∀ x ≥ δ, ‖Complex.hankelH1Int n x‖ ≤ B := by
  obtain ⟨C₁, hC₁, h1⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half n
  have hcont : ContinuousOn (fun x : ℝ ↦ ‖Complex.hankelH1Int n x‖) (Set.Icc δ (max δ 1)) :=
    fun x hx ↦ (Complex.contDiffAt_hankelH1Int n
      (lt_of_lt_of_le hδ hx.1)).continuousAt.norm.continuousWithinAt
  obtain ⟨C₂, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C₁ (max C₂ 0), by positivity, fun x hx ↦ ?_⟩
  by_cases hx1 : x ≤ max δ 1
  · have hb := h2 x ⟨hx, hx1⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans ((le_max_left C₂ 0).trans (le_max_right C₁ _))
  · have hx1' : 1 ≤ x := (le_max_right δ 1).trans (le_of_not_ge hx1)
    exact (h1 x hx1').trans ((mul_le_of_le_one_right hC₁.le
      (Real.rpow_le_one_of_one_le_of_nonpos hx1' (by norm_num))).trans (le_max_left C₁ _))

private lemma exists_norm_iteratedDeriv_hankelH1Int_le (m : ℕ) :
    ∀ (n : ℤ) {δ : ℝ}, 0 < δ →
      ∃ B ≥ 0, ∀ x ≥ δ, ‖iteratedDeriv m (Complex.hankelH1Int n) x‖ ≤ B := by
  induction m with
  | zero => intro n δ hδ; simpa [iteratedDeriv_zero] using exists_norm_hankelH1Int_le_of_ge n hδ
  | succ m ih =>
    intro n δ hδ
    obtain ⟨B₁, _, hb₁⟩ := ih (n - 1) hδ
    obtain ⟨B₂, _, hb₂⟩ := ih (n + 1) hδ
    refine ⟨(B₁ + B₂) / 2, by positivity, fun x hx ↦ ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le hδ hx
    have hev : deriv (Complex.hankelH1Int n) =ᶠ[𝓝 x]
        ((fun y ↦ (2 : ℂ)⁻¹ * Complex.hankelH1Int (n - 1) y) -
          fun y ↦ (2 : ℂ)⁻¹ * Complex.hankelH1Int (n + 1) y) := by
      filter_upwards [isOpen_Ioi.mem_nhds hxpos] with y hy
      simp only [Pi.sub_apply]; rw [Complex.deriv_hankelH1Int_eq_sub_div n hy]; ring
    rw [iteratedDeriv_succ', (hev.iteratedDeriv m).self_of_nhds]
    have hc1 : ContDiffAt ℝ m (Complex.hankelH1Int (n - 1)) x :=
      (Complex.contDiffAt_hankelH1Int (n - 1) hxpos).of_le (by simp)
    have hc2 : ContDiffAt ℝ m (Complex.hankelH1Int (n + 1)) x :=
      (Complex.contDiffAt_hankelH1Int (n + 1) hxpos).of_le (by simp)
    rw [iteratedDeriv_sub (contDiffAt_const.mul hc1) (contDiffAt_const.mul hc2),
      iteratedDeriv_const_mul _ hc1, iteratedDeriv_const_mul _ hc2]
    calc
      ‖(2 : ℂ)⁻¹ * iteratedDeriv m (Complex.hankelH1Int (n - 1)) x -
          (2 : ℂ)⁻¹ * iteratedDeriv m (Complex.hankelH1Int (n + 1)) x‖
        ≤ 2⁻¹ * B₁ + 2⁻¹ * B₂ := by
          refine (norm_sub_le _ _).trans ?_
          simp only [norm_mul, norm_inv, Complex.norm_ofNat]
          gcongr
          · exact hb₁ x hx
          · exact hb₂ x hx
      _ = (B₁ + B₂) / 2 := by ring

private lemma norm_planarPt_sub_ge_linear {r_s r_M : ℝ} (hrs : 0 < r_s) (hrsM : r_s < r_M)
    {r' : EuclideanSpace ℝ (Fin 2)} (hr' : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s)
    (r₁ : ℝ) :
    min ((r_M - r_s) / (2 + 2 * r_s)) (1 / 3) * (1 + |r₁|) ≤ ‖planarPt r₁ r_M - r'‖ := by
  have hr'norm : ‖r'‖ < r_s := by simpa using hr'
  have hr'0 : |r' 0| < r_s := (abs_coord_le_norm r' 0).trans_lt hr'norm
  have hr'1 : |r' 1| < r_s := (abs_coord_le_norm r' 1).trans_lt hr'norm
  by_cases hlarge : |r₁| ≤ 1 + 2 * r_s
  · have hcoord : r_M - r_s < (planarPt r₁ r_M - r') 1 := by
      simp only [PiLp.sub_apply, planarPt_one_apply]; linarith [(abs_lt.mp hr'1).2]
    have h1 : r_M - r_s ≤ ‖planarPt r₁ r_M - r'‖ :=
      hcoord.le.trans ((le_abs_self _).trans (abs_coord_le_norm _ 1))
    have hmul : min ((r_M - r_s) / (2 + 2 * r_s)) (1 / 3) * (1 + |r₁|) ≤
        ((r_M - r_s) / (2 + 2 * r_s)) * (2 + 2 * r_s) :=
      mul_le_mul (min_le_left _ _) (by linarith) (by positivity)
        (div_nonneg (sub_pos.mpr hrsM).le (by positivity))
    exact (hmul.trans_eq (div_mul_cancel₀ _ (by positivity))).trans h1
  · push Not at hlarge
    have hcoord : |r₁| - r_s ≤ |(planarPt r₁ r_M - r') 0| := by
      simp only [PiLp.sub_apply, planarPt_zero_apply]
      linarith [abs_sub_abs_le_abs_sub r₁ (r' 0), hr'0]
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (by linarith : (1 / 3) * (1 + |r₁|) ≤ |r₁| - r_s)).trans
      (hcoord.trans (abs_coord_le_norm _ 0))

private def traceGreenKernel (k₀ r_M : ℝ) (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℂ :=
  outgoingGreen k₀ (planarPt q.2 r_M - q.1)

private def traceGreenDerivInd (k₀ r_s r_M : ℝ) (m : ℕ) (x : ℝ)
    (r' : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s).indicator
    (fun y ↦ iteratedDeriv m (fun t : ℝ ↦ traceGreenKernel k₀ r_M (y, t)) x) r'

private lemma exists_norm_iteratedDeriv_traceKernel_le {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrs : 0 < r_s) (hrsM : r_s < r_M) (n : ℕ) :
    ∃ (K : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s, ∀ r₁ : ℝ,
        ‖iteratedDeriv n (fun x : ℝ ↦ traceGreenKernel k₀ r_M (r', x)) r₁‖ ≤
          M * (1 + ‖r₁‖) ^ K := by
  set δ : ℝ := r_M - r_s
  have hδ : 0 < δ := sub_pos.mpr hrsM
  have hrMs : 0 < r_M + r_s := by linarith
  let j : ℝ → ℝ := fun t ↦ (1 + ‖t‖ ^ 2) ^ (1 / 2 : ℝ)
  have hj : j.HasTemperateGrowth := Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (1 / 2)
  obtain ⟨k₁, C₁, _, hj_bdd⟩ := hj.norm_iteratedFDeriv_le_uniform n
  set A₀ : ℝ := 1 + δ⁻¹ * (1 + r_s)
  set C_j : ℝ := ∑ m ∈ Finset.range (k₁ + 1), max C₁ 0 * (k₁.choose m : ℝ) * A₀ ^ m
  have hC_j : 0 ≤ C_j := Finset.sum_nonneg fun _ _ ↦ by positivity
  set D_aff : ℝ := 1 + δ⁻¹
  set M_ρ : ℝ := k₀ * (r_M + r_s) * ((n.factorial : ℝ) * C_j * D_aff ^ n)
  have hM_ρ : 0 ≤ M_ρ := by positivity
  set k₂ : ℕ := k₁ + n
  set t : Set ℝ := Set.Ioi (k₀ * δ / 2)
  let g : ℝ → ℂ := fun x ↦ (Complex.I / 4) * Complex.hankelH1Int 0 x
  have hg_cd : ContDiffOn ℝ ∞ g t := fun x hx ↦
    (contDiffAt_const.mul
      (Complex.contDiffAt_hankelH1Int 0 (lt_trans (by positivity) hx))).contDiffWithinAt
  have hB_ex : ∀ i ≤ n, ∃ B ≥ 0, ∀ x ∈ t, ‖iteratedFDerivWithin ℝ i g t x‖ ≤ B := fun i _ ↦ by
    obtain ⟨B, hB, hb⟩ := exists_norm_iteratedDeriv_hankelH1Int_le i 0 (half_pos (mul_pos hk₀ hδ))
    refine ⟨B, hB, fun x hx ↦ ?_⟩
    have hxpos : 0 < x := lt_trans (half_pos (mul_pos hk₀ hδ)) hx
    have hg_i : ContDiffAt ℝ i (Complex.hankelH1Int 0) x :=
      (Complex.contDiffAt_hankelH1Int 0 hxpos).of_le (by simp)
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn (contDiffAt_const.mul hg_i) hx,
      iteratedDeriv_const_mul _ hg_i, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (by norm_num [Complex.norm_I] : ‖(Complex.I / 4 : ℂ)‖ ≤ 1)).trans (hb x hx.le)
  choose B_fn hB_fn using fun i : Fin (n + 1) ↦ hB_ex i (Nat.le_of_lt_succ i.2)
  set B_max : ℝ := ∑ i : Fin (n + 1), B_fn i
  have hB_max : 0 ≤ B_max := Finset.sum_nonneg fun i _ ↦ (hB_fn i).1
  refine ⟨k₂ * n, (n.factorial : ℝ) * B_max * (1 + M_ρ) ^ n, by positivity, fun r' hr' r₁ ↦ ?_⟩
  have hr'norm : ‖r'‖ < r_s := by simpa using hr'
  have hr'0 : |r' 0| < r_s := (abs_coord_le_norm r' 0).trans_lt hr'norm
  have hr'1 : |r' 1| < r_s := (abs_coord_le_norm r' 1).trans_lt hr'norm
  set a : ℝ := r' 0; set b : ℝ := r_M - r' 1
  have hb_lo : δ < b := by dsimp [δ, b]; linarith [(abs_lt.mp hr'1).2]
  have hb_pos : 0 < b := lt_trans hδ hb_lo
  have hb_hi : b < r_M + r_s := by dsimp [b]; linarith [(abs_lt.mp hr'1).1]
  let aff : ℝ → ℝ := fun x ↦ b⁻¹ * x - a * b⁻¹
  have haff_cd : ContDiff ℝ ∞ aff := (contDiff_const.mul contDiff_id).sub contDiff_const
  let ρ : ℝ → ℝ := fun x ↦ (k₀ * b) * j (aff x)
  have hρ_eq : ∀ x : ℝ, ρ x = k₀ * ‖planarPt x r_M - r'‖ := fun x ↦ by
    dsimp [ρ, j, aff]
    rw [← Real.sqrt_eq_rpow, show planarPt x r_M - r' = planarPt (x - a) b by
      apply euclideanFinTwo_ext <;> simp [a, b], norm_planarPt,
      show (x - a) ^ 2 + b ^ 2 = b ^ 2 * (1 + ‖b⁻¹ * x - a * b⁻¹‖ ^ 2) by
        rw [Real.norm_eq_abs, sq_abs]; field_simp [hb_pos.ne']; ring,
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb_pos.le]
    simp only [Real.norm_eq_abs]; ring
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_const.mul (hj.1.comp haff_cd)
  have hρ_range : Set.range ρ ⊆ t := by
    rintro _ ⟨x, rfl⟩; rw [Set.mem_Ioi]
    have h1 : 1 ≤ j (aff x) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖aff x‖]) (by positivity)
    have hkb : k₀ * δ < k₀ * b := mul_lt_mul_of_pos_left hb_lo hk₀
    have hmul : k₀ * b ≤ (k₀ * b) * j (aff x) :=
      le_mul_of_one_le_right (mul_pos hk₀ hb_pos).le h1
    change k₀ * δ / 2 < (k₀ * b) * j (aff x)
    linarith [mul_pos hk₀ hδ]
  have hρ_deriv_le : ∀ i ≤ n, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ i ρ x‖ ≤ M_ρ * (1 + ‖x‖) ^ k₂ := fun i hi x ↦ by
    have haff_val : 1 + ‖aff x‖ ≤ A₀ * (1 + ‖x‖) := by
      have h1 : ‖aff x‖ ≤ δ⁻¹ * (1 + r_s) * (1 + ‖x‖) := by
        change |b⁻¹ * x - a * b⁻¹| ≤ δ⁻¹ * (1 + r_s) * (1 + |x|)
        rw [show b⁻¹ * x - a * b⁻¹ = b⁻¹ * (x - a) by ring, abs_mul,
          abs_of_pos (inv_pos.mpr hb_pos)]
        have hxa : |x - a| ≤ (1 + r_s) * (1 + |x|) := by
          have := abs_sub x a; nlinarith [hr'0, abs_nonneg x]
        exact (mul_le_mul (inv_anti₀ hδ hb_lo.le) hxa (abs_nonneg _)
          (inv_pos.mpr hδ).le).trans_eq (by ring)
      calc
        1 + ‖aff x‖ ≤ 1 * (1 + ‖x‖) + δ⁻¹ * (1 + r_s) * (1 + ‖x‖) := by linarith [norm_nonneg x]
        _ = A₀ * (1 + ‖x‖) := by dsimp [A₀]; ring
    have hj_at : ∀ m ≤ i, ‖iteratedFDeriv ℝ m j (aff x)‖ ≤ C_j * (1 + ‖x‖) ^ k₁ := fun m hm ↦ by
      have hsingle : max C₁ 0 * (k₁.choose k₁ : ℝ) * A₀ ^ k₁ ≤ C_j :=
        Finset.single_le_sum (f := fun r ↦ max C₁ 0 * (k₁.choose r : ℝ) * A₀ ^ r)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k₁))
      rw [Nat.choose_self, Nat.cast_one, mul_one] at hsingle
      calc
        ‖iteratedFDeriv ℝ m j (aff x)‖ ≤ C₁ * (1 + ‖aff x‖) ^ k₁ := hj_bdd m (hm.trans hi) _
        _ ≤ max C₁ 0 * (1 + ‖aff x‖) ^ k₁ :=
          mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity)
        _ ≤ max C₁ 0 * (A₀ * (1 + ‖x‖)) ^ k₁ := by gcongr
        _ ≤ C_j * (1 + ‖x‖) ^ k₁ := by
          rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hsingle (by positivity)
    have haff_d : ∀ m, 1 ≤ m → m ≤ i →
        ‖iteratedFDeriv ℝ m aff x‖ ≤ (D_aff * (1 + ‖x‖)) ^ m := fun m hm1 _ ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hd1 : deriv aff = fun _ ↦ b⁻¹ := by
        ext y; exact (((hasDerivAt_id' y).const_mul b⁻¹).sub_const (a * b⁻¹)).deriv.trans
          (mul_one b⁻¹)
      rcases eq_or_lt_of_le hm1 with rfl | hgt
      · rw [iteratedDeriv_one, hd1, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb_pos), pow_one]
        have hinv : b⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hb_lo.le
        have h1 : 1 + δ⁻¹ ≤ (1 + δ⁻¹) * (1 + |x|) :=
          le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg x])
        dsimp [D_aff]; linarith
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
        rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', deriv_const', iteratedDeriv_const,
          ite_self, norm_zero]
        positivity
    have hcomp := norm_iteratedFDeriv_comp_le hj.1 haff_cd (n := i) (N := ∞) (by simp) x
      hj_at haff_d
    have hclm := (((k₀ * b) • ContinuousLinearMap.id ℝ ℝ).norm_iteratedFDeriv_comp_left
      (hj.1.comp haff_cd).contDiffAt (n := i) (by simp) (x := x))
    have hnorm_clm : ‖(k₀ * b) • ContinuousLinearMap.id ℝ ℝ‖ ≤ k₀ * (r_M + r_s) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
        (mul_le_mul_of_nonneg_left hb_hi.le hk₀.le)
    have hfac : (i.factorial : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
    have hd : D_aff ^ i ≤ D_aff ^ n :=
      pow_le_pow_right₀ (by dsimp [D_aff]; linarith [inv_pos.mpr hδ]) hi
    have hxpow : (1 + ‖x‖) ^ (k₁ + i) ≤ (1 + ‖x‖) ^ k₂ :=
      pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by dsimp [k₂]; omega)
    have hcoeff : k₀ * (r_M + r_s) * ((i.factorial : ℝ) * C_j * D_aff ^ i) ≤ M_ρ :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC_j) hd
        (by positivity) (by positivity)) (by positivity)
    calc
      ‖iteratedFDeriv ℝ i ρ x‖ ≤ k₀ * (r_M + r_s) * ‖iteratedFDeriv ℝ i (j ∘ aff) x‖ :=
        hclm.trans (mul_le_mul_of_nonneg_right hnorm_clm (norm_nonneg _))
      _ ≤ (k₀ * (r_M + r_s) * ((i.factorial : ℝ) * C_j * D_aff ^ i)) * (1 + ‖x‖) ^ (k₁ + i) := by
        refine (mul_le_mul_of_nonneg_left hcomp (by positivity)).trans_eq ?_
        rw [mul_pow, pow_add]; ring
      _ ≤ M_ρ * (1 + ‖x‖) ^ k₂ := mul_le_mul hcoeff hxpow (by positivity) hM_ρ
  have hg_at_ρ : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g t (ρ r₁)‖ ≤ B_max := fun i hi ↦ by
    let idx : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    exact ((hB_fn idx).2 (ρ r₁) (hρ_range ⟨r₁, rfl⟩)).trans
      (Finset.single_le_sum (fun m _ ↦ (hB_fn m).1) (Finset.mem_univ idx))
  have hρ_pos : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i ρ r₁‖ ≤ ((1 + M_ρ) * (1 + ‖r₁‖) ^ k₂) ^ i := fun i _ hi ↦
    ((hρ_deriv_le i hi r₁).trans (by gcongr; linarith)).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
        (one_le_pow₀ (by linarith [norm_nonneg r₁]))) (by omega))
  have hmain := norm_iteratedFDeriv_comp_le' hρ_range isOpen_Ioi.uniqueDiffOn hg_cd hρ_cd
    (n := n) (N := ∞) (by simp) r₁ hg_at_ρ hρ_pos
  have heq_fn : (fun x : ℝ ↦ traceGreenKernel k₀ r_M (r', x)) = g ∘ ρ := by
    ext x; simp [traceGreenKernel, outgoingGreen_def, g, hρ_eq x]
  rw [heq_fn, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (by simpa [mul_assoc] using hmain : ‖iteratedFDeriv ℝ n (g ∘ ρ) r₁‖ ≤
    (n.factorial : ℝ) * B_max * ((1 + M_ρ) * (1 + ‖r₁‖) ^ k₂) ^ n).trans_eq
    (by rw [mul_pow, ← pow_mul]; ring)

private lemma hasDerivAt_traceGreenDerivInd {k₀ r_s r_M : ℝ} (hk₀ : 0 < k₀) (hrsM : r_s < r_M)
    (m : ℕ) (x : ℝ) (r' : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t ↦ traceGreenDerivInd k₀ r_s r_M m t r')
      (traceGreenDerivInd k₀ r_s r_M (m + 1) x r') x := by
  dsimp only [traceGreenDerivInd]
  by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
  · simp only [Set.indicator_of_mem hmem]
    have hcd_t : ContDiff ℝ (m + 1) (fun t : ℝ ↦ traceGreenKernel k₀ r_M (r', t)) :=
      contDiff_iff_contDiffAt.mpr fun t ↦ by
        have hne : planarPt t r_M - r' ≠ 0 := fun heq ↦ by
          have h1 : |r' 1| < r_s := (abs_coord_le_norm r' 1).trans_lt (by simpa using hmem)
          have h2 := congrArg (· 1) heq
          simp only [PiLp.sub_apply, planarPt_one_apply, PiLp.zero_apply] at h2
          linarith [(abs_lt.mp h1).2]
        exact ((contDiffAt_outgoingGreen hk₀ hne).of_le (by simp)).comp t
          ((contDiff_planarPt_left r_M).sub contDiff_const).contDiffAt
    rw [iteratedDeriv_succ]
    exact ((hcd_t.differentiable_iteratedDeriv' m) x).hasDerivAt
  · simp only [Set.indicator_of_notMem hmem]; exact hasDerivAt_const x 0

private lemma aestronglyMeasurable_traceGreenDerivInd {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) :
    ∀ (m : ℕ) (x : ℝ), AEStronglyMeasurable (traceGreenDerivInd k₀ r_s r_M m x) volume
  | 0, x => by
    have hc : ContinuousOn
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ outgoingGreen k₀ (planarPt x r_M - y))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s) := fun y hy ↦ by
      have hne : planarPt x r_M - y ≠ 0 := fun heq ↦ by
        have h1 : |y 1| < r_s := (abs_coord_le_norm y 1).trans_lt (by simpa using hy)
        have h2 := congrArg (· 1) heq
        simp only [PiLp.sub_apply, planarPt_one_apply, PiLp.zero_apply] at h2
        linarith [(abs_lt.mp h1).2]
      exact ((contDiffAt_outgoingGreen hk₀ hne).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
    have heq : traceGreenDerivInd k₀ r_s r_M 0 x =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s).indicator
          (fun y ↦ outgoingGreen k₀ (planarPt x r_M - y)) := by
      ext y; simp [traceGreenDerivInd, traceGreenKernel]
    rw [heq]
    exact (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      (hc.aestronglyMeasurable measurableSet_ball)
  | m + 1, x => by
    have ih := aestronglyMeasurable_traceGreenDerivInd hk₀ hrsM m
    let _inst : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    exact aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
      (fun t ↦ ((ih (x + t)).sub (ih x)).const_smul t⁻¹)
      (Filter.Eventually.of_forall fun r' ↦
        (hasDerivAt_traceGreenDerivInd hk₀ hrsM m x r').tendsto_slope_zero_right)

private lemma aestronglyMeasurable_traceGreenDerivInd_mul {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw : AEStronglyMeasurable w volume) (m : ℕ) (x : ℝ) :
    AEStronglyMeasurable (fun r' ↦ traceGreenDerivInd k₀ r_s r_M m x r' * w r') volume :=
  (aestronglyMeasurable_traceGreenDerivInd hk₀ hrsM m x).mul hw

/-- Smoothness (`C^∞(ℝ)`) and temperate growth (`Function.HasTemperateGrowth`) of the measurement
line trace `v(r₁) = u(r₁, r_M)` of `bornScatteredWave k₀ f uInc` when `0 < k₀`, `r_s < r_M`,
`f ∈ L²(ℝ²)` vanishes a.e. outside `B_{r_s}(0)`, and `uInc` is bounded measurable. -/
theorem hasTemperateGrowth_measurementTrace_bornScatteredWave {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) {f uInc : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    (hu_meas : AEStronglyMeasurable uInc volume) (hu_bdd : ∃ M : ℝ, ∀ r', ‖uInc r'‖ ≤ M) :
    Function.HasTemperateGrowth (measurementTrace (bornScatteredWave k₀ f uInc) r_M) := by
  by_cases hrs : 0 < r_s
  · have hw_int : Integrable (fun r' ↦ f r' * uInc r') volume :=
      integrable_mul_of_memLp_two_of_ae_ball hf hsupp hu_meas hu_bdd
    let v_m : ℕ → ℝ → ℂ := fun m x ↦
      ∫ r' : EuclideanSpace ℝ (Fin 2), traceGreenDerivInd k₀ r_s r_M m x r' * (f r' * uInc r')
    have hv0 : measurementTrace (bornScatteredWave k₀ f uInc) r_M = v_m 0 := by
      ext x; rw [measurementTrace_apply, bornScatteredWave_def]
      refine integral_congr_ae (hsupp.mono fun r' hr' ↦ ?_)
      dsimp only [v_m, traceGreenDerivInd, traceGreenKernel]
      by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
      · simp [hmem, mul_assoc]
      · simp [hmem, hr' hmem]
    have hderiv_m : ∀ (m : ℕ) (x₀ : ℝ), HasDerivAt (v_m m) (v_m (m + 1) x₀) x₀ := fun m x₀ ↦ by
      obtain ⟨K₀, M₀, _, hb₀⟩ := exists_norm_iteratedDeriv_traceKernel_le hk₀ hrs hrsM m
      obtain ⟨K₁, M₁, hM₁, hb₁⟩ := exists_norm_iteratedDeriv_traceKernel_le hk₀ hrs hrsM (m + 1)
      set R : ℝ := 2 + ‖x₀‖
      have hball : ∀ x ∈ Metric.ball x₀ 1, 1 + ‖x‖ ≤ R := fun x hx ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have htri : |x| ≤ |x - x₀| + |x₀| := by simpa using abs_add_le (x - x₀) x₀
        simp only [R, Real.norm_eq_abs]; linarith
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball x₀ 1)
        (F := fun x r' ↦ traceGreenDerivInd k₀ r_s r_M m x r' * (f r' * uInc r'))
        (F' := fun x r' ↦ traceGreenDerivInd k₀ r_s r_M (m + 1) x r' * (f r' * uInc r'))
        (bound := fun r' ↦ (M₁ * R ^ K₁) * ‖f r' * uInc r'‖) (Metric.ball_mem_nhds x₀ zero_lt_one)
        (Filter.Eventually.of_forall
          (aestronglyMeasurable_traceGreenDerivInd_mul hk₀ hrsM hw_int.1 m))
        ?_ (aestronglyMeasurable_traceGreenDerivInd_mul hk₀ hrsM hw_int.1 (m + 1) x₀) ?_
        (hw_int.norm.const_mul _)
        (Filter.Eventually.of_forall fun r' x _ ↦
          (hasDerivAt_traceGreenDerivInd hk₀ hrsM m x r').mul_const (f r' * uInc r'))).2
      · refine (hw_int.norm.const_mul (M₀ * (1 + ‖x₀‖) ^ K₀)).mono'
          (aestronglyMeasurable_traceGreenDerivInd_mul hk₀ hrsM hw_int.1 m x₀)
          (Filter.Eventually.of_forall fun r' ↦ ?_)
        dsimp only [traceGreenDerivInd]; rw [norm_mul]
        by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
        · rw [Set.indicator_of_mem hmem]
          exact mul_le_mul_of_nonneg_right (hb₀ r' hmem x₀) (norm_nonneg _)
        · rw [Set.indicator_of_notMem hmem, norm_zero, zero_mul]; positivity
      · refine Filter.Eventually.of_forall fun r' x hx ↦ ?_
        dsimp only [traceGreenDerivInd]; rw [norm_mul]
        by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
        · rw [Set.indicator_of_mem hmem]
          exact mul_le_mul_of_nonneg_right ((hb₁ r' hmem x).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hball x hx) K₁) hM₁))
            (norm_nonneg _)
        · rw [Set.indicator_of_notMem hmem, norm_zero, zero_mul]; positivity
    have hiter : ∀ m : ℕ, iteratedDeriv m (v_m 0) = v_m m := fun m ↦ by
      induction m with
      | zero => simp [iteratedDeriv_zero]
      | succ m ih => ext x; rw [iteratedDeriv_succ, ih, (hderiv_m m x).deriv]
    have hcd_v : ContDiff ℝ ∞ (v_m 0) := by
      rw [contDiff_iff_iteratedDeriv]
      refine ⟨fun m _ ↦ ?_, fun m _ ↦ ?_⟩
      · rw [hiter m]; exact continuous_iff_continuousAt.mpr fun x ↦ (hderiv_m m x).continuousAt
      · rw [hiter m]; exact fun x ↦ (hderiv_m m x).differentiableAt
    rw [hv0]; refine ⟨hcd_v, fun n ↦ ?_⟩
    obtain ⟨K, M, _, hb⟩ := exists_norm_iteratedDeriv_traceKernel_le hk₀ hrs hrsM n
    refine ⟨K, M * ∫ r', ‖f r' * uInc r'‖, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter n]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ r' : EuclideanSpace ℝ (Fin 2),
        ‖traceGreenDerivInd k₀ r_s r_M n x r' * (f r' * uInc r')‖ ≤
          (M * (1 + ‖x‖) ^ K) * ‖f r' * uInc r'‖ := fun r' ↦ by
      dsimp only [traceGreenDerivInd]; rw [norm_mul]
      by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
      · rw [Set.indicator_of_mem hmem]
        exact mul_le_mul_of_nonneg_right (hb r' hmem x) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hmem, norm_zero, zero_mul]; positivity
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hw_int.norm.const_mul _) (Filter.Eventually.of_forall hle)).trans_eq
      (by rw [integral_const_mul]; ring)
  · have hemp : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s = ∅ :=
      Metric.ball_eq_empty.mpr (not_lt.mp hrs)
    have hzero : measurementTrace (bornScatteredWave k₀ f uInc) r_M = 0 := by
      ext r₁; rw [measurementTrace_apply, bornScatteredWave_def, Pi.zero_apply]
      refine integral_eq_zero_of_ae (hsupp.mono fun r' hr' ↦ ?_)
      rw [hemp] at hr'; simp [hr' (Set.notMem_empty r')]
    rw [hzero]; exact Function.HasTemperateGrowth.zero

/-- Smoothness (`ContDiff ℝ ∞`) of the measurement-line trace of `bornScatteredWave`. -/
theorem contDiff_measurementTrace_bornScatteredWave {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) {f uInc : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    (hu_meas : AEStronglyMeasurable uInc volume) (hu_bdd : ∃ M : ℝ, ∀ r', ‖uInc r'‖ ≤ M) :
    ContDiff ℝ ∞ (measurementTrace (bornScatteredWave k₀ f uInc) r_M) :=
  (hasTemperateGrowth_measurementTrace_bornScatteredWave hk₀ hrsM hf hsupp hu_meas hu_bdd).1

/-- Pointwise `(1 + |r₁|)^(-1/2)` decay bound for `measurementTrace (bornScatteredWave k₀ f uInc)`
when `0 < k₀` and `r_s < r_M`. -/
theorem exists_norm_measurementTrace_bornScatteredWave_le_rpow {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) {f uInc : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    (hu_meas : AEStronglyMeasurable uInc volume) (hu_bdd : ∃ M : ℝ, ∀ r', ‖uInc r'‖ ≤ M) :
    ∃ B ≥ 0, ∀ r₁ : ℝ,
      ‖measurementTrace (bornScatteredWave k₀ f uInc) r_M r₁‖ ≤
        B * (1 + |r₁|) ^ (-(1 / 2 : ℝ)) := by
  by_cases hrs : 0 < r_s
  · have hw_int : Integrable (fun r' ↦ f r' * uInc r') volume :=
      integrable_mul_of_memLp_two_of_ae_ball hf hsupp hu_meas hu_bdd
    set α : ℝ := min ((r_M - r_s) / (2 + 2 * r_s)) (1 / 3)
    have hα : 0 < α := lt_min (div_pos (sub_pos.mpr hrsM) (by positivity)) (by norm_num)
    obtain ⟨C, hC, hH⟩ := exists_norm_hankelH1Int_le_rpow_of_ge (mul_pos hk₀ hα)
    set C_G : ℝ := (C / 4) * (k₀ * α) ^ (-(1 / 2 : ℝ))
    have hC_G : 0 ≤ C_G := by positivity
    refine ⟨C_G * ∫ r', ‖f r' * uInc r'‖,
      mul_nonneg hC_G (integral_nonneg fun _ ↦ norm_nonneg _), fun r₁ ↦ ?_⟩
    rw [measurementTrace_apply, bornScatteredWave_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hae : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
        ‖outgoingGreen k₀ (planarPt r₁ r_M - r') * f r' * uInc r'‖ ≤
          (C_G * (1 + |r₁|) ^ (-(1 / 2 : ℝ))) * ‖f r' * uInc r'‖ := by
      refine hsupp.mono fun r' hr' ↦ ?_
      by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
      · have hdist : k₀ * α * (1 + |r₁|) ≤ k₀ * ‖planarPt r₁ r_M - r'‖ := by
          have := norm_planarPt_sub_ge_linear hrs hrsM hmem r₁; nlinarith
        have hge : k₀ * α ≤ k₀ * ‖planarPt r₁ r_M - r'‖ :=
          (le_mul_of_one_le_right (mul_pos hk₀ hα).le
            (le_add_of_nonneg_right (abs_nonneg r₁))).trans hdist
        have hrpow : (k₀ * ‖planarPt r₁ r_M - r'‖) ^ (-(1 / 2 : ℝ)) ≤
            (k₀ * α) ^ (-(1 / 2 : ℝ)) * (1 + |r₁|) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.mul_rpow (mul_pos hk₀ hα).le (by positivity)]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hdist (by norm_num)
        have hgreen : ‖outgoingGreen k₀ (planarPt r₁ r_M - r')‖ ≤
            C_G * (1 + |r₁|) ^ (-(1 / 2 : ℝ)) := by
          rw [outgoingGreen_def, norm_mul,
            show ‖(Complex.I / 4 : ℂ)‖ = 1 / 4 by norm_num [Complex.norm_I]]
          exact ((mul_le_mul_of_nonneg_left (hH _ hge) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hC)
              (by positivity))).trans_eq (by dsimp [C_G]; ring)
        rw [mul_assoc, norm_mul]; exact mul_le_mul_of_nonneg_right hgreen (norm_nonneg _)
      · simp [hr' hmem]
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hw_int.norm.const_mul _) hae).trans_eq (by rw [integral_const_mul]; ring)
  · refine ⟨0, le_rfl, fun r₁ ↦ ?_⟩
    have hemp : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s = ∅ :=
      Metric.ball_eq_empty.mpr (not_lt.mp hrs)
    rw [measurementTrace_apply, bornScatteredWave_def]
    have hz : (∫ r' : EuclideanSpace ℝ (Fin 2),
        outgoingGreen k₀ (planarPt r₁ r_M - r') * f r' * uInc r') = 0 := by
      refine integral_eq_zero_of_ae (hsupp.mono fun r' hr' ↦ ?_)
      rw [hemp] at hr'; simp [hr' (Set.notMem_empty r')]
    simp [hz]

/-- Asymptotic bound `v(r₁) = O((1 + |r₁|)^(-1/2))` globally on `ℝ`. -/
theorem isBigO_measurementTrace_bornScatteredWave {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) {f uInc : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    (hu_meas : AEStronglyMeasurable uInc volume) (hu_bdd : ∃ M : ℝ, ∀ r', ‖uInc r'‖ ≤ M) :
    measurementTrace (bornScatteredWave k₀ f uInc) r_M =O[⊤]
      fun r₁ : ℝ ↦ (1 + |r₁|) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨B, _, hB⟩ :=
    exists_norm_measurementTrace_bornScatteredWave_le_rpow hk₀ hrsM hf hsupp hu_meas hu_bdd
  refine Asymptotics.IsBigO.of_bound B (Filter.Eventually.of_forall fun r₁ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]; exact hB r₁

/-- Uniform boundedness `∃ B ≥ 0, ∀ r₁, ‖v(r₁)‖ ≤ B` of the measurement-line trace on `ℝ`. -/
theorem exists_norm_measurementTrace_bornScatteredWave_le {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) {f uInc : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    (hu_meas : AEStronglyMeasurable uInc volume) (hu_bdd : ∃ M : ℝ, ∀ r', ‖uInc r'‖ ≤ M) :
    ∃ B ≥ 0, ∀ r₁ : ℝ, ‖measurementTrace (bornScatteredWave k₀ f uInc) r_M r₁‖ ≤ B := by
  obtain ⟨B, hB₀, hB⟩ :=
    exists_norm_measurementTrace_bornScatteredWave_le_rpow hk₀ hrsM hf hsupp hu_meas hu_bdd
  refine ⟨B, hB₀, fun r₁ ↦ (hB r₁).trans ?_⟩
  exact mul_le_of_le_one_right hB₀
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg r₁)) (by norm_num))

/-- Evaluation of the canonical tempered distribution on `𝓢'(ℝ, ℂ)` associated with the Born
measurement-line trace `v(r₁) = u(r₁, r_M)`. -/
theorem toTemperedDistribution_measurementTrace_bornScatteredWave_apply {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) {f uInc : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    (hu_meas : AEStronglyMeasurable uInc volume) (hu_bdd : ∃ M : ℝ, ∀ r', ‖uInc r'‖ ≤ M)
    (φ : 𝓢(ℝ, ℂ)) :
    ((hasTemperateGrowth_measurementTrace_bornScatteredWave hk₀ hrsM hf hsupp hu_meas
      hu_bdd).toTemperedDistribution : 𝓢'(ℝ, ℂ)) φ =
      ∫ r₁ : ℝ, φ r₁ * measurementTrace (bornScatteredWave k₀ f uInc) r_M r₁ := by simp

end BornAndTrace

/-! ### 5. Angular Fourier Transforms on Functions, Schwartz Space, and Tempered Distributions -/

section AngularFourier

/-- One-dimensional unitary angular Fourier transform
`ℱ₁ φ(k) = (√(2π))⁻¹ ∫_ℝ φ(x) exp(-i k x) dx`. -/
def angularFourier1D (φ : ℝ → ℂ) (k : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
    ∫ x : ℝ, φ x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
lemma angularFourier1D_def (φ : ℝ → ℂ) (k : ℝ) :
    angularFourier1D φ k = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ∫ x : ℝ, φ x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

/-- Bridge between `angularFourier1D` and Mathlib's `1`-dimensional Fourier transform `𝓕`:
`angularFourier1D φ k = (√(2π))⁻¹ · 𝓕 φ (k / (2π))`. -/
theorem angularFourier1D_eq_fourier (φ : ℝ → ℂ) (k : ℝ) :
    angularFourier1D φ k = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * 𝓕 φ (k / (2 * Real.pi)) := by
  rw [angularFourier1D_def, Real.fourier_real_eq_integral_exp_smul]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [smul_eq_mul, mul_comm (φ x), show (-2 * Real.pi * x * (k / (2 * Real.pi)) : ℝ) = -k * x by
    field_simp [Real.two_pi_pos.ne']]; congr 2; push_cast; ring

/-- Two-dimensional unitary angular Fourier transform
`ℱ₂ f(ξ) = (2π)⁻¹ ∫_{ℝ²} f(r) exp(-i ⟨ξ, r⟩) dr`. -/
def angularFourier2D (f : EuclideanSpace ℝ (Fin 2) → ℂ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ r : EuclideanSpace ℝ (Fin 2), f r * Complex.exp (-Complex.I * (⟪ξ, r⟫_ℝ : ℂ))
lemma angularFourier2D_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    angularFourier2D f ξ = (2 * Real.pi : ℂ)⁻¹ *
      ∫ r : EuclideanSpace ℝ (Fin 2), f r * Complex.exp (-Complex.I * (⟪ξ, r⟫_ℝ : ℂ)) := by rfl

/-- Bridge between `angularFourier2D` and Mathlib's `2`-dimensional Fourier transform `𝓕`:
`angularFourier2D f ξ = (2π)⁻¹ · 𝓕 f ((2π)⁻¹ • ξ)`. -/
theorem angularFourier2D_eq_fourier (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    angularFourier2D f ξ = (2 * Real.pi : ℂ)⁻¹ * 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [angularFourier2D_def, Real.fourier_eq']; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_); dsimp only
  rw [smul_eq_mul, mul_comm (f r), show -2 * Real.pi * ⟪r, (2 * Real.pi)⁻¹ • ξ⟫_ℝ = -⟪ξ, r⟫_ℝ by
    rw [inner_smul_right, real_inner_comm]; field_simp [Real.two_pi_pos.ne']]
  congr 2; push_cast; ring

/-- Pointwise `L¹(ℝ²)` bound `‖angularFourier2D f ξ‖ ≤ (2π)⁻¹ ∫_{ℝ²} ‖f(r)‖ dr`. -/
theorem norm_angularFourier2D_le (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖angularFourier2D f ξ‖ ≤ (2 * Real.pi)⁻¹ * ∫ r : EuclideanSpace ℝ (Fin 2), ‖f r‖ := by
  rw [angularFourier2D_eq_fourier, norm_mul, show ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by
    rw [norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_of_nonneg Real.two_pi_pos.le]]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm f _)
    (inv_nonneg.mpr Real.two_pi_pos.le)

/-- When `f ∈ L²(ℝ²)` vanishes a.e. outside `B_{r_s}(0)`, `angularFourier2D f` is `C^∞` on `ℝ²`. -/
theorem contDiff_angularFourier2D {r_s : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r = 0) :
    ContDiff ℝ ∞ (angularFourier2D f) := by
  have hf_int : Integrable f volume := integrable_of_memLp_two_of_ae_ball hf hsupp
  have hmom : ∀ (n : ℕ), (n : ℕ∞) ≤ (⊤ : ℕ∞) →
      Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖ ^ n * ‖f v‖) volume := fun n _ ↦ by
    set R : ℝ := max r_s 0
    refine (hf_int.norm.const_mul (R ^ n)).mono'
      ((continuous_norm.pow n).aestronglyMeasurable.mul hf_int.1.norm) (hsupp.mono fun r hr ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg r) n) (norm_nonneg (f r)))]
    by_cases hmem : r ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
    · have hrR : ‖r‖ ≤ R := (le_of_lt (by simpa using hmem)).trans (le_max_left r_s 0)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg r) hrR n) (norm_nonneg _)
    · rw [hr hmem, norm_zero, mul_zero, mul_zero]
  rw [funext (angularFourier2D_eq_fourier f)]
  exact contDiff_const.mul ((Real.contDiff_fourier hmom).comp (contDiff_id.const_smul _))

/-- When `f ∈ L²(ℝ²)` vanishes a.e. outside `B_{r_s}(0)`, `angularFourier2D f` belongs to
`L^∞(ℝ²)` and is uniformly bounded on `ℝ²`. -/
theorem exists_norm_angularFourier2D_le {r_s : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r = 0) :
    MemLp (angularFourier2D f) ⊤ volume ∧
      ∃ B ≥ 0, ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖angularFourier2D f ξ‖ ≤ B := by
  let B : ℝ := (2 * Real.pi)⁻¹ * ∫ r : EuclideanSpace ℝ (Fin 2), ‖f r‖
  refine ⟨memLp_top_of_bound (contDiff_angularFourier2D hf hsupp).continuous.aestronglyMeasurable B
    (Filter.Eventually.of_forall (norm_angularFourier2D_le f)),
    B, mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _),
    norm_angularFourier2D_le f⟩

/-- Continuous linear 1D angular Fourier transform `ℱ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)` on Schwartz space. -/
def angularFourierSchwartz1D : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) • ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')) : ℝ ≃L[ℝ] ℝ)).comp
    (SchwartzMap.fourierTransformCLM ℂ))
lemma angularFourierSchwartz1D_def :
    angularFourierSchwartz1D = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) •
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft
        (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')) : ℝ ≃L[ℝ] ℝ)).comp
      (SchwartzMap.fourierTransformCLM ℂ)) := by rfl

@[simp, grind =] theorem angularFourierSchwartz1D_apply (φ : 𝓢(ℝ, ℂ)) (k : ℝ) :
    angularFourierSchwartz1D φ k = angularFourier1D φ k := by
  rw [angularFourierSchwartz1D_def, angularFourier1D_eq_fourier]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
    ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm k]

/-- Continuous linear 1D angular Fourier transform `ℱ : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ)` on tempered
distributions defined by duality `(ℱ w)[φ] = w[ℱ φ]`. -/
def angularFourierTempered1D : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ angularFourierSchwartz1D
lemma angularFourierTempered1D_def :
    angularFourierTempered1D = PointwiseConvergenceCLM.precomp ℂ angularFourierSchwartz1D := by rfl

@[simp, grind =] theorem angularFourierTempered1D_apply (w : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    angularFourierTempered1D w φ = w (angularFourierSchwartz1D φ) := by
  rw [angularFourierTempered1D_def]; rfl

/-- Uniqueness of the distributional angular Fourier transform: `angularFourierTempered1D w` is the
unique tempered distribution `u ∈ 𝓢'(ℝ, ℂ)` satisfying `u φ = w (angularFourierSchwartz1D φ)` for
every Schwartz function `φ ∈ 𝓢(ℝ, ℂ)`. -/
theorem eq_angularFourierTempered1D_of_forall_apply {w u : 𝓢'(ℝ, ℂ)}
    (h : ∀ φ : 𝓢(ℝ, ℂ), u φ = w (angularFourierSchwartz1D φ)) :
    u = angularFourierTempered1D w := by ext φ; rw [h φ, angularFourierTempered1D_apply]

/-- Distributional angular Fourier transform of a temperate-growth function `v : ℝ → ℂ` evaluated on
a Schwartz test function `φ ∈ 𝓢(ℝ, ℂ)`: `(ℱ v)[φ] = ∫_ℝ (ℱ₁ φ)(x) v(x) dx`. -/
theorem angularFourierTempered1D_toTemperedDistribution_apply {v : ℝ → ℂ}
    (hv : v.HasTemperateGrowth) (φ : 𝓢(ℝ, ℂ)) :
    angularFourierTempered1D (hv.toTemperedDistribution : 𝓢'(ℝ, ℂ)) φ =
      ∫ x : ℝ, angularFourier1D φ x * v x := by
  rw [angularFourierTempered1D_apply]; simp [angularFourierSchwartz1D_apply]

end AngularFourier

end Papers.arxiv_2403_16835
