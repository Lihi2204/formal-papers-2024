module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application of MUSIC
   algorithm in real-world microwave imaging of unknown anomalies from scattering matrix",
   arXiv:2411.07460, https://arxiv.org/abs/2411.07460v1, DOI:
   https://doi.org/10.1016/j.ymssp.2020.107501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Multipole
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Forward Electromagnetic Scattering, Cylindrical Reduction, and Scattering Matrix Representations

Forward electromagnetic scattering model and scattering-parameter representations for microwave
imaging of dielectric-conductive anomalies surrounded by a dipole antenna array (all declarations
reside in `namespace Papers.arxiv_2411_07460`):

1. **Piecewise dielectric media and wavenumbers**: piecewise permittivity `piecewisePermittivity`,
   piecewise conductivity `piecewiseConductivity`, relative complex contrast
   `dielectricContrastValue` and `dielectricContrast`, complex background wavenumber square
   `backgroundWavenumberSq`, and lossless background wavenumber `losslessWavenumber`.
2. **Three-dimensional time-harmonic Maxwell system and cylindrical $\mathrm{TM}_z$ reduction**:
   three-dimensional complex curl `complexVecCurl`, homogeneous and inhomogeneous Maxwell
   predicates `SatisfiesHomogeneousMaxwell3D` and `SatisfiesInhomogeneousMaxwell3D`, planar
   cross-section projection `planarProj3D`, cylindrical field lifts `cylindricalElectricLift` and
   `cylindricalMagneticLift`, and the equivalence
   `satisfiesHomogeneousMaxwell3D_cylindricalLift_iff_helmholtz` with the two-dimensional
   Helmholtz equation.
3. **Two-dimensional cylindrical incident dipole field**: `incidentField2D` given by
   $-(i / 4) H_0^{(1)}(k \|\mathbf{a} - \mathbf{r}\|)$, its reciprocity, strict nonvanishing away
   from the source, $C^\infty$ smoothness, two-dimensional Helmholtz equation, and three-dimensional
   lossless Maxwell lift.
4. **Scattering parameters, Born midpoint approximation, and extended-anomaly factorization**:
   complex symmetric bilinear pairing `complexDot3D`, three-dimensional scattered $S$-parameter
   `scatteredSParam3D` and anomaly-support reduction, small-anomaly criterion `IsSmallAnomaly`,
   two-dimensional Born integral `bornSParam2D`, small-anomaly rank-one approximation
   `smallAnomalySParam2D` with quantitative $O(|\Gamma| r)$ midpoint error bound
   `exists_norm_bornSParam2D_sub_smallAnomalySParam2D_le`, and extended-anomaly scattering matrix
   `extendedScatteringMatrix2D` together with its outer-product Bochner integral factorization.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2411_07460`:

* `piecewisePermittivity`, `piecewiseConductivity`, `dielectricContrastValue`,
  `dielectricContrast`, `backgroundWavenumberSq`, `losslessWavenumber`.
* `complexVecCurl`, `SatisfiesHomogeneousMaxwell3D`, `SatisfiesInhomogeneousMaxwell3D`,
  `planarProj3D`, `cylindricalElectricLift`, `cylindricalMagneticLift`,
  `satisfiesHomogeneousMaxwell3D_cylindricalLift_iff_helmholtz`,
  `satisfiesHomogeneousMaxwell3D_cylindricalLift_zero_iff_helmholtz`.
* `incidentField2D`, `incidentField2D_comm`, `incidentField2D_ne_zero`,
  `contDiffAt_incidentField2D`, `laplacian_incidentField2D_add_sq_eq_zero`,
  `satisfiesHomogeneousMaxwell3D_incidentField2D`.
* `complexDot3D`, `scatteredSParam3D`, `scatteredSParam3D_eq_setIntegral_anomaly`,
  `IsSmallAnomaly`, `bornSParam2D`, `smallAnomalySParam2D`,
  `exists_norm_bornSParam2D_sub_smallAnomalySParam2D_le`, `incidentFieldCol2D`,
  `totalFieldRow2D`, `extendedScatteringMatrix2D`,
  `extendedScatteringMatrix2D_eq_setIntegral_anomaly`,
  `extendedScatteringMatrix2D_eq_setIntegral_domain`.

## Source correspondence

* `MSSP20-1538-CLEAN.tex`:
  - Piecewise media and wavenumber (lines 197–210): `piecewisePermittivity`,
    `piecewiseConductivity`, `backgroundWavenumberSq`, `losslessWavenumber`.
  - Three-dimensional Maxwell equations (lines 211–215): `complexVecCurl`,
    `SatisfiesHomogeneousMaxwell3D`, `SatisfiesInhomogeneousMaxwell3D`.
  - Scattered $S$-parameter integral (`\label{Sparameter}`, line 222): `complexDot3D`,
    `scatteredSParam3D`, `scatteredSParam3D_eq_setIntegral_anomaly`.
  - Linearization and Born approximation (`\label{SmallAnomaly}`,
    lines 239–251): `IsSmallAnomaly`, `bornSParam2D`, `bornSParam2D_comm`.
  - Cylindrical 2D reduction and small-anomaly representation (`\label{Sparameter-Representation}`,
    lines 253–264): `planarProj3D`, `cylindricalElectricLift`, `cylindricalMagneticLift`,
    `satisfiesHomogeneousMaxwell3D_cylindricalLift_iff_helmholtz`, `incidentField2D`,
    `smallAnomalySParam2D`, `exists_norm_bornSParam2D_sub_smallAnomalySParam2D_le`.
  - Extended-anomaly scattering matrix factorization (`\label{Factorization}`, lines 290–301):
    `incidentFieldCol2D`, `totalFieldRow2D`, `extendedScatteringMatrix2D`,
    `extendedScatteringMatrix2D_eq_setIntegral_anomaly`,
    `extendedScatteringMatrix2D_eq_setIntegral_domain`.

## Formalization Notes

* **Time-harmonic sign convention between $k^2$ and Maxwell's curl equations** (`\label{sec:2}`,
  lines 210–212 vs. line 262): line 210 defines
  $k^2 = \omega^2 \mu_{\mathrm{b}}(\varepsilon_{\mathrm{b}} + i \sigma_{\mathrm{b}} / \omega)$
  under the $e^{-i \omega t}$ convention matching $H_0^{(1)}(k |\mathbf{a}_n - \mathbf{r}|)$
  in line 262, whereas line 212 writes the $e^{+i \omega t}$ curl system
  $\nabla \times \mathbf{E} = -i \omega \mu_{\mathrm{b}} \mathbf{H}$ and
  $\nabla \times \mathbf{H} = (\sigma_{\mathrm{b}} + i \omega \varepsilon_{\mathrm{b}}) \mathbf{E}$.
  Eliminating $\mathbf{H}$ from line 212 yields
  $\Delta u + \overline{k^2} u = 0$ rather than $\Delta u + k^2 u = 0$ whenever
  $\sigma_{\mathrm{b}} \neq 0$; the repaired general equivalence
  `satisfiesHomogeneousMaxwell3D_cylindricalLift_iff_helmholtz` uses
  `star (backgroundWavenumberSq angFreq μB εB σB)` (which coincides with
  `backgroundWavenumberSq angFreq μB εB 0` in the lossless case
  `satisfiesHomogeneousMaxwell3D_cylindricalLift_zero_iff_helmholtz`), and
  `exists_cylindricalLift_maxwell3D_not_helmholtz_unconjugated` exhibits a smooth plane-wave
  witness with $\omega, \mu_{\mathrm{b}}, \varepsilon_{\mathrm{b}}, \sigma_{\mathrm{b}} > 0$ and
  $\varepsilon_{\mathrm{b}} > \sigma_{\mathrm{b}} / \omega$ refuting the unconjugated equation.
* **Contrast denominator in the first line of `\label{Factorization}`** (line 294 vs. line 295):
  the $\int_{\Omega}$ expression in line 294 writes $(\sigma(\mathbf{r}) - \sigma_{\mathrm{b}}) /
  (\omega \sigma_{\mathrm{b}})$ in place of $(\sigma(\mathbf{r}) - \sigma_{\mathrm{b}}) /
  (\omega \varepsilon_{\mathrm{b}})$, whereas line 222 and the second line
  (line 295) of the same equality chain use $\omega \varepsilon_{\mathrm{b}}$. Using the consistent
  $\omega \varepsilon_{\mathrm{b}}$ contrast `dielectricContrast`, both lines of
  `\label{Factorization}` hold as proved in `extendedScatteringMatrix2D_eq_setIntegral_domain` and
  `extendedScatteringMatrix2D_eq_setIntegral_anomaly`, while
  `dielectricContrast_ne_sigmaB_denom_witness` records that the $\omega \sigma_{\mathrm{b}}$
  variant disagrees on positive physical parameters whenever $\sigma_\star \neq \sigma_{\mathrm{b}}$
  and $\varepsilon_{\mathrm{b}} \neq \sigma_{\mathrm{b}}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07460

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff Topology

/-! ### 1. Piecewise Dielectric Media, Contrast, and Background Wavenumber -/

/-- Piecewise constant permittivity equal to `εStar` inside the anomaly `Γ` and `εB` outside `Γ`. -/
def piecewisePermittivity {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (εStar εB : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @ite ℝ (r ∈ Γ) (Classical.propDecidable (r ∈ Γ)) εStar εB

lemma piecewisePermittivity_def {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (εStar εB : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    piecewisePermittivity Γ εStar εB r =
      @ite ℝ (r ∈ Γ) (Classical.propDecidable (r ∈ Γ)) εStar εB := by rfl

@[simp, grind =]
theorem piecewisePermittivity_of_mem {d : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {εStar εB : ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∈ Γ) :
    piecewisePermittivity Γ εStar εB r = εStar := by
  rw [piecewisePermittivity, ite_eq_left hr]

@[simp, grind =]
theorem piecewisePermittivity_of_notMem {d : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {εStar εB : ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∉ Γ) :
    piecewisePermittivity Γ εStar εB r = εB := by
  rw [piecewisePermittivity, ite_eq_right hr]

/-- Outside the closure `closure Γ`, `piecewisePermittivity Γ εStar εB` takes the background value
`εB`. -/
theorem piecewisePermittivity_of_notMem_closure {d : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {εStar εB : ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∉ closure Γ) :
    piecewisePermittivity Γ εStar εB r = εB :=
  piecewisePermittivity_of_notMem fun h ↦ hr (subset_closure h)

/-- Piecewise constant electrical conductivity equal to `σStar` inside `Γ` and `σB` outside `Γ`. -/
def piecewiseConductivity {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (σStar σB : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @ite ℝ (r ∈ Γ) (Classical.propDecidable (r ∈ Γ)) σStar σB

lemma piecewiseConductivity_def {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (σStar σB : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    piecewiseConductivity Γ σStar σB r =
      @ite ℝ (r ∈ Γ) (Classical.propDecidable (r ∈ Γ)) σStar σB := by rfl

@[simp, grind =]
theorem piecewiseConductivity_of_mem {d : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {σStar σB : ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∈ Γ) :
    piecewiseConductivity Γ σStar σB r = σStar := by
  rw [piecewiseConductivity, ite_eq_left hr]

@[simp, grind =]
theorem piecewiseConductivity_of_notMem {d : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {σStar σB : ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∉ Γ) :
    piecewiseConductivity Γ σStar σB r = σB := by
  rw [piecewiseConductivity, ite_eq_right hr]

/-- Outside `closure Γ`, `piecewiseConductivity Γ σStar σB` takes the background value `σB`. -/
theorem piecewiseConductivity_of_notMem_closure {d : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {σStar σB : ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∉ closure Γ) :
    piecewiseConductivity Γ σStar σB r = σB :=
  piecewiseConductivity_of_notMem fun h ↦ hr (subset_closure h)

/-- Relative complex dielectric-conductive contrast
`((ε - εB) / εB) + i ((σ - σB) / (angFreq * εB))` at angular frequency `angFreq`. -/
def dielectricContrastValue (ε σ εB σB angFreq : ℝ) : ℂ :=
  (((ε - εB) / εB : ℝ) : ℂ) + Complex.I * (((σ - σB) / (angFreq * εB) : ℝ) : ℂ)

lemma dielectricContrastValue_def (ε σ εB σB angFreq : ℝ) :
    dielectricContrastValue ε σ εB σB angFreq =
      (((ε - εB) / εB : ℝ) : ℂ) + Complex.I * (((σ - σB) / (angFreq * εB) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem dielectricContrastValue_self (εB σB angFreq : ℝ) :
    dielectricContrastValue εB σB εB σB angFreq = 0 := by
  simp [dielectricContrastValue]

/-- Spatial relative dielectric-conductive contrast of an anomaly `Γ` with parameters
`(εStar, σStar)` embedded in a homogeneous background `(εB, σB)` at angular frequency `angFreq`. -/
def dielectricContrast {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (εStar σStar εB σB angFreq : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  dielectricContrastValue
    (piecewisePermittivity Γ εStar εB r)
    (piecewiseConductivity Γ σStar σB r)
    εB σB angFreq

lemma dielectricContrast_def {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (εStar σStar εB σB angFreq : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    dielectricContrast Γ εStar σStar εB σB angFreq r =
      dielectricContrastValue
        (piecewisePermittivity Γ εStar εB r)
        (piecewiseConductivity Γ σStar σB r)
        εB σB angFreq := by rfl

@[simp, grind =]
theorem dielectricContrast_of_mem {d : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {εStar σStar εB σB angFreq : ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∈ Γ) :
    dielectricContrast Γ εStar σStar εB σB angFreq r =
      dielectricContrastValue εStar σStar εB σB angFreq := by
  simp [dielectricContrast, hr]

@[simp, grind =]
theorem dielectricContrast_of_notMem {d : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {εStar σStar εB σB angFreq : ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∉ Γ) :
    dielectricContrast Γ εStar σStar εB σB angFreq r = 0 := by
  simp [dielectricContrast, hr]

/-- Outside `closure Γ`, the spatial dielectric contrast `dielectricContrast` vanishes. -/
theorem dielectricContrast_of_notMem_closure {d : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {εStar σStar εB σB angFreq : ℝ} {r : EuclideanSpace ℝ (Fin d)} (hr : r ∉ closure Γ) :
    dielectricContrast Γ εStar σStar εB σB angFreq r = 0 :=
  dielectricContrast_of_notMem fun h ↦ hr (subset_closure h)

/-- Representation of `dielectricContrast` as the set indicator of `Γ` with constant value
`dielectricContrastValue εStar σStar εB σB angFreq`. -/
theorem dielectricContrast_eq_indicator {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (εStar σStar εB σB angFreq : ℝ) :
    dielectricContrast Γ εStar σStar εB σB angFreq =
      Γ.indicator fun _ ↦ dielectricContrastValue εStar σStar εB σB angFreq := by
  ext r
  by_cases hr : r ∈ Γ <;> simp [hr]

/-- Complex squared background wavenumber `k^2 = angFreq^2 μB (εB + i (σB / angFreq))`. -/
def backgroundWavenumberSq (angFreq μB εB σB : ℝ) : ℂ :=
  ((angFreq ^ 2 * μB : ℝ) : ℂ) * ((εB : ℂ) + Complex.I * ((σB / angFreq : ℝ) : ℂ))

lemma backgroundWavenumberSq_def (angFreq μB εB σB : ℝ) :
    backgroundWavenumberSq angFreq μB εB σB =
      ((angFreq ^ 2 * μB : ℝ) : ℂ) * ((εB : ℂ) + Complex.I * ((σB / angFreq : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem backgroundWavenumberSq_zero_conductivity (angFreq μB εB : ℝ) :
    backgroundWavenumberSq angFreq μB εB 0 = ((angFreq ^ 2 * μB * εB : ℝ) : ℂ) := by
  simp [backgroundWavenumberSq, mul_assoc]

@[simp, grind =]
theorem star_backgroundWavenumberSq (angFreq μB εB σB : ℝ) :
    star (backgroundWavenumberSq angFreq μB εB σB) =
      backgroundWavenumberSq angFreq μB εB (-σB) := by
  simp [backgroundWavenumberSq, neg_div]

/-- Real lossless background wavenumber `k = angFreq √(μB εB)`. -/
def losslessWavenumber (angFreq μB εB : ℝ) : ℝ :=
  angFreq * Real.sqrt (μB * εB)

lemma losslessWavenumber_def (angFreq μB εB : ℝ) :
    losslessWavenumber angFreq μB εB = angFreq * Real.sqrt (μB * εB) := by rfl

/-- Strict positivity of `losslessWavenumber angFreq μB εB` when `angFreq, μB, εB > 0`. -/
theorem losslessWavenumber_pos {angFreq μB εB : ℝ}
    (hω : 0 < angFreq) (hμ : 0 < μB) (hε : 0 < εB) :
    0 < losslessWavenumber angFreq μB εB :=
  mul_pos hω (Real.sqrt_pos.mpr (mul_pos hμ hε))

/-- For nonnegative permeability `0 ≤ μB` and permittivity `0 ≤ εB`, the square of
`losslessWavenumber angFreq μB εB` in `ℂ` equals `backgroundWavenumberSq angFreq μB εB 0`. -/
theorem sq_losslessWavenumber_eq_backgroundWavenumberSq {angFreq μB εB : ℝ}
    (hμ : 0 ≤ μB) (hε : 0 ≤ εB) :
    ((losslessWavenumber angFreq μB εB : ℂ)) ^ 2 = backgroundWavenumberSq angFreq μB εB 0 := by
  rw [losslessWavenumber_def, backgroundWavenumberSq_zero_conductivity]
  have hsq : (angFreq * Real.sqrt (μB * εB)) ^ 2 = angFreq ^ 2 * μB * εB := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hμ hε), mul_assoc]
  exact_mod_cast hsq

/-! ### 2. Three-Dimensional Maxwell System and Cylindrical $\mathrm{TM}_z$ 2D Reduction -/

/-- Three-dimensional complex spatial curl operator `∇ × F` on `EuclideanSpace ℝ (Fin 3)`, defined
coordinatewise via real Fréchet directional derivatives along the standard basis vectors. -/
def complexVecCurl (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ![fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 1 1) -
      fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 2 1),
    fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 2 1) -
      fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 0 1),
    fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 0 1) -
      fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 1 1)]

lemma complexVecCurl_def (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    complexVecCurl F x =
      ![fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 1 1) -
          fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 2 1),
        fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 2 1) -
          fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 0 1),
        fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 0 1) -
          fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 1 1)] := by rfl

@[simp, grind =]
theorem complexVecCurl_zero (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    complexVecCurl F x 0 =
      fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 1 1) -
        fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 2 1) := by rfl

@[simp, grind =]
theorem complexVecCurl_one (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    complexVecCurl F x 1 =
      fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 2 1) -
        fderiv ℝ (fun y ↦ F y 2) x (EuclideanSpace.single 0 1) := by rfl

@[simp, grind =]
theorem complexVecCurl_two (F : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    complexVecCurl F x 2 =
      fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 1 1) := by rfl

/-- Homogeneous three-dimensional time-harmonic Maxwell curl equations
`∇ × E = (-i angFreq μB) H` and `∇ × H = (σB + i angFreq εB) E` on a region `U ⊆ ℝ^3`. -/
def SatisfiesHomogeneousMaxwell3D (angFreq μB εB σB : ℝ)
    (E H : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ x ∈ U,
    complexVecCurl E x = (-Complex.I * (angFreq : ℂ) * (μB : ℂ)) • H x ∧
      complexVecCurl H x = ((σB : ℂ) + Complex.I * ((angFreq * εB : ℝ) : ℂ)) • E x

lemma satisfiesHomogeneousMaxwell3D_def (angFreq μB εB σB : ℝ)
    (E H : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesHomogeneousMaxwell3D angFreq μB εB σB E H U =
      ∀ x ∈ U,
        complexVecCurl E x = (-Complex.I * (angFreq : ℂ) * (μB : ℂ)) • H x ∧
          complexVecCurl H x =
            ((σB : ℂ) + Complex.I * ((angFreq * εB : ℝ) : ℂ)) • E x := by rfl

@[simp, grind =]
theorem satisfiesHomogeneousMaxwell3D_iff (angFreq μB εB σB : ℝ)
    (E H : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesHomogeneousMaxwell3D angFreq μB εB σB E H U ↔
      ∀ x ∈ U,
        complexVecCurl E x = (-Complex.I * (angFreq : ℂ) * (μB : ℂ)) • H x ∧
          complexVecCurl H x =
            ((σB : ℂ) + Complex.I * ((angFreq * εB : ℝ) : ℂ)) • E x := by rfl

/-- Inhomogeneous three-dimensional time-harmonic Maxwell curl equations on `U ⊆ ℝ^3` in the
presence of a piecewise homogeneous anomaly `Γ` with parameters `(εStar, σStar)` in a background
`(εB, σB)`. -/
def SatisfiesInhomogeneousMaxwell3D (angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 3)))
    (E H : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ x ∈ U,
    complexVecCurl E x = (-Complex.I * (angFreq : ℂ) * (μB : ℂ)) • H x ∧
      complexVecCurl H x =
        ((piecewiseConductivity Γ σStar σB x : ℂ) +
          Complex.I * ((angFreq * piecewisePermittivity Γ εStar εB x : ℝ) : ℂ)) • E x

lemma satisfiesInhomogeneousMaxwell3D_def (angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 3)))
    (E H : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesInhomogeneousMaxwell3D angFreq μB εStar σStar εB σB Γ E H U =
      ∀ x ∈ U,
        complexVecCurl E x = (-Complex.I * (angFreq : ℂ) * (μB : ℂ)) • H x ∧
          complexVecCurl H x =
            ((piecewiseConductivity Γ σStar σB x : ℂ) +
              Complex.I * ((angFreq * piecewisePermittivity Γ εStar εB x : ℝ) : ℂ)) • E x := by rfl

@[simp, grind =]
theorem satisfiesInhomogeneousMaxwell3D_iff (angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 3)))
    (E H : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ))
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesInhomogeneousMaxwell3D angFreq μB εStar σStar εB σB Γ E H U ↔
      ∀ x ∈ U,
        complexVecCurl E x = (-Complex.I * (angFreq : ℂ) * (μB : ℂ)) • H x ∧
          complexVecCurl H x =
            ((piecewiseConductivity Γ σStar σB x : ℂ) +
              Complex.I * ((angFreq * piecewisePermittivity Γ εStar εB x : ℝ) : ℂ)) • E x := by rfl

/-- On any region `U` disjoint from the anomaly `Γ`, the inhomogeneous Maxwell system agrees with
the homogeneous background Maxwell system. -/
theorem satisfiesInhomogeneousMaxwell3D_iff_homogeneous_of_disjoint
    (angFreq μB εStar σStar εB σB : ℝ)
    {Γ U : Set (EuclideanSpace ℝ (Fin 3))} (hdisj : Disjoint U Γ)
    (E H : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ)) :
    SatisfiesInhomogeneousMaxwell3D angFreq μB εStar σStar εB σB Γ E H U ↔
      SatisfiesHomogeneousMaxwell3D angFreq μB εB σB E H U := by
  simp only [satisfiesInhomogeneousMaxwell3D_iff, satisfiesHomogeneousMaxwell3D_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hxΓ : x ∉ Γ := Disjoint.notMem_of_mem_left hdisj hx
  simp [hxΓ]

/-- Continuous linear orthogonal projection `ℝ^3 →L[ℝ] ℝ^2` onto the horizontal cross-section
`(x 0, x 1)`. -/
def planarProj3D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj 0) (EuclideanSpace.single 0 (1 : ℝ)) +
    ContinuousLinearMap.smulRight (EuclideanSpace.proj 1) (EuclideanSpace.single 1 (1 : ℝ))

lemma planarProj3D_def :
    planarProj3D =
      ContinuousLinearMap.smulRight (EuclideanSpace.proj 0) (EuclideanSpace.single 0 (1 : ℝ)) +
        ContinuousLinearMap.smulRight (EuclideanSpace.proj 1)
          (EuclideanSpace.single 1 (1 : ℝ)) := by rfl

@[simp, grind =]
theorem planarProj3D_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    planarProj3D x 0 = x 0 := by
  simp [planarProj3D]

@[simp, grind =]
theorem planarProj3D_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    planarProj3D x 1 = x 1 := by
  simp [planarProj3D]

@[simp, grind =]
theorem planarProj3D_single_zero :
    planarProj3D (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [planarProj3D]

@[simp, grind =]
theorem planarProj3D_single_one :
    planarProj3D (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [planarProj3D]

@[simp, grind =]
theorem planarProj3D_single_two :
    planarProj3D (EuclideanSpace.single 2 1) = 0 := by
  ext i; fin_cases i <;> simp [planarProj3D]

private def planarEmbed2D (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1)

private lemma planarProj3D_planarEmbed2D (y : EuclideanSpace ℝ (Fin 2)) :
    planarProj3D (planarEmbed2D y) = y := by
  ext i; fin_cases i <;> simp [planarEmbed2D]

private lemma fderiv_comp_planarProj3D {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g (planarProj3D x))
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun z ↦ g (planarProj3D z)) x v = fderiv ℝ g (planarProj3D x) (planarProj3D v) := by
  have hc : HasFDerivAt (fun z ↦ g (planarProj3D z))
      ((fderiv ℝ g (planarProj3D x)).comp planarProj3D) x :=
    hg.hasFDerivAt.comp x planarProj3D.hasFDerivAt
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]

/-- Cylindrical $\mathrm{TM}_z$ electric lift `x ↦ ![0, 0, u (planarProj3D x)]` of a two-dimensional
scalar cross-section field `u : ℝ^2 → ℂ`. -/
def cylindricalElectricLift (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ![0, 0, u (planarProj3D x)]

lemma cylindricalElectricLift_def (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalElectricLift u x = ![0, 0, u (planarProj3D x)] := by rfl

@[simp, grind =]
theorem cylindricalElectricLift_zero (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalElectricLift u x 0 = 0 := by rfl

@[simp, grind =]
theorem cylindricalElectricLift_one (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalElectricLift u x 1 = 0 := by rfl

@[simp, grind =]
theorem cylindricalElectricLift_two (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalElectricLift u x 2 = u (planarProj3D x) := by rfl

/-- Cylindrical $\mathrm{TM}_z$ magnetic lift
`(i / (angFreq μB)) • ![∂_1 u (planarProj3D x), -∂_0 u (planarProj3D x), 0]` associated with a
two-dimensional scalar electric cross-section `u : ℝ^2 → ℂ`. -/
def cylindricalMagneticLift (angFreq μB : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  (Complex.I / ((angFreq * μB : ℝ) : ℂ)) •
    ![fderiv ℝ u (planarProj3D x) (EuclideanSpace.single 1 1),
      -fderiv ℝ u (planarProj3D x) (EuclideanSpace.single 0 1),
      0]

lemma cylindricalMagneticLift_def (angFreq μB : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalMagneticLift angFreq μB u x =
      (Complex.I / ((angFreq * μB : ℝ) : ℂ)) •
        ![fderiv ℝ u (planarProj3D x) (EuclideanSpace.single 1 1),
          -fderiv ℝ u (planarProj3D x) (EuclideanSpace.single 0 1),
          0] := by rfl

@[simp, grind =]
theorem cylindricalMagneticLift_zero (angFreq μB : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalMagneticLift angFreq μB u x 0 =
      (Complex.I / ((angFreq * μB : ℝ) : ℂ)) *
        fderiv ℝ u (planarProj3D x) (EuclideanSpace.single 1 1) := by rfl

@[simp, grind =]
theorem cylindricalMagneticLift_one (angFreq μB : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalMagneticLift angFreq μB u x 1 =
      (Complex.I / ((angFreq * μB : ℝ) : ℂ)) *
        (-fderiv ℝ u (planarProj3D x) (EuclideanSpace.single 0 1)) := by rfl

@[simp, grind =]
theorem cylindricalMagneticLift_two (angFreq μB : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalMagneticLift angFreq μB u x 2 = 0 := by
  simp [cylindricalMagneticLift]

private lemma complexVecCurl_cylindricalElectricLift {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u (planarProj3D x)) :
    complexVecCurl (cylindricalElectricLift u) x =
      ![fderiv ℝ u (planarProj3D x) (EuclideanSpace.single 1 1),
        -fderiv ℝ u (planarProj3D x) (EuclideanSpace.single 0 1),
        0] := by
  ext i
  fin_cases i
  · simp [complexVecCurl, cylindricalElectricLift, fderiv_comp_planarProj3D hu]
  · simp [complexVecCurl, cylindricalElectricLift, fderiv_comp_planarProj3D hu]
  · simp [complexVecCurl, cylindricalElectricLift]

private lemma complexVecCurl_cylindricalMagneticLift (angFreq μB : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiffAt ℝ 2 u (planarProj3D x)) :
    complexVecCurl (cylindricalMagneticLift angFreq μB u) x =
      ![0, 0, -(Complex.I / ((angFreq * μB : ℝ) : ℂ)) * Δ u (planarProj3D x)] := by
  set c : ℂ := Complex.I / ((angFreq * μB : ℝ) : ℂ)
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) (planarProj3D x) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hg0 : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * (-fderiv ℝ u y (EuclideanSpace.single 0 1)))
      (planarProj3D x) :=
    (hdf.clm_apply (differentiableAt_const _)).neg.const_mul c
  have hg1 : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * fderiv ℝ u y (EuclideanSpace.single 1 1))
      (planarProj3D x) :=
    (hdf.clm_apply (differentiableAt_const _)).const_mul c
  ext i
  fin_cases i
  · change complexVecCurl (cylindricalMagneticLift angFreq μB u) x 0 = 0
    rw [complexVecCurl_zero]
    simp only [cylindricalMagneticLift_two, cylindricalMagneticLift_one, fderiv_const_apply,
      zero_apply]
    rw [fderiv_comp_planarProj3D hg0, planarProj3D_single_two, map_zero, sub_zero]
  · change complexVecCurl (cylindricalMagneticLift angFreq μB u) x 1 = 0
    rw [complexVecCurl_one]
    simp only [cylindricalMagneticLift_zero, cylindricalMagneticLift_two, fderiv_const_apply,
      zero_apply]
    rw [fderiv_comp_planarProj3D hg1, planarProj3D_single_two, map_zero, sub_zero]
  · change complexVecCurl (cylindricalMagneticLift angFreq μB u) x 2 =
      -c * Δ u (planarProj3D x)
    rw [complexVecCurl_two]
    simp only [cylindricalMagneticLift_one, cylindricalMagneticLift_zero]
    rw [fderiv_comp_planarProj3D hg0, planarProj3D_single_zero,
      fderiv_comp_planarProj3D hg1, planarProj3D_single_one]
    have hd0 : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ u y (EuclideanSpace.single 0 1))
        (planarProj3D x) := hdf.clm_apply (differentiableAt_const _)
    have hd1 : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ u y (EuclideanSpace.single 1 1))
        (planarProj3D x) := hdf.clm_apply (differentiableAt_const _)
    have hmul0 : fderiv ℝ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * (-fderiv ℝ u y (EuclideanSpace.single 0 1)))
        (planarProj3D x) (EuclideanSpace.single 0 1) =
        -c * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1))
          (planarProj3D x) (EuclideanSpace.single 0 1) := by
      have h0 : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * (-fderiv ℝ u y (EuclideanSpace.single 0 1)))
          (c • -(fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1)) (planarProj3D x)))
          (planarProj3D x) :=
        ((hd0.hasFDerivAt.neg).const_mul c).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [h0.fderiv]
      simp [neg_mul]
    have hmul1 : fderiv ℝ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * fderiv ℝ u y (EuclideanSpace.single 1 1))
        (planarProj3D x) (EuclideanSpace.single 1 1) =
        c * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1))
          (planarProj3D x) (EuclideanSpace.single 1 1) := by
      have h1 : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * fderiv ℝ u y (EuclideanSpace.single 1 1))
          (c • fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1)) (planarProj3D x))
          (planarProj3D x) :=
        (hd1.hasFDerivAt.const_mul c).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [h1.fderiv]
      simp
    rw [hmul0, hmul1,
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdf,
      Fin.sum_univ_two]
    simp only [EuclideanSpace.basisFun_apply]
    ring

/-- **Exact 3D-to-2D cylindrical Maxwell–Helmholtz equivalence**: for `angFreq ≠ 0`, `μB ≠ 0`, an
open planar domain `V ⊆ ℝ^2`, and a `C^2` scalar cross-section `u : ℝ^2 → ℂ` on `V`, the
cylindrical $\mathrm{TM}_z$ pair `(cylindricalElectricLift u, cylindricalMagneticLift angFreq μB u)`
satisfies `SatisfiesHomogeneousMaxwell3D angFreq μB εB σB` on `planarProj3D ⁻¹' V` if and only if
`Δ u y + star (backgroundWavenumberSq angFreq μB εB σB) * u y = 0` at every `y ∈ V`. -/
theorem satisfiesHomogeneousMaxwell3D_cylindricalLift_iff_helmholtz
    {angFreq μB : ℝ} (hω : angFreq ≠ 0) (hμ : μB ≠ 0) (εB σB : ℝ)
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiffOn ℝ 2 u V) :
    SatisfiesHomogeneousMaxwell3D angFreq μB εB σB
        (cylindricalElectricLift u) (cylindricalMagneticLift angFreq μB u) (planarProj3D ⁻¹' V) ↔
      ∀ y ∈ V, Δ u y + star (backgroundWavenumberSq angFreq μB εB σB) * u y = 0 := by
  have hωc : (angFreq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hμc : (μB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hωμ : ((angFreq * μB : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hω hμ)
  have hfaraday_coeff :
      (-Complex.I * (angFreq : ℂ) * (μB : ℂ)) * (Complex.I / ((angFreq * μB : ℝ) : ℂ)) = 1 := by
    push_cast
    field_simp [hωc, hμc]
    linear_combination -Complex.I_sq
  have hpoint : ∀ x ∈ planarProj3D ⁻¹' V,
      (complexVecCurl (cylindricalElectricLift u) x =
          (-Complex.I * (angFreq : ℂ) * (μB : ℂ)) • cylindricalMagneticLift angFreq μB u x ∧
        complexVecCurl (cylindricalMagneticLift angFreq μB u) x =
          ((σB : ℂ) + Complex.I * ((angFreq * εB : ℝ) : ℂ)) • cylindricalElectricLift u x) ↔
      Δ u (planarProj3D x) +
        star (backgroundWavenumberSq angFreq μB εB σB) * u (planarProj3D x) = 0 := by
    intro x hx
    have hu2 : ContDiffAt ℝ 2 u (planarProj3D x) := hu.contDiffAt (hV.mem_nhds hx)
    have hu1 : DifferentiableAt ℝ u (planarProj3D x) := hu2.differentiableAt (by simp)
    have hE : complexVecCurl (cylindricalElectricLift u) x =
        (-Complex.I * (angFreq : ℂ) * (μB : ℂ)) • cylindricalMagneticLift angFreq μB u x := by
      rw [complexVecCurl_cylindricalElectricLift hu1, cylindricalMagneticLift_def, smul_smul,
        hfaraday_coeff, one_smul]
    rw [and_iff_right hE, complexVecCurl_cylindricalMagneticLift angFreq μB hu2]
    constructor
    · intro hH
      have hH2 : -(Complex.I / ((angFreq * μB : ℝ) : ℂ)) * Δ u (planarProj3D x) =
          ((σB : ℂ) + Complex.I * ((angFreq * εB : ℝ) : ℂ)) * u (planarProj3D x) := by
        simpa using congr_fun hH 2
      have hmul := congr_arg (fun z : ℂ ↦ Complex.I * ((angFreq * μB : ℝ) : ℂ) * z) hH2
      have hlhs : Complex.I * ((angFreq * μB : ℝ) : ℂ) *
          (-(Complex.I / ((angFreq * μB : ℝ) : ℂ)) * Δ u (planarProj3D x)) =
          Δ u (planarProj3D x) := by
        field_simp [hωμ]
        linear_combination -Δ u (planarProj3D x) * Complex.I_sq
      rw [hlhs] at hmul
      rw [hmul, star_backgroundWavenumberSq, backgroundWavenumberSq_def]
      push_cast
      field_simp [hωc]
      linear_combination
        (angFreq : ℂ) ^ 2 * (μB : ℂ) * (εB : ℂ) * u (planarProj3D x) * Complex.I_sq
    · intro hhelm
      ext i
      fin_cases i
      · simp
      · simp
      · change -(Complex.I / ((angFreq * μB : ℝ) : ℂ)) * Δ u (planarProj3D x) =
          ((σB : ℂ) + Complex.I * ((angFreq * εB : ℝ) : ℂ)) * u (planarProj3D x)
        rw [eq_neg_of_add_eq_zero_left hhelm, star_backgroundWavenumberSq,
          backgroundWavenumberSq_def]
        push_cast
        field_simp [hωc, hμc]
        linear_combination -(σB : ℂ) * u (planarProj3D x) * Complex.I_sq
  rw [satisfiesHomogeneousMaxwell3D_iff]
  constructor
  · intro h y hy
    have hx : planarEmbed2D y ∈ planarProj3D ⁻¹' V := by
      simpa [planarProj3D_planarEmbed2D] using hy
    simpa [planarProj3D_planarEmbed2D] using (hpoint (planarEmbed2D y) hx).mp (h _ hx)
  · intro h x hx
    exact (hpoint x hx).mpr (h (planarProj3D x) hx)

/-- **Lossless 3D-to-2D cylindrical Maxwell–Helmholtz equivalence** (`σB = 0`): when `σB = 0`,
`SatisfiesHomogeneousMaxwell3D angFreq μB εB 0` for the cylindrical lift of `u` on
`planarProj3D ⁻¹' V` is equivalent to `Δ u y + backgroundWavenumberSq angFreq μB εB 0 * u y = 0`
for all `y ∈ V`. -/
theorem satisfiesHomogeneousMaxwell3D_cylindricalLift_zero_iff_helmholtz
    {angFreq μB : ℝ} (hω : angFreq ≠ 0) (hμ : μB ≠ 0) (εB : ℝ)
    {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiffOn ℝ 2 u V) :
    SatisfiesHomogeneousMaxwell3D angFreq μB εB 0
        (cylindricalElectricLift u) (cylindricalMagneticLift angFreq μB u) (planarProj3D ⁻¹' V) ↔
      ∀ y ∈ V, Δ u y + backgroundWavenumberSq angFreq μB εB 0 * u y = 0 := by
  simpa using satisfiesHomogeneousMaxwell3D_cylindricalLift_iff_helmholtz hω hμ εB 0 hV hu

/-- Smooth plane-wave witness with positive physical parameters `angFreq, μB, εB, σB > 0` and
`εB > σB / angFreq` whose cylindrical lift satisfies `SatisfiesHomogeneousMaxwell3D` on all of
`ℝ^3`, while `Δ u 0 + backgroundWavenumberSq angFreq μB εB σB * u 0 ≠ 0`. -/
theorem exists_cylindricalLift_maxwell3D_not_helmholtz_unconjugated :
    ∃ (angFreq μB εB σB : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ),
      0 < angFreq ∧ 0 < μB ∧ 0 < εB ∧ 0 < σB ∧ σB / angFreq < εB ∧
        ContDiff ℝ ∞ u ∧ u 0 ≠ 0 ∧
        SatisfiesHomogeneousMaxwell3D angFreq μB εB σB
          (cylindricalElectricLift u) (cylindricalMagneticLift angFreq μB u) univ ∧
        Δ u 0 + backgroundWavenumberSq angFreq μB εB σB * u 0 ≠ 0 := by
  let α : ℂ := 1 + 10 * Complex.I
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    α • (Complex.ofRealCLM.comp (EuclideanSpace.proj 0))
  let u : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ Complex.exp (L0 y)
  have hu_smooth : ContDiff ℝ ∞ u := Complex.contDiff_exp.comp L0.contDiff
  have hα_sq : α ^ 2 = -99 + 20 * Complex.I := by
    dsimp [α]
    linear_combination 100 * Complex.I_sq
  have hdf1 : ∀ y, fderiv ℝ u y = Complex.exp (L0 y) • L0 := fun y ↦
    ((Complex.hasDerivAt_exp (L0 y)).hasFDerivAt.restrictScalars ℝ |>.comp y
      L0.hasFDerivAt).fderiv.trans (by ext v; simp [mul_comm])
  have hlap : ∀ y, Δ u y = α ^ 2 * u y := fun y ↦ by
    have hdf2 : DifferentiableAt ℝ (fderiv ℝ u) y := by
      rw [funext hdf1]
      exact (hu_smooth.differentiable (by simp) y).smul (differentiableAt_const L0)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdf2,
      Fin.sum_univ_two]
    simp only [EuclideanSpace.basisFun_apply]
    have hev0 : (fun z ↦ fderiv ℝ u z (EuclideanSpace.single 0 1)) = fun z ↦ α * u z := by
      ext z
      rw [hdf1 z]
      simp [L0, u, mul_comm]
    have hev1 : (fun z ↦ fderiv ℝ u z (EuclideanSpace.single 1 1)) = fun _ ↦ 0 := by
      ext z
      rw [hdf1 z]
      simp [L0]
    rw [hev0, hev1]
    simp only [fderiv_const_apply, zero_apply, add_zero]
    have hd0 : HasFDerivAt (fun z ↦ α * u z) (α • (Complex.exp (L0 y) • L0)) y := by
      have h1 : HasFDerivAt u (Complex.exp (L0 y) • L0) y :=
        ((Complex.hasDerivAt_exp (L0 y)).hasFDerivAt.restrictScalars ℝ |>.comp y
          L0.hasFDerivAt).congr_fderiv (by ext v; simp [mul_comm])
      exact (h1.const_mul α).congr_fderiv (by ext v; simp)
    rw [hd0.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      Complex.ofRealCLM_apply, PiLp.single_apply, ite_true, Complex.ofReal_one, mul_one,
      smul_eq_mul, L0, u]
    ring
  refine ⟨1, 1, 99, 20, u, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hu_smooth, by simp [u], ?_, ?_⟩
  · have hpre : (planarProj3D ⁻¹' (univ : Set (EuclideanSpace ℝ (Fin 2)))) = univ := preimage_univ
    rw [← hpre, satisfiesHomogeneousMaxwell3D_cylindricalLift_iff_helmholtz
      one_ne_zero one_ne_zero 99 20 isOpen_univ (hu_smooth.contDiffOn.of_le (by simp))]
    intro y _
    rw [hlap y, hα_sq, star_backgroundWavenumberSq, backgroundWavenumberSq_def]
    push_cast; ring
  · rw [hlap 0, hα_sq, backgroundWavenumberSq_def]
    have hu0 : u 0 = 1 := by simp [u]
    rw [hu0]
    intro h0
    have him := congr_arg Complex.im h0
    simp at him

/-! ### 3. Two-Dimensional Cylindrical Incident Dipole Field -/

/-- Two-dimensional cylindrical incident electric field `-(i / 4) H_0^{(1)}(k dist a r)` generated
by a line/dipole source at `a` and evaluated at `r`. -/
def incidentField2D (k : ℝ) (a r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -(Complex.I / 4) * Complex.hankelH1Int 0 (k * dist a r)

lemma incidentField2D_def (k : ℝ) (a r : EuclideanSpace ℝ (Fin 2)) :
    incidentField2D k a r = -(Complex.I / 4) * Complex.hankelH1Int 0 (k * dist a r) := by rfl

private lemma incidentField2D_eq_smul_outgoingHelmholtzMultipole
    (k : ℝ) (a r : EuclideanSpace ℝ (Fin 2)) :
    incidentField2D k a r =
      (-(Complex.I / 4)) • Elasticity.outgoingHelmholtzMultipole 0 k (r - a) := by
  rw [incidentField2D_def, Elasticity.outgoingHelmholtzMultipole_def,
    Elasticity.cylindricalMultipole_apply, zpow_zero, mul_one, dist_comm a r, dist_eq_norm,
    smul_eq_mul]

/-- Spatial reciprocity symmetry `incidentField2D k a r = incidentField2D k r a` of the 2D
cylindrical incident field. -/
theorem incidentField2D_comm (k : ℝ) (a r : EuclideanSpace ℝ (Fin 2)) :
    incidentField2D k a r = incidentField2D k r a := by
  rw [incidentField2D_def, incidentField2D_def, dist_comm]

/-- For positive wavenumber `0 < k` and distinct source and observation points `a ≠ r`, the 2D
cylindrical incident field is strictly nonzero. -/
theorem incidentField2D_ne_zero {k : ℝ} (hk : 0 < k)
    {a r : EuclideanSpace ℝ (Fin 2)} (hne : a ≠ r) :
    incidentField2D k a r ≠ 0 := by
  rw [incidentField2D_def]
  refine mul_ne_zero ?_ (Complex.hankelH1Int_ne_zero 0 (mul_pos hk (dist_pos.mpr hne)))
  exact neg_ne_zero.mpr (div_ne_zero Complex.I_ne_zero (by norm_num))

/-- Smoothness (`C^∞`) of `incidentField2D k a` at every observation point `r ≠ a` for `0 < k`. -/
theorem contDiffAt_incidentField2D {k : ℝ} (hk : 0 < k)
    {a r : EuclideanSpace ℝ (Fin 2)} (hne : r ≠ a) :
    ContDiffAt ℝ ∞ (incidentField2D k a) r := by
  rw [funext (incidentField2D_eq_smul_outgoingHelmholtzMultipole k a)]
  exact ((Elasticity.contDiffAt_outgoingHelmholtzMultipole 0 hk (sub_ne_zero.mpr hne)).comp r
    (contDiffAt_id.sub contDiffAt_const)).const_smul (-(Complex.I / 4))

/-- **Two-dimensional Helmholtz equation**
`Δ (incidentField2D k a) r + k^2 * incidentField2D k a r = 0` for `0 < k` and `r ≠ a`. -/
theorem laplacian_incidentField2D_add_sq_eq_zero {k : ℝ} (hk : 0 < k)
    {a r : EuclideanSpace ℝ (Fin 2)} (hne : r ≠ a) :
    Δ (incidentField2D k a) r + (k : ℂ) ^ 2 * incidentField2D k a r = 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun y ↦ Elasticity.outgoingHelmholtzMultipole 0 k (y + -a)
  have hfun : incidentField2D k a = (-(Complex.I / 4)) • g := by
    ext y
    simpa [g, sub_eq_add_neg] using incidentField2D_eq_smul_outgoingHelmholtzMultipole k a y
  have hg2 : ContDiffAt ℝ 2 g r :=
    (((Elasticity.contDiffAt_outgoingHelmholtzMultipole 0 hk
      (by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hne)).of_le (by simp)).comp r
      (contDiffAt_id.add contDiffAt_const))
  have hlap_g : Δ g r = Δ (Elasticity.outgoingHelmholtzMultipole 0 k) (r - a) := by
    simpa [g, sub_eq_add_neg] using
      congr_fun (TauCeti.laplacian_comp_add_right
        (Elasticity.outgoingHelmholtzMultipole 0 k) (-a)) r
  have hhelm := Elasticity.laplacian_outgoingHelmholtzMultipole_add_sq_eq_zero 0 hk
    (sub_ne_zero.mpr hne)
  rw [hfun, InnerProductSpace.laplacian_smul (-(Complex.I / 4)) hg2, hlap_g]
  simp only [Pi.smul_apply, smul_eq_mul, g, ← sub_eq_add_neg]
  linear_combination -(Complex.I / 4) * hhelm

/-- For `angFreq > 0`, `μB > 0`, `εB > 0`, and lossless wavenumber
`k = losslessWavenumber angFreq μB εB`, the cylindrical $\mathrm{TM}_z$ lift of
`incidentField2D k a` satisfies the homogeneous 3D time-harmonic Maxwell equations away from the
vertical source line `{x | planarProj3D x = a}`. -/
theorem satisfiesHomogeneousMaxwell3D_incidentField2D {angFreq μB εB : ℝ}
    (hω : 0 < angFreq) (hμ : 0 < μB) (hε : 0 < εB) (a : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesHomogeneousMaxwell3D angFreq μB εB 0
      (cylindricalElectricLift (incidentField2D (losslessWavenumber angFreq μB εB) a))
      (cylindricalMagneticLift angFreq μB (incidentField2D (losslessWavenumber angFreq μB εB) a))
      {x : EuclideanSpace ℝ (Fin 3) | planarProj3D x ≠ a} := by
  set k := losslessWavenumber angFreq μB εB
  have hk : 0 < k := losslessWavenumber_pos hω hμ hε
  have hdom : {x : EuclideanSpace ℝ (Fin 3) | planarProj3D x ≠ a} = planarProj3D ⁻¹' ({a}ᶜ) := rfl
  have hu : ContDiffOn ℝ 2 (incidentField2D k a) ({a}ᶜ) := fun y hy ↦
    ((contDiffAt_incidentField2D hk hy).of_le (by simp)).contDiffWithinAt
  rw [hdom, satisfiesHomogeneousMaxwell3D_cylindricalLift_zero_iff_helmholtz hω.ne' hμ.ne' εB
    isOpen_compl_singleton hu]
  intro y hy
  rw [← sq_losslessWavenumber_eq_backgroundWavenumberSq hμ.le hε.le]
  exact laplacian_incidentField2D_add_sq_eq_zero hk hy

/-! ### 4. Scattered $S$-Parameter, Born Approximation, and Extended-Anomaly Factorization -/

/-- Complex symmetric (unconjugated) bilinear dot product `∑ i : Fin 3, u i * v i` on `ℂ^3` used in
electromagnetic reciprocity and scattering-parameter integral representations. -/
def complexDot3D (u v : Fin 3 → ℂ) : ℂ :=
  ∑ i : Fin 3, u i * v i

lemma complexDot3D_def (u v : Fin 3 → ℂ) :
    complexDot3D u v = ∑ i : Fin 3, u i * v i := by rfl

/-- Symmetry of the unconjugated complex bilinear dot product `complexDot3D`. -/
theorem complexDot3D_comm (u v : Fin 3 → ℂ) :
    complexDot3D u v = complexDot3D v u := by
  simp_rw [complexDot3D_def, mul_comm]

@[simp, grind =]
theorem complexDot3D_cylindricalElectricLift (u v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    complexDot3D (cylindricalElectricLift u x) (cylindricalElectricLift v x) =
      u (planarProj3D x) * v (planarProj3D x) := by
  simp [complexDot3D, Fin.sum_univ_three, cylindricalElectricLift]

/-- Three-dimensional scattered $S$-parameter volume integral over `Ω ⊆ ℝ^3` induced by an anomaly
`Γ` with parameters `(εStar, σStar)` in background `(εB, σB, μB)` at angular frequency `angFreq`. -/
def scatteredSParam3D (angFreq μB εStar σStar εB σB : ℝ)
    (Γ Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (Einc Etot : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ)) : ℂ :=
  (Complex.I * backgroundWavenumberSq angFreq μB εB σB / (4 * (angFreq : ℂ) * (μB : ℂ))) *
    ∫ r in Ω, dielectricContrast Γ εStar σStar εB σB angFreq r * complexDot3D (Einc r) (Etot r)

lemma scatteredSParam3D_def (angFreq μB εStar σStar εB σB : ℝ)
    (Γ Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (Einc Etot : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ)) :
    scatteredSParam3D angFreq μB εStar σStar εB σB Γ Ω Einc Etot =
      (Complex.I * backgroundWavenumberSq angFreq μB εB σB / (4 * (angFreq : ℂ) * (μB : ℂ))) *
        ∫ r in Ω, dielectricContrast Γ εStar σStar εB σB angFreq r *
          complexDot3D (Einc r) (Etot r) := by rfl

/-- Support reduction of `scatteredSParam3D`: when `Γ ⊆ Ω` and `MeasurableSet Γ`, the integral over
`Ω` reduces to an integral over the anomaly `Γ` multiplied by the constant contrast
`dielectricContrastValue εStar σStar εB σB angFreq`. -/
theorem scatteredSParam3D_eq_setIntegral_anomaly (angFreq μB εStar σStar εB σB : ℝ)
    {Γ Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΓΩ : Γ ⊆ Ω) (hΓ : MeasurableSet Γ)
    (Einc Etot : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℂ)) :
    scatteredSParam3D angFreq μB εStar σStar εB σB Γ Ω Einc Etot =
      (Complex.I * backgroundWavenumberSq angFreq μB εB σB / (4 * (angFreq : ℂ) * (μB : ℂ))) *
        dielectricContrastValue εStar σStar εB σB angFreq *
        ∫ r in Γ, complexDot3D (Einc r) (Etot r) := by
  rw [scatteredSParam3D_def]
  have hind : (fun r ↦
      dielectricContrast Γ εStar σStar εB σB angFreq r * complexDot3D (Einc r) (Etot r)) =
      Γ.indicator fun r ↦
        dielectricContrastValue εStar σStar εB σB angFreq * complexDot3D (Einc r) (Etot r) := by
    ext r
    by_cases hr : r ∈ Γ <;> simp [hr]
  rw [hind, setIntegral_indicator hΓ, inter_eq_self_of_subset_right hΓΩ, integral_const_mul]
  ring

/-- Small-anomaly phase-shift criterion `(√(εStar / εB) - 1) * rad < wavelength / 4` justifying the
Born linearization for an anomaly of characteristic radius `rad`. -/
def IsSmallAnomaly (εStar εB rad wavelength : ℝ) : Prop :=
  (Real.sqrt (εStar / εB) - 1) * rad < wavelength / 4

lemma isSmallAnomaly_def (εStar εB rad wavelength : ℝ) :
    IsSmallAnomaly εStar εB rad wavelength =
      ((Real.sqrt (εStar / εB) - 1) * rad < wavelength / 4) := by rfl

@[simp, grind =]
theorem isSmallAnomaly_iff (εStar εB rad wavelength : ℝ) :
    IsSmallAnomaly εStar εB rad wavelength ↔
      (Real.sqrt (εStar / εB) - 1) * rad < wavelength / 4 := by rfl

/-- Two-dimensional Born-approximated scattered $S$-parameter integral over a planar cross-section
`Γ ⊆ ℝ^2` between antennas at `am` and `an`. -/
def bornSParam2D (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (am an : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I * (k : ℂ) ^ 2 / (4 * (angFreq : ℂ) * (μB : ℂ))) *
    dielectricContrastValue εStar σStar εB σB angFreq *
    ∫ r in Γ, incidentField2D k an r * incidentField2D k am r

lemma bornSParam2D_def (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (am an : EuclideanSpace ℝ (Fin 2)) :
    bornSParam2D k angFreq μB εStar σStar εB σB Γ am an =
      (Complex.I * (k : ℂ) ^ 2 / (4 * (angFreq : ℂ) * (μB : ℂ))) *
        dielectricContrastValue εStar σStar εB σB angFreq *
        ∫ r in Γ, incidentField2D k an r * incidentField2D k am r := by rfl

/-- Rank-one midpoint small-anomaly approximation to `bornSParam2D` for a planar anomaly `Γ`
centered at `rStar`. -/
def smallAnomalySParam2D (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (rStar am an : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I * (k : ℂ) ^ 2 * (MeasureTheory.volume.real Γ : ℂ) /
      (4 * (angFreq : ℂ) * (μB : ℂ))) *
    dielectricContrastValue εStar σStar εB σB angFreq *
    incidentField2D k an rStar * incidentField2D k am rStar

lemma smallAnomalySParam2D_def (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (rStar am an : EuclideanSpace ℝ (Fin 2)) :
    smallAnomalySParam2D k angFreq μB εStar σStar εB σB Γ rStar am an =
      (Complex.I * (k : ℂ) ^ 2 * (MeasureTheory.volume.real Γ : ℂ) /
          (4 * (angFreq : ℂ) * (μB : ℂ))) *
        dielectricContrastValue εStar σStar εB σB angFreq *
        incidentField2D k an rStar * incidentField2D k am rStar := by rfl

/-- Reciprocity symmetry of `bornSParam2D` under swapping receiver `am` and transmitter `an`. -/
theorem bornSParam2D_comm (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (am an : EuclideanSpace ℝ (Fin 2)) :
    bornSParam2D k angFreq μB εStar σStar εB σB Γ am an =
      bornSParam2D k angFreq μB εStar σStar εB σB Γ an am := by
  simp_rw [bornSParam2D_def, mul_comm (incidentField2D k an _)]

/-- Reciprocity symmetry of `smallAnomalySParam2D` under swapping `am` and `an`. -/
theorem smallAnomalySParam2D_comm (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (rStar am an : EuclideanSpace ℝ (Fin 2)) :
    smallAnomalySParam2D k angFreq μB εStar σStar εB σB Γ rStar am an =
      smallAnomalySParam2D k angFreq μB εStar σStar εB σB Γ rStar an am := by
  rw [smallAnomalySParam2D_def, smallAnomalySParam2D_def]
  ring

/-- **Quantitative midpoint small-anomaly approximation bound**: for `0 < k`, `0 ≤ rad₀`, and
antenna locations `an`, `am` strictly outside `closedBall rStar rad₀`, there exists a Lipschitz
constant `L ≥ 0` independent of `Γ` and `rad` such that for every `0 ≤ rad ≤ rad₀` and every
measurable anomaly `Γ ⊆ closedBall rStar rad`,
`‖bornSParam2D ... - smallAnomalySParam2D ...‖ ≤ L * volume.real Γ * rad`. -/
theorem exists_norm_bornSParam2D_sub_smallAnomalySParam2D_le
    {k : ℝ} (hk : 0 < k) (angFreq μB εStar σStar εB σB : ℝ)
    {rStar am an : EuclideanSpace ℝ (Fin 2)} {rad₀ : ℝ}
    (hrad₀ : 0 ≤ rad₀) (han : rad₀ < dist an rStar) (ham : rad₀ < dist am rStar) :
    ∃ L ≥ 0, ∀ ⦃rad : ℝ⦄, 0 ≤ rad → rad ≤ rad₀ →
      ∀ ⦃Γ : Set (EuclideanSpace ℝ (Fin 2))⦄, MeasurableSet Γ →
        Γ ⊆ Metric.closedBall rStar rad →
        ‖bornSParam2D k angFreq μB εStar σStar εB σB Γ am an -
            smallAnomalySParam2D k angFreq μB εStar σStar εB σB Γ rStar am an‖ ≤
          L * MeasureTheory.volume.real Γ * rad := by
  let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall rStar rad₀
  let Φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun r ↦ incidentField2D k an r * incidentField2D k am r
  let pref : ℂ :=
    (Complex.I * (k : ℂ) ^ 2 / (4 * (angFreq : ℂ) * (μB : ℂ))) *
      dielectricContrastValue εStar σStar εB σB angFreq
  have hne_an : ∀ r ∈ K₀, r ≠ an := fun r hr h ↦ by
    subst h
    exact not_le_of_gt han (mem_closedBall.mp hr)
  have hne_am : ∀ r ∈ K₀, r ≠ am := fun r hr h ↦ by
    subst h
    exact not_le_of_gt ham (mem_closedBall.mp hr)
  have hΦ_smooth : ∀ r ∈ K₀, ContDiffAt ℝ ∞ Φ r := fun r hr ↦
    (contDiffAt_incidentField2D hk (hne_an r hr)).mul
      (contDiffAt_incidentField2D hk (hne_am r hr))
  have hΦ_diff : ∀ r ∈ K₀, DifferentiableAt ℝ Φ r := fun r hr ↦
    (hΦ_smooth r hr).differentiableAt (by simp)
  have hΦ_fderiv_cont : ContinuousOn (fun r ↦ ‖fderiv ℝ Φ r‖) K₀ := fun r hr ↦
    (((hΦ_smooth r hr).fderiv_right (m := 0) (by simp)).continuousAt).norm.continuousWithinAt
  obtain ⟨rMax, _, hrMax⟩ := (isCompact_closedBall rStar rad₀).exists_isMaxOn
    ⟨rStar, mem_closedBall_self hrad₀⟩ hΦ_fderiv_cont
  let M : ℝ := max ‖fderiv ℝ Φ rMax‖ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ r ∈ K₀, ‖fderiv ℝ Φ r‖ ≤ M := fun r hr ↦
    (hrMax hr).trans (le_max_left _ _)
  have hlip : ∀ r ∈ K₀, ‖Φ r - Φ rStar‖ ≤ M * dist r rStar := fun r hr ↦ by
    simpa [dist_eq_norm] using
      (convex_closedBall rStar rad₀).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx ↦ hΦ_diff x hx) hM_bound (mem_closedBall_self hrad₀) hr
  have hΦ_cont : ContinuousOn Φ K₀ := fun r hr ↦
    (hΦ_diff r hr).continuousAt.continuousWithinAt
  have hΦ_int_K₀ : IntegrableOn Φ K₀ :=
    hΦ_cont.integrableOn_compact (isCompact_closedBall rStar rad₀)
  refine ⟨‖pref‖ * M, mul_nonneg (norm_nonneg _) hM_nonneg,
    fun rad _ hrad_le Γ _ hΓ_sub ↦ ?_⟩
  have hΓ_K₀ : Γ ⊆ K₀ := hΓ_sub.trans (closedBall_subset_closedBall hrad_le)
  have hvol_lt : volume Γ < ⊤ :=
    (measure_mono hΓ_K₀).trans_lt measure_closedBall_lt_top
  have hΦ_int_Γ : IntegrableOn Φ Γ := hΦ_int_K₀.mono_set hΓ_K₀
  have hconst_int_Γ : IntegrableOn (fun _ ↦ Φ rStar) Γ :=
    integrableOn_const (hs := hvol_lt.ne)
  have hdiff_eq :
      bornSParam2D k angFreq μB εStar σStar εB σB Γ am an -
        smallAnomalySParam2D k angFreq μB εStar σStar εB σB Γ rStar am an =
        pref * ∫ r in Γ, (Φ r - Φ rStar) := by
    have hconst : ∫ _ in Γ, Φ rStar = (volume.real Γ : ℂ) * Φ rStar := by
      rw [setIntegral_const, Complex.real_smul]
    have hsmall : smallAnomalySParam2D k angFreq μB εStar σStar εB σB Γ rStar am an =
        pref * ((volume.real Γ : ℂ) * Φ rStar) := by
      dsimp only [smallAnomalySParam2D, pref, Φ]
      ring
    rw [bornSParam2D_def, hsmall, ← hconst, ← mul_sub, ← integral_sub hΦ_int_Γ hconst_int_Γ]
  rw [hdiff_eq, norm_mul]
  have hint_norm : ‖∫ r in Γ, (Φ r - Φ rStar)‖ ≤ (M * rad) * volume.real Γ := by
    refine norm_setIntegral_le_of_norm_le_const hvol_lt fun r hr ↦ ?_
    exact (hlip r (hΓ_K₀ hr)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp (hΓ_sub hr)) hM_nonneg)
  calc
    ‖pref‖ * ‖∫ r in Γ, (Φ r - Φ rStar)‖ ≤ ‖pref‖ * ((M * rad) * volume.real Γ) :=
      mul_le_mul_of_nonneg_left hint_norm (norm_nonneg _)
    _ = ‖pref‖ * M * volume.real Γ * rad := by ring

/-- Column matrix `𝔼_inc(r) ∈ Matrix (Fin N) (Fin 1) ℂ` of 2D incident field values across an
`N`-antenna array `a`. -/
def incidentFieldCol2D {N : ℕ} (k : ℝ) (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (r : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin N) (Fin 1) ℂ :=
  Matrix.of fun m _ ↦ incidentField2D k (a m) r

lemma incidentFieldCol2D_def {N : ℕ} (k : ℝ) (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (r : EuclideanSpace ℝ (Fin 2)) :
    incidentFieldCol2D k a r = Matrix.of fun m _ ↦ incidentField2D k (a m) r := by rfl

@[simp, grind =]
theorem incidentFieldCol2D_apply {N : ℕ} (k : ℝ) (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (r : EuclideanSpace ℝ (Fin 2)) (m : Fin N) (j : Fin 1) :
    incidentFieldCol2D k a r m j = incidentField2D k (a m) r := by rfl

/-- Row matrix `𝔼_tot(r) ∈ Matrix (Fin 1) (Fin N) ℂ` of 2D total field `z`-components across an
`N`-antenna array. -/
def totalFieldRow2D {N : ℕ} (EtotZ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 1) (Fin N) ℂ :=
  Matrix.of fun _ n ↦ EtotZ n r

lemma totalFieldRow2D_def {N : ℕ} (EtotZ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    totalFieldRow2D EtotZ r = Matrix.of fun _ n ↦ EtotZ n r := by rfl

@[simp, grind =]
theorem totalFieldRow2D_apply {N : ℕ} (EtotZ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) (n : Fin N) :
    totalFieldRow2D EtotZ r i n = EtotZ n r := by rfl

@[simp, grind =]
theorem incidentFieldCol2D_mul_totalFieldRow2D_apply {N : ℕ} (k : ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (EtotZ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) (m n : Fin N) :
    (incidentFieldCol2D k a r * totalFieldRow2D EtotZ r) m n =
      incidentField2D k (a m) r * EtotZ n r := by
  simp [Matrix.mul_apply]

/-- Two-dimensional `N × N` scattering matrix `extendedScatteringMatrix2D` for an arbitrary
(possibly extended) planar anomaly `Γ ⊆ ℝ^2`. -/
def extendedScatteringMatrix2D {N : ℕ} (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (EtotZ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦
    (Complex.I * (k : ℂ) ^ 2 / (4 * (angFreq : ℂ) * (μB : ℂ))) *
      dielectricContrastValue εStar σStar εB σB angFreq *
      ∫ r in Γ, incidentField2D k (a m) r * EtotZ n r

lemma extendedScatteringMatrix2D_def {N : ℕ} (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (EtotZ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ) :
    extendedScatteringMatrix2D k angFreq μB εStar σStar εB σB Γ a EtotZ =
      Matrix.of fun m n ↦
        (Complex.I * (k : ℂ) ^ 2 / (4 * (angFreq : ℂ) * (μB : ℂ))) *
          dielectricContrastValue εStar σStar εB σB angFreq *
          ∫ r in Γ, incidentField2D k (a m) r * EtotZ n r := by rfl

@[simp, grind =]
theorem extendedScatteringMatrix2D_apply {N : ℕ} (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (EtotZ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ) (m n : Fin N) :
    extendedScatteringMatrix2D k angFreq μB εStar σStar εB σB Γ a EtotZ m n =
      (Complex.I * (k : ℂ) ^ 2 / (4 * (angFreq : ℂ) * (μB : ℂ))) *
        dielectricContrastValue εStar σStar εB σB angFreq *
        ∫ r in Γ, incidentField2D k (a m) r * EtotZ n r := by rfl

/-- Under the Born replacement `EtotZ n = incidentField2D k (a n)`, each entry of
`extendedScatteringMatrix2D` reduces to `bornSParam2D`. -/
theorem extendedScatteringMatrix2D_born_apply {N : ℕ} (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (a : Fin N → EuclideanSpace ℝ (Fin 2)) (m n : Fin N) :
    extendedScatteringMatrix2D k angFreq μB εStar σStar εB σB Γ a
        (fun j r ↦ incidentField2D k (a j) r) m n =
      bornSParam2D k angFreq μB εStar σStar εB σB Γ (a m) (a n) := by
  rw [extendedScatteringMatrix2D_apply, bornSParam2D_comm, bornSParam2D_def]

section MatrixIntegralFactorization

open scoped Matrix.Norms.Elementwise

private def matrixOfProdLI {N : ℕ} :
    (Fin N × Fin N → ℂ) →ₗᵢ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun g := Matrix.of fun m n ↦ g (m, n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' g := le_antisymm
    ((Matrix.norm_le_iff (norm_nonneg g)).mpr fun m n ↦ norm_le_pi_norm g (m, n))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun p ↦
      Matrix.norm_apply_le_norm (Matrix.of fun m n ↦ g (m, n)) (i := p.1) (j := p.2))

/-- **Matrix-valued Bochner integral factorization over `Γ`**: when every entry product
`r ↦ incidentField2D k (a m) r * EtotZ n r` is integrable on `Γ`, `extendedScatteringMatrix2D`
equals the scaled matrix Bochner integral of the rank-one outer product
`incidentFieldCol2D k a r * totalFieldRow2D EtotZ r` over `Γ`. -/
theorem extendedScatteringMatrix2D_eq_setIntegral_anomaly {N : ℕ}
    (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (EtotZ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hint : ∀ m n : Fin N, IntegrableOn (fun r ↦ incidentField2D k (a m) r * EtotZ n r) Γ) :
    extendedScatteringMatrix2D k angFreq μB εStar σStar εB σB Γ a EtotZ =
      ((Complex.I * (k : ℂ) ^ 2 / (4 * (angFreq : ℂ) * (μB : ℂ))) *
        dielectricContrastValue εStar σStar εB σB angFreq) •
        ∫ r in Γ, incidentFieldCol2D k a r * totalFieldRow2D EtotZ r := by
  let F : EuclideanSpace ℝ (Fin 2) → Fin N × Fin N → ℂ :=
    fun r p ↦ incidentField2D k (a p.1) r * EtotZ p.2 r
  have hF_int : Integrable F (volume.restrict Γ) :=
    integrable_pi_iff.mpr fun p ↦ hint p.1 p.2
  have hfn : (fun r ↦ incidentFieldCol2D k a r * totalFieldRow2D EtotZ r) =
      fun r ↦ matrixOfProdLI (F r) := by
    ext r m n
    exact incidentFieldCol2D_mul_totalFieldRow2D_apply k a EtotZ r m n
  rw [hfn, matrixOfProdLI.integral_comp_comm]
  ext m n
  have heval :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin N ↦ ℂ) (m, n)).integral_comp_comm
      hF_int
  simp only [Matrix.smul_apply, smul_eq_mul, extendedScatteringMatrix2D_apply]
  exact congr_arg
    (fun z : ℂ ↦ (Complex.I * (k : ℂ) ^ 2 / (4 * (angFreq : ℂ) * (μB : ℂ))) *
      dielectricContrastValue εStar σStar εB σB angFreq * z) heval

/-- **Matrix-valued Bochner integral factorization over an ambient region `Ω ⊇ Γ`**: for a
measurable anomaly `Γ ⊆ Ω` with integrable entry products on `Γ`, integrating the spatially
weighted outer product `dielectricContrast Γ εStar σStar εB σB angFreq r • (𝔼_inc(r) * 𝔼_tot(r))`
over `Ω` recovers `extendedScatteringMatrix2D`. -/
theorem extendedScatteringMatrix2D_eq_setIntegral_domain {N : ℕ}
    (k angFreq μB εStar σStar εB σB : ℝ)
    {Γ Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΓΩ : Γ ⊆ Ω) (hΓ : MeasurableSet Γ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (EtotZ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hint : ∀ m n : Fin N, IntegrableOn (fun r ↦ incidentField2D k (a m) r * EtotZ n r) Γ) :
    (Complex.I * (k : ℂ) ^ 2 / (4 * (angFreq : ℂ) * (μB : ℂ))) •
        ∫ r in Ω, dielectricContrast Γ εStar σStar εB σB angFreq r •
          (incidentFieldCol2D k a r * totalFieldRow2D EtotZ r) =
      extendedScatteringMatrix2D k angFreq μB εStar σStar εB σB Γ a EtotZ := by
  have hind : (fun r ↦ dielectricContrast Γ εStar σStar εB σB angFreq r •
        (incidentFieldCol2D k a r * totalFieldRow2D EtotZ r)) =
      Γ.indicator fun r ↦ dielectricContrastValue εStar σStar εB σB angFreq •
        (incidentFieldCol2D k a r * totalFieldRow2D EtotZ r) := by
    ext r m n
    by_cases hr : r ∈ Γ <;> simp [hr]
  rw [hind, setIntegral_indicator hΓ, inter_eq_self_of_subset_right hΓΩ,
    integral_smul, smul_smul, extendedScatteringMatrix2D_eq_setIntegral_anomaly _ _ _ _ _ _ _ _ _ _
      hint]

/-- Automatic entrywise integrability and matrix Bochner integral factorization on any bounded
planar anomaly `Γ` when `0 < k`, all antennas lie outside `closure Γ`, and each total field
component `EtotZ n` is continuous on `closure Γ`. -/
theorem extendedScatteringMatrix2D_eq_setIntegral_anomaly_of_isBounded {N : ℕ}
    {k : ℝ} (hk : 0 < k) (angFreq μB εStar σStar εB σB : ℝ)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ : Bornology.IsBounded Γ)
    {a : Fin N → EuclideanSpace ℝ (Fin 2)} (ha : ∀ m, a m ∉ closure Γ)
    {EtotZ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hEtot : ∀ n, ContinuousOn (EtotZ n) (closure Γ)) :
    extendedScatteringMatrix2D k angFreq μB εStar σStar εB σB Γ a EtotZ =
      ((Complex.I * (k : ℂ) ^ 2 / (4 * (angFreq : ℂ) * (μB : ℂ))) *
        dielectricContrastValue εStar σStar εB σB angFreq) •
        ∫ r in Γ, incidentFieldCol2D k a r * totalFieldRow2D EtotZ r := by
  refine extendedScatteringMatrix2D_eq_setIntegral_anomaly k angFreq μB εStar σStar εB σB Γ a EtotZ
    fun m n ↦ ?_
  have hinc_cont : ContinuousOn (incidentField2D k (a m)) (closure Γ) := fun r hr ↦ by
    have hne : r ≠ a m := fun h ↦ ha m (h ▸ hr)
    exact (contDiffAt_incidentField2D hk hne).continuousAt.continuousWithinAt
  exact ((hinc_cont.mul (hEtot n)).integrableOn_compact hΓ.isCompact_closure).mono_set
    subset_closure

end MatrixIntegralFactorization

/-- Explicit witness on positive physical parameters (`angFreq = 1`, `εB = 99`, `σB = 20`,
`σStar = 40`, with `εB > σB / angFreq`) showing that replacing `angFreq * εB` by `angFreq * σB` in
the imaginary contrast denominator alters `dielectricContrastValue`. -/
theorem dielectricContrast_ne_sigmaB_denom_witness :
    ∃ εStar σStar εB σB angFreq : ℝ,
      0 < angFreq ∧ 0 < εB ∧ 0 < σB ∧ σB / angFreq < εB ∧
        dielectricContrastValue εStar σStar εB σB angFreq ≠
          (((εStar - εB) / εB : ℝ) : ℂ) +
            Complex.I * (((σStar - σB) / (angFreq * σB) : ℝ) : ℂ) := by
  refine ⟨99, 40, 99, 20, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  have him := congr_arg Complex.im h
  simp [dielectricContrastValue] at him
  norm_num at him

end Papers.arxiv_2411_07460

end
