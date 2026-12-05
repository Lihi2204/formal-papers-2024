module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hillen, Maria R. D’Orsogna, Jacob C.
   Mantooth, Alan E. Lindsay, "Mean First Passage Times for Transport Equations",
   arXiv:2404.00400v2, https://arxiv.org/abs/2404.00400v2, DOI: https://doi.org/10.1137/24m1647667.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import TauCeti.Geometry.Euclidean.Circle
public import TauCeti.Probability.Distributions.VonMises.Basic
public import TauCeti.Probability.Distributions.VonMisesFisher.Moments

import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Probability.Distributions.VonMises.Fisher
import TauCeti.Probability.Distributions.VonMisesFisher.Equivariance
import TauCeti.Probability.Distributions.VonMisesFisher.Support
import all TauCeti.Probability.Distributions.VonMisesFisher.Basic

/-!
# Turning Distributions, Velocity Moments, and Diffusion Tensors

Velocity domain normalization (`\eqref{norm}`), expectation and variance–covariance matrices
(`\eqref{EV}`), uniform and strict-alignment laws (§2.3.1–§2.3.2), 2D single and bimodal von
Mises turning distributions (`\eqref{vonMises}`–`\eqref{eq:DiffVonMises}`), spectral positivity,
large-concentration limits, and `[Nontrivial]` / erratum witnesses.

## Main declarations

- Domain (`\eqref{norm}`): `velAnnulus`, `velSphere`, `velNormFactor`, `defaultUnitSphere`,
  `scaledTurnDensity`, `annulusTurnDensity`, `integral_velAnnulus_sphereDirection`,
  `integral_openVelAnnulus_sphereDirection`, `integral_velAnnulus_annulusTurnDensity`,
  `integral_sphere_sphereDirection`, `integral_sphere_scaledTurnDensity`.
- Moments (`\eqref{EV}`): `turnExpectation`, `turnCovMatrix`, `turnCovMatrix_eq_covMatrix`,
  `turnCovMatrix_posSemidef`, `turnCovMatrix_posDef_iff`, `sphereVelocityMeasure`,
  `radialVelocityMeasure`, `sphereVelocityMeasure_scaledTurnDensity`,
  `turnExpectation_radialVelocityMeasure`, `turnCovMatrix_radialVelocityMeasure`.
- Uniform & strict alignment (§2.3.1–§2.3.2): `uniformTurnDensity`, `uniformVelocityMeasure`,
  `turnExpectation_uniformVelocityMeasure`, `turnCovMatrix_uniformVelocityMeasure`,
  `posDef_turnCovMatrix_uniformVelocityMeasure`,
  `turnCovMatrix_uniformVelocityMeasure_ne_erratum`, `strictAlignmentMeasure`,
  `turnExpectation_strictAlignmentMeasure`, `turnCovMatrix_strictAlignmentMeasure`.
- 2D single & bimodal von Mises: `vonMisesTurnDensity`, `singleVonMisesVelocityMeasure`,
  `turnExpectation_singleVonMises`, `turnCovMatrix_singleVonMises`,
  `posDef_turnCovMatrix_singleVonMises`, `tendsto_turnExpectation_singleVonMises_atTop`,
  `tendsto_turnCovMatrix_singleVonMises_atTop`, `tendsto_integral_singleVonMises_atTop`,
  `bimodalVonMisesTurnDensity`, `bimodalVonMisesScaledDensity`,
  `bimodalVonMisesDirectionalMeasure`, `bimodalVonMisesVelocityMeasure`,
  `turnExpectation_bimodalVonMises`, `turnCovMatrix_bimodalVonMises`,
  `bimodalVonMisesDiffTensor`, `bimodalVonMisesDiffTensor_eq`,
  `posDef_bimodalVonMisesDiffTensor`, `tendsto_bimodalVonMisesDiffTensor_atTop`,
  `tendsto_integral_bimodalVonMises_atTop`.

## Formalization notes

- **Note #2** (`main.tex`, §2.3.1): source writes `V_q(x) = (\sigma^2 / (\omega n)) I` with
  `\omega = \sigma^{n-1}`; true covariance is `(\sigma^2 / n) I`
  (`turnCovMatrix_uniformVelocityMeasure_ne_erratum`, `uniformSphereCovMatrix_ne_source_erratum`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise Real

namespace Papers.arxiv_2404_00400

open KineticTransport

/-! ### 1. Velocity domain normalization (`\eqref{norm}`) -/
section VelocityDomain
/-- Radial velocity annulus `V = {v ∈ ℝⁿ | σ₁ ≤ ‖v‖ ≤ σ₂}`. -/
def velAnnulus (n : ℕ) (σ₁ σ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {v | σ₁ ≤ ‖v‖ ∧ ‖v‖ ≤ σ₂}
theorem velAnnulus_def (n : ℕ) (σ₁ σ₂ : ℝ) :
    velAnnulus n σ₁ σ₂ = {v : EuclideanSpace ℝ (Fin n) | σ₁ ≤ ‖v‖ ∧ ‖v‖ ≤ σ₂} := by rw [velAnnulus]
@[simp, grind =] theorem mem_velAnnulus_iff {n : ℕ} {σ₁ σ₂ : ℝ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ velAnnulus n σ₁ σ₂ ↔ σ₁ ≤ ‖v‖ ∧ ‖v‖ ≤ σ₂ := by rw [velAnnulus_def, Set.mem_ofPred_eq]
/-- The radial velocity annulus `velAnnulus n σ₁ σ₂` is closed in `ℝⁿ`. -/
theorem isClosed_velAnnulus (n : ℕ) (σ₁ σ₂ : ℝ) : IsClosed (velAnnulus n σ₁ σ₂) := by
  rw [velAnnulus_def]; exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
/-- The radial velocity annulus `velAnnulus n σ₁ σ₂` is measurable. -/
theorem measurableSet_velAnnulus (n : ℕ) (σ₁ σ₂ : ℝ) : MeasurableSet (velAnnulus n σ₁ σ₂) :=
  (isClosed_velAnnulus n σ₁ σ₂).measurableSet
/-- Representation of `velAnnulus n σ₁ σ₂` as `closedBall 0 σ₂ \ ball 0 σ₁`. -/
theorem velAnnulus_eq_closedBall_sdiff_ball (n : ℕ) (σ₁ σ₂ : ℝ) :
    velAnnulus n σ₁ σ₂ = closedBall (0 : EuclideanSpace ℝ (Fin n)) σ₂ \ ball 0 σ₁ := by
  ext v; simp [mem_velAnnulus_iff, Set.mem_sdiff]; tauto
/-- The radial velocity annulus `velAnnulus n σ₁ σ₂` is compact. -/
theorem isCompact_velAnnulus (n : ℕ) (σ₁ σ₂ : ℝ) : IsCompact (velAnnulus n σ₁ σ₂) := by
  rw [velAnnulus_eq_closedBall_sdiff_ball]; exact (isCompact_closedBall 0 σ₂).diff isOpen_ball

/-- Constant-speed velocity sphere `σ • S^{n-1} ⊆ ℝⁿ`. -/
def velSphere (n : ℕ) (σ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  σ • (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
theorem velSphere_def (n : ℕ) (σ : ℝ) :
    velSphere n σ = σ • (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by rw [velSphere]
/-- For `0 < σ`, `velSphere n σ` equals the Euclidean sphere `Metric.sphere 0 σ`. -/
theorem velSphere_eq_sphere {n : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    velSphere n σ = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) σ := by
  ext v; rw [velSphere_def, Set.mem_smul_set]; constructor
  · rintro ⟨u, hu, rfl⟩; rw [mem_sphere_zero_iff_norm, norm_smul,
      mem_sphere_zero_iff_norm.mp hu, mul_one, Real.norm_of_nonneg hσ.le]
  · intro hv; refine ⟨σ⁻¹ • v, ?_, smul_inv_smul₀ hσ.ne' v⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp hv,
      Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), inv_mul_cancel₀ hσ.ne']
@[simp, grind =] theorem mem_velSphere_iff {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {v : EuclideanSpace ℝ (Fin n)} : v ∈ velSphere n σ ↔ ‖v‖ = σ := by
  rw [velSphere_eq_sphere hσ, mem_sphere_zero_iff_norm]
/-- For `0 < σ`, `velSphere n σ` is measurable. -/
theorem measurableSet_velSphere {n : ℕ} {σ : ℝ} (hσ : 0 < σ) : MeasurableSet (velSphere n σ) := by
  rw [velSphere_eq_sphere hσ]; exact isClosed_sphere.measurableSet
/-- For `0 < σ`, the degenerate annulus `velAnnulus n σ σ` equals `velSphere n σ`. -/
theorem velAnnulus_self {n : ℕ} {σ : ℝ} (hσ : 0 < σ) : velAnnulus n σ σ = velSphere n σ := by
  ext v; simp only [mem_velAnnulus_iff, mem_velSphere_iff hσ]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Velocity-domain normalization factor: `(σ₂^n - σ₁^n) / n` if `σ₁ < σ₂`, else `σ₁^(n - 1)`. -/
def velNormFactor (n : ℕ) (σ₁ σ₂ : ℝ) : ℝ :=
  if σ₁ < σ₂ then (σ₂ ^ n - σ₁ ^ n) / (n : ℝ) else σ₁ ^ (n - 1)
theorem velNormFactor_def (n : ℕ) (σ₁ σ₂ : ℝ) : velNormFactor n σ₁ σ₂ =
    if σ₁ < σ₂ then (σ₂ ^ n - σ₁ ^ n) / (n : ℝ) else σ₁ ^ (n - 1) := by rw [velNormFactor]
/-- Value of `velNormFactor n σ₁ σ₂` when `σ₁ < σ₂`. -/
theorem velNormFactor_of_lt {n : ℕ} {σ₁ σ₂ : ℝ} (h : σ₁ < σ₂) :
    velNormFactor n σ₁ σ₂ = (σ₂ ^ n - σ₁ ^ n) / (n : ℝ) := by rw [velNormFactor_def]; split_ifs; rfl
/-- Degenerate value `velNormFactor n σ σ = σ ^ (n - 1)`. -/
@[simp, grind =] theorem velNormFactor_self (n : ℕ) (σ : ℝ) :
    velNormFactor n σ σ = σ ^ (n - 1) := by
  rw [velNormFactor_def]; split_ifs with h <;> [exact (lt_irrefl σ h).elim; rfl]
/-- Positivity of `velNormFactor n σ₁ σ₂` for `1 ≤ n` and `0 ≤ σ₁ < σ₂`. -/
theorem velNormFactor_pos_of_lt {n : ℕ} (hn : 1 ≤ n) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (h : σ₁ < σ₂) :
    0 < velNormFactor n σ₁ σ₂ := by
  rw [velNormFactor_of_lt h]; exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ h hσ₁ (by omega)))
    (by positivity)
/-- Positivity of `velNormFactor n σ σ` for `0 < σ`. -/
theorem velNormFactor_pos_self {n : ℕ} {σ : ℝ} (hσ : 0 < σ) : 0 < velNormFactor n σ σ := by
  rw [velNormFactor_self]; exact pow_pos hσ _

/-- Canonical unit vector `(1, 0, …, 0)` on `UnitSphere n` when `1 ≤ n`. -/
def defaultUnitSphere {n : ℕ} (hn : 1 ≤ n) : UnitSphere n :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
theorem defaultUnitSphere_def {n : ℕ} (hn : 1 ≤ n) :
    (defaultUnitSphere hn : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.single ⟨0, hn⟩ 1 := by
  rw [defaultUnitSphere]

/-- Guarded constant-speed velocity density `σ^(-(n - 1)) * q̃(v / ‖v‖)` (zero when `σ ≤ 0`). -/
def scaledTurnDensity {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) (qtilde : UnitSphere n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 < σ then (σ ^ (n - 1))⁻¹ * qtilde (TauCeti.sphereDirection (defaultUnitSphere hn) v) else 0
theorem scaledTurnDensity_def {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) (qtilde : UnitSphere n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : scaledTurnDensity hn σ qtilde v =
      if 0 < σ then (σ ^ (n - 1))⁻¹ * qtilde (TauCeti.sphereDirection (defaultUnitSphere hn) v)
      else 0 := by rw [scaledTurnDensity]
/-- Formula for `scaledTurnDensity` when `0 < σ`. -/
theorem scaledTurnDensity_of_pos {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (qtilde : UnitSphere n → ℝ) (v : EuclideanSpace ℝ (Fin n)) : scaledTurnDensity hn σ qtilde v =
      (σ ^ (n - 1))⁻¹ * qtilde (TauCeti.sphereDirection (defaultUnitSphere hn) v) := by
  rw [scaledTurnDensity_def]; split_ifs; rfl
/-- Evaluation of `scaledTurnDensity` at `σ • θ` for `0 < σ` and `θ : UnitSphere n`. -/
@[simp, grind =] theorem scaledTurnDensity_smul {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (qtilde : UnitSphere n → ℝ) (θ : UnitSphere n) : scaledTurnDensity hn σ qtilde
      (σ • (θ : EuclideanSpace ℝ (Fin n))) = (σ ^ (n - 1))⁻¹ * qtilde θ := by
  rw [scaledTurnDensity_of_pos hn hσ, TauCeti.sphereDirection_smul_of_pos _ hσ θ]
/-- Independence of `scaledTurnDensity` from the basepoint `e` when `v ≠ 0` and `0 < σ`. -/
theorem scaledTurnDensity_eq_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (qtilde : UnitSphere n → ℝ) (e : UnitSphere n) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    scaledTurnDensity hn σ qtilde v = (σ ^ (n - 1))⁻¹ * qtilde (TauCeti.sphereDirection e v) := by
  rw [scaledTurnDensity_of_pos hn hσ]; congr 2
  exact Subtype.ext ((TauCeti.coe_sphereDirection_of_ne_zero _ hv).trans
    (TauCeti.coe_sphereDirection_of_ne_zero e hv).symm)
/-- Measurability of `scaledTurnDensity hn σ qtilde` for measurable `qtilde`. -/
@[fun_prop] theorem measurable_scaledTurnDensity {n : ℕ} (hn : 1 ≤ n) (σ : ℝ)
    {qtilde : UnitSphere n → ℝ} (hq : Measurable qtilde) :
    Measurable (scaledTurnDensity hn σ qtilde) := by
  by_cases hσ : 0 < σ
  · rw [show scaledTurnDensity hn σ qtilde = fun v ↦ (σ ^ (n - 1))⁻¹ *
        qtilde (TauCeti.sphereDirection (defaultUnitSphere hn) v) from
      funext (scaledTurnDensity_of_pos hn hσ qtilde)]
    exact measurable_const.mul (hq.comp (TauCeti.measurable_sphereDirection _))
  · rw [show scaledTurnDensity hn σ qtilde = fun _ ↦ 0 from funext fun v ↦ by
      rw [scaledTurnDensity_def]; split_ifs; rfl]; exact measurable_const

/-- Guarded annulus density `(velNormFactor n σ₁ σ₂)⁻¹ * q̃(v / ‖v‖)`, `0` unless `0 ≤ σ₁ < σ₂`. -/
def annulusTurnDensity {n : ℕ} (hn : 1 ≤ n) (σ₁ σ₂ : ℝ) (qtilde : UnitSphere n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 ≤ σ₁ ∧ σ₁ < σ₂ then
    (velNormFactor n σ₁ σ₂)⁻¹ * qtilde (TauCeti.sphereDirection (defaultUnitSphere hn) v)
  else 0
theorem annulusTurnDensity_def {n : ℕ} (hn : 1 ≤ n) (σ₁ σ₂ : ℝ) (qtilde : UnitSphere n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : annulusTurnDensity hn σ₁ σ₂ qtilde v =
      if 0 ≤ σ₁ ∧ σ₁ < σ₂ then
        (velNormFactor n σ₁ σ₂)⁻¹ * qtilde (TauCeti.sphereDirection (defaultUnitSphere hn) v)
      else 0 := by rw [annulusTurnDensity]
/-- Formula for `annulusTurnDensity` when `0 ≤ σ₁ < σ₂`. -/
theorem annulusTurnDensity_of_lt {n : ℕ} (hn : 1 ≤ n) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂)
    (qtilde : UnitSphere n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    annulusTurnDensity hn σ₁ σ₂ qtilde v =
      (velNormFactor n σ₁ σ₂)⁻¹ * qtilde (TauCeti.sphereDirection (defaultUnitSphere hn) v) := by
  rw [annulusTurnDensity_def]; split_ifs with h <;> [rfl; exact (h ⟨hσ₁, hσ⟩).elim]

private lemma one_le_of_unitSphere {n : ℕ} (e : UnitSphere n) : 1 ≤ n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨e.1, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Module.finrank_pos
  rwa [finrank_euclideanSpace_fin] at hpos
private theorem setIntegral_sphere_zero_one_eq_sphereMeasure {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ u in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g u ∂μHE[n - 1] =
      ∫ θ : UnitSphere n, g θ.1 ∂sphereMeasure n := by
  have hemb := MeasurableEmbedding.subtype_coe
    (isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).measurableSet
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 = n - 1 := by
    rw [finrank_euclideanSpace_fin]
  rw [← hrank, TauCeti.euclideanHausdorffMeasure_restrict_sphere, hemb.integral_map,
    sphereMeasure_def]
private theorem integrableOn_ball_sphereDirection {n : ℕ} (e : UnitSphere n) (R : ℝ)
    {qtilde : UnitSphere n → ℝ} (hq : Integrable qtilde (sphereMeasure n)) :
    IntegrableOn (fun v ↦ qtilde (TauCeti.sphereDirection e v))
      (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := ⟨⟨e.1, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  let f : E → ℝ := fun v ↦ qtilde (TauCeti.sphereDirection e v); let k := Module.finrank ℝ E - 1
  let gI : ℝ → ℝ≥0∞ := fun r ↦ (Iio R).indicator (fun _ ↦ (1 : ℝ≥0∞)) r
  have hIio : Integrable (fun r : Ioi (0 : ℝ) ↦ (Iio R).indicator (fun _ ↦ (1 : ℝ)) (r : ℝ))
      (Measure.volumeIoiPow k) := by
    refine ⟨((measurable_const.indicator measurableSet_Iio).comp
      measurable_subtype_coe).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun r : Ioi (0 : ℝ) ↦
        ‖(Iio R).indicator (fun _ ↦ (1 : ℝ)) (r : ℝ)‖ₑ) = fun r : Ioi (0 : ℝ) ↦ gI (r : ℝ) from
      funext fun r ↦ by by_cases hr : (r : ℝ) ∈ Iio R <;> simp [gI, hr],
      TauCeti.lintegral_volumeIoiPow k gI]
    calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ k) * gI r
        ≤ ∫⁻ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) R).indicator
            (fun _ ↦ ENNReal.ofReal ((max R 0) ^ k)) r := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_mono fun r ↦ ?_
          by_cases hr0 : 0 < r <;> by_cases hrR : r < R <;>
            simp only [gI, Set.indicator_apply, mem_Ioi, mem_Iio, mem_Ioo, hr0, hrR, and_self,
              ↓reduceIte, mul_one, mul_zero, le_refl, zero_le]
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ hr0.le (hrR.le.trans (le_max_left R 0)) k)
      _ = ENNReal.ofReal ((max R 0) ^ k) * volume (Ioo (0 : ℝ) R) := by
          rw [lintegral_indicator measurableSet_Ioo, lintegral_const,
            Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioi, max_self,
            Measure.restrict_apply_univ]
      _ < ⊤ := by
          rw [Real.volume_Ioo]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hq' : Integrable qtilde (volume : Measure E).toSphere := by rwa [← sphereMeasure_def]
  have hcomp := ((volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (homeomorphUnitSphereProd E).measurableEmbedding).2 (hq'.mul_prod hIio)
  have hcongr : (fun x : ({0}ᶜ : Set E) ↦ (ball (0 : E) R).indicator f x.1) =
      (fun p : UnitSphere n × Ioi (0 : ℝ) ↦
        qtilde p.1 * (Iio R).indicator (fun _ ↦ (1 : ℝ)) (p.2 : ℝ)) ∘
      homeomorphUnitSphereProd E := by
    ext x; simp only [Function.comp_apply]; set p := homeomorphUnitSphereProd E x
    have hx := TauCeti.homeomorphUnitSphereProd_snd_smul_fst x
    have hnorm : ‖(x : E)‖ = (p.2 : ℝ) := by
      rw [← hx, norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_of_nonneg p.2.2.le]
    have hdir : TauCeti.sphereDirection e (x : E) = p.1 := by
      rw [← hx, TauCeti.sphereDirection_smul_of_pos e p.2.2 p.1]
    by_cases hmem : (x : E) ∈ ball (0 : E) R
    · simp [f, hmem, show (p.2 : ℝ) ∈ Iio R by simpa [mem_ball_zero_iff, hnorm] using hmem, hdir]
    · simp [hmem, show (p.2 : ℝ) ∉ Iio R by simpa [mem_ball_zero_iff, hnorm] using hmem]
  rw [← hcongr] at hcomp
  have hind : IntegrableOn ((ball (0 : E) R).indicator f) ({0}ᶜ : Set E) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).2 hcomp
  have hdiff : IntegrableOn f (ball (0 : E) R \ {0}) :=
    (hind.mono_set (fun v (hv : v ∈ ball (0 : E) R \ {0}) ↦ hv.2)).congr_fun
      (fun v hv ↦ Set.indicator_of_mem hv.1 f) (measurableSet_ball.diff (measurableSet_singleton 0))
  exact (hdiff.union (integrableOn_singleton (x := (0 : E))
    (hx := isCompact_singleton.measure_lt_top))).mono_set fun v hv ↦ by
      by_cases hv0 : v = 0 <;> [exact Or.inr hv0; exact Or.inl ⟨hv, hv0⟩]

/-- Polar integral of `v ↦ q̃(v / ‖v‖)` over `ball 0 R`. -/
theorem integral_ball_sphereDirection {n : ℕ} (e : UnitSphere n) {R : ℝ} (hR : 0 ≤ R)
    {qtilde : UnitSphere n → ℝ} (hq : Integrable qtilde (sphereMeasure n)) :
    ∫ v in ball (0 : EuclideanSpace ℝ (Fin n)) R, qtilde (TauCeti.sphereDirection e v) =
      (R ^ n / (n : ℝ)) * ∫ θ, qtilde θ ∂sphereMeasure n := by
  have hn := one_le_of_unitSphere e
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨e.1, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  rw [TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : EuclideanSpace ℝ (Fin n)) R
    (integrableOn_ball_sphereDirection e R hq)]
  have hcongr : ∀ r ∈ Ioo (0 : ℝ) R,
      ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r, qtilde (TauCeti.sphereDirection e y)
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1] =
        r ^ (n - 1) * ∫ θ, qtilde θ ∂sphereMeasure n := fun r hr ↦ by
    rw [finrank_euclideanSpace_fin,
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) 0 hr.1,
      setIntegral_sphere_zero_one_eq_sphereMeasure, smul_eq_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only; rw [zero_add, TauCeti.sphereDirection_smul_of_pos e hr.1 θ]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_mul_const]
  congr 1; rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR, integral_pow]
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [h1, zero_pow (by omega), sub_zero]; congr 2; exact_mod_cast h1

private theorem closedBall_ae_eq_ball {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) R : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      ball (0 : EuclideanSpace ℝ (Fin n)) R := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨(defaultUnitSphere hn).1, 0,
    ne_zero_of_mem_sphere one_ne_zero (defaultUnitSphere hn)⟩⟩
  have heq : closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ ball 0 R = Metric.sphere 0 R := by
    ext v; simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt,
      mem_sphere_zero_iff_norm]; exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
  refine ae_eq_set.2 ⟨by rw [heq]; exact Measure.addHaar_sphere volume 0 R, ?_⟩
  rw [Set.sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]
/-- Radial-angular factorization of `q̃(v / ‖v‖)` over `velAnnulus n σ₁ σ₂`. -/
theorem integral_velAnnulus_sphereDirection {n : ℕ} (e : UnitSphere n) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂) {qtilde : UnitSphere n → ℝ}
    (hq : Integrable qtilde (sphereMeasure n)) :
    ∫ v in velAnnulus n σ₁ σ₂, qtilde (TauCeti.sphereDirection e v) =
      velNormFactor n σ₁ σ₂ * ∫ θ, qtilde θ ∂sphereMeasure n := by
  have hn := one_le_of_unitSphere e
  have hae : (velAnnulus n σ₁ σ₂ : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      ball 0 σ₂ \ ball 0 σ₁ := by
    rw [velAnnulus_eq_closedBall_sdiff_ball]; exact (closedBall_ae_eq_ball hn σ₂).diff .rfl
  rw [setIntegral_congr_set hae, setIntegral_sdiff measurableSet_ball
      (integrableOn_ball_sphereDirection e σ₂ hq) (ball_subset_ball hσ.le),
    integral_ball_sphereDirection e (hσ₁.trans hσ.le) hq,
    integral_ball_sphereDirection e hσ₁ hq, velNormFactor_of_lt hσ]; ring
/-- Radial-angular factorization of `q̃(v / ‖v‖)` over `{v | σ₁ < ‖v‖ ∧ ‖v‖ < σ₂}`. -/
theorem integral_openVelAnnulus_sphereDirection {n : ℕ} (e : UnitSphere n) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂) {qtilde : UnitSphere n → ℝ}
    (hq : Integrable qtilde (sphereMeasure n)) :
    ∫ v in {v : EuclideanSpace ℝ (Fin n) | σ₁ < ‖v‖ ∧ ‖v‖ < σ₂},
        qtilde (TauCeti.sphereDirection e v) =
      velNormFactor n σ₁ σ₂ * ∫ θ, qtilde θ ∂sphereMeasure n := by
  have hn := one_le_of_unitSphere e
  have heq : {v : EuclideanSpace ℝ (Fin n) | σ₁ < ‖v‖ ∧ ‖v‖ < σ₂} =
      ball 0 σ₂ \ closedBall 0 σ₁ := by ext v; simp [Set.mem_sdiff]; tauto
  have hae : {v : EuclideanSpace ℝ (Fin n) | σ₁ < ‖v‖ ∧ ‖v‖ < σ₂} =ᵐ[volume]
      velAnnulus n σ₁ σ₂ := by
    rw [heq, velAnnulus_eq_closedBall_sdiff_ball]
    exact (closedBall_ae_eq_ball hn σ₂).symm.diff (closedBall_ae_eq_ball hn σ₁)
  rw [setIntegral_congr_set hae, integral_velAnnulus_sphereDirection e hσ₁ hσ hq]
/-- Normalized annulus density `annulusTurnDensity` integrates to `1` over `velAnnulus n σ₁ σ₂`. -/
theorem integral_velAnnulus_annulusTurnDensity {n : ℕ} (hn : 1 ≤ n) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂) {qtilde : UnitSphere n → ℝ}
    (hq : Integrable qtilde (sphereMeasure n)) (hnorm : ∫ θ, qtilde θ ∂sphereMeasure n = 1) :
    ∫ v in velAnnulus n σ₁ σ₂, annulusTurnDensity hn σ₁ σ₂ qtilde v = 1 := by
  rw [show (fun v ↦ annulusTurnDensity hn σ₁ σ₂ qtilde v) = fun v ↦
      (velNormFactor n σ₁ σ₂)⁻¹ * qtilde (TauCeti.sphereDirection (defaultUnitSphere hn) v) from
      funext (annulusTurnDensity_of_lt hn hσ₁ hσ qtilde),
    integral_const_mul, integral_velAnnulus_sphereDirection (defaultUnitSphere hn) hσ₁ hσ hq,
    hnorm, mul_one, inv_mul_cancel₀ (velNormFactor_pos_of_lt hn hσ₁ hσ).ne']
/-- Spherical scaling integral of `q̃(v / ‖v‖)` over `velSphere n σ` for `0 < σ`. -/
theorem integral_sphere_sphereDirection {n : ℕ} (e : UnitSphere n) {σ : ℝ} (hσ : 0 < σ)
    (qtilde : UnitSphere n → ℝ) :
    ∫ v in velSphere n σ, qtilde (TauCeti.sphereDirection e v) ∂μHE[n - 1] =
      velNormFactor n σ σ * ∫ θ, qtilde θ ∂sphereMeasure n := by
  rw [velSphere_eq_sphere hσ,
    TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) 0 hσ,
    setIntegral_sphere_zero_one_eq_sphereMeasure, smul_eq_mul, velNormFactor_self]
  congr 1; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only; rw [zero_add, TauCeti.sphereDirection_smul_of_pos e hσ θ]
/-- Normalized constant-speed density `scaledTurnDensity` integrates to `1` on `velSphere n σ`. -/
theorem integral_sphere_scaledTurnDensity {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    {qtilde : UnitSphere n → ℝ} (hnorm : ∫ θ, qtilde θ ∂sphereMeasure n = 1) :
    ∫ v in velSphere n σ, scaledTurnDensity hn σ qtilde v ∂μHE[n - 1] = 1 := by
  rw [show (fun v ↦ scaledTurnDensity hn σ qtilde v) = fun v ↦
      (σ ^ (n - 1))⁻¹ * qtilde (TauCeti.sphereDirection (defaultUnitSphere hn) v) from
      funext (scaledTurnDensity_of_pos hn hσ qtilde),
    integral_const_mul, integral_sphere_sphereDirection (defaultUnitSphere hn) hσ qtilde,
    hnorm, mul_one, velNormFactor_self, inv_mul_cancel₀ (pow_pos hσ _).ne']
end VelocityDomain

/-! ### 2. Expectation, variance–covariance matrix, and constant-speed scaling (`\eqref{EV}`) -/
section MomentsAndScaling
/-- Mean velocity vector `∫ v ∂P` of a velocity measure `P` on `ℝⁿ`. -/
def turnExpectation {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  ∫ v, v ∂P
theorem turnExpectation_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) :
    turnExpectation P = ∫ v, v ∂P := by rw [turnExpectation]
/-- Velocity covariance matrix `∫ (v - 𝔼_P)(v - 𝔼_P)ᵀ ∂P` of a measure `P` on `ℝⁿ`. -/
def turnCovMatrix {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ v, (v i - turnExpectation P i) * (v j - turnExpectation P j) ∂P
theorem turnCovMatrix_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) : turnCovMatrix P =
    Matrix.of fun i j ↦ ∫ v, (v i - turnExpectation P i) * (v j - turnExpectation P j) ∂P := by
  rw [turnCovMatrix]
@[simp, grind =] theorem turnCovMatrix_apply {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) : turnCovMatrix P i j =
      ∫ v, (v i - turnExpectation P i) * (v j - turnExpectation P j) ∂P := by
  rw [turnCovMatrix_def, Matrix.of_apply]
/-- Entrywise outer-product integral formula for `turnCovMatrix P`. -/
theorem turnCovMatrix_eq_integral_vecMulVec {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) :
    turnCovMatrix P = Matrix.of fun i j ↦
      ∫ v, Matrix.vecMulVec (v - turnExpectation P) (v - turnExpectation P) i j ∂P := by
  ext i j; rw [turnCovMatrix_apply, Matrix.of_apply]; rfl
private lemma turnExpectation_apply_of_memLp {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure P] (hP : MemLp id 2 P) (i : Fin n) : turnExpectation P i = ∫ v, v i ∂P := by
  rw [turnExpectation_def]; exact eval_integral_piLp (q := 2)
    (fun k ↦ (hP.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)).integrable one_le_two) i
/-- Equivalence between `turnCovMatrix P` and `TauCeti.covMatrix P`. -/
theorem turnCovMatrix_eq_covMatrix {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure P] (hP : MemLp id 2 P) : turnCovMatrix P = TauCeti.covMatrix P := by
  ext i j; rw [turnCovMatrix_apply, TauCeti.covMatrix_apply, ProbabilityTheory.covariance,
    turnExpectation_apply_of_memLp P hP i, turnExpectation_apply_of_memLp P hP j]
/-- Second-moment minus outer-product formula for `turnCovMatrix P` on probability laws. -/
theorem turnCovMatrix_eq_secondMoment_sub_outer {n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (i j : Fin n) :
    turnCovMatrix P i j = (∫ v, v i * v j ∂P) - turnExpectation P i * turnExpectation P j := by
  have hi : MemLp (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) 2 P :=
    hP.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hj : MemLp (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) 2 P :=
    hP.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  rw [turnCovMatrix_eq_covMatrix P hP, TauCeti.covMatrix_apply, covariance_eq_sub hi hj,
    turnExpectation_apply_of_memLp P hP i, turnExpectation_apply_of_memLp P hP j]; rfl
/-- Symmetry (`IsHermitian`) of `turnCovMatrix P`. -/
theorem turnCovMatrix_isHermitian {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n))) :
    (turnCovMatrix P).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, turnCovMatrix_apply]
  congr 1; funext v; ring
/-- Positive semidefiniteness of `turnCovMatrix P` for `MemLp id 2 P`. -/
theorem turnCovMatrix_posSemidef {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure P] (hP : MemLp id 2 P) : (turnCovMatrix P).PosSemidef := by
  rw [turnCovMatrix_eq_covMatrix P hP]; exact TauCeti.posSemidef_covMatrix P hP
/-- Bilinear form of `turnCovMatrix P` equals directional covariance for `MemLp id 2 P`. -/
theorem inner_toEuclideanLin_turnCovMatrix {n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure P] (hP : MemLp id 2 P)
    (u w : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (turnCovMatrix P).toEuclideanLin w⟫_ℝ = cov[fun v ↦ ⟪u, v⟫_ℝ, fun v ↦ ⟪w, v⟫_ℝ; P] := by
  rw [turnCovMatrix_eq_covMatrix P hP, ← TauCeti.covarianceBilin_eq_covMatrix P hP u w]
  exact covarianceBilin_apply_eq_cov hP u w
/-- Characterization of `PosDef (turnCovMatrix P)` via positive directional variances. -/
theorem turnCovMatrix_posDef_iff {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure P] (hP : MemLp id 2 P) :
    (turnCovMatrix P).PosDef ↔
      ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < Var[fun v ↦ ⟪u, v⟫_ℝ; P] := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hquad (u : EuclideanSpace ℝ (Fin n)) :
      star u.ofLp ⬝ᵥ Matrix.mulVec (turnCovMatrix P) u.ofLp = Var[fun v ↦ ⟪u, v⟫_ℝ; P] := by
    rw [← covariance_self (by fun_prop), ← inner_toEuclideanLin_turnCovMatrix P hP u u,
      EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
  refine ⟨fun ⟨_, hpos⟩ u hu ↦ ?_, fun hvar ↦ ⟨turnCovMatrix_isHermitian P, fun x hx ↦ ?_⟩⟩
  · rw [← hquad u]; exact hpos fun h0 ↦ hu (WithLp.ofLp_injective 2 h0)
  · exact (hquad (WithLp.toLp 2 x)).symm ▸ hvar _ (fun h0 ↦ hx (congrArg WithLp.ofLp h0))

/-- Velocity measure induced by a density `q` on `velSphere n σ` against `μHE[n - 1]`. -/
def sphereVelocityMeasure (n : ℕ) (σ : ℝ) (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (velSphere n σ)).withDensity
    fun v ↦ ENNReal.ofReal (q v)
theorem sphereVelocityMeasure_def (n : ℕ) (σ : ℝ) (q : EuclideanSpace ℝ (Fin n) → ℝ) :
    sphereVelocityMeasure n σ q =
      ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (velSphere n σ)).withDensity
        fun v ↦ ENNReal.ofReal (q v) := by rw [sphereVelocityMeasure]

/-- Velocity measure pushed forward from `μ` on `UnitSphere n` along `θ ↦ σ • θ`. -/
def radialVelocityMeasure {n : ℕ} (σ : ℝ) (μ : Measure (UnitSphere n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  μ.map (fun θ : UnitSphere n ↦ σ • (θ : EuclideanSpace ℝ (Fin n)))
theorem radialVelocityMeasure_def {n : ℕ} (σ : ℝ) (μ : Measure (UnitSphere n)) :
    radialVelocityMeasure σ μ =
      μ.map (fun θ : UnitSphere n ↦ σ • (θ : EuclideanSpace ℝ (Fin n))) := by
  rw [radialVelocityMeasure]
/-- `radialVelocityMeasure σ μ` is a finite measure when `μ` is finite. -/
instance instIsFiniteMeasureRadialVelocityMeasure {n : ℕ} (σ : ℝ) (μ : Measure (UnitSphere n))
    [IsFiniteMeasure μ] : IsFiniteMeasure (radialVelocityMeasure σ μ) := by
  rw [radialVelocityMeasure_def]; infer_instance
/-- `radialVelocityMeasure σ μ` is a probability measure when `μ` is a probability measure. -/
instance instIsProbabilityMeasureRadialVelocityMeasure {n : ℕ} (σ : ℝ)
    (μ : Measure (UnitSphere n)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (radialVelocityMeasure σ μ) := by
  rw [radialVelocityMeasure_def]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 ‹_›
/-- Every finite `Lᵖ` moment of `id` exists under `radialVelocityMeasure σ μ`. -/
theorem memLp_id_radialVelocityMeasure {n : ℕ} (σ : ℝ) (μ : Measure (UnitSphere n))
    [IsFiniteMeasure μ] (p : ℝ≥0∞) : MemLp id p (radialVelocityMeasure σ μ) := by
  have hm : Measurable (fun θ : UnitSphere n ↦ σ • (θ : EuclideanSpace ℝ (Fin n))) := by fun_prop
  rw [radialVelocityMeasure_def, memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable]
  refine MemLp.of_bound (by fun_prop) |σ| (ae_of_all _ fun θ ↦ ?_)
  simp [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere θ]
/-- Equivalence between Hausdorff sphere-density measures and `radialVelocityMeasure` (`0 < σ`). -/
theorem sphereVelocityMeasure_scaledTurnDensity {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    {qtilde : UnitSphere n → ℝ} (hq : Measurable qtilde) :
    sphereVelocityMeasure n σ (scaledTurnDensity hn σ qtilde) =
      radialVelocityMeasure σ
        ((sphereMeasure n).withDensity fun θ ↦ ENNReal.ofReal (qtilde θ)) := by
  let E := EuclideanSpace ℝ (Fin n); let φ : UnitSphere n → E := fun θ ↦ σ • (θ : E)
  have hφ : Measurable φ := by fun_prop
  have hrank : Module.finrank ℝ E - 1 = n - 1 := by rw [finrank_euclideanSpace_fin]
  have hrest : (μHE[n - 1] : Measure E).restrict (velSphere n σ) =
      ENNReal.ofReal (σ ^ (n - 1)) • ((sphereMeasure n).map φ) := by
    rw [velSphere_eq_sphere hσ, ← hrank,
      TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map _ _ hσ,
      TauCeti.euclideanHausdorffMeasure_restrict_sphere, hrank,
      Measure.map_map (by fun_prop) measurable_subtype_coe, sphereMeasure_def,
      ENNReal.ofReal_pow hσ.le]; congr 2; funext θ; simp [φ]
  rw [sphereVelocityMeasure_def, radialVelocityMeasure_def, hrest]; ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hφ hs, withDensity_apply _ (hφ hs),
    setLIntegral_smul_measure, smul_eq_mul,
    setLIntegral_map hs (measurable_scaledTurnDensity hn σ hq).ennreal_ofReal hφ]
  change ENNReal.ofReal (σ ^ (n - 1)) * ∫⁻ x in φ ⁻¹' s,
      ENNReal.ofReal (scaledTurnDensity hn σ qtilde (φ x)) ∂sphereMeasure n = _
  have hm : Measurable fun θ ↦ ENNReal.ofReal (scaledTurnDensity hn σ qtilde (φ θ)) :=
    ((measurable_scaledTurnDensity hn σ hq).comp hφ).ennreal_ofReal
  rw [← lintegral_const_mul _ hm]; refine setLIntegral_congr_fun (hφ hs) fun θ _ ↦ ?_
  simp only [φ, scaledTurnDensity_smul hn hσ]; rw [← ENNReal.ofReal_mul (pow_nonneg hσ.le _)]
  congr 1; field_simp [(pow_pos hσ _).ne']
/-- Constant-speed scaling law for the expectation of `radialVelocityMeasure σ μ`. -/
theorem turnExpectation_radialVelocityMeasure {n : ℕ} (σ : ℝ) (μ : Measure (UnitSphere n)) :
    turnExpectation (radialVelocityMeasure σ μ) =
      σ • ∫ θ : UnitSphere n, (θ : EuclideanSpace ℝ (Fin n)) ∂μ := by
  have hm : Measurable (fun θ : UnitSphere n ↦ σ • (θ : EuclideanSpace ℝ (Fin n))) := by fun_prop
  rw [turnExpectation_def, radialVelocityMeasure_def]; change ∫ v, id v ∂(μ.map _) = _
  rw [integral_map hm.aemeasurable aestronglyMeasurable_id]; simp only [id_eq, integral_smul]
/-- Constant-speed scaling law for the covariance matrix of `radialVelocityMeasure σ μ`. -/
theorem turnCovMatrix_radialVelocityMeasure {n : ℕ} (σ : ℝ) (μ : Measure (UnitSphere n)) :
    turnCovMatrix (radialVelocityMeasure σ μ) =
      σ ^ 2 • turnCovMatrix (μ.map ((↑) : UnitSphere n → EuclideanSpace ℝ (Fin n))) := by
  have hm : Measurable (fun θ : UnitSphere n ↦ σ • (θ : EuclideanSpace ℝ (Fin n))) := by fun_prop
  have hcoe : Measurable ((↑) : UnitSphere n → EuclideanSpace ℝ (Fin n)) := measurable_subtype_coe
  have h1 : turnExpectation (radialVelocityMeasure σ μ) =
      σ • turnExpectation (μ.map ((↑) : UnitSphere n → EuclideanSpace ℝ (Fin n))) := by
    rw [turnExpectation_radialVelocityMeasure, turnExpectation_def]
    change σ • _ = σ • ∫ v, id v ∂(μ.map _)
    rw [integral_map hcoe.aemeasurable aestronglyMeasurable_id]; rfl
  ext i j; rw [turnCovMatrix_apply, Matrix.smul_apply, smul_eq_mul, turnCovMatrix_apply, h1]
  conv_lhs => rw [radialVelocityMeasure_def, integral_map hm.aemeasurable (by fun_prop)]
  conv_rhs => rw [integral_map hcoe.aemeasurable (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_); simp only [PiLp.smul_apply, smul_eq_mul]; ring
/-- Coordinate-free bilinear form of `turnCovMatrix (radialVelocityMeasure σ μ)`. -/
theorem inner_toEuclideanLin_turnCovMatrix_radialVelocityMeasure {n : ℕ} (σ : ℝ)
    (μ : Measure (UnitSphere n)) [IsFiniteMeasure μ] (u w : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (turnCovMatrix (radialVelocityMeasure σ μ)).toEuclideanLin w⟫_ℝ =
      σ ^ 2 * cov[fun θ : UnitSphere n ↦ ⟪u, (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ,
        fun θ : UnitSphere n ↦ ⟪w, (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ; μ] := by
  have hm : Measurable (fun θ : UnitSphere n ↦ σ • (θ : EuclideanSpace ℝ (Fin n))) := by fun_prop
  rw [inner_toEuclideanLin_turnCovMatrix _ (memLp_id_radialVelocityMeasure σ μ 2),
    radialVelocityMeasure_def, covariance_map (by fun_prop) (by fun_prop) hm.aemeasurable]
  simp only [Function.comp_def, inner_smul_right]
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring
end MomentsAndScaling

/-! ### 3. Uniform and strict-alignment turning distributions (§2.3.1–§2.3.2) -/
section UniformAndStrictAlignment
/-- Uniform angular density `q̃(θ) = |S^{n-1}|⁻¹` on `UnitSphere n`. -/
def uniformTurnDensity (n : ℕ) (_θ : UnitSphere n) : ℝ := (sphereArea n)⁻¹
theorem uniformTurnDensity_def (n : ℕ) (θ : UnitSphere n) :
    uniformTurnDensity n θ = (sphereArea n)⁻¹ := by rw [uniformTurnDensity]
/-- Measurability of `uniformTurnDensity n`. -/
@[fun_prop] theorem measurable_uniformTurnDensity (n : ℕ) : Measurable (uniformTurnDensity n) := by
  rw [show uniformTurnDensity n = fun _ ↦ (sphereArea n)⁻¹ from funext (uniformTurnDensity_def n)]
  exact measurable_const
/-- Normalization of `uniformTurnDensity n` against `sphereMeasure n` for `1 ≤ n`. -/
theorem integral_uniformTurnDensity {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ, uniformTurnDensity n θ ∂sphereMeasure n = 1 := by
  simp_rw [uniformTurnDensity_def]
  rw [integral_const, smul_eq_mul, ← sphereArea_def, mul_inv_cancel₀ (sphereArea_pos hn).ne']
/-- Reweighting `sphereMeasure n` by `uniformTurnDensity n` gives `uniformSphereMeasure`. -/
theorem withDensity_uniformTurnDensity_eq {n : ℕ} (hn : 1 ≤ n) :
    (sphereMeasure n).withDensity (fun θ ↦ ENNReal.ofReal (uniformTurnDensity n θ)) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have harea : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ =
      ENNReal.ofReal (sphereArea n) := by
    rw [← sphereMeasure_def, ← ENNReal.ofReal_toReal (measure_ne_top _ _), sphereArea_def,
      Measure.real]
  rw [show (fun θ ↦ ENNReal.ofReal (uniformTurnDensity n θ)) =
      fun _ ↦ (ENNReal.ofReal (sphereArea n))⁻¹ from funext fun θ ↦ by
      rw [uniformTurnDensity_def, ENNReal.ofReal_inv_of_pos (sphereArea_pos hn)],
    withDensity_const, TauCeti.Probability.uniformSphereMeasure_def, harea, sphereMeasure_def]

/-- Constant-speed uniform velocity distribution on `σ • S^{n-1}`. -/
def uniformVelocityMeasure (n : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  radialVelocityMeasure σ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
theorem uniformVelocityMeasure_def (n : ℕ) (σ : ℝ) : uniformVelocityMeasure n σ =
    radialVelocityMeasure σ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  by rw [uniformVelocityMeasure]
/-- `uniformVelocityMeasure n σ` is a probability measure for `1 ≤ n`. -/
theorem isProbabilityMeasure_uniformVelocityMeasure {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    IsProbabilityMeasure (uniformVelocityMeasure n σ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨(defaultUnitSphere hn).1, 0,
    ne_zero_of_mem_sphere one_ne_zero (defaultUnitSphere hn)⟩⟩
  rw [uniformVelocityMeasure_def]; infer_instance
/-- Density identity matching `uniformVelocityMeasure` to `scaledTurnDensity`. -/
theorem uniformVelocityMeasure_eq_sphereVelocityMeasure {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (hσ : 0 < σ) : uniformVelocityMeasure n σ =
      sphereVelocityMeasure n σ (scaledTurnDensity hn σ (uniformTurnDensity n)) := by
  rw [uniformVelocityMeasure_def, ← withDensity_uniformTurnDensity_eq hn,
    ← sphereVelocityMeasure_scaledTurnDensity hn hσ (measurable_uniformTurnDensity n)]
/-- Expectation of the uniform velocity law vanishes (`𝔼_q = 0`). -/
theorem turnExpectation_uniformVelocityMeasure (n : ℕ) (σ : ℝ) :
    turnExpectation (uniformVelocityMeasure n σ) = 0 := by
  rw [uniformVelocityMeasure_def, turnExpectation_radialVelocityMeasure,
    TauCeti.Probability.integral_coe_uniformSphereMeasure, smul_zero]
/-- Exact covariance matrix of the uniform velocity law: `𝕍_q = (σ² / n) I`. -/
theorem turnCovMatrix_uniformVelocityMeasure {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    turnCovMatrix (uniformVelocityMeasure n σ) =
      (σ ^ 2 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨(defaultUnitSphere hn).1, 0,
    ne_zero_of_mem_sphere one_ne_zero (defaultUnitSphere hn)⟩⟩
  have hmem : MemLp id 2 ((TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin n))).map ((↑) : UnitSphere n → EuclideanSpace ℝ (Fin n))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_subtype_coe.aemeasurable).2
      (TauCeti.Probability.memLp_coe_uniformSphereMeasure 2)
  rw [uniformVelocityMeasure_def, turnCovMatrix_radialVelocityMeasure,
    turnCovMatrix_eq_covMatrix _ hmem,
    TauCeti.Probability.covMatrix_map_coe_uniformSphereMeasure, Fintype.card_fin, smul_smul]
  congr 1; ring
/-- Positivity of `turnCovMatrix (uniformVelocityMeasure n σ)` for `1 ≤ n` and `0 < σ`. -/
theorem posDef_turnCovMatrix_uniformVelocityMeasure {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    (turnCovMatrix (uniformVelocityMeasure n σ)).PosDef := by
  rw [turnCovMatrix_uniformVelocityMeasure hn]; exact Matrix.PosDef.one.smul (by positivity)

/-- For `2 ≤ n`, `σ > 0`, and `σ ≠ 1`, the uniform velocity covariance `(σ² / n) I` differs
strictly from the mistakenly rescaled matrix `(σ² / (σ^(n - 1) * n)) I`. -/
theorem turnCovMatrix_uniformVelocityMeasure_ne_erratum {n : ℕ} (hn : 2 ≤ n) {σ : ℝ}
    (hσ : 0 < σ) (hne : σ ≠ 1) : turnCovMatrix (uniformVelocityMeasure n σ) ≠
      (σ ^ 2 / (velNormFactor n σ σ * (n : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [turnCovMatrix_uniformVelocityMeasure (by omega), velNormFactor_self]; intro heq
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) heq
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hpow : σ ^ (n - 1) ≠ 1 := fun h1 ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ hσ.le hlt (by omega)).ne h1
    · exact (one_lt_pow₀ hgt (by omega)).ne' h1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  exact hpow ((mul_eq_left₀ (div_ne_zero (pow_ne_zero 2 hσ.ne') hn0)).mp (by
    conv_lhs => rw [h00]
    field_simp [pow_ne_zero (n - 1) hσ.ne', hn0]))

/-- Constant-speed strict alignment distribution `δ(γ - v / ‖v‖)` (`Measure.dirac (σ • γ)`). -/
def strictAlignmentMeasure {n : ℕ} (σ : ℝ) (γ : UnitSphere n) :
    Measure (EuclideanSpace ℝ (Fin n)) := radialVelocityMeasure σ (Measure.dirac γ)
theorem strictAlignmentMeasure_def {n : ℕ} (σ : ℝ) (γ : UnitSphere n) :
    strictAlignmentMeasure σ γ = radialVelocityMeasure σ (Measure.dirac γ) := by
  rw [strictAlignmentMeasure]
/-- `strictAlignmentMeasure σ γ` equals the Dirac measure at `σ • γ`. -/
@[simp, grind =] theorem strictAlignmentMeasure_eq_dirac {n : ℕ} (σ : ℝ) (γ : UnitSphere n) :
    strictAlignmentMeasure σ γ = Measure.dirac (σ • (γ : EuclideanSpace ℝ (Fin n))) := by
  rw [strictAlignmentMeasure_def, radialVelocityMeasure_def, Measure.map_dirac' (by fun_prop) γ]
/-- `strictAlignmentMeasure σ γ` is a probability measure. -/
instance instIsProbabilityMeasureStrictAlignmentMeasure {n : ℕ} (σ : ℝ) (γ : UnitSphere n) :
    IsProbabilityMeasure (strictAlignmentMeasure σ γ) := by
  rw [strictAlignmentMeasure_eq_dirac]; infer_instance
/-- Expectation of `strictAlignmentMeasure σ γ` equals `σ • γ`. -/
theorem turnExpectation_strictAlignmentMeasure {n : ℕ} (σ : ℝ) (γ : UnitSphere n) :
    turnExpectation (strictAlignmentMeasure σ γ) = σ • (γ : EuclideanSpace ℝ (Fin n)) := by
  rw [turnExpectation_def, strictAlignmentMeasure_eq_dirac,
    integral_dirac _ (σ • (γ : EuclideanSpace ℝ (Fin n)))]
/-- Variance–covariance matrix of `strictAlignmentMeasure σ γ` vanishes (`0`). -/
theorem turnCovMatrix_strictAlignmentMeasure {n : ℕ} (σ : ℝ) (γ : UnitSphere n) :
    turnCovMatrix (strictAlignmentMeasure σ γ) = 0 := by
  ext i j; rw [turnCovMatrix_apply, turnExpectation_strictAlignmentMeasure,
    strictAlignmentMeasure_eq_dirac, integral_dirac _ (σ • (γ : EuclideanSpace ℝ (Fin n)))]; simp
end UniformAndStrictAlignment

/-! ### 4. Two-dimensional single von Mises law (`\eqref{vonMises}`–`\eqref{vm2diffusion}`) -/
section SingleVonMises
private lemma inner_single_pair {n : ℕ} (i j : Fin n) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.single]; by_cases hij : i = j <;> simp [hij]
private lemma inner_one_toEuclideanLin (ξ : EuclideanSpace ℝ (Fin 2)) :
    ⟪ξ, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin ξ⟫_ℝ = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.one_mulVec,
    star_trivial, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
private lemma inner_vecMulVec_toEuclideanLin (γ ξ : EuclideanSpace ℝ (Fin 2)) :
    ⟪ξ, (Matrix.vecMulVec γ.ofLp γ.ofLp).toEuclideanLin ξ⟫_ℝ = ⟪γ, ξ⟫_ℝ ^ 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  have hsum : (∑ i : Fin 2, (∑ j : Fin 2, γ i * γ j * ξ j) * ξ i) =
      (∑ i : Fin 2, ξ i * γ i) ^ 2 := by
    simp only [Finset.sum_mul, Finset.mul_sum, sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simpa only [mul_assoc, Finset.sum_mul] using hsum
private lemma sphereMeasure_two_eq_smul_uniform : sphereMeasure 2 = ENNReal.ofReal (2 * Real.pi) •
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere Set.univ =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [← sphereMeasure_def, ← ENNReal.ofReal_toReal (measure_ne_top (sphereMeasure 2) Set.univ)]
    change ENNReal.ofReal ((sphereMeasure 2).real Set.univ) = ENNReal.ofReal (2 * Real.pi)
    rw [← sphereArea_def, sphereArea_two]
  rw [TauCeti.Probability.uniformSphereMeasure_def, sphereMeasure_def, hvol, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_smul]

/-- Planar single von Mises directional density `(2π I₀(k))⁻¹ exp(k ⟨γ, θ⟩)` on `UnitSphere 2`. -/
def vonMisesTurnDensity (γ : UnitSphere 2) (k : ℝ) (θ : UnitSphere 2) : ℝ :=
  (2 * Real.pi * Real.besselI 0 k)⁻¹ *
    Real.exp (k * ⟪(γ : EuclideanSpace ℝ (Fin 2)), (θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
theorem vonMisesTurnDensity_def (γ : UnitSphere 2) (k : ℝ) (θ : UnitSphere 2) :
    vonMisesTurnDensity γ k θ = (2 * Real.pi * Real.besselI 0 k)⁻¹ *
      Real.exp (k * ⟪(γ : EuclideanSpace ℝ (Fin 2)), (θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ) := by
  rw [vonMisesTurnDensity]
/-- `vonMisesTurnDensity` is everywhere strictly positive. -/
theorem vonMisesTurnDensity_pos (γ : UnitSphere 2) (k : ℝ) (θ : UnitSphere 2) :
    0 < vonMisesTurnDensity γ k θ := by
  rw [vonMisesTurnDensity_def]; have hI0 := Real.besselI_zero_left_pos k; positivity
/-- Continuity of `vonMisesTurnDensity γ k`. -/
theorem continuous_vonMisesTurnDensity (γ : UnitSphere 2) (k : ℝ) :
    Continuous (vonMisesTurnDensity γ k) := by
  rw [show vonMisesTurnDensity γ k = fun θ : UnitSphere 2 ↦ (2 * Real.pi * Real.besselI 0 k)⁻¹ *
      Real.exp (k * ⟪(γ : EuclideanSpace ℝ (Fin 2)), (θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ) from
    funext (vonMisesTurnDensity_def γ k)]; fun_prop
/-- Bridge between `vonMisesTurnDensity` and `TauCeti.Probability.vonMisesPDFReal`. -/
theorem vonMisesTurnDensity_eq_vonMisesPDFReal (γ : UnitSphere 2) (k : ℝ) (θ : UnitSphere 2) :
    vonMisesTurnDensity γ k θ = (2 * Real.pi)⁻¹ * TauCeti.Probability.vonMisesPDFReal
      (TauCeti.circleSphereHomeomorph.symm γ) k (TauCeti.circleSphereHomeomorph.symm θ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcos : ⟪(γ : EuclideanSpace ℝ (Fin 2)), (θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
      Real.cos_periodic.lift
        (TauCeti.circleSphereHomeomorph.symm θ - TauCeti.circleSphereHomeomorph.symm γ) := by
    simpa only [TauCeti.circleSphereHomeomorph.apply_symm_apply] using
      TauCeti.inner_circleSphereHomeomorph (TauCeti.circleSphereHomeomorph.symm γ)
        (TauCeti.circleSphereHomeomorph.symm θ)
  rw [vonMisesTurnDensity_def, TauCeti.Probability.vonMisesPDFReal_def, hcos]; ring
/-- Normalization of `vonMisesTurnDensity` against `sphereMeasure 2`. -/
theorem integral_vonMisesTurnDensity (γ : UnitSphere 2) (k : ℝ) :
    ∫ θ, vonMisesTurnDensity γ k θ ∂sphereMeasure 2 = 1 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩; rw [sphereMeasure_two_eq_smul_uniform,
    ← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle, integral_smul_measure,
    integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable
      (continuous_vonMisesTurnDensity γ k).aestronglyMeasurable]
  simp_rw [vonMisesTurnDensity_eq_vonMisesPDFReal, TauCeti.circleSphereHomeomorph.symm_apply_apply]
  rw [integral_const_mul, TauCeti.Probability.integral_vonMisesPDFReal,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, mul_one,
    mul_inv_cancel₀ Real.two_pi_pos.ne']
/-- Reweighting `sphereMeasure 2` by `vonMisesTurnDensity γ k` gives `vonMisesFisherMeasure`. -/
theorem withDensity_vonMisesTurnDensity_eq {γ : UnitSphere 2} {k : ℝ} (hk : 0 ≤ k) :
    (sphereMeasure 2).withDensity (fun θ ↦ ENNReal.ofReal (vonMisesTurnDensity γ k θ)) =
      TauCeti.Probability.vonMisesFisherMeasure γ k := by
  have hrew : (sphereMeasure 2).withDensity (fun θ ↦ ENNReal.ofReal (vonMisesTurnDensity γ k θ)) =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).withDensity
        (fun θ ↦ ENNReal.ofReal (Real.exp (k * ⟪γ.1, θ.1⟫_ℝ) / Real.besselI 0 k)) := by
    rw [sphereMeasure_two_eq_smul_uniform]; ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs, setLIntegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul _ (continuous_vonMisesTurnDensity γ k).measurable.ennreal_ofReal]
    refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
    rw [vonMisesTurnDensity_def, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
    congr 1; field_simp [Real.two_pi_pos.ne', (Real.besselI_zero_left_pos k).ne']
  rw [hrew]; rcases hk.eq_or_lt with rfl | hk_pos
  · simp [TauCeti.Probability.vonMisesFisherNaturalMeasure_zero]
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    rw [TauCeti.Probability.vonMisesFisherMeasure_eq_withDensity_besselI
      (E := EuclideanSpace ℝ (Fin 2)) (by rw [hdim]) γ hk_pos]
    congr 2; funext θ; rw [hdim]; norm_num

/-- Constant-speed 2D single von Mises velocity distribution on `σ • S¹`. -/
def singleVonMisesVelocityMeasure (σ : ℝ) (γ : UnitSphere 2) (k : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  radialVelocityMeasure σ (TauCeti.Probability.vonMisesFisherMeasure γ k)
theorem singleVonMisesVelocityMeasure_def (σ : ℝ) (γ : UnitSphere 2) (k : ℝ) :
    singleVonMisesVelocityMeasure σ γ k =
      radialVelocityMeasure σ (TauCeti.Probability.vonMisesFisherMeasure γ k) := by
  rw [singleVonMisesVelocityMeasure]
/-- `singleVonMisesVelocityMeasure σ γ k` is a probability measure for `0 ≤ k`. -/
theorem isProbabilityMeasure_singleVonMisesVelocityMeasure (σ : ℝ) (γ : UnitSphere 2) {k : ℝ}
    (hk : 0 ≤ k) : IsProbabilityMeasure (singleVonMisesVelocityMeasure σ γ k) := by
  have := TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure γ hk
  rw [singleVonMisesVelocityMeasure_def]; infer_instance
/-- Density identity matching `singleVonMisesVelocityMeasure` to `scaledTurnDensity`. -/
theorem singleVonMisesVelocityMeasure_eq_sphereVelocityMeasure {σ : ℝ} (hσ : 0 < σ)
    (γ : UnitSphere 2) {k : ℝ} (hk : 0 ≤ k) : singleVonMisesVelocityMeasure σ γ k =
      sphereVelocityMeasure 2 σ (scaledTurnDensity (by omega) σ (vonMisesTurnDensity γ k)) := by
  rw [singleVonMisesVelocityMeasure_def, ← withDensity_vonMisesTurnDensity_eq hk,
    ← sphereVelocityMeasure_scaledTurnDensity (by omega) hσ
      (continuous_vonMisesTurnDensity γ k).measurable]
/-- At `k = 0`, `singleVonMisesVelocityMeasure σ γ 0` reduces to `uniformVelocityMeasure 2 σ`. -/
@[simp] theorem singleVonMisesVelocityMeasure_zero (σ : ℝ) (γ : UnitSphere 2) :
    singleVonMisesVelocityMeasure σ γ 0 = uniformVelocityMeasure 2 σ := by
  rw [singleVonMisesVelocityMeasure_def, uniformVelocityMeasure_def,
    TauCeti.Probability.vonMisesFisherMeasure_of_nonneg γ le_rfl, zero_smul,
    TauCeti.Probability.vonMisesFisherNaturalMeasure_zero]
/-- Expectation of the 2D single von Mises velocity law (`0 ≤ k`): `σ (I₁(k) / I₀(k)) • γ`. -/
theorem turnExpectation_singleVonMises (σ : ℝ) (γ : UnitSphere 2) {k : ℝ} (hk : 0 ≤ k) :
    turnExpectation (singleVonMisesVelocityMeasure σ γ k) =
      (σ * (Real.besselI 1 k / Real.besselI 0 k)) • (γ : EuclideanSpace ℝ (Fin 2)) := by
  have := TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure γ hk
  rw [singleVonMisesVelocityMeasure_def, turnExpectation_radialVelocityMeasure]
  rcases hk.eq_or_lt with rfl | hk_pos
  · rw [TauCeti.Probability.integral_coe_vonMisesFisherMeasure_zero]; simp
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    rw [TauCeti.Probability.integral_coe_vonMisesFisherMeasure (by rw [hdim]) γ hk_pos, hdim]
    norm_num [smul_smul]

private lemma one_sub_besselI_two_div_zero {k : ℝ} (hk : 0 ≤ k) :
    (1 / 2 : ℝ) * (1 - Real.besselI 2 k / Real.besselI 0 k) = Real.besselIRatioDiv 0 k := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · simp [Real.besselIRatioDiv_zero (by norm_num : (-1 : ℝ) < 0)]
  · have hrec := Real.besselI_sub_besselI 1 hk_pos.ne'
    have hI0 : Real.besselI 0 k ≠ 0 := (Real.besselI_zero_left_pos k).ne'
    rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hrec
    rw [Real.besselIRatioDiv_eq_div 0 hk_pos.ne', Real.besselIRatio_eq_div 0 hk_pos, zero_add]
    have hrec' : (Real.besselI 0 k - Real.besselI 2 k) * k = 2 * Real.besselI 1 k := by
      rw [hrec]; field_simp [hk_pos.ne']
    field_simp [hI0, hk_pos.ne']; linarith [hrec']
private lemma singleVonMises_rankOne_coeff_eq {k : ℝ} (hk : 0 ≤ k) :
    Real.besselI 2 k / Real.besselI 0 k - (Real.besselI 1 k / Real.besselI 0 k) ^ 2 =
      deriv (Real.besselIRatio 0) k - Real.besselIRatioDiv 0 k := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · simp [Real.deriv_besselIRatio_zero (by norm_num : (-1 : ℝ) < 0),
      Real.besselIRatioDiv_zero (by norm_num : (-1 : ℝ) < 0)]
  · have hder := (Real.hasDerivAt_besselIRatio (ν := 0) (by norm_num) hk_pos.ne').deriv
    have hA : Real.besselIRatio 0 k = Real.besselI 1 k / Real.besselI 0 k := by
      simpa using Real.besselIRatio_eq_div 0 hk_pos
    have h2 : (2 * (0 : ℝ) + 1) / k * (Real.besselI 1 k / Real.besselI 0 k) =
        Real.besselIRatioDiv 0 k := by rw [Real.besselIRatioDiv_eq_div 0 hk_pos.ne', hA]; ring
    rw [hder, hA, h2]; linarith [one_sub_besselI_two_div_zero hk_pos.le]
/-- Exact variance–covariance matrix of the 2D single von Mises velocity law (`0 ≤ k`). -/
theorem turnCovMatrix_singleVonMises (σ : ℝ) (γ : UnitSphere 2) {k : ℝ} (hk : 0 ≤ k) :
    turnCovMatrix (singleVonMisesVelocityMeasure σ γ k) =
      σ ^ 2 • (((1 / 2 : ℝ) * (1 - Real.besselI 2 k / Real.besselI 0 k)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.besselI 2 k / Real.besselI 0 k - (Real.besselI 1 k / Real.besselI 0 k) ^ 2) •
          Matrix.vecMulVec (γ : EuclideanSpace ℝ (Fin 2)) (γ : EuclideanSpace ℝ (Fin 2))) := by
  have := TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure γ hk
  ext i j; rw [singleVonMisesVelocityMeasure_def]
  have hcov_ij : turnCovMatrix
      (radialVelocityMeasure σ (TauCeti.Probability.vonMisesFisherMeasure γ k)) i j =
      ⟪EuclideanSpace.single i (1 : ℝ),
        (turnCovMatrix (radialVelocityMeasure σ
          (TauCeti.Probability.vonMisesFisherMeasure γ k))).toEuclideanLin
          (EuclideanSpace.single j 1)⟫_ℝ := by
    simp only [EuclideanSpace.inner_single_left, Matrix.toLpLin_apply, Matrix.mulVec_apply,
      dotProduct]; simp [EuclideanSpace.single]
  rw [hcov_ij, inner_toEuclideanLin_turnCovMatrix_radialVelocityMeasure]
  rcases hk.eq_or_lt with rfl | hk_pos
  · rw [TauCeti.Probability.vonMisesFisherMeasure_of_nonneg γ le_rfl, zero_smul,
      TauCeti.Probability.vonMisesFisherNaturalMeasure_zero,
      TauCeti.Probability.covariance_inner_uniformSphereMeasure, finrank_euclideanSpace_fin,
      inner_single_pair]
    simp only [Real.besselI_zero, one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, zero_div, sub_zero,
      ne_eq, not_false_eq_true, zero_pow, zero_mul, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, add_zero, mul_one]
    split_ifs with hij <;> simp
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    have hvmf := TauCeti.Probability.covariance_inner_vonMisesFisherMeasure
      (E := EuclideanSpace ℝ (Fin 2)) (by rw [hdim]) γ hk_pos
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [hdim, show ((2 : ℕ) : ℝ) / 2 - 1 = 0 by norm_num,
      show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num] at hvmf
    have hA : Real.besselI 1 k / Real.besselI 0 k = Real.besselIRatio 0 k := by
      simpa using (Real.besselIRatio_eq_div 0 hk_pos).symm
    have hiso : Real.besselI 1 k / Real.besselI 0 k / k =
        (1 / 2 : ℝ) * (1 - Real.besselI 2 k / Real.besselI 0 k) := by
      rw [hA, ← Real.besselIRatioDiv_eq_div 0 hk_pos.ne', one_sub_besselI_two_div_zero hk_pos.le]
    have hrank : 1 - ((2 : ℕ) : ℝ) * (Real.besselI 1 k / Real.besselI 0 k) / k -
        (Real.besselI 1 k / Real.besselI 0 k) ^ 2 =
        Real.besselI 2 k / Real.besselI 0 k - (Real.besselI 1 k / Real.besselI 0 k) ^ 2 := by
      have hrec := Real.besselI_sub_besselI 1 hk_pos.ne'
      rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hrec
      have hrec' : (Real.besselI 0 k - Real.besselI 2 k) * k = 2 * Real.besselI 1 k := by
        rw [hrec]; field_simp [hk_pos.ne']
      field_simp [(Real.besselI_zero_left_pos k).ne', hk_pos.ne']
      linear_combination (Real.besselI 0 k) * hrec'
    rw [hvmf, hiso, hrank, inner_single_pair, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, starRingEnd_apply, star_trivial]
    split_ifs with hij
    · subst hij; simp only [mul_one]; ring
    · simp only [mul_zero, zero_add]; ring

/-- Quadratic form of `turnCovMatrix (singleVonMisesVelocityMeasure σ γ k)`. -/
theorem inner_toEuclideanLin_turnCovMatrix_singleVonMises (σ : ℝ) (γ : UnitSphere 2) {k : ℝ}
    (hk : 0 ≤ k) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ⟪ξ, (turnCovMatrix (singleVonMisesVelocityMeasure σ γ k)).toEuclideanLin ξ⟫_ℝ =
      σ ^ 2 * (Real.besselIRatioDiv 0 k * (‖ξ‖ ^ 2 - ⟪γ.1, ξ⟫_ℝ ^ 2) +
        deriv (Real.besselIRatio 0) k * ⟪γ.1, ξ⟫_ℝ ^ 2) := by
  rw [turnCovMatrix_singleVonMises σ γ hk, one_sub_besselI_two_div_zero hk,
    singleVonMises_rankOne_coeff_eq hk]
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right,
    inner_add_right, inner_one_toEuclideanLin, inner_vecMulVec_toEuclideanLin]; ring
private lemma inner_unitSphere_sq_le_sq {n : ℕ} (γ : UnitSphere n)
    (ξ : EuclideanSpace ℝ (Fin n)) : ⟪γ.1, ξ⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have h := abs_real_inner_le_norm γ.1 ξ; rw [norm_eq_of_mem_sphere γ, one_mul] at h
  exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg ξ)] using h)
private lemma besselI_two_div_zero_nonneg {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ Real.besselI 2 k / Real.besselI 0 k := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · simp
  · exact div_nonneg (Real.besselI_pos (by norm_num) hk_pos).le (Real.besselI_zero_left_pos k).le
/-- The 2D single von Mises covariance matrix is positive definite for `σ > 0`, `k ≥ 0`. -/
theorem posDef_turnCovMatrix_singleVonMises {σ : ℝ} (hσ : 0 < σ) (γ : UnitSphere 2) {k : ℝ}
    (hk : 0 ≤ k) : (turnCovMatrix (singleVonMisesVelocityMeasure σ γ k)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨turnCovMatrix_isHermitian _, fun x hx ↦ ?_⟩
  let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
  have hξ : ξ ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have hquad : star x ⬝ᵥ Matrix.mulVec (turnCovMatrix (singleVonMisesVelocityMeasure σ γ k)) x =
      ⟪ξ, (turnCovMatrix (singleVonMisesVelocityMeasure σ γ k)).toEuclideanLin ξ⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
  rw [hquad, inner_toEuclideanLin_turnCovMatrix_singleVonMises σ γ hk ξ]
  have hD : 0 < Real.besselIRatioDiv 0 k := Real.besselIRatioDiv_pos (by norm_num) k
  have hDer : 0 < deriv (Real.besselIRatio 0) k := Real.deriv_besselIRatio_pos (by norm_num) k
  rcases (sub_nonneg.mpr (inner_unitSphere_sq_le_sq γ ξ)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, zero_add, show ⟪γ.1, ξ⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 by linarith]
    exact mul_pos (sq_pos_of_pos hσ) (mul_pos hDer (sq_pos_of_pos (norm_pos_iff.mpr hξ)))
  · exact mul_pos (sq_pos_of_pos hσ)
      (add_pos_of_pos_of_nonneg (mul_pos hD hpos) (mul_nonneg hDer.le (sq_nonneg _)))

/-- As `k → +∞`, `I₁(k) / I₀(k) → 1`. -/
theorem tendsto_besselI_one_div_zero_atTop :
    Tendsto (fun k : ℝ ↦ Real.besselI 1 k / Real.besselI 0 k) atTop (𝓝 1) := by
  refine (Real.tendsto_besselIRatio_atTop 0).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk; simpa using Real.besselIRatio_eq_div 0 hk
/-- As `k → +∞`, `I₂(k) / I₀(k) → 1`. -/
theorem tendsto_besselI_two_div_zero_atTop :
    Tendsto (fun k : ℝ ↦ Real.besselI 2 k / Real.besselI 0 k) atTop (𝓝 1) := by
  have hprod : Tendsto (fun k : ℝ ↦ Real.besselIRatio 1 k * Real.besselIRatio 0 k)
      atTop (𝓝 (1 * 1)) :=
    (Real.tendsto_besselIRatio_atTop 1).mul (Real.tendsto_besselIRatio_atTop 0)
  rw [mul_one] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  rw [Real.besselIRatio_eq_div 1 hk, Real.besselIRatio_eq_div 0 hk,
    show (1 : ℝ) + 1 = 2 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num]
  have hI1 : Real.besselI 1 k ≠ 0 := (Real.besselI_pos (by norm_num) hk).ne'
  field_simp [hI1, (Real.besselI_zero_left_pos k).ne']
/-- Large-concentration limit (`k → +∞`): single von Mises expectation converges to `σ • γ`. -/
theorem tendsto_turnExpectation_singleVonMises_atTop (σ : ℝ) (γ : UnitSphere 2) :
    Tendsto (fun k : ℝ ↦ turnExpectation (singleVonMisesVelocityMeasure σ γ k))
      atTop (𝓝 (turnExpectation (strictAlignmentMeasure σ γ))) := by
  rw [turnExpectation_strictAlignmentMeasure]
  have hlim : Tendsto (fun k : ℝ ↦ (σ * (Real.besselI 1 k / Real.besselI 0 k)) •
      (γ : EuclideanSpace ℝ (Fin 2))) atTop (𝓝 ((σ * 1) • (γ : EuclideanSpace ℝ (Fin 2)))) :=
    (tendsto_const_nhds.mul tendsto_besselI_one_div_zero_atTop).smul tendsto_const_nhds
  rw [mul_one] at hlim; exact hlim.congr' (by filter_upwards [eventually_ge_atTop 0] with k hk using
    (turnExpectation_singleVonMises σ γ hk).symm)
/-- Large-concentration limit (`k → +∞`): single von Mises covariance converges to `0`. -/
theorem tendsto_turnCovMatrix_singleVonMises_atTop (σ : ℝ) (γ : UnitSphere 2) :
    Tendsto (fun k : ℝ ↦ turnCovMatrix (singleVonMisesVelocityMeasure σ γ k)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℝ ↦ (1 / 2 : ℝ) * (1 - Real.besselI 2 k / Real.besselI 0 k))
      atTop (𝓝 ((1 / 2 : ℝ) * (1 - 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_besselI_two_div_zero_atTop)
  have h2 : Tendsto (fun k : ℝ ↦
      Real.besselI 2 k / Real.besselI 0 k - (Real.besselI 1 k / Real.besselI 0 k) ^ 2)
      atTop (𝓝 ((1 : ℝ) - 1 ^ 2)) :=
    tendsto_besselI_two_div_zero_atTop.sub (tendsto_besselI_one_div_zero_atTop.pow 2)
  have hmat := (tendsto_const_nhds (x := σ ^ 2)).smul
    ((h1.smul (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℝ)))).add
      (h2.smul (tendsto_const_nhds (x := Matrix.vecMulVec γ.1.ofLp γ.1.ofLp))))
  rw [show σ ^ 2 • (((1 / 2 : ℝ) * (1 - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ((1 : ℝ) - 1 ^ 2) • Matrix.vecMulVec γ.1.ofLp γ.1.ofLp) = 0 by norm_num] at hmat
  exact hmat.congr' (by filter_upwards [eventually_ge_atTop 0] with k hk using
    (turnCovMatrix_singleVonMises σ γ hk).symm)
private theorem tendsto_integral_vonMisesFisherMeasure_atTop (γ : UnitSphere 2)
    {g : UnitSphere 2 → ℝ} (hg : Continuous g) :
    Tendsto (fun k : ℝ ↦ ∫ θ, g θ ∂TauCeti.Probability.vonMisesFisherMeasure γ k)
      atTop (𝓝 (g γ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp hg γ (ε / 2) (half_pos hε)
  let c : ℝ := min (δ ^ 2 / 4) (1 / 2); have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcδ : 2 * c < δ ^ 2 := by linarith [min_le_left (δ ^ 2 / 4) (1 / 2), sq_pos_of_pos hδ]
  let U : Set (UnitSphere 2) := {θ | 1 - c < ⟪γ.1, θ.1⟫_ℝ}
  let B : Set (UnitSphere 2) := {θ | 1 - c / 2 < ⟪γ.1, θ.1⟫_ℝ}
  have hU_meas : MeasurableSet U :=
    (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  have hB_open : IsOpen B :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have hγB : γ ∈ B := by
    change 1 - c / 2 < ⟪γ.1, γ.1⟫_ℝ
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere γ, one_pow]; linarith
  let σ₀ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have hm0_pos : 0 < σ₀.real B := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨(Measure.mem_support_iff_forall γ).1 (by
      rw [TauCeti.Probability.support_uniformSphereMeasure]; exact mem_univ γ) B
      (hB_open.mem_nhds hγB), measure_lt_top σ₀ B⟩
  let m₀ := σ₀.real B
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ : IsCompact (Set.univ : Set (UnitSphere 2))).bddAbove_image
    ((hg.sub continuous_const).abs.continuousOn)
  let M := max M₀ 0; have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ θ : UnitSphere 2, |g θ - g γ| ≤ M :=
    fun θ ↦ (hM₀ ⟨θ, mem_univ _, rfl⟩).trans (le_max_left M₀ 0)
  have hexp : Tendsto (fun k : ℝ ↦ M * (m₀⁻¹ * Real.exp (-k * (c / 2)))) atTop (𝓝 0) := by
    have he : Tendsto (fun k : ℝ ↦ Real.exp (-k * (c / 2))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (by linarith : -(c / 2) < 0) tendsto_id)).congr
        fun k ↦ by change Real.exp (-(c / 2) * k) = _; congr 1; ring
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul he)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hexp (ε / 2) (half_pos hε)
  refine ⟨max K 0, fun k hk ↦ ?_⟩; have hk0 : 0 ≤ k := (le_max_right K 0).trans hk
  have := TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure γ hk0
  let ν := TauCeti.Probability.vonMisesFisherMeasure γ k
  have hint : Integrable (fun θ ↦ |g θ - g γ|) ν :=
    (hg.sub continuous_const).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdiff : |∫ θ, g θ ∂ν - g γ| ≤ ∫ θ, |g θ - g γ| ∂ν := by
    simpa [Real.norm_eq_abs, integral_sub (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _)] using norm_integral_le_integral_norm (μ := ν) (fun θ ↦ g θ - g γ)
  have hU_bound : ∫ θ in U, |g θ - g γ| ∂ν ≤ ε / 2 := by
    have hmono := setIntegral_mono_on hint.integrableOn
      (integrableOn_const (C := ε / 2) (hs := measure_ne_top ν U)) hU_meas
      fun θ (hθ : 1 - c < ⟪γ.1, θ.1⟫_ℝ) ↦ (hcont θ (lt_of_pow_lt_pow_left₀ 2 hδ.le (by
        rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere θ,
          norm_eq_of_mem_sphere γ, real_inner_comm]; linarith))).le
    have hle1 : ν.real U ≤ 1 := (measureReal_mono (subset_univ U)).trans_eq (by simp)
    simp only [setIntegral_const, smul_eq_mul] at hmono; nlinarith [half_pos hε]
  have hUc_bound : ∫ θ in Uᶜ, |g θ - g γ| ∂ν ≤ M * ν.real Uᶜ := by
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using setIntegral_mono_on hint.integrableOn
      (integrableOn_const (C := M) (hs := measure_ne_top ν Uᶜ)) hU_meas.compl (fun θ _ ↦ hM θ)
  let Z := ∫ θ : UnitSphere 2, Real.exp ⟪k • γ.1, θ.1⟫_ℝ ∂σ₀
  have hZ_pos : 0 < Z := TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_pos _
  have hZ_lower : m₀ * Real.exp (k * (1 - c / 2)) ≤ Z := by
    have hintZ := TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure (k • γ.1)
    have h1 := setIntegral_mono_on (integrableOn_const (C := Real.exp (k * (1 - c / 2)))
      (hs := measure_ne_top σ₀ B)) hintZ.integrableOn hB_open.measurableSet
      fun θ (hθ : 1 - c / 2 < ⟪γ.1, θ.1⟫_ℝ) ↦ by
        rw [real_inner_smul_left, Real.exp_le_exp]; exact mul_le_mul_of_nonneg_left hθ.le hk0
    simpa [setIntegral_const, smul_eq_mul, m₀] using
      h1.trans (setIntegral_le_integral hintZ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
  have hUc_meas : ν.real Uᶜ ≤ m₀⁻¹ * Real.exp (-k * (c / 2)) := by
    change ((TauCeti.Probability.vonMisesFisherMeasure γ k).real Uᶜ) ≤ _
    rw [Measure.real, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg γ hk0,
      TauCeti.Probability.vonMisesFisherNaturalMeasure_eq_withDensity,
      withDensity_apply _ hU_meas.compl]
    have hle_set := setLIntegral_mono_ae (μ := σ₀) (s := Uᶜ) (f := fun θ ↦
      ENNReal.ofReal (Real.exp ⟪k • γ.1, θ.1⟫_ℝ / Z)) (g := fun _ ↦
      ENNReal.ofReal (Real.exp (k * (1 - c)) / Z)) (by fun_prop) (ae_of_all _ fun θ hθ ↦
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by
          rw [real_inner_smul_left, Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left (not_lt.mp hθ) hk0) hZ_pos.le))
    have htoReal : (∫⁻ θ in Uᶜ, ENNReal.ofReal (Real.exp ⟪k • γ.1, θ.1⟫_ℝ / Z) ∂σ₀).toReal ≤
        Real.exp (k * (1 - c)) / Z * σ₀.real Uᶜ := by
      refine (ENNReal.toReal_mono (by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top σ₀ Uᶜ)) hle_set).trans_eq ?_
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le)]; rfl
    have hratio : Real.exp (k * (1 - c)) / Z ≤ m₀⁻¹ * Real.exp (-k * (c / 2)) := by
      refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hm0_pos (Real.exp_pos _))
        hZ_lower).trans_eq ?_
      rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, mul_comm (m₀⁻¹), ← mul_assoc, ← Real.exp_add,
        mul_comm _ m₀⁻¹]; congr 2; ring
    have hle1 : σ₀.real Uᶜ ≤ 1 := (measureReal_mono (subset_univ Uᶜ)).trans_eq (by simp)
    exact htoReal.trans ((mul_le_mul_of_nonneg_left hle1
      (div_nonneg (Real.exp_pos _).le hZ_pos.le)).trans (by simpa using hratio))
  have hk_dist := hK k ((le_max_left K 0).trans hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk_dist
  rw [Real.dist_eq]; linarith [hdiff, (integral_add_compl hU_meas hint).symm, hU_bound, hUc_bound,
    (mul_le_mul_of_nonneg_left hUc_meas hM0).trans_lt hk_dist]
/-- Weak convergence of `singleVonMisesVelocityMeasure` (`k → +∞`) to `strictAlignmentMeasure`. -/
theorem tendsto_integral_singleVonMises_atTop (σ : ℝ) (γ : UnitSphere 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    Tendsto (fun k : ℝ ↦ ∫ v, f v ∂singleVonMisesVelocityMeasure σ γ k)
      atTop (𝓝 (f (σ • (γ : EuclideanSpace ℝ (Fin 2))))) := by
  refine (tendsto_integral_vonMisesFisherMeasure_atTop γ
    (hf.comp ((continuous_const_smul σ).comp continuous_subtype_val))).congr fun k ↦ ?_
  rw [singleVonMisesVelocityMeasure_def, radialVelocityMeasure_def,
    integral_map (by fun_prop) hf.aestronglyMeasurable]; rfl
end SingleVonMises

/-! ### 5. Two-dimensional bimodal von Mises law and diffusion tensor
(`\eqref{bimodalvonMises}`–`\eqref{difftensor}`, `\eqref{eq:vonMises}`–`\eqref{eq:DiffVonMises}`) -/

section BimodalVonMises
/-- Planar bimodal von Mises directional density `(2π I₀(k))⁻¹ cosh(k ⟨γ, θ⟩)` on `UnitSphere 2`. -/
def bimodalVonMisesTurnDensity (γ : UnitSphere 2) (k : ℝ) (θ : UnitSphere 2) : ℝ :=
  (4 * Real.pi * Real.besselI 0 k)⁻¹ *
    (Real.exp (k * ⟪(γ : EuclideanSpace ℝ (Fin 2)), (θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ) +
      Real.exp (-k * ⟪(γ : EuclideanSpace ℝ (Fin 2)), (θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ))
theorem bimodalVonMisesTurnDensity_def (γ : UnitSphere 2) (k : ℝ) (θ : UnitSphere 2) :
    bimodalVonMisesTurnDensity γ k θ = (4 * Real.pi * Real.besselI 0 k)⁻¹ *
      (Real.exp (k * ⟪(γ : EuclideanSpace ℝ (Fin 2)), (θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ) +
        Real.exp (-k * ⟪(γ : EuclideanSpace ℝ (Fin 2)),
          (θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ)) := by rw [bimodalVonMisesTurnDensity]
/-- Hyperbolic cosine expression for `bimodalVonMisesTurnDensity`. -/
theorem bimodalVonMisesTurnDensity_eq_cosh (γ : UnitSphere 2) (k : ℝ) (θ : UnitSphere 2) :
    bimodalVonMisesTurnDensity γ k θ = (2 * Real.pi * Real.besselI 0 k)⁻¹ *
      Real.cosh (k * ⟪(γ : EuclideanSpace ℝ (Fin 2)), (θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ) := by
  rw [bimodalVonMisesTurnDensity_def, Real.cosh_eq, neg_mul]; ring
/-- `bimodalVonMisesTurnDensity γ k` is the average of single von Mises densities at `±γ`. -/
theorem bimodalVonMisesTurnDensity_eq_avg (γ : UnitSphere 2) (k : ℝ) (θ : UnitSphere 2) :
    bimodalVonMisesTurnDensity γ k θ =
      (vonMisesTurnDensity γ k θ + vonMisesTurnDensity (-γ) k θ) / 2 := by
  rw [bimodalVonMisesTurnDensity_def, vonMisesTurnDensity_def, vonMisesTurnDensity_def]
  change _ = (_ + _ * Real.exp (k * ⟪-(γ : EuclideanSpace ℝ (Fin 2)), θ.1⟫_ℝ)) / 2
  rw [inner_neg_left, mul_neg, ← neg_mul]; ring
/-- `bimodalVonMisesTurnDensity` is everywhere strictly positive. -/
theorem bimodalVonMisesTurnDensity_pos (γ : UnitSphere 2) (k : ℝ) (θ : UnitSphere 2) :
    0 < bimodalVonMisesTurnDensity γ k θ := by
  rw [bimodalVonMisesTurnDensity_eq_cosh]
  exact mul_pos (inv_pos.mpr (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos k)))
    (Real.cosh_pos _)
/-- Continuity of `bimodalVonMisesTurnDensity γ k`. -/
theorem continuous_bimodalVonMisesTurnDensity (γ : UnitSphere 2) (k : ℝ) :
    Continuous (bimodalVonMisesTurnDensity γ k) := by
  rw [show bimodalVonMisesTurnDensity γ k = fun θ : UnitSphere 2 ↦
      (2 * Real.pi * Real.besselI 0 k)⁻¹ *
        Real.cosh (k * ⟪(γ : EuclideanSpace ℝ (Fin 2)), (θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ) from
    funext (bimodalVonMisesTurnDensity_eq_cosh γ k)]; fun_prop
/-- Normalization of `bimodalVonMisesTurnDensity` against `sphereMeasure 2`. -/
theorem integral_bimodalVonMisesTurnDensity (γ : UnitSphere 2) (k : ℝ) :
    ∫ θ, bimodalVonMisesTurnDensity γ k θ ∂sphereMeasure 2 = 1 := by
  rw [show bimodalVonMisesTurnDensity γ k = fun θ ↦
      (vonMisesTurnDensity γ k θ + vonMisesTurnDensity (-γ) k θ) / 2 from
      funext (bimodalVonMisesTurnDensity_eq_avg γ k), integral_div, integral_add
      ((continuous_vonMisesTurnDensity γ k).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_vonMisesTurnDensity (-γ) k).integrable_of_hasCompactSupport
        (.of_compactSpace _)),
    integral_vonMisesTurnDensity, integral_vonMisesTurnDensity]; norm_num
/-- Evenness (`θ ↦ -θ` invariance) of `bimodalVonMisesTurnDensity`. -/
theorem bimodalVonMisesTurnDensity_neg (γ : UnitSphere 2) (k : ℝ) (θ : UnitSphere 2) :
    bimodalVonMisesTurnDensity γ k (-θ) = bimodalVonMisesTurnDensity γ k θ := by
  rw [bimodalVonMisesTurnDensity_eq_cosh, bimodalVonMisesTurnDensity_eq_cosh]
  change _ * Real.cosh (k * ⟪γ.1, -(θ : EuclideanSpace ℝ (Fin 2))⟫_ℝ) = _
  rw [inner_neg_right, mul_neg, Real.cosh_neg]

/-- Guarded scaled 2D bimodal von Mises velocity density on `σ • S¹` (zero when `σ ≤ 0`). -/
def bimodalVonMisesScaledDensity (σ : ℝ) (γ : UnitSphere 2) (k : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  scaledTurnDensity (by omega) σ (bimodalVonMisesTurnDensity γ k) v
theorem bimodalVonMisesScaledDensity_def (σ : ℝ) (γ : UnitSphere 2) (k : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : bimodalVonMisesScaledDensity σ γ k v =
      scaledTurnDensity (by omega) σ (bimodalVonMisesTurnDensity γ k) v := by
  rw [bimodalVonMisesScaledDensity]
/-- Hyperbolic cosine formula for `bimodalVonMisesScaledDensity` when `0 < σ` and `v ≠ 0`. -/
theorem bimodalVonMisesScaledDensity_eq_cosh {σ : ℝ} (hσ : 0 < σ) (γ : UnitSphere 2) (k : ℝ)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    bimodalVonMisesScaledDensity σ γ k v = (2 * Real.pi * σ * Real.besselI 0 k)⁻¹ *
      Real.cosh (k * ⟪(γ : EuclideanSpace ℝ (Fin 2)), ‖v‖⁻¹ • v⟫_ℝ) := by
  rw [bimodalVonMisesScaledDensity_def, scaledTurnDensity_of_pos (by omega) hσ,
    bimodalVonMisesTurnDensity_eq_cosh, TauCeti.coe_sphereDirection_of_ne_zero _ hv]
  change (σ ^ (2 - 1))⁻¹ * ((2 * Real.pi * Real.besselI 0 k)⁻¹ *
      Real.cosh (k * ⟪γ.1, ‖v‖⁻¹ • v⟫_ℝ)) = _
  simp only [Nat.add_one_sub_one, pow_one]; ring

/-- Directional bimodal von Mises probability measure on `UnitSphere 2`. -/
def bimodalVonMisesDirectionalMeasure (γ : UnitSphere 2) (k : ℝ) : Measure (UnitSphere 2) :=
  (1 / 2 : ℝ≥0∞) • TauCeti.Probability.vonMisesFisherMeasure γ k +
    (1 / 2 : ℝ≥0∞) • TauCeti.Probability.vonMisesFisherMeasure (-γ) k
theorem bimodalVonMisesDirectionalMeasure_def (γ : UnitSphere 2) (k : ℝ) :
    bimodalVonMisesDirectionalMeasure γ k =
      (1 / 2 : ℝ≥0∞) • TauCeti.Probability.vonMisesFisherMeasure γ k +
        (1 / 2 : ℝ≥0∞) • TauCeti.Probability.vonMisesFisherMeasure (-γ) k := by
  rw [bimodalVonMisesDirectionalMeasure]
/-- `bimodalVonMisesDirectionalMeasure γ k` is a probability measure for `0 ≤ k`. -/
theorem isProbabilityMeasure_bimodalVonMisesDirectionalMeasure (γ : UnitSphere 2) {k : ℝ}
    (hk : 0 ≤ k) : IsProbabilityMeasure (bimodalVonMisesDirectionalMeasure γ k) := by
  have := TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure γ hk
  have := TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure (-γ) hk
  exact ⟨by simp [bimodalVonMisesDirectionalMeasure_def, ENNReal.inv_two_add_inv_two]⟩
/-- Density representation of `bimodalVonMisesDirectionalMeasure γ k` for `0 ≤ k`. -/
theorem bimodalVonMisesDirectionalMeasure_eq_withDensity (γ : UnitSphere 2) {k : ℝ}
    (hk : 0 ≤ k) : bimodalVonMisesDirectionalMeasure γ k = (sphereMeasure 2).withDensity
      (fun θ ↦ ENNReal.ofReal (bimodalVonMisesTurnDensity γ k θ)) := by
  rw [bimodalVonMisesDirectionalMeasure_def, ← withDensity_vonMisesTurnDensity_eq (γ := γ) hk,
    ← withDensity_vonMisesTurnDensity_eq (γ := -γ) hk]
  ext s hs; have hm₁ := (continuous_vonMisesTurnDensity γ k).measurable.ennreal_ofReal
  have hm₂ := (continuous_vonMisesTurnDensity (-γ) k).measurable.ennreal_ofReal
  rw [add_apply, smul_apply, smul_apply, withDensity_apply _ hs, withDensity_apply _ hs,
    withDensity_apply _ hs]; simp_rw [smul_eq_mul]
  rw [← lintegral_const_mul _ hm₁, ← lintegral_const_mul _ hm₂,
    ← lintegral_add_left (hm₁.const_mul _)]
  refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
  rw [bimodalVonMisesTurnDensity_eq_avg, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (vonMisesTurnDensity_pos γ k θ).le)
      (mul_nonneg (by norm_num) (vonMisesTurnDensity_pos (-γ) k θ).le)]
  congr 1; ring
/-- Constant-speed 2D bimodal von Mises velocity distribution on `σ • S¹`. -/
def bimodalVonMisesVelocityMeasure (σ : ℝ) (γ : UnitSphere 2) (k : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  radialVelocityMeasure σ (bimodalVonMisesDirectionalMeasure γ k)
theorem bimodalVonMisesVelocityMeasure_def (σ : ℝ) (γ : UnitSphere 2) (k : ℝ) :
    bimodalVonMisesVelocityMeasure σ γ k =
      radialVelocityMeasure σ (bimodalVonMisesDirectionalMeasure γ k) := by
  rw [bimodalVonMisesVelocityMeasure]
/-- `bimodalVonMisesVelocityMeasure σ γ k` is a probability measure for `0 ≤ k`. -/
theorem isProbabilityMeasure_bimodalVonMisesVelocityMeasure (σ : ℝ) (γ : UnitSphere 2) {k : ℝ}
    (hk : 0 ≤ k) : IsProbabilityMeasure (bimodalVonMisesVelocityMeasure σ γ k) := by
  have := isProbabilityMeasure_bimodalVonMisesDirectionalMeasure γ hk
  rw [bimodalVonMisesVelocityMeasure_def]; infer_instance
/-- `bimodalVonMisesVelocityMeasure σ γ k` is the midpoint mixture of single laws at `±γ`. -/
theorem bimodalVonMisesVelocityMeasure_eq_avg (σ : ℝ) (γ : UnitSphere 2) (k : ℝ) :
    bimodalVonMisesVelocityMeasure σ γ k = (1 / 2 : ℝ≥0∞) • singleVonMisesVelocityMeasure σ γ k +
      (1 / 2 : ℝ≥0∞) • singleVonMisesVelocityMeasure σ (-γ) k := by
  have hm : Measurable (fun θ : UnitSphere 2 ↦ σ • (θ : EuclideanSpace ℝ (Fin 2))) := by fun_prop
  rw [bimodalVonMisesVelocityMeasure_def, radialVelocityMeasure_def,
    bimodalVonMisesDirectionalMeasure_def, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    singleVonMisesVelocityMeasure_def, singleVonMisesVelocityMeasure_def,
    radialVelocityMeasure_def, radialVelocityMeasure_def]
/-- Density identity matching `bimodalVonMisesVelocityMeasure` to its scaled density. -/
theorem bimodalVonMisesVelocityMeasure_eq_sphereVelocityMeasure {σ : ℝ} (hσ : 0 < σ)
    (γ : UnitSphere 2) {k : ℝ} (hk : 0 ≤ k) : bimodalVonMisesVelocityMeasure σ γ k =
      sphereVelocityMeasure 2 σ (bimodalVonMisesScaledDensity σ γ k) := by
  rw [show bimodalVonMisesScaledDensity σ γ k =
      scaledTurnDensity (by omega) σ (bimodalVonMisesTurnDensity γ k) from
      funext (bimodalVonMisesScaledDensity_def σ γ k),
    bimodalVonMisesVelocityMeasure_def, bimodalVonMisesDirectionalMeasure_eq_withDensity γ hk,
    ← sphereVelocityMeasure_scaledTurnDensity (by omega) hσ
      (continuous_bimodalVonMisesTurnDensity γ k).measurable]
/-- Negation invariance of `bimodalVonMisesVelocityMeasure σ γ k`. -/
theorem bimodalVonMisesVelocityMeasure_neg_invariant (σ : ℝ) (γ : UnitSphere 2) (k : ℝ) :
    (bimodalVonMisesVelocityMeasure σ γ k).map (fun v ↦ -v) =
      bimodalVonMisesVelocityMeasure σ γ k := by
  let f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearIsometryEquiv.neg ℝ
  have hf_map (m : UnitSphere 2) : (singleVonMisesVelocityMeasure σ m k).map (fun v ↦ -v) =
      singleVonMisesVelocityMeasure σ (-m) k := by
    have hm1 : Measurable (fun θ : UnitSphere 2 ↦ σ • (θ : EuclideanSpace ℝ (Fin 2))) := by fun_prop
    rw [singleVonMisesVelocityMeasure_def, radialVelocityMeasure_def,
      Measure.map_map measurable_neg hm1]
    have hcomp : ((fun v : EuclideanSpace ℝ (Fin 2) ↦ -v) ∘
        (fun θ : UnitSphere 2 ↦ σ • (θ : EuclideanSpace ℝ (Fin 2)))) =
        (fun θ : UnitSphere 2 ↦ σ • (θ : EuclideanSpace ℝ (Fin 2))) ∘
          Subtype.map f (fun x hx ↦ by simpa using hx) := by
      funext θ; dsimp only [Function.comp_apply]; rw [Subtype.map_coe]; simp [f, smul_neg]
    rw [hcomp, ← Measure.map_map hm1 (f.continuous.measurable.subtype_map _),
      f.map_vonMisesFisherMeasure]; rfl
  rw [bimodalVonMisesVelocityMeasure_eq_avg, Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable, hf_map γ, hf_map (-γ), neg_neg, add_comm]
/-- Expectation of the 2D bimodal von Mises law vanishes (`𝔼_q = 0`). -/
@[simp] theorem turnExpectation_bimodalVonMises (σ : ℝ) (γ : UnitSphere 2) {k : ℝ} (hk : 0 ≤ k) :
    turnExpectation (bimodalVonMisesVelocityMeasure σ γ k) = 0 := by
  have := isProbabilityMeasure_singleVonMisesVelocityMeasure σ γ hk
  have := isProbabilityMeasure_singleVonMisesVelocityMeasure σ (-γ) hk
  have hi1 : Integrable (fun v ↦ v) (singleVonMisesVelocityMeasure σ γ k) :=
    (memLp_id_radialVelocityMeasure σ _ 1).integrable le_rfl
  have hi2 : Integrable (fun v ↦ v) (singleVonMisesVelocityMeasure σ (-γ) k) :=
    (memLp_id_radialVelocityMeasure σ _ 1).integrable le_rfl
  rw [turnExpectation_def, bimodalVonMisesVelocityMeasure_eq_avg,
    integral_add_measure (hi1.smul_measure (by simp)) (hi2.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, ← turnExpectation_def, ← turnExpectation_def,
    turnExpectation_singleVonMises σ γ hk, turnExpectation_singleVonMises σ (-γ) hk,
    show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]]
  change (1 / 2 : ℝ) • _ + (1 / 2 : ℝ) • (_ • (-(γ : EuclideanSpace ℝ (Fin 2)))) = 0
  rw [smul_neg, smul_neg, add_neg_cancel]

/-- Exact variance–covariance matrix of the 2D bimodal von Mises velocity law (`0 ≤ k`). -/
theorem turnCovMatrix_bimodalVonMises (σ : ℝ) (γ : UnitSphere 2) {k : ℝ} (hk : 0 ≤ k) :
    turnCovMatrix (bimodalVonMisesVelocityMeasure σ γ k) =
      σ ^ 2 • (((1 / 2 : ℝ) * (1 - Real.besselI 2 k / Real.besselI 0 k)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.besselI 2 k / Real.besselI 0 k) •
          Matrix.vecMulVec (γ : EuclideanSpace ℝ (Fin 2)) (γ : EuclideanSpace ℝ (Fin 2))) := by
  have := isProbabilityMeasure_singleVonMisesVelocityMeasure σ γ hk
  have := isProbabilityMeasure_singleVonMisesVelocityMeasure σ (-γ) hk
  have hm (m : UnitSphere 2) : MemLp id 2 (singleVonMisesVelocityMeasure σ m k) :=
    memLp_id_radialVelocityMeasure σ _ 2
  have hsingle (m : UnitSphere 2) [IsProbabilityMeasure (singleVonMisesVelocityMeasure σ m k)]
      (i j : Fin 2) : ∫ v, v i * v j ∂singleVonMisesVelocityMeasure σ m k = σ ^ 2 * (((1 / 2 : ℝ) *
        (1 - Real.besselI 2 k / Real.besselI 0 k)) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
        (Real.besselI 2 k / Real.besselI 0 k) * (m : EuclideanSpace ℝ (Fin 2)) i *
          (m : EuclideanSpace ℝ (Fin 2)) j) := by
    have hcov := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j)
      (turnCovMatrix_singleVonMises σ m hk)
    rw [turnCovMatrix_eq_secondMoment_sub_outer _ (hm m) i j,
      turnExpectation_singleVonMises σ m hk] at hcov
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      PiLp.smul_apply] at hcov; linarith [hcov]
  ext i j; have hi (m : UnitSphere 2) : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i * v j)
      (singleVonMisesVelocityMeasure σ m k) :=
    ((hm m).continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)).integrable_mul
      ((hm m).continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j))
  rw [turnCovMatrix_apply, turnExpectation_bimodalVonMises σ γ hk]
  simp only [PiLp.zero_apply, sub_zero]; rw [bimodalVonMisesVelocityMeasure_eq_avg,
    integral_add_measure ((hi γ).smul_measure (by simp)) ((hi (-γ)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div],
    smul_eq_mul, hsingle γ i j, hsingle (-γ) i j]
  change 1 / 2 * (σ ^ 2 * (_ + _ * γ.1 i * γ.1 j)) +
      1 / 2 * (σ ^ 2 * (_ + _ * (-(γ : EuclideanSpace ℝ (Fin 2))) i *
        (-(γ : EuclideanSpace ℝ (Fin 2))) j)) = _
  simp only [PiLp.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]; ring

/-- Anisotropic diffusion tensor `μ⁻¹ • turnCovMatrix (bimodalVonMisesVelocityMeasure σ γ k)`. -/
def bimodalVonMisesDiffTensor (σ μ : ℝ) (γ : UnitSphere 2) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  μ⁻¹ • turnCovMatrix (bimodalVonMisesVelocityMeasure σ γ k)
theorem bimodalVonMisesDiffTensor_def (σ μ : ℝ) (γ : UnitSphere 2) (k : ℝ) :
    bimodalVonMisesDiffTensor σ μ γ k =
      μ⁻¹ • turnCovMatrix (bimodalVonMisesVelocityMeasure σ γ k) := by
  rw [bimodalVonMisesDiffTensor]
/-- Closed-form spectral decomposition of `bimodalVonMisesDiffTensor` for `0 ≤ k`. -/
theorem bimodalVonMisesDiffTensor_eq (σ μ : ℝ) (γ : UnitSphere 2) {k : ℝ} (hk : 0 ≤ k) :
    bimodalVonMisesDiffTensor σ μ γ k =
      (σ ^ 2 / (2 * μ) * (1 - Real.besselI 2 k / Real.besselI 0 k)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) + (σ ^ 2 / μ * (Real.besselI 2 k / Real.besselI 0 k)) •
        Matrix.vecMulVec (γ : EuclideanSpace ℝ (Fin 2)) (γ : EuclideanSpace ℝ (Fin 2)) := by
  rw [bimodalVonMisesDiffTensor_def, turnCovMatrix_bimodalVonMises σ γ hk, smul_smul, smul_add,
    smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
/-- Symmetry (`IsHermitian`) of `bimodalVonMisesDiffTensor`. -/
theorem isHermitian_bimodalVonMisesDiffTensor (σ μ : ℝ) (γ : UnitSphere 2) (k : ℝ) :
    (bimodalVonMisesDiffTensor σ μ γ k).IsHermitian := by
  rw [bimodalVonMisesDiffTensor_def]
  exact (turnCovMatrix_isHermitian _).smul (isSelfAdjoint_iff.mpr (star_trivial _))
/-- The 2D bimodal von Mises covariance matrix is positive definite for `0 < σ`, `0 ≤ k`. -/
theorem posDef_turnCovMatrix_bimodalVonMises {σ : ℝ} (hσ : 0 < σ) (γ : UnitSphere 2) {k : ℝ}
    (hk : 0 ≤ k) : (turnCovMatrix (bimodalVonMisesVelocityMeasure σ γ k)).PosDef := by
  rw [turnCovMatrix_bimodalVonMises σ γ hk]
  have hiso : 0 < (1 / 2 : ℝ) * (1 - Real.besselI 2 k / Real.besselI 0 k) := by
    rw [one_sub_besselI_two_div_zero hk]; exact Real.besselIRatioDiv_pos (by norm_num) k
  have h2 : ((Real.besselI 2 k / Real.besselI 0 k) • Matrix.vecMulVec
      (γ : EuclideanSpace ℝ (Fin 2)) (γ : EuclideanSpace ℝ (Fin 2))).PosSemidef := by
    refine Matrix.PosSemidef.smul (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm]) fun x ↦ ?_)
      (besselI_two_div_zero_nonneg hk)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    rw [show (∑ i : Fin 2, x i * ∑ j : Fin 2, γ.1 i * γ.1 j * x j) =
        (∑ i : Fin 2, x i * γ.1 i) ^ 2 by
      simp only [Finset.sum_mul, Finset.mul_sum, sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    exact sq_nonneg _
  exact ((Matrix.PosDef.one.smul hiso).add_posSemidef h2).smul (sq_pos_of_pos hσ)
/-- The bimodal von Mises diffusion tensor is positive definite for `σ > 0`, `μ > 0`, `k ≥ 0`. -/
theorem posDef_bimodalVonMisesDiffTensor {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (γ : UnitSphere 2)
    {k : ℝ} (hk : 0 ≤ k) : (bimodalVonMisesDiffTensor σ μ γ k).PosDef := by
  rw [bimodalVonMisesDiffTensor_def]
  exact (posDef_turnCovMatrix_bimodalVonMises hσ γ hk).smul (inv_pos.mpr hμ)
/-- Quadratic form of `bimodalVonMisesDiffTensor`. -/
theorem inner_toEuclideanLin_bimodalVonMisesDiffTensor (σ μ : ℝ) (γ : UnitSphere 2) {k : ℝ}
    (hk : 0 ≤ k) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ⟪ξ, (bimodalVonMisesDiffTensor σ μ γ k).toEuclideanLin ξ⟫_ℝ =
      (σ ^ 2 / (2 * μ) * (1 - Real.besselI 2 k / Real.besselI 0 k)) * ‖ξ‖ ^ 2 +
        (σ ^ 2 / μ * (Real.besselI 2 k / Real.besselI 0 k)) * ⟪γ.1, ξ⟫_ℝ ^ 2 := by
  rw [bimodalVonMisesDiffTensor_eq σ μ γ hk]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
    inner_smul_right, inner_one_toEuclideanLin, inner_vecMulVec_toEuclideanLin]
/-- Uniform ellipticity bounds for `bimodalVonMisesDiffTensor`. -/
theorem bimodalVonMisesDiffTensor_elliptic_bounds (σ : ℝ) {μ : ℝ} (hμ : 0 < μ) (γ : UnitSphere 2)
    {k : ℝ} (hk : 0 ≤ k) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (σ ^ 2 / (2 * μ) * (1 - Real.besselI 2 k / Real.besselI 0 k)) * ‖ξ‖ ^ 2 ≤
        ⟪ξ, (bimodalVonMisesDiffTensor σ μ γ k).toEuclideanLin ξ⟫_ℝ ∧
      ⟪ξ, (bimodalVonMisesDiffTensor σ μ γ k).toEuclideanLin ξ⟫_ℝ ≤
        (σ ^ 2 / (2 * μ) * (1 + Real.besselI 2 k / Real.besselI 0 k)) * ‖ξ‖ ^ 2 := by
  rw [inner_toEuclideanLin_bimodalVonMisesDiffTensor σ μ γ hk ξ]
  have hratio_nn := besselI_two_div_zero_nonneg hk
  have hcoeff : 0 ≤ σ ^ 2 / μ * (Real.besselI 2 k / Real.besselI 0 k) := by positivity
  have hle := mul_le_mul_of_nonneg_left (inner_unitSphere_sq_le_sq γ ξ) hcoeff
  have hid : σ ^ 2 / (2 * μ) * (1 - Real.besselI 2 k / Real.besselI 0 k) * ‖ξ‖ ^ 2 +
      σ ^ 2 / μ * (Real.besselI 2 k / Real.besselI 0 k) * ‖ξ‖ ^ 2 =
      σ ^ 2 / (2 * μ) * (1 + Real.besselI 2 k / Real.besselI 0 k) * ‖ξ‖ ^ 2 := by ring
  exact ⟨le_add_of_nonneg_right (mul_nonneg hcoeff (sq_nonneg _)), by linarith [hle, hid]⟩
/-- At `k = 0`, `bimodalVonMisesVelocityMeasure σ γ 0` reduces to `uniformVelocityMeasure 2 σ`. -/
@[simp] theorem bimodalVonMisesVelocityMeasure_zero (σ : ℝ) (γ : UnitSphere 2) :
    bimodalVonMisesVelocityMeasure σ γ 0 = uniformVelocityMeasure 2 σ := by
  rw [bimodalVonMisesVelocityMeasure_eq_avg, singleVonMisesVelocityMeasure_zero,
    singleVonMisesVelocityMeasure_zero, ← add_smul, ENNReal.add_halves, one_smul]
/-- At `k = 0`, `bimodalVonMisesDiffTensor` reduces to the isotropic matrix `(σ² / (2μ)) I₂`. -/
@[simp] theorem bimodalVonMisesDiffTensor_zero (σ μ : ℝ) (γ : UnitSphere 2) :
    bimodalVonMisesDiffTensor σ μ γ 0 = (σ ^ 2 / (2 * μ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [bimodalVonMisesDiffTensor_eq σ μ γ le_rfl]; simp
/-- Large-concentration limit (`k → +∞`): bimodal covariance converges to `σ² γ γᵀ`. -/
theorem tendsto_turnCovMatrix_bimodalVonMises_atTop (σ : ℝ) (γ : UnitSphere 2) :
    Tendsto (fun k : ℝ ↦ turnCovMatrix (bimodalVonMisesVelocityMeasure σ γ k))
      atTop (𝓝 (σ ^ 2 • Matrix.vecMulVec (γ : EuclideanSpace ℝ (Fin 2))
        (γ : EuclideanSpace ℝ (Fin 2)))) := by
  have h1 : Tendsto (fun k : ℝ ↦ (1 / 2 : ℝ) * (1 - Real.besselI 2 k / Real.besselI 0 k))
      atTop (𝓝 ((1 / 2 : ℝ) * (1 - 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_besselI_two_div_zero_atTop)
  have hmat := (tendsto_const_nhds (x := σ ^ 2)).smul
    ((h1.smul (tendsto_const_nhds (x := (1 : Matrix (Fin 2) (Fin 2) ℝ)))).add
      (tendsto_besselI_two_div_zero_atTop.smul
        (tendsto_const_nhds (x := Matrix.vecMulVec γ.1.ofLp γ.1.ofLp))))
  rw [show σ ^ 2 • (((1 / 2 : ℝ) * (1 - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : ℝ) • Matrix.vecMulVec γ.1.ofLp γ.1.ofLp) =
      σ ^ 2 • Matrix.vecMulVec γ.1.ofLp γ.1.ofLp by norm_num] at hmat
  exact hmat.congr' (by filter_upwards [eventually_ge_atTop 0] with k hk using
    (turnCovMatrix_bimodalVonMises σ γ hk).symm)
/-- Large-concentration limit (`k → +∞`): diffusion tensor converges to `(σ² / μ) γ γᵀ`. -/
theorem tendsto_bimodalVonMisesDiffTensor_atTop (σ μ : ℝ) (γ : UnitSphere 2) :
    Tendsto (fun k : ℝ ↦ bimodalVonMisesDiffTensor σ μ γ k)
      atTop (𝓝 ((σ ^ 2 / μ) • Matrix.vecMulVec (γ : EuclideanSpace ℝ (Fin 2))
        (γ : EuclideanSpace ℝ (Fin 2)))) := by
  rw [show (σ ^ 2 / μ) • Matrix.vecMulVec γ.1.ofLp γ.1.ofLp =
      (μ⁻¹ : ℝ) • (σ ^ 2 • Matrix.vecMulVec γ.1.ofLp γ.1.ofLp) by rw [smul_smul, div_eq_inv_mul]]
  exact (tendsto_turnCovMatrix_bimodalVonMises_atTop σ γ).const_smul μ⁻¹
/-- Weak limit of `bimodalVonMisesVelocityMeasure` (`k → +∞`) is `(δ_{σ γ} + δ_{-σ γ}) / 2`. -/
theorem tendsto_integral_bimodalVonMises_atTop (σ : ℝ) (γ : UnitSphere 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    Tendsto (fun k : ℝ ↦ ∫ v, f v ∂bimodalVonMisesVelocityMeasure σ γ k)
      atTop (𝓝 ((f (σ • (γ : EuclideanSpace ℝ (Fin 2))) +
        f (-(σ • (γ : EuclideanSpace ℝ (Fin 2))))) / 2)) := by
  have h1 := tendsto_integral_singleVonMises_atTop σ γ hf
  have h2 : Tendsto (fun k : ℝ ↦ ∫ v, f v ∂singleVonMisesVelocityMeasure σ (-γ) k)
      atTop (𝓝 (f (-(σ • (γ : EuclideanSpace ℝ (Fin 2)))))) := by
    simpa [smul_neg] using tendsto_integral_singleVonMises_atTop σ (-γ) hf
  refine ((h1.add h2).div_const 2).congr' ?_; filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
  have := isProbabilityMeasure_singleVonMisesVelocityMeasure σ γ hk
  have := isProbabilityMeasure_singleVonMisesVelocityMeasure σ (-γ) hk
  have hi (m : UnitSphere 2) : Integrable f (singleVonMisesVelocityMeasure σ m k) := by
    rw [singleVonMisesVelocityMeasure_def, radialVelocityMeasure_def]
    exact (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).2 ((hf.comp
      ((continuous_const_smul σ).comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  rw [bimodalVonMisesVelocityMeasure_eq_avg,
    integral_add_measure ((hi γ).smul_measure (by simp)) ((hi (-γ)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div], smul_eq_mul]; ring

end BimodalVonMises

/-! ### 6. Concrete `[Nontrivial]` and erratum witnesses -/

section Witnesses

/-- Concrete normalization check: `velNormFactor 2 1 3 = 4`. -/
theorem velNormFactor_two_one_three_eq : velNormFactor 2 1 3 = 4 := by
  rw [velNormFactor_of_lt (by norm_num)]; norm_num
/-- Concrete normalization check: `velNormFactor 3 2 2 = 4`. -/
theorem velNormFactor_three_two_two_eq : velNormFactor 3 2 2 = 4 := by
  rw [velNormFactor_self]; norm_num
/-- **Concrete Erratum #2 witness** (`n = 2`, `σ = 2`): true uniform covariance `2 • 1 ≠ 1`. -/
theorem uniformSphereCovMatrix_ne_source_erratum :
    turnCovMatrix (uniformVelocityMeasure 2 2) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (2 ^ 2 / (velNormFactor 2 2 2 * (2 : ℝ))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ turnCovMatrix (uniformVelocityMeasure 2 2) ≠
        (2 ^ 2 / (velNormFactor 2 2 2 * (2 : ℝ))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨by rw [turnCovMatrix_uniformVelocityMeasure (by omega)]; norm_num,
    by rw [velNormFactor_self]; norm_num,
    turnCovMatrix_uniformVelocityMeasure_ne_erratum (by omega) (by norm_num) (by norm_num)⟩

/-- Concrete strict-alignment witness: nonzero drift `e₀` and singular covariance `0`. -/
theorem strictAlignment_witness : let γ : UnitSphere 2 := defaultUnitSphere (by omega)
    turnExpectation (strictAlignmentMeasure 1 γ) ≠ 0 ∧ turnCovMatrix (strictAlignmentMeasure 1 γ) =
      0 ∧ ¬ (turnCovMatrix (strictAlignmentMeasure 1 γ)).PosDef := by
  intro γ; refine ⟨?_, turnCovMatrix_strictAlignmentMeasure 1 γ, fun hpos ↦ ?_⟩
  · rw [turnExpectation_strictAlignmentMeasure, one_smul]; exact ne_zero_of_mem_sphere one_ne_zero γ
  · have hdiag := hpos.diag_pos (i := 0)
    rw [turnCovMatrix_strictAlignmentMeasure] at hdiag; simp at hdiag

/-- Concrete 2D single von Mises witness (`σ = 1`, `k = 1`, `γ = e₀`): nonzero drift & `PosDef`. -/
theorem singleVonMises_witness : let γ : UnitSphere 2 := defaultUnitSphere (by omega)
    turnExpectation (singleVonMisesVelocityMeasure 1 γ 1) ≠ 0 ∧
      (turnCovMatrix (singleVonMisesVelocityMeasure 1 γ 1)).PosDef := by
  intro γ; refine ⟨?_, posDef_turnCovMatrix_singleVonMises one_pos γ zero_le_one⟩
  rw [turnExpectation_singleVonMises 1 γ zero_le_one, one_mul,
    show Real.besselI 1 1 / Real.besselI 0 1 = Real.besselIRatio 0 1 by
      simpa using (Real.besselIRatio_eq_div 0 one_pos).symm]
  exact smul_ne_zero (Real.besselIRatio_pos (by norm_num) one_pos).ne'
    (ne_zero_of_mem_sphere one_ne_zero γ)

/-- Concrete 2D bimodal von Mises witness (`σ = 1`, `μ = 1`, `γ = e₀`): zero drift, `PosDef` and
strict anisotropy at `k = 1`, isotropic `(1/2) I₂` at `k = 0`, and non-`PosDef` at `σ = 0`. -/
theorem bimodalVonMises_witness : let γ : UnitSphere 2 := defaultUnitSphere (by omega)
    turnExpectation (bimodalVonMisesVelocityMeasure 1 γ 1) = 0 ∧
      (bimodalVonMisesDiffTensor 1 1 γ 1).PosDef ∧
      bimodalVonMisesDiffTensor 1 1 γ 1 1 1 < bimodalVonMisesDiffTensor 1 1 γ 1 0 0 ∧
      bimodalVonMisesDiffTensor 1 1 γ 0 0 0 = 1 / 2 ∧
      bimodalVonMisesDiffTensor 1 1 γ 0 1 1 = 1 / 2 ∧
      ¬ (bimodalVonMisesDiffTensor 0 1 γ 1).PosDef := by
  intro γ; refine ⟨turnExpectation_bimodalVonMises 1 γ zero_le_one,
    posDef_bimodalVonMisesDiffTensor one_pos one_pos γ zero_le_one, ?_, ?_, ?_, ?_⟩
  · rw [bimodalVonMisesDiffTensor_eq 1 1 γ zero_le_one]
    have hγ0 : (γ : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
      simp [γ, defaultUnitSphere_def, EuclideanSpace.single]
    have hγ1 : (γ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
      simp [γ, defaultUnitSphere_def, EuclideanSpace.single]
    have hpos : 0 < Real.besselI 2 1 / Real.besselI 0 1 :=
      div_pos (Real.besselI_pos (by norm_num) one_pos) (Real.besselI_zero_left_pos 1)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, hγ0, hγ1, one_pow, div_one, mul_one, mul_zero, add_zero, ↓reduceIte]; linarith
  · rw [bimodalVonMisesDiffTensor_zero]; simp
  · rw [bimodalVonMisesDiffTensor_zero]; simp
  · rw [bimodalVonMisesDiffTensor_eq 0 1 γ zero_le_one]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      zero_smul, add_zero]
    intro hpos; have hdiag := hpos.diag_pos (i := 0); simp at hdiag

end Witnesses

end Papers.arxiv_2404_00400

end
