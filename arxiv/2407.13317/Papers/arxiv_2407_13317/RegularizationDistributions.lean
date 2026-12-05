module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Isidro, Claudio F. Paganini,
   Alessandro Pesci, "Gravitation as a Statistical Theory on the Light Cone", arXiv:2407.13317
   (v1), https://arxiv.org/abs/2407.13317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Papers.arxiv_2407_13317.LightConeGeometry
public import Papers.arxiv_2407_13317.LightConeProbability

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Regularization Distributions on the Light Cone and Radial Rescaling Counterexample

Formalization of Appendix B, the expectation perturbation identity
of Section 7.2, and the concrete four-dimensional Minkowski counterexample to radial coordinate
rescaling without Jacobian factor in *Gravitation as a Statistical Theory on the Light Cone*
(`arXiv:2407.13317v1`) under standard Lean axioms.

## Main declarations

* Radial-Dirac shell regularization `P₀ = (4π)⁻¹ δ(ε⁻¹ - λ)`:
  `shellLightConeMeasure`, `isProbabilityMeasure_shellLightConeMeasure`,
  `integrable_sq_norm_shellLightConeMeasure`, `radialMean_shellLightConeMeasure`,
  `lightConeExpectation_shellLightConeMeasure`, `isDegenerateOfOrder_one_shellLightConeMeasure`,
  `not_isDegenerateOfOrder_two_shellLightConeMeasure`,
  `gravitationalDissipation_shellLightConeMeasure_dualTimelike`,
  `gravitationalDissipation_shellLightConeMeasure_dualSpacelike_pos`.
* Hard-cutoff regularization `P₁(λ, k) = (ε / (4π)) θ(λ) θ(ε⁻¹ - λ)`:
  `cutoffDensity`, `cutoffLightConeMeasure`, `integral_cutoffDensity_eq_one`,
  `isProbabilityMeasure_cutoffLightConeMeasure`, `integrable_sq_cutoffDensity`,
  `radialMean_cutoffDensity`, `lightConeExpectation_cutoffLightConeMeasure`,
  `gravitationalDissipation_posDef_cutoffLightConeMeasure`,
  `gravitationalDissipation_cutoffLightConeMeasure_dualTimelike`.
* Exponential `iε` regularization `P₂(λ, k) = (ε / (4π)) exp(-ε λ)`:
  `expDensity`, `expLightConeMeasure`, `integral_expDensity_eq_one`,
  `isProbabilityMeasure_expLightConeMeasure`, `integrable_sq_expDensity`,
  `radialMean_expDensity`, `lightConeExpectation_expLightConeMeasure`,
  `gravitationalDissipation_posDef_expLightConeMeasure`,
  `gravitationalDissipation_expLightConeMeasure_dualTimelike`.
* Spacetime-dependent regularization `ε(x)` and expectation perturbation linearity:
  `shellStateDensity`, `shellStateDensity_eq_one`, `mvfderiv_shellStateDensity_eq_zero`,
  `variableCutoffDensity`, `cutoffStateDensity`, `cutoffStateDensity_eq`,
  `mvfderiv_cutoffStateDensity`, `mvfderiv_cutoffStateDensity_ne_zero_iff`,
  `variableExpDensity`, `expStateDensity`, `expStateDensity_eq`,
  `mvfderiv_expStateDensity`, `mvfderiv_expStateDensity_ne_zero_iff`,
  `lightConeExpectation_signedPerturbation`.
* Concrete counterexample on four-dimensional Minkowski spacetime:
  `rescaledDensity_not_probability_and_not_unit_expectation`.

## Source correspondence

* `main.tex` (`arXiv:2407.13317v1`):
  - Appendix B (`\label{sec:regularization}`, Eqs. `(B.1)`–`(B.12)`, lines 600–637):
    `shellLightConeMeasure`, `cutoffDensity`, `cutoffLightConeMeasure`, `expDensity`,
    `expLightConeMeasure`, normalization, radial means `λ_avg`, expectation vectors, degeneracy vs.
    strict positive definiteness, and spacetime-dependent regularization state densities `χ_i(x)`.
  - Section 7.2 (`\label{sec:outlook}`, Eq. `(7.2)`, lines 557–561):
    `lightConeExpectation_signedPerturbation`.
  - Section 4 (`\label{sec:probonlightcone}`, lines 350–365):
    `rescaledDensity_not_probability_and_not_unit_expectation`.

## Formalization Notes

* In `Lemma 4.4` (`main.tex` lines 350–364), setting `P̃(λ, k) = P(α λ, k)` without the radial
  Jacobian factor `α` scales the total integral to `α⁻¹`, so at `α = √λ_avg` (`α = √2` for
  `P = expDensity (1 / 2)`) the unscaled coordinate density fails to define a probability measure,
  whereas the probability-preserving pushforward measure `dP(α n)` scales expectation by `α⁻¹` and
  attains unit timelike normalization at `α = λ_avg = 2` rather than `α = √2`
  (`rescaledDensity_not_probability_and_not_unit_expectation`).
-/

public section
noncomputable section

namespace Papers.arxiv_2407_13317

open Bundle Filter MeasureTheory Metric Set Topology
open TauCeti.Manifold (ContMDiffNondegenerateMetric TimeOrientation IsLorentzianMetric)
open LorentzianGeometry (PastLightConeFiber LorentzOrthonormalFrame tetradProductMeasure
  sphericalSurfaceMeasure sphericalSurfaceMeasure_univ_fin3
  sphericalSurfaceMeasure_univ_fin3_toReal MinkowskiSpace minkowskiMetric
  minkowskiTimeOrientation minkowskiFrame)
open scoped ENNReal Manifold Pointwise RealInnerProductSpace Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Internal Spherical and Radial Integration Helpers -/

section InternalHelpers

private theorem integrable_of_integral_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : ∫ x, f x ∂μ ≠ 0) : Integrable f μ := by
  by_contra hni; exact hf (integral_undef hni)

private theorem sigmaFinite_comap_Ioi_val :
    SigmaFinite (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume) := by
  refine SigmaFinite.of_map _ continuous_subtype_val.aemeasurable ?_
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap]; infer_instance

private def sphereHomeomorphOfLinearIsometry
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun k := ⟨L k.1, by simp [mem_sphere_zero_iff_norm.1 k.2]⟩
  invFun k := ⟨L.symm k.1, by simp [mem_sphere_zero_iff_norm.1 k.2]⟩
  left_inv k := by ext; simp
  right_inv k := by ext; simp
  continuous_toFun := continuous_induced_rng.2 (L.continuous.comp continuous_induced_dom)
  continuous_invFun := continuous_induced_rng.2 (L.symm.continuous.comp continuous_induced_dom)

private theorem measurePreserving_sphereHomeomorphOfLinearIsometry
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving (sphereHomeomorphOfLinearIsometry L)
      (sphericalSurfaceMeasure 3) (sphericalSurfaceMeasure 3) := by
  let e := sphereHomeomorphOfLinearIsometry L
  refine ⟨e.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.continuous.measurable hs]
  change (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (e ⁻¹' s) =
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere s
  rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere_apply'
      (hs.preimage e.continuous.measurable),
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere_apply' hs]
  congr 1
  have hpre : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (e ⁻¹' s)) =
      L ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, _, ⟨k, hks, rfl⟩, rfl⟩
      exact ⟨t, ht, (e k).1, ⟨e k, hks, rfl⟩, (map_smul L t k.1).symm⟩
    · rintro x ⟨t, ht, _, ⟨u, hus, rfl⟩, hLx⟩
      refine ⟨t, ht, (e.symm u).1, ⟨e.symm u, ?_, rfl⟩, ?_⟩
      · simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hus
      · apply L.injective
        change L (t • L.symm u.1) = L x
        rw [map_smul, L.apply_symm_apply]
        exact hLx
  rw [hpre]; exact L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding _

private theorem integral_sphericalSurfaceMeasure_coord_eq_zero (i : Fin 3) :
    ∫ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (k.1 : EuclideanSpace ℝ (Fin 3)) i ∂sphericalSurfaceMeasure 3 = 0 := by
  let L := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
  let e := sphereHomeomorphOfLinearIsometry L
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun k ↦ k.1 i
  have hinv := (measurePreserving_sphereHomeomorphOfLinearIsometry L).integral_comp
    e.measurableEmbedding f
  have hneg : (fun k ↦ f (e k)) = fun k ↦ -f k := by
    ext k; simp [f, e, L, sphereHomeomorphOfLinearIsometry]
  rw [hneg, integral_neg] at hinv; linarith

private theorem integral_sphericalSurfaceMeasure_coord_sq (i : Fin 3) :
    ∫ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((k.1 : EuclideanSpace ℝ (Fin 3)) i) ^ 2 ∂sphericalSurfaceMeasure 3 =
        4 * Real.pi / 3 := by
  have hswap : ∀ j : Fin 3,
      ∫ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (k.1 j) ^ 2 ∂sphericalSurfaceMeasure 3 =
        ∫ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (k.1 i) ^ 2 ∂sphericalSurfaceMeasure 3 := fun j ↦ by
    let L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    let e := sphereHomeomorphOfLinearIsometry L
    have hcomp := (measurePreserving_sphereHomeomorphOfLinearIsometry L).integral_comp
      e.measurableEmbedding (fun k ↦ (k.1 i) ^ 2)
    have hfn : (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ ((e k).1 i) ^ 2) =
        fun k ↦ (k.1 j) ^ 2 := by
      ext k; change ((L k.1) i) ^ 2 = (k.1 j) ^ 2; simp [L]
    rwa [hfn] at hcomp
  have hint : ∀ j : Fin 3, Integrable (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (k.1 j) ^ 2) (sphericalSurfaceMeasure 3) := fun j ↦
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_subtype_val).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : ∑ j : Fin 3,
      (∫ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (k.1 j) ^ 2 ∂sphericalSurfaceMeasure 3) = 4 * Real.pi := by
    have h1 : ∫ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((k.1 0) ^ 2 + (k.1 1) ^ 2 + (k.1 2) ^ 2) ∂sphericalSurfaceMeasure 3 = 4 * Real.pi := by
      have hnorm : (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (k.1 0) ^ 2 + (k.1 1) ^ 2 + (k.1 2) ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext k; have hsq := EuclideanSpace.norm_sq_eq k.1
        rw [mem_sphere_zero_iff_norm.1 k.2, one_pow, Fin.sum_univ_three] at hsq
        simpa [Real.norm_eq_abs, sq_abs, add_assoc] using hsq.symm
      rw [hnorm, integral_const, smul_eq_mul, mul_one, Measure.real_def,
        sphericalSurfaceMeasure_univ_fin3_toReal]
    have hadd1 := integral_add ((hint 0).add (hint 1)) (hint 2)
    have hadd0 := integral_add (hint 0) (hint 1)
    dsimp only [Pi.add_apply] at hadd1 hadd0
    rw [Fin.sum_univ_three, ← hadd0, ← hadd1, h1]
  simp_rw [hswap] at hsum
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum; norm_num at hsum; linarith

private theorem integral_radial_tetradProductMeasure (φ : ℝ → ℝ) :
    ∫ q : RadialSphere, φ q.1.1 ∂tetradProductMeasure 3 =
      (4 * Real.pi) * ∫ lam in Set.Ioi (0 : ℝ), φ lam := by
  let μIoi : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
  have : SigmaFinite μIoi := sigmaFinite_comap_Ioi_val
  have h1 : (fun q : RadialSphere ↦ φ q.1.1) = fun q ↦ φ q.1.1 * (1 : ℝ) :=
    funext fun _ ↦ (mul_one _).symm
  rw [h1]
  change ∫ q : Set.Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      φ q.1.1 * (1 : ℝ) ∂(μIoi.prod (sphericalSurfaceMeasure 3)) = _
  rw [integral_prod_mul (fun y : Set.Ioi (0 : ℝ) ↦ φ y.1) (fun _ ↦ (1 : ℝ)),
    integral_subtype_comap measurableSet_Ioi, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, sphericalSurfaceMeasure_univ_fin3_toReal, mul_comm]

private theorem integral_Ioi_pow_cutoff {a : ℝ} (ha : 0 < a) (c : ℝ) (m : ℕ) :
    ∫ lam in Set.Ioi (0 : ℝ), lam ^ m * (if lam ≤ a then c else 0) =
      c * a ^ (m + 1) / (m + 1 : ℝ) := by
  have hcongr : Set.EqOn (fun lam : ℝ ↦ lam ^ m * (if lam ≤ a then c else 0))
      ((Set.Ioc 0 a).indicator (fun lam : ℝ ↦ c * lam ^ m)) (Set.Ioi 0) := fun lam hlam ↦ by
    dsimp only; simp only [Set.mem_Ioi] at hlam
    split_ifs with hle
    · have hmem : lam ∈ Set.Ioc 0 a := ⟨hlam, hle⟩
      rw [Set.indicator_of_mem hmem, mul_comm]
    · have hnmem : lam ∉ Set.Ioc 0 a := fun h ↦ hle h.2
      rw [mul_zero, Set.indicator_of_notMem hnmem]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero m), sub_zero]
  ring

private theorem integral_Ioi_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ lam in Set.Ioi (0 : ℝ), Real.exp (-r * lam) = r⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr
  have hcongr : Set.EqOn (fun lam : ℝ ↦ Real.exp (-r * lam))
      (fun lam : ℝ ↦ lam ^ ((1 : ℝ) - 1) * Real.exp (-(r * lam))) (Set.Ioi 0) :=
    fun _ _ ↦ by simp [neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, h, Real.Gamma_one, mul_one, Real.rpow_one,
    one_div]

private theorem integral_Ioi_mul_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ lam in Set.Ioi (0 : ℝ), lam * Real.exp (-r * lam) = r⁻¹ ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) hr
  have hcongr : Set.EqOn (fun lam : ℝ ↦ lam * Real.exp (-r * lam))
      (fun lam : ℝ ↦ lam ^ ((2 : ℝ) - 1) * Real.exp (-(r * lam))) (Set.Ioi 0) := fun lam _ ↦ by
    dsimp only; rw [show (2 : ℝ) - 1 = (1 : ℝ) by norm_num, Real.rpow_one, neg_mul]
  have hG : Real.Gamma 2 = 1 := by simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, h, hG, mul_one, Real.rpow_two, one_div]

private theorem integral_Ioi_sq_mul_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ lam in Set.Ioi (0 : ℝ), lam ^ 2 * Real.exp (-r * lam) = 2 * r⁻¹ ^ 3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3) hr
  have hcongr : Set.EqOn (fun lam : ℝ ↦ lam ^ 2 * Real.exp (-r * lam))
      (fun lam : ℝ ↦ lam ^ ((3 : ℝ) - 1) * Real.exp (-(r * lam))) (Set.Ioi 0) := fun lam _ ↦ by
    dsimp only; rw [show (3 : ℝ) - 1 = (2 : ℝ) by norm_num, Real.rpow_two, neg_mul]
  have hG : Real.Gamma 3 = 2 := by simp [Nat.factorial]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, h, hG,
    show ((1 / r) ^ (3 : ℝ)) = r⁻¹ ^ 3 by rw [one_div, ← Real.rpow_natCast]; norm_num]; ring

end InternalHelpers

/-! ### 1. Radial Coordinate Regularization Densities on `ℝ>0 × S²` -/

section RadialDensities

/-- The hard-cutoff coordinate density `P₁(λ, k) = (ε / (4π)) θ(λ) θ(ε⁻¹ - λ)` on `ℝ>0 × S²`. -/
def cutoffDensity (ε : ℝ) : RadialSphere → ℝ :=
  fun q ↦ if q.1.1 ≤ ε⁻¹ then ε / (4 * Real.pi) else 0

theorem cutoffDensity_def (ε : ℝ) (q : RadialSphere) :
    cutoffDensity ε q = if q.1.1 ≤ ε⁻¹ then ε / (4 * Real.pi) else 0 := by rfl

/-- Explicit Heaviside-indicator representation of `cutoffDensity` on `ℝ>0 × S²`. -/
theorem cutoffDensity_eq_heaviside_indicator (ε : ℝ) (q : RadialSphere) :
    cutoffDensity ε q =
      (ε / (4 * Real.pi)) * (Set.Ioi (0 : ℝ)).indicator 1 q.1.1 *
        (Set.Iic ε⁻¹).indicator 1 q.1.1 := by
  rw [cutoffDensity_def, Set.indicator_of_mem q.1.2, Pi.one_apply, mul_one]
  split_ifs with hle
  · rw [Set.indicator_of_mem hle, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem hle, mul_zero]

/-- Nonnegativity of `cutoffDensity ε` for `0 ≤ ε`. -/
theorem cutoffDensity_nonneg {ε : ℝ} (hε : 0 ≤ ε) (q : RadialSphere) :
    0 ≤ cutoffDensity ε q := by
  rw [cutoffDensity_def]; split_ifs; exacts [div_nonneg hε (by positivity), le_rfl]

/-- Measurability of `cutoffDensity ε` on `RadialSphere`. -/
theorem measurable_cutoffDensity (ε : ℝ) : Measurable (cutoffDensity ε) :=
  Measurable.ite
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
    measurable_const measurable_const

/-- Total integral normalization `∫ P₁(λ, k) dλ dΩ = 1` for `0 < ε`. -/
theorem integral_cutoffDensity_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ q : RadialSphere, cutoffDensity ε q ∂tetradProductMeasure 3 = 1 := by
  change ∫ q : RadialSphere, (if q.1.1 ≤ ε⁻¹ then ε / (4 * Real.pi) else 0)
    ∂tetradProductMeasure 3 = 1
  rw [integral_radial_tetradProductMeasure (fun lam ↦ if lam ≤ ε⁻¹ then ε / (4 * Real.pi) else 0)]
  have h := integral_Ioi_pow_cutoff (inv_pos.2 hε) (ε / (4 * Real.pi)) 0
  simp only [pow_zero, one_mul, pow_one, Nat.cast_zero, zero_add, div_one] at h
  rw [h]; field_simp [Real.pi_pos.ne', hε.ne']

/-- Radial mean `λ_avg = ∫ λ P₁(λ, k) dλ dΩ = ε⁻¹ / 2` for `0 < ε`. -/
theorem radialMean_cutoffDensity {ε : ℝ} (hε : 0 < ε) :
    ∫ q : RadialSphere, q.1.1 * cutoffDensity ε q ∂tetradProductMeasure 3 = ε⁻¹ / 2 := by
  change ∫ q : RadialSphere,
      q.1.1 * (if q.1.1 ≤ ε⁻¹ then ε / (4 * Real.pi) else 0) ∂tetradProductMeasure 3 = _
  rw [integral_radial_tetradProductMeasure
    (fun lam ↦ lam * (if lam ≤ ε⁻¹ then ε / (4 * Real.pi) else 0))]
  have h := integral_Ioi_pow_cutoff (inv_pos.2 hε) (ε / (4 * Real.pi)) 1
  simp only [pow_one, Nat.cast_one] at h
  rw [h, inv_pow]; field_simp [Real.pi_pos.ne', hε.ne']; ring

/-- Radial second moment `∫ λ² P₁(λ, k) dλ dΩ = ε⁻¹ ^ 2 / 3` for `0 < ε`. -/
theorem radialSecondMoment_cutoffDensity {ε : ℝ} (hε : 0 < ε) :
    ∫ q : RadialSphere, q.1.1 ^ 2 * cutoffDensity ε q ∂tetradProductMeasure 3 =
      ε⁻¹ ^ 2 / 3 := by
  change ∫ q : RadialSphere,
      q.1.1 ^ 2 * (if q.1.1 ≤ ε⁻¹ then ε / (4 * Real.pi) else 0) ∂tetradProductMeasure 3 = _
  rw [integral_radial_tetradProductMeasure
    (fun lam ↦ lam ^ 2 * (if lam ≤ ε⁻¹ then ε / (4 * Real.pi) else 0)),
    integral_Ioi_pow_cutoff (inv_pos.2 hε) (ε / (4 * Real.pi)) 2, inv_pow]
  field_simp [Real.pi_pos.ne', hε.ne']; ring

/-- Integrability of the radial second moment `λ² P₁(λ, k)` on `RadialSphere` for `0 < ε`. -/
theorem integrable_sq_cutoffDensity {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun q : RadialSphere ↦ q.1.1 ^ 2 * cutoffDensity ε q) (tetradProductMeasure 3) :=
  integrable_of_integral_ne_zero (by rw [radialSecondMoment_cutoffDensity hε]; positivity)

/-- The exponential `iε` regularization coordinate density `P₂(λ, k) = (ε / (4π)) exp(-ε λ)` on
`ℝ>0 × S²`. -/
def expDensity (ε : ℝ) : RadialSphere → ℝ :=
  fun q ↦ (ε / (4 * Real.pi)) * Real.exp (-ε * q.1.1)

theorem expDensity_def (ε : ℝ) (q : RadialSphere) :
    expDensity ε q = (ε / (4 * Real.pi)) * Real.exp (-ε * q.1.1) := by rfl

/-- Strict positivity of `expDensity ε` everywhere on `RadialSphere` for `0 < ε`. -/
theorem expDensity_pos {ε : ℝ} (hε : 0 < ε) (q : RadialSphere) : 0 < expDensity ε q := by
  rw [expDensity_def]; exact mul_pos (div_pos hε (by positivity)) (Real.exp_pos _)

/-- Nonnegativity of `expDensity ε` on `RadialSphere` for `0 ≤ ε`. -/
theorem expDensity_nonneg {ε : ℝ} (hε : 0 ≤ ε) (q : RadialSphere) : 0 ≤ expDensity ε q := by
  rw [expDensity_def]; exact mul_nonneg (div_nonneg hε (by positivity)) (Real.exp_pos _).le

/-- Measurability of `expDensity ε` on `RadialSphere`. -/
theorem measurable_expDensity (ε : ℝ) : Measurable (expDensity ε) :=
  measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.mul (continuous_subtype_val.comp continuous_fst).measurable))

/-- Total integral normalization `∫ P₂(λ, k) dλ dΩ = 1` for `0 < ε`. -/
theorem integral_expDensity_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ q : RadialSphere, expDensity ε q ∂tetradProductMeasure 3 = 1 := by
  change ∫ q : RadialSphere, (ε / (4 * Real.pi)) * Real.exp (-ε * q.1.1)
    ∂tetradProductMeasure 3 = 1
  rw [integral_radial_tetradProductMeasure
    (fun lam ↦ (ε / (4 * Real.pi)) * Real.exp (-ε * lam)),
    integral_const_mul, integral_Ioi_exp_neg_mul hε]
  field_simp [Real.pi_pos.ne', hε.ne']

/-- Radial mean `λ_avg = ∫ λ P₂(λ, k) dλ dΩ = ε⁻¹` for `0 < ε`. -/
theorem radialMean_expDensity {ε : ℝ} (hε : 0 < ε) :
    ∫ q : RadialSphere, q.1.1 * expDensity ε q ∂tetradProductMeasure 3 = ε⁻¹ := by
  have hfn : (fun q : RadialSphere ↦ q.1.1 * expDensity ε q) =
      fun q ↦ (ε / (4 * Real.pi)) * (q.1.1 * Real.exp (-ε * q.1.1)) := by
    ext q; rw [expDensity_def]; ring
  rw [hfn, integral_radial_tetradProductMeasure
    (fun lam ↦ (ε / (4 * Real.pi)) * (lam * Real.exp (-ε * lam))),
    integral_const_mul, integral_Ioi_mul_exp_neg_mul hε]
  field_simp [Real.pi_pos.ne', hε.ne']

/-- Radial second moment `∫ λ² P₂(λ, k) dλ dΩ = 2 * ε⁻¹ ^ 2` for `0 < ε`. -/
theorem radialSecondMoment_expDensity {ε : ℝ} (hε : 0 < ε) :
    ∫ q : RadialSphere, q.1.1 ^ 2 * expDensity ε q ∂tetradProductMeasure 3 = 2 * ε⁻¹ ^ 2 := by
  have hfn : (fun q : RadialSphere ↦ q.1.1 ^ 2 * expDensity ε q) =
      fun q ↦ (ε / (4 * Real.pi)) * (q.1.1 ^ 2 * Real.exp (-ε * q.1.1)) := by
    ext q; rw [expDensity_def]; ring
  rw [hfn, integral_radial_tetradProductMeasure
    (fun lam ↦ (ε / (4 * Real.pi)) * (lam ^ 2 * Real.exp (-ε * lam))),
    integral_const_mul, integral_Ioi_sq_mul_exp_neg_mul hε]
  field_simp [Real.pi_pos.ne', hε.ne']

/-- Integrability of the radial second moment `λ² P₂(λ, k)` on `RadialSphere` for `0 < ε`. -/
theorem integrable_sq_expDensity {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun q : RadialSphere ↦ q.1.1 ^ 2 * expDensity ε q) (tetradProductMeasure 3) :=
  integrable_of_integral_ne_zero (by rw [radialSecondMoment_expDensity hε]; positivity)

end RadialDensities

/-! ### 2. Fiber Regularization Measures `P₀`, `P₁`, `P₂` and Perturbation Linearity -/

section FiberRegularization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g} {x : M}

private theorem lightConeExpectation_radialDensity
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {ρ : ℝ → ℝ}
    (hρ_nonneg : ∀ lam > 0, 0 ≤ ρ lam) (hρ_meas : Measurable ρ)
    (hρ_int1 : Integrable (fun q : RadialSphere ↦ q.1.1 * ρ q.1.1) (tetradProductMeasure 3)) :
    lightConeExpectation (densityToFiberMeasure F hg (fun q ↦ ρ q.1.1)) =
      (∫ q : RadialSphere, q.1.1 * ρ q.1.1 ∂tetradProductMeasure 3) • F.timelike := by
  have hP_nonneg : ∀ q : RadialSphere, 0 ≤ ρ q.1.1 := fun q ↦ hρ_nonneg q.1.1 q.1.2
  have hP_meas : Measurable (fun q : RadialSphere ↦ ρ q.1.1) :=
    hρ_meas.comp (continuous_subtype_val.comp continuous_fst).measurable
  rw [lightConeExpectation_tetrad F hg hP_nonneg hP_meas]
  let u₀ : E := tangentSpaceCastModel I x F.timelike
  let u : Fin 3 → E := fun i ↦ tangentSpaceCastModel I x (F.spacelike i)
  have hexp : (fun q : RadialSphere ↦
      ρ q.1.1 • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)) =
      fun q ↦ (q.1.1 * ρ q.1.1) • u₀ +
        ∑ i : Fin 3, ((q.1.1 * ρ q.1.1) * q.2.1 i) • u i := by
    ext q
    rw [F.nullVector_def, map_smul, map_add, map_sum, smul_smul, mul_comm (ρ q.1.1) q.1.1,
      smul_add, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_smul]
  have hi_sp : ∀ i : Fin 3, Integrable
      (fun q : RadialSphere ↦ ((q.1.1 * ρ q.1.1) * q.2.1 i) • u i)
      (tetradProductMeasure 3) := fun i ↦ by
    refine Integrable.smul_const ?_ (u i)
    refine Integrable.mono' hρ_int1
      ((continuous_subtype_val.comp continuous_fst).measurable.mul hP_meas |>.mul
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
          (continuous_subtype_val.comp continuous_snd)).measurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    have hk1 : ‖q.2.1‖ = 1 := mem_sphere_zero_iff_norm.1 q.2.2
    have hki : |q.2.1 i| ≤ 1 := by
      simpa [Real.norm_eq_abs, hk1] using PiLp.norm_apply_le q.2.1 i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg q.1.2.le (hP_nonneg q))]
    exact mul_le_of_le_one_right (mul_nonneg q.1.2.le (hP_nonneg q)) hki
  have hsp_zero : ∀ i : Fin 3,
      ∫ q : RadialSphere, ((q.1.1 * ρ q.1.1) * q.2.1 i) • u i ∂tetradProductMeasure 3 = 0 := by
    intro i; rw [integral_smul_const]
    let μIoi : Measure (Set.Ioi (0 : ℝ)) := Measure.comap Subtype.val (volume : Measure ℝ)
    have : SigmaFinite μIoi := sigmaFinite_comap_Ioi_val
    have hprod : ∫ q : Set.Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (q.1.1 * ρ q.1.1) * q.2.1 i ∂(μIoi.prod (sphericalSurfaceMeasure 3)) =
        (∫ y : Set.Ioi (0 : ℝ), y.1 * ρ y.1 ∂μIoi) *
          (∫ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            k.1 i ∂sphericalSurfaceMeasure 3) :=
      integral_prod_mul (fun y : Set.Ioi (0 : ℝ) ↦ y.1 * ρ y.1)
        (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ k.1 i)
    change (∫ q : Set.Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (q.1.1 * ρ q.1.1) * q.2.1 i ∂(μIoi.prod (sphericalSurfaceMeasure 3))) • u i = 0
    rw [hprod, integral_sphericalSurfaceMeasure_coord_eq_zero i, mul_zero, zero_smul]
  have hi_sum : Integrable
      (fun q : RadialSphere ↦ ∑ i : Fin 3, ((q.1.1 * ρ q.1.1) * q.2.1 i) • u i)
      (tetradProductMeasure 3) := by
    simp_rw [Fin.sum_univ_three]; exact ((hi_sp 0).add (hi_sp 1)).add (hi_sp 2)
  have hadd1 := integral_add ((hi_sp 0).add (hi_sp 1)) (hi_sp 2)
  have hadd0 := integral_add (hi_sp 0) (hi_sp 1)
  dsimp only [Pi.add_apply] at hadd1 hadd0
  rw [hexp, integral_add (hρ_int1.smul_const u₀) hi_sum]
  simp_rw [Fin.sum_univ_three]
  rw [hadd1, hadd0, hsp_zero 0, hsp_zero 1, hsp_zero 2, add_zero, add_zero, add_zero,
    integral_smul_const, map_smul, ContinuousLinearEquiv.symm_apply_apply]

/-- The radial-Dirac shell probability measure `(4π)⁻¹ δ(ε⁻¹ - λ) dΩ` on `PastLightConeFiber τ x`,
constructed as the pushforward of `(4π)⁻¹ • sphericalSurfaceMeasure 3` onto the sphere of energy
scale `λ = ε⁻¹` in the orthonormal frame `F`. -/
def shellLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (ε : ℝ) (hε : 0 < ε) : Measure (PastLightConeFiber τ x) :=
  (ENNReal.ofReal (4 * Real.pi)⁻¹ • sphericalSurfaceMeasure 3).map
    (fun k ↦ F.tetradHomeomorph hg (⟨ε⁻¹, inv_pos.2 hε⟩, k))

theorem shellLightConeMeasure_def (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    shellLightConeMeasure F hg ε hε =
      (ENNReal.ofReal (4 * Real.pi)⁻¹ • sphericalSurfaceMeasure 3).map
        (fun k ↦ F.tetradHomeomorph hg (⟨ε⁻¹, inv_pos.2 hε⟩, k)) := by rfl

private theorem measurableEmbedding_shellMap (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    MeasurableEmbedding
      (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        F.tetradHomeomorph hg (⟨ε⁻¹, inv_pos.2 hε⟩, k)) := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → PastLightConeFiber τ x :=
    fun k ↦ F.tetradHomeomorph hg (⟨ε⁻¹, inv_pos.2 hε⟩, k)
  have hlinv : Function.LeftInverse
      (fun v : PastLightConeFiber τ x ↦ ((F.tetradHomeomorph hg).symm v).2) e := fun k ↦ by
    simp [e]
  have hemb : Topology.IsEmbedding e := hlinv.isEmbedding
    (continuous_snd.comp (F.tetradHomeomorph hg).symm.continuous)
    ((F.tetradHomeomorph hg).continuous.comp (Continuous.prodMk_right _))
  have hrange : Set.range e = {v | ((F.tetradHomeomorph hg).symm v).1.1 = ε⁻¹} := by
    ext v; refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨k, rfl⟩; simp [e]
    · refine ⟨((F.tetradHomeomorph hg).symm v).2, ?_⟩
      have hfst : ((F.tetradHomeomorph hg).symm v).1 = ⟨ε⁻¹, inv_pos.2 hε⟩ := Subtype.ext hv
      change F.tetradHomeomorph hg (⟨ε⁻¹, inv_pos.2 hε⟩, ((F.tetradHomeomorph hg).symm v).2) = v
      rw [← hfst, Prod.mk.eta, Homeomorph.apply_symm_apply]
  refine hemb.measurableEmbedding ?_
  rw [hrange]
  exact (isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp
    (F.tetradHomeomorph hg).symm.continuous)) continuous_const).measurableSet

/-- Integration against `shellLightConeMeasure F hg ε hε` reduces to averaging over the unit
2-sphere at radius `λ = ε⁻¹`. -/
theorem integral_shellLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : PastLightConeFiber τ x → V) :
    ∫ v, f v ∂shellLightConeMeasure F hg ε hε =
      (4 * Real.pi)⁻¹ •
        ∫ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          f (F.tetradHomeomorph hg (⟨ε⁻¹, inv_pos.2 hε⟩, k)) ∂sphericalSurfaceMeasure 3 := by
  rw [shellLightConeMeasure_def, (measurableEmbedding_shellMap F hg ε hε).integral_map,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

/-- Total mass normalization `shellLightConeMeasure F hg ε hε = 1` on `PastLightConeFiber τ x`. -/
theorem isProbabilityMeasure_shellLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    IsProbabilityMeasure (shellLightConeMeasure F hg ε hε) := by
  refine ⟨?_⟩
  rw [shellLightConeMeasure_def,
    Measure.map_apply (measurableEmbedding_shellMap F hg ε hε).measurable MeasurableSet.univ,
    Set.preimage_univ, smul_apply, smul_eq_mul, sphericalSurfaceMeasure_univ_fin3,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

scoped instance instIsProbabilityMeasureShellLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    IsProbabilityMeasure (shellLightConeMeasure F hg ε hε) :=
  isProbabilityMeasure_shellLightConeMeasure F hg ε hε

/-- The radial-Dirac shell measure `shellLightConeMeasure` has a finite second moment. -/
theorem integrable_sq_norm_shellLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun v : PastLightConeFiber τ x ↦ ‖tangentSpaceCastModel I x v.val‖ ^ 2)
      (shellLightConeMeasure F hg ε hε) := by
  rw [shellLightConeMeasure_def, (measurableEmbedding_shellMap F hg ε hε).integrable_map_iff]
  have hcont : Continuous (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ‖tangentSpaceCastModel I x (F.tetradHomeomorph hg (⟨ε⁻¹, inv_pos.2 hε⟩, k)).val‖ ^ 2) :=
    (((tangentSpaceCastModel I x).continuous.comp (continuous_induced_dom.comp
      ((F.tetradHomeomorph hg).continuous.comp (Continuous.prodMk_right _)))).norm).pow 2
  exact (hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top

/-- The radial expectation `λ_avg` of `shellLightConeMeasure F hg ε hε` equals `ε⁻¹`. -/
theorem radialMean_shellLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    ∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ∂shellLightConeMeasure F hg ε hε = ε⁻¹ := by
  rw [integral_shellLightConeMeasure]
  simp only [Homeomorph.symm_apply_apply, integral_const, smul_eq_mul, Measure.real_def,
    sphericalSurfaceMeasure_univ_fin3_toReal]
  field_simp [Real.pi_pos.ne']

/-- The radial second moment of `shellLightConeMeasure F hg ε hε` equals `ε⁻¹ ^ 2`. -/
theorem radialSecondMoment_shellLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    ∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ^ 2 ∂shellLightConeMeasure F hg ε hε = ε⁻¹ ^ 2 := by
  rw [integral_shellLightConeMeasure]
  simp only [Homeomorph.symm_apply_apply, integral_const, smul_eq_mul, Measure.real_def,
    sphericalSurfaceMeasure_univ_fin3_toReal]
  field_simp [Real.pi_pos.ne']

/-- Expectation vector `⟨n⟩ = ε⁻¹ • e₀` of `shellLightConeMeasure F hg ε hε`. -/
theorem lightConeExpectation_shellLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    lightConeExpectation (shellLightConeMeasure F hg ε hε) = ε⁻¹ • F.timelike := by
  rw [lightConeExpectation_def, integral_shellLightConeMeasure]
  let u₀ : E := tangentSpaceCastModel I x F.timelike
  let u : Fin 3 → E := fun i ↦ tangentSpaceCastModel I x (F.spacelike i)
  have hexp : (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      tangentSpaceCastModel I x (F.tetradHomeomorph hg (⟨ε⁻¹, inv_pos.2 hε⟩, k)).val) =
      fun k ↦ ε⁻¹ • u₀ + ∑ i : Fin 3, (ε⁻¹ * k.1 i) • u i := by
    ext k
    simp only [LorentzOrthonormalFrame.tetradHomeomorph_apply, F.nullVector_def, map_smul, map_add,
      map_sum, smul_add, Finset.smul_sum, smul_smul, u₀, u]
  have hi_sp : ∀ i : Fin 3, Integrable
      (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (ε⁻¹ * k.1 i) • u i)
      (sphericalSurfaceMeasure 3) := fun i ↦
    ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
      continuous_subtype_val)).smul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_sum : Integrable
      (fun k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∑ i : Fin 3, (ε⁻¹ * k.1 i) • u i) (sphericalSurfaceMeasure 3) := by
    simp_rw [Fin.sum_univ_three]; exact ((hi_sp 0).add (hi_sp 1)).add (hi_sp 2)
  have hsp_zero : ∀ i : Fin 3,
      ∫ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (ε⁻¹ * k.1 i) • u i ∂sphericalSurfaceMeasure 3 = 0 := fun i ↦ by
    rw [integral_smul_const, integral_const_mul, integral_sphericalSurfaceMeasure_coord_eq_zero i,
      mul_zero, zero_smul]
  have hadd1 := integral_add ((hi_sp 0).add (hi_sp 1)) (hi_sp 2)
  have hadd0 := integral_add (hi_sp 0) (hi_sp 1)
  dsimp only [Pi.add_apply] at hadd1 hadd0
  rw [hexp, integral_add (integrable_const _) hi_sum]
  simp_rw [Fin.sum_univ_three]
  rw [hadd1, hadd0, hsp_zero 0, hsp_zero 1, hsp_zero 2, add_zero, add_zero, add_zero,
    integral_const, Measure.real_def, sphericalSurfaceMeasure_univ_fin3_toReal, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul, map_smul, ContinuousLinearEquiv.symm_apply_apply]

/-- `shellLightConeMeasure F hg ε hε` is degenerate of order `1` because its radial coordinate is
concentrated at `λ = ε⁻¹`. -/
theorem isDegenerateOfOrder_one_shellLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    IsDegenerateOfOrder F hg (shellLightConeMeasure F hg ε hε) 1 := by
  have : IsEmpty (Fin (1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
  rw [isDegenerateOfOrder_def]
  refine ⟨Nat.zero_lt_one, Or.inr ⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type, ?_,
    ε⁻¹, ?_⟩⟩
  · intro v _
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.bot_orthogonal_eq_top]; trivial
  · intro v hv
    let C : Set (PastLightConeFiber τ x) := {w | ((F.tetradHomeomorph hg).symm w).1.1 = ε⁻¹}
    have hC_closed : IsClosed C := isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp
      (F.tetradHomeomorph hg).symm.continuous)) continuous_const
    have hnull : shellLightConeMeasure F hg ε hε Cᶜ = 0 := by
      rw [shellLightConeMeasure_def, Measure.map_apply
        (measurableEmbedding_shellMap F hg ε hε).measurable hC_closed.isOpen_compl.measurableSet]
      have hempty : (fun k ↦ F.tetradHomeomorph hg (⟨ε⁻¹, inv_pos.2 hε⟩, k)) ⁻¹' Cᶜ = ∅ := by
        ext k; simp [C]
      rw [hempty, measure_empty]
    by_contra hne
    obtain ⟨u, hu_sub, hu_pos⟩ := Filter.frequently_smallSets.1 (Measure.mem_support_iff.1 hv) Cᶜ
      (hC_closed.isOpen_compl.mem_nhds hne)
    exact (hu_pos.trans_le ((measure_mono hu_sub).trans hnull.le)).false

/-- `shellLightConeMeasure F hg ε hε` is not degenerate of order `2` because its support spans
every spatial direction on `S²`. -/
theorem not_isDegenerateOfOrder_two_shellLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    ¬ IsDegenerateOfOrder F hg (shellLightConeMeasure F hg ε hε) 2 := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → PastLightConeFiber τ x :=
    fun k ↦ F.tetradHomeomorph hg (⟨ε⁻¹, inv_pos.2 hε⟩, k)
  have he_cont : Continuous e :=
    (F.tetradHomeomorph hg).continuous.comp (Continuous.prodMk_right _)
  have he_supp : ∀ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      e k ∈ (shellLightConeMeasure F hg ε hε).support := fun k ↦ by
    rw [Measure.mem_support_iff, Filter.frequently_smallSets]
    intro U hU
    obtain ⟨V, hV_sub, hV_open, hkV⟩ := mem_nhds_iff.1 hU
    refine ⟨V, hV_sub, ?_⟩
    rw [shellLightConeMeasure_def, Measure.map_apply he_cont.measurable hV_open.measurableSet,
      smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ((hV_open.preimage he_cont).measure_ne_zero (sphericalSurfaceMeasure 3) ⟨k, hkV⟩)
  rw [isDegenerateOfOrder_def]
  rintro ⟨_, ⟨k, hk_sphere, _, hsupp⟩ | ⟨k, hk_sphere, _, hsupp, _⟩⟩ <;>
  · have hortho := (Submodule.mem_orthogonal _ _).1
      (hsupp (e ⟨k 0, hk_sphere 0⟩) (he_supp ⟨k 0, hk_sphere 0⟩))
      (k 0) (Submodule.subset_span ⟨0, rfl⟩)
    simp only [e, Homeomorph.symm_apply_apply, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.1 (hk_sphere 0), one_pow] at hortho
    exact one_ne_zero hortho

/-- The zero-zero component `σ(P₀)(e⁰, e⁰)` of the gravitational dissipation tensor vanishes for
`shellLightConeMeasure F hg ε hε`. -/
theorem gravitationalDissipation_shellLightConeMeasure_dualTimelike
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    gravitationalDissipation (shellLightConeMeasure F hg ε hε) F.dualTimelike F.dualTimelike =
      0 := by
  obtain ⟨heq, _⟩ := gravitationalDissipation_dualTimelike_self F hg
    (shellLightConeMeasure F hg ε hε) (integrable_sq_norm_shellLightConeMeasure F hg ε hε)
  rw [heq, radialSecondMoment_shellLightConeMeasure, radialMean_shellLightConeMeasure, sub_self]

/-- Each diagonal spatial component `σ(P₀)(eⁱ, eⁱ)` of `shellLightConeMeasure F hg ε hε` equals
`ε⁻¹ ^ 2 / 3`. -/
theorem gravitationalDissipation_shellLightConeMeasure_dualSpacelike
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (ε : ℝ) (hε : 0 < ε) (i : Fin 3) :
    gravitationalDissipation (shellLightConeMeasure F hg ε hε)
        (F.dualSpacelike i) (F.dualSpacelike i) = ε⁻¹ ^ 2 / 3 := by
  have hadapt : ∀ j : Fin 3,
      ∫ v, (-g x F.timelike v.val) * (((F.tetradHomeomorph hg).symm v).2.1 j)
        ∂shellLightConeMeasure F hg ε hε = 0 := fun j ↦ by
    rw [integral_shellLightConeMeasure]
    simp only [LorentzOrthonormalFrame.tetradHomeomorph_apply, F.apply_timelike_nullVector,
      neg_neg, Homeomorph.symm_apply_apply, integral_const_mul,
      integral_sphericalSurfaceMeasure_coord_eq_zero j, mul_zero, smul_zero]
  have hval := integrable_val_of_sq (shellLightConeMeasure F hg ε hε)
    (integrable_sq_norm_shellLightConeMeasure F hg ε hε)
  obtain ⟨hdiag, _⟩ := gravitationalDissipation_dualSpacelike_self F hg
    (shellLightConeMeasure F hg ε hε) hval hadapt i
  rw [hdiag, integral_shellLightConeMeasure]
  simp only [Homeomorph.symm_apply_apply, mul_pow, integral_const_mul,
    integral_sphericalSurfaceMeasure_coord_sq i, smul_eq_mul]
  field_simp [Real.pi_pos.ne']

/-- Strict positivity `0 < σ(P₀)(eⁱ, eⁱ)` of every diagonal spatial component of
`shellLightConeMeasure F hg ε hε`. -/
theorem gravitationalDissipation_shellLightConeMeasure_dualSpacelike_pos
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (ε : ℝ) (hε : 0 < ε) (i : Fin 3) :
    0 < gravitationalDissipation (shellLightConeMeasure F hg ε hε)
      (F.dualSpacelike i) (F.dualSpacelike i) := by
  rw [gravitationalDissipation_shellLightConeMeasure_dualSpacelike F hg ε hε i]; positivity

/-- Because `σ(P₀)(e⁰, e⁰) = 0`, `shellLightConeMeasure F hg ε hε` fails strict positive
definiteness on `T_x^* M`. -/
theorem not_posDef_shellLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) (hε : 0 < ε) :
    ¬ (∀ ω : TangentSpace I x →L[ℝ] ℝ, ω ≠ 0 →
      0 < gravitationalDissipation (shellLightConeMeasure F hg ε hε) ω ω) :=
  not_posDef_of_isDegenerateOfOrder F hg (shellLightConeMeasure F hg ε hε)
    (integrable_sq_norm_shellLightConeMeasure F hg ε hε)
    (isDegenerateOfOrder_one_shellLightConeMeasure F hg ε hε)

/-- The past light cone fiber measure induced by `cutoffDensity ε` in the orthonormal frame `F`. -/
def cutoffLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (ε : ℝ) : Measure (PastLightConeFiber τ x) :=
  densityToFiberMeasure F hg (cutoffDensity ε)

theorem cutoffLightConeMeasure_def (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) :
    cutoffLightConeMeasure F hg ε = densityToFiberMeasure F hg (cutoffDensity ε) := by rfl

/-- For `0 < ε`, `cutoffLightConeMeasure F hg ε` is a Borel probability measure. -/
theorem isProbabilityMeasure_cutoffLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (cutoffLightConeMeasure F hg ε) :=
  isProbabilityMeasure_densityToFiberMeasure F hg (cutoffDensity_nonneg hε.le)
    (measurable_cutoffDensity ε) (integral_cutoffDensity_eq_one hε)

/-- Finite second moment of `cutoffLightConeMeasure F hg ε` for `0 < ε`. -/
theorem integrable_sq_norm_cutoffLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun v : PastLightConeFiber τ x ↦ ‖tangentSpaceCastModel I x v.val‖ ^ 2)
      (cutoffLightConeMeasure F hg ε) :=
  integrable_sq_norm_densityToFiberMeasure F hg (cutoffDensity_nonneg hε.le)
    (measurable_cutoffDensity ε) (integrable_sq_cutoffDensity hε)

/-- Fiber radial expectation of `cutoffLightConeMeasure F hg ε` equals `ε⁻¹ / 2` for `0 < ε`. -/
theorem radialMean_cutoffLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {ε : ℝ} (hε : 0 < ε) :
    ∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ∂cutoffLightConeMeasure F hg ε = ε⁻¹ / 2 := by
  rw [cutoffLightConeMeasure_def, integral_densityToFiberMeasure F hg
    (cutoffDensity_nonneg hε.le) (measurable_cutoffDensity ε), ← radialMean_cutoffDensity hε]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by simp [mul_comm])

/-- Expectation vector `⟨n⟩ = (ε⁻¹ / 2) • e₀` of `cutoffLightConeMeasure F hg ε` for `0 < ε`. -/
theorem lightConeExpectation_cutoffLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {ε : ℝ} (hε : 0 < ε) :
    lightConeExpectation (cutoffLightConeMeasure F hg ε) = (ε⁻¹ / 2) • F.timelike := by
  have hint1 : Integrable (fun q : RadialSphere ↦ q.1.1 * cutoffDensity ε q)
      (tetradProductMeasure 3) :=
    integrable_of_integral_ne_zero (by rw [radialMean_cutoffDensity hε]; positivity)
  have hmeas_ρ : Measurable (fun lam : ℝ ↦ if lam ≤ ε⁻¹ then ε / (4 * Real.pi) else 0) :=
    Measurable.ite isClosed_Iic.measurableSet measurable_const measurable_const
  have hnonneg_ρ : ∀ lam > 0, 0 ≤ (if lam ≤ ε⁻¹ then ε / (4 * Real.pi) else 0) := fun _ _ ↦ by
    split_ifs <;> positivity
  rw [cutoffLightConeMeasure_def]
  exact (lightConeExpectation_radialDensity F hg hnonneg_ρ hmeas_ρ hint1).trans
    (congrArg (· • F.timelike) (radialMean_cutoffDensity hε))

/-- Strict positive definiteness of `gravitationalDissipation` for `cutoffLightConeMeasure` when
`0 < ε`. -/
theorem gravitationalDissipation_posDef_cutoffLightConeMeasure
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    {ε : ℝ} (hε : 0 < ε) (ω : TangentSpace I x →L[ℝ] ℝ) (hω : ω ≠ 0) :
    0 < gravitationalDissipation (cutoffLightConeMeasure F hg ε) ω ω :=
  gravitationalDissipation_posDef_of_density F hg (cutoffDensity_nonneg hε.le)
    (measurable_cutoffDensity ε) (integral_cutoffDensity_eq_one hε)
    (integrable_sq_cutoffDensity hε) ω hω

/-- Explicit timelike variance `σ(P₁)(e⁰, e⁰) = ε⁻¹ ^ 2 / 12` for `cutoffLightConeMeasure`. -/
theorem gravitationalDissipation_cutoffLightConeMeasure_dualTimelike
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {ε : ℝ} (hε : 0 < ε) :
    gravitationalDissipation (cutoffLightConeMeasure F hg ε) F.dualTimelike F.dualTimelike =
      ε⁻¹ ^ 2 / 12 := by
  have : IsProbabilityMeasure (cutoffLightConeMeasure F hg ε) :=
    isProbabilityMeasure_cutoffLightConeMeasure F hg hε
  obtain ⟨hdiag, _⟩ := gravitationalDissipation_dualTimelike_self F hg
    (cutoffLightConeMeasure F hg ε) (integrable_sq_norm_cutoffLightConeMeasure F hg hε)
  have hi2 : ∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ^ 2 ∂cutoffLightConeMeasure F hg ε =
      ε⁻¹ ^ 2 / 3 := by
    rw [cutoffLightConeMeasure_def, integral_densityToFiberMeasure F hg
      (cutoffDensity_nonneg hε.le) (measurable_cutoffDensity ε),
      ← radialSecondMoment_cutoffDensity hε]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by simp [mul_comm])
  rw [hdiag, hi2, radialMean_cutoffLightConeMeasure F hg hε]; ring

/-- The past light cone fiber measure induced by `expDensity ε` in the orthonormal frame `F`. -/
def expLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    (ε : ℝ) : Measure (PastLightConeFiber τ x) :=
  densityToFiberMeasure F hg (expDensity ε)

theorem expLightConeMeasure_def (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε : ℝ) :
    expLightConeMeasure F hg ε = densityToFiberMeasure F hg (expDensity ε) := by rfl

/-- For `0 < ε`, `expLightConeMeasure F hg ε` is a Borel probability measure. -/
theorem isProbabilityMeasure_expLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (expLightConeMeasure F hg ε) :=
  isProbabilityMeasure_densityToFiberMeasure F hg (expDensity_nonneg hε.le)
    (measurable_expDensity ε) (integral_expDensity_eq_one hε)

/-- Finite second moment of `expLightConeMeasure F hg ε` for `0 < ε`. -/
theorem integrable_sq_norm_expLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun v : PastLightConeFiber τ x ↦ ‖tangentSpaceCastModel I x v.val‖ ^ 2)
      (expLightConeMeasure F hg ε) :=
  integrable_sq_norm_densityToFiberMeasure F hg (expDensity_nonneg hε.le)
    (measurable_expDensity ε) (integrable_sq_expDensity hε)

/-- Fiber radial expectation of `expLightConeMeasure F hg ε` equals `ε⁻¹` for `0 < ε`. -/
theorem radialMean_expLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {ε : ℝ} (hε : 0 < ε) :
    ∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ∂expLightConeMeasure F hg ε = ε⁻¹ := by
  rw [expLightConeMeasure_def, integral_densityToFiberMeasure F hg
    (expDensity_nonneg hε.le) (measurable_expDensity ε), ← radialMean_expDensity hε]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by simp [mul_comm])

/-- Expectation vector `⟨n⟩ = ε⁻¹ • e₀` of `expLightConeMeasure F hg ε` for `0 < ε`. -/
theorem lightConeExpectation_expLightConeMeasure (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {ε : ℝ} (hε : 0 < ε) :
    lightConeExpectation (expLightConeMeasure F hg ε) = ε⁻¹ • F.timelike := by
  have hint1 : Integrable (fun q : RadialSphere ↦ q.1.1 * expDensity ε q)
      (tetradProductMeasure 3) :=
    integrable_of_integral_ne_zero (by rw [radialMean_expDensity hε]; positivity)
  have hmeas_ρ : Measurable (fun lam : ℝ ↦ (ε / (4 * Real.pi)) * Real.exp (-ε * lam)) :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hnonneg_ρ : ∀ lam > 0, 0 ≤ (ε / (4 * Real.pi)) * Real.exp (-ε * lam) := fun _ _ ↦
    mul_nonneg (div_nonneg hε.le (by positivity)) (Real.exp_pos _).le
  rw [expLightConeMeasure_def]
  exact (lightConeExpectation_radialDensity F hg hnonneg_ρ hmeas_ρ hint1).trans
    (congrArg (· • F.timelike) (radialMean_expDensity hε))

/-- Strict positive definiteness of `gravitationalDissipation` for `expLightConeMeasure` when
`0 < ε`. -/
theorem gravitationalDissipation_posDef_expLightConeMeasure
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    {ε : ℝ} (hε : 0 < ε) (ω : TangentSpace I x →L[ℝ] ℝ) (hω : ω ≠ 0) :
    0 < gravitationalDissipation (expLightConeMeasure F hg ε) ω ω :=
  gravitationalDissipation_posDef_of_density F hg (expDensity_nonneg hε.le)
    (measurable_expDensity ε) (integral_expDensity_eq_one hε)
    (integrable_sq_expDensity hε) ω hω

/-- Explicit timelike variance `σ(P₂)(e⁰, e⁰) = ε⁻¹ ^ 2` for `expLightConeMeasure`. -/
theorem gravitationalDissipation_expLightConeMeasure_dualTimelike
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) {ε : ℝ} (hε : 0 < ε) :
    gravitationalDissipation (expLightConeMeasure F hg ε) F.dualTimelike F.dualTimelike =
      ε⁻¹ ^ 2 := by
  have : IsProbabilityMeasure (expLightConeMeasure F hg ε) :=
    isProbabilityMeasure_expLightConeMeasure F hg hε
  obtain ⟨hdiag, _⟩ := gravitationalDissipation_dualTimelike_self F hg
    (expLightConeMeasure F hg ε) (integrable_sq_norm_expLightConeMeasure F hg hε)
  have hi2 : ∫ v, ((F.tetradHomeomorph hg).symm v).1.1 ^ 2 ∂expLightConeMeasure F hg ε =
      2 * ε⁻¹ ^ 2 := by
    rw [expLightConeMeasure_def, integral_densityToFiberMeasure F hg
      (expDensity_nonneg hε.le) (measurable_expDensity ε),
      ← radialSecondMoment_expDensity hε]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by simp [mul_comm])
  rw [hdiag, hi2, radialMean_expLightConeMeasure F hg hε]; ring

/-- Expectation perturbation linearity `⟨n⟩_{P + δP} = ⟨n⟩_P + δu` for a nonnegative density `P`
and signed perturbation `δP` with `0 ≤ P + δP` and integrable first radial moments. -/
theorem lightConeExpectation_signedPerturbation
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g)
    {P δP : RadialSphere → ℝ} (hP_nonneg : ∀ q, 0 ≤ P q) (hP_meas : Measurable P)
    (hδP_meas : Measurable δP) (hsum_nonneg : ∀ q, 0 ≤ (P + δP) q)
    (hP_int1 : Integrable (fun q : RadialSphere ↦ q.1.1 * P q) (tetradProductMeasure 3))
    (hδP_int1 : Integrable (fun q : RadialSphere ↦ q.1.1 * δP q) (tetradProductMeasure 3)) :
    lightConeExpectation (densityToFiberMeasure F hg (P + δP)) =
      lightConeExpectation (densityToFiberMeasure F hg P) +
        (tangentSpaceCastModel I x).symm
          (∫ q : RadialSphere,
            δP q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)
            ∂tetradProductMeasure 3) := by
  let C : ℝ := ‖tangentSpaceCastModel I x F.timelike‖ +
    ∑ i : Fin 3, ‖tangentSpaceCastModel I x (F.spacelike i)‖
  have hint_vec : ∀ {Q : RadialSphere → ℝ}, Measurable Q →
      Integrable (fun q : RadialSphere ↦ q.1.1 * Q q) (tetradProductMeasure 3) →
      Integrable (fun q : RadialSphere ↦
        Q q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)) (tetradProductMeasure 3) := by
    intro Q hQ_meas hQ_int
    refine Integrable.mono' (hQ_int.norm.const_mul C)
      (hQ_meas.aestronglyMeasurable.smul ((tangentSpaceCastModel I x).continuous.comp
        (continuous_induced_dom.comp (F.tetradHomeomorph hg).continuous)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun q ↦ ?_)
    have hnorm_null : ‖tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)‖ ≤ q.1.1 * C := by
      have hk : ‖q.2.1‖ = 1 := mem_sphere_zero_iff_norm.1 q.2.2
      rw [F.nullVector_def, map_smul, map_add, map_sum, norm_smul, Real.norm_of_nonneg q.1.2.le]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)))) q.1.2.le
      rw [map_smul, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le q.2.1 i).trans hk.le)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos q.1.2]
    calc |Q q| * ‖tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)‖
        ≤ |Q q| * (q.1.1 * C) := mul_le_mul_of_nonneg_left hnorm_null (abs_nonneg _)
      _ = C * (q.1.1 * |Q q|) := by ring
  rw [lightConeExpectation_tetrad F hg hsum_nonneg (hP_meas.add hδP_meas),
    lightConeExpectation_tetrad F hg hP_nonneg hP_meas, ← map_add]
  congr 1
  have hadd_fn : (fun q : RadialSphere ↦
      (P + δP) q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1)) =
      fun q ↦ P q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1) +
        δP q • tangentSpaceCastModel I x (F.nullVector q.1.1 q.2.1) :=
    funext fun q ↦ add_smul (P q) (δP q) _
  rw [hadd_fn, integral_add (hint_vec hP_meas hP_int1) (hint_vec hδP_meas hδP_int1)]

end FiberRegularization

/-! ### 3. Spacetime-Dependent Regularization Length `ε(x)` -/

section VariableRegularizationPointwise

variable {M : Type*}

/-- Spacetime-dependent hard-cutoff weight `P₁(x, λ, k) = (ε₀ / (4π)) θ(λ) θ(ε(x)⁻¹ - λ)`. -/
def variableCutoffDensity (ε₀ : ℝ) (ε_fn : M → ℝ) (x : M) : RadialSphere → ℝ :=
  fun q ↦ if q.1.1 ≤ (ε_fn x)⁻¹ then ε₀ / (4 * Real.pi) else 0

theorem variableCutoffDensity_def (ε₀ : ℝ) (ε_fn : M → ℝ) (x : M) (q : RadialSphere) :
    variableCutoffDensity ε₀ ε_fn x q =
      if q.1.1 ≤ (ε_fn x)⁻¹ then ε₀ / (4 * Real.pi) else 0 := by rfl

/-- Density of gravitational states `χ₁(x) = ∫ P₁(x, λ, k) dλ dΩ` for `variableCutoffDensity`. -/
def cutoffStateDensity (ε₀ : ℝ) (ε_fn : M → ℝ) (x : M) : ℝ :=
  ∫ q : RadialSphere, variableCutoffDensity ε₀ ε_fn x q ∂tetradProductMeasure 3

theorem cutoffStateDensity_def (ε₀ : ℝ) (ε_fn : M → ℝ) (x : M) :
    cutoffStateDensity ε₀ ε_fn x =
      ∫ q : RadialSphere, variableCutoffDensity ε₀ ε_fn x q ∂tetradProductMeasure 3 := by rfl

/-- For any positive regularization length `ε_fn x > 0`, `cutoffStateDensity ε₀ ε_fn x` equals
`ε₀ / ε_fn x`. -/
theorem cutoffStateDensity_eq (ε₀ : ℝ) {ε_fn : M → ℝ} {x : M} (hεx : 0 < ε_fn x) :
    cutoffStateDensity ε₀ ε_fn x = ε₀ / ε_fn x := by
  rw [cutoffStateDensity_def]
  change ∫ q : RadialSphere, (if q.1.1 ≤ (ε_fn x)⁻¹ then ε₀ / (4 * Real.pi) else 0)
    ∂tetradProductMeasure 3 = ε₀ / ε_fn x
  rw [integral_radial_tetradProductMeasure
    (fun lam ↦ if lam ≤ (ε_fn x)⁻¹ then ε₀ / (4 * Real.pi) else 0)]
  have h := integral_Ioi_pow_cutoff (inv_pos.2 hεx) (ε₀ / (4 * Real.pi)) 0
  simp only [pow_zero, one_mul, pow_one, Nat.cast_zero, zero_add, div_one] at h
  rw [h, div_eq_mul_inv]; field_simp [Real.pi_pos.ne']

/-- Spacetime-dependent `iε` exponential weight `P₂(x, λ, k) = (ε₀ / (4π)) exp(-ε(x) λ)`. -/
def variableExpDensity (ε₀ : ℝ) (ε_fn : M → ℝ) (x : M) : RadialSphere → ℝ :=
  fun q ↦ (ε₀ / (4 * Real.pi)) * Real.exp (-ε_fn x * q.1.1)

theorem variableExpDensity_def (ε₀ : ℝ) (ε_fn : M → ℝ) (x : M) (q : RadialSphere) :
    variableExpDensity ε₀ ε_fn x q =
      (ε₀ / (4 * Real.pi)) * Real.exp (-ε_fn x * q.1.1) := by rfl

/-- Density of gravitational states `χ₂(x) = ∫ P₂(x, λ, k) dλ dΩ` for `variableExpDensity`. -/
def expStateDensity (ε₀ : ℝ) (ε_fn : M → ℝ) (x : M) : ℝ :=
  ∫ q : RadialSphere, variableExpDensity ε₀ ε_fn x q ∂tetradProductMeasure 3

theorem expStateDensity_def (ε₀ : ℝ) (ε_fn : M → ℝ) (x : M) :
    expStateDensity ε₀ ε_fn x =
      ∫ q : RadialSphere, variableExpDensity ε₀ ε_fn x q ∂tetradProductMeasure 3 := by rfl

/-- For any positive regularization length `ε_fn x > 0`, `expStateDensity ε₀ ε_fn x` equals
`ε₀ / ε_fn x`. -/
theorem expStateDensity_eq (ε₀ : ℝ) {ε_fn : M → ℝ} {x : M} (hεx : 0 < ε_fn x) :
    expStateDensity ε₀ ε_fn x = ε₀ / ε_fn x := by
  rw [expStateDensity_def]
  change ∫ q : RadialSphere, (ε₀ / (4 * Real.pi)) * Real.exp (-ε_fn x * q.1.1)
    ∂tetradProductMeasure 3 = ε₀ / ε_fn x
  rw [integral_radial_tetradProductMeasure
    (fun lam ↦ (ε₀ / (4 * Real.pi)) * Real.exp (-ε_fn x * lam)),
    integral_const_mul, integral_Ioi_exp_neg_mul hεx, div_eq_mul_inv]
  field_simp [Real.pi_pos.ne']

end VariableRegularizationPointwise

section VariableRegularizationDifferential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem mvfderiv_const_div_pos (ε₀ : ℝ) {ε_fn : M → ℝ} (hε : ∀ y, 0 < ε_fn y)
    {x : M} (hdiff : MDifferentiableAt I 𝓘(ℝ) ε_fn x) :
    mvfderiv I (fun y ↦ ε₀ / ε_fn y) x = -(ε₀ / (ε_fn x) ^ 2) • mvfderiv I ε_fn x := by
  let φ : ℝ → ℝ := fun t ↦ ε₀ / t
  have hderiv : HasDerivAt φ (-(ε₀ / (ε_fn x) ^ 2)) (ε_fn x) := by
    simpa only [φ, div_eq_mul_inv, neg_div, ← mul_neg] using
      (hasDerivAt_inv (hε x).ne').const_mul ε₀
  change mvfderiv I (φ ∘ ε_fn) x = _
  rw [TauCeti.mvfderiv_scalar_comp hdiff hderiv.differentiableAt, hderiv.deriv, neg_smul]

/-- Differential formula `dχ₁ = -(ε₀ / ε(x)²) dε` for `cutoffStateDensity`. -/
theorem mvfderiv_cutoffStateDensity (ε₀ : ℝ) {ε_fn : M → ℝ} (hε : ∀ y, 0 < ε_fn y)
    {x : M} (hdiff : MDifferentiableAt I 𝓘(ℝ) ε_fn x) :
    mvfderiv I (cutoffStateDensity ε₀ ε_fn) x =
      -(ε₀ / (ε_fn x) ^ 2) • mvfderiv I ε_fn x := by
  rw [show cutoffStateDensity ε₀ ε_fn = fun y ↦ ε₀ / ε_fn y from
    funext fun y ↦ cutoffStateDensity_eq ε₀ (hε y)]
  exact mvfderiv_const_div_pos ε₀ hε hdiff

/-- Non-vanishing gradient characterization `dχ₁(x) ≠ 0 ↔ dε(x) ≠ 0` for `cutoffStateDensity` when
`0 < ε₀`. -/
theorem mvfderiv_cutoffStateDensity_ne_zero_iff {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {ε_fn : M → ℝ} (hε : ∀ y, 0 < ε_fn y) {x : M}
    (hdiff : MDifferentiableAt I 𝓘(ℝ) ε_fn x) :
    mvfderiv I (cutoffStateDensity ε₀ ε_fn) x ≠ 0 ↔ mvfderiv I ε_fn x ≠ 0 := by
  rw [mvfderiv_cutoffStateDensity ε₀ hε hdiff, neg_smul, neg_ne_zero, smul_ne_zero_iff]
  exact and_iff_right (div_pos hε₀ (pow_pos (hε x) 2)).ne'

/-- Differential formula `dχ₂ = -(ε₀ / ε(x)²) dε` for `expStateDensity`. -/
theorem mvfderiv_expStateDensity (ε₀ : ℝ) {ε_fn : M → ℝ} (hε : ∀ y, 0 < ε_fn y)
    {x : M} (hdiff : MDifferentiableAt I 𝓘(ℝ) ε_fn x) :
    mvfderiv I (expStateDensity ε₀ ε_fn) x =
      -(ε₀ / (ε_fn x) ^ 2) • mvfderiv I ε_fn x := by
  rw [show expStateDensity ε₀ ε_fn = fun y ↦ ε₀ / ε_fn y from
    funext fun y ↦ expStateDensity_eq ε₀ (hε y)]
  exact mvfderiv_const_div_pos ε₀ hε hdiff

/-- Non-vanishing gradient characterization `dχ₂(x) ≠ 0 ↔ dε(x) ≠ 0` for `expStateDensity` when
`0 < ε₀`. -/
theorem mvfderiv_expStateDensity_ne_zero_iff {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {ε_fn : M → ℝ} (hε : ∀ y, 0 < ε_fn y) {x : M}
    (hdiff : MDifferentiableAt I 𝓘(ℝ) ε_fn x) :
    mvfderiv I (expStateDensity ε₀ ε_fn) x ≠ 0 ↔ mvfderiv I ε_fn x ≠ 0 := by
  rw [mvfderiv_expStateDensity ε₀ hε hdiff, neg_smul, neg_ne_zero, smul_ne_zero_iff]
  exact and_iff_right (div_pos hε₀ (pow_pos (hε x) 2)).ne'

end VariableRegularizationDifferential

section VariableShellStateDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {τ : TimeOrientation g}

/-- Total fiber mass `χ₀(x)` of the spacetime-dependent radial-Dirac shell state
`P₀(x) = (4π)⁻¹ δ(ε(x)⁻¹ - λ)`. -/
def shellStateDensity (F : (x : M) → LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε_fn : M → ℝ) (hε : ∀ x, 0 < ε_fn x) (x : M) : ℝ :=
  (shellLightConeMeasure (F x) hg (ε_fn x) (hε x) Set.univ).toReal

theorem shellStateDensity_def (F : (x : M) → LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε_fn : M → ℝ) (hε : ∀ x, 0 < ε_fn x) (x : M) :
    shellStateDensity F hg ε_fn hε x =
      (shellLightConeMeasure (F x) hg (ε_fn x) (hε x) Set.univ).toReal := by rfl

/-- For any positive regularization length field `ε_fn`, `shellStateDensity` is identically `1`. -/
theorem shellStateDensity_eq_one (F : (x : M) → LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε_fn : M → ℝ) (hε : ∀ x, 0 < ε_fn x) (x : M) :
    shellStateDensity F hg ε_fn hε x = 1 := by
  rw [shellStateDensity_def, measure_univ, ENNReal.toReal_one]

/-- Because `shellStateDensity` is constant across spacetime, its differential vanishes everywhere
even when `ε_fn` varies with `x`. -/
theorem mvfderiv_shellStateDensity_eq_zero (F : (x : M) → LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (ε_fn : M → ℝ) (hε : ∀ x, 0 < ε_fn x) (x : M) :
    mvfderiv I (shellStateDensity F hg ε_fn hε) x = 0 := by
  rw [show shellStateDensity F hg ε_fn hε = fun _ : M ↦ (1 : ℝ) from
    funext (shellStateDensity_eq_one F hg ε_fn hε), mvfderiv_const]

end VariableShellStateDensity

/-! ### 4. Explicit Four-Dimensional Minkowski Counterexample to Unscaled Radial Rescaling -/

section RadialRescalingCounterexample

/-- Explicit counterexample on four-dimensional Minkowski spacetime at `0` using the smooth
positive probability density `P = expDensity (1 / 2)` (`λ_avg = 2`):
1. `P` is a strictly positive probability density with finite second moment, not concentrated on a
   single null ray, and adapted to `minkowskiFrame 3 0` with expectation `2 • e₀`.
2. Setting `α = √2` (`α² = 2 = λ_avg`), the unscaled coordinate function
   `rescaledDensity √2 _ P (λ, k) = P(√2 λ, k)` integrates to `(√2)⁻¹ ≠ 1` and therefore does not
   define a probability measure, even though its first-moment vector integral equals `e₀`.
3. Meanwhile, the probability-preserving pushforward measure `rescaledMeasure √2 _ μ` has
   expectation `√2 • e₀` with Lorentzian norm squared `-2 ≠ -1`, whereas `α = 2`
   (`normalizeLightConeMeasure`) yields a genuine probability measure with unit timelike
   expectation `e₀`. -/
theorem rescaledDensity_not_probability_and_not_unit_expectation :
    let F₀ := minkowskiFrame 3 (0 : MinkowskiSpace 3)
    let hg₀ := minkowskiSpacetime_isLorentzian
    let P := expDensity (1 / 2)
    let μ := expLightConeMeasure F₀ hg₀ (1 / 2)
    let hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
    (∀ q : RadialSphere, 0 < P q) ∧
      IsProbabilityMeasure μ ∧
      Integrable (fun v ↦ ‖tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) 0 v.val‖ ^ 2) μ ∧
      (¬ ∃ k₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ᵐ v ∂μ, ((F₀.tetradHomeomorph hg₀).symm v).2 = k₀) ∧
      lightConeExpectation μ = (2 : ℝ) • F₀.timelike ∧
      ∫ q : RadialSphere, rescaledDensity (Real.sqrt 2) hsqrt2 P q ∂tetradProductMeasure 3 =
        (Real.sqrt 2)⁻¹ ∧
      ¬ IsProbabilityMeasure
          (densityToFiberMeasure F₀ hg₀ (rescaledDensity (Real.sqrt 2) hsqrt2 P)) ∧
      lightConeExpectation
          (densityToFiberMeasure F₀ hg₀ (rescaledDensity (Real.sqrt 2) hsqrt2 P)) =
        F₀.timelike ∧
      IsProbabilityMeasure (rescaledMeasure (Real.sqrt 2) hsqrt2 μ) ∧
      lightConeExpectation (rescaledMeasure (Real.sqrt 2) hsqrt2 μ) =
        Real.sqrt 2 • F₀.timelike ∧
      minkowskiMetric 3 0 (lightConeExpectation (rescaledMeasure (Real.sqrt 2) hsqrt2 μ))
          (lightConeExpectation (rescaledMeasure (Real.sqrt 2) hsqrt2 μ)) = -2 ∧
      ¬ IsNormalizedState F₀ (rescaledMeasure (Real.sqrt 2) hsqrt2 μ) ∧
      ∃ hlam : 0 < -minkowskiMetric 3 0 F₀.timelike (lightConeExpectation μ),
        IsProbabilityMeasure (normalizeLightConeMeasure F₀ μ hlam) ∧
          IsNormalizedState F₀ (normalizeLightConeMeasure F₀ μ hlam) := by
  intro F₀ hg₀ P μ hsqrt2
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_expLightConeMeasure F₀ hg₀ hhalf
  have hsq : Integrable (fun v ↦ ‖tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) 0 v.val‖ ^ 2) μ :=
    integrable_sq_norm_expLightConeMeasure F₀ hg₀ hhalf
  have hexp_μ : lightConeExpectation μ = (2 : ℝ) • F₀.timelike := by
    simpa [μ] using lightConeExpectation_expLightConeMeasure F₀ hg₀ hhalf
  have hnot_conc : ¬ ∃ k₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ᵐ v ∂μ, ((F₀.tetradHomeomorph hg₀).symm v).2 = k₀ := by
    rw [← lightConeExpectation_null_iff_concentrated F₀ hg₀ μ (integrable_val_of_sq μ hsq),
      hexp_μ]
    simp only [map_smul, smul_apply, smul_eq_mul, F₀.timelike_sq]
    norm_num
  have hint_Ptilde : ∫ q : RadialSphere,
      rescaledDensity (Real.sqrt 2) hsqrt2 P q ∂tetradProductMeasure 3 = (Real.sqrt 2)⁻¹ := by
    rw [integral_rescaledDensity, integral_expDensity_eq_one hhalf, mul_one]
  have hPtilde_nonneg : ∀ q : RadialSphere, 0 ≤ rescaledDensity (Real.sqrt 2) hsqrt2 P q :=
    fun q ↦ by rw [rescaledDensity_def]; exact (expDensity_pos hhalf _).le
  have hPtilde_meas : Measurable (rescaledDensity (Real.sqrt 2) hsqrt2 P) := by
    rw [show rescaledDensity (Real.sqrt 2) hsqrt2 P =
      P ∘ (fun q : RadialSphere ↦ (⟨Real.sqrt 2 * q.1.1, mul_pos hsqrt2 q.1.2⟩, q.2)) from
      funext fun q ↦ rescaledDensity_def (Real.sqrt 2) hsqrt2 P q]
    have hcont : Continuous (fun q : RadialSphere ↦
        (⟨Real.sqrt 2 * q.1.1, mul_pos hsqrt2 q.1.2⟩, q.2) : RadialSphere → RadialSphere) :=
      (Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
        _).prodMk continuous_snd
    exact (measurable_expDensity (1 / 2)).comp hcont.measurable
  have hnot_prob : ¬ IsProbabilityMeasure
      (densityToFiberMeasure F₀ hg₀ (rescaledDensity (Real.sqrt 2) hsqrt2 P)) := by
    intro hpr
    have h1 : ∫ _ : PastLightConeFiber (minkowskiTimeOrientation 3) 0, (1 : ℝ)
        ∂densityToFiberMeasure F₀ hg₀ (rescaledDensity (Real.sqrt 2) hsqrt2 P) = 1 := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, measure_univ, ENNReal.toReal_one]
    rw [integral_densityToFiberMeasure F₀ hg₀ hPtilde_nonneg hPtilde_meas] at h1
    simp only [smul_eq_mul, mul_one] at h1
    rw [hint_Ptilde] at h1
    have hsq2 : (Real.sqrt 2) ^ 2 = 1 := by
      rw [inv_eq_one.1 h1, one_pow]
    rw [Real.sq_sqrt (by norm_num)] at hsq2; norm_num at hsq2
  have hmean_Ptilde : ∫ q : RadialSphere,
      q.1.1 * rescaledDensity (Real.sqrt 2) hsqrt2 P q ∂tetradProductMeasure 3 = 1 := by
    rw [integral_rescaledDensity_mul_lambda, radialMean_expDensity hhalf, inv_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hexp_Ptilde : lightConeExpectation
      (densityToFiberMeasure F₀ hg₀ (rescaledDensity (Real.sqrt 2) hsqrt2 P)) = F₀.timelike := by
    let ρ : ℝ → ℝ := fun lam ↦ (1 / 2 / (4 * Real.pi)) * Real.exp (-(1 / 2) * (Real.sqrt 2 * lam))
    have hρ_eq : rescaledDensity (Real.sqrt 2) hsqrt2 P = fun q : RadialSphere ↦ ρ q.1.1 :=
      funext fun q ↦ (rescaledDensity_def (Real.sqrt 2) hsqrt2 P q).trans
        (expDensity_def (1 / 2) _)
    have hint1 : Integrable (fun q : RadialSphere ↦ q.1.1 * ρ q.1.1) (tetradProductMeasure 3) := by
      rw [show (fun q : RadialSphere ↦ q.1.1 * ρ q.1.1) =
        fun q ↦ q.1.1 * rescaledDensity (Real.sqrt 2) hsqrt2 P q from
        funext fun q ↦ by rw [hρ_eq]]
      exact integrable_of_integral_ne_zero (by rw [hmean_Ptilde]; exact one_ne_zero)
    have hmeas_ρ : Measurable ρ := measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.mul measurable_id)))
    have hnonneg_ρ : ∀ lam > 0, 0 ≤ ρ lam := fun _ _ ↦
      mul_nonneg (by positivity) (Real.exp_pos _).le
    rw [hρ_eq, lightConeExpectation_radialDensity F₀ hg₀ hnonneg_ρ hmeas_ρ hint1,
      ← show (fun q : RadialSphere ↦ q.1.1 * rescaledDensity (Real.sqrt 2) hsqrt2 P q) =
        fun q ↦ q.1.1 * ρ q.1.1 from funext fun q ↦ by rw [hρ_eq],
      hmean_Ptilde, one_smul]
  have hexp_resc : lightConeExpectation (rescaledMeasure (Real.sqrt 2) hsqrt2 μ) =
      Real.sqrt 2 • F₀.timelike := by
    rw [lightConeExpectation_rescaledMeasure, hexp_μ, smul_smul]
    congr 1
    calc (Real.sqrt 2)⁻¹ * 2
        = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
          rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.sqrt 2 := inv_mul_cancel_left₀ hsqrt2.ne' _
  have hnorm_resc : minkowskiMetric 3 0
      (lightConeExpectation (rescaledMeasure (Real.sqrt 2) hsqrt2 μ))
      (lightConeExpectation (rescaledMeasure (Real.sqrt 2) hsqrt2 μ)) = -2 := by
    rw [hexp_resc]
    simp only [map_smul, smul_apply, smul_eq_mul, F₀.timelike_sq]
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hnot_norm : ¬ IsNormalizedState F₀ (rescaledMeasure (Real.sqrt 2) hsqrt2 μ) := by
    rw [isNormalizedState_iff]; intro heq
    have hsq_eq := hnorm_resc; rw [heq, F₀.timelike_sq] at hsq_eq; norm_num at hsq_eq
  have hlam : 0 < -minkowskiMetric 3 0 F₀.timelike (lightConeExpectation μ) := by
    rw [hexp_μ, map_smul, smul_eq_mul, F₀.timelike_sq]; norm_num
  have halign : lightConeExpectation μ =
      (-minkowskiMetric 3 0 F₀.timelike (lightConeExpectation μ)) • F₀.timelike := by
    rw [hexp_μ, map_smul, smul_eq_mul, F₀.timelike_sq]; norm_num
  exact ⟨expDensity_pos hhalf, hprob, hsq, hnot_conc, hexp_μ, hint_Ptilde, hnot_prob, hexp_Ptilde,
    isProbabilityMeasure_rescaledMeasure _ hsqrt2 μ, hexp_resc, hnorm_resc, hnot_norm, hlam,
    isProbabilityMeasure_normalizeLightConeMeasure F₀ μ hlam,
    isNormalizedState_normalizeLightConeMeasure F₀ μ hlam halign⟩

end RadialRescalingCounterexample

end Papers.arxiv_2407_13317

end
