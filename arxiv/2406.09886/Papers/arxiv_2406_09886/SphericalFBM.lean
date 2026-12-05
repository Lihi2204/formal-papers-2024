module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_09886.Sampling
public import Papers.arxiv_2406_09886.SphericalCoordinates
public import Papers.arxiv_2406_09886.SphericalCyclicOrder
public import Papers.arxiv_2406_09886.SphericalFBMKernel
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2406_09886.RandomWalkBridge
import Papers.arxiv_2406_09886.SphericalUniform
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Occupation Area of Spherical Fractional Brownian Motion

Formalization of spherical fractional Brownian motion (`IsSphericalFBM`), its covariance kernel,
re-anchoring and $O(d)$ isometry invariance, the repaired cyclic-shift invariance of ordered
increments (`prop:sfbm_increments`), the unconditional uniform occupation-area law
(`thm:sfbm_sojourn_time`) on both `uniformSphereMeasure` and unnormalized surface measure
`volume.toSphere`, and intended-domain witnesses (`circleWienerProcess` and `exists_isSphericalFBM`)
from Sections 1.2 and 2.1 of Aurzada–Döring–Pitters (`arXiv:2406.09886`).

## Main declarations

* `Papers.«arxiv-2406.09886».IsSphericalFBM`: jointly measurable centered Gaussian process on
  $\mathbb{S}^{d-1}$ vanishing a.s. at `O` with $\mathbb{E}[(X_s - X_t)^2] = d(s, t)^{2H}$.
* `Papers.«arxiv-2406.09886».IsSphericalFBM.covariance_eq_sphericalFBMKernel`,
  `Papers.«arxiv-2406.09886».IsSphericalFBM.covariance_sub_sub`,
  `Papers.«arxiv-2406.09886».IsSphericalFBM.integral_sub_mul_sub`,
  `Papers.«arxiv-2406.09886».IsSphericalFBM.reanchor`,
  `Papers.«arxiv-2406.09886».IsSphericalFBM.map_fin_eq`,
  `Papers.«arxiv-2406.09886».sfbm_persistence_eq_reanchor`: covariance formulas, finite-dimensional
  uniqueness, and $O(d)$-rotation re-anchoring invariance.
* `Papers.«arxiv-2406.09886».sfbm_cyclicOrder_increments_shiftInvariant_prod`,
  `Papers.«arxiv-2406.09886».sfbm_cyclicOrder_increments_shiftInvariant`,
  `Papers.«arxiv-2406.09886».sfbm_cyclicOrder_increments_shiftInvariant_of_continuous`: repaired
  `prop:sfbm_increments` for all `d ≥ 2` via relative-angle cyclic ordering.
* `Papers.«arxiv-2406.09886».sfbm_circle_detOrigin_increments_shiftInvariant_prod`,
  `Papers.«arxiv-2406.09886».sfbm_circle_detOrigin_increments_shiftInvariant`,
  `Papers.«arxiv-2406.09886».sfbm_circle_detOrigin_increments_shiftInvariant_of_continuous`:
  cyclic-shift invariance on `S¹` (`d = 2`) with deterministic anchor `O` (`θ(O) = 0`).
* `Papers.«arxiv-2406.09886».sfbm_persistence_prob`,
  `Papers.«arxiv-2406.09886».sfbm_sojourn_time_uniform`,
  `Papers.«arxiv-2406.09886».sfbm_sojourn_time_toSphere_uniform`,
  `Papers.«arxiv-2406.09886».toSphere_real_univ_eq`: Theorem 2 (`thm:sfbm_sojourn_time`).
* `Papers.«arxiv-2406.09886».isSphericalFBM_circleWienerProcess`,
  `Papers.«arxiv-2406.09886».circleWienerProcess_sojourn_time_uniform`,
  `Papers.«arxiv-2406.09886».exists_isSphericalFBM`: concrete and general witnesses.

## Source correspondence

* `occupation_time.tex`: Section 1.2 (`sec:sfBM`), eq.
  (`eq:sfbm_increment`), Theorem 2 (`thm:sfbm_sojourn_time`), lines 320–340; Section 2.1,
  Proposition `prop:sfbm_increments`, lines 512–518 and 566–670.

## Formalization notes

* Proposition `prop:sfbm_increments` (lines 512–518) claims full cyclic exchangeability (`Cyc(m+1)`)
  for lexicographically ordered increments with a deterministic origin `O` (`θ(O) = 0`). Both
  aspects fail in general: on `S¹` (`d = 2, m = 3`), the increments are cyclic-shift invariant but
  not `Cyc(4)`-invariant; on `S²` (`d = 3, m = 3`), even cyclic-shift invariance fails with a
  deterministic pole `O = e₀` (see `SphericalFBMCounterexample.lean`). Repairing
  `prop:sfbm_increments` to cyclic-shift invariance under the relative-angle cyclic ordering with a
  random anchor `U₀` recovers Theorem 2 unconditionally for all `d ≥ 2` and `0 < H ≤ 1/2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Finset Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2406_09886

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "Sph " d:arg => sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Definition, covariance, finite-dimensional law, and re-anchoring -/

section DefinitionAndInvariance

/-- A **spherical fractional Brownian motion** on $\mathbb{S}^{d-1}$ with Hurst index `H` and
anchor `O ∈ S^{d-1}` is a jointly measurable centered Gaussian process `(X_s)_{s ∈ S^{d-1}}` with
`X_O = 0` a.s. and `E[(X_s - X_t)^2] = d(s, t)^{2H}`. -/
structure IsSphericalFBM {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (H : ℝ)
    (O : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- The underlying measure `P` is a probability measure. -/
  isProbability : IsProbabilityMeasure P
  /-- The process `(ω, s) ↦ X s ω` is jointly measurable. -/
  measurable_uncurry :
    Measurable (fun p : Ω × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ X p.2 p.1)
  /-- All finite-dimensional distributions of `X` are Gaussian. -/
  isGaussian : IsGaussianProcess X P
  /-- The process vanishes almost surely at the origin `O`. -/
  origin_zero : ∀ᵐ ω ∂P, X O ω = 0
  /-- Every marginal `X s` has zero expectation. -/
  centered : ∀ s, ∫ ω, X s ω ∂P = 0
  /-- Mean squared increments match the geodesic variogram `d(s, t)^{2H}`. -/
  increments_sq : ∀ s t, ∫ ω, (X s ω - X t ω) ^ 2 ∂P = sphereDist s t ^ (2 * H)

/-- Definitional expansion of `IsSphericalFBM`. -/
theorem isSphericalFBM_def {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (H : ℝ)
    (O : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Ω → ℝ) (P : Measure Ω) :
    IsSphericalFBM d H O X P =
      (IsProbabilityMeasure P ∧
        Measurable (fun p : Ω × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ X p.2 p.1) ∧
        IsGaussianProcess X P ∧ (∀ᵐ ω ∂P, X O ω = 0) ∧ (∀ s, ∫ ω, X s ω ∂P = 0) ∧
        ∀ s t, ∫ ω, (X s ω - X t ω) ^ 2 ∂P = sphereDist s t ^ (2 * H)) := by
  ext
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Equivalence characterization of `IsSphericalFBM`. -/
@[simp, grind =]
theorem isSphericalFBM_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {O : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Ω → ℝ} {P : Measure Ω} :
    IsSphericalFBM d H O X P ↔
      IsProbabilityMeasure P ∧
        Measurable (fun p : Ω × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ X p.2 p.1) ∧
        IsGaussianProcess X P ∧ (∀ᵐ ω ∂P, X O ω = 0) ∧ (∀ s, ∫ ω, X s ω ∂P = 0) ∧
        ∀ s t, ∫ ω, (X s ω - X t ω) ^ 2 ∂P = sphereDist s t ^ (2 * H) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsSphericalFBM

/-- Every marginal `X s` of a spherical fBM is measurable. -/
theorem measurable_eval {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ} {O : Sph d}
    {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P) (s : Sph d) :
    Measurable (X s) :=
  hX.measurable_uncurry.comp (measurable_id.prodMk measurable_const)

/-- Every marginal `X s` of a spherical fBM belongs to `L²(P)`. -/
theorem memLp_two {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ} {O : Sph d}
    {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P) (s : Sph d) :
    MemLp (X s) 2 P :=
  (hX.isGaussian.hasGaussianLaw_eval s).memLp_two

/-- Second moment `E[X_s^2] = d(O, s)^{2H}` of a spherical fBM. -/
theorem integral_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ} {O : Sph d}
    {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P) (s : Sph d) :
    ∫ ω, X s ω ^ 2 ∂P = sphereDist O s ^ (2 * H) := by
  have hae : (fun ω ↦ X s ω ^ 2) =ᵐ[P] fun ω ↦ (X s ω - X O ω) ^ 2 := by
    filter_upwards [hX.origin_zero] with ω hO
    rw [hO, sub_zero]
  rw [integral_congr_ae hae, hX.increments_sq s O, sphereDist_symm]

/-- Marginal variance `Var[X_s] = d(O, s)^{2H}` of a spherical fBM. -/
theorem variance_eval {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ} {O : Sph d}
    {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P) (s : Sph d) :
    Var[X s; P] = sphereDist O s ^ (2 * H) := by
  have := hX.isProbability
  rw [variance_eq_sub (hX.memLp_two s), hX.centered s, zero_pow two_ne_zero, sub_zero]
  exact hX.integral_sq s

/-- Covariance function `cov[X_s, X_t] = sphericalFBMKernel d H O s t` (lines 578–580). -/
theorem covariance_eq_sphericalFBMKernel {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P)
    (s t : Sph d) :
    cov[X s, X t; P] = sphericalFBMKernel d H O s t := by
  have := hX.isProbability
  have hsub : Var[X s - X t; P] = sphereDist s t ^ (2 * H) := by
    have hmean : ∫ ω, (X s - X t) ω ∂P = 0 := by
      change ∫ ω, X s ω - X t ω ∂P = 0
      rw [integral_sub ((hX.memLp_two s).integrable one_le_two)
        ((hX.memLp_two t).integrable one_le_two), hX.centered s, hX.centered t, sub_self]
    rw [variance_eq_sub ((hX.memLp_two s).sub (hX.memLp_two t)), hmean, zero_pow two_ne_zero,
      sub_zero]
    exact hX.increments_sq s t
  have hvar := variance_sub (hX.memLp_two s) (hX.memLp_two t)
  rw [hsub, hX.variance_eval s, hX.variance_eval t] at hvar
  rw [sphericalFBMKernel_def]
  linarith

/-- Increment covariance identity (lines 571–576): `cov[X s' - X s, X t' - X t]` equals
`(1 / 2) * (d(s', t)^{2H} + d(s, t')^{2H} - d(s', t')^{2H} - d(s, t)^{2H})`. -/
theorem covariance_sub_sub {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ} {O : Sph d}
    {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P) (s s' t t' : Sph d) :
    cov[X s' - X s, X t' - X t; P] =
      (1 / 2 : ℝ) *
        (sphereDist s' t ^ (2 * H) + sphereDist s t' ^ (2 * H) -
          sphereDist s' t' ^ (2 * H) - sphereDist s t ^ (2 * H)) := by
  have := hX.isProbability
  rw [covariance_sub_left (hX.memLp_two s') (hX.memLp_two s)
      ((hX.memLp_two t').sub (hX.memLp_two t)),
    covariance_sub_right (hX.memLp_two s') (hX.memLp_two t') (hX.memLp_two t),
    covariance_sub_right (hX.memLp_two s) (hX.memLp_two t') (hX.memLp_two t),
    hX.covariance_eq_sphericalFBMKernel s' t', hX.covariance_eq_sphericalFBMKernel s' t,
    hX.covariance_eq_sphericalFBMKernel s t', hX.covariance_eq_sphericalFBMKernel s t,
    sphericalFBMKernel_def, sphericalFBMKernel_def, sphericalFBMKernel_def,
    sphericalFBMKernel_def]
  ring

/-- Second moment of increments `E[(X s' - X s) * (X t' - X t)]`. -/
theorem integral_sub_mul_sub {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ} {O : Sph d}
    {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P) (s s' t t' : Sph d) :
    ∫ ω, (X s' ω - X s ω) * (X t' ω - X t ω) ∂P =
      (1 / 2 : ℝ) *
        (sphereDist s' t ^ (2 * H) + sphereDist s t' ^ (2 * H) -
          sphereDist s' t' ^ (2 * H) - sphereDist s t ^ (2 * H)) := by
  have := hX.isProbability
  have hz (u v : Sph d) : ∫ ω, (X u - X v) ω ∂P = 0 := by
    change ∫ ω, X u ω - X v ω ∂P = 0
    rw [integral_sub ((hX.memLp_two u).integrable one_le_two)
      ((hX.memLp_two v).integrable one_le_two), hX.centered u, hX.centered v, sub_self]
  have hcov := hX.covariance_sub_sub s s' t t'
  rwa [covariance_eq_sub ((hX.memLp_two s').sub (hX.memLp_two s))
    ((hX.memLp_two t').sub (hX.memLp_two t)), hz s' s, hz t' t, mul_zero, sub_zero] at hcov

/-- **Re-anchoring invariance**: for any `u₀ : Sph d`, the shifted process
`s ↦ X s - X u₀` is an `IsSphericalFBM d H u₀` under `P`. -/
theorem reanchor {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ} {O : Sph d}
    {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P) (u₀ : Sph d) :
    IsSphericalFBM d H u₀ (fun s ω ↦ X s ω - X u₀ ω) P := by
  have := hX.isProbability
  classical
  refine ⟨hX.isProbability, ?_, ?_, ?_, ?_, ?_⟩
  · exact hX.measurable_uncurry.sub ((hX.measurable_eval u₀).comp measurable_fst)
  · refine hX.isGaussian.of_isGaussianProcess fun s ↦ ⟨{s, u₀}, ?_, fun ω ↦ ?_⟩
    · refine ContinuousLinearMap.mk
        { toFun := fun x ↦ x ⟨s, by simp⟩ - x ⟨u₀, by simp⟩
          map_add' := fun x y ↦ by simp; ring
          map_smul' := fun c x ↦ by simp; ring } ?_
      exact (continuous_apply _).sub (continuous_apply _)
    · simp [Finset.restrict_def]
  · exact Filter.Eventually.of_forall fun ω ↦ sub_self _
  · intro s
    rw [integral_sub ((hX.memLp_two s).integrable one_le_two)
      ((hX.memLp_two u₀).integrable one_le_two), hX.centered s, hX.centered u₀, sub_self]
  · intro s t
    simpa only [sub_sub_sub_cancel_right] using hX.increments_sq s t

private lemma hasGaussianLaw_eval_fin {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P)
    {n : ℕ} (pts : Fin n → Sph d) :
    HasGaussianLaw (fun ω i ↦ X (pts i) ω) P := by
  classical
  let I : Finset (Sph d) := Finset.univ.image pts
  let K : (I → ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i ↦ x ⟨pts i, Finset.mem_image_of_mem pts (Finset.mem_univ i)⟩
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl
      cont := continuous_pi fun i ↦ continuous_apply _ }
  exact (hX.isGaussian.hasGaussianLaw I).map K

private lemma charFunDual_gaussian_zero_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (g : Fin n → Ω → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_gauss : HasGaussianLaw (fun ω i ↦ g i ω) P)
    (hg_L2 : ∀ i, MemLp (g i) 2 P) (hg_mean : ∀ i, ∫ ω, g i ω ∂P = 0)
    (L : StrongDual ℝ (Fin n → ℝ)) :
    charFunDual (P.map fun ω i ↦ g i ω) L =
      Complex.exp (-(∑ i : Fin n, ∑ j : Fin n,
        L (Pi.single i 1) * L (Pi.single j 1) * cov[g i, g j; P] : ℝ) / 2) := by
  let f : Ω → Fin n → ℝ := fun ω i ↦ g i ω
  have hf_meas : Measurable f := Measurable.of_eval hg_meas
  have : IsGaussian (P.map f) := hg_gauss.isGaussian_map
  let c : Fin n → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq (x : Fin n → ℝ) : L x = ∑ i : Fin n, c i * x i := by
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, smul_eq_mul, c]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hmean : ∫ x, L x ∂(P.map f) = 0 := by
    rw [integral_map hf_meas.aemeasurable L.continuous.aestronglyMeasurable]
    simp_rw [hL_eq]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      ((hg_L2 i).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hg_mean i, mul_zero]
  have hvar : Var[L; P.map f] =
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * cov[g i, g j; P] := by
    rw [variance_map L.continuous.aemeasurable hf_meas.aemeasurable]
    have hcomp : (L ∘ f) = ∑ i : Fin n, c i • g i := by
      ext ω; simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
      exact hL_eq _
    rw [hcomp, variance_sum fun i ↦ (hg_L2 i).const_smul (c i)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_smul_left, covariance_smul_right]; ring
  rw [IsGaussian.charFunDual_eq, integral_complex_ofReal]
  change Complex.exp (((∫ x, L x ∂(P.map f) : ℝ) : ℂ) * Complex.I - (Var[L; P.map f] : ℂ) / 2) = _
  rw [hmean, hvar]; simp [c, neg_div]

private lemma charFunDual_map_fin_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P)
    {n : ℕ} (pts : Fin n → Sph d) (L : StrongDual ℝ (Fin n → ℝ)) :
    charFunDual (P.map fun ω i ↦ X (pts i) ω) L =
      Complex.exp (-(∑ i : Fin n, ∑ j : Fin n,
        L (Pi.single i 1) * L (Pi.single j 1) *
          sphericalFBMKernel d H O (pts i) (pts j) : ℝ) / 2) := by
  have := hX.isProbability
  rw [charFunDual_gaussian_zero_mean (fun i ω ↦ X (pts i) ω)
    (fun i ↦ hX.measurable_eval (pts i)) (hX.hasGaussianLaw_eval_fin pts)
    (fun i ↦ hX.memLp_two (pts i)) (fun i ↦ hX.centered (pts i)) L]
  simp_rw [hX.covariance_eq_sphericalFBMKernel]

/-- Any two spherical fractional Brownian motions with the same `(d, H, O)` have identical
finite-dimensional distributions. -/
theorem map_fin_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {d : ℕ} {H : ℝ} {O : Sph d}
    {X₁ : Sph d → Ω₁ → ℝ} {P₁ : Measure Ω₁} (hX₁ : IsSphericalFBM d H O X₁ P₁)
    {X₂ : Sph d → Ω₂ → ℝ} {P₂ : Measure Ω₂} (hX₂ : IsSphericalFBM d H O X₂ P₂)
    {n : ℕ} (pts : Fin n → Sph d) :
    P₁.map (fun ω i ↦ X₁ (pts i) ω) = P₂.map (fun ω i ↦ X₂ (pts i) ω) := by
  have := hX₁.isProbability; have := hX₂.isProbability
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [hX₁.charFunDual_map_fin_eq pts L, hX₂.charFunDual_map_fin_eq pts L]

/-- **Isometry re-anchoring**: pulling back `X` by a linear isometry `g` mapping `O` to `u₀`
and subtracting `X u₀` yields an `IsSphericalFBM d H O` process. -/
theorem linearIsometryEquiv_reanchor {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {O u₀ : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P)
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hg : g (O : Euc d) = (u₀ : Euc d)) :
    IsSphericalFBM d H O (fun s ω ↦ X ⟨g s, by simp⟩ ω - X u₀ ω) P := by
  have := hX.isProbability; classical
  have hgm : Measurable (fun s : Sph d ↦ (⟨g s, by simp⟩ : Sph d)) :=
    ((g.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  refine ⟨hX.isProbability, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hX.measurable_uncurry.comp (measurable_fst.prodMk (hgm.comp measurable_snd))).sub
      ((hX.measurable_eval u₀).comp measurable_fst)
  · refine hX.isGaussian.of_isGaussianProcess fun s ↦ ⟨{⟨g s, by simp⟩, u₀}, ?_, fun ω ↦ ?_⟩
    · refine ContinuousLinearMap.mk
        { toFun := fun x ↦ x ⟨⟨g s, by simp⟩, by simp⟩ - x ⟨u₀, by simp⟩
          map_add' := fun x y ↦ by simp; ring
          map_smul' := fun c x ↦ by simp; ring } ?_
      exact (continuous_apply _).sub (continuous_apply _)
    · simp [Finset.restrict_def]
  · exact Filter.Eventually.of_forall fun ω ↦ by
      rw [show (⟨g (O : Euc d), by simp⟩ : Sph d) = u₀ from Subtype.ext hg, sub_self]
  · intro s
    rw [integral_sub ((hX.memLp_two _).integrable one_le_two)
      ((hX.memLp_two u₀).integrable one_le_two), hX.centered _, hX.centered u₀, sub_self]
  · intro s t
    simp only [sub_sub_sub_cancel_right]
    have hgs : (⟨g s, by simp⟩ : Sph d) = g.unitSphereEquiv s :=
      Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply g s).symm
    have hgt : (⟨g t, by simp⟩ : Sph d) = g.unitSphereEquiv t :=
      Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply g t).symm
    rw [hX.increments_sq ⟨g s, by simp⟩ ⟨g t, by simp⟩, hgs, hgt,
      sphereDist_map_linearIsometryEquiv g s t]

end IsSphericalFBM

/-- For any two points `O, u₀` on the unit sphere of `EuclideanSpace ℝ (Fin d)`, there exists a
linear isometry equivalence mapping `O` to `u₀` (via Householder reflection across `O - u₀`). -/
theorem exists_linearIsometryEquiv_sphere_eq {d : ℕ} (O u₀ : Sph d) :
    ∃ g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      g (O : EuclideanSpace ℝ (Fin d)) = (u₀ : EuclideanSpace ℝ (Fin d)) :=
  ⟨Submodule.reflection (ℝ ∙ ((O : Euc d) - (u₀ : Euc d)))ᗮ,
    Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere O, norm_eq_of_mem_sphere u₀])⟩

/-- **Re-anchoring persistence identity**: for every `u₀ : Sph d` and `m : ℕ`, the joint positivity
probability under `P ⊗ (uniformSphereMeasure (Euc d))^{\otimes m}` is invariant under
re-anchoring `X` at `u₀`. -/
theorem sfbm_persistence_eq_reanchor {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P)
    (u₀ : Sph d) (m : ℕ) :
    (P.prod (Measure.pi fun _ : Fin m ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))).real
        {p | ∀ i : Fin m, 0 < X (p.2 i) p.1} =
      (P.prod (Measure.pi fun _ : Fin m ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))).real
        {p | ∀ i : Fin m, 0 < X (p.2 i) p.1 - X u₀ p.1} := by
  have := hX.isProbability
  have : Nontrivial (Euc d) := ⟨⟨(O : Euc d), 0, ne_zero_of_mem_sphere one_ne_zero O⟩⟩
  obtain ⟨g, hg⟩ := exists_linearIsometryEquiv_sphere_eq O u₀
  let Y : Sph d → Ω → ℝ := fun s ω ↦ X ⟨g s, by simp⟩ ω - X u₀ ω
  have hY : IsSphericalFBM d H O Y P := hX.linearIsometryEquiv_reanchor g hg
  let μ := uniformSphereMeasure (Euc d)
  let ρ := Measure.pi fun _ : Fin m ↦ μ
  let A : Set (Ω × (Fin m → Sph d)) := {p | ∀ i : Fin m, 0 < X (p.2 i) p.1}
  let B : Set (Ω × (Fin m → Sph d)) := {p | ∀ i : Fin m, 0 < Y (p.2 i) p.1}
  let C : Set (Ω × (Fin m → Sph d)) := {p | ∀ i : Fin m, 0 < X (p.2 i) p.1 - X u₀ p.1}
  have hcoord (i : Fin m) : Measurable (fun p : Ω × (Fin m → Sph d) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hmeas_pos {Z : Sph d → Ω → ℝ} (hZ : Measurable fun p : Ω × Sph d ↦ Z p.2 p.1) :
      MeasurableSet {p : Ω × (Fin m → Sph d) | ∀ i : Fin m, 0 < Z (p.2 i) p.1} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt measurable_const (hZ.comp (measurable_fst.prodMk (hcoord i)))
  have hA_meas : MeasurableSet A := hmeas_pos hX.measurable_uncurry
  have hB_meas : MeasurableSet B := hmeas_pos hY.measurable_uncurry
  have hC_meas : MeasurableSet C :=
    hmeas_pos (Z := fun s ω ↦ X s ω - X u₀ ω)
      (hX.measurable_uncurry.sub ((hX.measurable_eval u₀).comp measurable_fst))
  have hpos_eq (u : Fin m → Sph d) :
      P {ω | ∀ i : Fin m, 0 < X (u i) ω} = P {ω | ∀ i : Fin m, 0 < Y (u i) ω} := by
    have hlaw := hX.map_fin_eq hY u
    let S : Set (Fin m → ℝ) := {x | ∀ i : Fin m, 0 < x i}
    have hS : MeasurableSet S := by
      rw [show S = ⋂ i : Fin m, {x : Fin m → ℝ | 0 < x i} by ext x; simp [S]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
    have hm1 : Measurable (fun ω i ↦ X (u i) ω) := Measurable.of_eval fun i ↦ hX.measurable_eval _
    have hm2 : Measurable (fun ω i ↦ Y (u i) ω) := Measurable.of_eval fun i ↦ hY.measurable_eval _
    change P ((fun ω i ↦ X (u i) ω) ⁻¹' S) = P ((fun ω i ↦ Y (u i) ω) ⁻¹' S)
    rw [← Measure.map_apply hm1 hS, ← Measure.map_apply hm2 hS, hlaw]
  have hAB : (P.prod ρ) A = (P.prod ρ) B := by
    rw [Measure.prod_apply_symm hA_meas, Measure.prod_apply_symm hB_meas]
    exact lintegral_congr fun u ↦ hpos_eq u
  let Φ : Sph d → Sph d := Subtype.map g fun x hx ↦ by simpa using hx
  have hΦ_meas : Measurable Φ := g.continuous.measurable.subtype_map _
  have hΦ_mp : MeasurePreserving (fun u : Fin m → Sph d ↦ fun i ↦ Φ (u i)) ρ ρ :=
    ⟨Measurable.of_eval fun i ↦ hΦ_meas.comp (measurable_pi_apply i), by
      have hμ_map : μ.map Φ = μ := LinearIsometryEquiv.map_uniformSphereMeasure g
      rw [Measure.pi_map_pi (f := fun _ ↦ Φ) fun _ ↦ hΦ_meas.aemeasurable]; simp_rw [hμ_map]; rfl⟩
  have hprod_mp : MeasurePreserving (Prod.map id (fun u : Fin m → Sph d ↦ fun i ↦ Φ (u i)))
      (P.prod ρ) (P.prod ρ) := (MeasurePreserving.id P).prod hΦ_mp
  have hBC : (P.prod ρ) B = (P.prod ρ) C := by
    have hpre : Prod.map id (fun u : Fin m → Sph d ↦ fun i ↦ Φ (u i)) ⁻¹' C = B := by
      ext ⟨ω, u⟩; simp [B, C, Y, Φ, Subtype.map]
    rw [← hpre, ← Measure.map_apply hprod_mp.measurable hC_meas, hprod_mp.map_eq]
  rw [Measure.real, Measure.real, hAB, hBC]

end DefinitionAndInvariance

/-! ### 2. Repaired `prop:sfbm_increments`: cyclic-shift invariance (`d ≥ 2` and `d = 2`) -/

section IncrementsShiftInvariance

private lemma hasGaussianLaw_sub_fin {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P)
    {m : ℕ} (v : Fin (m + 1) → Sph d) :
    HasGaussianLaw (fun ω k ↦ X (v (k + 1)) ω - X (v k) ω) P := by
  classical
  let I : Finset (Sph d) := Finset.univ.image v
  let K : (I → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun x k ↦
        x ⟨v (k + 1), Finset.mem_image_of_mem v (Finset.mem_univ _)⟩ -
          x ⟨v k, Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
      map_add' := fun x y ↦ by ext k; simp; ring
      map_smul' := fun c x ↦ by ext k; simp; ring
      cont := continuous_pi fun k ↦ (continuous_apply _).sub (continuous_apply _) }
  exact (hX.isGaussian.hasGaussianLaw I).map K

private noncomputable def sfbmCharFunVal (H : ℝ) {m : ℕ}
    (L : StrongDual ℝ (Fin (m + 1) → ℝ)) (d : Fin (m + 1) → Fin (m + 1) → ℝ) : ℂ :=
  Complex.exp (-(∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    L (Pi.single i 1) * L (Pi.single j 1) *
      ((1 / 2 : ℝ) * (d (i + 1) j ^ (2 * H) + d i (j + 1) ^ (2 * H) -
        d (i + 1) (j + 1) ^ (2 * H) - d i j ^ (2 * H))) : ℝ) / 2)

private lemma measurable_sfbmCharFunVal {β : Type*} [MeasurableSpace β] (H : ℝ) {m : ℕ}
    (L : StrongDual ℝ (Fin (m + 1) → ℝ)) {d : β → Fin (m + 1) → Fin (m + 1) → ℝ}
    (hd : ∀ a b, Measurable (fun x ↦ d x a b)) :
    Measurable (fun x ↦ sfbmCharFunVal H L (d x)) := by
  unfold sfbmCharFunVal
  refine Complex.continuous_exp.measurable.comp
    (((Complex.continuous_ofReal.measurable.comp ?_).neg).div_const 2)
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hterm : Measurable (fun x ↦ d x (i + 1) j ^ (2 * H) + d x i (j + 1) ^ (2 * H) -
      d x (i + 1) (j + 1) ^ (2 * H) - d x i j ^ (2 * H)) :=
    ((((hd (i + 1) j).pow_const _).add ((hd i (j + 1)).pow_const _)).sub
      ((hd (i + 1) (j + 1)).pow_const _)).sub ((hd i j).pow_const _)
  exact (hterm.const_mul (1 / 2 : ℝ)).const_mul (L (Pi.single i 1) * L (Pi.single j 1))

private lemma charFunDual_sub_fin {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P)
    {m : ℕ} (v : Fin (m + 1) → Sph d) (L : StrongDual ℝ (Fin (m + 1) → ℝ)) :
    charFunDual (P.map fun ω k ↦ X (v (k + 1)) ω - X (v k) ω) L =
      sfbmCharFunVal H L (fun a b ↦ sphereDist (v a) (v b)) := by
  have := hX.isProbability
  let g : Fin (m + 1) → Ω → ℝ := fun k ω ↦ X (v (k + 1)) ω - X (v k) ω
  have hmean (k : Fin (m + 1)) : ∫ ω, g k ω ∂P = 0 := by
    rw [integral_sub ((hX.memLp_two _).integrable one_le_two)
      ((hX.memLp_two _).integrable one_le_two), hX.centered _, hX.centered _, sub_self]
  rw [IsSphericalFBM.charFunDual_gaussian_zero_mean g
    (fun k ↦ (hX.measurable_eval (v (k + 1))).sub (hX.measurable_eval (v k)))
    (hasGaussianLaw_sub_fin hX v)
    (fun k ↦ (hX.memLp_two _).sub (hX.memLp_two _)) hmean L]
  unfold sfbmCharFunVal
  congr 4
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show g i = X (v (i + 1)) - X (v i) from rfl,
    show g j = X (v (j + 1)) - X (v j) from rfl,
    hX.covariance_sub_sub (v i) (v (i + 1)) (v j) (v (j + 1))]

private lemma charFunDual_map_prod_sub {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {d : ℕ} {H : ℝ} {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω}
    (hX : IsSphericalFBM d H O X P) {ν : Measure β} [IsProbabilityMeasure ν]
    {m : ℕ} (W : β → Fin (m + 1) → Sph d) (hW : Measurable W)
    (L : StrongDual ℝ (Fin (m + 1) → ℝ)) :
    charFunDual
        ((P.prod ν).map fun q (k : Fin (m + 1)) ↦ X (W q.2 (k + 1)) q.1 - X (W q.2 k) q.1) L =
      ∫ b, sfbmCharFunVal H L (fun a b' ↦ sphereDist (W b a) (W b b')) ∂ν := by
  have := hX.isProbability
  let F : Ω × β → Fin (m + 1) → ℝ := fun q k ↦ X (W q.2 (k + 1)) q.1 - X (W q.2 k) q.1
  have hF_meas : Measurable F := Measurable.of_eval fun k ↦
    (hX.measurable_uncurry.comp (measurable_fst.prodMk
      ((measurable_pi_apply (k + 1)).comp (hW.comp measurable_snd)))).sub
    (hX.measurable_uncurry.comp (measurable_fst.prodMk
      ((measurable_pi_apply k).comp (hW.comp measurable_snd))))
  have hexp_cont : Continuous (fun v : Fin (m + 1) → ℝ ↦ Complex.exp ((L v : ℂ) * Complex.I)) :=
    by fun_prop
  have hint_exp : Integrable (fun q : Ω × β ↦ Complex.exp ((L (F q) : ℂ) * Complex.I))
      (P.prod ν) := by
    refine Integrable.of_bound
      (hexp_cont.measurable.comp hF_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [charFunDual_apply, integral_map hF_meas.aemeasurable hexp_cont.aestronglyMeasurable,
    integral_prod_symm _ hint_exp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  have hFb_meas : Measurable (fun ω ↦ F (ω, b)) := Measurable.of_eval fun k ↦
    (hX.measurable_eval (W b (k + 1))).sub (hX.measurable_eval (W b k))
  have hchar : (∫ ω, Complex.exp ((L (F (ω, b)) : ℂ) * Complex.I) ∂P) =
      charFunDual (P.map fun ω ↦ F (ω, b)) L := by
    rw [charFunDual_apply, integral_map hFb_meas.aemeasurable hexp_cont.aestronglyMeasurable]
  exact hchar.trans (charFunDual_sub_fin hX (W b) L)

private lemma isSphericalFBM_map {Ω 𝓦 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓦]
    {d : ℕ} {H : ℝ} {O : Sph d} {P : Measure Ω} {Z : Ω → 𝓦} (hZ : Measurable Z)
    {eval : 𝓦 → Sph d → ℝ} (heval : Measurable (fun p : 𝓦 × Sph d ↦ eval p.1 p.2))
    (hX : IsSphericalFBM d H O (fun s ω ↦ eval (Z ω) s) P) :
    IsSphericalFBM d H O (fun s w ↦ eval w s) (P.map Z) := by
  have := hX.isProbability
  refine ⟨inferInstance, heval, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun I ↦ ?_⟩
    have hsub := hX.isGaussian.hasGaussianLaw I
    have hmI : Measurable (fun w ↦ I.restrict fun s ↦ eval w s) :=
      Finset.measurable_restrict I |>.comp
        (measurable_pi_iff.mpr fun s ↦ heval.comp (measurable_id.prodMk measurable_const))
    refine ⟨hmI.aemeasurable, ?_⟩
    rw [Measure.map_map hmI hZ]
    exact hsub.isGaussian_map
  · exact (ae_map_iff hZ.aemeasurable
      (measurableSet_eq_fun (heval.comp (measurable_id.prodMk measurable_const))
        measurable_const)).mpr hX.origin_zero
  · intro s
    have hm : Measurable (fun w ↦ eval w s) := heval.comp (measurable_id.prodMk measurable_const)
    rw [integral_map hZ.aemeasurable hm.aestronglyMeasurable]
    exact hX.centered s
  · intro s t
    have hm (u : Sph d) : Measurable (fun w ↦ eval w u) :=
      heval.comp (measurable_id.prodMk measurable_const)
    have hsq : Measurable (fun w ↦ (eval w s - eval w t) ^ 2) := ((hm s).sub (hm t)).pow_const 2
    rw [integral_map hZ.aemeasurable hsq.aestronglyMeasurable]
    exact hX.increments_sq s t

private structure SFBMPathProxy (Ω : Type*) where
  val : Ω

/-- **Repaired Proposition `prop:sfbm_increments` (`d ≥ 2`, product-space form)**:
for any `IsSphericalFBM d H O X P` (`d ≥ 2`), let `V q := sphereCyclicOrder d hd q.2` and
`ξ k q := X (V q (k + 1)) q.1 - X (V q k) q.1` on `P ⊗ uniformSphereMeasure^{\otimes (m+1)}`.
Then `ξ` is invariant under every cyclic shift `k ↦ k + r`. -/
theorem sfbm_cyclicOrder_increments_shiftInvariant_prod {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) (hd : 2 ≤ d) {H : ℝ} {O : Sph d}
    {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P)
    (m : ℕ) (r : Fin (m + 1)) :
    let Q := P.prod
      (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    let V := fun q : Ω × (Fin (m + 1) → Sph d) ↦ sphereCyclicOrder d hd q.2
    let ξ : Fin (m + 1) → Ω × (Fin (m + 1) → Sph d) → ℝ :=
      fun k q ↦ X (V q (k + 1)) q.1 - X (V q k) q.1
    Q.map (fun q k ↦ ξ (k + r) q) = Q.map (fun q k ↦ ξ k q) := by
  have := hX.isProbability
  have : Nontrivial (Euc d) := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]; omega)
  let ρ := Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (Euc d)
  let Q := P.prod ρ
  let V : (Fin (m + 1) → Sph d) → Fin (m + 1) → Sph d := sphereCyclicOrder d hd
  let Vr : (Fin (m + 1) → Sph d) → Fin (m + 1) → Sph d := fun u k ↦ V u (k + r)
  have hV_meas : Measurable V := measurable_sphereCyclicOrder d hd
  have hVr_meas : Measurable Vr :=
    Measurable.of_eval fun k ↦ (measurable_pi_apply (k + r)).comp hV_meas
  have hshift_law : ρ.map Vr = ρ.map V := by
    have hind := iIndepFun_pi (μ := fun _ : Fin (m + 1) ↦ uniformSphereMeasure (Euc d))
      fun _ ↦ aemeasurable_id
    have hlaw (i : Fin (m + 1)) : HasLaw (fun u : Fin (m + 1) → Sph d ↦ u i)
        (uniformSphereMeasure (Euc d)) ρ :=
      (measurePreserving_eval (fun _ : Fin (m + 1) ↦ uniformSphereMeasure (Euc d)) i).hasLaw
    exact sphere_cyclicOrder_shiftInvariant d hd hind hlaw r
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  dsimp only
  have hrew : (fun q : Ω × (Fin (m + 1) → Sph d) ↦ fun k : Fin (m + 1) ↦
        X (sphereCyclicOrder d hd q.2 (k + r + 1)) q.1 -
          X (sphereCyclicOrder d hd q.2 (k + r)) q.1) =
      fun q k ↦ X (Vr q.2 (k + 1)) q.1 - X (Vr q.2 k) q.1 := by
    funext q k; simp only [Vr, V, add_right_comm]
  have hrew0 : (fun q : Ω × (Fin (m + 1) → Sph d) ↦ fun k : Fin (m + 1) ↦
        X (sphereCyclicOrder d hd q.2 (k + 1)) q.1 -
          X (sphereCyclicOrder d hd q.2 k) q.1) =
      fun q k ↦ X (V q.2 (k + 1)) q.1 - X (V q.2 k) q.1 := rfl
  have hQeq : (P.prod (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (Euc d))) = Q := rfl
  rw [hQeq, hrew, hrew0, charFunDual_map_prod_sub hX Vr hVr_meas L,
    charFunDual_map_prod_sub hX V hV_meas L]
  let Φ : (Fin (m + 1) → Sph d) → ℂ := fun v ↦
    sfbmCharFunVal H L fun a b ↦ sphereDist (v a) (v b)
  have hΦ_meas : Measurable Φ := measurable_sfbmCharFunVal H L
    (d := fun (v : Fin (m + 1) → Sph d) a b ↦ sphereDist (v a) (v b)) fun a b ↦
    @Measurable.comp (Fin (m + 1) → Sph d) (Sph d × Sph d) ℝ _ _ _
      (fun p ↦ sphereDist p.1 p.2) (fun v ↦ (v a, v b))
      continuous_sphereDist.measurable
      ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
  have h1 := integral_map hVr_meas.aemeasurable hΦ_meas.aestronglyMeasurable (μ := ρ)
  have h2 := integral_map hV_meas.aemeasurable hΦ_meas.aestronglyMeasurable (μ := ρ)
  exact h1.symm.trans ((congrArg (fun ν ↦ ∫ v, Φ v ∂ν) hshift_law).trans h2)

/-- **Repaired Proposition `prop:sfbm_increments` (`d ≥ 2`, factor-space form)**:
if `X s ω = eval (Z ω) s` with `eval : 𝓦 → Sph d → ℝ` jointly measurable, and `U` is an i.i.d.
uniform sphere sample independent of `Z`, then `(X (V (k + 1)) - X (V k))_{k : Fin (m + 1)}` is
invariant under every cyclic shift `k ↦ k + r`. -/
theorem sfbm_cyclicOrder_increments_shiftInvariant {Ω 𝓦 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓦] (d : ℕ) (hd : 2 ≤ d) {H : ℝ} {O : Sph d}
    {P : Measure Ω} {Z : Ω → 𝓦} (hZ : Measurable Z)
    {eval : 𝓦 → Sph d → ℝ} (heval : Measurable (fun p : 𝓦 × Sph d ↦ eval p.1 p.2))
    (hX : IsSphericalFBM d H O (fun s ω ↦ eval (Z ω) s) P)
    {m : ℕ} {U : Fin (m + 1) → Ω → Sph d} (hU_ind : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hUZ : IndepFun (fun ω j ↦ U j ω) Z P) (r : Fin (m + 1)) :
    let V := fun ω ↦ sphereCyclicOrder d hd fun j ↦ U j ω
    let ξ : Fin (m + 1) → Ω → ℝ := fun k ω ↦ eval (Z ω) (V ω (k + 1)) - eval (Z ω) (V ω k)
    P.map (fun ω k ↦ ξ (k + r) ω) = P.map (fun ω k ↦ ξ k ω) := by
  have := hX.isProbability
  have : Nontrivial (Euc d) := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]; omega)
  let PZ := P.map Z
  have heval_sfbm := isSphericalFBM_map hZ heval hX
  have hpair : HasLaw (fun ω ↦ (Z ω, fun j ↦ U j ω))
      (PZ.prod (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (Euc d))) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hZ.aemeasurable)
      (hU_ind.hasLaw_pi hU_law)).mp hUZ.symm
  let G : 𝓦 × (Fin (m + 1) → Sph d) → Fin (m + 1) → ℝ := fun q k ↦
    eval q.1 (sphereCyclicOrder d hd q.2 (k + 1)) - eval q.1 (sphereCyclicOrder d hd q.2 k)
  let Gr : 𝓦 × (Fin (m + 1) → Sph d) → Fin (m + 1) → ℝ := fun q k ↦
    eval q.1 (sphereCyclicOrder d hd q.2 (k + r + 1)) -
      eval q.1 (sphereCyclicOrder d hd q.2 (k + r))
  have hG_meas : Measurable G := Measurable.of_eval fun k ↦
    (heval.comp (measurable_fst.prodMk
      ((measurable_pi_apply (k + 1)).comp
        ((measurable_sphereCyclicOrder d hd).comp measurable_snd)))).sub
    (heval.comp (measurable_fst.prodMk
      ((measurable_pi_apply k).comp
        ((measurable_sphereCyclicOrder d hd).comp measurable_snd))))
  have hGr_meas : Measurable Gr := Measurable.of_eval fun k ↦
    (heval.comp (measurable_fst.prodMk
      ((measurable_pi_apply (k + r + 1)).comp
        ((measurable_sphereCyclicOrder d hd).comp measurable_snd)))).sub
    (heval.comp (measurable_fst.prodMk
      ((measurable_pi_apply (k + r)).comp
        ((measurable_sphereCyclicOrder d hd).comp measurable_snd))))
  have h1 : P.map (fun ω k ↦
        eval (Z ω) (sphereCyclicOrder d hd (fun j ↦ U j ω) (k + r + 1)) -
          eval (Z ω) (sphereCyclicOrder d hd (fun j ↦ U j ω) (k + r))) =
      (PZ.prod (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (Euc d))).map Gr := by
    rw [← hpair.map_eq,
      AEMeasurable.map_map_of_aemeasurable hGr_meas.aemeasurable hpair.aemeasurable]; rfl
  have h2 : P.map (fun ω k ↦
        eval (Z ω) (sphereCyclicOrder d hd (fun j ↦ U j ω) (k + 1)) -
          eval (Z ω) (sphereCyclicOrder d hd (fun j ↦ U j ω) k)) =
      (PZ.prod (Measure.pi fun _ : Fin (m + 1) ↦ uniformSphereMeasure (Euc d))).map G := by
    rw [← hpair.map_eq,
      AEMeasurable.map_map_of_aemeasurable hG_meas.aemeasurable hpair.aemeasurable]; rfl
  simpa only [add_right_comm] using h1.trans
    ((sfbm_cyclicOrder_increments_shiftInvariant_prod d hd heval_sfbm m r).trans h2.symm)

/-- **Repaired Proposition `prop:sfbm_increments` (`d ≥ 2`, continuous-path form)**:
for a continuous-path spherical fBM `X` independent of an i.i.d. uniform sphere sample `U`, the
cyclically ordered increments are invariant under every cyclic shift `k ↦ k + r`. -/
theorem sfbm_cyclicOrder_increments_shiftInvariant_of_continuous {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d) {H : ℝ} {O : Sph d}
    {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P)
    (hX_cont : ∀ ω, Continuous (fun s ↦ X s ω))
    {m : ℕ} {U : Fin (m + 1) → Ω → Sph d} (hU_ind : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hUX : IndepFun (fun ω j ↦ U j ω) (fun ω s ↦ X s ω) P) (r : Fin (m + 1)) :
    let V := fun ω ↦ sphereCyclicOrder d hd fun j ↦ U j ω
    let ξ : Fin (m + 1) → Ω → ℝ := fun k ω ↦ X (V ω (k + 1)) ω - X (V ω k) ω
    P.map (fun ω k ↦ ξ (k + r) ω) = P.map (fun ω k ↦ ξ k ω) := by
  let f : SFBMPathProxy Ω → Sph d → ℝ := fun w s ↦ X s w.val
  let mProxy : MeasurableSpace (SFBMPathProxy Ω) := MeasurableSpace.comap f MeasurableSpace.pi
  have hf_meas : @Measurable (SFBMPathProxy Ω) (Sph d → ℝ) mProxy MeasurableSpace.pi f :=
    Measurable.of_comap_le le_rfl
  have hmProxy_eq : MeasurableSpace.comap (SFBMPathProxy.mk : Ω → SFBMPathProxy Ω) mProxy =
      MeasurableSpace.comap (fun ω s ↦ X s ω) MeasurableSpace.pi := MeasurableSpace.comap_comp
  have hZ : @Measurable Ω (SFBMPathProxy Ω) mΩ mProxy SFBMPathProxy.mk := by
    refine measurable_iff_comap_le.mpr ?_
    rw [hmProxy_eq]; exact (measurable_pi_iff.mpr hX.measurable_eval).comap_le
  have heval : @Measurable (SFBMPathProxy Ω × Sph d) ℝ
      (@Prod.instMeasurableSpace _ _ mProxy inferInstance) inferInstance
      (fun p : SFBMPathProxy Ω × Sph d ↦ f p.1 p.2) :=
    @measurable_uncurry_of_continuous (Sph d) (SFBMPathProxy Ω) ℝ _ _ _ _ mProxy _ _ _ _
      (fun s w ↦ f w s) (fun s ↦ (measurable_pi_apply s).comp hf_meas) (fun w ↦ hX_cont w.val)
  have hUZ : @IndepFun Ω (Fin (m + 1) → Sph d) (SFBMPathProxy Ω) mΩ inferInstance mProxy
      (fun ω j ↦ U j ω) SFBMPathProxy.mk P := by
    rw [IndepFun_iff_Indep] at hUX ⊢
    rwa [hmProxy_eq]
  have hX' : IsSphericalFBM d H O (fun s ω ↦ f (SFBMPathProxy.mk ω) s) P := hX
  exact @sfbm_cyclicOrder_increments_shiftInvariant Ω (SFBMPathProxy Ω) mΩ mProxy d hd H O P
    SFBMPathProxy.mk hZ f heval hX' m U hU_ind hU_law hUZ r

private noncomputable def circleWithEndpoints (O : Sph 2) {m : ℕ} (u : Fin m → Sph 2)
    (k : Fin (m + 1)) : Sph 2 :=
  sphereOrderStatisticWithEndpoints 2 le_rfl O u k.castSucc

private lemma tuple_sort_sphereLex_two {m : ℕ} (u : Fin m → Sph 2) :
    @Tuple.sort m _ (sphereLexLinearOrder 2 le_rfl) u =
      Tuple.sort (fun l : Fin m ↦ sphericalTheta 2 le_rfl (u l : Euc 2)) := by
  let g : Fin m → ℝ := fun l ↦ sphericalTheta 2 le_rfl (u l : Euc 2)
  rw [@tuple_sort_eq_iff m _ (sphereLexLinearOrder 2 le_rfl) u _]
  intro i j hij
  rcases (tuple_sort_eq_iff g (Tuple.sort g)).mp rfl i j hij with hlt | ⟨heq, hτ⟩
  · exact Or.inl ((sphereLexLT_iff_lt 2 le_rfl _ _).mp (Or.inl hlt))
  · refine Or.inr ⟨?_, hτ⟩
    apply (injective_sphereCoordsLex 2 le_rfl).eq_iff.mp
    apply toLex.injective
    exact Prod.ext heq (toLex.injective (funext fun k ↦ absurd k.2 (by omega)))

private lemma measurable_circleWithEndpoints (O : Sph 2) (m : ℕ) :
    Measurable (circleWithEndpoints O (m := m)) := by
  refine Measurable.of_eval fun k ↦ ?_
  induction k using Fin.cases with
  | zero =>
    simp only [circleWithEndpoints, sphereOrderStatisticWithEndpoints_def, Fin.castSucc_zero,
      Fin.cons_zero]
    exact measurable_const
  | succ j =>
    have heq : (fun u : Fin m → Sph 2 ↦ circleWithEndpoints O u j.succ) =
        fun u ↦ u (Tuple.sort (fun l : Fin m ↦ sphericalTheta 2 le_rfl (u l : Euc 2)) j) := by
      ext u
      simp [circleWithEndpoints, sphereOrderStatisticWithEndpoints_def, sphereOrderStatistic_def,
        tuple_sort_sphereLex_two, Fin.castSucc_succ]
    rw [heq]
    intro s hs
    rw [show (fun u : Fin m → Sph 2 ↦
          u (Tuple.sort (fun l : Fin m ↦ sphericalTheta 2 le_rfl (u l : Euc 2)) j)) ⁻¹' s =
        ⋃ τ : Equiv.Perm (Fin m),
          {u | Tuple.sort (fun l ↦ sphericalTheta 2 le_rfl (u l : Euc 2)) = τ} ∩
            {u | u (τ j) ∈ s} by ext u; simp]
    exact MeasurableSet.iUnion fun τ ↦
      (measurableSet_tupleSort_eq _ (measurable_theta_eval 2 le_rfl) τ).inter
        ((measurable_pi_apply (τ j)) hs)

private lemma circleWithEndpoints_succ (O : Sph 2) {m : ℕ} (u : Fin m → Sph 2) (k : Fin (m + 1)) :
    sphereOrderStatisticWithEndpoints 2 le_rfl O u ⟨k.1 + 1, by omega⟩ =
      circleWithEndpoints O u (k + 1) := by
  dsimp only [circleWithEndpoints]
  by_cases hkm : k.1 < m
  · have hk1 : (k + 1 : Fin (m + 1)).1 = k.1 + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : k.1 + 1 < m + 1)]
    congr 1; exact Fin.ext hk1.symm
  · have hkm_eq : k.1 = m := by omega
    have hk1 : (k + 1 : Fin (m + 1)) = 0 := by
      ext; simp [Fin.val_add, hkm_eq]
    rw [hk1]
    simp only [sphereOrderStatisticWithEndpoints_def, Fin.castSucc_zero, Fin.cons_zero]
    rw [show (⟨k.1 + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from
      Fin.ext (by simp [hkm_eq])]
    simp

private def partialSum {n : ℕ} (y : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ l : Fin n with l.1 < k.1, y l

private lemma circleWithEndpoints_geodesicDist {O : Sph 2}
    (hO : sphericalTheta 2 le_rfl (O : Euc 2) = 0) {m : ℕ} (u : Fin m → Sph 2)
    (a b : Fin (m + 1)) :
    let Xθ : Fin m → ℝ := fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)
    let Δ : Fin (m + 1) → ℝ := tupleSpacings 0 1 fun i ↦ orderStatistic i Xθ
    sphereDist (circleWithEndpoints O u a) (circleWithEndpoints O u b) =
      Real.arccos (Real.cos (2 * Real.pi * (partialSum Δ b - partialSum Δ a))) := by
  intro Xθ Δ
  have hcos_pt (v w : Sph 2) :
      sphereDist v w = Real.arccos (Real.cos (sphericalTheta 2 le_rfl (w : Euc 2) -
        sphericalTheta 2 le_rfl (v : Euc 2))) := by
    rw [sphereDist_def, real_inner_comm, inner_eq_spherical_sum 2 le_rfl,
      norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    simp only [Nat.reduceSub, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Finset.prod_empty, mul_one, one_mul]
  rw [hcos_pt]
  congr 1
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmono : @Monotone _ _ (sphereLexLinearOrder 2 le_rfl).toPreorder _
      (fun v : Sph 2 ↦ sphericalTheta 2 le_rfl v) := fun _ _ huv ↦ by
    rcases (Prod.Lex.le_iff).mp huv with hθ | ⟨hθ, _⟩ <;> exact hθ.le
  have hθ_os (i : Fin m) :
      sphericalTheta 2 le_rfl (sphereOrderStatistic 2 le_rfl u i : Euc 2) =
        2 * Real.pi * orderStatistic i Xθ := by
    have h1 : sphericalTheta 2 le_rfl (sphereOrderStatistic 2 le_rfl u i : Euc 2) =
        orderStatistic i (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2)) := by
      simpa [sphereOrderStatistic_def, orderStatistic_def, Function.comp_def] using
        (@orderStatistic_comp_of_monotone _ (sphereLexLinearOrder 2 le_rfl) m ℝ _
          (fun v ↦ sphericalTheta 2 le_rfl (v : Euc 2)) hmono i u).symm
    rw [h1, show (fun j ↦ sphericalTheta 2 le_rfl (u j : Euc 2)) =
        (fun t : ℝ ↦ 2 * Real.pi * t) ∘ Xθ by
          ext j; simp [Xθ, mul_div_cancel₀ _ Real.two_pi_pos.ne'],
      orderStatistic_comp_of_monotone (fun t ↦ 2 * Real.pi * t)
        (fun _ _ h ↦ mul_le_mul_of_nonneg_left h Real.two_pi_pos.le)]
  have hcoe (k : Fin (m + 1)) :
      ((sphericalTheta 2 le_rfl (circleWithEndpoints O u k : Euc 2) : ℝ) :
        AddCircle (2 * Real.pi)) =
        ((2 * Real.pi * partialSum Δ k : ℝ) : AddCircle (2 * Real.pi)) := by
    induction k using Fin.cases with
    | zero =>
      simp [circleWithEndpoints, sphereOrderStatisticWithEndpoints_def, hO, partialSum]
    | succ i =>
      have hsum := sum_Iic_tupleSpacings (0 : ℝ) 1 (fun j ↦ orderStatistic j Xθ) i.castSucc
      simp only [Fin.snoc_castSucc, sub_zero] at hsum
      have hfilter : (Finset.univ.filter fun l : Fin (m + 1) ↦ l.1 < i.succ.1) =
          Finset.Iic i.castSucc := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
          Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
      rw [show partialSum Δ i.succ = orderStatistic i Xθ by
        rw [partialSum, ← hsum, ← hfilter]]
      simp [circleWithEndpoints, sphereOrderStatisticWithEndpoints_def, hθ_os i]
  have hdiff : ((sphericalTheta 2 le_rfl (circleWithEndpoints O u b : Euc 2) -
        sphericalTheta 2 le_rfl (circleWithEndpoints O u a : Euc 2) : ℝ) :
      AddCircle (2 * Real.pi)) =
      ((2 * Real.pi * (partialSum Δ b - partialSum Δ a) : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_sub, hcoe b, hcoe a, ← AddCircle.coe_sub, mul_sub]
  simpa only [Function.Periodic.lift_coe] using congrArg Real.cos_periodic.lift hdiff

private lemma cos_partialSum_shift {m : ℕ} (y : Fin (m + 1) → ℝ)
    (hy : ∑ l : Fin (m + 1), y l = 1) (a b r : Fin (m + 1)) :
    Real.cos (2 * Real.pi * (partialSum y (b + r) - partialSum y (a + r))) =
      Real.cos (2 * Real.pi *
        (partialSum (fun l ↦ y (l + r)) b - partialSum (fun l ↦ y (l + r)) a)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hS_shift (k : Fin (m + 1)) :
      ((2 * Real.pi * partialSum (fun l ↦ y (l + r)) k : ℝ) : AddCircle (2 * Real.pi)) =
        ((2 * Real.pi * (partialSum y (k + r) - partialSum y r) : ℝ) :
          AddCircle (2 * Real.pi)) := by
    let s := (Finset.univ.filter fun l : Fin (m + 1) ↦ l.1 < k.1).image (· + r)
    have hs : partialSum (fun l ↦ y (l + r)) k = ∑ j ∈ s, y j := by
      dsimp only [partialSum, s]
      exact (Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h).symm
    by_cases hkr : k.1 + r.1 < m + 1
    · have hkr_val : (k + r).1 = k.1 + r.1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hkr]
      have him : s = Finset.univ.filter fun j : Fin (m + 1) ↦
          r.1 ≤ j.1 ∧ j.1 < (k + r).1 := by
        ext j
        simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hkr_val]
        refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨⟨j.1 - r.1, by omega⟩, by simp; omega, Fin.ext ?_⟩⟩
        · rintro ⟨l, hl, rfl⟩
          simp only [Fin.val_add, Nat.mod_eq_of_lt (by omega : l.1 + r.1 < m + 1)]; omega
        · simp only [Fin.val_add, Nat.mod_eq_of_lt (by omega : (j.1 - r.1) + r.1 < m + 1)]; omega
      have hsplit : (Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 < (k + r).1) =
          (Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 < r.1) ∪ s := by
        ext j; simp only [him, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          hkr_val]; omega
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 < r.1) s := by
        rw [him]; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hsum : partialSum (fun l ↦ y (l + r)) k = partialSum y (k + r) - partialSum y r := by
        rw [hs]; dsimp only [partialSum]; rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [hsum]
    · have hkr_ge : m + 1 ≤ k.1 + r.1 := not_lt.mp hkr
      have hkr_val : (k + r).1 = k.1 + r.1 - (m + 1) := by
        simp only [Fin.val_add]; rw [Nat.mod_eq_sub_mod hkr_ge, Nat.mod_eq_of_lt (by omega)]
      have him : s = (Finset.univ.filter fun j : Fin (m + 1) ↦ r.1 ≤ j.1) ∪
          (Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 < (k + r).1) := by
        ext j; simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, hkr_val]
        refine ⟨?_, fun hj ↦ ?_⟩
        · rintro ⟨l, hl, rfl⟩; simp only [Fin.val_add]
          by_cases hlr : l.1 + r.1 < m + 1
          · left; rw [Nat.mod_eq_of_lt hlr]; omega
          · right; rw [Nat.mod_eq_sub_mod (not_lt.mp hlr), Nat.mod_eq_of_lt (by omega)]; omega
        · rcases hj with hj1 | hj2
          · refine ⟨⟨j.1 - r.1, by omega⟩, by simp; omega, Fin.ext ?_⟩
            simp only [Fin.val_add, Nat.mod_eq_of_lt (by omega : (j.1 - r.1) + r.1 < m + 1)]; omega
          · refine ⟨⟨j.1 + (m + 1) - r.1, by omega⟩, by simp; omega, Fin.ext ?_⟩
            simp only [Fin.val_add]
            rw [show j.1 + (m + 1) - r.1 + r.1 = j.1 + (m + 1) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt j.2]
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (m + 1) ↦ r.1 ≤ j.1)
          (Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 < (k + r).1) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hfull : (∑ j : Fin (m + 1) with j.1 < r.1, y j) +
          (∑ j : Fin (m + 1) with r.1 ≤ j.1, y j) = ∑ j : Fin (m + 1), y j := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
        exact Finset.sum_congr (by ext j; simp; omega) fun _ _ ↦ rfl
      have hsum : partialSum (fun l ↦ y (l + r)) k = 1 + partialSum y (k + r) - partialSum y r := by
        rw [hs, him, Finset.sum_union hdisj]; dsimp only [partialSum]; linarith [hy, hfull]
      rw [hsum, show 2 * Real.pi * (1 + partialSum y (k + r) - partialSum y r) =
          2 * Real.pi * (partialSum y (k + r) - partialSum y r) + 2 * Real.pi by ring,
        AddCircle.coe_add_period]
  have hdiff : ((2 * Real.pi *
        (partialSum (fun l ↦ y (l + r)) b - partialSum (fun l ↦ y (l + r)) a) : ℝ) :
        AddCircle (2 * Real.pi)) =
      ((2 * Real.pi * (partialSum y (b + r) - partialSum y (a + r)) : ℝ) :
        AddCircle (2 * Real.pi)) := by
    rw [mul_sub, AddCircle.coe_sub, hS_shift b, hS_shift a, ← AddCircle.coe_sub]
    congr 1; ring
  exact (congrArg Real.cos_periodic.lift hdiff).symm

/-- **Circle (`d = 2`) deterministic-origin form of `prop:sfbm_increments` (product-space)**:
for `d = 2` and deterministic `O ∈ S¹` with `θ(O) = 0`, the ordered increments
`(X_{W_{k+1}} - X_{W_k})_{k=0}^m` (`W = sphereOrderStatisticWithEndpoints 2 le_rfl O u`) are
invariant under every cyclic shift `k ↦ k + r`. -/
theorem sfbm_circle_detOrigin_increments_shiftInvariant_prod {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {O : Sph 2} (hO : sphericalTheta 2 le_rfl (O : Euc 2) = 0)
    {X : Sph 2 → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM 2 H O X P)
    (m : ℕ) (r : Fin (m + 1)) :
    let Q := P.prod (Measure.pi fun _ : Fin m ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
    let W := fun q : Ω × (Fin m → Sph 2) ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O q.2
    let ξ : Fin (m + 1) → Ω × (Fin m → Sph 2) → ℝ :=
      fun k q ↦ X (W q ⟨k.1 + 1, by omega⟩) q.1 - X (W q k.castSucc) q.1
    Q.map (fun q k ↦ ξ (k + r) q) = Q.map (fun q k ↦ ξ k q) := by
  have := hX.isProbability
  let μ := uniformSphereMeasure (Euc 2)
  let ρ := Measure.pi fun _ : Fin m ↦ μ
  let Q := P.prod ρ
  let V : (Fin m → Sph 2) → Fin (m + 1) → Sph 2 := circleWithEndpoints O
  let Vr : (Fin m → Sph 2) → Fin (m + 1) → Sph 2 := fun u k ↦ V u (k + r)
  have hV_meas : Measurable V := measurable_circleWithEndpoints O m
  have hVr_meas : Measurable Vr :=
    Measurable.of_eval fun k ↦ (measurable_pi_apply (k + r)).comp hV_meas
  let Xθ : (Fin m → Sph 2) → Fin m → ℝ := fun u j ↦
    sphericalTheta 2 le_rfl (u j : Euc 2) / (2 * Real.pi)
  have hXθ_ind : iIndepFun (fun j (u : Fin m → Sph 2) ↦ Xθ u j) ρ :=
    (iIndepFun_pi (μ := fun _ : Fin m ↦ μ) fun _ ↦ aemeasurable_id).comp
      (fun _ u ↦ sphericalTheta 2 le_rfl (u : Euc 2) / (2 * Real.pi))
      (fun _ ↦ ((measurable_sphericalTheta 2 le_rfl).comp measurable_subtype_coe).div_const _)
  have hXθ_law (j : Fin m) : HasLaw (fun u : Fin m → Sph 2 ↦ Xθ u j) (uniformMeasure 0 1) ρ :=
    (HasLaw.mk (by fun_prop) map_uniformMeasure_div_two_pi).fun_comp
      (hasLaw_sphericalTheta_uniformSphere 2 le_rfl
        (measurePreserving_eval (fun _ : Fin m ↦ μ) j).hasLaw)
  have hG := hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure hXθ_ind hXθ_law
  let Δ : (Fin m → Sph 2) → Fin (m + 1) → ℝ := fun u ↦
    tupleSpacings 0 1 fun i ↦ orderStatistic i (Xθ u)
  have hΔ_meas : Measurable Δ :=
    (measurable_tupleSpacings 0 1).comp (Measurable.of_eval fun i ↦
      (measurable_orderStatistic i).comp (Measurable.of_eval fun j ↦
        (measurable_theta_eval 2 le_rfl j).div_const _))
  have hΔ_sum (u : Fin m → Sph 2) : ∑ l : Fin (m + 1), Δ u l = 1 := by
    have hsum := sum_Iic_tupleSpacings (0 : ℝ) 1 (fun i ↦ orderStatistic i (Xθ u)) (Fin.last m)
    rw [show Finset.Iic (Fin.last m) = Finset.univ by ext x; simp [Fin.le_last],
      Fin.snoc_last, sub_zero] at hsum
    exact hsum
  have hΔ_shift : ρ.map (fun u l ↦ Δ u (l + r)) = ρ.map Δ := by
    let e := EuclideanSpace.equiv (Fin (m + 1)) ℝ
    let sh : Euc (m + 1) → Euc (m + 1) := fun x ↦ WithLp.toLp 2 fun l ↦ x (Equiv.addRight r l)
    have hsh : Measurable sh := (MeasurableEquiv.toLp 2 _).measurable.comp
      (Measurable.of_eval fun l ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (Equiv.addRight r l)).continuous.measurable)
    have h1 : ρ.map Δ = (dirichletMeasure (fun _ : Fin (m + 1) ↦ (1 : ℝ))).map e := by
      have heq : Δ = e ∘ fun u ↦ e.symm (Δ u) := by ext u l; simp
      rw [heq, ← AEMeasurable.map_map_of_aemeasurable e.continuous.measurable.aemeasurable
        hG.aemeasurable, hG.map_eq]
    have h2 : ρ.map (fun u l ↦ Δ u (l + r)) =
        (dirichletMeasure (fun _ : Fin (m + 1) ↦ (1 : ℝ))).map (e ∘ sh) := by
      have heq : (fun u l ↦ Δ u (l + r)) = (e ∘ sh) ∘ fun u ↦ e.symm (Δ u) := by
        ext u l; simp [e, sh]
      rw [heq, ← AEMeasurable.map_map_of_aemeasurable
        (e.continuous.measurable.comp hsh).aemeasurable hG.aemeasurable, hG.map_eq]
    rw [h1, h2, ← Measure.map_map e.continuous.measurable hsh,
      map_perm_dirichletMeasure_ones (Equiv.addRight r)]
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  have hrew : (fun (q : Ω × (Fin m → Sph 2)) (k : Fin (m + 1)) ↦
        X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2
          ⟨(k + r).1 + 1, by have := (k + r).2; omega⟩) q.1 -
          X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 (k + r).castSucc) q.1) =
      fun q k ↦ X (Vr q.2 (k + 1)) q.1 - X (Vr q.2 k) q.1 := by
    ext q k; rw [circleWithEndpoints_succ, add_right_comm k r 1]; rfl
  have hrew0 : (fun (q : Ω × (Fin m → Sph 2)) (k : Fin (m + 1)) ↦
        X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 ⟨k.1 + 1, by omega⟩) q.1 -
          X (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 k.castSucc) q.1) =
      fun q k ↦ X (V q.2 (k + 1)) q.1 - X (V q.2 k) q.1 := by
    ext q k; rw [circleWithEndpoints_succ]; rfl
  change charFunDual (Q.map _) L = charFunDual (Q.map _) L
  rw [hrew, hrew0, charFunDual_map_prod_sub hX Vr hVr_meas L,
    charFunDual_map_prod_sub hX V hV_meas L]
  let Ψ : (Fin (m + 1) → ℝ) → ℂ := fun y ↦ sfbmCharFunVal H L fun a b ↦
    Real.arccos (Real.cos (2 * Real.pi * (partialSum y b - partialSum y a)))
  have hΨ_meas : Measurable Ψ := measurable_sfbmCharFunVal H L
    (d := fun (y : Fin (m + 1) → ℝ) a b ↦
      Real.arccos (Real.cos (2 * Real.pi * (partialSum y b - partialSum y a)))) fun a b ↦ by
    have hSm (c : Fin (m + 1)) : Measurable (fun y : Fin (m + 1) → ℝ ↦ partialSum y c) :=
      Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l
    exact Real.continuous_arccos.measurable.comp (Real.continuous_cos.measurable.comp
      (measurable_const.mul ((hSm b).sub (hSm a))))
  have hL_eq (u : Fin m → Sph 2) :
      sfbmCharFunVal H L (fun a b ↦ sphereDist (Vr u a) (Vr u b)) =
        Ψ (fun l ↦ Δ u (l + r)) := by
    dsimp only [Ψ]; congr 1; ext a b
    dsimp only [Vr]
    rw [circleWithEndpoints_geodesicDist hO u, cos_partialSum_shift (Δ u) (hΔ_sum u) a b r]
  have hR_eq (u : Fin m → Sph 2) :
      sfbmCharFunVal H L (fun a b ↦ sphereDist (V u a) (V u b)) = Ψ (Δ u) := by
    dsimp only [Ψ]; congr 1; ext a b
    exact circleWithEndpoints_geodesicDist hO u a b
  simp_rw [hL_eq, hR_eq]
  have hΔr_meas : Measurable (fun u (l : Fin (m + 1)) ↦ Δ u (l + r)) :=
    Measurable.of_eval fun l ↦ (measurable_pi_apply (l + r)).comp hΔ_meas
  rw [← integral_map hΔr_meas.aemeasurable hΨ_meas.aestronglyMeasurable (μ := ρ),
    ← integral_map hΔ_meas.aemeasurable hΨ_meas.aestronglyMeasurable (μ := ρ), hΔ_shift]

/-- **Circle (`d = 2`) deterministic-origin form of `prop:sfbm_increments` (factor-space)**:
if `X s ω = eval (Z ω) s` on `S¹` with `O ∈ S¹` (`θ(O) = 0`) and `U : Fin m → Ω → Sph 2` i.i.d.
uniform independent of `Z`, then `(X_{W_{k+1}} - X_{W_k})_{k=0}^m` is cyclic-shift invariant. -/
theorem sfbm_circle_detOrigin_increments_shiftInvariant {Ω 𝓦 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓦] {H : ℝ} {O : Sph 2}
    (hO : sphericalTheta 2 le_rfl (O : Euc 2) = 0)
    {P : Measure Ω} {Z : Ω → 𝓦} (hZ : Measurable Z)
    {eval : 𝓦 → Sph 2 → ℝ} (heval : Measurable (fun p : 𝓦 × Sph 2 ↦ eval p.1 p.2))
    (hX : IsSphericalFBM 2 H O (fun s ω ↦ eval (Z ω) s) P)
    {m : ℕ} {U : Fin m → Ω → Sph 2} (hU_ind : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) P)
    (hUZ : IndepFun (fun ω j ↦ U j ω) Z P) (r : Fin (m + 1)) :
    let W := fun ω ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O fun j ↦ U j ω
    let ξ : Fin (m + 1) → Ω → ℝ :=
      fun k ω ↦ eval (Z ω) (W ω ⟨k.1 + 1, by omega⟩) - eval (Z ω) (W ω k.castSucc)
    P.map (fun ω k ↦ ξ (k + r) ω) = P.map (fun ω k ↦ ξ k ω) := by
  have := hX.isProbability
  let PZ := P.map Z
  have heval_sfbm := isSphericalFBM_map hZ heval hX
  have hpair : HasLaw (fun ω ↦ (Z ω, fun j ↦ U j ω))
      (PZ.prod (Measure.pi fun _ : Fin m ↦ uniformSphereMeasure (Euc 2))) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hZ.aemeasurable)
      (hU_ind.hasLaw_pi hU_law)).mp hUZ.symm
  let V := circleWithEndpoints O (m := m)
  have hV_meas : Measurable V := measurable_circleWithEndpoints O m
  let G : 𝓦 × (Fin m → Sph 2) → Fin (m + 1) → ℝ := fun q k ↦
    eval q.1 (V q.2 (k + 1)) - eval q.1 (V q.2 k)
  let Gr : 𝓦 × (Fin m → Sph 2) → Fin (m + 1) → ℝ := fun q k ↦
    eval q.1 (V q.2 (k + r + 1)) - eval q.1 (V q.2 (k + r))
  have hG_meas : Measurable G := Measurable.of_eval fun k ↦
    (heval.comp (measurable_fst.prodMk
      ((measurable_pi_apply (k + 1)).comp (hV_meas.comp measurable_snd)))).sub
    (heval.comp (measurable_fst.prodMk
      ((measurable_pi_apply k).comp (hV_meas.comp measurable_snd))))
  have hGr_meas : Measurable Gr := Measurable.of_eval fun k ↦
    (heval.comp (measurable_fst.prodMk
      ((measurable_pi_apply (k + r + 1)).comp (hV_meas.comp measurable_snd)))).sub
    (heval.comp (measurable_fst.prodMk
      ((measurable_pi_apply (k + r)).comp (hV_meas.comp measurable_snd))))
  have hrew1 : (fun ω k ↦
        eval (Z ω) (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω)
          ⟨(k + r).1 + 1, by have := (k + r).2; omega⟩) -
        eval (Z ω) (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω)
          (k + r).castSucc)) = Gr ∘ fun ω ↦ (Z ω, fun j ↦ U j ω) := by
    ext ω k; rw [circleWithEndpoints_succ]; simp [Gr, V, circleWithEndpoints]
  have hrew2 : (fun ω k ↦
        eval (Z ω) (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω)
          ⟨k.1 + 1, by omega⟩) -
        eval (Z ω) (sphereOrderStatisticWithEndpoints 2 le_rfl O (fun j ↦ U j ω) k.castSucc)) =
      G ∘ fun ω ↦ (Z ω, fun j ↦ U j ω) := by
    ext ω k; rw [circleWithEndpoints_succ]; rfl
  have hrew3 : (fun (q : 𝓦 × (Fin m → Sph 2)) (k : Fin (m + 1)) ↦
        eval q.1 (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2
          ⟨(k + r).1 + 1, by have := (k + r).2; omega⟩) -
          eval q.1 (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 (k + r).castSucc)) = Gr := by
    ext q k; rw [circleWithEndpoints_succ]; simp [Gr, V, circleWithEndpoints]
  have hrew4 : (fun (q : 𝓦 × (Fin m → Sph 2)) (k : Fin (m + 1)) ↦
        eval q.1 (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 ⟨k.1 + 1, by omega⟩) -
          eval q.1 (sphereOrderStatisticWithEndpoints 2 le_rfl O q.2 k.castSucc)) = G := by
    ext q k; rw [circleWithEndpoints_succ]; rfl
  have hprod := sfbm_circle_detOrigin_increments_shiftInvariant_prod hO heval_sfbm m r
  dsimp only at hprod; rw [hrew3, hrew4] at hprod
  change P.map _ = P.map _
  rw [hrew1, hrew2, ← AEMeasurable.map_map_of_aemeasurable hGr_meas.aemeasurable hpair.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hG_meas.aemeasurable hpair.aemeasurable,
    hpair.map_eq, hprod]

/-- **Circle (`d = 2`) deterministic-origin form of `prop:sfbm_increments` (continuous-path)**:
for a continuous-path spherical fBM on `S¹` with `θ(O) = 0` independent of `U`, the ordered
increments are invariant under every cyclic shift `k ↦ k + r`. -/
theorem sfbm_circle_detOrigin_increments_shiftInvariant_of_continuous {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {H : ℝ} {O : Sph 2} (hO : sphericalTheta 2 le_rfl (O : Euc 2) = 0)
    {X : Sph 2 → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM 2 H O X P)
    (hX_cont : ∀ ω, Continuous (fun s ↦ X s ω))
    {m : ℕ} {U : Fin m → Ω → Sph 2} (hU_ind : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) P)
    (hUX : IndepFun (fun ω j ↦ U j ω) (fun ω s ↦ X s ω) P) (r : Fin (m + 1)) :
    let W := fun ω ↦ sphereOrderStatisticWithEndpoints 2 le_rfl O fun j ↦ U j ω
    let ξ : Fin (m + 1) → Ω → ℝ :=
      fun k ω ↦ X (W ω ⟨k.1 + 1, by omega⟩) ω - X (W ω k.castSucc) ω
    P.map (fun ω k ↦ ξ (k + r) ω) = P.map (fun ω k ↦ ξ k ω) := by
  let f : SFBMPathProxy Ω → Sph 2 → ℝ := fun w s ↦ X s w.val
  let mProxy : MeasurableSpace (SFBMPathProxy Ω) := MeasurableSpace.comap f MeasurableSpace.pi
  have hf_meas : @Measurable (SFBMPathProxy Ω) (Sph 2 → ℝ) mProxy MeasurableSpace.pi f :=
    Measurable.of_comap_le le_rfl
  have hmProxy_eq : MeasurableSpace.comap (SFBMPathProxy.mk : Ω → SFBMPathProxy Ω) mProxy =
      MeasurableSpace.comap (fun ω s ↦ X s ω) MeasurableSpace.pi :=
    MeasurableSpace.comap_comp
  have hZ : @Measurable Ω (SFBMPathProxy Ω) mΩ mProxy SFBMPathProxy.mk := by
    refine measurable_iff_comap_le.mpr ?_
    rw [hmProxy_eq]
    exact (measurable_pi_iff.mpr hX.measurable_eval).comap_le
  have heval : @Measurable (SFBMPathProxy Ω × Sph 2) ℝ
      (@Prod.instMeasurableSpace _ _ mProxy inferInstance) inferInstance
      (fun p : SFBMPathProxy Ω × Sph 2 ↦ f p.1 p.2) :=
    @measurable_uncurry_of_continuous (Sph 2) (SFBMPathProxy Ω) ℝ _ _ _ _ mProxy _ _ _ _
      (fun s w ↦ f w s) (fun s ↦ (measurable_pi_apply s).comp hf_meas) (fun w ↦ hX_cont w.val)
  have hUZ : @IndepFun Ω (Fin m → Sph 2) (SFBMPathProxy Ω) mΩ inferInstance mProxy
      (fun ω j ↦ U j ω) SFBMPathProxy.mk P := by
    rw [IndepFun_iff_Indep] at hUX ⊢
    rwa [hmProxy_eq]
  have hX' : IsSphericalFBM 2 H O (fun s ω ↦ f (SFBMPathProxy.mk ω) s) P := hX
  exact @sfbm_circle_detOrigin_increments_shiftInvariant Ω (SFBMPathProxy Ω) mΩ mProxy H O hO P
    SFBMPathProxy.mk hZ f heval hX' m U hU_ind hU_law hUZ r

end IncrementsShiftInvariance

/-! ### 3. Headline Theorem 2 (`thm:sfbm_sojourn_time`): occupation-area uniform law -/

section SojournTime

/-- **Spherical fBM persistence probability**: for `d ≥ 2` and any `IsSphericalFBM d H O X P`,
the probability that `X` is positive at `m` independent uniformly sampled sphere points equals
`1 / (m + 1)`. -/
theorem sfbm_persistence_prob {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    {H : ℝ} {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P)
    (m : ℕ) :
    (P.prod (Measure.pi fun _ : Fin m ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))).real
        {p | ∀ i : Fin m, 0 < X (p.2 i) p.1} =
      1 / ((m : ℝ) + 1) := by
  have := hX.isProbability
  have : Nontrivial (Euc d) := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]; omega)
  let μ := uniformSphereMeasure (Euc d)
  let ρm := Measure.pi fun _ : Fin m ↦ μ
  let ρ := Measure.pi fun _ : Fin (m + 1) ↦ μ
  let Q := P.prod ρ
  let A : Set (Ω × (Fin (m + 1) → Sph d)) :=
    {q | ∀ i : Fin m, 0 < X (q.2 i.succ) q.1 - X (q.2 0) q.1}
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋂ i : Fin m,
        {q : Ω × (Fin (m + 1) → Sph d) | 0 < X (q.2 i.succ) q.1 - X (q.2 0) q.1} by ext q; simp [A]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      ((hX.measurable_uncurry.comp
          (measurable_fst.prodMk ((measurable_pi_apply i.succ).comp measurable_snd))).sub
        (hX.measurable_uncurry.comp
          (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))))
  let e : Sph d × (Ω × (Fin m → Sph d)) ≃ᵐ Ω × (Fin (m + 1) → Sph d) :=
    ((MeasurableEquiv.prodAssoc (α := Sph d) (β := Ω) (γ := Fin m → Sph d)).symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _))).trans
      (MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Sph d) 0).symm))
  have he_mp : MeasurePreserving e (μ.prod (P.prod ρm)) Q := by
    refine (((MeasurePreserving.id P).prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm)).comp ?_
    exact (measurePreserving_prodAssoc P μ ρm).comp
      ((((Measure.measurePreserving_swap (μ := μ) (ν := P))).prod
        (MeasurePreserving.id ρm)).comp (measurePreserving_prodAssoc μ P ρm).symm)
  have hAm_eq : (P.prod ρm).real {p | ∀ i : Fin m, 0 < X (p.2 i) p.1} = Q.real A := by
    have hpre : e ⁻¹' A =
        {r : Sph d × (Ω × (Fin m → Sph d)) | ∀ i : Fin m, 0 < X (r.2.2 i) r.2.1 - X r.1 r.2.1} := by
      ext ⟨u₀, ω, u'⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, e, MeasurableEquiv.coe_trans,
        Function.comp_apply]; rfl
    have hA_eq : Q A = (μ.prod (P.prod ρm)) (e ⁻¹' A) := by
      rw [← Measure.map_apply he_mp.measurable hA_meas, he_mp.map_eq]
    rw [Measure.real, Measure.real, hA_eq, Measure.prod_apply (he_mp.measurable hA_meas), hpre]
    have hconst (u₀ : Sph d) :
        (P.prod ρm) (Prod.mk u₀ ⁻¹'
          {r : Sph d × (Ω × (Fin m → Sph d)) | ∀ i : Fin m, 0 < X (r.2.2 i) r.2.1 - X r.1 r.2.1}) =
          (P.prod ρm) {p | ∀ i : Fin m, 0 < X (p.2 i) p.1} := by
      have hreal := sfbm_persistence_eq_reanchor hX u₀ m
      simp only [Measure.real] at hreal
      exact ((ENNReal.toReal_eq_toReal_iff'
        (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal).symm
    simp_rw [hconst]; rw [lintegral_const, measure_univ, mul_one]
  rw [hAm_eq]
  let V : Ω × (Fin (m + 1) → Sph d) → Fin (m + 1) → Sph d := fun q ↦ sphereCyclicOrder d hd q.2
  let ξ : Fin (m + 1) → Ω × (Fin (m + 1) → Sph d) → ℝ :=
    fun k q ↦ X (V q (k + 1)) q.1 - X (V q k) q.1
  have hV_meas : Measurable V := (measurable_sphereCyclicOrder d hd).comp measurable_snd
  have hξ_meas (k : Fin (m + 1)) : Measurable (ξ k) :=
    (hX.measurable_uncurry.comp
      (measurable_fst.prodMk ((measurable_pi_apply (k + 1)).comp hV_meas))).sub
      (hX.measurable_uncurry.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp hV_meas)))
  have hξ_zero : ∀ᵐ q ∂Q, ∑ k : Fin (m + 1), ξ k q = 0 := by
    refine Filter.Eventually.of_forall fun q ↦ ?_
    simp only [ξ, Finset.sum_sub_distrib]
    have hs := Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) (fun k ↦ X (V q k) q.1)
    rw [show ∑ i : Fin (m + 1), X (V q (Equiv.addRight (1 : Fin (m + 1)) i)) q.1 =
        ∑ i : Fin (m + 1), X (V q (i + 1)) q.1 from rfl] at hs
    rw [hs, sub_self]
  have hξ_shift : ∀ r : Fin (m + 1), Q.map (fun q k ↦ ξ (k + r) q) = Q.map (fun q k ↦ ξ k q) :=
    sfbm_cyclicOrder_increments_shiftInvariant_prod d hd hX m
  have hwalk_eq (k : ℕ) (hk : k ≤ m) (q : Ω × (Fin (m + 1) → Sph d)) :
      walkBridgeSum ξ k q = X (V q ⟨k, by omega⟩) q.1 - X (V q 0) q.1 := by
    rw [walkBridgeSum_def]
    have hbij : (∑ i : Fin (m + 1) with i.1 < k, ξ i q) =
        ∑ r : Fin k, (X (V q ⟨r.1 + 1, by omega⟩) q.1 - X (V q ⟨r.1, by omega⟩) q.1) := by
      refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun r _ ↦ ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
        (fun i hi ↦ by
          have hik : i.1 < k := (Finset.mem_filter.mp hi).2
          have hi1 : i + 1 = (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) :=
            Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.1 + 1 < m + 1)])
          dsimp only [ξ]; congr 2; exact congrArg (V q) hi1)
    rw [hbij]; clear hbij
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ r : Fin n,
          (X (V q ⟨r.1 + 1, by omega⟩) q.1 - X (V q ⟨r.1, by omega⟩) q.1)) +
          (X (V q ⟨n + 1, by omega⟩) q.1 - X (V q ⟨n, by omega⟩) q.1) =
        X (V q ⟨n + 1, by omega⟩) q.1 - X (V q 0) q.1
      rw [ih (by omega)]; ring
  have hno_atoms : ∀ k : ℕ, 1 ≤ k → k ≤ (m + 1) - 1 →
      NullSingletonClass (Q.map (walkBridgeSum ξ k)) := by
    intro k hk1 hkm
    have hk_le : k ≤ m := by omega
    refine ⟨fun x ↦ ?_⟩
    have hws : Measurable (walkBridgeSum ξ k) := measurable_walkBridgeSum hξ_meas k
    rw [Measure.map_apply hws (measurableSet_singleton x)]
    have hset : walkBridgeSum ξ k ⁻¹' {x} =
        {q : Ω × (Fin (m + 1) → Sph d) | X (V q ⟨k, by omega⟩) q.1 - X (V q 0) q.1 = x} := by
      ext q; simp [hwalk_eq k hk_le q]
    have hset_meas : MeasurableSet
        {q : Ω × (Fin (m + 1) → Sph d) | X (V q ⟨k, by omega⟩) q.1 - X (V q 0) q.1 = x} := by
      rw [← hset]; exact hws (measurableSet_singleton x)
    rw [hset, Measure.prod_apply_symm hset_meas]
    have hae : ∀ᵐ u ∂ρ,
        P {ω | X (sphereCyclicOrder d hd u ⟨k, by omega⟩) ω -
          X (sphereCyclicOrder d hd u 0) ω = x} = 0 := by
      filter_upwards [ae_injective_theta_pi d hd (m + 1)] with u hinj
      have hu_inj : Function.Injective u := fun i j hij ↦ hinj (by simp [hij])
      let v₁ : Sph d := sphereCyclicOrder d hd u ⟨k, by omega⟩
      let v₀ : Sph d := sphereCyclicOrder d hd u 0
      have hv_ne : v₁ ≠ v₀ := by
        let k' : Fin m := ⟨k - 1, by omega⟩
        have hk_succ : (⟨k, by omega⟩ : Fin (m + 1)) = k'.succ := Fin.ext (by simp [k']; omega)
        simp only [v₁, v₀, hk_succ, sphereCyclicOrder_def, Fin.cons_succ, Fin.cons_zero]
        exact fun heq ↦ Fin.succ_ne_zero _ (hu_inj heq)
      have hvar_pos : 0 < sphereDist v₁ v₀ ^ (2 * H) :=
        Real.rpow_pos_of_pos (TauCeti.sphereDist_pos_iff.mpr hv_ne) (2 * H)
      let Y : Ω → ℝ := fun ω ↦ X v₁ ω - X v₀ ω
      have hY_gauss : HasGaussianLaw Y P := hX.isGaussian.hasGaussianLaw_fun_sub
      have hY_mean : ∫ ω, Y ω ∂P = 0 := by
        rw [integral_sub ((hX.memLp_two v₁).integrable one_le_two)
          ((hX.memLp_two v₀).integrable one_le_two), hX.centered v₁, hX.centered v₀, sub_self]
      have hY_var : Var[Y; P] = sphereDist v₁ v₀ ^ (2 * H) := by
        have hmem : MemLp Y 2 P := (hX.memLp_two v₁).sub (hX.memLp_two v₀)
        rw [variance_eq_sub hmem]
        change ∫ ω, Y ω ^ 2 ∂P - (∫ ω, Y ω ∂P) ^ 2 = _
        rw [hY_mean, zero_pow two_ne_zero, sub_zero]
        exact hX.increments_sq v₁ v₀
      have hY_law : P.map Y = gaussianReal 0 (Var[Y; P]).toNNReal := by
        have h := hY_gauss.map_eq_gaussianReal; rwa [hY_mean] at h
      have hns : NullSingletonClass (P.map Y) := by
        rw [hY_law]; exact nullSingletonClass_gaussianReal (by simp [hvar_pos, hY_var])
      have hY_meas : Measurable Y := (hX.measurable_eval v₁).sub (hX.measurable_eval v₀)
      change P (Y ⁻¹' {x}) = 0
      rw [← Measure.map_apply hY_meas (measurableSet_singleton x)]; exact hns.measure_singleton x
    exact lintegral_eq_zero_of_ae_eq_zero hae
  have hA_eq : A = {q | ∀ k ∈ Finset.Icc 1 m, 0 < walkBridgeSum ξ k q} := by
    ext q; simp only [A, Set.mem_ofPred_eq, Finset.mem_Icc]
    let g : Fin m → ℝ := fun j ↦
      relAngleModTwoPi (sphericalTheta d hd (q.2 0)) (sphericalTheta d hd (q.2 j.succ))
    let τ : Equiv.Perm (Fin m) := Tuple.sort g
    refine ⟨fun h k ⟨hk1, hkm⟩ ↦ ?_, fun h i ↦ ?_⟩
    · rw [hwalk_eq k hkm q, show (⟨k, by omega⟩ : Fin (m + 1)) = (⟨k - 1, by omega⟩ : Fin m).succ
        from Fin.ext (by simp; omega)]
      simpa only [V, sphereCyclicOrder_def, Fin.cons_zero, Fin.cons_succ, g, τ] using
        h (τ ⟨k - 1, by omega⟩)
    · obtain ⟨j, hj⟩ := τ.surjective i
      have h0 := h j.succ.1 ⟨Nat.succ_pos j.1, j.2⟩
      rw [hwalk_eq j.succ.1 j.2 q] at h0
      simpa only [V, sphereCyclicOrder_def, Fin.cons_zero, Fin.cons_succ, Fin.eta, g, τ, hj]
        using h0
  have hbridge := uniform_law_random_bridges_of_shiftInvariant (m := m + 1) (Nat.succ_pos m)
    hξ_meas hξ_zero hξ_shift hno_atoms
  rw [Nat.add_sub_cancel, ← hA_eq] at hbridge
  simpa [Nat.cast_add, Nat.cast_one] using hbridge

/-- **Theorem 2 (`thm:sfbm_sojourn_time`, normalized `uniformSphereMeasure`)**:
for all `d ≥ 2`, `H > 0`, and any `IsSphericalFBM d H O X P`, the normalized occupation area
`∫_{S^{d-1}} 1_{X_s > 0} d(uniformSphereMeasure)` is uniformly distributed on `(0, 1)`. -/
theorem sfbm_sojourn_time_uniform {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    {H : ℝ} {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P) :
    HasLaw (occupationTime (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) X (Set.Ioi 0))
      (uniformMeasure 0 1) P := by
  have := hX.isProbability
  have : Nontrivial (Euc d) := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]; omega)
  let μ := uniformSphereMeasure (Euc d)
  refine eq_uniformMeasure_zero_one_of_moments
    (measurable_occupationTime hX.measurable_uncurry measurableSet_Ioi).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦
      ⟨occupationTime_nonneg μ X (Set.Ioi 0) ω,
        by simpa [probReal_univ] using
          occupationTime_le_measureReal_univ (α := μ) X (S := Set.Ioi 0) ω⟩)
    fun m ↦ ?_
  rw [sampling_indicator_moment_prod (NeZero.ne μ) hX.measurable_uncurry measurableSet_Ioi m,
    probReal_univ, one_pow, one_mul, measure_univ, inv_one, one_smul]
  exact sfbm_persistence_prob d hd hX m

/-- Total unnormalized surface area
`((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real Set.univ`
of the unit sphere $\mathbb{S}^{d-1}$, equal to $2 \pi^{d/2} / \Gamma(d/2)$. -/
theorem toSphere_real_univ_eq (d : ℕ) :
    (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real Set.univ) =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal]
  positivity

/-- **Theorem 2 (`thm:sfbm_sojourn_time`, unnormalized surface measure `toSphere`)**:
for all `d ≥ 2`, `H > 0`, and any `IsSphericalFBM d H O X P`, the normalized occupation area
`σ(S^{d-1})⁻¹ * ∫_{S^{d-1}} 1_{X_s > 0} dσ` with respect to `σ = volume.toSphere`
is uniformly distributed on `(0, 1)`. -/
theorem sfbm_sojourn_time_toSphere_uniform {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    {H : ℝ} {O : Sph d} {X : Sph d → Ω → ℝ} {P : Measure Ω} (hX : IsSphericalFBM d H O X P) :
    HasLaw (fun ω ↦
        (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real Set.univ)⁻¹ *
          occupationTime ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) X (Set.Ioi 0) ω)
      (uniformMeasure 0 1) P := by
  have : Nontrivial (Euc d) := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]; omega)
  let σ : Measure (Sph d) := (volume : Measure (Euc d)).toSphere
  have hσ_pos : 0 < 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    have : (0 : ℝ) < (d : ℝ) / 2 := by positivity
    positivity
  have hσ_univ : σ Set.univ =
      ENNReal.ofReal (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) := by
    rw [TauCeti.toSphere_volume_apply_univ (E := Euc d), finrank_euclideanSpace_fin]
  have hσ_ne0 : σ Set.univ ≠ 0 := by rw [hσ_univ]; exact (ENNReal.ofReal_pos.mpr hσ_pos).ne'
  have hσ_ne_top : σ Set.univ ≠ ∞ := by rw [hσ_univ]; exact ENNReal.ofReal_ne_top
  have hσ_eq : σ = σ Set.univ • uniformSphereMeasure (Euc d) := by
    rw [uniformSphereMeasure_def, smul_smul, ENNReal.mul_inv_cancel hσ_ne0 hσ_ne_top, one_smul]
  have hoc : (fun ω ↦ (σ.real Set.univ)⁻¹ * occupationTime σ X (Set.Ioi 0) ω) =
      occupationTime (uniformSphereMeasure (Euc d)) X (Set.Ioi 0) := by
    ext ω; rw [occupationTime_def, occupationTime_def, Measure.real]
    conv_lhs => arg 2; rw [hσ_eq]
    rw [integral_smul_measure, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (ENNReal.toReal_pos hσ_ne0 hσ_ne_top).ne', one_mul]
  rw [hoc]; exact sfbm_sojourn_time_uniform d hd hX

end SojournTime

/-! ### 4. Intended-domain non-vacuity witnesses -/

section Witnesses

/-- Explicit pathwise-continuous `d = 2, H = 1/2` spherical Brownian motion witness
`circleWienerProcess` on `stdWienerInfinitePi`. -/
theorem isSphericalFBM_circleWienerProcess :
    IsSphericalFBM 2 (1 / 2) circleOrigin circleWienerProcess stdWienerInfinitePi := by
  refine ⟨inferInstance, measurable_uncurry_circleWienerProcess,
    isGaussianProcess_circleWienerProcess, Filter.Eventually.of_forall circleWienerProcess_origin,
    integral_circleWienerProcess, fun s t ↦ ?_⟩
  rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  exact integral_sq_sub_circleWienerProcess s t

/-- Uniform occupation-area law instantiated on the pathwise-continuous circle Brownian motion
`circleWienerProcess`. -/
theorem circleWienerProcess_sojourn_time_uniform :
    HasLaw (occupationTime (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
        circleWienerProcess (Set.Ioi 0))
      (uniformMeasure 0 1) stdWienerInfinitePi :=
  sfbm_sojourn_time_uniform 2 le_rfl isSphericalFBM_circleWienerProcess

/-- General existence witness: for every `d ≥ 2`, `H ∈ (0, 1/2]`, and `O ∈ S^{d-1}`, there exists
a jointly measurable spherical fractional Brownian motion `IsSphericalFBM d H O X P`. -/
theorem exists_isSphericalFBM (d : ℕ) (hd : 2 ≤ d) {H : ℝ} (hH : H ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (O : Sph d) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (X : Sph d → Ω → ℝ),
      @IsSphericalFBM Ω mΩ d H O X P := by
  obtain ⟨X, hX_joint, -, hX_gauss, hX_mean, hX_O, hX_inc⟩ :=
    exists_jointlyMeasurable_sphericalFBM d hd hH.1 hH.2 O
  exact ⟨Sph d → ℝ, inferInstance,
    gaussianProcessLaw (0 : Sph d → ℝ) (sphericalFBMKernel d H O)
      (isCovarianceKernel_sphericalFBMKernel d H hd hH.1 hH.2 O),
    X, ⟨inferInstance, hX_joint, hX_gauss, hX_O, hX_mean, hX_inc⟩⟩

end Witnesses

end Papers.arxiv_2406_09886
