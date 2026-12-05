module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong T. M. Chu, Meixia Lin, Kim-Chuan Toh,
   "Wasserstein distributionally robust optimization and its tractable regularization
   formulations", arXiv:2402.03942, https://arxiv.org/abs/2402.03942. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03942.Defs
public import PaperLib.Optimization.WassersteinDRO.DualNorm

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Extended Norms, Dual Norms, and Regression and Classification Cost Functions

This module formalizes the extended-valued seminorm framework, finite-dimensional coordinate dual
norms, and concrete joint, feature-only, binary-label, and coordinate-subset cost constructions
from *Wasserstein distributionally robust optimization and its tractable regularization
formulations* by Hong T. M. Chu, Meixia Lin, and Kim-Chuan Toh (`arXiv:2402.03942`), in Lean with
standard axioms.

1. **Absolutely homogeneous and proper extended functions**: `IsAbsHomogeneous`,
   `IsProperExtended`, zero-value and sign invariance, cone closure of the zero set, cost-function
   induced by differences, non-proper benchmark examples (the identically zero function and the
   extended indicator of `{0}`), and Wasserstein-ball collapse for discrete `{0}`-indicator costs.
2. **Dual norms on finite-dimensional coordinate spaces**: `dualNorm` defined as the operator norm
   of `Optimization.coordDotFunctional`, Cauchy–Schwarz inequality, nondegeneracy, unit-sphere
   attainment `exists_unit_norm_dotProduct_eq_dualNorm`, and the unit-sphere `sSup` identity.
3. **Finite-dimensional regression and binary classification costs**:
   - joint feature-label norm cost (`jointExtendedNorm`, `jointNormCost`),
   - feature-only norm cost (`featureOnlyNorm`, `featureOnlyCost`) and binary-label feature cost
     (`BinaryLabel`, `binaryFeatureCost`),
   - coordinate-subset norm cost (`subsetFeatureNorm`, `subsetFeatureCost`).

Range-quotient and infinite-dimensional `L²[0, 1]` feature costs are formalized in
`Papers.arxiv_2402_03942.FeatureCosts`.

## Main declarations

- `Papers.arxiv_2402_03942.IsAbsHomogeneous`,
  `Papers.arxiv_2402_03942.IsProperExtended`,
  `Papers.arxiv_2402_03942.isCostFunction_sub_of_isAbsHomogeneous`,
  `Papers.arxiv_2402_03942.wassersteinBall_eq_singleton_of_discrete`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_eq_integral_of_discrete`.
- `Papers.arxiv_2402_03942.dualNorm`,
  `Papers.arxiv_2402_03942.abs_dotProduct_le_dualNorm_mul_norm`,
  `Papers.arxiv_2402_03942.dualNorm_eq_zero_iff`,
  `Papers.arxiv_2402_03942.exists_unit_norm_dotProduct_eq_dualNorm`,
  `Papers.arxiv_2402_03942.sSup_abs_dotProduct_sphere`,
  `Papers.arxiv_2402_03942.coordExtendedNorm`,
  `Papers.arxiv_2402_03942.sSup_coordExtendedNorm_eq`.
- `Papers.arxiv_2402_03942.prodCoordEquiv`,
  `Papers.arxiv_2402_03942.dotProduct_snoc_snoc`,
  `Papers.arxiv_2402_03942.dotProduct_snoc_neg_one`,
  `Papers.arxiv_2402_03942.jointExtendedNorm`, `Papers.arxiv_2402_03942.jointNormCost`,
  `Papers.arxiv_2402_03942.sSup_jointExtendedNorm_eq`.
- `Papers.arxiv_2402_03942.featureOnlyNorm`, `Papers.arxiv_2402_03942.featureOnlyCost`,
  `Papers.arxiv_2402_03942.sSup_featureOnlyNorm_eq`,
  `Papers.arxiv_2402_03942.binaryLabelSet`, `Papers.arxiv_2402_03942.BinaryLabel`,
  `Papers.arxiv_2402_03942.binaryFeatureCost`.
- `Papers.arxiv_2402_03942.subsetFeatureNorm`, `Papers.arxiv_2402_03942.subsetFeatureCost`,
  `Papers.arxiv_2402_03942.sSup_subsetFeatureNorm_eq`.

## Source correspondence

- Section 1 (Notations, line 237): `dualNorm`, `exists_unit_norm_dotProduct_eq_dualNorm`.
- Section 3, Example 3.2 (line 744): dual-norm vector `α_β` via
  `exists_unit_norm_dotProduct_eq_dualNorm`.
- Section 4, Definition 4.1 & remarks (`\label{def:abs-homo}`, lines 876–886): `IsAbsHomogeneous`,
  `IsProperExtended`, `IsAbsHomogeneous.map_zero`, `IsAbsHomogeneous.smul_mem_zeroSet`,
  `isAbsHomogeneous_const_zero`, `not_isProperExtended_const_zero`,
  `isAbsHomogeneous_setIndicator_singleton_zero`,
  `not_isProperExtended_setIndicator_singleton_zero`.
- Section 4, Example 4.1(i)–(iii) & Appendix B.3 (`\label{ex:linear_regression}`, lines
  1055–1070, 1874–1907): `jointExtendedNorm`, `jointNormCost`,
  `featureOnlyNorm`, `featureOnlyCost`, `subsetFeatureNorm`, `subsetFeatureCost`, and their
  dual-norm identities.
- Section 4, Examples 4.3, 4.5, 4.6 & Section 5, Examples 5.1–5.3: `BinaryLabel`,
  `binaryFeatureCost`, and coordinate dual-norm identities.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_03942

/-! ### 1. Absolutely homogeneous and proper extended functions -/

section AbsHomogeneous

variable {Z : Type*}

/-- An extended nonnegative function `ϒ : Z → ℝ≥0∞` on a real vector space is **absolutely
homogeneous** if `ϒ (t • z) = ENNReal.ofReal |t| * ϒ z` for all `t : ℝ` and `z : Z` (under the
convention `0 * ∞ = 0`). -/
def IsAbsHomogeneous [AddCommGroup Z] [Module ℝ Z] (ϒ : Z → ℝ≥0∞) : Prop :=
  ∀ (t : ℝ) (z : Z), ϒ (t • z) = ENNReal.ofReal |t| * ϒ z

/-- Definitional equation for `IsAbsHomogeneous`. -/
theorem isAbsHomogeneous_def [AddCommGroup Z] [Module ℝ Z] (ϒ : Z → ℝ≥0∞) :
    IsAbsHomogeneous ϒ = ∀ (t : ℝ) (z : Z), ϒ (t • z) = ENNReal.ofReal |t| * ϒ z := rfl

/-- Characterization of `IsAbsHomogeneous`. -/
@[simp, grind =]
theorem isAbsHomogeneous_iff [AddCommGroup Z] [Module ℝ Z] {ϒ : Z → ℝ≥0∞} :
    IsAbsHomogeneous ϒ ↔ ∀ (t : ℝ) (z : Z), ϒ (t • z) = ENNReal.ofReal |t| * ϒ z := Iff.rfl

/-- Applying absolute homogeneity to a scalar and vector. -/
theorem IsAbsHomogeneous.apply [AddCommGroup Z] [Module ℝ Z] {ϒ : Z → ℝ≥0∞}
    (h : IsAbsHomogeneous ϒ) (t : ℝ) (z : Z) : ϒ (t • z) = ENNReal.ofReal |t| * ϒ z := h t z

/-- Every absolutely homogeneous function maps `0` to `0` (using `0 * ⊤ = 0` in `ℝ≥0∞`). -/
theorem IsAbsHomogeneous.map_zero [AddCommGroup Z] [Module ℝ Z] {ϒ : Z → ℝ≥0∞}
    (h : IsAbsHomogeneous ϒ) : ϒ 0 = 0 := by
  simpa using h 0 0

/-- Every absolutely homogeneous function is even: `ϒ (-z) = ϒ z`. -/
theorem IsAbsHomogeneous.map_neg [AddCommGroup Z] [Module ℝ Z] {ϒ : Z → ℝ≥0∞}
    (h : IsAbsHomogeneous ϒ) (z : Z) : ϒ (-z) = ϒ z := by
  simpa using h (-1) z

/-- The zero set `{z : Z | ϒ z = 0}` of an absolutely homogeneous function is closed under scalar
multiplication. -/
theorem IsAbsHomogeneous.smul_mem_zeroSet [AddCommGroup Z] [Module ℝ Z] {ϒ : Z → ℝ≥0∞}
    (h : IsAbsHomogeneous ϒ) (t : ℝ) {z : Z} (hz : z ∈ {w : Z | ϒ w = 0}) :
    t • z ∈ {w : Z | ϒ w = 0} := by
  have hz0 : ϒ z = 0 := hz
  simp [h.apply t z, hz0]

/-- Scaling any point `z` with `0 < ϒ z < ⊤` by `(ϒ z).toReal⁻¹` produces a point of value `1`. -/
theorem IsAbsHomogeneous.smul_inv_toReal_eq_one [AddCommGroup Z] [Module ℝ Z] {ϒ : Z → ℝ≥0∞}
    (h : IsAbsHomogeneous ϒ) {z : Z} (h0 : ϒ z ≠ 0) (htop : ϒ z ≠ ⊤) :
    ϒ ((ϒ z).toReal⁻¹ • z) = 1 := by
  have hpos : 0 < (ϒ z).toReal := ENNReal.toReal_pos h0 htop
  rw [h.apply _ z, abs_of_pos (inv_pos.2 hpos), ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_toReal htop, ENNReal.inv_mul_cancel h0 htop]

/-- Difference cost `(z', z) ↦ ϒ (z' - z)` induced by a measurable absolutely homogeneous function
is a cost function in the sense of `IsCostFunction`. -/
theorem isCostFunction_sub_of_isAbsHomogeneous [AddCommGroup Z] [Module ℝ Z] [MeasurableSpace Z]
    {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ) (hmeas : Measurable fun p : Z × Z ↦ ϒ (p.1 - p.2)) :
    IsCostFunction (fun z' z ↦ ϒ (z' - z)) :=
  ⟨hmeas, fun z ↦ by simp [hϒ.map_zero]⟩

/-- An extended nonnegative function `ϒ : Z → ℝ≥0∞` is **proper** if there exists `z₀ : Z` with
`ϒ z₀ = 1`. -/
def IsProperExtended (ϒ : Z → ℝ≥0∞) : Prop := ∃ z₀ : Z, ϒ z₀ = 1

/-- Definitional equation for `IsProperExtended`. -/
theorem isProperExtended_def (ϒ : Z → ℝ≥0∞) : IsProperExtended ϒ = ∃ z₀ : Z, ϒ z₀ = 1 := rfl

/-- Characterization of `IsProperExtended`. -/
@[simp, grind =]
theorem isProperExtended_iff {ϒ : Z → ℝ≥0∞} : IsProperExtended ϒ ↔ ∃ z₀ : Z, ϒ z₀ = 1 := Iff.rfl

/-- An absolutely homogeneous function is proper if and only if it takes at least one value
strictly between `0` and `⊤`. -/
theorem IsAbsHomogeneous.isProperExtended_iff_exists_ne_zero_ne_top [AddCommGroup Z] [Module ℝ Z]
    {ϒ : Z → ℝ≥0∞} (h : IsAbsHomogeneous ϒ) :
    IsProperExtended ϒ ↔ ∃ z : Z, ϒ z ≠ 0 ∧ ϒ z ≠ ⊤ := by
  refine ⟨fun ⟨z₀, hz₀⟩ ↦ ⟨z₀, by simp [hz₀]⟩, fun ⟨z, h0, htop⟩ ↦ ?_⟩
  exact ⟨(ϒ z).toReal⁻¹ • z, h.smul_inv_toReal_eq_one h0 htop⟩

/-- Benchmark non-proper example: the identically zero function is absolutely homogeneous. -/
theorem isAbsHomogeneous_const_zero (Z : Type*) [AddCommGroup Z] [Module ℝ Z] :
    IsAbsHomogeneous (fun _ : Z ↦ (0 : ℝ≥0∞)) := by
  intro t z; simp

/-- Benchmark non-proper example: the identically zero function is not proper. -/
theorem not_isProperExtended_const_zero (Z : Type*) :
    ¬ IsProperExtended (fun _ : Z ↦ (0 : ℝ≥0∞)) := by
  rintro ⟨z₀, hz₀⟩; simp at hz₀

/-- Benchmark non-proper example: the extended indicator `setIndicator {0}` is absolutely
homogeneous. -/
theorem isAbsHomogeneous_setIndicator_singleton_zero (Z : Type*) [AddCommGroup Z] [Module ℝ Z] :
    IsAbsHomogeneous (setIndicator {(0 : Z)}) := by
  intro t z
  by_cases ht : t = 0
  · simp [ht]
  · by_cases hz : z = 0
    · simp [hz]
    · have htz : t • z ≠ 0 := by
        intro h
        rcases smul_eq_zero.1 h with rfl | rfl
        · exact ht rfl
        · exact hz rfl
      have hpos : ENNReal.ofReal |t| ≠ 0 := (ENNReal.ofReal_pos.2 (abs_pos.2 ht)).ne'
      simp [htz, hz, ENNReal.mul_top hpos]

/-- Benchmark non-proper example: the extended indicator `setIndicator {0}` is not proper. -/
theorem not_isProperExtended_setIndicator_singleton_zero (Z : Type*) [Zero Z] :
    ¬ IsProperExtended (setIndicator {(0 : Z)}) := by
  rintro ⟨z₀, hz₀⟩
  by_cases hz : z₀ = 0 <;> simp [hz] at hz₀

/-- The discrete `{0}`-indicator difference `(z', z) ↦ setIndicator {0} (z' - z)` is a cost
function whenever subtraction is jointly measurable. -/
theorem isCostFunction_setIndicator_sub {Z : Type*} [AddGroup Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (hsub : Measurable fun p : Z × Z ↦ p.1 - p.2) :
    IsCostFunction (fun z' z : Z ↦ setIndicator {(0 : Z)} (z' - z)) :=
  ⟨(measurable_setIndicator (measurableSet_singleton 0)).comp hsub, fun z ↦ by simp⟩

/-- **Wasserstein-ball collapse for discrete `{0}`-indicator costs**: if `d` is a cost function
that evaluates to `⊤` off the diagonal, then any distribution within finite `W_{d,r}`-distance of
`P₀` (`1 ≤ r`) coincides with `P₀`. -/
theorem wassersteinBall_eq_singleton_of_discrete {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) (hd_top : ∀ z' z, z' ≠ z → d z' z = ⊤)
    {r : ℝ} (hr : 1 ≤ r) (P₀ : ProbabilityMeasure Z) (δ : ℝ) :
    wassersteinBall d r P₀.toMeasure δ = {P₀} := by
  ext P
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hlt_cost : TauCeti.transportCost (fun p : Z × Z ↦ d p.1 p.2 ^ r)
        P.toMeasure P₀.toMeasure < ⊤ := by
      rw [← wassersteinDiscrepancy_rpow_eq_transportCost d hr0]
      exact ENNReal.rpow_lt_top_of_nonneg hr0.le
        (lt_of_le_of_lt hP ENNReal.ofReal_lt_top).ne
    obtain ⟨π, hπ, hcost_lt⟩ := TauCeti.transportCost_lt_iff.1 hlt_cost
    have hae_fin : ∀ᵐ p ∂π, d p.1 p.2 ^ r < ⊤ :=
      ae_lt_top (hd.measurable.pow_const r) hcost_lt.ne
    have hae_eq : ∀ᵐ p ∂π, p.1 = p.2 := hae_fin.mono fun p hp ↦ by
      by_contra hne
      rw [hd_top p.1 p.2 hne, ENNReal.top_rpow_of_pos hr0] at hp
      exact lt_irrefl ⊤ hp
    refine ProbabilityMeasure.toMeasure_injective (Measure.ext fun A hA ↦ ?_)
    have hfst : P.toMeasure A = π (A ×ˢ Set.univ) := (hπ.measure_prod_univ hA).symm
    have hsnd : P₀.toMeasure A = π (Set.univ ×ˢ A) := (hπ.measure_univ_prod hA).symm
    rw [hfst, hsnd, ← setLIntegral_one, ← setLIntegral_one,
      ← lintegral_indicator (hA.prod .univ), ← lintegral_indicator (MeasurableSet.univ.prod hA)]
    refine lintegral_congr_ae (hae_eq.mono fun p hp ↦ ?_)
    by_cases hpA : p.1 ∈ A
    · have hp2A : p.2 ∈ A := hp ▸ hpA
      simp [hpA, hp2A]
    · have hp2A : p.2 ∉ A := hp ▸ hpA
      simp [hpA, hp2A]
  · rw [Set.mem_singleton_iff.1 hP]
    exact self_mem_wassersteinBall hd hr P₀ δ

/-- For a discrete `{0}`-indicator cost, `wdroWorstCaseReal` collapses to the expectation under
`P₀` for every `1 ≤ r` and `δ : ℝ`. -/
theorem wdroWorstCaseReal_eq_integral_of_discrete {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) (hd_top : ∀ z' z, z' ≠ z → d z' z = ⊤)
    {r : ℝ} (hr : 1 ≤ r) (P₀ : ProbabilityMeasure Z) (δ : ℝ) (ℓ : Z → ℝ) :
    wdroWorstCaseReal d r P₀.toMeasure δ ℓ = ∫ z, ℓ z ∂P₀.toMeasure := by
  rw [wdroWorstCaseReal_def, wassersteinBall_eq_singleton_of_discrete hd hd_top hr P₀ δ,
    Set.image_singleton, csSup_singleton]

/-- For a discrete `{0}`-indicator cost, `wdroWorstCase` collapses to `erealExpect P₀.toMeasure ℓ`
for every `1 ≤ r` and `δ : ℝ`. -/
theorem wdroWorstCase_eq_erealExpect_of_discrete {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) (hd_top : ∀ z' z, z' ≠ z → d z' z = ⊤)
    {r : ℝ} (hr : 1 ≤ r) (P₀ : ProbabilityMeasure Z) (δ : ℝ) (ℓ : Z → ℝ) :
    wdroWorstCase d r P₀.toMeasure δ ℓ = erealExpect P₀.toMeasure ℓ := by
  rw [wdroWorstCase_def, wassersteinBall_eq_singleton_of_discrete hd hd_top hr P₀ δ]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun P hP ↦ ?_
    rw [Set.mem_singleton_iff.1 hP]
  · exact le_iSup₂ (f := fun P _ ↦ erealExpect P.toMeasure ℓ) P₀ (Set.mem_singleton P₀)

end AbsHomogeneous

/-! ### 2. Arbitrary norms on finite-dimensional coordinate spaces and dual norms -/

section DualNormSection

variable {d E : Type*} [Fintype d] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dual norm `‖β‖_{ℝ^d, *} = sup_{‖e.symm x‖ = 1} ⟨β, x⟩` associated to a linear coordinate
identification `e : E ≃ₗ[ℝ] (d → ℝ)` on a finite-dimensional normed space `E`, defined as the
operator norm of `Optimization.coordDotFunctional e β`. -/
def dualNorm (e : E ≃ₗ[ℝ] (d → ℝ)) (β : d → ℝ) : ℝ :=
  ‖Optimization.coordDotFunctional e β‖

/-- Definitional equation for `dualNorm`. -/
theorem dualNorm_def (e : E ≃ₗ[ℝ] (d → ℝ)) (β : d → ℝ) :
    dualNorm e β = ‖Optimization.coordDotFunctional e β‖ := rfl

/-- The dual norm is nonnegative. -/
theorem dualNorm_nonneg (e : E ≃ₗ[ℝ] (d → ℝ)) (β : d → ℝ) : 0 ≤ dualNorm e β :=
  norm_nonneg _

/-- Dual-norm Cauchy–Schwarz inequality for `v : E`. -/
theorem abs_dotProduct_le_dualNorm_mul_norm (e : E ≃ₗ[ℝ] (d → ℝ)) (β : d → ℝ) (v : E) :
    |dotProduct β (e v)| ≤ dualNorm e β * ‖v‖ := by
  simpa [Real.norm_eq_abs, Optimization.coordDotFunctional_apply, dualNorm_def] using
    (Optimization.coordDotFunctional e β).le_opNorm v

/-- Dual-norm Cauchy–Schwarz inequality in coordinate form `x : d → ℝ`. -/
theorem abs_dotProduct_le_dualNorm_mul_norm_symm (e : E ≃ₗ[ℝ] (d → ℝ)) (β x : d → ℝ) :
    |dotProduct β x| ≤ dualNorm e β * ‖e.symm x‖ := by
  simpa using abs_dotProduct_le_dualNorm_mul_norm e β (e.symm x)

/-- The dual norm vanishes if and only if the vector is zero. -/
theorem dualNorm_eq_zero_iff (e : E ≃ₗ[ℝ] (d → ℝ)) (β : d → ℝ) : dualNorm e β = 0 ↔ β = 0 := by
  classical
  rw [dualNorm_def, norm_eq_zero]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · have h0 := DFunLike.congr_fun h (e.symm (Pi.single i 1))
    simpa [Optimization.coordDotFunctional_apply] using h0
  · ext v
    simp [h, Optimization.coordDotFunctional_apply]

/-- The dual norm is strictly positive if and only if the vector is nonzero. -/
theorem dualNorm_pos_iff (e : E ≃ₗ[ℝ] (d → ℝ)) (β : d → ℝ) : 0 < dualNorm e β ↔ β ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (dualNorm_nonneg e β)]
  exact not_congr (dualNorm_eq_zero_iff e β)

/-- **Attainment of the dual norm on the unit sphere**: when `Nonempty d`, there exists a unit-norm
vector `α : d → ℝ` (`‖e.symm α‖ = 1`) satisfying `dotProduct α β = dualNorm e β`. -/
theorem exists_unit_norm_dotProduct_eq_dualNorm [Nonempty d] (e : E ≃ₗ[ℝ] (d → ℝ))
    (β : d → ℝ) :
    ∃ α : d → ℝ, ‖e.symm α‖ = 1 ∧ dotProduct α β = dualNorm e β := by
  classical
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : ProperSpace E := ProperSpace.of_locallyCompactSpace ℝ
  have hne_E : Nontrivial E := by
    obtain ⟨i₀⟩ := ‹Nonempty d›
    refine ⟨⟨e.symm (Pi.single i₀ 1), 0, fun h ↦ ?_⟩⟩
    have h1 := congrFun (congrArg e h) i₀
    simp at h1
  have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  let f := Optimization.coordDotFunctional e β
  have hcont : Continuous (fun v : E ↦ |f v|) := continuous_abs.comp f.continuous
  obtain ⟨v, hv_sph, hv_max⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hsphere_ne
    hcont.continuousOn
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv_sph
  have hval : |f v| = ‖f‖ := by
    refine le_antisymm ?_ ?_
    · simpa [Real.norm_eq_abs, hv_norm] using f.le_opNorm v
    · refine f.opNorm_le_bound (abs_nonneg _) fun w ↦ ?_
      by_cases hw : w = 0
      · simp [hw]
      · have hw_sph : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
        have hle := hv_max hw_sph
        change |f (‖w‖⁻¹ • w)| ≤ |f v| at hle
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hw))] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (norm_nonneg w)
        rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_mul, mul_comm ‖w‖ |f v|]
          at hmul
  rcases le_total 0 (f v) with hfv | hfv
  · refine ⟨e v, by simpa using hv_norm, ?_⟩
    rw [dotProduct_comm]
    change f v = ‖f‖
    rwa [← abs_of_nonneg hfv]
  · refine ⟨e (-v), by simpa using hv_norm, ?_⟩
    rw [dotProduct_comm]
    change f (-v) = ‖f‖
    rw [map_neg, ← abs_of_nonpos hfv]
    exact hval

/-- Unit-sphere supremum representation of `dualNorm e β` when `Nonempty d`. -/
theorem sSup_abs_dotProduct_sphere [Nonempty d] (e : E ≃ₗ[ℝ] (d → ℝ)) (β : d → ℝ) :
    sSup ((fun x : d → ℝ ↦ |dotProduct β x|) '' {x : d → ℝ | ‖e.symm x‖ = 1}) =
      dualNorm e β := by
  let S : Set ℝ := (fun x : d → ℝ ↦ |dotProduct β x|) '' {x : d → ℝ | ‖e.symm x‖ = 1}
  obtain ⟨α, hα_norm, hα_dot⟩ := exists_unit_norm_dotProduct_eq_dualNorm e β
  have hmem : dualNorm e β ∈ S := by
    refine ⟨α, hα_norm, ?_⟩
    dsimp only
    rw [dotProduct_comm, hα_dot, abs_of_nonneg (dualNorm_nonneg e β)]
  have hmem_ub : ∀ r ∈ S, r ≤ dualNorm e β := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hx' : ‖e.symm x‖ = 1 := Set.mem_ofPred.1 hx
    simpa [hx'] using abs_dotProduct_le_dualNorm_mul_norm_symm e β x
  have hbdd : BddAbove S := ⟨dualNorm e β, hmem_ub⟩
  exact le_antisymm (csSup_le ⟨dualNorm e β, hmem⟩ hmem_ub) (le_csSup hbdd hmem)

end DualNormSection

section CoordExtendedNormSection

variable {d E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended coordinate norm `x ↦ ENNReal.ofReal ‖e.symm x‖` on `d → ℝ`. -/
def coordExtendedNorm (e : E ≃ₗ[ℝ] (d → ℝ)) (x : d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖e.symm x‖

/-- Definitional equation for `coordExtendedNorm`. -/
theorem coordExtendedNorm_def (e : E ≃ₗ[ℝ] (d → ℝ)) (x : d → ℝ) :
    coordExtendedNorm e x = ENNReal.ofReal ‖e.symm x‖ := rfl

/-- `coordExtendedNorm e` is absolutely homogeneous on `d → ℝ`. -/
theorem isAbsHomogeneous_coordExtendedNorm (e : E ≃ₗ[ℝ] (d → ℝ)) :
    IsAbsHomogeneous (coordExtendedNorm e) := by
  intro t x
  rw [coordExtendedNorm_def, coordExtendedNorm_def, map_smul, norm_smul, Real.norm_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg t)]

/-- `coordExtendedNorm e` vanishes only at `0`. -/
theorem coordExtendedNorm_eq_zero_iff (e : E ≃ₗ[ℝ] (d → ℝ)) (x : d → ℝ) :
    coordExtendedNorm e x = 0 ↔ x = 0 := by
  rw [coordExtendedNorm_def, ENNReal.ofReal_eq_zero, norm_le_zero_iff]
  exact ⟨fun h ↦ by simpa using congrArg e h, fun h ↦ by simp [h]⟩

/-- When `Nonempty d`, `coordExtendedNorm e` is proper. -/
theorem isProperExtended_coordExtendedNorm [Nonempty d] (e : E ≃ₗ[ℝ] (d → ℝ)) :
    IsProperExtended (coordExtendedNorm e) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let v₀ : E := e.symm (Pi.single i₀ 1)
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrArg e h) i₀
    simp [v₀] at h1
  refine ⟨e (‖v₀‖⁻¹ • v₀), ?_⟩
  rw [coordExtendedNorm_def, e.symm_apply_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀),
    ENNReal.ofReal_one]

/-- The difference cost `(x', x) ↦ coordExtendedNorm e (x' - x)` is a cost function on `d → ℝ`. -/
theorem isCostFunction_coordExtendedNorm_sub [Finite d] (e : E ≃ₗ[ℝ] (d → ℝ)) :
    IsCostFunction (fun x' x : d → ℝ ↦ coordExtendedNorm e (x' - x)) := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have hcont : Continuous (fun p : (d → ℝ) × (d → ℝ) ↦ ‖e.symm (p.1 - p.2)‖) := by
    let T : ((d → ℝ) × (d → ℝ)) →ₗ[ℝ] E :=
      e.symm.toLinearMap.comp (LinearMap.fst ℝ (d → ℝ) (d → ℝ) - LinearMap.snd ℝ (d → ℝ) (d → ℝ))
    exact continuous_norm.comp T.continuous_of_finiteDimensional
  refine isCostFunction_sub_of_isAbsHomogeneous (isAbsHomogeneous_coordExtendedNorm e) ?_
  exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable

/-- Unit-sphere `sSup` identity for `coordExtendedNorm e`. -/
theorem sSup_coordExtendedNorm_eq [Fintype d] [Nonempty d] (e : E ≃ₗ[ℝ] (d → ℝ)) (β : d → ℝ) :
    sSup ((fun x : d → ℝ ↦ |dotProduct β x|) '' {x : d → ℝ | coordExtendedNorm e x = 1}) =
      dualNorm e β := by
  have hset : {x : d → ℝ | coordExtendedNorm e x = 1} = {x : d → ℝ | ‖e.symm x‖ = 1} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, coordExtendedNorm_def, ENNReal.ofReal_eq_one]
  rw [hset]
  exact sSup_abs_dotProduct_sphere e β

end CoordExtendedNormSection

/-! ### 3. Regression and classification cost and dual-norm constructions -/

section RegressionAndClassification

/-- Linear isomorphism identifying `(Fin n → ℝ) × ℝ` with `Fin (n + 1) → ℝ` via `Fin.snoc`. -/
def prodCoordEquiv (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun p := Fin.snoc p.1 p.2
  invFun q := (Fin.init q, q (Fin.last n))
  map_add' p q := by
    ext i
    induction i using Fin.lastCases <;> simp
  map_smul' c p := by
    ext i
    induction i using Fin.lastCases <;> simp
  left_inv p := by
    ext <;> simp
  right_inv q := Fin.snoc_init_self q

/-- Applying `prodCoordEquiv n` appends the scalar coordinate via `Fin.snoc`. -/
@[simp, grind =]
theorem prodCoordEquiv_apply {n : ℕ} (p : (Fin n → ℝ) × ℝ) :
    prodCoordEquiv n p = Fin.snoc p.1 p.2 := rfl

private lemma snoc_smul {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (y : ℝ) :
    Fin.snoc (t • x) (t • y) = t • Fin.snoc x y :=
  (prodCoordEquiv n).map_smul t (x, y)

/-- Dot product of two `Fin.snoc` vectors splits into the initial dot product plus the product of
the last coordinates. -/
theorem dotProduct_snoc_snoc {n : ℕ} (a x : Fin n → ℝ) (b y : ℝ) :
    dotProduct (Fin.snoc a b) (Fin.snoc x y) = dotProduct a x + b * y := by
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- Pairing `Fin.snoc (-β) 1` with `Fin.snoc x y` computes the linear residual
`y - dotProduct β x`. -/
theorem dotProduct_snoc_neg_one {n : ℕ} (β x : Fin n → ℝ) (y : ℝ) :
    dotProduct (Fin.snoc (-β) 1) (Fin.snoc x y) = y - dotProduct β x := by
  rw [dotProduct_snoc_snoc, neg_dotProduct, one_mul, sub_eq_neg_add]

/-! #### 3(i). Joint norm cost on `ℝ^n × ℝ` -/

section JointNorm

variable {n : ℕ} {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]

/-- Joint extended norm `‖[x; y]‖` on `(Fin n → ℝ) × ℝ` induced by
`e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)`. -/
def jointExtendedNorm (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (z : (Fin n → ℝ) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖e1.symm (Fin.snoc z.1 z.2)‖

/-- Definitional equation for `jointExtendedNorm`. -/
theorem jointExtendedNorm_def (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (z : (Fin n → ℝ) × ℝ) :
    jointExtendedNorm e1 z = ENNReal.ofReal ‖e1.symm (Fin.snoc z.1 z.2)‖ := rfl

/-- Joint norm cost `d((x', y'), (x, y)) = ‖[x' - x; y' - y]‖` on `(Fin n → ℝ) × ℝ`. -/
def jointNormCost (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (z' z : (Fin n → ℝ) × ℝ) : ℝ≥0∞ :=
  jointExtendedNorm e1 (z' - z)

/-- Definitional equation for `jointNormCost`. -/
theorem jointNormCost_def (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (z' z : (Fin n → ℝ) × ℝ) :
    jointNormCost e1 z' z = jointExtendedNorm e1 (z' - z) := rfl

/-- `jointExtendedNorm e1` is absolutely homogeneous on `(Fin n → ℝ) × ℝ`. -/
theorem isAbsHomogeneous_jointExtendedNorm (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) :
    IsAbsHomogeneous (jointExtendedNorm e1) := by
  intro t z
  rw [jointExtendedNorm_def, jointExtendedNorm_def, Prod.smul_fst, Prod.smul_snd, snoc_smul,
    map_smul, norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg t)]

/-- `jointExtendedNorm e1` vanishes only at `0`. -/
theorem jointExtendedNorm_eq_zero_iff (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (z : (Fin n → ℝ) × ℝ) :
    jointExtendedNorm e1 z = 0 ↔ z = 0 := by
  change coordExtendedNorm e1 (prodCoordEquiv n z) = 0 ↔ z = 0
  rw [coordExtendedNorm_eq_zero_iff]
  exact ⟨fun h ↦ (prodCoordEquiv n).injective (h.trans (prodCoordEquiv n).map_zero.symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- `jointExtendedNorm e1` is proper for every `n : ℕ`. -/
theorem isProperExtended_jointExtendedNorm (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) :
    IsProperExtended (jointExtendedNorm e1) := by
  obtain ⟨x₀, hx₀⟩ := isProperExtended_coordExtendedNorm e1
  refine ⟨(prodCoordEquiv n).symm x₀, ?_⟩
  rw [jointExtendedNorm_def]
  change ENNReal.ofReal ‖e1.symm (prodCoordEquiv n ((prodCoordEquiv n).symm x₀))‖ = 1
  rw [(prodCoordEquiv n).apply_symm_apply]
  exact hx₀

/-- `jointNormCost e1` is a cost function on `(Fin n → ℝ) × ℝ`. -/
theorem isCostFunction_jointNormCost (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) :
    IsCostFunction (jointNormCost e1) := by
  have : FiniteDimensional ℝ E1 := e1.symm.finiteDimensional
  let L : (((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)) →ₗ[ℝ] E1 :=
    e1.symm.toLinearMap.comp ((prodCoordEquiv n).toLinearMap.comp
      (LinearMap.fst ℝ _ _ - LinearMap.snd ℝ _ _))
  have hcont : Continuous fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦ ‖L p‖ :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  refine isCostFunction_sub_of_isAbsHomogeneous (isAbsHomogeneous_jointExtendedNorm e1) ?_
  change Measurable fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦ ENNReal.ofReal ‖L p‖
  exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable

/-- The dual norm `‖[-β; 1]‖_*` is always strictly positive. -/
theorem dualNorm_snoc_pos (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (β : Fin n → ℝ) :
    0 < dualNorm e1 (Fin.snoc (-β) 1) := by
  refine (dualNorm_pos_iff e1 (Fin.snoc (-β) 1)).2 fun h ↦ ?_
  have hlast := congrFun h (Fin.last n)
  simp at hlast

/-- Dual-norm unit-sphere identity for `jointExtendedNorm e1`:
`sup {|y - ⟨β, x⟩| | ‖[x; y]‖ = 1} = ‖[-β; 1]‖_*`. -/
theorem sSup_jointExtendedNorm_eq (e1 : E1 ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (β : Fin n → ℝ) :
    sSup ((fun z : (Fin n → ℝ) × ℝ ↦ |z.2 - dotProduct β z.1|) ''
      {z : (Fin n → ℝ) × ℝ | jointExtendedNorm e1 z = 1}) =
      dualNorm e1 (Fin.snoc (-β) 1) := by
  have himg : ((fun z : (Fin n → ℝ) × ℝ ↦ |z.2 - dotProduct β z.1|) ''
      {z : (Fin n → ℝ) × ℝ | jointExtendedNorm e1 z = 1}) =
      ((fun x : Fin (n + 1) → ℝ ↦ |dotProduct (Fin.snoc (-β) 1) x|) ''
        {x : Fin (n + 1) → ℝ | ‖e1.symm x‖ = 1}) := by
    ext r
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, hz, rfl⟩
      rw [Set.mem_ofPred_eq, jointExtendedNorm_def, ENNReal.ofReal_eq_one] at hz
      refine ⟨Fin.snoc x y, hz, ?_⟩
      dsimp only
      rw [dotProduct_snoc_neg_one]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(prodCoordEquiv n).symm x, ?_, ?_⟩
      · rw [Set.mem_ofPred] at hx
        rw [Set.mem_ofPred_eq, jointExtendedNorm_def]
        change ENNReal.ofReal ‖e1.symm (prodCoordEquiv n ((prodCoordEquiv n).symm x))‖ = 1
        rw [(prodCoordEquiv n).apply_symm_apply, hx, ENNReal.ofReal_one]
      · dsimp
        have hsn : Fin.snoc ((prodCoordEquiv n).symm x).1 ((prodCoordEquiv n).symm x).2 = x :=
          (prodCoordEquiv n).apply_symm_apply x
        rw [← dotProduct_snoc_neg_one, hsn]
  rw [himg]
  exact sSup_abs_dotProduct_sphere e1 (Fin.snoc (-β) 1)

end JointNorm

/-! #### 3(ii). Feature-only norm cost on `ℝ^n × ℝ` and binary-label classification cost -/

section FeatureOnlyAndBinary

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Feature-only extended norm `‖x‖ + δ_{0}(y)` on `(Fin n → ℝ) × ℝ`. -/
def featureOnlyNorm (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (z : (Fin n → ℝ) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖e.symm z.1‖ + setIndicator {0} z.2

/-- Definitional equation for `featureOnlyNorm`. -/
theorem featureOnlyNorm_def (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (z : (Fin n → ℝ) × ℝ) :
    featureOnlyNorm e z = ENNReal.ofReal ‖e.symm z.1‖ + setIndicator {0} z.2 := rfl

/-- Feature-only cost `d((x', y'), (x, y)) = ‖x' - x‖ + δ_{0}(y' - y)` on `(Fin n → ℝ) × ℝ`. -/
def featureOnlyCost (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (z' z : (Fin n → ℝ) × ℝ) : ℝ≥0∞ :=
  featureOnlyNorm e (z' - z)

/-- Definitional equation for `featureOnlyCost`. -/
theorem featureOnlyCost_def (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (z' z : (Fin n → ℝ) × ℝ) :
    featureOnlyCost e z' z = featureOnlyNorm e (z' - z) := rfl

/-- `featureOnlyNorm e` is absolutely homogeneous on `(Fin n → ℝ) × ℝ`. -/
theorem isAbsHomogeneous_featureOnlyNorm (e : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsAbsHomogeneous (featureOnlyNorm e) := by
  intro t z
  rw [featureOnlyNorm_def, featureOnlyNorm_def, Prod.smul_fst, Prod.smul_snd, map_smul, norm_smul,
    Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg t),
    isAbsHomogeneous_setIndicator_singleton_zero ℝ t z.2, ← mul_add]

/-- `featureOnlyNorm e` vanishes only at `0`. -/
theorem featureOnlyNorm_eq_zero_iff (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (z : (Fin n → ℝ) × ℝ) :
    featureOnlyNorm e z = 0 ↔ z = 0 := by
  rw [featureOnlyNorm_def, add_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  rw [ENNReal.ofReal_eq_zero, norm_le_zero_iff] at h1
  have hz1 : z.1 = 0 := by simpa using congrArg e h1
  have hz2 : z.2 = 0 := by
    by_contra hne
    rw [setIndicator_of_notMem (by simpa using hne)] at h2
    exact ENNReal.top_ne_zero h2
  exact Prod.ext hz1 hz2

/-- `featureOnlyCost e` is a cost function on `(Fin n → ℝ) × ℝ`. -/
theorem isCostFunction_featureOnlyCost (e : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsCostFunction (featureOnlyCost e) := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  let L : (((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)) →ₗ[ℝ] E :=
    e.symm.toLinearMap.comp
      ((LinearMap.fst ℝ (Fin n → ℝ) ℝ).comp (LinearMap.fst ℝ _ _) -
        (LinearMap.fst ℝ (Fin n → ℝ) ℝ).comp (LinearMap.snd ℝ _ _))
  have hcont1 : Continuous fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦ ‖L p‖ :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  have hm1 : Measurable fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦
      ENNReal.ofReal ‖e.symm (p.1.1 - p.2.1)‖ := by
    change Measurable fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦ ENNReal.ofReal ‖L p‖
    exact ENNReal.continuous_ofReal.measurable.comp hcont1.measurable
  have hm2 : Measurable fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦
      setIndicator {(0 : ℝ)} (p.1.2 - p.2.2) :=
    (measurable_setIndicator (measurableSet_singleton 0)).comp
      ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
  exact isCostFunction_sub_of_isAbsHomogeneous (isAbsHomogeneous_featureOnlyNorm e) (hm1.add hm2)

/-- When `0 < n` (`[NeZero n]`), `featureOnlyNorm e` is proper. -/
theorem isProperExtended_featureOnlyNorm [NeZero n] (e : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsProperExtended (featureOnlyNorm e) := by
  have : Nonempty (Fin n) := ⟨0⟩
  obtain ⟨x₀, hx₀⟩ := isProperExtended_coordExtendedNorm e
  refine ⟨(x₀, 0), ?_⟩
  rw [featureOnlyNorm_def]
  change coordExtendedNorm e x₀ + setIndicator {0} 0 = 1
  simp [hx₀]

/-- Dual-norm unit-sphere identity for `featureOnlyNorm e` when `0 < n` (`[NeZero n]`):
`sup {|y - ⟨β, x⟩| | ‖x‖ + δ_{0}(y) = 1} = ‖β‖_*`. -/
theorem sSup_featureOnlyNorm_eq [NeZero n] (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (β : Fin n → ℝ) :
    sSup ((fun z : (Fin n → ℝ) × ℝ ↦ |z.2 - dotProduct β z.1|) ''
      {z : (Fin n → ℝ) × ℝ | featureOnlyNorm e z = 1}) = dualNorm e β := by
  have : Nonempty (Fin n) := ⟨0⟩
  have himg : ((fun z : (Fin n → ℝ) × ℝ ↦ |z.2 - dotProduct β z.1|) ''
      {z : (Fin n → ℝ) × ℝ | featureOnlyNorm e z = 1}) =
      ((fun x : Fin n → ℝ ↦ |dotProduct β x|) '' {x : Fin n → ℝ | ‖e.symm x‖ = 1}) := by
    ext r
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, hz, rfl⟩
      rw [Set.mem_ofPred_eq, featureOnlyNorm_def] at hz
      have hy : y = 0 := by
        by_contra hne
        have htop : ENNReal.ofReal ‖e.symm x‖ + setIndicator {(0 : ℝ)} y = ⊤ := by
          simp [hne]
        rw [htop] at hz
        exact ENNReal.top_ne_one hz
      subst hy
      simp only [setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero,
        ENNReal.ofReal_eq_one] at hz
      refine ⟨x, hz, ?_⟩
      dsimp only
      rw [zero_sub, abs_neg]
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_ofPred] at hx
      refine ⟨(x, 0), ?_, by simp⟩
      rw [Set.mem_ofPred_eq, featureOnlyNorm_def, hx, ENNReal.ofReal_one,
        setIndicator_of_mem (Set.mem_singleton (0 : ℝ)), add_zero]
  rw [himg]
  exact sSup_abs_dotProduct_sphere e β

/-- When `n = 0`, `featureOnlyCost e` collapses to the discrete `{0}`-indicator cost on
`(Fin 0 → ℝ) × ℝ`. -/
theorem featureOnlyCost_eq_top_of_ne_zero_dim {E0 : Type*} [NormedAddCommGroup E0]
    [NormedSpace ℝ E0] (e0 : E0 ≃ₗ[ℝ] (Fin 0 → ℝ)) {z' z : (Fin 0 → ℝ) × ℝ} (hne : z' ≠ z) :
    featureOnlyCost e0 z' z = ⊤ := by
  have hy : z'.2 - z.2 ≠ 0 := by
    intro h0
    apply hne
    exact Prod.ext (Subsingleton.elim _ _) (sub_eq_zero.1 h0)
  simp [featureOnlyCost_def, featureOnlyNorm_def, hy]

/-- Binary classification label set `{-1, 1} ⊂ ℝ`. -/
def binaryLabelSet : Set ℝ := {-1, 1}

/-- Binary classification label type `{-1, 1}` as a subtype of `ℝ`. -/
abbrev BinaryLabel : Type := {y : ℝ // y = -1 ∨ y = 1}

/-- Any binary label lies in `binaryLabelSet`. -/
theorem coe_binaryLabel_mem_set (y : BinaryLabel) : (y : ℝ) ∈ binaryLabelSet :=
  y.2

/-- Every binary label has absolute value `1`. -/
@[simp, grind =]
theorem abs_coe_binaryLabel (y : BinaryLabel) : |(y : ℝ)| = 1 := by
  rcases y.2 with h | h <;> simp [h]

/-- Every binary label squares to `1`. -/
@[simp, grind =]
theorem mul_self_coe_binaryLabel (y : BinaryLabel) : (y : ℝ) * (y : ℝ) = 1 := by
  rcases y.2 with h | h <;> simp [h]

/-- Every binary label is nonzero as a real number. -/
theorem coe_binaryLabel_ne_zero (y : BinaryLabel) : (y : ℝ) ≠ 0 := by
  rcases y.2 with h | h <;> simp [h]

/-- `BinaryLabel` has measurable singletons. -/
theorem measurableSingletonClass_binaryLabel : MeasurableSingletonClass BinaryLabel :=
  inferInstance

/-- Binary classification cost `d((x', y'), (x, y)) = ‖x' - x‖ + δ_{0}(y' - y)` on
`(Fin n → ℝ) × BinaryLabel`. -/
def binaryFeatureCost (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    (z' z : (Fin n → ℝ) × BinaryLabel) : ℝ≥0∞ :=
  ENNReal.ofReal ‖e.symm (z'.1 - z.1)‖ + setIndicator {0} ((z'.2 : ℝ) - (z.2 : ℝ))

/-- Definitional equation for `binaryFeatureCost`. -/
theorem binaryFeatureCost_def (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    (z' z : (Fin n → ℝ) × BinaryLabel) :
    binaryFeatureCost e z' z =
      ENNReal.ofReal ‖e.symm (z'.1 - z.1)‖ + setIndicator {0} ((z'.2 : ℝ) - (z.2 : ℝ)) := rfl

/-- When the binary labels agree, `binaryFeatureCost e` reduces to
`ENNReal.ofReal ‖e.symm (x' - x)‖`. -/
theorem binaryFeatureCost_same_snd (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {z' z : (Fin n → ℝ) × BinaryLabel} (hy : z'.2 = z.2) :
    binaryFeatureCost e z' z = ENNReal.ofReal ‖e.symm (z'.1 - z.1)‖ := by
  simp [binaryFeatureCost_def, hy]

/-- When the binary labels differ, `binaryFeatureCost e` equals `⊤`. -/
theorem binaryFeatureCost_eq_top_of_snd_ne (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {z' z : (Fin n → ℝ) × BinaryLabel} (hy : z'.2 ≠ z.2) :
    binaryFeatureCost e z' z = ⊤ := by
  have hne : (z'.2 : ℝ) - (z.2 : ℝ) ≠ 0 := fun h ↦ hy (Subtype.ext (sub_eq_zero.1 h))
  simp [binaryFeatureCost_def, hne]

/-- `binaryFeatureCost e` is a cost function on `(Fin n → ℝ) × BinaryLabel`. -/
theorem isCostFunction_binaryFeatureCost (e : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsCostFunction (binaryFeatureCost e) := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] E :=
    e.symm.toLinearMap.comp (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ) -
      LinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))
  have hcont1 : Continuous fun p : ((Fin n → ℝ) × BinaryLabel) × ((Fin n → ℝ) × BinaryLabel) ↦
      ‖e.symm (p.1.1 - p.2.1)‖ := by
    have hL : Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ ‖L q‖ :=
      continuous_norm.comp L.continuous_of_finiteDimensional
    exact hL.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hm1 : Measurable fun p : ((Fin n → ℝ) × BinaryLabel) × ((Fin n → ℝ) × BinaryLabel) ↦
      ENNReal.ofReal ‖e.symm (p.1.1 - p.2.1)‖ :=
    ENNReal.continuous_ofReal.measurable.comp hcont1.measurable
  have hcont2 : Continuous fun p : ((Fin n → ℝ) × BinaryLabel) × ((Fin n → ℝ) × BinaryLabel) ↦
      (p.1.2 : ℝ) - (p.2.2 : ℝ) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hm2 : Measurable fun p : ((Fin n → ℝ) × BinaryLabel) × ((Fin n → ℝ) × BinaryLabel) ↦
      setIndicator {(0 : ℝ)} ((p.1.2 : ℝ) - (p.2.2 : ℝ)) :=
    (measurable_setIndicator (measurableSet_singleton 0)).comp hcont2.measurable
  refine ⟨hm1.add hm2, fun z ↦ ?_⟩
  simp [binaryFeatureCost_def]

end FeatureOnlyAndBinary

/-! #### 3(iii). Coordinate-subset norm cost on `ℝ^n × ℝ` -/

section SubsetFeature

variable {n : ℕ} (I : Finset (Fin n)) {EI : Type*} [NormedAddCommGroup EI] [NormedSpace ℝ EI]

/-- Coordinate-subset extended norm `‖x_I‖ + δ_{0}(x_{I^c}) + δ_{0}(y)` on `(Fin n → ℝ) × ℝ`. -/
def subsetFeatureNorm (eI : EI ≃ₗ[ℝ] (I → ℝ)) (z : (Fin n → ℝ) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖eI.symm (fun i : I ↦ z.1 i.1)‖ +
    setIndicator {0} (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ z.1 i.1) +
    setIndicator {0} z.2

/-- Definitional equation for `subsetFeatureNorm`. -/
theorem subsetFeatureNorm_def (eI : EI ≃ₗ[ℝ] (I → ℝ)) (z : (Fin n → ℝ) × ℝ) :
    subsetFeatureNorm I eI z =
      ENNReal.ofReal ‖eI.symm (fun i : I ↦ z.1 i.1)‖ +
        setIndicator {0} (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ z.1 i.1) +
        setIndicator {0} z.2 := rfl

/-- Coordinate-subset cost `d((x', y'), (x, y)) = ‖(x' - x)_I‖ + δ_{0}((x' - x)_{I^c}) +
δ_{0}(y' - y)` on `(Fin n → ℝ) × ℝ`. -/
def subsetFeatureCost (eI : EI ≃ₗ[ℝ] (I → ℝ)) (z' z : (Fin n → ℝ) × ℝ) : ℝ≥0∞ :=
  subsetFeatureNorm I eI (z' - z)

/-- Definitional equation for `subsetFeatureCost`. -/
theorem subsetFeatureCost_def (eI : EI ≃ₗ[ℝ] (I → ℝ)) (z' z : (Fin n → ℝ) × ℝ) :
    subsetFeatureCost I eI z' z = subsetFeatureNorm I eI (z' - z) := rfl

/-- `subsetFeatureNorm I eI` is absolutely homogeneous on `(Fin n → ℝ) × ℝ`. -/
theorem isAbsHomogeneous_subsetFeatureNorm (eI : EI ≃ₗ[ℝ] (I → ℝ)) :
    IsAbsHomogeneous (subsetFeatureNorm I eI) := by
  intro t z
  have h1 : (fun i : I ↦ (t • z).1 i.1) = t • (fun i : I ↦ z.1 i.1) := rfl
  have h2 : (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ (t • z).1 i.1) =
      t • (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ z.1 i.1) := rfl
  rw [subsetFeatureNorm_def, subsetFeatureNorm_def, h1, h2, Prod.smul_snd, map_smul, norm_smul,
    Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg t),
    isAbsHomogeneous_setIndicator_singleton_zero (↥(Iᶜ : Finset (Fin n)) → ℝ) t _,
    isAbsHomogeneous_setIndicator_singleton_zero ℝ t z.2, ← mul_add, ← mul_add]

/-- `subsetFeatureNorm I eI` vanishes only at `0`. -/
theorem subsetFeatureNorm_eq_zero_iff (eI : EI ≃ₗ[ℝ] (I → ℝ)) (z : (Fin n → ℝ) × ℝ) :
    subsetFeatureNorm I eI z = 0 ↔ z = 0 := by
  rw [subsetFeatureNorm_def, add_eq_zero, add_eq_zero]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [ENNReal.ofReal_eq_zero, norm_le_zero_iff] at h1
    have hI : (fun i : I ↦ z.1 i.1) = 0 := by simpa using congrArg eI h1
    have hIc : (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ z.1 i.1) = 0 := by
      by_contra hne
      rw [setIndicator_of_notMem (by simpa using hne)] at h2
      exact ENNReal.top_ne_zero h2
    have hz1 : z.1 = 0 := by
      ext i
      by_cases hi : i ∈ I
      · exact congrFun hI ⟨i, hi⟩
      · exact congrFun hIc ⟨i, Finset.mem_compl.2 hi⟩
    have hz2 : z.2 = 0 := by
      by_contra hne
      rw [setIndicator_of_notMem (by simpa using hne)] at h3
      exact ENNReal.top_ne_zero h3
    exact Prod.ext hz1 hz2
  · subst h
    have h0I : (fun _ : I ↦ (0 : ℝ)) = 0 := rfl
    have h0Ic : (fun _ : ↥(Iᶜ : Finset (Fin n)) ↦ (0 : ℝ)) = 0 := rfl
    simp [h0I, h0Ic]

/-- `subsetFeatureCost I eI` is a cost function on `(Fin n → ℝ) × ℝ`. -/
theorem isCostFunction_subsetFeatureCost (eI : EI ≃ₗ[ℝ] (I → ℝ)) :
    IsCostFunction (subsetFeatureCost I eI) := by
  have : FiniteDimensional ℝ EI := eI.symm.finiteDimensional
  let projI : (Fin n → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun x i ↦ x i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : (((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)) →ₗ[ℝ] EI :=
    eI.symm.toLinearMap.comp (projI.comp
      ((LinearMap.fst ℝ (Fin n → ℝ) ℝ).comp (LinearMap.fst ℝ _ _) -
        (LinearMap.fst ℝ (Fin n → ℝ) ℝ).comp (LinearMap.snd ℝ _ _)))
  have hcont1 : Continuous fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦ ‖L p‖ :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  have hm1 : Measurable fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦
      ENNReal.ofReal ‖eI.symm (fun i : I ↦ (p.1 - p.2).1 i.1)‖ := by
    change Measurable fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦ ENNReal.ofReal ‖L p‖
    exact ENNReal.continuous_ofReal.measurable.comp hcont1.measurable
  let projIc : (((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)) →ₗ[ℝ]
      (↥(Iᶜ : Finset (Fin n)) → ℝ) :=
    { toFun := fun p i ↦ (p.1.1 - p.2.1) i.1
      map_add' := fun p q ↦ by ext i; simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      map_smul' := fun c p ↦ by ext i; simp [mul_sub] }
  have hm2 : Measurable fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦
      setIndicator {(0 : ↥(Iᶜ : Finset (Fin n)) → ℝ)}
        (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ (p.1 - p.2).1 i.1) :=
    (measurable_setIndicator (measurableSet_singleton 0)).comp
      projIc.continuous_of_finiteDimensional.measurable
  have hm3 : Measurable fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦
      setIndicator {(0 : ℝ)} (p.1 - p.2).2 :=
    (measurable_setIndicator (measurableSet_singleton 0)).comp
      ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
  exact isCostFunction_sub_of_isAbsHomogeneous (isAbsHomogeneous_subsetFeatureNorm I eI)
    ((hm1.add hm2).add hm3)

/-- When `I.Nonempty`, `subsetFeatureNorm I eI` is proper. -/
theorem isProperExtended_subsetFeatureNorm (eI : EI ≃ₗ[ℝ] (I → ℝ)) (hI : I.Nonempty) :
    IsProperExtended (subsetFeatureNorm I eI) := by
  have : Nonempty I := (Finset.coe_nonempty.2 hI).to_subtype
  obtain ⟨xI, hxI⟩ := isProperExtended_coordExtendedNorm eI
  let x : Fin n → ℝ := fun i ↦ if hi : i ∈ I then xI ⟨i, hi⟩ else 0
  refine ⟨(x, 0), ?_⟩
  have hI_eq : (fun i : I ↦ x i.1) = xI := funext fun i ↦ dite_eq_left i.2
  have hIc_eq : (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ x i.1) = 0 :=
    funext fun i ↦ dite_eq_right (Finset.mem_compl.1 i.2)
  rw [subsetFeatureNorm_def, hI_eq, hIc_eq]
  change coordExtendedNorm eI xI + setIndicator {0} 0 + setIndicator {0} 0 = 1
  simp [hxI]

/-- Dual-norm unit-sphere identity for `subsetFeatureNorm I eI` when `I.Nonempty`:
`sup {|y - ⟨β, x⟩| | ‖x_I‖ + δ_{0}(x_{I^c}) + δ_{0}(y) = 1} = ‖β_I‖_*`. -/
theorem sSup_subsetFeatureNorm_eq (eI : EI ≃ₗ[ℝ] (I → ℝ)) (hI : I.Nonempty) (β : Fin n → ℝ) :
    sSup ((fun z : (Fin n → ℝ) × ℝ ↦ |z.2 - dotProduct β z.1|) ''
      {z : (Fin n → ℝ) × ℝ | subsetFeatureNorm I eI z = 1}) =
      dualNorm eI (fun i : I ↦ β i.1) := by
  classical
  have : Nonempty I := (Finset.coe_nonempty.2 hI).to_subtype
  have himg : ((fun z : (Fin n → ℝ) × ℝ ↦ |z.2 - dotProduct β z.1|) ''
      {z : (Fin n → ℝ) × ℝ | subsetFeatureNorm I eI z = 1}) =
      ((fun xI : I → ℝ ↦ |dotProduct (fun i : I ↦ β i.1) xI|) ''
        {xI : I → ℝ | ‖eI.symm xI‖ = 1}) := by
    ext r
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, hz, rfl⟩
      rw [Set.mem_ofPred_eq, subsetFeatureNorm_def] at hz
      have hy : y = 0 := by
        by_contra hne
        have htop : ENNReal.ofReal ‖eI.symm (fun i : I ↦ x i.1)‖ +
            setIndicator {(0 : ↥(Iᶜ : Finset (Fin n)) → ℝ)}
              (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ x i.1) +
            setIndicator {(0 : ℝ)} y = ⊤ := by simp [hne]
        rw [htop] at hz
        exact ENNReal.top_ne_one hz
      have hIc : (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ x i.1) = 0 := by
        by_contra hne
        have htop : ENNReal.ofReal ‖eI.symm (fun i : I ↦ x i.1)‖ +
            setIndicator {(0 : ↥(Iᶜ : Finset (Fin n)) → ℝ)}
              (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ x i.1) +
            setIndicator {(0 : ℝ)} y = ⊤ := by simp [hne]
        rw [htop] at hz
        exact ENNReal.top_ne_one hz
      subst hy
      rw [hIc] at hz
      simp only [setIndicator_of_mem (Set.mem_singleton _), add_zero, ENNReal.ofReal_eq_one] at hz
      refine ⟨fun i : I ↦ x i.1, hz, ?_⟩
      have hdot : dotProduct β x = dotProduct (fun i : I ↦ β i.1) (fun i : I ↦ x i.1) := by
        symm
        calc
          dotProduct (fun i : I ↦ β i.1) (fun i : I ↦ x i.1)
            = ∑ i : I, β i.1 * x i.1 := rfl
          _ = ∑ i ∈ I, β i * x i := Finset.sum_coe_sort I (fun i ↦ β i * x i)
          _ = ∑ i ∈ Finset.univ, β i * x i := by
              refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
              have hxi : x i = 0 := congrFun hIc ⟨i, Finset.mem_compl.2 hi⟩
              simp [hxi]
          _ = dotProduct β x := rfl
      dsimp only
      rw [hdot, zero_sub, abs_neg]
    · rintro ⟨xI, hxI, rfl⟩
      rw [Set.mem_ofPred] at hxI
      let x : Fin n → ℝ := fun i ↦ if hi : i ∈ I then xI ⟨i, hi⟩ else 0
      have hI_eq : (fun i : I ↦ x i.1) = xI := funext fun i ↦ dite_eq_left i.2
      have hIc_eq : (fun i : ↥(Iᶜ : Finset (Fin n)) ↦ x i.1) = 0 :=
        funext fun i ↦ dite_eq_right (Finset.mem_compl.1 i.2)
      refine ⟨(x, 0), ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, subsetFeatureNorm_def, hI_eq, hIc_eq, hxI, ENNReal.ofReal_one,
          setIndicator_of_mem (Set.mem_singleton _),
          setIndicator_of_mem (Set.mem_singleton _), add_zero, add_zero]
      · have hdot : dotProduct β x = dotProduct (fun i : I ↦ β i.1) xI := by
          symm
          calc
            dotProduct (fun i : I ↦ β i.1) xI
              = ∑ i : I, β i.1 * xI i := rfl
            _ = ∑ i : I, β i.1 * x i.1 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hxi : xI i = x i.1 := (congrFun hI_eq i).symm
                rw [hxi]
            _ = ∑ i ∈ I, β i * x i := Finset.sum_coe_sort I (fun i ↦ β i * x i)
            _ = ∑ i ∈ Finset.univ, β i * x i :=
                Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [x, hi]
            _ = dotProduct β x := rfl
        dsimp only
        rw [hdot, zero_sub, abs_neg]
  rw [himg]
  exact sSup_abs_dotProduct_sphere eI (fun i : I ↦ β i.1)

/-- When `I = ∅`, `subsetFeatureCost ∅ eI` collapses to the discrete `{0}`-indicator cost on
`(Fin n → ℝ) × ℝ`. -/
theorem subsetFeatureCost_empty_eq_top_of_ne {eI : EI ≃ₗ[ℝ] ((∅ : Finset (Fin n)) → ℝ)}
    {z' z : (Fin n → ℝ) × ℝ} (hne : z' ≠ z) :
    subsetFeatureCost ∅ eI z' z = ⊤ := by
  by_cases hy : z'.2 - z.2 = 0
  · have hx : z'.1 ≠ z.1 := fun h ↦ hne (Prod.ext h (sub_eq_zero.1 hy))
    have hIc : (fun i : ↥((∅ : Finset (Fin n))ᶜ : Finset (Fin n)) ↦ (z' - z).1 i.1) ≠ 0 := by
      intro h0
      apply hx
      ext i
      have hi : i ∈ (∅ : Finset (Fin n))ᶜ := by simp
      exact sub_eq_zero.1 (congrFun h0 ⟨i, hi⟩)
    rw [subsetFeatureCost_def, subsetFeatureNorm_def]
    change ENNReal.ofReal ‖eI.symm (fun i : ↥(∅ : Finset (Fin n)) ↦ (z' - z).1 i.1)‖ +
        setIndicator {0} (fun i : ↥((∅ : Finset (Fin n))ᶜ : Finset (Fin n)) ↦ (z' - z).1 i.1) +
        setIndicator {0} (z' - z).2 = ⊤
    rw [setIndicator_of_notMem (by simpa using hIc), add_top, top_add]
  · simp [subsetFeatureCost_def, subsetFeatureNorm_def, hy]

end SubsetFeature

end RegressionAndClassification

end Papers.arxiv_2402_03942
