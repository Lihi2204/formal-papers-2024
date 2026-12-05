module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Pic, Clément Dombry, Philippe
   Naveau, Maxime Taillardat, "Proper Scoring Rules for Multivariate Probabilistic Forecasts
   based on Aggregation and Transformation", arXiv:2407.00650 (v1),
   https://arxiv.org/abs/2407.00650v1, DOI: https://doi.org/10.5194/ascmo-11-23-2025. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00650.GaussianKernelSeries
public import Papers.arxiv_2407_00650.SpatialDefs
public import Papers.arxiv_2407_00650.UnivariateScores

/-!
# Spatial Applications of Transformation and Aggregation Principles

This module formalizes the spatial and multivariate forecast verification applications from
Pic, Dombry, Naveau, and Taillardat, *Proper Scoring Rules for Multivariate Probabilistic
Forecasts based on Aggregation and Transformation* (`arXiv:2407.00650v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2407_00650.isProperScoringRule_siteProj`,
  `Papers.arxiv_2407_00650.isProperScoringRule_agg_siteProj`,
  `Papers.arxiv_2407_00650.sum_transformScoringRule_siteProj_univariateSE`,
  `Papers.arxiv_2407_00650.isProperScoringRule_pairProj`,
  `Papers.arxiv_2407_00650.isProperScoringRule_bivariatePairScore`,
  `Papers.arxiv_2407_00650.isProperScoringRule_subvectorProj`,
  `Papers.arxiv_2407_00650.isProperScoringRule_patchProjectionScore`,
  `Papers.arxiv_2407_00650.isProperScoringRule_gridPatchProj`,
  `Papers.arxiv_2407_00650.bijective_gridPatchEmb_univ`,
  `Papers.arxiv_2407_00650.norm_gridPatchProj_univ_sub`, and
  `Papers.arxiv_2407_00650.injective_gridPatchProj_univ`.
* `Papers.arxiv_2407_00650.patchTotal_eq_card_mul_patchMean`,
  `Papers.arxiv_2407_00650.patchMean_singleton`,
  `Papers.arxiv_2407_00650.patchTotal_singleton`,
  `Papers.arxiv_2407_00650.patchMin_singleton`,
  `Papers.arxiv_2407_00650.patchMax_singleton`,
  `Papers.arxiv_2407_00650.patchVariance_singleton`,
  `Papers.arxiv_2407_00650.patchVariance_nonneg`,
  `Papers.arxiv_2407_00650.patchMoment_one_eq_patchMean`,
  `Papers.arxiv_2407_00650.patchFTE_nonneg`,
  `Papers.arxiv_2407_00650.patchFTE_le_one`,
  `Papers.arxiv_2407_00650.map_patchMean_mem_probMomentClass`,
  `Papers.arxiv_2407_00650.map_patchTotal_mem_probMomentClass`,
  `Papers.arxiv_2407_00650.map_patchMin_mem_probMomentClass`,
  `Papers.arxiv_2407_00650.map_patchMax_mem_probMomentClass`,
  `Papers.arxiv_2407_00650.map_patchFTE_mem_probMomentClass`,
  `Papers.arxiv_2407_00650.map_patchVariance_mem_probMomentClass`,
  `Papers.arxiv_2407_00650.map_patchMoment_mem_probMomentClass`,
  `Papers.arxiv_2407_00650.isProperScoringRule_patchMean_crps` (via `Statistics.crps`), and
  other transformed-score propriety corollaries.
* `Papers.arxiv_2407_00650.spatialVariogramScore_eq_sum_transform_univariateSE`,
  `Papers.arxiv_2407_00650.isProperScoringRule_spatialVariogramScore`,
  `Papers.arxiv_2407_00650.spatialVariogramCRPS`,
  `Papers.arxiv_2407_00650.isProperScoringRule_spatialVariogramCRPS`,
  `Papers.arxiv_2407_00650.spatialVariogramAE`,
  `Papers.arxiv_2407_00650.isProperScoringRule_spatialVariogramAE`,
  `Papers.arxiv_2407_00650.directedVariogram_nonneg`,
  `Papers.arxiv_2407_00650.axesIsotropyTransform_nonpos`,
  `Papers.arxiv_2407_00650.axesIsotropyTransform_ge_neg_half_card`,
  `Papers.arxiv_2407_00650.axesIsotropyTransform_eq_zero_iff`,
  `Papers.arxiv_2407_00650.bisectorIsotropyTransform_nonpos`,
  `Papers.arxiv_2407_00650.bisectorIsotropyTransform_ge_neg_half_card`,
  `Papers.arxiv_2407_00650.bisectorIsotropyTransform_eq_zero_iff`,
  `Papers.arxiv_2407_00650.isProperScoringRule_anisotropicScoreSingle_axes`,
  `Papers.arxiv_2407_00650.isProperScoringRule_anisotropicScoreSingle_bisector`, and
  `Papers.arxiv_2407_00650.isProperScoringRule_anisotropicScoreAgg`.
* `Papers.arxiv_2407_00650.isProperScoringRule_waveletTransform`,
  `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_waveletTransform_of_injective`,
  `Papers.arxiv_2407_00650.signedMeanDiffScore`,
  `Papers.arxiv_2407_00650.not_isProperScoringRule_signedMeanDiffScore`,
  `Papers.arxiv_2407_00650.thresholdIndicator`, and threshold-indicator kernel propriety
  (`isProperScoringRule_thresholdWeightedKernelScore_thresholdIndicator`).
* `Papers.arxiv_2407_00650.spatialEnergyScore_eq_transform_gridPatchProj_univ`,
  `Papers.arxiv_2407_00650.isProperScoringRule_spatialEnergyScore`,
  `Papers.arxiv_2407_00650.isStrictlyProperScoringRule_spatialEnergyScore`,
  `Papers.arxiv_2407_00650.isProperScoringRule_patchedEnergyScore`,
  `Papers.arxiv_2407_00650.singletonPatches`,
  `Papers.arxiv_2407_00650.patchedEnergyScore_singletons_eq_agg_crps`,
  `Papers.arxiv_2407_00650.patchedEnergyScore_univ_eq_spatialEnergyScore`,
  `Papers.arxiv_2407_00650.pVariationScore_eq_sum_transform_univariateSE`,
  `Papers.arxiv_2407_00650.isProperScoringRule_pVariationScore`,
  `Papers.arxiv_2407_00650.isProperScoringRule_crpsSpatialMean`,
  `Papers.arxiv_2407_00650.crpsSpatialMean_singletons_eq_agg_crps`,
  `Papers.arxiv_2407_00650.isProperScoringRule_seFTE`,
  `Papers.arxiv_2407_00650.seFTE_eq_sum_sq_prob_sub`,
  `Papers.arxiv_2407_00650.seFTE_singletons_eq_agg_brierThresholdScore_of_no_atom`, and
  `Papers.arxiv_2407_00650.expectedScore_seFTE_singletons_eq_agg_brierThresholdScore`.

## Source correspondence

* Section 4.1 (lines 396–417): marginal, pair, and patch projection propriety and full-grid
  isometry.
* Section 4.2 (lines 420–477) and Section 5.3 (lines 667–681): patch summary statistics
  (`isProperScoringRule_patchMean_crps` via `Statistics.crps`), spatial variogram and its
  CRPS/AE variants (`spatialVariogramCRPS`, `isProperScoringRule_spatialVariogramCRPS` via
  `Statistics.crps`), directed variogram, axes/bisector isotropy pre-rank bounds and zero
  characterization, and anisotropic score propriety.
* Section 4.3 (lines 479–493): wavelet/basis transformations, impropriety of signed center-of-mass
  position difference, and threshold indicator chaining for scoring kernels
  (`thresholdIndicator`,
  `isProperScoringRule_thresholdWeightedKernelScore_thresholdIndicator`).
* Section 5.2 (lines 580–592) and Section 5.4 (lines 704–737): patched energy score, singleton and
  full-domain limiting cases (`patchedEnergyScore_singletons_eq_agg_crps`), $p$-variation score,
  aggregated CRPS of spatial mean (`isProperScoringRule_crpsSpatialMean`,
  `crpsSpatialMean_singletons_eq_agg_crps` via `Statistics.crps`), and aggregated squared error
  of FTE with singleton reduction to aggregated Brier score.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_00650

section PushforwardHelpers

private theorem pushforwardClass_subset {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E']
    {T : E → E'} {ℱ : Set (Measure E)} {𝒢 : Set (Measure E')}
    (h : ∀ F ∈ ℱ, F.map T ∈ 𝒢) : pushforwardClass T ℱ ⊆ 𝒢 := by
  rintro _ ⟨F, hF, rfl⟩; exact h F hF

private theorem map_mem_probMomentClass_of_norm_le {E E' : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup E'] [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E']
    {T : E → E'} (hT : Measurable T) {C : ℝ} (hC : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    {p : ℝ≥0∞} {F : Measure E} (hF : F ∈ probMomentClass p E) :
    F.map T ∈ probMomentClass p E' := by
  refine ⟨map_mem_probClass T hF.1, ?_⟩
  rw [memLp_map_measure_iff aestronglyMeasurable_id hT.aemeasurable]
  exact (hF.2.norm.const_mul C).mono' hT.aestronglyMeasurable (Filter.Eventually.of_forall hC)

private theorem map_mem_probMomentClass_of_bdd {E : Type*} [MeasurableSpace E]
    {T : E → ℝ} (hT : Measurable T) {C : ℝ} (hC : ∀ x, |T x| ≤ C)
    (p : ℝ≥0∞) {F : Measure E} (hF : F ∈ probClass E) :
    F.map T ∈ probMomentClass p ℝ := by
  have : IsProbabilityMeasure F := hF
  refine ⟨map_mem_probClass T hF, ?_⟩
  rw [memLp_map_measure_iff aestronglyMeasurable_id hT.aemeasurable]
  exact MemLp.of_bound hT.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private theorem memLp_norm_pow_of_memLp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {n : ℕ} (hn : 1 ≤ n) {p : ℝ≥0∞} {F : Measure E}
    (hF : MemLp (id : E → E) ((n : ℝ≥0∞) * p) F) :
    MemLp (fun x : E ↦ ‖x‖ ^ n) p F := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow := hF.norm_rpow_div (n : ℝ≥0∞)
  rw [mul_comm, ENNReal.mul_div_cancel_right hn0 (ENNReal.natCast_ne_top n)] at hrpow
  exact hrpow.congr_norm ((continuous_norm.pow n).measurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by simp [ENNReal.toReal_natCast, Real.rpow_natCast])

private theorem map_mem_probMomentClass_of_norm_pow_le {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {n : ℕ} (hn : 1 ≤ n) {T : E → ℝ} (hT : Measurable T)
    {C : ℝ} (hC : ∀ x, |T x| ≤ C * ‖x‖ ^ n) {p : ℝ≥0∞}
    {F : Measure E} (hF : F ∈ probMomentClass ((n : ℝ≥0∞) * p) E) :
    F.map T ∈ probMomentClass p ℝ := by
  refine ⟨map_mem_probClass T hF.1, ?_⟩
  rw [memLp_map_measure_iff aestronglyMeasurable_id hT.aemeasurable]
  exact ((memLp_norm_pow_of_memLp hn hF.2).const_mul C).mono' hT.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private theorem map_mem_probMomentClass_of_norm_rpow_le {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {p r : ℝ} (hp : 0 < p) (hr : 0 < r) {T : E → ℝ} (hT : Measurable T)
    {C : ℝ} (hC : ∀ x, |T x| ≤ C * ‖x‖ ^ p)
    {F : Measure E} (hF : F ∈ probMomentClass (ENNReal.ofReal (r * p)) E) :
    F.map T ∈ probMomentClass (ENNReal.ofReal r) ℝ := by
  refine ⟨map_mem_probClass T hF.1, ?_⟩
  rw [memLp_map_measure_iff aestronglyMeasurable_id hT.aemeasurable]
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hrpow := hF.2.norm_rpow_div (ENNReal.ofReal p)
  rw [ENNReal.ofReal_mul hr.le, ENNReal.mul_div_cancel_right hp0 ENNReal.ofReal_ne_top] at hrpow
  have hrpow' : MemLp (fun x : E ↦ ‖x‖ ^ p) (ENNReal.ofReal r) F :=
    hrpow.congr_norm ((continuous_norm.measurable.pow_const p).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal hp.le])
  exact (hrpow'.const_mul C).mono' hT.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

end PushforwardHelpers

/-! ### Marginal, Pair, and Patch Projections -/

section Projections

/-- Propriety of a univariate scoring rule pulled back along `siteProj s`. -/
theorem isProperScoringRule_siteProj {ι : Type*} [Finite ι] {S : ScoringRule ℝ} (s : ι)
    {ℱ : Set (Measure (EuclideanSpace ℝ ι))}
    (hS : IsProperScoringRule S (pushforwardClass (siteProj s) ℱ)) :
    IsProperScoringRule (transformScoringRule S (siteProj s)) ℱ :=
  isProperScoringRule_transformScoringRule (measurable_siteProj s) hS

/-- Weighted site aggregation $\sum_s w_s S(T_s(F), T_s(\bm{y}))$ preserves propriety. -/
theorem isProperScoringRule_agg_siteProj {ι : Type*} [Fintype ι] {S : ScoringRule ℝ}
    {w : ι → ℝ} (hw : ∀ s, 0 ≤ w s) {ℱ : Set (Measure (EuclideanSpace ℝ ι))}
    (hS : ∀ s, IsProperScoringRule S (pushforwardClass (siteProj s) ℱ)) :
    IsProperScoringRule (fun F y ↦ ∑ s : ι, w s * transformScoringRule S (siteProj s) F y) ℱ :=
  isProperScoringRule_aggregateTransformScoringRule (s := Finset.univ)
    (fun s _ ↦ hw s) (fun s _ ↦ measurable_siteProj s) (fun s _ ↦ hS s)

/-- Unweighted site-projected `univariateSE` on `Grid2D d` equals Euclidean squared error. -/
theorem sum_transformScoringRule_siteProj_univariateSE {d : ℕ}
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    ∑ s : Grid2D d, transformScoringRule univariateSE (siteProj s) F y =
      ‖WithLp.toLp 2 (fun s : Grid2D d ↦ ∫ x, x s ∂F) - y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmean : mean1D (F.map (siteProj s)) = ∫ x, x s ∂F := by
    simpa [mean1D_def, siteProj_apply] using
      integral_map (measurable_siteProj s).aemeasurable aestronglyMeasurable_id
  rw [transformScoringRule_apply, univariateSE_apply, hmean, siteProj_apply,
    PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

/-- Propriety of a bivariate scoring rule pulled back along `pairProj i j`. -/
theorem isProperScoringRule_pairProj {ι : Type*} [Finite ι]
    {S : ScoringRule (EuclideanSpace ℝ (Fin 2))} (i j : ι)
    {ℱ : Set (Measure (EuclideanSpace ℝ ι))}
    (hS : IsProperScoringRule S (pushforwardClass (pairProj i j) ℱ)) :
    IsProperScoringRule (transformScoringRule S (pairProj i j)) ℱ :=
  isProperScoringRule_transformScoringRule (measurable_pairProj i j) hS

/-- Propriety of `bivariatePairScore S w` for nonnegative distinct-pair weights. -/
theorem isProperScoringRule_bivariatePairScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ScoringRule (EuclideanSpace ℝ (Fin 2))} {w : ι → ι → ℝ}
    (hw : ∀ i j, i ≠ j → 0 ≤ w i j) {ℱ : Set (Measure (EuclideanSpace ℝ ι))}
    (hS : ∀ i j, i ≠ j → IsProperScoringRule S (pushforwardClass (pairProj i j) ℱ)) :
    IsProperScoringRule (bivariatePairScore S w) ℱ := by
  have hEq : bivariatePairScore S w = aggregateScoringRule Finset.univ (fun _ ↦ 1) (fun i ↦
      aggregateScoringRule (Finset.univ.erase i) (w i)
        (fun j ↦ transformScoringRule S (pairProj i j))) := by ext F y; simp
  rw [hEq]
  refine isProperScoringRule_aggregateScoringRule (fun _ _ ↦ zero_le_one) fun i _ ↦
    isProperScoringRule_aggregateScoringRule
      (fun j hj ↦ hw i j (Finset.ne_of_mem_erase hj).symm) fun j hj ↦
      isProperScoringRule_pairProj i j (hS i j (Finset.ne_of_mem_erase hj).symm)

private theorem norm_subvectorProj_le {ι : Type*} [Fintype ι] {k : ℕ} (p : Fin k ↪ ι)
    (x : EuclideanSpace ℝ ι) : ‖subvectorProj p x‖ ≤ ‖x‖ := by
  classical
  have hsq : ‖subvectorProj p x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp_rw [subvectorProj_apply]
    rw [← Finset.sum_map Finset.univ p (fun i ↦ ‖x i‖ ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg ‖x i‖
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by linarith)

/-- Pushing forward $\mathcal{P}_q(\mathbb{R}^\iota)$ along `subvectorProj p` preserves
moments. -/
theorem map_subvectorProj_mem_probMomentClass {ι : Type*} [Fintype ι] {k : ℕ} (p : Fin k ↪ ι)
    {q : ℝ≥0∞} {F : Measure (EuclideanSpace ℝ ι)}
    (hF : F ∈ probMomentClass q (EuclideanSpace ℝ ι)) :
    F.map (subvectorProj p) ∈ probMomentClass q (EuclideanSpace ℝ (Fin k)) :=
  map_mem_probMomentClass_of_norm_le (measurable_subvectorProj p)
    (C := 1) (fun x ↦ by simpa using norm_subvectorProj_le p x) hF

/-- Pushing forward $\mathcal{P}_q(\mathbb{R}^{\mathcal{D}})$ along `gridPatchProj P` preserves
moments. -/
theorem map_gridPatchProj_mem_probMomentClass {d : ℕ} (P : Finset (Grid2D d))
    {q : ℝ≥0∞} {F : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hF : F ∈ probMomentClass q (EuclideanSpace ℝ (Grid2D d))) :
    F.map (gridPatchProj P) ∈ probMomentClass q (EuclideanSpace ℝ (Fin P.card)) := by
  rw [funext (gridPatchProj_def P)]
  exact map_subvectorProj_mem_probMomentClass (gridPatchEmb P) hF

/-- Propriety of a $k$-dimensional scoring rule pulled back along `subvectorProj p`. -/
theorem isProperScoringRule_subvectorProj {ι : Type*} [Finite ι] {k : ℕ}
    {S : ScoringRule (EuclideanSpace ℝ (Fin k))} (p : Fin k ↪ ι)
    {ℱ : Set (Measure (EuclideanSpace ℝ ι))}
    (hS : IsProperScoringRule S (pushforwardClass (subvectorProj p) ℱ)) :
    IsProperScoringRule (transformScoringRule S (subvectorProj p)) ℱ :=
  isProperScoringRule_transformScoringRule (measurable_subvectorProj p) hS

/-- Propriety of `patchProjectionScore S patches w` for nonnegative patch weights. -/
theorem isProperScoringRule_patchProjectionScore {ι : Type*} [Finite ι] {k : ℕ}
    {S : ScoringRule (EuclideanSpace ℝ (Fin k))} {patches : Finset (Fin k ↪ ι)}
    {w : (Fin k ↪ ι) → ℝ} (hw : ∀ p ∈ patches, 0 ≤ w p)
    {ℱ : Set (Measure (EuclideanSpace ℝ ι))}
    (hS : ∀ p ∈ patches, IsProperScoringRule S (pushforwardClass (subvectorProj p) ℱ)) :
    IsProperScoringRule (patchProjectionScore S patches w) ℱ := by
  have hEq : patchProjectionScore S patches w =
      aggregateTransformScoringRule patches w subvectorProj S := by ext F y; simp
  rw [hEq]
  exact isProperScoringRule_aggregateTransformScoringRule hw
    (fun p _ ↦ measurable_subvectorProj p) hS

/-- Propriety of a patch scoring rule pulled back along `gridPatchProj P`. -/
theorem isProperScoringRule_gridPatchProj {d : ℕ} (P : Finset (Grid2D d))
    {S : ScoringRule (EuclideanSpace ℝ (Fin P.card))}
    {ℱ : Set (Measure (EuclideanSpace ℝ (Grid2D d)))}
    (hS : IsProperScoringRule S (pushforwardClass (gridPatchProj P) ℱ)) :
    IsProperScoringRule (transformScoringRule S (gridPatchProj P)) ℱ :=
  isProperScoringRule_transformScoringRule (measurable_gridPatchProj P) hS

/-- `gridPatchEmb Finset.univ` is a bijection onto `Grid2D d`. -/
theorem bijective_gridPatchEmb_univ {d : ℕ} :
    Function.Bijective (gridPatchEmb (Finset.univ : Finset (Grid2D d))) := by
  refine ⟨(gridPatchEmb Finset.univ).injective, fun s ↦ ?_⟩
  have hs : s ∈ Finset.univ.map (gridPatchEmb (Finset.univ : Finset (Grid2D d))) := by
    rw [map_univ_gridPatchEmb]; exact Finset.mem_univ s
  rcases Finset.mem_map.mp hs with ⟨r, -, hr⟩
  exact ⟨r, hr⟩

/-- Full-domain patch projection `gridPatchProj Finset.univ` is an Euclidean isometry. -/
theorem norm_gridPatchProj_univ_sub {d : ℕ} (x y : EuclideanSpace ℝ (Grid2D d)) :
    ‖gridPatchProj (Finset.univ : Finset (Grid2D d)) x -
      gridPatchProj (Finset.univ : Finset (Grid2D d)) y‖ = ‖x - y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  simp_rw [PiLp.sub_apply, gridPatchProj_apply]
  rw [← Finset.sum_map Finset.univ (gridPatchEmb (Finset.univ : Finset (Grid2D d)))
    (fun s ↦ ‖x s - y s‖ ^ 2), map_univ_gridPatchEmb]

/-- Full-domain patch projection `gridPatchProj Finset.univ` is injective. -/
theorem injective_gridPatchProj_univ {d : ℕ} :
    Function.Injective (gridPatchProj (Finset.univ : Finset (Grid2D d))) := fun x y hxy ↦
  sub_eq_zero.mp <| norm_eq_zero.mp <| by
    rw [← norm_gridPatchProj_univ_sub x y, hxy, sub_self, norm_zero]

end Projections

/-! ### Patch Summary Statistics and Pushforward Moment Preservation -/

section PatchSummaryStatistics

variable {ι : Type*}

/-- On any nonempty patch `P`, `patchTotal P x = P.card * patchMean P x`. -/
theorem patchTotal_eq_card_mul_patchMean {P : Finset ι} (hP : P.Nonempty)
    (x : EuclideanSpace ℝ ι) : patchTotal P x = (P.card : ℝ) * patchMean P x := by
  rw [patchTotal_apply, patchMean_apply, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hP.card_ne_zero), one_mul]

/-- Singleton evaluation of `patchMean`. -/
@[grind =]
theorem patchMean_singleton (i : ι) (x : EuclideanSpace ℝ ι) : patchMean {i} x = x i := by simp

/-- Singleton evaluation of `patchTotal`. -/
@[grind =]
theorem patchTotal_singleton (i : ι) (x : EuclideanSpace ℝ ι) : patchTotal {i} x = x i := by simp

/-- Singleton evaluation of `patchMin`. -/
@[grind =]
theorem patchMin_singleton (i : ι) {hP : ({i} : Finset ι).Nonempty} (x : EuclideanSpace ℝ ι) :
    patchMin {i} hP x = x i := by simp

/-- Singleton evaluation of `patchMax`. -/
@[grind =]
theorem patchMax_singleton (i : ι) {hP : ({i} : Finset ι).Nonempty} (x : EuclideanSpace ℝ ι) :
    patchMax {i} hP x = x i := by simp

/-- Singleton evaluation of `patchVariance`. -/
@[grind =]
theorem patchVariance_singleton (i : ι) (x : EuclideanSpace ℝ ι) : patchVariance {i} x = 0 := by
  simp

/-- Nonnegativity of `patchVariance P x`. -/
theorem patchVariance_nonneg (P : Finset ι) (x : EuclideanSpace ℝ ι) : 0 ≤ patchVariance P x := by
  rw [patchVariance_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The first raw patch moment `patchMoment 1 P` coincides with `patchMean P`. -/
@[grind =]
theorem patchMoment_one_eq_patchMean (P : Finset ι) (x : EuclideanSpace ℝ ι) :
    patchMoment 1 P x = patchMean P x := by simp

/-- Singleton evaluation of `patchFTE`. -/
@[grind =]
theorem patchFTE_singleton (i : ι) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    patchFTE {i} t x = (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) (x i) := by simp

/-- Nonnegativity of `patchFTE P t x`. -/
theorem patchFTE_nonneg (P : Finset ι) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ patchFTE P t x := by
  rw [patchFTE_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (x i))

/-- Upper bound `patchFTE P t x ≤ 1`. -/
theorem patchFTE_le_one (P : Finset ι) (t : ℝ) (x : EuclideanSpace ℝ ι) : patchFTE P t x ≤ 1 := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · rw [patchFTE_apply]
    have hsum : ∑ i ∈ P, (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) (x i) ≤ (P.card : ℝ) := by
      calc ∑ i ∈ P, (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) (x i)
          ≤ ∑ _ ∈ P, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            by_cases hx : x i ∈ Set.Ici t <;> simp [hx]
        _ = (P.card : ℝ) := by simp
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hP.card_ne_zero))

private theorem abs_patchMean_le_norm [Fintype ι] (P : Finset ι) (x : EuclideanSpace ℝ ι) :
    |patchMean P x| ≤ ‖x‖ := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · rw [patchMean_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsum : |∑ i ∈ P, x i| ≤ (P.card : ℝ) * ‖x‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le x i).trans_eq (by simp)
    calc (P.card : ℝ)⁻¹ * |∑ i ∈ P, x i|
        ≤ (P.card : ℝ)⁻¹ * ((P.card : ℝ) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ‖x‖ := by
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hP.card_ne_zero), one_mul]

/-- Pushing forward $\mathcal{P}_p(\mathbb{R}^\iota)$ along `patchMean P` preserves moments. -/
theorem map_patchMean_mem_probMomentClass [Fintype ι] (P : Finset ι) {p : ℝ≥0∞}
    {F : Measure (EuclideanSpace ℝ ι)} (hF : F ∈ probMomentClass p (EuclideanSpace ℝ ι)) :
    F.map (patchMean P) ∈ probMomentClass p ℝ :=
  map_mem_probMomentClass_of_norm_le (measurable_patchMean P)
    (C := 1) (fun x ↦ by simpa [Real.norm_eq_abs] using abs_patchMean_le_norm P x) hF

/-- Pushing forward $\mathcal{P}_p(\mathbb{R}^\iota)$ along `patchTotal P` preserves moments. -/
theorem map_patchTotal_mem_probMomentClass [Fintype ι] (P : Finset ι) {p : ℝ≥0∞}
    {F : Measure (EuclideanSpace ℝ ι)} (hF : F ∈ probMomentClass p (EuclideanSpace ℝ ι)) :
    F.map (patchTotal P) ∈ probMomentClass p ℝ :=
  map_mem_probMomentClass_of_norm_le (measurable_patchTotal P) (C := (P.card : ℝ))
    (fun x ↦ by
      rw [Real.norm_eq_abs, patchTotal_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le x i).trans_eq (by simp)) hF

/-- Pushing forward $\mathcal{P}_p(\mathbb{R}^\iota)$ along `patchMin P hP` preserves moments. -/
theorem map_patchMin_mem_probMomentClass [Fintype ι] (P : Finset ι) (hP : P.Nonempty)
    {p : ℝ≥0∞} {F : Measure (EuclideanSpace ℝ ι)}
    (hF : F ∈ probMomentClass p (EuclideanSpace ℝ ι)) :
    F.map (patchMin P hP) ∈ probMomentClass p ℝ := by
  refine map_mem_probMomentClass_of_norm_le (measurable_patchMin P hP) (C := 1) (fun x ↦ ?_) hF
  rw [Real.norm_eq_abs, one_mul, patchMin_apply, abs_le]
  rcases hP with ⟨i₀, hi₀⟩
  exact ⟨Finset.le_inf' ⟨i₀, hi₀⟩ _ fun i _ ↦ neg_le_of_abs_le (PiLp.norm_apply_le x i),
    (Finset.inf'_le (fun i ↦ x i) hi₀).trans ((le_abs_self _).trans (PiLp.norm_apply_le x i₀))⟩

/-- Pushing forward $\mathcal{P}_p(\mathbb{R}^\iota)$ along `patchMax P hP` preserves moments. -/
theorem map_patchMax_mem_probMomentClass [Fintype ι] (P : Finset ι) (hP : P.Nonempty)
    {p : ℝ≥0∞} {F : Measure (EuclideanSpace ℝ ι)}
    (hF : F ∈ probMomentClass p (EuclideanSpace ℝ ι)) :
    F.map (patchMax P hP) ∈ probMomentClass p ℝ := by
  refine map_mem_probMomentClass_of_norm_le (measurable_patchMax P hP) (C := 1) (fun x ↦ ?_) hF
  rw [Real.norm_eq_abs, one_mul, patchMax_apply, abs_le]
  rcases hP with ⟨i₀, hi₀⟩
  exact ⟨(neg_le_of_abs_le (PiLp.norm_apply_le x i₀)).trans (Finset.le_sup' (fun i ↦ x i) hi₀),
    Finset.sup'_le ⟨i₀, hi₀⟩ _ fun i _ ↦ (le_abs_self _).trans (PiLp.norm_apply_le x i)⟩

/-- Pushing forward any probability measure along `patchFTE P t` yields finite $p$-th moments. -/
theorem map_patchFTE_mem_probMomentClass [Finite ι] (P : Finset ι) (t : ℝ) (p : ℝ≥0∞)
    {F : Measure (EuclideanSpace ℝ ι)} (hF : F ∈ probClass (EuclideanSpace ℝ ι)) :
    F.map (patchFTE P t) ∈ probMomentClass p ℝ :=
  map_mem_probMomentClass_of_bdd (measurable_patchFTE P t)
    (C := 1)
    (fun x ↦ abs_le.mpr ⟨by linarith [patchFTE_nonneg P t x], patchFTE_le_one P t x⟩) p hF

/-- Pushing forward $\mathcal{P}_{2p}(\mathbb{R}^\iota)$ along `patchVariance P` lands in
$\mathcal{P}_p(\mathbb{R})$. -/
theorem map_patchVariance_mem_probMomentClass [Fintype ι] (P : Finset ι) {p : ℝ≥0∞}
    {F : Measure (EuclideanSpace ℝ ι)} (hF : F ∈ probMomentClass (2 * p) (EuclideanSpace ℝ ι)) :
    F.map (patchVariance P) ∈ probMomentClass p ℝ := by
  refine map_mem_probMomentClass_of_norm_pow_le (n := 2) (by omega)
    (measurable_patchVariance P) (C := 4) (fun x ↦ ?_) (by simpa using hF)
  rw [abs_of_nonneg (patchVariance_nonneg P x)]
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · rw [patchVariance_apply]
    have hsum : ∑ i ∈ P, (x i - patchMean P x) ^ 2 ≤ (P.card : ℝ) * (4 * ‖x‖ ^ 2) := by
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have h1 : |x i - patchMean P x| ≤ 2 * ‖x‖ :=
        (abs_sub _ _).trans <|
          (add_le_add (PiLp.norm_apply_le x i) (abs_patchMean_le_norm P x)).trans_eq (by ring)
      nlinarith [abs_le.mp h1]
    calc (P.card : ℝ)⁻¹ * ∑ i ∈ P, (x i - patchMean P x) ^ 2
        ≤ (P.card : ℝ)⁻¹ * ((P.card : ℝ) * (4 * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 4 * ‖x‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hP.card_ne_zero), one_mul]

/-- Pushing forward $\mathcal{P}_{np}(\mathbb{R}^\iota)$ along `patchMoment n P` ($n \ge 1$) lands
in $\mathcal{P}_p(\mathbb{R})$. -/
theorem map_patchMoment_mem_probMomentClass [Fintype ι] {n : ℕ} (hn : 1 ≤ n) (P : Finset ι)
    {p : ℝ≥0∞} {F : Measure (EuclideanSpace ℝ ι)}
    (hF : F ∈ probMomentClass ((n : ℝ≥0∞) * p) (EuclideanSpace ℝ ι)) :
    F.map (patchMoment n P) ∈ probMomentClass p ℝ := by
  refine map_mem_probMomentClass_of_norm_pow_le hn (measurable_patchMoment n P)
    (C := 1) (fun x ↦ ?_) hF
  rw [one_mul]
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · rw [patchMoment_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsum : |∑ i ∈ P, x i ^ n| ≤ (P.card : ℝ) * ‖x‖ ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x i) n
    calc (P.card : ℝ)⁻¹ * |∑ i ∈ P, x i ^ n|
        ≤ (P.card : ℝ)⁻¹ * ((P.card : ℝ) * ‖x‖ ^ n) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ‖x‖ ^ n := by
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hP.card_ne_zero), one_mul]

/-- Propriety of any univariate scoring rule pulled back along `patchMean P` on
$\mathcal{P}_p$. -/
theorem isProperScoringRule_patchMean [Fintype ι] (P : Finset ι) {p : ℝ≥0∞} {S : ScoringRule ℝ}
    (hS : IsProperScoringRule S (probMomentClass p ℝ)) :
    IsProperScoringRule (transformScoringRule S (patchMean P))
      (probMomentClass p (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_transformScoringRule (measurable_patchMean P)
    (hS.mono <| pushforwardClass_subset fun _ hF ↦ map_patchMean_mem_probMomentClass P hF)

/-- Propriety of `univariateSE` transformed by `patchMean P` on $\mathcal{P}_2$. -/
theorem isProperScoringRule_patchMean_univariateSE [Fintype ι] (P : Finset ι) :
    IsProperScoringRule (transformScoringRule univariateSE (patchMean P))
      (probMomentClass 2 (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_patchMean P isProperScoringRule_univariateSE

/-- Propriety of `absoluteErrorScore` transformed by `patchMean P` on $\mathcal{P}_1$. -/
theorem isProperScoringRule_patchMean_absoluteErrorScore [Fintype ι] (P : Finset ι) :
    IsProperScoringRule (transformScoringRule absoluteErrorScore (patchMean P))
      (probMomentClass 1 (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_patchMean P isProperScoringRule_absoluteErrorScore

/-- Propriety of `Statistics.crps` transformed by `patchMean P` on $\mathcal{P}_1$. -/
theorem isProperScoringRule_patchMean_crps [Fintype ι] (P : Finset ι) :
    IsProperScoringRule (transformScoringRule Statistics.crps (patchMean P))
      (probMomentClass 1 (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_patchMean P isProperScoringRule_crps

/-- Propriety of any univariate scoring rule pulled back along `patchTotal P` on
$\mathcal{P}_p$. -/
theorem isProperScoringRule_patchTotal [Fintype ι] (P : Finset ι) {p : ℝ≥0∞} {S : ScoringRule ℝ}
    (hS : IsProperScoringRule S (probMomentClass p ℝ)) :
    IsProperScoringRule (transformScoringRule S (patchTotal P))
      (probMomentClass p (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_transformScoringRule (measurable_patchTotal P)
    (hS.mono <| pushforwardClass_subset fun _ hF ↦ map_patchTotal_mem_probMomentClass P hF)

/-- Propriety of `univariateSE` transformed by `patchTotal P` on $\mathcal{P}_2$. -/
theorem isProperScoringRule_patchTotal_univariateSE [Fintype ι] (P : Finset ι) :
    IsProperScoringRule (transformScoringRule univariateSE (patchTotal P))
      (probMomentClass 2 (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_patchTotal P isProperScoringRule_univariateSE

/-- Propriety of any univariate scoring rule pulled back along `patchMin P hP`. -/
theorem isProperScoringRule_patchMin [Fintype ι] (P : Finset ι) (hP : P.Nonempty) {p : ℝ≥0∞}
    {S : ScoringRule ℝ} (hS : IsProperScoringRule S (probMomentClass p ℝ)) :
    IsProperScoringRule (transformScoringRule S (patchMin P hP))
      (probMomentClass p (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_transformScoringRule (measurable_patchMin P hP)
    (hS.mono <| pushforwardClass_subset fun _ hF ↦ map_patchMin_mem_probMomentClass P hP hF)

/-- Propriety of any univariate scoring rule pulled back along `patchMax P hP`. -/
theorem isProperScoringRule_patchMax [Fintype ι] (P : Finset ι) (hP : P.Nonempty) {p : ℝ≥0∞}
    {S : ScoringRule ℝ} (hS : IsProperScoringRule S (probMomentClass p ℝ)) :
    IsProperScoringRule (transformScoringRule S (patchMax P hP))
      (probMomentClass p (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_transformScoringRule (measurable_patchMax P hP)
    (hS.mono <| pushforwardClass_subset fun _ hF ↦ map_patchMax_mem_probMomentClass P hP hF)

/-- Propriety of any univariate scoring rule pulled back along `patchVariance P` on
$\mathcal{P}_{2p}$. -/
theorem isProperScoringRule_patchVariance [Fintype ι] (P : Finset ι) {p : ℝ≥0∞}
    {S : ScoringRule ℝ} (hS : IsProperScoringRule S (probMomentClass p ℝ)) :
    IsProperScoringRule (transformScoringRule S (patchVariance P))
      (probMomentClass (2 * p) (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_transformScoringRule (measurable_patchVariance P)
    (hS.mono <| pushforwardClass_subset fun _ hF ↦ map_patchVariance_mem_probMomentClass P hF)

/-- Propriety of any univariate scoring rule pulled back along `patchMoment n P` ($n \ge 1$) on
$\mathcal{P}_{np}$. -/
theorem isProperScoringRule_patchMoment [Fintype ι] {n : ℕ} (hn : 1 ≤ n) (P : Finset ι)
    {p : ℝ≥0∞} {S : ScoringRule ℝ} (hS : IsProperScoringRule S (probMomentClass p ℝ)) :
    IsProperScoringRule (transformScoringRule S (patchMoment n P))
      (probMomentClass ((n : ℝ≥0∞) * p) (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_transformScoringRule (measurable_patchMoment n P)
    (hS.mono <| pushforwardClass_subset fun _ hF ↦ map_patchMoment_mem_probMomentClass hn P hF)

/-- Propriety of any univariate scoring rule pulled back along `patchFTE P t` on $\mathcal{P}$. -/
theorem isProperScoringRule_patchFTE [Finite ι] (P : Finset ι) (t : ℝ) {p : ℝ≥0∞}
    {S : ScoringRule ℝ} (hS : IsProperScoringRule S (probMomentClass p ℝ)) :
    IsProperScoringRule (transformScoringRule S (patchFTE P t))
      (probClass (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_transformScoringRule (measurable_patchFTE P t)
    (hS.mono <| pushforwardClass_subset fun _ hF ↦ map_patchFTE_mem_probMomentClass P t p hF)

/-- Propriety of `brierThresholdScore u` transformed by `patchFTE P t` on $\mathcal{P}$. -/
theorem isProperScoringRule_patchFTE_brierThresholdScore [Finite ι] (P : Finset ι) (t u : ℝ) :
    IsProperScoringRule (transformScoringRule (brierThresholdScore u) (patchFTE P t))
      (probClass (EuclideanSpace ℝ ι)) :=
  isProperScoringRule_transformScoringRule (measurable_patchFTE P t)
    ((isProperScoringRule_brierThresholdScore u).mono (pushforwardClass_probClass_subset _))

end PatchSummaryStatistics

/-! ### Spatial Variogram, Directed Variogram, Isotropy & Anisotropic Scores -/

section SpatialVariogramAndAnisotropy

/-- Representation of `spatialVariogramScore` via transformed `univariateSE`. -/
theorem spatialVariogramScore_eq_sum_transform_univariateSE {d : ℕ} (p : ℝ)
    (w : Grid2D d → Grid2D d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    spatialVariogramScore p w F y =
      ∑ s : Grid2D d, ∑ s' : Grid2D d,
        w s s' * transformScoringRule univariateSE (spatialVariogramTransform p s s') F y := by
  rw [spatialVariogramScore_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  have hmean : mean1D (F.map (spatialVariogramTransform p s s')) =
      ∫ x, |x s - x s'| ^ p ∂F := by
    simpa [mean1D_def, spatialVariogramTransform_apply] using
      integral_map (measurable_spatialVariogramTransform p s s').aemeasurable
        aestronglyMeasurable_id
  rw [transformScoringRule_apply, univariateSE_apply, hmean, spatialVariogramTransform_apply]

private theorem map_spatialVariogramTransform_mem_probMomentClass {d : ℕ} {p r : ℝ}
    (hp : 0 < p) (hr : 0 < r) (s s' : Grid2D d)
    {F : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hF : F ∈ probMomentClass (ENNReal.ofReal (r * p)) (EuclideanSpace ℝ (Grid2D d))) :
    F.map (spatialVariogramTransform p s s') ∈ probMomentClass (ENNReal.ofReal r) ℝ := by
  refine map_mem_probMomentClass_of_norm_rpow_le hp hr
    (measurable_spatialVariogramTransform p s s') (C := 2 ^ p) (fun x ↦ ?_) hF
  rw [spatialVariogramTransform_apply, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  have hle : |x s - x s'| ≤ 2 * ‖x‖ :=
    (abs_sub _ _).trans <|
      (add_le_add (PiLp.norm_apply_le x s) (PiLp.norm_apply_le x s')).trans_eq (by ring)
  exact (Real.rpow_le_rpow (abs_nonneg _) hle hp.le).trans_eq
    (Real.mul_rpow zero_le_two (norm_nonneg x))

/-- Propriety of `spatialVariogramScore p w` on $\mathcal{P}_{2p}(\mathbb{R}^{\mathcal{D}})$. -/
theorem isProperScoringRule_spatialVariogramScore {d : ℕ} {p : ℝ} (hp : 0 < p)
    {w : Grid2D d → Grid2D d → ℝ} (hw : ∀ s s', 0 ≤ w s s') :
    IsProperScoringRule (spatialVariogramScore p w)
      (probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Grid2D d))) := by
  have hEq : spatialVariogramScore p w = aggregateScoringRule Finset.univ (fun _ ↦ 1) (fun s ↦
      aggregateTransformScoringRule Finset.univ (w s)
        (fun s' ↦ spatialVariogramTransform p s s') univariateSE) := by
    ext F y; rw [spatialVariogramScore_eq_sum_transform_univariateSE]; simp
  rw [hEq]
  refine isProperScoringRule_aggregateScoringRule (fun _ _ ↦ zero_le_one) fun s _ ↦
    isProperScoringRule_aggregateTransformScoringRule (fun s' _ ↦ hw s s')
      (fun s' _ ↦ measurable_spatialVariogramTransform p s s') fun s' _ ↦
      isProperScoringRule_univariateSE.mono (pushforwardClass_subset fun _ hF ↦ ?_)
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  simpa [h2] using map_spatialVariogramTransform_mem_probMomentClass hp zero_lt_two s s' hF

/-- Spatial CRPS-based variogram scoring rule over pairwise grid differences. -/
noncomputable def spatialVariogramCRPS {d : ℕ} (p : ℝ) (w : Grid2D d → Grid2D d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) : ℝ :=
  ∑ s : Grid2D d, ∑ s' : Grid2D d,
    w s s' * transformScoringRule Statistics.crps (spatialVariogramTransform p s s') F y

/-- Unfolding lemma for `spatialVariogramCRPS`. -/
theorem spatialVariogramCRPS_def {d : ℕ} (p : ℝ) (w : Grid2D d → Grid2D d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    spatialVariogramCRPS p w F y =
      ∑ s : Grid2D d, ∑ s' : Grid2D d,
        w s s' * transformScoringRule Statistics.crps
          (spatialVariogramTransform p s s') F y := by rfl

/-- Pointwise evaluation of `spatialVariogramCRPS`. -/
@[simp, grind =]
theorem spatialVariogramCRPS_apply {d : ℕ} (p : ℝ) (w : Grid2D d → Grid2D d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    spatialVariogramCRPS p w F y =
      ∑ s : Grid2D d, ∑ s' : Grid2D d,
        w s s' * transformScoringRule Statistics.crps
          (spatialVariogramTransform p s s') F y := by rfl

/-- Propriety of `spatialVariogramCRPS p w` on $\mathcal{P}_p(\mathbb{R}^{\mathcal{D}})$. -/
theorem isProperScoringRule_spatialVariogramCRPS {d : ℕ} {p : ℝ} (hp : 0 < p)
    {w : Grid2D d → Grid2D d → ℝ} (hw : ∀ s s', 0 ≤ w s s') :
    IsProperScoringRule (spatialVariogramCRPS p w)
      (probMomentClass (ENNReal.ofReal p) (EuclideanSpace ℝ (Grid2D d))) := by
  have hEq : spatialVariogramCRPS p w = aggregateScoringRule Finset.univ (fun _ ↦ 1) (fun s ↦
      aggregateTransformScoringRule Finset.univ (w s)
        (fun s' ↦ spatialVariogramTransform p s s') Statistics.crps) := by ext F y; simp
  rw [hEq]
  refine isProperScoringRule_aggregateScoringRule (fun _ _ ↦ zero_le_one) fun s _ ↦
    isProperScoringRule_aggregateTransformScoringRule (fun s' _ ↦ hw s s')
      (fun s' _ ↦ measurable_spatialVariogramTransform p s s') fun s' _ ↦
      isProperScoringRule_crps.mono (pushforwardClass_subset fun _ hF ↦ ?_)
  simpa using map_spatialVariogramTransform_mem_probMomentClass hp zero_lt_one s s'
    (by simpa using hF)

/-- Spatial absolute-error-based variogram scoring rule over pairwise grid differences. -/
noncomputable def spatialVariogramAE {d : ℕ} (p : ℝ) (w : Grid2D d → Grid2D d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) : ℝ :=
  ∑ s : Grid2D d, ∑ s' : Grid2D d,
    w s s' * transformScoringRule absoluteErrorScore (spatialVariogramTransform p s s') F y

/-- Unfolding lemma for `spatialVariogramAE`. -/
theorem spatialVariogramAE_def {d : ℕ} (p : ℝ) (w : Grid2D d → Grid2D d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    spatialVariogramAE p w F y =
      ∑ s : Grid2D d, ∑ s' : Grid2D d,
        w s s' * transformScoringRule absoluteErrorScore (spatialVariogramTransform p s s') F y :=
  by rfl

/-- Pointwise evaluation of `spatialVariogramAE`. -/
@[simp, grind =]
theorem spatialVariogramAE_apply {d : ℕ} (p : ℝ) (w : Grid2D d → Grid2D d → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    spatialVariogramAE p w F y =
      ∑ s : Grid2D d, ∑ s' : Grid2D d,
        w s s' * transformScoringRule absoluteErrorScore (spatialVariogramTransform p s s') F y :=
  by rfl

/-- Propriety of `spatialVariogramAE p w` on $\mathcal{P}_p(\mathbb{R}^{\mathcal{D}})$. -/
theorem isProperScoringRule_spatialVariogramAE {d : ℕ} {p : ℝ} (hp : 0 < p)
    {w : Grid2D d → Grid2D d → ℝ} (hw : ∀ s s', 0 ≤ w s s') :
    IsProperScoringRule (spatialVariogramAE p w)
      (probMomentClass (ENNReal.ofReal p) (EuclideanSpace ℝ (Grid2D d))) := by
  have hEq : spatialVariogramAE p w = aggregateScoringRule Finset.univ (fun _ ↦ 1) (fun s ↦
      aggregateTransformScoringRule Finset.univ (w s)
        (fun s' ↦ spatialVariogramTransform p s s') absoluteErrorScore) := by ext F y; simp
  rw [hEq]
  refine isProperScoringRule_aggregateScoringRule (fun _ _ ↦ zero_le_one) fun s _ ↦
    isProperScoringRule_aggregateTransformScoringRule (fun s' _ ↦ hw s s')
      (fun s' _ ↦ measurable_spatialVariogramTransform p s s') fun s' _ ↦
      isProperScoringRule_absoluteErrorScore.mono (pushforwardClass_subset fun _ hF ↦ ?_)
  simpa using map_spatialVariogramTransform_mem_probMomentClass hp zero_lt_one s s'
    (by simpa using hF)

/-- Nonnegativity of `directedVariogram p h x`. -/
theorem directedVariogram_nonneg {d : ℕ} (p : ℝ) (h : ℤ × ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) : 0 ≤ directedVariogram p h x := by
  rw [directedVariogram_apply]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)

private theorem directedVariogram_eq_zero_of_card_eq_zero {d : ℕ} {p : ℝ} {h : ℤ × ℤ}
    (hc : ((validGridShifts d h).card : ℝ) = 0) (x : EuclideanSpace ℝ (Grid2D d)) :
    directedVariogram p h x = 0 := by
  rw [directedVariogram_apply, hc, mul_zero, inv_zero, zero_mul]

private theorem isotropyRatio_nonpos (a b : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    -(a - b) ^ 2 / (2 * a ^ 2 / c₁ + 2 * b ^ 2 / c₂) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (add_nonneg (div_nonneg (by positivity) hc₁) (div_nonneg (by positivity) hc₂))

private theorem isotropyRatio_ge_neg_half {a b c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ha0 : c₁ = 0 → a = 0) (hb0 : c₂ = 0 → b = 0) :
    -((c₁ + c₂) / 2) ≤ -(a - b) ^ 2 / (2 * a ^ 2 / c₁ + 2 * b ^ 2 / c₂) := by
  rcases hc₁.eq_or_lt with rfl | hc₁_pos
  · rw [ha0 rfl]
    by_cases hb : b = 0
    · subst hb; simp; linarith
    · rcases hc₂.eq_or_lt with rfl | hc₂_pos
      · exact absurd (hb0 rfl) hb
      · have hne : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
        field_simp [hc₂_pos.ne', hne]; linarith
  · rcases hc₂.eq_or_lt with rfl | hc₂_pos
    · rw [hb0 rfl]
      by_cases ha : a = 0
      · subst ha; simp; linarith
      · have hne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
        field_simp [hc₁_pos.ne', hne]; linarith
    · set D : ℝ := 2 * a ^ 2 / c₁ + 2 * b ^ 2 / c₂
      have hD_nn : 0 ≤ D :=
        add_nonneg (div_nonneg (by positivity) hc₁_pos.le) (div_nonneg (by positivity) hc₂_pos.le)
      rcases hD_nn.eq_or_lt with hD0 | hD_pos
      · rw [← hD0, div_zero]; linarith
      · rw [le_div_iff₀ hD_pos]
        have hid : D * ((c₁ + c₂) / 2) - (a - b) ^ 2 = (c₂ * a + c₁ * b) ^ 2 / (c₁ * c₂) := by
          dsimp only [D]; field_simp [hc₁_pos.ne', hc₂_pos.ne']; ring
        linarith [show 0 ≤ (c₂ * a + c₁ * b) ^ 2 / (c₁ * c₂) by positivity]

private theorem isotropyRatio_eq_zero_iff (a b : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    -(a - b) ^ 2 / (2 * a ^ 2 / c₁ + 2 * b ^ 2 / c₂) = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  rcases div_eq_zero_iff.mp h with hnum | hden
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp hnum))
  · have h1 : 0 ≤ 2 * a ^ 2 / c₁ := div_nonneg (by positivity) hc₁.le
    have h2 : 0 ≤ 2 * b ^ 2 / c₂ := div_nonneg (by positivity) hc₂.le
    have ha0 : a = 0 := by
      rcases div_eq_zero_iff.mp (by linarith : 2 * a ^ 2 / c₁ = 0) with h0 | hc
      · exact sq_eq_zero_iff.mp (by linarith)
      · exact absurd hc hc₁.ne'
    have hb0 : b = 0 := by
      rcases div_eq_zero_iff.mp (by linarith : 2 * b ^ 2 / c₂ = 0) with h0 | hc
      · exact sq_eq_zero_iff.mp (by linarith)
      · exact absurd hc hc₂.ne'
    exact ha0.trans hb0.symm

/-- `axesIsotropyTransform p h x` is everywhere nonpositive. -/
theorem axesIsotropyTransform_nonpos {d : ℕ} (p : ℝ) (h : ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) : axesIsotropyTransform p h x ≤ 0 := by
  rw [axesIsotropyTransform_apply]
  exact isotropyRatio_nonpos _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Lower bound `-(|𝒟((h, 0))| + |𝒟((0, h))|) / 2 ≤ axesIsotropyTransform p h x`. -/
theorem axesIsotropyTransform_ge_neg_half_card {d : ℕ} (p : ℝ) (h : ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    -(((validGridShifts d (h, 0)).card + (validGridShifts d (0, h)).card : ℝ) / 2) ≤
      axesIsotropyTransform p h x := by
  rw [axesIsotropyTransform_apply]
  exact isotropyRatio_ge_neg_half (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (fun hc ↦ directedVariogram_eq_zero_of_card_eq_zero hc x)
    (fun hc ↦ directedVariogram_eq_zero_of_card_eq_zero hc x)

/-- When both axis shift domains are nonempty, `axesIsotropyTransform p h x = 0` iff the
horizontal and vertical directed variograms coincide. -/
theorem axesIsotropyTransform_eq_zero_iff {d : ℕ} (p : ℝ) {h : ℤ}
    (h1 : (validGridShifts d (h, 0)).Nonempty) (h2 : (validGridShifts d (0, h)).Nonempty)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    axesIsotropyTransform p h x = 0 ↔
      directedVariogram p (h, 0) x = directedVariogram p (0, h) x := by
  rw [axesIsotropyTransform_apply]
  exact isotropyRatio_eq_zero_iff _ _
    (Nat.cast_pos.mpr h1.card_pos) (Nat.cast_pos.mpr h2.card_pos)

/-- `bisectorIsotropyTransform p h x` is everywhere nonpositive. -/
theorem bisectorIsotropyTransform_nonpos {d : ℕ} (p : ℝ) (h : ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) : bisectorIsotropyTransform p h x ≤ 0 := by
  rw [bisectorIsotropyTransform_apply]
  exact isotropyRatio_nonpos _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Lower bound `-(|𝒟((h, h))| + |𝒟((-h, h))|) / 2 ≤ bisectorIsotropyTransform p h x`. -/
theorem bisectorIsotropyTransform_ge_neg_half_card {d : ℕ} (p : ℝ) (h : ℤ)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    -(((validGridShifts d (h, h)).card + (validGridShifts d (-h, h)).card : ℝ) / 2) ≤
      bisectorIsotropyTransform p h x := by
  rw [bisectorIsotropyTransform_apply]
  exact isotropyRatio_ge_neg_half (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (fun hc ↦ directedVariogram_eq_zero_of_card_eq_zero hc x)
    (fun hc ↦ directedVariogram_eq_zero_of_card_eq_zero hc x)

/-- When both bisector shift domains are nonempty, `bisectorIsotropyTransform p h x = 0` iff the
first- and second-bisector directed variograms coincide. -/
theorem bisectorIsotropyTransform_eq_zero_iff {d : ℕ} (p : ℝ) {h : ℤ}
    (h1 : (validGridShifts d (h, h)).Nonempty) (h2 : (validGridShifts d (-h, h)).Nonempty)
    (x : EuclideanSpace ℝ (Grid2D d)) :
    bisectorIsotropyTransform p h x = 0 ↔
      directedVariogram p (h, h) x = directedVariogram p (-h, h) x := by
  rw [bisectorIsotropyTransform_apply]
  exact isotropyRatio_eq_zero_iff _ _
    (Nat.cast_pos.mpr h1.card_pos) (Nat.cast_pos.mpr h2.card_pos)

/-- Boundedness of `axesIsotropyTransform p h` implies finite $q$-th pushforward moments. -/
theorem map_axesIsotropyTransform_mem_probMomentClass {d : ℕ} (p : ℝ) (h : ℤ) (q : ℝ≥0∞)
    {F : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hF : F ∈ probClass (EuclideanSpace ℝ (Grid2D d))) :
    F.map (axesIsotropyTransform p h) ∈ probMomentClass q ℝ :=
  map_mem_probMomentClass_of_bdd (measurable_axesIsotropyTransform p h)
    (C := ((validGridShifts d (h, 0)).card + (validGridShifts d (0, h)).card : ℝ) / 2)
    (fun x ↦ abs_le.mpr ⟨axesIsotropyTransform_ge_neg_half_card p h x,
      (axesIsotropyTransform_nonpos p h x).trans (by positivity)⟩) q hF

/-- Boundedness of `bisectorIsotropyTransform p h` implies finite $q$-th pushforward moments. -/
theorem map_bisectorIsotropyTransform_mem_probMomentClass {d : ℕ} (p : ℝ) (h : ℤ) (q : ℝ≥0∞)
    {F : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hF : F ∈ probClass (EuclideanSpace ℝ (Grid2D d))) :
    F.map (bisectorIsotropyTransform p h) ∈ probMomentClass q ℝ :=
  map_mem_probMomentClass_of_bdd (measurable_bisectorIsotropyTransform p h)
    (C := ((validGridShifts d (h, h)).card + (validGridShifts d (-h, h)).card : ℝ) / 2)
    (fun x ↦ abs_le.mpr ⟨bisectorIsotropyTransform_ge_neg_half_card p h x,
      (bisectorIsotropyTransform_nonpos p h x).trans (by positivity)⟩) q hF

/-- Propriety of `anisotropicScoreSingle (axesIsotropyTransform p h)` on $\mathcal{P}$. -/
theorem isProperScoringRule_anisotropicScoreSingle_axes {d : ℕ} (p : ℝ) (h : ℤ) :
    IsProperScoringRule (anisotropicScoreSingle (axesIsotropyTransform (d := d) p h))
      (probClass (EuclideanSpace ℝ (Grid2D d))) := by
  have hEq : anisotropicScoreSingle (axesIsotropyTransform (d := d) p h) =
      transformScoringRule univariateSE (axesIsotropyTransform p h) := by ext F y; simp
  rw [hEq]
  exact isProperScoringRule_transformScoringRule (measurable_axesIsotropyTransform p h)
    (isProperScoringRule_univariateSE.mono <|
      pushforwardClass_subset fun _ hF ↦ map_axesIsotropyTransform_mem_probMomentClass p h 2 hF)

/-- Propriety of `anisotropicScoreSingle (bisectorIsotropyTransform p h)` on $\mathcal{P}$. -/
theorem isProperScoringRule_anisotropicScoreSingle_bisector {d : ℕ} (p : ℝ) (h : ℤ) :
    IsProperScoringRule (anisotropicScoreSingle (bisectorIsotropyTransform (d := d) p h))
      (probClass (EuclideanSpace ℝ (Grid2D d))) := by
  have hEq : anisotropicScoreSingle (bisectorIsotropyTransform (d := d) p h) =
      transformScoringRule univariateSE (bisectorIsotropyTransform p h) := by ext F y; simp
  rw [hEq]
  exact isProperScoringRule_transformScoringRule (measurable_bisectorIsotropyTransform p h)
    (isProperScoringRule_univariateSE.mono <| pushforwardClass_subset fun _ hF ↦
      map_bisectorIsotropyTransform_mem_probMomentClass p h 2 hF)

/-- Propriety of `anisotropicScoreAgg` on `probClass (EuclideanSpace ℝ (Grid2D d))` for bounded
measurable scale transformations and any scoring rule proper on $\mathcal{P}_q(\mathbb{R})$. -/
theorem isProperScoringRule_anisotropicScoreAgg {d : ℕ} {q : ℝ≥0∞} {S : ScoringRule ℝ}
    (hS : IsProperScoringRule S (probMomentClass q ℝ))
    {T : ℤ → EuclideanSpace ℝ (Grid2D d) → ℝ} (hT_meas : ∀ h, Measurable (T h))
    (hT_bdd : ∀ h, ∃ C : ℝ, ∀ x, |T h x| ≤ C)
    {scales : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ h ∈ scales, 0 ≤ w h) :
    IsProperScoringRule (anisotropicScoreAgg S T scales w)
      (probClass (EuclideanSpace ℝ (Grid2D d))) := by
  have hEq : anisotropicScoreAgg S T scales w =
      aggregateTransformScoringRule scales w T S := by ext F y; simp
  rw [hEq]
  refine isProperScoringRule_aggregateTransformScoringRule hw (fun h _ ↦ hT_meas h) fun h _ ↦ ?_
  obtain ⟨C, hC⟩ := hT_bdd h
  exact hS.mono <| pushforwardClass_subset fun _ hF ↦
    map_mem_probMomentClass_of_bdd (hT_meas h) hC q hF

end SpatialVariogramAndAnisotropy

/-! ### Wavelet Basis Transforms, Signed Mean Difference & Indicator Chaining -/

section WaveletAndThresholdChaining

/-- Propriety of a scoring rule pulled back along a linear wavelet or basis projection on
$\mathcal{P}_p$. -/
theorem isProperScoringRule_waveletTransform {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) {p : ℝ≥0∞}
    {S : ScoringRule (EuclideanSpace ℝ κ)}
    (hS : IsProperScoringRule S (probMomentClass p (EuclideanSpace ℝ κ))) :
    IsProperScoringRule (transformScoringRule S W) (probMomentClass p (EuclideanSpace ℝ ι)) := by
  let Wc := W.toContinuousLinearMap
  have hmeas : Measurable (W : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    Wc.continuous.measurable
  exact isProperScoringRule_transformScoringRule hmeas (hS.mono <| pushforwardClass_subset
    fun _ hF ↦ map_mem_probMomentClass_of_norm_le hmeas (C := ‖Wc‖) Wc.le_opNorm hF)

/-- Strict propriety of a scoring rule pulled back along an injective linear wavelet or basis
transformation on $\mathcal{P}_p$. -/
theorem isStrictlyProperScoringRule_waveletTransform_of_injective {ι κ : Type*}
    [Fintype ι] [Fintype κ] (W : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ)
    (hW_inj : Function.Injective W) {p : ℝ≥0∞} {S : ScoringRule (EuclideanSpace ℝ κ)}
    (hS : IsStrictlyProperScoringRule S (probMomentClass p (EuclideanSpace ℝ κ))) :
    IsStrictlyProperScoringRule (transformScoringRule S W)
      (probMomentClass p (EuclideanSpace ℝ ι)) := by
  let Wc := W.toContinuousLinearMap
  have hmeas : Measurable (W : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    Wc.continuous.measurable
  exact isStrictlyProperScoringRule_transformScoringRule hmeas hW_inj (hS.mono <|
    pushforwardClass_subset fun _ hF ↦
      map_mem_probMomentClass_of_norm_le hmeas (C := ‖Wc‖) Wc.le_opNorm hF)

/-- Signed center-of-mass position difference $\mu_F - y$. -/
noncomputable def signedMeanDiffScore (F : Measure ℝ) (y : ℝ) : ℝ := mean1D F - y

/-- Unfolding lemma for `signedMeanDiffScore`. -/
theorem signedMeanDiffScore_def (F : Measure ℝ) (y : ℝ) :
    signedMeanDiffScore F y = mean1D F - y := by rfl

/-- Pointwise evaluation of `signedMeanDiffScore`. -/
@[simp, grind =]
theorem signedMeanDiffScore_apply (F : Measure ℝ) (y : ℝ) :
    signedMeanDiffScore F y = mean1D F - y := by rfl

/-- The signed position difference `signedMeanDiffScore` is improper on
$\mathcal{P}_2(\mathbb{R})$. -/
theorem not_isProperScoringRule_signedMeanDiffScore :
    ¬ IsProperScoringRule signedMeanDiffScore (probMomentClass 2 ℝ) := by
  intro hprop
  have hle := hprop.expectedScore_self_le
    (dirac_mem_probMomentClass_real ENNReal.ofNat_ne_top (-1))
    (dirac_mem_probMomentClass_real ENNReal.ofNat_ne_top 0)
  rw [expectedScore_def, expectedScore_def] at hle
  simp at hle; linarith

/-- Threshold indicator chaining function $v_t(x) = \mathbf{1}_{\{x \ge t\}}$. -/
noncomputable def thresholdIndicator (t : ℝ) (x : ℝ) : ℝ :=
  (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) x

/-- Unfolding lemma for `thresholdIndicator`. -/
theorem thresholdIndicator_def (t : ℝ) (x : ℝ) :
    thresholdIndicator t x = (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) x := by rfl

/-- Pointwise evaluation of `thresholdIndicator`. -/
@[simp, grind =]
theorem thresholdIndicator_apply (t : ℝ) (x : ℝ) :
    thresholdIndicator t x = (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) x := by rfl

/-- Measurability of `thresholdIndicator t`. -/
@[fun_prop]
theorem measurable_thresholdIndicator (t : ℝ) : Measurable (thresholdIndicator t) :=
  measurable_const.indicator measurableSet_Ici

/-- Specialization of `thresholdWeightedKernelScore` to `thresholdIndicator t` is proper on
$\mathcal{P}(\mathbb{R})$ for any positive semidefinite scoring kernel `ρ`. -/
theorem isProperScoringRule_thresholdWeightedKernelScore_thresholdIndicator
    {ρ : ℝ → ℝ → ℝ} (hρ : IsScoringKernel ρ) (t : ℝ) :
    IsProperScoringRule (thresholdWeightedKernelScore ρ (thresholdIndicator t))
      (probClass ℝ) := by
  refine isProperScoringRule_thresholdWeightedKernelScore hρ.measurable
    (measurable_thresholdIndicator t) Subset.rfl
    (isProperScoringRule_kernelScoringRule_of_isScoringKernel hρ
      (pushforwardClass_subset fun F hF ↦ ?_) ?_)
  · have : IsProbabilityMeasure F := hF
    rw [mem_kernelAdmissibleClass_iff]
    refine ⟨map_mem_probClass (thresholdIndicator t) hF, ?_⟩
    have hdiag : Measurable (fun u : ℝ ↦ Real.sqrt (ρ u u)) :=
      Real.continuous_sqrt.measurable.comp
        (hρ.measurable.comp (measurable_id.prodMk measurable_id))
    rw [integrable_map_measure hdiag.aestronglyMeasurable
      (measurable_thresholdIndicator t).aemeasurable]
    refine Integrable.of_bound
      (hdiag.comp (measurable_thresholdIndicator t)).aestronglyMeasurable
      (max (Real.sqrt (ρ 0 0)) (Real.sqrt (ρ 1 1))) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), thresholdIndicator_apply]
    by_cases hx : x ∈ Set.Ici t
    · rw [Set.indicator_of_mem hx]; exact le_max_right _ _
    · rw [Set.indicator_of_notMem hx]; exact le_max_left _ _
  · rintro _ ⟨F, hF, rfl⟩
    have : IsProbabilityMeasure F := hF
    have hdiag : Measurable (fun u : ℝ ↦ ρ u u) :=
      hρ.measurable.comp (measurable_id.prodMk measurable_id)
    rw [integrable_map_measure hdiag.aestronglyMeasurable
      (measurable_thresholdIndicator t).aemeasurable]
    refine Integrable.of_bound
      (hdiag.comp (measurable_thresholdIndicator t)).aestronglyMeasurable
      (max (ρ 0 0) (ρ 1 1)) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, abs_of_nonneg (hρ.diag_nonneg _), thresholdIndicator_apply]
    by_cases hx : x ∈ Set.Ici t
    · rw [Set.indicator_of_mem hx]; exact le_max_right _ _
    · rw [Set.indicator_of_notMem hx]; exact le_max_left _ _

end WaveletAndThresholdChaining

/-! ### Patched ES, $p$-Variation Score, CRPS of Spatial Mean, SE of FTE & Limiting Reductions -/

section PatchedScoresAndReductions

/-- `spatialEnergyScore α` equals `energyScore α` pulled back along
`gridPatchProj Finset.univ`. -/
theorem spatialEnergyScore_eq_transform_gridPatchProj_univ {d : ℕ} (α : ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) [SFinite F] (y : EuclideanSpace ℝ (Grid2D d)) :
    spatialEnergyScore α F y =
      transformScoringRule (energyScore α)
        (gridPatchProj (Finset.univ : Finset (Grid2D d))) F y := by
  let T := gridPatchProj (Finset.univ : Finset (Grid2D d))
  have hT : Measurable T := measurable_gridPatchProj Finset.univ
  have hmeas1 : AEStronglyMeasurable (fun u ↦ ‖u - T y‖ ^ α) (F.map T) :=
    (((continuous_id.sub continuous_const).norm).measurable.pow_const α).aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable (fun q : _ × _ ↦ ‖q.1 - q.2‖ ^ α)
      ((F.prod F).map (Prod.map T T)) :=
    (((continuous_fst.sub continuous_snd).norm).measurable.pow_const α).aestronglyMeasurable
  rw [spatialEnergyScore_def, transformScoringRule_apply, energyScore_def,
    integral_map hT.aemeasurable hmeas1, Measure.map_prod_map F F hT hT,
    integral_map (hT.prodMap hT).aemeasurable hmeas2]
  congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [T]; rw [norm_gridPatchProj_univ_sub])
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [T, Prod.map]; rw [norm_gridPatchProj_univ_sub])

/-- Strict propriety of `spatialEnergyScore α` on $\mathcal{P}_\alpha(\mathbb{R}^{\mathcal{D}})$
for $\alpha \in (0, 2)$. -/
theorem isStrictlyProperScoringRule_spatialEnergyScore {d : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 2) :
    IsStrictlyProperScoringRule (spatialEnergyScore (d := d) α)
      (probMomentClass (ENNReal.ofReal α) (EuclideanSpace ℝ (Grid2D d))) := by
  let T := gridPatchProj (Finset.univ : Finset (Grid2D d))
  let ℱ := probMomentClass (ENNReal.ofReal α) (EuclideanSpace ℝ (Grid2D d))
  have hstrict : IsStrictlyProperScoringRule (transformScoringRule (energyScore α) T) ℱ :=
    isStrictlyProperScoringRule_transformScoringRule (measurable_gridPatchProj Finset.univ)
      injective_gridPatchProj_univ ((isStrictlyProperScoringRule_energyScore hα.1 hα.2).mono <|
        pushforwardClass_subset fun _ hF ↦ map_gridPatchProj_mem_probMomentClass Finset.univ hF)
  have hscore_eq : ∀ F ∈ ℱ, spatialEnergyScore α F = transformScoringRule (energyScore α) T F :=
    fun F hF ↦ by
      have : IsProbabilityMeasure F := hF.1
      exact funext (spatialEnergyScore_eq_transform_gridPatchProj_univ α F)
  refine ⟨⟨fun F hF G hG ↦ ?_, fun F hF G hG ↦ ?_⟩, fun F hF G hG ↦ ?_⟩
  · rw [hscore_eq F hF]; exact hstrict.1.integrable hF hG
  · rw [expectedScore_def, expectedScore_def, hscore_eq G hG, hscore_eq F hF,
      ← expectedScore_def, ← expectedScore_def]
    exact hstrict.1.expectedScore_self_le hF hG
  · rw [expectedScore_def, expectedScore_def, hscore_eq G hG, hscore_eq F hF,
      ← expectedScore_def, ← expectedScore_def]
    exact hstrict.expectedScore_eq_iff hF hG

/-- Propriety of `spatialEnergyScore α` on $\mathcal{P}_\alpha(\mathbb{R}^{\mathcal{D}})$ for
$\alpha \in (0, 2)$. -/
theorem isProperScoringRule_spatialEnergyScore {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 2) :
    IsProperScoringRule (spatialEnergyScore (d := d) α)
      (probMomentClass (ENNReal.ofReal α) (EuclideanSpace ℝ (Grid2D d))) :=
  (isStrictlyProperScoringRule_spatialEnergyScore hα).isProperScoringRule

/-- Propriety of `patchedEnergyScore patches w` on $\mathcal{P}_1(\mathbb{R}^{\mathcal{D}})$. -/
theorem isProperScoringRule_patchedEnergyScore {d : ℕ} {patches : Finset (Finset (Grid2D d))}
    {w : Finset (Grid2D d) → ℝ} (hw : ∀ P ∈ patches, 0 ≤ w P) :
    IsProperScoringRule (patchedEnergyScore patches w)
      (probMomentClass 1 (EuclideanSpace ℝ (Grid2D d))) := by
  have hEq : patchedEnergyScore patches w = aggregateScoringRule patches w
      (fun P ↦ transformScoringRule (energyScore 1) (gridPatchProj P)) := by ext F y; simp
  rw [hEq]
  refine isProperScoringRule_aggregateScoringRule hw fun P _ ↦
    isProperScoringRule_gridPatchProj P ?_
  have h1 : ENNReal.ofReal (1 : ℝ) = 1 := by norm_num
  exact (h1 ▸ isProperScoringRule_energyScore (d := P.card) zero_lt_one one_lt_two).mono
    (pushforwardClass_subset fun _ hF ↦ map_gridPatchProj_mem_probMomentClass P hF)

/-- Ensemble of $1 \times 1$ singleton patches $\{\{s\} : s \in \mathcal{D}\}$ on `Grid2D d`. -/
def singletonPatches (d : ℕ) : Finset (Finset (Grid2D d)) :=
  Finset.univ.image fun s : Grid2D d ↦ ({s} : Finset (Grid2D d))

/-- Unfolding lemma for `singletonPatches`. -/
theorem singletonPatches_def (d : ℕ) :
    singletonPatches d = Finset.univ.image fun s : Grid2D d ↦ ({s} : Finset (Grid2D d)) := by rfl

private theorem norm_gridPatchProj_singleton_sub {d : ℕ} (s : Grid2D d)
    (u v : EuclideanSpace ℝ (Grid2D d)) :
    ‖gridPatchProj ({s} : Finset (Grid2D d)) u - gridPatchProj ({s} : Finset (Grid2D d)) v‖ =
      |u s - v s| := by
  rw [EuclideanSpace.norm_eq]
  simp_rw [PiLp.sub_apply, gridPatchProj_apply, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_map Finset.univ (gridPatchEmb ({s} : Finset (Grid2D d)))
    (fun r ↦ (u r - v r) ^ 2), map_univ_gridPatchEmb, Finset.sum_singleton,
    Real.sqrt_sq_eq_abs]

/-- Singleton-patch limiting case: `patchedEnergyScore` on $1 \times 1$ patches reduces to
site-aggregated CRPS (`Statistics.crps`). -/
theorem patchedEnergyScore_singletons_eq_agg_crps {d : ℕ} (w : Finset (Grid2D d) → ℝ)
    {F : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hF : F ∈ probMomentClass 1 (EuclideanSpace ℝ (Grid2D d)))
    (y : EuclideanSpace ℝ (Grid2D d)) :
    patchedEnergyScore (singletonPatches d) w F y =
      ∑ s : Grid2D d, w {s} * transformScoringRule Statistics.crps (siteProj s) F y := by
  have : IsProbabilityMeasure F := hF.1
  rw [patchedEnergyScore_apply, singletonPatches_def,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  refine Finset.sum_congr rfl fun s _ ↦ congr_arg (w {s} * ·) ?_
  let T := gridPatchProj ({s} : Finset (Grid2D d))
  have hT : Measurable T := measurable_gridPatchProj {s}
  have hrpow : ∀ a : ℝ, a ^ (1 : ℝ) = a := Real.rpow_one
  have hmeas1 : AEStronglyMeasurable (fun u ↦ ‖u - T y‖ ^ (1 : ℝ)) (F.map T) :=
    (((continuous_id.sub continuous_const).norm).measurable.pow_const 1).aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable (fun q : _ × _ ↦ ‖q.1 - q.2‖ ^ (1 : ℝ))
      ((F.prod F).map (Prod.map T T)) :=
    (((continuous_fst.sub continuous_snd).norm).measurable.pow_const 1).aestronglyMeasurable
  have hF_site : F.map (siteProj s) ∈ probMomentClass 1 ℝ :=
    map_mem_probMomentClass_of_norm_le (measurable_siteProj s) (C := 1)
      (fun x ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x s) hF
  have hmeas3 : AEStronglyMeasurable (fun u : ℝ ↦ |u - y s|) (F.map (siteProj s)) := by fun_prop
  have hmeas4 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ |q.1 - q.2|)
      ((F.prod F).map (Prod.map (siteProj s) (siteProj s))) := by fun_prop
  rw [transformScoringRule_apply, energyScore_def,
    integral_map hT.aemeasurable hmeas1, Measure.map_prod_map F F hT hT,
    integral_map (hT.prodMap hT).aemeasurable hmeas2]
  simp_rw [hrpow]
  rw [transformScoringRule_apply, crps_eq_expectation_abs_sub hF_site, siteProj_apply,
    integral_map (measurable_siteProj s).aemeasurable hmeas3,
    Measure.map_prod_map F F (measurable_siteProj s) (measurable_siteProj s),
    integral_map ((measurable_siteProj s).prodMap (measurable_siteProj s)).aemeasurable hmeas4]
  congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [T]; rw [norm_gridPatchProj_singleton_sub, siteProj_apply])
  · congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [T, Prod.map]; rw [norm_gridPatchProj_singleton_sub, siteProj_apply,
        siteProj_apply])

/-- Full-domain single-patch limiting case: `patchedEnergyScore` on `{Finset.univ}` with unit
weight equals `spatialEnergyScore 1`. -/
theorem patchedEnergyScore_univ_eq_spatialEnergyScore {d : ℕ}
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) [SFinite F] (y : EuclideanSpace ℝ (Grid2D d)) :
    patchedEnergyScore {Finset.univ} (fun _ ↦ 1) F y = spatialEnergyScore 1 F y := by
  rw [patchedEnergyScore_apply, Finset.sum_singleton, one_mul,
    spatialEnergyScore_eq_transform_gridPatchProj_univ]

/-- Representation of `pVariationScore` via transformed `univariateSE`. -/
theorem pVariationScore_eq_sum_transform_univariateSE {m : ℕ} (p : ℝ) (w : Grid2D m → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D (m + 1))))
    (y : EuclideanSpace ℝ (Grid2D (m + 1))) :
    pVariationScore p w F y =
      ∑ s : Grid2D m, w s * transformScoringRule univariateSE (pVariationTransform p s) F y := by
  rw [pVariationScore_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmean : mean1D (F.map (pVariationTransform p s)) =
      ∫ x, pVariationTransform p s x ∂F := by
    simpa [mean1D_def] using
      integral_map (measurable_pVariationTransform p s).aemeasurable aestronglyMeasurable_id
  rw [transformScoringRule_apply, univariateSE_apply, hmean]

/-- Propriety of `pVariationScore p w` on $\mathcal{P}_{2p}(\mathbb{R}^{\mathcal{D}})$. -/
theorem isProperScoringRule_pVariationScore {m : ℕ} {p : ℝ} (hp : 0 < p) {w : Grid2D m → ℝ}
    (hw : ∀ s, 0 ≤ w s) :
    IsProperScoringRule (pVariationScore p w)
      (probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Grid2D (m + 1)))) := by
  have hEq : pVariationScore p w =
      aggregateTransformScoringRule Finset.univ w (pVariationTransform p) univariateSE := by
    ext F y; rw [pVariationScore_eq_sum_transform_univariateSE]; simp
  rw [hEq]
  refine isProperScoringRule_aggregateTransformScoringRule (fun s _ ↦ hw s)
    (fun s _ ↦ measurable_pVariationTransform p s) fun s _ ↦
    isProperScoringRule_univariateSE.mono (pushforwardClass_subset fun _ hF ↦ ?_)
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hbd : ∀ x : EuclideanSpace ℝ (Grid2D (m + 1)),
      |pVariationTransform p s x| ≤ 4 ^ p * ‖x‖ ^ p := fun x ↦ by
    rw [pVariationTransform_def, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hdiff : |pVariationDiff s x| ≤ 4 * ‖x‖ := by
      rw [pVariationDiff_apply]
      have hb : ∀ r : Grid2D (m + 1), |x r| ≤ ‖x‖ := fun r ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x r
      calc |x (cell11 s) - x (cell10 s) - x (cell01 s) + x (cell00 s)|
          ≤ |x (cell11 s) - x (cell10 s) - x (cell01 s)| + |x (cell00 s)| := abs_add_le _ _
        _ ≤ |x (cell11 s) - x (cell10 s)| + |x (cell01 s)| + |x (cell00 s)| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ (|x (cell11 s)| + |x (cell10 s)|) + |x (cell01 s)| + |x (cell00 s)| :=
            add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
        _ ≤ 4 * ‖x‖ := by
            linarith [hb (cell11 s), hb (cell10 s), hb (cell01 s), hb (cell00 s)]
    exact (Real.rpow_le_rpow (abs_nonneg _) hdiff hp.le).trans_eq
      (Real.mul_rpow (by positivity) (norm_nonneg x))
  simpa [h2] using map_mem_probMomentClass_of_norm_rpow_le hp zero_lt_two
    (measurable_pVariationTransform p s) (C := 4 ^ p) hbd hF

/-- Propriety of `crpsSpatialMean patches w` on $\mathcal{P}_1(\mathbb{R}^\iota)$. -/
theorem isProperScoringRule_crpsSpatialMean {ι : Type*} [Fintype ι] {patches : Finset (Finset ι)}
    {w : Finset ι → ℝ} (hw : ∀ P ∈ patches, 0 ≤ w P) :
    IsProperScoringRule (crpsSpatialMean patches w) (probMomentClass 1 (EuclideanSpace ℝ ι)) := by
  have hEq : crpsSpatialMean patches w =
      aggregateTransformScoringRule patches w patchMean Statistics.crps := by ext F y; simp
  rw [hEq]
  exact isProperScoringRule_aggregateTransformScoringRule hw (fun P _ ↦ measurable_patchMean P)
    fun P _ ↦ isProperScoringRule_crps.mono
      (pushforwardClass_subset fun _ hF ↦ map_patchMean_mem_probMomentClass P hF)

/-- Singleton-patch limiting case: `crpsSpatialMean` on $1 \times 1$ patches equals
site-aggregated CRPS (`Statistics.crps`). -/
theorem crpsSpatialMean_singletons_eq_agg_crps {d : ℕ} (w : Finset (Grid2D d) → ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    crpsSpatialMean (singletonPatches d) w F y =
      ∑ s : Grid2D d, w {s} * transformScoringRule Statistics.crps (siteProj s) F y := by
  rw [crpsSpatialMean_apply, singletonPatches_def,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfun : patchMean ({s} : Finset (Grid2D d)) = siteProj s := by ext x; simp
  rw [hfun]

/-- Propriety of `seFTE patches w t` on $\mathcal{P}(\mathbb{R}^\iota)$. -/
theorem isProperScoringRule_seFTE {ι : Type*} [Finite ι] {patches : Finset (Finset ι)}
    {w : Finset ι → ℝ} (hw : ∀ P ∈ patches, 0 ≤ w P) (t : ℝ) :
    IsProperScoringRule (seFTE patches w t) (probClass (EuclideanSpace ℝ ι)) := by
  have hEq : seFTE patches w t =
      aggregateTransformScoringRule patches w (fun P ↦ patchFTE P t) univariateSE := by
    ext F y; simp
  rw [hEq]
  exact isProperScoringRule_aggregateTransformScoringRule hw (fun P _ ↦ measurable_patchFTE P t)
    fun P _ ↦ isProperScoringRule_univariateSE.mono
      (pushforwardClass_subset fun _ hF ↦ map_patchFTE_mem_probMomentClass P t 2 hF)

/-- Closed-form exceedance-probability expansion of `seFTE`. -/
theorem seFTE_eq_sum_sq_prob_sub {ι : Type*} [Finite ι] (patches : Finset (Finset ι))
    (w : Finset ι → ℝ) (t : ℝ) (F : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure F]
    (y : EuclideanSpace ℝ ι) :
    seFTE patches w t F y =
      ∑ P ∈ patches, w P *
        ((P.card : ℝ)⁻¹ * (∑ i ∈ P, (F.map (siteProj i)).real (Set.Ici t)) -
          patchFTE P t y) ^ 2 := by
  rw [seFTE_apply]
  refine Finset.sum_congr rfl fun P _ ↦ congr_arg (w P * ·) ?_
  rw [transformScoringRule_apply, univariateSE_apply]; congr 1; congr 1
  have hmean : mean1D (F.map (patchFTE P t)) = ∫ x, patchFTE P t x ∂F := by
    simpa [mean1D_def] using
      integral_map (measurable_patchFTE P t).aemeasurable aestronglyMeasurable_id
  have hind : ∀ (i : ι) (x : EuclideanSpace ℝ ι),
      (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) (x i) =
        (siteProj i ⁻¹' Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) x := fun i x ↦ by
    by_cases hx : x i ∈ Set.Ici t <;> simp [hx]
  rw [hmean]; simp_rw [patchFTE_apply, hind]
  rw [integral_const_mul]; congr 1
  rw [integral_finsetSum P fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_Ici.preimage (measurable_siteProj i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_Ici.preimage (measurable_siteProj i)),
    smul_eq_mul, mul_one, Measure.real, Measure.real,
    Measure.map_apply (measurable_siteProj i) measurableSet_Ici]

/-- Singleton-patch reduction of `seFTE` to site-aggregated `brierThresholdScore t` when no
marginal of `F` has an atom at `t` and `y s ≠ t` for every site `s`. -/
theorem seFTE_singletons_eq_agg_brierThresholdScore_of_no_atom {d : ℕ}
    (w : Finset (Grid2D d) → ℝ) (t : ℝ)
    {F : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hF : F ∈ probClass (EuclideanSpace ℝ (Grid2D d)))
    (hF_atom : ∀ s : Grid2D d, (F.map (siteProj s)) {t} = 0)
    {y : EuclideanSpace ℝ (Grid2D d)} (hy : ∀ s : Grid2D d, y s ≠ t) :
    seFTE (singletonPatches d) w t F y =
      ∑ s : Grid2D d, w {s} * transformScoringRule (brierThresholdScore t) (siteProj s) F y := by
  have : IsProbabilityMeasure F := hF
  rw [seFTE_eq_sum_sq_prob_sub, singletonPatches_def,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  refine Finset.sum_congr rfl fun s _ ↦ congr_arg (w {s} * ·) ?_
  let Fs := F.map (siteProj s)
  have : IsProbabilityMeasure Fs := map_mem_probClass (siteProj s) hF
  have hIci : Fs.real (Set.Ici t) = 1 - cdf Fs t := by
    have hunion : Set.Ici t = {t} ∪ Set.Ioi t := by ext u; simp [le_iff_eq_or_lt]
    have hdisj : Disjoint ({t} : Set ℝ) (Set.Ioi t) := by simp
    have h0 : Fs.real {t} = 0 := by simp [Measure.real, Fs, hF_atom s]
    rw [hunion, measureReal_union hdisj measurableSet_Ioi, h0, zero_add,
      Fs.measureReal_Ioi_eq_one_sub_cdf t]
  have hind : (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) (y s) =
      (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) (y s) := by
    rcases lt_or_gt_of_ne (hy s) with hlt | hgt
    · rw [Set.indicator_of_notMem (Set.notMem_Ici.mpr hlt),
        Set.indicator_of_notMem (Set.notMem_Ioi.mpr hlt.le)]
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hgt.le),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)]
  rw [Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton, hIci,
    patchFTE_singleton, hind, transformScoringRule_apply, siteProj_apply,
    brierThresholdScore_eq_exceedance_sq]

/-- Expected score singleton-patch reduction of `seFTE` to site-aggregated `brierThresholdScore t`
whenever the marginals of both `F` and `G` have no atom at `t`. -/
theorem expectedScore_seFTE_singletons_eq_agg_brierThresholdScore {d : ℕ}
    (w : Finset (Grid2D d) → ℝ) (t : ℝ)
    {F G : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hF : F ∈ probClass (EuclideanSpace ℝ (Grid2D d)))
    (hF_atom : ∀ s : Grid2D d, (F.map (siteProj s)) {t} = 0)
    (hG_atom : ∀ s : Grid2D d, (G.map (siteProj s)) {t} = 0) :
    expectedScore (seFTE (singletonPatches d) w t) F G =
      expectedScore (fun F' y ↦ ∑ s : Grid2D d,
        w {s} * transformScoringRule (brierThresholdScore t) (siteProj s) F' y) F G := by
  rw [expectedScore_def, expectedScore_def]
  have hnull : G {y : EuclideanSpace ℝ (Grid2D d) | ∃ s : Grid2D d, y s = t} = 0 := by
    have hset : {y : EuclideanSpace ℝ (Grid2D d) | ∃ s : Grid2D d, y s = t} =
        ⋃ s : Grid2D d, siteProj s ⁻¹' {t} := by ext y; simp
    rw [hset]
    refine measure_iUnion_null fun s ↦ ?_
    rw [← Measure.map_apply (measurable_siteProj s) (measurableSet_singleton t)]
    exact hG_atom s
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists] at hy
  exact seFTE_singletons_eq_agg_brierThresholdScore_of_no_atom w t hF hF_atom hy

end PatchedScoresAndReductions

end Papers.arxiv_2407_00650
