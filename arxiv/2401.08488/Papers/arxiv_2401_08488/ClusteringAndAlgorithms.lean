module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Duc Anh, Tran Anh Tuan, Tran Ngoc Thang,
   Nguyen Thi Ngoc Anh, "A Novel Approach in Solving Stochastic Generalized Linear Regression
   via Nonconvex Programming", arXiv:2401.08488 (v1), https://arxiv.org/abs/2401.08488v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2401_08488.ChanceConstrainedSLR
public import Papers.arxiv_2401_08488.ConvexityPrelims
public import Papers.arxiv_2401_08488.EvaluationMetrics
public import TauCeti.Probability.Moments.Covariance

/-!
# Clustering Estimation, Quantile Partitions, and Stochastic Logistic Regression Algorithms

This module formalizes Section 3.2 (`The main algorithm`, lines 453–592) and Figures 1–2
(`figs/model_general.pdf`, `\label{model}` at line 165, and `figs/model.pdf`, `\label{model1}` at
line 598) of Vu Duc Anh, Tran Anh Tuan, Tran Ngoc Thang, and Nguyen Thi Ngoc Anh, *A Novel
Approach in Solving Stochastic Generalized Linear Regression via Nonconvex Programming*
(`arXiv:2401.08488v1`, `templateArxiv.tex`), unconditionally under
standard Lean axioms:

1. **Preprocessing & intercept augmentation**: `standardizeFeatureMatrix` via
   `ProbabilityTheory.standardizeRows` and `augmentIntercept` ($n_v = X.\mathrm{columns}() + 1$).
2. **Logistic probability scoring (`y_score`)**: `logisticScore` and `logisticScoreVec` in
   $(0, 1)$ and $[0, 1]$ with cross-entropy loss correspondence.
3. **Group-level mean and covariance estimation**: `groupMeanX` (bridged to `Finset.centroid`),
   `groupMeanY`, `groupEmpCov`, and `groupSampleCov` (quadratic forms, symmetry, PSD, vanishing on
   singleton/empty groups).
4. **K-means & Q-quantile partitions with $(P_4)$ bridge**: Lloyd WCSS descent, `quantileAssign`
   and `quantileBucket` (exact cardinalities, $2 \le |K_g|$ for $2 Q \le N$, monotonicity), and
   convexity of `feasibleSetSOCP_p4` and `objectiveP4`.
5. **Simulated annealing & validation selection**: `SAState`, `saGreedyStep`, `saBestTrackStep`,
   `ValSelectState`, `valSelectStep`, `runValSelection`, `maxClusters_bound`, and a 6-sample
   benchmark.

## Main declarations

- `Papers.arxiv_2401_08488.standardizeFeatureMatrix`,
  `Papers.arxiv_2401_08488.finsetSampleMean_standardizeFeatureMatrix`,
  `Papers.arxiv_2401_08488.norm_column_standardizeFeatureMatrix_of_exists_ne`,
  `Papers.arxiv_2401_08488.augmentIntercept`, `Papers.arxiv_2401_08488.inner_augmentIntercept`,
  `Papers.arxiv_2401_08488.augmentInterceptDataset`: preprocessing and intercept augmentation.
- `Papers.arxiv_2401_08488.logisticScore`, `Papers.arxiv_2401_08488.logisticScoreVec`,
  `Papers.arxiv_2401_08488.logisticScore_mem_Ioo`,
  `Papers.arxiv_2401_08488.logisticScore_mem_Icc`: logistic probability scoring.
- `Papers.arxiv_2401_08488.groupMeanX`, `Papers.arxiv_2401_08488.groupMeanY`,
  `Papers.arxiv_2401_08488.groupMeanY_mem_Ioo`, `Papers.arxiv_2401_08488.groupMeanY_mem_Icc`,
  `Papers.arxiv_2401_08488.groupEmpCov`, `Papers.arxiv_2401_08488.groupSampleCov`,
  `Papers.arxiv_2401_08488.posSemidef_groupEmpCov`,
  `Papers.arxiv_2401_08488.posSemidef_groupSampleCov`,
  `Papers.arxiv_2401_08488.groupSampleCov_eq_zero_of_card_le_one`: group-level statistics.
- `Papers.arxiv_2401_08488.two_mul_le_of_forall_two_le_card`,
  `Papers.arxiv_2401_08488.kmeansLloydStep_wcss_le`, `Papers.arxiv_2401_08488.quantileAssign`,
  `Papers.arxiv_2401_08488.quantileBucket`, `Papers.arxiv_2401_08488.card_quantileBucket_eq`,
  `Papers.arxiv_2401_08488.two_le_card_quantileBucket`,
  `Papers.arxiv_2401_08488.quantileBucket_score_mono`,
  `Papers.arxiv_2401_08488.convex_feasibleSetSOCP_p4_groupSampleCov`: partitions and $(P_4)$.
- `Papers.arxiv_2401_08488.SAState`, `Papers.arxiv_2401_08488.saGreedyStep`,
  `Papers.arxiv_2401_08488.saBestTrackStep`, `Papers.arxiv_2401_08488.ValSelectState`,
  `Papers.arxiv_2401_08488.valSelectStep`, `Papers.arxiv_2401_08488.runValSelection`,
  `Papers.arxiv_2401_08488.runValSelection_sound`, `Papers.arxiv_2401_08488.maxClusters_bound`:
  simulated annealing and validation selection.

## Source correspondence

Anchored to `templateArxiv.tex` (`arXiv:2401.08488v1`, Section 3.2
and Figures 1–2):
- Figure 1 (`\label{model}`, line 165), Figure 2 (`\label{model1}`, line 598), and Algorithm 3
  (`\label{alg3}`, line 532):
  `standardizeFeatureMatrix`, `augmentIntercept`, `augmentInterceptDataset`.
- Section 3.2 & Algorithm 3 (lines 454, 465, 533–537): `logisticScore`, `logisticScoreVec`,
  `logisticScore_mem_Ioo`, `logisticScore_mem_Icc`.
- Section 3.2.1 & Algorithm 3 (lines 456, 465, 470–471, 551–556): `groupMeanX`, `groupMeanY`,
  `groupEmpCov`, `groupSampleCov`, `posSemidef_groupEmpCov`, `posSemidef_groupSampleCov`,
  `groupEmpCov_eq_zero_of_card_le_one`, `groupSampleCov_eq_zero_of_card_le_one`.
- Section 3.2.1.A (lines 458–465, 538–543): `two_mul_le_of_forall_two_le_card`,
  `exists_card_le_one_of_lt_two_mul`, `kmeansNearestAssign`, `kmeansLloydStep_wcss_le`.
- Section 3.2.1.B (lines 467–472, 544–550): `quantileAssign`, `quantileBucket`,
  `isClusterPartition_quantileBucket`, `card_quantileBucket_eq`, `two_le_card_quantileBucket`,
  `quantileBucket_score_mono`, `groupMeanY_quantileBucket_mono`.
- Algorithms 1–3 (`\label{alg1}`–`\label{alg3}`, lines 474–590) & Figure 2 (`\label{model1}`,
  lines 591, 598): `SAState`, `saGreedyStep`, `saBestTrackStep`, `ValSelectState`,
  `valSelectStep`, `runValSelection`, `runValSelection_sound`, `maxClusters_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2401_08488

/-! ### Feature Standardization and Intercept Augmentation -/

section Preprocessing

/-- Columnwise $\ell_2$ feature standardization of an `N`-sample dataset
`X : Fin N → EuclideanSpace ℝ (Fin d)` via `ProbabilityTheory.standardizeRows`. -/
noncomputable def standardizeFeatureMatrix {N d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → EuclideanSpace ℝ (Fin d) :=
  fun m ↦ WithLp.toLp 2 fun j : Fin d ↦
    ProbabilityTheory.standardizeRows
      (Matrix.of fun (j' : Fin d) (m' : Fin N) ↦ (X m').ofLp j') j m

/-- Definitional unfolding of `standardizeFeatureMatrix`. -/
theorem standardizeFeatureMatrix_def {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    standardizeFeatureMatrix X =
      fun m ↦ WithLp.toLp 2 fun j : Fin d ↦
        ProbabilityTheory.standardizeRows
          (Matrix.of fun (j' : Fin d) (m' : Fin N) ↦ (X m').ofLp j') j m := rfl

/-- Coordinatewise evaluation of `standardizeFeatureMatrix`. -/
@[simp, grind =]
theorem standardizeFeatureMatrix_apply {N d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (m : Fin N) (j : Fin d) :
    (standardizeFeatureMatrix X m).ofLp j =
      ProbabilityTheory.standardizeVec (fun m' : Fin N ↦ (X m').ofLp j) m := rfl

/-- Every standardized feature column has empirical sample mean `0` across all `N` observations. -/
theorem finsetSampleMean_standardizeFeatureMatrix {N d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ProbabilityTheory.finsetSampleMean Finset.univ
        (fun m : Fin N ↦ (standardizeFeatureMatrix X m).ofLp j) = 0 := by
  rw [← ProbabilityTheory.sampleMean_eq_finsetSampleMean_univ]
  exact ProbabilityTheory.sampleMean_standardizeVec (fun m' : Fin N ↦ (X m').ofLp j)

/-- Whenever feature `j` takes at least two distinct values across the dataset, the standardized
column has squared $\ell_2$ sum `1`. -/
theorem sum_sq_standardizeFeatureMatrix_of_exists_ne {N d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {j : Fin d}
    (hj : ∃ m₁ m₂ : Fin N, (X m₁).ofLp j ≠ (X m₂).ofLp j) :
    ∑ m : Fin N, (standardizeFeatureMatrix X m).ofLp j ^ 2 = 1 :=
  ProbabilityTheory.sum_sq_standardizeVec_of_exists_ne hj

/-- Whenever feature `j` takes at least two distinct values across the dataset, the standardized
feature column vector in `EuclideanSpace ℝ (Fin N)` has unit Euclidean norm. -/
theorem norm_column_standardizeFeatureMatrix_of_exists_ne {N d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {j : Fin d}
    (hj : ∃ m₁ m₂ : Fin N, (X m₁).ofLp j ≠ (X m₂).ofLp j) :
    ‖WithLp.toLp 2 (fun m : Fin N ↦ (standardizeFeatureMatrix X m).ofLp j)‖ = 1 :=
  ProbabilityTheory.norm_toLp_standardizeVec_of_exists_ne hj

/-- Any constant feature column standardizes identically to `0`. -/
theorem standardizeFeatureMatrix_eq_zero_of_const {N d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {j : Fin d}
    (hj : ∀ m₁ m₂ : Fin N, (X m₁).ofLp j = (X m₂).ofLp j) :
    ∀ m : Fin N, (standardizeFeatureMatrix X m).ofLp j = 0 := by
  intro m
  have h0 := ProbabilityTheory.standardizeVec_of_forall_eq hj
  rw [standardizeFeatureMatrix_apply, h0, Pi.zero_apply]

/-- Intercept augmentation `x ↦ (1, x)` prepending a constant `1` coordinate at index `0` in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def augmentIntercept {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons (1 : ℝ) x.ofLp)

/-- Definitional unfolding of `augmentIntercept`. -/
theorem augmentIntercept_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    augmentIntercept x = WithLp.toLp 2 (Fin.cons (1 : ℝ) x.ofLp) := rfl

/-- Leading intercept coordinate of `augmentIntercept x`. -/
@[simp, grind =]
theorem augmentIntercept_apply_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (augmentIntercept x).ofLp 0 = 1 := rfl

/-- Successor coordinates of `augmentIntercept x`. -/
@[simp, grind =]
theorem augmentIntercept_apply_succ {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (augmentIntercept x).ofLp j.succ = x.ofLp j := rfl

/-- Every intercept-augmented feature vector is nonzero. -/
theorem augmentIntercept_ne_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    augmentIntercept x ≠ 0 := by
  intro h
  have h0 : (augmentIntercept x).ofLp 0 = (0 : EuclideanSpace ℝ (Fin (d + 1))).ofLp 0 :=
    congrArg (fun v ↦ v.ofLp 0) h
  simp at h0

/-- Intercept augmentation is injective. -/
theorem augmentIntercept_injective {d : ℕ} : Function.Injective (@augmentIntercept d) := by
  intro x₁ x₂ h
  refine PiLp.ext fun j ↦ ?_
  simpa using congrArg (fun v ↦ v.ofLp j.succ) h

/-- Inner product of an augmented parameter vector `w : EuclideanSpace ℝ (Fin (d + 1))` with
`augmentIntercept x` separates into intercept `w.ofLp 0` plus linear predictor
`∑ j, w.ofLp j.succ * x.ofLp j`. -/
theorem inner_augmentIntercept {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ w (augmentIntercept x) =
      w.ofLp 0 + ∑ j : Fin d, w.ofLp j.succ * x.ofLp j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    augmentIntercept_apply_zero, augmentIntercept_apply_succ, one_mul, mul_comm]

/-- Dataset-wide intercept augmentation mapping `Fin N → EuclideanSpace ℝ (Fin d)` to
`Fin N → EuclideanSpace ℝ (Fin (d + 1))`. -/
def augmentInterceptDataset {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    Fin N → EuclideanSpace ℝ (Fin (d + 1)) :=
  fun m ↦ augmentIntercept (X m)

/-- Definitional unfolding of `augmentInterceptDataset`. -/
theorem augmentInterceptDataset_def {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    augmentInterceptDataset X = fun m ↦ augmentIntercept (X m) := rfl

/-- Pointwise evaluation of `augmentInterceptDataset`. -/
@[simp, grind =]
theorem augmentInterceptDataset_apply {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (m : Fin N) : augmentInterceptDataset X m = augmentIntercept (X m) := rfl

end Preprocessing

/-! ### Logistic Probability Scoring (`y_score`) -/

section LogisticScoring

/-- Logistic regression probability score `Real.sigmoid ⟪w, x⟫` for weight vector `w` and
feature vector `x`. -/
noncomputable def logisticScore {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sigmoid (inner ℝ w x)

/-- Definitional unfolding of `logisticScore`. -/
theorem logisticScore_def {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticScore w x = Real.sigmoid (inner ℝ w x) := rfl

/-- Pointwise evaluation of `logisticScore`. -/
@[simp, grind =]
theorem logisticScore_apply {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticScore w x = Real.sigmoid (inner ℝ w x) := rfl

/-- Vector of logistic probability scores across an `N`-sample covariate matrix `X`. -/
noncomputable def logisticScoreVec {N d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → ℝ :=
  fun m ↦ logisticScore w (X m)

/-- Definitional unfolding of `logisticScoreVec`. -/
theorem logisticScoreVec_def {N d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    logisticScoreVec w X = fun m ↦ logisticScore w (X m) := rfl

/-- Pointwise evaluation of `logisticScoreVec`. -/
@[simp, grind =]
theorem logisticScoreVec_apply {N d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (m : Fin N) :
    logisticScoreVec w X m = logisticScore w (X m) := rfl

/-- Strict positivity `0 < logisticScore w x`. -/
theorem logisticScore_pos {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) : 0 < logisticScore w x :=
  Real.sigmoid_pos (inner ℝ w x)

/-- Strict upper bound `logisticScore w x < 1`. -/
theorem logisticScore_lt_one {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) : logisticScore w x < 1 :=
  Real.sigmoid_lt_one (inner ℝ w x)

/-- Every logistic probability score lies strictly inside the open unit interval `(0, 1)`. -/
theorem logisticScore_mem_Ioo {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticScore w x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨logisticScore_pos w x, logisticScore_lt_one w x⟩

/-- Every logistic probability score lies in the closed unit interval `[0, 1]`. -/
theorem logisticScore_mem_Icc {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticScore w x ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (logisticScore_mem_Ioo w x)

/-- Every entry of `logisticScoreVec w X` lies in `(0, 1)`. -/
theorem logisticScoreVec_mem_Ioo {N d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (m : Fin N) :
    logisticScoreVec w X m ∈ Set.Ioo (0 : ℝ) 1 :=
  logisticScore_mem_Ioo w (X m)

/-- Every entry of `logisticScoreVec w X` lies in `[0, 1]`. -/
theorem logisticScoreVec_mem_Icc {N d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (m : Fin N) :
    logisticScoreVec w X m ∈ Set.Icc (0 : ℝ) 1 :=
  logisticScore_mem_Icc w (X m)

/-- Half-thresholding `logisticScore w x ≥ 1 / 2` is equivalent to `0 ≤ ⟪w, x⟫`. -/
theorem logisticScore_ge_half_iff {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) ≤ logisticScore w x ↔ 0 ≤ inner ℝ w x := by
  rw [logisticScore_apply]
  have hhalf : (1 / 2 : ℝ) = Real.sigmoid 0 := by norm_num [Real.sigmoid_zero]
  rw [hhalf, Real.sigmoid_le_iff]

/-- Evaluating `crossEntropyLoss` at `logisticScoreVec w X` equals `logisticLoss X y w`. -/
theorem crossEntropyLoss_logisticScoreVec_eq_logisticLoss {N d : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    crossEntropyLoss y (logisticScoreVec w X) = logisticLoss X y w := rfl

end LogisticScoring

/-! ### Group-Level Sample Mean and Sample Variance-Covariance Estimation -/

section GroupStatistics

/-- Coordinatewise sample mean `groupMeanX S X` of covariate vectors `X` over `S : Finset (Fin N)`.
-/
noncomputable def groupMeanX {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    ProbabilityTheory.finsetSampleMean S (fun m : Fin N ↦ (X m).ofLp j)

/-- Definitional unfolding of `groupMeanX`. -/
theorem groupMeanX_def {N d : ℕ} (S : Finset (Fin N)) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    groupMeanX S X =
      WithLp.toLp 2 fun j : Fin d ↦
        ProbabilityTheory.finsetSampleMean S (fun m : Fin N ↦ (X m).ofLp j) := rfl

/-- Coordinatewise evaluation of `groupMeanX`. -/
@[simp, grind =]
theorem groupMeanX_apply {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (groupMeanX S X).ofLp j =
      ProbabilityTheory.finsetSampleMean S (fun m : Fin N ↦ (X m).ofLp j) := rfl

/-- On a singleton group `{m}`, `groupMeanX` equals `X m`. -/
theorem groupMeanX_singleton {N d : ℕ} (m : Fin N) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    groupMeanX ({m} : Finset (Fin N)) X = X m := by
  refine PiLp.ext fun j ↦ ?_
  simp [groupMeanX_apply]

private lemma finset_sum_ofLp {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ m ∈ S, X m).ofLp j = ∑ m ∈ S, (X m).ofLp j := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

/-- `groupMeanX S X` coincides with the affine centroid `S.centroid ℝ X` on nonempty groups. -/
theorem groupMeanX_eq_centroid {N d : ℕ} {S : Finset (Fin N)} (hS : S.Nonempty)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : groupMeanX S X = S.centroid ℝ X := by
  have hc := S.centroid_vsub_eq_smul_sum_vsub ℝ (p := X) hS (0 : EuclideanSpace ℝ (Fin d))
  simp only [vsub_eq_sub, sub_zero] at hc
  rw [hc]
  refine PiLp.ext fun j ↦ ?_
  rw [groupMeanX_apply, ProbabilityTheory.finsetSampleMean_apply, div_eq_inv_mul,
    PiLp.smul_apply, smul_eq_mul, finset_sum_ofLp]

/-- For every group `S` (empty or nonempty), `ProbabilityTheory.clusterWCSS` at `groupMeanX S X`
equals `ProbabilityTheory.clusterWCSS` at `S.centroid ℝ X`. -/
theorem clusterWCSS_groupMeanX_eq_centroid {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.clusterWCSS S X (groupMeanX S X) =
      ProbabilityTheory.clusterWCSS S X (S.centroid ℝ X) := by
  by_cases hS : S.Nonempty
  · rw [groupMeanX_eq_centroid hS]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, ProbabilityTheory.clusterWCSS_empty,
      ProbabilityTheory.clusterWCSS_empty]

/-- Group-level sample mean `groupMeanY S yScore` of scored target responses `yScore` over
`S : Finset (Fin N)`. -/
noncomputable def groupMeanY {N : ℕ} (S : Finset (Fin N)) (yScore : Fin N → ℝ) : ℝ :=
  ProbabilityTheory.finsetSampleMean S yScore

/-- Definitional unfolding of `groupMeanY`. -/
theorem groupMeanY_def {N : ℕ} (S : Finset (Fin N)) (yScore : Fin N → ℝ) :
    groupMeanY S yScore = ProbabilityTheory.finsetSampleMean S yScore := rfl

/-- Evaluation formula for `groupMeanY`. -/
@[simp, grind =]
theorem groupMeanY_apply {N : ℕ} (S : Finset (Fin N)) (yScore : Fin N → ℝ) :
    groupMeanY S yScore = (∑ m ∈ S, yScore m) / (S.card : ℝ) := rfl

/-- On any nonempty group `S`, if all group scores lie in `(0, 1)`, then `groupMeanY S yScore`
also lies in `(0, 1)`. -/
theorem groupMeanY_mem_Ioo {N : ℕ} {S : Finset (Fin N)} (hS : S.Nonempty)
    {yScore : Fin N → ℝ} (hy : ∀ m ∈ S, yScore m ∈ Set.Ioo (0 : ℝ) 1) :
    groupMeanY S yScore ∈ Set.Ioo (0 : ℝ) 1 := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum_pos : 0 < ∑ m ∈ S, yScore m := by
    simpa using Finset.sum_lt_sum_of_nonempty hS fun m hm ↦ (hy m hm).1
  have hsum_lt : ∑ m ∈ S, yScore m < (S.card : ℝ) := by
    simpa using Finset.sum_lt_sum_of_nonempty hS fun m hm ↦ (hy m hm).2
  rw [groupMeanY_apply]
  exact ⟨div_pos hsum_pos hcard, (div_lt_one hcard).mpr hsum_lt⟩

/-- On any nonempty group `S`, if all group scores lie in `[0, 1]`, then `groupMeanY S yScore`
also lies in `[0, 1]`. -/
theorem groupMeanY_mem_Icc {N : ℕ} {S : Finset (Fin N)} (hS : S.Nonempty)
    {yScore : Fin N → ℝ} (hy : ∀ m ∈ S, yScore m ∈ Set.Icc (0 : ℝ) 1) :
    groupMeanY S yScore ∈ Set.Icc (0 : ℝ) 1 := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum_nn : 0 ≤ ∑ m ∈ S, yScore m := Finset.sum_nonneg fun m hm ↦ (hy m hm).1
  have hsum_le : ∑ m ∈ S, yScore m ≤ (S.card : ℝ) := by
    simpa using Finset.sum_le_sum fun m hm ↦ (hy m hm).2
  rw [groupMeanY_apply]
  exact ⟨div_nonneg hsum_nn hcard.le, (div_le_one hcard).mpr hsum_le⟩

/-- Monotonicity of `groupMeanY` across ordered score groups. -/
theorem groupMeanY_le_of_forall_le {N : ℕ} {A B : Finset (Fin N)}
    (hA : A.Nonempty) (hB : B.Nonempty) {s : Fin N → ℝ}
    (hab : ∀ a ∈ A, ∀ b ∈ B, s a ≤ s b) :
    groupMeanY A s ≤ groupMeanY B s := by
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hcross : (B.card : ℝ) * ∑ a ∈ A, s a ≤ (A.card : ℝ) * ∑ b ∈ B, s b := by
    calc
      (B.card : ℝ) * ∑ a ∈ A, s a
          = ∑ _b ∈ B, ∑ a ∈ A, s a := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ B, ∑ _a ∈ A, s b :=
            Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun a ha ↦ hab a ha b hb
      _ = (A.card : ℝ) * ∑ b ∈ B, s b := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [groupMeanY_apply, groupMeanY_apply, div_le_div_iff₀ hA_pos hB_pos]
  linarith

/-- Empirical (population-denominator `1 / |S|`) variance-covariance matrix of covariates `X` over
a group `S : Finset (Fin N)`. -/
noncomputable def groupEmpCov {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j₁ j₂ : Fin d ↦
    (∑ m ∈ S,
      ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁) *
        ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂)) / (S.card : ℝ)

/-- Definitional unfolding of `groupEmpCov`. -/
theorem groupEmpCov_def {N d : ℕ} (S : Finset (Fin N)) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    groupEmpCov S X =
      Matrix.of fun j₁ j₂ : Fin d ↦
        (∑ m ∈ S,
          ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁) *
            ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂)) / (S.card : ℝ) := rfl

/-- Entrywise evaluation of `groupEmpCov`. -/
@[simp, grind =]
theorem groupEmpCov_apply {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (j₁ j₂ : Fin d) :
    groupEmpCov S X j₁ j₂ =
      (∑ m ∈ S,
        ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁) *
          ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂)) / (S.card : ℝ) := rfl

/-- Unbiased (Bessel-corrected denominator `1 / (|S| - 1)`) sample variance-covariance matrix of
covariates `X` over a group `S : Finset (Fin N)`. -/
noncomputable def groupSampleCov {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j₁ j₂ : Fin d ↦
    (∑ m ∈ S,
      ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁) *
        ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂)) / ((S.card - 1 : ℕ) : ℝ)

/-- Definitional unfolding of `groupSampleCov`. -/
theorem groupSampleCov_def {N d : ℕ} (S : Finset (Fin N)) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    groupSampleCov S X =
      Matrix.of fun j₁ j₂ : Fin d ↦
        (∑ m ∈ S,
          ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁) *
            ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂)) / ((S.card - 1 : ℕ) : ℝ) := rfl

/-- Entrywise evaluation of `groupSampleCov`. -/
@[simp, grind =]
theorem groupSampleCov_apply {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (j₁ j₂ : Fin d) :
    groupSampleCov S X j₁ j₂ =
      (∑ m ∈ S,
        ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁) *
          ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂)) / ((S.card - 1 : ℕ) : ℝ) := rfl

/-- When `1 ≤ S.card`, the denominator `((S.card - 1 : ℕ) : ℝ)` in `groupSampleCov` coincides with
`(S.card : ℝ) - 1`. -/
theorem groupSampleCov_apply_of_one_le {N d : ℕ} {S : Finset (Fin N)} (hS : 1 ≤ S.card)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (j₁ j₂ : Fin d) :
    groupSampleCov S X j₁ j₂ =
      (∑ m ∈ S,
        ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁) *
          ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂)) / ((S.card : ℝ) - 1) := by
  rw [groupSampleCov_apply, Nat.cast_sub hS, Nat.cast_one]

/-- Scaling relation `(|S| - 1) • groupSampleCov S X = |S| • groupEmpCov S X` for `1 ≤ |S|`. -/
theorem card_sub_one_smul_groupSampleCov {N d : ℕ} {S : Finset (Fin N)} (hS : 1 ≤ S.card)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ((S.card : ℝ) - 1) • groupSampleCov S X = (S.card : ℝ) • groupEmpCov S X := by
  ext j₁ j₂
  simp only [Matrix.smul_apply, smul_eq_mul, groupSampleCov_apply_of_one_le hS, groupEmpCov_apply]
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1le : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  rcases eq_or_lt_of_le h1le with h1 | hgt
  · have hS1 : S.card = 1 := by exact_mod_cast h1.symm
    obtain ⟨m₀, rfl⟩ := Finset.card_eq_one.mp hS1
    simp [groupMeanX_singleton]
  · have hsub : (S.card : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
    rw [mul_div_cancel₀ _ hsub, mul_div_cancel₀ _ hcard]

private lemma quadForm_scaledScatter {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (denom : ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ (Matrix.of fun j₁ j₂ : Fin d ↦
      (∑ m ∈ S,
        ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁) *
          ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂)) / denom) *ᵥ u =
      (∑ m ∈ S,
        (inner ℝ (WithLp.toLp 2 u) (X m) -
          inner ℝ (WithLp.toLp 2 u) (groupMeanX S X)) ^ 2) / denom := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  have h1 :
      ∑ j₁ : Fin d, u j₁ * ∑ j₂ : Fin d,
        ((∑ m ∈ S,
          ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁) *
            ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂)) / denom) * u j₂ =
      (∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ m ∈ S,
        (u j₁ * ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁)) *
          (u j₂ * ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂))) / denom := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hinner :
        ((∑ m ∈ S,
          ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁) *
            ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂)) / denom) * u j₂ =
        (∑ m ∈ S,
          ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁) *
            (u j₂ * ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂))) / denom := by
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      exact congrArg (· / denom) (Finset.sum_congr rfl fun m _ ↦ by ring)
    rw [hinner, mul_div_assoc', Finset.mul_sum]
    exact congrArg (· / denom) (Finset.sum_congr rfl fun m _ ↦ by ring)
  rw [h1]
  congr 1
  rw [Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hprod :
      ∑ j₁ : Fin d, ∑ j₂ : Fin d,
        (u j₁ * ((X m).ofLp j₁ - (groupMeanX S X).ofLp j₁)) *
          (u j₂ * ((X m).ofLp j₂ - (groupMeanX S X).ofLp j₂)) =
      (∑ j : Fin d, u j * ((X m).ofLp j - (groupMeanX S X).ofLp j)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hprod]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form identity for `groupEmpCov`: `wᵀ (groupEmpCov S X) w` equals the empirical mean
of squared centered inner products `(⟪w, X m⟫ - ⟪w, groupMeanX S X⟫)^2` over `S`. -/
theorem quadForm_groupEmpCov {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    w.ofLp ⬝ᵥ groupEmpCov S X *ᵥ w.ofLp =
      (∑ m ∈ S, (inner ℝ w (X m) - inner ℝ w (groupMeanX S X)) ^ 2) / (S.card : ℝ) := by
  simpa [groupEmpCov_def] using quadForm_scaledScatter S X (S.card : ℝ) w.ofLp

/-- Quadratic form identity for `groupSampleCov`: `wᵀ (groupSampleCov S X) w` equals the sum of
squared centered inner products `(⟪w, X m⟫ - ⟪w, groupMeanX S X⟫)^2` divided by `|S| - 1`. -/
theorem quadForm_groupSampleCov {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    w.ofLp ⬝ᵥ groupSampleCov S X *ᵥ w.ofLp =
      (∑ m ∈ S, (inner ℝ w (X m) - inner ℝ w (groupMeanX S X)) ^ 2) / ((S.card - 1 : ℕ) : ℝ) := by
  simpa [groupSampleCov_def] using quadForm_scaledScatter S X ((S.card - 1 : ℕ) : ℝ) w.ofLp

/-- Unconditional symmetry of the empirical covariance matrix `groupEmpCov S X`. -/
theorem isSymm_groupEmpCov {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : (groupEmpCov S X).IsSymm := by
  ext j₁ j₂
  simp only [Matrix.transpose_apply, groupEmpCov_apply]
  exact congrArg (· / (S.card : ℝ)) (Finset.sum_congr rfl fun m _ ↦ mul_comm _ _)

/-- Unconditional positive semidefiniteness of the empirical covariance matrix `groupEmpCov S X`.
-/
theorem posSemidef_groupEmpCov {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : (groupEmpCov S X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact isSymm_groupEmpCov S X
  · simpa only [star_trivial, quadForm_groupEmpCov S X (WithLp.toLp 2 u)] using
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Unconditional symmetry of the unbiased sample covariance matrix `groupSampleCov S X`. -/
theorem isSymm_groupSampleCov {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : (groupSampleCov S X).IsSymm := by
  ext j₁ j₂
  simp only [Matrix.transpose_apply, groupSampleCov_apply]
  exact congrArg (· / ((S.card - 1 : ℕ) : ℝ)) (Finset.sum_congr rfl fun m _ ↦ mul_comm _ _)

/-- Unconditional positive semidefiniteness of the unbiased sample covariance matrix
`groupSampleCov S X`. -/
theorem posSemidef_groupSampleCov {N d : ℕ} (S : Finset (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : (groupSampleCov S X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact isSymm_groupSampleCov S X
  · simpa only [star_trivial, quadForm_groupSampleCov S X (WithLp.toLp 2 u)] using
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- When `S` has at most one observation (`S.card ≤ 1`), `groupEmpCov S X` vanishes identically. -/
theorem groupEmpCov_eq_zero_of_card_le_one {N d : ℕ} {S : Finset (Fin N)} (hS : S.card ≤ 1)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : groupEmpCov S X = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]
    ext j₁ j₂
    simp [groupEmpCov_apply]
  · obtain ⟨m₀, rfl⟩ := Finset.card_eq_one.mp h1
    ext j₁ j₂
    simp [groupEmpCov_apply, groupMeanX_singleton]

/-- When `S` has at most one observation (`S.card ≤ 1`), `groupSampleCov S X` vanishes
identically. -/
theorem groupSampleCov_eq_zero_of_card_le_one {N d : ℕ} {S : Finset (Fin N)} (hS : S.card ≤ 1)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : groupSampleCov S X = 0 := by
  have hsub : S.card - 1 = 0 := by omega
  ext j₁ j₂
  simp [groupSampleCov_apply, hsub]

end GroupStatistics

/-! ### K-Means Partitions, Balanced Q-Quantile Partitions, and $(P_4)$ Convexity Bridge -/

section ClusteringAndQuantiles

/-- Any cluster assignment `c : Fin N → Fin K` induces a valid cluster partition of `Finset.univ`
via `ProbabilityTheory.clusterFiber c`. -/
theorem isClusterPartition_clusterFiber_fin {N K : ℕ} (c : Fin N → Fin K) :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin N))
      (Finset.univ : Finset (Fin K)) (ProbabilityTheory.clusterFiber c) :=
  ProbabilityTheory.isClusterPartition_clusterFiber c

/-- If every cluster in a cluster partition `K : Fin G → Finset (Fin N)` of `Finset.univ` has at
least `2` observations, then `2 * G ≤ N`. -/
theorem two_mul_le_of_isClusterPartition_forall_two_le_card {N G : ℕ}
    {K : Fin G → Finset (Fin N)}
    (hK : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin N))
      (Finset.univ : Finset (Fin G)) K)
    (h2 : ∀ g : Fin G, 2 ≤ (K g).card) : 2 * G ≤ N := by
  have hsum : ∑ g : Fin G, (K g).card = N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hK.card_sum
  calc
    2 * G = ∑ _g : Fin G, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ g : Fin G, (K g).card := Finset.sum_le_sum fun g _ ↦ h2 g
    _ = N := hsum

/-- If every cluster fiber of an assignment `c : Fin N → Fin K` contains at least `2` points, then
`2 * K ≤ N`. -/
theorem two_mul_le_of_forall_two_le_card {N K : ℕ} (c : Fin N → Fin K)
    (h2 : ∀ k : Fin K, 2 ≤ (ProbabilityTheory.clusterFiber c k).card) : 2 * K ≤ N :=
  two_mul_le_of_isClusterPartition_forall_two_le_card
    (ProbabilityTheory.isClusterPartition_clusterFiber c) h2

/-- Contrapositive unit-cluster warning: whenever `N < 2 * K`, any assignment `c : Fin N → Fin K`
has at least one cluster with at most `1` observation. -/
theorem exists_card_le_one_of_lt_two_mul {N K : ℕ} (c : Fin N → Fin K) (h : N < 2 * K) :
    ∃ k : Fin K, (ProbabilityTheory.clusterFiber c k).card ≤ 1 := by
  by_contra! hall
  linarith [two_mul_le_of_forall_two_le_card c hall]

/-- Nearest-centroid assignment on `Fin N → EuclideanSpace ℝ (Fin d)` induced by cluster centers
`μ : Fin K → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def kmeansNearestAssign {N d K : ℕ} [NeZero K]
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    Fin N → Fin K :=
  fun m ↦ ProbabilityTheory.genVoronoiAssign
    (fun u v : EuclideanSpace ℝ (Fin d) ↦ ‖u - v‖ ^ 2) μ (X m)

/-- Definitional unfolding of `kmeansNearestAssign`. -/
theorem kmeansNearestAssign_def {N d K : ℕ} [NeZero K]
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    kmeansNearestAssign X μ =
      fun m ↦ ProbabilityTheory.genVoronoiAssign
        (fun u v : EuclideanSpace ℝ (Fin d) ↦ ‖u - v‖ ^ 2) μ (X m) := rfl

/-- One Lloyd step (nearest-centroid Voronoi reassignment followed by `groupMeanX` centroid update)
monotonically decreases `ProbabilityTheory.partitionWCSS` relative to any initial assignment `c`
and centers `μ`. -/
theorem kmeansLloydStep_wcss_le {N d K : ℕ} [NeZero K]
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → Fin K)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.partitionWCSS Finset.univ
        (ProbabilityTheory.clusterFiber (kmeansNearestAssign X μ)) X
        (fun k ↦ groupMeanX (ProbabilityTheory.clusterFiber (kmeansNearestAssign X μ) k) X) ≤
      ProbabilityTheory.partitionWCSS Finset.univ
        (ProbabilityTheory.clusterFiber c) X μ := by
  have hvor : ∀ m ∈ (Finset.univ : Finset (Fin N)), ∀ k ∈ (Finset.univ : Finset (Fin K)),
      ‖X m - μ (kmeansNearestAssign X μ m)‖ ≤ ‖X m - μ k‖ := by
    intro m _ k _
    have hsq := ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign
      (fun u v : EuclideanSpace ℝ (Fin d) ↦ ‖u - v‖ ^ 2) μ (X m) k
    have habs : |‖X m - μ (kmeansNearestAssign X μ m)‖| ≤ |‖X m - μ k‖| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  have hcent :
      ProbabilityTheory.partitionWCSS Finset.univ
          (ProbabilityTheory.clusterFiber (kmeansNearestAssign X μ)) X
          (fun k ↦ groupMeanX (ProbabilityTheory.clusterFiber (kmeansNearestAssign X μ) k) X) =
        ProbabilityTheory.partitionWCSS Finset.univ
          (ProbabilityTheory.voronoiCluster Finset.univ (kmeansNearestAssign X μ)) X
          (fun k ↦ (ProbabilityTheory.voronoiCluster Finset.univ
            (kmeansNearestAssign X μ) k).centroid ℝ X) := by
    simp only [ProbabilityTheory.partitionWCSS_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [clusterWCSS_groupMeanX_eq_centroid, ← ProbabilityTheory.clusterFiber_eq_voronoiCluster]
  rw [hcent]
  exact ProbabilityTheory.partitionWCSS_lloydStep_le
    (ProbabilityTheory.isClusterPartition_clusterFiber c)
    (fun _ _ ↦ Finset.mem_univ _) X μ hvor

/-- Auxiliary Euclidean division bound `(r * Q) / N < Q` when `r < N` and `0 < Q`. -/
lemma quantileBucketIndex_lt {r N Q : ℕ} (hr : r < N) (hQ : 0 < Q) : (r * Q) / N < Q := by
  rw [Nat.div_lt_iff_lt_mul (lt_of_le_of_lt (Nat.zero_le r) hr)]
  simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hr hQ

/-- Balanced Q-quantile rank assignment: sorts sample indices by `Tuple.sort s` and maps rank
`r = (Tuple.sort s).symm m` to quantile bucket `⌊r * Q / N⌋ : Fin Q`. -/
noncomputable def quantileAssign {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q) (m : Fin N) :
    Fin Q :=
  ⟨(((Tuple.sort s).symm m).val * Q) / N,
    quantileBucketIndex_lt ((Tuple.sort s).symm m).isLt hQ⟩

/-- Definitional unfolding of `quantileAssign`. -/
theorem quantileAssign_def {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q) (m : Fin N) :
    quantileAssign s Q hQ m =
      ⟨(((Tuple.sort s).symm m).val * Q) / N,
        quantileBucketIndex_lt ((Tuple.sort s).symm m).isLt hQ⟩ := rfl

/-- Underlying `ℕ` bucket index `(quantileAssign s Q hQ m).val`. -/
@[simp, grind =]
theorem quantileAssign_val {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q) (m : Fin N) :
    (quantileAssign s Q hQ m).val = (((Tuple.sort s).symm m).val * Q) / N := rfl

/-- The `k`-th Q-quantile bucket `quantileBucket s Q hQ k` consisting of all sample indices
assigned to quantile level `k : Fin Q`. -/
noncomputable def quantileBucket {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q) (k : Fin Q) :
    Finset (Fin N) :=
  ProbabilityTheory.clusterFiber (quantileAssign s Q hQ) k

/-- Definitional unfolding of `quantileBucket`. -/
theorem quantileBucket_def {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q) (k : Fin Q) :
    quantileBucket s Q hQ k = ProbabilityTheory.clusterFiber (quantileAssign s Q hQ) k := rfl

/-- Membership characterization for `quantileBucket`. -/
@[simp, grind =]
theorem mem_quantileBucket_iff {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q)
    (k : Fin Q) (m : Fin N) :
    m ∈ quantileBucket s Q hQ k ↔ quantileAssign s Q hQ m = k :=
  ProbabilityTheory.mem_clusterFiber_iff (quantileAssign s Q hQ) k m

/-- The Q-quantile buckets form a valid `ProbabilityTheory.IsClusterPartition` of `Finset.univ`.
-/
theorem isClusterPartition_quantileBucket {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin N))
      (Finset.univ : Finset (Fin Q)) (quantileBucket s Q hQ) :=
  ProbabilityTheory.isClusterPartition_clusterFiber (quantileAssign s Q hQ)

/-- The cardinalities of all Q-quantile buckets sum to `N`. -/
theorem sum_card_quantileBucket {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∑ k : Fin Q, (quantileBucket s Q hQ k).card = N := by
  simpa only [quantileBucket_def, Fintype.card_fin] using
    ProbabilityTheory.sum_card_clusterFiber (quantileAssign s Q hQ)

private lemma ceil_div_le_iff_mul_le {M Q r : ℕ} (hQ : 0 < Q) :
    (M + Q - 1) / Q ≤ r ↔ M ≤ r * Q := by
  constructor
  · intro h
    have hlt : M + Q - 1 < (r + 1) * Q :=
      (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_of_le h)
    have hmul : (r + 1) * Q = r * Q + Q := Nat.succ_mul r Q
    omega
  · intro h
    have hlt : M + Q - 1 < (r + 1) * Q := by
      have hmul : (r + 1) * Q = r * Q + Q := Nat.succ_mul r Q
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hQ).mpr hlt)

private lemma lt_ceil_div_iff_lt_mul {M Q r : ℕ} (hQ : 0 < Q) :
    r < (M + Q - 1) / Q ↔ r * Q < M := by
  have h := ceil_div_le_iff_mul_le (M := M) (Q := Q) (r := r) hQ
  omega

private lemma div_eq_iff_ceil_Ico {r Q N k : ℕ} (hQ : 0 < Q) (hN : 0 < N) :
    (r * Q) / N = k ↔
      (k * N + Q - 1) / Q ≤ r ∧ r < ((k + 1) * N + Q - 1) / Q := by
  have h1 : k ≤ (r * Q) / N ↔ k * N ≤ r * Q := Nat.le_div_iff_mul_le hN
  have h2 : (r * Q) / N < k + 1 ↔ r * Q < (k + 1) * N := Nat.div_lt_iff_lt_mul hN
  have heq : (r * Q) / N = k ↔ k ≤ (r * Q) / N ∧ (r * Q) / N < k + 1 := by omega
  rw [heq, h1, h2, ceil_div_le_iff_mul_le hQ, lt_ceil_div_iff_lt_mul hQ]

/-- Exact cardinality formula for each Q-quantile bucket `quantileBucket s Q hQ k`:
`((k.val + 1) * N + Q - 1) / Q - (k.val * N + Q - 1) / Q`. -/
theorem card_quantileBucket_eq {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q) (k : Fin Q) :
    (quantileBucket s Q hQ k).card =
      ((k.val + 1) * N + Q - 1) / Q - (k.val * N + Q - 1) / Q := by
  let L : ℕ := (k.val * N + Q - 1) / Q
  let R : ℕ := ((k.val + 1) * N + Q - 1) / Q
  have hR_le : R ≤ N := by
    have hmul : (k.val + 1) * N ≤ Q * N := Nat.mul_le_mul_right N k.isLt
    have hlt : (k.val + 1) * N + Q - 1 < (N + 1) * Q := by
      have : (N + 1) * Q = Q * N + Q := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hQ).mpr hlt)
  have hbij : (quantileBucket s Q hQ k).card = (Finset.Ico L R).card := by
    refine Finset.card_bij (fun m _ ↦ ((Tuple.sort s).symm m).val) ?_ ?_ ?_
    · intro m hm
      have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) m.isLt
      have hassign : (((Tuple.sort s).symm m).val * Q) / N = k.val := by
        simpa [mem_quantileBucket_iff, Fin.ext_iff] using hm
      rw [Finset.mem_Ico]
      exact (div_eq_iff_ceil_Ico hQ hN).mp hassign
    · intro m₁ _ m₂ _ heq
      exact (Tuple.sort s).symm.injective (Fin.ext heq)
    · intro r hr
      rw [Finset.mem_Ico] at hr
      have hrN : r < N := lt_of_lt_of_le hr.2 hR_le
      have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hrN
      let rFin : Fin N := ⟨r, hrN⟩
      refine ⟨Tuple.sort s rFin, ?_, by simp [rFin]⟩
      rw [mem_quantileBucket_iff, Fin.ext_iff, quantileAssign_val]
      simp only [Equiv.symm_apply_apply, rFin]
      exact (div_eq_iff_ceil_Ico hQ hN).mpr hr
  rw [hbij, Nat.card_Ico]

/-- Remainder-split cardinality formula for each Q-quantile bucket:
`(quantileBucket s Q hQ k).card = N / Q + if Q ≤ (k.val * N + Q - 1) % Q + N % Q then 1 else 0`. -/
theorem card_quantileBucket_eq_div_add {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q) (k : Fin Q) :
    (quantileBucket s Q hQ k).card =
      N / Q + if Q ≤ (k.val * N + Q - 1) % Q + N % Q then 1 else 0 := by
  rw [card_quantileBucket_eq s Q hQ k]
  have hadd : (k.val + 1) * N + Q - 1 = (k.val * N + Q - 1) + N := by
    have : (k.val + 1) * N = k.val * N + N := Nat.succ_mul k.val N
    omega
  rw [hadd, Nat.add_div hQ, add_assoc, Nat.add_sub_cancel_left]

/-- Lower bound `N / Q ≤ (quantileBucket s Q hQ k).card` on every Q-quantile bucket size. -/
theorem div_le_card_quantileBucket {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q) (k : Fin Q) :
    N / Q ≤ (quantileBucket s Q hQ k).card := by
  rw [card_quantileBucket_eq_div_add s Q hQ k]
  exact Nat.le_add_right _ _

/-- Upper bound `(quantileBucket s Q hQ k).card ≤ N / Q + 1` on every Q-quantile bucket size. -/
theorem card_quantileBucket_le_div_add_one {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q)
    (k : Fin Q) : (quantileBucket s Q hQ k).card ≤ N / Q + 1 := by
  rw [card_quantileBucket_eq_div_add s Q hQ k]
  split_ifs <;> omega

/-- Any two Q-quantile buckets differ in cardinality by at most `1`. -/
theorem card_quantileBucket_le_add_one {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q)
    (k₁ k₂ : Fin Q) : (quantileBucket s Q hQ k₁).card ≤ (quantileBucket s Q hQ k₂).card + 1 := by
  have h1 := card_quantileBucket_le_div_add_one s Q hQ k₁
  have h2 := div_le_card_quantileBucket s Q hQ k₂
  omega

/-- Non-unit quantile bucket guarantee: whenever `2 * Q ≤ N`, every Q-quantile bucket contains
at least `2` observations. -/
theorem two_le_card_quantileBucket {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q)
    (hN : 2 * Q ≤ N) (k : Fin Q) : 2 ≤ (quantileBucket s Q hQ k).card :=
  ((Nat.le_div_iff_mul_le hQ).mpr hN).trans (div_le_card_quantileBucket s Q hQ k)

/-- Whenever `Q ≤ N`, every Q-quantile bucket is nonempty. -/
theorem nonempty_quantileBucket {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q)
    (hN : Q ≤ N) (k : Fin Q) : (quantileBucket s Q hQ k).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard : (quantileBucket s Q hQ k).card = 0 := by simp [hemp]
  have hdiv : 1 ≤ N / Q := (Nat.le_div_iff_mul_le hQ).mpr (by simpa using hN)
  have hle := div_le_card_quantileBucket s Q hQ k
  omega

/-- Score monotonicity across Q-quantile buckets: if `k₁ < k₂`, `m₁ ∈ quantileBucket s Q hQ k₁`,
and `m₂ ∈ quantileBucket s Q hQ k₂`, then `s m₁ ≤ s m₂`. -/
theorem quantileBucket_score_mono {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q)
    {k₁ k₂ : Fin Q} (hk : k₁ < k₂)
    {m₁ m₂ : Fin N} (hm₁ : m₁ ∈ quantileBucket s Q hQ k₁)
    (hm₂ : m₂ ∈ quantileBucket s Q hQ k₂) : s m₁ ≤ s m₂ := by
  have h1 : (((Tuple.sort s).symm m₁).val * Q) / N = k₁.val := by
    simpa [mem_quantileBucket_iff, Fin.ext_iff] using hm₁
  have h2 : (((Tuple.sort s).symm m₂).val * Q) / N = k₂.val := by
    simpa [mem_quantileBucket_iff, Fin.ext_iff] using hm₂
  have hdiv_lt :
      (((Tuple.sort s).symm m₁).val * Q) / N < (((Tuple.sort s).symm m₂).val * Q) / N := by
    rw [h1, h2]
    exact hk
  have hr_lt : (Tuple.sort s).symm m₁ < (Tuple.sort s).symm m₂ :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_div_lt_div hdiv_lt)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using Tuple.monotone_sort s hr_lt.le

/-- Monotonicity of group-level mean scores `groupMeanY` across Q-quantile buckets when `Q ≤ N`. -/
theorem groupMeanY_quantileBucket_mono {N : ℕ} (s : Fin N → ℝ) (Q : ℕ) (hQ : 0 < Q)
    (hN : Q ≤ N) {k₁ k₂ : Fin Q} (hk : k₁ ≤ k₂) :
    groupMeanY (quantileBucket s Q hQ k₁) s ≤ groupMeanY (quantileBucket s Q hQ k₂) s := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact le_rfl
  · exact groupMeanY_le_of_forall_le
      (nonempty_quantileBucket s Q hQ hN k₁)
      (nonempty_quantileBucket s Q hQ hN k₂)
      fun _ hm₁ _ hm₂ ↦ quantileBucket_score_mono s Q hQ hlt hm₁ hm₂

/-- Convexity of the cleared-denominator second-order cone feasible set `feasibleSetSOCP_p4`
formed from unbiased group sample covariances `groupSampleCov (K g) X` and group covariate means
`groupMeanX (K g) X` for any family of groups `K : Fin G → Finset (Fin N)`. -/
theorem convex_feasibleSetSOCP_p4_groupSampleCov {N d G : ℕ}
    (K : Fin G → Finset (Fin N)) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (α : Fin G → ℝ) {β : Fin G → ℝ} (hβ : ∀ g : Fin G, β g ∈ Set.Ioo (0 : ℝ) 1) :
    Convex ℝ
      (feasibleSetSOCP_p4 (fun g ↦ groupSampleCov (K g) X)
        (fun g ↦ groupMeanX (K g) X) α β) :=
  convex_feasibleSetSOCP_p4 (fun g ↦ posSemidef_groupSampleCov (K g) X) _ α hβ

/-- Convexity of `feasibleSetSOCP_p4` formed from empirical group covariances `groupEmpCov (K g) X`
and group covariate means `groupMeanX (K g) X`. -/
theorem convex_feasibleSetSOCP_p4_groupEmpCov {N d G : ℕ}
    (K : Fin G → Finset (Fin N)) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (α : Fin G → ℝ) {β : Fin G → ℝ} (hβ : ∀ g : Fin G, β g ∈ Set.Ioo (0 : ℝ) 1) :
    Convex ℝ
      (feasibleSetSOCP_p4 (fun g ↦ groupEmpCov (K g) X)
        (fun g ↦ groupMeanX (K g) X) α β) :=
  convex_feasibleSetSOCP_p4 (fun g ↦ posSemidef_groupEmpCov (K g) X) _ α hβ

/-- Global convexity of the block-vector objective `objectiveP4` evaluated at group-level response
means `fun g ↦ groupMeanY (K g) yScore`. -/
theorem convexOn_univ_objectiveP4_groupMeanY {N G : ℕ} (d : ℕ)
    (K : Fin G → Finset (Fin N)) (yScore : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (objectiveP4 (d := d) (fun g ↦ groupMeanY (K g) yScore)) :=
  convexOn_univ_objectiveP4 d (fun g ↦ groupMeanY (K g) yScore)

/-- Convexity of the group-level objective `objectiveP4 (fun g ↦ groupMeanY (K g) yScore)` on the
cleared-denominator SOCP feasible set induced by `groupSampleCov` and `groupMeanX`. -/
theorem convexOn_feasibleSetSOCP_p4_groupSampleCov_objectiveP4 {N d G : ℕ}
    (K : Fin G → Finset (Fin N)) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (yScore : Fin N → ℝ) (α : Fin G → ℝ) {β : Fin G → ℝ}
    (hβ : ∀ g : Fin G, β g ∈ Set.Ioo (0 : ℝ) 1) :
    ConvexOn ℝ
      (feasibleSetSOCP_p4 (fun g ↦ groupSampleCov (K g) X)
        (fun g ↦ groupMeanX (K g) X) α β)
      (objectiveP4 (fun g ↦ groupMeanY (K g) yScore)) :=
  convexOn_feasibleSetSOCP_p4_objectiveP4
    (fun g ↦ posSemidef_groupSampleCov (K g) X) _ α hβ _

/-- Whenever every group `K g` is nonempty and all scores `yScore m` lie in `[0, 1]`, all group
mean targets `groupMeanY (K g) yScore` lie in `[0, 1]`. -/
theorem groupMeanY_partition_mem_Icc {N G : ℕ} {K : Fin G → Finset (Fin N)}
    (hne : ∀ g : Fin G, (K g).Nonempty) {yScore : Fin N → ℝ}
    (hy : ∀ m : Fin N, yScore m ∈ Set.Icc (0 : ℝ) 1) (g : Fin G) :
    groupMeanY (K g) yScore ∈ Set.Icc (0 : ℝ) 1 :=
  groupMeanY_mem_Icc (hne g) fun m _ ↦ hy m

end ClusteringAndQuantiles

/-! ### Simulated Annealing and Validation-Selection Loop -/

section AlgorithmsAndSelection

/-- State `(w, α, β)` of the simulated annealing hyperparameter search over chance-constraint
parameters `α ≥ 0`, `β ∈ (0, 1)` and associated logistic regression weight vector
`w : EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure SAState (d : ℕ) where
  /-- Logistic regression weight vector `w ∈ ℝ^d`. -/
  w : EuclideanSpace ℝ (Fin d)
  /-- Chance-constraint tolerance parameter `α`. -/
  α : ℝ
  /-- Chance-constraint probability level `β`. -/
  β : ℝ

/-- Deterministic improvement step of simulated annealing: accepts candidate `cand` if its
training `logisticLoss` does not exceed the current state's loss and its parameters satisfy
`0 ≤ cand.α` and `cand.β ∈ Set.Ioo 0 1`. -/
noncomputable def saGreedyStep {N d : ℕ} (X_train : Fin N → EuclideanSpace ℝ (Fin d))
    (y_train : Fin N → ℝ) (cur cand : SAState d) : SAState d := by
  classical
  exact if logisticLoss X_train y_train cand.w ≤ logisticLoss X_train y_train cur.w ∧
      0 ≤ cand.α ∧ cand.β ∈ Set.Ioo (0 : ℝ) 1 then cand else cur

/-- Definitional unfolding of `saGreedyStep`. -/
theorem saGreedyStep_def {N d : ℕ} (X_train : Fin N → EuclideanSpace ℝ (Fin d))
    (y_train : Fin N → ℝ) (cur cand : SAState d) :
    saGreedyStep X_train y_train cur cand =
      (by
        classical
        exact if logisticLoss X_train y_train cand.w ≤ logisticLoss X_train y_train cur.w ∧
            0 ≤ cand.α ∧ cand.β ∈ Set.Ioo (0 : ℝ) 1 then cand else cur) := rfl

/-- `saGreedyStep` never increases the training `logisticLoss`. -/
theorem saGreedyStep_loss_le {N d : ℕ} (X_train : Fin N → EuclideanSpace ℝ (Fin d))
    (y_train : Fin N → ℝ) (cur cand : SAState d) :
    logisticLoss X_train y_train (saGreedyStep X_train y_train cur cand).w ≤
      logisticLoss X_train y_train cur.w := by
  classical
  dsimp only [saGreedyStep]
  split_ifs with h
  · exact h.1
  · exact le_rfl

/-- `saGreedyStep` preserves the parameter domain `0 ≤ s.α` and `s.β ∈ Set.Ioo 0 1`. -/
theorem saGreedyStep_bounds {N d : ℕ} (X_train : Fin N → EuclideanSpace ℝ (Fin d))
    (y_train : Fin N → ℝ) {cur : SAState d}
    (hα : 0 ≤ cur.α) (hβ : cur.β ∈ Set.Ioo (0 : ℝ) 1) (cand : SAState d) :
    0 ≤ (saGreedyStep X_train y_train cur cand).α ∧
      (saGreedyStep X_train y_train cur cand).β ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  dsimp only [saGreedyStep]
  split_ifs with h
  · exact ⟨h.2.1, h.2.2⟩
  · exact ⟨hα, hβ⟩

/-- Multi-step fold of `saGreedyStep` over a list of candidate states. -/
noncomputable def runSAGreedy {N d : ℕ} (X_train : Fin N → EuclideanSpace ℝ (Fin d))
    (y_train : Fin N → ℝ) (init : SAState d) (cands : List (SAState d)) : SAState d :=
  cands.foldl (saGreedyStep X_train y_train) init

/-- `runSAGreedy` never increases training `logisticLoss` relative to `init` and preserves
parameter bounds `0 ≤ α` and `β ∈ Set.Ioo 0 1`. -/
theorem runSAGreedy_sound {N d : ℕ} (X_train : Fin N → EuclideanSpace ℝ (Fin d))
    (y_train : Fin N → ℝ) (init : SAState d) (cands : List (SAState d))
    (hα : 0 ≤ init.α) (hβ : init.β ∈ Set.Ioo (0 : ℝ) 1) :
    logisticLoss X_train y_train (runSAGreedy X_train y_train init cands).w ≤
        logisticLoss X_train y_train init.w ∧
      0 ≤ (runSAGreedy X_train y_train init cands).α ∧
      (runSAGreedy X_train y_train init cands).β ∈ Set.Ioo (0 : ℝ) 1 := by
  induction cands generalizing init with
  | nil => exact ⟨le_rfl, hα, hβ⟩
  | cons c cs ih =>
    simp only [runSAGreedy, List.foldl_cons]
    obtain ⟨hα', hβ'⟩ := saGreedyStep_bounds X_train y_train hα hβ c
    obtain ⟨hloss, hαf, hβf⟩ := ih (saGreedyStep X_train y_train init c) hα' hβ'
    exact ⟨hloss.trans (saGreedyStep_loss_le X_train y_train init c), hαf, hβf⟩

/-- Simulated annealing step `(cur, best) ↦ (cur', best')` combining Metropolis acceptance for the
active Markov-chain state `cur` with greedy best-so-far tracking `best` over valid candidates
`0 ≤ cand.α ∧ cand.β ∈ Set.Ioo 0 1`. -/
noncomputable def saBestTrackStep {N d : ℕ} (X_train : Fin N → EuclideanSpace ℝ (Fin d))
    (y_train : Fin N → ℝ) (acceptMetropolis : Bool)
    (state : SAState d × SAState d) (cand : SAState d) : SAState d × SAState d := by
  classical
  exact if 0 ≤ cand.α ∧ cand.β ∈ Set.Ioo (0 : ℝ) 1 then
    (if logisticLoss X_train y_train cand.w ≤ logisticLoss X_train y_train state.1.w ∨
        acceptMetropolis = true then cand else state.1,
     saGreedyStep X_train y_train state.2 cand)
  else
    state

/-- Definitional unfolding of `saBestTrackStep`. -/
theorem saBestTrackStep_def {N d : ℕ} (X_train : Fin N → EuclideanSpace ℝ (Fin d))
    (y_train : Fin N → ℝ) (acceptMetropolis : Bool)
    (state : SAState d × SAState d) (cand : SAState d) :
    saBestTrackStep X_train y_train acceptMetropolis state cand =
      (by
        classical
        exact if 0 ≤ cand.α ∧ cand.β ∈ Set.Ioo (0 : ℝ) 1 then
          (if logisticLoss X_train y_train cand.w ≤ logisticLoss X_train y_train state.1.w ∨
              acceptMetropolis = true then cand else state.1,
           saGreedyStep X_train y_train state.2 cand)
        else
          state) := rfl

/-- The incumbent best-so-far component of `saBestTrackStep` evolves identically to
`saGreedyStep`. -/
theorem saBestTrackStep_snd_eq_saGreedyStep {N d : ℕ}
    (X_train : Fin N → EuclideanSpace ℝ (Fin d)) (y_train : Fin N → ℝ)
    (acceptMetropolis : Bool) (state : SAState d × SAState d) (cand : SAState d) :
    (saBestTrackStep X_train y_train acceptMetropolis state cand).2 =
      saGreedyStep X_train y_train state.2 cand := by
  by_cases hdom : 0 ≤ cand.α ∧ cand.β ∈ Set.Ioo (0 : ℝ) 1
  · simp only [saBestTrackStep, eq_true hdom, ite_true]
  · simp only [saBestTrackStep, saGreedyStep, eq_false hdom, and_false, ite_false]

/-- `saBestTrackStep` monotonically non-increases the incumbent best-so-far training loss. -/
theorem saBestTrackStep_best_loss_le {N d : ℕ}
    (X_train : Fin N → EuclideanSpace ℝ (Fin d)) (y_train : Fin N → ℝ)
    (acceptMetropolis : Bool) (state : SAState d × SAState d) (cand : SAState d) :
    logisticLoss X_train y_train
        (saBestTrackStep X_train y_train acceptMetropolis state cand).2.w ≤
      logisticLoss X_train y_train state.2.w := by
  rw [saBestTrackStep_snd_eq_saGreedyStep]
  exact saGreedyStep_loss_le X_train y_train state.2 cand

/-- `saBestTrackStep` preserves the invariant that the incumbent best state has training loss at
most the active chain state's training loss, even across Metropolis uphill steps. -/
theorem saBestTrackStep_best_le_cur {N d : ℕ}
    (X_train : Fin N → EuclideanSpace ℝ (Fin d)) (y_train : Fin N → ℝ)
    (acceptMetropolis : Bool) {state : SAState d × SAState d}
    (hle : logisticLoss X_train y_train state.2.w ≤ logisticLoss X_train y_train state.1.w)
    (cand : SAState d) :
    logisticLoss X_train y_train
        (saBestTrackStep X_train y_train acceptMetropolis state cand).2.w ≤
      logisticLoss X_train y_train
        (saBestTrackStep X_train y_train acceptMetropolis state cand).1.w := by
  rw [saBestTrackStep_snd_eq_saGreedyStep]
  by_cases hdom : 0 ≤ cand.α ∧ cand.β ∈ Set.Ioo (0 : ℝ) 1
  · by_cases hbest : logisticLoss X_train y_train cand.w ≤ logisticLoss X_train y_train state.2.w
    · by_cases hcur :
          logisticLoss X_train y_train cand.w ≤ logisticLoss X_train y_train state.1.w ∨
            acceptMetropolis = true
      · simp only [saBestTrackStep, saGreedyStep, eq_true hdom, eq_true hbest, eq_true hcur,
          and_true, ite_true]; exact le_rfl
      · simp only [saBestTrackStep, saGreedyStep, eq_true hdom, eq_true hbest, eq_false hcur,
          and_true, ite_true, ite_false]; exact hbest.trans hle
    · by_cases hcur :
          logisticLoss X_train y_train cand.w ≤ logisticLoss X_train y_train state.1.w ∨
            acceptMetropolis = true
      · simp only [saBestTrackStep, saGreedyStep, eq_true hdom, eq_false hbest, eq_true hcur,
          and_true, ite_true, ite_false]; exact le_of_lt (not_le.mp hbest)
      · simp only [saBestTrackStep, saGreedyStep, eq_true hdom, eq_false hbest, eq_false hcur,
          and_true, ite_true, ite_false]; exact hle
  · simp only [saBestTrackStep, saGreedyStep, eq_false hdom, and_false, ite_false]; exact hle

/-- `saBestTrackStep` preserves the parameter bounds `0 ≤ α` and `β ∈ Set.Ioo 0 1` on both
components `(cur, best)`. -/
theorem saBestTrackStep_bounds {N d : ℕ}
    (X_train : Fin N → EuclideanSpace ℝ (Fin d)) (y_train : Fin N → ℝ)
    (acceptMetropolis : Bool) {state : SAState d × SAState d}
    (h1α : 0 ≤ state.1.α) (h1β : state.1.β ∈ Set.Ioo (0 : ℝ) 1)
    (h2α : 0 ≤ state.2.α) (h2β : state.2.β ∈ Set.Ioo (0 : ℝ) 1)
    (cand : SAState d) :
    (0 ≤ (saBestTrackStep X_train y_train acceptMetropolis state cand).1.α ∧
        (saBestTrackStep X_train y_train acceptMetropolis state cand).1.β ∈ Set.Ioo (0 : ℝ) 1) ∧
      (0 ≤ (saBestTrackStep X_train y_train acceptMetropolis state cand).2.α ∧
        (saBestTrackStep X_train y_train acceptMetropolis state cand).2.β ∈ Set.Ioo (0 : ℝ) 1) := by
  refine ⟨?_, ?_⟩
  · classical
    dsimp only [saBestTrackStep]
    split_ifs with hdom hcur
    · exact hdom
    · exact ⟨h1α, h1β⟩
    · exact ⟨h1α, h1β⟩
  · rw [saBestTrackStep_snd_eq_saGreedyStep]
    exact saGreedyStep_bounds X_train y_train h2α h2β cand

/-- Multi-step fold of `saBestTrackStep` over a list of `(acceptMetropolis, cand)` proposals,
initialized at `(init, init)`. -/
noncomputable def runSABestTrack {N d : ℕ} (X_train : Fin N → EuclideanSpace ℝ (Fin d))
    (y_train : Fin N → ℝ) (init : SAState d) (steps : List (Bool × SAState d)) :
    SAState d × SAState d :=
  steps.foldl (fun st p ↦ saBestTrackStep X_train y_train p.1 st p.2) (init, init)

/-- `runSABestTrack` returns an incumbent best state whose training `logisticLoss` is at most
`init`'s loss and at most the final active state's loss, while preserving `0 ≤ α` and
`β ∈ Set.Ioo 0 1`. -/
theorem runSABestTrack_sound {N d : ℕ} (X_train : Fin N → EuclideanSpace ℝ (Fin d))
    (y_train : Fin N → ℝ) (init : SAState d) (steps : List (Bool × SAState d))
    (hα : 0 ≤ init.α) (hβ : init.β ∈ Set.Ioo (0 : ℝ) 1) :
    logisticLoss X_train y_train (runSABestTrack X_train y_train init steps).2.w ≤
        logisticLoss X_train y_train init.w ∧
      logisticLoss X_train y_train (runSABestTrack X_train y_train init steps).2.w ≤
        logisticLoss X_train y_train (runSABestTrack X_train y_train init steps).1.w ∧
      0 ≤ (runSABestTrack X_train y_train init steps).2.α ∧
      (runSABestTrack X_train y_train init steps).2.β ∈ Set.Ioo (0 : ℝ) 1 := by
  suffices h :
      ∀ (st : SAState d × SAState d),
        logisticLoss X_train y_train st.2.w ≤ logisticLoss X_train y_train st.1.w →
        (0 ≤ st.1.α ∧ st.1.β ∈ Set.Ioo (0 : ℝ) 1) →
        (0 ≤ st.2.α ∧ st.2.β ∈ Set.Ioo (0 : ℝ) 1) →
        let res := steps.foldl (fun s p ↦ saBestTrackStep X_train y_train p.1 s p.2) st
        logisticLoss X_train y_train res.2.w ≤ logisticLoss X_train y_train st.2.w ∧
          logisticLoss X_train y_train res.2.w ≤ logisticLoss X_train y_train res.1.w ∧
          0 ≤ res.2.α ∧ res.2.β ∈ Set.Ioo (0 : ℝ) 1 from
    h (init, init) le_rfl ⟨hα, hβ⟩ ⟨hα, hβ⟩
  induction steps with
  | nil => intro st hle _ ⟨h2α, h2β⟩; exact ⟨le_rfl, hle, h2α, h2β⟩
  | cons p ps ih =>
    intro st hle ⟨h1α, h1β⟩ ⟨h2α, h2β⟩
    simp only [List.foldl_cons]
    obtain ⟨hb1', hb2'⟩ := saBestTrackStep_bounds X_train y_train p.1 h1α h1β h2α h2β p.2
    obtain ⟨hloss, hcur, hαf, hβf⟩ :=
      ih _ (saBestTrackStep_best_le_cur X_train y_train p.1 hle p.2) hb1' hb2'
    exact ⟨hloss.trans (saBestTrackStep_best_loss_le X_train y_train p.1 st p.2), hcur, hαf, hβf⟩

/-- Validation-accuracy selection state across cluster counts: stores the best weight vector
`bestW`, hyperparameters `bestAlpha` and `bestBeta`, best validation accuracy `bestAcc`, and
whether any candidate strictly beat the baseline logistic regression accuracy. -/
@[ext]
structure ValSelectState (d : ℕ) where
  /-- Current best weight vector `w ∈ ℝ^d`. -/
  bestW : EuclideanSpace ℝ (Fin d)
  /-- Current best chance-constraint tolerance parameter `α`. -/
  bestAlpha : ℝ
  /-- Current best chance-constraint probability level `β`. -/
  bestBeta : ℝ
  /-- Current best validation accuracy score. -/
  bestAcc : ℝ
  /-- Indicator recording whether any candidate beat the baseline accuracy. -/
  improved : Bool

/-- Validation accuracy of a weight vector `w` on a validation dataset `(X_val, y_val)` using
the half-threshold logistic classifier `logisticPredict`. -/
noncomputable def validationAccuracyOfModel {M d : ℕ}
    (X_val : Fin M → EuclideanSpace ℝ (Fin d)) (y_val : Fin M → Bool)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.classificationAccuracy Finset.univ
    (fun m : Fin M ↦ logisticPredict w (X_val m)) y_val

/-- Definitional unfolding of `validationAccuracyOfModel`. -/
theorem validationAccuracyOfModel_def {M d : ℕ}
    (X_val : Fin M → EuclideanSpace ℝ (Fin d)) (y_val : Fin M → Bool)
    (w : EuclideanSpace ℝ (Fin d)) :
    validationAccuracyOfModel X_val y_val w =
      ProbabilityTheory.classificationAccuracy Finset.univ
        (fun m : Fin M ↦ logisticPredict w (X_val m)) y_val := rfl

/-- Pointwise evaluation of `validationAccuracyOfModel`. -/
@[simp, grind =]
theorem validationAccuracyOfModel_apply {M d : ℕ}
    (X_val : Fin M → EuclideanSpace ℝ (Fin d)) (y_val : Fin M → Bool)
    (w : EuclideanSpace ℝ (Fin d)) :
    validationAccuracyOfModel X_val y_val w =
      ProbabilityTheory.classificationAccuracy Finset.univ
        (fun m : Fin M ↦ logisticPredict w (X_val m)) y_val := rfl

/-- Single validation-selection decision step: updates `(bestW, bestAlpha, bestBeta, bestAcc)` and
sets `improved := true` when candidate validation accuracy `accSLR` strictly exceeds both the
baseline accuracy `accLR` and the incumbent `st.bestAcc`. -/
noncomputable def valSelectStep {d : ℕ} (accLR : ℝ) (cand : SAState d) (accSLR : ℝ)
    (st : ValSelectState d) : ValSelectState d := by
  classical
  exact if accLR < accSLR ∧ st.bestAcc < accSLR then
    { bestW := cand.w, bestAlpha := cand.α, bestBeta := cand.β,
      bestAcc := accSLR, improved := true }
  else st

/-- Definitional unfolding of `valSelectStep`. -/
theorem valSelectStep_def {d : ℕ} (accLR : ℝ) (cand : SAState d) (accSLR : ℝ)
    (st : ValSelectState d) :
    valSelectStep accLR cand accSLR st =
      (by
        classical
        exact if accLR < accSLR ∧ st.bestAcc < accSLR then
          { bestW := cand.w, bestAlpha := cand.α, bestBeta := cand.β,
            bestAcc := accSLR, improved := true }
        else st) := rfl

/-- `valSelectStep` monotonically non-decreases `bestAcc`. -/
theorem valSelectStep_bestAcc_mono {d : ℕ} (accLR : ℝ) (cand : SAState d) (accSLR : ℝ)
    (st : ValSelectState d) :
    st.bestAcc ≤ (valSelectStep accLR cand accSLR st).bestAcc := by
  classical
  dsimp only [valSelectStep]
  split_ifs with h
  · exact h.2.le
  · exact le_rfl

/-- Single-step soundness invariant for `valSelectStep` with respect to a validation accuracy
evaluator `valAcc`. -/
theorem valSelectStep_invariant {d : ℕ} (valAcc : EuclideanSpace ℝ (Fin d) → ℝ)
    (accLR : ℝ) (cand : SAState d) (accSLR : ℝ) (st : ValSelectState d)
    (hacc : accSLR = valAcc cand.w)
    (hinv : st.improved = true → accLR < st.bestAcc ∧ st.bestAcc = valAcc st.bestW) :
    (valSelectStep accLR cand accSLR st).improved = true →
      accLR < (valSelectStep accLR cand accSLR st).bestAcc ∧
        (valSelectStep accLR cand accSLR st).bestAcc =
          valAcc (valSelectStep accLR cand accSLR st).bestW := by
  classical
  dsimp only [valSelectStep]
  split_ifs with hcond
  · intro _; exact ⟨hcond.1, hacc⟩
  · exact hinv

/-- Multi-cluster fold `runValSelection` iterating `valSelectStep` across a list of candidate
`(SAState d, accSLR)` pairs. -/
noncomputable def runValSelection {d : ℕ} (accLR : ℝ) (cands : List (SAState d × ℝ))
    (init : ValSelectState d) : ValSelectState d :=
  cands.foldl (fun st p ↦ valSelectStep accLR p.1 p.2 st) init

/-- Definitional unfolding of `runValSelection`. -/
theorem runValSelection_def {d : ℕ} (accLR : ℝ) (cands : List (SAState d × ℝ))
    (init : ValSelectState d) :
    runValSelection accLR cands init =
      cands.foldl (fun st p ↦ valSelectStep accLR p.1 p.2 st) init := rfl

/-- General fold invariant induction principle for `runValSelection`. -/
theorem runValSelection_invariant {d : ℕ} (accLR : ℝ) (cands : List (SAState d × ℝ))
    (init : ValSelectState d) (P : ValSelectState d → Prop)
    (hinit : P init)
    (hstep : ∀ p ∈ cands, ∀ st : ValSelectState d, P st → P (valSelectStep accLR p.1 p.2 st)) :
    P (runValSelection accLR cands init) := by
  induction cands generalizing init with
  | nil => exact hinit
  | cons p ps ih =>
    simp only [runValSelection, List.foldl_cons]
    exact ih (valSelectStep accLR p.1 p.2 init)
      (hstep p (List.mem_cons_self ..) init hinit)
      (fun q hq ↦ hstep q (List.mem_cons_of_mem p hq))

/-- `runValSelection` monotonically non-decreases `bestAcc` relative to `init`. -/
theorem runValSelection_bestAcc_mono {d : ℕ} (accLR : ℝ) (cands : List (SAState d × ℝ))
    (init : ValSelectState d) :
    init.bestAcc ≤ (runValSelection accLR cands init).bestAcc :=
  runValSelection_invariant accLR cands init (fun st ↦ init.bestAcc ≤ st.bestAcc) le_rfl
    fun p _ st hst ↦ hst.trans (valSelectStep_bestAcc_mono accLR p.1 p.2 st)

/-- Whenever `accLR ≤ init.bestAcc`, the final `bestAcc` returned by `runValSelection` dominates
every candidate accuracy in `cands`. -/
theorem runValSelection_le_of_mem {d : ℕ} (accLR : ℝ) (cands : List (SAState d × ℝ))
    (init : ValSelectState d) (hinit : accLR ≤ init.bestAcc) :
    ∀ p ∈ cands, p.2 ≤ (runValSelection accLR cands init).bestAcc := by
  induction cands generalizing init with
  | nil => intro p hp; cases hp
  | cons q qs ih =>
    intro p hp
    simp only [runValSelection, List.foldl_cons]
    have hq_le : q.2 ≤ (valSelectStep accLR q.1 q.2 init).bestAcc := by
      classical
      dsimp only [valSelectStep]
      split_ifs with hcond
      · exact le_rfl
      · by_cases hlt : accLR < q.2
        · exact not_lt.mp fun hlt2 ↦ hcond ⟨hlt, hlt2⟩
        · exact (not_lt.mp hlt).trans hinit
    have hinit' : accLR ≤ (valSelectStep accLR q.1 q.2 init).bestAcc :=
      hinit.trans (valSelectStep_bestAcc_mono accLR q.1 q.2 init)
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hq_le.trans (runValSelection_bestAcc_mono accLR qs _)
    · exact ih _ hinit' p hp'

/-- Soundness of `runValSelection`: whenever `(runValSelection accLR cands init).improved = true`
(starting from an initial state with `init.improved = false`), the returned accuracy strictly
exceeds `accLR` and equals `valAcc` evaluated at the returned weight vector `bestW`. -/
theorem runValSelection_sound {d : ℕ} (valAcc : EuclideanSpace ℝ (Fin d) → ℝ)
    (accLR : ℝ) (cands : List (SAState d × ℝ)) (init : ValSelectState d)
    (hinit : init.improved = false)
    (hcands : ∀ p ∈ cands, p.2 = valAcc p.1.w) :
    (runValSelection accLR cands init).improved = true →
      accLR < (runValSelection accLR cands init).bestAcc ∧
        (runValSelection accLR cands init).bestAcc =
          valAcc (runValSelection accLR cands init).bestW :=
  runValSelection_invariant accLR cands init
    (fun st ↦ st.improved = true → accLR < st.bestAcc ∧ st.bestAcc = valAcc st.bestW)
    (fun htrue ↦ by simp [hinit] at htrue)
    (fun p hp st hinv ↦ valSelectStep_invariant valAcc accLR p.1 p.2 st (hcands p hp) hinv)

/-- Witness extraction for `runValSelection`: when `init.improved = false` and
`(runValSelection accLR cands init).improved = true`, the selected `(bestW, bestAlpha, bestBeta)`
and `bestAcc` come from an actual candidate entry in `cands`. -/
theorem runValSelection_exists_mem {d : ℕ} (accLR : ℝ) (cands : List (SAState d × ℝ))
    (init : ValSelectState d) (hinit : init.improved = false) :
    (runValSelection accLR cands init).improved = true →
      ∃ p ∈ cands,
        p = (⟨(runValSelection accLR cands init).bestW,
          (runValSelection accLR cands init).bestAlpha,
          (runValSelection accLR cands init).bestBeta⟩,
          (runValSelection accLR cands init).bestAcc) :=
  runValSelection_invariant accLR cands init
    (fun st ↦ st.improved = true →
      ∃ p ∈ cands, p = (⟨st.bestW, st.bestAlpha, st.bestBeta⟩, st.bestAcc))
    (fun htrue ↦ by simp [hinit] at htrue)
    (fun p hp st hinv ↦ by
      classical
      dsimp only [valSelectStep]
      split_ifs with hcond
      · intro _; exact ⟨p, hp, rfl⟩
      · exact hinv)

/-- Validation-selection loop over cluster counts `k = 1, ..., maxK`, evaluating candidate model
`candOfK k` at `valAcc (candOfK k).w` for each cluster count `k`. -/
noncomputable def runValSelectionOverClusters {d : ℕ}
    (valAcc : EuclideanSpace ℝ (Fin d) → ℝ) (accLR : ℝ)
    (maxK : ℕ) (candOfK : ℕ → SAState d) (init : ValSelectState d) : ValSelectState d :=
  runValSelection accLR
    ((List.range maxK).map fun i ↦ let c := candOfK (i + 1); (c, valAcc c.w)) init

/-- Soundness of `runValSelectionOverClusters` over `k = 1, ..., maxK`. -/
theorem runValSelectionOverClusters_sound {d : ℕ}
    (valAcc : EuclideanSpace ℝ (Fin d) → ℝ) (accLR : ℝ)
    (maxK : ℕ) (candOfK : ℕ → SAState d) (init : ValSelectState d)
    (hinit : init.improved = false) :
    (runValSelectionOverClusters valAcc accLR maxK candOfK init).improved = true →
      accLR < (runValSelectionOverClusters valAcc accLR maxK candOfK init).bestAcc ∧
        (runValSelectionOverClusters valAcc accLR maxK candOfK init).bestAcc =
          valAcc (runValSelectionOverClusters valAcc accLR maxK candOfK init).bestW := by
  refine runValSelection_sound valAcc accLR _ init hinit ?_
  intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; rfl

/-- Cluster-count bound: for any cluster count `k` satisfying `1 ≤ k` and `2 * k < N_obs`
(representing `k < N_obs / 2` over the reals), we have `k ≤ (N_obs - 1) / 2`. -/
theorem maxClusters_bound {k N_obs : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k < N_obs) :
    k ≤ (N_obs - 1) / 2 := by
  have hN : 3 ≤ N_obs := by omega
  omega

end AlgorithmsAndSelection

/-! ### Concrete End-to-End 6-Sample Pipeline Benchmark -/

section ConcreteBenchmark

/-- Concrete 6-sample, 2-feature covariate dataset in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def demoFeatures : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-3, -2], WithLp.toLp 2 ![-2, -1], WithLp.toLp 2 ![-1, -1],
    WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![3, 2]]

/-- Real-valued `{0, 1}` targets on `demoFeatures`. -/
def demoLabelsReal : Fin 6 → ℝ := ![0, 0, 0, 1, 1, 1]

/-- Standardized and intercept-augmented 6-sample feature matrix in `EuclideanSpace ℝ (Fin 3)`
($n_v = 2 + 1 = 3$). -/
noncomputable def demoFeaturesAug : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  augmentInterceptDataset (standardizeFeatureMatrix demoFeatures)

/-- Both standardized feature columns of `demoFeatures` have zero sample mean and unit Euclidean
norm. -/
theorem demoFeatures_standardized_props (j : Fin 2) :
    ProbabilityTheory.finsetSampleMean Finset.univ
        (fun m : Fin 6 ↦ (standardizeFeatureMatrix demoFeatures m).ofLp j) = 0 ∧
      ‖WithLp.toLp 2 (fun m : Fin 6 ↦ (standardizeFeatureMatrix demoFeatures m).ofLp j)‖ = 1 := by
  refine ⟨finsetSampleMean_standardizeFeatureMatrix demoFeatures j, ?_⟩
  fin_cases j
  · exact norm_column_standardizeFeatureMatrix_of_exists_ne demoFeatures
      ⟨0, 5, by simp [demoFeatures]; norm_num⟩
  · exact norm_column_standardizeFeatureMatrix_of_exists_ne demoFeatures
      ⟨0, 5, by simp [demoFeatures]; norm_num⟩

/-- Baseline logistic regression weight vector in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def demoWeightLR : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]

/-- Baseline logistic probability scores `y_score` on `demoFeaturesAug`. -/
noncomputable def demoYScore : Fin 6 → ℝ := logisticScoreVec demoWeightLR demoFeaturesAug

/-- Balanced `Q = 2` quantile partition of `demoYScore` on the 6-sample benchmark (`2 * 2 < 6`). -/
noncomputable def demoQuantileBuckets : Fin 2 → Finset (Fin 6) :=
  quantileBucket demoYScore 2 (by norm_num)

/-- The `Q = 2` quantile buckets partition `Finset.univ : Finset (Fin 6)`, each contain `3 ≥ 2`
samples, yield positive-semidefinite sample covariance matrices, and produce convex $(P_4)$
constraints and objective. -/
theorem demoQuantileBuckets_properties (α : Fin 2 → ℝ) {β : Fin 2 → ℝ}
    (hβ : ∀ g : Fin 2, β g ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin 6))
        (Finset.univ : Finset (Fin 2)) demoQuantileBuckets ∧
      (∀ g : Fin 2, (demoQuantileBuckets g).card = 3) ∧
      (∀ g : Fin 2, (groupSampleCov (demoQuantileBuckets g) demoFeaturesAug).PosSemidef) ∧
      (∀ g : Fin 2, groupMeanY (demoQuantileBuckets g) demoYScore ∈ Set.Ioo (0 : ℝ) 1) ∧
      Convex ℝ
        (feasibleSetSOCP_p4 (fun g ↦ groupSampleCov (demoQuantileBuckets g) demoFeaturesAug)
          (fun g ↦ groupMeanX (demoQuantileBuckets g) demoFeaturesAug) α β) ∧
      ConvexOn ℝ
        (feasibleSetSOCP_p4 (fun g ↦ groupSampleCov (demoQuantileBuckets g) demoFeaturesAug)
          (fun g ↦ groupMeanX (demoQuantileBuckets g) demoFeaturesAug) α β)
        (objectiveP4 (fun g ↦ groupMeanY (demoQuantileBuckets g) demoYScore)) := by
  have hcard : ∀ g : Fin 2, (demoQuantileBuckets g).card = 3 := by
    intro g; fin_cases g <;> simp [demoQuantileBuckets, card_quantileBucket_eq]
  exact ⟨isClusterPartition_quantileBucket demoYScore 2 (by norm_num), hcard,
    fun g ↦ posSemidef_groupSampleCov (demoQuantileBuckets g) demoFeaturesAug,
    fun g ↦ groupMeanY_mem_Ioo (Finset.card_pos.mp (by rw [hcard g]; norm_num))
      fun m _ ↦ logisticScoreVec_mem_Ioo demoWeightLR demoFeaturesAug m,
    convex_feasibleSetSOCP_p4_groupSampleCov demoQuantileBuckets demoFeaturesAug α hβ,
    convexOn_feasibleSetSOCP_p4_groupSampleCov_objectiveP4 demoQuantileBuckets demoFeaturesAug
      demoYScore α hβ⟩

/-- Concrete initial simulated annealing state `SAState 3`. -/
noncomputable def demoSAInit : SAState 3 where w := 0; α := 1; β := 1 / 2

/-- Concrete improved simulated annealing candidate state `SAState 3`. -/
noncomputable def demoSACand : SAState 3 where
  w := WithLp.toLp 2 ![0, 1, 0]; α := 3 / 2; β := 3 / 4

/-- Concrete initial validation-selection state `ValSelectState 3`. -/
noncomputable def demoValInit : ValSelectState 3 where
  bestW := 0; bestAlpha := 1; bestBeta := 1 / 2; bestAcc := 1 / 2; improved := false

/-- Concrete instantiation witness verifying that `saGreedyStep` preserves parameter bounds and
never increases training `logisticLoss`, and `runValSelection` selects `demoSACand` when its
validation accuracy `5 / 6` beats the baseline accuracy `1 / 2`. -/
theorem demo_algorithms_nonvacuous :
    let saNext := saGreedyStep demoFeaturesAug demoLabelsReal demoSAInit demoSACand
    let valFinal :=
      runValSelection (1 / 2 : ℝ) [(demoSAInit, (1 / 2 : ℝ)), (demoSACand, (5 / 6 : ℝ))]
        demoValInit
    logisticLoss demoFeaturesAug demoLabelsReal saNext.w ≤
        logisticLoss demoFeaturesAug demoLabelsReal demoSAInit.w ∧
      0 ≤ saNext.α ∧ saNext.β ∈ Set.Ioo (0 : ℝ) 1 ∧
      valFinal.improved = true ∧ valFinal.bestW = demoSACand.w ∧ valFinal.bestAcc = 5 / 6 := by
  dsimp only
  obtain ⟨hαf, hβf⟩ := saGreedyStep_bounds demoFeaturesAug demoLabelsReal
    (cur := demoSAInit) (by norm_num [demoSAInit])
    ⟨by norm_num [demoSAInit], by norm_num [demoSAInit]⟩ demoSACand
  have hval :
      runValSelection (1 / 2 : ℝ) [(demoSAInit, (1 / 2 : ℝ)), (demoSACand, (5 / 6 : ℝ))]
          demoValInit =
        { bestW := demoSACand.w, bestAlpha := demoSACand.α, bestBeta := demoSACand.β,
          bestAcc := 5 / 6, improved := true } := by
    classical
    simp only [runValSelection, List.foldl_cons, List.foldl_nil, valSelectStep, demoValInit]
    split_ifs with h1 h2 h3
    · exfalso; linarith [h1.1]
    · exfalso; linarith [h1.1]
    · rfl
    · exfalso; apply h3; exact ⟨by norm_num, by norm_num⟩
  refine ⟨saGreedyStep_loss_le demoFeaturesAug demoLabelsReal demoSAInit demoSACand,
    hαf, hβf, ?_, ?_, ?_⟩ <;> rw [hval]

end ConcreteBenchmark

end Papers.arxiv_2401_08488
