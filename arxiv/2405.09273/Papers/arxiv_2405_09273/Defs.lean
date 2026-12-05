module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pablo Burgard, João Vitor Pamplona,
   "Fair Generalized Linear Mixed Models", arXiv:2405.09273 (v1),
   https://arxiv.org/abs/2405.09273. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-!
# Fair Generalized Linear Mixed Models: Samples, Design Matrices, and Parameter Packing

Core sample data structures, fixed- and random-effects design matrices, combined parameter vectors,
and fairness penalty vectors for Jan Pablo Burgard and João Vitor Pamplona,
*Fair Generalized Linear Mixed Models* (`arXiv:2405.09273v1`).

## Main declarations

1. **Flat and stratified samples**:
   - `Papers.arxiv_2405_09273.FlatSample`,
     `Papers.arxiv_2405_09273.FlatSample.sensitiveMean`,
     `Papers.arxiv_2405_09273.FlatSample.centeredSensitive`,
     `Papers.arxiv_2405_09273.FlatSample.sum_centeredSensitive_eq_zero`.
   - `Papers.arxiv_2405_09273.StratifiedSample`,
     `Papers.arxiv_2405_09273.StratifiedSample.totalSize`,
     `Papers.arxiv_2405_09273.StratifiedSample.sensitiveMean`,
     `Papers.arxiv_2405_09273.StratifiedSample.centeredSensitive`,
     `Papers.arxiv_2405_09273.StratifiedSample.sum_centeredSensitive_eq_zero`,
     `Papers.arxiv_2405_09273.StratifiedSample.obsEquiv`,
     `Papers.arxiv_2405_09273.StratifiedSample.toFlatSample`,
     `Papers.arxiv_2405_09273.StratifiedSample.toFlatSample_sensitiveMean`.
2. **Design matrices**:
   - `Papers.arxiv_2405_09273.StratifiedSample.fixedDesignMatrix`,
     `Papers.arxiv_2405_09273.StratifiedSample.interceptFixedMatrix`,
     `Papers.arxiv_2405_09273.StratifiedSample.randomInterceptMatrix`,
     `Papers.arxiv_2405_09273.StratifiedSample.compDesignMatrix`,
     `Papers.arxiv_2405_09273.StratifiedSample.fullDesignMatrix`,
     `Papers.arxiv_2405_09273.StratifiedSample.compFullDesignMatrix`.
3. **Parameter packing and fairness penalty vectors**:
   - `Papers.arxiv_2405_09273.packCombinedParam`,
     `Papers.arxiv_2405_09273.packCompParam`,
     `Papers.arxiv_2405_09273.embedCompParam`,
     `Papers.arxiv_2405_09273.fairnessPenaltyVec`,
     `Papers.arxiv_2405_09273.compFairnessPenaltyVec`.
   - `Papers.arxiv_2405_09273.fullDesignMatrix_mulVec`,
     `Papers.arxiv_2405_09273.compFullDesignMatrix_mulVec`,
     `Papers.arxiv_2405_09273.compFullDesignMatrix_mulVec_eq_fullDesignMatrix_embedCompParam`,
     `Papers.arxiv_2405_09273.inner_fairnessPenaltyVec_packCombinedParam`,
     `Papers.arxiv_2405_09273.inner_compFairnessPenaltyVec_packCompParam`,
     `Papers.arxiv_2405_09273.fairnessPenaltyVec_eq_fullDesignMatrix_transpose_mulVec`,
     `Papers.arxiv_2405_09273.compFairnessPenaltyVec_eq_compFullDesignMatrix_transpose_mulVec`.

## Source correspondence

Anchored to `arXiv:2405.09273v1`:
- `chapter1.tex` (Sections 2.1–2.2): `FlatSample`, `StratifiedSample`,
  `fixedDesignMatrix`, `interceptFixedMatrix`, `randomInterceptMatrix`, `compDesignMatrix`,
  `fullDesignMatrix`, `compFullDesignMatrix`.
- `chapter1.tex` (Section 2.3): `FlatSample.sensitiveMean`,
  `StratifiedSample.sensitiveMean`.
- `chapter1.tex` (Section 2.4):
  `packCombinedParam`, `packCompParam`, `embedCompParam`, `fairnessPenaltyVec`,
  `compFairnessPenaltyVec`.

## Formalization Notes

- In `chapter1.tex` (Section 2.4, display for `a^\top`), the upper summation index for the
  `k`-th cluster random-effect entry is written `T_i` (`\sum_{j=1}^{T_i} (s_{n_j} - \bar{s})`)
  instead of `T_k`; `fairnessPenaltyVec` uses the intended cluster size `S.clusterSize k`.
- Sample means of the sensitive attribute are totalized cleanly via real division by `0`
  (`0 / 0 = 0`) when `N = 0` or `S.totalSize = 0`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_09273

/-! ### 1. Flat and Stratified Samples -/

section Samples

/-- Flat (unstratified) binary classification sample of size `N` with `p`-dimensional real
covariates `x^\ell \in \mathbb{R}^p`, real-valued sensitive attribute `s_\ell`, and response
`y_\ell`. -/
@[ext]
structure FlatSample (N p : ℕ) where
  /-- Feature vector `x^\ell \in \mathbb{R}^p` for observation `l`. -/
  covariates : Fin N → EuclideanSpace ℝ (Fin p)
  /-- Sensitive attribute `s_\ell` for observation `l`. -/
  sensitive : Fin N → ℝ
  /-- Binary or real-valued response `y_\ell` for observation `l`. -/
  response : Fin N → ℝ

@[simp]
theorem FlatSample.covariates_mk {N p : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin p))
    (s y : Fin N → ℝ) : (FlatSample.mk x s y).covariates = x := rfl

@[simp]
theorem FlatSample.sensitive_mk {N p : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin p))
    (s y : Fin N → ℝ) : (FlatSample.mk x s y).sensitive = s := rfl

@[simp]
theorem FlatSample.response_mk {N p : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin p))
    (s y : Fin N → ℝ) : (FlatSample.mk x s y).response = y := rfl

/-- Empirical mean `\bar{s} = (∑_{\ell=1}^N s_\ell) / N` of the sensitive feature in a flat
sample `D`, totalized to `0` when `N = 0`. -/
noncomputable def FlatSample.sensitiveMean {N p : ℕ} (D : FlatSample N p) : ℝ :=
  (∑ l : Fin N, D.sensitive l) / (N : ℝ)

/-- Definitional expansion of `FlatSample.sensitiveMean`. -/
theorem FlatSample.sensitiveMean_def {N p : ℕ} (D : FlatSample N p) :
    D.sensitiveMean = (∑ l : Fin N, D.sensitive l) / (N : ℝ) := rfl

@[simp, grind =]
theorem FlatSample.sensitiveMean_zero_N {p : ℕ} (D : FlatSample 0 p) :
    D.sensitiveMean = 0 := by
  simp [sensitiveMean_def]

theorem FlatSample.sensitiveMean_apply {N p : ℕ} (D : FlatSample N p) :
    D.sensitiveMean = (∑ l : Fin N, D.sensitive l) / (N : ℝ) := rfl

/-- Centered sensitive feature `s_\ell - \bar{s}` at observation `l` of a flat sample `D`. -/
noncomputable def FlatSample.centeredSensitive {N p : ℕ} (D : FlatSample N p) (l : Fin N) : ℝ :=
  D.sensitive l - D.sensitiveMean

/-- Definitional expansion of `FlatSample.centeredSensitive`. -/
theorem FlatSample.centeredSensitive_def {N p : ℕ} (D : FlatSample N p) :
    D.centeredSensitive = fun l ↦ D.sensitive l - D.sensitiveMean := rfl

@[simp, grind =]
theorem FlatSample.centeredSensitive_apply {N p : ℕ} (D : FlatSample N p) (l : Fin N) :
    D.centeredSensitive l = D.sensitive l - D.sensitiveMean := rfl

/-- For any nonempty flat sample (`0 < N`), the centered sensitive features sum to `0`. -/
theorem FlatSample.sum_centeredSensitive_eq_zero {N p : ℕ} (D : FlatSample N p) (hN : 0 < N) :
    ∑ l : Fin N, D.centeredSensitive l = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [centeredSensitive_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sensitiveMean_def]
  rw [mul_div_cancel₀ _ hN0, sub_self]

/-- Stratified classification sample with `n` strata, stratum sizes `T_i = clusterSize i`,
`p`-dimensional fixed-effect covariates `x^{ij}`, sensitive features `s_{ij}`, and responses
`y_{ij}`. -/
@[ext]
structure StratifiedSample (n p : ℕ) where
  /-- Number of observations `T_i` in stratum `i`. -/
  clusterSize : Fin n → ℕ
  /-- Fixed-effect covariate vector `x^{ij} \in \mathbb{R}^p` for observation `(i, j)`. -/
  fixedCovariates : ∀ i : Fin n, Fin (clusterSize i) → EuclideanSpace ℝ (Fin p)
  /-- Sensitive attribute `s_{ij}` for observation `(i, j)`. -/
  sensitive : ∀ i : Fin n, Fin (clusterSize i) → ℝ
  /-- Binary or real-valued response `y_{ij}` for observation `(i, j)`. -/
  response : ∀ i : Fin n, Fin (clusterSize i) → ℝ

@[simp]
theorem StratifiedSample.clusterSize_mk {n p : ℕ} (T : Fin n → ℕ)
    (x : ∀ i : Fin n, Fin (T i) → EuclideanSpace ℝ (Fin p))
    (s y : ∀ i : Fin n, Fin (T i) → ℝ) :
    (StratifiedSample.mk T x s y).clusterSize = T := rfl

@[simp]
theorem StratifiedSample.fixedCovariates_mk {n p : ℕ} (T : Fin n → ℕ)
    (x : ∀ i : Fin n, Fin (T i) → EuclideanSpace ℝ (Fin p))
    (s y : ∀ i : Fin n, Fin (T i) → ℝ) (i : Fin n) (j : Fin (T i)) :
    (StratifiedSample.mk T x s y).fixedCovariates i j = x i j := rfl

@[simp]
theorem StratifiedSample.sensitive_mk {n p : ℕ} (T : Fin n → ℕ)
    (x : ∀ i : Fin n, Fin (T i) → EuclideanSpace ℝ (Fin p))
    (s y : ∀ i : Fin n, Fin (T i) → ℝ) (i : Fin n) (j : Fin (T i)) :
    (StratifiedSample.mk T x s y).sensitive i j = s i j := rfl

@[simp]
theorem StratifiedSample.response_mk {n p : ℕ} (T : Fin n → ℕ)
    (x : ∀ i : Fin n, Fin (T i) → EuclideanSpace ℝ (Fin p))
    (s y : ∀ i : Fin n, Fin (T i) → ℝ) (i : Fin n) (j : Fin (T i)) :
    (StratifiedSample.mk T x s y).response i j = y i j := rfl

/-- Total sample size `N = ∑_{i=1}^n T_i` across all `n` strata of `S`. -/
def StratifiedSample.totalSize {n p : ℕ} (S : StratifiedSample n p) : ℕ :=
  ∑ i : Fin n, S.clusterSize i

/-- Definitional expansion of `StratifiedSample.totalSize`. -/
theorem StratifiedSample.totalSize_def {n p : ℕ} (S : StratifiedSample n p) :
    S.totalSize = ∑ i : Fin n, S.clusterSize i := rfl

@[simp, grind =]
theorem StratifiedSample.totalSize_zero_n {p : ℕ} (S : StratifiedSample 0 p) :
    S.totalSize = 0 := by
  simp [totalSize_def]

theorem StratifiedSample.totalSize_apply {n p : ℕ} (S : StratifiedSample n p) :
    S.totalSize = ∑ i : Fin n, S.clusterSize i := rfl

/-- Empirical mean `\bar{s}` of the sensitive feature across all observations in a stratified
sample `S`, totalized to `0` when `S.totalSize = 0`. -/
noncomputable def StratifiedSample.sensitiveMean {n p : ℕ} (S : StratifiedSample n p) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.sensitive i j) / (S.totalSize : ℝ)

/-- Definitional expansion of `StratifiedSample.sensitiveMean`. -/
theorem StratifiedSample.sensitiveMean_def {n p : ℕ} (S : StratifiedSample n p) :
    S.sensitiveMean =
      (∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.sensitive i j) / (S.totalSize : ℝ) := rfl

@[simp, grind =]
theorem StratifiedSample.sensitiveMean_zero_n {p : ℕ} (S : StratifiedSample 0 p) :
    S.sensitiveMean = 0 := by
  simp [sensitiveMean_def]

theorem StratifiedSample.sensitiveMean_of_totalSize_zero {n p : ℕ} (S : StratifiedSample n p)
    (hN : S.totalSize = 0) : S.sensitiveMean = 0 := by
  simp [sensitiveMean_def, hN]

theorem StratifiedSample.sensitiveMean_apply {n p : ℕ} (S : StratifiedSample n p) :
    S.sensitiveMean =
      (∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.sensitive i j) / (S.totalSize : ℝ) := rfl

/-- Centered sensitive feature `s_{ij} - \bar{s}` for observation `j` in stratum `i` of `S`. -/
noncomputable def StratifiedSample.centeredSensitive {n p : ℕ} (S : StratifiedSample n p)
    (i : Fin n) (j : Fin (S.clusterSize i)) : ℝ :=
  S.sensitive i j - S.sensitiveMean

/-- Definitional expansion of `StratifiedSample.centeredSensitive`. -/
theorem StratifiedSample.centeredSensitive_def {n p : ℕ} (S : StratifiedSample n p) :
    S.centeredSensitive = fun i j ↦ S.sensitive i j - S.sensitiveMean := rfl

@[simp, grind =]
theorem StratifiedSample.centeredSensitive_apply {n p : ℕ} (S : StratifiedSample n p)
    (i : Fin n) (j : Fin (S.clusterSize i)) :
    S.centeredSensitive i j = S.sensitive i j - S.sensitiveMean := rfl

/-- For any stratified sample with positive total size (`0 < S.totalSize`), the centered sensitive
features sum to `0` across all strata and observations. -/
theorem StratifiedSample.sum_centeredSensitive_eq_zero {n p : ℕ} (S : StratifiedSample n p)
    (hN : 0 < S.totalSize) :
    ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j = 0 := by
  have hN0 : (S.totalSize : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [centeredSensitive_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum,
    ← totalSize_def, sensitiveMean_def]
  rw [mul_div_cancel₀ _ hN0, sub_self]

/-- Canonical equivalence indexing stratified observations
`(Σ i : Fin n, Fin (S.clusterSize i))` by `Fin S.totalSize`. -/
noncomputable def StratifiedSample.obsEquiv {n p : ℕ} (S : StratifiedSample n p) :
    (Σ i : Fin n, Fin (S.clusterSize i)) ≃ Fin S.totalSize :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, totalSize_def])

/-- Definitional expansion of `StratifiedSample.obsEquiv`. -/
theorem StratifiedSample.obsEquiv_def {n p : ℕ} (S : StratifiedSample n p) :
    S.obsEquiv = Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, totalSize_def]) := rfl

theorem StratifiedSample.obsEquiv_apply_symm_apply {n p : ℕ} (S : StratifiedSample n p)
    (l : Fin S.totalSize) : S.obsEquiv (S.obsEquiv.symm l) = l :=
  S.obsEquiv.apply_symm_apply l

theorem StratifiedSample.card_obs_eq_totalSize {n p : ℕ} (S : StratifiedSample n p) :
    Fintype.card (Σ i : Fin n, Fin (S.clusterSize i)) = S.totalSize := by
  simp [Fintype.card_sigma, totalSize_def]

/-- Bijectivity of `StratifiedSample.obsEquiv`. -/
theorem StratifiedSample.obsEquiv_bijective {n p : ℕ} (S : StratifiedSample n p) :
    Function.Bijective S.obsEquiv :=
  S.obsEquiv.bijective

/-- Sum over flat indices `Fin S.totalSize` rewritten via `S.obsEquiv.symm` as a double sum over
strata and within-stratum observations. -/
theorem StratifiedSample.sum_obsEquiv {n p : ℕ} {M : Type*} [AddCommMonoid M]
    (S : StratifiedSample n p) (f : (Σ i : Fin n, Fin (S.clusterSize i)) → M) :
    ∑ l : Fin S.totalSize, f (S.obsEquiv.symm l) =
      ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), f ⟨i, j⟩ := by
  rw [Equiv.sum_comp S.obsEquiv.symm f, Fintype.sum_sigma]

/-- Flattening a stratified sample `S` into a `FlatSample S.totalSize p` via `S.obsEquiv`. -/
noncomputable def StratifiedSample.toFlatSample {n p : ℕ} (S : StratifiedSample n p) :
    FlatSample S.totalSize p where
  covariates l := S.fixedCovariates (S.obsEquiv.symm l).1 (S.obsEquiv.symm l).2
  sensitive l := S.sensitive (S.obsEquiv.symm l).1 (S.obsEquiv.symm l).2
  response l := S.response (S.obsEquiv.symm l).1 (S.obsEquiv.symm l).2

/-- Definitional expansion of `StratifiedSample.toFlatSample`. -/
theorem StratifiedSample.toFlatSample_def {n p : ℕ} (S : StratifiedSample n p) :
    S.toFlatSample =
      ⟨fun l ↦ S.fixedCovariates (S.obsEquiv.symm l).1 (S.obsEquiv.symm l).2,
        fun l ↦ S.sensitive (S.obsEquiv.symm l).1 (S.obsEquiv.symm l).2,
        fun l ↦ S.response (S.obsEquiv.symm l).1 (S.obsEquiv.symm l).2⟩ := rfl

@[simp, grind =]
theorem StratifiedSample.toFlatSample_covariates {n p : ℕ} (S : StratifiedSample n p)
    (l : Fin S.totalSize) :
    S.toFlatSample.covariates l =
      S.fixedCovariates (S.obsEquiv.symm l).1 (S.obsEquiv.symm l).2 := rfl

@[simp, grind =]
theorem StratifiedSample.toFlatSample_sensitive {n p : ℕ} (S : StratifiedSample n p)
    (l : Fin S.totalSize) :
    S.toFlatSample.sensitive l = S.sensitive (S.obsEquiv.symm l).1 (S.obsEquiv.symm l).2 := rfl

@[simp, grind =]
theorem StratifiedSample.toFlatSample_response {n p : ℕ} (S : StratifiedSample n p)
    (l : Fin S.totalSize) :
    S.toFlatSample.response l = S.response (S.obsEquiv.symm l).1 (S.obsEquiv.symm l).2 := rfl

/-- Flattening `S` preserves the empirical mean of the sensitive attribute. -/
theorem StratifiedSample.toFlatSample_sensitiveMean {n p : ℕ} (S : StratifiedSample n p) :
    S.toFlatSample.sensitiveMean = S.sensitiveMean := by
  rw [FlatSample.sensitiveMean_def, StratifiedSample.sensitiveMean_def]
  simp only [toFlatSample_sensitive]
  rw [S.sum_obsEquiv (fun q ↦ S.sensitive q.1 q.2)]

end Samples

/-! ### 2. Design Matrices, Parameter Packing, and Fairness Penalty Vectors -/

section DesignMatrices

/-- Fixed-effects design matrix `X` of dimensions `(Σ i, Fin (S.clusterSize i)) × Fin p`
whose `((i, j), r)` entry is `x^{ij}_r`. -/
def StratifiedSample.fixedDesignMatrix {n p : ℕ} (S : StratifiedSample n p) :
    Matrix (Σ i : Fin n, Fin (S.clusterSize i)) (Fin p) ℝ :=
  Matrix.of fun row r ↦ S.fixedCovariates row.1 row.2 r

/-- Definitional expansion of `StratifiedSample.fixedDesignMatrix`. -/
theorem StratifiedSample.fixedDesignMatrix_def {n p : ℕ} (S : StratifiedSample n p) :
    S.fixedDesignMatrix = Matrix.of fun row r ↦ S.fixedCovariates row.1 row.2 r := rfl

@[simp, grind =]
theorem StratifiedSample.fixedDesignMatrix_apply {n p : ℕ} (S : StratifiedSample n p)
    (row : Σ i : Fin n, Fin (S.clusterSize i)) (r : Fin p) :
    S.fixedDesignMatrix row r = S.fixedCovariates row.1 row.2 r := rfl

/-- Augmented fixed-effects design matrix `\tilde{X} = [\mathbf{1}, X]` with intercept column
at index `0` and covariate columns at indices `1, ..., p`. -/
def StratifiedSample.interceptFixedMatrix {n p : ℕ} (S : StratifiedSample n p) :
    Matrix (Σ i : Fin n, Fin (S.clusterSize i)) (Fin (1 + p)) ℝ :=
  Matrix.of fun row col ↦
    if h : col.val = 0 then 1 else S.fixedCovariates row.1 row.2 ⟨col.val - 1, by omega⟩

/-- Definitional expansion of `StratifiedSample.interceptFixedMatrix`. -/
theorem StratifiedSample.interceptFixedMatrix_def {n p : ℕ} (S : StratifiedSample n p) :
    S.interceptFixedMatrix =
      Matrix.of fun row col ↦
        if h : col.val = 0 then 1 else S.fixedCovariates row.1 row.2 ⟨col.val - 1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem StratifiedSample.interceptFixedMatrix_apply {n p : ℕ} (S : StratifiedSample n p)
    (row : Σ i : Fin n, Fin (S.clusterSize i)) (col : Fin (1 + p)) :
    S.interceptFixedMatrix row col =
      if h : col.val = 0 then 1 else S.fixedCovariates row.1 row.2 ⟨col.val - 1, by omega⟩ :=
  rfl

/-- Random-intercept indicator design matrix `Z` where entry `((i, j), k) = 1` if `i = k`
and `0` otherwise. -/
def StratifiedSample.randomInterceptMatrix {n p : ℕ} (S : StratifiedSample n p) :
    Matrix (Σ i : Fin n, Fin (S.clusterSize i)) (Fin n) ℝ :=
  Matrix.of fun row k ↦ if row.1 = k then 1 else 0

/-- Definitional expansion of `StratifiedSample.randomInterceptMatrix`. -/
theorem StratifiedSample.randomInterceptMatrix_def {n p : ℕ} (S : StratifiedSample n p) :
    S.randomInterceptMatrix = Matrix.of fun row k ↦ if row.1 = k then 1 else 0 := rfl

@[simp, grind =]
theorem StratifiedSample.randomInterceptMatrix_apply {n p : ℕ} (S : StratifiedSample n p)
    (row : Σ i : Fin n, Fin (S.clusterSize i)) (k : Fin n) :
    S.randomInterceptMatrix row k = if row.1 = k then 1 else 0 := rfl

/-- Componentwise fixed-effects design matrix `X_r = [\mathbf{1}, x_r]` containing the intercept
column and the `r`-th fixed-effect covariate column. -/
def StratifiedSample.compDesignMatrix {n p : ℕ} (S : StratifiedSample n p) (r : Fin p) :
    Matrix (Σ i : Fin n, Fin (S.clusterSize i)) (Fin 2) ℝ :=
  Matrix.of fun row col ↦ if col = 0 then 1 else S.fixedCovariates row.1 row.2 r

/-- Definitional expansion of `StratifiedSample.compDesignMatrix`. -/
theorem StratifiedSample.compDesignMatrix_def {n p : ℕ} (S : StratifiedSample n p) (r : Fin p) :
    S.compDesignMatrix r =
      Matrix.of fun row col ↦ if col = 0 then 1 else S.fixedCovariates row.1 row.2 r := rfl

@[simp, grind =]
theorem StratifiedSample.compDesignMatrix_apply {n p : ℕ} (S : StratifiedSample n p) (r : Fin p)
    (row : Σ i : Fin n, Fin (S.clusterSize i)) (col : Fin 2) :
    S.compDesignMatrix r row col = if col = 0 then 1 else S.fixedCovariates row.1 row.2 r := rfl

/-- Full mixed-model design matrix `A = [\tilde{X}, Z]` of dimensions
`(Σ i, Fin (S.clusterSize i)) × Fin (1 + p + n)` combining intercept, fixed effects, and
random-intercept indicators. -/
def StratifiedSample.fullDesignMatrix {n p : ℕ} (S : StratifiedSample n p) :
    Matrix (Σ i : Fin n, Fin (S.clusterSize i)) (Fin (1 + p + n)) ℝ :=
  Matrix.of fun row col ↦
    if h0 : col.val = 0 then 1
    else if h1 : col.val < 1 + p then S.fixedCovariates row.1 row.2 ⟨col.val - 1, by omega⟩
    else if row.1 = ⟨col.val - (1 + p), by omega⟩ then 1 else 0

/-- Definitional expansion of `StratifiedSample.fullDesignMatrix`. -/
theorem StratifiedSample.fullDesignMatrix_def {n p : ℕ} (S : StratifiedSample n p) :
    S.fullDesignMatrix =
      Matrix.of fun row col ↦
        if h0 : col.val = 0 then 1
        else if h1 : col.val < 1 + p then S.fixedCovariates row.1 row.2 ⟨col.val - 1, by omega⟩
        else if row.1 = ⟨col.val - (1 + p), by omega⟩ then 1 else 0 := rfl

@[simp, grind =]
theorem StratifiedSample.fullDesignMatrix_apply {n p : ℕ} (S : StratifiedSample n p)
    (row : Σ i : Fin n, Fin (S.clusterSize i)) (col : Fin (1 + p + n)) :
    S.fullDesignMatrix row col =
      if h0 : col.val = 0 then 1
      else if h1 : col.val < 1 + p then S.fixedCovariates row.1 row.2 ⟨col.val - 1, by omega⟩
      else if row.1 = ⟨col.val - (1 + p), by omega⟩ then 1 else 0 := rfl

/-- Componentwise full mixed-model design matrix `A_r = [X_r, Z]` of dimensions
`(Σ i, Fin (S.clusterSize i)) × Fin (2 + n)` combining intercept, `r`-th covariate, and
random-intercept indicators. -/
def StratifiedSample.compFullDesignMatrix {n p : ℕ} (S : StratifiedSample n p) (r : Fin p) :
    Matrix (Σ i : Fin n, Fin (S.clusterSize i)) (Fin (2 + n)) ℝ :=
  Matrix.of fun row col ↦
    if h0 : col.val = 0 then 1
    else if h1 : col.val = 1 then S.fixedCovariates row.1 row.2 r
    else if row.1 = ⟨col.val - 2, by omega⟩ then 1 else 0

/-- Definitional expansion of `StratifiedSample.compFullDesignMatrix`. -/
theorem StratifiedSample.compFullDesignMatrix_def {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) :
    S.compFullDesignMatrix r =
      Matrix.of fun row col ↦
        if h0 : col.val = 0 then 1
        else if h1 : col.val = 1 then S.fixedCovariates row.1 row.2 r
        else if row.1 = ⟨col.val - 2, by omega⟩ then 1 else 0 := rfl

@[simp, grind =]
theorem StratifiedSample.compFullDesignMatrix_apply {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) (row : Σ i : Fin n, Fin (S.clusterSize i)) (col : Fin (2 + n)) :
    S.compFullDesignMatrix r row col =
      if h0 : col.val = 0 then 1
      else if h1 : col.val = 1 then S.fixedCovariates row.1 row.2 r
      else if row.1 = ⟨col.val - 2, by omega⟩ then 1 else 0 := rfl

/-- Combined parameter vector `\delta = (\beta_0, \beta^\top, b^\top)^\top \in
\mathbb{R}^{1 + p + n}` packing the intercept `\beta_0`, fixed effects `\beta`, and random
effects `b`. -/
noncomputable def packCombinedParam {p n : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (1 + p + n)) :=
  WithLp.toLp 2 fun k : Fin (1 + p + n) ↦
    if h0 : k.val = 0 then β₀
    else if h1 : k.val < 1 + p then β ⟨k.val - 1, by omega⟩
    else b ⟨k.val - (1 + p), by omega⟩

/-- Definitional expansion of `packCombinedParam`. -/
theorem packCombinedParam_def {p n : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    packCombinedParam β₀ β b =
      WithLp.toLp 2 fun k : Fin (1 + p + n) ↦
        if h0 : k.val = 0 then β₀
        else if h1 : k.val < 1 + p then β ⟨k.val - 1, by omega⟩
        else b ⟨k.val - (1 + p), by omega⟩ := rfl

@[simp, grind =]
theorem packCombinedParam_apply {p n : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) (k : Fin (1 + p + n)) :
    packCombinedParam β₀ β b k =
      if h0 : k.val = 0 then β₀
      else if h1 : k.val < 1 + p then β ⟨k.val - 1, by omega⟩
      else b ⟨k.val - (1 + p), by omega⟩ := rfl

/-- Componentwise parameter vector `\delta_r = (\beta_0, \beta_r, b^\top)^\top \in
\mathbb{R}^{2 + n}` packing intercept `\beta_0`, scalar `r`-th fixed effect `\beta_r`, and
random effects `b`. -/
noncomputable def packCompParam {n : ℕ} (β₀ βr : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (2 + n)) :=
  WithLp.toLp 2 fun k : Fin (2 + n) ↦
    if h0 : k.val = 0 then β₀
    else if h1 : k.val = 1 then βr
    else b ⟨k.val - 2, by omega⟩

/-- Definitional expansion of `packCompParam`. -/
theorem packCompParam_def {n : ℕ} (β₀ βr : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    packCompParam β₀ βr b =
      WithLp.toLp 2 fun k : Fin (2 + n) ↦
        if h0 : k.val = 0 then β₀
        else if h1 : k.val = 1 then βr
        else b ⟨k.val - 2, by omega⟩ := rfl

@[simp, grind =]
theorem packCompParam_apply {n : ℕ} (β₀ βr : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (k : Fin (2 + n)) :
    packCompParam β₀ βr b k =
      if h0 : k.val = 0 then β₀
      else if h1 : k.val = 1 then βr
      else b ⟨k.val - 2, by omega⟩ := rfl

/-- Embeds a componentwise update vector `\delta_r = (\beta_0^*, \beta_r^*, b^*) \in
\mathbb{R}^{2 + n}` into `\mathbb{R}^{1 + p + n}` with zeros at fixed-effect indices `r' ≠ r`. -/
noncomputable def embedCompParam {p n : ℕ} (r : Fin p) (δr : EuclideanSpace ℝ (Fin (2 + n))) :
    EuclideanSpace ℝ (Fin (1 + p + n)) :=
  packCombinedParam (δr ⟨0, by omega⟩)
    (WithLp.toLp 2 fun s : Fin p ↦ if s = r then δr ⟨1, by omega⟩ else 0)
    (WithLp.toLp 2 fun i : Fin n ↦ δr (Fin.natAdd 2 i))

/-- Definitional expansion of `embedCompParam`. -/
theorem embedCompParam_def {p n : ℕ} (r : Fin p) (δr : EuclideanSpace ℝ (Fin (2 + n))) :
    embedCompParam r δr =
      packCombinedParam (δr ⟨0, by omega⟩)
        (WithLp.toLp 2 fun s : Fin p ↦ if s = r then δr ⟨1, by omega⟩ else 0)
        (WithLp.toLp 2 fun i : Fin n ↦ δr (Fin.natAdd 2 i)) := rfl

/-- Fairness penalty vector `a \in \mathbb{R}^{1 + p + n}` with intercept entry
`∑_{i,j} (s_{ij} - \bar{s})`, fixed-effect entries `∑_{i,j} (s_{ij} - \bar{s}) x^{ij}_r`, and
cluster random-effect entries `∑_{j=1}^{T_k} (s_{kj} - \bar{s})`. -/
noncomputable def fairnessPenaltyVec {n p : ℕ} (S : StratifiedSample n p) :
    EuclideanSpace ℝ (Fin (1 + p + n)) :=
  WithLp.toLp 2 fun k : Fin (1 + p + n) ↦
    if h0 : k.val = 0 then
      ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j
    else if h1 : k.val < 1 + p then
      ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
        S.centeredSensitive i j * S.fixedCovariates i j ⟨k.val - 1, by omega⟩
    else
      ∑ j : Fin (S.clusterSize ⟨k.val - (1 + p), by omega⟩),
        S.centeredSensitive ⟨k.val - (1 + p), by omega⟩ j

/-- Definitional expansion of `fairnessPenaltyVec`. -/
theorem fairnessPenaltyVec_def {n p : ℕ} (S : StratifiedSample n p) :
    fairnessPenaltyVec S =
      WithLp.toLp 2 fun k : Fin (1 + p + n) ↦
        if h0 : k.val = 0 then
          ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j
        else if h1 : k.val < 1 + p then
          ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
            S.centeredSensitive i j * S.fixedCovariates i j ⟨k.val - 1, by omega⟩
        else
          ∑ j : Fin (S.clusterSize ⟨k.val - (1 + p), by omega⟩),
            S.centeredSensitive ⟨k.val - (1 + p), by omega⟩ j := rfl

@[simp, grind =]
theorem fairnessPenaltyVec_apply {n p : ℕ} (S : StratifiedSample n p) (k : Fin (1 + p + n)) :
    fairnessPenaltyVec S k =
      if h0 : k.val = 0 then
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j
      else if h1 : k.val < 1 + p then
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          S.centeredSensitive i j * S.fixedCovariates i j ⟨k.val - 1, by omega⟩
      else
        ∑ j : Fin (S.clusterSize ⟨k.val - (1 + p), by omega⟩),
          S.centeredSensitive ⟨k.val - (1 + p), by omega⟩ j := rfl

/-- Componentwise fairness penalty vector `a_r \in \mathbb{R}^{2 + n}` with intercept entry
`∑_{i,j} (s_{ij} - \bar{s})`, `r`-th fixed-effect entry `∑_{i,j} (s_{ij} - \bar{s}) x^{ij}_r`,
and cluster random-effect entries `∑_{j=1}^{T_k} (s_{kj} - \bar{s})`. -/
noncomputable def compFairnessPenaltyVec {n p : ℕ} (S : StratifiedSample n p) (r : Fin p) :
    EuclideanSpace ℝ (Fin (2 + n)) :=
  WithLp.toLp 2 fun k : Fin (2 + n) ↦
    if h0 : k.val = 0 then
      ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j
    else if h1 : k.val = 1 then
      ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
        S.centeredSensitive i j * S.fixedCovariates i j r
    else
      ∑ j : Fin (S.clusterSize ⟨k.val - 2, by omega⟩),
        S.centeredSensitive ⟨k.val - 2, by omega⟩ j

/-- Definitional expansion of `compFairnessPenaltyVec`. -/
theorem compFairnessPenaltyVec_def {n p : ℕ} (S : StratifiedSample n p) (r : Fin p) :
    compFairnessPenaltyVec S r =
      WithLp.toLp 2 fun k : Fin (2 + n) ↦
        if h0 : k.val = 0 then
          ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j
        else if h1 : k.val = 1 then
          ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
            S.centeredSensitive i j * S.fixedCovariates i j r
        else
          ∑ j : Fin (S.clusterSize ⟨k.val - 2, by omega⟩),
            S.centeredSensitive ⟨k.val - 2, by omega⟩ j := rfl

@[simp, grind =]
theorem compFairnessPenaltyVec_apply {n p : ℕ} (S : StratifiedSample n p) (r : Fin p)
    (k : Fin (2 + n)) :
    compFairnessPenaltyVec S r k =
      if h0 : k.val = 0 then
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j
      else if h1 : k.val = 1 then
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          S.centeredSensitive i j * S.fixedCovariates i j r
      else
        ∑ j : Fin (S.clusterSize ⟨k.val - 2, by omega⟩),
          S.centeredSensitive ⟨k.val - 2, by omega⟩ j := rfl

/-- Matrix-vector action of `S.fullDesignMatrix` on `packCombinedParam β₀ β b` reproduces the
mixed linear predictor `\beta_0 + \langle x^{ij}, \beta \rangle + b_i`. -/
theorem fullDesignMatrix_mulVec {n p : ℕ} (S : StratifiedSample n p) (β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n))
    (row : Σ i : Fin n, Fin (S.clusterSize i)) :
    (S.fullDesignMatrix *ᵥ WithLp.ofLp (packCombinedParam β₀ β b)) row =
      β₀ + inner ℝ (S.fixedCovariates row.1 row.2) β + b row.1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  have h0 :
      S.fullDesignMatrix row (Fin.castAdd n (Fin.castAdd p 0)) *
          WithLp.ofLp (packCombinedParam β₀ β b) (Fin.castAdd n (Fin.castAdd p 0)) = β₀ := by
    simp [StratifiedSample.fullDesignMatrix_apply, packCombinedParam_apply]
  have h1 :
      (∑ r : Fin p,
          S.fullDesignMatrix row (Fin.castAdd n (Fin.natAdd 1 r)) *
            WithLp.ofLp (packCombinedParam β₀ β b) (Fin.castAdd n (Fin.natAdd 1 r))) =
        inner ℝ (S.fixedCovariates row.1 row.2) β := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [StratifiedSample.fullDesignMatrix_apply, packCombinedParam_apply, RCLike.inner_apply,
      mul_comm]
  have h2 :
      (∑ k : Fin n,
          S.fullDesignMatrix row (Fin.natAdd (1 + p) k) *
            WithLp.ofLp (packCombinedParam β₀ β b) (Fin.natAdd (1 + p) k)) = b row.1 := by
    rw [Finset.sum_eq_single row.1]
    · simp [StratifiedSample.fullDesignMatrix_apply, packCombinedParam_apply]
    · intro k _ hk
      have hne : row.1 ≠ k := hk.symm
      simp [StratifiedSample.fullDesignMatrix_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ row.1) hmem
  rw [h0, h1, h2]

/-- Matrix-vector action of `S.compFullDesignMatrix r` on `packCompParam β₀ βr b` reproduces the
componentwise linear predictor `\beta_0 + x^{ij}_r \beta_r + b_i`. -/
theorem compFullDesignMatrix_mulVec {n p : ℕ} (S : StratifiedSample n p) (r : Fin p)
    (β₀ βr : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (row : Σ i : Fin n, Fin (S.clusterSize i)) :
    (S.compFullDesignMatrix r *ᵥ WithLp.ofLp (packCompParam β₀ βr b)) row =
      β₀ + S.fixedCovariates row.1 row.2 r * βr + b row.1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_two]
  have h01 :
      S.compFullDesignMatrix r row (Fin.castAdd n 0) *
          WithLp.ofLp (packCompParam β₀ βr b) (Fin.castAdd n 0) +
        S.compFullDesignMatrix r row (Fin.castAdd n 1) *
          WithLp.ofLp (packCompParam β₀ βr b) (Fin.castAdd n 1) =
        β₀ + S.fixedCovariates row.1 row.2 r * βr := by
    simp [StratifiedSample.compFullDesignMatrix_apply, packCompParam_apply]
  have h2 :
      (∑ k : Fin n,
          S.compFullDesignMatrix r row (Fin.natAdd 2 k) *
            WithLp.ofLp (packCompParam β₀ βr b) (Fin.natAdd 2 k)) = b row.1 := by
    rw [Finset.sum_eq_single row.1]
    · simp only [StratifiedSample.compFullDesignMatrix_apply, packCompParam_apply,
        Fin.val_natAdd, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceDIte]
      have hne1 : ¬ (2 + row.1.val = 1) := by omega
      simp [hne1]
    · intro k _ hk
      have hne : row.1 ≠ k := hk.symm
      simp only [StratifiedSample.compFullDesignMatrix_apply, packCompParam_apply,
        Fin.val_natAdd, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceDIte]
      have hne1 : ¬ (2 + k.val = 1) := by omega
      simp [hne1, hne]
    · intro hmem
      exact absurd (Finset.mem_univ row.1) hmem
  rw [h01, h2]

/-- Embedding a componentwise step `δr` into `ℝ^{1+p+n}` preserves the linear predictor under
`fullDesignMatrix`. -/
theorem compFullDesignMatrix_mulVec_eq_fullDesignMatrix_embedCompParam {n p : ℕ}
    (S : StratifiedSample n p) (r : Fin p) (δr : EuclideanSpace ℝ (Fin (2 + n))) :
    S.compFullDesignMatrix r *ᵥ WithLp.ofLp δr =
      S.fullDesignMatrix *ᵥ WithLp.ofLp (embedCompParam r δr) := by
  have hδr :
      δr = packCompParam (δr ⟨0, by omega⟩) (δr ⟨1, by omega⟩)
        (WithLp.toLp 2 fun i : Fin n ↦ δr (Fin.natAdd 2 i)) := by
    ext k
    rw [packCompParam_apply]
    split_ifs with h0 h1
    · exact congrArg δr (Fin.ext h0)
    · exact congrArg δr (Fin.ext h1)
    · have hk : k = Fin.natAdd 2 ⟨k.val - 2, by omega⟩ := by
        ext
        simp
        omega
      rw [PiLp.toLp_apply]
      exact congrArg δr hk
  ext row
  conv_lhs => rw [hδr]
  rw [compFullDesignMatrix_mulVec, embedCompParam_def, fullDesignMatrix_mulVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  congr 1
  rw [Finset.sum_eq_single r]
  · simp [mul_comm]
  · intro s _ hs
    simp [hs]
  · intro hmem
    exact absurd (Finset.mem_univ r) hmem

/-- Exact inner product identity `⟪a, δ⟫ = ∑_{i,j} (s_{ij} - \bar{s})(β_0 + ⟪x^{ij}, β⟫ + b_i)`
linking `fairnessPenaltyVec` and `packCombinedParam`. -/
theorem inner_fairnessPenaltyVec_packCombinedParam {n p : ℕ} (S : StratifiedSample n p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (fairnessPenaltyVec S) (packCombinedParam β₀ β b) =
      ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
        S.centeredSensitive i j * (β₀ + inner ℝ (S.fixedCovariates i j) β + b i) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  have h0 :
      packCombinedParam β₀ β b (Fin.castAdd n (Fin.castAdd p 0)) *
          fairnessPenaltyVec S (Fin.castAdd n (Fin.castAdd p 0)) =
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j * β₀ := by
    rw [packCombinedParam_apply, fairnessPenaltyVec_apply]
    simp only [Fin.val_castAdd, Fin.val_zero, ↓reduceDIte, Finset.mul_sum, mul_comm]
  have h1 :
      (∑ r : Fin p,
          packCombinedParam β₀ β b (Fin.castAdd n (Fin.natAdd 1 r)) *
            fairnessPenaltyVec S (Fin.castAdd n (Fin.natAdd 1 r))) =
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          S.centeredSensitive i j * inner ℝ (S.fixedCovariates i j) β := by
    have hterm :
        ∀ r : Fin p,
          packCombinedParam β₀ β b (Fin.castAdd n (Fin.natAdd 1 r)) *
              fairnessPenaltyVec S (Fin.castAdd n (Fin.natAdd 1 r)) =
            ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
              S.centeredSensitive i j * (β r * S.fixedCovariates i j r) := by
      intro r
      rw [packCombinedParam_apply, fairnessPenaltyVec_apply]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_eq_zero_iff, one_ne_zero, false_and,
        ↓reduceDIte, add_lt_add_iff_left, Fin.isLt, add_tsub_cancel_left, Fin.eta]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
  have h2 :
      (∑ i : Fin n,
          packCombinedParam β₀ β b (Fin.natAdd (1 + p) i) *
            fairnessPenaltyVec S (Fin.natAdd (1 + p) i)) =
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j * b i := by
    have hcongr :
        ∀ {k i : Fin n}, k = i →
          (∑ j : Fin (S.clusterSize k), S.centeredSensitive k j) =
            ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j := by
      rintro k i rfl
      rfl
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [packCombinedParam_apply, fairnessPenaltyVec_apply]
    simp only [Fin.val_natAdd, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceDIte,
      not_lt_of_ge (Nat.le_add_right (1 + p) i)]
    have hi : (⟨1 + p + i.val - (1 + p), by omega⟩ : Fin n) = i := by ext; simp
    have hb : b ⟨1 + p + i.val - (1 + p), by omega⟩ = b i := congrArg (fun k : Fin n ↦ b k) hi
    rw [hb, hcongr hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h0, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact componentwise inner product identity
`⟪a_r, δ_r⟫ = ∑_{i,j} (s_{ij} - \bar{s})(β_0 + x^{ij}_r β_r + b_i)`. -/
theorem inner_compFairnessPenaltyVec_packCompParam {n p : ℕ} (S : StratifiedSample n p)
    (r : Fin p) (β₀ βr : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (compFairnessPenaltyVec S r) (packCompParam β₀ βr b) =
      ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
        S.centeredSensitive i j * (β₀ + S.fixedCovariates i j r * βr + b i) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  have h0 :
      packCompParam β₀ βr b (Fin.castAdd n 0) *
          compFairnessPenaltyVec S r (Fin.castAdd n 0) =
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j * β₀ := by
    rw [packCompParam_apply, compFairnessPenaltyVec_apply]
    simp only [Fin.val_castAdd, Fin.val_zero, ↓reduceDIte, Finset.mul_sum, mul_comm]
  have h1 :
      packCompParam β₀ βr b (Fin.castAdd n 1) *
          compFairnessPenaltyVec S r (Fin.castAdd n 1) =
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          S.centeredSensitive i j * (S.fixedCovariates i j r * βr) := by
    rw [packCompParam_apply, compFairnessPenaltyVec_apply]
    simp only [Fin.val_castAdd, Fin.val_one, one_ne_zero, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 :
      (∑ i : Fin n,
          packCompParam β₀ βr b (Fin.natAdd 2 i) *
            compFairnessPenaltyVec S r (Fin.natAdd 2 i)) =
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j * b i := by
    have hcongr :
        ∀ {k i : Fin n}, k = i →
          (∑ j : Fin (S.clusterSize k), S.centeredSensitive k j) =
            ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j := by
      rintro k i rfl
      rfl
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [packCompParam_apply, compFairnessPenaltyVec_apply]
    have hne1 : ¬ (2 + i.val = 1) := by omega
    simp only [Fin.val_natAdd, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceDIte,
      hne1]
    have hi : (⟨2 + i.val - 2, by omega⟩ : Fin n) = i := by ext; simp
    have hb : b ⟨2 + i.val - 2, by omega⟩ = b i := congrArg (fun k : Fin n ↦ b k) hi
    rw [hb, hcongr hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h0, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `fairnessPenaltyVec S` equals `(fullDesignMatrix S)ᵀ *ᵥ centeredSensitive`. -/
theorem fairnessPenaltyVec_eq_fullDesignMatrix_transpose_mulVec {n p : ℕ}
    (S : StratifiedSample n p) :
    WithLp.ofLp (fairnessPenaltyVec S) =
      (S.fullDesignMatrix)ᵀ *ᵥ fun q : Σ i : Fin n, Fin (S.clusterSize i) ↦
        S.centeredSensitive q.1 q.2 := by
  ext k
  change fairnessPenaltyVec S k =
    ((S.fullDesignMatrix)ᵀ *ᵥ fun q : Σ i : Fin n, Fin (S.clusterSize i) ↦
      S.centeredSensitive q.1 q.2) k
  rw [fairnessPenaltyVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  split_ifs with h0 h1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [StratifiedSample.fullDesignMatrix_apply, h0]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [StratifiedSample.fullDesignMatrix_apply, h0, h1, mul_comm]
  · rw [Finset.sum_eq_single (⟨k.val - (1 + p), by omega⟩ : Fin n)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [StratifiedSample.fullDesignMatrix_apply, h0, h1]
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [StratifiedSample.fullDesignMatrix_apply, h0, h1, hi]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- `compFairnessPenaltyVec S r` equals `(compFullDesignMatrix S r)ᵀ *ᵥ centeredSensitive`. -/
theorem compFairnessPenaltyVec_eq_compFullDesignMatrix_transpose_mulVec {n p : ℕ}
    (S : StratifiedSample n p) (r : Fin p) :
    WithLp.ofLp (compFairnessPenaltyVec S r) =
      (S.compFullDesignMatrix r)ᵀ *ᵥ fun q : Σ i : Fin n, Fin (S.clusterSize i) ↦
        S.centeredSensitive q.1 q.2 := by
  ext k
  change compFairnessPenaltyVec S r k =
    ((S.compFullDesignMatrix r)ᵀ *ᵥ fun q : Σ i : Fin n, Fin (S.clusterSize i) ↦
      S.centeredSensitive q.1 q.2) k
  rw [compFairnessPenaltyVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  split_ifs with h0 h1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [StratifiedSample.compFullDesignMatrix_apply, h0]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [StratifiedSample.compFullDesignMatrix_apply, h1, mul_comm]
  · rw [Finset.sum_eq_single (⟨k.val - 2, by omega⟩ : Fin n)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [StratifiedSample.compFullDesignMatrix_apply, h0, h1]
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [StratifiedSample.compFullDesignMatrix_apply, h0, h1, hi]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

end DesignMatrices

end Papers.arxiv_2405_09273
